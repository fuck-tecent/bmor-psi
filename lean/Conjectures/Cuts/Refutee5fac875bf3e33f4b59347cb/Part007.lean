import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part006

section
open Finset Module
open scoped RealInnerProductSpace
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : E →ₗ[ℝ] (ι → ℝ)} {S : Finset ι} {c : ℝ} {k : ℕ}


def SqTgCoercive (B : E →ₗ[ℝ] (ι → ℝ)) (S : Finset ι) (c : ℝ) (k : ℕ) : Prop :=
  ∃ (J : Type) (inst : Fintype J), @Fintype.card J inst ≤ k ∧
    ∃ P : E →ₗ[ℝ] (J → ℝ), ∀ x, P x = 0 → c*‖x‖^2 ≤ SqTgEnergy S (B x)

theorem SqTgCoercive_of_low (s : SqTgSpec B S) (h : (SqTgLow s c).card ≤ k) :
    SqTgCoercive B S c k := by
  let J := SqTgLow s c
  let P := LinearMap.pi fun j : J => innerₛₗ ℝ (s.b j)
  refine ⟨J, inferInstance, by simpa [J] using h, P, fun x hx => ?_⟩
  rw [← s.b.sum_sq_inner_right, s.quad, mul_sum]
  apply sum_le_sum
  intro j _
  by_cases hj : j ∈ J
  · have he : ⟪s.b j,x⟫ = 0 := congrFun hx ⟨j,hj⟩
    rw [he]
    simp
  · exact mul_le_mul_of_nonneg_right
      (not_lt.mp (fun h => hj ((SqTgLow_mem s).mpr h))) (sq_nonneg _)

theorem SqTgCoercive_low (s : SqTgSpec B S) (h : SqTgCoercive B S c k) :
    (SqTgLow s c).card ≤ k := by
  obtain ⟨J, inst, hJ, P, hp⟩ := h
  let L := SqTgLow s c
  have hind : LinearIndependent ℝ (fun j : L => P (s.b j)) := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
    let x := ∑ j : L, a j • s.b j
    have hpx : P x = 0 := by simpa [x] using ha
    have h0 (j : Fin (finrank ℝ E)) (hj : j ∉ L) : ⟪s.b j, x⟫ = 0 := by
      unfold x
      rw [inner_sum]
      apply sum_eq_zero
      intro l _
      have hne : j ≠ l.val := fun he => hj (he.symm ▸ l.property)
      rw [real_inner_smul_right, s.b.inner_eq_zero hne, mul_zero]
    have hi : ⟪s.b i,x⟫ = a i := by
      unfold x
      rw [inner_sum, sum_eq_single i]
      · rw [real_inner_smul_right, s.b.inner_eq_one, mul_one]
      · intro j _ hj
        have hne : i.val ≠ j.val := fun he => hj (Subtype.ext he.symm)
        rw [real_inner_smul_right, s.b.inner_eq_zero hne, mul_zero]
      · simp
    have hcx := hp x hpx
    rw [← s.b.sum_sq_inner_right, s.quad, mul_sum] at hcx
    by_contra hn
    refine (not_lt_of_ge hcx) (sum_lt_sum ?_ ⟨i.val, mem_univ _, ?_⟩)
    · intro j _
      by_cases hj : j ∈ L
      · exact mul_le_mul_of_nonneg_right ((SqTgLow_mem s).mp hj).le (sq_nonneg _)
      · rw [h0 j hj]
        simp
    · rw [hi]
      exact mul_lt_mul_of_pos_right ((SqTgLow_mem s).mp i.property) (sq_pos_of_ne_zero hn)
  have hc := hind.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hc
  exact le_trans (by simpa [L] using hc) hJ


theorem SqTgCoercive_of_tuple [FiniteDimensional ℝ E]
    (h : ∀ v : Fin (k+1) → E, Orthonormal ℝ v → ∃ j, c ≤ SqTgEnergy S (B (v j))) :
    SqTgCoercive B S c k := by
  let s := SqTgSpectrum B S
  apply SqTgCoercive_of_low s
  by_contra! hcard
  have hc : Fintype.card (Fin (k+1)) ≤ Fintype.card (SqTgLow s c) := by
    simpa using hcard
  obtain ⟨ι'⟩ := Function.Embedding.nonempty_of_card_le hc
  let g : Fin (k+1) → Fin (finrank ℝ E) := fun j => (ι' j).val
  have hg : Function.Injective g := fun _ _ he => ι'.injective (Subtype.ext he)
  obtain ⟨j, hj⟩ := h _ (s.b.orthonormal.comp g hg)
  have hlt : s.d (g j) < c := (SqTgLow_mem s).mp (ι' j).property
  exact hlt.not_ge (by simpa [Function.comp_def, SqTgDiag s] using hj)

end



section
open Finset
variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r k : ℕ} {u : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)}
  {v : Fin r → E} {n : Fin r → ι → ℤ} {S : Finset ι} {c : ℝ}

abbrev SqTgDual (E : Type*) (r : ℕ) := WithLp 2 (E × EuclideanSpace ℝ (Fin r))
abbrev SqTgGroup (Γ : Type*) (r : ℕ) := Γ × (Fin r → ℤ)

def SqTgRows (u : ι → Γ) (n : Fin r → ι → ℤ) (i : ι) : SqTgGroup Γ r :=
  (u i, fun j => n j i)

noncomputable def SqTgPair (x : E) (z : Fin r → ℝ) : SqTgDual E r :=
  WithLp.toLp 2 (x, WithLp.toLp 2 z)

noncomputable def SqTgResid (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ)
    (n : Fin r → ι → ℤ) (v : Fin r → E) (j : Fin r) (i : ι) : ℝ :=
  (n j i : ℝ) - A (v j) (u i)

noncomputable def SqTgAdj (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E) :
    SqTgDual E r →ₗ[ℝ] (SqTgGroup Γ r →+ ℝ) where
  toFun p := {
    toFun := fun g => A p.fst g.1 +
      ∑ j, p.snd j * ((g.2 j:ℝ) - A (v j) g.1)
    map_zero' := by simp
    map_add' := by
      intro g h
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add, map_add]
      simp_rw [add_sub_add_comm, mul_add, sum_add_distrib]
      ring
  }
  map_add' p q := by
    ext g
    simp [add_mul, sum_add_distrib]
    ring
  map_smul' t p := by
    ext g
    simp [mul_add, mul_sum, mul_assoc]

lemma SqTgAdj_apply (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E) (p : SqTgDual E r)
    (g : SqTgGroup Γ r) :
    SqTgAdj A v p g = A p.fst g.1 + ∑ j, p.snd j * ((g.2 j:ℝ) - A (v j) g.1) := rfl

lemma SqTgAdj_row (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ)
    (n : Fin r → ι → ℤ) (v : Fin r → E) (p : SqTgDual E r) (i : ι) :
    SqTgAdj A v p (SqTgRows u n i) =
      A p.fst (u i) + ∑ j, p.snd j * SqTgResid A u n v j i := rfl

omit [InnerProductSpace ℝ E] in
lemma SqTgPair_norm (x : E) (z : Fin r → ℝ) :
    ‖SqTgPair x z‖^2 = ‖x‖^2 + ∑ j, (z j)^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq]
  rfl

omit [InnerProductSpace ℝ E] in
lemma SqTgDual_norm (p : SqTgDual E r) :
    ‖p‖^2 = ‖p.fst‖^2 + ∑ j, (p.snd j)^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq]

omit [InnerProductSpace ℝ E] in
lemma SqTgPair_add (x y : E) (z w : Fin r → ℝ) :
    SqTgPair (x+y) (z+w) = SqTgPair x z + SqTgPair y w := rfl

lemma SqTgSum_eval (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E) (z : Fin r → ℝ) (g : Γ) :
    A (∑ j, z j • v j) g = ∑ j, z j * A (v j) g := by
  simp [map_sum]


lemma SqTgUnshear (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E) (p : SqTgDual E r)
    (g : SqTgGroup Γ r) :
    SqTgAdj A v p g =
      A (p.fst - ∑ j, p.snd j • v j) g.1 + ∑ j, p.snd j * (g.2 j : ℝ) := by
  rw [SqTgAdj_apply, map_sub, AddMonoidHom.sub_apply, SqTgSum_eval]
  simp only [mul_sub, sum_sub_distrib]
  ring

lemma SqTgShear (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E) (x : E) (z : Fin r → ℝ)
    (g : SqTgGroup Γ r) :
    SqTgAdj A v (SqTgPair (x + ∑ j, z j • v j) z) g =
      A x g.1 + ∑ j, z j * (g.2 j : ℝ) := by
  rw [SqTgUnshear]
  change A (x + ∑ j, z j • v j - ∑ j, z j • v j) g.1 + _ = _
  rw [add_sub_cancel_right]
  rfl


theorem SqTgCoercive_tags (h : SqTgCoercive (SqTgEval A u) S c k)
    (n : Fin r → ι → ℤ) (v : Fin r → E) :
    SqTgCoercive (SqTgEval (SqTgAdj A v) (SqTgRows u n)) S c (k+r) := by
  obtain ⟨J, inst, hJ, P, hp⟩ := h
  let Q : SqTgDual E r →ₗ[ℝ] ((J ⊕ Fin r) → ℝ) := {
    toFun p := Sum.elim (P p.fst) (fun j => p.snd j)
    map_add' p q := by ext j; cases j <;> simp
    map_smul' t p := by ext j; cases j <;> simp
  }
  refine ⟨J ⊕ Fin r, inferInstance, ?_, Q, ?_⟩
  · simpa only [Fintype.card_sum, Fintype.card_fin] using Nat.add_le_add_right hJ r
  intro p hq
  have hf : P p.fst = 0 := funext fun j => congrFun hq (Sum.inl j)
  have hz (j : Fin r) : p.snd j = 0 := congrFun hq (Sum.inr j)
  have he : SqTgEval (SqTgAdj A v) (SqTgRows u n) p = SqTgEval A u p.fst := by
    ext i
    simp [SqTgEval_apply, SqTgAdj_row, hz]
  rw [he, SqTgDual_norm]
  simpa [hz] using hp _ hf

end


section
open Finset

open scoped Classical RealInnerProductSpace

variable {ι κ Γ : Type*} [Fintype ι] [AddCommGroup Γ]
    {R : κ → ι → ℤ} {s L : ℝ} {b : ι → ℝ} {v : ι → Γ} {e g : Γ}


noncomputable def SqAnKer (R : κ → ι → ℤ) : Submodule ℝ (EuclideanSpace ℝ ι) := {
  carrier := {x | ∀ j, SqAnDot (R j) (fun i => x i) = 0}, add_mem' := by
    intro x y hx hy j
    change SqAnDot (R j) ((fun i => x i) + (fun i => y i)) = 0
    rw [SqAnDot_add, hx j, hy j, add_zero]
  zero_mem' := by
    intro j
    simp [SqAnDot]
  smul_mem' := by
    intro a x hx j
    change SqAnDot (R j) (a • (fun i => x i)) = 0
    rw [SqAnDot_scale, hx j, mul_zero] }

abbrev SqAnSpace (R : κ → ι → ℤ) := SqTgDual (SqAnKer R) 2

theorem SqAnKer_zero (x : SqAnKer R) (j : κ) :
    SqAnDot (R j) (fun i => x.val i) = 0 := x.prop j

theorem SqAnKer_norm (x : SqAnKer R) : ‖x‖^2 = ∑ i, (x.val i)^2 :=
  EuclideanSpace.real_norm_sq_eq _

theorem SqAnSpace_norm (x : SqAnSpace R) :
    ‖x‖^2 = (∑ i, (x.fst.val i)^2) + (x.snd 0)^2 + (x.snd 1)^2 := by
  rw [SqTgDual_norm, SqAnKer_norm, Fin.sum_univ_two, add_assoc]

noncomputable def SqAnBaseMap (s L : ℝ) (b : ι → ℝ)
    (w : ι → ℤ) (z k : ℤ) (R : κ → ι → ℤ) : SqAnSpace R →ₗ[ℝ] ℝ where
  toFun p := SqAnEval b (fun i => s * p.fst.val i) (p.snd 0 / L) (p.snd 1) w z k
  map_add' p q := by
    change SqAnEval b ((fun i => s * (p.fst.val i + q.fst.val i)))
      ((p.snd 0 + q.snd 0) / L) (p.snd 1 + q.snd 1) w z k = _
    simp only [SqAnEval, SqAnDot_apply, mul_add, sum_add_distrib, add_div]
    ring
  map_smul' t p := by
    change SqAnEval b (fun i => s * (t * p.fst.val i))
      ((t * p.snd 0) / L) (t * p.snd 1) w z k = t * _
    simp only [SqAnEval, SqAnDot_apply, mul_add, mul_sum]
    congr 1
    · congr 1
      · exact sum_congr rfl fun _ _ => by ring
      · ring
    · ring

theorem SqAnBaseMap_eval (s L : ℝ) (b : ι → ℝ) (w : ι → ℤ)
    (z k : ℤ) (x : SqAnSpace R) :
    SqAnBaseMap s L b w z k R x =
      s*SqAnDot w (fun i => x.fst.val i) +
      ((z:ℝ)+SqAnDot w b)/L * x.snd 0 + k*x.snd 1 := by
  change SqAnEval b (s • (fun i => x.fst.val i)) (x.snd 0 / L) (x.snd 1) w z k = _
  rw [SqAnEval, SqAnDot_scale]
  ring


def SqAnModel (R : κ → ι → ℤ) (b : ι → ℝ) (v : ι → Γ) (e g : Γ)
    (A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)) (s L : ℝ) : Prop :=
  ∀ p w z k, A p (SqAnForm v e g w z k) = SqAnBaseMap s L b w z k R p

theorem SqAnModel_dual {A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}
    (h : SqAnModel R b v e g A s L) (hs : s ≠ 0) (hL : L ≠ 0) :
    SqAnDual R b v e g A (s⁻¹^2) (L^2) := by
  intro x l t hx
  let y : SqAnKer R := ⟨WithLp.toLp 2 (s⁻¹ • x), by
    intro j
    change SqAnDot (R j) (s⁻¹ • x) = 0
    rw [SqAnDot_scale, hx, mul_zero]⟩
  let p := SqTgPair y ![l*L,t]
  refine ⟨p,?_,?_⟩
  · rw [SqAnSpace_norm]
    change (∑ i, (s⁻¹*x i)^2) + (l*L)^2 + t^2 = _
    simp only [mul_pow,← mul_sum]
    ring
  · intro w z k
    rw [h]
    change SqAnEval b (fun i => s*(s⁻¹*x i)) (l*L/L) t w z k = _
    simp only [mul_inv_cancel_left₀ hs, mul_div_cancel_right₀ _ hL]

theorem SqAnModel_row {A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}
    (h : SqAnModel R b v e g A s L) {I : Type*}
    (w : I → ι → ℤ) (z : I → ℤ) (p : SqAnSpace R) (i : I) :
    A p (SqAnRows v e g w z i) =
      s*SqAnDot (w i) (fun j => p.fst.val j) +
      ((z i:ℝ)+SqAnDot (w i) b)/L * p.snd 0 + p.snd 1 := by
  rw [SqAnRows, h, SqAnBaseMap_eval, Int.cast_one, one_mul]

end





section
open Finset
open scoped Classical BigOperators

section

noncomputable def SqPrFreq : Option Bool → ℝ
  | none => 0
  | some true => 1
  | some false => -1

noncomputable def SqPrMass : Option Bool → ℝ
  | none => 2
  | some _ => 1/2

lemma SqPrFreq_abs (b : Option Bool) : |SqPrFreq b| ≤ 1 := by
  rcases b with _|(_|_) <;> norm_num [SqPrFreq]

lemma SqPrMass_pos (b : Option Bool) : 0 ≤ SqPrMass b := by
  cases b <;> norm_num [SqPrMass]

lemma SqPrMass_transform (t : ℝ) :
    (↑(2 + Real.cos t : ℝ) : ℂ) =
      ∑ b, (SqPrMass b : ℂ) * SqPrPhase (SqPrFreq b * t) := by
  have hz : SqPrPhase 0 = 1 := by simp [SqPrPhase]
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [SqPrFreq, SqPrMass, zero_mul, one_mul, neg_one_mul, hz, SqPrPhase_neg,
    Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [← SqPrPhase_re, Complex.re_eq_add_conj]
  ring

lemma SqPrMass_gauss {K : ℝ} (hK : 10000000 ≤ K) :
    (∑ b, SqPrMass b * Real.exp (-(K / 640000) * SqPrFreq b ^ 2)) ≤ 21 / 10 := by
  have h : Real.exp (-(K / 640000)) ≤ 1/10 := by
    rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (by positivity) (by norm_num)]
    exact le_trans (by linarith : 10 ≤ K/640000+1) (Real.add_one_le_exp _)
  rw [Fintype.sum_option, Fintype.sum_bool]
  norm_num [SqPrMass, SqPrFreq]; linarith

lemma SqPr_kernel_lower (t : ℝ) :
    3 * Real.exp (-(t^2)) ≤ 2 + Real.cos t := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have hc : 1 ≤ 2 + Real.cos t := by linarith [Real.neg_one_le_cos t]
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t^2))
    (show 0 ≤ 2 + Real.cos t by linarith)
  have hc' := mul_le_mul_of_nonneg_right hc (sq_nonneg t)
  linarith [Real.one_sub_sq_div_two_le_cos (x := t), sq_nonneg t]

variable {J Ω : Type*} [Fintype J]

noncomputable def SqPrKernel (y : J → ℝ) : ℝ := ∏ j, (2 + Real.cos (y j/100))

lemma SqPrKernel_nonneg (y : J → ℝ) : 0 ≤ SqPrKernel y :=
  prod_nonneg fun j _ => by linarith [Real.neg_one_le_cos (y j/100)]

lemma SqPrKernel_lower (y : J → ℝ) :
    3^Fintype.card J * Real.exp (-(SqPrSq y)/10000) ≤ SqPrKernel y := by
  have he : -(SqPrSq y)/10000 = ∑ j, -((y j/100)^2) := by
    rw [SqPrSq, ← sum_neg_distrib, sum_div]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [he, Real.exp_sum, ← card_univ, ← prod_const, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun j _ => SqPr_kernel_lower _

variable [DecidableEq J]

lemma SqPrKernel_expand (y : J → ℝ) :
    SqPrKernel y = ∑ b : J → Option Bool,
      (∏ j, SqPrMass (b j)) * Real.cos (∑ j, SqPrFreq (b j) * (y j/100)) := by
  have he : (SqPrKernel y : ℂ) = ∑ b : J → Option Bool,
      ((∏ j, SqPrMass (b j) : ℝ):ℂ) * SqPrPhase (∑ j, SqPrFreq (b j) * (y j/100)) := by
    simp only [SqPrKernel, Complex.ofReal_prod, SqPrMass_transform, Fintype.prod_sum,
      prod_mul_distrib, SqPrPhase_sum]
  have hr := congrArg Complex.re he
  simpa only [Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul,SqPrPhase_re] using hr

lemma SqPrKernel_expect [Fintype Ω] {K : ℝ} (hK : 10000000 ≤ K)
    (y : Ω → J → ℝ)
    (hc : ∀ b : J → Option Bool,
      (𝔼 x, Real.cos (∑ j, SqPrFreq (b j) * (y x j/100))) ≤
        Real.exp (-(K/640000) * ∑ j, SqPrFreq (b j)^2)) :
    (𝔼 x, SqPrKernel (y x)) ≤ (21/10)^Fintype.card J := by
  simp_rw [SqPrKernel_expand]
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ b : J → Option Bool, ∏ j, SqPrMass (b j) *
        Real.exp (-(K/640000) * SqPrFreq (b j)^2) := by
      refine sum_le_sum fun b _ => ?_
      rw [← mul_expect, prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (hc b) (prod_nonneg fun _ _ => SqPrMass_pos _)
    _ = ∏ _j : J, ∑ b, SqPrMass b * Real.exp (-(K/640000) * SqPrFreq b^2) := by
      rw [Fintype.prod_sum]
    _ ≤ _ := by
      rw [prod_const, card_univ]
      refine pow_le_pow_left₀ (sum_nonneg fun b _ => ?_) (SqPrMass_gauss hK) _
      exact mul_nonneg (SqPrMass_pos _) (Real.exp_pos _).le

end
end




section
open Finset
open scoped Classical BigOperators

section

variable {J A D Ω W : Type*} [Fintype J]


def SqPrGram (G : Finset A) (v : J → A → ℝ) (K : ℝ) : Prop :=
  ∀ u : J → ℝ, K * SqPrSq u ≤ ∑ a ∈ G, (∑ j, u j * v j a)^2

def SqPrSmall (G : Finset A) (v : J → A → ℝ) (s r : ℝ) : Prop :=
  ∀ a ∈ G, ∀ j, |s * v j a| ≤ r

noncomputable def SqPrCombo (v : J → A → ℝ) (b : J → Option Bool) : A → ℝ :=
  fun a => (∑ j, SqPrFreq (b j) * v j a) / 100

lemma SqPrCombo_flat {G : Finset A} {v : J → A → ℝ} {s r : ℝ}
    (hv : SqPrSmall G v s r) (hr : Fintype.card J * r ≤ 100) (b : J → Option Bool) :
    ∀ a ∈ G, |s * SqPrCombo v b a| ≤ 1 := by
  intro a ha
  have hh (j : J) : |s * (SqPrFreq (b j) * v j a)| ≤ r := by
    rw [mul_left_comm, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (SqPrFreq_abs _)).trans (hv a ha j)
  rw [SqPrCombo, ← mul_div_assoc, mul_sum, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 100),
    div_le_one (by norm_num)]
  exact (abs_sum_le_sum_abs _ _).trans ((SqPr_upper (fun j _ => hh j)).trans
    (by rw [card_univ]; exact hr))

lemma SqPrCombo_energy {G : Finset A} {v : J → A → ℝ} {K : ℝ}
    (hG : SqPrGram G v K) (b : J → Option Bool) :
    -(∑ a ∈ G, SqPrCombo v b a ^ 2) / 64 ≤
      -(K / 640000) * ∑ j, SqPrFreq (b j)^2 := by
  simp only [SqPrCombo, div_pow, ← sum_div]
  have h := hG (fun j => SqPrFreq (b j))
  unfold SqPrSq at h
  linarith

variable [Fintype D]

lemma SqPrCombo_eval (v : J → A → ℝ) (s : ℝ) (b : J → Option Bool) (O : J → ℝ)
    (c : Ω → ℝ) (g : D → A × Ω) :
    (∑ j, SqPrFreq (b j) * ((O j + s * SqPrWord c g (v j))/100)) =
      (∑ j, SqPrFreq (b j) * (O j/100)) + s * SqPrWord c g (SqPrCombo v b) := by
  simp only [SqPrWord,SqPrCombo,add_div,mul_add,sum_add_distrib]
  congr 1
  simp only [sum_div,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable [Fintype A] [Nonempty A] [Fintype Ω] [Nonempty Ω]
  [DecidableEq D] [DecidableEq J]

lemma SqPrKernel_word {c : Ω → ℝ} (hc : SqPrLaw c) {G : Finset A} {v : J → A → ℝ}
    {s r K : ℝ} (hs : Fintype.card D * s^2 = (Fintype.card A : ℝ))
    (hK : 10000000 ≤ K) (hr : Fintype.card J * r ≤ 100)
    (hG : SqPrGram G v K) (hv : SqPrSmall G v s r) (O : J → ℝ) :
    (𝔼 g : D → A × Ω, SqPrKernel (fun j => O j + s * SqPrWord c g (v j))) ≤
      (21/10)^Fintype.card J := by
  refine SqPrKernel_expect hK _ ?_
  intro b
  simp_rw [SqPrCombo_eval]
  exact (SqPr_cos_character hc (SqPrCombo v b) G hs (SqPrCombo_flat hv hr b) _).trans
    (Real.exp_le_exp.mpr (SqPrCombo_energy hG b))

variable [Fintype W] [DecidableEq W]

lemma SqPrKernel_sample {c : Ω → ℝ} (hc : SqPrLaw c) {G : Finset A} {v : J → A → ℝ}
    {s r K : ℝ} (hs : Fintype.card D * s^2 = (Fintype.card A : ℝ))
    (hK : 10000000 ≤ K) (hr : Fintype.card J * r ≤ 100)
    (hG : SqPrGram G v K) (hv : SqPrSmall G v s r) (O : W → J → ℝ) (T : Finset W) :
    (𝔼 g : W → D → A × Ω, ∏ w ∈ T,
      SqPrKernel (fun j => O w j + s * SqPrWord c (g w) (v j))) ≤
      (21/10)^(Fintype.card J * T.card) := by
  let f (w : W) (g : D → A × Ω) := SqPrKernel (fun j => O w j + s * SqPrWord c g (v j))
  rw [SqPrExpect_pi_sub T f, pow_mul, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => SqPrKernel_nonneg _)
    (fun w _ => SqPrKernel_word hc hs hK hr hG hv (O w))

omit [DecidableEq J] [Fintype W] [DecidableEq W] in
lemma SqPrKernel_empirical (T : Finset W) (y : W → J → ℝ)
    (hy : ∑ w ∈ T, SqPrSq (y w) ≤ 100 * Fintype.card J * T.card) :
    (29/10 : ℝ)^(Fintype.card J * T.card) ≤ ∏ w ∈ T, SqPrKernel (y w) := by
  have he : (29/10:ℝ) ≤ 3 * Real.exp (-(1/100)) := by
    linarith [Real.add_one_le_exp (-(1/100))]
  refine le_trans ?_ (prod_le_prod₀ (s := T) (fun w _ => by positivity)
    (fun w _ => SqPrKernel_lower (y w)))
  rw [prod_mul_distrib, prod_const, ← pow_mul, ← Real.exp_sum, ← sum_div,
    sum_neg_distrib]
  refine (pow_le_pow_left₀ (by norm_num) he _).trans ?_
  rw [mul_pow,← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [Nat.cast_mul]
  linarith



theorem SqPr_small_ball {c : Ω → ℝ} (hc : SqPrLaw c) {G : Finset A} {v : J → A → ℝ}
    {s r K : ℝ} (hs : Fintype.card D * s^2 = (Fintype.card A : ℝ))
    (hK : 10000000 ≤ K) (hr : Fintype.card J * r ≤ 100)
    (hG : SqPrGram G v K) (hv : SqPrSmall G v s r) (O : W → J → ℝ) (T : Finset W) :
    SqPrProb (fun g : W → D → A × Ω =>
      ∑ w ∈ T, SqPrSq (fun j => O w j + s * SqPrWord c (g w) (v j)) ≤
        100 * Fintype.card J * T.card) ≤
      Real.exp (-(Fintype.card J * (T.card : ℝ))/4) := by
  let y (g : W → D → A × Ω) (w : W) (j : J) := O w j + s * SqPrWord c (g w) (v j)
  let f (g : W → D → A × Ω) := ∏ w ∈ T, SqPrKernel (y g w)
  let n := Fintype.card J * T.card
  have h : (21/10:ℝ) ≤ Real.exp (-(1/4)) * (29/10) := by
    linarith [Real.add_one_le_exp (-(1/4))]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (29/10)^n by positivity)
  refine (SqPrProb_markov f (fun g => prod_nonneg fun _ _ => SqPrKernel_nonneg _)
    (fun g => SqPrKernel_empirical T (y g))).trans ?_
  refine (SqPrKernel_sample hc hs hK hr hG hv O T).trans ?_
  have h' := pow_le_pow_left₀ (by norm_num) h n
  rw [mul_pow,← Real.exp_nat_mul] at h'
  rw [show -(Fintype.card J * (T.card:ℝ))/4 = n * (-(1/4)) by
    dsimp [n]; rw [Nat.cast_mul]; ring]
  exact h'

end
end





section
open Finset
open scoped Classical BigOperators

section

variable {A D W Ω J : Type*}

lemma SqPrEval_mesh [Fintype D] [Nonempty D] (i : D → A) {c : D → ℝ}
    (hc : ∀ j, |c j| ≤ 1) {s : ℝ} (hs : 0 < s) {x y : A → ℝ}
    (he : ∀ a, SqPrDigit (s * Fintype.card D) (x a) =
      SqPrDigit (s * Fintype.card D) (y a)) :
    |s * SqPrEval i c x - s * SqPrEval i c y| ≤ 1 := by
  have hd : 0 < (Fintype.card D : ℝ) := by positivity
  have hx : ∀ a, |x a - y a| ≤ 1 / (s * Fintype.card D) :=
    fun a => (le_div_iff₀' (by positivity)).mpr (SqPrDigit_coincide (by positivity) (he a))
  rw [← mul_sub, ← SqPrEval_sub, abs_mul, abs_of_pos hs]
  refine (mul_le_mul_of_nonneg_left (SqPrEval_sup i hc (x := fun a => x a-y a) hx)
    hs.le).trans ?_
  rw [← mul_assoc, mul_one_div_cancel (by positivity)]

lemma SqPr_mesh_sq {a b : ℝ} (he : |a-b| ≤ 1) : a^2 ≤ 2*b^2 + 2 := by
  have h : (a-b)^2 ≤ (1:ℝ)^2 := sq_le_sq.mpr (he.trans (le_abs_self _))
  nlinarith [sq_nonneg (a-2*b)]

variable [Fintype J] [Fintype D]

def SqPrEnergy (i : W → D → A) (c : W → D → ℝ) (s : ℝ) (T : Finset W)
    (O : W → J → ℝ) (v : J → A → ℝ) (E : ℝ) : Prop :=
  ∀ j, ∑ w ∈ T, (O w j + s * SqPrEval (i w) (c w) (v j))^2 ≤ E * T.card

lemma SqPrEnergy_approx [Nonempty D] {i : W → D → A} {c : W → D → ℝ}
    (hc : ∀ w j, |c w j| ≤ 1) {s : ℝ} (hs : 0 < s) {T : Finset W}
    {O : W → J → ℝ} {x y : J → A → ℝ}
    (he : ∀ j a, SqPrDigit (s * Fintype.card D) (x j a) =
      SqPrDigit (s * Fintype.card D) (y j a)) (hy : SqPrEnergy i c s T O y 40) :
    ∑ w ∈ T, SqPrSq (fun j => O w j + s * SqPrEval (i w) (c w) (x j)) ≤
      100 * Fintype.card J * T.card := by
  simp only [SqPrSq]
  rw [sum_comm]
  have hu (j : J) : ∑ w ∈ T, (O w j + s * SqPrEval (i w) (c w) (x j)) ^ 2 ≤
      100 * T.card := by
    refine le_trans (sum_le_sum (g := fun w =>
      2 * (O w j + s * SqPrEval (i w) (c w) (y j))^2 + 2) ?_) ?_
    · intro w _
      apply SqPr_mesh_sq
      rw [add_sub_add_left_eq_sub]
      exact SqPrEval_mesh _ (hc _) hs (he j)
    · rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      linarith [hy j, Nat.cast_nonneg (α := ℝ) T.card]
  exact (SqPr_upper (fun j _ => hu j)).trans (by rw [card_univ]; apply le_of_eq; ring)

variable [Fintype A]

def SqPrFeasible (s r K H : ℝ) (v : J → A → ℝ) : Prop :=
  (∀ j, SqPrSq (v j) ≤ H) ∧ ∃ G : Finset A, SqPrGram G v K ∧ SqPrSmall G v s r

def SqPrWitness (s r K H : ℝ) (T : Finset W) (O : W → J → ℝ)
    (i : W → D → A) (c : W → D → ℝ) : Prop :=
  ∃ v : J → A → ℝ, SqPrFeasible s r K H v ∧ SqPrEnergy i c s T O v 40

noncomputable def SqPrCode (m : ℝ) (v : J → A → ℝ) : J → A → Bool × ℕ :=
  fun j a => SqPrDigit m (v j a)

def SqPrCodeWitness (s r K H : ℝ) (T : Finset W) (O : W → J → ℝ)
    (c : Ω → ℝ) (p : J → A → Bool × ℕ) (g : W → D → A × Ω) : Prop :=
  ∃ v : J → A → ℝ, SqPrFeasible s r K H v ∧
    SqPrCode (s * Fintype.card D) v = p ∧
    SqPrEnergy (SqPrLetters g) (SqPrCoeffs c g) s T O v 40

variable [Fintype Ω] [Nonempty Ω] [Nonempty A] [Nonempty D] [DecidableEq D]
  [DecidableEq J] [Fintype W] [DecidableEq W]

lemma SqPrCodeWitness_bound {c : Ω → ℝ} (hc : SqPrLaw c) {s r K H : ℝ}
    (hs : 0 < s) (hd : Fintype.card D * s^2 = (Fintype.card A : ℝ))
    (hK : 10000000 ≤ K) (hr : Fintype.card J * r ≤ 100) (T : Finset W)
    (O : W → J → ℝ) (p : J → A → Bool × ℕ) :
    SqPrProb (SqPrCodeWitness (D := D) s r K H T O c p) ≤
      Real.exp (-(Fintype.card J * (T.card : ℝ))/4) := by
  by_cases hp : ∃ v : J → A → ℝ, SqPrFeasible s r K H v ∧
      SqPrCode (s * Fintype.card D) v = p
  · obtain ⟨v,⟨_,G,hG,hv⟩,hp⟩ := hp
    refine le_trans (SqPrProb_mono ?_) (SqPr_small_ball hc hd hK hr hG hv O T)
    rintro g ⟨v',_,hp',he⟩
    apply SqPrEnergy_approx (x := v) (fun w j => hc.1 (g w j).2) hs _ he
    exact fun j a => congrFun (congrFun (hp.trans hp'.symm) j) a
  · rw [SqPrProb_empty]
    · exact (Real.exp_pos _).le
    · rintro g ⟨v,hv,hp',_⟩
      exact hp ⟨v,hv,hp'⟩

variable [DecidableEq A]

lemma SqPrWitness_bound {c : Ω → ℝ} (hc : SqPrLaw c) {s r K H R C : ℝ}
    (hs : 0 < s) (hd : Fintype.card D * s^2 = (Fintype.card A : ℝ))
    (hK : 10000000 ≤ K) (hr : Fintype.card J * r ≤ 100)
    (hR : 0 < R) (hH : Fintype.card D * H ≤ R^2) (hC : 2*(1+R) ≤ Real.exp (C-1))
    (T : Finset W) (O : W → J → ℝ) :
    SqPrProb (fun g : W → D → A × Ω =>
      SqPrWitness s r K H T O (SqPrLetters g) (SqPrCoeffs c g)) ≤
      Real.exp (Fintype.card J * (Fintype.card A * C - T.card / 4)) := by
  let U := Fintype.piFinset (fun _ : J => SqPrGrid A R)
  have he : ∀ g : W → D → A × Ω, SqPrWitness s r K H T O (SqPrLetters g) (SqPrCoeffs c g) →
      ∃ p ∈ U, SqPrCodeWitness s r K H T O c p g := by
    rintro g ⟨v,hv,he⟩
    refine ⟨SqPrCode (s * Fintype.card D) v, Fintype.mem_piFinset.mpr ?_, v,hv,rfl,he⟩
    intro j
    apply SqPrGrid_member (m := s * Fintype.card D) (v := v j) (by positivity) hR.le
    calc
      _ = Fintype.card A * (Fintype.card D * SqPrSq (v j)) := by rw [← hd]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (hv.1 j) (Nat.cast_nonneg _)).trans hH) (Nat.cast_nonneg _)
  refine (SqPrProb_union_le U _ he
    (fun p _ => SqPrCodeWitness_bound hc hs hd hK hr T O p)).trans ?_
  have hu : (U.card : ℝ) ≤ Real.exp (Fintype.card J * (Fintype.card A * C)) := by
    rw [show U = Fintype.piFinset (fun _ : J => SqPrGrid A R) from rfl,
      Fintype.card_piFinset,prod_const,card_univ,Nat.cast_pow, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (SqPrGrid_count hR hC) _
  refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply le_of_eq
  congr 1
  ring

end
end





section
open Finset
open scoped Classical BigOperators

section

variable {A D W Ω : Type*} [Fintype A] [Fintype D]

def SqPrUGrid (i : W → D → A) (c : W → D → ℝ) (s r K H : ℝ)
    (n L : ℕ) (M : Finset (W → ℝ)) : Prop :=
  ∀ T : Finset W, n ≤ T.card → ∀ O : Fin L → W → ℝ, (∀ j, O j ∈ M) →
    ¬ SqPrWitness s r K H T (fun w j => O j w) i c

def SqPrU (i : W → D → A) (c : W → D → ℝ) (s r K H : ℝ)
    (n L : ℕ) : Prop :=
  ∀ T : Finset W, n ≤ T.card → ∀ (G : Finset A) (v : Fin L → A → ℝ),
    SqPrGram G v K → SqPrSmall G v s r → (∀ j, SqPrSq (v j) ≤ H) →
    (∀ j, ∑ w ∈ T, (s * SqPrEval (i w) (c w) (v j))^2 ≤ 10 * T.card) → False

lemma SqPrUGrid_zero {i : W → D → A} {c : W → D → ℝ} {s r K H : ℝ} {n L : ℕ}
    (hu : SqPrUGrid i c s r K H n L {fun _ => 0}) : SqPrU i c s r K H n L := by
  intro T hn G v hG hv hH he
  refine hu T hn (fun _ _ => 0) (fun _ => mem_singleton_self _) ⟨v,⟨hH,G,hG,hv⟩,?_⟩
  intro j
  simp only [zero_add]
  exact (he j).trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

lemma SqPrUGrid_offsets {i : W → D → A} {c : W → D → ℝ} {s r K H : ℝ} {n L : ℕ}
    {M : Finset (W → ℝ)} (hu : SqPrUGrid i c s r K H n L M)
    {T : Finset W} (hn : n ≤ T.card) {O : W → Fin L → ℝ}
    (hO : ∀ j, ∃ f ∈ M, ∀ w ∈ T, |f w - O w j| ≤ 1) {v : Fin L → A → ℝ}
    (hv : SqPrFeasible s r K H v) (he : SqPrEnergy i c s T O v 10) : False := by
  choose f hf hf' using hO
  refine hu T hn f hf ⟨v,hv,?_⟩
  intro j
  refine le_trans (sum_le_sum (g := fun w =>
    2 * (O w j + s * SqPrEval (i w) (c w) (v j))^2 + 2) ?_) ?_
  · intro w hw
    apply SqPr_mesh_sq
    rw [add_sub_add_right_eq_sub]
    exact hf' j w hw
  · rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    linarith [he j, Nat.cast_nonneg (α := ℝ) T.card]

lemma SqPrU_cost {L k N n d : ℕ} {C o : ℝ}
    (hN : (N:ℝ) ≤ Real.exp (L/8)) (hc : d * C + o ≤ n / 16) (hn : n ≤ k)
    {m : ℕ} (hm : (m:ℝ) ≤ Real.exp o) :
    ((N.choose k : ℝ) * (m:ℝ)^L) * Real.exp (L * (d*C - k/4)) ≤
      Real.exp (-(L * (n:ℝ))/16) := by
  have hN' : (N.choose k : ℝ) ≤ Real.exp (k*((L:ℝ)/8)) := by
    refine (Nat.cast_le.mpr (Nat.choose_le_pow N k)).trans ?_
    rw [Nat.cast_pow, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hN _
  have hm' : (m:ℝ)^L ≤ Real.exp (L*o) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hm _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hN' hm' (by positivity)
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg L)
  have h2 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn : (n:ℝ) ≤ k) (Nat.cast_nonneg L)
  linarith

variable [Fintype Ω] [Nonempty Ω] [Nonempty A] [Nonempty D] [DecidableEq D]
  [DecidableEq A] [Fintype W] [DecidableEq W]

theorem SqPr_uniform_grid_probability {c : Ω → ℝ} (hc : SqPrLaw c) {s r K H R C o : ℝ}
    {n L : ℕ} (hs : 0 < s) (hd : Fintype.card D * s^2 = (Fintype.card A : ℝ))
    (hK : 10000000 ≤ K) (hr : L * r ≤ 100)
    (hR : 0 < R) (hH : Fintype.card D * H ≤ R^2) (hC : 2*(1+R) ≤ Real.exp (C-1))
    (M : Finset (W → ℝ)) (hm : (M.card : ℝ) ≤ Real.exp o)
    (hN : (Fintype.card W : ℝ) ≤ Real.exp (L/8)) (hcost : Fintype.card A * C + o ≤ n/16) :
    SqPrProb (fun g : W → D → A × Ω =>
      ¬ SqPrUGrid (SqPrLetters g) (SqPrCoeffs c g) s r K H n L M) ≤
      (Fintype.card W + (1:ℝ)) * Real.exp (-(L * (n:ℝ))/16) := by
  let V := Fintype.piFinset (fun _ : Fin L => M)
  let U (k : ℕ) := (univ : Finset W).powersetCard k ×ˢ V
  let P (p : Finset W × (Fin L → W → ℝ)) (g : W → D → A × Ω) :=
    SqPrWitness s r K H p.1 (fun w j => p.2 j w) (SqPrLetters g) (SqPrCoeffs c g)
  let Q (k : ℕ) (g : W → D → A × Ω) := ∃ p ∈ U k, P p g
  have h1 (g : W → D → A × Ω) (h : ¬ SqPrUGrid (SqPrLetters g) (SqPrCoeffs c g) s r K H n L M) :
      ∃ k ∈ Icc n (Fintype.card W), Q k g := by
    unfold SqPrUGrid at h
    push Not at h
    obtain ⟨T,ht,O,ho,hw⟩ := h
    exact ⟨T.card,mem_Icc.mpr ⟨ht,card_le_univ _⟩,(T,O),
      mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,Fintype.mem_piFinset.mpr ho⟩,hw⟩
  have h2 (k : ℕ) (hk : k ∈ Icc n (Fintype.card W)) :
      SqPrProb (Q k) ≤ Real.exp (-(L * (n:ℝ))/16) := by
    have hu : ∀ p ∈ U k, SqPrProb (P p) ≤
        Real.exp (L * (Fintype.card A * C - k/4)) := by
      rintro ⟨T,O⟩ hp
      have ht : T.card = k := (mem_powersetCard.mp (mem_product.mp hp).1).2
      have h := SqPrWitness_bound hc hs hd hK (J := Fin L) (by rwa [Fintype.card_fin])
        hR hH hC T (fun w j => O j w)
      rw [Fintype.card_fin,ht] at h
      exact h
    refine (SqPrProb_union_le (U k) P (fun _ h => h) hu).trans ?_
    simp only [U,V,card_product,card_powersetCard,card_univ,Fintype.card_piFinset,
      prod_const,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
    exact SqPrU_cost hN hcost (mem_Icc.mp hk).1 hm
  refine (SqPrProb_union_le _ Q h1 h2).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [Nat.card_Icc]
  exact_mod_cast Nat.sub_le (Fintype.card W+1) n

theorem SqPr_uniform_probability {c : Ω → ℝ} (hc : SqPrLaw c) {s r K H R C : ℝ}
    {n L : ℕ} (hs : 0 < s) (hd : Fintype.card D * s^2 = (Fintype.card A : ℝ))
    (hK : 10000000 ≤ K) (hr : L * r ≤ 100)
    (hR : 0 < R) (hH : Fintype.card D * H ≤ R^2) (hC : 2*(1+R) ≤ Real.exp (C-1))
    (hN : (Fintype.card W : ℝ) ≤ Real.exp (L/8)) (hcost : Fintype.card A * C ≤ n/16) :
    SqPrProb (fun g : W → D → A × Ω =>
      ¬ SqPrU (SqPrLetters g) (SqPrCoeffs c g) s r K H n L) ≤
      (Fintype.card W + (1:ℝ)) * Real.exp (-(L * (n:ℝ))/16) := by
  have h := SqPr_uniform_grid_probability hc hs hd hK hr hR hH hC
    ({fun _ : W => (0:ℝ)} : Finset (W → ℝ)) (o := 0) (by simp)
    hN (n := n) (by rwa [add_zero])
  exact (SqPrProb_mono fun _ h' hu => h' (SqPrUGrid_zero hu)).trans h

end
end


section
open Finset

open scoped Classical RealInnerProductSpace

variable {ι J κ D I : Type*} [Fintype ι] [Fintype J] {R : κ → ι → ℤ}
    {M K s r C H : ℝ} {Z : ℕ}

noncomputable def SqAnDilation (M : ℝ) (x : SqAnKer R) : ι → ℝ :=
  fun i => M * x.val i

theorem SqAnDilation_sq (x : SqAnKer R) :
    SqPrSq (SqAnDilation M x) = M^2 * ‖x‖^2 := by
  rw [SqAnKer_norm]
  simp only [SqPrSq,SqAnDilation,mul_pow,← mul_sum]

theorem SqAnDilation_combo (v : J → SqAnKer R) (u : J → ℝ) (M : ℝ) (i : ι) :
    ∑ j, u j * SqAnDilation M (v j) i =
      SqAnDilation M (∑ j, u j • v j) i := by
  let p : SqAnKer R →ₗ[ℝ] ℝ := (EuclideanSpace.projₗ i).comp (SqAnKer R).subtype
  change (∑ j, u j * (M * p (v j))) = M * p (∑ j, u j • v j)
  rw [map_sum,mul_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_left_comm]

theorem SqAnDilation_gram {v : J → SqAnKer R} (hv : Orthonormal ℝ v)
    (hrob : SqAnRealRobust R Z C) (hC : 0 < C) (hM : K*C ≤ M^2)
    (T : Finset ι) (hT : T.card ≤ Z) :
    SqPrGram Tᶜ (fun j => SqAnDilation M (v j)) K := by
  intro u
  let y := ∑ j, u j • v j
  have he : ‖y‖^2 = SqPrSq u := by
    unfold y SqPrSq
    rw [← real_inner_self_eq_norm_sq, hv.inner_sum]
    simp [pow_two]
  have hrel (j : κ) : SqAnDot (R j) (SqAnDilation M y) = 0 := by
    change SqAnDot (R j) (M • fun i => y.val i) = 0
    rw [SqAnDot_scale, SqAnKer_zero, mul_zero]
  have hh := hrob _ hrel T hT
  change SqPrSq (SqAnDilation M y) ≤ _ at hh
  rw [SqAnDilation_sq, he] at hh
  simp_rw [SqAnDilation_combo]
  apply le_of_mul_le_mul_left _ hC
  refine le_trans ?_ hh
  rw [← mul_assoc, mul_comm C K]
  exact mul_le_mul_of_nonneg_right hM (SqPrSq_nonneg _)

theorem SqAnDilation_delete {v : J → SqAnKer R} (hv : Orthonormal ℝ v)
    (hr : 0 < r)
    (hZ : (Fintype.card J:ℝ)*(s^2*M^2) ≤ Z*r^2) :
    ∃ T : Finset ι, T.card ≤ Z ∧ SqPrSmall Tᶜ (fun j => SqAnDilation M (v j)) s r := by
  let bad (i : ι) := ∃ j, r < |s * SqAnDilation M (v j) i|
  let T := univ.filter bad
  refine ⟨T,?_,?_⟩
  · have hh (i : ι) (hi : i ∈ T) :
        r^2 ≤ ∑ j, s^2 * (SqAnDilation M (v j) i)^2 := by
      obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
      refine le_trans ?_ (single_le_sum (f:=fun j => s^2 * (SqAnDilation M (v j) i)^2)
        (fun _ _ => by positivity) (mem_univ j))
      rw [← mul_pow]
      exact sq_le_sq.mpr (by rw [abs_of_pos hr]; exact hj.le)
    have hsum := sum_le_sum hh
    rw [sum_const, nsmul_eq_mul] at hsum
    have hu := sum_le_sum_of_subset_of_nonneg
      (f:=fun i => ∑ j, s^2 * (SqAnDilation M (v j) i)^2)
      (subset_univ T) (fun _ _ _ => sum_nonneg (fun _ _ => by positivity))
    rw [sum_comm (s:=univ)] at hu
    have he (j : J) :
        ∑ i, s^2 * (SqAnDilation M (v j) i)^2 = s^2*M^2 := by
      rw [← mul_sum]
      change s^2 * SqPrSq (SqAnDilation M (v j)) = _
      rw [SqAnDilation_sq, hv.1 j, one_pow, mul_one]
    simp_rw [he] at hu
    rw [sum_const,nsmul_eq_mul,card_univ] at hu
    exact_mod_cast le_of_mul_le_mul_right (hsum.trans (hu.trans hZ)) (sq_pos_of_pos hr)
  · intro i hi j
    exact le_of_not_gt (fun h => (mem_compl.mp hi)
      (mem_filter.mpr ⟨mem_univ _,j,h⟩))

variable [Fintype D]

omit [Fintype J] in
theorem SqAnMain_spectral {i : I → D → ι} {c : I → D → ℝ} {n L : ℕ}
    (hu : SqPrU i c s r K H n L)
    (hrob : SqAnRealRobust R Z C) (hC : 0 < C)
    (hM : K*C ≤ M^2) (hH : M^2 ≤ H) (hr : 0 < r)
    (hZ : (L:ℝ)*(s^2*M^2) ≤ Z*r^2)
    {T : Finset I} (ht : n ≤ T.card) {b : ℝ} (hb : M^2*b ≤ 10*T.card)
    (v : Fin L → SqAnKer R) (hv : Orthonormal ℝ v) :
    ∃ j, b ≤ ∑ w ∈ T, (s * SqPrEval (i w) (c w) (fun a => (v j).val a))^2 := by
  by_contra! h
  obtain ⟨S,hS,he⟩ := SqAnDilation_delete hv hr
    (by simpa only [Fintype.card_fin] using hZ :
      (Fintype.card (Fin L):ℝ)*(s^2*M^2) ≤ Z*r^2)
  apply hu T ht Sᶜ (fun j => SqAnDilation M (v j)) (SqAnDilation_gram hv hrob hC hM S hS) he
  · intro j
    rw [SqAnDilation_sq, hv.1 j, one_pow, mul_one]
    exact hH
  · intro j
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h j).le (sq_nonneg M)).trans hb)
    rw [mul_sum]
    apply sum_le_sum
    intro w _
    rw [← mul_pow]
    unfold SqAnDilation
    rw [SqPrEval_scale, mul_left_comm s M]

end


section
open Finset

open scoped Classical RealInnerProductSpace

variable {ι κ D I Γ : Type*} [Fintype ι] [Fintype D] [AddCommGroup Γ]
    {R : κ → ι → ℤ} {s L K M C H r t : ℝ} {Z n k B : ℕ} {b : ι → ℝ}
    {v : ι → Γ} {e g : Γ} {z : I → ℤ}
    {A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}
    {W : I → D → SqMdDraw ι B} {T : Finset I}

noncomputable def SqAnMainLinear (i : I → D → ι) (c : I → D → ℝ) (s : ℝ)
    (R : κ → ι → ℤ) : SqAnKer R →ₗ[ℝ] (I → ℝ) where
  toFun x w := s * SqPrEval (i w) (c w) (fun a => x.val a)
  map_add' x y := by
    funext w
    change s * SqPrEval (i w) (c w) (fun a => x.val a + y.val a) = _ + _
    rw [SqPrEval_add, mul_add]
  map_smul' t x := by
    funext w
    change s * SqPrEval (i w) (c w) (fun a => t * x.val a) = t * _
    rw [SqPrEval_scale, mul_left_comm]

theorem SqAnDigit_cast (a : Fin B × Fin B) (hB : 0 < (B:ℝ)) :
    (SqMdEps a : ℝ) = B*SqPrDifference a := by
  simp only [SqMdEps, Int.cast_sub,Int.cast_natCast, SqPrDifference,SqPrUniform]
  field_simp

theorem SqAnWord_real (hB : 0 < (B:ℝ)) (w : D → SqMdDraw ι B) (x : ι → ℝ) :
    SqAnDot (SqAnWord w) x =
      B*SqPrEval (fun j => (w j).1) (fun j => SqPrDifference (w j).2) x := by
  rw [SqAnWord_eval, SqMdEval, SqPrEval, mul_sum]
  exact sum_congr rfl fun _ _ => by rw [zsmul_eq_mul, SqAnDigit_cast _ hB, mul_assoc]

theorem SqAnModel_normalized (h : SqAnModel R b v e g A (s/B) L)
    (hB : 0 < (B:ℝ)) (W : I → D → SqMdDraw ι B) (z : I → ℤ)
    (p : SqAnSpace R) (i : I) :
    A p (SqAnRows v e g (SqAnWord ∘ W) z i) =
      SqAnMainLinear (SqPrLetters W) (SqPrCoeffs SqPrDifference W) s R p.fst i +
      ((z i:ℝ)+SqAnDot (SqAnWord (W i)) b)/L * p.snd 0 + p.snd 1 := by
  rw [SqAnModel_row h, Function.comp_apply, SqAnWord_real hB,
    ← mul_assoc, div_mul_cancel₀ _ hB.ne']
  rfl



theorem SqAnCoercive_extend {F : SqAnKer R →ₗ[ℝ] (I → ℝ)}
    {G : SqAnSpace R →ₗ[ℝ] (I → ℝ)}
    (h : SqTgCoercive F T t k) (hg : ∀ p : SqAnSpace R, p.snd = 0 → G p = F p.fst) :
    SqTgCoercive G T t (k+2) := by
  obtain ⟨J,inst,hJ,P,hp⟩ := h
  let Q : SqAnSpace R →ₗ[ℝ] ((J ⊕ Fin 2) → ℝ) := {
    toFun p := Sum.elim (P p.fst) (fun j => p.snd j)
    map_add' p q := by ext j; cases j <;> simp
    map_smul' t p := by ext j; cases j <;> simp
  }
  refine ⟨J ⊕ Fin 2,inferInstance,?_,Q,?_⟩
  · simpa only [Fintype.card_sum,Fintype.card_fin] using Nat.add_le_add_right hJ 2
  intro p hq
  have hf : P p.fst = 0 := funext (fun j => congrFun hq (Sum.inl j))
  have hz : p.snd = 0 := by
    ext j
    exact congrFun hq (Sum.inr j)
  rw [hg _ hz, WithLp.prod_norm_sq_eq_of_L2, hz, norm_zero]
  simpa using hp _ hf




theorem SqAnModel_spectral (h : SqAnModel R b v e g A (s/B) L)
    (hB : 0 < (B:ℝ))
    (hu : SqPrU (SqPrLetters W) (SqPrCoeffs SqPrDifference W) s r K H n (k+1))
    (hrob : SqAnRealRobust R Z C) (hC : 0 < C)
    (hM : K*C ≤ M^2) (hH : M^2 ≤ H) (hr : 0 < r)
    (hZ : ((k+1:ℕ):ℝ)*(s^2*M^2) ≤ Z*r^2)
    (ht : n ≤ T.card) (hb : M^2*t ≤ 10*T.card) :
    SqTgCoercive (SqTgEval A (SqAnRows v e g (SqAnWord ∘ W) z)) T t (k+2) := by
  let F := SqAnMainLinear (SqPrLetters W) (SqPrCoeffs SqPrDifference W) s R
  apply SqAnCoercive_extend (F:=F)
  · apply SqTgCoercive_of_tuple
    exact SqAnMain_spectral hu hrob hC hM hH hr hZ ht hb
  intro p hp
  funext i
  rw [SqTgEval_apply, SqAnModel_normalized h hB, hp]
  simp [F]

end


section
open Finset

open scoped Classical BigOperators

variable {ι W D : Type*} [Fintype ι] [Fintype D]
    {i : W → D → ι} {c : W → D → ℝ} {S : Finset W} {h B : ℕ}
    {x : ι → ℝ} {u δ G : ℝ}

noncomputable def SqAnFlatConstant (δ : ℝ) : ℝ := 4*SqAnFlatEnergy/δ^2

theorem SqAnFlatConstant_pos (hd : 0 < δ) : 0 < SqAnFlatConstant δ := by
  unfold SqAnFlatConstant
  have he := SqAnFlatEnergy_pos
  positivity

theorem SqAnFlatEvent_positive (hf : SqAnFlatEvent h i c) (hc : ∀ w j, |c w j| ≤ 1)
    (hh : 1 ≤ h) (hq : 2*(h:ℝ)^4 ≤ Fintype.card D)
    (hu : 0 ≤ u) (hx : ∀ a, |x a| ≤ u) (hu' : h*u ≤ δ/2) (hd : 0 < δ)
    (hG : SqAnFlatConstant δ * Fintype.card D * SqPrSq x < (↑(Fintype.card ι / h):ℝ))
    (hp : ∀ w ∈ S, δ ≤ SqPrEval (i w) (c w) x) :
    (S.card:ℝ) ≤ SqAnFlatConstant δ * Fintype.card D * SqPrSq x := by
  let m := Fintype.card ι / h
  have hz : 0 ≤ SqAnFlatConstant δ * Fintype.card D * SqPrSq x :=
    mul_nonneg (mul_nonneg (SqAnFlatConstant_pos hd).le (Nat.cast_nonneg _)) (SqPrSq_nonneg x)
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    intro he
    change _ < (m:ℝ) at hG
    rw [he,Nat.cast_zero] at hG
    linarith)
  have hs : S.card < m := by
    by_contra! h
    obtain ⟨T,ht,he⟩ := exists_subset_card_eq h
    have hl := SqAnFlatMass hf hc hh hq (by rw [he];exact hm)
      (by rw [he];exact Nat.div_mul_le_self _ _) hu hx hu' hd
      (S:=T) (fun w hw => hp w (ht hw))
    rw [he] at hl
    exact hG.not_ge hl
  by_cases he : S.card = 0
  · rw [he,Nat.cast_zero]; exact hz
  exact SqAnFlatMass hf hc hh hq (by omega) ((Nat.le_div_iff_mul_le hh).mp hs.le)
    hu hx hu' hd hp

theorem SqAnFlatEvent_both (hf : SqAnFlatEvent h i c) (hc : ∀ w j, |c w j| ≤ 1)
    (hh : 1 ≤ h) (hq : 2*(h:ℝ)^4 ≤ Fintype.card D)
    (hu : 0 ≤ u) (hx : ∀ a, |x a| ≤ u) (hu' : h*u ≤ δ/2) (hd : 0 < δ)
    (hG : SqAnFlatConstant δ * Fintype.card D * SqPrSq x < (↑(Fintype.card ι / h):ℝ))
    (T : Finset W) :
    ∑ w ∈ T, SqAnInd (δ ≤ |SqPrEval (i w) (c w) x|) ≤
      2 * (SqAnFlatConstant δ * Fintype.card D * SqPrSq x) := by
  let f (w : W) := SqPrEval (i w) (c w) x
  have hpos : ↑(T.filter (fun w => δ ≤ f w)).card ≤
      SqAnFlatConstant δ * Fintype.card D * SqPrSq x :=
    SqAnFlatEvent_positive hf hc hh hq hu hx hu' hd hG (fun _ hw => (mem_filter.mp hw).2)
  have hx' : ∀ a, |(-1:ℝ)*x a| ≤ u := fun a => by simpa using hx a
  have hG' : SqAnFlatConstant δ * Fintype.card D * SqPrSq (fun a => (-1:ℝ)*x a) <
      (↑(Fintype.card ι / h):ℝ) := by simpa [SqPrSq] using hG
  have hneg : ↑(T.filter (fun w => δ ≤ - f w)).card ≤
      SqAnFlatConstant δ * Fintype.card D * SqPrSq x := by
    have hh' := SqAnFlatEvent_positive hf hc hh hq hu hx' hu' hd hG'
      (S:=T.filter (fun w => δ ≤ - f w)) (fun w hw => by
        rw [SqPrEval_scale,neg_one_mul]; exact (mem_filter.mp hw).2)
    simpa [SqPrSq] using hh'
  rw [two_mul]
  refine le_trans ?_ (add_le_add hpos hneg)
  rw [← SqAnSum_ind,← SqAnSum_ind,← sum_add_distrib]
  exact sum_le_sum fun w _ => (SqAnInd_mono (fun he => le_abs.mp he)).trans (SqAnInd_or _ _)

noncomputable def SqAnFlatRawCost (q B : ℕ) (δ : ℝ) : ℝ :=
  2 * SqAnFlatConstant δ * q * (B:ℝ)^2

theorem SqAnFlatEvent_flat (g : W → D → SqMdDraw ι B)
    (hf : SqAnFlatEvent h (SqPrLetters g) (SqPrCoeffs SqPrDifference g))
    (hB : 0 < (B:ℝ)) (hh : 1 ≤ h) (hq : 2*(h:ℝ)^4 ≤ Fintype.card D)
    (hu : 0 ≤ u) (hu' : h*(B*u) ≤ δ/2) (hd : 0 < δ)
    (hG : SqAnFlatConstant δ * Fintype.card D * ((B:ℝ)^2*G) < (↑(Fintype.card ι / h):ℝ))
    (T : Finset W) :
    SqAnFlat (SqAnWord ∘ g) T u G δ (SqAnFlatRawCost (Fintype.card D) B δ) := by
  intro x hx hx'
  have he (w : W) : SqAnDot ((SqAnWord ∘ g) w) x =
      SqPrEval (SqPrLetters g w) (SqPrCoeffs SqPrDifference g w) (fun a => (B:ℝ)*x a) := by
    rw [Function.comp_apply,SqAnWord_real hB,SqPrEval_scale]; rfl
  have hxB (a : ι) : |(B:ℝ)*x a| ≤ B*u := by
    rw [abs_mul,abs_of_pos hB]
    exact mul_le_mul_of_nonneg_left (hx a) hB.le
  have hG' : SqAnFlatConstant δ * Fintype.card D * SqPrSq (fun a => (B:ℝ)*x a) <
      (↑(Fintype.card ι / h):ℝ) := by
    rw [SqPrSq_scale]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hx' (sq_nonneg _))
      (mul_nonneg (SqAnFlatConstant_pos hd).le (Nat.cast_nonneg _))) hG
  simp_rw [he]
  refine (SqAnFlatEvent_both hf (fun w j => SqPrDifference_bound _) hh hq
    (by positivity) hxB hu' hd hG' T).trans ?_
  rw [SqPrSq_scale,SqAnFlatRawCost,SqPrSq]
  exact le_of_eq (by ring)


end


section
open Finset

open scoped Classical BigOperators

theorem SqAnFlatError_le {d N h : ℕ} (hh : 1 ≤ h) (hh' : h ≤ d)
    (hd : (d:ℝ) ≤ Real.exp h) (hN : (N:ℝ) ≤ Real.exp h) :
    SqAnFlatError d N h ≤ 2*Real.exp (-(h:ℝ)) := by
  have hh₁ : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hh₂ : (h:ℝ) ≤ d := by exact_mod_cast hh'
  have he : (h:ℝ)+2 ≤ Real.exp (2*h) := by linarith [Real.add_one_le_exp (2*h)]
  rw [SqAnFlatError,two_mul]
  apply add_le_add
  · have hm := mul_le_mul hd hN (Nat.cast_nonneg _) (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul hm he (by positivity) (by positivity)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith
  refine (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

variable {ι W D : Type*} [Fintype W] [DecidableEq W] [Fintype ι] [Nonempty ι]
    [Fintype D] [DecidableEq D] [Nonempty D] {h B : ℕ}



def SqAnFlatAll (h : ℕ) (g : W → D → SqMdDraw ι B) : Prop :=
  ∀ (T : Finset W) (u G δ : ℝ), 0 ≤ u → h*(B*u) ≤ δ/2 → 0 < δ →
    SqAnFlatConstant δ * Fintype.card D * ((B:ℝ)^2*G) < (↑(Fintype.card ι / h):ℝ) →
    SqAnFlat (SqAnWord ∘ g) T u G δ (SqAnFlatRawCost (Fintype.card D) B δ)



theorem SqAnFlat_probability (hB : 0 < (B:ℝ))
    (hh : 1 ≤ h) (hh' : h ≤ Fintype.card ι) (hq : 2*(h:ℝ)^4 ≤ Fintype.card D)
    (hd : (Fintype.card ι:ℝ) ≤ Real.exp h) (hN : (Fintype.card W:ℝ) ≤ Real.exp h) :
    SqAnProb (fun g : W → D → SqMdDraw ι B => ¬ SqAnFlatAll h g) ≤
      2*Real.exp (-(h:ℝ)) := by
  have : NeZero B := ⟨by exact_mod_cast hB.ne'⟩
  refine le_trans ?_ ((SqAnFlatEvent_bound (D:=D) (SqAnSubgaussian_digit B) hd hN).trans
    (SqAnFlatError_le hh hh' hd hN))
  apply SqPrProb_mono
  intro g hbad hf
  exact hbad (fun T _ _ _ hu hu' hδ hG =>
    SqAnFlatEvent_flat g hf hB hh hq hu hu' hδ hG T)


end


section
open Finset

open scoped Classical BigOperators

variable {ι I D J Ω Y A : Type*} [Fintype I] [DecidableEq I]

theorem SqAnProb_pi_pair [Fintype Ω] [Fintype Y] (p : (I → Ω × Y) → Prop) :
    SqAnProb p = 𝔼 x : I → Ω, 𝔼 y : I → Y, SqAnInd (p (fun i => (x i,y i))) := by
  let f (z : (I → Ω) × (I → Y)) := SqAnInd (p (fun i => (z.1 i,z.2 i)))
  rw [← SqPrExpect_pair f]
  exact Fintype.expect_equiv (Equiv.arrowProdEquivProdArrow I (fun _ => Ω) (fun _ => Y))
    _ f (fun _ => rfl)

theorem SqAnProb_fst [Fintype Ω] [Fintype Y] [Nonempty Y] (p : (I → Ω) → Prop) :
    SqAnProb (fun x : I → Ω × Y => p (fun i => (x i).1)) = SqAnProb p := by
  rw [SqAnProb_pi_pair,SqAnProb]
  simp only [Fintype.expect_const]

theorem SqAnProb_snd [Fintype Ω] [Fintype Y] [Nonempty Ω] (p : (I → Y) → Prop) :
    SqAnProb (fun x : I → Ω × Y => p (fun i => (x i).2)) = SqAnProb p := by
  rw [SqAnProb_pi_pair,SqAnProb]
  simp only [Fintype.expect_const]

theorem SqAnProb_and [Fintype Ω] (p q : Ω → Prop) :
    SqAnProb (fun x => ¬(p x ∧ q x)) ≤
      SqAnProb (fun x => ¬ p x) + SqAnProb (fun x => ¬ q x) := by
  refine le_trans ?_ (SqPrProb_or (fun x => ¬ p x) (fun x => ¬ q x))
  exact SqAnProb_mono (fun x => not_and_or.mp)

variable [Fintype ι] [Nonempty ι] [Fintype D] [Nonempty D]
    [Fintype J] [Nonempty J] {B h n M V : ℕ} {a₀ H : ℝ} {Q : ℕ → ℕ} {R : ℕ → ℝ}
    {z : J → ℤ} {mask : ℕ → J → Prop}

def SqAnObserved (n h : ℕ) (z : J → ℤ) (mask : ℕ → J → Prop) (Q : ℕ → ℕ)
    (R : ℕ → ℝ) (V M : ℕ) (a₀ : ℝ) (x : I → SqAnPop ι D J B) : Prop :=
  SqAnCoarseAll z n h x ∧ SqAnChainGood z mask Q R V M h a₀ (fun i => (x i).2)

structure SqAnEntropy (d q B n h : ℕ) (z : J → ℤ) (Q : ℕ → ℕ)
    (R : ℕ → ℝ) (V M : ℕ) (a₀ H : ℝ) : Prop where
  stagger : SqAnStagger Q R V H
  main : d*(11+Real.log (q*(B:ℝ))) + 21 + Real.log (2*R 0) ≤ (n:ℝ)/200
  scalar : 200*(40+H*M)+2 ≤ a₀/2
  levels : (V:ℝ) ≤ Real.exp h
  bound : ∀ i, ‖z i‖ ≤ 2*R 0

theorem SqAnObserved_probability (hB : 2 ≤ B) (hh : 1 ≤ h) (hn : 2 ≤ n)
    (hN : (Fintype.card I:ℝ) ≤ Real.exp h)
    (hc : SqAnEntropy (Fintype.card ι) (Fintype.card D) B n h z Q R V M a₀ H)
    (mask : ℕ → J → Prop) :
    SqAnProb (fun x : I → SqAnPop ι D J B => ¬ SqAnObserved n h z mask Q R V M a₀ x) ≤
      2 * Real.exp (-(4*h)) := by
  have : NeZero B := ⟨by omega⟩
  have hp := SqAnCoarse_probability (ι:=ι) (D:=D) hB hh hn hN z
    (SqAnStagger_one hc.stagger (Nat.zero_le V)) hc.bound hc.main
  have hq := SqAnChain_probability (mask:=mask) hc.stagger hh hc.scalar hN hc.levels
    (fun _ _ i _ => hc.bound i)
  rw [two_mul]
  refine (SqAnProb_and (SqAnCoarseAll z n h) (fun x : I → SqAnPop ι D J B =>
    SqAnChainGood z mask Q R V M h a₀ (fun i => (x i).2))).trans ?_
  refine add_le_add (hp.trans (Real.exp_le_exp.mpr ?_)) ?_
  · linarith [Nat.cast_nonneg (α:=ℝ) h]
  rw [SqAnProb_snd (fun x : I → J => ¬ SqAnChainGood z mask Q R V M h a₀ x)]
  exact hq



theorem SqAnJoint_probability [Fintype A] (hB : 2 ≤ B) (hh : 1 ≤ h) (hn : 2 ≤ n)
    (hN : (Fintype.card I:ℝ) ≤ Real.exp h) (ha : (Fintype.card A:ℝ) ≤ Real.exp h)
    (hd : (Fintype.card ι:ℝ) ≤ Real.exp h) (hh' : h ≤ Fintype.card ι)
    (hq : 2*(h:ℝ)^4 ≤ Fintype.card D)
    {z : A → J → ℤ} {Q : A → ℕ → ℕ} {R : A → ℕ → ℝ} {V : A → ℕ}
    (hc : ∀ a, SqAnEntropy (Fintype.card ι) (Fintype.card D) B n h
      (z a) (Q a) (R a) (V a) M a₀ H)
    (mask : A → ℕ → J → Prop) :
    SqAnProb (fun x : I → SqAnPop ι D J B =>
      ¬ (SqAnFlatAll h (fun i => (x i).1) ∧
        ∀ a, SqAnObserved n h (z a) (mask a) (Q a) (R a) (V a) M a₀ x)) ≤
      4 * Real.exp (-(h:ℝ)) := by
  let p (x : I → SqAnPop ι D J B) := SqAnFlatAll h (fun i => (x i).1)
  let q (a : A) (x : I → SqAnPop ι D J B) :=
    SqAnObserved n h (z a) (mask a) (Q a) (R a) (V a) M a₀ x
  have hf : SqAnProb (fun x => ¬ p x) ≤ 2*Real.exp (-(h:ℝ)) := by
    unfold p
    rw [SqAnProb_fst (fun x : I → D → SqMdDraw ι B => ¬ SqAnFlatAll h x)]
    exact SqAnFlat_probability (by exact_mod_cast (show 0 < B by omega)) hh hh' hq hd hN
  have hu := SqAnProb_union_le (fun a x => ¬ q a x)
    (fun a => SqAnObserved_probability hB hh hn hN (hc a) (mask a))
  refine (SqAnProb_and p (fun x => ∀ a, q a x)).trans ?_
  rw [show (4:ℝ) = 2+2 by norm_num,add_mul]
  refine add_le_add hf ?_
  simp only [not_forall]
  refine hu.trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [Nat.cast_nonneg (α:=ℝ) h]


end


section
open Finset

open scoped Classical BigOperators

variable {I : Type*} {T S U : Finset I} {w : I → ℕ} {a₀ : ℝ} {L V s : ℕ}

noncomputable def SqAnBefore (T : Finset I) (w : I → ℕ) (j : ℕ) :=
  T.filter (fun i => w i < j)

noncomputable def SqAnAfter (T : Finset I) (w : I → ℕ) (s : ℕ) :=
  T.filter (fun i => s ≤ w i)

def SqAnBand (w : I → ℕ) (s j : ℕ) (i : I) := s ≤ w i ∧ w i ≤ s+j

theorem SqAnBefore_split (T : Finset I) (w : I → ℕ) (s j : ℕ) :
    (SqAnBefore T w (s+j+1)).card =
      (SqAnBefore T w s).card + ((SqAnAfter T w s).filter (SqAnBand w s j)).card := by
  let W := SqAnBefore T w (s+j+1)
  have he : W.filter (fun i => w i < s) = SqAnBefore T w s := by
    ext i
    simp [W,SqAnBefore]
    omega
  have he' : W.filter (fun i => ¬ w i < s) =
      (SqAnAfter T w s).filter (SqAnBand w s j) := by
    ext i
    simp only [W,SqAnBefore,SqAnAfter,SqAnBand,mem_filter,not_lt,Nat.lt_succ_iff]
    tauto
  rw [← he,← he',card_filter_add_card_filter_not]

theorem SqAnBefore_compl (T : Finset I) (w : I → ℕ) (s : ℕ) :
    (SqAnBefore T w s).card + (SqAnAfter T w s).card = T.card := by
  simpa [SqAnBefore,SqAnAfter] using card_filter_add_card_filter_not (s:=T) (fun i => w i < s)

theorem SqAnTrim_choose (hw : ∀ i ∈ T, w i < L) (ha : 0 ≤ a₀)
    (ht : 2*L*a₀ < (T.card:ℝ)) :
    ∃ s < L, (SqAnBefore T w s).card ≤ 2*(L:ℝ)*a₀ ∧
      ∀ j, s+j+1 ≤ L →
        2*((j:ℝ)+1)*a₀ ≤ ((SqAnAfter T w s).filter (SqAnBand w s j)).card := by
  let f (s : ℕ) := ((SqAnBefore T w s).card:ℝ) - 2*s*a₀
  obtain ⟨s,hs,hmin⟩ := (range (L+1)).exists_min_image f
    ⟨0,mem_range.mpr (by omega)⟩
  have hs' : s ≤ L := Nat.le_of_lt_succ (mem_range.mp hs)
  have h₀ : f 0 = 0 := by simp [f,SqAnBefore]
  have h₁ := (hmin 0 (mem_range.mpr (by omega))).trans h₀.le
  have h₂ : (SqAnBefore T w s).card ≤ 2*(L:ℝ)*a₀ := by
    unfold f at h₁
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs') ha]
  have hs'' : s < L := by
    by_contra! h
    have he : SqAnBefore T w s = T := filter_eq_self.mpr fun i hi => (hw i hi).trans_le h
    rw [he] at h₂
    exact ht.not_ge h₂
  refine ⟨s,hs'',h₂,?_⟩
  intro j hj
  have h₃ := hmin (s+j+1) (mem_range.mpr (by omega))
  unfold f at h₃
  rw [SqAnBefore_split] at h₃
  push_cast at h₃
  linarith

theorem SqAnFilter_loss (hs : S ⊆ U) (p : I → Prop) :
    (U.filter p).card + S.card ≤ (S.filter p).card + U.card := by
  have hl := card_le_card (filter_subset_filter (fun i => ¬p i) hs)
  have h₁ := card_filter_add_card_filter_not (s:=U) p
  have h₂ := card_filter_add_card_filter_not (s:=S) p
  omega

theorem SqAnTrim_prefix (hw : ∀ i ∈ T, w i < L) (ha : 0 ≤ a₀)
    (hp : ∀ j, s+j+1 ≤ L →
      2*((j:ℝ)+1)*a₀ ≤ ((SqAnAfter T w s).filter (SqAnBand w s j)).card)
    (hs : S ⊆ SqAnAfter T w s)
    (hl : ((SqAnAfter T w s).card:ℝ) ≤ S.card + a₀)
    (hv : V*a₀ ≤ S.card) : SqAnPrefix S (SqAnBand w s) V a₀ := by
  intro j hj
  by_cases he : s+j+1 ≤ L
  · have hh := SqAnFilter_loss hs (SqAnBand w s j)
    have hh' : (((SqAnAfter T w s).filter (SqAnBand w s j)).card:ℝ) + S.card ≤
        (S.filter (SqAnBand w s j)).card + ((SqAnAfter T w s).card:ℝ) := by exact_mod_cast hh
    linarith [hp j he,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) ha]
  have he' : S.filter (SqAnBand w s j) = S := by
    refine filter_eq_self.mpr ?_
    intro i hi
    obtain ⟨hi',hw'⟩ := mem_filter.mp (hs hi)
    exact ⟨hw',by have := hw i hi'; omega⟩
  rw [he']
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j:ℝ)+1 ≤ V) ha).trans hv



theorem SqAnTrim (hw : ∀ i ∈ T, w i < L) (ha : 0 ≤ a₀)
    (ht : 2*L*a₀ < (T.card:ℝ)) :
    ∃ s < L, ∃ U ⊆ T, (∀ i ∈ U, s ≤ w i) ∧
      (T.card:ℝ) ≤ U.card + 2*L*a₀ ∧
      ∀ S ⊆ U, (U.card:ℝ) ≤ S.card + a₀ → ∀ V : ℕ, V*a₀ ≤ S.card →
        SqAnPrefix S (SqAnBand w s) V a₀ := by
  obtain ⟨s,hs,hb,hp⟩ := SqAnTrim_choose hw ha ht
  refine ⟨s,hs,SqAnAfter T w s,filter_subset _ _,fun _ hi => (mem_filter.mp hi).2,
    ?_,fun S hs hl V hv => SqAnTrim_prefix hw ha hp hs hl hv⟩
  rw [← SqAnBefore_compl T w s, Nat.cast_add]
  linarith


end


section
open Finset

open scoped Classical BigOperators

variable {Q R : ℕ → ℕ} {V s j : ℕ} {H : ℝ}

def SqAnSteps (Q : ℕ → ℕ) (s j : ℕ) := Q (s+j) / Q s
noncomputable def SqAnScales (Q R : ℕ → ℕ) (s j : ℕ) : ℝ := R (s+j) / (Q s:ℝ)

structure SqAnIntegerLevels (Q R : ℕ → ℕ) (V : ℕ) (H : ℝ) : Prop where
  stagger : SqAnStagger Q (fun j => (R j:ℝ)) V H
  exactStep : ∀ j, j ≤ V → Q j ∣ R j

theorem SqAnSteps_cast (hc : SqAnIntegerLevels Q R V H) (hj : s+j ≤ V) :
    (SqAnSteps Q s j:ℝ) = Q (s+j)/(Q s:ℝ) :=
  Nat.cast_div (SqAnStagger_dvd hc.stagger (by omega) hj)
    (by exact_mod_cast (hc.stagger.pos s (by omega)).ne')

theorem SqAnScales_cast (hc : SqAnIntegerLevels Q R V H) (hj : s+j ≤ V) :
    ((R (s+j)/Q s:ℕ):ℝ) = SqAnScales Q R s j :=
  Nat.cast_div ((SqAnStagger_dvd hc.stagger (by omega) hj).trans (hc.exactStep _ hj))
    (by exact_mod_cast (hc.stagger.pos s (by omega)).ne')

theorem SqAnNormalize_stagger (hc : SqAnIntegerLevels Q R V H) (hs : s ≤ V) :
    SqAnStagger (SqAnSteps Q s) (SqAnScales Q R s) (V-s) H := by
  have hp := hc.stagger.pos _ hs
  have hp' : 0 < (Q s:ℝ) := by exact_mod_cast hp
  constructor
  · simp [SqAnSteps,Nat.div_self hp]
  · intro j hj
    have h₁ := SqAnStagger_dvd hc.stagger (show s ≤ s+j by omega) (by omega)
    have h₂ := SqAnStagger_dvd hc.stagger (show s ≤ s+(j+1) by omega) (by omega)
    exact (Nat.div_dvd_div_iff_right h₁ h₂).mpr (hc.stagger.step _ (by omega))
  · intro j hj
    exact Nat.div_pos (Nat.le_of_dvd (hc.stagger.pos _ (by omega))
      (SqAnStagger_dvd hc.stagger (by omega) (by omega))) hp
  · intro j hj
    exact div_le_div_of_nonneg_right (hc.stagger.anti (s+j) (by omega)) hp'.le
  · rw [SqAnSteps_cast hc (by omega),SqAnScales,Nat.add_sub_of_le hs,hc.stagger.last]
  · exact hc.stagger.budget
  intro j hj
  rw [SqAnSteps_cast hc (by omega),SqAnSteps_cast hc (by omega),SqAnScales,SqAnScales]
  have hu := hc.stagger.jump (s+j) (by omega)
  field_simp
  exact hu

theorem SqAnScales_small (hc : SqAnIntegerLevels Q R V H) (hs : s ≤ V) :
    SqAnScales Q R s 0 ≤ R 0 := by
  have hp : (1:ℝ) ≤ Q s := by exact_mod_cast hc.stagger.pos _ hs
  rw [SqAnScales,Nat.add_zero]
  exact (div_le_self (Nat.cast_nonneg _) hp).trans
    (SqAnStagger_anti (R:=fun j => (R j:ℝ)) hc.stagger (Nat.zero_le s) hs)



def SqAnLevelPower (V j : ℕ) := if j = V then 0 else V-j+1
def SqAnLevelScales (Q : ℕ → ℕ) (V D j : ℕ) := Q V * D^SqAnLevelPower V j

theorem SqAnLevelPower_step (hj : j < V) :
    SqAnLevelPower V (j+1) ≤ SqAnLevelPower V j ∧
    SqAnLevelPower V j ≤ SqAnLevelPower V (j+1)+2 := by
  unfold SqAnLevelPower
  split_ifs <;> omega


end


section
open Finset

open scoped Classical BigOperators

variable {J : Type*} {Q R : ℕ → ℕ} {v : J → ℕ}
    {s j V h : ℕ} {H : ℝ}


abbrev SqAnDigits (Q R : ℕ → ℕ) (v : J → ℕ) (i : J) := R (v i)/Q (v i)+1
abbrev SqAnLevelDraw (Q R : ℕ → ℕ) (v : J → ℕ) := J × (∀ i, Fin (SqAnDigits Q R v i))

def SqAnRawScalar (Q R : ℕ → ℕ) (v : J → ℕ) (w : SqAnLevelDraw Q R v) : ℤ :=
  SqAnProgression (SqAnDigits Q R v) (Q ∘ v) (fun i => (R (v i):ℤ)) w

def SqAnDivided (Q : ℕ → ℕ) (s i : ℕ) := if s ≤ i then Q i / Q s else 0
def SqAnOrigin (Q R : ℕ → ℕ) (s i : ℕ) : ℤ := if s ≤ i then (R i / Q s:ℕ) else 0

def SqAnNormScalar (Q R : ℕ → ℕ) (v : J → ℕ) (s : ℕ) (w : SqAnLevelDraw Q R v) : ℤ :=
  SqAnProgression (SqAnDigits Q R v) (SqAnDivided Q s ∘ v) (SqAnOrigin Q R s ∘ v) w

def SqAnMask (Q R : ℕ → ℕ) (v : J → ℕ) (s j : ℕ) (w : SqAnLevelDraw Q R v) :=
  SqAnBand v s j w.1

theorem SqAnRawScalar_range (hc : SqAnIntegerLevels Q R V H)
    (w : SqAnLevelDraw Q R v) (hv : v w.1 ≤ V) :
    (R (v w.1):ℤ) ≤ SqAnRawScalar Q R v w ∧
    SqAnRawScalar Q R v w ≤ 2*(R (v w.1):ℤ) ∧ (Q (v w.1):ℤ) ∣ SqAnRawScalar Q R v w := by
  let i := v w.1
  have hh : (w.2 w.1).val ≤ R i/Q i := Nat.le_of_lt_succ (w.2 w.1).isLt
  have hd := hc.exactStep i hv
  have hu := (Nat.mul_le_mul_right (Q i) hh).trans (Nat.div_mul_le_self _ _)
  unfold SqAnRawScalar SqAnProgression
  simp only [Function.comp_apply,Nat.cast_mul]
  have hq : ((w.2 w.1).val:ℤ)*Q i ≤ R i := by exact_mod_cast hu
  have hd' : (Q i:ℤ) ∣ (R i:ℤ) := by exact_mod_cast hd
  exact ⟨le_add_of_nonneg_right (by positivity),by change (R i:ℤ)+_ ≤ 2*(R i:ℤ); linarith,
    dvd_add hd' (dvd_mul_left _ _)⟩

theorem SqAnNormScalar_mul (hc : SqAnIntegerLevels Q R V H) (w : SqAnLevelDraw Q R v)
    (hs : s ≤ v w.1) (hv : v w.1 ≤ V) :
    (Q s:ℤ)*SqAnNormScalar Q R v s w = SqAnRawScalar Q R v w := by
  have hd := SqAnStagger_dvd hc.stagger hs hv
  have he := hd.trans (hc.exactStep _ hv)
  simp only [SqAnNormScalar,SqAnRawScalar,SqAnProgression,Function.comp_apply,
    SqAnDivided,SqAnOrigin,ite_eq_left hs]
  rw [mul_add,← Nat.cast_mul,Nat.mul_div_cancel' he,← Nat.cast_mul,
    mul_left_comm (Q s),Nat.mul_div_cancel' hd]

theorem SqAnNormScalar_skipped (w : SqAnLevelDraw Q R v) (hs : v w.1 < s) :
    SqAnNormScalar Q R v s w = 0 := by
  simp [SqAnNormScalar,SqAnProgression,SqAnOrigin,SqAnDivided,not_le.mpr hs]

theorem SqAnNormScalar_bound (hc : SqAnIntegerLevels Q R V H) (hs : s ≤ V)
    (hv : ∀ i, v i ≤ V) (w : SqAnLevelDraw Q R v) :
    ‖SqAnNormScalar Q R v s w‖ ≤ 2*SqAnScales Q R s 0 := by
  by_cases he : s ≤ v w.1
  · have hq : 0 < (Q s:ℝ) := by exact_mod_cast hc.stagger.pos _ hs
    have hm := SqAnNormScalar_mul hc w he (hv _)
    have hm' := congrArg (fun z : ℤ => (z:ℝ)) hm
    simp only [Int.cast_mul,Int.cast_natCast] at hm'
    obtain ⟨hl,hu,_⟩ := SqAnRawScalar_range hc w (hv _)
    have h₁ : (0:ℝ) ≤ SqAnRawScalar Q R v w :=
      by exact_mod_cast (show (0:ℤ) ≤ SqAnRawScalar Q R v w by omega)
    have h₂ : (SqAnRawScalar Q R v w:ℝ) ≤ 2*(R (v w.1):ℝ) := by exact_mod_cast hu
    have h₃ : (R (v w.1):ℝ) ≤ R s := SqAnStagger_anti (R:=fun j => (R j:ℝ)) hc.stagger he (hv _)
    rw [Int.norm_eq_abs,SqAnScales,Nat.add_zero,← mul_div_assoc,le_div_iff₀' hq,
      ← abs_of_pos hq,← abs_mul,hm',abs_of_nonneg h₁]
    linarith
  rw [SqAnNormScalar_skipped w (lt_of_not_ge he),norm_zero]
  have hp := SqAnStagger_pos (SqAnNormalize_stagger hc hs) (Nat.zero_le _)
  positivity


end


section
open Finset

open scoped Classical BigOperators

variable {J : Type*} {Q R : ℕ → ℕ} {v : J → ℕ}
    {s j V h : ℕ} {H : ℝ}

theorem SqAnLevel_dvd (hc : SqAnIntegerLevels Q R V H) (hj : s+j ≤ V)
    {i : J} (hi : SqAnBand v s j i) :
    SqAnDivided Q s (v i) ∣ SqAnSteps Q s j := by
  have hd := SqAnStagger_dvd hc.stagger hi.1 (hi.2.trans hj)
  have he := SqAnStagger_dvd hc.stagger (show s ≤ s+j by omega) hj
  rw [SqAnDivided,ite_eq_left hi.1,SqAnSteps]
  exact (Nat.div_dvd_div_iff_right hd he).mpr (SqAnStagger_dvd hc.stagger hi.2 hj)

theorem SqAnLevel_pos (hc : SqAnIntegerLevels Q R V H) (hj : s+j ≤ V)
    {i : J} (hi : SqAnBand v s j i) :
    0 < SqAnDivided Q s (v i) := by
  have hd := SqAnStagger_dvd hc.stagger hi.1 (hi.2.trans hj)
  rw [SqAnDivided,ite_eq_left hi.1]
  exact Nat.div_pos (Nat.le_of_dvd (hc.stagger.pos _ (hi.2.trans hj)) hd)
    (hc.stagger.pos _ (hi.1.trans (hi.2.trans hj)))

theorem SqAnLevel_length (hc : SqAnIntegerLevels Q R V H) (hj : s+j ≤ V)
    {i : J} (hi : SqAnBand v s j i) :
    SqAnScales Q R s j ≤ (SqAnDigits Q R v i:ℝ) * SqAnDivided Q s (v i) := by
  have hd := SqAnStagger_dvd hc.stagger hi.1 (hi.2.trans hj)
  have hp := hc.stagger.pos _ (hi.1.trans (hi.2.trans hj))
  have he : (R (s+j):ℝ) ≤ R (v i) :=
    SqAnStagger_anti (R:=fun j => (R j:ℝ)) hc.stagger hi.2 hj
  have hh : R (v i) ≤ SqAnDigits Q R v i * Q (v i) := by
    unfold SqAnDigits
    rw [add_mul,Nat.div_mul_cancel (hc.exactStep _ (hi.2.trans hj)),one_mul]
    omega
  rw [SqAnDivided,ite_eq_left hi.1,Nat.cast_div hd (by exact_mod_cast hp.ne' : (Q s:ℝ) ≠ 0),
    SqAnScales,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (he.trans (by exact_mod_cast hh)) (Nat.cast_nonneg _)

variable [Fintype J] [Nonempty J] [DecidableEq J]

theorem SqAnLevel_progressions (hc : SqAnIntegerLevels Q R V H)
    (hs : s ≤ V) (v : J → ℕ) (h : ℕ) :
    SqAnProgressions (SqAnNormScalar Q R v s) (SqAnMask Q R v s)
      (SqAnSteps Q s) (SqAnScales Q R s) (V-s) h := by
  intro j hj
  let L := SqAnScales Q R s j / SqAnSteps Q s j
  have hj' : s+j ≤ V := by omega
  have hq : 0 < (SqAnSteps Q s j:ℝ) :=
    by exact_mod_cast (SqAnNormalize_stagger hc hs).pos _ hj.le
  have hr := SqAnStagger_pos (SqAnNormalize_stagger hc hs) hj.le
  have he : SqAnRadius (SqAnSteps Q s) (SqAnScales Q R s) j = L⁻¹ := by
    unfold SqAnRadius L; rw [inv_div]
  rw [he]
  refine SqAnProgression_bound (SqAnDigits Q R v) (SqAnDivided Q s ∘ v)
    (SqAnOrigin Q R s ∘ v) (SqAnBand v s j) (div_pos hr hq)
    (Real.exp_pos _).le (SqAnJumpGap_corr h)
    (fun _ hi => SqAnLevel_dvd hc hj' hi)
    (fun _ hi => SqAnLevel_pos hc hj' hi) ?_
  intro i hi
  rw [div_mul_cancel₀ _ hq.ne']
  exact SqAnLevel_length hc hj' hi


end


section
open Finset

open scoped Classical BigOperators

variable {Q : ℕ → ℕ} {V D s : ℕ} {G H : ℝ}

theorem SqAnLevelScales_jump {j : ℕ} (hj : j < V) (hD : 1 ≤ D) :
    SqAnLevelScales Q V D (j+1) ≤ SqAnLevelScales Q V D j ∧
    SqAnLevelScales Q V D j ≤ D^2 * SqAnLevelScales Q V D (j+1) := by
  obtain ⟨hl,hu⟩ := SqAnLevelPower_step hj
  unfold SqAnLevelScales
  refine ⟨Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD hl),?_⟩
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD hu)).trans (le_of_eq ?_)
  rw [pow_add]
  ring

theorem SqAnLevelScales_build (hq : Q 0 = 1) (hp : ∀ i, i ≤ V → 0 < Q i)
    (hd : ∀ i j, i ≤ j → j ≤ V → Q i ∣ Q j) (hD : 1 ≤ D)
    (hH : 0 ≤ H) (hG : Real.exp G * (D:ℝ)^2 ≤ Real.exp H)
    (hg : ∀ j, j < V → (Q (j+1):ℝ) ≤ Real.exp G * Q j) :
    SqAnIntegerLevels Q (SqAnLevelScales Q V D) V H := by
  refine ⟨⟨hq, fun j hj => hd _ _ (by omega) hj,hp,?_,?_,hH,?_⟩,?_⟩
  · intro j hj
    exact Nat.cast_le.mpr (SqAnLevelScales_jump hj hD).1
  · simp [SqAnLevelScales,SqAnLevelPower]
  · intro j hj
    have hu := (SqAnLevelScales_jump (Q:=Q) hj hD).2
    have hv : (SqAnLevelScales Q V D j:ℝ) ≤ (D:ℝ)^2 * SqAnLevelScales Q V D (j+1) :=
      by exact_mod_cast hu
    refine (mul_le_mul (hg j hj) hv (Nat.cast_nonneg _) (by positivity)).trans ?_
    have he := mul_le_mul_of_nonneg_right hG
      (show 0 ≤ (Q j:ℝ) * SqAnLevelScales Q V D (j+1) by positivity)
    linarith
  · intro j hj
    exact dvd_mul_of_dvd_left (hd j V hj le_rfl) _

theorem SqAnLevelScales_separate (hs : s < V) (hD : 1 ≤ D) :
    Q V * D ≤ SqAnLevelScales Q V D s := by
  have he : 1 ≤ SqAnLevelPower V s := by unfold SqAnLevelPower; split <;> omega
  exact Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hD he)

theorem SqAnNormalize_separate (hc : SqAnIntegerLevels Q (SqAnLevelScales Q V D) V H)
    (hs : s < V) (hD : 1 ≤ D) :
    (SqAnSteps Q s (V-s):ℝ) * D ≤ SqAnScales Q (SqAnLevelScales Q V D) s 0 := by
  rw [SqAnSteps_cast hc (by omega),SqAnScales,Nat.add_zero,Nat.add_sub_of_le hs.le,
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast SqAnLevelScales_separate hs hD)
    (Nat.cast_nonneg _)

theorem SqAnLevelScales_log (hq : 0 < Q V) (hD : 1 ≤ D) :
    Real.log (SqAnLevelScales Q V D 0) ≤ Real.log (Q V) + ((V:ℝ)+1)*Real.log D := by
  have hD' : 1 ≤ (D:ℝ) := by exact_mod_cast hD
  have he : (SqAnLevelPower V 0:ℝ) ≤ (V:ℝ)+1 := by
    exact_mod_cast (show SqAnLevelPower V 0 ≤ V+1 by unfold SqAnLevelPower; split <;> omega)
  rw [SqAnLevelScales,Nat.cast_mul,Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  exact add_le_add_right (mul_le_mul_of_nonneg_right he (Real.log_nonneg hD')) _


end


section
open Finset

open scoped Classical BigOperators

variable {ι J D : Type*} [Fintype ι] [Fintype D]
    {Q R : ℕ → ℕ} {v : J → ℕ} {s V B F : ℕ} {H : ℝ} {r : ι → ℝ}

noncomputable def SqAnPhysical (r : ι → ℝ) (Q : ℕ) (w : ι → ℤ) (z : ℤ) : ℝ :=
  (z:ℝ) + SqAnDot w ((Q:ℝ) • r)

theorem SqAnPhysical_exact (hc : SqAnIntegerLevels Q R V H)
    (w : ι → ℤ) (z : SqAnLevelDraw Q R v) (hs : s ≤ v z.1) (hv : v z.1 ≤ V) :
    (Q s:ℝ) * SqAnPhysical r (SqAnSteps Q s (V-s)) w (SqAnNormScalar Q R v s z) =
      SqAnPhysical r (Q V) w (SqAnRawScalar Q R v z) := by
  have he := SqAnNormScalar_mul hc z hs hv
  have he' := congrArg (fun u : ℤ => (u:ℝ)) he
  simp only [Int.cast_mul,Int.cast_natCast] at he'
  have hu := Nat.mul_div_cancel' (SqAnStagger_dvd hc.stagger (hs.trans hv) le_rfl)
  have hq : (Q s:ℝ) * SqAnSteps Q s (V-s) = Q V := by
    rw [SqAnSteps,Nat.add_sub_of_le (hs.trans hv)]
    exact_mod_cast hu
  rw [SqAnPhysical,SqAnPhysical,SqAnDot_scale,SqAnDot_scale,mul_add,he',← mul_assoc,hq]

theorem SqAnPhysical_error (hr : ∀ i, |r i| ≤ 1) (Q : ℕ)
    (w : D → SqMdDraw ι B) (z : ℤ) :
    |SqAnPhysical r Q (SqAnWord w) z - z| ≤ (Q:ℝ)*(Fintype.card D*B : ℝ) := by
  rw [SqAnPhysical,add_sub_cancel_left,SqAnDot_scale,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have he := SqAnDot_norm (SqAnWord w) r (u:=1) (fun i => by simpa using hr i)
  rw [Real.norm_eq_abs,mul_one] at he
  exact he.trans (SqAnWord_length _)

theorem SqAnPhysical_bound (hc : SqAnIntegerLevels Q R V H)
    (hs : s ≤ V) (hv : ∀ i, v i ≤ V) (hr : ∀ i, |r i| ≤ 1)
    (hq : (SqAnSteps Q s (V-s):ℝ) * (Fintype.card D*B : ℝ) ≤ SqAnScales Q R s 0)
    (w : D → SqMdDraw ι B) (z : SqAnLevelDraw Q R v) :
    |SqAnPhysical r (SqAnSteps Q s (V-s)) (SqAnWord w) (SqAnNormScalar Q R v s z)| ≤
      3 * SqAnScales Q R s 0 := by
  have he := SqAnNormScalar_bound hc hs hv z
  rw [Int.norm_eq_abs] at he
  have h := (SqAnPhysical_error hr _ w (SqAnNormScalar Q R v s z)).trans hq
  have hu := (abs_sub_abs_le_abs_sub _ _).trans h
  linarith

theorem SqAnPhysical_smooth (hc : SqAnIntegerLevels Q (SqAnLevelScales Q V F) V H)
    (hs : s < V) (hv : ∀ i, v i ≤ V) (hr : ∀ i, |r i| ≤ 1)
    (hF : 1 ≤ F) (hq : Fintype.card D * B ≤ F)
    (w : D → SqMdDraw ι B) (z : SqAnLevelDraw Q (SqAnLevelScales Q V F) v) :
    |SqAnPhysical r (SqAnSteps Q s (V-s)) (SqAnWord w)
      (SqAnNormScalar Q (SqAnLevelScales Q V F) v s z)| ≤
      3 * SqAnScales Q (SqAnLevelScales Q V F) s 0 := by
  exact SqAnPhysical_bound hc hs.le hv hr
    ((mul_le_mul_of_nonneg_left (by exact_mod_cast hq : Fintype.card D*(B:ℝ) ≤ F)
      (Nat.cast_nonneg _)).trans (SqAnNormalize_separate hc hs hF)) w z


end


section
open Finset

open scoped Classical BigOperators

variable {ι J I D : Type*} [Fintype ι] [Fintype D]
    [Fintype J] [Nonempty J] [DecidableEq J]
    {Q R : ℕ → ℕ} {v : J → ℕ} {V B h n M d q : ℕ} {H a₀ : ℝ}

structure SqAnSurvey (d q B n h : ℕ) (Q R : ℕ → ℕ)
    (V M : ℕ) (a₀ H : ℝ) : Prop where
  levels : SqAnIntegerLevels Q R V H
  main : d*(11+Real.log (q*(B:ℝ))) + 21 + Real.log (2*(R 0:ℝ)) ≤ (n:ℝ)/200
  scalar : 200*(40+H*M)+2 ≤ a₀/2
  count : (V:ℝ) ≤ Real.exp h

omit [Fintype J] [Nonempty J] [DecidableEq J] in
theorem SqAnSurvey_entropy (hc : SqAnSurvey d q B n h Q R V M a₀ H)
    (hv : ∀ i, v i ≤ V) (s : Fin V) :
    SqAnEntropy d q B n h (SqAnNormScalar Q R v s.val) (SqAnSteps Q s.val)
      (SqAnScales Q R s.val) (V-s.val) M a₀ H := by
  have hs := SqAnNormalize_stagger hc.levels s.isLt.le
  refine ⟨hs,?_,hc.scalar,(Nat.cast_le.mpr (Nat.sub_le _ _)).trans hc.count,
    SqAnNormScalar_bound hc.levels s.isLt.le hv⟩
  have hp := SqAnStagger_pos hs (Nat.zero_le _)
  have he := Real.log_le_log (by positivity : 0 < 2 * SqAnScales Q R s.val 0)
    (mul_le_mul_of_nonneg_left (SqAnScales_small hc.levels s.isLt.le) (by norm_num))
  exact (add_le_add_right he _).trans hc.main

def SqAnPopulation (Q R : ℕ → ℕ) (v : J → ℕ) (V n h M : ℕ) (a₀ : ℝ)
    (x : I → SqAnPop ι D (SqAnLevelDraw Q R v) B) : Prop :=
  SqAnFlatAll h (fun i => (x i).1) ∧
  ∀ s : Fin V, SqAnObserved n h (SqAnNormScalar Q R v s.val) (SqAnMask Q R v s.val)
    (SqAnSteps Q s.val) (SqAnScales Q R s.val) (V-s.val) M a₀ x



theorem SqAnPopulation_probability [Nonempty ι] [Nonempty D]
    [Fintype I] [DecidableEq I] (hB : 2 ≤ B) (hh : 1 ≤ h) (hn : 2 ≤ n)
    (hN : (Fintype.card I:ℝ) ≤ Real.exp h)
    (hd : (Fintype.card ι:ℝ) ≤ Real.exp h) (hh' : h ≤ Fintype.card ι)
    (hq : 2*(h:ℝ)^4 ≤ Fintype.card D)
    (hc : SqAnSurvey (Fintype.card ι) (Fintype.card D) B n h Q R V M a₀ H)
    (hv : ∀ i, v i ≤ V) :
    SqAnProb (fun x : I → SqAnPop ι D (SqAnLevelDraw Q R v) B =>
      ¬ SqAnPopulation Q R v V n h M a₀ x) ≤ 4 * Real.exp (-(h:ℝ)) :=
  SqAnJoint_probability hB hh hn hN (A:=Fin V) (by rw [Fintype.card_fin]; exact hc.count)
    hd hh' hq (SqAnSurvey_entropy hc hv) (fun s => SqAnMask Q R v s.val)


end


section
open Finset

open scoped Classical BigOperators

variable {A D J W : Type*} {B : ℕ} {N : J → ℕ} {Q R : ℕ → ℕ} {v : J → ℕ}



def SqAnPermute (A D : Type*) (B : ℕ) (hN : ∀ i, N i = SqAnDigits Q R v i) :
    SqMdSample A D J B N ≃ SqAnPop A D (SqAnLevelDraw Q R v) B where
  toFun w := (w.1.1,w.2,fun j => Fin.cast (hN j) (w.1.2 j))
  invFun x := ((x.1,fun j => Fin.cast (hN j).symm (x.2.2 j)),x.2.1)
  left_inv := by intro w; simp
  right_inv := by intro x; simp

theorem SqAnPermute_word (hN : ∀ i, N i = SqAnDigits Q R v i) (w : SqMdSample A D J B N) :
    (SqAnPermute A D B hN w).1 = w.1.1 := rfl

theorem SqAnPermute_level (hN : ∀ i, N i = SqAnDigits Q R v i) (w : SqMdSample A D J B N) :
    (SqAnPermute A D B hN w).2.1 = w.2 := rfl

theorem SqAnPermute_raw (hN : ∀ i, N i = SqAnDigits Q R v i) (w : SqMdSample A D J B N) :
    SqAnRawScalar Q R v (SqAnPermute A D B hN w).2 =
      (R (v w.2) : ℤ) + ((SqMdObserve w.2 w).2.val * Q (v w.2) : ℕ) := rfl

theorem SqAnPermute_norm (hN : ∀ i, N i = SqAnDigits Q R v i) (w : SqMdSample A D J B N)
    (s : ℕ) (hs : s ≤ v w.2) :
    SqAnNormScalar Q R v s (SqAnPermute A D B hN w).2 =
      (R (v w.2) / Q s:ℕ) + ((SqMdObserve w.2 w).2.val * (Q (v w.2)/Q s) : ℕ) := by
  simp only [SqAnNormScalar,SqAnProgression,SqAnOrigin,SqAnDivided,Function.comp_apply,
    SqAnPermute_level,ite_eq_left hs]
  rfl

theorem SqAnPermute_probability [Fintype W] [DecidableEq W] [Fintype A]
    [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    (hN : ∀ i, N i = SqAnDigits Q R v i)
    (P : (W → SqAnPop A D (SqAnLevelDraw Q R v) B) → Prop) :
    SqAnProb (fun x : W → SqMdSample A D J B N => P (fun i => SqAnPermute A D B hN (x i))) =
      SqAnProb P := by
  let e := Equiv.piCongrRight (fun _ : W => SqAnPermute A D B hN)
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

end




section
open Finset
open scoped Classical BigOperators

variable {Ω I X : Type} [Fintype Ω] [Fintype I]

def sqMRegular (f g : X → Ω → Prop) (n : ℕ) (u : ℝ) (x : I → Ω) : Prop :=
  ∀ a : X, n ≤ (univ.filter fun i => f a (x i)).card → u ≤ SqPrProb (g a)

lemma sqMRegularProb [Nonempty Ω] [DecidableEq I] {f g : X → Ω → Prop}
    {N : ℕ} (hnet : SqAnCover N (fun a b => ∀ w, f a w → g b w))
    (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    SqPrProb (fun x : I → Ω => ¬sqMRegular f g n u x) ≤
      N * ((Nat.choose (Fintype.card I) n : ℝ) * u^n) := by
  obtain ⟨c,hc⟩ := hnet
  let Q (j : Fin N) (w : Ω) : Prop := ∃ a : X, c a = j ∧ f a w
  let bad (j : Fin N) (x : I → Ω) : Prop :=
    SqPrProb (Q j) ≤ u ∧ n ≤ (univ.filter fun i => Q j (x i)).card
  have hb (j : Fin N) : SqAnProb (bad j) ≤
      (Nat.choose (Fintype.card I) n : ℝ) * u^n := by
    by_cases h : SqPrProb (Q j) ≤ u
    · exact (SqAnProb_mono (fun _ hx => hx.2)).trans (SqAnProb_select (Q j) h n)
    have he (x : I → Ω) : SqAnInd (bad j x) = 0 := SqAnInd_false (fun hx => h hx.1)
    rw [SqAnProb, expect_eq_zero (fun x _ => he x)]
    positivity
  have hh := SqAnProb_union_le bad hb
  rw [Fintype.card_fin] at hh
  refine le_trans (SqPrProb_mono ?_) (show SqPrProb (fun x => ∃ j, bad j x) ≤ _ from hh)
  intro x hx
  unfold sqMRegular at hx
  push Not at hx
  obtain ⟨a,hs,hp⟩ := hx
  refine ⟨c a, (SqPrProb_mono ?_).trans hp.le,hs.trans (card_le_card ?_)⟩
  · intro w hw
    obtain ⟨b,hb,hf⟩ := hw
    exact hc b a hb _ hf
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ i,a,rfl,(mem_filter.mp hi).2⟩

variable {D : Type} [Fintype D]

noncomputable def sqMTestPhase (v : Ω → D → ℤ) (a : D → UnitAddCircle) (x : Ω) :=
  ∑ j, v x j • a j

lemma sqMPhaseCover (v : Ω → D → ℤ) (d : D → ℝ) (N : D → ℕ)
    (hd : ∀ j, 0 < d j) (hn : ∀ j, 1 < N j * d j)
    {r : ℝ} (h : ∀ x, ∑ j, |(v x j:ℝ)| * d j ≤ r) :
    SqAnCover (∏ j, N j) (fun a b =>
      ∀ x, ‖sqMTestPhase v a x - sqMTestPhase v b x‖ ≤ r) := by
  have hh : ∀ j, ∃ c : UnitAddCircle → Fin (N j),
      ∀ x y, c x = c y → ‖x - y‖ ≤ d j :=
    fun j => SqAnCircleMesh id (hd j) (hn j)
  choose c hc using hh
  let e := Fintype.equivFinOfCardEq (α:=(j:D) → Fin (N j))
    (by rw [Fintype.card_pi]; simp : Fintype.card ((j:D) → Fin (N j)) = ∏ j, N j)
  refine ⟨fun a => e (fun j => c j (a j)),?_⟩
  intro a b hab x
  unfold sqMTestPhase
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (h x))
  intro j _
  rw [← smul_sub]
  have hle := SqAnMod_norm ((v x j:ℝ)*SqAnCenter (a j-b j))
  rw [SqAnMod_zsmul,SqAnCenter_mod,abs_mul,SqAnCenter_abs] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left
    (hc j _ _ (congrFun (e.injective hab) j)) (abs_nonneg _))
end



section
open Finset
open scoped Classical BigOperators

variable {Ω I D J : Type} [Fintype I] [Fintype D]
variable {m : ℕ}

def sqMMaskTest (v : Ω → D → ℤ) (mask : J → Ω → Prop) (δ : ℝ)
    (a : J × (Fin m → D → UnitAddCircle)) (x : Ω) : Prop :=
  mask a.1 x ∧ ∀ i, ‖sqMTestPhase v (a.2 i) x‖ ≤ δ

lemma sqMMaskCover [Fintype J] {N : ℕ} (v : Ω → D → ℤ) (mask : J → Ω → Prop)
    (m : ℕ) {δ : ℝ} (h : SqAnCover N (fun a b =>
      ∀ x, ‖sqMTestPhase v a x - sqMTestPhase v b x‖ ≤ δ)) :
    SqAnCover (Fintype.card J * N^m) (fun a b => ∀ x,
      sqMMaskTest (m:=m) v mask δ a x → sqMMaskTest v mask (2*δ) b x) := by
  obtain ⟨c,hc⟩ := h
  let e := Fintype.equivFinOfCardEq (α:=J × (Fin m → Fin N))
    (by simp [Fintype.card_fun] : Fintype.card (J × (Fin m → Fin N)) = Fintype.card J * N^m)
  refine ⟨fun a => e (a.1,fun i => c (a.2 i)),?_⟩
  intro a b hab x hx
  have he := Prod.mk.inj (e.injective hab)
  refine ⟨he.1 ▸ hx.1,fun i => ?_⟩
  have hh := hc (b.2 i) (a.2 i) (congrFun he.2.symm i) x
  have hl := norm_add_le (sqMTestPhase v (b.2 i) x - sqMTestPhase v (a.2 i) x)
    (sqMTestPhase v (a.2 i) x)
  rw [sub_add_cancel] at hl
  linarith [hx.2 i]

variable [Fintype Ω]

def sqMUniform (v : Ω → D → ℤ) (mask : J → Ω → Prop) (m n : ℕ) (u δ : ℝ)
    (x : I → Ω) : Prop :=
  sqMRegular (sqMMaskTest (m:=m) v mask δ) (sqMMaskTest v mask (2*δ)) n u x

lemma sqMUniformBound [Fintype J] [DecidableEq I] [Nonempty Ω]
    (v : Ω → D → ℤ) (mask : J → Ω → Prop)
    (m n : ℕ) {u δ : ℝ} (hu : 0 ≤ u) (d : D → ℝ) (N : D → ℕ)
    (hd : ∀ j, 0 < d j) (hn : ∀ j, 1 < N j * d j)
    (h : ∀ x, ∑ j, |(v x j:ℝ)| * d j ≤ δ) :
    SqPrProb (fun x : I → Ω => ¬sqMUniform v mask m n u δ x) ≤
      ((↑(Fintype.card J * (∏ j, N j)^m : ℕ)):ℝ) *
        ((Nat.choose (Fintype.card I) n : ℝ) * u^n) :=
  sqMRegularProb (sqMMaskCover v mask m (sqMPhaseCover v d N hd hn h)) n hu

def sqMLinear (v : Ω → D → ℤ) (f : Ω → UnitAddCircle) : Prop :=
  ∃ a : D → UnitAddCircle, ∀ x, sqMTestPhase v a x = f x

lemma sqMUniformUse {v : Ω → D → ℤ} {mask : J → Ω → Prop} {n k : ℕ}
    {u δ : ℝ} {x : I → Ω} (h : sqMUniform v mask m n u δ x)
    (j : J) {f : Fin k → Ω → UnitAddCircle} (hl : k ≤ m)
    (hf : ∀ i, sqMLinear v (f i)) (hd : 0 ≤ δ)
    {T : Finset I} (ht : n ≤ T.card) (hm : ∀ i ∈ T, mask j (x i))
    (hh : ∀ i ∈ T, ∀ l, ‖f l (x i)‖ ≤ δ) :
    u ≤ SqPrProb (fun w => mask j w ∧ ∀ l, ‖f l w‖ ≤ 2*δ) := by
  choose a ha using hf
  let b := fun i : Fin m => if hi : i.val < k then a ⟨i.val,hi⟩ else 0
  refine le_trans (h (j,b) (ht.trans (card_le_card ?_))) (SqPrProb_mono ?_)
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _, hm i hi, ?_⟩
    intro l
    dsimp [b]
    split
    · next h' => rw [ha]; exact hh _ hi _
    · change ‖∑ j, v (x i) j • (0:UnitAddCircle)‖ ≤ δ
      simpa using hd
  · intro w hw
    refine ⟨hw.1, fun l => ?_⟩
    have hh' := hw.2 (Fin.castLE hl l)
    simpa [b, l.isLt, ha] using hh'
end




section
open Finset
open scoped Classical BigOperators

variable {Ω I D J A : Type} [Fintype I] [Fintype D] [Fintype Ω] {m n k : ℕ}
    {v : Ω → D → ℤ} {mask : J → Ω → Prop} {u δ : ℝ} {x : I → Ω}

lemma sqMTrim {T : Finset I} {f : I → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hn : n ≤ T.card) (hd : 0 < δ)
    (hc : ∑ i ∈ T, f i ≤ ((T.card:ℝ)-n)*δ) :
    n ≤ (T.filter fun i => f i ≤ δ).card := by
  let S := T.filter fun i => δ < f i
  have hs : (S.card:ℝ)*δ ≤ ∑ i ∈ T, f i := by
    calc
      _ = ∑ _i ∈ S, δ := by simp
      _ ≤ ∑ i ∈ S, f i := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hf _)
  have hh := le_of_mul_le_mul_right (hs.trans hc) hd
  have hcard : S.card ≤ T.card - n := by
    exact_mod_cast (show (S.card:ℝ) ≤ ↑(T.card-n:ℕ) by rwa [Nat.cast_sub hn])
  have he : S.card + (T.filter fun i => f i ≤ δ).card = T.card := by
    simpa [S,not_lt] using card_filter_add_card_filter_not (s:=T) (fun i => δ < f i)
  omega

lemma sqMUniformSum (h : sqMUniform v mask m n u δ x) (j : J)
    {f : Fin k → Ω → UnitAddCircle} (hl : k ≤ m)
    (hf : ∀ i, sqMLinear v (f i)) (hd : 0 < δ)
    {T : Finset I} (ht : n ≤ T.card) (hm : ∀ i ∈ T, mask j (x i))
    {B : ℝ} (hB : (k:ℝ)*B ≤ ((T.card:ℝ)-n)*δ)
    (hh : ∀ l, ∑ i ∈ T, ‖f l (x i)‖ ≤ B) :
    u ≤ SqPrProb (fun w => mask j w ∧ ∀ l, ‖f l w‖ ≤ 2*δ) := by
  let F : I → ℝ := fun i => ∑ l, ‖f l (x i)‖
  have hsum : ∑ i ∈ T, F i ≤ ((T.card:ℝ)-n)*δ := by
    unfold F
    rw [sum_comm]
    refine le_trans (sum_le_sum (g:=fun _ => B) (fun l _ => hh l)) ?_
    simpa using hB
  have hit := sqMTrim (fun i => show 0 ≤ F i from sum_nonneg fun _ _ => norm_nonneg _)
    ht hd hsum
  refine sqMUniformUse h j hl hf hd.le hit ?_ ?_
  · exact fun i hi => hm i (mem_filter.mp hi).1
  · intro i hi l
    exact (single_le_sum (fun j _ => norm_nonneg (f j (x i))) (mem_univ l)).trans
      (mem_filter.mp hi).2

lemma sqMUniformAux (h : sqMUniform v mask m n u δ x) (j : J)
    {f : Fin k → Ω → UnitAddCircle} {g : Ω → UnitAddCircle} (hl : k+1 ≤ m)
    (hf : ∀ i, sqMLinear v (f i)) (hg : sqMLinear v g) (hd : 0 < δ)
    {T : Finset I} (ht : n ≤ T.card) (hm : ∀ i ∈ T, mask j (x i))
    {B : ℝ} (hB : ((k:ℝ)+1)*B ≤ ((T.card:ℝ)-n)*δ)
    (hh : ∀ l, ∑ i ∈ T, ‖f l (x i)‖ ≤ B)
    (hg' : ∑ i ∈ T, ‖g (x i)‖ ≤ B) :
    u ≤ SqPrProb (fun w => mask j w ∧ (∀ l, ‖f l w‖ ≤ 2*δ) ∧ ‖g w‖ ≤ 2*δ) := by
  let a := Fin.cons (α:=fun _ => Ω → UnitAddCircle) g f
  refine le_trans (sqMUniformSum (f:=a) h j hl ?_ hd ht hm
    (by simpa using hB : ((k+1:ℕ):ℝ)*B ≤ _) ?_) (SqPrProb_mono ?_)
  · intro i
    cases i using Fin.cases with
    | zero => simpa [a] using hg
    | succ i => simpa [a] using hf i
  · intro i
    cases i using Fin.cases with
    | zero => simpa [a] using hg'
    | succ i => simpa [a] using hh i
  · intro w hw
    exact ⟨hw.1,fun i => by simpa [a] using hw.2 i.succ,by simpa [a] using hw.2 0⟩
end
