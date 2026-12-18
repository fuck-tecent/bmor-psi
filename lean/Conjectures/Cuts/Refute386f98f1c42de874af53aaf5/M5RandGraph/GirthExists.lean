import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M5RandGraph.Switching

/-!
# Asymptotics, Unconditioned Prescriptions, and Girth Configuration Existence

Helper module for `M5RandGraph`:
- Asymptotic growth bounds at girth scale `L = floor(c * log n_r)` for `0 < c < cStar D`
- Unconditioned prescription counting in `ConfigSpace D r`
- Expected short-stub bound via simple cycle enumeration
- Iterative McKay switching proving `(GirthConfigs D r L).Nonempty` for all large `r`
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M5RandGraph

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section Asymptotics

lemma exists_large_n (D : TwoPartDesign) (M : ℝ) :
    ∃ R : ℕ, ∀ r ≥ R, M ≤ (D.n r : ℝ) := by
  rcases D.hn_tendsto (Nat.ceil (max 0 M)) with ⟨R, hR⟩
  refine ⟨R, fun r hr => ?_⟩
  have h1 : (Nat.ceil (max 0 M) : ℝ) ≤ (D.n r : ℝ) := by
    exact_mod_cast hR r hr
  exact le_trans (le_trans (le_max_right 0 M) (Nat.le_ceil _)) h1

lemma girthScale_le_real (D : TwoPartDesign) (r : ℕ) (c : ℝ) (hc0 : 0 < c)
    (hn : 1 ≤ D.n r) :
    (girthScale D r c : ℝ) ≤ c * Real.log (D.n r : ℝ) := by
  apply Nat.floor_le
  have hlog : 0 ≤ Real.log (D.n r : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  exact mul_nonneg (le_of_lt hc0) hlog

lemma exists_girthScale_ge (D : TwoPartDesign) (c : ℝ) (hc0 : 0 < c) (L0 : ℕ) :
    ∃ R : ℕ, ∀ r ≥ R, L0 ≤ girthScale D r c := by
  rcases exists_large_n D (Real.exp ((L0 : ℝ) / c)) with ⟨R, hR⟩
  refine ⟨R, fun r hr => ?_⟩
  have hn_pos : 0 < (D.n r : ℝ) := lt_of_lt_of_le (Real.exp_pos _) (hR r hr)
  have hlog : (L0 : ℝ) / c ≤ Real.log (D.n r : ℝ) := by
    rw [← Real.log_exp ((L0 : ℝ) / c)]
    exact Real.log_le_log (Real.exp_pos _) (hR r hr)
  have hmul : (L0 : ℝ) ≤ c * Real.log (D.n r : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog (le_of_lt hc0)
    rwa [mul_div_cancel₀ _ (ne_of_gt hc0)] at this
  exact Nat.le_floor hmul

lemma exists_log_le_two_mul_girthScale (D : TwoPartDesign) (c : ℝ) (hc0 : 0 < c) :
    ∃ R : ℕ, ∀ r ≥ R,
      1 ≤ girthScale D r c ∧
      Real.log (D.n r : ℝ) ≤ (2 / c) * (girthScale D r c : ℝ) := by
  rcases exists_large_n D (Real.exp (2 / c)) with ⟨R, hR⟩
  refine ⟨R, fun r hr => ?_⟩
  have hlog : 2 / c ≤ Real.log (D.n r : ℝ) := by
    rw [← Real.log_exp (2 / c)]
    exact Real.log_le_log (Real.exp_pos _) (hR r hr)
  have hclog : 2 ≤ c * Real.log (D.n r : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog (le_of_lt hc0)
    rwa [mul_div_cancel₀ _ (ne_of_gt hc0)] at this
  have hL1 : 1 ≤ girthScale D r c := Nat.le_floor (by norm_num; linarith)
  have hLgt : c * Real.log (D.n r : ℝ) - 1 < (girthScale D r c : ℝ) := by
    have := Nat.lt_floor_add_one (c * Real.log (D.n r : ℝ))
    dsimp only [girthScale]
    linarith
  have hLhalf : c * Real.log (D.n r : ℝ) / 2 ≤ (girthScale D r c : ℝ) := by linarith
  refine ⟨hL1, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hLhalf (by positivity : (0 : ℝ) ≤ 2 / c)
  have hsimp : 2 / c * (c * Real.log (D.n r : ℝ) / 2) = Real.log (D.n r : ℝ) := by
    field_simp
  linarith

/-- Elementary quadratic lower bound on `Real.exp y` for `y ≥ 0`. -/
lemma sq_div_four_le_exp {y : ℝ} (hy : 0 ≤ y) :
    y ^ 2 / 4 ≤ Real.exp y := by
  have h1 : y / 2 + 1 ≤ Real.exp (y / 2) := by
    linarith [Real.add_one_le_exp (y / 2)]
  have h2 : 0 ≤ y / 2 + 1 := by linarith
  have hsq : (y / 2 + 1) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 := by nlinarith
  have hexp : (Real.exp (y / 2)) ^ 2 = Real.exp y := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hexp] at hsq
  nlinarith

/-- For `1 < A`, `0 ≤ α`, `α * c * log A < 1`, and any `C1 > 0, ε > 0`,
    `C1 * L * A ^ (α * L) < ε * n_r` for all sufficiently large `r`. -/
lemma exists_lin_exp_girthScale_lt (D : TwoPartDesign) (c : ℝ) (hc0 : 0 < c)
    (A : ℝ) (hA : 1 < A) (α : ℝ) (hα : 0 ≤ α) (hsub : α * c * Real.log A < 1)
    (C1 : ℝ) (hC1 : 0 < C1) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ r ≥ R,
      let L := girthScale D r c
      C1 * ((L : ℝ) + 1) * Real.exp (α * (L : ℝ) * Real.log A) < ε * (D.n r : ℝ) := by
  let δ : ℝ := 1 - α * c * Real.log A
  have hδ : 0 < δ := sub_pos.mpr hsub
  have hlogA : 0 < Real.log A := Real.log_pos hA
  let X0 : ℝ := max 1 (8 * C1 * (c + 1) / (δ ^ 2 * ε) + 1)
  rcases exists_large_n D (Real.exp X0) with ⟨R, hR⟩
  refine ⟨R, fun r hr => ?_⟩
  intro L
  have hn_ge : Real.exp X0 ≤ (D.n r : ℝ) := hR r hr
  have hX0_ge1 : 1 ≤ X0 := le_max_left _ _
  have hn_ge_e : Real.exp 1 ≤ (D.n r : ℝ) := le_trans (Real.exp_le_exp.mpr hX0_ge1) hn_ge
  have hn_pos : 0 < (D.n r : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hn_ge_e
  have hn_ge1 : 1 ≤ D.n r := by
    have h1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact_mod_cast le_trans h1 hn_ge_e
  let x : ℝ := Real.log (D.n r : ℝ)
  have hx_ge : X0 ≤ x := by
    rw [← Real.log_exp X0]
    exact Real.log_le_log (Real.exp_pos _) hn_ge
  have hx_pos : 0 < x := lt_of_lt_of_le (by linarith) hx_ge
  have hL_le : (L : ℝ) ≤ c * x := girthScale_le_real D r c hc0 hn_ge1
  have hL1_le : (L : ℝ) + 1 ≤ (c + 1) * x := by nlinarith
  have hexp_le : Real.exp (α * (L : ℝ) * Real.log A) ≤
      Real.exp (α * c * Real.log A * x) := by
    apply Real.exp_le_exp.mpr
    have hcoeff : 0 ≤ α * Real.log A := mul_nonneg hα (le_of_lt hlogA)
    have hmul := mul_le_mul_of_nonneg_left hL_le hcoeff
    linarith
  have hquad : (δ * x) ^ 2 / 4 ≤ Real.exp (δ * x) :=
    sq_div_four_le_exp (mul_nonneg (le_of_lt hδ) (le_of_lt hx_pos))
  have hsplit : (D.n r : ℝ) = Real.exp (α * c * Real.log A * x) * Real.exp (δ * x) := by
    rw [← Real.exp_add]
    have hsum : α * c * Real.log A * x + δ * x = x := by
      dsimp only [δ]
      ring
    rw [hsum, Real.exp_log hn_pos]
  have hX0_gt : 8 * C1 * (c + 1) / (δ ^ 2 * ε) < x := by
    have h2 : 8 * C1 * (c + 1) / (δ ^ 2 * ε) + 1 ≤ X0 := le_max_right _ _
    linarith
  have hden_pos : 0 < δ ^ 2 * ε := by positivity
  have hkey : 8 * C1 * (c + 1) < δ ^ 2 * ε * x := by
    have := (div_lt_iff₀ hden_pos).mp hX0_gt
    linarith
  have hkey2 : C1 * ((c + 1) * x) < ε * ((δ * x) ^ 2 / 4) := by
    have hx2 : 8 * C1 * (c + 1) * x < δ ^ 2 * ε * x * x :=
      mul_lt_mul_of_pos_right hkey hx_pos
    nlinarith
  have hkey3 : C1 * ((L : ℝ) + 1) < ε * Real.exp (δ * x) := by
    have h1 : C1 * ((L : ℝ) + 1) ≤ C1 * ((c + 1) * x) :=
      mul_le_mul_of_nonneg_left hL1_le (le_of_lt hC1)
    have h2 : ε * ((δ * x) ^ 2 / 4) ≤ ε * Real.exp (δ * x) :=
      mul_le_mul_of_nonneg_left hquad (le_of_lt hε)
    linarith
  calc C1 * ((L : ℝ) + 1) * Real.exp (α * (L : ℝ) * Real.log A)
      ≤ C1 * ((L : ℝ) + 1) * Real.exp (α * c * Real.log A * x) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ < (ε * Real.exp (δ * x)) * Real.exp (α * c * Real.log A * x) :=
        mul_lt_mul_of_pos_right hkey3 (Real.exp_pos _)
    _ = ε * (D.n r : ℝ) := by
        rw [hsplit]
        ring

lemma exists_switchBadBound_lt (D : TwoPartDesign) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < cStar D) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ r ≥ R,
      (switchBadBound D (girthScale D r c) : ℝ) < ε * (D.n r : ℝ) := by
  have hd_gt : (1 : ℝ) < (D.dMax : ℝ) := by
    have := two_le_dMax D
    exact_mod_cast (by omega : 1 < D.dMax)
  have hlog_pos : 0 < Real.log (D.dMax : ℝ) := Real.log_pos hd_gt
  have hc_lt : c < 1 / (2 * Real.log (D.dMax : ℝ)) := lt_of_lt_of_le hc1 (min_le_right _ _)
  have hsub : 2 * c * Real.log (D.dMax : ℝ) < 1 := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log (D.dMax : ℝ))).mp hc_lt
    linarith
  rcases exists_lin_exp_girthScale_lt D c hc0 (D.dMax : ℝ) hd_gt 2 (by norm_num) hsub
      8 (by norm_num) ε hε with ⟨R, hR⟩
  refine ⟨R, fun r hr => ?_⟩
  let L := girthScale D r c
  have hbound := hR r hr
  have hpow : ((D.dMax : ℝ)) ^ (2 * L) = Real.exp (2 * (L : ℝ) * Real.log (D.dMax : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
    congr 1
    push_cast
    ring
  have hle : (switchBadBound D L : ℝ) ≤
      8 * ((L : ℝ) + 1) * Real.exp (2 * (L : ℝ) * Real.log (D.dMax : ℝ)) := by
    dsimp only [switchBadBound]
    push_cast
    rw [hpow]
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have hexp : 0 < Real.exp (2 * (L : ℝ) * Real.log (D.dMax : ℝ)) := Real.exp_pos _
    nlinarith
  exact lt_of_le_of_lt hle hbound

lemma exists_girthScale_mul_lt (D : TwoPartDesign) (c : ℝ) (hc0 : 0 < c)
    (C1 : ℝ) (hC1 : 0 < C1) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ r ≥ R,
      C1 * (girthScale D r c : ℝ) < ε * (D.n r : ℝ) := by
  rcases exists_lin_exp_girthScale_lt D c hc0 2 (by norm_num) 0 le_rfl (by simp)
      C1 hC1 ε hε with ⟨R, hR⟩
  refine ⟨R, fun r hr => ?_⟩
  have h := hR r hr
  simp only [zero_mul, Real.exp_zero, mul_one] at h
  nlinarith

/-- Expected short-stub upper bound `L * (2 * |T| / pMin) ^ L`. -/
noncomputable def shortExpBound (D : TwoPartDesign) (L : ℕ) : ℝ :=
  (L : ℝ) * (2 * (Fintype.card (SignedLetter D.S) : ℝ) / D.pMin) ^ L

lemma exists_shortExpBound_lt (D : TwoPartDesign) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < cStar D) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ r ≥ R,
      shortExpBound D (girthScale D r c) < ε * (D.n r : ℝ) := by
  let A : ℝ := 2 * (Fintype.card (SignedLetter D.S) : ℝ) / D.pMin
  have hS : 1 ≤ Fintype.card D.S := Fintype.card_pos_iff.mpr D.nonemptyS
  have hT : (2 : ℝ) ≤ (Fintype.card (SignedLetter D.S) : ℝ) := by
    have hcard : Fintype.card (SignedLetter D.S) = Fintype.card D.S * 2 := by
      rw [Fintype.card_prod, Fintype.card_bool]
    rw [hcard]
    have hS' : (1 : ℝ) ≤ (Fintype.card D.S : ℝ) := by exact_mod_cast hS
    push_cast
    linarith
  have hA : 1 < A := by
    dsimp only [A]
    rw [one_lt_div D.hpMin_pos]
    have := D.hpMin_le_one
    linarith
  have hlogA : 0 < Real.log A := Real.log_pos hA
  have hc_lt : c < 1 / Real.log A := lt_of_lt_of_le hc1 (min_le_left _ _)
  have hsub : 1 * c * Real.log A < 1 := by
    have h1 := (lt_div_iff₀ hlogA).mp hc_lt
    linarith
  rcases exists_lin_exp_girthScale_lt D c hc0 A hA 1 (by norm_num) hsub
      1 (by norm_num) ε hε with ⟨R, hR⟩
  refine ⟨R, fun r hr => ?_⟩
  let L := girthScale D r c
  have hbound := hR r hr
  have hpow : A ^ L = Real.exp (1 * (L : ℝ) * Real.log A) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
    congr 1
    ring
  have hle : shortExpBound D L ≤
      1 * ((L : ℝ) + 1) * Real.exp (1 * (L : ℝ) * Real.log A) := by
    dsimp only [shortExpBound]
    change (L : ℝ) * A ^ L ≤ _
    rw [hpow]
    have hexp : 0 < Real.exp (1 * (L : ℝ) * Real.log A) := Real.exp_pos _
    nlinarith
  exact lt_of_le_of_lt hle hbound

end Asymptotics

section UnconditionedPrescriptions

lemma factorial_mul_pow_le_factorial (m k : ℕ) (hk : k ≤ m) :
    (m - k).factorial * (m - k) ^ k ≤ m.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ m := by omega
    have hfac : (m - (k + 1)).factorial * (m - k) = (m - k).factorial := by
      have hpos : 1 ≤ m - k := by omega
      have hsub : m - (k + 1) + 1 = m - k := by omega
      calc (m - (k + 1)).factorial * (m - k)
          = (m - (k + 1) + 1) * (m - (k + 1)).factorial := by rw [hsub, mul_comm]
        _ = (m - (k + 1) + 1).factorial := (Nat.factorial_succ _).symm
        _ = (m - k).factorial := by rw [hsub]
    have h1 : (m - (k + 1)) ^ (k + 1) = (m - (k + 1)) * (m - (k + 1)) ^ k := by
      rw [pow_succ, mul_comm]
    have h2 : (m - (k + 1)) ≤ (m - k) := by omega
    have h3 : (m - (k + 1)) ^ k ≤ (m - k) ^ k := Nat.pow_le_pow_left h2 k
    calc (m - (k + 1)).factorial * (m - (k + 1)) ^ (k + 1)
        = ((m - (k + 1)).factorial * (m - (k + 1))) * (m - (k + 1)) ^ k := by rw [h1]; ring
      _ ≤ ((m - (k + 1)).factorial * (m - k)) * (m - k) ^ k :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3
      _ = (m - k).factorial * (m - k) ^ k := by rw [hfac]
      _ ≤ m.factorial := ih hk'

lemma real_prod_le_prod {ι : Type} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))

/-- At most `(m - |P|)!` bijections `α ≃ β` satisfy a finset `P` of prescribed pairs. -/
lemma card_equiv_prescribed_le {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (P : Finset (α × β))
    [DecidablePred (fun f : α ≃ β => ∀ p ∈ P, f p.1 = p.2)] :
    (Finset.univ.filter (fun f : α ≃ β => ∀ p ∈ P, f p.1 = p.2)).card ≤
      (Fintype.card α - P.card).factorial := by
  let F : Finset (α ≃ β) := Finset.univ.filter (fun f : α ≃ β => ∀ p ∈ P, f p.1 = p.2)
  by_cases hne : F.Nonempty
  · rcases hne with ⟨f₀, hf₀⟩
    have hf₀' : ∀ p ∈ P, f₀ p.1 = p.2 := (Finset.mem_filter.mp hf₀).2
    let dom : Finset α := P.image Prod.fst
    have hdom_card : dom.card = P.card := by
      apply Finset.card_image_of_injOn
      intro p₁ hp₁ p₂ hp₂ hfst
      have h1 : f₀ p₁.1 = p₁.2 := hf₀' p₁ hp₁
      have h2 : f₀ p₂.1 = p₂.2 := hf₀' p₂ hp₂
      exact Prod.ext hfst (by rw [← h1, ← h2, hfst])
    let Rest : Type := { a : α // a ∉ dom }
    have hRest_card : Fintype.card Rest = Fintype.card α - P.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hdom_card]
    let toPerm : ∀ f : α ≃ β, (∀ p ∈ P, f p.1 = p.2) → Equiv.Perm Rest := fun f hf =>
      let g : Equiv.Perm α := f.trans f₀.symm
      have hg_fix : ∀ a ∈ dom, g a = a := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        simp only [g, Equiv.trans_apply, hf p hp, ← hf₀' p hp, Equiv.symm_apply_apply]
      have hg_mem : ∀ a : α, a ∉ dom → g a ∉ dom := by
        intro a ha hga
        have heq : g (g a) = g a := hg_fix (g a) hga
        have : g a = a := g.injective heq
        exact ha (this ▸ hga)
      have hginv_mem : ∀ a : α, a ∉ dom → g.symm a ∉ dom := by
        intro a ha hga
        have heq : g (g.symm a) = g.symm a := hg_fix (g.symm a) hga
        rw [Equiv.apply_symm_apply] at heq
        exact ha (heq ▸ hga)
      { toFun := fun x => ⟨g x.1, hg_mem x.1 x.2⟩
        invFun := fun x => ⟨g.symm x.1, hginv_mem x.1 x.2⟩
        left_inv := fun x => Subtype.ext (g.symm_apply_apply x.1)
        right_inv := fun x => Subtype.ext (g.apply_symm_apply x.1) }
    let mapF : (α ≃ β) → Equiv.Perm Rest := fun f =>
      if h : ∀ p ∈ P, f p.1 = p.2 then toPerm f h else Equiv.refl Rest
    have hle : F.card ≤ (Finset.univ : Finset (Equiv.Perm Rest)).card := by
      refine Finset.card_le_card_of_injOn mapF (fun _ _ => Finset.mem_univ _) ?_
      intro f₁ hf₁ f₂ hf₂ heq
      have h1 : ∀ p ∈ P, f₁ p.1 = p.2 := (Finset.mem_filter.mp hf₁).2
      have h2 : ∀ p ∈ P, f₂ p.1 = p.2 := (Finset.mem_filter.mp hf₂).2
      dsimp only [mapF] at heq
      split_ifs at heq
      have hg_eq : f₁.trans f₀.symm = f₂.trans f₀.symm := by
        ext a
        by_cases ha : a ∈ dom
        · rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
          simp only [Equiv.trans_apply, h1 p hp, h2 p hp]
        · have hsub := congrArg (fun (π : Equiv.Perm Rest) => (π ⟨a, ha⟩).1) heq
          simpa [toPerm] using hsub
      ext a
      have := congrArg (fun (π : Equiv.Perm α) => f₀ (π a)) hg_eq
      simpa [Equiv.trans_apply] using this
    have hcard_perm : (Finset.univ : Finset (Equiv.Perm Rest)).card =
        (Fintype.card α - P.card).factorial := by
      rw [Finset.card_univ, Fintype.card_perm, hRest_card]
    exact le_trans hle (le_of_eq hcard_perm)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    change F.card ≤ _
    rw [hne]
    exact Nat.zero_le _

lemma card_equiv_prescribed_mul_le {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (hcard : Fintype.card α = Fintype.card β)
    (P : Finset (α × β))
    [DecidablePred (fun f : α ≃ β => ∀ p ∈ P, f p.1 = p.2)]
    (B : ℝ) (hB0 : 0 ≤ B)
    (hB : B ≤ (Fintype.card α : ℝ) - (P.card : ℝ)) :
    ((Finset.univ.filter (fun f : α ≃ β => ∀ p ∈ P, f p.1 = p.2)).card : ℝ) * B ^ P.card ≤
      (Fintype.card (α ≃ β) : ℝ) := by
  have hPle : P.card ≤ Fintype.card α := by
    have : (P.card : ℝ) ≤ (Fintype.card α : ℝ) := by linarith
    exact_mod_cast this
  have h1 : ((Finset.univ.filter (fun f : α ≃ β => ∀ p ∈ P, f p.1 = p.2)).card : ℝ) ≤
      ((Fintype.card α - P.card).factorial : ℝ) := by
    exact_mod_cast card_equiv_prescribed_le P
  have h2 : B ^ P.card ≤ ((Fintype.card α - P.card : ℕ) : ℝ) ^ P.card := by
    apply pow_le_pow_left₀ hB0
    rw [Nat.cast_sub hPle]
    exact hB
  have h3 : ((Fintype.card α - P.card).factorial : ℝ) *
      ((Fintype.card α - P.card : ℕ) : ℝ) ^ P.card ≤ ((Fintype.card α).factorial : ℝ) := by
    exact_mod_cast factorial_mul_pow_le_factorial (Fintype.card α) P.card hPle
  have h4 : Fintype.card (α ≃ β) = (Fintype.card α).factorial := by
    have e := Fintype.equivOfCardEq hcard
    have hbij : (α ≃ β) ≃ Equiv.Perm α :=
      { toFun := fun f => f.trans e.symm
        invFun := fun g => g.trans e
        left_inv := fun f => by ext x; simp
        right_inv := fun g => by ext x; simp }
    rw [Fintype.card_congr hbij, Fintype.card_perm]
  rw [h4]
  have hmul : ((Finset.univ.filter (fun f : α ≃ β => ∀ p ∈ P, f p.1 = p.2)).card : ℝ) * B ^ P.card ≤
      ((Fintype.card α - P.card).factorial : ℝ) * ((Fintype.card α - P.card : ℕ) : ℝ) ^ P.card :=
    mul_le_mul h1 h2 (pow_nonneg hB0 _) (Nat.cast_nonneg _)
  exact le_trans hmul h3

/-- Unconditioned prescription bound in `ConfigSpace D r`. -/
theorem card_configSpace_prescribed_le (D : TwoPartDesign) (r : ℕ)
    (S : Finset (Prescription D r))
    [DecidablePred (fun Φ : ConfigSpace D r => ∀ e ∈ S, e.holds Φ)]
    (hS : (S.card : ℝ) ≤ D.pMin * (D.n r : ℝ)) :
    ((Finset.univ.filter (fun Φ : ConfigSpace D r => ∀ e ∈ S, e.holds Φ)).card : ℝ) *
      (D.pMin * (D.n r : ℝ) - (S.card : ℝ)) ^ S.card ≤
      (Fintype.card (ConfigSpace D r) : ℝ) := by
  let _ : DecidableEq (Prescription D r) := Classical.decEq _
  let SA : ∀ s : D.S, Finset (VA_at D r (s, true) × VA_at D r (s, false)) := fun s =>
    Finset.univ.filter (fun p => Prescription.inA s p.1 p.2 ∈ S)
  let SB : ∀ s : D.S, Finset (VB_at D r (s, true) × VB_at D r (s, false)) := fun s =>
    Finset.univ.filter (fun p => Prescription.inB s p.1 p.2 ∈ S)
  let embA : ∀ s : D.S, (VA_at D r (s, true) × VA_at D r (s, false)) ↪ Prescription D r :=
    fun s => ⟨fun p => Prescription.inA s p.1 p.2, fun a b h => by
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; cases h; rfl⟩
  let embB : ∀ s : D.S, (VB_at D r (s, true) × VB_at D r (s, false)) ↪ Prescription D r :=
    fun s => ⟨fun p => Prescription.inB s p.1 p.2, fun a b h => by
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; cases h; rfl⟩
  have hsum_card : (∑ s : D.S, (SA s).card) + (∑ s : D.S, (SB s).card) = S.card := by
    let partA : Finset (Prescription D r) :=
      Finset.univ.biUnion (fun s : D.S => (SA s).map (embA s))
    let partB : Finset (Prescription D r) :=
      Finset.univ.biUnion (fun s : D.S => (SB s).map (embB s))
    have hdisjA : Set.PairwiseDisjoint (↑(Finset.univ : Finset D.S))
        (fun s : D.S => (SA s).map (embA s)) := by
      intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [Finset.mem_map, embA] at he₁ he₂
      rcases he₁ with ⟨⟨x₁, y₁⟩, _, rfl⟩
      rcases he₂ with ⟨⟨x₂, y₂⟩, _, heq⟩
      injection heq with hs
      exact hne hs.symm
    have hdisjB : Set.PairwiseDisjoint (↑(Finset.univ : Finset D.S))
        (fun s : D.S => (SB s).map (embB s)) := by
      intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [Finset.mem_map, embB] at he₁ he₂
      rcases he₁ with ⟨⟨x₁, y₁⟩, _, rfl⟩
      rcases he₂ with ⟨⟨x₂, y₂⟩, _, heq⟩
      injection heq with hs
      exact hne hs.symm
    have hdisjAB : Disjoint partA partB := by
      rw [Finset.disjoint_left]
      intro e heA heB
      simp only [partA, partB, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
        embA, embB] at heA heB
      rcases heA with ⟨s₁, p₁, _, rfl⟩
      rcases heB with ⟨s₂, p₂, _, heq⟩
      cases heq
    have hunion : partA ∪ partB = S := by
      ext e
      simp only [Finset.mem_union, partA, partB, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_map, embA, embB, SA, SB, Finset.mem_filter]
      cases e with
      | inA s x y =>
        constructor
        · rintro (⟨s', p, hp, heq⟩ | ⟨s', p, hp, heq⟩)
          · cases heq; exact hp
          · cases heq
        · intro he
          exact Or.inl ⟨s, (x, y), he, rfl⟩
      | inB s x y =>
        constructor
        · rintro (⟨s', p, hp, heq⟩ | ⟨s', p, hp, heq⟩)
          · cases heq
          · cases heq; exact hp
        · intro he
          exact Or.inr ⟨s, (x, y), he, rfl⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisjAB]
    have hA : partA.card = ∑ s : D.S, (SA s).card := by
      rw [Finset.card_biUnion hdisjA]
      simp
    have hB : partB.card = ∑ s : D.S, (SB s).card := by
      rw [Finset.card_biUnion hdisjB]
      simp
    rw [hA, hB]
  let FA : ∀ s : D.S, Finset (VA_at D r (s, true) ≃ VA_at D r (s, false)) := fun s =>
    Finset.univ.filter (fun f => ∀ p ∈ SA s, f p.1 = p.2)
  let FB : ∀ s : D.S, Finset (VB_at D r (s, true) ≃ VB_at D r (s, false)) := fun s =>
    Finset.univ.filter (fun f => ∀ p ∈ SB s, f p.1 = p.2)
  let F : Finset (ConfigSpace D r) := Finset.univ.filter (fun Φ => ∀ e ∈ S, e.holds Φ)
  have hF_equiv : { Φ : ConfigSpace D r // Φ ∈ F } ≃
      ((∀ s : D.S, { f : VA_at D r (s, true) ≃ VA_at D r (s, false) // f ∈ FA s }) ×
       (∀ s : D.S, { g : VB_at D r (s, true) ≃ VB_at D r (s, false) // g ∈ FB s })) :=
    { toFun := fun ⟨Φ, hΦ⟩ =>
        (fun s => ⟨Φ.matchA s, by
            simp only [FA, Finset.mem_filter, Finset.mem_univ, true_and, SA]
            intro p hp
            exact (Finset.mem_filter.mp hΦ).2 (Prescription.inA s p.1 p.2) hp⟩,
         fun s => ⟨Φ.matchB s, by
            simp only [FB, Finset.mem_filter, Finset.mem_univ, true_and, SB]
            intro p hp
            exact (Finset.mem_filter.mp hΦ).2 (Prescription.inB s p.1 p.2) hp⟩)
      invFun := fun ⟨fA, fB⟩ =>
        ⟨⟨fun s => (fA s).1, fun s => (fB s).1⟩, by
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          intro e he
          cases e with
          | inA s x y =>
            have hf := (Finset.mem_filter.mp (fA s).2).2 (x, y) (by simp [SA, he])
            exact hf
          | inB s x y =>
            have hf := (Finset.mem_filter.mp (fB s).2).2 (x, y) (by simp [SB, he])
            exact hf⟩
      left_inv := fun ⟨Φ, _⟩ => by apply Subtype.ext; apply ConfigSpace.ext <;> rfl
      right_inv := fun ⟨fA, fB⟩ => by ext s <;> rfl }
  have hF_card : F.card = (∏ s : D.S, (FA s).card) * (∏ s : D.S, (FB s).card) := by
    have h1 : F.card = Fintype.card { Φ : ConfigSpace D r // Φ ∈ F } := (Fintype.card_coe F).symm
    rw [h1, Fintype.card_congr hF_equiv, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    simp [Fintype.card_coe]
  have hTot_card : Fintype.card (ConfigSpace D r) =
      (∏ s : D.S, Fintype.card (VA_at D r (s, true) ≃ VA_at D r (s, false))) *
      (∏ s : D.S, Fintype.card (VB_at D r (s, true) ≃ VB_at D r (s, false))) := by
    rw [Fintype.card_congr (ConfigSpace.equivProd D r), Fintype.card_prod,
      Fintype.card_pi, Fintype.card_pi]
  let B : ℝ := D.pMin * (D.n r : ℝ) - (S.card : ℝ)
  have hB0 : 0 ≤ B := sub_nonneg.mpr hS
  have hprodA : (∏ s : D.S, ((FA s).card : ℝ) * B ^ (SA s).card) ≤
      ∏ s : D.S, (Fintype.card (VA_at D r (s, true) ≃ VA_at D r (s, false)) : ℝ) := by
    apply real_prod_le_prod
    · intro s _
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB0 _)
    · intro s _
      have hle_S : (SA s).card ≤ S.card := by
        have h1 : (SA s).card ≤ ∑ s' : D.S, (SA s').card :=
          Finset.single_le_sum (f := fun s' => (SA s').card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
        omega
      have hB_le : B ≤ (Fintype.card (VA_at D r (s, true)) : ℝ) - ((SA s).card : ℝ) := by
        have hp := pMin_mul_n_le_card_VA_at D r (s, true)
        have hle_S' : ((SA s).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hle_S
        linarith
      exact card_equiv_prescribed_mul_le (card_VA_at_true_eq_false D r s) (SA s) B hB0 hB_le
  have hprodB : (∏ s : D.S, ((FB s).card : ℝ) * B ^ (SB s).card) ≤
      ∏ s : D.S, (Fintype.card (VB_at D r (s, true) ≃ VB_at D r (s, false)) : ℝ) := by
    apply real_prod_le_prod
    · intro s _
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB0 _)
    · intro s _
      have hle_S : (SB s).card ≤ S.card := by
        have h1 : (SB s).card ≤ ∑ s' : D.S, (SB s').card :=
          Finset.single_le_sum (f := fun s' => (SB s').card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
        omega
      have hB_le : B ≤ (Fintype.card (VB_at D r (s, true)) : ℝ) - ((SB s).card : ℝ) := by
        have hp := pMin_mul_n_le_card_VB_at D r (s, true)
        have hle_S' : ((SB s).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hle_S
        linarith
      exact card_equiv_prescribed_mul_le (card_VB_at_true_eq_false D r s) (SB s) B hB0 hB_le
  have hpow_split : B ^ S.card = (∏ s : D.S, B ^ (SA s).card) * (∏ s : D.S, B ^ (SB s).card) := by
    rw [← hsum_card, pow_add, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  change (F.card : ℝ) * B ^ S.card ≤ (Fintype.card (ConfigSpace D r) : ℝ)
  rw [hF_card, hTot_card, hpow_split]
  push_cast
  calc ((∏ s : D.S, ((FA s).card : ℝ)) * (∏ s : D.S, ((FB s).card : ℝ))) *
        ((∏ s : D.S, B ^ (SA s).card) * (∏ s : D.S, B ^ (SB s).card))
      = (∏ s : D.S, ((FA s).card : ℝ) * B ^ (SA s).card) *
        (∏ s : D.S, ((FB s).card : ℝ) * B ^ (SB s).card) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        ring
    _ ≤ (∏ s : D.S, (Fintype.card (VA_at D r (s, true) ≃ VA_at D r (s, false)) : ℝ)) *
        (∏ s : D.S, (Fintype.card (VB_at D r (s, true) ≃ VB_at D r (s, false)) : ℝ)) :=
        mul_le_mul hprodA hprodB
          (Finset.prod_nonneg (fun s _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB0 _)))
          (Finset.prod_nonneg (fun s _ => Nat.cast_nonneg _))

end UnconditionedPrescriptions

section ShortStubExpectation

/-- Convert an oriented edge triple `(u, l, v)` to the corresponding `Prescription D r`, if valid. -/
def edgePresc (D : TwoPartDesign) (r : ℕ)
    (u v : D.VA r ⊕ D.VB r) (l : SignedLetter D.S) : Option (Prescription D r) :=
  match u, v, l with
  | Sum.inl x, Sum.inl y, (s, true) =>
    if h : (s, true) ∈ D.linkA r x ∧ (s, false) ∈ D.linkA r y then
      some (Prescription.inA s ⟨x, h.1⟩ ⟨y, h.2⟩)
    else none
  | Sum.inl x, Sum.inl y, (s, false) =>
    if h : (s, true) ∈ D.linkA r y ∧ (s, false) ∈ D.linkA r x then
      some (Prescription.inA s ⟨y, h.1⟩ ⟨x, h.2⟩)
    else none
  | Sum.inr x, Sum.inr y, (s, true) =>
    if h : (s, true) ∈ D.linkB r x ∧ (s, false) ∈ D.linkB r y then
      some (Prescription.inB s ⟨x, h.1⟩ ⟨y, h.2⟩)
    else none
  | Sum.inr x, Sum.inr y, (s, false) =>
    if h : (s, true) ∈ D.linkB r y ∧ (s, false) ∈ D.linkB r x then
      some (Prescription.inB s ⟨y, h.1⟩ ⟨x, h.2⟩)
    else none
  | _, _, _ => none

lemma edgePresc_of_step (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    (u v : D.VA r ⊕ D.VB r) (l : SignedLetter D.S)
    (hstep : (configGraph D r Φ).step u l = some v) :
    ∃ e : Prescription D r, edgePresc D r u v l = some e ∧ e.holds Φ := by
  cases u with
  | inl x =>
    cases l with
    | mk s b =>
      cases b
      · simp only [configGraph, configStep_inl_false] at hstep
        split_ifs at hstep with hmem
        have hv : v = Sum.inl ((Φ.matchA s).symm ⟨x, hmem⟩).1 := (Option.some.inj hstep).symm
        subst hv
        have hy : (s, true) ∈ D.linkA r ((Φ.matchA s).symm ⟨x, hmem⟩).1 :=
          ((Φ.matchA s).symm ⟨x, hmem⟩).2
        refine ⟨Prescription.inA s ((Φ.matchA s).symm ⟨x, hmem⟩) ⟨x, hmem⟩, ?_, ?_⟩
        · simp [edgePresc, hy, hmem]
        · simp [Prescription.holds]
      · simp only [configGraph, configStep_inl_true] at hstep
        split_ifs at hstep with hmem
        have hv : v = Sum.inl (Φ.matchA s ⟨x, hmem⟩).1 := (Option.some.inj hstep).symm
        subst hv
        have hy : (s, false) ∈ D.linkA r (Φ.matchA s ⟨x, hmem⟩).1 := (Φ.matchA s ⟨x, hmem⟩).2
        refine ⟨Prescription.inA s ⟨x, hmem⟩ (Φ.matchA s ⟨x, hmem⟩), ?_, ?_⟩
        · simp [edgePresc, hmem, hy]
        · simp [Prescription.holds]
  | inr x =>
    cases l with
    | mk s b =>
      cases b
      · simp only [configGraph, configStep_inr_false] at hstep
        split_ifs at hstep with hmem
        have hv : v = Sum.inr ((Φ.matchB s).symm ⟨x, hmem⟩).1 := (Option.some.inj hstep).symm
        subst hv
        have hy : (s, true) ∈ D.linkB r ((Φ.matchB s).symm ⟨x, hmem⟩).1 :=
          ((Φ.matchB s).symm ⟨x, hmem⟩).2
        refine ⟨Prescription.inB s ((Φ.matchB s).symm ⟨x, hmem⟩) ⟨x, hmem⟩, ?_, ?_⟩
        · simp [edgePresc, hy, hmem]
        · simp [Prescription.holds]
      · simp only [configGraph, configStep_inr_true] at hstep
        split_ifs at hstep with hmem
        have hv : v = Sum.inr (Φ.matchB s ⟨x, hmem⟩).1 := (Option.some.inj hstep).symm
        subst hv
        have hy : (s, false) ∈ D.linkB r (Φ.matchB s ⟨x, hmem⟩).1 := (Φ.matchB s ⟨x, hmem⟩).2
        refine ⟨Prescription.inB s ⟨x, hmem⟩ (Φ.matchB s ⟨x, hmem⟩), ?_, ?_⟩
        · simp [edgePresc, hmem, hy]
        · simp [Prescription.holds]

lemma edgePresc_eq_iff {D : TwoPartDesign} {r : ℕ}
    {u₁ v₁ u₂ v₂ : D.VA r ⊕ D.VB r} {l₁ l₂ : SignedLetter D.S} {e : Prescription D r}
    (h1 : edgePresc D r u₁ v₁ l₁ = some e) (h2 : edgePresc D r u₂ v₂ l₂ = some e) :
    (u₁ = u₂ ∧ v₁ = v₂ ∧ l₁ = l₂) ∨ (u₁ = v₂ ∧ v₁ = u₂ ∧ l₁ = invLetter l₂) := by
  cases u₁ <;> cases v₁ <;> cases l₁ with
  | mk s₁ b₁ =>
    cases b₁ <;> simp only [edgePresc] at h1
    all_goals try (cases h1)
    all_goals split_ifs at h1 with hm1
    all_goals cases h1
    all_goals (
      cases u₂ <;> cases v₂ <;> cases l₂ with
      | mk s₂ b₂ =>
        cases b₂ <;> simp only [edgePresc] at h2
        all_goals try (cases h2)
        all_goals split_ifs at h2 with hm2
        all_goals cases h2
        all_goals simp [invLetter]
    )

/-- Raw cycle data of length `k`: vertex sequence and signed-letter sequence. -/
abbrev CycleData (D : TwoPartDesign) (r k : ℕ) : Type :=
  (Fin k → (D.VA r ⊕ D.VB r)) × (Fin k → SignedLetter D.S)

/-- Finset of prescriptions induced by a `CycleData` of length `k > 0`. -/
noncomputable def cdPrescs (D : TwoPartDesign) (r k : ℕ) (hk : 0 < k)
    (cd : CycleData D r k) : Finset (Prescription D r) := by
  classical
  exact Finset.univ.biUnion (fun i : Fin k =>
    (edgePresc D r (cd.1 i) (cd.1 ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩) (cd.2 i)).toFinset)

/-- Expected short-stub count bound summed over all configurations `Φ : ConfigSpace D r`. -/
theorem sum_shortStubs_card_le (D : TwoPartDesign) (r L : ℕ)
    (hL_half : (L : ℝ) ≤ D.pMin * (D.n r : ℝ) / 2) :
    ∑ Φ : ConfigSpace D r, ((shortStubs D r L Φ).card : ℝ) ≤
      (Fintype.card (ConfigSpace D r) : ℝ) * shortExpBound D L := by
  classical
  -- For each Φ, bound (shortStubs D r L Φ).card by summing over k ∈ [1, L) of realized CycleData
  have hpoint : ∀ Φ : ConfigSpace D r,
      (shortStubs D r L Φ).card ≤
        ∑ k ∈ Finset.Ico 1 L,
          if hk : 0 < k then
            (Finset.univ.filter (fun cd : CycleData D r k =>
              (cdPrescs D r k hk cd).card = k ∧
              ∀ e ∈ cdPrescs D r k hk cd, e.holds Φ)).card
          else 0 := by
    intro Φ
    -- Map each u ∈ shortStubs to a pair ⟨k, cd⟩ with k ∈ Ico 1 L and cd realized in Φ
    have hex_cd : ∀ u ∈ shortStubs D r L Φ,
        ∃ (k : ℕ) (hk1 : 1 ≤ k) (hkL : k < L) (cd : CycleData D r k),
          (cdPrescs D r k (by omega) cd).card = k ∧
          (∀ e ∈ cdPrescs D r k (by omega) cd, e.holds Φ) ∧
          cd.1 ⟨0, by omega⟩ = (u.edge Φ).src ∧
          cd.2 ⟨0, by omega⟩ = (u.edge Φ).letter := by
      intro u hu
      rw [mem_shortStubs] at hu
      rcases hu with ⟨p, hp, hplen, hmem⟩
      -- Obtain a simple cycle q of length < L with q[0] = u.edge Φ
      have hq_ex : ∃ q : List (OrientedEdge (configGraph D r Φ)),
          IsSimpleCycle (configGraph D r Φ) q ∧ q.length < L ∧
          ∃ hqpos : 0 < q.length, q[0]'hqpos = u.edge Φ := by
        have hpos_p : 0 < p.length := List.length_pos_of_ne_nil hp.1.1.1.1
        rcases hmem with h1 | h2
        · rcases List.mem_iff_getElem.mp h1 with ⟨idx, hidx, hget⟩
          refine ⟨p.rotate idx, rotate_isSimpleCycle _ p hp idx, by simpa using hplen,
            by simpa using hpos_p, ?_⟩
          rw [rotate_getElem p idx 0 (by simpa using hpos_p)]
          have hmod : (0 + idx) % p.length = idx := by rw [Nat.zero_add, Nat.mod_eq_of_lt hidx]
          have h0 : p[(0 + idx) % p.length]'(Nat.mod_lt _ hpos_p) = p[idx]'hidx := by
            simp only [hmod]
          rw [h0, hget]
        · have hmem_rev : u.edge Φ ∈ revPath p := by
            simp only [revPath, List.mem_reverse, List.mem_map]
            exact ⟨(u.edge Φ).rev, h2, OrientedEdge.rev_rev _⟩
          rcases List.mem_iff_getElem.mp hmem_rev with ⟨idx, hidx, hget⟩
          let pr := revPath p
          have hpr_sc : IsSimpleCycle (configGraph D r Φ) pr := revPath_isSimpleCycle _ p hp
          have hpr_len : pr.length < L := by simpa [pr, revPath_length] using hplen
          have hpr_pos : 0 < pr.length := by simpa [pr, revPath_length] using hpos_p
          refine ⟨pr.rotate idx, rotate_isSimpleCycle _ pr hpr_sc idx, by simpa using hpr_len,
            by simpa using hpr_pos, ?_⟩
          rw [rotate_getElem pr idx 0 (by simpa using hpr_pos)]
          have hmod : (0 + idx) % pr.length = idx := by rw [Nat.zero_add, Nat.mod_eq_of_lt hidx]
          have h0 : pr[(0 + idx) % pr.length]'(Nat.mod_lt _ hpr_pos) = pr[idx]'hidx := by
            simp only [hmod]
          rw [h0, hget]
      rcases hq_ex with ⟨q, hq, hqlen, hqpos, hq0⟩
      let k := q.length
      have hk : 0 < k := hqpos
      let cd : CycleData D r k := (fun i => (q[i.1]'i.2).src, fun i => (q[i.1]'i.2).letter)
      have hdst_mod : ∀ i : Fin k,
          (q[i.1]'i.2).dst = cd.1 ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩ := by
        intro i
        dsimp only [cd]
        by_cases hlast : i.1 + 1 < k
        · have hmod : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt hlast
          have h0 : (q[(i.1 + 1) % k]'(Nat.mod_lt _ hk)).src = (q[i.1 + 1]'hlast).src := by
            simp only [hmod]
          rw [h0]
          exact (hq.1.1.1.2 i.1 hlast).symm
        · have hi_eq : i.1 = k - 1 := by omega
          have hmod : (i.1 + 1) % k = 0 := by
            have : i.1 + 1 = k := by omega
            rw [this, Nat.mod_self]
          have h0 : (q[(i.1 + 1) % k]'(Nat.mod_lt _ hk)).src = (q[0]'hk).src := by simp only [hmod]
          have h1 : (q[i.1]'i.2).dst = (q[k - 1]'(Nat.sub_lt hk Nat.zero_lt_one)).dst := by
            simp only [hi_eq]
          rw [h0, h1]
          exact (hq.1.2 hk).1.symm
      -- Every edge i gives a holding prescription e_i
      have hedge : ∀ i : Fin k, ∃ e : Prescription D r,
          edgePresc D r (cd.1 i) (cd.1 ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩) (cd.2 i) = some e ∧
          e.holds Φ := by
        intro i
        have hst : (configGraph D r Φ).step (cd.1 i) (cd.2 i) =
            some (cd.1 ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩) := by
          rw [← hdst_mod i]
          exact (q[i.1]'i.2).hstep
        exact edgePresc_of_step D r Φ _ _ _ hst
      choose ef hef_eq hef_holds using hedge
      -- All k prescriptions ef i are pairwise distinct
      have hef_inj : Function.Injective ef := by
        intro i j hij
        have heq := edgePresc_eq_iff (hef_eq i) (hij ▸ hef_eq j)
        have hnd := List.nodup_iff_injective_getElem.mp hq.2
        have hsrc_inj : ∀ a b : Fin k, cd.1 a = cd.1 b → a = b := by
          intro a b hab
          have hfin := hnd (a₁ := ⟨a.1, by simp [k]⟩) (a₂ := ⟨b.1, by simp [k]⟩)
            (by simpa [cd] using hab)
          have hval : a.1 = b.1 := congrArg (fun x : Fin (q.map OrientedEdge.src).length => x.1) hfin
          exact Fin.ext hval
        rcases heq with ⟨hsrc, _, _⟩ | ⟨huv, hvu, hl⟩
        · exact hsrc_inj i j hsrc
        · have h1 : i = ⟨(j.1 + 1) % k, Nat.mod_lt _ hk⟩ := hsrc_inj _ _ huv
          have h2 : ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩ = j := hsrc_inj _ _ hvu
          have hi_val : i.1 = (j.1 + 1) % k := congrArg Fin.val h1
          have hj_val : (i.1 + 1) % k = j.1 := congrArg Fin.val h2
          -- Contradicts cyclical immersion of q at j → i
          by_cases hlast : j.1 + 1 < k
          · have hi_eq : i.1 = j.1 + 1 := by rwa [Nat.mod_eq_of_lt hlast] at hi_val
            have himm := hq.1.1.2 j.1 hlast
            have hl' : (q[j.1 + 1]'hlast).letter = invLetter (q[j.1]'j.2).letter := by
              have h0 : (q[i.1]'i.2).letter = (q[j.1 + 1]'hlast).letter := by simp only [hi_eq]
              rw [← h0]
              exact hl
            exact absurd hl' himm
          · have hj_eq : j.1 = k - 1 := by omega
            have hi_eq : i.1 = 0 := by
              have hsum : j.1 + 1 = k := by omega
              rw [hsum, Nat.mod_self] at hi_val
              exact hi_val
            have himm := (hq.1.2 hk).2
            have h0 : (q[i.1]'i.2).letter = (q[0]'hk).letter := by simp only [hi_eq]
            have h1 : (q[j.1]'j.2).letter = (q[k - 1]'(Nat.sub_lt hk Nat.zero_lt_one)).letter := by
              simp only [hj_eq]
            rw [← h0, ← h1] at himm
            exact absurd hl himm
      have hcd_eq : cdPrescs D r k hk cd = Finset.univ.image ef := by
        ext e
        simp only [cdPrescs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨i, hi⟩
          rw [hef_eq i, Option.toFinset_some, Finset.mem_singleton] at hi
          exact ⟨i, hi.symm⟩
        · rintro ⟨i, rfl⟩
          refine ⟨i, ?_⟩
          rw [hef_eq i, Option.toFinset_some, Finset.mem_singleton]
      have hcard_k : (cdPrescs D r k hk cd).card = k := by
        rw [hcd_eq, Finset.card_image_of_injective _ hef_inj, Finset.card_univ, Fintype.card_fin]
      have hholds_all : ∀ e ∈ cdPrescs D r k hk cd, e.holds Φ := by
        intro e he
        rw [hcd_eq, Finset.mem_image] at he
        rcases he with ⟨i, _, rfl⟩
        exact hef_holds i
      refine ⟨k, hk, hqlen, cd, hcard_k, hholds_all, ?_, ?_⟩
      · simp [cd, hq0]
      · simp [cd, hq0]
    -- Repackage hex_cd into a single existential over Σ k : ℕ, CycleData D r k
    have hex_sig : ∀ u ∈ shortStubs D r L Φ,
        ∃ x : Σ k : ℕ, CycleData D r k,
          ∃ (hk1 : 1 ≤ x.1), x.1 < L ∧
            (cdPrescs D r x.1 (by omega) x.2).card = x.1 ∧
            (∀ e ∈ cdPrescs D r x.1 (by omega) x.2, e.holds Φ) ∧
            x.2.1 ⟨0, by omega⟩ = (u.edge Φ).src ∧
            x.2.2 ⟨0, by omega⟩ = (u.edge Φ).letter := by
      intro u hu
      rcases hex_cd u hu with ⟨k, hk1, hkL, cd, hcard, hholds, hsrc, hlet⟩
      exact ⟨⟨k, cd⟩, hk1, hkL, hcard, hholds, hsrc, hlet⟩
    -- Use Finset.card_le_card_of_injOn into sigma type over k ∈ Ico 1 L
    let target : Finset (Σ k : ℕ, CycleData D r k) :=
      (Finset.Ico 1 L).sigma (fun k =>
        if hk : 0 < k then
          Finset.univ.filter (fun cd : CycleData D r k =>
            (cdPrescs D r k hk cd).card = k ∧ ∀ e ∈ cdPrescs D r k hk cd, e.holds Φ)
        else ∅)
    have htarget_card : target.card = ∑ k ∈ Finset.Ico 1 L,
        if hk : 0 < k then
          (Finset.univ.filter (fun cd : CycleData D r k =>
            (cdPrescs D r k hk cd).card = k ∧ ∀ e ∈ cdPrescs D r k hk cd, e.holds Φ)).card
        else 0 := by
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> simp
    rw [← htarget_card]
    let f : PosStub D r → Σ k : ℕ, CycleData D r k := fun u =>
      if hu : u ∈ shortStubs D r L Φ then (hex_sig u hu).choose
      else ⟨0, (fun i => i.elim0, fun i => i.elim0)⟩
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro u hu
      have hu' : u ∈ shortStubs D r L Φ := hu
      have hspec := (hex_sig u hu').choose_spec
      rcases hspec with ⟨hk1, hkL, hcard, hholds, _, _⟩
      simp only [Finset.mem_coe, f, hu', ↓reduceDIte, target, Finset.mem_sigma, Finset.mem_Ico]
      refine ⟨⟨hk1, hkL⟩, ?_⟩
      have hkpos : 0 < (hex_sig u hu').choose.1 := by omega
      simp only [hkpos, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hcard, hholds⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have hu₁' : u₁ ∈ shortStubs D r L Φ := hu₁
      have hu₂' : u₂ ∈ shortStubs D r L Φ := hu₂
      simp only [f, hu₁', hu₂', ↓reduceDIte] at heq
      rcases (hex_sig u₁ hu₁').choose_spec with ⟨hk1, _, _, _, hsrc1, hlet1⟩
      rcases (hex_sig u₂ hu₂').choose_spec with ⟨hk2, _, _, _, hsrc2, hlet2⟩
      have hsrc_eq : (u₁.edge Φ).src = (u₂.edge Φ).src := by
        rw [← hsrc1, ← hsrc2]
        have : ∀ (x₁ x₂ : Σ k : ℕ, CycleData D r k) (h : x₁ = x₂)
            (h1 : 0 < x₁.1) (h2 : 0 < x₂.1), x₁.2.1 ⟨0, h1⟩ = x₂.2.1 ⟨0, h2⟩ := by
          intro x₁ x₂ h h1 h2; subst h; rfl
        exact this _ _ heq (by omega) (by omega)
      have hlet_eq : (u₁.edge Φ).letter = (u₂.edge Φ).letter := by
        rw [← hlet1, ← hlet2]
        have : ∀ (x₁ x₂ : Σ k : ℕ, CycleData D r k) (h : x₁ = x₂)
            (h1 : 0 < x₁.1) (h2 : 0 < x₂.1), x₁.2.2 ⟨0, h1⟩ = x₂.2.2 ⟨0, h2⟩ := by
          intro x₁ x₂ h h1 h2; subst h; rfl
        exact this _ _ heq (by omega) (by omega)
      cases u₁ with
      | inl p1 =>
        rcases p1 with ⟨s1, x1⟩
        cases u₂ with
        | inl p2 =>
          rcases p2 with ⟨s2, x2⟩
          simp only [PosStub.edge] at hsrc_eq hlet_eq
          have hs : s1 = s2 := congrArg Prod.fst hlet_eq
          subst hs
          have hx : x1 = x2 := Subtype.ext (Sum.inl.inj hsrc_eq)
          subst hx
          rfl
        | inr p2 =>
          simp only [PosStub.edge] at hsrc_eq
          cases hsrc_eq
      | inr p1 =>
        rcases p1 with ⟨s1, y1⟩
        cases u₂ with
        | inl p2 =>
          simp only [PosStub.edge] at hsrc_eq
          cases hsrc_eq
        | inr p2 =>
          rcases p2 with ⟨s2, y2⟩
          simp only [PosStub.edge] at hsrc_eq hlet_eq
          have hs : s1 = s2 := congrArg Prod.fst hlet_eq
          subst hs
          have hy : y1 = y2 := Subtype.ext (Sum.inr.inj hsrc_eq)
          subst hy
          rfl
  -- Now sum over Φ and swap sums
  have hsum1 : ∑ Φ : ConfigSpace D r, ((shortStubs D r L Φ).card : ℝ) ≤
      ∑ k ∈ Finset.Ico 1 L,
        if hk : 0 < k then
          ∑ cd ∈ Finset.univ.filter (fun cd : CycleData D r k => (cdPrescs D r k hk cd).card = k),
            ((Finset.univ.filter (fun Φ : ConfigSpace D r =>
              ∀ e ∈ cdPrescs D r k hk cd, e.holds Φ)).card : ℝ)
        else 0 := by
    calc ∑ Φ : ConfigSpace D r, ((shortStubs D r L Φ).card : ℝ)
        ≤ ∑ Φ : ConfigSpace D r, ∑ k ∈ Finset.Ico 1 L,
            ((if hk : 0 < k then
                (Finset.univ.filter (fun cd : CycleData D r k =>
                  (cdPrescs D r k hk cd).card = k ∧
                  ∀ e ∈ cdPrescs D r k hk cd, e.holds Φ)).card
              else 0 : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro Φ _
          have hp := hpoint Φ
          have hp' : ((shortStubs D r L Φ).card : ℝ) ≤
              ((∑ k ∈ Finset.Ico 1 L,
                if hk : 0 < k then
                  (Finset.univ.filter (fun cd : CycleData D r k =>
                    (cdPrescs D r k hk cd).card = k ∧
                    ∀ e ∈ cdPrescs D r k hk cd, e.holds Φ)).card
                else 0 : ℕ) : ℝ) := by exact_mod_cast hp
          simpa [Nat.cast_sum] using hp'
      _ = ∑ k ∈ Finset.Ico 1 L, ∑ Φ : ConfigSpace D r,
            ((if hk : 0 < k then
                (Finset.univ.filter (fun cd : CycleData D r k =>
                  (cdPrescs D r k hk cd).card = k ∧
                  ∀ e ∈ cdPrescs D r k hk cd, e.holds Φ)).card
              else 0 : ℕ) : ℝ) := Finset.sum_comm
      _ = ∑ k ∈ Finset.Ico 1 L,
            if hk : 0 < k then
              ∑ cd ∈ Finset.univ.filter (fun cd : CycleData D r k => (cdPrescs D r k hk cd).card = k),
                ((Finset.univ.filter (fun Φ : ConfigSpace D r =>
                  ∀ e ∈ cdPrescs D r k hk cd, e.holds Φ)).card : ℝ)
            else 0 := by
          apply Finset.sum_congr rfl
          intro k _
          split_ifs with hk
          · have hnat : ∑ Φ : ConfigSpace D r,
                (Finset.univ.filter (fun cd : CycleData D r k =>
                  (cdPrescs D r k hk cd).card = k ∧
                  ∀ e ∈ cdPrescs D r k hk cd, e.holds Φ)).card =
                ∑ cd ∈ Finset.univ.filter (fun cd : CycleData D r k => (cdPrescs D r k hk cd).card = k),
                  (Finset.univ.filter (fun Φ : ConfigSpace D r =>
                    ∀ e ∈ cdPrescs D r k hk cd, e.holds Φ)).card := by
              simp only [Finset.card_filter]
              rw [Finset.sum_comm]
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro cd _
              by_cases hc : (cdPrescs D r k hk cd).card = k
              · simp [hc]
              · simp [hc]
            exact_mod_cast hnat
          · simp
  -- Bound each k-term
  have hterm : ∀ k ∈ Finset.Ico 1 L,
      (if hk : 0 < k then
        ∑ cd ∈ Finset.univ.filter (fun cd : CycleData D r k => (cdPrescs D r k hk cd).card = k),
          ((Finset.univ.filter (fun Φ : ConfigSpace D r =>
            ∀ e ∈ cdPrescs D r k hk cd, e.holds Φ)).card : ℝ)
      else 0) ≤
      (Fintype.card (ConfigSpace D r) : ℝ) *
        (2 * (Fintype.card (SignedLetter D.S) : ℝ) / D.pMin) ^ L := by
    intro k hk_mem
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk_mem).1
    have hkL : k < L := (Finset.mem_Ico.mp hk_mem).2
    have hk : 0 < k := by omega
    simp only [hk, ↓reduceDIte]
    have hn_pos : 0 < (D.n r : ℝ) := by
      have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
      have hp := D.hpMin_pos
      nlinarith
    have hbase_pos : 0 < D.pMin * (D.n r : ℝ) / 2 := by
      have hp := D.hpMin_pos
      positivity
    have hk_le : (k : ℝ) ≤ D.pMin * (D.n r : ℝ) / 2 := by
      have : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt hkL
      linarith
    have hcd_bound : ∀ cd ∈ Finset.univ.filter (fun cd : CycleData D r k => (cdPrescs D r k hk cd).card = k),
        ((Finset.univ.filter (fun Φ : ConfigSpace D r =>
          ∀ e ∈ cdPrescs D r k hk cd, e.holds Φ)).card : ℝ) ≤
        (Fintype.card (ConfigSpace D r) : ℝ) * (2 / (D.pMin * (D.n r : ℝ))) ^ k := by
      intro cd hcd
      have hcard_k : (cdPrescs D r k hk cd).card = k := (Finset.mem_filter.mp hcd).2
      have hpresc := card_configSpace_prescribed_le D r (cdPrescs D r k hk cd)
        (by rw [hcard_k]; linarith)
      rw [hcard_k] at hpresc
      have hdiff_ge : D.pMin * (D.n r : ℝ) / 2 ≤ D.pMin * (D.n r : ℝ) - (k : ℝ) := by linarith
      have hpow_ge : (D.pMin * (D.n r : ℝ) / 2) ^ k ≤ (D.pMin * (D.n r : ℝ) - (k : ℝ)) ^ k :=
        pow_le_pow_left₀ (le_of_lt hbase_pos) hdiff_ge k
      have hmul : ((Finset.univ.filter (fun Φ : ConfigSpace D r =>
          ∀ e ∈ cdPrescs D r k hk cd, e.holds Φ)).card : ℝ) * (D.pMin * (D.n r : ℝ) / 2) ^ k ≤
          (Fintype.card (ConfigSpace D r) : ℝ) := by
        calc _ ≤ ((Finset.univ.filter (fun Φ : ConfigSpace D r =>
              ∀ e ∈ cdPrescs D r k hk cd, e.holds Φ)).card : ℝ) *
              (D.pMin * (D.n r : ℝ) - (k : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_left hpow_ge (Nat.cast_nonneg _)
          _ ≤ (Fintype.card (ConfigSpace D r) : ℝ) := hpresc
      have hinv : (2 / (D.pMin * (D.n r : ℝ))) ^ k = ((D.pMin * (D.n r : ℝ) / 2) ^ k)⁻¹ := by
        rw [← inv_pow, inv_div]
      rw [hinv]
      exact (le_mul_inv_iff₀ (pow_pos hbase_pos k)).mpr hmul
    have hcard_cd : ((Finset.univ.filter (fun cd : CycleData D r k =>
        (cdPrescs D r k hk cd).card = k)).card : ℝ) ≤
        (D.n r : ℝ) ^ k * (Fintype.card (SignedLetter D.S) : ℝ) ^ k := by
      have h1 : (Finset.univ.filter (fun cd : CycleData D r k =>
          (cdPrescs D r k hk cd).card = k)).card ≤ Fintype.card (CycleData D r k) :=
        Finset.card_le_univ _
      have h2 : Fintype.card (CycleData D r k) =
          (D.n r) ^ k * (Fintype.card (SignedLetter D.S)) ^ k := by
        dsimp only [CycleData]
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_sum, TwoPartDesign.n]
      rw [h2] at h1
      exact_mod_cast h1
    have hA_ge1 : (1 : ℝ) ≤ 2 * (Fintype.card (SignedLetter D.S) : ℝ) / D.pMin := by
      have hS : 1 ≤ Fintype.card D.S := Fintype.card_pos_iff.mpr D.nonemptyS
      have hT : (2 : ℝ) ≤ (Fintype.card (SignedLetter D.S) : ℝ) := by
        have hc : Fintype.card (SignedLetter D.S) = Fintype.card D.S * 2 := by
          rw [Fintype.card_prod, Fintype.card_bool]
        rw [hc]
        have hS' : (1 : ℝ) ≤ (Fintype.card D.S : ℝ) := by exact_mod_cast hS
        push_cast
        linarith
      rw [le_div_iff₀ D.hpMin_pos]
      have := D.hpMin_le_one
      linarith
    calc ∑ cd ∈ Finset.univ.filter (fun cd : CycleData D r k => (cdPrescs D r k hk cd).card = k),
          ((Finset.univ.filter (fun Φ : ConfigSpace D r =>
            ∀ e ∈ cdPrescs D r k hk cd, e.holds Φ)).card : ℝ)
        ≤ ∑ _cd ∈ Finset.univ.filter (fun cd : CycleData D r k => (cdPrescs D r k hk cd).card = k),
            (Fintype.card (ConfigSpace D r) : ℝ) * (2 / (D.pMin * (D.n r : ℝ))) ^ k :=
          Finset.sum_le_sum hcd_bound
      _ = ((Finset.univ.filter (fun cd : CycleData D r k =>
            (cdPrescs D r k hk cd).card = k)).card : ℝ) *
            ((Fintype.card (ConfigSpace D r) : ℝ) * (2 / (D.pMin * (D.n r : ℝ))) ^ k) := by
          simp
      _ ≤ ((D.n r : ℝ) ^ k * (Fintype.card (SignedLetter D.S) : ℝ) ^ k) *
            ((Fintype.card (ConfigSpace D r) : ℝ) * (2 / (D.pMin * (D.n r : ℝ))) ^ k) :=
          mul_le_mul_of_nonneg_right hcard_cd (by
            have := D.hpMin_pos
            positivity)
      _ = (Fintype.card (ConfigSpace D r) : ℝ) *
            (2 * (Fintype.card (SignedLetter D.S) : ℝ) / D.pMin) ^ k := by
          have hp_ne : D.pMin ≠ 0 := ne_of_gt D.hpMin_pos
          have hn_ne : (D.n r : ℝ) ≠ 0 := ne_of_gt hn_pos
          have hpow : (D.n r : ℝ) ^ k * (Fintype.card (SignedLetter D.S) : ℝ) ^ k *
              (2 / (D.pMin * (D.n r : ℝ))) ^ k =
              (2 * (Fintype.card (SignedLetter D.S) : ℝ) / D.pMin) ^ k := by
            rw [← mul_pow, ← mul_pow]
            congr 1
            field_simp
          rw [← hpow]
          ring
      _ ≤ (Fintype.card (ConfigSpace D r) : ℝ) *
            (2 * (Fintype.card (SignedLetter D.S) : ℝ) / D.pMin) ^ L :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA_ge1 (le_of_lt hkL)) (Nat.cast_nonneg _)
  have hsum2 : ∑ k ∈ Finset.Ico 1 L,
      (if hk : 0 < k then
        ∑ cd ∈ Finset.univ.filter (fun cd : CycleData D r k => (cdPrescs D r k hk cd).card = k),
          ((Finset.univ.filter (fun Φ : ConfigSpace D r =>
            ∀ e ∈ cdPrescs D r k hk cd, e.holds Φ)).card : ℝ)
      else 0) ≤
      (Fintype.card (ConfigSpace D r) : ℝ) * shortExpBound D L := by
    calc _ ≤ ∑ _k ∈ Finset.Ico 1 L,
            (Fintype.card (ConfigSpace D r) : ℝ) *
              (2 * (Fintype.card (SignedLetter D.S) : ℝ) / D.pMin) ^ L :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Ico 1 L).card : ℝ) *
            ((Fintype.card (ConfigSpace D r) : ℝ) *
              (2 * (Fintype.card (SignedLetter D.S) : ℝ) / D.pMin) ^ L) := by simp
      _ ≤ (L : ℝ) * ((Fintype.card (ConfigSpace D r) : ℝ) *
            (2 * (Fintype.card (SignedLetter D.S) : ℝ) / D.pMin) ^ L) := by
          apply mul_le_mul_of_nonneg_right _ (by
            have := D.hpMin_pos
            positivity)
          have hcard_le : (Finset.Ico 1 L).card ≤ L := by
            rw [Nat.card_Ico]
            omega
          exact_mod_cast hcard_le
      _ = (Fintype.card (ConfigSpace D r) : ℝ) * shortExpBound D L := by
          dsimp only [shortExpBound]
          ring
  exact le_trans hsum1 hsum2

lemma exists_config_shortStubs_le (D : TwoPartDesign) (r L : ℕ)
    (hL_half : (L : ℝ) ≤ D.pMin * (D.n r : ℝ) / 2) :
    ∃ Φ : ConfigSpace D r, ((shortStubs D r L Φ).card : ℝ) ≤ shortExpBound D L := by
  have hne : (Finset.univ : Finset (ConfigSpace D r)).Nonempty := by
    rcases configSpace_nonempty D r with ⟨Φ⟩
    exact ⟨Φ, Finset.mem_univ Φ⟩
  have hsum := sum_shortStubs_card_le D r L hL_half
  by_contra hno
  push Not at hno
  have hgt : (Fintype.card (ConfigSpace D r) : ℝ) * shortExpBound D L <
      ∑ Φ : ConfigSpace D r, ((shortStubs D r L Φ).card : ℝ) := by
    calc (Fintype.card (ConfigSpace D r) : ℝ) * shortExpBound D L
        = ∑ _Φ ∈ (Finset.univ : Finset (ConfigSpace D r)), shortExpBound D L := by simp
      _ < ∑ Φ ∈ (Finset.univ : Finset (ConfigSpace D r)), ((shortStubs D r L Φ).card : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hne (fun Φ _ => hno Φ)
  linarith

end ShortStubExpectation

section IterativeSwitching

/-- Iterative McKay switching: any configuration with `K` short stubs can be switched
    into `GirthConfigs D r L` whenever `K + switchBadBound D L < pMin * n_r`. -/
theorem exists_girthConfig_of_shortStubs_le (D : TwoPartDesign) (r L : ℕ)
    (K : ℕ) (hK : (K : ℝ) + (switchBadBound D L : ℝ) < D.pMin * (D.n r : ℝ))
    (Φ₀ : ConfigSpace D r) (hΦ₀ : (shortStubs D r L Φ₀).card ≤ K) :
    (GirthConfigs D r L).Nonempty := by
  classical
  have hmain : ∀ m : ℕ, ∀ Φ : ConfigSpace D r,
      (shortStubs D r L Φ).card = m → m ≤ K → (GirthConfigs D r L).Nonempty := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro Φ hm hleK
      by_cases hm0 : m = 0
      · subst hm0
        have hempty : shortStubs D r L Φ = ∅ := Finset.card_eq_zero.mp hm
        have hg : GirthGe (configGraph D r Φ) L := (shortStubs_eq_empty_iff D r L Φ).mp hempty
        refine ⟨Φ, ?_⟩
        simp only [GirthConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hg
      · have hne : (shortStubs D r L Φ).Nonempty := Finset.card_pos.mp (by omega)
        rcases hne with ⟨u, hu⟩
        cases u with
        | inl pA =>
          rcases pA with ⟨s, x⟩
          let Γ := configGraph D r Φ
          let B := graphBall Γ (2 * L) (Sum.inl x.1) ∪
            graphBall Γ (2 * L) (Sum.inl (Φ.matchA s x).1)
          let near : Finset (VA_at D r (s, true)) :=
            Finset.univ.filter (fun x' => Sum.inl x'.1 ∈ B ∨ Sum.inl (Φ.matchA s x').1 ∈ B)
          let shA : Finset (VA_at D r (s, true)) :=
            Finset.univ.filter (fun x' => Sum.inl ⟨s, x'⟩ ∈ shortStubs D r L Φ)
          have hnear : near.card ≤ switchBadBound D L := by
            convert card_near_A D r L Φ s x.1 (Φ.matchA s x).1
          have hshA : shA.card ≤ m := by
            rw [← hm]
            refine Finset.card_le_card_of_injOn (fun x' => (Sum.inl ⟨s, x'⟩ : PosStub D r)) ?_ ?_
            · intro x' hx'
              simp only [Finset.mem_coe, shA, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
              exact hx'
            · intro a _ b _ hab
              have h1 := Sum.inl.inj hab
              exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
          have hlt_all : (near ∪ shA).card < Fintype.card (VA_at D r (s, true)) := by
            have h1 : (near ∪ shA).card ≤ switchBadBound D L + K := by
              have hu' := Finset.card_union_le near shA
              omega
            have h1' : ((near ∪ shA).card : ℝ) ≤ (switchBadBound D L : ℝ) + (K : ℝ) := by
              exact_mod_cast h1
            have hp := pMin_mul_n_le_card_VA_at D r (s, true)
            have hlt' : ((near ∪ shA).card : ℝ) < (Fintype.card (VA_at D r (s, true)) : ℝ) := by
              linarith
            exact_mod_cast hlt'
          have hne_compl : ((Finset.univ : Finset (VA_at D r (s, true))) \ (near ∪ shA)).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hsub : (Finset.univ : Finset (VA_at D r (s, true))) ⊆ near ∪ shA :=
              Finset.sdiff_eq_empty_iff_subset.mp hemp
            have := Finset.card_le_card hsub
            rw [Finset.card_univ] at this
            omega
          rcases hne_compl with ⟨x', hx'⟩
          rw [Finset.mem_sdiff, Finset.mem_union] at hx'
          have hnot_near : x' ∉ near := fun h => hx'.2 (Or.inl h)
          have hnot_sh : x' ∉ shA := fun h => hx'.2 (Or.inr h)
          have hdist : Sum.inl x'.1 ∉ B ∧ Sum.inl (Φ.matchA s x').1 ∉ B := by
            simp only [near, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot_near
            exact hnot_near
          have hnotshort : Sum.inl ⟨s, x'⟩ ∉ shortStubs D r L Φ := by
            simp only [shA, Finset.mem_filter, Finset.mem_univ, true_and] at hnot_sh
            exact hnot_sh
          let Φ' := switchA Φ s x x'
          have hsub := switchA_shortStubs_subset D r L Φ s x x' hdist hnotshort
          have hlt_m : (shortStubs D r L Φ').card < m := by
            have h1 := Finset.card_le_card hsub
            have h2 := Finset.card_erase_of_mem hu
            dsimp only [Φ']
            omega
          exact ih (shortStubs D r L Φ').card hlt_m Φ' rfl (by omega)
        | inr pB =>
          rcases pB with ⟨s, x⟩
          let Γ := configGraph D r Φ
          let B := graphBall Γ (2 * L) (Sum.inr x.1) ∪
            graphBall Γ (2 * L) (Sum.inr (Φ.matchB s x).1)
          let near : Finset (VB_at D r (s, true)) :=
            Finset.univ.filter (fun x' => Sum.inr x'.1 ∈ B ∨ Sum.inr (Φ.matchB s x').1 ∈ B)
          let shB : Finset (VB_at D r (s, true)) :=
            Finset.univ.filter (fun x' => Sum.inr ⟨s, x'⟩ ∈ shortStubs D r L Φ)
          have hnear : near.card ≤ switchBadBound D L := by
            convert card_near_B D r L Φ s x.1 (Φ.matchB s x).1
          have hshB : shB.card ≤ m := by
            rw [← hm]
            refine Finset.card_le_card_of_injOn (fun x' => (Sum.inr ⟨s, x'⟩ : PosStub D r)) ?_ ?_
            · intro x' hx'
              simp only [Finset.mem_coe, shB, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
              exact hx'
            · intro a _ b _ hab
              have h1 := Sum.inr.inj hab
              exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
          have hlt_all : (near ∪ shB).card < Fintype.card (VB_at D r (s, true)) := by
            have h1 : (near ∪ shB).card ≤ switchBadBound D L + K := by
              have hu' := Finset.card_union_le near shB
              omega
            have h1' : ((near ∪ shB).card : ℝ) ≤ (switchBadBound D L : ℝ) + (K : ℝ) := by
              exact_mod_cast h1
            have hp := pMin_mul_n_le_card_VB_at D r (s, true)
            have hlt' : ((near ∪ shB).card : ℝ) < (Fintype.card (VB_at D r (s, true)) : ℝ) := by
              linarith
            exact_mod_cast hlt'
          have hne_compl : ((Finset.univ : Finset (VB_at D r (s, true))) \ (near ∪ shB)).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hsub : (Finset.univ : Finset (VB_at D r (s, true))) ⊆ near ∪ shB :=
              Finset.sdiff_eq_empty_iff_subset.mp hemp
            have := Finset.card_le_card hsub
            rw [Finset.card_univ] at this
            omega
          rcases hne_compl with ⟨x', hx'⟩
          rw [Finset.mem_sdiff, Finset.mem_union] at hx'
          have hnot_near : x' ∉ near := fun h => hx'.2 (Or.inl h)
          have hnot_sh : x' ∉ shB := fun h => hx'.2 (Or.inr h)
          have hdist : Sum.inr x'.1 ∉ B ∧ Sum.inr (Φ.matchB s x').1 ∉ B := by
            simp only [near, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot_near
            exact hnot_near
          have hnotshort : Sum.inr ⟨s, x'⟩ ∉ shortStubs D r L Φ := by
            simp only [shB, Finset.mem_filter, Finset.mem_univ, true_and] at hnot_sh
            exact hnot_sh
          let Φ' := switchB Φ s x x'
          have hsub := switchB_shortStubs_subset D r L Φ s x x' hdist hnotshort
          have hlt_m : (shortStubs D r L Φ').card < m := by
            have h1 := Finset.card_le_card hsub
            have h2 := Finset.card_erase_of_mem hu
            dsimp only [Φ']
            omega
          exact ih (shortStubs D r L Φ').card hlt_m Φ' rfl (by omega)
  exact hmain (shortStubs D r L Φ₀).card Φ₀ rfl hΦ₀

/-- Existence of large-girth configurations for all sufficiently large `r`. -/
theorem girth_configs_nonempty_aux (D : TwoPartDesign) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < cStar D) :
    ∃ R : ℕ, ∀ r ≥ R, (GirthConfigs D r (girthScale D r c)).Nonempty := by
  have hp_pos : 0 < D.pMin := D.hpMin_pos
  rcases exists_girthScale_mul_lt D c hc0 1 (by norm_num) (D.pMin / 2) (by positivity) with ⟨R1, hR1⟩
  rcases exists_switchBadBound_lt D c hc0 hc1 (D.pMin / 2) (by positivity) with ⟨R2, hR2⟩
  rcases exists_shortExpBound_lt D c hc0 hc1 (D.pMin / 2) (by positivity) with ⟨R3, hR3⟩
  refine ⟨max R1 (max R2 R3), fun r hr => ?_⟩
  have hr1 : R1 ≤ r := le_trans (le_max_left _ _) hr
  have hr2 : R2 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr
  have hr3 : R3 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr
  let L := girthScale D r c
  have hL_half : (L : ℝ) ≤ D.pMin * (D.n r : ℝ) / 2 := by
    have := hR1 r hr1
    linarith
  rcases exists_config_shortStubs_le D r L hL_half with ⟨Φ₀, hΦ₀⟩
  have hbad := hR2 r hr2
  have hexp := hR3 r hr3
  have hK : ((shortStubs D r L Φ₀).card : ℝ) + (switchBadBound D L : ℝ) <
      D.pMin * (D.n r : ℝ) := by
    linarith
  exact exists_girthConfig_of_shortStubs_le D r L (shortStubs D r L Φ₀).card hK Φ₀ le_rfl

end IterativeSwitching

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M5RandGraph
