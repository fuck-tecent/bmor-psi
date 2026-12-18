import Conjectures.Erdos.P124.Part22
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section

open Finset Matrix Module Filter
section
variable {ν α : Type} [Fintype ν] {n p : ℕ}
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {A : Option ν → Matrix (Fin n) (Fin n) ℤ}
  {l : Filter α} {w : α → ℕ} {x : α → Fin n → ℤ}
  {U : Matrix (Fin p) (Fin n) ℤ} {J : Option ν → esIx n p}

noncomputable def esSelect (Z : Matrix (Fin n) (Fin n) ℤ) (I : esIx n p) :=
  Z.adjugate.submatrix (esEmb I) id

lemma esSelect_iff {B Z : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (hZ : Z.det ≠ 0) (I K : esIx n p) :
    ((esWedge p Z).adjugate * (esWedge p B).adjugate) I K ≠ 0 ↔
      (esMinor (esSelect Z I * B.adjugate) K).det ≠ 0 := by
  rw [← Matrix.adjugate_mul_distrib,← esWedge_mul,esWedge_adj_ne
    (by rw [Matrix.det_mul]; exact mul_ne_zero hB hZ),Matrix.adjugate_mul_distrib]
  rfl

lemma esSelect_max {B Z : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (hZ : Z.det ≠ 0) (I : esIx n p) (a : Fin n → ℝ) :
    ∃ K : esIx n p, esMaximal (esSelect Z I * B.adjugate) a K ∧
      ((esWedge p Z).adjugate * (esWedge p B).adjugate) I K ≠ 0 := by
  let S := univ.filter (fun K => (esMinor (esSelect Z I * B.adjugate) K).det ≠ 0)
  have he (K) : K ∈ S ↔ (esMinor (esSelect Z I * B.adjugate) K).det ≠ 0 := by simp [S]
  have hs : S.Nonempty := by
    by_contra hn
    have hh (K) : ((esWedge p Z).adjugate * (esWedge p B).adjugate) I K = 0 := by
      by_contra hh
      exact hn ⟨K,(he K).mpr ((esSelect_iff hB hZ I K).mp hh)⟩
    have hz := Matrix.det_eq_zero_of_row_eq_zero I hh
    rw [Matrix.det_mul, Matrix.det_adjugate,Matrix.det_adjugate] at hz
    exact mul_ne_zero (pow_ne_zero _ (esWedge_det hZ p)) (pow_ne_zero _ (esWedge_det hB p)) hz
  obtain ⟨K,hK,hm⟩ := Finset.exists_max_image S (esWeight a) hs
  have hk := (he K).mp hK
  exact ⟨K,⟨hk,fun T hT => hm T ((he T).mpr hT)⟩,(esSelect_iff hB hZ I K).mpr hk⟩

lemma esExclude_fixed (hp : esPlaces φ) (ih : esRank φ l p) (ha : ∀ v, (A v).det ≠ 0)
    (hw : Tendsto w l atTop) (hf : esFree l x) (hb : esWithin l w x)
    {ε : ℝ} (hε : 0 < ε) (b : ℝ) (j : Fin n) (I : esIx n p) :
    ∀ᶠ t in l, ∀ M : esMinimum φ A (esLogs φ A (x t)),
      (∀ v j, |esLogs φ A (x t) v j| ≤ b*w t) → (∀ j, |M.r j| ≤ b*w t) →
      4*ε*w t ≤ esWeight M.r I →
      (∀ K : esIx n p, K ≠ I → esWeight M.r K + 4*ε*w t ≤ esWeight M.r I) →
      False := by
  filter_upwards [esQuot_uniform ih ha hw hf hb hε,hw.eventually (esNoWedge hp ha b hε j I)]
    with t ht he M hl hr hi hm
  choose K hk hu using fun v => esSelect_max (ha v) M.regular I (esLogs φ A (x t) v)
  exact he M K hl hr hi hm hu (ht _ _ hk)

lemma esExclude (hp : esPlaces φ)
    (ih : ∀ p : ℕ, p < n → esRank φ l p) (ha : ∀ v, (A v).det ≠ 0)
    (hw : Tendsto w l atTop) (hf : esFree l x) (hb : esWithin l w x)
    {ε : ℝ} (hε : 0 < ε) (b : ℝ) (j : Fin n) :
    ∀ᶠ t in l, ∀ M : esMinimum φ A (esLogs φ A (x t)),
      (∀ v j, |esLogs φ A (x t) v j| ≤ b*w t) → (∀ j, |M.r j| ≤ b*w t) →
      (∑ i, M.r i) ≤ (n:ℝ)*n*(4*ε*w t) := by
  have ht := eventually_all.mpr fun p : Fin n => eventually_all.mpr
    fun I : esIx n p.val => esExclude_fixed hp (ih p.val p.isLt) ha hw hf hb hε b j I
  filter_upwards [ht,hw.eventually (eventually_gt_atTop 0)] with t ht hw' M hl hr
  by_contra! h
  obtain ⟨p,I,_,hpn,hi,hm⟩ := esJump M.low (by positivity) h
  exact ht ⟨p,hpn⟩ I M hl hr hi hm

end
end

section

open Finset Matrix Module Filter
section
variable {ν α : Type} [Fintype ν] {n p : ℕ}
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {A : Option ν → Matrix (Fin n) (Fin n) ℤ}
  {l : Filter α} {w : α → ℕ} {x : α → Fin n → ℤ}
  {U : Matrix (Fin p) (Fin n) ℤ} {J : Option ν → esIx n p}

lemma esLogs_linear (hp : esPlaces φ) (ha : ∀ v, (A v).det ≠ 0)
    (hw : Tendsto w l atTop) (hf : esFree l x) (hb : esWithin l w x) :
    ∃ C : ℝ, ∀ᶠ t in l, ∀ v j, |esLogs φ A (x t) v j| ≤ C*w t := by
  refine ⟨max ((Fintype.card (Option ν):ℝ)*2) 2,?_⟩
  have hh := eventually_all.mpr fun v => esWithin_image hb hw (A v)
  filter_upwards [hh,esFree_values hf ha] with t ht he v j
  obtain ⟨h0,h1⟩ := esLog_point hp.product (he v j) (ht v j) v
  push_cast at h0 h1
  unfold esLogs
  rw [abs_le]
  constructor
  · rw [← mul_assoc] at h0
    exact (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Nat.cast_nonneg _))).trans h0
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))

lemma esLogs_min [NeZero n] (hp : esPlaces φ) (ha : ∀ v, (A v).det ≠ 0)
    {z : Fin n → ℤ} (hz : ∀ v j, (A v *ᵥ z) j ≠ 0) :
    Nonempty (esMinimum φ A (esLogs φ A z)) := by
  classical
  have hm (v j) : Nonempty (esModulus (φ (some v)) (esLogs φ A z (some v) j)) :=
    hp.modulus v _ (hz _ j)
  refine esMinimum_exists hp.arch (ha none) (fun v j => Classical.choice (hm v j)) (x:=z) ?_ ?_
  · intro hn
    exact hz none 0 (by rw [hn,Matrix.mulVec_zero]; rfl)
  intro v j
  rw [esLogs,Real.exp_log ((φ v).pos (hz v j))]

lemma esLogs_data [NeZero n] (hp : esPlaces φ) (ha : ∀ v, (A v).det ≠ 0)
    (hw : Tendsto w l atTop) (hf : esFree l x) (hb : esWithin l w x) :
    ∃ b : ℝ, ∀ᶠ t in l, ∃ M : esMinimum φ A (esLogs φ A (x t)),
      (∀ v j, |esLogs φ A (x t) v j| ≤ b*w t) ∧ (∀ j, |M.r j| ≤ b*w t) := by
  obtain ⟨C,hC⟩ := esLogs_linear hp ha hw hf hb
  let d := Fintype.card (Option ν) * (n * C) + n * C - C
  let b := max C d + 1
  have h1 : C ≤ b := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have h2 : d < b := (le_max_right _ _).trans_lt (lt_add_one _)
  have ht := hw.eventually (esEventually_linear h2 (c:=esGeoConst (A none)))
  refine ⟨b,?_⟩
  filter_upwards [hC,ht,esFree_values hf ha] with t hC ht he
  obtain ⟨M⟩ := esLogs_min hp ha he
  have hcw := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) (w t))
  refine ⟨M,fun v j => (hC v j).trans hcw,?_⟩
  intro j
  obtain ⟨hl,hu⟩ := esVolume_point M hp.arch (ha none) hC j
  unfold d at ht
  exact abs_le.mpr ⟨(neg_le_neg hcw).trans hl,by linarith only [hu,ht]⟩

end
end

section

open Finset Matrix Module Filter
section
variable {ν α : Type} [Fintype ν] {n p : ℕ}
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {A : Option ν → Matrix (Fin n) (Fin n) ℤ}
  {l : Filter α} {w : α → ℕ} {x : α → Fin n → ℤ}
  {U : Matrix (Fin p) (Fin n) ℤ} {J : Option ν → esIx n p}

lemma esRank_zero (φ : Option ν → AbsoluteValue ℤ ℝ) (l : Filter α) : esRank φ l 0 := by
  intro _ _ w _ hw _ _ ε hε
  filter_upwards [hw.eventually (eventually_gt_atTop 0)] with t ht
  simp [esAll]
  positivity

lemma esRank_step [NeZero n] (hp : esPlaces φ)
    (ih : ∀ p : ℕ, p < n → esRank φ l p) : esRank φ l n := by
  intro A ha w x hw hf hb ε hε
  obtain ⟨b,hb'⟩ := esLogs_data hp ha hw hf hb
  let δ := ε / (n*(n:ℝ)*4+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : n*(n:ℝ)*(4*δ) < ε := by
    have hh : δ*(n*(n:ℝ)*4+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [hδ,hh]
  let c := (∑ v, Real.log (φ v (A v).det)) - Fintype.card (Option ν) * esPerm (Fin n)
  filter_upwards [hb',esExclude hp ih ha hw hf hb hδ b 0,hw.eventually
    (esEventually_linear he (c:= -c))] with t ht hxt hc
  obtain ⟨M,hl,hr⟩ := ht
  have hm := hxt M hl hr
  have hu : c ≤ esAll (esLogs φ A (x t)) + ∑ j,M.r j :=
    esVolume_lower M hp.product ha
  linarith only [hm,hu,hc]

theorem esRank_all (hp : esPlaces φ) (l : Filter α) (n : ℕ) : esRank φ l n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _|n
    · exact esRank_zero _ _
    exact esRank_step hp ih

noncomputable def esValProduct (φ : Option ν → AbsoluteValue ℤ ℝ)
    (A : Option ν → Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℤ) :=
  ∏ v, ∏ i, φ v ((A v *ᵥ z) i)

lemma esValProduct_log {z : Fin n → ℤ} (hz : ∀ v j, (A v *ᵥ z) j ≠ 0) :
    Real.log (esValProduct φ A z) = esAll (esLogs φ A z) := by
  have h (v) : 0 < ∏ i, φ v ((A v *ᵥ z) i) :=
    Finset.prod_pos fun i _ => (φ v).pos (hz v i)
  rw [esValProduct,Real.log_prod (fun v _ => (h v).ne')]
  exact Finset.sum_congr rfl fun v _ => Real.log_prod fun j _ => ((φ v).pos (hz v j)).ne'

theorem esSubspace_along (hp : esPlaces φ) (ha : ∀ v, (A v).det ≠ 0)
    (hw : Tendsto w l atTop) (hf : esFree l x) (hb : esWithin l w x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, Real.exp (-(ε*w t)) < esValProduct φ A (x t) := by
  filter_upwards [esRank_all hp l n A ha w x hw hf hb ε hε,esFree_values hf ha]
    with t ht he
  have h : 0 < esValProduct φ A (x t) :=
    Finset.prod_pos fun v _ => Finset.prod_pos fun i _ => (φ v).pos (he v i)
  rw [← Real.lt_log_iff_exp_lt h,esValProduct_log he]
  exact ht

theorem esSubspace (hp : esPlaces φ) (ha : ∀ v, (A v).det ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (F : Finset (Fin n → ℤ)), ∀ w ≥ N, ∀ z : Fin n → ℤ,
      (∀ j, esArch (z j) ≤ Real.exp w) → esValProduct φ A z ≤ Real.exp (-(ε*w)) →
      ∃ y ∈ F, y ≠ 0 ∧ y ⬝ᵥ z = 0 := by
  classical
  by_contra! h
  let ι := ℕ × Finset (Fin n → ℤ)
  choose w hw x hx hv hy using fun t : ι => h t.1 t.2
  have ht : Tendsto w atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop ((N,∅):ι)] with t ht
    exact ht.1.trans (hw t)
  have hf : esFree atTop x := by
    intro y hne
    filter_upwards [eventually_ge_atTop ((0,{y}):ι)] with t ht
    exact hy t y (ht.2 (Finset.mem_singleton_self _)) hne
  have hb : esWithin atTop w x := Eventually.of_forall hx
  obtain ⟨t,htt⟩ := (esSubspace_along hp ha ht hf hb hε).exists
  exact htt.not_ge (hv t)

end
end

section

open Finset
section
variable {S : Finset ℕ} {p : ℕ}

noncomputable def esPadic (p : ℕ) (hp : p.Prime) : AbsoluteValue ℤ ℝ :=
  let _ : Fact p.Prime := ⟨hp⟩
  (Rat.AbsoluteValue.padic p).comp (f:=Int.castRingHom ℚ) Int.cast_injective

lemma esPadic_finite (hp : p.Prime) (x : ℤ) : esPadic p hp x ≤ 1 :=
  let _ : Fact p.Prime := ⟨hp⟩
  Rat.AbsoluteValue.padic_le_one p x

lemma esPadic_formula (hp : p.Prime) {x : ℤ} (hx : x ≠ 0) :
    esPadic p hp x = ((p ^ x.natAbs.factorization p:ℕ):ℝ)⁻¹ := by
  change (padicNorm p (x:ℚ):ℝ) = _
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hx),padicValRat.of_int,padicValInt,
    Nat.factorization_def _ hp,zpow_neg,zpow_natCast]
  push_cast
  rfl

lemma esPadic_modulus (hp : p.Prime) {x : ℤ} (hx : x ≠ 0) :
    Nonempty (esModulus (esPadic p hp) (Real.log (esPadic p hp x))) := by
  have : Fact p.Prime := ⟨hp⟩
  let k := x.natAbs.factorization p
  have ht := Real.exp_log ((esPadic p hp).pos hx)
  refine ⟨⟨p^k,pow_pos hp.pos _,?_,?_⟩⟩
  · rw [Real.exp_neg,ht,esPadic_formula hp hx,inv_inv]
  intro z hz
  rw [ht,esPadic_formula hp hx]
  have he := padicNorm.dvd_iff_norm_le.mp hz
  rw [zpow_neg,zpow_natCast] at he
  change (padicNorm p (z:ℚ):ℝ) ≤ ((p^k:ℕ):ℝ)⁻¹
  have h := Rat.cast_le (K:=ℝ) |>.mpr he
  simpa only [Rat.cast_inv,Rat.cast_pow,Rat.cast_natCast,Nat.cast_pow] using h

def esPart (S : Finset ℕ) (x : ℕ) := ∏ p ∈ S, p ^ x.factorization p

lemma esPart_full {m : ℕ} (hm : m ≠ 0) (h : m.primeFactors ⊆ S) : esPart S m = m := by
  apply Eq.trans _ (Nat.prod_primeFactors_pow_factorization hm).symm
  symm
  apply Finset.prod_subset h
  intro p _ hp
  have he : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  simp [he]

lemma esPart_le (S : Finset ℕ) {m : ℕ} (hm : m ≠ 0) : esPart S m ≤ m := by
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero hm)
  exact (Finset.prod_dvd_prod_of_subset S (S ∪ m.primeFactors)
    (fun p => p ^ m.factorization p) Finset.subset_union_left).trans
      (dvd_of_eq (esPart_full hm Finset.subset_union_right))

noncomputable def esQPlace (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Option S → AbsoluteValue ℤ ℝ
  | none => esArch
  | some p => esPadic p.val (hS p p.property)

lemma esPart_product (hS : ∀ p ∈ S, Nat.Prime p) {x : ℤ} (hx : x ≠ 0) :
    (∏ v : S, esQPlace S hS (some v) x) = ((esPart S x.natAbs:ℕ):ℝ)⁻¹ := by
  simp only [esQPlace,esPadic_formula _ hx,Finset.prod_inv_distrib,esPart,
    ← Nat.cast_prod]
  rw [Finset.prod_coe_sort S (fun p => p^x.natAbs.factorization p)]

lemma esQPlaces (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) : esPlaces (esQPlace S hS) := by
  refine ⟨?_,rfl,fun p _ => esPadic_finite (hS p p.property) _,
    fun p _ hx => esPadic_modulus (hS p p.property) hx⟩
  intro x hx
  have hpos : 0 < esPart S x.natAbs :=
    Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
  rw [Fintype.prod_option,esPart_product hS hx,← div_eq_mul_inv,one_le_div (by positivity)]
  change ((esPart S x.natAbs:ℕ):ℝ) ≤ esArch x
  rw [esArch_natAbs]
  exact_mod_cast esPart_le S (Int.natAbs_ne_zero.mpr hx)

end
end

section

open Matrix Finset Filter
section
variable {σ ν α : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {A : Option ν → Matrix σ σ ℤ}

noncomputable def esProd (φ : Option ν → AbsoluteValue ℤ ℝ)
    (A : Option ν → Matrix σ σ ℤ) (x : σ → ℤ) :=
  ∏ v, ∏ i, φ v ((A v *ᵥ x) i)

omit [DecidableEq σ] [Fintype ν] in
lemma esDot_transport {ι : Type} [Fintype ι] (e : ι ≃ σ) (y : ι → ℤ) (x : σ → ℤ) :
    (y ∘ e.symm) ⬝ᵥ x = y ⬝ᵥ (x ∘ e) := by
  rw [dotProduct,dotProduct,← e.sum_comp (fun j => (y ∘ e.symm) j * x j)]
  simp

omit [DecidableEq σ] in
lemma esProd_transport {n : ℕ} (e : Fin n ≃ σ) (x : σ → ℤ) :
    esValProduct φ (fun v => (A v).submatrix e e) (x ∘ e) = esProd φ A x := by
  apply Finset.prod_congr rfl
  intro v _
  rw [← e.prod_comp (fun j => φ v ((A v *ᵥ x) j))]
  exact Finset.prod_congr rfl fun i _ => congrArg (φ v) (e.sum_comp
    (fun j => A v (e i) j * x j))

omit [DecidableEq σ] [Fintype σ] in
lemma esDot_untransport {ι : Type} (e : ι ≃ σ) {y : ι → ℤ} (hy : y ≠ 0) : y ∘ e.symm ≠ 0 := by
  intro h
  exact hy (funext fun i => by simpa using congrFun h (e i))

theorem esSystem (hp : esPlaces φ) (ha : ∀ v, (A v).det ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (F : Finset (σ → ℤ)), ∀ w ≥ N, ∀ z : σ → ℤ,
      (∀ j, esArch (z j) ≤ Real.exp w) → esProd φ A z ≤ Real.exp (-(ε*w)) →
      ∃ y ∈ F, y ≠ 0 ∧ y ⬝ᵥ z = 0 := by
  classical
  let e := (Fintype.equivFin σ).symm
  obtain ⟨N,F,h⟩ := esSubspace hp (A:=fun v => (A v).submatrix e e)
    (fun v => by rw [Matrix.det_submatrix_equiv_self]; exact ha v) hε
  refine ⟨N,F.image (fun y => y ∘ e.symm),?_⟩
  intro w hw z hz hprod
  obtain ⟨y,hy,hy',he⟩ := h w hw (z ∘ e) (fun j => hz _) ((esProd_transport e z).trans_le hprod)
  exact ⟨_,Finset.mem_image_of_mem _ hy,esDot_untransport e hy',(esDot_transport e y z).trans he⟩

theorem esRationalSubspace (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (A : Option S → Matrix σ σ ℤ) (ha : ∀ v, (A v).det ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (F : Finset (σ → ℤ)), ∀ w ≥ N, ∀ z : σ → ℤ,
      (∀ j, esArch (z j) ≤ Real.exp w) →
      (∏ v, ∏ i, esQPlace S hS v ((A v *ᵥ z) i)) ≤ Real.exp (-(ε*w)) →
      ∃ y ∈ F, y ≠ 0 ∧ y ⬝ᵥ z = 0 :=
  esSystem (esQPlaces S hS) ha hε

end
end

section

open Finset Polynomial
section
abbrev elFrac := FractionRing ℝ[X]

noncomputable def elBase (u : ℤ) : ℝ[X] ≃+* ℝ[X] :=
  (Polynomial.taylorEquiv (u:ℝ)).toRingEquiv

noncomputable def elTrans (u : ℤ) : elFrac ≃+* elFrac :=
  IsFractionRing.ringEquivOfRingEquiv (elBase u)

lemma elTrans_add (u v : ℤ) :
    (elTrans v).trans (elTrans u) = elTrans (u+v) := by
  have he : (elBase v).trans (elBase u) = elBase (u+v) := by
    apply RingEquiv.ext
    intro P
    change taylor (u:ℝ) (taylor (v:ℝ) P) = taylor ((u+v:ℤ):ℝ) P
    rw [taylor_taylor,Int.cast_add]
  rw [elTrans,elTrans,elTrans,← IsFractionRing.ringEquivOfRingEquiv_comp,he]

lemma elTrans_zero : elTrans 0 = RingEquiv.refl _ := by
  have he : elBase 0 = RingEquiv.refl _ := by
    apply RingEquiv.ext
    intro P
    change taylor ((0:ℤ):ℝ) P = P
    simp
  rw [elTrans,he,IsFractionRing.ringEquivOfRingEquiv_refl]

noncomputable def elShift (u v : ℤ) : elFrac[X] ≃+* elFrac[X] :=
  (Polynomial.mapEquiv (elTrans u)).trans (Polynomial.taylorEquiv (v:elFrac)).toRingEquiv

lemma elShift_apply (u v : ℤ) (P : elFrac[X]) :
    elShift u v P = taylor (v:elFrac) (P.map (elTrans u).toRingHom) := rfl

lemma elShift_add (u v a b : ℤ) (P : elFrac[X]) :
    elShift u v (elShift a b P) = elShift (u+a) (v+b) P := by
  have he : (elTrans u).toRingHom.comp (elTrans a).toRingHom =
      (elTrans (u+a)).toRingHom := congrArg RingEquiv.toRingHom (elTrans_add u a)
  rw [elShift_apply,elShift_apply,elShift_apply,Polynomial.map_taylor,Polynomial.map_map,
    he,map_intCast,taylor_taylor,Int.cast_add]

lemma elShift_zero (v : ℤ) (P : elFrac[X]) :
    elShift 0 v P = taylor (v:elFrac) P := by
  rw [elShift_apply,elTrans_zero]
  change taylor _ (P.map (RingHom.id _)) = _
  rw [Polynomial.map_id]

lemma elShift_cancel (u v : ℤ) (P : elFrac[X]) : elShift (-u) (-v) (elShift u v P) = P := by
  rw [elShift_add,neg_add_cancel,neg_add_cancel,elShift_zero,Int.cast_zero,taylor_zero]

lemma elShift_degree (u v : ℤ) (P : elFrac[X]) : (elShift u v P).natDegree = P.natDegree := by
  rw [elShift_apply,natDegree_taylor,
    natDegree_map_eq_of_injective (f:=(elTrans u).toRingHom) (elTrans u).injective]

lemma elShift_monic (u v : ℤ) {P : elFrac[X]} (h : P.Monic) :
    (elShift u v P).Monic := by
  rw [elShift_apply,Monic,leadingCoeff_taylor]
  exact h.map _

end
end

section

open Finset Polynomial
section
variable {P : elFrac[X]} {u v a b : ℤ}

lemma elPeriod_neg (h : elShift u v P = P) : elShift (-u) (-v) P = P :=
  (congrArg (elShift (-u) (-v)) h).symm.trans (elShift_cancel u v P)

lemma elPeriod_add (h : elShift u v P = P) (h' : elShift a b P = P) :
    elShift (u+a) (v+b) P = P := by rw [← elShift_add,h',h]

lemma elPeriod_nat (h : elShift u v P = P) (i : ℕ) :
    elShift (i*u) (i*v) P = P := by
  induction i with
  | zero => simp [elShift_zero]
  | succ i ih =>
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact elPeriod_add ih h

lemma elPeriod_int (h : elShift u v P = P) (i : ℤ) :
    elShift (i*u) (i*v) P = P := by
  cases i with
  | ofNat i => exact elPeriod_nat h i
  | negSucc i =>
    change elShift (-((i+1:ℕ):ℤ)*u) (-((i+1:ℕ):ℤ)*v) P = P
    rw [neg_mul,neg_mul]
    exact elPeriod_neg (elPeriod_nat h _)

lemma elPeriod_pure (hp : 0 < P.natDegree) (h : elShift 0 v P = P) : v = 0 := by
  by_contra hv
  let f : ℕ → elFrac := fun k => k * (v:elFrac)
  have hin : Function.Injective f := by
    intro k j he
    exact Nat.cast_injective (R:=elFrac)
      (mul_right_cancel₀ (show (v:elFrac) ≠ 0 by exact_mod_cast hv) he)
  have he : P = C (P.eval 0) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective hin).mono ?_
    rintro _ ⟨i,rfl⟩
    have hh := elPeriod_nat h i
    rw [mul_zero,elShift_zero] at hh
    have ht := congrArg (Polynomial.eval 0) hh
    simp only [taylor_eval,zero_add,Int.cast_mul,Int.cast_natCast] at ht
    simpa [f] using ht
  rw [he,natDegree_C] at hp
  exact lt_irrefl _ hp

lemma elPeriod_line (hp : 0 < P.natDegree)
    (h : elShift u v P = P) (h' : elShift a b P = P) : u*b = a*v := by
  have hh := elPeriod_add (elPeriod_int h' u) (elPeriod_neg (elPeriod_int h a))
  rw [show u*a + -(a*u) = 0 by ring] at hh
  exact eq_of_sub_eq_zero (elPeriod_pure hp hh)

lemma elPeriod_same (h : elShift (-u) (-v) P = elShift (-a) (-b) P) :
    elShift (a-u) (b-v) P = P := by
  rw [sub_eq_add_neg,sub_eq_add_neg,← elShift_add,h,elShift_add,
    (add_neg_cancel),add_neg_cancel,elShift_zero,Int.cast_zero,taylor_zero]

end
end

section

open Finset Polynomial
section
lemma elFactor_card {K : Type} [Field K] {F : K[X]} (hF : F ≠ 0)
    (S : Finset K[X]) (h : ∀ p ∈ S, Irreducible p ∧ p.Monic ∧ p ∣ F) :
    S.card ≤ F.natDegree := by
  have hd : (∏ p ∈ S, p) ∣ F := by
    refine Finset.prod_dvd_of_coprime (s:=id) ?_ (fun p hp => (h p hp).2.2)
    intro p hp q hq hpq
    have hu := h p hp
    have hv := h q hq
    rw [Function.onFun_apply,id_eq,id_eq,hu.1.coprime_iff_not_dvd]
    intro he
    have ha := (hv.1.dvd_iff.mp he).resolve_left hu.1.not_isUnit
    exact hpq (eq_of_monic_of_associated hu.2.1 hv.2.1 ha.symm)
  have ht := natDegree_le_of_dvd hd hF
  have hn (p) (hp : p ∈ S) : p ≠ 0 := by
    have hh := (h p hp).1.natDegree_pos
    rintro rfl
    simp at hh
  rw [Polynomial.natDegree_prod _ _ hn] at ht
  have hh := Finset.sum_le_sum (s:=S) (f:=fun _ => 1)
    (g:=fun p => p.natDegree) (fun p hp => (h p hp).1.natDegree_pos)
  exact (show S.card ≤ ∑ p ∈ S, p.natDegree by simpa using hh).trans ht

lemma elCard_map {ι η κ : Type} [Fintype ι] [DecidableEq η] [DecidableEq κ]
    (f : ι → η) (g : ι → κ) (h : ∀ i j, f i = f j → g i = g j) :
    (univ.image g).card ≤ (univ.image f).card := by
  cases isEmpty_or_nonempty ι with
  | inl he => simp
  | inr he =>
    apply Finset.card_le_card_of_surjOn (fun y => g (Function.invFun f y))
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨_,Finset.mem_image_of_mem f hi,h _ _ (Function.invFun_eq ⟨i,rfl⟩)⟩

lemma elCommon_factor {ι : Type} [Fintype ι] {F P : elFrac[X]} (hF : F ≠ 0)
    (hp : Irreducible P) (hm : P.Monic) (u v : ι → ℤ) (hu : Function.Injective u)
    (hc : F.natDegree < Fintype.card ι) (h : ∀ i, P ∣ elShift (u i) (v i) F) :
    ∃ a b : ℤ, a ≠ 0 ∧ (univ.image (fun i => a*v i - b*u i)).card ≤ F.natDegree := by
  classical
  let f (i) := elShift (-(u i)) (-(v i)) P
  have hf : (univ.image f).card ≤ F.natDegree := by
    apply elFactor_card hF
    intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    refine ⟨(MulEquiv.irreducible_iff _).mpr hp,elShift_monic _ _ hm,?_⟩
    exact (map_dvd (elShift (-(u i)) (-(v i))) (h i)).trans
      (dvd_of_eq (elShift_cancel _ _ F))
  have hs : (univ.image f).card < (univ : Finset ι).card := by simpa using hf.trans_lt hc
  obtain ⟨i,_,j,_,hne,he⟩ := Finset.exists_ne_map_eq_of_card_image_lt hs
  have hh := elPeriod_same (P:=P) (u:=u i) (v:=v i) (a:=u j) (b:=v j) he
  refine ⟨u j-u i,v j-v i,sub_ne_zero.mpr (hu.ne hne.symm),?_⟩
  apply le_trans _ hf
  apply elCard_map
  intro k l he'
  have ht := elPeriod_same (P:=P) (u:=u k) (v:=v k) (a:=u l) (b:=v l) he'
  linarith only [elPeriod_line hp.natDegree_pos hh ht]

end
end

section

open Finset Matrix

section ELMinor
variable {ι κ K : Type} [Field K]

lemma elMinor_cols {r : ℕ} {A : Matrix ι κ K} {u : Fin r → ι} {v : Fin r → κ}
    (h : (A.submatrix u v).det ≠ 0) : Function.Injective v := by
  intro i j e
  by_contra hn
  exact h (Matrix.det_zero_of_column_eq hn (fun t => by simp [e]))

lemma elMinor_rows {r : ℕ} {A : Matrix ι κ K} {u : Fin r → ι} {v : Fin r → κ}
    (h : (A.submatrix u v).det ≠ 0) : Function.Injective u := by
  intro i j e
  by_contra hn
  apply h
  apply Matrix.det_zero_of_row_eq hn
  funext t
  simp [e]

lemma elMinor [Fintype κ] (A : Matrix ι κ K) :
    ∃ (r : ℕ) (u : Fin r → ι) (v : Fin r → κ),
      r ≤ Fintype.card κ ∧ (A.submatrix u v).det ≠ 0 ∧
        A = A.submatrix id v * ((A.submatrix u v)⁻¹ * A.submatrix u id) := by
  classical
  let S := (Finset.range (Fintype.card κ + 1)).filter fun r =>
    ∃ (u : Fin r → ι) (v : Fin r → κ), (A.submatrix u v).det ≠ 0
  have hs : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Fin.elim0,
      Fin.elim0, ?_⟩⟩
    rw [Matrix.det_fin_zero]
    exact one_ne_zero
  let r := S.max' hs
  have hr : r ∈ S := Finset.max'_mem _ _
  obtain ⟨hr',u,v,hn⟩ := Finset.mem_filter.mp hr
  refine ⟨r,u,v,Nat.le_of_lt_succ (Finset.mem_range.mp hr'),hn,?_⟩
  let M := A.submatrix u v
  let : Invertible M := Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.mpr hn)
  ext i j
  let B : Matrix (Fin r) Unit K := Matrix.of fun s _ => A (u s) j
  let C : Matrix Unit (Fin r) K := Matrix.of fun _ t => A i (v t)
  let D : Matrix Unit Unit K := Matrix.of fun _ _ => A i j
  have h0 : (Matrix.fromBlocks M B C D).det = 0 := by
    by_contra hz
    let e : Fin (r+1) ≃ Fin r ⊕ Unit := Fintype.equivOfCardEq (by simp)
    let u' : Fin (r+1) → ι := (Sum.elim u fun _ => i) ∘ e
    let v' : Fin (r+1) → κ := (Sum.elim v fun _ => j) ∘ e
    have he : A.submatrix u' v' = (Matrix.fromBlocks M B C D).submatrix e e := by
      ext k l
      simp only [u', v', Function.comp_apply, Matrix.submatrix_apply]
      cases e k <;> cases e l <;> rfl
    have hm : (A.submatrix u' v').det ≠ 0 := by
      rw [he, Matrix.det_submatrix_equiv_self]
      exact hz
    have hc : r+1 ≤ Fintype.card κ := by
      simpa using Fintype.card_le_of_injective v' (elMinor_cols hm)
    have hS : r+1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),u',v',hm⟩
    exact (Nat.not_succ_le_self r) (Finset.le_max' S _ hS)
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
      Matrix.det_unique (n:=Unit), Matrix.sub_apply, mul_eq_zero] at h0
  have hd := sub_eq_zero.mp (h0.resolve_left hn)
  rw [Matrix.mul_assoc] at hd
  simpa only [D,B,C,M,Matrix.of_apply,Matrix.mul_apply,Matrix.submatrix_apply,id_eq] using hd

lemma elMinor_full [Fintype ι] {r : ℕ} (A : Matrix ι (Fin r) K)
    (h : ∀ c : Fin r → K, (∀ i, ∑ j, A i j * c j = 0) → c = 0) :
    ∃ u : Fin r → ι, (A.submatrix u id).det ≠ 0 := by
  classical
  obtain ⟨s,u,v,hs,hn,he⟩ := elMinor A
  let B := (A.submatrix u v)⁻¹ * A.submatrix u id
  have hv : Function.Surjective v := by
    intro q
    by_contra hnq
    let c : Fin r → K := fun j =>
      (if j=q then 1 else 0) - ∑ l, if j=v l then B l q else 0
    have hc := h c (by
      intro i
      simp only [c,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,
        Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      have hq := congrArg (fun M => M i q) he
      exact sub_eq_zero.mpr hq)
    have hz := congrFun hc q
    have hh : ∀ l, q ≠ v l := fun l eq => hnq ⟨l,eq.symm⟩
    simp [c,hh] at hz
  let e := Equiv.ofBijective v ⟨elMinor_cols hn,hv⟩
  refine ⟨u ∘ e.symm, ?_⟩
  have hx : A.submatrix (u ∘ e.symm) id = (A.submatrix u v).submatrix e.symm e.symm := by
    ext i j
    simp only [Matrix.submatrix_apply,Function.comp_apply,id_eq]
    rw [show v (e.symm j) = j from e.apply_symm_apply _]
  rw [hx,Matrix.det_submatrix_equiv_self]
  exact hn

end ELMinor

end

section

open Finset Polynomial
section
variable {K ι : Type} [Field K] [Fintype ι] {F : ι → K[X]} {d : ℕ}

omit [Fintype ι] in
lemma elIdeal (h : ¬∃ P : K[X], P.Monic ∧ Irreducible P ∧ ∀ i, P ∣ F i) :
    Ideal.span (Set.range F) = ⊤ := by
  obtain ⟨g,hg⟩ := Submodule.IsPrincipal.principal (Ideal.span (Set.range F))
  change Ideal.span (Set.range F) = Ideal.span {g} at hg
  rw [hg,Ideal.span_singleton_eq_top]
  by_contra hn
  obtain ⟨P,hm,hi,hd⟩ := Polynomial.exists_monic_irreducible_factor g hn
  refine h ⟨P,hm,hi,?_⟩
  intro i
  have ht : F i ∈ Ideal.span (Set.range F) := Ideal.subset_span ⟨i,rfl⟩
  rw [hg,Ideal.mem_span_singleton] at ht
  exact hd.trans ht

lemma elReduction (h : ∀ i, (F i).natDegree = d) (hd : 0 < d)
    (ht : Ideal.span (Set.range F) = ⊤) (i : ι) (P : K[X]) (hP : P.natDegree < 2*d) :
    ∃ (B : ι → K[X]) (R : K[X]), (∀ j, (B j).natDegree < d) ∧ R.natDegree < d ∧
      (∑ j, B j * F j) + R*F i = P := by
  classical
  obtain ⟨c,hc⟩ := (Ideal.mem_span_range_iff_exists_fun (v:=F) (x:=P)).mp (by simp [ht])
  let B (j) := c j % F i
  let R := ∑ j, (c j/F i)*F j
  have hb (j) : (B j).natDegree < d := by
    exact (Polynomial.natDegree_mod_lt (c j) (q:=F i) (by rwa [h i,← Nat.pos_iff_ne_zero])).trans_eq (h i)
  have he : (∑ j, B j*F j) + R * F i = P := by
    unfold R
    rw [Finset.sum_mul,← Finset.sum_add_distrib,← hc]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = (B j+F i*(c j/F i))*F j := by ring
      _ = c j * F j := by rw [show B j = c j % F i from rfl,EuclideanDomain.mod_add_div]
  refine ⟨B,R,hb,?_,he⟩
  by_cases hr : R = 0
  · simpa [hr]
  have hi : F i ≠ 0 := by
    intro hi
    have := h i
    simp [hi] at this
    omega
  have hs : (∑ j, B j*F j).natDegree ≤ 2*d-1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    apply natDegree_mul_le.trans
    have := hb j
    rw [h j]
    omega
  have ht := Polynomial.natDegree_sub_le P (∑ j, B j * F j)
  rw [show P - (∑ j, B j * F j) = R*F i by rw [← he]; abel,
    Polynomial.natDegree_mul hr hi,h i] at ht
  omega
noncomputable def elRead {m : ℕ} (v : Fin m → K) : K[X] →ₗ[K] K :=
  ∑ j : Fin m, v j • Polynomial.lcoeff K j

lemma elRead_eq {m : ℕ} (v : Fin m → K) (P : K[X]) :
    elRead v P = ∑ j : Fin m, P.coeff j * v j := by
  simp [elRead,LinearMap.sum_apply,mul_comm]

lemma elRead_X {m : ℕ} (v : Fin m → K) (k : Fin m) : elRead v (X^k.val) = v k := by
  simp [elRead_eq,coeff_X_pow,Fin.val_inj,ite_mul]

omit [Fintype ι] in
lemma elRead_mul {m : ℕ} {v : Fin m → K}
    (h : ∀ i (j : Fin d), elRead v (X^j.val * F i) = 0)
    (i : ι) (G : K[X]) (hG : G.natDegree < d) : elRead v (G * F i) = 0 := by
  rw [G.as_sum_range_C_mul_X_pow' hG,Finset.sum_mul,map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [mul_assoc,Polynomial.C_mul',map_smul,h i ⟨j,mem_range.mp hj⟩,smul_zero]

noncomputable def elBezout (F : ι → K[X]) (d : ℕ) :
    Matrix (ι × Fin d) (Fin (2*d)) K := Matrix.of fun r k => (X^r.2.val * F r.1).coeff k

lemma elBezout_minor [Nonempty ι] (h : ∀ i, (F i).natDegree = d) (hd : 0 < d)
    (ht : Ideal.span (Set.range F) = ⊤) :
    ∃ r : Fin (2*d) → ι × Fin d, ((elBezout F d).submatrix r id).det ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  apply elMinor_full
  intro v hv
  have hh (i : ι) (j : Fin d) : elRead v (X^j.val * F i) = 0 := by
    rw [elRead_eq]
    exact hv (i,j)
  funext k
  obtain ⟨B,R,hb,hr,he⟩ := elReduction h hd ht i (X^k.val) (by rw [natDegree_X_pow]; exact k.isLt)
  rw [← elRead_X v k,← he,map_add,map_sum,elRead_mul hh i R hr,add_zero]
  exact Finset.sum_eq_zero fun j _ => elRead_mul hh j _ (hb j)

end
end

section

open Finset Polynomial Matrix
section
variable {ι κ K : Type} [Field K] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι K[X]} {d : ℕ}

lemma elDet_deg (h : ∀ i j, (A i j).natDegree ≤ d) :
    A.det.natDegree ≤ Fintype.card ι * d := by
  rw [Matrix.det_apply']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e _
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_intCast,zero_add]
  apply (Polynomial.natDegree_prod_le _ _).trans
  simpa using Finset.sum_le_sum (s:=univ) (fun i _ => h (e i) i)

lemma elDet_top {w : ι → ℕ} (h : ∀ i j, (A i j).natDegree = w j)
    (hn : ∀ i j, A i j ≠ 0) :
    A.det.coeff (∑ j, w j) = (Matrix.of fun i j => (A i j).leadingCoeff).det := by
  rw [Matrix.det_apply',Matrix.det_apply',finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro e _
  rw [Polynomial.coeff_intCast_mul]
  have hw : (∏ i, A (e i) i).natDegree = ∑ i,w i := by
    rw [Polynomial.natDegree_prod _ _ (fun i _ => hn _ _)]
    simp only [h]
  rw [← hw,Polynomial.coeff_natDegree,Polynomial.leadingCoeff_prod]
  rfl

lemma elDet_zero {B : Matrix ι ι K} {y : ι → K}
    (hy : y ≠ 0) (h : ∀ i, ∑ j, B i j * y j = 0) : B.det = 0 := by
  by_contra hn
  apply hy
  exact Matrix.mulVec_injective_of_det_ne_zero hn ((funext h).trans (Matrix.mulVec_zero B).symm)

lemma elDet_eval (A : Matrix ι ι K[X]) (x : K) :
    A.det.eval x = (Matrix.of fun i j => (A i j).eval x).det :=
  RingHom.map_det (Polynomial.evalRingHom x) A

lemma elRoot_bound [Fintype κ] {P : K[X]} (hp : P ≠ 0)
    {t : κ → K} (ht : Function.Injective t) (h : ∀ i, P.eval (t i) = 0) :
    Fintype.card κ ≤ P.natDegree := by
  classical
  have he : univ.image t ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (h i))
  have hc := (Finset.card_le_card he).trans
    (P.roots.toFinset_card_le.trans (Polynomial.card_roots' P))
  simpa [Finset.card_image_of_injective _ ht] using hc

end
end

section

open Finset Polynomial
section
variable {d q : ℕ} {F : ℝ → ℝ → ℝ} {P Q : Polynomial (Polynomial ℝ)}

def elLine (f : ℝ → ℝ) (q : ℕ) : Prop :=
  ∃ P : ℝ[X], P.natDegree ≤ q ∧ ∀ t, P.eval t = f t

def elPlane (F : ℝ → ℝ → ℝ) (q : ℕ) : Prop :=
  ∀ a b c d : ℝ, elLine (fun t => F (a+b*t) (c+d*t)) q

noncomputable def elAt (P : Polynomial (Polynomial ℝ)) (t s : ℝ) :=
  (P.map (Polynomial.evalRingHom t)).eval s

lemma elAt_ext (h : ∀ t s, elAt P t s = elAt Q t s) : P = Q := by
  apply Polynomial.ext
  intro j
  apply Polynomial.funext
  intro t
  have he : P.map (Polynomial.evalRingHom t) = Q.map (Polynomial.evalRingHom t) :=
    Polynomial.funext (h t)
  exact (coeff_map _ j).symm.trans ((congrArg (fun p : ℝ[X] => p.coeff j) he).trans
    (coeff_map _ j))

lemma elPlane_h (h : elPlane F q) (y : ℝ) : elLine (fun x => F x y) q := by
  simpa using h 0 1 y 0

lemma elPlane_v (h : elPlane F q) (x : ℝ) : elLine (F x) q := by
  simpa using h x 0 0 1

lemma elPlane_translate (h : elPlane F q) (x y : ℝ) :
    elPlane (fun u v => F (u+x) (v+y)) q := by
  intro a b c d
  simpa only [add_right_comm a x, add_right_comm c y] using h (a+x) b (c+y) d

set_option maxHeartbeats 800000 in
lemma elAt_model (h : elPlane F q) :
    ∃ P : Polynomial (Polynomial ℝ), P.natDegree ≤ q ∧
      (∀ j, (P.coeff j).natDegree ≤ q) ∧ ∀ t s, elAt P t s = F t s := by
  let v : ℕ → ℝ := Nat.cast
  let S := Finset.range (q+1)
  have hc : S.card = q+1 := Finset.card_range _
  have hv : Set.InjOn v S := Nat.cast_injective.injOn
  choose Y hy he using fun i => elPlane_h h (v i)
  let B (i : ℕ) := Lagrange.basis S v i
  let P : Polynomial (Polynomial ℝ) := ∑ i ∈ S, C (Y i) * (B i).map C
  refine ⟨P,?_,?_,?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    have hh : (B i).natDegree = q := by rw [show B i = _ from rfl,Lagrange.natDegree_basis hv hi,hc]; omega
    exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_map_le.trans hh.le)
  · intro j
    rw [show P = _ from rfl,finsetSum_coeff]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    rw [coeff_C_mul,coeff_map,mul_comm]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hy i)
  intro t s
  obtain ⟨Z,hz,he'⟩ := elPlane_v h t
  have hd : Z.degree < (S.card:WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (by rw [hc]; exact_mod_cast Nat.lt_succ_of_le hz)
  have heq : Z = Lagrange.interpolate S v (fun i => (Y i).eval t) :=
    Lagrange.eq_interpolate_of_eval_eq _ hv hd (fun i _ => (he' _).trans (he i t).symm)
  rw [← he' s,heq,elAt,Lagrange.interpolate_apply]
  refine congrArg (fun R : ℝ[X] => R.eval s) ?_
  rw [show P = _ from rfl,Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hh : (Polynomial.evalRingHom t).comp C = RingHom.id ℝ := by ext; simp
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map,hh,Polynomial.map_id]
  rfl

end
end

section

open Finset Polynomial
section
variable {d q : ℕ} {F : ℝ → ℝ → ℝ} {P Q : Polynomial (Polynomial ℝ)}

noncomputable def elSlide (u v : ℤ) (P : Polynomial (Polynomial ℝ)) :=
  taylor (v:ℝ[X]) (P.map (elBase u).toRingHom)

noncomputable def elMap (P : Polynomial (Polynomial ℝ)) :=
  P.map (algebraMap ℝ[X] elFrac)

lemma elSlide_eval (u v : ℤ) (P : Polynomial (Polynomial ℝ)) (t s : ℝ) :
    elAt (elSlide u v P) t s = elAt P (t+u) (s+v) := by
  have he : (Polynomial.evalRingHom t).comp (elBase u).toRingHom =
      Polynomial.evalRingHom (t+u) := by
    apply RingHom.ext
    intro P
    exact taylor_eval _ _ _
  rw [elAt,elSlide,Polynomial.map_taylor,taylor_eval,Polynomial.map_map,he,map_intCast,elAt]

lemma elSlide_map (u v : ℤ) (P : Polynomial (Polynomial ℝ)) :
    elMap (elSlide u v P) = elShift u v (elMap P) := by
  have he : (algebraMap ℝ[X] elFrac).comp (elBase u).toRingHom =
      (elTrans u).toRingHom.comp (algebraMap ℝ[X] elFrac) := by
    apply RingHom.ext
    intro Q
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap (K:=elFrac)
      (L:=elFrac) (elBase u) Q).symm
  rw [elMap,elSlide,elShift_apply,elMap,Polynomial.map_taylor,
    Polynomial.map_map,Polynomial.map_map,he,map_intCast]

lemma elMap_deg (P : Polynomial (Polynomial ℝ)) : (elMap P).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _) P

lemma elSlide_deg (u v : ℤ) (P : Polynomial (Polynomial ℝ)) :
    (elSlide u v P).natDegree = P.natDegree := by
  rw [← elMap_deg,elSlide_map,elShift_degree,elMap_deg]

lemma elMap_ne (hp : P ≠ 0) : elMap P ≠ 0 := by
  intro he
  apply hp
  apply Polynomial.map_injective (algebraMap ℝ[X] elFrac) (IsFractionRing.injective _ _)
  rw [Polynomial.map_zero]
  exact he

lemma elSlide_coeff (h : elPlane F q) (he : ∀ t s, elAt P t s = F t s)
    (u v : ℤ) (i : ℕ) : ((elSlide u v P).coeff i).natDegree ≤ q := by
  obtain ⟨Q,_,hq,he'⟩ := elAt_model (elPlane_translate h (u:ℝ) (v:ℝ))
  have hh : elSlide u v P = Q := elAt_ext fun t s => by rw [elSlide_eval,he,he']
  rw [hh]
  exact hq i

end
end

section

open Finset Polynomial Matrix
section
variable {ι : Type} [Fintype ι] {d q : ℕ} {u v : ι → ℤ}
  {F : ℝ → ℝ → ℝ} {P : Polynomial (Polynomial ℝ)}

noncomputable def elArray (P : Polynomial (Polynomial ℝ)) (u v : ι → ℤ) (d : ℕ) :
    Matrix (ι × Fin d) (Fin (2*d)) ℝ[X] :=
  Matrix.of fun r k => (X^r.2.val * elSlide (u r.1) (v r.1) P).coeff k

omit [Fintype ι] in
lemma elArray_degree (h : elPlane F q) (he : ∀ t s, elAt P t s = F t s)
    (r : ι × Fin d) (k : Fin (2*d)) : (elArray P u v d r k).natDegree ≤ q := by
  rw [elArray,Matrix.of_apply,coeff_X_pow_mul']
  split
  · exact elSlide_coeff h he _ _ _
  simp

omit [Fintype ι] in
lemma elArray_frac (P : Polynomial (Polynomial ℝ)) (u v : ι → ℤ) (d : ℕ)
    (r : Fin (2*d) → ι × Fin d) :
    algebraMap ℝ[X] elFrac (((elArray P u v d).submatrix r id).det) =
      ((elBezout (fun j => elShift (u j) (v j) (elMap P)) d).submatrix r id).det := by
  rw [RingHom.map_det]
  congr 1
  ext i k
  change algebraMap ℝ[X] elFrac ((X^(r i).2.val * elSlide (u (r i).1) (v (r i).1) P).coeff k)
    = (X^(r i).2.val * elShift (u (r i).1) (v (r i).1) (elMap P)).coeff k
  rw [← Polynomial.coeff_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    ← elSlide_map]
  rfl

lemma elCoeff_eval {m : ℕ} (h : P.natDegree < m) (t s : ℝ) :
    ∑ k : Fin m, (P.coeff k).eval t * s^k.val = elAt P t s := by
  rw [elAt,Polynomial.eval_eq_sum_range' (n:=m) (Polynomial.natDegree_map_le.trans_lt h),
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ => by rw [coeff_map]; rfl

omit [Fintype ι] in
lemma elArray_zero (he : ∀ t s, elAt P t s = F t s) (hd : P.natDegree = d)
    {t s : ℝ} (hz : ∀ i, F (t+u i) (s+v i) = 0)
    (r : Fin (2*d) → ι × Fin d) (hpos : 0 < d) :
    (((elArray P u v d).submatrix r id).det).eval t = 0 := by
  rw [elDet_eval]
  let y (k : Fin (2*d)) := s^k.val
  have hy : y ≠ 0 := by
    intro h
    have := congrFun h ⟨0,by omega⟩
    simp [y] at this
  refine elDet_zero hy ?_
  intro i
  let T := elSlide (u (r i).1) (v (r i).1) P
  have ht : (X^(r i).2.val * T).natDegree < 2*d := by
    apply lt_of_le_of_lt Polynomial.natDegree_mul_le
    rw [natDegree_X_pow,show T = _ from rfl,elSlide_deg,hd]
    have := (r i).2.isLt
    omega
  apply (elCoeff_eval ht t s).trans
  have hh : elAt T t s = 0 := by rw [show T = _ from rfl,elSlide_eval,he,hz]
  unfold elAt at *
  rw [Polynomial.map_mul,eval_mul,hh,mul_zero]

end
end

section

open Finset Polynomial Matrix
section
variable {ι : Type} [Fintype ι] {d q : ℕ} {u v : ι → ℤ}
  {F : ℝ → ℝ → ℝ} {P : Polynomial (Polynomial ℝ)}

lemma elIdeal_small [Nonempty ι] (hu : Function.Injective u)
    (hc : 2*q*q < Fintype.card ι) (h : elPlane F q)
    (he : ∀ t s, elAt P t s = F t s) (hd : P.natDegree = d) (hdq : d ≤ q)
    (hpos : 0 < d) (hz : ∀ i j, F (u i+(u j:ℝ)) (v i+(v j:ℝ)) = 0) :
    Ideal.span (Set.range (fun j => elShift (u j) (v j) (elMap P))) ≠ ⊤ := by
  intro hi
  obtain ⟨r,hr⟩ := elBezout_minor (fun j => by rw [elShift_degree,elMap_deg,hd]) hpos hi
  let A := (elArray P u v d).submatrix r id
  have hn : A.det ≠ 0 := by
    intro he'
    apply hr
    rw [← elArray_frac,show ((elArray P u v d).submatrix r id).det = 0 from he',map_zero]
  have hh : A.det.natDegree ≤ 2*q*q := by
    have ht := elDet_deg (A:=A) (d:=q) (fun _ _ => elArray_degree h he _ _)
    rw [Fintype.card_fin] at ht
    exact ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdq))
  have hk : Fintype.card ι ≤ A.det.natDegree :=
    elRoot_bound hn (t:=fun i => (u i:ℝ)) (Int.cast_injective.comp hu)
      (fun i => elArray_zero he hd (v:=v) (hz i) r hpos)
  exact hc.not_ge (hk.trans hh)

lemma elDeg_pos [Nonempty ι] (hu : Function.Injective u)
    (hc : q < Fintype.card ι) (hs : ∀ j, (P.coeff j).natDegree ≤ q)
    (he : ∀ t s, elAt P t s = F t s) (hp : P ≠ 0)
    (hz : ∀ i j, F (u i+(u j:ℝ)) (v i+(v j:ℝ)) = 0) : 0 < P.natDegree := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  by_contra! h
  have heq : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  have hn : P.coeff 0 ≠ 0 := fun h0 => hp (heq.trans (by rw [h0,map_zero]))
  have hi : Function.Injective (fun i => (u i:ℝ) + u j) :=
    fun i k he' => hu (Int.cast_injective (add_right_cancel he'))
  have hh (i) : (P.coeff 0).eval ((u i:ℝ)+u j) = 0 := by
    have ht := hz i j
    rw [← he,heq,elAt,Polynomial.map_C,eval_C] at ht
    exact ht
  exact hc.not_ge ((elRoot_bound hn hi hh).trans (hs _))

lemma elAdditive (hu : Function.Injective u) (hc : 2*q*q < Fintype.card ι)
    (h : elPlane F q) (hne : ∃ t s, F t s ≠ 0)
    (hz : ∀ i j, F (u i+(u j:ℝ)) (v i+(v j:ℝ)) = 0) :
    ∃ a b : ℤ, a ≠ 0 ∧ (univ.image (fun i => a*v i - b*u i)).card ≤ q := by
  have hq : q < Fintype.card ι := lt_of_le_of_lt (by cases q <;> nlinarith : q ≤ 2*q*q) hc
  have : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_le q |>.trans_lt hq)
  obtain ⟨P,hd,hs,he⟩ := elAt_model h
  obtain ⟨t,s,ht⟩ := hne
  have hp : P ≠ 0 := fun h0 => ht (by rw [← he,h0]; simp [elAt])
  have hi := elIdeal_small hu hc h he rfl hd (elDeg_pos hu hq hs he hp hz) hz
  have hg := not_not.mp (mt elIdeal hi)
  obtain ⟨g,hm,hirr,hdiv⟩ := hg
  have hd' := (elMap_deg P).trans_le hd
  obtain ⟨a,b,ha,hb⟩ := elCommon_factor (elMap_ne hp) hirr hm u v hu (hd'.trans_lt hq) hdiv
  exact ⟨a,b,ha,hb.trans hd'⟩

end
end

section

open Finset Polynomial Matrix
section
variable {ι : Type} [Fintype ι] {d q : ℕ} {u v : ι → ℤ}
  {F : ℝ → ℝ → ℝ} {P : Polynomial (Polynomial ℝ)}

open Filter

lemma elShear_exists (hi : Function.Injective (fun i => (u i,v i))) :
    ∃ c : ℤ, Function.Injective (fun i => u i+c*v i) := by
  obtain ⟨c,hc⟩ := (eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_gt_atTop |u i-u j|).exists
  refine ⟨c,?_⟩
  intro i j he
  change u i+c*v i = u j+c*v j at he
  have hh : v i = v j := by
    by_contra hn
    have hh := hc i j
    have ht : 0 < c := (abs_nonneg _).trans_lt hh
    have hp : (1:ℤ) ≤ |v j-v i| := by
      have := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn))
      omega
    rw [show u i-u j=c*(v j-v i) by linarith,abs_mul,abs_of_pos ht] at hh
    exact hh.not_ge (le_mul_of_one_le_right ht.le hp)
  rw [hh] at he
  exact hi (Prod.ext (add_right_cancel he) hh)

omit [Fintype ι] in
lemma elShear_plane (h : elPlane F q) (e : ℝ) :
    elPlane (fun x y => F (x-e*y) y) q := by
  intro a b c d
  convert h (a-e*c) (b-e*d) c d using 1
  ext t
  ring_nf

lemma elProjection (hi : Function.Injective (fun i => (u i,v i)))
    (hc : 2*q*q < Fintype.card ι) (h : elPlane F q) (hne : ∃ t s, F t s ≠ 0)
    (hz : ∀ i j, F (u i+(u j:ℝ)) (v i+(v j:ℝ)) = 0) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ (univ.image (fun i => a*v i - b*u i)).card ≤ q := by
  obtain ⟨c,hc'⟩ := elShear_exists hi
  obtain ⟨t,s,ht⟩ := hne
  have he : F (t+c*s-c*s) s ≠ 0 := by simpa using ht
  have hh (i j) : F (((u i+c*v i:ℤ):ℝ) + ((u j+c*v j:ℤ):ℝ) -
      c*((v i:ℝ)+v j)) (v i+(v j:ℝ)) = 0 := by
    push_cast
    convert hz i j using 2
    ring
  obtain ⟨a,b,ha,hb⟩ := elAdditive hc' hc (elShear_plane h c) ⟨_,_,he⟩ hh
  have hn : a-b*c ≠ 0 ∨ b ≠ 0 := by by_cases h0 : b = 0 <;> simp [h0,ha]
  refine ⟨a-b*c,b,hn,?_⟩
  rw [show (fun i => (a-b*c)*v i - b*u i) = (fun i => a*v i-b*(u i+c*v i))
    from funext fun _ => by ring]
  exact hb

end
end

section

open Finset Polynomial Matrix
section
variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]
  {R q : ℕ} {l : σ → ℕ} {z : ι → ℝ}

lemma elRoot_image {P : ℝ[X]} (hp : P ≠ 0) (h : ∀ i, P.eval (z i) = 0) :
    (univ.image z).card ≤ P.natDegree := by
  let S := univ.image z
  have he (i : S) : P.eval i.val = 0 := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp i.property
    rw [← hj,h]
  simpa [S] using elRoot_bound hp Subtype.val_injective he

lemma elMinor_any {K : Type} [Field K] (A : Matrix ι σ K)
    (h : ∀ y : σ → K, (∀ i, ∑ j, A i j*y j = 0) → y = 0) :
    ∃ r : σ → ι, (A.submatrix r id).det ≠ 0 := by
  classical
  let e := (Fintype.equivFin σ).symm
  have hh (y : Fin (Fintype.card σ) → K)
      (hy : ∀ i, ∑ j, A i (e j)*y j = 0) : y = 0 := by
    have hc : y ∘ e.symm = 0 := by
      apply h
      intro i
      rw [← e.sum_comp (fun j => A i j * (y ∘ e.symm) j)]
      simpa using hy i
    exact funext fun j => by simpa using congrFun hc (e j)
  obtain ⟨s,hs⟩ := elMinor_full (A.submatrix id e) hh
  refine ⟨s ∘ e.symm,?_⟩
  have he : A.submatrix (s ∘ e.symm) id =
      ((A.submatrix id e).submatrix s id).submatrix e.symm e.symm := by ext; simp
  rw [he,Matrix.det_submatrix_equiv_self]
  exact hs

omit [DecidableEq σ] in
lemma elPower_independent (hl : Function.Injective l) (hb : ∀ j, l j ≤ R)
    (hz : R < (univ.image z).card) (y : σ → ℝ)
    (h : ∀ i, ∑ j, z i ^ l j * y j = 0) : y = 0 := by
  classical
  let P : ℝ[X] := ∑ j, C (y j) * X^l j
  have hd : P.natDegree ≤ R := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    exact fun j _ => (Polynomial.natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact hb j)
  have he (i) : P.eval (z i) = 0 := by
    rw [show P = _ from rfl,Polynomial.eval_finsetSum]
    exact (Finset.sum_congr rfl fun j _ => by rw [eval_mul,eval_C,eval_pow,eval_X,mul_comm]).trans (h i)
  have hp : P = 0 := by
    by_contra hn
    exact hz.not_ge ((elRoot_image hn he).trans hd)
  funext j
  calc
    y j = P.coeff (l j) := by
      rw [show P = _ from rfl,finsetSum_coeff]
      simp [coeff_C_mul,coeff_X_pow,hl.eq_iff]
    _ = _ := by simp [hp]

lemma elPower_minor (hl : Function.Injective l) (hb : ∀ j, l j ≤ R)
    (hz : R < (univ.image z).card) :
    ∃ r : σ → ι, (Matrix.of fun i j => z (r i)^l j).det ≠ 0 :=
  elMinor_any (Matrix.of fun i j => z i^l j) (elPower_independent hl hb hz)

end
end

section

open Finset Polynomial Matrix
section
variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]
  {R q : ℕ} {l : σ → ℕ} {z : ι → ℝ}

noncomputable def elOrbit (l : σ → ℕ) (z r : σ → ℝ) (P : σ → ℝ[X]) :=
  Matrix.of fun i j => taylor (r i) (P j) * C (z i ^ l j)

lemma elOrbit_ne {z : σ → ℝ} {P : σ → ℝ[X]} (r : σ → ℝ) (hz : ∀ i, z i ≠ 0)
    (hp : ∀ j, P j ≠ 0) (hd : (Matrix.of fun i j => z i ^ l j).det ≠ 0) :
    (elOrbit l z r P).det ≠ 0 := by
  have hn (i j) : elOrbit l z r P i j ≠ 0 := by
    rw [elOrbit,Matrix.of_apply]
    exact mul_ne_zero ((taylor_eq_zero _ _).not.mpr (hp j))
      (Polynomial.C_ne_zero.mpr (pow_ne_zero _ (hz i)))
  have he (i j) : (elOrbit l z r P i j).natDegree = (P j).natDegree := by
    rw [elOrbit,Matrix.of_apply,Polynomial.natDegree_mul_C
      (pow_ne_zero _ (hz i)),natDegree_taylor]
  have hs : Matrix.of (fun i j => (elOrbit l z r P i j).leadingCoeff) =
      Matrix.of (fun i j => (P j).leadingCoeff * (Matrix.of fun i j => z i ^ l j) i j) := by
    ext i j
    simp [elOrbit,leadingCoeff_mul]
  have hh := elDet_top he hn
  rw [hs,Matrix.det_mul_row] at hh
  intro h0
  rw [h0,Polynomial.coeff_zero] at hh
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ =>
    Polynomial.leadingCoeff_ne_zero.mpr (hp j))) hd hh.symm

lemma elOrbit_deg {P : σ → ℝ[X]} {z : σ → ℝ} (r : σ → ℝ)
    (hp : ∀ j, (P j).natDegree ≤ q) :
    (elOrbit l z r P).det.natDegree ≤ Fintype.card σ * q := by
  apply elDet_deg
  intro i j
  rw [elOrbit,Matrix.of_apply]
  apply natDegree_mul_le.trans
  rw [natDegree_C,natDegree_taylor,add_zero]
  exact hp j

lemma elOrbit_eval (z r : σ → ℝ) (l : σ → ℕ) (P : σ → ℝ[X]) (t : ℝ) :
    (elOrbit l z r P).det.eval t =
      (Matrix.of fun i j => (P j).eval (t+r i) * z i ^ l j).det := by
  rw [elDet_eval]
  congr 1
  ext i j
  simp [elOrbit,taylor_eval]

end
end

section

open Finset Polynomial Matrix
section
variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]
  {R q : ℕ} {l : σ → ℕ} {z : ι → ℝ}

lemma elActive_sum {S : Finset (Fin (R+1))} {f : Fin (R+1) → ℝ}
    (h : ∀ j ∉ S, f j = 0) : ∑ j : S, f j.val = ∑ j, f j := by
  rw [Finset.sum_coe_sort,Finset.sum_subset (subset_univ S) (fun j _ => h j)]

lemma elActive_minor (S : Finset (Fin (R+1))) (hz : R < (univ.image z).card) :
    ∃ r : S → ι, (Matrix.of fun i (j : S) => z (r i)^j.val.val).det ≠ 0 :=
  elPower_minor (l:=fun j : S => j.val.val)
    (Fin.val_injective.comp Subtype.val_injective) (fun j => Nat.lt_succ_iff.mp j.val.isLt) hz

lemma elActive_card (S : Finset (Fin (R+1))) :
    Fintype.card S * q ≤ (R+1)*q := by
  apply Nat.mul_le_mul_right
  simpa using Finset.card_le_univ S

lemma elCrowd {t r y : ι → ℝ} (hi : Function.Injective t)
    (hN : (R+1)*q < Fintype.card ι) (hz : R < (univ.image z).card)
    (hz0 : ∀ i, z i ≠ 0) (hy0 : ∀ i, y i ≠ 0)
    {P : Fin (R+1) → ℝ[X]} (hp : ∀ j, (P j).natDegree ≤ q)
    (h : ∀ i k, ∑ j, (P j).eval (t k + r i) * (z i * y k)^j.val = 0) :
    ∀ j, P j = 0 := by
  classical
  intro j
  by_contra hj
  let S := univ.filter (fun j => P j ≠ 0)
  let l (j : S) := j.val.val
  let Q (j : S) := P j.val
  have hn (j : S) : Q j ≠ 0 := (mem_filter.mp j.property).2
  obtain ⟨s,hs⟩ := elActive_minor S hz
  let f := (elOrbit l (z ∘ s) (r ∘ s) Q).det
  have hf : f ≠ 0 := elOrbit_ne _ (fun i => hz0 _) hn hs
  have hd : f.natDegree ≤ (R+1)*q :=
    (elOrbit_deg _ (P:=Q) (fun j => hp j.val)).trans (elActive_card S)
  apply hN.not_ge
  refine (elRoot_bound hf hi ?_).trans hd
  intro k
  rw [show f = _ from rfl,elOrbit_eval]
  let w (a : S) := y k ^ l a
  have hw : w ≠ 0 := fun h0 => pow_ne_zero _ (hy0 k)
    (congrFun h0 ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
  apply elDet_zero hw
  intro a
  let g (j : Fin (R+1)) := (P j).eval (t k+r (s a)) * (z (s a)*y k)^j.val
  have hg (j : Fin (R+1)) (hjs : j ∉ S) : g j = 0 := by
    have hh : P j = 0 := by simpa [S] using hjs
    simp [g,hh]
  apply Eq.trans _ ((elActive_sum hg).trans (h (s a) k))
  exact Finset.sum_congr rfl fun j _ => by simp [g,w,l,Q,mul_pow,mul_assoc]

end
end

section

open Finset Polynomial Matrix
section
variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]
  {R q : ℕ} {l : σ → ℕ} {z : ι → ℝ}

variable {F : σ → ℝ → ℝ → ℝ}

omit [DecidableEq σ] in
lemma elHorizontal (h : ∀ j, elPlane (F j) q) (hn : ∀ j, ∃ t v, F j t v ≠ 0) :
    ∃ (v : ℝ) (P : σ → ℝ[X]), (∀ j, P j ≠ 0) ∧ ∀ j t, (P j).eval t = F j t v := by
  choose x y hy using hn
  choose Q _ he using fun j => elPlane_v (h j) (x j)
  have ht : (∏ j, Q j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ h0 =>
    hy j (by rw [← he,h0]; simp)
  obtain ⟨v,hv⟩ : ∃ v, (∏ j, Q j).eval v ≠ 0 := by
    by_contra! hh
    exact ht (Polynomial.funext fun v => (hh v).trans Polynomial.eval_zero.symm)
  rw [Polynomial.eval_prod] at hv
  choose P _ he' using fun j => elPlane_h (h j) v
  refine ⟨v,P,?_,he'⟩
  intro j hj
  apply Finset.prod_ne_zero_iff.mp hv j (mem_univ j)
  dsimp only at he'
  rw [he,← he',hj]
  simp

noncomputable def elHoriz (l : σ → ℕ) (z r : σ → ℝ)
    (F : σ → ℝ → ℝ → ℝ) (t v : ℝ) :=
  (Matrix.of fun i j => F j (t+r i) v * z i ^ l j).det

lemma elHoriz_ne {z : σ → ℝ} (r : σ → ℝ) (h : ∀ j, elPlane (F j) q)
    (hn : ∀ j, ∃ t v, F j t v ≠ 0) (hz : ∀ i, z i ≠ 0)
    (hd : (Matrix.of fun i j => z i ^ l j).det ≠ 0) :
    ∃ t v, elHoriz l z r F t v ≠ 0 := by
  obtain ⟨v,P,hp,he⟩ := elHorizontal h hn
  have hh := elOrbit_ne r hz hp hd
  by_contra! h0
  apply hh
  apply Polynomial.funext
  intro t
  rw [elOrbit_eval,Polynomial.eval_zero]
  simp only [he]
  exact h0 t v

lemma elHoriz_plane (l : σ → ℕ) (z r : σ → ℝ) (h : ∀ j, elPlane (F j) q) :
    elPlane (elHoriz l z r F) (Fintype.card σ * q) := by
  intro a b c d
  choose P hp he using fun i j => h j (a+r i) b c d
  let A := Matrix.of fun i j => P i j * C (z i^l j)
  refine ⟨A.det,elDet_deg ?_,?_⟩
  · intro i j
    unfold A
    rw [Matrix.of_apply]
    apply natDegree_mul_le.trans
    rw [natDegree_C,add_zero]
    exact hp i j
  intro t
  dsimp only
  rw [elDet_eval,elHoriz]
  congr 1
  ext i j
  simp only [A,Matrix.of_apply,eval_mul,eval_C,he]
  rw [add_right_comm]

lemma elPlane_mono {q' : ℕ} {f : ℝ → ℝ → ℝ} (h : elPlane f q) (h' : q ≤ q') : elPlane f q' := by
  intro a b c d
  obtain ⟨P,hP,he⟩ := h a b c d
  exact ⟨P,hP.trans h',he⟩

end
end

section

open Finset Polynomial Matrix
section
variable {ι : Type} [Fintype ι] {R q : ℕ} {u v : ι → ℤ}
  {F : Fin (R+1) → ℝ → ℝ → ℝ} {z : ι → ℝ}

def elTri (u v : ι → ℤ) (z : ι → ℝ) (F : Fin (R+1) → ℝ → ℝ → ℝ) : Prop :=
  ∀ i j k, ∑ e, F e (u j+(u k:ℝ)+u i) (v j+(v k:ℝ)+v i) *
    (z i * (z j*z k))^e.val = 0

def elLevel (u v : ι → ℤ) (a b : ℤ) (i : ι) := a*v i-b*u i

lemma elSmall (hi : Function.Injective (fun i => (u i,v i)))
    (hc : 2*((R+1)*q)*((R+1)*q) < Fintype.card ι)
    (h : ∀ e, elPlane (F e) q) (hne : ∃ e t s, F e t s ≠ 0)
    (hz : ∀ i, z i ≠ 0) (ht : elTri u v z F)
    (g : Fin (R+1) → ι) (hg : ∀ i, v (g i) = 0) (hs : Function.Injective (z ∘ g)) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ (univ.image (elLevel u v a b)).card ≤ (R+1)*q := by
  classical
  let S := univ.filter (fun e => ∃ t s, F e t s ≠ 0)
  obtain ⟨e,he⟩ := hne
  let j0 : S := ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have hh : R < (univ.image (z ∘ g)).card := by simp [Finset.card_image_of_injective _ hs]
  obtain ⟨r,hr⟩ := elActive_minor S hh
  let l (j : S) := j.val.val
  let a (j : S) := (u (g (r j)):ℝ)
  let b := (z ∘ g) ∘ r
  let T (j : S) := F j.val
  have hT (j : S) : elPlane (T j) q := h j.val
  have hn (j : S) : ∃ t s, T j t s ≠ 0 := (mem_filter.mp j.property).2
  have hb (j) : b j ≠ 0 := hz _
  refine elProjection hi hc (elPlane_mono (elHoriz_plane l b a hT) (elActive_card S))
    (elHoriz_ne a hT hn hb hr) ?_
  intro j k
  let w (e : S) := (z j*z k)^l e
  have hw : w ≠ 0 := fun h0 => pow_ne_zero _ (mul_ne_zero (hz j) (hz k)) (congrFun h0 j0)
  apply elDet_zero hw
  intro i
  let f (e : Fin (R+1)) := F e (u j+(u k:ℝ)+u (g (r i))) (v j+(v k:ℝ)+v (g (r i))) *
    (z (g (r i)) * (z j*z k))^e.val
  have hf (e : Fin (R+1)) (h0 : e ∉ S) : f e = 0 := by
    have hh : ∀ t s, F e t s = 0 := by simpa [S] using h0
    simp [f,hh]
  apply Eq.trans _ ((elActive_sum hf).trans (ht (g (r i)) j k))
  exact Finset.sum_congr rfl fun e _ => by simp [l,a,b,T,f,w,hg,mul_assoc,mul_pow]

end
end

section

open Finset Polynomial Matrix
section
variable {ι : Type} [Fintype ι] {R q : ℕ} {u v : ι → ℤ}
  {F : Fin (R+1) → ℝ → ℝ → ℝ} {z : ι → ℝ}

variable {a b : ℤ}

def elRun (u v : ι → ℤ) (a b : ℤ) (i : ι) := a*u i + b*v i

noncomputable def elRotate (f : ℝ → ℝ → ℝ) (a b : ℤ) (s t : ℝ) :=
  f ((a*t-b*s)/(a^2+(b:ℝ)^2)) ((b*t+a*s)/(a^2+(b:ℝ)^2))

lemma elRotate_back {f : ℝ → ℝ → ℝ} (h : a ≠ 0 ∨ b ≠ 0) (x y : ℝ) :
    elRotate f a b (a*y-b*x) (a*x+b*y) = f x y := by
  have hh : (a:ℝ)^2 + (b:ℝ)^2 ≠ 0 := by
    rcases h with ha|hb
    · have h' : (a:ℝ) ≠ 0 := by exact_mod_cast ha
      nlinarith [sq_pos_of_ne_zero h',sq_nonneg (b:ℝ)]
    have h' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
    nlinarith [sq_pos_of_ne_zero h',sq_nonneg (a:ℝ)]
  unfold elRotate
  congr 1 <;> field_simp <;> ring

lemma elRotate_plane {f : ℝ → ℝ → ℝ} (h : elPlane f q) (a b : ℤ) :
    elPlane (elRotate f a b) q := by
  intro c d e g
  let D := (a:ℝ)^2 + b^2
  convert h ((a*e-b*c)/D) ((a*g-b*d)/D) ((b*e+a*c)/D) ((b*g+a*d)/D) using 1
  ext t
  unfold elRotate D
  ring_nf

omit [Fintype ι] in
lemma elRotate_tri (h : a ≠ 0 ∨ b ≠ 0) (ht : elTri u v z F) :
    elTri (elLevel u v a b) (elRun u v a b) z (fun e => elRotate (F e) a b) := by
  intro i j k
  apply Eq.trans _ (ht i j k)
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  apply Eq.trans _ (elRotate_back (f:=F e) h (u j+(u k:ℝ)+u i) (v j+(v k:ℝ)+v i))
  congr 1 <;> simp only [elRun,elLevel] <;> push_cast <;> ring

omit [Fintype ι] in
lemma elRun_inj (h : a ≠ 0 ∨ b ≠ 0) (hi : Function.Injective (fun i => (u i,v i))) :
    Function.Injective (fun i => (elLevel u v a b i,elRun u v a b i)) := by
  intro i j he
  have hh : (a^2+b^2) ≠ 0 := by
    rcases h with ha|hb
    · nlinarith [sq_pos_of_ne_zero ha,sq_nonneg b]
    nlinarith [sq_pos_of_ne_zero hb,sq_nonneg a]
  obtain ⟨h0,h1⟩ := Prod.mk.inj he
  unfold elLevel at h0
  unfold elRun at h1
  apply hi
  refine Prod.ext (mul_left_cancel₀ hh ?_) (mul_left_cancel₀ hh ?_)
  · change (a^2+b^2)*u i = (a^2+b^2)*u j
    linear_combination a*h1 - b*h0
  change (a^2+b^2)*v i = (a^2+b^2)*v j
  linear_combination b*h1 + a*h0

end
end

section

open Finset Polynomial Matrix
section
variable {ι : Type} [Fintype ι] {R q : ℕ} {u v : ι → ℤ}
  {F : Fin (R+1) → ℝ → ℝ → ℝ} {z : ι → ℝ}

variable {κ : Type} [Fintype κ] {g : κ → ι} {c : ℤ}

omit [Fintype ι] in
lemma elParallel_one (h : ∀ e, elPlane (F e) q) (ht : elTri u v z F)
    (hz : ∀ i, z i ≠ 0) (hg : ∀ k, u (g k) = c)
    (hi : Function.Injective (v ∘ g)) (hN : (R+1)*q < Fintype.card κ)
    (hs : R < (univ.image (z ∘ g)).card) (i : ι) (e : Fin (R+1)) (t : ℝ) :
    F e (2*(c:ℝ)+u i) t = 0 := by
  let V (k : κ) := (v (g k):ℝ)
  let d := 2*(c:ℝ)+u i
  choose P hp he using fun e => elPlane_v (h e) d
  have hh (j k) : ∑ l, (P l).eval ((V k+v i) + V j) *
      (z (g j)*(z (g k)*z i))^l.val = 0 := by
    apply Eq.trans _ (ht (g j) (g k) i)
    apply Finset.sum_congr rfl
    intro l _
    rw [he,hg,hg]
    unfold d
    rw [two_mul,add_right_comm]
  have hv : Function.Injective (fun k => V k + (v i:ℝ)) :=
    fun _ _ he => hi (Int.cast_injective (add_right_cancel he))
  have hz' (k : κ) : z (g k)*z i ≠ 0 := mul_ne_zero (hz _) (hz i)
  have he' := elCrowd hv hN hs (fun j => hz (g j)) hz' hp hh e
  exact (he e t).symm.trans (by rw [he',Polynomial.eval_zero])

lemma elParallel_all (h : ∀ e, elPlane (F e) q) (ht : elTri u v z F)
    (hz : ∀ i, z i ≠ 0) (hg : ∀ k, u (g k) = c)
    (hi : Function.Injective (v ∘ g)) (hN : (R+1)*q < Fintype.card κ)
    (hs : R < (univ.image (z ∘ g)).card) (hu : q < (univ.image u).card)
    (e : Fin (R+1)) (s t : ℝ) : F e s t = 0 := by
  obtain ⟨P,hp,he⟩ := elPlane_h (h e) t
  have hv : (univ.image u).card ≤ (univ.image (fun i => 2*(c:ℝ)+u i)).card :=
    elCard_map _ _ fun _ _ h' => Int.cast_injective (add_left_cancel h')
  have hh : P = 0 := by
    by_contra hn
    have hz' (i) : P.eval (2*(c:ℝ)+u i) = 0 :=
      (he _).trans (elParallel_one h ht hz hg hi hN hs i e t)
    exact hu.not_ge (hv.trans ((elRoot_image hn hz').trans hp))
  exact (he _).symm.trans (by rw [hh,Polynomial.eval_zero])

end
end

section

open Finset Polynomial Matrix
section
variable {ι : Type} [Fintype ι] {R q : ℕ} {u v : ι → ℤ}
  {F : Fin (R+1) → ℝ → ℝ → ℝ} {z : ι → ℝ}

structure elGood (u v : ι → ℤ) (z : ι → ℝ) (R q : ℕ) : Prop where
  inj : Function.Injective (fun i => (u i,v i))
  big : 2*((R+1)*q)*((R+1)*q) < Fintype.card ι
  proj : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → q < (univ.image (elLevel u v a b)).card
  pos : ∀ i, z i ≠ 0
  many : ∀ S : Finset ι, (R+1)*q < S.card → R < (S.image z).card
  base : ∃ g : Fin (R+1) → ι, (∀ i, v (g i) = 0) ∧ Function.Injective (z ∘ g)

lemma elFull (h : elGood u v z R q) (hp : ∀ e, elPlane (F e) q)
    (ht : elTri u v z F) : ∀ e t s, F e t s = 0 := by
  classical
  by_contra! hne
  obtain ⟨g,hg,hg'⟩ := h.base
  obtain ⟨a,b,ha,hb⟩ := elSmall h.inj h.big hp hne h.pos ht g hg hg'
  let Q := (R+1)*q
  let L := elLevel u v a b
  let T := elRun u v a b
  have hh : (univ.image L).card * Q < (univ:Finset ι).card := by
    rw [Finset.card_univ]
    exact (Nat.mul_le_mul_right Q hb).trans_lt ((show Q*Q ≤ 2*Q*Q by nlinarith).trans_lt h.big)
  obtain ⟨c,_,hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=L) (fun i hi => Finset.mem_image_of_mem L hi) hh
  let S := univ.filter (fun i => L i = c)
  let f : S → ι := Subtype.val
  have hef (k : S) : L (f k) = c := (Finset.mem_filter.mp k.property).2
  have hin : Function.Injective (T ∘ f) := by
    intro i j he
    exact Subtype.ext (elRun_inj ha h.inj (Prod.ext ((hef i).trans (hef j).symm) he))
  have hs : (R+1)*q < Fintype.card S := by rw [Fintype.card_coe]; exact hc
  have hz : R < (univ.image (z ∘ f)).card := by
    have him : (univ.image (z ∘ f)) = S.image z := by ext; simp [f]
    rw [him]
    exact h.many S hc
  obtain ⟨e,t,s,he⟩ := hne
  apply he
  rw [← elRotate_back (f:=F e) ha t s]
  exact elParallel_all (fun e => elRotate_plane (hp e) a b) (elRotate_tri ha ht)
    h.pos hef hin hs hz (h.proj a b ha) _ _ _

end
end

section

open Finset
section
variable {L K D R P n m a b : ℕ}

abbrev elBox (L K : ℕ) := Fin (L+1) × Fin (L+1) × Fin (K+1)

def elU (n : ℕ) (g : elBox L K) := g.1.val + n*g.2.2.val
def elV (m : ℕ) (g : elBox L K) := g.2.1.val + m*g.2.2.val
def elUI (n : ℕ) (g : elBox L K) : ℤ := elU n g
def elVI (m : ℕ) (g : elBox L K) : ℤ := elV m g

def elLinear (n m : ℕ) (a b : ℤ) (g : elBox L K) : ℤ :=
  elLevel (elUI n) (elVI m) a b g

def elNoShort (D L n m : ℕ) : Prop :=
  ∀ i j : ℤ, |i| ≤ 2*(D:ℤ) → |j| ≤ 2*(D:ℤ) → (i ≠ 0 ∨ j ≠ 0) →
    4*(D:ℤ)*L < |i*n-j*m|

lemma elBox_inj (h : L < max n m) :
    Function.Injective (fun g : elBox L K => (elUI n g,elVI m g)) := by
  intro g h' he
  obtain ⟨hu,hv⟩ := Prod.mk.inj he
  unfold elUI elU at hu
  unfold elVI elV at hv
  have hh (g h' : elBox L K) (h1 : elU n g = elU n h') (h2 : elV m g = elV m h') :
      g.2.2.val ≤ h'.2.2.val := by
    by_contra! hlt
    have hu := Nat.mul_le_mul_left n hlt
    have hv := Nat.mul_le_mul_left m hlt
    unfold elU at h1
    unfold elV at h2
    rw [Nat.mul_succ] at hu hv
    omega
  have he1 : elU n g = elU n h' := Int.ofNat_injective hu
  have he2 : elV m g = elV m h' := Int.ofNat_injective hv
  have he3 := le_antisymm (hh _ _ he1 he2) (hh _ _ he1.symm he2.symm)
  rw [he3] at hu hv
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext he3))

lemma elBox_delta (g h : elBox L K) (n m : ℕ) (A B : ℤ)
    (he : elLinear n m A B g = elLinear n m A B h) :
    A*((g.2.1.val:ℤ)-h.2.1.val) - B*((g.1.val:ℤ)-h.1.val) =
      (B*n-A*m)*((g.2.2.val:ℤ)-h.2.2.val) := by
  unfold elLinear elLevel elUI elVI elU elV at he
  push_cast at he
  linarith only [he]

lemma elBox_sep (h : elNoShort D L n m) {A B : ℤ}
    (ha : |A| ≤ 2*(D:ℤ)) (hb : |B| ≤ 2*(D:ℤ)) (hn : A ≠ 0 ∨ B ≠ 0)
    (g i : elBox L K) (he : elLinear n m A B g = elLinear n m A B i) :
    g.2.2 = i.2.2 := by
  have hs := h B A hb ha hn.symm
  have h0 := elBox_delta _ _ _ _ _ _ he
  by_contra hne
  have hd : (1:ℤ) ≤ |(g.2.2.val:ℤ)-i.2.2.val| := by
    have hh : 0 < |(g.2.2.val:ℤ)-i.2.2.val| := abs_pos.mpr (by omega)
    omega
  have hu : |(g.1.val:ℤ)-i.1.val| ≤ L := by rw [abs_le]; omega
  have hv : |(g.2.1.val:ℤ)-i.2.1.val| ≤ L := by rw [abs_le]; omega
  have hh := le_mul_of_one_le_right (abs_nonneg (B*n-A*m)) hd
  rw [← abs_mul,← h0] at hh
  have ht := hh.trans (abs_sub _ _)
  rw [abs_mul,abs_mul] at ht
  linarith only [hs,ht,mul_le_mul ha hv (abs_nonneg _) (by positivity),
    mul_le_mul hb hu (abs_nonneg _) (by positivity)]

end
end

section

open Finset
section
variable {L K D R P n m a b : ℕ}

lemma elImage_le {ι σ κ : Type} [Fintype ι] [Fintype σ] [DecidableEq κ]
    (f : ι → σ) (g : σ → κ) :
    (univ.image (g ∘ f)).card ≤ (univ.image g).card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image_of_mem _ (mem_univ _)

lemma elImage_cut {ι σ κ : Type} [Fintype ι] [Fintype σ] [DecidableEq κ]
    (f : ι → σ) (g : σ → κ) (h : Function.Injective (g ∘ f)) :
    Fintype.card ι ≤ (univ.image g).card := by
  simpa only [Finset.card_image_of_injective _ h,card_univ] using elImage_le f g

lemma elShort_count (h : elNoShort D L n m) {A B : ℤ}
    (ha : |A| ≤ 2*(D:ℤ)) (hb : |B| ≤ 2*(D:ℤ)) (hn : A ≠ 0 ∨ B ≠ 0) :
    (L+1)*(K+1) ≤ (univ.image (elLinear (L:=L) (K:=K) n m A B)).card := by
  let f (i : Fin (L+1) × Fin (K+1)) : elBox L K :=
    if A = 0 then (i.1,0,i.2) else (0,i.1,i.2)
  have he : Function.Injective (elLinear n m A B ∘ f) := by
    intro i j hh
    have hk : i.2 = j.2 := by simpa [f,apply_ite] using elBox_sep h ha hb hn (f i) (f j) hh
    have ht := elBox_delta (f i) (f j) n m A B hh
    refine Prod.ext ?_ hk
    by_cases h0 : A = 0
    · have hB := hn.resolve_left (not_not.mpr h0)
      simp [f,h0,hk,hB,sub_eq_zero] at ht
      exact Fin.ext ht
    simp [f,h0,hk,sub_eq_zero] at ht
    exact Fin.ext ht
  simpa using elImage_cut f _ he

lemma elRatio_abs {A B x y : ℤ} (h : A*y = B*x) (h0 : A ≠ 0 ∨ B ≠ 0) (hle : |A| ≤ |B|) :
    |x| ≤ |y| := by
  have hb : 0 < |B| := by
    rcases h0 with ha|hb
    · exact (abs_pos.mpr ha).trans_le hle
    exact abs_pos.mpr hb
  apply le_of_mul_le_mul_left _ hb
  rw [← abs_mul,← h,abs_mul]
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

lemma elSmall_direction (hL : 2*D ≤ L) {A B : ℤ} (hn : A ≠ 0 ∨ B ≠ 0)
    (hc : (univ.image (elLinear (L:=L) (K:=K) n m A B)).card ≤ 2*(D*L)) :
    ∃ a b : ℤ, |a| ≤ 2*(D:ℤ) ∧ |b| ≤ 2*(D:ℤ) ∧ (a ≠ 0 ∨ b ≠ 0) ∧ A*b = B*a := by
  let f (i : Fin (L+1) × Fin (2*D+1)) : elBox L K :=
    if |A| ≤ |B| then (i.1,⟨i.2.val,by omega⟩,0) else (⟨i.2.val,by omega⟩,i.1,0)
  have hh : (univ.image (elLinear n m A B ∘ f)).card <
      (univ : Finset (Fin (L+1) × Fin (2*D+1))).card := by
    apply ((elImage_le f _).trans hc).trans_lt
    simp
    nlinarith
  obtain ⟨i,_,j,_,hne,he⟩ := Finset.exists_ne_map_eq_of_card_image_lt hh
  have ht := elBox_delta (f i) (f j) n m A B he
  let x := (i.1.val:ℤ)-j.1.val
  let y := (i.2.val:ℤ)-j.2.val
  have hy : |y| ≤ 2*(D:ℤ) := by unfold y; rw [abs_le]; omega
  have hn' : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h0
    unfold x y at h0
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  by_cases h0 : |A| ≤ |B|
  · have eq : A*y = B*x := sub_eq_zero.mp (by simpa only [f,ite_eq_left h0,
      sub_self,mul_zero] using ht)
    exact ⟨x,y,(elRatio_abs eq hn h0).trans hy,hy,hn',eq⟩
  have eq : A*x = B*y := sub_eq_zero.mp (by simpa only [f,ite_eq_right h0,
    sub_self,mul_zero] using ht)
  exact ⟨y,x,hy,(elRatio_abs eq.symm hn.symm (le_of_not_ge h0)).trans hy,hn'.symm,eq⟩
lemma elLevel_imp {A B a b x y : ℤ} (hn : A ≠ 0 ∨ B ≠ 0)
    (he : A*b = B*a) (h : A*y = B*x) : a*y = b*x := by
  rcases hn with ha|hb
  · apply mul_left_cancel₀ ha
    linear_combination a*h - x*he
  apply mul_left_cancel₀ hb
  linear_combination b*h - y*he

lemma elBox_proj (hL : 2*D ≤ L) (hK : 2*D ≤ K) (h : elNoShort D L n m)
    (A B : ℤ) (hn : A ≠ 0 ∨ B ≠ 0) :
    2*(D*L) < (univ.image (elLinear (L:=L) (K:=K) n m A B)).card := by
  by_contra! hc
  obtain ⟨a,b,ha,hb,hn',he⟩ := elSmall_direction hL hn hc
  have hh (g i : elBox L K) (h0 : elLinear n m A B g = elLinear n m A B i) :
      elLinear n m a b g = elLinear n m a b i := by
    unfold elLinear elLevel at *
    have ht := elLevel_imp (x:=elUI n g - elUI n i) (y:=elVI m g - elVI m i)
      hn he (by linarith only [h0])
    linarith only [ht]
  have ht := (elShort_count h ha hb hn').trans ((elCard_map _ _ hh).trans hc)
  nlinarith only [ht,Nat.mul_le_mul_right L hK,Nat.zero_le K,Nat.zero_le L]

end
end

section

open Finset
section
variable {L K D R P n m a b : ℕ}

def elIndependent (a b : ℕ) : Prop :=
  ∀ i j : ℤ, i*Real.log (a:ℝ) = j*Real.log (b:ℝ) → i=0 ∧ j=0

lemma elIndependent_nat (ha : 1 < a) (hb : 1 < b)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j) :
    elIndependent a b := by
  have ha' : 1 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 1 < (b:ℝ) := by exact_mod_cast hb
  have hA := Real.log_pos ha'
  have hB := Real.log_pos hb'
  have aux (i j : ℤ) (hip : 0 < i) (h : i*Real.log (a:ℝ) = j*Real.log (b:ℝ)) : False := by
    have hjp : (0:ℝ) < j := pos_of_mul_pos_left
      (h ▸ mul_pos (show (0:ℝ) < i by exact_mod_cast hip) hA) hB.le
    have hj : 0 < j := by exact_mod_cast hjp
    apply hi i.toNat j.toNat (by omega) (by omega)
    have he : (a:ℝ)^i.toNat = (b:ℝ)^j.toNat := by
      apply Real.log_injOn_pos (by rw [Set.mem_Ioi]; positivity) (by rw [Set.mem_Ioi]; positivity)
      rw [Real.log_pow,Real.log_pow]
      rw [← Int.cast_natCast i.toNat,Int.toNat_of_nonneg hip.le,
        ← Int.cast_natCast j.toNat,Int.toNat_of_nonneg hj.le]
      exact h
    exact_mod_cast he
  intro i j h
  rcases lt_trichotomy i 0 with hneg|h0|hpos
  · exact False.elim (aux (-i) (-j) (by omega) (by push_cast; linarith))
  · subst i
    have hj := (mul_eq_zero.mp (show (j:ℝ)*Real.log b = 0 by simpa using h.symm)).resolve_right hB.ne'
    exact ⟨rfl,by exact_mod_cast hj⟩
  exact False.elim (aux i j hpos h)

noncomputable def elZ (a b : ℕ) (r : ℝ) (g : elBox L K) :=
  ((a:ℝ)^g.1.val / (b:ℝ)^g.2.1.val) * r^g.2.2.val

lemma elZ_pos (ha : 1 < a) (hb : 1 < b) {r : ℝ} (hr : 0 < r)
    (g : elBox L K) : 0 < elZ a b r g := by
  unfold elZ
  positivity

lemma elZ_log (ha : 1 < a) (hb : 1 < b) {r : ℝ} (hr : 0 < r) (g : elBox L K) :
    Real.log (elZ a b r g) = g.1.val * Real.log (a:ℝ) - g.2.1.val * Real.log (b:ℝ) +
      g.2.2.val * Real.log r := by
  unfold elZ
  rw [Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow]

lemma elZ_inj (ha : 1 < a) (hb : 1 < b) (hi : elIndependent a b)
    {r : ℝ} (hr : 0 < r) :
    Function.Injective (fun g : elBox L K => (elZ a b r g,g.2.2)) := by
  intro g h he
  obtain ⟨hz,hk⟩ := Prod.mk.inj he
  have ht := congrArg Real.log hz
  rw [elZ_log ha hb hr,elZ_log ha hb hr,hk] at ht
  have hi' := hi (g.1.val-h.1.val) (g.2.1.val-h.2.1.val) (by push_cast; linarith only [ht])
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) hk)

end
end

section

open Finset
section
variable {L K D R P n m a b : ℕ}

def elWidth (D R : ℕ) := 100*D^2*R^2

lemma elWidth_bound (hD : 0 < D) (hR : 0 < R) :
    2*D ≤ elWidth D R ∧ R ≤ elWidth D R ∧ 0 < elWidth D R := by
  unfold elWidth
  have hd : D ≤ D^2 := by cases D <;> nlinarith
  have hr : R ≤ R^2 := by cases R <;> nlinarith
  have h := Nat.mul_le_mul hd hr
  have hh : D ≤ D*R := by simpa using Nat.mul_le_mul_left D hR
  have hh' : R ≤ D*R := by simpa using Nat.mul_le_mul_right R hD
  constructor
  · linarith
  exact ⟨by linarith,by positivity⟩

lemma elBox_big (hR : 0 < R) (L D : ℕ) :
    2*((R+1)*(2*(D*L)))*((R+1)*(2*(D*L))) < Fintype.card (elBox L (elWidth D R)) := by
  have hh : (R+1)^2 ≤ 4*R^2 := by nlinarith
  rw [show 2*((R+1)*(2*(D*L)))*((R+1)*(2*(D*L))) =
    8*(R+1)^2*D^2*L^2 by ring]
  have hb : 8*(R+1)^2*D^2 ≤ elWidth D R := by
    unfold elWidth
    linarith only [Nat.mul_le_mul_right (D^2) hh,Nat.zero_le (D^2*R^2)]
  apply (Nat.mul_le_mul_right (L^2) hb).trans_lt
  simp only [elBox,Fintype.card_prod,Fintype.card_fin]
  nlinarith only [Nat.zero_le (elWidth D R),Nat.zero_le (elWidth D R*L),
    Nat.zero_le L,Nat.zero_le (L^2)]

lemma elBox_many (hD : 0 < D) (hK : 0 < K) (hL : K ≤ L)
    {z : elBox L K → ℝ} (hz : Function.Injective (fun i => (z i,i.2.2)))
    (S : Finset (elBox L K)) (h : (R+1)*(2*(D*L)) < S.card) : R < (S.image z).card := by
  have he : S.image (fun i => (z i,i.2.2)) ⊆ S.image z ×ˢ univ := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact mem_product.mpr ⟨Finset.mem_image_of_mem z hi,mem_univ _⟩
  have hc := Finset.card_le_card he
  rw [Finset.card_image_of_injective _ hz,Finset.card_product,card_univ,Fintype.card_fin] at hc
  by_contra! hle
  have hd : K+1 ≤ 2*(D*L) := by
    have hh : L ≤ D*L := by simpa using Nat.mul_le_mul_right L hD
    omega
  exact h.not_ge (hc.trans (Nat.mul_le_mul (hle.trans (Nat.le_succ R)) hd))

lemma elBox_good (ha : 1 < a) (hb : 1 < b) (hi : elIndependent a b)
    {r : ℝ} (hr : 0 < r) (hD : 0 < D) (hR : 0 < R)
    (hL : elWidth D R ≤ L) (hm : L < max n m) (hs : elNoShort D L n m) :
    elGood (elUI (L:=L) (K:=elWidth D R) n) (elVI m) (elZ a b r) R (2*(D*L)) := by
  obtain ⟨hd,hk,hk'⟩ := elWidth_bound hD hR
  refine ⟨elBox_inj hm,elBox_big hR L D,elBox_proj (hd.trans hL) hd hs,
    fun i => (elZ_pos ha hb hr i).ne',elBox_many hD hk' hL (elZ_inj ha hb hi hr),?_⟩
  let g (i : Fin (R+1)) : elBox L (elWidth D R) := (⟨i.val,by omega⟩,0,0)
  refine ⟨g,by simp [g,elVI,elV],?_⟩
  intro i j he
  have hh : g i = g j := elZ_inj ha hb hi hr (Prod.ext he rfl)
  exact Fin.ext (congrArg (fun x => x.1.val) hh)

end
end

section

open Finset
section
variable {L K D R P n m a b : ℕ}

open Filter

lemma elLogSlope (hi : elIndependent a b) (D : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ i j : ℤ, |i| ≤ 2*(D:ℤ) → |j| ≤ 2*(D:ℤ) → (i ≠ 0 ∨ j ≠ 0) →
      (|Real.log (a:ℝ)|+|Real.log (b:ℝ)|+1)*4*D ≤
      C*|i*Real.log (b:ℝ)-j*Real.log (a:ℝ)| := by
  let S := Finset.Icc (-(2*(D:ℤ))) (2*(D:ℤ))
  let M := (|Real.log (a:ℝ)|+|Real.log (b:ℝ)|+1)*4*D
  have hh (i j : S) : ∀ᶠ C : ℕ in atTop, (i.val ≠ 0 ∨ j.val ≠ 0) →
      M ≤ C*|i.val*Real.log (b:ℝ)-j.val*Real.log (a:ℝ)| := by
    by_cases h : i.val ≠ 0 ∨ j.val ≠ 0
    · have hp : 0 < |i.val*Real.log (b:ℝ)-j.val*Real.log (a:ℝ)| := by
        apply abs_pos.mpr
        intro he
        obtain ⟨h1,h2⟩ := hi j.val i.val (sub_eq_zero.mp he).symm
        exact h.elim (fun h => h h2) (fun h => h h1)
      have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hp
      filter_upwards [ht.eventually (eventually_ge_atTop M)] with _ he _
      exact he
    exact Eventually.of_forall fun _ h' => False.elim (h h')
  obtain ⟨C,hC,h0⟩ := ((eventually_all.mpr fun i => eventually_all.mpr (hh i)).and
    (eventually_ge_atTop 1)).exists
  exact ⟨C,h0,fun i j hi hj => hC ⟨i,mem_Icc.mpr (abs_le.mp hi)⟩ ⟨j,mem_Icc.mpr (abs_le.mp hj)⟩⟩

lemma elShort_real {α β i j n m D L : ℝ} (hd : 0 ≤ D) (hl : 0 ≤ L)
    (hi : |i| ≤ 2*D) (hj : |j| ≤ 2*D)
    (h1 : |n*α-m*β| ≤ 2*L) (h2 : |i*n-j*m| ≤ 4*D*L) :
    |n*(i*β-j*α)| ≤ (|α|+|β|+1)*4*D*L ∧
    |m*(i*β-j*α)| ≤ (|α|+|β|+1)*4*D*L := by
  have hα := mul_le_mul_of_nonneg_left h2 (abs_nonneg α)
  have hβ := mul_le_mul_of_nonneg_left h2 (abs_nonneg β)
  have h3 := mul_le_mul hi h1 (abs_nonneg _) (by positivity)
  have h4 := mul_le_mul hj h1 (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hα hβ h3 h4
  constructor
  · rw [show n*(i*β-j*α) = β*(i*n-j*m) - j*(n*α-m*β) by ring]
    apply (abs_sub _ _).trans
    linarith only [hβ,h4,show 0 ≤ |α| *D*L by positivity]
  rw [show m*(i*β-j*α) = α*(i*n-j*m) - i*(n*α-m*β) by ring]
  apply (abs_sub _ _).trans
  linarith only [hα,h3,show 0 ≤ |β| *D*L by positivity]

lemma elShort_exists (hi : elIndependent a b) (D : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n m L : ℕ, C*L < max n m →
      |n*Real.log (a:ℝ)-m*Real.log (b:ℝ)| ≤ 2*L → elNoShort D L n m := by
  obtain ⟨C,hC,hc⟩ := elLogSlope hi D
  refine ⟨C,hC,?_⟩
  intro n m L hn hl i j hi' hj' h0
  have hp : 0 < |i*Real.log (b:ℝ)-j*Real.log (a:ℝ)| := by
    apply abs_pos.mpr
    intro he
    obtain ⟨h1,h2⟩ := hi j i (sub_eq_zero.mp he).symm
    exact h0.elim (fun h => h h2) (fun h => h h1)
  by_contra! h1
  obtain ⟨h2,h3⟩ := elShort_real (D:=(D:ℝ)) (by positivity) (by positivity)
    (i:=(i:ℝ)) (j:=(j:ℝ)) (by exact_mod_cast hi') (by exact_mod_cast hj') hl
    (by exact_mod_cast h1)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h2 h3
  have hh := mul_le_mul_of_nonneg_right (hc i j hi' hj' h0) (Nat.cast_nonneg (α:=ℝ) L)
  rw [mul_right_comm (C:ℝ) _ (L:ℝ)] at hh
  have h4 := le_of_mul_le_mul_right (h2.trans hh) hp
  have h5 := le_of_mul_le_mul_right (h3.trans hh) hp
  exact hn.not_ge (max_le (by exact_mod_cast h4) (by exact_mod_cast h5))

end
end

section

open Finset Polynomial
section
variable {L K D R P n m a b : ℕ}

noncomputable def elBin (k : ℕ) := C ((k.factorial:ℝ)⁻¹) * descPochhammer ℝ k

lemma elBin_deg (k : ℕ) : (elBin k).natDegree ≤ k :=
  (Polynomial.natDegree_C_mul_le _ _).trans (descPochhammer_natDegree ℝ k).le

lemma elBin_nat (n k : ℕ) : (elBin k).eval (n:ℝ) = (n.choose k:ℝ) := by
  rw [elBin,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  exact inv_mul_cancel_left₀ (by positivity) _

lemma elBin_aff (x y : ℝ) (k : ℕ) :
    elLine (fun t => (elBin k).eval (x+y*t)) k := by
  let A := C x + C y * X
  have ha : A.natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X.le)
  refine ⟨(elBin k).comp A,?_,?_⟩
  · rw [natDegree_comp]
    exact (Nat.mul_le_mul (elBin_deg _) ha).trans_eq (mul_one k)
  intro t
  simp [eval_comp,A]

lemma elBin_free {c : Fin (P+1) → ℝ}
    (h : ∀ t : ℝ, ∑ j, (elBin j.val).eval t * c j = 0) : ∀ j, c j = 0 := by
  have hh (n : ℕ) : ∀ j : Fin (P+1), j.val = n → c j = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro j hj
      have he := h n
      simp only [elBin_nat] at he
      rw [Finset.sum_eq_single j] at he
      · simpa [hj] using he
      · intro k _ hne
        rcases lt_or_gt_of_ne (show k.val ≠ n from fun h' => hne (Fin.ext (h'.trans hj.symm)))
          with hk|hk
        · rw [ih _ hk k rfl,mul_zero]
        rw [Nat.choose_eq_zero_of_lt hk,Nat.cast_zero,zero_mul]
      simp
  exact fun j => hh j.val j rfl

noncomputable def elBasis (c : Fin (P+1) → Fin (P+1) → ℝ) (s t : ℝ) :=
  ∑ i, (elBin i.val).eval s * ∑ j, (elBin j.val).eval t * c i j

lemma elBasis_plane (c : Fin (P+1) → Fin (P+1) → ℝ) : elPlane (elBasis c) (2*P) := by
  intro x y z w
  choose A ha he using fun i : Fin (P+1) => elBin_aff x y i.val
  choose B hb hf using fun j : Fin (P+1) => elBin_aff z w j.val
  refine ⟨∑ i, A i * ∑ j, B j * C (c i j),?_,?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    apply natDegree_mul_le.trans
    rw [two_mul]
    refine Nat.add_le_add ((ha i).trans (Nat.lt_succ_iff.mp i.isLt)) ?_
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    apply natDegree_mul_le.trans
    rw [natDegree_C,add_zero]
    exact (hb j).trans (Nat.lt_succ_iff.mp j.isLt)
  intro t
  simp only [eval_finsetSum,eval_mul,he,hf,eval_C,elBasis]

lemma elBasis_free {c : Fin (P+1) → Fin (P+1) → ℝ}
    (h : ∀ s t, elBasis c s t = 0) : ∀ i j, c i j = 0 :=
  fun i => elBin_free fun t => elBin_free (fun s => h s t) i

end
end

section

open Finset Polynomial
section
variable {ι : Type} [Fintype ι] {L K D R P n m a b : ℕ}

abbrev elCol (P R : ℕ) := Fin (R+1) × Fin (P+1) × Fin (P+1)
abbrev elRows (ι : Type) := ι × ι × ι

def elAdd (u : ι → ℕ) (g : elRows ι) := u g.2.1 + u g.2.2 + u g.1
noncomputable def elMul (z : ι → ℝ) (g : elRows ι) := z g.1 * (z g.2.1*z g.2.2)

noncomputable def elMat (u v : ι → ℕ) (z : ι → ℝ) (P R : ℕ)
    (g : elRows ι) (j : elCol P R) :=
  ((elAdd u g).choose j.2.1.val:ℝ) * (elAdd v g).choose j.2.2.val * (elMul z g)^j.1.val

lemma elMat_full {u v : ι → ℕ} {z : ι → ℝ}
    (h : elGood (fun i => (u i:ℤ)) (fun i => (v i:ℤ)) z R (2*P)) (c : elCol P R → ℝ)
    (he : ∀ i, ∑ j, elMat u v z P R i j * c j = 0) : c = 0 := by
  let F (e : Fin (R+1)) := elBasis (fun i j => c (e,i,j))
  have ht : elTri (fun i => (u i:ℤ)) (fun i => (v i:ℤ)) z F := by
    intro i j k
    apply Eq.trans _ (he (i,j,k))
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro e _
    rw [Fintype.sum_prod_type]
    simp only [F,elBasis,elMat,elAdd,elMul,Int.cast_natCast,← Nat.cast_add,elBin_nat,
      Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hh : ∀ e s t, F e s t = 0 := elFull h (fun _ => elBasis_plane _) ht
  exact funext fun j => elBasis_free (hh j.1) j.2.1 j.2.2

noncomputable def elExact (a b n m L K P R : ℕ) (r : ℝ) :=
  elMat (elU (L:=L) (K:=K) n) (elV m) (elZ a b r) P R

lemma elExact_full (ha : 1 < a) (hb : 1 < b) (hi : elIndependent a b)
    {r : ℝ} (hr : 0 < r) (hD : 0 < D) (hR : 0 < R)
    (hL : elWidth D R ≤ L) (hm : L < max n m) (hs : elNoShort D L n m)
    (c : elCol (D*L) R → ℝ)
    (he : ∀ i, ∑ j, elExact a b n m L (elWidth D R) (D*L) R r i j * c j = 0) : c = 0 :=
  elMat_full (u:=elU n) (v:=elV m) (elBox_good ha hb hi hr hD hR hL hm hs) c he

end
end

section

open Finset Module
section
variable {ι σ : Type} [Fintype ι] [Fintype σ]
  {d t : ℝ} {M N : ι → σ → ℝ}

def elInteger (x : ℝ) : Prop := ∃ n : ℤ, (n:ℝ) = x

lemma elInteger_mul {x y : ℝ} (hx : elInteger x) (hy : elInteger y) :
    elInteger (x*y) := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  exact ⟨m*n,Int.cast_mul _ _⟩

lemma elInteger_sum {f : σ → ℝ} (h : ∀ i, elInteger (f i)) : elInteger (∑ i, f i) := by
  choose z hz using h
  exact ⟨∑ i,z i,by simp [hz]⟩

lemma elInteger_sub {x y : ℝ} (hx : elInteger x) (hy : elInteger y) :
    elInteger (x-y) := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  exact ⟨m-n,Int.cast_sub _ _⟩

lemma elInteger_gap {x : ℝ} (h : elInteger (d*x)) (hx : x ≠ 0) (hd : 0 < d)
    (ht : d ≤ Real.exp t) : Real.exp (-t) ≤ |x| := by
  obtain ⟨n,hn⟩ := h
  have hn' : n ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at hn
    exact mul_ne_zero hd.ne' hx hn.symm
  have he := esArch_pos hn'
  rw [esArch_val,hn,abs_mul,abs_of_pos hd] at he
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact he.trans (mul_le_mul_of_nonneg_right ht (abs_nonneg _))

noncomputable def elSum (M : ι → σ → ℝ) {B : ℕ} (x : σ → Fin B) (i : ι) :=
  ∑ j,M i j * (x j).val

omit [Fintype ι] in
lemma elSum_integer {B : ℕ} (h : ∀ i j, elInteger (d*M i j)) (x : σ → Fin B) (i : ι) :
    elInteger (d*elSum M x i) := by
  rw [elSum,Finset.mul_sum]
  exact elInteger_sum fun j => by
    rw [← mul_assoc]
    exact elInteger_mul (h i j) ⟨(x j).val,by simp⟩

omit [Fintype ι] in
lemma elSum_separate {B : ℕ} (h : ∀ i j, elInteger (d*M i j))
    (hf : ∀ c : σ → ℝ, (∀ i, ∑ j,M i j * c j = 0) → c = 0)
    (hd : 0 < d) (ht : d ≤ Real.exp t) {x y : σ → Fin B} (he : x ≠ y) :
    ∃ i, Real.exp (-t) ≤ |elSum M x i - elSum M y i| := by
  have hne : ∃ i, elSum M x i - elSum M y i ≠ 0 := by
    by_contra! h0
    have hc := hf (fun j => (x j).val - ((y j).val:ℝ)) (by
      intro i
      simpa only [elSum,mul_sub,Finset.sum_sub_distrib] using h0 i)
    exact he (funext fun j => Fin.ext (Nat.cast_injective
      (sub_eq_zero.mp (show ((x j).val:ℝ) - (y j).val = 0 from congrFun hc j))))
  obtain ⟨i,hi⟩ := hne
  refine ⟨i,elInteger_gap ?_ hi hd ht⟩
  rw [mul_sub]
  exact elInteger_sub (elSum_integer h x i) (elSum_integer h y i)

omit [Fintype ι] in
lemma elSum_bound {c : ℝ} (h : ∀ i j, |N i j| ≤ Real.exp c)
    (hs : Fintype.card σ ≤ Real.exp t) (x : σ → Fin ⌈Real.exp (8*t)⌉₊) (i : ι) :
    |elSum N x i| ≤ Real.exp (t+(c+8*t)) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _ : σ, Real.exp (c+8*t))
  · apply Finset.sum_le_sum
    intro j _
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (x j).val),Real.exp_add]
    exact mul_le_mul (h _ _) (Nat.lt_ceil.mp (x j).isLt).le (by positivity) (Real.exp_pos _).le
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Real.exp_add t]
  exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le

end
end

section

open Finset Module
section
variable {ι σ : Type} [Fintype ι] [Fintype σ]
  {d t : ℝ} {M N : ι → σ → ℝ}

lemma elExp_small (ht : 1 ≤ t) :
    4 * Real.exp (t+(-20*t+8*t)) ≤ Real.exp (-t) := by
  rw [← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
  linarith only [ht,Real.add_one_le_exp (-t-(t+(-20*t+8*t)))]

lemma elPack_bound (h : ∀ i j, |N i j| ≤ Real.exp t)
    (hs : Fintype.card σ ≤ Real.exp t) (x y : σ → Fin ⌈Real.exp (8*t)⌉₊) :
    dist (elSum N x) (elSum N y) ≤ 2*Real.exp (10*t) := by
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  apply (abs_sub _ _).trans
  have hh (z : σ → Fin ⌈Real.exp (8*t)⌉₊) : |elSum N z i| ≤ Real.exp (10*t) := by
    simpa only [show t+(t+8*t)=10*t by ring] using elSum_bound h hs z i
  linarith only [hh x,hh y]

lemma elPack_sep (h : ∀ i j, elInteger (d*M i j))
    (hf : ∀ c : σ → ℝ, (∀ i, ∑ j,M i j * c j = 0) → c = 0)
    (he : ∀ i j, |M i j-N i j| ≤ Real.exp (-20*t))
    (hs : Fintype.card σ ≤ Real.exp t) (hd : 0 < d) (hd' : d ≤ Real.exp t) (ht : 1 ≤ t)
    (x y : σ → Fin ⌈Real.exp (8*t)⌉₊) (hne : x ≠ y) :
    Real.exp (-t)/2 ≤ dist (elSum N x) (elSum N y) := by
  obtain ⟨i,hi⟩ := elSum_separate h hf hd hd' hne
  rw [dist_eq_norm]
  apply le_trans _ (norm_le_pi_norm _ i)
  rw [Pi.sub_apply,Real.norm_eq_abs]
  have hh (z : σ → Fin ⌈Real.exp (8*t)⌉₊) :
      4*|elSum M z i - elSum N z i| ≤ Real.exp (-t) := by
    have hu := elSum_bound (N:=fun i j => M i j-N i j) he hs z i
    simp only [elSum,sub_mul,Finset.sum_sub_distrib] at hu
    exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 4)).trans (elExp_small ht)
  have hc : |elSum M x i - elSum M y i| ≤ |elSum M x i - elSum N x i| +
      |elSum N x i - elSum N y i| + |elSum M y i - elSum N y i| := by
    conv_lhs => rw [show elSum M x i - elSum M y i =
      (elSum M x i - elSum N x i) + (elSum N x i - elSum N y i) -
      (elSum M y i - elSum N y i) by ring]
    exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  linarith only [hi,hc,hh x,hh y]

omit [Fintype ι] in
lemma elSum_mem {W : Submodule ℝ (ι → ℝ)} (h : ∀ j, (fun i => N i j) ∈ W)
    {B : ℕ} (x : σ → Fin B) : elSum N x ∈ W := by
  have he : elSum N x = ∑ j, ((x j).val:ℝ) • (fun i => N i j) := by
    ext i
    simp [elSum,Finset.sum_apply,mul_comm]
  rw [he]
  exact W.sum_mem fun j _ => W.smul_mem _ (h j)

lemma elPacking (h : ∀ i j, elInteger (d*M i j))
    (hf : ∀ c : σ → ℝ, (∀ i, ∑ j,M i j * c j = 0) → c = 0)
    (he : ∀ i j, |M i j-N i j| ≤ Real.exp (-20*t))
    (hb : ∀ i j, |N i j| ≤ Real.exp t)
    (hs : Fintype.card σ ≤ Real.exp t) (hd : 0 < d) (hd' : d ≤ Real.exp t) (ht : 1 ≤ t)
    {W : Submodule ℝ (ι → ℝ)} (hw : ∀ j, (fun i => N i j) ∈ W) :
    (⌈Real.exp (8*t)⌉₊:ℝ)^Fintype.card σ ≤
      (8*(2*Real.exp (10*t))/Real.exp (-t))^finrank ℝ W := by
  classical
  have hh : Real.exp (-t) ≤ 2*Real.exp (10*t) :=
    (Real.exp_le_exp.mpr (by linarith only [ht])).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))
  have hk := esPack_span (S:=univ) (elSum N) (Real.exp_pos _) hh (W:=W)
    (fun i _ j _ => W.sub_mem (elSum_mem hw i) (elSum_mem hw j))
    (fun i _ j _ => elPack_bound hb hs i j)
    (fun i _ j _ => elPack_sep h hf he hs hd hd' ht i j)
  simpa only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using hk

end
end
