import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.MellinCell
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.MellinEnergy
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.PrimeTransform

open Finset
open scoped Classical

namespace BilateralAnchor.Mellin

variable {K q : ℕ} [NeZero K] [NeZero q] {δ ω β l u R : ℝ}

omit [NeZero q] in
theorem mainGrid_bound (χ : DirichletCharacter ℂ q) (hl : 1 < l) (hg : 1 ≤ Real.log l)
    (hu : l ≤ u) (hδ : 0 < δ) (hb : 0 ≤ β) (t : ℝ) (k : ZMod K) :
    ‖coeff (damp (β * δ) (mainGrid χ K δ t l u)) k‖ ≤ u := by
  by_cases hχ : χ = 1
  · unfold mainGrid
    simp only [hχ, ite_true]
    exact modelGrid_bound hl hg hu hδ hb t k
  · simp only [mainGrid, hχ, ite_false, coeff, damp, mul_zero, zero_mul, sum_const_zero,
      norm_zero]
    linarith

omit [NeZero q] in
theorem coeff_errorGrid (χ : DirichletCharacter ℂ q) (K : ℕ) [NeZero K]
    (δ t l u β : ℝ) (k : ZMod K) :
    coeff (damp (β * δ) (errorGrid χ K δ t l u)) k =
      coeff (damp (β * δ) (primeGrid χ K δ t l u)) k -
      coeff (damp (β * δ) (mainGrid χ K δ t l u)) k := by
  simp only [coeff, damp, errorGrid, mul_sub, sub_mul, sum_sub_distrib]

omit [NeZero q] in
theorem errorGrid_bound (χ : DirichletCharacter ℂ q) (hl : 1 < l) (hg : 1 ≤ Real.log l)
    (hu : l ≤ u) (hδ : 0 < δ) (hb : 0 ≤ β) (t : ℝ) (k : ZMod K) :
    ‖coeff (damp (β * δ) (errorGrid χ K δ t l u)) k‖ ≤ 2 * u := by
  rw [coeff_errorGrid, two_mul]
  exact norm_sub_le_of_le (primeGrid_bound χ hδ hb (by linarith) t l k)
    (mainGrid_bound χ hl hg hu hδ hb t k)

omit [NeZero q] in
theorem mainGrid_approx (χ : DirichletCharacter ℂ q)
    (hl : 1 < l) (hg : 1 ≤ Real.log l) (hu : l ≤ u)
    (hδ : 0 < δ) (ho : 0 ≤ ω) (hw : ω * δ = 2 * Real.pi / K)
    (hb : 0 ≤ β) (hK : bucket δ u < K) (t : ℝ) (k : ZMod K) :
    ‖coeff (damp (β * δ) (mainGrid χ K δ t l u)) k -
        (if χ = 1 then integralModel β (t + ω * (k.valMinAbs : ℝ)) l u else 0)‖ ≤
      u * ((β + ω * |(k.valMinAbs : ℝ)|) * δ) := by
  by_cases hχ : χ = 1
  · unfold mainGrid
    simp only [hχ, ite_true]
    exact modelGrid_approx hl hg hu hδ ho hw hb hK t k
  · simp only [mainGrid, hχ, ite_false, coeff, damp, mul_zero, zero_mul, sum_const_zero,
      sub_zero, norm_zero]
    have : 0 < u := by linarith
    positivity

theorem errorGrid_approx (χ : DirichletCharacter ℂ q)
    (hl : 1 < l) (hg : 1 ≤ Real.log l) (hu : l ≤ u)
    (hδ : 0 < δ) (ho : 0 ≤ ω) (hw : ω * δ = 2 * Real.pi / K)
    (hb : 0 ≤ β) (hK : bucket δ u < K) (t : ℝ) (k : ZMod K) :
    ‖coeff (damp (β * δ) (errorGrid χ K δ t l u)) k -
        primeError χ β (t + ω * (k.valMinAbs : ℝ)) l u‖ ≤
      2 * u * ((β + ω * |(k.valMinAbs : ℝ)|) * δ) := by
  rw [coeff_errorGrid, primeError, sub_sub_sub_comm, mul_assoc, two_mul]
  refine norm_sub_le_of_le (primeGrid_approx χ hδ ho hw hb hK (by linarith) t l k) ?_
  have h := mainGrid_approx χ hl hg hu hδ ho hw hb hK t k
  by_cases hχ : χ = 1 <;> simp only [hχ, ite_true, ite_false] at h ⊢ <;> exact h

theorem mainGrid_decay (χ : DirichletCharacter ℂ q)
    (hl : 1 < l) (hg : 1 ≤ Real.log l) (hu : l ≤ u)
    (hδ : 0 < δ) (ho : 0 ≤ ω) (hw : ω * δ = 2 * Real.pi / K)
    (hK : bucket δ u < K) (t : ℝ) (k : ZMod K) (hk : |(k.valMinAbs : ℝ)| ≤ R) :
    ‖coeff (damp (1 * δ) (mainGrid χ K δ t l u)) k‖ ≤
      u * ((1 + ω * R) * δ) + (2 + 2 * Real.log u) * envelope t ω k := by
  have he := mainGrid_approx χ hl hg hu hδ ho hw zero_le_one hK t k
  refine (le_trans (norm_le_norm_sub_add _ _) (add_le_add he le_rfl)).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hk ho)) hδ.le) (by linarith)
  · unfold envelope
    rw [← mul_div_assoc, mul_one]
    split_ifs
    · exact integralModel_decay _ (by linarith) hg hu
    · rw [norm_zero]
      have h : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
      positivity

end BilateralAnchor.Mellin

open Finset

namespace BilateralAnchor.Mellin

variable {K : ℕ} [NeZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bundle_bound {A : ℝ} (f : ι → ZMod K → ℂ) (k : ZMod K)
    (ha : ∀ i, ‖coeff (f i) k‖ ≤ A) :
    ‖coeff (bundle f) k‖ ≤ A ^ Fintype.card ι := by
  rw [coeff_bundle, norm_prod]
  exact (prod_le_prod₀ (g := fun _ => A) (fun _ _ => norm_nonneg _) (fun i _ => ha i)).trans_eq
    (by rw [prod_const, card_univ])

theorem bundle_pair_bound {A E D : ℝ} (f : ι → ZMod K → ℂ) (k : ZMod K)
    (hA : 1 ≤ A) (ha : ∀ i, ‖coeff (f i) k‖ ≤ A)
    (i j : ι) (hne : i ≠ j)
    (hi : ‖coeff (f i) k‖ ≤ E) (hj : ‖coeff (f j) k‖ ≤ D) :
    ‖coeff (bundle f) k‖ ≤ E * D * A ^ Fintype.card ι := by
  let s := (univ.erase i).erase j
  have h : ∏ x ∈ s, ‖coeff (f x) k‖ ≤ A ^ Fintype.card ι := by
    refine (prod_le_prod₀ (g := fun _ => A) (fun _ _ => norm_nonneg _) (fun x _ => ha x)).trans ?_
    rw [prod_const]
    exact pow_le_pow_right₀ hA (card_le_univ _)
  rw [coeff_bundle, norm_prod, ← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm hne, mem_univ j⟩), ← mul_assoc]
  exact mul_le_mul (mul_le_mul hi hj (norm_nonneg _) ((norm_nonneg _).trans hi))
    h (prod_nonneg (fun _ _ => norm_nonneg _))
      (mul_nonneg ((norm_nonneg _).trans hi) ((norm_nonneg _).trans hj))

variable {w : ℕ} {γ R B C T A E : ℝ}

/-- All factors are error terms. -/
theorem bundle_uniform (f : ι → ZMod K → ℂ)
    (hw : w ≤ K) (hg : 0 ≤ γ) (hu : Real.exp (γ * w) ≤ 2) (hr : 0 < R)
    (hlo : ∀ k : ZMod K, |(k.valMinAbs : ℝ)| ≤ R → ∀ i, ‖coeff (f i) k‖ ≤ E)
    (hhi : ∀ k i, ‖coeff (f i) k‖ ≤ T) :
    meanPower (slide (bundle f) (segment K w γ)) ≤
    8 * (E ^ Fintype.card ι)^2 * (w / (K : ℝ)) +
      36 * K * (T ^ Fintype.card ι)^2 / R^2 :=
  variance_uniform _ hw hg hu hr (fun k hk => bundle_bound f k (hlo k hk))
    (fun k => bundle_bound f k (hhi k))

/-- Factor i is an error, and factor j is a continuous main term.
The small uniform part B in the main term accommodates grid rounding. -/
theorem bundle_mixed (f : ι → ZMod K → ℂ) (t ω : ℝ) (ho : 0 < ω)
    (hw : w ≤ K) (hg : 0 ≤ γ) (hu : Real.exp (γ * w) ≤ 2) (hr : 0 < R)
    (hA : 1 ≤ A) (ha : ∀ k : ZMod K, |(k.valMinAbs : ℝ)| ≤ R →
      ∀ i, ‖coeff (f i) k‖ ≤ A)
    (i j : ι) (hne : i ≠ j)
    (hi : ∀ k : ZMod K, |(k.valMinAbs : ℝ)| ≤ R → ‖coeff (f i) k‖ ≤ E)
    (hj : ∀ k : ZMod K, |(k.valMinAbs : ℝ)| ≤ R →
      ‖coeff (f j) k‖ ≤ B + C * envelope t ω k)
    (hhi : ∀ k i, ‖coeff (f i) k‖ ≤ T) :
    meanPower (slide (bundle f) (segment K w γ)) ≤
      8 * (E * B * A ^ Fintype.card ι)^2 * (w / (K : ℝ)) +
      32 * (E * C * A ^ Fintype.card ι)^2 * (w / (K : ℝ))^2 * (2 + ω⁻¹)^2 +
      36 * K * (T ^ Fintype.card ι)^2 / R^2 := by
  refine variance_mixed _ t ω ho hw hg hu hr ?_ (fun k => bundle_bound f k (hhi k))
  intro k hk
  exact (bundle_pair_bound f k hA (ha k hk) i j hne (hi k hk) (hj k hk)).trans_eq (by ring)

end BilateralAnchor.Mellin

open Finset

namespace BilateralAnchor.Mellin

variable {K : ℕ} [NeZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def piece (P M : ι → ZMod K → ℂ) (s : Finset ι) (i : ι) : ZMod K → ℂ :=
  if i ∈ s then (fun x => P i x - M i x) else M i

theorem slide_sub (P M : ι → ZMod K → ℂ) (W : ZMod K → ℂ) (z : ZMod K) :
    slide (bundle P) W z - slide (bundle M) W z =
      ∑ s : Finset ι with s ≠ ∅, slide (bundle (piece P M s)) W z := by
  unfold slide
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub, bundle_sub, mul_sum]
  rw [sum_comm]
  rfl

theorem slide_recover (f : ι → ZMod K → ℂ)
    (h : ∀ x : ι → ZMod K, (∏ i, f i (x i)) ≠ 0 → (∑ i, (x i).val) < K)
    (γ : ℝ) (w : ℕ) (z : ZMod K) (hz : z.val + w ≤ K) :
    slide (bundle f) (segment K w 0) z =
      (Real.exp (γ * z.val) : ℂ) *
        slide (bundle (fun i => damp γ (f i))) (segment K w γ) z := by
  rw [slide_segment (show w ≤ K by omega)]
  simp only [zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul]
  rw [recover γ (bundle f) z hz]
  have he : bundle (fun i => damp γ (f i)) = damp γ (bundle f) :=
    funext (damp_bundle γ f h)
  rw [he]

theorem slide_piece_bound (f : ι → ZMod K → ℂ)
    (h : ∀ x : ι → ZMod K, (∏ i, f i (x i)) ≠ 0 → (∑ i, (x i).val) < K)
    (γ : ℝ) (w : ℕ) (Z : Finset (ZMod K)) (hz : ∀ z ∈ Z, z.val + w ≤ K)
    (U D : ℝ) (hu : ∀ z ∈ Z, (Real.exp (γ * z.val)) ^ 2 ≤ U)
    (hu' : 0 ≤ U)
    (hmean : meanPower (slide (bundle (fun i => damp γ (f i))) (segment K w γ)) ≤ D) :
    (∑ z ∈ Z, ‖slide (bundle f) (segment K w 0) z‖ ^ 2) ≤ U * (D * K) := by
  let g := slide (bundle (fun i => damp γ (f i))) (segment K w γ)
  have hK : 0 < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hD : (∑ z, ‖g z‖ ^ 2) ≤ D * K := (div_le_iff₀ hK).mp hmean
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (subset_univ Z)
      (f := fun z => ‖g z‖ ^ 2) (fun _ _ _ => sq_nonneg _)).trans hD) hu')
  rw [mul_sum]
  refine sum_le_sum fun z hz' => ?_
  rw [slide_recover f h γ w z (hz z hz'), norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hu z hz') (sq_nonneg _)

theorem slide_total_bound (P M : ι → ZMod K → ℂ) (W : ZMod K → ℂ)
    (Z : Finset (ZMod K)) (A : ℝ) (ha : 0 ≤ A)
    (h : ∀ s : Finset ι, s ≠ ∅ →
      (∑ z ∈ Z, ‖slide (bundle (piece P M s)) W z‖ ^ 2) ≤ A) :
    (∑ z ∈ Z, ‖slide (bundle P) W z - slide (bundle M) W z‖ ^ 2) ≤
       (2 ^ Fintype.card ι : ℝ)^2 * A := by
  let S := (univ : Finset (Finset ι)).filter fun s => s ≠ ∅
  have hc : (S.card : ℝ) ≤ (2 : ℝ) ^ Fintype.card ι := by
    exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_finset (α := ι))
  let T (s : Finset ι) (z : ZMod K) := slide (bundle (piece P M s)) W z
  have hh (z : ZMod K) :
      ‖slide (bundle P) W z - slide (bundle M) W z‖^2 ≤
        (S.card : ℝ) * ∑ s ∈ S, ‖T s z‖^2 := by
    rw [slide_sub]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (sq_sum_le_card_mul_sum_sq (s := S) (f := fun s => ‖T s z‖))
  refine (sum_le_sum fun z _ => hh z).trans ?_
  rw [← mul_sum, sum_comm]
  refine (mul_le_mul_of_nonneg_left
    (sum_le_card_nsmul S (fun s => ∑ z ∈ Z, ‖T s z‖ ^ 2) A
      (fun s hs => h s (mem_filter.mp hs).2)) (Nat.cast_nonneg _)).trans ?_
  rw [nsmul_eq_mul, ← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2) ha

end BilateralAnchor.Mellin

open Finset

namespace BilateralAnchor.Mellin

noncomputable def fullCost (m w K : ℕ) (A T R : ℝ) : ℝ :=
    8 * (A ^ m)^2 * (w / (K : ℝ)) + 36 * K * (T ^ m)^2 / R^2

noncomputable def mixedCost (m w K : ℕ) (A T R E G ω : ℝ) : ℝ :=
    8 * (E * G * A ^ m)^2 * (w / (K : ℝ)) +
    32 * (E * A * A ^ m)^2 * (w / (K : ℝ))^2 * (2 + ω⁻¹)^2 +
    36 * K * (T ^ m)^2 / R^2

variable {K w : ℕ} [NeZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {δ ω R U A T E G : ℝ}

theorem cases_bound (P M : ι → ZMod K → ℂ) (b : ι → ℕ)
    (hb : ∑ i, b i < K)
    (hpm : ∀ i (r : ZMod K), b i < r.val → P i r = 0 ∧ M i r = 0)
    (t : ℝ) (hδ : 0 < δ) (ho : 0 < ω) (hr : 0 < R) (ha : 1 ≤ A)
    (hw : w ≤ K) (hs : Real.exp (δ * w) ≤ 2)
    (Z : Finset (ZMod K)) (hz : ∀ z ∈ Z, z.val + w ≤ K)
    (hU : 0 ≤ U) (hu : ∀ z ∈ Z, Real.exp (δ * z.val) ≤ U)
    (hhigh : ∀ i k, ‖coeff (damp (1/2 * δ) (fun x => P i x - M i x)) k‖ ≤ T ∧
      ‖coeff (damp δ (fun x => P i x - M i x)) k‖ ≤ T ∧ ‖coeff (damp δ (M i)) k‖ ≤ T)
    (hlow : ∀ i (k : ZMod K), |(k.valMinAbs : ℝ)| ≤ R →
      ‖coeff (damp (1/2 * δ) (fun x => P i x - M i x)) k‖ ≤ A ∧
      ‖coeff (damp δ (fun x => P i x - M i x)) k‖ ≤ E ∧
      ‖coeff (damp δ (M i)) k‖ ≤ G + A * envelope t ω k ∧
      ‖coeff (damp δ (M i)) k‖ ≤ A)
    (he : E ≤ A) :
    (∑ z ∈ Z, ‖slide (bundle P) (segment K w 0) z -
      slide (bundle M) (segment K w 0) z‖ ^ 2) ≤
        (2 ^ Fintype.card ι : ℝ)^2 *
        (U * (fullCost (Fintype.card ι) w K A T R * K) +
        U^2 * (mixedCost (Fintype.card ι) w K A T R E G ω * K)) := by
  have hf : 0 ≤ fullCost (Fintype.card ι) w K A T R := by
    unfold fullCost
    positivity
  have hm : 0 ≤ mixedCost (Fintype.card ι) w K A T R E G ω := by
    unfold mixedCost
    positivity
  refine slide_total_bound _ _ _ _ _ (by positivity) ?_
  intro s hne
  have hn : ∀ x : ι → ZMod K, (∏ i, piece P M s i (x i)) ≠ 0 →
      (∑ i, (x i).val) < K := by
    refine bundle_nowrap _ b hb ?_
    intro i r hr'
    obtain ⟨hp,hm'⟩ := hpm i r hr'
    unfold piece
    split <;> simp [hp, hm']
  by_cases h : s = univ
  · subst s
    refine le_add_of_le_of_nonneg
      (slide_piece_bound _ hn (1/2 * δ) w Z hz U _ ?_ hU ?_) (by positivity)
    · intro z hz'
      rw [← Real.exp_nat_mul]
      rw [show ((2 : ℕ) : ℝ) * ((1/2 : ℝ) * δ * z.val) = δ * z.val by push_cast; ring]
      exact hu z hz'
    · have hs' : Real.exp (1 / 2 * δ * w) ≤ 2 :=
        le_trans (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) w])) hs
      unfold fullCost
      refine bundle_uniform _ hw (by positivity) hs' hr ?_ ?_
      · intro k hk i
        simpa only [piece, mem_univ, ite_true] using (hlow i k hk).1
      · intro k i
        simpa only [piece, mem_univ, ite_true] using (hhigh i k).1
  · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
    obtain ⟨j,hj⟩ : ∃ j, j ∉ s := by
      by_contra! h'
      exact h (eq_univ_of_forall h')
    have hij : i ≠ j := fun hij => hj (hij ▸ hi)
    refine le_add_of_nonneg_of_le (by positivity)
      (slide_piece_bound _ hn δ w Z hz (U^2) _ ?_ (sq_nonneg _) ?_)
    · intro z hz'
      exact pow_le_pow_left₀ (Real.exp_pos _).le (hu z hz') 2
    · unfold mixedCost
      refine bundle_mixed _ t ω ho hw hδ.le hs hr ha ?_ i j hij ?_ ?_ ?_
      · intro k hk x
        by_cases hx : x ∈ s
        · simpa only [piece, hx, ite_true] using ((hlow x k hk).2.1.trans he)
        · simpa only [piece, hx, ite_false] using (hlow x k hk).2.2.2
      · intro k hk
        simpa only [piece, hi, ite_true] using (hlow i k hk).2.1
      · intro k hk
        simpa only [piece, hj, ite_false] using (hlow j k hk).2.2.1
      · intro k x
        by_cases hx : x ∈ s
        · simpa only [piece, hx, ite_true] using (hhigh x k).2.1
        · simpa only [piece, hx, ite_false] using (hhigh x k).2.2

end BilateralAnchor.Mellin

open Finset

namespace BilateralAnchor.Mellin

variable {K q w : ℕ} [NeZero K] [NeZero q] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {δ ω R U A E G : ℝ}

/-- The joint mean-square estimate. U bounds the original scale of the window
starts, Y bounds each prime variable, A and E are the two prime-error bounds
after adding the rounding error, and G is the one-factor rounding allowance. -/
theorem grid_bound (χ : DirichletCharacter ℂ q) (l u : ι → ℝ)
    (hl : ∀ i, 1 < l i) (hg : ∀ i, 1 ≤ Real.log (l i)) (hlu : ∀ i, l i ≤ u i)
    (Y : ℝ) (hy : ∀ i, u i ≤ Y)
    (hK : ∑ i, bucket δ (u i) < K)
    (t : ℝ) (hd : 0 < δ) (ho : 0 < ω) (hω : ω * δ = 2 * Real.pi / K)
    (hr : 0 < R) (ha : 1 ≤ A)
    (hw : w ≤ K) (hs : Real.exp (δ * w) ≤ 2)
    (Z : Finset (ZMod K)) (hz : ∀ z ∈ Z, z.val + w ≤ K)
    (hU : 0 ≤ U) (hu : ∀ z ∈ Z, Real.exp (δ * z.val) ≤ U)
    (hG : Y * ((1 + ω * R) * δ) ≤ G) (hA : G + (2 + 2 * Real.log Y) ≤ A)
    (he : E ≤ A)
    (hp : ∀ i (k : ZMod K), |(k.valMinAbs : ℝ)| ≤ R →
      ‖primeError χ (1/2) (t + ω * (k.valMinAbs : ℝ)) (l i) (u i)‖ + 2 * G ≤ A ∧
      ‖primeError χ 1 (t + ω * (k.valMinAbs : ℝ)) (l i) (u i)‖ + 2 * G ≤ E) :
    (∑ z ∈ Z, ‖slide (bundle (fun i => primeGrid χ K δ t (l i) (u i))) (segment K w 0) z -
      slide (bundle (fun i => mainGrid χ K δ t (l i) (u i))) (segment K w 0) z‖ ^ 2) ≤
        (2 ^ Fintype.card ι : ℝ)^2 *
        (U * (fullCost (Fintype.card ι) w K A (2*Y) R * K) +
        U^2 * (mixedCost (Fintype.card ι) w K A (2*Y) R E G ω * K)) := by
  refine cases_bound _ _ _ hK ?_ t hd ho hr ha hw hs Z hz hU hu ?_ ?_ he
  · intro i r h
    exact ⟨primeGrid_vanish χ hd t (l i) h, mainGrid_vanish χ hd (by linarith [hl i]) t h⟩
  · intro i k
    have hi : 1 < u i := (hl i).trans_le (hlu i)
    have hY := hy i
    have h₂ := errorGrid_bound χ (hl i) (hg i) (hlu i) hd (β := 1) zero_le_one t k
    have h₃ := mainGrid_bound χ (hl i) (hg i) (hlu i) hd (β := 1) zero_le_one t k
    rw [one_mul] at h₂ h₃
    exact ⟨(errorGrid_bound χ (hl i) (hg i) (hlu i) hd
        (show (0 : ℝ) ≤ 1/2 by norm_num) t k).trans (by linarith),
      h₂.trans (by linarith), h₃.trans (by linarith)⟩
  · intro i k hk
    have hki : bucket δ (u i) < K :=
      (single_le_sum (f := fun j => bucket δ (u j))
        (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_lt hK
    have hi : 1 < u i := (hl i).trans_le (hlu i)
    have hi' : 0 < u i := by linarith
    have hY := hy i
    have hG' : u i * ((1 + ω * R) * δ) ≤ G :=
      (mul_le_mul_of_nonneg_right hY (by positivity)).trans hG
    have hG₀ : 0 ≤ G := le_trans (by positivity) hG'
    have htest (β : ℝ) (hb : 0 ≤ β) (hb' : β ≤ 1) :
        ‖coeff (damp (β * δ) (errorGrid χ K δ t (l i) (u i))) k‖ ≤
        ‖primeError χ β (t + ω * (k.valMinAbs : ℝ)) (l i) (u i)‖ + 2 * G := by
      have h := errorGrid_approx χ (hl i) (hg i) (hlu i) hd ho.le hω hb hki t k
      have h₁ : (β + ω * |(k.valMinAbs : ℝ)|) * δ ≤ (1 + ω * R) * δ :=
        mul_le_mul_of_nonneg_right (add_le_add hb' (mul_le_mul_of_nonneg_left hk ho.le)) hd.le
      rw [add_comm]
      refine (norm_le_norm_sub_add _ _).trans (add_le_add (h.trans ?_) le_rfl)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left h₁ hi'.le).trans hG') zero_le_two
    have h₂ := htest 1 zero_le_one le_rfl
    have h₃ := mainGrid_decay χ (hl i) (hg i) (hlu i) hd ho.le hω hki t k hk
    rw [one_mul] at h₂ h₃
    have henv : 0 ≤ envelope t ω k ∧ envelope t ω k ≤ 1 := by
      unfold envelope
      exact ⟨by positivity, div_le_self zero_le_one (le_add_of_nonneg_right (abs_nonneg _))⟩
    have hc : 2 + 2 * Real.log (u i) ≤ 2 + 2 * Real.log Y := by
      linarith [Real.log_le_log hi' hY]
    have hc₀ : 0 ≤ 2 + 2 * Real.log (u i) := by
      linarith [Real.log_nonneg hi.le]
    exact ⟨(htest (1/2) (by norm_num) (by norm_num)).trans (hp i k hk).1,
      h₂.trans (hp i k hk).2, h₃.trans (add_le_add hG'
        (mul_le_mul_of_nonneg_right (by linarith) henv.1)),
      h₃.trans ((add_le_add hG' (mul_le_of_le_one_right hc₀ henv.2)).trans
        (by linarith))⟩

end BilateralAnchor.Mellin

open Finset

namespace BilateralAnchor.Mellin

theorem grid_bound_grh :
    ∃ C : ℝ, 0 < C ∧
      ∀ {K q w : ℕ} [NeZero K] [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
        {δ ω R U A E G : ℝ} (χ : DirichletCharacter ℂ q) (l u : ι → ℝ)
        (X L Y t : ℝ),
        2 ≤ X → 2 ≤ L → 1 ≤ Real.log L → Y ≤ 2 * X → (q : ℝ) ≤ X →
        |t| + ω * R ≤ 8 * X^3 →
        (∀ i, L ≤ l i) → (∀ i, l i ≤ u i) → (∀ i, u i ≤ Y) →
        ∑ i, bucket δ (u i) < K →
        0 < δ → 0 < ω → ω * δ = 2 * Real.pi / K → 0 < R → 1 ≤ A →
        w ≤ K → Real.exp (δ * w) ≤ 2 →
        ∀ Z : Finset (ZMod K), (∀ z ∈ Z, z.val + w ≤ K) →
        0 ≤ U → (∀ z ∈ Z, Real.exp (δ * z.val) ≤ U) →
        Y * ((1 + ω * R) * δ) ≤ G → G + (2 + 2 * Real.log Y) ≤ A → E ≤ A →
        C * (1 + Real.log (2 * X))^4 + 2 * G ≤ A →
        C * L ^ (-(1/2) : ℝ) * (1 + Real.log (2 * X))^4 + 2 * G ≤ E →
        (∑ z ∈ Z, ‖slide (bundle (fun i => primeGrid χ K δ t (l i) (u i))) (segment K w 0) z -
        slide (bundle (fun i => mainGrid χ K δ t (l i) (u i))) (segment K w 0) z‖ ^ 2) ≤
          (2 ^ Fintype.card ι : ℝ)^2 *
            (U * (fullCost (Fintype.card ι) w K A (2*Y) R * K) +
            U^2 * (mixedCost (Fintype.card ι) w K A (2*Y) R E G ω * K)) := by
  obtain ⟨C,hC,h⟩ := prime_wide
  refine ⟨C,hC,?_⟩
  intro K q w _ _ ι _ _ δ ω R U A E G χ l u X L Y t hX hL hL' hY hq ht
      hl hlu hy hK hd ho hω hr ha hw hs Z hz hU hu hG hA he hA' he'
  have hL₀ : 0 < L := by linarith
  refine grid_bound χ l u (fun i => by linarith [hl i])
    (fun i => hL'.trans (Real.log_le_log hL₀ (hl i))) hlu Y hy hK t hd ho hω hr ha hw hs
    Z hz hU hu hG hA he ?_
  intro i k hk
  have hξ : |t + ω * (k.valMinAbs : ℝ)| ≤ 8 * X^3 := by
    refine (abs_add_le _ _).trans (le_trans ?_ ht)
    rw [abs_mul, abs_of_pos ho]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hk ho.le)
  have h' (β : ℝ) (hb : 1/2 ≤ β) :=
    h X (l i) (u i) (t + ω * (k.valMinAbs : ℝ)) β q χ hX (hL.trans (hl i))
      (hlu i) ((hy i).trans hY) hq hξ hb
  constructor
  · have ha₁ := h' _ le_rfl
    rw [sub_self, Real.rpow_zero, mul_one] at ha₁
    exact (add_le_add ha₁ le_rfl).trans hA'
  · have he₁ := h' 1 (by norm_num)
    rw [show (1/2 : ℝ) - 1 = -(1/2) by norm_num] at he₁
    exact (add_le_add (he₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hL₀ (hl i) (by norm_num)) hC.le)
      (by positivity))) le_rfl).trans he'

end BilateralAnchor.Mellin
