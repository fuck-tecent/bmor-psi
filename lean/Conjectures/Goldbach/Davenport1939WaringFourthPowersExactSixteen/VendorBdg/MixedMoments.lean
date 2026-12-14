import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.VendorBdg.MomentReduction


/- SPDX-License-Identifier: Apache-2.0
Original source: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8639aa2a71f44296f6514b2fbaf3464ba565a987/lean/Conjectures/Goldbach/BdgWooley2016VinogradovMeanValueMainConjecture/MixedMoments.lean
Relocated as a private standalone proof dependency; original source credit retained.
License terms: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8639aa2a71f44296f6514b2fbaf3464ba565a987/LICENSE
-/
open scoped BigOperators ComplexConjugate

namespace GoldbachVMVT

/-- Uniform average of a function on a finite group of frequencies. -/
noncomputable def frequencyMean {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card A : ℝ)

private theorem character_integral {k Q : ℕ} [NeZero Q] (v : Fin k → ZMod Q) :
    (∑ a, character a v) = if v = 0 then (Q : ℂ) ^ k else 0 := by
  classical
  have hswap (a : Fin k → ZMod Q) : character a v = character v a := by
    change ZMod.stdAddChar (∑ j, a j * v j) = ZMod.stdAddChar (∑ j, v j * a j)
    simp only [mul_comm]
  by_cases hv : v = 0
  · simp [hv, AddChar.map_zero_eq_one, ZMod.card]
  · simp_rw [hswap]
    simp only [hv, ite_false, AddChar.sum_eq_zero_iff_ne_zero]
    intro h
    apply hv
    ext j
    have hj := congrArg (fun χ : AddChar (Fin k → ZMod Q) ℂ => χ (Pi.single j 1)) h
    rw [character, AddChar.compAddMonoidHom_apply, AddChar.zero_apply] at hj
    change ZMod.stdAddChar (∑ i, v i * (Pi.single j 1 : Fin k → ZMod Q) i) = 1 at hj
    have hs : (∑ i, v i * (Pi.single j 1 : Fin k → ZMod Q) i) = v j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · simp
    rw [hs] at hj
    exact ZMod.injective_stdAddChar (hj.trans (ZMod.stdAddChar.map_zero_eq_one).symm)

/-- The ordered pairs of tuples that occur in the expansion of an even moment. -/
abbrev MomentPairs (s : ℕ) (A : Type*) := (Fin s → A) × (Fin s → A)

def tupleDifference {s A V : Type*} [Fintype s] [AddCommGroup V]
    (v : A → V) (xy : (s → A) × (s → A)) : V :=
  (∑ i, v (xy.1 i)) - ∑ i, v (xy.2 i)

noncomputable def tupleWeight {s : ℕ} {A : Type*} (w : A → ℂ)
    (xy : MomentPairs s A) : ℂ :=
  (∏ i, w (xy.1 i)) * conj (∏ i, w (xy.2 i))

private theorem char_sum_apply {k Q : ℕ} [NeZero Q] {A : Type*} [Fintype A]
    (a : Fin k → ZMod Q) (v : A → Fin k → ZMod Q) :
    character a (∑ i, v i) = ∏ i, character a (v i) := by
  classical
  change (character a).toMonoidHom (Multiplicative.ofAdd (∑ i, v i)) = _
  rw [ofAdd_sum, map_prod]
  rfl

private theorem character_conj {k Q : ℕ} [NeZero Q] (a v : Fin k → ZMod Q) :
    conj (character a v) = character a (-v) := by
  rw [AddChar.map_neg_eq_inv]
  exact (Complex.inv_eq_conj (norm_character a v)).symm

private theorem spectrum_even_power {k Q : ℕ} [NeZero Q] {A : Type*} [Fintype A]
    (v : A → Fin k → ZMod Q) (w : A → ℂ) (s : ℕ) (a : Fin k → ZMod Q) :
    ((‖weightedSpectrum v w a‖ ^ (2 * s) : ℝ) : ℂ) =
      ∑ xy : MomentPairs s A, tupleWeight w xy * character a (tupleDifference v xy) := by
  classical
  rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj',
    mul_pow, ← map_pow]
  simp only [weightedSpectrum, Fintype.sum_pow, Finset.prod_mul_distrib, ← char_sum_apply,
    map_sum, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [tupleWeight, tupleDifference, map_mul, character_conj, sub_eq_add_neg,
    AddChar.map_add_eq_mul]
  ring

/-- The fixed-class mixed moment, allowing different weights in the two blocks. -/
noncomputable def mixedMoment {k Q : ℕ} [NeZero Q] {A D : Type*} [Fintype A] [Fintype D]
    (v : A → Fin k → ZMod Q) (t : D → Fin k → ZMod Q)
    (w : A → ℂ) (z : D → ℂ) (r s : ℕ) : ℝ :=
  frequencyMean fun a => ‖weightedSpectrum v w a‖ ^ (2 * r) *
    ‖weightedSpectrum t z a‖ ^ (2 * s)

/-- The mixed moment counts matching pairs of tuples with the product of their weights. -/
theorem mixedMoment_eq {k Q : ℕ} [NeZero Q] {A D : Type*} [Fintype A] [Fintype D]
    (v : A → Fin k → ZMod Q) (t : D → Fin k → ZMod Q)
    (w : A → ℂ) (z : D → ℂ) (r s : ℕ) :
    (mixedMoment v t w z r s : ℂ) =
      ∑ xy : MomentPairs r A, ∑ uv : MomentPairs s D,
        if tupleDifference v xy + tupleDifference t uv = 0 then
          tupleWeight w xy * tupleWeight z uv
        else 0 := by
  classical
  unfold mixedMoment frequencyMean
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp_rw [spectrum_even_power]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
  apply (div_eq_iff (pow_ne_zero k (Nat.cast_ne_zero.mpr (NeZero.ne Q)))).mpr
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_mul_mul_comm _ (character _ _) _ (character _ _),
    ← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro xy _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro uv _
  rw [← Finset.mul_sum, character_integral]
  split_ifs <;> ring

/-- The mixed moment with an additional system of congruences on the first block. -/
noncomputable def conditionedMixedMoment {k Q l T : ℕ} [NeZero Q] [NeZero T]
    {A D : Type*} [Fintype A] [Fintype D]
    (v : A → Fin k → ZMod Q) (t : D → Fin k → ZMod Q) (u : A → Fin l → ZMod T)
    (w : A → ℂ) (z : D → ℂ) (r s : ℕ) : ℝ :=
  frequencyMean fun a =>
    (frequencyMean fun b =>
      ‖weightedSpectrum u (fun x => w x * character a (v x)) b‖ ^ (2 * r)) *
    ‖weightedSpectrum t z a‖ ^ (2 * s)

private theorem tupleWeight_twist {k Q : ℕ} [NeZero Q] {A : Type*} {r : ℕ}
    (v : A → Fin k → ZMod Q) (w : A → ℂ) (a : Fin k → ZMod Q) (xy : MomentPairs r A) :
    tupleWeight (fun x => w x * character a (v x)) xy =
      tupleWeight w xy * character a (tupleDifference v xy) := by
  simp only [tupleWeight, tupleDifference, Finset.prod_mul_distrib, ← char_sum_apply, map_mul,
    character_conj, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

private theorem auxMoment_expansion {k Q l T : ℕ} [NeZero Q] [NeZero T] {A : Type*} [Fintype A]
    (v : A → Fin k → ZMod Q) (u : A → Fin l → ZMod T) (w : A → ℂ) (r : ℕ)
    (a : Fin k → ZMod Q) :
    ((frequencyMean fun b =>
      ‖weightedSpectrum u (fun x => w x * character a (v x)) b‖ ^ (2 * r)) : ℂ) =
        ∑ xy : MomentPairs r A, if tupleDifference u xy = 0 then
          tupleWeight w xy * character a (tupleDifference v xy)
        else 0 := by
  classical
  unfold frequencyMean
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
  apply (div_eq_iff (pow_ne_zero l (Nat.cast_ne_zero.mpr (NeZero.ne T)))).mpr
  rw [weighted_moment_eq, mul_comm ((T : ℂ) ^ l)]
  congr 1
  apply Finset.sum_congr rfl
  intro xy _
  change (if (∑ i, u (xy.1 i)) = ∑ i, u (xy.2 i) then
    tupleWeight (fun x => w x * character a (v x)) xy else 0) = _
  simp only [tupleDifference, sub_eq_zero, tupleWeight_twist]

/-- A system already implied by the mixed equations leaves the weighted count unchanged. -/
theorem conditionedMixedMoment_eq {k Q l T : ℕ} [NeZero Q] [NeZero T]
    {A D : Type*} [Fintype A] [Fintype D]
    (v : A → Fin k → ZMod Q) (t : D → Fin k → ZMod Q) (u : A → Fin l → ZMod T)
    (w : A → ℂ) (z : D → ℂ) (r s : ℕ)
    (h : ∀ (xy : MomentPairs r A) (uv : MomentPairs s D),
      tupleWeight w xy ≠ 0 → tupleWeight z uv ≠ 0 →
      tupleDifference v xy + tupleDifference t uv = 0 → tupleDifference u xy = 0) :
    conditionedMixedMoment v t u w z r s = mixedMoment v t w z r s := by
  classical
  apply Complex.ofReal_injective
  rw [mixedMoment_eq]
  unfold conditionedMixedMoment
  change (((∑ a, (frequencyMean fun b =>
      ‖weightedSpectrum u (fun x => w x * character a (v x)) b‖ ^ (2 * r)) *
      ‖weightedSpectrum t z a‖ ^ (2 * s)) / (Fintype.card (Fin k → ZMod Q) : ℝ) : ℝ) : ℂ) = _
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
  simp_rw [auxMoment_expansion, spectrum_even_power]
  apply (div_eq_iff (pow_ne_zero k (Nat.cast_ne_zero.mpr (NeZero.ne Q)))).mpr
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro xy _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro uv _
  by_cases hu : tupleDifference u xy = 0
  · simp only [hu, ite_true, mul_mul_mul_comm _ (character _ _) _ (character _ _),
      ← AddChar.map_add_eq_mul, ← Finset.mul_sum, character_integral]
    split_ifs <;> ring
  · simp only [hu, ite_false, zero_mul, Finset.sum_const_zero]
    split_ifs with hv
    · by_cases hw : tupleWeight w xy = 0
      · simp [hw]
      · have hz : tupleWeight z uv = 0 := by
          by_contra hn
          exact hu (h xy uv hw hn hv)
        simp [hz]
    · simp

/-- Restrict a weight to the given fiber without changing the index type. -/
noncomputable def restrictWeight {A D : Type*} [DecidableEq D]
    (q : A → D) (w : A → ℂ) (d : D) (x : A) : ℂ :=
  if q x = d then w x else 0

noncomputable def weightEnergy {A : Type*} [Fintype A] (w : A → ℂ) : ℝ :=
  ∑ x, ‖w x‖ ^ 2

theorem weightEnergy_nonneg {A : Type*} [Fintype A] (w : A → ℂ) :
    0 ≤ weightEnergy w :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private theorem weightEnergy_eq_zero {A : Type*} [Fintype A] {w : A → ℂ}
    (h : weightEnergy w = 0) : w = 0 := by
  funext x
  have hx : ‖w x‖ ^ 2 ≤ weightEnergy w :=
    Finset.single_le_sum (f := fun z => ‖w z‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  have hz : ‖w x‖ ^ 2 = 0 := le_antisymm (hx.trans_eq h) (sq_nonneg _)
  exact norm_eq_zero.mp (by
    by_contra hn
    exact (pow_ne_zero 2 hn) hz)

noncomputable def normalizedWeight {A : Type*} [Fintype A] (w : A → ℂ) : A → ℂ :=
  fun x => w x / (Real.sqrt (weightEnergy w) : ℂ)

noncomputable def classMass {A D : Type*} [Fintype A] [DecidableEq D]
    (q : A → D) (w : A → ℂ) (d : D) : ℝ :=
  weightEnergy (restrictWeight q w d) / weightEnergy w

noncomputable def classSpectrum {k Q : ℕ} [NeZero Q] {A D : Type*} [Fintype A] [DecidableEq D]
    (v : A → Fin k → ZMod Q) (q : A → D) (w : A → ℂ) (d : D) :
    (Fin k → ZMod Q) → ℂ :=
  weightedSpectrum v (normalizedWeight (restrictWeight q w d))

theorem sum_classMass {A D : Type*} [Fintype A] [Fintype D] [DecidableEq D]
    (q : A → D) (w : A → ℂ) (hw : weightEnergy w ≠ 0) :
    ∑ d, classMass q w d = 1 := by
  simp only [classMass, ← Finset.sum_div]
  have h : ∑ d, weightEnergy (restrictWeight q w d) = weightEnergy w := by
    simp only [weightEnergy]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp only [restrictWeight, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, zero_pow
      (by decide : (2 : ℕ) ≠ 0), Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [h, div_self hw]

theorem spectrum_eq_sum_classSpectrum {k Q : ℕ} [NeZero Q] {A D : Type*}
    [Fintype A] [Fintype D] [DecidableEq D]
    (v : A → Fin k → ZMod Q) (q : A → D) (w : A → ℂ) (a : Fin k → ZMod Q) :
    weightedSpectrum v (normalizedWeight w) a =
      ∑ d, Real.sqrt (classMass q w d) • classSpectrum v q w d a := by
  classical
  have hscalar (d : D) (x : A) :
      (Real.sqrt (classMass q w d) : ℂ) * normalizedWeight (restrictWeight q w d) x =
        restrictWeight q (normalizedWeight w) d x := by
    by_cases hd : weightEnergy (restrictWeight q w d) = 0
    · have hz := congrFun (weightEnergy_eq_zero hd) x
      by_cases hx : q x = d
      · simp [restrictWeight, hx] at hz
        simp [classMass, hd, restrictWeight, hx, normalizedWeight, hz]
      · simp [classMass, hd, restrictWeight, hx]
    · have hroot : (Real.sqrt (weightEnergy (restrictWeight q w d)) : ℂ) ≠ 0 := by
        exact Complex.ofReal_ne_zero.mpr ((Real.sqrt_pos_of_pos
          (lt_of_le_of_ne (weightEnergy_nonneg _) (fun h => hd h.symm))).ne')
      rw [classMass, Real.sqrt_div (weightEnergy_nonneg _), Complex.ofReal_div]
      by_cases hx : q x = d
      · simp only [normalizedWeight, restrictWeight, hx, ite_true]
        rw [div_mul_div_comm, mul_comm _ (w x),
          mul_div_mul_right _ _ hroot]
      · simp [normalizedWeight, restrictWeight, hx]
  simp only [classSpectrum, weightedSpectrum, Complex.real_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [← mul_assoc, hscalar, restrictWeight, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem frequencyMean_mono {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    frequencyMean f ≤ frequencyMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

theorem frequencyMean_sum {A D : Type*} [Fintype A] (S : Finset D) (f : D → A → ℝ) :
    (frequencyMean fun a => ∑ d ∈ S, f d a) = ∑ d ∈ S, frequencyMean (f d) := by
  simp only [frequencyMean, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem frequencyMean_const_mul {A : Type*} [Fintype A] (C : ℝ) (f : A → ℝ) :
    (frequencyMean fun a => C * f a) = C * frequencyMean f := by
  simp only [frequencyMean, ← Finset.mul_sum, mul_div_assoc]

/-- A weighted estimate in the auxiliary frequencies refines the first block of a mixed moment. -/
theorem mixedMoment_le_of_auxiliary_estimate {k Q l T : ℕ} [NeZero Q] [NeZero T]
    {A D J : Type*} [Fintype A] [Fintype D]
    (v : A → Fin k → ZMod Q) (t : D → Fin k → ZMod Q) (u : A → Fin l → ZMod T)
    (w : A → ℂ) (z : D → ℂ) (r s : ℕ)
    (S : Finset J) (w' : J → A → ℂ) (mass : J → ℝ) (C : ℝ)
    (h : ∀ (xy : MomentPairs r A) (uv : MomentPairs s D),
      tupleWeight w xy ≠ 0 → tupleWeight z uv ≠ 0 →
      tupleDifference v xy + tupleDifference t uv = 0 → tupleDifference u xy = 0)
    (hw' : ∀ j ∈ S, ∀ x, w x = 0 → w' j x = 0)
    (haux : ∀ a : Fin k → ZMod Q,
      (frequencyMean fun b =>
        ‖weightedSpectrum u (fun x => w x * character a (v x)) b‖ ^ (2 * r)) ≤
          C * ∑ j ∈ S, mass j * (frequencyMean fun b =>
            ‖weightedSpectrum u (fun x => w' j x * character a (v x)) b‖ ^ (2 * r))) :
    mixedMoment v t w z r s ≤ C * ∑ j ∈ S, mass j * mixedMoment v t (w' j) z r s := by
  classical
  have himp (j : J) (hj : j ∈ S) (xy : MomentPairs r A) :
      tupleWeight (w' j) xy ≠ 0 → tupleWeight w xy ≠ 0 := by
    intro hn hz
    apply hn
    simp only [tupleWeight, mul_eq_zero, map_eq_zero, Finset.prod_eq_zero_iff,
      Finset.mem_univ, true_and] at hz ⊢
    rcases hz with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Or.inl ⟨i, hw' j hj _ hi⟩
    · exact Or.inr ⟨i, hw' j hj _ hi⟩
  rw [← conditionedMixedMoment_eq v t u w z r s h]
  calc
    conditionedMixedMoment v t u w z r s ≤ frequencyMean (fun a =>
      (C * ∑ j ∈ S, mass j * (frequencyMean fun b =>
        ‖weightedSpectrum u (fun x => w' j x * character a (v x)) b‖ ^ (2 * r))) *
        ‖weightedSpectrum t z a‖ ^ (2 * s)) :=
      frequencyMean_mono fun a => mul_le_mul_of_nonneg_right (haux a) (by positivity)
    _ = _ := by
      simp_rw [mul_assoc, Finset.sum_mul, mul_assoc]
      rw [frequencyMean_const_mul, frequencyMean_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [frequencyMean_const_mul]
      rw [← conditionedMixedMoment_eq v t u (w' j) z r s
        (fun xy uv hxy huv hsum => h xy uv (himp j hj xy hxy) huv hsum)]
      rfl

end GoldbachVMVT

open Finset
namespace GoldbachVMVT

/-- Hölder's inequality for a finite sum with nonnegative weights. -/
theorem sum_mul_rpow_le {ι : Type*} (A : Finset ι) (w f g : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    (∑ i ∈ A, w i * (f i ^ θ * g i ^ (1 - θ))) ≤
      (∑ i ∈ A, w i * f i) ^ θ * (∑ i ∈ A, w i * g i) ^ (1 - θ) := by
  have ht : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hc : Real.HolderConjugate θ⁻¹ (1 - θ)⁻¹ :=
    ⟨by simp, inv_pos.mpr hθ₀, inv_pos.mpr ht⟩
  have h := Real.inner_le_Lp_mul_Lq A
    (fun i => (w i * f i) ^ θ) (fun i => (w i * g i) ^ (1 - θ)) hc
  simp only [one_div, inv_inv] at h
  have hleft (i : ι) :
      (w i * f i) ^ θ * (w i * g i) ^ (1 - θ) =
        w i * (f i ^ θ * g i ^ (1 - θ)) := by
    rw [Real.mul_rpow (hw i) (hf i), Real.mul_rpow (hw i) (hg i)]
    rw [mul_mul_mul_comm, ← Real.rpow_add' (hw i) (by linarith : θ + (1 - θ) ≠ 0)]
    simp
  have hnorm (x t : ℝ) (hx : 0 ≤ x) (ht : 0 < t) :
      |x ^ t| ^ t⁻¹ = x := by
    rw [abs_of_nonneg (Real.rpow_nonneg hx _), ← Real.rpow_mul hx,
      mul_inv_cancel₀ ht.ne', Real.rpow_one]
  simpa only [hleft, hnorm _ _ (mul_nonneg (hw _) (hf _)) hθ₀,
    hnorm _ _ (mul_nonneg (hw _) (hg _)) ht] using h

/-- A weighted sum of mixed moments. The outer index can be a set of class pairs. -/
noncomputable def mixedAverage {ι α : Type*} [Fintype α]
    (A : Finset ι) (w : ι → ℝ) (F G : ι → α → ℝ) (m n : ℕ) : ℝ :=
  ∑ i ∈ A, w i * ((∑ a, F i a ^ (2 * m) * G i a ^ (2 * n)) / (Fintype.card α : ℝ))

theorem mixedAverage_nonneg {ι α : Type*} [Fintype α]
    (A : Finset ι) (w : ι → ℝ) (F G : ι → α → ℝ) (m n : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hF : ∀ i a, 0 ≤ F i a) (hG : ∀ i a, 0 ≤ G i a) :
    0 ≤ mixedAverage A w F G m n := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (hw i) (div_nonneg (sum_nonneg fun a _ =>
    mul_nonneg (pow_nonneg (hF i a) _) (pow_nonneg (hG i a) _)) (Nat.cast_nonneg _))

private theorem natPow_eq_rpow_interp (x : ℝ) (hx : 0 ≤ x) (m a b : ℕ)
    {θ : ℝ} (hθ : 0 < θ) (ht : 0 < 1 - θ)
    (h : (m : ℝ) = a * θ + b * (1 - θ)) :
    x ^ m = (x ^ a) ^ θ * (x ^ b) ^ (1 - θ) := by
  rw [← Real.rpow_natCast_mul hx, ← Real.rpow_natCast_mul hx, ← Real.rpow_natCast, h]
  by_cases hm : m = 0
  · subst m
    have ha : a = 0 := by
      by_contra! ha
      have ha₀ : 0 < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
      exact (add_pos_of_pos_of_nonneg (mul_pos ha₀ hθ)
        (mul_nonneg (Nat.cast_nonneg b) ht.le)).ne' (by simpa using h.symm)
    have hb : b = 0 := by
      by_contra! hb
      have hb₀ : 0 < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb
      exact (add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg a) hθ.le)
        (mul_pos hb₀ ht)).ne' (by simpa using h.symm)
    simp [ha, hb]
  · apply Real.rpow_add' hx
    rw [← h]
    exact Nat.cast_ne_zero.mpr hm

/-- Log-convexity of weighted mixed moments in their two exponents. -/
theorem mixedAverage_interp {ι α : Type*} [Fintype α]
    (A : Finset ι) (w : ι → ℝ) (F G : ι → α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hF : ∀ i a, 0 ≤ F i a) (hG : ∀ i a, 0 ≤ G i a)
    (m n m₁ n₁ m₂ n₂ : ℕ) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hm : (m : ℝ) = m₁ * θ + m₂ * (1 - θ))
    (hn : (n : ℝ) = n₁ * θ + n₂ * (1 - θ)) :
    mixedAverage A w F G m n ≤
      mixedAverage A w F G m₁ n₁ ^ θ * mixedAverage A w F G m₂ n₂ ^ (1 - θ) := by
  let weight (i : ι × α) : ℝ := w i.1 / (Fintype.card α : ℝ)
  let f (i : ι × α) : ℝ := F i.1 i.2 ^ (2 * m₁) * G i.1 i.2 ^ (2 * n₁)
  let g (i : ι × α) : ℝ := F i.1 i.2 ^ (2 * m₂) * G i.1 i.2 ^ (2 * n₂)
  have h := sum_mul_rpow_le (A ×ˢ (univ : Finset α)) weight f g
    (fun i => div_nonneg (hw i.1) (Nat.cast_nonneg _))
    (fun i => mul_nonneg (pow_nonneg (hF i.1 i.2) _) (pow_nonneg (hG i.1 i.2) _))
    (fun i => mul_nonneg (pow_nonneg (hF i.1 i.2) _) (pow_nonneg (hG i.1 i.2) _)) hθ₀ hθ₁
  have hprod (u v : ℕ) :
      (∑ i ∈ A ×ˢ (univ : Finset α), weight i * (F i.1 i.2 ^ (2 * u) * G i.1 i.2 ^ (2 * v))) =
        mixedAverage A w F G u v := by
    rw [sum_product]
    simp only [mixedAverage, weight, ← mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have hpoint (i : ι × α) :
      f i ^ θ * g i ^ (1 - θ) = F i.1 i.2 ^ (2 * m) * G i.1 i.2 ^ (2 * n) := by
    have twice (u v z : ℕ) (hh : (u : ℝ) = v * θ + z * (1 - θ)) :
        ((2 * u : ℕ) : ℝ) = (2 * v : ℕ) * θ + (2 * z : ℕ) * (1 - θ) := by
      push_cast
      linarith only [hh]
    dsimp only [f, g]
    rw [Real.mul_rpow (pow_nonneg (hF _ _) _) (pow_nonneg (hG _ _) _),
      Real.mul_rpow (pow_nonneg (hF _ _) _) (pow_nonneg (hG _ _) _), mul_mul_mul_comm,
      ← natPow_eq_rpow_interp _ (hF _ _) _ _ _ hθ₀ (sub_pos.mpr hθ₁) (twice m m₁ m₂ hm),
      ← natPow_eq_rpow_interp _ (hG _ _) _ _ _ hθ₀ (sub_pos.mpr hθ₁) (twice n n₁ n₂ hn)]
  simp_rw [hpoint] at h
  change _ ≤
    (∑ i ∈ A ×ˢ (univ : Finset α), weight i * (F i.1 i.2 ^ (2 * m₁) * G i.1 i.2 ^ (2 * n₁))) ^ θ *
    (∑ i ∈ A ×ˢ (univ : Finset α), weight i * (F i.1 i.2 ^ (2 * m₂) * G i.1 i.2 ^ (2 * n₂))) ^
      (1 - θ) at h
  rwa [hprod, hprod, hprod] at h

private theorem criticalIndex_mono : Monotone criticalIndex := by
  intro j k hjk
  unfold criticalIndex
  exact Nat.div_le_div_right (Nat.mul_le_mul hjk (by omega))

/-- The change of grade for the separated bilinear moments in Wooley (8.3). -/
theorem mixedAverage_le_grade {ι α : Type*} [Fintype α]
    (A : Finset ι) (w : ι → ℝ) (F G : ι → α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hF : ∀ i a, 0 ≤ F i a) (hG : ∀ i a, 0 ≤ G i a)
    {k r : ℕ} (hr : 1 ≤ r) (hrk : r < k) :
    let θ := 1 / ((k - r : ℕ) + 1 : ℝ)
    mixedAverage A w F G (criticalIndex r) (criticalIndex k - criticalIndex r) ≤
      mixedAverage A w G F (criticalIndex (k - r)) (criticalIndex k - criticalIndex (k - r)) ^ θ *
      mixedAverage A w F G (criticalIndex (r - 1))
        (criticalIndex k - criticalIndex (r - 1)) ^ (1 - θ) := by
  dsimp only
  let θ := 1 / ((k - r : ℕ) + 1 : ℝ)
  have hden : 1 < ((k - r : ℕ) : ℝ) + 1 := by
    have h : (0 : ℝ) < (k - r : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hrk
    linarith
  have hθ₀ : 0 < θ := one_div_pos.mpr (zero_lt_one.trans hden)
  have hθ₁ : θ < 1 := (div_lt_one (zero_lt_one.trans hden)).mpr hden
  have h1 : criticalIndex (k - r) ≤ criticalIndex k := criticalIndex_mono (Nat.sub_le _ _)
  have h2 : criticalIndex (r - 1) ≤ criticalIndex k := criticalIndex_mono (by omega)
  have h3 : criticalIndex r ≤ criticalIndex k := criticalIndex_mono hrk.le
  have hm : (criticalIndex r : ℝ) =
      ((criticalIndex k - criticalIndex (k - r) : ℕ) : ℝ) * θ +
      (criticalIndex (r - 1) : ℝ) * (1 - θ) := by
    rw [Nat.cast_sub h1]
    have hden' : (k : ℝ) - (r : ℝ) + 1 ≠ 0 := by
      rw [← Nat.cast_sub hrk.le]
      linarith
    simp only [criticalIndex_cast, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub hrk.le, Nat.cast_sub hr, θ]
    field_simp [hden']
    ring
  have hn : ((criticalIndex k - criticalIndex r : ℕ) : ℝ) =
      (criticalIndex (k - r) : ℝ) * θ +
      ((criticalIndex k - criticalIndex (r - 1) : ℕ) : ℝ) * (1 - θ) := by
    rw [Nat.cast_sub h3, Nat.cast_sub h2, Nat.cast_sub h1] at *
    linarith only [hm]
  have hswap (m n : ℕ) : mixedAverage A w F G m n = mixedAverage A w G F n m := by
    simp only [mixedAverage, mul_comm (F _ _ ^ _) (G _ _ ^ _)]
  exact (mixedAverage_interp A w F G hw hF hG _ _ _ _ _ _ hθ₀ hθ₁ hm hn).trans_eq
    (by rw [hswap (criticalIndex k - criticalIndex (k - r)) (criticalIndex (k - r))])

private theorem weighted_sum_pow_le_card_rpow {ι : Type*} (A : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (hweight : ∑ i ∈ A, w i ^ 2 = 1)
    {s : ℕ} (hs : 2 ≤ s) :
    (∑ i ∈ A, w i * x i) ^ s ≤ (A.card : ℝ) ^ ((s : ℝ) / 2) * ∑ i ∈ A, w i ^ 2 * x i ^ s := by
  have hs' : 1 ≤ (s : ℝ) / 2 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hp (y : ℝ) (hy : 0 ≤ y) : (y ^ (2 : ℕ)) ^ ((s : ℝ) / 2) = y ^ s := by
    rw [← Real.rpow_natCast_mul hy, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hsquare :
      (∑ i ∈ A, w i * x i) ^ 2 ≤ (A.card : ℝ) * ∑ i ∈ A, w i ^ 2 * x i ^ 2 := by
    simpa only [mul_pow] using sq_sum_le_card_mul_sum_sq (s := A) (f := fun i => w i * x i)
  have hsum : 0 ≤ ∑ i ∈ A, w i * x i := sum_nonneg fun i _ => mul_nonneg (hw i) (hx i)
  have hsqsum : 0 ≤ ∑ i ∈ A, w i ^ 2 * x i ^ 2 := sum_nonneg fun i _ => by positivity
  have h := Real.rpow_le_rpow (sq_nonneg _) hsquare (by linarith : 0 ≤ (s : ℝ) / 2)
  rw [hp _ hsum, Real.mul_rpow (Nat.cast_nonneg _) hsqsum] at h
  have hj := (convexOn_rpow hs').map_sum_le (t := A) (w := fun i => w i ^ 2)
    (p := fun i => x i ^ 2) (fun i _ => sq_nonneg (w i)) hweight (fun i _ => sq_nonneg (x i))
  simp only [smul_eq_mul, hp _ (hx _)] at hj
  exact h.trans (mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private theorem symmetric_cross_pow_le_avg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) {s : ℕ}
    (hs : 1 ≤ s) :
    (x * y) ^ s ≤ (x ^ 2 * y ^ (2 * (s - 1)) + y ^ 2 * x ^ (2 * (s - 1))) / 2 := by
  let a := x ^ 2 * y ^ (2 * (s - 1))
  let b := y ^ 2 * x ^ (2 * (s - 1))
  have hx' : 0 ≤ a := by dsimp [a]; positivity
  have hy' : 0 ≤ b := by dsimp [b]; positivity
  have he : (x * y) ^ s * (x * y) ^ s = a * b := by
    dsimp [a, b]
    calc
      _ = (x * y) ^ (2 + 2 * (s - 1)) := by rw [← pow_add]; congr 1; omega
      _ = _ := by rw [pow_add, mul_pow, mul_pow]; ring
  change (x * y) ^ s ≤ (a + b) / 2
  by_contra! h
  have hpos : 0 ≤ (x * y) ^ s := by positivity
  have hle : 0 ≤ a + b := by linarith
  have hsq := pow_lt_pow_left₀ h (show 0 ≤ (a + b) / 2 by positivity) (by decide : 2 ≠ 0)
  nlinarith only [hsq, he, sq_nonneg (a - b)]

/-- The first-grade conditioning inequality, with the contribution from unequal classes
written as a mixed moment. The class weights have squared sum one. -/
theorem norm_weighted_sum_pow_le_diagonal_add_mixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (f : ι → ℂ) (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i ^ 2 = 1)
    {s : ℕ} (hs : 2 ≤ s) :
    ‖∑ i, w i • f i‖ ^ (2 * s) ≤ (2 : ℝ) ^ s *
      ((∑ i, w i ^ 2 * ‖f i‖ ^ (2 * s)) + (Fintype.card ι : ℝ) ^ s *
        ∑ ij ∈ (univ : Finset (ι × ι)).filter (fun ij => ij.1 ≠ ij.2),
          (w ij.1 ^ 2 * w ij.2 ^ 2) * (‖f ij.1‖ ^ 2 * ‖f ij.2‖ ^ (2 * (s - 1)))) := by
  let Q : Finset (ι × ι) := univ.filter (fun ij => ij.1 ≠ ij.2)
  let d := ∑ i, w i ^ 2 * ‖f i‖ ^ 2
  let W (ij : ι × ι) := w ij.1 * w ij.2
  let V (ij : ι × ι) := ‖f ij.1‖ * ‖f ij.2‖
  let T (ij : ι × ι) := ‖f ij.1‖ ^ 2 * ‖f ij.2‖ ^ (2 * (s - 1))
  let o := ∑ ij ∈ Q, W ij * V ij
  have hW (ij) : 0 ≤ W ij := mul_nonneg (hw₀ ij.1) (hw₀ ij.2)
  have hV (ij) : 0 ≤ V ij := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hd : 0 ≤ d := sum_nonneg fun i _ => by positivity
  have ho : 0 ≤ o := sum_nonneg fun i _ => mul_nonneg (hW i) (hV i)
  have hsep : ‖∑ i, w i • f i‖ ^ 2 ≤ d + o := by
    have h := norm_sum_sq_le_diagonal_add_offDiagonal (fun i => w i • f i)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw₀ _), mul_pow] at h
    refine h.trans_eq ?_
    congr 1
    dsimp only [o, Q]
    rw [← univ_product_univ, sum_filter, sum_product]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter]
    apply sum_congr (by ext j; simp [ne_comm]) fun j _ => ?_
    dsimp only [W, V]
    ring
  have hj := (convexOn_pow (𝕜 := ℝ) s).map_sum_le (t := (univ : Finset ι)) (w := fun i => w i ^ 2)
    (p := fun i => ‖f i‖ ^ 2) (fun i _ => sq_nonneg (w i)) hw₁ (fun i _ => sq_nonneg ‖f i‖)
  simp only [smul_eq_mul, ← pow_mul] at hj
  have hdiag : d ^ s ≤ ∑ i, w i ^ 2 * ‖f i‖ ^ (2 * s) := hj
  have hWsum : ∑ ij, W ij ^ 2 = 1 := by
    simp only [W, mul_pow, Fintype.sum_prod_type, ← mul_sum, hw₁, mul_one]
  let x (ij : ι × ι) : ℝ := if ij ∈ Q then V ij else 0
  have hx (ij) : 0 ≤ x ij := by dsimp [x]; split <;> positivity
  have hT : (∑ ij ∈ Q, W ij ^ 2 * V ij ^ s) ≤ ∑ ij ∈ Q, W ij ^ 2 * T ij := by
    have hsym :
        (∑ ij ∈ Q, W ij ^ 2 * T ij.swap) = ∑ ij ∈ Q, W ij ^ 2 * T ij := by
      refine sum_equiv (Equiv.prodComm ι ι) (fun ij => by simp [Q, ne_comm]) ?_
      intro ij _
      simp only [Equiv.prodComm_apply, W, Prod.fst_swap, Prod.snd_swap, mul_comm (w ij.1) (w ij.2)]
    calc
      _ ≤ ∑ ij ∈ Q, W ij ^ 2 * ((T ij + T ij.swap) / 2) := by
        apply sum_le_sum
        intro ij _
        exact mul_le_mul_of_nonneg_left
          (symmetric_cross_pow_le_avg _ _ (norm_nonneg _) (norm_nonneg _) (by omega)) (sq_nonneg _)
      _ = _ := by simp only [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib, hsym]; ring
  have hcross : o ^ s ≤ (Fintype.card ι : ℝ) ^ s * ∑ ij ∈ Q, W ij ^ 2 * T ij := by
    have h := weighted_sum_pow_le_card_rpow univ W x hW hx hWsum hs
    have hoeq : ∑ i, W i * x i = o := by simp [x, o, mul_ite]
    have hxeq : (∑ i, W i ^ 2 * x i ^ s) = ∑ i ∈ Q, W i ^ 2 * V i ^ s := by
      simp only [x, apply_ite (fun z : ℝ => z ^ s), zero_pow (by omega : s ≠ 0),
        mul_ite, mul_zero, ← sum_filter]
      rw [filter_mem_eq_inter, univ_inter]
    have hcard : ((univ : Finset (ι × ι)).card : ℝ) ^ ((s : ℝ) / 2) = (Fintype.card ι : ℝ) ^ s := by
      rw [card_univ, Fintype.card_prod, Nat.cast_mul, ← pow_two,
        ← Real.rpow_natCast_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    rw [hoeq, hxeq, hcard] at h
    exact h.trans (mul_le_mul_of_nonneg_left hT (by positivity))
  have hpow : (d + o) ^ s ≤ (2 : ℝ) ^ s * (d ^ s + o ^ s) := by
    obtain h | h := le_total d o
    · calc
        (d + o) ^ s ≤ (2 * o) ^ s := by
          apply pow_le_pow_left₀ (by positivity)
          linarith
        _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hd _)) (by positivity)
    · calc
        (d + o) ^ s ≤ (2 * d) ^ s := by
          apply pow_le_pow_left₀ (by positivity)
          linarith
        _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg ho _)) (by positivity)
  rw [pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) hsep s).trans (hpow.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hcross' := hcross
  simp only [W, T, mul_pow, Q] at hcross'
  gcongr

/-- Averaging the first-grade conditioning inequality over the frequency grid. -/
theorem finiteMoment_le_diagonal_add_mixed {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (w : ι → ℝ) (f : ι → α → ℂ) (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i ^ 2 = 1)
    {s : ℕ} (hs : 2 ≤ s) :
    finiteMoment (fun a => ‖∑ i, w i • f i a‖) s ≤ (2 : ℝ) ^ s *
      ((∑ i, w i ^ 2 * finiteMoment (fun a => ‖f i a‖) s) + (Fintype.card ι : ℝ) ^ s *
        mixedAverage ((univ : Finset (ι × ι)).filter (fun ij => ij.1 ≠ ij.2))
          (fun ij => w ij.1 ^ 2 * w ij.2 ^ 2)
          (fun ij a => ‖f ij.1 a‖) (fun ij a => ‖f ij.2 a‖) 1 (s - 1)) := by
  let Q : Finset (ι × ι) := univ.filter (fun ij => ij.1 ≠ ij.2)
  let d (a : α) := ∑ i : ι, w i ^ 2 * ‖f i a‖ ^ (2 * s)
  let T (a : α) := ∑ ij ∈ Q, (w ij.1 ^ 2 * w ij.2 ^ 2) * (‖f ij.1 a‖ ^ 2 * ‖f ij.2 a‖ ^ (2 * (s - 1)))
  let N : ℝ := Fintype.card α
  let C : ℝ := (Fintype.card ι : ℝ) ^ s
  have hd : (∑ a, d a) / N = ∑ i, w i ^ 2 * finiteMoment (fun a => ‖f i a‖) s := by
    simp only [d, finiteMoment, N]
    rw [sum_comm, sum_div]
    simp_rw [← mul_sum, mul_div_assoc]
  have hT : (∑ a, T a) / N = mixedAverage Q
      (fun ij => w ij.1 ^ 2 * w ij.2 ^ 2) (fun ij a => ‖f ij.1 a‖) (fun ij a => ‖f ij.2 a‖)
      1 (s - 1) := by
    simp only [T, mixedAverage, N, Nat.mul_one]
    rw [sum_comm, sum_div]
    simp_rw [← mul_sum, mul_div_assoc]
  calc
    _ ≤ (∑ a, (2 : ℝ) ^ s * (d a + C * T a)) / N := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro a _
      exact norm_weighted_sum_pow_le_diagonal_add_mixed w (fun i => f i a) hw₀ hw₁ hs
    _ = (2 : ℝ) ^ s * ((∑ a, d a) / N + C * ((∑ a, T a) / N)) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, mul_div_assoc, add_div, mul_div_assoc]
    _ = _ := by rw [hd, hT]

/-- The zeroth separated moment is bounded by the second marginal's pure moment. -/
theorem mixedAverage_zero_grade_le {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    (A : Finset (ι × κ)) (w : ι → ℝ) (z : κ → ℝ) (F : ι → α → ℝ) (G : κ → α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ j, 0 ≤ z j) (hG : ∀ j a, 0 ≤ G j a)
    (hw_sum : ∑ i, w i ≤ 1) (s : ℕ) :
    mixedAverage A (fun ij => w ij.1 * z ij.2) (fun ij => F ij.1) (fun ij => G ij.2) 0 s ≤
      ∑ j, z j * finiteMoment (G j) s := by
  unfold mixedAverage
  simp only [Nat.mul_zero, pow_zero, one_mul]
  change (∑ ij ∈ A, w ij.1 * z ij.2 * finiteMoment (G ij.2) s) ≤ _
  calc
    _ ≤ ∑ ij : ι × κ, w ij.1 * z ij.2 * finiteMoment (G ij.2) s := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ A)
      intro ij _ _
      exact mul_nonneg (mul_nonneg (hw _) (hz _))
        (div_nonneg (sum_nonneg fun a _ => pow_nonneg (hG _ a) _) (Nat.cast_nonneg _))
    _ = (∑ i, w i) * (∑ j, z j * finiteMoment (G j) s) := by
      simp only [Fintype.sum_prod_type, mul_assoc, ← mul_sum, ← sum_mul]
    _ ≤ _ := by
      have hnonneg : 0 ≤ ∑ j, z j * finiteMoment (G j) s :=
        sum_nonneg fun j _ => mul_nonneg (hz _)
          (div_nonneg (sum_nonneg fun a _ => pow_nonneg (hG _ a) _) (Nat.cast_nonneg _))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw_sum hnonneg

/-- A bilinear moment is bounded by a common bound on its two pure moments. -/
theorem mixedAverage_le_pure_bound {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    (A : Finset (ι × κ)) (w : ι → ℝ) (z : κ → ℝ) (F : ι → α → ℝ) (G : κ → α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ j, 0 ≤ z j) (hF : ∀ i a, 0 ≤ F i a) (hG : ∀ j a, 0 ≤ G j a)
    (hw_sum : ∑ i, w i ≤ 1) (hz_sum : ∑ j, z j ≤ 1) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {M : ℝ} (hM : 0 ≤ M)
    (hleft : ∑ i, w i * finiteMoment (F i) (m + n) ≤ M)
    (hright : ∑ j, z j * finiteMoment (G j) (m + n) ≤ M) :
    mixedAverage A (fun ij => w ij.1 * z ij.2) (fun ij => F ij.1) (fun ij => G ij.2) m n ≤ M := by
  let w' (ij : ι × κ) := w ij.1 * z ij.2
  let F' (ij : ι × κ) := F ij.1
  let G' (ij : ι × κ) := G ij.2
  let θ : ℝ := (m : ℝ) / ((m : ℝ) + n)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmn := add_pos hm' hn'
  have hθ₀ : 0 < θ := div_pos hm' hmn
  have hθ₁ : θ < 1 := (div_lt_one hmn).mpr (by linarith)
  have hbalance : ((m : ℝ) + n) * θ = m := by dsimp [θ]; field_simp
  have hθm : (m : ℝ) = ((m + n : ℕ) : ℝ) * θ + (0 : ℝ) * (1 - θ) := by
    push_cast
    linarith only [hbalance]
  have hθn : (n : ℝ) = (0 : ℝ) * θ + ((m + n : ℕ) : ℝ) * (1 - θ) := by
    push_cast
    linarith only [hbalance]
  have h := mixedAverage_interp A w' F' G' (fun ij => mul_nonneg (hw _) (hz _))
    (fun ij a => hF _ a) (fun ij a => hG _ a) m n (m + n) 0 0 (m + n) hθ₀ hθ₁ hθm hθn
  have hb1 : mixedAverage A w' F' G' (m + n) 0 ≤ M := by
    let A' := A.map (Equiv.prodComm ι κ).toEmbedding
    have hswap : mixedAverage A w' F' G' (m + n) 0 =
        mixedAverage A' (fun ji => z ji.1 * w ji.2) (fun ji => G ji.1)
          (fun ji => F ji.2) 0 (m + n) := by
      simp only [mixedAverage, A', sum_map, Equiv.toEmbedding_apply, Equiv.prodComm_apply,
        w', F', G', Prod.fst_swap, Prod.snd_swap, Nat.mul_zero, pow_zero, mul_one, one_mul,
        mul_comm (w _) (z _)]
    rw [hswap]
    exact (mixedAverage_zero_grade_le A' z w G F hz hw hF hz_sum _).trans hleft
  have hb2 := (mixedAverage_zero_grade_le A w z F G hw hz hG hw_sum (m + n)).trans hright
  have hnonneg (u v : ℕ) : 0 ≤ mixedAverage A w' F' G' u v :=
    mixedAverage_nonneg A w' F' G' u v (fun ij => mul_nonneg (hw _) (hz _))
      (fun ij a => hF _ a) (fun ij a => hG _ a)
  calc
    _ ≤ _ := h
    _ ≤ M ^ θ * M ^ (1 - θ) := by
      apply mul_le_mul
      · exact Real.rpow_le_rpow (hnonneg _ _) hb1 hθ₀.le
      · exact Real.rpow_le_rpow (hnonneg _ _) hb2 (sub_nonneg.mpr hθ₁.le)
      · exact Real.rpow_nonneg (hnonneg _ _) _
      · exact Real.rpow_nonneg hM _
    _ = M := by rw [← Real.rpow_add' hM (by linarith : θ + (1 - θ) ≠ 0)]; simp

/-- The weighted pure moment after restricting both tuples to one congruence class. -/
noncomputable def restrictedMoment {k Q : ℕ} [NeZero Q] {A D : Type*}
    [Fintype A] [Fintype D] [DecidableEq D]
    (v : A → Fin k → ZMod Q) (q : A → D) (w : A → ℂ) (s : ℕ) : ℝ :=
  ∑ d, classMass q w d * finiteMoment (fun a => ‖classSpectrum v q w d a‖) s

/-- The weighted mixed moment restricted to pairs of fibers satisfying a separation condition. -/
noncomputable def separatedMixedMoment {k Q : ℕ} [NeZero Q] {A D J : Type*}
    [Fintype A] [DecidableEq D] [DecidableEq J]
    (v : A → Fin k → ZMod Q) (q : A → D) (q' : A → J) (w : A → ℂ)
    (S : Finset (D × J)) (r s : ℕ) : ℝ :=
  mixedAverage S (fun ij => classMass q w ij.1 * classMass q' w ij.2)
    (fun ij a => ‖classSpectrum v q w ij.1 a‖) (fun ij a => ‖classSpectrum v q' w ij.2 a‖) r s

theorem classMass_nonneg {A D : Type*} [Fintype A] [DecidableEq D]
    (q : A → D) (w : A → ℂ) (d : D) : 0 ≤ classMass q w d :=
  div_nonneg (weightEnergy_nonneg _) (weightEnergy_nonneg _)

/-- Separating the two classes in the first conditioning step retains the pure diagonal term. -/
theorem normalizedMoment_le_diagonal_add_separated {k Q : ℕ} [NeZero Q] {A D : Type*}
    [Fintype A] [Fintype D] [DecidableEq D]
    (v : A → Fin k → ZMod Q) (q : A → D) (w : A → ℂ) (hw : weightEnergy w ≠ 0)
    {s : ℕ} (hs : 2 ≤ s) :
    finiteMoment (fun a => ‖weightedSpectrum v (normalizedWeight w) a‖) s ≤
      (2 : ℝ) ^ s * (restrictedMoment v q w s +
        (Fintype.card D : ℝ) ^ s * separatedMixedMoment v q q w
          (univ.filter fun ij => ij.1 ≠ ij.2) 1 (s - 1)) := by
  have hmass (d : D) : (Real.sqrt (classMass q w d)) ^ 2 = classMass q w d :=
    Real.sq_sqrt (classMass_nonneg q w d)
  simp_rw [spectrum_eq_sum_classSpectrum v q w]
  simpa only [hmass, restrictedMoment, separatedMixedMoment] using
    finiteMoment_le_diagonal_add_mixed (fun d => Real.sqrt (classMass q w d))
      (classSpectrum v q w) (fun _ => Real.sqrt_nonneg _) (by
        simpa only [hmass] using sum_classMass q w hw) hs

def primePowerResidue (p h : ℕ) (x : ℤ) : ZMod (p ^ h) := x

def primePowerReduction {p a b : ℕ} (h : a ≤ b) : ZMod (p ^ b) →+* ZMod (p ^ a) :=
  ZMod.castHom (pow_dvd_pow p h) _

/-- Pairs of residue classes distinct after reduction to the separation modulus. -/
noncomputable def separatedResidues {p ν a b : ℕ} [NeZero p] (ha : ν ≤ a) (hb : ν ≤ b) :
    Finset (ZMod (p ^ a) × ZMod (p ^ b)) :=
  univ.filter fun ij => primePowerReduction (p := p) ha ij.1 ≠ primePowerReduction hb ij.2

/-- The bilinear moment of grade r for two prime-power residue class levels. -/
noncomputable def bilinearMoment {p k B ν a b : ℕ} [NeZero p] {A : Type*} [Fintype A]
    (v : A → Fin k → ZMod (p ^ B)) (x : A → ℤ) (w : A → ℂ)
    (ha : ν ≤ a) (hb : ν ≤ b) (r : ℕ) : ℝ :=
  separatedMixedMoment v (primePowerResidue p a ∘ x) (primePowerResidue p b ∘ x)
    w (separatedResidues ha hb) (criticalIndex r) (criticalIndex k - criticalIndex r)

/-- Refining one class costs at most the number of its subclasses to the moment order. -/
theorem classSpectrum_refine {k Q : ℕ} [NeZero Q] {A D J : Type*}
    [Fintype A] [Fintype J] [DecidableEq D] [DecidableEq J]
    (v : A → Fin k → ZMod Q) (q : A → J) (u : J → D) (w : A → ℂ) (d : D)
    (a : Fin k → ZMod Q) (s : ℕ) :
    let S := (univ : Finset J).filter fun j => u j = d
    classMass (u ∘ q) w d * ‖classSpectrum v (u ∘ q) w d a‖ ^ (2 * s) ≤
      (S.card : ℝ) ^ s * ∑ j ∈ S, classMass q w j * ‖classSpectrum v q w j a‖ ^ (2 * s) := by
  classical
  let S := (univ : Finset J).filter fun j => u j = d
  let W := restrictWeight (u ∘ q) w d
  let R (j : J) := Real.sqrt (classMass q W j)
  have hin {j : J} (hj : j ∈ S) : restrictWeight q W j = restrictWeight q w j := by
    have hd : u j = d := (mem_filter.mp hj).2
    funext x
    by_cases hx : q x = j <;> simp [W, restrictWeight, hx, hd]
  have hout {j : J} (hj : j ∉ S) : restrictWeight q W j = 0 := by
    have hd : u j ≠ d := by simpa [S] using hj
    funext x
    by_cases hx : q x = j <;> simp [W, restrictWeight, hx, hd]
  have hzero {j : J} (hj : j ∉ S) : R j = 0 := by
    simp [R, classMass, hout hj, weightEnergy]
  have hsq (j : J) : R j ^ 2 = classMass q W j := Real.sq_sqrt (classMass_nonneg _ _ _)
  by_cases hW : weightEnergy W = 0
  · change classMass (u ∘ q) w d * _ ≤ _
    have hmass : classMass (u ∘ q) w d = 0 := by
      change weightEnergy W / weightEnergy w = 0
      rw [hW, zero_div]
    rw [hmass, zero_mul]
    exact mul_nonneg (by positivity) (sum_nonneg fun j _ =>
      mul_nonneg (classMass_nonneg _ _ _) (by positivity))
  have hR : ∑ j ∈ S, R j ^ 2 = 1 := by
    rw [sum_subset (subset_univ S) (fun j _ hj => by simp [hzero hj])]
    simpa only [hsq] using sum_classMass q W hW
  have hdecomp :
      classSpectrum v (u ∘ q) w d a = ∑ j ∈ S, R j • classSpectrum v q w j a := by
    change weightedSpectrum v (normalizedWeight W) a = _
    rw [spectrum_eq_sum_classSpectrum v q W]
    rw [← sum_subset (subset_univ S) (fun j _ hj => by
      change R j • _ = _
      rw [hzero hj, zero_smul])]
    apply sum_congr rfl
    intro j hj
    rw [classSpectrum, hin hj]
    rfl
  have hh (j : J) (hj : j ∈ S) : classMass (u ∘ q) w d * R j ^ 2 = classMass q w j := by
    rw [hsq]
    change weightEnergy W / weightEnergy w *
      (weightEnergy (restrictWeight q W j) / weightEnergy W) = _
    rw [hin hj, div_mul_div_comm, mul_comm (weightEnergy W), mul_div_mul_right _ _ hW]
    rfl
  change classMass (u ∘ q) w d * _ ≤ _
  rw [hdecomp]
  calc
    _ ≤ classMass (u ∘ q) w d * ((S.card : ℝ) ^ s *
        ∑ j ∈ S, R j ^ 2 * ‖classSpectrum v q w j a‖ ^ (2 * s)) :=
      mul_le_mul_of_nonneg_left (norm_weighted_sum_pow_le S R _ hR s)
        (classMass_nonneg _ _ _)
    _ = _ := by
      rw [mul_left_comm, mul_sum]
      congr 1
      apply sum_congr rfl
      intro j hj
      rw [← mul_assoc, hh j hj]

end GoldbachVMVT
