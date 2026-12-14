import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.Elements

/-! A bilinear estimate in terms of second and fourth additive energies. -/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace Slope
namespace EnergyFourier

variable {d : ℕ} [NeZero d]

private lemma prod_char {ι : Type} (s : Finset ι) (h : ι → ZMod d) :
    ∏ i ∈ s, ZMod.stdAddChar (h i) = ZMod.stdAddChar (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, AddChar.map_add_eq_mul]

private def point {k : ℕ} (f : ℕ → ZMod d) (z : Fin k → ℕ) := ∑ i, f (z i)

private def weight {k : ℕ} (c : ℕ → ℂ) (z : Fin k → ℕ) := ∏ i, c (z i)

private lemma weight_le {k : ℕ} {A : Finset ℕ} {c : ℕ → ℂ}
    (hc : ∀ i ∈ A, ‖c i‖ ≤ 1) {z : Fin k → ℕ} (hz : z ∈ vec k A) :
    ‖weight c z‖ ≤ 1 := by
  rw [weight, norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hc _ (Fintype.mem_piFinset.mp hz i))

private lemma expand (k : ℕ) (A : Finset ℕ) (f : ℕ → ZMod d) (c : ℕ → ℂ)
    (x : ZMod d) :
    (∑ i ∈ A, c i * ZMod.stdAddChar (x * f i)) ^ k =
      ∑ z ∈ vec k A, weight c z * ZMod.stdAddChar (x * point f z) := by
  rw [sum_pow']
  refine sum_congr rfl fun z _ => ?_
  rw [prod_mul_distrib, prod_char, ← mul_sum]
  rfl

private lemma polar (z : ℂ) :
    ∃ b : ℂ, ‖b‖ ≤ 1 ∧ b * z ^ 2 = (↑(‖z‖ ^ 2) : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨0, by simp, by simp [hz]⟩
  refine ⟨(↑(‖z‖ ^ 2) : ℂ) / z ^ 2, ?_, div_mul_cancel₀ _ (pow_ne_zero _ hz)⟩
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_pow]
  exact (div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))).le

private lemma first (U T : Finset ℕ) (f g : ℕ → ZMod d) (c e : ℕ → ℂ)
    (hc : ∀ i ∈ U, ‖c i‖ ≤ 1) (he : ∀ j ∈ T, ‖e j‖ ≤ 1) :
    ∃ b : ℕ → ℂ, (∀ j ∈ T, ‖b j‖ ≤ 1) ∧
    ‖∑ i ∈ U, ∑ j ∈ T, c i * e j * ZMod.stdAddChar (f i * g j)‖ ^ 2 ≤
      (T.card : ℝ) * ∑ z ∈ vec 2 U,
        ‖∑ j ∈ T, b j * ZMod.stdAddChar (point f z * g j)‖ := by
  let S (j : ℕ) := ∑ i ∈ U, c i * ZMod.stdAddChar (g j * f i)
  choose b hb hpol using fun j => polar (S j)
  refine ⟨b, fun j _ => hb j, ?_⟩
  have eq : (∑ i ∈ U, ∑ j ∈ T, c i * e j * ZMod.stdAddChar (f i * g j)) =
      ∑ j ∈ T, e j * S j := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [show S j = _ from rfl, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_comm (g j), ← mul_assoc, mul_comm (e j)]
  rw [eq]
  have h1 : ‖∑ j ∈ T, e j * S j‖ ≤ ∑ j ∈ T, ‖S j‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (he j hj)
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have pol : ∑ j ∈ T, ‖S j‖ ^ 2 = ‖∑ j ∈ T, b j * S j ^ 2‖ := by
    simp_rw [hpol]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  rw [pol]
  simp only [S, expand, mul_sum]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
  have aux : ∀ j, b j * (weight c z * ZMod.stdAddChar (g j * point f z)) =
      weight c z * (b j * ZMod.stdAddChar (point f z * g j)) := by
    intro j
    rw [mul_comm (g j), mul_left_comm]
  simp_rw [aux]
  rw [← mul_sum, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_le hc hz)

private lemma cs {ι : Type} (s : Finset ι) (h : ι → ZMod d) (A : ZMod d → ℝ) :
    (∑ i ∈ s, A (h i)) ^ 2 ≤
      (∑ i ∈ s, ∑ j ∈ s, if h i = h j then (1 : ℝ) else 0) * ∑ x, A x ^ 2 := by
  let r (x : ZMod d) := ∑ i ∈ s, if h i = x then (1 : ℝ) else 0
  have group (B : ZMod d → ℝ) : ∑ x, r x * B x = ∑ i ∈ s, B (h i) := by
    simp only [r, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    simp only [Fintype.sum_ite_eq]
  have sq : ∑ x, r x ^ 2 = ∑ i ∈ s, ∑ j ∈ s, if h i = h j then (1 : ℝ) else 0 := by
    simp_rw [pow_two]
    rw [group r]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      simp only [eq_comm (a := h j) (b := h i)]
  rw [← group A, ← sq]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

private lemma fourth {ι : Type} (s : Finset ι) (h : ι → ℝ) :
    (∑ i ∈ s, h i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, h i ^ 4 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) sq_sum_le_card_mul_sum_sq 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (sq_nonneg _)).trans_eq ?_
  simp only [← pow_mul]
  ring

private lemma cross (z w : ZMod d) (v u : ℂ) (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    ‖∑ x : ZMod d, v * ZMod.stdAddChar (x * z) *
      conj (u * ZMod.stdAddChar (x * w))‖ ≤ (d : ℝ) * (if z = w then (1 : ℝ) else 0) := by
  have term (x : ZMod d) :
      v * ZMod.stdAddChar (x * z) * conj (u * ZMod.stdAddChar (x * w)) =
      (v * conj u) * ZMod.stdAddChar (x * (z - w)) := by
    rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [term]
  rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d), ZMod.card]
  by_cases h : z = w
  · rw [ite_eq_left (sub_eq_zero.mpr h), ite_eq_left h, norm_mul, norm_mul, RCLike.norm_conj,
      Complex.norm_natCast, mul_one]
    exact mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_right (norm_nonneg _) hu).trans hv)
  · simp [sub_ne_zero.mpr h, h]

private lemma eighth (T : Finset ℕ) (g : ℕ → ZMod d) (b : ℕ → ℂ)
    (hb : ∀ j ∈ T, ‖b j‖ ≤ 1) :
    (∑ x : ZMod d, (‖∑ j ∈ T, b j * ZMod.stdAddChar (x * g j)‖ ^ 4) ^ 2) ≤
      (d : ℝ) * energy 4 T g := by
  let S (x : ZMod d) := ∑ j ∈ T, b j * ZMod.stdAddChar (x * g j)
  let B (x : ZMod d) (z : Fin 4 → ℕ) := weight b z * ZMod.stdAddChar (x * point g z)
  have cast (x : ZMod d) :
      ((↑((‖S x‖ ^ 4) ^ 2)) : ℂ) = ∑ z ∈ vec 4 T, ∑ w ∈ vec 4 T, B x z * conj (B x w) := by
    rw [← norm_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      show (S x) ^ 4 = ∑ z ∈ vec 4 T, B x z from expand 4 T g b x]
    simp only [map_sum, sum_mul, mul_sum]
    exact sum_comm
  have sw :
      (∑ x : ZMod d, (‖S x‖ ^ 4) ^ 2) =
      ‖∑ z ∈ vec 4 T, ∑ w ∈ vec 4 T, ∑ x : ZMod d, B x z * conj (B x w)‖ := by
    have tmp : (∑ z ∈ vec 4 T, ∑ w ∈ vec 4 T, ∑ x : ZMod d, B x z * conj (B x w)) =
        ∑ x : ZMod d, (↑((‖S x‖ ^ 4) ^ 2) : ℂ) := by
      simp_rw [cast]
      rw [sum_comm (s := univ)]
      exact sum_congr rfl fun z _ => sum_comm
    rw [tmp, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  rw [sw, energy, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
  rw [mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun w hw =>
    cross (point g z) (point g w) _ _ (weight_le hb hz) (weight_le hb hw))

private lemma grouped (U T : Finset ℕ) (f g : ℕ → ZMod d) (b : ℕ → ℂ)
    (hb : ∀ j ∈ T, ‖b j‖ ≤ 1) :
    (∑ z ∈ vec 2 U, ‖∑ j ∈ T, b j * ZMod.stdAddChar (point f z * g j)‖) ^ 8 ≤
      (U.card : ℝ) ^ 12 * (energy 2 U f * (d * energy 4 T g)) := by
  let S (x : ZMod d) := ‖∑ j ∈ T, b j * ZMod.stdAddChar (x * g j)‖
  have he : 0 ≤ energy 2 U f := by unfold energy; positivity
  have H : (∑ z ∈ vec 2 U, S (point f z) ^ 4) ^ 2 ≤ energy 2 U f * (d * energy 4 T g) :=
    (cs (vec 2 U) (point f) (fun x => S x ^ 4)).trans
      (mul_le_mul_of_nonneg_left (eighth T g b hb) he)
  rw [show 8 = 4 * 2 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) (fourth (vec 2 U) (fun z => S (point f z))) 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq ?_
  rw [vec, Fintype.card_piFinset_const, Nat.cast_pow]
  ring

end EnergyFourier

open EnergyFourier in
theorem bilinear_energy {d : ℕ} [NeZero d] (U T : Finset ℕ) (f g : ℕ → ZMod d)
    (c e : ℕ → ℂ) (hc : ∀ i ∈ U, ‖c i‖ ≤ 1) (he : ∀ j ∈ T, ‖e j‖ ≤ 1) :
    ‖∑ i ∈ U, ∑ j ∈ T, c i * e j * ZMod.stdAddChar (f i * g j)‖ ^ 16 ≤
      (U.card : ℝ) ^ 12 * (T.card : ℝ) ^ 8 * d * energy 2 U f * energy 4 T g := by
  obtain ⟨b, hb, h⟩ := first U T f g c e hc he
  rw [show 16 = 2 * 8 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 8).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (grouped U T f g b hb) (by positivity)).trans_eq ?_
  ring

end Slope
end
