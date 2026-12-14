import Conjectures.Goldbach.HeathBrown1986Tau3Ap21over41.HBFreq
import Conjectures.Goldbach.HeathBrown1986Tau3Ap21over41.HBProduct

/-!
For the second moment in Heath-Brown, *The divisor function d₃(n) in arithmetic
progressions*, Acta Arith. 47 (1986), §6, (6.1)–(6.4), we interchange the two
denominators after expanding the square. This gives the exact second moment of
a product distribution to which the elementary divisor bound applies.
https://matwbn.icm.edu.pl/ksiazki/aa/aa47/aa4713.pdf
-/

noncomputable section
open Finset
namespace Dwork.Tau
open Recip

section Distribution

variable {ι κ G : Type*} [Fintype G] [DecidableEq G]

private def distribution (s : Finset ι) (j : Finset κ) (L : ι → ℝ) (f : ι → κ → G)
    (k : G) : ℝ :=
  ∑ t ∈ s, ∑ x ∈ j, if f t x = k then L t else 0

private lemma against (s : Finset ι) (j : Finset κ) (L : ι → ℝ) (f : ι → κ → G)
    (g : G → ℝ) :
    ∑ k : G, distribution s j L f k * g k =
      ∑ t ∈ s, ∑ x ∈ j, L t * g (f t x) := by
  simp only [distribution, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  simp

private lemma mass (s : Finset ι) (j : Finset κ) (L : ι → ℝ) (f : ι → κ → G) :
    ∑ k : G, distribution s j L f k = (∑ t ∈ s, L t) * j.card := by
  simpa only [mul_one, sum_const, nsmul_eq_mul, sum_mul, mul_comm (j.card : ℝ)]
    using against s j L f (fun _ => 1)

private lemma energy (s : Finset ι) (j : Finset κ) (L : ι → ℝ) (f : ι → κ → G) :
    ∑ k : G, (distribution s j L f k)^2 =
      ∑ t ∈ s, ∑ r ∈ s, ∑ x ∈ j, ∑ y ∈ j,
        if f r y = f t x then L t * L r else 0 := by
  simp only [sq]
  rw [against]
  simp only [distribution, mul_sum, mul_ite, mul_zero]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]

end Distribution

variable {q a v V w W : ℕ}

private lemma freq_cross {x y : ℕ} (ha : a.Coprime q)
    (hx : x.Coprime q) (hy : y.Coprime q) (t r : ZMod q) :
    freq a t x = freq a r y ↔ t * (y : ZMod q) = r * (x : ZMod q) := by
  have hxy := ((ZMod.isUnit_iff_coprime _ _).mpr hx).mul
    ((ZMod.isUnit_iff_coprime _ _).mpr hy)
  have ht : freq a t x * (x * (y : ZMod q)) = a * (t * y) := by
    unfold freq
    rw [mul_assoc, ← mul_assoc (x : ZMod q)⁻¹, mul_comm _ (x : ZMod q),
      ZMod.coe_mul_inv_eq_one _ hx, one_mul, mul_assoc]
  have hr : freq a r y * (x * (y : ZMod q)) = a * (r * x) := by
    unfold freq
    rw [mul_comm (x : ZMod q), mul_assoc, ← mul_assoc (y : ZMod q)⁻¹,
      mul_comm _ (y : ZMod q), ZMod.coe_mul_inv_eq_one _ hy, one_mul, mul_assoc]
  rw [← hxy.mul_left_inj, ht, hr, ((ZMod.isUnit_iff_coprime _ _).mpr ha).mul_right_inj]

variable [NeZero q]

/-- Multiplicative convolution with the same nonnegative Fourier weights. -/
private def prodMass (v V w W : ℕ) (k : ZMod q) : ℝ :=
  ∑ t ∈ (univ : Finset (ZMod q)).erase 0, ∑ y ∈ units q v V,
    if t * (y : ZMod q) = k then ‖coef (Ioc w W) t‖ else 0

private lemma same_energy (ha : a.Coprime q) :
    (∑ k : ZMod q, (freqMass a v V w W k)^2) =
      ∑ k : ZMod q, (prodMass v V w W k)^2 := by
  let s := (univ : Finset (ZMod q)).erase 0
  let j := units q v V
  let L := fun t : ZMod q => ‖coef (Ioc w W) t‖
  change (∑ k : ZMod q, (distribution s j L (freq a) k)^2) =
    ∑ k : ZMod q, (distribution s j L (fun t x => t * x) k)^2
  rw [energy, energy]
  refine sum_congr rfl fun t _ => sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  simp only [freq_cross ha (mem_units.mp hx).2 (mem_units.mp hy).2]

private lemma mass_le (v V w W : ℕ) (f : ZMod q → ℕ → ZMod q) {B : ℝ} (hB : 0 ≤ B)
    (hL : (∑ t ∈ (univ : Finset (ZMod q)).erase 0, ‖coef (Ioc w W) t‖) ≤ B) :
    (∑ k : ZMod q, distribution ((univ : Finset (ZMod q)).erase 0)
        (units q v V) (fun t => ‖coef (Ioc w W) t‖) f k) ≤ B * V := by
  rw [mass]
  exact mul_le_mul hL (by exact_mod_cast units_card_le q v V) (by positivity) hB

private lemma energy_le (ha : a.Coprime q) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hL : (∑ t ∈ (univ : Finset (ZMod q)).erase 0, ‖coef (Ioc w W) t‖) ≤ B)
    (hP : ∀ r : ZMod q, prodMass v V w W r ≤ D) :
    (∑ k : ZMod q, (freqMass a v V w W k)^2) ≤ (B * V) * D := by
  rw [same_energy ha]
  calc
    _ ≤ ∑ k : ZMod q, prodMass v V w W k * D := by
      refine sum_le_sum fun k _ => ?_
      rw [sq]
      apply mul_le_mul_of_nonneg_left (hP k)
      unfold prodMass
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg (norm_nonneg _) le_rfl
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (mass_le (q := q) v V w W (fun t y => t * (y : ZMod q)) hB hL) hD

/-- Quotient frequencies have the desired first and second moments even when
the modulus is composite or the long interval exceeds the modulus. -/
theorem weighted_moments (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X q v V w W a : ℕ, ∀ [NeZero q],
      2 ≤ X → 2 ≤ q → q ≤ X → v < V → V ≤ X → V ≤ W → a.Coprime q →
      (∑ k : ZMod q, freqMass a v V w W k) ≤ C * (X:ℝ)^η * q * V ∧
      (∑ k : ZMod q, (freqMass a v V w W k)^2) ≤ C * (X:ℝ)^η * q * V * W := by
  obtain ⟨M, hM, ht⟩ := total_bound (η / 2) (by positivity)
  obtain ⟨P, hP, hp⟩ := product_bound (η / 2) (by positivity)
  have hM₀ := zero_le_one.trans hM
  have hP₀ := zero_le_one.trans hP
  have hm : M ≤ 2*M*P := by nlinarith
  refine ⟨2*M*P, hM.trans hm, ?_⟩
  intro X q v V w W a _ hX hq hqX hv hVX hVW ha
  have hL := ht X q w W hX hq hqX
  constructor
  · refine (mass_le (q := q) v V w W (freq a) (by positivity) hL).trans ?_
    have hpow : (X:ℝ)^(η/2) ≤ (X:ℝ)^η :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by linarith)
    gcongr
  · have hD : ∀ r : ZMod q, prodMass v V w W r ≤ P * (X:ℝ)^(η/2) * (2 * (W:ℝ)) := by
      intro r
      refine (hp X q v V w W hX hqX hv hVX r).trans ?_
      have hV' : (V:ℝ) ≤ W := by exact_mod_cast hVW
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine (energy_le ha (by positivity) (by positivity) hL hD).trans_eq ?_
    have hXX : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
    have he : (X:ℝ)^η = (X:ℝ)^(η/2) * (X:ℝ)^(η/2) := by
      rw [← Real.rpow_add hXX, add_halves]
    rw [he]
    ring

end Dwork.Tau
