import Conjectures.Goldbach.F2tAllSignPatternsEquidist.Part17aPolyStratificationAndCounting
import Conjectures.Goldbach.F2tAllSignPatternsEquidist.SieveTail

namespace GoldbachF2SignSieve

open Finset Polynomial Char2Chowla.Part17a
open scoped Classical

theorem prime_degree_weight {j : ℕ} (hj : 1 ≤ j) :
    j * (monicIrredFinset j).card ≤ 2 ^ j := by
  rw [← sum_divisors_mul_I2_eq_pow hj]
  exact Finset.single_le_sum (f := fun t => t * I2 t) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self j (by omega))

theorem smooth_degree_sum (R : ℕ) :
    ∑ P ∈ smoothPrimes R, P.natDegree ≤ 2 ^ (R + 1) :=
  smallPrimes_degree_sum monicIrredFinset (fun _ _ hp => (mem_monicIrredFinset.mp hp).2)
    (fun _ hj => prime_degree_weight hj) R

theorem smooth_square_degree {d R : ℕ} (hcut : 32 * 2 ^ R ≤ d) {s : Finset A}
    (hs : s ⊆ smoothPrimes R) :
    6 * (∏ P ∈ s, P ^ 2).natDegree ≤ d :=
  small_modulus_degree monicIrredFinset (fun _ _ hp => (mem_monicIrredFinset.mp hp).2)
    (fun _ hj => prime_degree_weight hj) hcut hs

theorem largeSquareBad_density_ap {k d : ℕ} (h : Fin k → A)
    (hdeg : ∀ i, (h i).natDegree < d) (R : ℕ) :
    ((largeSquareBad h R (d := d)).card : ℝ) / 2 ^ d ≤ (k : ℝ) * (1 / 2 : ℝ) ^ R := by
  let : (j : ℕ) → Fintype (MonicDeg j) := Char2Chowla.Part5.instFintypeMonicDeg
  apply largeSquareBad_density h hdeg Char2Chowla.Part16.card_monic_deg_zmod2 _ R
  intro i j hj p
  have hpdeg : (p.1 ^ 2).natDegree = 2 * j := by rw [Polynomial.natDegree_pow, p.2.2]
  rw [card_shift_dvd (h i) (hdeg i) (p.1 ^ 2)]
  have hc := card_monicDeg_dvd d (p.1 ^ 2) (p.2.1.pow 2)
  simpa only [dvdFinset, hpdeg, ite_eq_left hj] using hc

theorem abs_smooth_sift_error {k d : ℕ} (h : Fin k → A) (I : Finset (Fin k))
    (hdeg : ∀ i, (h i).natDegree < d) (R : ℕ)
    (w : MonicDeg d → ℝ) (hw : ∀ F, |w F| ≤ 1) :
    |(∑ F : MonicDeg d, if ∀ i ∈ I, ∀ p ∈ smoothPrimes R, ¬p ^ 2 ∣ F.1 + h i then w F else 0) -
      (∑ F : MonicDeg d, if ∀ i ∈ I, Squarefree (F.1 + h i) then w F else 0)| / 2 ^ d ≤
      (k : ℝ) * (1 / 2 : ℝ) ^ R := by
  refine (div_le_div_of_nonneg_right (abs_sift_sub_squarefree_le h I (smoothPrimes R)
    (fun _ => mem_smoothPrimes) (fun _ hp => monic_of_ne_zero hp.ne_zero) w hw)
    (by positivity)).trans (largeSquareBad_density_ap h hdeg R)

end GoldbachF2SignSieve
