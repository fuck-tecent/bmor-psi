import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuWangProducts
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveLayers

/-!
SPDX-License-Identifier: Apache-2.0

A Rosser coefficient has alternating contributions indexed by the
number of prime factors. This decomposition holds after convolution
with both the small-prime seed and the digits of a fixed path.
Adapted from Goldbach-Proofs, PortWangSieveS2SecondCutoffBaseLower/Weights.lean
and PortWangSieveS1BaseCountLowerPremise/SieveLayers.lean at revision
acd786e73c02e7cfeba4e7cda998230a839c7413.
-/

noncomputable section
namespace WuChen.Mesh
open Finset Dyadic2k.RI WangS4.Pack Goldbach.Dyadic2k.HighModulus
open WangSieve (band band_info band_mem Seed smallLevel)
open WangS1.Split (tagWeight)
open scoped Classical
open private Dyadic2k.RI.rosser_weight_eq_sum_ranks from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveLayers

variable {k N r R D n : ℕ} {P : Finset ℕ} {η z d : ℝ} {t : Bool} {xs : List ℕ}
    {seed : ArithmeticFunction ℝ}

/-- The degree contribution with the sign still removed. -/
def rankPiece (w : ArithmeticFunction ℂ) (P : Finset ℕ) (r D : ℕ) (t : Bool) (m : ℕ) : ℝ :=
  (∑ i ∈ m.divisors, w i * rosserDegreeCount P r D t (m/i)).re

theorem rank_weighted (f : Frame k D P)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R)
    (hp : ∀ p ∈ P, ((2^k:ℕ):ℝ)^η ≤ p) (t : Bool) (seed : ArithmeticFunction ℝ)
    (m : ℕ) :
    (seed * rosserArithmeticWeight P D t) m =
      ∑ r : Fin (R+1), (-1:ℝ)^r.val *
        rankPiece (liftSeed seed) P r.val D t m := by
  have he (j : ℕ) : rosserArithmeticWeight P D t j =
      ∑ r : Fin (R+1), (-1:ℝ)^r.val * (rosserDegreeCount P r.val D t j).re :=
    Dyadic2k.RI.rosser_weight_eq_sum_ranks hη (f.level₂.trans f.level_cap)
      f.level_cap hR P t (fun p hm => ⟨f.prime p hm, hp p hm⟩) j
  rw [convolution_apply]
  simp_rw [he, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simp only [rankPiece, Complex.re_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show liftSeed seed i = (seed i : ℂ) from rfl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem rank_series {A : (Fin r → ℝ) → Prop} (f : Frame k D P) (hk : 0 < k)
    (hr : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (ha : ∀ j ∈ boxProfiles P (2^k) r D t, A (fun i => tagWeight k (j i))) :
    Series k r A (rosserDegreeCount P r D t) := by
  have he : rosserDegreeCount P r D t =
      fun j => ∑ v ∈ boxProfiles P (2^k) r D t, rosserBoxCount P v D t j :=
    funext fun j => rosser_group_by_bins P (2^k) r D j t f.cap'
  rw [he]
  exact series_of_boxes f hk f.level₂ f.level_cap hr (Finset.Subset.refl _) ha

theorem rank_seed_length (hu : N ≤ 2^k) (hs : Seed η N seed) :
    Length k (1/100000) (liftSeed seed) := by
  intro j hj
  have he : j ≤ smallLevel N := le_of_not_gt fun h => hj (by
    simp [liftSeed, hs.support j (fun hw => h.not_ge hw.2)])
  exact (Nat.cast_le.mpr he).trans
    ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(1/100000:ℝ))).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))

theorem rank_frame (hN : 2 ≤ N) (hu : N ≤ 2^k) (hz : z ≤ 9/100)
    (hd : d ≤ 1) (hD : 2 ≤ ⌊(N:ℝ)^d⌋₊) : Frame k ⌊(N:ℝ)^d⌋₊ (band η z N) := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hs {x : ℝ} (h : x ≤ 1) : (N:ℝ)^x ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le h1 h).trans_eq (Real.rpow_one _)
  have hdn : ⌊(N:ℝ)^d⌋₊ ≤ N := Nat.floor_le_of_le (hs hd)
  refine ⟨hD, hdn.trans hu, fun _ h => (band_info h).1, fun _ h => (band_info h).2, ?_, ?_⟩
  · intro p hp
    exact (band_mem.mp hp).2.2.2.2.trans ((Real.rpow_le_rpow_of_exponent_le h1 hz).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))
  intro p hp
  exact (Nat.cast_le (α := ℝ) |>.mp
    ((band_mem.mp hp).2.2.2.2.trans (hs (hz.trans (by norm_num))))).trans hu

end WuChen.Mesh
end
