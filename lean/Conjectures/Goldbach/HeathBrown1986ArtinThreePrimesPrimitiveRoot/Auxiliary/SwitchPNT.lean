import Mathlib

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/SwitchPNT.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# The ordinary prime-counting bound for the switching argument

This is the upper half of the prime number theorem in Mathlib, in the
form needed when the end of a prime interval is a real number.
The ratio estimate follows logtrusoul’s Dyadic2kLitP3starUpperSieveGrh.Proof2
at 8332c4292 (Apache-2.0).
-/

namespace HBFixedSieve
open Filter

lemma pnt_count_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1 + ε) * (x / Real.log x) := by
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < x / Real.log x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (zero_lt_one.trans hx) (Real.log_pos hx)
  have ht := (Asymptotics.isEquivalent_iff_tendsto_one
    (hpos.mono fun _ h => h.ne')).mp Nat.isEquivalent_primeCounting
  filter_upwards [hpos, ht.eventually (gt_mem_nhds (lt_add_of_pos_right 1 hε))] with x hx h
  exact ((div_lt_iff₀ hx).mp h).le

lemma pnt_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ (1 + ε) * x / Real.log x := by
  filter_upwards [pnt_count_upper hε] with x h
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
    ← mul_div_assoc] at h
  have he : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime =
      (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    exact and_congr_left fun hp => by have := hp.pos; omega
  rwa [he]

end HBFixedSieve
