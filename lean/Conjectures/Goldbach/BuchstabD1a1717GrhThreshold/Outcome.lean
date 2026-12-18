import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Tiling
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Charge
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.Wide
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickFinish
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxTileFinal

/- 
SPDX-License-Identifier: Apache-2.0
Adapted from gfhdhytghd and contributors, Goldbach-Proofs
PortWangRefinedExcludedSemiprimeUpper/Outcome.lean at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b.
The factor exponent is 717/1000. The dyadic sides now run from
0.415 through 0.585 to include the enlarged strip.
-/

/- Outcome -/
section

/-! Combine the interior and endpoint estimates with the logarithmic mass.
This specializes the brick and shell arguments from BrickFinish and TileFinal
of PortWangRefinedOccupationAsymptoticUpperPremise to two balanced primes. -/
open Filter EXBrick
open Wang2.Pack (save)
open scoped Classical
open private EXBrick.bill_add EXBrick.two_save_le EXBrick.brPrice_nonneg from
  Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickFinish
open private EXBrick.tendsto_clog_two from Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxTileFinal

namespace Wedge717
theorem priced (h : ∀ J : ℕ, HighBill J 31) :
    ∀ᶠ k : ℕ in atTop, ∀ L, BB.Blocks.Site k L → PerBrick k L := by
  obtain ⟨J, _, hcent⟩ := EX.wide_ready
  filter_upwards [hcent, low_cert, Brick.defect_le,
    h J, Brick.low_bill 31, BB.Blocks.logs.eventually_ge_atTop 2]
    with k hcent hlow hdef hmid hlb hlog L s b hb hbal
  have hr : 2 ≤ 11 := by decide
  have hlog' : 2 ≤ Real.log ((2^k : ℕ) : ℝ) := hlog
  have hsave : 2 * save (2^k) 31 ≤ save (2^k) 30 := EXBrick.two_save_le hlog'
  have hterm : 0 ≤ brPrice L * ((b.points L).card : ℝ) :=
    mul_nonneg (EXBrick.brPrice_nonneg s) (Nat.cast_nonneg _)
  by_cases hc : Inner b (2^k) L
  · rw [ite_eq_left hc, add_zero]
    obtain ⟨wh, wl, hcert, huh, hul, hsl, hcap⟩ := hcent L s
    have hbh := hmid L s b hb hbal hc wh huh
    have hbl := hlb L s hr b hb wl hul hsl hcap
    have hbill : |b.bill (2^k) L (wh + wl)| ≤ save (2^k) 30 := by
      rw [EXBrick.bill_add]
      exact (abs_add_le _ _).trans (by linarith)
    have hcand := Brick.candidates_bound s b hcert (hdef L s hr b hb (wh + wl) hcert.tiny) 30 hbill
    linarith
  · rw [ite_eq_right hc]
    obtain ⟨w, hcert, hcap⟩ := hlow L s
    have hbw := hlb L s hr b hb w hcert.unit hcert.tiny hcap
    have hsave0 : 0 ≤ save (2^k) 31 :=
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) 31)
    have hbill : |b.bill (2^k) L w| ≤ save (2^k) 30 := hbw.trans (by linarith)
    have hcand := Brick.candidates_bound s b hcert (hdef L s hr b hb w hcert.tiny) 30 hbill
    linarith

theorem result (h : ∀ J : ℕ, HighBill J 31) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, Even L →
      ((excluded L).card:ℝ) / WangSieve.H L ≤ 6.78273257 * Real.log (1/β) + ε := by
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨n, hch, hsh, hret⟩ :=
    ((charge_bound he3).and ((excluded_le he3).and (kept_bound (priced h)))).exists
  filter_upwards [hch, hsh, Tile.site_clog, EXBrick.tendsto_clog_two.eventually hret,
    EXBrick.tendsto_clog_two.eventually (Tile.indices_error (show 2 ≤ 11 by decide) he3)]
    with L hch hsh hsite hret herr hev
  have hs := hsite hev
  have hL : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by have := hs.big; omega)
  have hH : 0 < WangSieve.H L :=
    div_pos (mul_pos (by linarith [WangSieve.sing_half L]) (zero_lt_one.trans hL))
      (pow_pos (Real.log_pos hL) 2)
  rw [div_le_iff₀ hH]
  linarith [hret L hs, herr L hs, (div_le_iff₀ hH).mp hch]

end Wedge717

end
