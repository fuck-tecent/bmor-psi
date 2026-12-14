import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxHigh
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxLowCert
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickBound
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickShortChoice
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickDefect
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickMid
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickLow

/- BrickAuxBrickFinish -/
section

/-! Assemble per-brick upper bounds for central and noncentral bricks. -/

open Finset Filter Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight save)
open scoped Classical
noncomputable section

namespace EXBrick

private lemma bill_add {r H L : ℕ} (b : Brick r) (w₁ w₂ : Weight) :
    b.bill H L (w₁ + w₂) = b.bill H L w₁ + b.bill H L w₂ := by
  simp only [Brick.bill, Wang2.Pack.assess, add_apply, add_mul, sum_add_distrib]

private lemma two_save_le {H : ℕ} (hlog : 2 ≤ Real.log H) :
    2 * save H 31 ≤ save H 30 := by
  have hl : 0 < Real.log H := by linarith
  have hp : 0 < (Real.log H) ^ 30 := pow_pos hl 30
  rw [save, save, pow_succ, ← div_div, mul_div_assoc', div_le_iff₀ hl]
  have h0 : 0 ≤ (H : ℝ) / (Real.log H) ^ 30 := div_nonneg (Nat.cast_nonneg H) hp.le
  nlinarith

private lemma brPrice_nonneg {k L : ℕ} (s : BB.Blocks.Site k L) : 0 ≤ brPrice L := by
  have hL : (1 : ℝ) < L := by
    have := s.big
    exact_mod_cast (show 1 < L by omega)
  exact div_nonneg (by linarith [WangSieve.sing_half L]) (Real.log_pos hL).le

theorem brick_ready (h : centralReady) : brickReady := by
  obtain ⟨J, hcent⟩ := h
  filter_upwards [hcent, low_cert, Brick.choose_short, Brick.defect_le,
    Brick.mid_bill J 31, Brick.low_bill 31, BB.Blocks.logs.eventually_ge_atTop 2]
    with k hcent hlow hshort hdef hmid hlb hlog L s r hr hr' b hb
  have hlog' : 2 ≤ Real.log ((2^k : ℕ) : ℝ) := hlog
  have hsave : 2 * save (2^k) 31 ≤ save (2^k) 30 := two_save_le hlog'
  have hterm : 0 ≤ brPrice L * ((b.points L).card : ℝ) :=
    mul_nonneg (brPrice_nonneg s) (Nat.cast_nonneg _)
  by_cases hc : b.Central (2^k) L
  · rw [ite_eq_left hc, add_zero]
    obtain ⟨i, hlo, hhi⟩ := hshort hr b hb
    obtain ⟨wh, wl, hcert, huh, hexp, hul, hsl, hcap⟩ :=
      hcent L s (r6Log (2^k) (b.lo i)) hlo hhi
    have hmi : BB.Pack.middle (2^k) (b.lo i) := ⟨by linarith, by linarith⟩
    have hbh := hmid L s hr hr' b hb hc i hmi wh huh hexp
    have hbl := hlb L s hr' b hb wl hul hsl hcap
    have hbill : |b.bill (2^k) L (wh + wl)| ≤ save (2^k) 30 := by
      rw [bill_add]
      exact (abs_add_le _ _).trans (by linarith)
    have hcand := Brick.candidates_bound s b hcert (hdef L s hr' b hb (wh + wl) hcert.tiny) 30 hbill
    linarith
  · rw [ite_eq_right hc]
    obtain ⟨w, hcert, hcap⟩ := hlow L s
    have hbw := hlb L s hr' b hb w hcert.unit hcert.tiny hcap
    have hsave0 : 0 ≤ save (2^k) 31 :=
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) 31)
    have hbill : |b.bill (2^k) L w| ≤ save (2^k) 30 := hbw.trans (by linarith)
    have hcand := Brick.candidates_bound s b hcert (hdef L s hr' b hb w hcert.tiny) 30 hbill
    linarith

end EXBrick
end

end
