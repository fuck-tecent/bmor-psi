import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.WideMid
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarComplete
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxHighReady

/-! Adapted under Apache-2.0 from @gfhdhytghd,
PortWangRefinedExcludedSemiprimeUpper/BrickAuxBrickFinish.lean, Goldbach-Proofs
b2a343c18a578b18e8350e71caf5dbe8dd171e4b. Instead of using the smallest
prime, select a specified coordinate in the middle range. -/

open Finset Filter Goldbach.Dyadic2k.HighModulus
open EXBrick (Brick val brPrice segment)
open BB.Blocks (Site)
open Wang2.Pack (Weight save)
open scoped Classical
noncomputable section
namespace Compressed.Switch
variable {k L r H i : ℕ}

open EXBrick.Brick.Wide (low_bill mid_bill defect_le)

private lemma bill_add (b : Brick r) (w₁ w₂ : Weight) :
    b.bill H L (w₁ + w₂) = b.bill H L w₁ + b.bill H L w₂ := by
  simp only [EXBrick.Brick.bill, Wang2.Pack.assess, add_apply, add_mul, sum_add_distrib]

lemma price_nn (L : ℕ) : 0 ≤ brPrice L :=
  div_nonneg (by linarith [WangSieve.sing_half L]) (Real.log_natCast_nonneg L)

def Medium (H : ℕ) (b : Brick r) : Prop :=
  ∃ i : Fin r, 0.08 ≤ r6Log H (b.lo i) ∧ r6Log H (b.lo i) ≤ 0.33334

theorem per_box (r a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L → ∀ b : Brick r, b.WideValid (2^k) →
    ∀ C : ℝ, (9 ≤ C ∨ (6.7771 ≤ C ∧ b.Central (2^k) L ∧ Medium (2^k) b)) →
    ((b.candidates L).card:ℝ) ≤ C * brPrice L * ((b.points L).card:ℝ) + save (2^k) a := by
  obtain ⟨J, hcent⟩ := EXBrick.High.ready EXBrick.Star.feasible
  filter_upwards [hcent, EXBrick.low_cert, defect_le, mid_bill r J (a+1),
    low_bill r (a+1), BB.Blocks.logs.eventually_ge_atTop 2]
    with k hcent hlow hdef hmid hlb hlog L s b hb C hC
  have hterm : 0 ≤ brPrice L := price_nn _
  rcases hC with hC|⟨hC,hc,i,hlo,hhi⟩
  · obtain ⟨w,hcert,hcap⟩ := hlow L s
    have hbw := hlb L s le_rfl b hb w hcert.unit hcert.tiny hcap
    have hbill := hbw.trans (BB.Blocks.save_mono (by linarith : 1 ≤ Real.log ((2^k:ℕ):ℝ))
      (Nat.le_succ a))
    have cand := EXBrick.Brick.candidates_bound s b hcert (hdef L s b hb w hcert.tiny) a hbill
    exact cand.trans (add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : (8.99:ℝ)+0.0001 ≤ C) hterm)
      (Nat.cast_nonneg _)) _)
  obtain ⟨wh,wl,hcert,huh,hexp,hul,hsl,hcap⟩ := hcent L s (r6Log (2^k) (b.lo i)) hlo hhi
  have hmi : BB.Pack.middle (2^k) (b.lo i) := ⟨by linarith,by linarith⟩
  have hbh := hmid L s b hb hc i hmi wh huh hexp
  have hbl := hlb L s le_rfl b hb wl hul hsl hcap
  have hbill : |b.bill (2^k) L (wh+wl)| ≤ save (2^k) a := by
    rw [bill_add]
    exact (abs_add_le ..).trans ((add_le_add hbh hbl).trans (BB.Blocks.save_join hlog a))
  have cand := EXBrick.Brick.candidates_bound s b hcert
    (hdef L s b hb (wh+wl) hcert.tiny) a hbill
  exact cand.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : (6.777:ℝ)+0.0001 ≤ C) hterm)
    (Nat.cast_nonneg _)) _)

end Compressed.Switch
