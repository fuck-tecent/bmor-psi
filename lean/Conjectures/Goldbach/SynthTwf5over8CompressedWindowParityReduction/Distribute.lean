import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Frame
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.ZeroEstimates

/-!
The distribution stage for both signs. The argument to absorb logarithmic
savings adapts @gfhdhytghd, PortWangSieveSbbSameBandPairLowerPremise/BBFinal.lean
(Goldbach-Proofs, b2a343c18a578b18e8350e71caf5dbe8dd171e4b, Apache-2.0).
-/

open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (cost tagWeight liftSeed Bounded Length block_half block_cost mass)
open WangS1 (bin)
open WuChen.Mesh
open scoped Classical
noncomputable section
namespace Compressed
open BB.WinBlocks (Site)
open Wang2.Pack (Weight save)
open BB.WinCount (pool revenue Price volume)
variable {k n L : ℕ} {d z η ε : ℝ} {xs : List ℕ}

def ratio (L : ℕ) := (L:ℝ) / volume L

lemma volume_nn (L : ℕ) : 0 ≤ volume L :=
  sum_nonneg fun p _ => Real.log_natCast_nonneg p

lemma ratio_nn (L : ℕ) : 0 ≤ ratio L := div_nonneg (Nat.cast_nonneg _) (volume_nn L)

theorem ratio_bounds :
    ∀ᶠ L : ℕ in atTop, ratio L * volume L = L ∧ ratio L ≤ 2.00005 ∧ ratio L ≤ 3 := by
  filter_upwards [BB.WinCount.volume_lower (by norm_num : (0.499988:ℝ) < 1/2 - 1/100000),
    eventually_gt_atTop 0] with L hv hl
  have hp : 0 < (L:ℝ) := by exact_mod_cast hl
  have h : 0 < volume L := by linarith
  rw [ratio,div_mul_cancel₀ _ h.ne',div_le_iff₀ h,div_le_iff₀ h]
  exact ⟨rfl,by linarith,by linarith⟩

lemma small_saving (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L, Site k L → 3 * save (2^k) 2 ≤ ε * base L := by
  have hh := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (12/ε)
  filter_upwards [eventually_on_block hh] with k hk L h
  have ht : 12/ε ≤ Real.log L := hk L h.low
  have hn : 0 < (L:ℝ) := by exact_mod_cast h.pos
  have hp : 0 < Real.log L := lt_of_lt_of_le (by positivity) ht
  have hs : Real.log L ≤ Real.log ((2^k:ℕ):ℝ) := Real.log_le_log hn (Nat.cast_le.mpr h.high)
  have hb : ((2^k:ℕ):ℝ) ≤ 2*L := by exact_mod_cast h.low
  have ha : 6 ≤ ε * sing L * Real.log L := by
    have hv := mul_le_mul_of_nonneg_right (sing_half L)
      (mul_nonneg hε.le hp.le)
    linarith only [hv,(div_le_iff₀ hε).mp ht]
  have he : save (2^k) 2 ≤ 2*L / Real.log L ^ 2 :=
    div_le_div₀ (by positivity) hb (by positivity) (pow_le_pow_left₀ hp.le hs 2)
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [base]
  field_simp
  linarith only [ha]

def delta (k L : ℕ) (w : Weight) : ℝ :=
  ratio L * revenue L w - (L:ℝ) * Price k w

lemma delta_linear (k L : ℕ) (x y z : Weight) :
    delta k L (x+(y-z)) = delta k L x + (delta k L y - delta k L z) := by
  simp only [delta,revenue,divisorSum,Price,oddTotientMass,add_apply,sub_apply,add_div,sub_div,
    mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  ring

def oneLine (n L : ℕ) (xs : List ℕ) (η z d : ℝ) (t : Bool) (w : Weight) :=
  WuChen.Mesh.mark n L xs * (w * rosserArithmeticWeight (band η z L) ⌊(L:ℝ)^d⌋₊ t)

theorem Leaf.progression (a : Leaf n xs d z) (hη : 0 < η) (hz : η ≤ z)
    (t : Bool) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L, Site k L → ∀ w, Seed η L w →
      |delta k L (oneLine n L xs η z d t w)| ≤ ε * base L := by
  obtain ⟨J,hJ⟩ := a.ready hη hz t
  filter_upwards [hJ, BB.WinCount.theta_split Compressed.zerosOnLine BB.WinFirst.good J 2,
    BB.WinBlocks.dyadic.eventually r6_large, eventually_on_block ratio_bounds, small_saving hε]
    with k hf hs hh hr he L h w hw
  let D := ⌊(L:ℝ)^d⌋₊
  let P := band η z L
  let x := line true k n L D xs P t w
  let y := line false k n L D xs P t w
  obtain ⟨hx,hy,hy₁,hy₂,hy₃⟩ := hf L h w hw
  have hb := hs L h x y hx hy hy₁ hy₂
  have hu : Wang2.Pack.Unit L (x+y) := by
    intro m hm
    by_cases h' : x m = 0
    · exact hy m (fun h'' => hm (by rw [add_apply,h',h'',add_zero]))
    exact hx.unit m h'
  have hc : Wang2.Pack.Capped (2^k) 0.625 (x+y) := by
    intro m hm
    by_cases h' : x m = 0
    · exact hy₃ m (fun h'' => hm (by rw [add_apply,h',h'',add_zero]))
    exact hx.level m h'
  have : R6Large (2^k) := hh
  rw [BB.WinCount.pool_price h hu hc] at hb
  obtain ⟨hv,_,hr'⟩ := hr L h.low
  have eq : delta k L (oneLine n L xs η z d t w) =
      ratio L * (revenue L (x+y) - volume L * Price k (x+y)) := by
    rw [delta,oneLine,line_eq,mul_sub,← mul_assoc (ratio L) (volume L),hv]
  rw [eq,abs_mul,abs_of_nonneg (ratio_nn L)]
  exact (mul_le_mul hr' hb (abs_nonneg _) (by norm_num)).trans (he L h)

lemma Leaf.level (a : Leaf n xs d z) (h : Site k L) : leafLevel n L xs d ≤ 2^k := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast h.pos
  have hp : 0 < (L:ℝ) := by linarith
  refine le_trans ?_ h.high
  apply Nat.cast_le (α:=ℝ) |>.mp
  simp only [leafLevel,smallLevel,Nat.cast_mul]
  refine le_trans (mul_le_mul (Nat.floor_le (by positivity))
    (mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
      (by positivity) (by positivity)) (by positivity) (by positivity)) ?_
  rw [← Real.rpow_add hp,← Real.rpow_add hp]
  exact (Real.rpow_le_rpow_of_exponent_le hl (by linarith only [a.allows.1] :
    (xs.map (top n)).sum + (1/100000 + d) ≤ 1)).trans_eq (Real.rpow_one _)

theorem Leaf.lower_progression (a : Leaf n xs d z) (hη : 0 < η) (hz : η ≤ z)
    (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L, Site k L → ∀ x y, Seed η L x → Seed η L y →
      -delta k L (leafLower n L xs η z d x y) ≤ ε * base L := by
  have hp : 0 < ε/3 := by positivity
  filter_upwards [a.progression hη hz false hp,a.progression hη hz true hp]
    with k hl hu L h x y hx hy
  rw [leafLower,presievedLower,sub_mul,mul_add,mul_sub,delta_linear]
  have h₁ := (abs_le.mp (hl L h y hy)).1
  have h₂ := (abs_le.mp (hu L h x hx)).1
  have h₃ := (abs_le.mp (hu L h y hy)).2
  unfold oneLine at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

end Compressed
