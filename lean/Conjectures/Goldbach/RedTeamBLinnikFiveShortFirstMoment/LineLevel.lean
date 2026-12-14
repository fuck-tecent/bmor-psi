import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.LineDefs
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.SievePair

/-!
Adapted from the Goldbach project authors' BlueLinnikSubpowerTripleVariance
modules SievePair (ShiftSelLevel) and CycleTransferLow. The slightly smaller
exponent leaves room for the fixed modulus in the square of the level.
-/

noncomputable section
namespace Five.Line
open Filter GBLin.Fiber GBLin.ShiftSel

def level (N : ℕ) : ℕ := ⌊(N:ℝ)^(0.285695:ℝ)⌋₊

theorem level_tendsto : Tendsto level atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.285695)).comp tendsto_natCast_atTop_atTop)

private theorem log_floor_lower {x : ℝ} (hx : 1 ≤ x) :
    Real.log x - 1 ≤ Real.log (⌊x⌋₊ : ℝ) := by
  have hf : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.floor_pos.mpr hx)
  have hp : x ≤ 2*(⌊x⌋₊:ℝ) := by linarith only [hf, Nat.lt_floor_add_one x]
  have hl := Real.log_le_log (zero_lt_one.trans_le hx) hp
  rw [Real.log_mul (by norm_num) (by positivity)] at hl
  linarith only [hl, Real.log_two_lt_d9]

theorem level_good {u : ℝ → ℝ} (h01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (h1 : ∀ x : ℝ, 0 ≤ x → x ≤ (0.28568:ℝ)/0.2857 → u x = 1) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, let R := level N
      (N:ℝ)^(0.28:ℝ) ≤ R ∧ R ≤ N ∧ R ≤ cutoffR N ∧
      (R:ℝ)^2*M ≤ (N:ℝ)^(0.5714:ℝ) ∧ 0.28566*Real.log N ≤ G u R 2 ∧
      G u R 2 ≤ G u R 1 ∧ 1 ≤ G u R 2 := by
  obtain ⟨C,hC,harm⟩ := TZPS.sqfHarmonic_approx (W := 1) le_rfl
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.00001)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, level_tendsto.eventually_ge_atTop 2,
    hpow.eventually_ge_atTop M, hlog.eventually_ge_atTop (100000*(C+2))]
    with N hN hR hm hl
  change (M:ℝ) ≤ (N:ℝ)^(0.00001:ℝ) at hm
  change 100000*(C+2) ≤ Real.log N at hl
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hr : (1:ℝ) < level N := by exact_mod_cast hR
  have h₁ := log_floor_lower (Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 0.285695))
  rw [Real.log_rpow (by positivity)] at h₁
  change (0.285695:ℝ)*Real.log N - 1 ≤ Real.log (level N) at h₁
  have hlo : (N:ℝ)^(0.28:ℝ) ≤ level N := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow (by positivity)]
    linarith only [hl,hC,h₁]
  have hu : (level N:ℝ) ≤ (N:ℝ)^(0.285695:ℝ) := Nat.floor_le (by positivity)
  have hn' : level N ≤ N := Nat.cast_le (α:=ℝ) |>.mp
    (hu.trans (Real.rpow_le_self_of_one_le hn (by norm_num)))
  have hcut : level N ≤ cutoffR N :=
    Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hn (by norm_num :
      (0.285695:ℝ) ≤ 0.2857))
  have hs : (level N:ℝ)^2*M ≤ (N:ℝ)^(0.5714:ℝ) := by
    refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2)
      hm (Nat.cast_nonneg M) (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add (by positivity)]
    norm_num
  have hx := Real.one_le_rpow hr.le (by norm_num : (0:ℝ) ≤ (0.28568:ℝ)/0.2857)
  have h₂ := log_floor_lower hx
  rw [Real.log_rpow (by positivity)] at h₂
  have h₃ := (abs_le.mp (harm _ (Nat.floor_pos.mpr hx))).1
  rw [Nat.totient_one, Nat.cast_one, div_one, one_mul] at h₃
  have h₄ := sqfHarmonic_le_G (by norm_num : (0.28568:ℝ)/0.2857 ≤ 1) h1 hR
  have hb : 0.28566*Real.log N ≤ G u (level N) 2 := by
    linarith only [h₁,h₂,h₃,h₄,hC,hl]
  exact ⟨hlo,hn',hcut,hs,hb,G_two_le_one h01 _, le_trans (by linarith only [hl,hC]) hb⟩

end Five.Line
