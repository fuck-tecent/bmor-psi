import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.SmallCube
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.MomentControl
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.EnergyRaw
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.MomentCube
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Majorize
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ScheduleFinal

namespace GBDiag
open Finset GreenTao Filter
open scoped BigOperators

private theorem refined_average {D w₀ m : ℕ} (hD : 0 < D) (hu : (unitsOf (gtW w₀)).Nonempty)
    {C ε η : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    {w b : ℕ} {A N₁ N₂ : ℕ} (hT : 0 < T w₀ m) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hN : N₂ ≤ T w₀ m) (hA : ∀ d ∈ band D, A / d * N₁ ≤ N₂)
    (hη : (N₂ : ℝ) ≤ η * T w₀ m)
    (hb : ∀ x, |bal w b m x| ≤ C * majorX (gtW w) (level m) b x)
    (hMom : ∀ d ∈ band D, ∀ a ∈ unitsOf (gtW w₀), MomentBounds (Y w m) D A d N₁ N₂
      (H w m) (T w₀ m) (gtW w₀) a (majorX (gtW w) (level m) b) (majorT (gtW w₀) (level m) a) ε)
    {U : ℝ} (hcube : cubeAv D (Y w m) (gtW w₀) A N₁ N₂ (H w m) (bal w b m) ≤ U) :
    |raw D (Y w m) (gtW w₀) (level m) (T w₀ m) (H w m) (bal w b m)| ^ 8 ≤
      2 ^ 70 * C ^ 24 * (2 ^ 12 * U + C ^ 8 * (2 ^ 9 * ε + 6 * 2 ^ 21 * η)) := by
  rw [Even.pow_abs (by decide)]
  exact (raw_to_cube hD hu hT hN₁ hN₂ hN hA hη hε hC (bal_off w b m) hb hMom).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hcube (by positivity)) _) (by positivity))

namespace Parameter

private theorem choose_nat_index {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∃ n : ℕ, 2 ≤ n ∧ x / (n : ℝ) ≤ t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (x / t))
  have hn₁ := (le_max_left _ _).trans_lt hn
  have hn₂ := (le_max_right _ _).trans_lt hn
  have hp : 1 < n := by exact_mod_cast hn₁
  refine ⟨n, hp, (div_le_iff₀ (by linarith : 0 < (n:ℝ))).mpr ?_⟩
  rw [mul_comm]
  exact ((div_lt_iff₀ ht).mp hn₂).le

private theorem short_shift (A K W r : ℕ) (hK : 0 < K) (hW : 0 < W) (d : ℕ) :
    A / d * (r / (A * W * K)) ≤ r / (W * K) := by
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hW hK)).mpr
  calc
    _ ≤ A * (r / (A * W * K)) * (W * K) := by
      gcongr; exact Nat.div_le_self _ _
    _ = A * W * K * (r / (A * W * K)) := by ring
    _ ≤ r := Nat.mul_div_le _ _

private theorem short_size (K W r : ℕ) {t : ℝ} (ht : 1 / (K:ℝ) ≤ t) (hK : 0 < K) :
    r / (W * K) ≤ r / W ∧ ((r / (W * K) : ℕ):ℝ) ≤ t * ((r / W : ℕ):ℝ) := by
  rw [← Nat.div_div_eq_div_mul]
  refine ⟨Nat.div_le_self _ _, ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : (0:ℝ) < K)]
  exact_mod_cast Nat.div_mul_le_self (r / W) K

private noncomputable def loss (C : ℝ) : ℝ :=
  2 ^ 70 * C ^ 24 * (2 ^ 12 * 33 + C ^ 8 * (2 ^ 9 + 6 * 2 ^ 21))

set_option maxRecDepth 2500 in
theorem small_raw {ε : ℝ} (hε : 0 < ε) :
    ∃ B w₀ : ℕ, 0 < B ∧ ∀ᶠ w : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      ∀ b ∈ unitsOf (gtW w),
        |raw B (Y w m) (gtW w₀) (level m) (T w₀ m) (H w m) (bal w b m)| ≤ ε := by
  obtain ⟨C, hC, hbal⟩ := bal_majorX
  have hC' : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hl : 0 < loss C := by unfold loss; positivity
  let t := ε ^ 8 / loss C
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨U, _, hcube⟩ := small_cube
  obtain ⟨B, hB, hUB⟩ := choose_nat_index (t := t) ht U
  obtain ⟨K, hK, hK'⟩ := choose_nat_index (t := t) ht 1
  have hb : 0 < B := by omega
  have hk : 0 < K := by omega
  let A := Nat.factorial (2 * B)
  have ha : 0 < A := Nat.factorial_pos _
  have hd : ∀ d ∈ band B, d ∣ A := by
    intro d h
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp h
    exact Nat.dvd_factorial (hb.trans_le h₁) h₂.le
  obtain ⟨η,hη,hMom⟩ := moment_bounds hb ht
  obtain ⟨w₀,hw₀,hY⟩ := ((eventually_ge_atTop A).and hMom).exists
  have hw : 0 < gtW w₀ := TZPS.primorial_pos _
  have hpr : ∀ p : ℕ, p.Prime → w₀ < p → ¬p ∣ A :=
    fun p _ hp h => (not_le_of_gt hp) ((Nat.le_of_dvd ha h).trans hw₀)
  refine ⟨B,w₀,hb,?_⟩
  filter_upwards [eventually_ge_atTop w₀, hbal, hcube B (gtW w₀) A K hB hw ha hk hd t ht]
    with w hw' hb' hc
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.1 hY
  filter_upwards [hb', hc, level_decay hη, y_bounds w B hb,
    short_bounds w (A * gtW w₀) K B (Nat.mul_pos ha hw) hk hb,
    short_bounds w (gtW w₀) K B hw hk hb, eventually_ge_atTop Y₀, eventually_ge_atTop 1]
    with m hbm hcm hz hy hn₁ hn₂ hmY hm b hbu
  have hH : m ≤ H w m := (Nat.le_self_pow (by decide : 3 ≠ 0) m).trans hy.2.2.2
  have hh : Y₀ ≤ Y w m := hmY.trans (hy.1.trans (Nat.div_le_self _ _))
  obtain ⟨hn, he⟩ := short_size K (gtW w₀) (R m) hK' hk
  have hT : m ≤ T w₀ m := hn₂.1.trans hn
  have hc' := (hcm b hbu).trans (show 32 * t + U / (B:ℝ) ≤ 33 * t by linarith)
  have hu := Refine.units_nonempty hw
  have hmain := refined_average (w₀ := w₀) (m := m) hb hu ht.le hC'.le
    (hm.trans hT) (hm.trans hn₁.1) (hm.trans hn₂.1) hn
    (fun d _ => short_shift A K (gtW w₀) (R m) hk hw d) he (hbm b hbu)
    (fun d hdb a _ => hY₀ _ hh d hdb w A a b _ _ _ _ _ m hw' hpr (hd d hdb)
      hz.1 hm hH hn₁.1 hn₂.1 hT hz.2) hc'
  apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) hε.le
  refine hmain.trans (le_of_eq ?_)
  calc
    _ = loss C * t := by unfold loss; ring
    _ = ε ^ 8 := mul_div_cancel₀ _ hl.ne'

end Parameter
end GBDiag
