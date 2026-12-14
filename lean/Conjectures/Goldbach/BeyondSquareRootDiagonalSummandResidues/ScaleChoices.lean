import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ScaleBase

namespace GBDiag.Parameter
open Finset Filter GreenTao
noncomputable section

def width (B K : ℕ) := 4 * B ^ 6 * K
def frac (B K : ℕ) : ℝ := 1 / (width B K : ℝ)
def window (B K L H : ℕ) : ℕ := ⌊frac B K * (H : ℝ) / L⌋₊

theorem width_pos {B K : ℕ} (hB : 0 < B) (hK : 0 < K) : 0 < width B K := by
  unfold width; positivity

theorem frac_bounds {B K : ℕ} (hB : 0 < B) (hK : 0 < K) :
    0 < frac B K ∧ frac B K ≤ 1 := by
  have hp : (1:ℝ) ≤ width B K := by exact_mod_cast width_pos hB hK
  unfold frac
  exact ⟨by positivity, (div_le_iff₀ (by linarith : 0 < (width B K:ℝ))).mpr (by rw [one_mul]; exact hp)⟩

theorem window_le {B K L : ℕ} (hB : 0 < B) (hK : 0 < K) (hL : 0 < L) (H : ℕ) :
    width B K * (L * window B K L H) ≤ H := by
  have hD : (0 : ℝ) < width B K := by exact_mod_cast width_pos hB hK
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hh := (le_div_iff₀ hL').mp
    (Nat.floor_le (show 0 ≤ frac B K * H / L by unfold frac; positivity))
  change ((window B K L H : ℝ) * L) ≤ 1 / (width B K : ℝ) * H at hh
  rw [one_div, inv_mul_eq_div] at hh
  have hd := (le_div_iff₀ hD).mp hh
  have hh' : (width B K:ℝ) * (L * (window B K L H:ℝ)) ≤ H := by
    convert hd using 1
    ring
  exact_mod_cast hh'

theorem window_bounds (w : ℕ) {B K L : ℕ} (hB : 0 < B) (hK : 0 < K) (hL : 0 < L) :
    ∀ᶠ m : ℕ in atTop, m ≤ window B K L (H w m) ∧ window B K L (H w m) ≤ m ^ 6 := by
  filter_upwards [h_lower w (width B K * L), eventually_ge_atTop 2] with m h hm
  have hD : (0 : ℝ) < width B K := by exact_mod_cast width_pos hB hK
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  constructor
  · apply Nat.le_floor
    unfold frac
    rw [le_div_iff₀ hL', one_div, inv_mul_eq_div, le_div_iff₀ hD]
    have h₁ : m * L * width B K ≤ H w m := by
      calc
        _ = width B K * L * m := by ring
        _ ≤ width B K * L * m ^ 4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
        _ ≤ _ := h
    exact_mod_cast h₁
  · calc
      _ ≤ L * window B K L (H w m) := Nat.le_mul_of_pos_left _ hL
      _ ≤ width B K * (L * window B K L (H w m)) :=
        Nat.le_mul_of_pos_left _ (width_pos hB hK)
      _ ≤ H w m := window_le hB hK hL _
      _ ≤ 2 * m ^ 5 := Nat.div_le_self _ _
      _ ≤ m * m ^ 5 := Nat.mul_le_mul_right _ hm
      _ = _ := (pow_succ' m 5).symm

theorem choose_scales (w : ℕ) {B C K L : ℕ}
    (hB : 0 < B) (hC : 0 < C) (hK : 0 < K) (hL : 0 < L)
    (hdiv : ∀ d : ℕ, 0 < d → d ≤ C * B * B ^ 2 → d ∣ L) :
    ∀ᶠ m : ℕ in atTop, ∀ V : ℕ, Y w m ≤ 2 * B * V → V ≤ 2 * Y w m →
      Schedule.Scales B (H w m) V C (R m / (C * K)) (window B K L (H w m)) L m := by
  filter_upwards [eventually_ge_atTop 1, y_bounds w B hB,
    short_bounds w C K B hC hK hB, scale_error w B (C*K) (by positivity)]
    with m hm hy hshort herr
  intro V hV hV'
  have hr := ry w m hm hy.2.2.2
  have hn : C * (R m / (C * K)) ≤ R m :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right C hK)).trans (Nat.mul_div_le _ _)
  have hw := window_le hB hK hL (H w m)
  refine ⟨?_, ?_, ?_, herr, (Nat.le_mul_of_pos_left _ (width_pos hB hK)).trans hw, hdiv⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hV')).trans hshort.2.2.1
  · calc
      _ = 4 * V * (C * (R m / (C * K))) := by ring
      _ ≤ 4 * (2 * Y w m) * R m := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hV') hn
      _ = 8 * (Y w m * R m) := by ring
      _ ≤ 8 * (4 * H w m) := Nat.mul_le_mul_left _ hr.2
      _ ≤ 100 * H w m := by omega
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 * B * K by positivity)
    calc
      _ = width B K * (L * window B K L (H w m)) := by unfold width; ring
      _ ≤ H w m := hw
      _ ≤ Y w m * R m := hr.1
      _ ≤ (2 * B * V) * (2 * (C * K) * (R m / (C * K))) :=
        Nat.mul_le_mul hV hshort.2.2.2
      _ = _ := by ring

end
end GBDiag.Parameter
