import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RowSum

namespace GBDiag.Row

noncomputable section
open Finset GreenTao Filter
open scoped BigOperators

def cost (w m : ℕ) (η : ℝ) : ℝ :=
  10 ^ 6 * (H w m : ℝ) ^ 3 * (η + Real.sqrt η) +
    10 ^ 6 * (X m : ℝ) * (R m : ℝ) ^ 2

theorem choose_tolerance {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ 24 * 10 ^ 6 * (η + Real.sqrt η) ≤ ε / 2 := by
  let t : ℝ := min 1 (ε / (96 * 10 ^ 6))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := min_le_left _ _
  have ht'' : t ≤ ε / (96 * 10 ^ 6) := min_le_right _ _
  refine ⟨t ^ 2, by positivity, ?_⟩
  rw [Real.sqrt_sq ht.le]
  have hh : t ^ 2 ≤ t := by
    rw [sq]
    exact mul_le_of_le_one_right ht.le ht'
  linarith

theorem scales {m w : ℕ} (hm : 2 ≤ m) (hw : gtW w ≤ m) :
    2 ≤ R m ∧ gtW w ≤ R m ∧ R m ≤ H w m := by
  have hmr : m ≤ R m := Nat.le_self_pow (by decide : 3 ≠ 0) m
  refine ⟨hm.trans hmr, hw.trans hmr, ?_⟩
  have hw' : 0 < gtW w := TZPS.primorial_pos w
  apply (Nat.le_div_iff_mul_le hw').mpr
  calc
    R m * gtW w ≤ R m * m ^ 2 :=
      Nat.mul_le_mul_left _ (hw.trans (Nat.le_self_pow (by decide) m))
    _ = X m := by rw [R, ← pow_add]; rfl
    _ ≤ _ := by omega

theorem cost_bound {ε η : ℝ} {w m : ℕ} (hη : 0 < η)
    (he : 24 * 10 ^ 6 * (η + Real.sqrt η) ≤ ε / 2)
    (hlarge : 3 * (gtW w : ℝ) ^ 3 * 10 ^ 6 ≤ ε / 2 * (m : ℝ) ^ 4) :
    3 * (gtW w : ℝ) ^ 3 * cost w m η ≤ ε * (X m : ℝ) ^ 3 := by
  have hh : (gtW w : ℝ) * (H w m : ℝ) ≤ 2 * (X m : ℝ) := by
    exact_mod_cast Nat.mul_div_le (2 * X m) (gtW w)
  have hmain : 3 * (gtW w : ℝ) ^ 3 * (10 ^ 6 * (H w m : ℝ) ^ 3 *
      (η + Real.sqrt η)) ≤ ε / 2 * (X m : ℝ) ^ 3 := by
    calc
      _ = (3 * 10 ^ 6 * (η + Real.sqrt η)) *
          ((gtW w : ℝ) * (H w m : ℝ)) ^ 3 := by ring
      _ ≤ (3 * 10 ^ 6 * (η + Real.sqrt η)) * (2 * (X m : ℝ)) ^ 3 := by
        gcongr
      _ = (24 * 10 ^ 6 * (η + Real.sqrt η)) * (X m : ℝ) ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)
  have hrem : 3 * (gtW w : ℝ) ^ 3 * (10 ^ 6 * (X m : ℝ) * (R m : ℝ) ^ 2) ≤
      ε / 2 * (X m : ℝ) ^ 3 := by
    calc
      _ = 3 * (gtW w : ℝ) ^ 3 * 10 ^ 6 * ((X m : ℝ) * (R m : ℝ) ^ 2) := by ring
      _ ≤ ε / 2 * (m : ℝ) ^ 4 * ((X m : ℝ) * (R m : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hlarge (by positivity)
      _ = _ := by simp only [X, R, Nat.cast_pow]; ring
  rw [cost, mul_add]
  linarith

theorem cut_small {w : ℕ} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (he : 24 * 10 ^ 6 * (η + Real.sqrt η) ≤ ε / 2)
    (hp : (∑ s ∈ range (gtW w), ((unitPairs w s).card : ℝ) ^ 2) ≤
      3 * (gtW w : ℝ) ^ 3 * delta (gtW w) ^ 4)
    (hc : ∀ᶠ m : ℕ in atTop, Counts w m (cost w m η)) :
    ∀ᶠ m : ℕ in atTop, (𝔼 r ∈ primeMods m,
      ∑ n ∈ Ioc (X m) (2 * X m), cutErr m r n ^ 2) ≤ ε * (X m : ℝ) ^ 3 := by
  have hw : 0 < gtW w := TZPS.primorial_pos w
  have hd : 0 < delta (gtW w) := by
    have ht := Nat.totient_pos.mpr hw
    unfold delta
    positivity
  have hl : ∀ᶠ m : ℕ in atTop, 3 * (gtW w : ℝ) ^ 3 * 10 ^ 6 / (ε / 2) ≤ (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hc, eventually_ge_atTop (gtW w), hl] with m hrow hwm hm
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hw.trans_le hwm
  have hlarge : 3 * (gtW w : ℝ) ^ 3 * 10 ^ 6 ≤ ε / 2 * (m : ℝ) ^ 4 := by
    rw [mul_comm (ε / 2)]
    exact (div_le_iff₀ (by positivity : 0 < ε / 2)).mp
      (hm.trans (le_self_pow₀ hm' (by decide)))
  apply le_of_mul_le_mul_left _ (pow_pos hd 4)
  calc
    _ ≤ _ := all_sq hwm hrow
    _ ≤ (3 * (gtW w : ℝ) ^ 3 * delta (gtW w) ^ 4) * cost w m η :=
      mul_le_mul_of_nonneg_right hp (by unfold cost; positivity)
    _ = delta (gtW w) ^ 4 * (3 * (gtW w : ℝ) ^ 3 * cost w m η) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (cost_bound hη he hlarge) (by positivity)

end
end GBDiag.Row
