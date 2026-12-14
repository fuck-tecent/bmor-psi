import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RDyadicModels

/-! Extracted and adapted from #2753 Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.LengthReduction, Apache-2.0. -/

/-! The cell construction follows BlueLinnikShortLargeValueEnergy.
The Diophantine approximation below adapts its ShortLinnikCells.cell_rational. -/

namespace GBLin.LongArc
open Finset MeasureTheory LinnikK3Outside.SteppedVariance
open scoped Classical ENNReal
noncomputable section

def cells (L : ℕ) : ℕ := 1000 * L ^ 2 * 2 ^ L

theorem cells_pos {L : ℕ} (hL : 0 < L) : 0 < cells L := by unfold cells; positivity

theorem cells_cast (L : ℕ) : (cells L : ℝ) = 1000 * (L : ℝ)^2 * 2^L := by
  unfold cells
  push_cast
  rfl

def cell (L j : ℕ) : Set ℝ := Set.Ioc ((j:ℝ)/cells L) (((j:ℝ)+1)/cells L)

theorem cell_width {L j : ℕ} {s t : ℝ} (hs : s ∈ cell L j) (ht : t ∈ cell L j) :
    |s - t| ≤ 1 / (cells L : ℝ) := by
  unfold cell at hs ht
  rw [Set.mem_Ioc] at hs ht
  rw [add_div] at hs ht
  rw [abs_le]
  constructor <;> linarith

theorem cell_volume (L j : ℕ) : volume (cell L j) = ENNReal.ofReal (1 / (cells L:ℝ)) := by
  rw [cell, Real.volume_Ioc, add_div, add_sub_cancel_left]

private theorem cell_rational (c : ℝ) (Q : ℕ) (hQ : 0 < Q) :
    ∃ r : ℚ, r.den ≤ Q ∧ ∀ t : ℝ, |t-c| ≤ 1/(Q:ℝ)^2 →
      |t-(r:ℝ)| ≤ 2/((Q:ℝ)*r.den) := by
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le c hQ
  have hp : (0:ℝ) < Q := by exact_mod_cast hQ
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.pos
  have hle : (r.den:ℝ) ≤ Q := by exact_mod_cast hden
  refine ⟨r, hden, fun t ht => ?_⟩
  have hc : |c-(r:ℝ)| ≤ 1/((Q:ℝ)*r.den) := hr.trans (by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr; linarith)
  have ht' : |t-c| ≤ 1/((Q:ℝ)*r.den) := ht.trans (by
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]; gcongr)
  calc |t-(r:ℝ)| ≤ |t-c|+|c-(r:ℝ)| := abs_sub_le _ _ _
       _ ≤ _ := (add_le_add ht' hc).trans_eq (by ring)

def gridRoot (L : ℕ) : ℝ := Real.sqrt ((2:ℝ)^L)
def gridJ (L : ℕ) : ℕ := ⌊gridRoot L / 32⌋₊

theorem gridRoot_pos (L : ℕ) : 0 < gridRoot L := by unfold gridRoot; positivity

theorem gridRoot_sq (L : ℕ) : gridRoot L ^ 2 = (2:ℝ)^L :=
  Real.sq_sqrt (by positivity)

theorem gridJ_bound (L : ℕ) : 32 * (gridJ L:ℝ) ≤ gridRoot L := by
  have := Nat.floor_le (show 0 ≤ gridRoot L / 32 by exact div_nonneg (gridRoot_pos L).le (by norm_num))
  unfold gridJ
  linarith

theorem gridJ_lower {L : ℕ} (hl : 10 ≤ L) : 0 < gridJ L ∧ gridRoot L ≤ 64 * (gridJ L:ℝ) := by
  have hr : 32 ≤ gridRoot L := by
    rw [gridRoot, Real.le_sqrt (by norm_num) (by positivity)]
    exact le_trans (by norm_num : (32:ℝ)^2 ≤ 2^10) (pow_le_pow_right₀ (by norm_num) hl)
  have hp : 1 ≤ gridJ L := Nat.le_floor (by norm_num; linarith)
  have hp' : (1:ℝ) ≤ gridJ L := by exact_mod_cast hp
  have ht : gridRoot L / 32 < (gridJ L:ℝ) + 1 := Nat.lt_floor_add_one _
  exact ⟨hp, by linarith⟩

theorem grid_rat {L : ℕ} (hl : 10 ≤ L) (j : ℕ) :
    ∃ (q : ℕ) (a : ℤ), 0 < q ∧ (q:ℝ) ≤ gridRoot L ∧ a.natAbs.Coprime q ∧
      ∀ t ∈ cell L j, |t - (a:ℝ) / q| ≤ 1 / (2 * (q:ℝ)) ∧
      ‖(((q:ℝ)*t:ℝ) : AddCircle (1:ℝ))‖ ≤ 1 / (16 * (gridJ L:ℝ)) := by
  have hj := (gridJ_lower hl).1
  have hjr : (1:ℝ) ≤ gridJ L := by exact_mod_cast hj
  have hjp : (0:ℝ) < gridJ L := zero_lt_one.trans_le hjr
  have hQ : 0 < 32 * gridJ L := by positivity
  have hQ' : ((32 * gridJ L : ℕ):ℝ) ≤ gridRoot L := by
    push_cast
    exact gridJ_bound L
  have hQ2 : ((32 * gridJ L : ℕ):ℝ)^2 ≤ cells L := by
    refine (pow_le_pow_left₀ (by positivity) hQ' 2).trans ?_
    rw [gridRoot_sq, cells_cast]
    apply le_mul_of_one_le_left (by positivity)
    have hl' : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    nlinarith
  obtain ⟨r, hr, hcell⟩ := cell_rational ((j:ℝ)/cells L) _ hQ
  refine ⟨r.den, r.num, r.pos, (Nat.cast_le.mpr hr).trans hQ', r.reduced, ?_⟩
  intro t ht
  have h1 : |t - (j:ℝ)/cells L| ≤ 1 / ((32 * gridJ L : ℕ):ℝ)^2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
    refine le_trans ?_ (one_div_le_one_div_of_le (by positivity) hQ2)
    have ht' := ht.2
    rw [add_div] at ht'
    linarith
  have h2 := hcell t h1
  rw [Rat.cast_def] at h2
  push_cast at h2
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.pos
  constructor
  · refine h2.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [UnitAddCircle.norm_eq]
    refine (round_le _ r.num).trans ?_
    have he : (r.den:ℝ)*t - r.num = r.den * (t - (r.num:ℝ) / r.den) := by field_simp
    rw [he, abs_mul, abs_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left h2 hd.le).trans_eq (by field_simp; ring)

def excess (N : ℕ) (t : ℝ) : ℝ := max (‖SΛ N t‖^2 - 4 * tails N t) 0

theorem excess_continuous (N : ℕ) : Continuous (excess N) :=
  (((continuous_sharpSum N ArithmeticFunction.vonMangoldt).norm.pow 2).sub
    (continuous_const.mul (tails_continuous N))).max continuous_const

theorem excess_nonneg (N : ℕ) (t : ℝ) : 0 ≤ excess N t := le_max_right _ _

end
end GBLin.LongArc
