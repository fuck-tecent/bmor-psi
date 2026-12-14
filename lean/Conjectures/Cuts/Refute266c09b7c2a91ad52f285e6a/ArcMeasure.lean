import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Finset
namespace SignedArcs

noncomputable def looseClosedArc (X P : ℝ) (q a : ℕ) : Set ℝ :=
  let c : ℝ := (a : ℝ)/(q : ℝ)
  let w : ℝ := 2*P/((q : ℝ)*X)
  Set.Icc (c-w) (c+w)

theorem enlarged_arcs_volume {X P : ℝ} (hX : 0 < X) (hP : 0 ≤ P) :
    volume {x : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ P ∧ a ≤ q ∧ a.Coprime q ∧
      |x - (a : ℝ)/(q : ℝ)| ≤ 2*P/((q : ℝ)*X)} ≤
    ENNReal.ofReal (8*P^2/X) := by
  let N := ⌊P⌋₊
  let I := Finset.Icc 1 N
  let U : ℕ → Set ℝ := fun q => ⋃ a ∈ Finset.range (q+1), looseClosedArc X P q a
  have hsub : {x : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ P ∧ a ≤ q ∧ a.Coprime q ∧
      |x - (a : ℝ)/(q : ℝ)| ≤ 2*P/((q : ℝ)*X)} ⊆ ⋃ q ∈ I, U q := by
    rintro x ⟨q,a,hq,hqP,ha,_,hd⟩
    have hqN := (Nat.le_floor_iff hP).2 hqP
    apply Set.mem_iUnion₂.mpr
    refine ⟨q, Finset.mem_Icc.mpr ⟨hq,hqN⟩, Set.mem_iUnion₂.mpr ⟨a, Finset.mem_range.mpr (by omega), ?_⟩⟩
    rw [abs_le] at hd
    change _ ≤ x ∧ x ≤ _
    constructor <;> linarith only [hd.1,hd.2]
  have hU : ∀ q ∈ I, volume (U q) ≤ ENNReal.ofReal (8*P/X) := by
    intro q hq
    have hqo : (1 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    have hqp : 0 < (q : ℝ) := by linarith
    have hV (a : ℕ) : volume (looseClosedArc X P q a) =
        ENNReal.ofReal (4*P/((q : ℝ)*X)) := by
      rw [looseClosedArc, Real.volume_Icc]
      congr 1
      ring
    refine (measure_biUnion_finset_le _ _).trans ?_
    simp_rw [hV]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast (q+1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (mul_pos hqp hX) hX).2
    have h := mul_le_mul_of_nonneg_right (show (q : ℝ)+1 ≤ 2*q by linarith)
      (show 0 ≤ 4*P*X by positivity)
    nlinarith only [h]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le I U).trans ?_)
  refine (Finset.sum_le_sum hU).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast I.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hcard : I.card = N := by simp [I]
  rw [hcard]
  apply ENNReal.ofReal_le_ofReal
  have hN : (N : ℝ) ≤ P := Nat.floor_le hP
  calc _ ≤ P * (8*P/X) := mul_le_mul_of_nonneg_right hN (by positivity)
       _ = _ := by ring

end SignedArcs
