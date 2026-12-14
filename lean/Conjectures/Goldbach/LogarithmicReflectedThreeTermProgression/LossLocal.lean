import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CollisionCert
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.TraceMid

/-! Collision bounds for the local moments. -/

noncomputable section
namespace ShortAP
open Finset Filter Collision
open scoped BigOperators

private def rowsSix : Fin 12 → Row 6 :=
  ![![2,0,0,0,0,0],![0,2,0,0,0,0],![0,0,2,0,0,0],![0,0,0,2,0,0],
    ![0,0,0,0,2,0],![0,0,0,0,0,2],![1,1,0,0,0,0],![0,1,1,0,0,0],
    ![0,0,1,1,0,0],![0,0,0,1,1,0],![0,0,0,0,1,1],![1,0,0,0,0,1]]

private theorem certSix : check rowsSix 0 3 = true := by
  decide +kernel

private theorem evalSix {q : ℕ} [NeZero q] (hp : q.Prime) (hq : 2 < q)
    (x : Fin 6 → ZMod q) (i : Fin 12) :
    value (rowsSix i) x = 2 * formsSix x i := by
  fin_cases i
  · change value (![2,0,0,0,0,0] : Row 6) x = 2 * (x 0)
    norm_num [value, Fin.sum_univ_six]
  · change value (![0,2,0,0,0,0] : Row 6) x = 2 * (x 1)
    norm_num [value, Fin.sum_univ_six]
  · change value (![0,0,2,0,0,0] : Row 6) x = 2 * (x 2)
    norm_num [value, Fin.sum_univ_six]
  · change value (![0,0,0,2,0,0] : Row 6) x = 2 * (x 3)
    norm_num [value, Fin.sum_univ_six]
  · change value (![0,0,0,0,2,0] : Row 6) x = 2 * (x 4)
    norm_num [value, Fin.sum_univ_six]
  · change value (![0,0,0,0,0,2] : Row 6) x = 2 * (x 5)
    norm_num [value, Fin.sum_univ_six]
  · change value (![1,1,0,0,0,0] : Row 6) x = 2 * (mid (x 0) (x 1))
    rw [two_mul_mid hp hq]
    norm_num [value, Fin.sum_univ_six]
  · change value (![0,1,1,0,0,0] : Row 6) x = 2 * (mid (x 1) (x 2))
    rw [two_mul_mid hp hq]
    norm_num [value, Fin.sum_univ_six]
  · change value (![0,0,1,1,0,0] : Row 6) x = 2 * (mid (x 2) (x 3))
    rw [two_mul_mid hp hq]
    norm_num [value, Fin.sum_univ_six]
  · change value (![0,0,0,1,1,0] : Row 6) x = 2 * (mid (x 3) (x 4))
    rw [two_mul_mid hp hq]
    norm_num [value, Fin.sum_univ_six]
  · change value (![0,0,0,0,1,1] : Row 6) x = 2 * (mid (x 4) (x 5))
    rw [two_mul_mid hp hq]
    norm_num [value, Fin.sum_univ_six]
  · change value (![1,0,0,0,0,1] : Row 6) x = 2 * (mid (x 5) (x 0))
    rw [two_mul_mid hp hq]
    norm_num [value, Fin.sum_univ_six]; ring

theorem loss_six :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], q.Prime →
    ∀ m : ℕ, 0 < m →
      (𝔼 x : Fin 6 → ZMod q, if m ≤ loss formsSix x then (1:ℝ) else 0) ≤ C / (q:ℝ)^(m/3+1) := by
  refine ⟨countConst 6, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 8] with q hq
  intro _ hp m hm
  refine checked hp hq (by decide : 0 < 3) certSix formsSix ?_ hm
    (fun x => m ≤ loss formsSix x) ?_
  · intro x i j hij
    rw [evalSix hp (by omega) x i, evalSix hp (by omega) x j, hij]
  · exact fun _ hx => ⟨hx, fun _ => rfl⟩

private def rowsP : Fin 5 → Row 2 :=
  ![![0,0],![1,0],![-1,0],![0,1],
    ![0,-1]]

private theorem certP : check rowsP 0 3 = true := by
  decide +kernel

private theorem evalP {q : ℕ} [NeZero q] (z : ZMod q)
    (x : Fin 2 → ZMod q) (i : Fin 5) :
    value (rowsP i) x = formsP z x i - z := by
  fin_cases i <;> norm_num [value, rowsP, formsP, Fin.sum_univ_two]

theorem loss_P :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], q.Prime →
    ∀ (z : ZMod q) (m : ℕ), 0 < m →
      (𝔼 x : Fin 2 → ZMod q, if m ≤ loss (formsP z) x then (1:ℝ) else 0) ≤ C / (q:ℝ)^(m/3+1) := by
  refine ⟨countConst 2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 8] with q hq
  intro _ hp z m hm
  refine checked hp hq (by decide : 0 < 3) certP (formsP z) ?_ hm
    (fun x => m ≤ loss (formsP z) x) ?_
  · intro x i j hij
    rw [evalP z x i, evalP z x j, hij]
  · exact fun _ hx => ⟨hx, fun _ => rfl⟩

private def rowsT : Fin 7 → Row 4 :=
  ![![0,0,0,0],![1,0,0,0],![0,1,0,0],![1,1,0,0],
    ![0,0,1,0],![0,0,0,1],![0,0,1,1]]

private theorem certT : check rowsT 0 3 = true := by
  decide +kernel

private theorem evalT {q : ℕ} [NeZero q] (z : ZMod q)
    (x : Fin 4 → ZMod q) (i : Fin 7) :
    value (rowsT i) x = formsT z x i - z := by
  fin_cases i <;> norm_num [value, rowsT, formsT, Fin.sum_univ_four] <;> ring

theorem loss_T :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], q.Prime →
    ∀ (z : ZMod q) (m : ℕ), 0 < m →
      (𝔼 x : Fin 4 → ZMod q, if m ≤ loss (formsT z) x then (1:ℝ) else 0) ≤ C / (q:ℝ)^(m/3+1) := by
  refine ⟨countConst 4, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 8] with q hq
  intro _ hp z m hm
  refine checked hp hq (by decide : 0 < 3) certT (formsT z) ?_ hm
    (fun x => m ≤ loss (formsT z) x) ?_
  · intro x i j hij
    rw [evalT z x i, evalT z x j, hij]
  · exact fun _ hx => ⟨hx, fun _ => rfl⟩

private def rowsEnergy : Fin 4 → Row 2 :=
  ![![0,0],![1,0],![0,1],![1,1]]

private theorem certEnergy : check rowsEnergy 0 3 = true := by
  decide +kernel

private theorem evalEnergy {q : ℕ} [NeZero q] (z : ZMod q)
    (x : Fin 2 → ZMod q) (i : Fin 4) :
    value (rowsEnergy i) x = formsEnergy z x i - z := by
  fin_cases i <;> norm_num [value, rowsEnergy, formsEnergy, Fin.sum_univ_two]
  ring

theorem loss_energy :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], q.Prime →
    ∀ (z : ZMod q) (m : ℕ), 0 < m →
      (𝔼 x : Fin 2 → ZMod q, if m ≤ loss (formsEnergy z) x then (1:ℝ) else 0) ≤ C / (q:ℝ)^(m/3+1) := by
  refine ⟨countConst 2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 8] with q hq
  intro _ hp z m hm
  refine checked hp hq (by decide : 0 < 3) certEnergy (formsEnergy z) ?_ hm
    (fun x => m ≤ loss (formsEnergy z) x) ?_
  · intro x i j hij
    rw [evalEnergy z x i, evalEnergy z x j, hij]
  · exact fun _ hx => ⟨hx, fun _ => rfl⟩

end ShortAP
