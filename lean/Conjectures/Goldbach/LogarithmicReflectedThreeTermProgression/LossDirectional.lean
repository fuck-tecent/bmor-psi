import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CollisionCert
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CyclicForms

/-! Collision bounds for the directional squares. -/

noncomputable section
namespace ShortAP
open Finset Filter Collision
open scoped BigOperators

private def rows1P : Fin 8 → Row 3 :=
  ![![0,0,0],![0,0,-1],![1,0,0],![0,1,0],
    ![-1,0,0],![0,-1,0],![-1,0,-2],![0,-1,-2]]

private theorem cert1P : check rows1P 0 6 = true := by
  decide +kernel

private theorem eval1P {q : ℕ} [NeZero q]
    (x : Fin 3 → ZMod q) (i : Fin 8) :
    value (rows1P i) x = forms1P x i := by
  fin_cases i <;> norm_num [value, rows1P, forms1P, Fin.sum_univ_three] <;> ring

theorem loss_1P :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], q.Prime →
    ∀ m : ℕ, 0 < m →
      (𝔼 x : Fin 3 → ZMod q, if m ≤ loss forms1P x then (1:ℝ) else 0) ≤ C / (q:ℝ)^(m/6+1) := by
  refine ⟨countConst 3, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 8] with q hq
  intro _ hp m hm
  refine checked hp hq (by decide : 0 < 6) cert1P forms1P ?_ hm
    (fun x => m ≤ loss forms1P x) ?_
  · intro x i j hij
    rw [eval1P x i, eval1P x j, hij]
  · exact fun _ hx => ⟨hx, fun _ => rfl⟩

private def rows1T : Fin 12 → Row 5 :=
  ![![0,0,0,0,0],![0,0,0,0,-2],![1,1,0,0,0],![0,0,1,1,0],
    ![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],
    ![1,0,0,0,-1],![0,1,0,0,-1],![0,0,1,0,-1],![0,0,0,1,-1]]

private theorem cert1T : check rows1T 0 6 = true := by
  decide +kernel

private theorem eval1T {q : ℕ} [NeZero q]
    (x : Fin 5 → ZMod q) (i : Fin 12) :
    value (rows1T i) x = forms1T x i := by
  fin_cases i <;> norm_num [value, rows1T, forms1T, Fin.sum_univ_five] <;> ring

theorem loss_1T :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], q.Prime →
    ∀ m : ℕ, 0 < m →
      (𝔼 x : Fin 5 → ZMod q, if m ≤ loss forms1T x then (1:ℝ) else 0) ≤ C / (q:ℝ)^(m/6+1) := by
  refine ⟨countConst 5, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 8] with q hq
  intro _ hp m hm
  refine checked hp hq (by decide : 0 < 6) cert1T forms1T ?_ hm
    (fun x => m ≤ loss forms1T x) ?_
  · intro x i j hij
    rw [eval1T x i, eval1T x j, hij]
  · exact fun _ hx => ⟨hx, fun _ => rfl⟩

private def rows2P : Fin 12 → Row 4 :=
  ![![0,0,0,0],![0,0,-1,0],![0,0,0,1],![0,0,-1,1],
    ![1,0,0,0],![0,1,0,0],![1,0,0,2],![0,1,0,2],
    ![-1,0,0,0],![0,-1,0,0],![-1,0,-2,0],![0,-1,-2,0]]

private theorem cert2P : check rows2P 0 6 = true := by
  decide +kernel

private theorem eval2P {q : ℕ} [NeZero q]
    (x : Fin 4 → ZMod q) (i : Fin 12) :
    value (rows2P i) x = forms2P x i := by
  fin_cases i <;> norm_num [value, rows2P, forms2P, Fin.sum_univ_four] <;> ring

theorem loss_2P :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], q.Prime →
    ∀ m : ℕ, 0 < m →
      (𝔼 x : Fin 4 → ZMod q, if x 2 ≠ 0 ∧ m ≤ loss forms2P x then (1:ℝ) else 0) ≤ C / (q:ℝ)^(m/6+1) := by
  refine ⟨countConst 4, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 8] with q hq
  intro _ hp m hm
  refine checked hp hq (by decide : 0 < 6) cert2P forms2P ?_ hm
    (fun x => x 2 ≠ 0 ∧ m ≤ loss forms2P x) ?_
  · intro x i j hij
    rw [eval2P x i, eval2P x j, hij]
  · exact fun _ hx => ⟨hx.2, fun _ => rfl⟩

private def rows2T : Fin 16 → Row 6 :=
  ![![0,0,0,0,0,0],![0,0,0,0,-2,0],![0,0,0,0,0,-1],![0,0,0,0,-2,-1],
    ![1,1,0,0,0,0],![0,0,1,1,0,0],![1,1,0,0,0,1],![0,0,1,1,0,1],
    ![1,0,0,0,0,0],![0,1,0,0,0,0],![0,0,1,0,0,0],![0,0,0,1,0,0],
    ![1,0,0,0,-1,0],![0,1,0,0,-1,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0]]

private theorem cert2T : check rows2T ![0,0,0,0,-1,0] 6 = true := by
  decide +kernel

private theorem eval2T {q : ℕ} [NeZero q]
    (x : Fin 6 → ZMod q) (i : Fin 16) :
    value (rows2T i) x = forms2T x i := by
  fin_cases i <;> norm_num [value, rows2T, forms2T, Fin.sum_univ_six] <;> ring

theorem loss_2T :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], q.Prime →
    ∀ m : ℕ, 0 < m →
      (𝔼 x : Fin 6 → ZMod q, if x 4 ≠ 0 ∧ m ≤ loss forms2T x then (1:ℝ) else 0) ≤ C / (q:ℝ)^(m/6+1) := by
  refine ⟨countConst 6, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 8] with q hq
  intro _ hp m hm
  refine checked hp hq (by decide : 0 < 6) cert2T forms2T ?_ hm
    (fun x => x 4 ≠ 0 ∧ m ≤ loss forms2T x) ?_
  · intro x i j hij
    rw [eval2T x i, eval2T x j, hij]
  · intro x hx
    refine ⟨hx.2,fun he => ?_⟩
    exact (hx.1 (by simpa [value, Fin.sum_univ_six] using he)).elim

end ShortAP
