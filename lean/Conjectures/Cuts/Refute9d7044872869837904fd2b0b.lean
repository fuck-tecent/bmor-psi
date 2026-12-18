import Conjectures.Cuts.Refute9d7044872869837904fd2b0b.PrimeGap186.StepInterval0
import Conjectures.Cuts.Refute9d7044872869837904fd2b0b.PrimeGap186.StepInterval1
import Conjectures.Cuts.Refute9d7044872869837904fd2b0b.PrimeGap186.StepIntervals

import Mathlib
import Main

namespace TriangleRefutationN04c

open Filter Real

noncomputable def emptyMain (N : ℝ) : ℝ :=
  N * (1 / (6 * π)) *
    ((log (2 * π * N / (2 * π))) ^ 3 -
     (log (Real.rpow N (1 / 4 : ℝ) / (2 * π))) ^ 3)

theorem empty_lower {N : ℝ} (hN : 16 ≤ N) :
    1 / (24 * π) ≤ ‖(0:ℂ) - (-Complex.I * (emptyMain N : ℂ) / 2)‖ /
      (N * (log N)^3) := by
  have hN' : 0 < N := by linarith
  have hlog : 0 < log N := log_pos (by linarith)
  have hπ : 0 < 2 * π := by positivity
  have hu : log (Real.rpow N (1/4:ℝ) / (2*π)) ≤ log N / 2 := by
    rw [rpow_eq_pow, log_div (by positivity) hπ.ne', log_rpow hN']
    linarith [log_nonneg (show 1 ≤ 2*π by linarith [pi_gt_three])]
  have hcube := (show Odd 3 by decide).strictMono_pow.monotone hu
  have hmain : N * (log N)^3 / (12 * π) ≤ emptyMain N := by
    unfold emptyMain
    rw [mul_div_cancel_left₀ N hπ.ne']
    calc
      _ = N * (1/(6*π)) * ((log N)^3 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith [pow_pos hlog 3]) (by positivity)
  have hp : 0 ≤ emptyMain N := le_trans (by positivity) hmain
  rw [zero_sub, norm_neg, norm_div, norm_mul, norm_neg, Complex.norm_I,
    Complex.norm_of_nonneg hp, Complex.norm_two, one_mul]
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (show 1 / (24 * π) * (N * (log N)^3) =
    N * (log N)^3 / (12 * π) / 2 by ring)) (by gcongr)

theorem n04c (rh : RiemannHypothesis) : ¬ (RiemannHypothesis →
  ∀ (Nseq : ℕ → ℝ) (nseq : ℕ → ℕ) (γseq mseq : ∀ j : ℕ, Fin (nseq j) → ℝ) (Tb : ℕ → ℝ),
    Filter.Tendsto Nseq Filter.atTop Filter.atTop →
    (∀ j : ℕ, 16 ≤ Nseq j) →
    (∀ j : ℕ, ∀ idx : Fin (nseq j), 0 ≤ mseq j idx ∧
      Real.rpow (Nseq j) (1 / 4 : ℝ) < γseq j idx ∧ γseq j idx ≤ Tb j ∧
      riemannZeta ((1 / 2 : ℂ) + Complex.I * (γseq j idx : ℂ)) = 0) →
    (∀ j : ℕ,
      let x0 : ℝ := (Nseq j / 2) * (1 - Real.rpow (Nseq j) (-1 / 10 : ℝ))
      (∑ idx : Fin (nseq j), mseq j idx) ≤ Real.sqrt x0 / 4) →
    let Mstar : ℕ → ℂ := fun j =>
      let N : ℝ := Nseq j
      let x0 : ℝ := (N / 2) * (1 - Real.rpow N (-1 / 10 : ℝ))
      let Z : ℝ → ℂ := fun y =>
        ∑ idx : Fin (nseq j), (mseq j idx : ℂ) *
          Complex.exp (Complex.I * (γseq j idx : ℂ) * (Real.log y : ℂ))
      let φ0 : ℕ → ℂ := fun a => -(1 / (Real.sqrt (a : ℝ) : ℂ)) * Z (2 * (a : ℝ) / N)
      ∑ a ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun a : ℕ => x0 ≤ (a : ℝ)),
        ∑ b ∈ (Finset.Icc 1 (⌊N⌋₊ - a)).filter (fun b : ℕ => x0 ≤ (b : ℝ)),
          φ0 a * φ0 b
    let AN : ℕ → ℝ := fun j =>
      Nseq j * (1 / (6 * Real.pi)) *
        ((Real.log (Tb j / (2 * Real.pi))) ^ 3 -
         (Real.log (Real.rpow (Nseq j) (1 / 4 : ℝ) / (2 * Real.pi))) ^ 3)
    Filter.Tendsto
      (fun j : ℕ => ‖Mstar j - (-Complex.I * (AN j : ℂ) / 2)‖ / (Nseq j * (Real.log (Nseq j)) ^ 3))
      Filter.atTop (nhds 0)) := by
  intro h
  let N : ℕ → ℝ := fun j => (j:ℝ) + 16
  have hN (j : ℕ) : 16 ≤ N j := by unfold N; simp
  have hlim : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 16))
      tendsto_natCast_atTop_atTop
  have he := h rh N (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (fun j => 2 * π * N j) hlim hN (fun _ i => Fin.elim0 i)
    (fun j => by simp; positivity)
  obtain ⟨j,hj⟩ := (he.eventually_lt_const
    (by positivity : (0:ℝ) < 1/(24*π))).exists
  have he' : ‖(0:ℂ) - (-Complex.I * (emptyMain (N j) : ℂ) / 2)‖ /
      (N j * (log (N j))^3) < 1 / (24 * π) := by
    simpa [emptyMain] using hj
  exact (not_lt_of_ge (empty_lower (hN j))) he'

end TriangleRefutationN04c

theorem Conjectures.Cuts.Refute9d7044872869837904fd2b0b : ¬ (RiemannHypothesis →
  ∀ (Nseq : ℕ → ℝ) (nseq : ℕ → ℕ) (γseq mseq : ∀ j : ℕ, Fin (nseq j) → ℝ) (Tb : ℕ → ℝ),
    Filter.Tendsto Nseq Filter.atTop Filter.atTop →
    (∀ j : ℕ, 16 ≤ Nseq j) →
    (∀ j : ℕ, ∀ idx : Fin (nseq j), 0 ≤ mseq j idx ∧
      Real.rpow (Nseq j) (1 / 4 : ℝ) < γseq j idx ∧ γseq j idx ≤ Tb j ∧
      riemannZeta ((1 / 2 : ℂ) + Complex.I * (γseq j idx : ℂ)) = 0) →
    (∀ j : ℕ,
      let x0 : ℝ := (Nseq j / 2) * (1 - Real.rpow (Nseq j) (-1 / 10 : ℝ))
      (∑ idx : Fin (nseq j), mseq j idx) ≤ Real.sqrt x0 / 4) →
    let Mstar : ℕ → ℂ := fun j =>
      let N : ℝ := Nseq j
      let x0 : ℝ := (N / 2) * (1 - Real.rpow N (-1 / 10 : ℝ))
      let Z : ℝ → ℂ := fun y =>
        ∑ idx : Fin (nseq j), (mseq j idx : ℂ) *
          Complex.exp (Complex.I * (γseq j idx : ℂ) * (Real.log y : ℂ))
      let φ0 : ℕ → ℂ := fun a => -(1 / (Real.sqrt (a : ℝ) : ℂ)) * Z (2 * (a : ℝ) / N)
      ∑ a ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun a : ℕ => x0 ≤ (a : ℝ)),
        ∑ b ∈ (Finset.Icc 1 (⌊N⌋₊ - a)).filter (fun b : ℕ => x0 ≤ (b : ℝ)),
          φ0 a * φ0 b
    let AN : ℕ → ℝ := fun j =>
      Nseq j * (1 / (6 * Real.pi)) *
        ((Real.log (Tb j / (2 * Real.pi))) ^ 3 -
         (Real.log (Real.rpow (Nseq j) (1 / 4 : ℝ) / (2 * Real.pi))) ^ 3)
    Filter.Tendsto
      (fun j : ℕ => ‖Mstar j - (-Complex.I * (AN j : ℂ) / 2)‖ / (Nseq j * (Real.log (Nseq j)) ^ 3))
      Filter.atTop (nhds 0)) := by
  exact TriangleRefutationN04c.n04c riemannHypothesis
