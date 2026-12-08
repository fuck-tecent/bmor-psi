import Conjectures.Goldbach.DualsmaleTorusD24BoxcoverAndLowdeg.ExactCriticalValue

open scoped BigOperators
open MeasureTheory

namespace DualSmaleTorusScout

private theorem quotient_eq_integral {d : ℕ} (hd : 2 ≤ d) (ζ : Fin (d - 1) → ℂ)
    (hζ : ∀ k, ζ k ≠ 0) (j : Fin (d - 1)) :
    DualSmale.dualSmaleQuotient d (fun k => (ζ k)⁻¹) j =
      ∫ t in (0 : ℝ)..1, ∏ k : Fin (d - 1), (1 - (t : ℂ) * (ζ j / ζ k)) := by
  let w : Fin (d - 1) → ℂ := fun k => (ζ k)⁻¹
  let P := DualSmale.polyFromInvCrits d w
  let g : ℝ → ℂ := fun t => ∏ k : Fin (d - 1), (1 - (t : ℂ) * (ζ j / ζ k))
  let F : ℝ → ℂ := fun t => w j * P.eval ((t : ℂ) * ζ j)
  have hderiv (t : ℝ) : HasDerivAt F (g t) t := by
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * ζ j) (ζ j) t := by
      have hcoe : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
        change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) t
        exact Complex.ofRealCLM.hasDerivAt
      simpa using hcoe.mul_const (ζ j)
    have h := ((P.hasDerivAt ((t : ℂ) * ζ j)).comp t hlin).const_mul (w j)
    change HasDerivAt F (w j * (P.derivative.eval ((t : ℂ) * ζ j) * ζ j)) t at h
    convert h using 1
    unfold P
    rw [DualSmaleMultiscale.derivative_polyFromInvCrits_eval_prod (by omega) w]
    unfold w g
    rw [mul_rotate', mul_inv_cancel₀ (hζ j), mul_one]
    apply Finset.prod_congr rfl
    intro k _
    rw [div_eq_mul_inv]
    ring
  have hg : Continuous g := by unfold g; fun_prop
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t) (hg.intervalIntegrable 0 1)
  rw [hF]
  rw [← DualSmale.eval_div_eq_dualSmaleQuotient w j (inv_ne_zero (hζ j))]
  dsimp only [F, w]
  rw [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, inv_inv,
    show (DualSmale.polyFromInvCrits d w).eval 0 = 0 from
      DualSmale.polyFromInvCrits_eval_zero d w, mul_zero, sub_zero, div_eq_mul_inv, mul_comm]
  
private theorem all_degrees (d : ℕ) (hd : 2 ≤ d) (ζ : Fin (d - 1) → ℂ)
    (hζ : ∀ k, ‖ζ k‖ = 1) :
    let cq := (fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j)))
    ∃ k : Fin (d - 1), (1 : ℝ) ≤ ‖cq (d - 1) (fun j => ζ k / ζ j)‖ ∧ ((∃ i j : Fin (d - 1), ζ i ≠ ζ j) → (1 : ℝ) < ‖cq (d - 1) (fun j => ζ k / ζ j)‖) := by
  let w : Fin (d - 1) → ℂ := fun k => (ζ k)⁻¹
  have hz : ∀ j, ζ j ≠ 0 := fun j => norm_pos_iff.mp (by rw [hζ j]; exact zero_lt_one)
  have hw (j : Fin (d - 1)) : ‖w j‖ = 1 / (1 : ℝ) := by
    simp [w, norm_inv, hζ j]
  have hdR : (0 : ℝ) < d := by positivity
  have hs : d - 1 + 1 = d := by omega
  intro cq
  have hquot (k : Fin (d - 1)) :
      ‖cq (d - 1) (fun j => ζ k / ζ j)‖ =
        (d : ℝ) * ‖DualSmale.dualSmaleQuotient d w k‖ := by
    simp only [cq, hs, norm_mul, Complex.norm_natCast]
    rw [quotient_eq_integral hd ζ hz k]
  by_cases h : ∃ i j : Fin (d - 1), ζ i ≠ ζ j
  · obtain ⟨i, j, hij⟩ := h
    obtain ⟨k, hk⟩ := DualSmaleMultiscale.equal_modulus_quantitative_stability
      hd w zero_lt_one hw i j
    have hne : w i ≠ w j := fun heq => hij (inv_injective heq)
    have hgap : 0 < ‖(↑(1 : ℝ) : ℂ) * w i - (↑(1 : ℝ) : ℂ) * w j‖ ^ 2 /
        (16 * (d : ℝ) * ((d - 1 : ℕ) : ℝ)) := by
      have hnum : 0 < ‖w i - w j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hdSub : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
      simpa using (div_pos (pow_pos hnum 2) (by positivity) :
        0 < ‖w i - w j‖ ^ 2 / (16 * (d : ℝ) * ((d - 1 : ℕ) : ℝ)))
    have hlt : 1 / (d : ℝ) < ‖DualSmale.dualSmaleQuotient d w k‖ :=
      (lt_add_of_pos_right _ hgap).trans_le hk
    have hstrict : 1 < ‖cq (d - 1) (fun j => ζ k / ζ j)‖ := by
      rw [hquot, mul_comm]
      exact (div_lt_iff₀ hdR).mp hlt
    exact ⟨k, hstrict.le, fun _ => hstrict⟩
  · obtain ⟨k, hk⟩ := DualSmaleMultiscale.exact_equal_modulus_dual_smale
      hd w zero_lt_one hw
    exact ⟨k, by rw [hquot, mul_comm]; exact (div_le_iff₀ hdR).mp hk, fun he => (h he).elim⟩

end DualSmaleTorusScout

theorem Conjectures.Goldbach.DualsmaleTorusD24BoxcoverAndLowdeg : (∀ (d : ℕ), 4 ≤ d → d ≤ 23 → ∀ (ζ : Fin (d - 1) → ℂ), (∀ j : Fin (d - 1), ‖ζ j‖ = 1) → (fun (d : ℕ) (ζ : Fin (d - 1) → ℂ) => let cq := (fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))); ∃ k : Fin (d - 1), (1 : ℝ) ≤ ‖cq (d - 1) (fun j => ζ k / ζ j)‖ ∧ ((∃ i j : Fin (d - 1), ζ i ≠ ζ j) → (1 : ℝ) < ‖cq (d - 1) (fun j => ζ k / ζ j)‖)) d ζ) ∧ ((∀ {d : ℕ}, 24 ≤ d → ∀ {z : ℝ}, 0 ≤ z → z < (24 : ℝ) → (fun (d : ℕ) (z : ℝ) => ((d - 1 : ℕ) : ℝ) * (-Real.log (1 - z / (d : ℝ)) - z / (d : ℝ))) d z ≤ (fun (d : ℕ) (z : ℝ) => ((d - 1 : ℕ) : ℝ) * (-Real.log (1 - z / (d : ℝ)) - z / (d : ℝ))) 24 z) → ∀ {d : ℕ}, 24 ≤ d → ∀ (ζ : Fin (d - 1) → ℂ), (∀ j : Fin (d - 1), ‖ζ j‖ = 1) → ‖(1 / ((d - 1 : ℕ) : ℂ)) * Finset.sum Finset.univ (fun j : Fin (d - 1) => ζ j)‖ < (915 : ℝ) / 1000 → (fun (d : ℕ) (ζ : Fin (d - 1) → ℂ) => let cq := (fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))); ∃ k : Fin (d - 1), (1 : ℝ) ≤ ‖cq (d - 1) (fun j => ζ k / ζ j)‖ ∧ ((∃ i j : Fin (d - 1), ζ i ≠ ζ j) → (1 : ℝ) < ‖cq (d - 1) (fun j => ζ k / ζ j)‖)) d ζ) := by
  constructor
  · intro d hd _ ζ hζ
    exact DualSmaleTorusScout.all_degrees d (by omega) ζ hζ
  · intro _ d hd ζ hζ _
    exact DualSmaleTorusScout.all_degrees d (by omega) ζ hζ

