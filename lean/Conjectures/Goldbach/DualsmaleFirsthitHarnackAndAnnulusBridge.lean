import Conjectures.Goldbach.DualsmaleFirsthitHarnackAndAnnulusBridge.RadialBound
import Conjectures.Goldbach.DualsmaleFirsthitHarnackAndAnnulusBridge.FirstHit

open Filter Set Polynomial DualSmale GoldbachFirsthit
open scoped BigOperators Topology

theorem Conjectures.Goldbach.DualsmaleFirsthitHarnackAndAnnulusBridge : (∀ {d : ℕ}, 2 ≤ d → ∀ (ζ : Fin (d - 1) → ℂ), (∀ j : Fin (d - 1), ζ j ≠ 0) → ∀ (j₀ : Fin (d - 1)), (∀ j : Fin (d - 1), ‖ζ j₀‖ ≤ ‖ζ j‖) → ∀ (ρ : ℝ) (A : ℂ) (f : ℂ → ℂ) (j_hit : Fin (d - 1)), 0 < ρ → ‖A‖ = ρ → DifferentiableOn ℂ f (Metric.ball (0 : ℂ) ρ) → Set.InjOn f (Metric.ball (0 : ℂ) ρ) → f 0 = 0 → (∀ w ∈ Metric.ball (0 : ℂ) ρ, ((fun (d : ℕ) (c : Fin (d - 1) → ℂ) (z : ℂ) => (z / ((d : ℕ) : ℂ)) * ((fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))) (d - 1) (fun l => z / c l))) d ζ (f w)) = w) → Filter.Tendsto (fun t : ℝ => f ((t : ℂ) * A)) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (ζ j_hit)) → ((fun (d : ℕ) (c : Fin (d - 1) → ℂ) (z : ℂ) => (z / ((d : ℕ) : ℂ)) * ((fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))) (d - 1) (fun l => z / c l))) d ζ (ζ j_hit)) = A → let cq := (fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))); let R_min : ℝ := ‖(1 / ((d - 1 : ℕ) : ℂ)) * Finset.sum Finset.univ (fun j : Fin (d - 1) => ((‖ζ j₀‖ : ℂ) / ζ j))‖; let M : ℝ := Finset.univ.sup' ⟨j₀, Finset.mem_univ j₀⟩ (fun k : Fin (d - 1) => ‖cq (d - 1) (fun l => ζ k / ζ l)‖); ((2 - R_min) * ‖ζ j₀‖ ≤ (d : ℝ) * ρ) ∧ ((4 : ℝ) / 25 * (d : ℝ) < Finset.sum Finset.univ (fun j : Fin (d - 1) => min (M ^ 2) (((d : ℝ) * ρ / ‖ζ j‖) ^ 2)))) := by
  classical
  intro d hd ζ hζ j₀ hmin ρ A f jhit hρ hA hf _hf_inj hf0 hinv hlim hvalue
  have hn : 0 < d - 1 := by omega
  have hstep : d - 1 + 1 = d := by omega
  let P := criticalPolynomial ζ
  have hPnorm : IsNormalized d P := by
    refine ⟨(criticalPolynomial_degree hn ζ hζ).trans hstep, criticalPolynomial_eval_zero ζ, ?_⟩
    simp [P, criticalPolynomial_derivative_eval]
  have heval : ∀ z : ℂ, P.eval z =
      (z / (d : ℂ)) * criticalQuotient (d - 1) (fun l => z / ζ l) := by
    intro z
    simpa only [hstep] using criticalPolynomial_eval_quotient ζ z
  have hPf : ∀ w ∈ Metric.ball (0 : ℂ) ρ, P.eval (f w) = w := by
    intro w hw
    rw [heval]
    exact hinv w hw
  have hPA : P.eval (ζ jhit) = A := by
    rw [heval]
    exact hvalue
  have hcrit : P.derivative.eval (ζ jhit) = 0 := by
    rw [show P = criticalPolynomial ζ from rfl, criticalPolynomial_derivative_eval]
    apply Finset.prod_eq_zero (Finset.mem_univ jhit)
    simp only [div_self (hζ jhit), sub_self]
  have hsing : IsFirstSingularTarget P f ρ A (ζ jhit) := ⟨hA, hcrit, hPA, hlim⟩
  have hbranch := DualSmale.Proofs.firstInverseBranch_of_singularTarget hρ hf hf0 hPf hsing
  have H₁ := radial_firstHit hn ζ (norm_pos_iff.mpr (hζ j₀)) hmin hρ hA hf hf0 hPf hlim
  rw [hstep] at H₁
  have H₂ := firstHit_truncated_sum ζ hζ j₀ hρ (fun h c => c ∈ layerDomain P A (ζ jhit) h)
    (fun h _ j hj => by
      have hd := connectedComponentIn_subset _ _ hj
      exact hA ▸ hd.2)
    (fun h hh => by
      have hm := DualSmale.Proofs.layerMass_lt hd hPnorm hbranch hsing hh.1 hh.2
      unfold layerMassM criticalCopies at hm
      rw [hPnorm.1, show P = criticalPolynomial ζ from rfl, criticalPolynomial_roots ζ hζ,
        indexed_filter_weight, hA] at hm
      simpa only [div_pow, hstep] using hm)
  rw [hstep] at H₂
  exact ⟨H₁, H₂⟩
