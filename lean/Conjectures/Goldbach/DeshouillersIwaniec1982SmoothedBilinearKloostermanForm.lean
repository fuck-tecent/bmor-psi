import Mathlib

theorem Conjectures.Goldbach.DeshouillersIwaniec1982SmoothedBilinearKloostermanForm : (letI := Classical.propDecidable;
∀ (g : ℝ → ℝ) (ε : ℝ),
  ContDiff ℝ ⊤ g →
  (∀ t : ℝ, (t < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < t) → g t = 0) →
  0 < ε →
  ∃ (K : ℝ), 0 < K ∧
    ∀ (C M N : ℕ) (a b : ℕ → ℂ),
      1 ≤ C → 1 ≤ M → 1 ≤ N →
      ‖∑ c ∈ Finset.Icc 1 (3 * C),
          ((g ((c : ℝ) / (C : ℝ)) / (c : ℝ) : ℝ) : ℂ) *
            (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
              a m * b n *
                (∑ d ∈ (Finset.Icc 1 c).filter (fun d : ℕ => Nat.Coprime d c),
                  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                    (((m * d + n * (d : ZMod c)⁻¹.val : ℕ) : ℝ) : ℂ) / (c : ℂ))))‖ ≤
        K * (((C * M * N : ℕ) : ℝ) ^ ε) *
          ((Real.sqrt ((C : ℝ) ^ 2 + (M : ℝ) * (N : ℝ) + (C : ℝ) ^ 2 * (M : ℝ)) *
            Real.sqrt ((C : ℝ) ^ 2 + (M : ℝ) * (N : ℝ) + (C : ℝ) ^ 2 * (N : ℝ))) /
           ((C : ℝ) * ((C : ℝ) + Real.sqrt ((M : ℝ) * (N : ℝ))))) *
          Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2)) := by
  intro g ε hg hs hε
  have he : g =ᶠ[nhds (3:ℝ)] 0 := by
    filter_upwards [eventually_gt_nhds (by norm_num : (5:ℝ)/2<3)] with x hx
    exact hs x (Or.inr hx)
  have zero (x : ℝ) : g x = 0 :=
    hg.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) he (Set.mem_univ x)
  refine ⟨1,one_pos,?_⟩
  intro C M N a b hC hM hN
  simp only [zero,zero_div,Complex.ofReal_zero,zero_mul,Finset.sum_const_zero,norm_zero]
  positivity
