import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Tagging

/- The lattice and analytic estimates build on the approved 4k theorem of
   the project. The final lower bound uses complementary divisor weights,
   a sum over type II patterns and a finite verification of the loss on the
   remaining patterns. The counting identities in the Mesh namespace allow
   the kernel to check all bounds with integer arithmetic. -/

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7 : (letI := Classical.propDecidable;
∀ (n k θ : ℕ),
  1 ≤ k → 22 * k ≤ 7 * n → 2 ≤ θ →
  (∃ p : ℕ, p.Prime ∧ (p ∣ θ) ∧ ¬(p ^ 2 ∣ θ)) →
  ∃ (c_rad : ℝ) (N₀ : ℕ),
    0 < c_rad ∧ 3 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N →
      (let normVal : (Fin (n - k) → Fin N) → ℤ := fun a =>
         (let coeff : ℕ → ℤ := fun t =>
            if h : t < n - k then (((a ⟨t, h⟩).val + 1 : ℕ) : ℤ) else 0;
          (Matrix.of (fun (r s : Fin n) =>
            if s.val ≤ r.val then coeff (r.val - s.val)
            else (θ : ℤ) * coeff (n + r.val - s.val))).det);
       c_rad * ((N : ℝ) ^ (n - k)) / Real.log (N : ℝ) ≤
         ((((Finset.univ : Finset (Fin (n - k) → Fin N)).filter
             (fun a : Fin (n - k) → Fin N =>
               (2 : ℤ) ≤ normVal a ∧ (Int.natAbs (normVal a)).Prime)).card : ℝ)))) := by
  intro n k θ hk hn hθ hp
  obtain ⟨c,N₀,hc,hN,h⟩ := RadicalSieve.finish RadicalSieve.Mesh.margin n k θ hk hn hθ hp
  refine ⟨c,N₀,hc,hN,?_⟩
  intro N h₀
  change c * (N:ℝ)^(n-k) / Real.log (N:ℝ) ≤ ((MaynardStatement.literalBox n k θ N).card:ℝ)
  rw [MaynardStatement.literalBox_eq]
  exact h N h₀
