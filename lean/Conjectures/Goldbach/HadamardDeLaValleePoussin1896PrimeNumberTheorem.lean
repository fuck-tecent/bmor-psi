import Mathlib

theorem Conjectures.Goldbach.HadamardDeLaValleePoussin1896PrimeNumberTheorem : (letI := Classical.propDecidable;
(∀ t : ℝ, t ≠ 0 → riemannZeta (1 + (t : ℂ) * Complex.I) ≠ 0) ∧
Filter.Tendsto
  (fun N : ℕ => (Finset.sum (Finset.Icc 1 N) (fun n => ArithmeticFunction.vonMangoldt n)) / (N : ℝ))
  Filter.atTop (nhds 1) ∧
Filter.Tendsto
  (fun N : ℕ =>
    ((((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) / ((N : ℝ) / Real.log (N : ℝ))))
  Filter.atTop (nhds 1)) := by
  classical
  refine ⟨fun t _ => riemannZeta_ne_zero_of_one_le_re (by simp), ?_, ?_⟩
  · apply (Chebyshev.tendsto_psi_div_atTop.comp tendsto_natCast_atTop_atTop).congr
    intro N
    have h : Finset.Ioc 0 N = Finset.Icc 1 N := by ext k; simp only [Finset.mem_Ioc,Finset.mem_Icc]; omega
    simp [Function.comp_def,Chebyshev.psi,h]
  · have ht := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := 1) (a := 0) (by simp)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simp only [Nat.totient_one,Nat.cast_one,inv_one] at ht
    apply ht.congr
    intro N
    have h : (Finset.Ioc 0 N).filter (fun p => p.Prime ∧ p ≡ 0 [MOD 1]) =
        (Finset.Icc 2 N).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc,Nat.modEq_one,and_true]
      constructor
      · rintro ⟨⟨_,hp⟩,h⟩; exact ⟨⟨h.two_le,hp⟩,h⟩
      · rintro ⟨⟨hl,hp⟩,h⟩; exact ⟨⟨by omega,hp⟩,h⟩
    simp only [Function.comp_apply,Nat.floor_natCast,h,div_div_eq_mul_div]
    congr 4 <;> first | rfl | (ext p; simp only [Finset.mem_filter, Finset.mem_Icc]) | apply Subsingleton.elim
