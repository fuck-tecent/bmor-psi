import Mathlib
import Main
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaRiemannHypothesis
import Conjectures.Goldbach.KcShiftLem142LargeSieveShortFrequency.Core

/-!
Region K1z / K2 of the kernel plan: the Riemann zeta function away from its pole, the Euler
factor of the principal character, and the regularised principal L-function.
-/

namespace KcKer

open Complex

theorem zeta_rh : AnalyticNumberTheory.RiemannZeta.RiemannHypothesisProp :=
  AnalyticNumberTheory.RiemannZeta.riemannHypothesisProp_iff_mathlib.mpr riemannHypothesis

/-- Lindelof-type bound for zeta on Re s ≥ 3/4 away from the pole. -/
theorem zeta_bound (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 3 / 4 ≤ s.re →
    1 / 4 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ C * (2 + |s.im|) ^ ε := by
  obtain ⟨C1, hC1, h1⟩ :=
    AnalyticNumberTheory.RiemannZeta.riemannZeta_and_inv_bounds_of_riemannHypothesisProp zeta_rh
      (σ₀ := 3 / 4) (ε := ε) (by norm_num) hε
  obtain ⟨c, hc1, hc⟩ := right_bounds
  have hK : IsCompact (((Set.Icc (3 / 4 : ℝ) 2) ×ℂ (Set.Icc (-4 : ℝ) 4)) ∩
      {s : ℂ | 1 / 4 ≤ ‖s - 1‖}) := by
    refine (isCompact_Icc.reProdIm isCompact_Icc).inter_right ?_
    exact isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  have hcont : ContinuousOn riemannZeta (((Set.Icc (3 / 4 : ℝ) 2) ×ℂ (Set.Icc (-4 : ℝ) 4)) ∩
      {s : ℂ | 1 / 4 ≤ ‖s - 1‖}) := by
    intro s hs
    have hs1 : s ≠ 1 := by
      intro h
      have h2 : (1 : ℝ) / 4 ≤ ‖s - 1‖ := hs.2
      rw [h, sub_self, norm_zero] at h2
      norm_num at h2
    exact (differentiableAt_riemannZeta hs1).continuousAt.continuousWithinAt
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨C1 + |C2| + c, by positivity, ?_⟩
  intro s hs hs1
  have hbase : (1 : ℝ) ≤ 2 + |s.im| := by linarith [abs_nonneg s.im]
  have hpow : (1 : ℝ) ≤ (2 + |s.im|) ^ ε := Real.one_le_rpow hbase hε.le
  have hC2' : C2 ≤ |C2| := le_abs_self _
  have hC2n : 0 ≤ |C2| := abs_nonneg _
  by_cases ht : 4 ≤ |s.im|
  · have h2 := (h1 (σ := s.re) (t := s.im) hs ht).1
    rw [Complex.re_add_im, add_comm |s.im| 2] at h2
    have h3 : C1 * (2 + |s.im|) ^ ε ≤ (C1 + |C2| + c) * (2 + |s.im|) ^ ε :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have ht' : |s.im| ≤ 4 := le_of_lt (not_le.mp ht)
    by_cases h2 : s.re ≤ 2
    · have hmem : s ∈ ((Set.Icc (3 / 4 : ℝ) 2) ×ℂ (Set.Icc (-4 : ℝ) 4)) ∩
          {s : ℂ | 1 / 4 ≤ ‖s - 1‖} := by
        refine ⟨?_, hs1⟩
        rw [Complex.mem_reProdIm]
        exact ⟨⟨hs, h2⟩, abs_le.mp ht'⟩
      have h3 := hC2 s hmem
      have h4 : (C1 + |C2| + c) * 1 ≤ (C1 + |C2| + c) * (2 + |s.im|) ^ ε :=
        mul_le_mul_of_nonneg_left hpow (by linarith)
      linarith
    · have h3 := (hc 1 (1 : DirichletCharacter ℂ 1) s (by linarith)).1
      rw [DirichletCharacter.LFunction_modOne_eq] at h3
      have h4 : (C1 + |C2| + c) * 1 ≤ (C1 + |C2| + c) * (2 + |s.im|) ^ ε :=
        mul_le_mul_of_nonneg_left hpow (by linarith)
      linarith

/-- `2 ^ ω(n)` is at most a constant times any positive power of `n`. -/
theorem two_pow_omega_le (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n →
    (2 : ℝ) ^ n.primeFactors.card ≤ C * (n : ℝ) ^ ε := by
  classical
  set P : ℕ := ⌈(2 : ℝ) ^ (ε⁻¹)⌉₊ with hP
  refine ⟨2 ^ P, one_le_pow₀ (by norm_num), ?_⟩
  intro n hn
  have hper : ∀ p ∈ n.primeFactors,
      (2 : ℝ) ≤ (if (p : ℝ) ^ ε < 2 then 2 else 1) * (p : ℝ) ^ ε := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    have hpa : (1 : ℝ) ≤ (p : ℝ) ^ ε := Real.one_le_rpow hp1 hε.le
    by_cases h : (p : ℝ) ^ ε < 2
    · simp only [h, ite_true]
      linarith
    · simp only [h, ite_false, one_mul]
      exact le_of_not_gt h
  have h1 : (2 : ℝ) ^ n.primeFactors.card ≤
      ∏ p ∈ n.primeFactors, ((if (p : ℝ) ^ ε < 2 then (2 : ℝ) else 1) * (p : ℝ) ^ ε) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun p _ => by norm_num) hper
  have h2 : ∏ p ∈ n.primeFactors, (if (p : ℝ) ^ ε < 2 then (2 : ℝ) else 1) ≤ 2 ^ P := by
    rw [← Finset.prod_filter, Finset.prod_const]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have hsub : n.primeFactors.filter (fun p : ℕ => (p : ℝ) ^ ε < 2) ⊆ Finset.range P := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_range]
      have hlt : (p : ℝ) < (2 : ℝ) ^ (ε⁻¹) :=
        (Real.lt_rpow_inv_iff_of_pos (Nat.cast_nonneg p) (by norm_num : (0 : ℝ) ≤ 2) hε).mpr hp.2
      exact Nat.lt_ceil.mpr hlt
    exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_range P))
  have h3 : ∏ p ∈ n.primeFactors, (p : ℝ) ^ ε ≤ (n : ℝ) ^ ε := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    apply Real.rpow_le_rpow (Finset.prod_nonneg (fun p _ => by positivity)) _ hε.le
    have hd : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    have hd' : ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd
    rw [Nat.cast_prod] at hd'
    exact hd'
  rw [Finset.prod_mul_distrib] at h1
  have h4 : 0 ≤ ∏ p ∈ n.primeFactors, (p : ℝ) ^ ε :=
    Finset.prod_nonneg (fun p _ => by positivity)
  calc (2 : ℝ) ^ n.primeFactors.card
      ≤ (∏ p ∈ n.primeFactors, (if (p : ℝ) ^ ε < 2 then (2 : ℝ) else 1)) *
          ∏ p ∈ n.primeFactors, (p : ℝ) ^ ε := h1
    _ ≤ 2 ^ P * (n : ℝ) ^ ε := mul_le_mul h2 h3 h4 (by positivity)

theorem euler_factor_norm_le (q : ℕ) (s : ℂ) (hs : 0 ≤ s.re) :
    ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ (2 : ℝ) ^ q.primeFactors.card := by
  rw [norm_prod, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) ?_
  intro p hp
  have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
  have h1 : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp0]
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · exact_mod_cast hp0
    · simp only [Complex.neg_re]; linarith
  calc ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_one]; linarith

/-- residue of the principal L-function at 1 -/
noncomputable def cq (q : ℕ) [NeZero q] : ℂ := DirichletCharacter.LFunctionTrivChar₁ q 1

/-- the principal L-function minus its polar part, an entire function -/
noncomputable def Etriv (q : ℕ) [NeZero q] : ℂ → ℂ :=
  dslope (DirichletCharacter.LFunctionTrivChar₁ q) 1

theorem Etriv_differentiable (q : ℕ) [NeZero q] : Differentiable ℂ (Etriv q) := by
  have h := DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  rw [← differentiableOn_univ] at h ⊢
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr h

theorem cq_norm_le (q : ℕ) [NeZero q] : ‖cq q‖ ≤ 1 := by
  have h0 : cq q = ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹) := by
    simp [cq, DirichletCharacter.LFunctionTrivChar₁]
  rw [h0, norm_prod]
  apply Finset.prod_le_one₀ (fun p _ => norm_nonneg _)
  intro p hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have h1 : (1 - (p : ℂ)⁻¹) = (((1 - (p : ℝ)⁻¹ : ℝ)) : ℂ) := by push_cast; ring
  rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h2 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
  have h3 : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  constructor <;> linarith

theorem triv_decomp (q : ℕ) [NeZero q] (s : ℂ) (hs : s ≠ 1) :
    (1 : DirichletCharacter ℂ q).LFunction s = Etriv q s + cq q / (s - 1) := by
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have h1 : DirichletCharacter.LFunctionTrivChar₁ q s =
      (s - 1) * (1 : DirichletCharacter ℂ q).LFunction s := by
    simp [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
      DirichletCharacter.LFunctionTrivChar]
  unfold Etriv cq
  rw [dslope_of_ne _ hs, slope_def_field, h1]
  field_simp
  ring

/-- Bound for the regularised principal L-function away from the point 1. -/
theorem Etriv_bound (η' : ℝ) (hη' : 0 < η') : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (s : ℂ),
    3 / 4 ≤ s.re → 1 / 4 ≤ ‖s - 1‖ →
      ‖Etriv q s‖ ≤ C * ((q : ℝ) * (2 + |s.im|)) ^ η' := by
  obtain ⟨C1, hC1, hz⟩ := zeta_bound η' hη'
  obtain ⟨C2, hC2, hω⟩ := two_pow_omega_le η' hη'
  refine ⟨C2 * C1 + 4, by positivity, ?_⟩
  intro q _ s hs hs1
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
  have hsne : s ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hs1
    norm_num at hs1
  have hbase : 1 ≤ (q : ℝ) * (2 + |s.im|) := one_le_qt _ hq1 _ (abs_nonneg _)
  have hpow1 : 1 ≤ ((q : ℝ) * (2 + |s.im|)) ^ η' := Real.one_le_rpow hbase hη'.le
  have hdec := triv_decomp q s hsne
  have hE : Etriv q s = (1 : DirichletCharacter ℂ q).LFunction s - cq q / (s - 1) := by
    rw [hdec]; ring
  have hL : (1 : DirichletCharacter ℂ q).LFunction s =
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s :=
    DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hsne
  have hLb : ‖(1 : DirichletCharacter ℂ q).LFunction s‖ ≤
      C2 * C1 * ((q : ℝ) * (2 + |s.im|)) ^ η' := by
    rw [hL, norm_mul]
    have h1 := euler_factor_norm_le q s (by linarith)
    have h2 := hω q hq0
    have h3 := hz s hs hs1
    have h23 : (0 : ℝ) ≤ (2 + |s.im|) ^ η' := Real.rpow_nonneg (by linarith [abs_nonneg s.im]) _
    calc ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))‖ * ‖riemannZeta s‖
        ≤ (C2 * (q : ℝ) ^ η') * (C1 * (2 + |s.im|) ^ η') :=
          mul_le_mul (h1.trans h2) h3 (norm_nonneg _) (by positivity)
      _ = C2 * C1 * ((q : ℝ) * (2 + |s.im|)) ^ η' := by
          rw [Real.mul_rpow (by linarith) (by linarith [abs_nonneg s.im])]; ring
  have hpole : ‖cq q / (s - 1)‖ ≤ 4 := by
    rw [norm_div]
    have h0 : 0 < ‖s - 1‖ := by linarith
    rw [div_le_iff₀ h0]
    have := cq_norm_le q
    linarith
  calc ‖Etriv q s‖ ≤ ‖(1 : DirichletCharacter ℂ q).LFunction s‖ + ‖cq q / (s - 1)‖ := by
        rw [hE]; exact norm_sub_le _ _
    _ ≤ C2 * C1 * ((q : ℝ) * (2 + |s.im|)) ^ η' + 4 * ((q : ℝ) * (2 + |s.im|)) ^ η' := by
        have : (4 : ℝ) * 1 ≤ 4 * ((q : ℝ) * (2 + |s.im|)) ^ η' :=
          mul_le_mul_of_nonneg_left hpow1 (by norm_num)
        linarith
    _ = (C2 * C1 + 4) * ((q : ℝ) * (2 + |s.im|)) ^ η' := by ring

open Classical in
/-- the entire part of the L-function of a character -/
noncomputable def Freg {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if ξ = 1 then Etriv q else ξ.LFunction

open Classical in
/-- the residue at 1 of the L-function of a character -/
noncomputable def resq {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) : ℂ :=
  if ξ = 1 then cq q else 0

theorem Freg_differentiable {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) :
    Differentiable ℂ (Freg ξ) := by
  unfold Freg
  split_ifs with h
  · exact Etriv_differentiable q
  · exact ξ.differentiable_LFunction h

theorem resq_norm_le {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) : ‖resq ξ‖ ≤ 1 := by
  unfold resq
  split_ifs with h
  · exact cq_norm_le q
  · simp

theorem L_decomp {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (s : ℂ) (hs : s ≠ 1) :
    ξ.LFunction s = Freg ξ s + resq ξ / (s - 1) := by
  unfold Freg resq
  split_ifs with h
  · rw [h]; exact triv_decomp q s hs
  · simp

/-- Uniform bound for the entire part on Re s ≥ 3/4 away from the point 1. -/
theorem Freg_bound (η' : ℝ) (hη' : 0 < η') : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q) (s : ℂ),
      3 / 4 ≤ s.re → 1 / 4 ≤ ‖s - 1‖ →
        ‖Freg ξ s‖ ≤ C * ((q : ℝ) * (2 + |s.im|)) ^ η' := by
  obtain ⟨C1, hC1, h1⟩ := Etriv_bound η' hη'
  obtain ⟨C2, hC2, h2⟩ := lindelof_nonprincipal (1 / 8) η' (by norm_num) (by norm_num) hη'
  refine ⟨C1 + C2, by positivity, ?_⟩
  intro q _ ξ s hs hs1
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hbase : 1 ≤ (q : ℝ) * (2 + |s.im|) := one_le_qt _ hq1 _ (abs_nonneg _)
  have hpow0 : 0 ≤ ((q : ℝ) * (2 + |s.im|)) ^ η' := Real.rpow_nonneg (by linarith) _
  unfold Freg
  split_ifs with h
  · have := h1 q s hs hs1
    nlinarith
  · have := h2 q ξ h s (by linarith)
    nlinarith

end KcKer
