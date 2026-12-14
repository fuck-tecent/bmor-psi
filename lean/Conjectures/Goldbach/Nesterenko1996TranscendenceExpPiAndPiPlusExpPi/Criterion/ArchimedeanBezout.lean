import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.Criterion.ComplexSplitting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Archimedean Chow-Form Bézout Estimates (Zero-Integral Elementary Formulation)

Over `R₀ = ℤ`, for a point `ω : Fin 4 → ℂ` with `ω 0 = 1`, we define:
- `evalSkewC ω m`: polynomial substitution `u_{j, k} ↦ (S(s^{(j)}) · ω)_k` into `ℂ[s^{(0)}, ..., s^{(m-1)}]`.
- `chowNorm h𝔭 hdim := l1Norm ((chowForm h𝔭 hdim).map (Int.castRingHom ℂ))`
- `chowSkewNorm ω h𝔭 hdim := l1Norm (evalSkewC ω (m + 1) (chowForm h𝔭 hdim))`

Using ONLY `HeightNorm` (Weyl–Reznick–Bombieri + discrete Parseval) and `ComplexSplitting`
(Going-Up complex specialization + Lagrange identity + row-shear invariance), we prove:
1. `l1Norm_evalSkewC_Hlead_ge`: `l1Norm H ≤ l1Norm (evalSkewC ω m H)` for `H` independent of `u_{j, 0}`.
2. `chowSkewNorm_ge_of_mem`: lower bound on `chowSkewNorm ω h𝔭 hdim` from any homogeneous `B ∈ 𝔭`
   with `B(ω) ≠ 0` (also proving `chowSkewNorm > 0`).
3. `resultant_l1Norm_le` and `resultant_evalSkewC_l1Norm_le`: upper bounds on `l1Norm R` and
   `l1Norm (evalSkewC ω m R)` via the `ε → 0` continuous perturbation + `∏ (q₀ + ρ_σ) ≤ 2^d q₀ + ∏ ρ_σ`.
4. `archimedean_bezout_step` (`m = m' + 1`) and `archimedean_bezout_dim0` (`m = 0`).
-/

namespace Nesterenko1996.Criterion

open MvPolynomial Nesterenko1996.ChowForm

section SkewSubstitution

/-- Linear polynomial `(S(s^{(j)}) · ω)_k` in `MvPolynomial (Fin m × Fin 6) ℂ`. -/
noncomputable def skewLinPoly (ω : Fin 4 → ℂ) {m : ℕ} (j : Fin m) :
    Fin 4 → MvPolynomial (Fin m × Fin 6) ℂ
  | 0 => MvPolynomial.X (j, 0) * MvPolynomial.C (ω 1) +
         MvPolynomial.X (j, 1) * MvPolynomial.C (ω 2) +
         MvPolynomial.X (j, 2) * MvPolynomial.C (ω 3)
  | 1 => -(MvPolynomial.X (j, 0) * MvPolynomial.C (ω 0)) +
         MvPolynomial.X (j, 3) * MvPolynomial.C (ω 2) +
         MvPolynomial.X (j, 4) * MvPolynomial.C (ω 3)
  | 2 => -(MvPolynomial.X (j, 1) * MvPolynomial.C (ω 0)) -
         MvPolynomial.X (j, 3) * MvPolynomial.C (ω 1) +
         MvPolynomial.X (j, 5) * MvPolynomial.C (ω 3)
  | 3 => -(MvPolynomial.X (j, 2) * MvPolynomial.C (ω 0)) -
         MvPolynomial.X (j, 4) * MvPolynomial.C (ω 1) -
         MvPolynomial.X (j, 5) * MvPolynomial.C (ω 2)

/-- Skew-symmetric substitution `ℤ[u^{(0)}, ..., u^{(m-1)}] →+* ℂ[s^{(0)}, ..., s^{(m-1)}]`. -/
noncomputable def evalSkewC (ω : Fin 4 → ℂ) (m : ℕ) :
    MvPolynomial (Fin m × Fin 4) ℤ →+* MvPolynomial (Fin m × Fin 6) ℂ :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom ℂ))
    (fun p => skewLinPoly ω p.1 p.2)

lemma eval_skewLinPoly (ω : Fin 4 → ℂ) {m : ℕ} (s : Fin m × Fin 6 → ℂ) (j : Fin m) (k : Fin 4) :
    MvPolynomial.eval s (skewLinPoly ω j k) = skewVec ω (fun t => s (j, t)) k := by
  fin_cases k <;> simp [skewLinPoly, skewVec]

lemma eval_evalSkewC (ω : Fin 4 → ℂ) {m : ℕ} (s : Fin m × Fin 6 → ℂ)
    (P : MvPolynomial (Fin m × Fin 4) ℤ) :
    MvPolynomial.eval s (evalSkewC ω m P) =
      MvPolynomial.eval₂ (Int.castRingHom ℂ)
        (fun p => skewVec ω (fun t => s (p.1, t)) p.2) P := by
  have hcomp : (MvPolynomial.eval s).comp (evalSkewC ω m) =
      MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
        (fun p => skewVec ω (fun t => s (p.1, t)) p.2) := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp [evalSkewC]
    · rintro ⟨j, k⟩
      simp only [RingHom.comp_apply, evalSkewC, MvPolynomial.eval₂Hom_X', eval_skewLinPoly]
  exact RingHom.congr_fun hcomp P

lemma skewLinPoly_isHomogeneous (ω : Fin 4 → ℂ) {m : ℕ} (j : Fin m) (k : Fin 4) :
    (skewLinPoly ω j k).IsHomogeneous 1 := by
  have hX : ∀ t : Fin 6, (MvPolynomial.X (j, t) : MvPolynomial (Fin m × Fin 6) ℂ).IsHomogeneous 1 :=
    fun t => MvPolynomial.isHomogeneous_X ℂ (j, t)
  have hXC : ∀ (t : Fin 6) (c : ℂ), (MvPolynomial.X (j, t) * MvPolynomial.C c).IsHomogeneous 1 :=
    fun t c => by simpa using (hX t).mul (MvPolynomial.isHomogeneous_C _ c)
  fin_cases k
  · exact ((hXC 0 (ω 1)).add (hXC 1 (ω 2))).add (hXC 2 (ω 3))
  · exact ((hXC 0 (ω 0)).neg.add (hXC 3 (ω 2))).add (hXC 4 (ω 3))
  · exact ((hXC 1 (ω 0)).neg.sub (hXC 3 (ω 1))).add (hXC 5 (ω 3))
  · exact ((hXC 2 (ω 0)).neg.sub (hXC 4 (ω 1))).sub (hXC 5 (ω 2))

lemma evalSkewC_isHomogeneous (ω : Fin 4 → ℂ) {m d : ℕ}
    {P : MvPolynomial (Fin m × Fin 4) ℤ} (hP : P.IsHomogeneous d) :
    (evalSkewC ω m P).IsHomogeneous d := by
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd,
    Finsupp.prod_fintype _ _ (fun _ => by simp)]
  simp_rw [map_pow]
  have hdeg : ∑ p : Fin m × Fin 4, e p = d := by
    have hw := hP (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
  have hC : (evalSkewC ω m (MvPolynomial.C (P.coeff e))).IsHomogeneous 0 := by
    simp only [evalSkewC, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    exact MvPolynomial.isHomogeneous_C _ _
  have hprod : (∏ p : Fin m × Fin 4, (evalSkewC ω m (MvPolynomial.X p)) ^ e p).IsHomogeneous d := by
    rw [← hdeg]
    have hgen : ∀ s : Finset (Fin m × Fin 4),
        (∏ p ∈ s, (evalSkewC ω m (MvPolynomial.X p)) ^ e p).IsHomogeneous (∑ p ∈ s, e p) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one _ ℂ
      | @insert p s hp ih =>
        rw [Finset.prod_insert hp, Finset.sum_insert hp]
        have hp1 : (evalSkewC ω m (MvPolynomial.X p)).IsHomogeneous 1 := by
          simp only [evalSkewC, MvPolynomial.eval₂Hom_X']
          exact skewLinPoly_isHomogeneous ω p.1 p.2
        have hpow : ((evalSkewC ω m (MvPolynomial.X p)) ^ e p).IsHomogeneous (e p) := by
          simpa using hp1.pow (e p)
        exact hpow.mul ih
    exact hgen Finset.univ
  simpa using hC.mul hprod

lemma l1Norm_neg {σ : Type*} (P : MvPolynomial σ ℂ) : l1Norm (-P) = l1Norm P := by
  have h : -P = MvPolynomial.C (-1) * P := by simp
  rw [h, l1Norm_C_mul]
  simp

lemma l1Norm_sub_le {σ : Type*} (P Q : MvPolynomial σ ℂ) :
    l1Norm (P - Q) ≤ l1Norm P + l1Norm Q := by
  rw [sub_eq_add_neg]
  exact (l1Norm_add_le P (-Q)).trans (by rw [l1Norm_neg])

lemma l1Norm_X {σ : Type*} (i : σ) : l1Norm (MvPolynomial.X i : MvPolynomial σ ℂ) = 1 := by
  classical
  have hsupp : (MvPolynomial.X i : MvPolynomial σ ℂ).support = {Finsupp.single i 1} := by
    ext e
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X, Finset.mem_singleton]
    by_cases h : Finsupp.single i 1 = e
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [l1Norm, hsupp, Finset.sum_singleton, MvPolynomial.coeff_X, ite_eq_left rfl, norm_one]

lemma l1Norm_skewLinPoly_le (ω : Fin 4 → ℂ) {m : ℕ} (j : Fin m) (k : Fin 4) :
    l1Norm (skewLinPoly ω j k) ≤ 3 * vecNorm ω := by
  have hXC : ∀ (t : Fin 6) (r : Fin 4),
      l1Norm (MvPolynomial.X (j, t) * MvPolynomial.C (ω r) : MvPolynomial (Fin m × Fin 6) ℂ) ≤ vecNorm ω := by
    intro t r
    rw [mul_comm, l1Norm_C_mul, l1Norm_X, mul_one]
    exact norm_coord_le_vecNorm ω r
  have h3 : ∀ a b c : MvPolynomial (Fin m × Fin 6) ℂ,
      l1Norm a ≤ vecNorm ω → l1Norm b ≤ vecNorm ω → l1Norm c ≤ vecNorm ω →
      l1Norm (a + b + c) ≤ 3 * vecNorm ω := fun a b c ha hb hc => by
    have h1 := l1Norm_add_le (a + b) c
    have h2 := l1Norm_add_le a b
    linarith
  have h3s : ∀ a b c : MvPolynomial (Fin m × Fin 6) ℂ,
      l1Norm a ≤ vecNorm ω → l1Norm b ≤ vecNorm ω → l1Norm c ≤ vecNorm ω →
      l1Norm (a - b + c) ≤ 3 * vecNorm ω := fun a b c ha hb hc => by
    have h1 := l1Norm_add_le (a - b) c
    have h2 := l1Norm_sub_le a b
    linarith
  have h3ss : ∀ a b c : MvPolynomial (Fin m × Fin 6) ℂ,
      l1Norm a ≤ vecNorm ω → l1Norm b ≤ vecNorm ω → l1Norm c ≤ vecNorm ω →
      l1Norm (a - b - c) ≤ 3 * vecNorm ω := fun a b c ha hb hc => by
    have h1 := l1Norm_sub_le (a - b) c
    have h2 := l1Norm_sub_le a b
    linarith
  fin_cases k
  · exact h3 _ _ _ (hXC 0 1) (hXC 1 2) (hXC 2 3)
  · exact h3 _ _ _ (by rw [l1Norm_neg]; exact hXC 0 0) (hXC 3 2) (hXC 4 3)
  · exact h3s _ _ _ (by rw [l1Norm_neg]; exact hXC 1 0) (hXC 3 1) (hXC 5 3)
  · exact h3ss _ _ _ (by rw [l1Norm_neg]; exact hXC 2 0) (hXC 4 1) (hXC 5 2)

lemma l1Norm_sum_le {ι σ : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) :
    l1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1Norm_add_le _ _).trans (add_le_add le_rfl ih)

lemma l1Norm_prod_le {ι σ : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) :
    l1Norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, l1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have h1 : (1 : MvPolynomial σ ℂ) = MvPolynomial.C 1 := by simp
    rw [h1, l1Norm_C, norm_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (l1Norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (l1Norm_nonneg _))

lemma l1Norm_pow_le {σ : Type*} (P : MvPolynomial σ ℂ) (n : ℕ) :
    l1Norm (P ^ n) ≤ (l1Norm P) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    have h1 : (1 : MvPolynomial σ ℂ) = MvPolynomial.C 1 := by simp
    rw [h1, l1Norm_C, norm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (l1Norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (l1Norm_nonneg _))

/-- Upper bound `l1Norm (evalSkewC ω m P) ≤ (3 * vecNorm ω)^d * l1Norm (P.map ℤ→ℂ)` for
homogeneous `P` of total degree `d`. -/
lemma l1Norm_evalSkewC_le (ω : Fin 4 → ℂ) {m d : ℕ}
    {P : MvPolynomial (Fin m × Fin 4) ℤ} (hP : P.IsHomogeneous d) :
    l1Norm (evalSkewC ω m P) ≤ (3 * vecNorm ω) ^ d * l1Norm (P.map (Int.castRingHom ℂ)) := by
  have hmap_supp : (P.map (Int.castRingHom ℂ)).support = P.support := by
    ext e
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
  have hmap_norm : l1Norm (P.map (Int.castRingHom ℂ)) = ∑ e ∈ P.support, ‖((P.coeff e : ℤ) : ℂ)‖ := by
    rw [l1Norm, hmap_supp]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.coeff_map]; rfl
  rw [hmap_norm, Finset.mul_sum]
  conv_lhs => rw [P.as_sum, map_sum]
  refine (l1Norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
  rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd,
    Finsupp.prod_fintype _ _ (fun _ => by simp)]
  simp_rw [map_pow]
  have hC : evalSkewC ω m (MvPolynomial.C (P.coeff e)) = MvPolynomial.C ((P.coeff e : ℤ) : ℂ) := by
    simp [evalSkewC]
  rw [hC, l1Norm_C_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hdeg : ∑ p : Fin m × Fin 4, e p = d := by
    have hw := hP (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
  calc l1Norm (∏ p : Fin m × Fin 4, (evalSkewC ω m (MvPolynomial.X p)) ^ e p)
      ≤ ∏ p : Fin m × Fin 4, l1Norm ((evalSkewC ω m (MvPolynomial.X p)) ^ e p) := l1Norm_prod_le _ _
    _ ≤ ∏ p : Fin m × Fin 4, (3 * vecNorm ω) ^ e p := by
        have hfac : ∀ p : Fin m × Fin 4,
            l1Norm ((evalSkewC ω m (MvPolynomial.X p)) ^ e p) ≤ (3 * vecNorm ω) ^ e p := fun p => by
          refine (l1Norm_pow_le _ _).trans (pow_le_pow_left₀ (l1Norm_nonneg _) ?_ _)
          simp only [evalSkewC, MvPolynomial.eval₂Hom_X']
          exact l1Norm_skewLinPoly_le ω p.1 p.2
        have hgen : ∀ s : Finset (Fin m × Fin 4),
            ∏ p ∈ s, l1Norm ((evalSkewC ω m (MvPolynomial.X p)) ^ e p) ≤
            ∏ p ∈ s, (3 * vecNorm ω) ^ e p := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert p s hp ih =>
            rw [Finset.prod_insert hp, Finset.prod_insert hp]
            exact mul_le_mul (hfac p) ih (Finset.prod_nonneg fun _ _ => l1Norm_nonneg _)
              (pow_nonneg (mul_nonneg (by norm_num) (vecNorm_nonneg ω)) _)
        exact hgen Finset.univ
    _ = (3 * vecNorm ω) ^ d := by rw [Finset.prod_pow_eq_pow_sum, hdeg]

/-- For `ω 0 = 1` and any `H : R1 ℤ m` independent of `u_{j, 0}`, we have
`l1Norm (H.map ℤ→ℂ) ≤ l1Norm (evalSkewC ω m H)`. -/
lemma l1Norm_evalSkewC_Hlead_ge {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1) {m : ℕ}
    {H : R1 ℤ m} (hHindep : ∀ j : Fin m, ∀ e ∈ H.support, e (j, 0) = 0) :
    l1Norm (H.map (Int.castRingHom ℂ)) ≤ l1Norm (evalSkewC ω m H) := by
  -- Substitute `s_{j, 0} ↦ -u_{j, 1}`, `s_{j, 1} ↦ -u_{j, 2}`, `s_{j, 2} ↦ -u_{j, 3}`, `s_{j, 3..5} ↦ 0`
  let back : MvPolynomial (Fin m × Fin 6) ℂ →ₐ[ℂ] MvPolynomial (Fin m × Fin 4) ℂ :=
    MvPolynomial.aeval fun p : Fin m × Fin 6 =>
      if p.2 = 0 then -MvPolynomial.X (p.1, 1)
      else if p.2 = 1 then -MvPolynomial.X (p.1, 2)
      else if p.2 = 2 then -MvPolynomial.X (p.1, 3)
      else 0
  have hback_skew : ∀ (j : Fin m) (i : Fin 3),
      back (skewLinPoly ω j i.succ) = MvPolynomial.X (j, i.succ) := by
    intro j i
    fin_cases i <;> simp [back, skewLinPoly, hω0]
  have hrecover : back (evalSkewC ω m H) = H.map (Int.castRingHom ℂ) := by
    conv_lhs => rw [H.as_sum, map_sum, map_sum]
    conv_rhs => rw [H.as_sum, map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, map_finsuppProd, map_finsuppProd,
      map_finsuppProd, Finsupp.prod_fintype _ _ (fun _ => by simp),
      Finsupp.prod_fintype _ _ (fun _ => by simp)]
    simp_rw [map_pow]
    congr 1
    · simp [evalSkewC, back]
    · refine Finset.prod_congr rfl fun p _ => ?_
      rcases p with ⟨j, k⟩
      refine Fin.cases ?_ (fun i => ?_) k
      · rw [hHindep j e he, pow_zero, pow_zero]
      · simp only [evalSkewC, MvPolynomial.eval₂Hom_X', hback_skew, MvPolynomial.map_X]
  -- Each generator of `back` has `l1Norm ≤ 1`, so `l1Norm (back G) ≤ l1Norm G`!
  have hback_le : ∀ G : MvPolynomial (Fin m × Fin 6) ℂ, l1Norm (back G) ≤ l1Norm G := by
    intro G
    conv_lhs => rw [G.as_sum, map_sum]
    refine (l1Norm_sum_le _ _).trans ?_
    rw [l1Norm]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd,
      Finsupp.prod_fintype _ _ (fun _ => by simp)]
    simp_rw [map_pow]
    have hC : back (MvPolynomial.C (G.coeff e)) = MvPolynomial.C (G.coeff e) := by simp [back]
    rw [hC, l1Norm_C_mul]
    have hprod1 : l1Norm (∏ p : Fin m × Fin 6, back (MvPolynomial.X p) ^ e p) ≤ 1 := by
      refine (l1Norm_prod_le _ _).trans ?_
      have hfac : ∀ p : Fin m × Fin 6, l1Norm (back (MvPolynomial.X p) ^ e p) ≤ 1 := fun p => by
        refine (l1Norm_pow_le _ _).trans (pow_le_one₀ (l1Norm_nonneg _) ?_)
        rcases p with ⟨j, t⟩
        fin_cases t <;> simp [back, l1Norm_neg, l1Norm_X, l1Norm_zero]
      have hgen : ∀ s : Finset (Fin m × Fin 6),
          ∏ p ∈ s, l1Norm (back (MvPolynomial.X p) ^ e p) ≤ 1 := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert p s hp ih =>
          rw [Finset.prod_insert hp]
          exact (mul_le_mul_of_nonneg_right (hfac p)
            (Finset.prod_nonneg fun _ _ => l1Norm_nonneg _)).trans (by simpa using ih)
      exact hgen Finset.univ
    exact (mul_le_mul_of_nonneg_left hprod1 (norm_nonneg _)).trans (by rw [mul_one])
  rw [← hrecover]
  exact hback_le (evalSkewC ω m H)

end SkewSubstitution

section CoreProductInequality

private lemma prod_le_one_of_le_one {ι : Type*} (s : Finset ι) (ρ : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ ρ i) (h1 : ∀ i ∈ s, ρ i ≤ 1) : ∏ i ∈ s, ρ i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hb iht =>
    rw [Finset.prod_insert hb]
    have hb1 := h1 b (Finset.mem_insert_self b t)
    have ht0 : 0 ≤ ∏ i ∈ t, ρ i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 := iht (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
                    (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    exact (mul_le_mul_of_nonneg_right hb1 ht0).trans (by simpa using ht1)

/-- Elementary product inequality: for `0 ≤ q₀ ≤ 1` and `∀ i ∈ s, 0 ≤ ρ i ≤ 1`,
`∏ i ∈ s, (q₀ + ρ i) ≤ (2 ^ s.card - 1) * q₀ + ∏ i ∈ s, ρ i`. -/
lemma prod_add_le_two_pow_mul_add_prod {ι : Type*} (s : Finset ι) {q₀ : ℝ}
    (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1) (ρ : ι → ℝ)
    (hρ0 : ∀ i ∈ s, 0 ≤ ρ i) (hρ1 : ∀ i ∈ s, ρ i ≤ 1) :
    ∏ i ∈ s, (q₀ + ρ i) ≤ ((2 : ℝ) ^ s.card - 1) * q₀ + ∏ i ∈ s, ρ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have ha0 : 0 ≤ ρ a := hρ0 a (Finset.mem_insert_self a s)
    have ha1 : ρ a ≤ 1 := hρ1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ ρ i := fun i hi => hρ0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, ρ i ≤ 1 := fun i hi => hρ1 i (Finset.mem_insert_of_mem hi)
    have hih := ih hs0 hs1
    have hprod_le : ∏ i ∈ s, ρ i ≤ 1 := prod_le_one_of_le_one s ρ hs0 hs1
    have hstep1 : (q₀ + ρ a) * ∏ i ∈ s, (q₀ + ρ i) ≤
        (q₀ + ρ a) * (((2 : ℝ) ^ s.card - 1) * q₀ + ∏ i ∈ s, ρ i) :=
      mul_le_mul_of_nonneg_left hih (add_nonneg hq₀0 ha0)
    have h2pow : (0 : ℝ) ≤ (2 : ℝ) ^ s.card - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ s.card := one_le_pow₀ (by norm_num)
      linarith
    have hq_sq : q₀ ^ 2 ≤ q₀ := by rw [sq]; exact mul_le_of_le_one_right hq₀0 hq₀1
    have h1 : q₀ * (((2 : ℝ) ^ s.card - 1) * q₀) ≤ ((2 : ℝ) ^ s.card - 1) * q₀ := by
      have : q₀ * (((2 : ℝ) ^ s.card - 1) * q₀) = ((2 : ℝ) ^ s.card - 1) * q₀ ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hq_sq h2pow
    have h2 : q₀ * ∏ i ∈ s, ρ i ≤ q₀ := mul_le_of_le_one_right hq₀0 hprod_le
    have h3 : ρ a * (((2 : ℝ) ^ s.card - 1) * q₀) ≤ ((2 : ℝ) ^ s.card - 1) * q₀ :=
      mul_le_of_le_one_left (mul_nonneg h2pow hq₀0) ha1
    linarith

end CoreProductInequality

section PointwiseFischerBounds

/-- `L¹` coefficient norm of the Chow form of `𝔭` over `ℤ`. -/
noncomputable def chowNorm {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) : ℝ :=
  l1Norm ((chowForm h𝔭 hdim).map (Int.castRingHom ℂ))

/-- `L¹` coefficient norm of the skew-evaluated Chow form at `ω`. -/
noncomputable def chowSkewNorm (ω : Fin 4 → ℂ) {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) : ℝ :=
  l1Norm (evalSkewC ω (m + 1) (chowForm h𝔭 hdim))

lemma chowNorm_ge_one {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) :
    1 ≤ chowNorm h𝔭 hdim :=
  l1Norm_ge_one_of_int_ne_zero (chowForm_ne_zero h𝔭 hdim)

lemma chowForm_isHomogeneous_total {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) :
    (chowForm h𝔭 hdim).IsHomogeneous ((m + 1) * chowDeg h𝔭 hdim) := by
  intro e he
  have hrow : ∀ j : Fin (m + 1), ∑ k : Fin 4, e (j, k) = chowDeg h𝔭 hdim := fun j => by
    have hw := chowForm_isWeightedHomogeneous h𝔭 hdim j he
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
    simp only [rowWeight, smul_eq_mul, mul_ite, mul_one, mul_zero] at hw
    rw [Fintype.sum_prod_type] at hw
    have hinner : ∀ x : Fin (m + 1), (∑ k : Fin 4, if x = j then e (x, k) else 0) =
        if x = j then ∑ k : Fin 4, e (x, k) else 0 := fun x => by split_ifs <;> simp
    simp_rw [hinner] at hw
    simpa [Finset.sum_ite_eq'] using hw
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Fintype.sum_prod_type, hrow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]

lemma chowSkewNorm_le (ω : Fin 4 → ℂ) {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) :
    chowSkewNorm ω h𝔭 hdim ≤ (3 * vecNorm ω) ^ ((m + 1) * chowDeg h𝔭 hdim) * chowNorm h𝔭 hdim :=
  l1Norm_evalSkewC_le ω (chowForm_isHomogeneous_total h𝔭 hdim)

/-- Last-row specialization `F_𝔭(u, X) ∈ MvPolynomial (Fin 4) ℂ` for fixed first `m` rows `u`. -/
noncomputable def chowLastPoly {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) (u : Fin m × Fin 4 → ℂ) :
    MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.eval₂ (MvPolynomial.C.comp (Int.castRingHom ℂ))
    (fun p => Fin.lastCases (MvPolynomial.X p.2) (fun j => MvPolynomial.C (u (j, p.2))) p.1)
    (chowForm h𝔭 hdim)

/-- Last-row skew specialization `F_𝔭(u, skewVec ω S) ∈ MvPolynomial (Fin 6) ℂ` for fixed `u`. -/
noncomputable def chowLastSkewPoly (ω : Fin 4 → ℂ) {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) (u : Fin m × Fin 4 → ℂ) :
    MvPolynomial (Fin 6) ℂ :=
  MvPolynomial.eval₂ (MvPolynomial.C.comp (Int.castRingHom ℂ))
    (fun p => Fin.lastCases
      (MvPolynomial.rename (fun q : Fin 1 × Fin 6 => q.2) (skewLinPoly ω (0 : Fin 1) p.2))
      (fun j => MvPolynomial.C (u (j, p.2))) p.1)
    (chowForm h𝔭 hdim)

lemma eval_chowLastPoly {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    (u : Fin m × Fin 4 → ℂ) (x : Fin 4 → ℂ) :
    MvPolynomial.eval x (chowLastPoly h𝔭 hdim u) =
      MvPolynomial.eval₂ (Int.castRingHom ℂ)
        (fun p => Fin.lastCases x (fun j k => u (j, k)) p.1 p.2) (chowForm h𝔭 hdim) := by
  have hcomp : (MvPolynomial.eval x).comp
      (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom ℂ))
        (fun p : Fin (m + 1) × Fin 4 =>
          Fin.lastCases (MvPolynomial.X p.2) (fun j => MvPolynomial.C (u (j, p.2))) p.1)) =
      MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
        (fun p => Fin.lastCases x (fun j k => u (j, k)) p.1 p.2) := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · rintro ⟨j, k⟩
      refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp
  exact RingHom.congr_fun hcomp (chowForm h𝔭 hdim)

lemma eval_chowLastSkewPoly (ω : Fin 4 → ℂ) {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    (u : Fin m × Fin 4 → ℂ) (s : Fin 6 → ℂ) :
    MvPolynomial.eval s (chowLastSkewPoly ω h𝔭 hdim u) =
      MvPolynomial.eval₂ (Int.castRingHom ℂ)
        (fun p => Fin.lastCases (skewVec ω s) (fun j k => u (j, k)) p.1 p.2) (chowForm h𝔭 hdim) := by
  have hcomp : (MvPolynomial.eval s).comp
      (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom ℂ))
        (fun p : Fin (m + 1) × Fin 4 =>
          Fin.lastCases
            (MvPolynomial.rename (fun q : Fin 1 × Fin 6 => q.2) (skewLinPoly ω (0 : Fin 1) p.2))
            (fun j => MvPolynomial.C (u (j, p.2))) p.1)) =
      MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
        (fun p => Fin.lastCases (skewVec ω s) (fun j k => u (j, k)) p.1 p.2) := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · rintro ⟨j, k⟩
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Fin.lastCases_last,
          MvPolynomial.eval_rename]
        exact eval_skewLinPoly ω (fun q : Fin 1 × Fin 6 => s q.2) 0 k
      · simp
  exact RingHom.congr_fun hcomp (chowForm h𝔭 hdim)

lemma fischerSq_linearForm {σ : Type*} [Fintype σ] (v : σ → ℂ) :
    fischerSq (∑ i : σ, MvPolynomial.C (v i) * MvPolynomial.X i) = ∑ i : σ, ‖v i‖ ^ 2 := by
  classical
  set L : MvPolynomial σ ℂ := ∑ i : σ, MvPolynomial.C (v i) * MvPolynomial.X i
  have hcoeff : ∀ e : σ →₀ ℕ, L.coeff e = ∑ i : σ, if Finsupp.single i 1 = e then v i else 0 := fun e => by
    change (MvPolynomial.lcoeff ℂ e) L = _
    dsimp only [L]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs <;> simp
  have hsupp : L.support ⊆ Finset.univ.image (fun i : σ => Finsupp.single i 1) := by
    intro e he
    have hc : L.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    rw [hcoeff] at hc
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have heq : Finsupp.single i 1 = e := by by_contra hne; simp [hne] at hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩
  rw [fischerSq, Finset.sum_subset hsupp (fun e _ hnot => by
    rw [Finsupp.notMem_support_iff.mp hnot, norm_zero, sq, mul_zero, mul_zero]),
    Finset.sum_image (fun i _ j _ h => by
      have hi := DFunLike.congr_fun h i
      by_contra hne
      simp [hne] at hi)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmf : multiFact (Finsupp.single i 1) = 1 := by
    dsimp only [multiFact]
    refine Finset.prod_eq_one fun j _ => ?_
    by_cases hij : j = i
    · subst hij; simp
    · simp [Ne.symm hij]
  have hci : L.coeff (Finsupp.single i 1) = v i := by
    rw [hcoeff, Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      have hne_s : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun h => by
        have := DFunLike.congr_fun h j
        simp [hne] at this
      simp [hne_s]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  rw [hmf, hci]; simp

lemma mvPoly_eq_zero_of_eval_eq_zero {σ : Type*} [Fintype σ] {P : MvPolynomial σ ℂ}
    (h : ∀ x : σ → ℂ, MvPolynomial.eval x P = 0) : P = 0 := by
  ext e
  set B := P.totalDegree + 1
  have hdeg : ∀ u ∈ P.support, ∀ i : σ, u i < B := fun u hu i => by
    have h1 : u i ≤ u.sum fun _ n => n := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact Finset.single_le_sum (f := fun j => u j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : (u.sum fun _ n => n) ≤ P.totalDegree := MvPolynomial.le_totalDegree hu
    omega
  have hle : ‖P.coeff e‖ ≤ 0 := norm_coeff_le_sup_rootsOfUnity (B := B) (by omega) P
    hdeg le_rfl (fun r => by rw [h, norm_zero]) e
  simpa using norm_le_zero_iff.mp hle

/-- Pointwise Fischer bounds at any `u : Fin m × Fin 4 → ℂ` with `chowLead(u) ≠ 0`:
for the `d` complex points `z` on `V(𝔭)` from `chowForm_resultant_eval_complex`,
`M_u := ‖c(u)‖ * ∏_σ vecNorm(z σ)` satisfies BOTH
`M_u ≤ √(d!) * l1Norm (chowLastPoly u)` AND
`M_u * (vecNorm ω)^d * ∏_σ pluckerDist ω (z σ) ≤ √(d!) * l1Norm (chowLastSkewPoly ω u)`. -/
lemma pointwise_fischer_and_resultant_at_good_u {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1)
    {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)} (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    {D : ℕ} (hD : 1 ≤ D) {Q : MvPolynomial (Fin 4) ℤ} (hQ_hom : Q.IsHomogeneous D)
    (u : Fin m × Fin 4 → ℂ)
    (hlead : MvPolynomial.eval₂ (Int.castRingHom ℂ) u (chowLead h𝔭 hdim) ≠ 0) :
    let d := chowDeg h𝔭 hdim
    let QC := Q.map (Int.castRingHom ℂ)
    let P_u := chowLastPoly h𝔭 hdim u
    let Q_u := chowLastSkewPoly ω h𝔭 hdim u
    let q₀ : ℝ :=
      if l1Norm QC = 0 then 0
      else min 1 (‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D))
    ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) u (resultant h𝔭 hdim hQ_hom)‖ ≤
      (Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
        (l1Norm P_u) ^ (D - 1) * ((2 : ℝ) ^ d * q₀ * l1Norm P_u + l1Norm Q_u) ∧
    ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) u (resultant h𝔭 hdim hQ_hom)‖ ≤
      (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
        (l1Norm P_u) ^ D := by
  intro d QC P_u Q_u q₀
  have hω_ge1 : 1 ≤ vecNorm ω := by
    have h := norm_coord_le_vecNorm ω 0
    rwa [hω0, norm_one] at h
  have hω_pos : 0 < vecNorm ω := lt_of_lt_of_le zero_lt_one hω_ge1
  obtain ⟨z, hz0, _, hchow_ev, hres_ev⟩ := chowForm_resultant_eval_complex h𝔭 hdim hQ_hom u hlead
  set cu := MvPolynomial.eval₂ (Int.castRingHom ℂ) u (chowLead h𝔭 hdim)
  set M_u : ℝ := ‖cu‖ * ∏ σ : Fin d, vecNorm (z σ)
  have hz_pos : ∀ σ : Fin d, 0 < vecNorm (z σ) := fun σ =>
    vecNorm_pos_of_ne_zero ⟨0, by rw [hz0 σ]; exact one_ne_zero⟩
  -- 1. Polynomial identities `P_u = C cu * ∏_σ L_σ` and `Q_u = C cu * ∏_σ K_σ`!
  have hPu_eq : P_u = MvPolynomial.C cu * ∏ σ : Fin d, ∑ k : Fin 4, MvPolynomial.C (z σ k) * MvPolynomial.X k := by
    apply sub_eq_zero.mp
    refine mvPoly_eq_zero_of_eval_eq_zero fun x => ?_
    rw [map_sub, eval_chowLastPoly, hchow_ev, map_mul, MvPolynomial.eval_C, map_prod]
    have hfac : ∀ σ : Fin d,
        MvPolynomial.eval x (∑ k : Fin 4, MvPolynomial.C (z σ k) * MvPolynomial.X k) =
          ∑ k : Fin 4, x k * z σ k := fun σ => by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by
        rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]
    rw [Finset.prod_congr rfl (fun σ _ => hfac σ), sub_self]
  have hQu_eq : Q_u = MvPolynomial.C cu * ∏ σ : Fin d,
      ∑ t : Fin 6, MvPolynomial.C (plucker ω (z σ) t) * MvPolynomial.X t := by
    apply sub_eq_zero.mp
    refine mvPoly_eq_zero_of_eval_eq_zero fun s => ?_
    rw [map_sub, eval_chowLastSkewPoly, hchow_ev, map_mul, MvPolynomial.eval_C, map_prod]
    have hfac : ∀ σ : Fin d,
        MvPolynomial.eval s (∑ t : Fin 6, MvPolynomial.C (plucker ω (z σ) t) * MvPolynomial.X t) =
          ∑ k : Fin 4, skewVec ω s k * z σ k := fun σ => by
      rw [map_sum, dot_skewVec_eq_dot_plucker]
      refine Finset.sum_congr rfl fun t _ => by
        rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]
    rw [Finset.prod_congr rfl (fun σ _ => hfac σ), sub_self]
  -- 2. Apply `fischerSq_prod_ge` to `P_u` and `Q_u`!
  have hLin_hom : ∀ {ι : Type} [Fintype ι] (v : ι → ℂ),
      (∑ i : ι, MvPolynomial.C (v i) * MvPolynomial.X i).IsHomogeneous 1 := fun v =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
      simpa using (MvPolynomial.isHomogeneous_C _ (v i)).mul (MvPolynomial.isHomogeneous_X ℂ i)
  have hPu_hom : P_u.IsHomogeneous d := by
    rw [hPu_eq]
    have hprod_hom : (∏ σ : Fin d, ∑ k : Fin 4, MvPolynomial.C (z σ k) * MvPolynomial.X k).IsHomogeneous d := by
      have hgen : ∀ s : Finset (Fin d),
          (∏ σ ∈ s, ∑ k : Fin 4, MvPolynomial.C (z σ k) * MvPolynomial.X k).IsHomogeneous s.card := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simpa using MvPolynomial.isHomogeneous_one _ ℂ
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
          exact (hLin_hom (z a)).mul ih
      simpa using hgen Finset.univ
    simpa using (MvPolynomial.isHomogeneous_C _ cu).mul hprod_hom
  have hQu_hom : Q_u.IsHomogeneous d := by
    rw [hQu_eq]
    have hprod_hom : (∏ σ : Fin d, ∑ t : Fin 6, MvPolynomial.C (plucker ω (z σ) t) * MvPolynomial.X t).IsHomogeneous d := by
      have hgen : ∀ s : Finset (Fin d),
          (∏ σ ∈ s, ∑ t : Fin 6, MvPolynomial.C (plucker ω (z σ) t) * MvPolynomial.X t).IsHomogeneous s.card := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simpa using MvPolynomial.isHomogeneous_one _ ℂ
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
          exact (hLin_hom (plucker ω (z a))).mul ih
      simpa using hgen Finset.univ
    simpa using (MvPolynomial.isHomogeneous_C _ cu).mul hprod_hom
  have hM_le_P : M_u ≤ Real.sqrt (d.factorial : ℝ) * l1Norm P_u := by
    have hsq : M_u ^ 2 ≤ (Real.sqrt (d.factorial : ℝ) * l1Norm P_u) ^ 2 := by
      rw [mul_pow (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _)]
      calc M_u ^ 2
          = ‖cu‖ ^ 2 * ∏ σ : Fin d, vecNormSq (z σ) := by
            dsimp only [M_u]; rw [mul_pow, ← Finset.prod_pow]
            congr 1; refine Finset.prod_congr rfl fun σ _ => Real.sq_sqrt (vecNormSq_nonneg _)
        _ = ‖cu‖ ^ 2 * ∏ σ : Fin d, fischerSq (∑ k : Fin 4, MvPolynomial.C (z σ k) * MvPolynomial.X k) := by
            congr 1; refine Finset.prod_congr rfl fun σ _ => (fischerSq_linearForm (z σ)).symm
        _ ≤ ‖cu‖ ^ 2 * fischerSq (∏ σ : Fin d, ∑ k : Fin 4, MvPolynomial.C (z σ k) * MvPolynomial.X k) :=
            mul_le_mul_of_nonneg_left (fischerSq_prod_ge Finset.univ _ (fun _ => 1)
              (fun σ _ => hLin_hom (z σ))) (sq_nonneg _)
        _ = fischerSq P_u := by rw [hPu_eq, fischerSq_C_mul]
        _ ≤ (d.factorial : ℝ) * (l1Norm P_u) ^ 2 := fischerSq_le_factorial_mul_l1Norm_sq hPu_hom
    have hL : 0 ≤ M_u := mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => vecNorm_nonneg _)
    have hR : 0 ≤ Real.sqrt (d.factorial : ℝ) * l1Norm P_u :=
      mul_nonneg (Real.sqrt_nonneg _) (l1Norm_nonneg _)
    nlinarith
  have hMρ_le_Q : M_u * ∏ σ : Fin d, pluckerDist ω (z σ) ≤ Real.sqrt (d.factorial : ℝ) * l1Norm Q_u := by
    have hsq : (M_u * ∏ σ : Fin d, pluckerDist ω (z σ)) ^ 2 ≤ (Real.sqrt (d.factorial : ℝ) * l1Norm Q_u) ^ 2 := by
      rw [mul_pow (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _)]
      have hterm : ∀ σ : Fin d,
          (vecNorm (z σ) * pluckerDist ω (z σ)) ^ 2 ≤ pluckerNormSq ω (z σ) := fun σ => by
        have hcancel : vecNorm (z σ) * pluckerDist ω (z σ) = pluckerNorm ω (z σ) / vecNorm ω := by
          rw [pluckerDist]; field_simp [(hz_pos σ).ne']
        rw [hcancel, div_pow, pluckerNorm, Real.sq_sqrt (pluckerNormSq_nonneg _ _)]
        exact div_le_self (pluckerNormSq_nonneg _ _) (one_le_pow₀ hω_ge1)
      have hprod_le : (∏ σ : Fin d, (vecNorm (z σ) * pluckerDist ω (z σ)) ^ 2) ≤
          ∏ σ : Fin d, pluckerNormSq ω (z σ) := by
        have hgen : ∀ s : Finset (Fin d),
            ∏ σ ∈ s, (vecNorm (z σ) * pluckerDist ω (z σ)) ^ 2 ≤ ∏ σ ∈ s, pluckerNormSq ω (z σ) := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hterm a) ih (Finset.prod_nonneg fun _ _ => sq_nonneg _)
              (pluckerNormSq_nonneg _ _)
        exact hgen Finset.univ
      calc (M_u * ∏ σ : Fin d, pluckerDist ω (z σ)) ^ 2
          = ‖cu‖ ^ 2 * ∏ σ : Fin d, (vecNorm (z σ) * pluckerDist ω (z σ)) ^ 2 := by
            dsimp only [M_u]; rw [mul_assoc, ← Finset.prod_mul_distrib, mul_pow, ← Finset.prod_pow]
        _ ≤ ‖cu‖ ^ 2 * ∏ σ : Fin d, pluckerNormSq ω (z σ) :=
            mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _)
        _ = ‖cu‖ ^ 2 * ∏ σ : Fin d, fischerSq (∑ t : Fin 6, MvPolynomial.C (plucker ω (z σ) t) * MvPolynomial.X t) := by
            congr 1; refine Finset.prod_congr rfl fun σ _ => (fischerSq_linearForm (plucker ω (z σ))).symm
        _ ≤ ‖cu‖ ^ 2 * fischerSq (∏ σ : Fin d, ∑ t : Fin 6, MvPolynomial.C (plucker ω (z σ) t) * MvPolynomial.X t) :=
            mul_le_mul_of_nonneg_left (fischerSq_prod_ge Finset.univ _ (fun _ => 1)
              (fun σ _ => hLin_hom (plucker ω (z σ)))) (sq_nonneg _)
        _ = fischerSq Q_u := by rw [hQu_eq, fischerSq_C_mul]
        _ ≤ (d.factorial : ℝ) * (l1Norm Q_u) ^ 2 := fischerSq_le_factorial_mul_l1Norm_sq hQu_hom
    have hL : 0 ≤ M_u * ∏ σ : Fin d, pluckerDist ω (z σ) :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => vecNorm_nonneg _))
        (Finset.prod_nonneg fun _ _ => pluckerDist_nonneg _ _)
    have hR : 0 ≤ Real.sqrt (d.factorial : ℝ) * l1Norm Q_u :=
      mul_nonneg (Real.sqrt_nonneg _) (l1Norm_nonneg _)
    nlinarith
  -- 3. Combine with `norm_eval_le_of_pluckerDist` and `prod_add_le_two_pow_mul_add_prod`!
  by_cases hQ0 : l1Norm QC = 0
  · have hQC0 : QC = 0 := by
      by_contra hne; exact (l1Norm_pos_of_ne_zero hne).ne' hQ0
    have hQ_zero : Q = 0 := MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
      (hQC0.trans (map_zero _).symm)
    have hres0 : MvPolynomial.eval₂ (Int.castRingHom ℂ) u (resultant h𝔭 hdim hQ_hom) = 0 := by
      rw [hres_ev, hQ_zero]
      have hd_pos : 0 < d := chowDeg_pos h𝔭 hdim
      have h0 : ∏ σ : Fin d, MvPolynomial.eval₂ (Int.castRingHom ℂ) (z σ) (0 : MvPolynomial (Fin 4) ℤ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd_pos⟩) (by simp)
      rw [h0, mul_zero]
    rw [hres0, norm_zero]
    have hP0 := l1Norm_nonneg P_u
    have hQ0' := l1Norm_nonneg Q_u
    have hq0 : q₀ = 0 := by dsimp only [q₀]; rw [ite_eq_left hQ0]
    rw [hQ0, hq0]
    exact ⟨by positivity, by positivity⟩
  · have hQ_pos : 0 < l1Norm QC := lt_of_le_of_ne (l1Norm_nonneg QC) (Ne.symm hQ0)
    have hC_pos : 0 < Real.sqrt 2 * (D : ℝ) * l1Norm QC := by positivity
    have hq₀_eq : q₀ = min 1 (‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D)) := by
      dsimp only [q₀]; rw [ite_eq_right hQ0]
    have hq₀0 : 0 ≤ q₀ := by rw [hq₀_eq]; exact le_min zero_le_one (by positivity)
    have hq₀1 : q₀ ≤ 1 := by rw [hq₀_eq]; exact min_le_left _ _
    have hQω_le : ‖MvPolynomial.eval ω QC‖ / (vecNorm ω) ^ D ≤
        Real.sqrt 2 * (D : ℝ) * l1Norm QC * q₀ := by
      have hraw : ‖MvPolynomial.eval ω QC‖ ≤ l1Norm QC * (vecNorm ω) ^ D := by
        rw [MvPolynomial.eval_eq', l1Norm, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
        rw [norm_mul, norm_prod]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hdeg : ∑ k : Fin 4, e k = D := by
          have hw := (hQ_hom.map (Int.castRingHom ℂ)) (MvPolynomial.mem_support_iff.mp he)
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
        rw [← hdeg, ← Finset.prod_pow_eq_pow_sum]
        have hgen : ∀ s : Finset (Fin 4), ∏ k ∈ s, ‖ω k ^ e k‖ ≤ ∏ k ∈ s, (vecNorm ω) ^ e k := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert k s hk ih =>
            rw [Finset.prod_insert hk, Finset.prod_insert hk, norm_pow]
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_coord_le_vecNorm ω k) _) ih
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
        exact hgen Finset.univ
      have hfrac_le1 : ‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        have hrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        have h1 : l1Norm QC * (vecNorm ω) ^ D ≤ Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D := by
          have h12 : (1 : ℝ) ≤ Real.sqrt 2 * (D : ℝ) := by nlinarith
          nlinarith [mul_nonneg hQ_pos.le (pow_nonneg hω_pos.le D)]
        exact hraw.trans h1
      rw [hq₀_eq, min_eq_right hfrac_le1]
      have hden_ne : Real.sqrt 2 * (D : ℝ) * l1Norm QC ≠ 0 := hC_pos.ne'
      have hωD_ne : (vecNorm ω) ^ D ≠ 0 := (pow_pos hω_pos D).ne'
      field_simp [hden_ne, hωD_ne]
      exact le_rfl
    have hQ_pt : ∀ σ : Fin d, ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (z σ) Q‖ ≤
        (Real.sqrt 2 * (D : ℝ) * l1Norm QC) * (vecNorm (z σ)) ^ D * (q₀ + pluckerDist ω (z σ)) := by
      intro σ
      have hev_map : MvPolynomial.eval₂ (Int.castRingHom ℂ) (z σ) Q = MvPolynomial.eval (z σ) QC := by
        dsimp only [QC]; rw [MvPolynomial.eval_map]
      rw [hev_map]
      have h1 := norm_eval_le_of_pluckerDist (hQ_hom.map (Int.castRingHom ℂ)) hω_pos (hz_pos σ)
      calc ‖MvPolynomial.eval (z σ) QC‖
          ≤ (vecNorm (z σ)) ^ D * (‖MvPolynomial.eval ω QC‖ / (vecNorm ω) ^ D +
              Real.sqrt 2 * (D : ℝ) * l1Norm QC * pluckerDist ω (z σ)) := h1
        _ ≤ (vecNorm (z σ)) ^ D * (Real.sqrt 2 * (D : ℝ) * l1Norm QC * q₀ +
              Real.sqrt 2 * (D : ℝ) * l1Norm QC * pluckerDist ω (z σ)) :=
            mul_le_mul_of_nonneg_left (add_le_add hQω_le le_rfl) (pow_nonneg (vecNorm_nonneg _) D)
        _ = (Real.sqrt 2 * (D : ℝ) * l1Norm QC) * (vecNorm (z σ)) ^ D * (q₀ + pluckerDist ω (z σ)) := by ring
    have hprod_Q : ∏ σ : Fin d, ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (z σ) Q‖ ≤
        (Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (∏ σ : Fin d, vecNorm (z σ)) ^ D *
          ∏ σ : Fin d, (q₀ + pluckerDist ω (z σ)) := by
      have hgen : ∀ s : Finset (Fin d),
          ∏ σ ∈ s, ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (z σ) Q‖ ≤
            ∏ σ ∈ s, ((Real.sqrt 2 * (D : ℝ) * l1Norm QC) * (vecNorm (z σ)) ^ D *
              (q₀ + pluckerDist ω (z σ))) := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have hza := vecNorm_nonneg (z a)
          have hpa := pluckerDist_nonneg ω (z a)
          exact mul_le_mul (hQ_pt a) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      calc ∏ σ : Fin d, ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (z σ) Q‖
          ≤ ∏ σ : Fin d, ((Real.sqrt 2 * (D : ℝ) * l1Norm QC) * (vecNorm (z σ)) ^ D *
              (q₀ + pluckerDist ω (z σ))) := hgen Finset.univ
        _ = (Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (∏ σ : Fin d, vecNorm (z σ)) ^ D *
              ∏ σ : Fin d, (q₀ + pluckerDist ω (z σ)) := by
            simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, Finset.prod_pow]; ring
    have hres_base : ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) u (resultant h𝔭 hdim hQ_hom)‖ ≤
        (Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * M_u ^ D *
          ∏ σ : Fin d, (q₀ + pluckerDist ω (z σ)) := by
      rw [hres_ev, norm_mul, norm_pow, norm_prod]
      calc ‖cu‖ ^ D * ∏ σ : Fin d, ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (z σ) Q‖
          ≤ ‖cu‖ ^ D * ((Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (∏ σ : Fin d, vecNorm (z σ)) ^ D *
              ∏ σ : Fin d, (q₀ + pluckerDist ω (z σ))) :=
            mul_le_mul_of_nonneg_left hprod_Q (pow_nonneg (norm_nonneg _) D)
        _ = (Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * M_u ^ D *
              ∏ σ : Fin d, (q₀ + pluckerDist ω (z σ)) := by dsimp only [M_u]; rw [mul_pow]; ring
    have hM_nn : 0 ≤ M_u := mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => vecNorm_nonneg _)
    have hD_split : M_u ^ D = M_u ^ (D - 1) * M_u := by
      rw [← pow_succ, Nat.sub_add_cancel hD]
    have hrt_split : (Real.sqrt (d.factorial : ℝ)) ^ D =
        (Real.sqrt (d.factorial : ℝ)) ^ (D - 1) * Real.sqrt (d.factorial : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hD]
    have hP_split : (l1Norm P_u) ^ D = (l1Norm P_u) ^ (D - 1) * l1Norm P_u := by
      rw [← pow_succ, Nat.sub_add_cancel hD]
    constructor
    · -- Bound 1 (with `q₀` and `Q_u`)
      have hprod_add : ∏ σ : Fin d, (q₀ + pluckerDist ω (z σ)) ≤
          (2 : ℝ) ^ d * q₀ + ∏ σ : Fin d, pluckerDist ω (z σ) := by
        have h1 := prod_add_le_two_pow_mul_add_prod Finset.univ hq₀0 hq₀1
          (fun σ => pluckerDist ω (z σ)) (fun σ _ => pluckerDist_nonneg _ _)
          (fun σ _ => pluckerDist_le_one _ _)
        simp only [Finset.card_univ, Fintype.card_fin] at h1
        linarith
      have hMD : M_u ^ D * ∏ σ : Fin d, (q₀ + pluckerDist ω (z σ)) ≤
          (Real.sqrt (d.factorial : ℝ)) ^ D * (l1Norm P_u) ^ (D - 1) *
            ((2 : ℝ) ^ d * q₀ * l1Norm P_u + l1Norm Q_u) := by
        have h1 := mul_le_mul_of_nonneg_left hprod_add (pow_nonneg hM_nn D)
        have hM_pow : M_u ^ (D - 1) ≤ (Real.sqrt (d.factorial : ℝ) * l1Norm P_u) ^ (D - 1) :=
          pow_le_pow_left₀ hM_nn hM_le_P (D - 1)
        have hterm1 : M_u ^ D * ((2 : ℝ) ^ d * q₀) ≤
            (Real.sqrt (d.factorial : ℝ)) ^ D * (l1Norm P_u) ^ (D - 1) * ((2 : ℝ) ^ d * q₀ * l1Norm P_u) := by
          have hMD_le : M_u ^ D ≤ (Real.sqrt (d.factorial : ℝ)) ^ D * (l1Norm P_u) ^ D := by
            rw [← mul_pow]; exact pow_le_pow_left₀ hM_nn hM_le_P D
          calc M_u ^ D * ((2 : ℝ) ^ d * q₀)
              ≤ ((Real.sqrt (d.factorial : ℝ)) ^ D * (l1Norm P_u) ^ D) * ((2 : ℝ) ^ d * q₀) :=
                mul_le_mul_of_nonneg_right hMD_le (by positivity)
            _ = (Real.sqrt (d.factorial : ℝ)) ^ D * (l1Norm P_u) ^ (D - 1) * ((2 : ℝ) ^ d * q₀ * l1Norm P_u) := by
                rw [hP_split]; ring
        have hterm2 : M_u ^ D * ∏ σ : Fin d, pluckerDist ω (z σ) ≤
            (Real.sqrt (d.factorial : ℝ)) ^ D * (l1Norm P_u) ^ (D - 1) * l1Norm Q_u := by
          calc M_u ^ D * ∏ σ : Fin d, pluckerDist ω (z σ)
              = M_u ^ (D - 1) * (M_u * ∏ σ : Fin d, pluckerDist ω (z σ)) := by rw [hD_split]; ring
            _ ≤ (Real.sqrt (d.factorial : ℝ) * l1Norm P_u) ^ (D - 1) * (Real.sqrt (d.factorial : ℝ) * l1Norm Q_u) :=
                mul_le_mul hM_pow hMρ_le_Q
                  (mul_nonneg hM_nn (Finset.prod_nonneg fun _ _ => pluckerDist_nonneg _ _))
                  (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (l1Norm_nonneg _)) _)
            _ = (Real.sqrt (d.factorial : ℝ)) ^ D * (l1Norm P_u) ^ (D - 1) * l1Norm Q_u := by
                rw [mul_pow, hrt_split]; ring
        calc M_u ^ D * ∏ σ : Fin d, (q₀ + pluckerDist ω (z σ))
            ≤ M_u ^ D * ((2 : ℝ) ^ d * q₀ + ∏ σ : Fin d, pluckerDist ω (z σ)) := h1
          _ = M_u ^ D * ((2 : ℝ) ^ d * q₀) + M_u ^ D * ∏ σ : Fin d, pluckerDist ω (z σ) := by ring
          _ ≤ (Real.sqrt (d.factorial : ℝ)) ^ D * (l1Norm P_u) ^ (D - 1) * ((2 : ℝ) ^ d * q₀ * l1Norm P_u) +
              (Real.sqrt (d.factorial : ℝ)) ^ D * (l1Norm P_u) ^ (D - 1) * l1Norm Q_u := add_le_add hterm1 hterm2
          _ = _ := by ring
      calc ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) u (resultant h𝔭 hdim hQ_hom)‖
          ≤ (Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (M_u ^ D * ∏ σ : Fin d, (q₀ + pluckerDist ω (z σ))) := by
            linarith [hres_base]
        _ ≤ (Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d *
              ((Real.sqrt (d.factorial : ℝ)) ^ D * (l1Norm P_u) ^ (D - 1) *
                ((2 : ℝ) ^ d * q₀ * l1Norm P_u + l1Norm Q_u)) :=
            mul_le_mul_of_nonneg_left hMD (pow_nonneg hC_pos.le d)
        _ = _ := by ring
    · -- Bound 2 (un-skewed: each `q₀ + pluckerDist ≤ 2`)
      have hprod2 : ∏ σ : Fin d, (q₀ + pluckerDist ω (z σ)) ≤ (2 : ℝ) ^ d := by
        have hgen : ∀ s : Finset (Fin d), ∏ σ ∈ s, (q₀ + pluckerDist ω (z σ)) ≤ (2 : ℝ) ^ s.card := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ, mul_comm ((2 : ℝ) ^ s.card)]
            have hle2 : q₀ + pluckerDist ω (z a) ≤ 2 := by linarith [hq₀1, pluckerDist_le_one ω (z a)]
            exact mul_le_mul hle2 ih (Finset.prod_nonneg fun _ _ => add_nonneg hq₀0 (pluckerDist_nonneg _ _))
              (by norm_num)
        simpa using hgen Finset.univ
      have hMD_le : M_u ^ D ≤ (Real.sqrt (d.factorial : ℝ)) ^ D * (l1Norm P_u) ^ D := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hM_nn hM_le_P D
      calc ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) u (resultant h𝔭 hdim hQ_hom)‖
          ≤ (Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * M_u ^ D * (2 : ℝ) ^ d :=
            (hres_base).trans (mul_le_mul_of_nonneg_left hprod2 (by positivity))
        _ ≤ (Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * ((Real.sqrt (d.factorial : ℝ)) ^ D * (l1Norm P_u) ^ D) *
              (2 : ℝ) ^ d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMD_le (by positivity)) (by positivity)
        _ = (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
              (l1Norm P_u) ^ D := by rw [show 2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC =
              2 * (Real.sqrt 2 * (D : ℝ) * l1Norm QC) by ring, mul_pow]; ring

/-- Pointwise lower-bound step at `chowLead(u) ≠ 0` when a homogeneous `B ∈ 𝔭` does not vanish at `ω`. -/
lemma pointwise_eval_mul_delta_at_good_u {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1)
    {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)} (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    {DB : ℕ} (hDB : 1 ≤ DB) {B : MvPolynomial (Fin 4) ℤ} (hB_hom : B.IsHomogeneous DB)
    (hB_mem : B ∈ 𝔭) (hB_ne : MvPolynomial.eval₂ (Int.castRingHom ℂ) ω B ≠ 0)
    (u : Fin m × Fin 4 → ℂ)
    (hlead : MvPolynomial.eval₂ (Int.castRingHom ℂ) u (chowLead h𝔭 hdim) ≠ 0)
    (x : Fin 4 → ℂ) (hx : ∀ k : Fin 4, ‖x k‖ ≤ 1) :
    let d := chowDeg h𝔭 hdim
    let BC := B.map (Int.castRingHom ℂ)
    let δ_B := ‖MvPolynomial.eval ω BC‖ / (Real.sqrt 2 * (DB : ℝ) * l1Norm BC * (vecNorm ω) ^ DB)
    ‖MvPolynomial.eval x (chowLastPoly h𝔭 hdim u)‖ * δ_B ^ d ≤
      (2 : ℝ) ^ d * Real.sqrt (d.factorial : ℝ) * l1Norm (chowLastSkewPoly ω h𝔭 hdim u) := by
  intro d BC δ_B
  have hω_ge1 : 1 ≤ vecNorm ω := by
    have h := norm_coord_le_vecNorm ω 0; rwa [hω0, norm_one] at h
  have hω_pos : 0 < vecNorm ω := lt_of_lt_of_le zero_lt_one hω_ge1
  have hB0 : B ≠ 0 := fun h0 => hB_ne (by rw [h0, MvPolynomial.eval₂_zero])
  have hBC_pos : 0 < l1Norm BC := lt_of_lt_of_le zero_lt_one (l1Norm_ge_one_of_int_ne_zero hB0)
  have hden_pos : 0 < Real.sqrt 2 * (DB : ℝ) * l1Norm BC * (vecNorm ω) ^ DB := by positivity
  obtain ⟨z, hz0, hz_van, hchow_ev, _⟩ := chowForm_resultant_eval_complex h𝔭 hdim hB_hom u hlead
  set cu := MvPolynomial.eval₂ (Int.castRingHom ℂ) u (chowLead h𝔭 hdim)
  set M_u : ℝ := ‖cu‖ * ∏ σ : Fin d, vecNorm (z σ)
  set Q_u := chowLastSkewPoly ω h𝔭 hdim u
  have hz_pos : ∀ σ : Fin d, 0 < vecNorm (z σ) := fun σ =>
    vecNorm_pos_of_ne_zero ⟨0, by rw [hz0 σ]; exact one_ne_zero⟩
  have hδ_le : ∀ σ : Fin d, δ_B ≤ pluckerDist ω (z σ) := fun σ => by
    dsimp only [δ_B]
    rw [div_le_iff₀ hden_pos]
    have hvan : MvPolynomial.eval (z σ) BC = 0 := by
      dsimp only [BC]; rw [MvPolynomial.eval_map]; exact hz_van σ DB B hB_hom hB_mem
    have h1 := pluckerDist_ge_of_eval_zero (hB_hom.map (Int.castRingHom ℂ)) hω_pos (hz_pos σ) hvan
    linarith
  have hδ_nn : 0 ≤ δ_B := by dsimp only [δ_B]; positivity
  -- Bound `‖eval x (chowLastPoly u)‖ ≤ 2^d * M_u`
  have hx_dot : ∀ σ : Fin d, ‖∑ k : Fin 4, x k * z σ k‖ ≤ 2 * vecNorm (z σ) := fun σ => by
    have hcs : (∑ k : Fin 4, ‖z σ k‖) ^ 2 ≤ 4 * vecNormSq (z σ) := by
      have h0 : 0 ≤ ∑ a : Fin 4, ∑ b : Fin 4, (‖z σ a‖ - ‖z σ b‖) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp only [Fin.sum_univ_four, vecNormSq] at h0 ⊢
      nlinarith
    have hsum_le : ∑ k : Fin 4, ‖z σ k‖ ≤ 2 * vecNorm (z σ) := by
      have hsq : (∑ k : Fin 4, ‖z σ k‖) ^ 2 ≤ (2 * vecNorm (z σ)) ^ 2 := by
        rw [mul_pow, vecNorm, Real.sq_sqrt (vecNormSq_nonneg _)]
        linarith
      have hL : 0 ≤ ∑ k : Fin 4, ‖z σ k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hR : 0 ≤ 2 * vecNorm (z σ) := mul_nonneg (by norm_num) (vecNorm_nonneg _)
      nlinarith
    calc ‖∑ k : Fin 4, x k * z σ k‖
        ≤ ∑ k : Fin 4, ‖x k * z σ k‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin 4, ‖z σ k‖ := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hx k)
      _ ≤ 2 * vecNorm (z σ) := hsum_le
  have hP_le : ‖MvPolynomial.eval x (chowLastPoly h𝔭 hdim u)‖ ≤ (2 : ℝ) ^ d * M_u := by
    rw [eval_chowLastPoly, hchow_ev, norm_mul, norm_prod]
    have hgen : ∀ s : Finset (Fin d), ∏ σ ∈ s, ‖∑ k : Fin 4, x k * z σ k‖ ≤
        ∏ σ ∈ s, (2 * vecNorm (z σ)) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hx_dot a) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (mul_nonneg (by norm_num) (vecNorm_nonneg _))
    calc ‖cu‖ * ∏ σ : Fin d, ‖∑ k : Fin 4, x k * z σ k‖
        ≤ ‖cu‖ * ∏ σ : Fin d, (2 * vecNorm (z σ)) :=
          mul_le_mul_of_nonneg_left (hgen Finset.univ) (norm_nonneg _)
      _ = (2 : ℝ) ^ d * M_u := by
          dsimp only [M_u]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
  -- Bound `M_u * ∏_σ pluckerDist ω (z σ) ≤ √(d!) * l1Norm Q_u` (same as above)
  have hLin_hom : ∀ (v : Fin 6 → ℂ), (∑ t : Fin 6, MvPolynomial.C (v t) * MvPolynomial.X t).IsHomogeneous 1 :=
    fun v => MvPolynomial.IsHomogeneous.sum _ _ _ fun t _ => by
      simpa using (MvPolynomial.isHomogeneous_C _ (v t)).mul (MvPolynomial.isHomogeneous_X ℂ t)
  have hQu_eq : Q_u = MvPolynomial.C cu * ∏ σ : Fin d,
      ∑ t : Fin 6, MvPolynomial.C (plucker ω (z σ) t) * MvPolynomial.X t := by
    apply sub_eq_zero.mp
    refine mvPoly_eq_zero_of_eval_eq_zero fun s => ?_
    rw [map_sub, eval_chowLastSkewPoly, hchow_ev, map_mul, MvPolynomial.eval_C, map_prod]
    have hfac : ∀ σ : Fin d,
        MvPolynomial.eval s (∑ t : Fin 6, MvPolynomial.C (plucker ω (z σ) t) * MvPolynomial.X t) =
          ∑ k : Fin 4, skewVec ω s k * z σ k := fun σ => by
      rw [map_sum, dot_skewVec_eq_dot_plucker]
      refine Finset.sum_congr rfl fun t _ => by
        rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]
    rw [Finset.prod_congr rfl (fun σ _ => hfac σ), sub_self]
  have hQu_hom : Q_u.IsHomogeneous d := by
    rw [hQu_eq]
    have hgen : ∀ s : Finset (Fin d),
        (∏ σ ∈ s, ∑ t : Fin 6, MvPolynomial.C (plucker ω (z σ) t) * MvPolynomial.X t).IsHomogeneous s.card := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one _ ℂ
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
        exact (hLin_hom (plucker ω (z a))).mul ih
    simpa using (MvPolynomial.isHomogeneous_C _ cu).mul (by simpa using hgen Finset.univ)
  have hMρ_le_Q : M_u * ∏ σ : Fin d, pluckerDist ω (z σ) ≤ Real.sqrt (d.factorial : ℝ) * l1Norm Q_u := by
    have hsq : (M_u * ∏ σ : Fin d, pluckerDist ω (z σ)) ^ 2 ≤ (Real.sqrt (d.factorial : ℝ) * l1Norm Q_u) ^ 2 := by
      rw [mul_pow (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _)]
      have hterm : ∀ σ : Fin d,
          (vecNorm (z σ) * pluckerDist ω (z σ)) ^ 2 ≤ pluckerNormSq ω (z σ) := fun σ => by
        have hcancel : vecNorm (z σ) * pluckerDist ω (z σ) = pluckerNorm ω (z σ) / vecNorm ω := by
          rw [pluckerDist]; field_simp [(hz_pos σ).ne']
        rw [hcancel, div_pow, pluckerNorm, Real.sq_sqrt (pluckerNormSq_nonneg _ _)]
        exact div_le_self (pluckerNormSq_nonneg _ _) (one_le_pow₀ hω_ge1)
      have hprod_le : (∏ σ : Fin d, (vecNorm (z σ) * pluckerDist ω (z σ)) ^ 2) ≤
          ∏ σ : Fin d, pluckerNormSq ω (z σ) := by
        have hgen : ∀ s : Finset (Fin d),
            ∏ σ ∈ s, (vecNorm (z σ) * pluckerDist ω (z σ)) ^ 2 ≤ ∏ σ ∈ s, pluckerNormSq ω (z σ) := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hterm a) ih (Finset.prod_nonneg fun _ _ => sq_nonneg _)
              (pluckerNormSq_nonneg _ _)
        exact hgen Finset.univ
      calc (M_u * ∏ σ : Fin d, pluckerDist ω (z σ)) ^ 2
          = ‖cu‖ ^ 2 * ∏ σ : Fin d, (vecNorm (z σ) * pluckerDist ω (z σ)) ^ 2 := by
            dsimp only [M_u]; rw [mul_assoc, ← Finset.prod_mul_distrib, mul_pow, ← Finset.prod_pow]
        _ ≤ ‖cu‖ ^ 2 * ∏ σ : Fin d, pluckerNormSq ω (z σ) :=
            mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _)
        _ = ‖cu‖ ^ 2 * ∏ σ : Fin d, fischerSq (∑ t : Fin 6, MvPolynomial.C (plucker ω (z σ) t) * MvPolynomial.X t) := by
            congr 1; refine Finset.prod_congr rfl fun σ _ => (fischerSq_linearForm (plucker ω (z σ))).symm
        _ ≤ ‖cu‖ ^ 2 * fischerSq (∏ σ : Fin d, ∑ t : Fin 6, MvPolynomial.C (plucker ω (z σ) t) * MvPolynomial.X t) :=
            mul_le_mul_of_nonneg_left (fischerSq_prod_ge Finset.univ _ (fun _ => 1)
              (fun σ _ => hLin_hom (plucker ω (z σ)))) (sq_nonneg _)
        _ = fischerSq Q_u := by rw [hQu_eq, fischerSq_C_mul]
        _ ≤ (d.factorial : ℝ) * (l1Norm Q_u) ^ 2 := fischerSq_le_factorial_mul_l1Norm_sq hQu_hom
    have hL : 0 ≤ M_u * ∏ σ : Fin d, pluckerDist ω (z σ) :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => vecNorm_nonneg _))
        (Finset.prod_nonneg fun _ _ => pluckerDist_nonneg _ _)
    have hR : 0 ≤ Real.sqrt (d.factorial : ℝ) * l1Norm Q_u :=
      mul_nonneg (Real.sqrt_nonneg _) (l1Norm_nonneg _)
    nlinarith
  have hδ_pow : δ_B ^ d ≤ ∏ σ : Fin d, pluckerDist ω (z σ) := by
    have hgen : ∀ s : Finset (Fin d), δ_B ^ s.card ≤ ∏ σ ∈ s, pluckerDist ω (z σ) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ, mul_comm (δ_B ^ s.card)]
        exact mul_le_mul (hδ_le a) ih (pow_nonneg hδ_nn _) (pluckerDist_nonneg _ _)
    simpa using hgen Finset.univ
  have hM_nn : 0 ≤ M_u := mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => vecNorm_nonneg _)
  calc ‖MvPolynomial.eval x (chowLastPoly h𝔭 hdim u)‖ * δ_B ^ d
      ≤ ((2 : ℝ) ^ d * M_u) * δ_B ^ d := mul_le_mul_of_nonneg_right hP_le (pow_nonneg hδ_nn d)
    _ = (2 : ℝ) ^ d * (M_u * δ_B ^ d) := by ring
    _ ≤ (2 : ℝ) ^ d * (M_u * ∏ σ : Fin d, pluckerDist ω (z σ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_pow hM_nn) (by positivity)
    _ ≤ (2 : ℝ) ^ d * (Real.sqrt (d.factorial : ℝ) * l1Norm Q_u) :=
        mul_le_mul_of_nonneg_left hMρ_le_Q (by positivity)
    _ = (2 : ℝ) ^ d * Real.sqrt (d.factorial : ℝ) * l1Norm Q_u := by ring

end PointwiseFischerBounds

end Nesterenko1996.Criterion
