import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.CriterionMain
import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.TaylorShift

/-!
# Final Bridge: Criterion Polynomials at `(q₀, 3/π, Q₀)` and Algebraic Independence of `π, e^π`

1. `dropX3` & `homog3Poly`: drops `X 3` (since `Rfun q0 = 0`) and homogenizes into `ℤ[X₀, X₁, X₂, X₃]`
   preserving degree and `ℓ¹` norm bounds.
2. `algIndep_pi_exp_pi_of_algIndep_triple`: deduces `AlgebraicIndependent ℚ ![Real.pi, Real.exp Real.pi]`
   from `AlgebraicIndependent ℚ ![q0, 3 / Real.pi, Q0]` via `P(X, Y) * P(X, -Y) = R(X, Y^2)`.
3. `algIndep_q0_three_div_pi_Q0`: feeds `SiegelPoly` + `TaylorShift` into `nesterenko_transcendence_criterion`.
-/

namespace Nesterenko1996.Siegel

open MvPolynomial Nesterenko1996 Nesterenko1996.Criterion

section DropAndHomog

/-- Substitution `X 3 ↦ 0` sending `ℤ[X₀, X₁, X₂, X₃] →+* ℤ[X₀, X₁, X₂]`. -/
noncomputable def dropX3 : MvPolynomial (Fin 4) ℤ →+* MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]

lemma eval_dropX3_at_q0 (F : MvPolynomial (Fin 4) ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) ![(q0 : ℂ), ((3 / Real.pi : ℝ) : ℂ), (Q0 : ℂ)] (dropX3 F) =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) ![(q0 : ℂ), Pfun (q0 : ℂ), Qfun (q0 : ℂ), Rfun (q0 : ℂ)] F := by
  have hcomp : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) ![(q0 : ℂ), ((3 / Real.pi : ℝ) : ℂ), (Q0 : ℂ)]).comp dropX3 =
      MvPolynomial.eval₂Hom (Int.castRingHom ℂ) ![(q0 : ℂ), Pfun (q0 : ℂ), Qfun (q0 : ℂ), Rfun (q0 : ℂ)] := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [dropX3]
    · intro i
      fin_cases i
      · simp [dropX3]
      · simp [dropX3, Pfun_q0]
      · simp [dropX3, Qfun_q0_eq_real.1]
      · simp [dropX3, Rfun_q0]
  exact RingHom.congr_fun hcomp F

lemma totalDegree_dropX3_le (F : MvPolynomial (Fin 4) ℤ) : (dropX3 F).totalDegree ≤ F.totalDegree := by
  have hsum_td : ∀ (s : Finset (Fin 4 →₀ ℕ)) (g : (Fin 4 →₀ ℕ) → MvPolynomial (Fin 3) ℤ) (B : ℕ),
      (∀ e ∈ s, (g e).totalDegree ≤ B) → (∑ e ∈ s, g e).totalDegree ≤ B := fun s g B => by
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert e s he ih =>
      intro h
      rw [Finset.sum_insert he]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (h e (Finset.mem_insert_self e s))
        (ih fun e' he' => h e' (Finset.mem_insert_of_mem he')))
  conv_lhs => rw [F.as_sum, map_sum]
  refine hsum_td F.support _ F.totalDegree fun e he => ?_
  rw [dropX3, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  by_cases h3 : e 3 = 0
  · rw [h3, pow_zero, mul_one]
    have hX : ∀ (i : Fin 3) (k : ℕ), (MvPolynomial.X i ^ k : MvPolynomial (Fin 3) ℤ).totalDegree ≤ k := fun i k =>
      (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X]; simp)
    have hdeg_le : e 0 + e 1 + e 2 ≤ F.totalDegree := by
      have h1 := MvPolynomial.le_totalDegree he
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at h1; omega
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h01 := (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hX 0 (e 0)) (hX 1 (e 1)))
    have h2 := hX 2 (e 2); omega
  · rw [zero_pow h3, mul_zero, mul_zero, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _

lemma l1Norm_dropX3_le (F : MvPolynomial (Fin 4) ℤ) :
    l1Norm ((dropX3 F).map (Int.castRingHom ℂ)) ≤ l1Norm (F.map (Int.castRingHom ℂ)) := by
  have hX : ∀ i : Fin 3, l1Norm (MvPolynomial.X i : MvPolynomial (Fin 3) ℂ) = 1 := fun i => by
    rw [MvPolynomial.X, l1Norm_monomial, norm_one]
  have hXpow : ∀ (i : Fin 3) (k : ℕ), l1Norm ((MvPolynomial.X i : MvPolynomial (Fin 3) ℂ) ^ k) ≤ 1 := fun i k => by
    induction k with
    | zero => rw [pow_zero, show (1 : MvPolynomial (Fin 3) ℂ) = MvPolynomial.monomial 0 1 from rfl, l1Norm_monomial, norm_one]
    | succ k ih => rw [pow_succ]; exact (l1Norm_mul_le _ _).trans (by rw [hX i, mul_one]; exact ih)
  conv_lhs => rw [F.as_sum, map_sum, map_sum]
  refine (l1Norm_sum_le F.support _).trans ?_
  have hterm : ∀ e ∈ F.support,
      l1Norm ((dropX3 (MvPolynomial.monomial e (F.coeff e))).map (Int.castRingHom ℂ)) ≤ ‖(F.coeff e : ℂ)‖ := fun e _ => by
    rw [dropX3, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    by_cases h3 : e 3 = 0
    · rw [h3, pow_zero, mul_one, map_mul, MvPolynomial.map_C, map_mul, map_mul, map_pow, map_pow, map_pow,
        MvPolynomial.map_X, MvPolynomial.map_X, MvPolynomial.map_X, l1Norm_C_mul, eq_intCast]
      have h01 : l1Norm ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) ^ e 0 * (MvPolynomial.X 1) ^ e 1) ≤ 1 :=
        (l1Norm_mul_le _ _).trans ((mul_le_mul (hXpow 0 _) (hXpow 1 _) (l1Norm_nonneg _) zero_le_one).trans (by norm_num))
      have h012 : l1Norm ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) ^ e 0 * (MvPolynomial.X 1) ^ e 1 * (MvPolynomial.X 2) ^ e 2) ≤ 1 :=
        (l1Norm_mul_le _ _).trans ((mul_le_mul h01 (hXpow 2 _) (l1Norm_nonneg _) zero_le_one).trans (by norm_num))
      exact (mul_le_mul_of_nonneg_left h012 (norm_nonneg _)).trans (by rw [mul_one])
    · rw [zero_pow h3, mul_zero, mul_zero, map_zero, l1Norm_zero]; exact norm_nonneg _
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  have hsupp_eq : (F.map (Int.castRingHom ℂ)).support = F.support := by
    ext e; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
  dsimp only [l1Norm]; rw [hsupp_eq]
  exact Finset.sum_congr rfl fun e _ => by rw [MvPolynomial.coeff_map]; rfl

/-- Homogenization of `G : MvPolynomial (Fin 3) ℤ` into `MvPolynomial (Fin 4) ℤ` of degree `G.totalDegree`. -/
noncomputable def homog3Poly (G : MvPolynomial (Fin 3) ℤ) : MvPolynomial (Fin 4) ℤ :=
  ∑ e ∈ G.support, MvPolynomial.C (G.coeff e) *
    MvPolynomial.X 0 ^ (G.totalDegree - ∑ i : Fin 3, e i) *
    ∏ i : Fin 3, MvPolynomial.X i.succ ^ (e i)

lemma homog3Poly_isHomogeneous (G : MvPolynomial (Fin 3) ℤ) :
    (homog3Poly G).IsHomogeneous G.totalDegree := by
  dsimp only [homog3Poly]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
  have hle : ∑ i : Fin 3, e i ≤ G.totalDegree := by
    have h1 := MvPolynomial.le_totalDegree he
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  have hC : (MvPolynomial.C (G.coeff e) : MvPolynomial (Fin 4) ℤ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have hX0 : ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ (G.totalDegree - ∑ i : Fin 3, e i)).IsHomogeneous
      (G.totalDegree - ∑ i : Fin 3, e i) := by
    simpa using (MvPolynomial.isHomogeneous_X ℤ (0 : Fin 4)).pow (G.totalDegree - ∑ i : Fin 3, e i)
  have hprod : ∀ s : Finset (Fin 3),
      (∏ i ∈ s, (MvPolynomial.X i.succ : MvPolynomial (Fin 4) ℤ) ^ (e i)).IsHomogeneous (∑ i ∈ s, e i) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using MvPolynomial.isHomogeneous_one _ ℤ
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      have hXi : ((MvPolynomial.X i.succ : MvPolynomial (Fin 4) ℤ) ^ (e i)).IsHomogeneous (e i) := by
        simpa using (MvPolynomial.isHomogeneous_X ℤ (i.succ : Fin 4)).pow (e i)
      exact hXi.mul ih
  have htot := (hC.mul hX0).mul (hprod Finset.univ)
  have hdeg : 0 + (G.totalDegree - ∑ i : Fin 3, e i) + ∑ i : Fin 3, e i = G.totalDegree := by omega
  rwa [hdeg] at htot

lemma eval_homog3Poly (ωR : Fin 3 → ℝ) (G : MvPolynomial (Fin 3) ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (Fin.cases 1 (fun i => (ωR i : ℂ))) (homog3Poly G) =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (ωR i : ℂ)) G := by
  dsimp only [homog3Poly]
  rw [MvPolynomial.eval₂_sum]
  conv_rhs => rw [G.as_sum, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_X, Fin.cases_zero, one_pow, mul_one, MvPolynomial.eval₂_prod,
    MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, Fin.cases_succ]

lemma l1Norm_homog3Poly_le (G : MvPolynomial (Fin 3) ℤ) :
    l1Norm ((homog3Poly G).map (Int.castRingHom ℂ)) ≤ l1Norm (G.map (Int.castRingHom ℂ)) := by
  have hX : ∀ k : Fin 4, l1Norm (MvPolynomial.X k : MvPolynomial (Fin 4) ℂ) = 1 := fun k => by
    rw [MvPolynomial.X, l1Norm_monomial, norm_one]
  have hXpow : ∀ (k : Fin 4) (m : ℕ), l1Norm ((MvPolynomial.X k : MvPolynomial (Fin 4) ℂ) ^ m) ≤ 1 := fun k m => by
    induction m with
    | zero => rw [pow_zero, show (1 : MvPolynomial (Fin 4) ℂ) = MvPolynomial.monomial 0 1 from rfl, l1Norm_monomial, norm_one]
    | succ m ih => rw [pow_succ]; exact (l1Norm_mul_le _ _).trans (by rw [hX k, mul_one]; exact ih)
  dsimp only [homog3Poly]; rw [map_sum]
  refine (l1Norm_sum_le G.support _).trans ?_
  have hterm : ∀ e ∈ G.support,
      l1Norm ((MvPolynomial.C (G.coeff e) * MvPolynomial.X 0 ^ (G.totalDegree - ∑ i : Fin 3, e i) *
        ∏ i : Fin 3, MvPolynomial.X i.succ ^ (e i)).map (Int.castRingHom ℂ)) ≤ ‖(G.coeff e : ℂ)‖ := fun e _ => by
    rw [map_mul, map_mul, MvPolynomial.map_C, map_pow, MvPolynomial.map_X, map_prod, mul_assoc,
      l1Norm_C_mul, eq_intCast]
    have hprod : ∀ s : Finset (Fin 3),
        l1Norm (∏ i ∈ s, ((MvPolynomial.X i.succ : MvPolynomial (Fin 4) ℤ) ^ (e i)).map (Int.castRingHom ℂ)) ≤ 1 := by
      intro s; induction s using Finset.induction_on with
      | empty =>
          rw [Finset.prod_empty, show (1 : MvPolynomial (Fin 4) ℂ) = MvPolynomial.monomial 0 1 from rfl,
            l1Norm_monomial, norm_one]
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, map_pow, MvPolynomial.map_X]
        exact (l1Norm_mul_le _ _).trans ((mul_le_mul (hXpow i.succ _) ih (l1Norm_nonneg _) zero_le_one).trans (by norm_num))
    have htot : l1Norm ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ) ^ (G.totalDegree - ∑ i : Fin 3, e i) *
        ∏ i : Fin 3, ((MvPolynomial.X i.succ : MvPolynomial (Fin 4) ℤ) ^ (e i)).map (Int.castRingHom ℂ)) ≤ 1 :=
      (l1Norm_mul_le _ _).trans ((mul_le_mul (hXpow 0 _) (hprod Finset.univ) (l1Norm_nonneg _) zero_le_one).trans (by norm_num))
    exact (mul_le_mul_of_nonneg_left htot (norm_nonneg _)).trans (by rw [mul_one])
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  have hsupp_eq : (G.map (Int.castRingHom ℂ)).support = G.support := by
    ext e; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
  dsimp only [l1Norm]; rw [hsupp_eq]
  exact Finset.sum_congr rfl fun e _ => by rw [MvPolynomial.coeff_map]; rfl

lemma one_le_totalDegree_of_eval_pos_lt_one {ωR : Fin 3 → ℝ} {G : MvPolynomial (Fin 3) ℤ}
    (hpos : 0 < ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (ωR i : ℂ)) G‖)
    (hlt : ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (ωR i : ℂ)) G‖ < 1) :
    1 ≤ G.totalDegree := by
  by_contra h0
  have hd0 : G.totalDegree = 0 := by omega
  have hG_C : G = MvPolynomial.C (G.coeff 0) := by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd0; exact hd0
  rw [hG_C, MvPolynomial.eval₂_C] at hpos hlt
  change 0 < ‖(G.coeff 0 : ℂ)‖ at hpos
  change ‖(G.coeff 0 : ℂ)‖ < 1 at hlt
  rw [Complex.norm_intCast] at hpos hlt
  have hne : G.coeff 0 ≠ 0 := fun hc => by rw [hc] at hpos; simp at hpos
  have hge1 : (1 : ℝ) ≤ |(G.coeff 0 : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  linarith

end DropAndHomog

section PiExpPiReduction

/-- Deduces `AlgebraicIndependent ℚ ![Real.pi, Real.exp Real.pi]` from
`AlgebraicIndependent ℚ ![q0, 3 / Real.pi, Q0]` via `P(X, Y) * P(X, -Y) = R(X, Y^2)`. -/
theorem algIndep_pi_exp_pi_of_algIndep_triple
    (htriple : AlgebraicIndependent ℚ (![q0, 3 / Real.pi, Q0] : Fin 3 → ℝ)) :
    AlgebraicIndependent ℚ (![Real.pi, Real.exp Real.pi] : Fin 2 → ℝ) := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hP0
  -- 1. Form `P_even(X, Y) := P(X, Y) * P(X, -Y) ≠ 0`, even in `Y = X 1`!
  let flipY : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, -MvPolynomial.X 1]
  have hflip_inv : ∀ Q : MvPolynomial (Fin 2) ℚ, flipY (flipY Q) = Q := fun Q => by
    have hcomp : flipY.comp flipY = AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [flipY]
    exact AlgHom.congr_fun hcomp Q
  have hflipP0 : flipY P ≠ 0 := fun h0 => hP0 (by rw [← hflip_inv P, h0, map_zero])
  set P_even : MvPolynomial (Fin 2) ℚ := P * flipY P
  have hPeven0 : P_even ≠ 0 := mul_ne_zero hP0 hflipP0
  have hPeven_sym : flipY P_even = P_even := by
    dsimp only [P_even]; rw [map_mul, hflip_inv P, mul_comm]
  have hPeven_ev : MvPolynomial.aeval (![Real.pi, Real.exp Real.pi] : Fin 2 → ℝ) P_even = 0 := by
    dsimp only [P_even]; rw [map_mul, hP, zero_mul]
  -- Every monomial `e ∈ P_even.support` has `Even (e 1)`!
  have hPeven_even : ∀ e ∈ P_even.support, Even (e 1) := by
    intro e he
    have hcoeff_flip : (flipY P_even).coeff e = (-1 : ℚ) ^ (e 1) * P_even.coeff e := by
      conv_lhs => rw [P_even.as_sum, map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single e]
      · rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two, map_mul, map_pow, map_pow]
        simp only [flipY, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, MvPolynomial.algebraMap_eq]
        rw [neg_eq_neg_one_mul (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ), mul_pow]
        have hmon : MvPolynomial.C (P_even.coeff e) * (MvPolynomial.X 0 ^ e 0 * ((-1 : MvPolynomial (Fin 2) ℚ) ^ e 1 * MvPolynomial.X 1 ^ e 1)) =
            MvPolynomial.monomial e ((-1 : ℚ) ^ e 1 * P_even.coeff e) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
            MvPolynomial.C_mul, MvPolynomial.C_pow, MvPolynomial.C_neg, MvPolynomial.C_1]; ring
        rw [hmon, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · intro u _ hue
        rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two, map_mul, map_pow, map_pow]
        simp only [flipY, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, MvPolynomial.algebraMap_eq]
        rw [neg_eq_neg_one_mul (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ), mul_pow]
        have hmon : MvPolynomial.C (P_even.coeff u) * (MvPolynomial.X 0 ^ u 0 * ((-1 : MvPolynomial (Fin 2) ℚ) ^ u 1 * MvPolynomial.X 1 ^ u 1)) =
            MvPolynomial.monomial u ((-1 : ℚ) ^ u 1 * P_even.coeff u) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
            MvPolynomial.C_mul, MvPolynomial.C_pow, MvPolynomial.C_neg, MvPolynomial.C_1]; ring
        rw [hmon, MvPolynomial.coeff_monomial, ite_eq_right hue]
      · intro h; exact (h he).elim
    rw [hPeven_sym] at hcoeff_flip
    have hce : P_even.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [Odd.neg_one_pow hodd, neg_one_mul] at hcoeff_flip
    have h2 : (2 : ℚ) * P_even.coeff e = 0 := by linarith
    exact hce ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  -- 2. Substitute `π = 3 / Y₁` and `(e^π)^2 = 1 / Y₀` (`Y₀ = q0 = e^{-2π}`, `Y₁ = 3 / π`),
  -- clearing `Y₀^d * Y₁^d` where `d := P_even.totalDegree`!
  set d : ℕ := P_even.totalDegree
  let S : MvPolynomial (Fin 3) ℚ :=
    ∑ e ∈ P_even.support,
      MvPolynomial.monomial
        (Finsupp.single 0 (d - e 1 / 2) + Finsupp.single 1 (d - e 0))
        (P_even.coeff e * (3 : ℚ) ^ (e 0))
  have hS_ne : S ≠ 0 := by
    have hsupp_ne : P_even.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hem =>
      hPeven0 (by rw [P_even.as_sum, hem, Finset.sum_empty])
    obtain ⟨e₀, he₀⟩ := hsupp_ne
    intro hS0
    have h0 := congrArg (fun q : MvPolynomial (Fin 3) ℚ =>
      q.coeff (Finsupp.single 0 (d - e₀ 1 / 2) + Finsupp.single 1 (d - e₀ 0))) hS0
    dsimp only [S] at h0
    rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
    rw [Finset.sum_eq_single e₀] at h0
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl] at h0
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp he₀) (pow_ne_zero _ (by norm_num)) h0
    · intro u hu hue
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      apply hue; ext i
      have hu_d : u 0 + u 1 ≤ d := by
        have := MvPolynomial.le_totalDegree hu
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
      have he0_d : e₀ 0 + e₀ 1 ≤ d := by
        have := MvPolynomial.le_totalDegree he₀
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
      have h0eq := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
      have h1eq := congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
      simp only [Finsupp.add_apply, Finsupp.single_apply] at h0eq h1eq
      have h0' : d - u 1 / 2 = d - e₀ 1 / 2 := by simpa [Fin.isValue, Fin.reduceEq] using h0eq
      have h1' : d - u 0 = d - e₀ 0 := by simpa [Fin.isValue, Fin.reduceEq] using h1eq
      obtain ⟨k1, hk1⟩ := hPeven_even u hu
      obtain ⟨k2, hk2⟩ := hPeven_even e₀ he₀
      fin_cases i
      · change u 0 = e₀ 0; omega
      · change u 1 = e₀ 1; omega
    · intro h; exact (h he₀).elim
  have hS_van : MvPolynomial.aeval (![q0, 3 / Real.pi, Q0] : Fin 3 → ℝ) S = 0 := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hq0_ne : q0 ≠ 0 := q0_pos.ne'
    have h3pi_ne : (3 / Real.pi : ℝ) ≠ 0 := div_ne_zero (by norm_num) hpi_ne
    have hfact : MvPolynomial.aeval (![q0, 3 / Real.pi, Q0] : Fin 3 → ℝ) S =
        q0 ^ d * (3 / Real.pi) ^ d * MvPolynomial.aeval (![Real.pi, Real.exp Real.pi] : Fin 2 → ℝ) P_even := by
      dsimp only [S]
      rw [map_sum]
      conv_rhs => rw [P_even.as_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have hed : e 0 + e 1 ≤ d := by
        have := MvPolynomial.le_totalDegree he
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
      obtain ⟨k, hk⟩ := hPeven_even e he
      have hk_div : e 1 / 2 = k := by omega
      have hq_exp : q0 ^ (d - k) = q0 ^ d * (Real.exp Real.pi) ^ (e 1) := by
        have hq0_inv : q0 * (Real.exp Real.pi) ^ 2 = 1 := by
          dsimp only [q0]
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          have : -2 * Real.pi + (2 : ℕ) * Real.pi = 0 := by push_cast; ring
          rw [this, Real.exp_zero]
        have hpow_k : q0 ^ k * (Real.exp Real.pi) ^ (e 1) = 1 := by
          rw [show e 1 = 2 * k by omega, pow_mul, ← mul_pow, hq0_inv, one_pow]
        have hsplit : q0 ^ d = q0 ^ (d - k) * q0 ^ k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hsplit, mul_assoc, hpow_k, mul_one]
      have hpi_pow : (3 / Real.pi) ^ (d - e 0) * (3 : ℝ) ^ (e 0) = (3 / Real.pi) ^ d * Real.pi ^ (e 0) := by
        have h1 : (3 / Real.pi) ^ (e 0) * Real.pi ^ (e 0) = (3 : ℝ) ^ (e 0) := by
          rw [← mul_pow, div_mul_cancel₀ _ hpi_ne]
        have hsplit : (3 / Real.pi) ^ d = (3 / Real.pi) ^ (d - e 0) * (3 / Real.pi) ^ (e 0) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hsplit, mul_assoc, h1]
      rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [Finsupp.add_apply, Finsupp.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, eq_ratCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
        Fin.isValue, Fin.reduceEq, ite_false, ite_true, add_zero, zero_add, pow_zero, mul_one, hk_div]
      calc (P_even.coeff e : ℝ) * (3 : ℝ) ^ (e 0) * (q0 ^ (d - k) * (3 / Real.pi) ^ (d - e 0))
          = (P_even.coeff e : ℝ) * q0 ^ (d - k) * ((3 / Real.pi) ^ (d - e 0) * (3 : ℝ) ^ (e 0)) := by ring
        _ = (P_even.coeff e : ℝ) * (q0 ^ d * (Real.exp Real.pi) ^ (e 1)) * ((3 / Real.pi) ^ d * Real.pi ^ (e 0)) := by
            rw [hq_exp, hpi_pow]
        _ = q0 ^ d * (3 / Real.pi) ^ d * ((P_even.coeff e : ℝ) * (Real.pi ^ (e 0) * (Real.exp Real.pi) ^ (e 1))) := by ring
    rw [hfact, hPeven_ev, mul_zero]
  exact hS_ne ((algebraicIndependent_iff.mp htriple) S hS_van)

end PiExpPiReduction

section CriterionConstruction

set_option maxHeartbeats 800000 in
/-- For every `N ≥ 100000`, produces `(D_N, B_N, M_N)` satisfying all hypotheses of
`nesterenko_transcendence_criterion` at `ωR = ![q0, 3 / Real.pi, Q0]`. -/
lemma exists_criterion_poly_at_N {N : ℕ} (hN : 100000 ≤ N) :
    ∃ (D : ℕ) (B : MvPolynomial (Fin 4) ℤ) (M : ℝ),
      1 ≤ D ∧
      B.IsHomogeneous D ∧
      (D : ℝ) + Real.log (l1Norm (B.map (Int.castRingHom ℂ))) ≤ 1000 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ∧
      (1 / 4 : ℝ) * (N : ℝ) ^ (4 : ℕ) ≤ M ∧
      M ≤ 57340 * (N : ℝ) ^ ((9 : ℝ) / 2) ∧
      Real.exp (-7 * M) ≤
        ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (Fin.cases 1 (fun i => ((![q0, 3 / Real.pi, Q0] : Fin 3 → ℝ) i : ℂ))) B‖ ∧
      ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (Fin.cases 1 (fun i => ((![q0, 3 / Real.pi, Q0] : Fin 3 → ℝ) i : ℂ))) B‖ ≤
        Real.exp (-5 * M) := by
  have hNR : (100000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := by
    have he2 : Real.exp 2 ≤ (N : ℝ) := by
      have he1 : Real.exp 1 ≤ 3 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      have hle9 : (Real.exp 1) ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 2
      rw [hsq]; linarith
    exact (Real.log_exp 2) ▸ Real.log_le_log (Real.exp_pos 2) he2
  have hlogN_le_N : Real.log (N : ℝ) ≤ (N : ℝ) := (Real.log_le_sub_one_of_pos hN_pos).trans (by linarith)
  -- 1. Build Siegel auxiliary polynomial `A`
  obtain ⟨A, _, hA_coord, hA_deg, hf_ne, hord_ge, hord_up, hl1_A⟩ := exists_siegel_aux_poly (by omega : 2 ≤ N)
  set f : PowerSeries ℤ := evalZ4 A
  set M_nat : ℕ := f.order.toNat
  have hM_ge_div : N ^ 4 / 2 ≤ M_nat := hord_ge
  have hM_ge4 : 4 ≤ M_nat := by
    have : 2 ^ 4 ≤ N ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  have hM_lo : (1 / 4 : ℝ) * (N : ℝ) ^ (4 : ℕ) ≤ (M_nat : ℝ) := by
    have hnat : N ^ 4 ≤ 4 * M_nat := by omega
    have hR : (N : ℝ) ^ (4 : ℕ) ≤ 4 * (M_nat : ℝ) := by exact_mod_cast hnat
    linarith
  have hM_hi : (M_nat : ℝ) ≤ 57340 * (N : ℝ) ^ ((9 : ℝ) / 2) := by
    have hsq : (M_nat : ℝ) ^ 2 ≤ (57340 * (N : ℝ) ^ ((9 : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((9 : ℝ) / 2)) 2, ← Real.rpow_mul hN_pos.le,
        show ((9 : ℝ) / 2) * (2 : ℕ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hR : ((M_nat ^ 2 : ℕ) : ℝ) ≤ ((57340 ^ 2 * N ^ 9 : ℕ) : ℝ) := by exact_mod_cast hord_up
      push_cast at hR; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) M_nat, Real.rpow_nonneg hN_pos.le ((9 : ℝ) / 2)]
  have hM_le_N5 : (M_nat : ℝ) ≤ 57340 * (N : ℝ) ^ (5 : ℕ) := by
    refine hM_hi.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  -- 2. Clean power-of-`N` bounds on `l1Norm A` and `psNorm (1 - 1 / M_nat) f`
  have hl1_N : l1Norm (A.map (Int.castRingHom ℂ)) ≤ (N : ℝ) ^ (100 * N) := by
    have h1 : 2 * ((N + 1 : ℝ) ^ 8) ≤ (N : ℝ) ^ 10 := by
      have h2N : (N + 1 : ℝ) ≤ 2 * (N : ℝ) := by linarith
      have hp := pow_le_pow_left₀ (by positivity) h2N 8
      have h512 : (512 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      calc 2 * ((N + 1 : ℝ) ^ 8) ≤ 2 * ((2 * (N : ℝ)) ^ 8) := by linarith
        _ = 512 * (N : ℝ) ^ 8 := by ring
        _ ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ 8 := mul_le_mul_of_nonneg_right h512 (by positivity)
        _ = (N : ℝ) ^ 10 := by ring
    have h2 : 504 * ((N : ℝ) ^ 4 + 1) ^ 7 ≤ (N : ℝ) ^ 30 := by
      have h2N4 : (N : ℝ) ^ 4 + 1 ≤ 2 * (N : ℝ) ^ 4 := by have : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1; linarith
      have hp := pow_le_pow_left₀ (by positivity) h2N4 7
      have h64512 : (64512 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      calc 504 * ((N : ℝ) ^ 4 + 1) ^ 7 ≤ 504 * (2 * (N : ℝ) ^ 4) ^ 7 := by linarith
        _ = 64512 * (N : ℝ) ^ 28 := by ring
        _ ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ 28 := mul_le_mul_of_nonneg_right h64512 (by positivity)
        _ = (N : ℝ) ^ 30 := by ring
    calc l1Norm (A.map (Int.castRingHom ℂ))
        ≤ 2 * ((N + 1 : ℝ) ^ 8) * (504 * ((N : ℝ) ^ 4 + 1) ^ 7) ^ (3 * N) := hl1_A
      _ ≤ (N : ℝ) ^ 10 * ((N : ℝ) ^ 30) ^ (3 * N) :=
          mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 (3 * N)) (by positivity) (by positivity)
      _ = (N : ℝ) ^ (10 + 90 * N) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ (N : ℝ) ^ (100 * N) := pow_le_pow_right₀ hN1 (by omega)
  set r : ℝ := 1 - 1 / (M_nat : ℝ)
  have hr0 : 0 ≤ r := by
    have : 1 / (M_nat : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ M_nat by omega)) (by positivity)
    dsimp only [r]; linarith
  have hr1 : r < 1 := by
    dsimp only [r]
    have h1M : (0 : ℝ) < 1 / (M_nat : ℝ) := by positivity
    linarith
  have h1r_eq : (1 - r)⁻¹ = (M_nat : ℝ) := by dsimp only [r]; simp
  obtain ⟨hf_sum, hf_ps⟩ := psNorm_evalZ4_le hr0 hr1 hA_coord
  set K_bnd : ℝ := (N : ℝ) ^ (253 * N)
  have hK1 : 1 ≤ K_bnd := one_le_pow₀ hN1
  have hps_le : psNorm r f ≤ K_bnd := by
    rw [h1r_eq] at hf_ps
    have hfac : 362880 * (M_nat : ℝ) ^ 7 ≤ (N : ℝ) ^ 51 := by
      have hM7 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le_N5 7
      have h36 : (362880 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      have h57 : (57340 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      have h57p : (57340 : ℝ) ^ 7 ≤ ((N : ℝ) ^ 2) ^ 7 := pow_le_pow_left₀ (by norm_num) h57 7
      calc 362880 * (M_nat : ℝ) ^ 7
          ≤ 362880 * (57340 * (N : ℝ) ^ 5) ^ 7 := mul_le_mul_of_nonneg_left hM7 (by norm_num)
        _ = 362880 * 57340 ^ 7 * (N : ℝ) ^ 35 := by ring
        _ ≤ (N : ℝ) ^ 2 * ((N : ℝ) ^ 2) ^ 7 * (N : ℝ) ^ 35 :=
            mul_le_mul_of_nonneg_right (mul_le_mul h36 h57p (by positivity) (by positivity)) (by positivity)
        _ = (N : ℝ) ^ 51 := by ring
    calc psNorm r f
        ≤ l1Norm (A.map (Int.castRingHom ℂ)) * (362880 * (M_nat : ℝ) ^ 7) ^ (3 * N) := hf_ps
      _ ≤ (N : ℝ) ^ (100 * N) * ((N : ℝ) ^ 51) ^ (3 * N) :=
          mul_le_mul hl1_N (pow_le_pow_left₀ (by positivity) hfac (3 * N)) (by positivity) (by positivity)
      _ = K_bnd := by dsimp only [K_bnd]; rw [← pow_mul, ← pow_add]; congr 1; ring
  -- 3. Choose `S := 100 * N * (⌊log N⌋ + 1)` and apply `binomial_shift_bounds`!
  set S : ℕ := 100 * N * (Nat.floor (Real.log (N : ℝ)) + 1)
  have hS_pos : 1 ≤ S := by
    dsimp only [S]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (Nat.succ_pos _)
  have hS_ge : 100 * (N : ℝ) * Real.log (N : ℝ) ≤ (S : ℝ) := by
    have hfl : Real.log (N : ℝ) ≤ (Nat.floor (Real.log (N : ℝ)) : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hcast : (S : ℝ) = 100 * (N : ℝ) * ((Nat.floor (Real.log (N : ℝ)) : ℝ) + 1) := by dsimp only [S]; push_cast; ring
    rw [hcast]; exact mul_le_mul_of_nonneg_left hfl (by positivity)
  have hS_le : (S : ℝ) ≤ 200 * (N : ℝ) * Real.log (N : ℝ) := by
    have hfl : (Nat.floor (Real.log (N : ℝ)) : ℝ) + 1 ≤ 2 * Real.log (N : ℝ) := by
      have := Nat.floor_le (show 0 ≤ Real.log (N : ℝ) by linarith); linarith
    have hcast : (S : ℝ) = 100 * (N : ℝ) * ((Nat.floor (Real.log (N : ℝ)) : ℝ) + 1) := by dsimp only [S]; push_cast; ring
    rw [hcast]; linarith [mul_le_mul_of_nonneg_left hfl (show 0 ≤ 100 * (N : ℝ) by positivity)]
  have hS_tail : 18 * K_bnd * (2 * q0) ^ S < 1 / 2 := by
    have h2q_nn : 0 ≤ 2 * q0 := mul_nonneg (by norm_num) q0_pos.le
    have h2q : 2 * q0 ≤ Real.exp (-3) := by
      have h1 : 2 * q0 < 1 / 50 := by linarith [q0_lt_inv100]
      have h2 : (1 / 50 : ℝ) ≤ Real.exp (-3) := by
        rw [Real.exp_neg, one_div]; refine inv_anti₀ (Real.exp_pos 3) ?_
        have he1 : Real.exp 1 ≤ 3 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
        have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h3]; calc (Real.exp 1) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 3
          _ ≤ 50 := by norm_num
      exact h1.le.trans h2
    have h2qS : (2 * q0) ^ S ≤ Real.exp (-3 * (S : ℝ)) := by
      have := pow_le_pow_left₀ h2q_nn h2q S
      rw [← Real.exp_nat_mul] at this
      simpa [mul_comm, neg_mul] using this
    have h18K : 18 * K_bnd ≤ Real.exp (254 * (N : ℝ) * Real.log (N : ℝ)) := by
      have h18 : (18 : ℝ) ≤ (N : ℝ) ^ N := le_trans (by linarith) (le_self_pow₀ hN1 (by omega))
      have hprod : 18 * K_bnd ≤ (N : ℝ) ^ (254 * N) := by
        dsimp only [K_bnd]
        calc 18 * (N : ℝ) ^ (253 * N) ≤ (N : ℝ) ^ N * (N : ℝ) ^ (253 * N) := mul_le_mul_of_nonneg_right h18 (by positivity)
          _ = (N : ℝ) ^ (254 * N) := by rw [← pow_add]; congr 1; ring
      refine hprod.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hN_pos]; congr 1; push_cast; ring
    have hNlog_ge : (2 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by nlinarith only [hN1, hlogN_ge2]
    calc 18 * K_bnd * (2 * q0) ^ S
        ≤ Real.exp (254 * (N : ℝ) * Real.log (N : ℝ)) * Real.exp (-3 * (S : ℝ)) :=
          mul_le_mul h18K h2qS (pow_nonneg h2q_nn S) (Real.exp_pos _).le
      _ = Real.exp (254 * (N : ℝ) * Real.log (N : ℝ) - 3 * (S : ℝ)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith only [hS_ge, hNlog_ge])
      _ < 1 / 2 := by
          rw [Real.exp_neg, one_div]; refine inv_lt_inv₀ (Real.exp_pos 2) (by norm_num) |>.mpr ?_
          have := Real.add_one_le_exp (2 : ℝ); linarith
  have hf_van : ∀ n < M_nat, PowerSeries.coeff n f = 0 := fun n hn => by
    have hnt : f.order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hf_ne
    exact PowerSeries.coeff_of_lt_order n (by rw [← ENat.natCast_toNat hnt]; exact_mod_cast hn)
  have hf_ne_M : PowerSeries.coeff M_nat f ≠ 0 := by
    have hnt : f.order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hf_ne
    simpa [M_nat] using PowerSeries.coeff_order hf_ne
  obtain ⟨hshift_up, ⟨k₀, hk₀_lt, hk₀_lo⟩⟩ :=
    binomial_shift_bounds hM_ge4 hS_pos hK1 hf_van hf_ne_M hf_sum hps_le hS_tail
  -- 4. Build `F := (D12^[k₀]) A`, `G := dropX3 F`, `B := homog3Poly G`, `D := G.totalDegree`!
  set F : MvPolynomial (Fin 4) ℤ := (D12^[k₀]) A
  set G : MvPolynomial (Fin 3) ℤ := dropX3 F
  set B : MvPolynomial (Fin 4) ℤ := homog3Poly G
  set D : ℕ := G.totalDegree
  have hB_ev_eq : MvPolynomial.eval₂ (Int.castRingHom ℂ)
      (Fin.cases 1 (fun i => ((![q0, 3 / Real.pi, Q0] : Fin 3 → ℝ) i : ℂ))) B =
      (12 : ℂ) ^ k₀ * ∑' n : ℕ, (((n : ℤ) ^ k₀ * PowerSeries.coeff n f : ℤ) : ℂ) * (q0 : ℂ) ^ n := by
    rw [eval_homog3Poly]
    have hvec : (fun i : Fin 3 => ((![q0, 3 / Real.pi, Q0] : Fin 3 → ℝ) i : ℂ)) =
        ![(q0 : ℂ), ((3 / Real.pi : ℝ) : ℂ), (Q0 : ℂ)] := by ext i; fin_cases i <;> rfl
    rw [hvec, eval_dropX3_at_q0, (eval_complex_eq_tsum_evalZ4 F norm_q0_lt_one).2]
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    dsimp only [F, f]
    rw [evalZ4_D12_iterate, show (12 : PowerSeries ℤ) ^ k₀ = PowerSeries.C ((12 : ℤ) ^ k₀) by rw [map_pow, map_ofNat],
      PowerSeries.coeff_C_mul, coeff_thetaOp_iterate]
    push_cast; ring
  have hq0M_eq : q0 ^ M_nat = Real.exp (-2 * Real.pi * (M_nat : ℝ)) := by
    dsimp only [q0]; rw [← Real.exp_nat_mul]; congr 1; ring
  -- Evaluation upper bound: `‖B(ω)‖ ≤ exp(-5 * M_nat)`!
  have hB_up : ‖MvPolynomial.eval₂ (Int.castRingHom ℂ)
      (Fin.cases 1 (fun i => ((![q0, 3 / Real.pi, Q0] : Fin 3 → ℝ) i : ℂ))) B‖ ≤ Real.exp (-5 * (M_nat : ℝ)) := by
    rw [hB_ev_eq, norm_mul, norm_pow, Complex.norm_ofNat]
    have h1 := mul_le_mul_of_nonneg_left (hshift_up k₀) (by positivity : 0 ≤ (12 : ℝ) ^ k₀)
    have hfac_S : (k₀.factorial : ℝ) ≤ (S : ℝ) ^ k₀ := by
      have : k₀.factorial ≤ S ^ k₀ := (Nat.factorial_le_pow k₀).trans (Nat.pow_le_pow_left hk₀_lt.le k₀)
      exact_mod_cast this
    have hbase10 : 12 * (S : ℝ) * (2 * (M_nat : ℝ)) ≤ (N : ℝ) ^ 10 := by
      have hS_N2 : (S : ℝ) ≤ 200 * (N : ℝ) ^ 2 := hS_le.trans (by nlinarith)
      have h2M : 2 * (M_nat : ℝ) ≤ 120000 * (N : ℝ) ^ 5 := by linarith [hM_le_N5]
      have hC : (12 * 200 * 120000 : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith
      calc 12 * (S : ℝ) * (2 * (M_nat : ℝ))
          ≤ 12 * (200 * (N : ℝ) ^ 2) * (120000 * (N : ℝ) ^ 5) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hS_N2 (by norm_num)) h2M (by positivity) (by positivity)
        _ = (12 * 200 * 120000) * (N : ℝ) ^ 7 := by ring
        _ ≤ (N : ℝ) ^ 3 * (N : ℝ) ^ 7 := mul_le_mul_of_nonneg_right hC (by positivity)
        _ = (N : ℝ) ^ 10 := by ring
    have hpow_k0 : (12 : ℝ) ^ k₀ * (k₀.factorial : ℝ) * (2 * (M_nat : ℝ)) ^ k₀ ≤ (N : ℝ) ^ (10 * S) := by
      have h12 : (12 : ℝ) ^ k₀ * (S : ℝ) ^ k₀ * (2 * (M_nat : ℝ)) ^ k₀ = (12 * (S : ℝ) * (2 * (M_nat : ℝ))) ^ k₀ := by
        rw [← mul_pow, ← mul_pow]
      calc (12 : ℝ) ^ k₀ * (k₀.factorial : ℝ) * (2 * (M_nat : ℝ)) ^ k₀
          ≤ (12 : ℝ) ^ k₀ * (S : ℝ) ^ k₀ * (2 * (M_nat : ℝ)) ^ k₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_S (by positivity)) (by positivity)
        _ = (12 * (S : ℝ) * (2 * (M_nat : ℝ))) ^ k₀ := h12
        _ ≤ ((N : ℝ) ^ 10) ^ k₀ := pow_le_pow_left₀ (by positivity) hbase10 k₀
        _ = (N : ℝ) ^ (10 * k₀) := (pow_mul _ _ _).symm
        _ ≤ (N : ℝ) ^ (10 * S) := pow_le_pow_right₀ hN1 (by omega)
    have h9eK : 9 * K_bnd * Real.exp 1 ≤ (N : ℝ) ^ (254 * N) := by
      have h27 : 9 * Real.exp 1 ≤ (N : ℝ) ^ N := by
        have he : Real.exp 1 ≤ 3 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
        exact le_trans (by linarith) (le_self_pow₀ hN1 (by omega))
      dsimp only [K_bnd]
      calc 9 * (N : ℝ) ^ (253 * N) * Real.exp 1
          = (9 * Real.exp 1) * (N : ℝ) ^ (253 * N) := by ring
        _ ≤ (N : ℝ) ^ N * (N : ℝ) ^ (253 * N) := mul_le_mul_of_nonneg_right h27 (by positivity)
        _ = (N : ℝ) ^ (254 * N) := by rw [← pow_add]; congr 1; ring
    have hpre_exp : (12 : ℝ) ^ k₀ * (9 * K_bnd * Real.exp 1 * (k₀.factorial : ℝ) * (2 * (M_nat : ℝ)) ^ k₀) ≤
        Real.exp (2300 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
      have hprod : (12 : ℝ) ^ k₀ * (9 * K_bnd * Real.exp 1 * (k₀.factorial : ℝ) * (2 * (M_nat : ℝ)) ^ k₀) ≤
          (N : ℝ) ^ (10 * S + 254 * N) := by
        calc _ = (9 * K_bnd * Real.exp 1) * ((12 : ℝ) ^ k₀ * (k₀.factorial : ℝ) * (2 * (M_nat : ℝ)) ^ k₀) := by ring
          _ ≤ (N : ℝ) ^ (254 * N) * (N : ℝ) ^ (10 * S) := mul_le_mul h9eK hpow_k0 (by positivity) (by positivity)
          _ = (N : ℝ) ^ (10 * S + 254 * N) := by rw [← pow_add]; congr 1; ring
      refine hprod.trans ?_
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hN_pos]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by linarith only [hlogN_ge2]
      have h10S : 10 * (S : ℝ) ≤ 2000 * (N : ℝ) * Real.log (N : ℝ) := by linarith only [hS_le]
      have h254 : 254 * (N : ℝ) ≤ 254 * (N : ℝ) * Real.log (N : ℝ) := by nlinarith only [hN_pos, hlog_ge1]
      have hcomb : (10 * (S : ℝ) + 254 * (N : ℝ)) ≤ 2300 * (N : ℝ) * Real.log (N : ℝ) := by linarith only [h10S, h254, hN_pos, hlog_ge1]
      have hmul := mul_le_mul_of_nonneg_right hcomb (show 0 ≤ Real.log (N : ℝ) by linarith only [hlogN_ge2])
      linarith only [hmul, show 2300 * (N : ℝ) * Real.log (N : ℝ) * Real.log (N : ℝ) = 2300 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 by ring]
    have hexp_gap : 2300 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ (2 * Real.pi - 5) * (M_nat : ℝ) := by
      have hpi : 3.14 < Real.pi := Real.pi_gt_d2
      have hpi1 : (1 : ℝ) ≤ 2 * Real.pi - 5 := by linarith only [hpi]
      have hsq : (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith only [hlogN_ge2]) hlogN_le_N 2
      have h1 : 2300 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ 2300 * (N : ℝ) ^ 3 := by
        have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2300 * (N : ℝ) by positivity)
        linarith only [this, show 2300 * (N : ℝ) * (N : ℝ) ^ 2 = 2300 * (N : ℝ) ^ 3 by ring]
      have h2 : 2300 * (N : ℝ) ^ 3 ≤ (1 / 4 : ℝ) * (N : ℝ) ^ 4 := by
        have : (9200 : ℝ) ≤ (N : ℝ) := by linarith only [hNR]
        have := mul_le_mul_of_nonneg_right this (show 0 ≤ (N : ℝ) ^ 3 by positivity)
        linarith only [this, show (N : ℝ) * (N : ℝ) ^ 3 = (N : ℝ) ^ 4 by ring]
      have h3 : (1 / 4 : ℝ) * (N : ℝ) ^ 4 ≤ (2 * Real.pi - 5) * (M_nat : ℝ) := by
        have hM_nn : (0 : ℝ) ≤ (M_nat : ℝ) := Nat.cast_nonneg _
        have := mul_le_mul_of_nonneg_right hpi1 hM_nn
        linarith only [this, hM_lo]
      linarith only [h1, h2, h3]
    calc (12 : ℝ) ^ k₀ * ‖∑' n : ℕ, (((n : ℤ) ^ k₀ * PowerSeries.coeff n f : ℤ) : ℂ) * (q0 : ℂ) ^ n‖
        ≤ (12 : ℝ) ^ k₀ * (9 * K_bnd * Real.exp 1 * (k₀.factorial : ℝ) * (2 * (M_nat : ℝ)) ^ k₀) * q0 ^ M_nat := by
          linarith
      _ ≤ Real.exp (2300 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) * Real.exp (-2 * Real.pi * (M_nat : ℝ)) := by
          rw [hq0M_eq]; exact mul_le_mul_of_nonneg_right hpre_exp (Real.exp_pos _).le
      _ = Real.exp (2300 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 - 2 * Real.pi * (M_nat : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-5 * (M_nat : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  -- Evaluation lower bound: `exp(-7 * M_nat) ≤ ‖B(ω)‖`!
  have hB_lo : Real.exp (-7 * (M_nat : ℝ)) ≤
      ‖MvPolynomial.eval₂ (Int.castRingHom ℂ)
        (Fin.cases 1 (fun i => ((![q0, 3 / Real.pi, Q0] : Fin 3 → ℝ) i : ℂ))) B‖ := by
    rw [hB_ev_eq, norm_mul, norm_pow, Complex.norm_ofNat]
    have h12 : (1 : ℝ) ≤ (12 : ℝ) ^ k₀ := one_le_pow₀ (by norm_num)
    have h1 : q0 ^ M_nat / (2 * (S : ℝ) * (2 * (M_nat : ℝ) + (S : ℝ)) ^ S) ≤
        (12 : ℝ) ^ k₀ * ‖∑' n : ℕ, (((n : ℤ) ^ k₀ * PowerSeries.coeff n f : ℤ) : ℂ) * (q0 : ℂ) ^ n‖ :=
      hk₀_lo.trans (le_mul_of_one_le_left (norm_nonneg _) h12)
    have hden_le : 2 * (S : ℝ) * (2 * (M_nat : ℝ) + (S : ℝ)) ^ S ≤ Real.exp (2000 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
      have hS_N2 : (S : ℝ) ≤ 200 * (N : ℝ) ^ 2 := hS_le.trans (by nlinarith)
      have h2S : 2 * (S : ℝ) ≤ (N : ℝ) ^ 7 := by
        have h400 : (400 : ℝ) ≤ (N : ℝ) ^ 5 := le_trans (by linarith) (le_self_pow₀ hN1 (by norm_num))
        calc 2 * (S : ℝ) ≤ 400 * (N : ℝ) ^ 2 := by linarith
          _ ≤ (N : ℝ) ^ 5 * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h400 (by positivity)
          _ = (N : ℝ) ^ 7 := by ring
      have h2MS : 2 * (M_nat : ℝ) + (S : ℝ) ≤ (N : ℝ) ^ 7 := by
        have h120 : (120000 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        have hN25 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 5 := pow_le_pow_right₀ hN1 (by norm_num)
        calc 2 * (M_nat : ℝ) + (S : ℝ)
            ≤ 2 * (57340 * (N : ℝ) ^ 5) + 200 * (N : ℝ) ^ 5 := by linarith
          _ ≤ 120000 * (N : ℝ) ^ 5 := by linarith
          _ ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ 5 := mul_le_mul_of_nonneg_right h120 (by positivity)
          _ = (N : ℝ) ^ 7 := by ring
      have hprod : 2 * (S : ℝ) * (2 * (M_nat : ℝ) + (S : ℝ)) ^ S ≤ (N : ℝ) ^ (7 * (S + 1)) := by
        calc 2 * (S : ℝ) * (2 * (M_nat : ℝ) + (S : ℝ)) ^ S
            ≤ (N : ℝ) ^ 7 * ((N : ℝ) ^ 7) ^ S :=
              mul_le_mul h2S (pow_le_pow_left₀ (by positivity) h2MS S) (by positivity) (by positivity)
          _ = (N : ℝ) ^ (7 * (S + 1)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      refine hprod.trans ?_
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hN_pos]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      have h7S : 7 * ((S : ℝ) + 1) ≤ 2000 * (N : ℝ) * Real.log (N : ℝ) := by
        have hNlog1 : (1 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by nlinarith only [hN1, hlogN_ge2]
        linarith only [hS_le, hNlog1]
      have hmul := mul_le_mul_of_nonneg_right h7S (show 0 ≤ Real.log (N : ℝ) by linarith only [hlogN_ge2])
      linarith only [hmul, show 2000 * (N : ℝ) * Real.log (N : ℝ) * Real.log (N : ℝ) = 2000 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 by ring]
    have hexp_gap : 2000 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ (7 - 2 * Real.pi) * (M_nat : ℝ) := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hpi_ge : (1 / 2 : ℝ) ≤ 7 - 2 * Real.pi := by linarith only [hpi]
      have hsq : (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith only [hlogN_ge2]) hlogN_le_N 2
      have h1 : 2000 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ 2000 * (N : ℝ) ^ 3 := by
        have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2000 * (N : ℝ) by positivity)
        linarith only [this, show 2000 * (N : ℝ) * (N : ℝ) ^ 2 = 2000 * (N : ℝ) ^ 3 by ring]
      have h2 : 2000 * (N : ℝ) ^ 3 ≤ (1 / 8 : ℝ) * (N : ℝ) ^ 4 := by
        have : (16000 : ℝ) ≤ (N : ℝ) := by linarith only [hNR]
        have := mul_le_mul_of_nonneg_right this (show 0 ≤ (N : ℝ) ^ 3 by positivity)
        linarith only [this, show (N : ℝ) * (N : ℝ) ^ 3 = (N : ℝ) ^ 4 by ring]
      have h3 : (1 / 8 : ℝ) * (N : ℝ) ^ 4 ≤ (7 - 2 * Real.pi) * (M_nat : ℝ) := by
        have hM_nn : (0 : ℝ) ≤ (M_nat : ℝ) := Nat.cast_nonneg _
        have := mul_le_mul_of_nonneg_right hpi_ge hM_nn
        linarith only [this, hM_lo]
      linarith only [h1, h2, h3]
    refine le_trans ?_ h1
    rw [hq0M_eq, le_div_iff₀ (by positivity)]
    calc Real.exp (-7 * (M_nat : ℝ)) * (2 * (S : ℝ) * (2 * (M_nat : ℝ) + (S : ℝ)) ^ S)
        ≤ Real.exp (-7 * (M_nat : ℝ)) * Real.exp (2000 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hden_le (Real.exp_pos _).le
      _ = Real.exp (-7 * (M_nat : ℝ) + 2000 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-2 * Real.pi * (M_nat : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  -- Degree `1 ≤ D` and size bound `D + log ‖B‖₁ ≤ 1000 * N * (log N)^2`!
  have hD_ge1 : 1 ≤ D := by
    have hpos : 0 < ‖MvPolynomial.eval₂ (Int.castRingHom ℂ)
        (fun i : Fin 3 => ((![q0, 3 / Real.pi, Q0] : Fin 3 → ℝ) i : ℂ)) G‖ := by
      rw [← eval_homog3Poly]; exact lt_of_lt_of_le (Real.exp_pos _) hB_lo
    have hlt1 : ‖MvPolynomial.eval₂ (Int.castRingHom ℂ)
        (fun i : Fin 3 => ((![q0, 3 / Real.pi, Q0] : Fin 3 → ℝ) i : ℂ)) G‖ < 1 := by
      rw [← eval_homog3Poly]
      refine hB_up.trans_lt (Real.exp_lt_one_iff.mpr ?_)
      have hM_pos : (0 : ℝ) < (M_nat : ℝ) := by exact_mod_cast (show 0 < M_nat by omega)
      linarith
    exact one_le_totalDegree_of_eval_pos_lt_one hpos hlt1
  have hB_size : (D : ℝ) + Real.log (l1Norm (B.map (Int.castRingHom ℂ))) ≤
      1000 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    have hD_le : (D : ℝ) ≤ 204 * (N : ℝ) * Real.log (N : ℝ) := by
      have h1 : D ≤ 4 * N + S := (totalDegree_dropX3_le F).trans ((totalDegree_D12_iterate_le A k₀).trans (by omega))
      have h1R : (D : ℝ) ≤ 4 * (N : ℝ) + (S : ℝ) := by exact_mod_cast h1
      have h4N : 4 * (N : ℝ) ≤ 4 * (N : ℝ) * Real.log (N : ℝ) := by nlinarith only [hN_pos, hlogN_ge2]
      linarith only [h1R, hS_le, h4N]
    have hB_l1 : l1Norm (B.map (Int.castRingHom ℂ)) ≤ (N : ℝ) ^ (3 * S + 100 * N) := by
      have h1 : l1Norm (B.map (Int.castRingHom ℂ)) ≤ l1Norm (F.map (Int.castRingHom ℂ)) :=
        (l1Norm_homog3Poly_le G).trans (l1Norm_dropX3_le F)
      have h2 := l1Norm_D12_iterate_le A k₀
      have hbase3 : 12 * ((A.totalDegree + k₀ : ℕ) : ℝ) ≤ (N : ℝ) ^ 3 := by
        have hAk : ((A.totalDegree + k₀ : ℕ) : ℝ) ≤ 4 * (N : ℝ) + (S : ℝ) := by
          have : A.totalDegree + k₀ ≤ 4 * N + S := by omega
          exact_mod_cast this
        have hS_N2 : (S : ℝ) ≤ 200 * (N : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hlogN_le_N (show 0 ≤ 200 * (N : ℝ) by positivity)
          linarith only [hS_le, this, show 200 * (N : ℝ) * (N : ℝ) = 200 * (N : ℝ) ^ 2 by ring]
        have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN1]
        have h2500 : (2500 : ℝ) * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
          have := mul_le_mul_of_nonneg_right (show (2500 : ℝ) ≤ (N : ℝ) by linarith only [hNR]) (show 0 ≤ (N : ℝ) ^ 2 by positivity)
          linarith only [this, show (N : ℝ) * (N : ℝ) ^ 2 = (N : ℝ) ^ 3 by ring]
        linarith only [hAk, hS_N2, hN_sq, h2500]
      have hpow3 : (12 * ((A.totalDegree + k₀ : ℕ) : ℝ)) ^ k₀ ≤ (N : ℝ) ^ (3 * S) := by
        calc (12 * ((A.totalDegree + k₀ : ℕ) : ℝ)) ^ k₀
            ≤ ((N : ℝ) ^ 3) ^ k₀ := pow_le_pow_left₀ (by positivity) hbase3 k₀
          _ = (N : ℝ) ^ (3 * k₀) := (pow_mul _ _ _).symm
          _ ≤ (N : ℝ) ^ (3 * S) := pow_le_pow_right₀ hN1 (by omega)
      calc l1Norm (B.map (Int.castRingHom ℂ))
          ≤ l1Norm (F.map (Int.castRingHom ℂ)) := h1
        _ ≤ (12 * ((A.totalDegree + k₀ : ℕ) : ℝ)) ^ k₀ * l1Norm (A.map (Int.castRingHom ℂ)) := h2
        _ ≤ (N : ℝ) ^ (3 * S) * (N : ℝ) ^ (100 * N) := mul_le_mul hpow3 hl1_N (l1Norm_nonneg _) (by positivity)
        _ = (N : ℝ) ^ (3 * S + 100 * N) := (pow_add _ _ _).symm
    have hB0 : B ≠ 0 := fun h0 => by
      rw [h0, MvPolynomial.eval₂_zero, norm_zero] at hB_lo; linarith [Real.exp_pos (-7 * (M_nat : ℝ))]
    have hB_l1_pos : 0 < l1Norm (B.map (Int.castRingHom ℂ)) :=
      lt_of_lt_of_le zero_lt_one (l1Norm_ge_one_of_int_ne_zero hB0)
    have hlog_l1 : Real.log (l1Norm (B.map (Int.castRingHom ℂ))) ≤ 700 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have h1 := Real.log_le_log hB_l1_pos hB_l1
      rw [Real.log_pow] at h1
      push_cast at h1
      have h100 : 100 * (N : ℝ) ≤ 100 * (N : ℝ) * Real.log (N : ℝ) := by nlinarith only [hN_pos, hlogN_ge2]
      have hcomb : 3 * (S : ℝ) + 100 * (N : ℝ) ≤ 700 * (N : ℝ) * Real.log (N : ℝ) := by linarith only [hS_le, h100]
      have hmul := mul_le_mul_of_nonneg_right hcomb (show 0 ≤ Real.log (N : ℝ) by linarith only [hlogN_ge2])
      linarith only [h1, hmul, show 700 * (N : ℝ) * Real.log (N : ℝ) * Real.log (N : ℝ) = 700 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 by ring]
    have hD_le2 : (D : ℝ) ≤ 204 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have h1 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith only [hlogN_ge2]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 204 * (N : ℝ) by positivity)
      linarith only [hD_le, h2, show 204 * (N : ℝ) * Real.log (N : ℝ) = 204 * (N : ℝ) * Real.log (N : ℝ) by rfl]
    linarith only [hD_le2, hlog_l1]
  exact ⟨D, B, (M_nat : ℝ), hD_ge1, homog3Poly_isHomogeneous G, hB_size, hM_lo, hM_hi, hB_lo, hB_up⟩

/-- **Nesterenko's 1996 Theorem** for `(q₀, 3/π, Q₀)`: algebraic independence over `ℚ`. -/
theorem algIndep_q0_three_div_pi_Q0 :
    AlgebraicIndependent ℚ (![q0, 3 / Real.pi, Q0] : Fin 3 → ℝ) := by
  classical
  let D : ℕ → ℕ := fun N =>
    if h : 100000 ≤ N then Classical.choose (exists_criterion_poly_at_N h) else 1
  let B : ℕ → MvPolynomial (Fin 4) ℤ := fun N =>
    if h : 100000 ≤ N then Classical.choose (Classical.choose_spec (exists_criterion_poly_at_N h)) else MvPolynomial.X 0
  let M : ℕ → ℝ := fun N =>
    if h : 100000 ≤ N then Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_criterion_poly_at_N h))) else 0
  have hspec : ∀ N (h : 100000 ≤ N),
      1 ≤ D N ∧ (B N).IsHomogeneous (D N) ∧
      (D N : ℝ) + Real.log (l1Norm ((B N).map (Int.castRingHom ℂ))) ≤ 1000 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ∧
      (1 / 4 : ℝ) * (N : ℝ) ^ (4 : ℕ) ≤ M N ∧ M N ≤ 57340 * (N : ℝ) ^ ((9 : ℝ) / 2) ∧
      Real.exp (-7 * M N) ≤
        ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (Fin.cases 1 (fun i => ((![q0, 3 / Real.pi, Q0] : Fin 3 → ℝ) i : ℂ))) (B N)‖ ∧
      ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (Fin.cases 1 (fun i => ((![q0, 3 / Real.pi, Q0] : Fin 3 → ℝ) i : ℂ))) (B N)‖ ≤
        Real.exp (-5 * M N) := fun N h => by
    simp only [D, B, M, dite_eq_left h]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (exists_criterion_poly_at_N h)))
  exact nesterenko_transcendence_criterion (![q0, 3 / Real.pi, Q0] : Fin 3 → ℝ)
    (C_T := 1000) (c₁ := 1 / 4) (C₂ := 57340) (N₀ := 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun N h => (hspec N h).1)
    (fun N h => (hspec N h).2.1)
    (fun N h => (hspec N h).2.2.1)
    (fun N h => (hspec N h).2.2.2.1)
    (fun N h => (hspec N h).2.2.2.2.1)
    (fun N h => (hspec N h).2.2.2.2.2.1)
    (fun N h => (hspec N h).2.2.2.2.2.2)

/-- Main theorem: `π` and `e^π` are algebraically independent over `ℚ`. -/
theorem algIndep_pi_exp_pi :
    AlgebraicIndependent ℚ (![Real.pi, Real.exp Real.pi] : Fin 2 → ℝ) :=
  algIndep_pi_exp_pi_of_algIndep_triple algIndep_q0_three_div_pi_Q0

end CriterionConstruction

end Nesterenko1996.Siegel
