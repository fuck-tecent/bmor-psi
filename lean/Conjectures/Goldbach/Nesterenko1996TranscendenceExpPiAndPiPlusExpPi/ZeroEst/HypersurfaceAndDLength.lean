import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.DLength
import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ZeroEst.Generators
import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ZeroEst.ResultantLength

/-!
# Hypersurface Chow Bridge and Affine D-Length Wrapper

Part 1:
1. `evalPQR4_Dtilde` and `evalPQR4_order_le_Dtilde_iterate`: `evalPQR4 (Dtilde F) = thetaOp (evalPQR4 F)`
   and `q`-adic order never decreases under `Dtilde^[k]`.
2. `Dtilde_iterate_isHomogeneous` and `polyZDeg_Dtilde_iterate_le`: degree bounds under `Dtilde^[k]`.
3. `Daff`, `derivLoc`, and `dlength_not_mem_prime`: lifting `DLength.exists_iterate_deriv_not_mem_maximalIdeal`
   to homogeneous polynomials in `ℂ[z][X₀, X₁, X₂, X₃]` and admissible primes `𝔮` not containing `Δ̃`.

Part 2:
4. `hypersurface_chow_bridge`: for an irreducible homogeneous `F ∈ ℂ[z][X₀, X₁, X₂, X₃]` of degree
   `d₂ ≥ 1` with `¬ (X 0 ∣ F)` and `∀ p, F ≠ C p`, constructs `𝔭 = Ideal.span {F}` (`AdmissiblePrime`,
   `HasDim h𝔭 2`) with `chowDeg h𝔭 hdim ≤ d₂`, `polyZDeg (chowForm h𝔭 hdim) ≤ polyZDeg F`, and
   `(evalPQR4 F).order.toNat ≤ chowOrd h𝔭 hdim + polyZDeg F`.
-/

namespace Nesterenko1996.ZeroEst

open MvPolynomial Nesterenko1996.ChowForm

section DtildeProperties

lemma evalPQR4_eq_eval₂_dehomog (F : MvPolynomial (Fin 4) (Polynomial ℂ)) :
    evalPQR4 F = (dehomog F).eval₂ evalSer3.toRingHom PowerSeries.X := by
  let ψ : MvPolynomial (Fin 4) (Polynomial ℂ) →+* PowerSeries ℂ :=
    (Polynomial.eval₂RingHom evalSer3.toRingHom PowerSeries.X).comp dehomog.toRingHom
  suffices h : evalPQR4 = ψ from RingHom.congr_fun h F
  apply MvPolynomial.ringHom_ext
  · intro p
    rw [evalPQR4, MvPolynomial.eval₂Hom_C]
    change polyZToPS p = (dehomog (MvPolynomial.C p)).eval₂ evalSer3.toRingHom PowerSeries.X
    rw [dehomog_C]
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, Polynomial.map_add, Polynomial.eval₂_add, h₁, h₂]
    | monomial n a =>
      rw [Polynomial.map_monomial, Polynomial.eval₂_monomial, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, ← MvPolynomial.algebraMap_eq, evalSer3.commutes]
      simp only [polyZToPS, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow]
      rfl
  · intro i
    rw [evalPQR4, MvPolynomial.eval₂Hom_X']
    change gammaPQR i = (dehomog (MvPolynomial.X i)).eval₂ evalSer3.toRingHom PowerSeries.X
    match i with
    | 0 => rw [dehomog_X0, Polynomial.eval₂_one]; rfl
    | 1 => rw [dehomog_X1, Polynomial.eval₂_C]; simp [gammaPQR, evalSer3]
    | 2 => rw [dehomog_X2, Polynomial.eval₂_C]; simp [gammaPQR, evalSer3]
    | 3 => rw [dehomog_X3, Polynomial.eval₂_C]; simp [gammaPQR, evalSer3]

lemma evalPQR4_Dtilde_eq (F : MvPolynomial (Fin 4) (Polynomial ℂ)) :
    evalPQR4 (Dtilde F) = thetaOp (evalPQR4 F) := by
  rw [evalPQR4_eq_eval₂_dehomog, dehomog_Dtilde, eval₂_DPoly, ← evalPQR4_eq_eval₂_dehomog]

lemma order_le_order_thetaOp (f : PowerSeries ℂ) : f.order ≤ (thetaOp f).order := by
  by_cases h0 : thetaOp f = 0
  · rw [h0, PowerSeries.order_zero]; exact le_top
  · have hf0 : f ≠ 0 := by
      intro hf
      apply h0
      rw [hf]
      ext n
      simp [thetaOp]
    have hcoeff : PowerSeries.coeff (thetaOp f).order.toNat (thetaOp f) ≠ 0 :=
      PowerSeries.coeff_order h0
    have hmul : (((thetaOp f).order.toNat : ℂ)) *
        PowerSeries.coeff (thetaOp f).order.toNat f ≠ 0 := by
      simpa [thetaOp] using hcoeff
    have hfc : PowerSeries.coeff (thetaOp f).order.toNat f ≠ 0 := right_ne_zero_of_mul hmul
    have hle : f.order ≤ ((thetaOp f).order.toNat : ℕ∞) :=
      PowerSeries.order_le (thetaOp f).order.toNat hfc
    rwa [ENat.natCast_toNat (PowerSeries.order_eq_top.not.mpr h0)] at hle

lemma evalPQR4_order_le_Dtilde_iterate (F : MvPolynomial (Fin 4) (Polynomial ℂ)) (k : ℕ) :
    (evalPQR4 F).order ≤ (evalPQR4 ((Dtilde^[k]) F)).order := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', evalPQR4_Dtilde_eq]
    exact ih.trans (order_le_order_thetaOp _)

lemma Dtilde_iterate_isHomogeneous {d : ℕ} {F : MvPolynomial (Fin 4) (Polynomial ℂ)}
    (hF : F.IsHomogeneous d) (k : ℕ) :
    ((Dtilde^[k]) F).IsHomogeneous (d + k) := by
  induction k with
  | zero => simpa using hF
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← Nat.add_assoc]
    exact Dtilde_isHomogeneous ih

private lemma polyZDeg_add_le_aux {σ : Type*} (f g : MvPolynomial σ (Polynomial ℂ)) :
    polyZDeg (f + g) ≤ max (polyZDeg f) (polyZDeg g) := by
  rw [polyZDeg_le_iff]
  intro e
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le_max (coeff_natDegree_le_polyZDeg f e) (coeff_natDegree_le_polyZDeg g e))

private lemma polyZDeg_sub_le_aux {σ : Type*} (f g : MvPolynomial σ (Polynomial ℂ)) :
    polyZDeg (f - g) ≤ max (polyZDeg f) (polyZDeg g) := by
  rw [polyZDeg_le_iff]
  intro e
  rw [MvPolynomial.coeff_sub]
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le_max (coeff_natDegree_le_polyZDeg f e) (coeff_natDegree_le_polyZDeg g e))

private lemma polyZDeg_mul_le_aux {σ : Type*} (f g : MvPolynomial σ (Polynomial ℂ)) :
    polyZDeg (f * g) ≤ polyZDeg f + polyZDeg g := by
  classical
  rw [polyZDeg_le_iff]
  intro e
  rw [MvPolynomial.coeff_mul]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun ab _ => ?_)
  exact (Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add (coeff_natDegree_le_polyZDeg f ab.1) (coeff_natDegree_le_polyZDeg g ab.2))

private lemma polyZDeg_X_aux {σ : Type*} (i : σ) :
    polyZDeg (MvPolynomial.X i : MvPolynomial σ (Polynomial ℂ)) = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  rw [polyZDeg_le_iff]
  intro e
  rw [MvPolynomial.coeff_X]
  split_ifs <;> simp

private lemma polyZDeg_derivZ_le (p : Polynomial ℂ) : (derivZ p).natDegree ≤ p.natDegree := by
  change (Polynomial.X * Polynomial.derivative p).natDegree ≤ p.natDegree
  by_cases hp : p.natDegree = 0
  · conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hp]
    rw [Polynomial.derivative_C, mul_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · calc (Polynomial.X * Polynomial.derivative p).natDegree
        ≤ Polynomial.X.natDegree + (Polynomial.derivative p).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 1 + (p.natDegree - 1) := by
          rw [Polynomial.natDegree_X]
          exact Nat.add_le_add_left (Polynomial.natDegree_derivative_le p) 1
      _ = p.natDegree := by omega

private lemma polyZDeg_Dtilde_X (k : Fin 4) : polyZDeg (Dtilde (MvPolynomial.X k)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  match k with
  | 0 => rw [Dtilde_X0, polyZDeg_zero]
  | 1 =>
    rw [Dtilde_X1]
    refine (polyZDeg_mul_le_aux _ _).trans ?_
    rw [polyZDeg_C, Polynomial.natDegree_C, zero_add]
    refine (polyZDeg_sub_le_aux _ _).trans (max_le ?_ ?_)
    · rw [pow_two]; exact (polyZDeg_mul_le_aux _ _).trans (by simp [polyZDeg_X_aux])
    · exact (polyZDeg_mul_le_aux _ _).trans (by simp [polyZDeg_X_aux])
  | 2 =>
    rw [Dtilde_X2]
    refine (polyZDeg_mul_le_aux _ _).trans ?_
    rw [polyZDeg_C, Polynomial.natDegree_C, zero_add]
    refine (polyZDeg_sub_le_aux _ _).trans (max_le ?_ ?_)
    · exact (polyZDeg_mul_le_aux _ _).trans (by simp [polyZDeg_X_aux])
    · exact (polyZDeg_mul_le_aux _ _).trans (by simp [polyZDeg_X_aux])
  | 3 =>
    rw [Dtilde_X3]
    refine (polyZDeg_mul_le_aux _ _).trans ?_
    rw [polyZDeg_C, Polynomial.natDegree_C, zero_add]
    refine (polyZDeg_sub_le_aux _ _).trans (max_le ?_ ?_)
    · exact (polyZDeg_mul_le_aux _ _).trans (by simp [polyZDeg_X_aux])
    · rw [pow_two]; exact (polyZDeg_mul_le_aux _ _).trans (by simp [polyZDeg_X_aux])

lemma polyZDeg_Dtilde_le (F : MvPolynomial (Fin 4) (Polynomial ℂ)) :
    polyZDeg (Dtilde F) ≤ polyZDeg F := by
  classical
  have hmon : ∀ e ∈ F.support, polyZDeg (Dtilde (MvPolynomial.monomial e (F.coeff e))) ≤ polyZDeg F := by
    intro e _
    rw [MvPolynomial.monomial_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hprod_deg : polyZDeg (e.prod fun i n => (MvPolynomial.X i : MvPolynomial (Fin 4) (Polynomial ℂ)) ^ n) = 0 := by
      have hpow : ∀ (s : Finset (Fin 4)),
          polyZDeg (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin 4) (Polynomial ℂ)) ^ e i) = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty, show (1 : MvPolynomial (Fin 4) (Polynomial ℂ)) = MvPolynomial.C 1 from (map_one _).symm,
            polyZDeg_C, Polynomial.natDegree_one]
        | @insert a s has ih =>
          rw [Finset.prod_insert has]
          apply Nat.eq_zero_of_le_zero
          refine (polyZDeg_mul_le_aux _ _).trans ?_
          rw [ih, add_zero]
          have hpowX : ∀ n : ℕ, polyZDeg ((MvPolynomial.X a : MvPolynomial (Fin 4) (Polynomial ℂ)) ^ n) = 0 := by
            intro n
            induction n with
            | zero =>
              rw [pow_zero, show (1 : MvPolynomial (Fin 4) (Polynomial ℂ)) = MvPolynomial.C 1 from (map_one _).symm,
                polyZDeg_C, Polynomial.natDegree_one]
            | succ n ihn =>
              rw [pow_succ]
              exact Nat.eq_zero_of_le_zero ((polyZDeg_mul_le_aux _ _).trans (by rw [ihn, polyZDeg_X_aux]))
          rw [hpowX]
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      exact hpow Finset.univ
    have hDprod_deg : polyZDeg (Dtilde (e.prod fun i n =>
        (MvPolynomial.X i : MvPolynomial (Fin 4) (Polynomial ℂ)) ^ n)) = 0 := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      have hfin : ∀ s : Finset (Fin 4),
          polyZDeg (Dtilde (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin 4) (Polynomial ℂ)) ^ e i)) = 0 ∧
          polyZDeg (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin 4) (Polynomial ℂ)) ^ e i) = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty, Derivation.map_one_eq_zero, polyZDeg_zero,
            show (1 : MvPolynomial (Fin 4) (Polynomial ℂ)) = MvPolynomial.C 1 from (map_one _).symm,
            polyZDeg_C, Polynomial.natDegree_one]
          exact ⟨rfl, rfl⟩
        | @insert a s has ih =>
          have hpowX : ∀ n : ℕ,
              polyZDeg (Dtilde ((MvPolynomial.X a : MvPolynomial (Fin 4) (Polynomial ℂ)) ^ n)) = 0 ∧
              polyZDeg ((MvPolynomial.X a : MvPolynomial (Fin 4) (Polynomial ℂ)) ^ n) = 0 := by
            intro n
            induction n with
            | zero =>
              rw [pow_zero, Derivation.map_one_eq_zero, polyZDeg_zero,
                show (1 : MvPolynomial (Fin 4) (Polynomial ℂ)) = MvPolynomial.C 1 from (map_one _).symm,
                polyZDeg_C, Polynomial.natDegree_one]
              exact ⟨rfl, rfl⟩
            | succ n ihn =>
              rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
              refine ⟨Nat.eq_zero_of_le_zero ((polyZDeg_add_le_aux _ _).trans (max_le
                ((polyZDeg_mul_le_aux _ _).trans (by rw [ihn.2, polyZDeg_Dtilde_X]))
                ((polyZDeg_mul_le_aux _ _).trans (by rw [polyZDeg_X_aux, ihn.1])))),
                Nat.eq_zero_of_le_zero ((polyZDeg_mul_le_aux _ _).trans (by rw [ihn.2, polyZDeg_X_aux]))⟩
          rw [Finset.prod_insert has, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          refine ⟨Nat.eq_zero_of_le_zero ((polyZDeg_add_le_aux _ _).trans (max_le
            ((polyZDeg_mul_le_aux _ _).trans (by rw [(hpowX (e a)).2, ih.1]))
            ((polyZDeg_mul_le_aux _ _).trans (by rw [ih.2, (hpowX (e a)).1])))),
            Nat.eq_zero_of_le_zero ((polyZDeg_mul_le_aux _ _).trans (by rw [(hpowX (e a)).2, ih.2]))⟩
      exact (hfin Finset.univ).1
    refine (polyZDeg_add_le_aux _ _).trans (max_le ?_ ?_)
    · refine (polyZDeg_mul_le_aux _ _).trans ?_
      rw [polyZDeg_C, hDprod_deg, add_zero]
      exact coeff_natDegree_le_polyZDeg F e
    · refine (polyZDeg_mul_le_aux _ _).trans ?_
      rw [hprod_deg, zero_add, Dtilde_C]
      refine (polyZDeg_mul_le_aux _ _).trans ?_
      rw [polyZDeg_X_aux, zero_add, polyZDeg_C]
      exact (polyZDeg_derivZ_le _).trans (coeff_natDegree_le_polyZDeg F e)
  conv_lhs => rw [F.as_sum, map_sum]
  have hsum : ∀ s : Finset (Fin 4 →₀ ℕ),
      (∀ e ∈ s, polyZDeg (Dtilde (MvPolynomial.monomial e (F.coeff e))) ≤ polyZDeg F) →
      polyZDeg (∑ e ∈ s, Dtilde (MvPolynomial.monomial e (F.coeff e))) ≤ polyZDeg F := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, polyZDeg_zero]; exact Nat.zero_le _
    | @insert e s hes ih =>
      rw [Finset.sum_insert hes]
      exact (polyZDeg_add_le_aux _ _).trans
        (max_le (hs e (Finset.mem_insert_self e s)) (ih fun u hu => hs u (Finset.mem_insert_of_mem hu)))
  exact hsum F.support hmon

lemma polyZDeg_Dtilde_iterate_le (F : MvPolynomial (Fin 4) (Polynomial ℂ)) (k : ℕ) :
    polyZDeg ((Dtilde^[k]) F) ≤ polyZDeg F := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (polyZDeg_Dtilde_le _).trans ih

end DtildeProperties

section AffineDLength

/-- Right inverse `ℂ[z][x₁, x₂, x₃] →ₐ[ℂ[z]] ℂ[z][X₀, X₁, X₂, X₃]` to `dehomogR (Polynomial ℂ)`. -/
noncomputable def liftAff :
    MvPolynomial (Fin 3) (Polynomial ℂ) →ₐ[Polynomial ℂ] MvPolynomial (Fin 4) (Polynomial ℂ) :=
  MvPolynomial.aeval (fun i : Fin 3 => (MvPolynomial.X i.succ : MvPolynomial (Fin 4) (Polynomial ℂ)))

lemma dehomogR_liftAff (g : MvPolynomial (Fin 3) (Polynomial ℂ)) :
    dehomogR (Polynomial ℂ) (liftAff g) = g := by
  have hcomp : (dehomogR (Polynomial ℂ)).comp liftAff = AlgHom.id (Polynomial ℂ) _ := by
    ext i; simp [liftAff, dehomogR]
  exact AlgHom.congr_fun hcomp g

private lemma algebraMap_rat_mvPoly {σ : Type*} (q : ℚ) :
    algebraMap ℚ (MvPolynomial σ (Polynomial ℂ)) q = MvPolynomial.C (Polynomial.C (q : ℂ)) := by
  change MvPolynomial.C (Polynomial.C (algebraMap ℚ ℂ q)) = MvPolynomial.C (Polynomial.C (q : ℂ))
  simp

/-- The affine Ramanujan derivation on `ℂ[z][x₁, x₂, x₃]`, intertwined with `Dtilde` via `dehomogR`. -/
noncomputable def Daff :
    Derivation ℚ (MvPolynomial (Fin 3) (Polynomial ℂ)) (MvPolynomial (Fin 3) (Polynomial ℂ)) where
  toFun g := dehomogR (Polynomial ℂ) (Dtilde (liftAff g))
  map_add' f g := by rw [map_add, map_add, map_add]
  map_smul' q g := by
    change dehomogR (Polynomial ℂ) (Dtilde (liftAff (q • g))) =
      q • dehomogR (Polynomial ℂ) (Dtilde (liftAff g))
    rw [Algebra.smul_def, Algebra.smul_def, algebraMap_rat_mvPoly, map_mul]
    have hliftC : liftAff (MvPolynomial.C (Polynomial.C (q : ℂ))) =
        MvPolynomial.C (Polynomial.C (q : ℂ)) := by
      rw [liftAff, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    have hdehC : dehomogR (Polynomial ℂ) (MvPolynomial.C (Polynomial.C (q : ℂ))) =
        MvPolynomial.C (Polynomial.C (q : ℂ)) := by
      rw [dehomogR, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [hliftC, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hCq : Dtilde (MvPolynomial.C (Polynomial.C (q : ℂ))) = 0 := by
      change Dtilde (algebraMap ℂ (MvPolynomial (Fin 4) (Polynomial ℂ)) (q : ℂ)) = 0
      exact Derivation.map_algebraMap Dtilde (q : ℂ)
    rw [hCq, mul_zero, add_zero, map_mul, hdehC]
  map_one_eq_zero' := by
    change dehomogR (Polynomial ℂ) (Dtilde (liftAff 1)) = 0
    rw [map_one, Derivation.map_one_eq_zero, map_zero]
  leibniz' f g := by
    change dehomogR (Polynomial ℂ) (Dtilde (liftAff (f * g))) =
      f • dehomogR (Polynomial ℂ) (Dtilde (liftAff g)) +
        g • dehomogR (Polynomial ℂ) (Dtilde (liftAff f))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      dehomogR_liftAff, dehomogR_liftAff, smul_eq_mul, smul_eq_mul]

lemma dehomogR_Dtilde (F : MvPolynomial (Fin 4) (Polynomial ℂ)) :
    dehomogR (Polynomial ℂ) (Dtilde F) = Daff (dehomogR (Polynomial ℂ) F) := by
  induction F using MvPolynomial.induction_on with
  | C p =>
    change dehomogR (Polynomial ℂ) (Dtilde (MvPolynomial.C p)) =
      dehomogR (Polynomial ℂ) (Dtilde (liftAff (dehomogR (Polynomial ℂ) (MvPolynomial.C p))))
    rw [dehomogR, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, liftAff, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
  | add f g hf hg =>
    rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [Dtilde.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      map_mul, Daff.leibniz, smul_eq_mul, smul_eq_mul, hf]
    have hXi : dehomogR (Polynomial ℂ) (Dtilde (MvPolynomial.X i)) =
        Daff (dehomogR (Polynomial ℂ) (MvPolynomial.X i)) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Dtilde_X0, map_zero, dehomogR_X0, Derivation.map_one_eq_zero]
      · change dehomogR (Polynomial ℂ) (Dtilde (MvPolynomial.X j.succ)) =
          dehomogR (Polynomial ℂ) (Dtilde (liftAff (dehomogR (Polynomial ℂ) (MvPolynomial.X j.succ))))
        rw [dehomogR_X_succ]
        simp [liftAff]
    rw [hXi]

lemma dehomogR_Dtilde_iterate (F : MvPolynomial (Fin 4) (Polynomial ℂ)) (k : ℕ) :
    dehomogR (Polynomial ℂ) ((Dtilde^[k]) F) = (Daff^[k]) (dehomogR (Polynomial ℂ) F) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, dehomogR_Dtilde]

/-- Quotient-rule extension of a `ℚ`-derivation from a domain `R` to any localization `L` at
a submonoid `S ≤ nonZeroDivisors R`. -/
noncomputable def derivLoc {R L : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]
    [CommRing L] [Algebra R L] [Algebra ℚ L] [IsScalarTower ℚ R L]
    (S : Submonoid R) (hS : S ≤ nonZeroDivisors R) [IsLocalization S L]
    (D : Derivation ℚ R R) : Derivation ℚ L L := by
  classical
  let ι : R →+* L := algebraMap R L
  let invS : S → L := fun b => (((IsLocalization.map_units L b).unit)⁻¹ : Lˣ)
  have hinv_mul : ∀ b : S, invS b * ι b = 1 := fun b => by
    change (((IsLocalization.map_units L b).unit)⁻¹ : Lˣ).val *
      ((IsLocalization.map_units L b).unit : Lˣ).val = 1
    exact Units.inv_mul (IsLocalization.map_units L b).unit
  have hinv_hom : ∀ b₁ b₂ : S, invS (b₁ * b₂) = invS b₁ * invS b₂ := fun b₁ b₂ => by
    have h1 : invS (b₁ * b₂) * (ι b₁ * ι b₂) = 1 := by
      have := hinv_mul (b₁ * b₂)
      rwa [Submonoid.coe_mul, map_mul] at this
    calc invS (b₁ * b₂)
        = invS (b₁ * b₂) * (invS b₁ * ι b₁) * (invS b₂ * ι b₂) := by
            rw [hinv_mul b₁, hinv_mul b₂, mul_one, mul_one]
      _ = (invS (b₁ * b₂) * (ι b₁ * ι b₂)) * (invS b₁ * invS b₂) := by ring
      _ = invS b₁ * invS b₂ := by rw [h1, one_mul]
  have hmk_eq : ∀ (a : R) (b : S), IsLocalization.mk' L a b = ι a * invS b := fun a b => by
    have hspec : ι b * IsLocalization.mk' L a b = ι a := by
      simp [ι, mul_comm]
    linear_combination invS b * hspec - IsLocalization.mk' L a b * (hinv_mul b)
  have hraw_eq : ∀ (a₁ a₂ : R) (b₁ b₂ : S),
      IsLocalization.mk' L a₁ b₁ = IsLocalization.mk' L a₂ b₂ →
        (ι (D a₁) * ι b₁ - ι a₁ * ι (D b₁)) * (invS b₁) ^ 2 =
          (ι (D a₂) * ι b₂ - ι a₂ * ι (D b₂)) * (invS b₂) ^ 2 := by
    intro a₁ a₂ b₁ b₂ heq
    have hιeq : ι (b₂ * a₁) = ι (b₁ * a₂) :=
      (IsLocalization.mk'_eq_iff_eq (M := S)).mp heq
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists S L).mp hιeq
    have hmul : a₁ * b₂ = a₂ * b₁ := by
      have hc0 : (c : R) ≠ 0 := nonZeroDivisors.ne_zero (hS c.2)
      have hc' : (c : R) * (a₁ * b₂) = (c : R) * (a₂ * b₁) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hc
      exact mul_left_cancel₀ hc0 hc'
    have hD := congr_arg D hmul
    rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul] at hD
    have hmulL : ι a₁ * ι b₂ = ι a₂ * ι b₁ := by rw [← map_mul, ← map_mul, hmul]
    have hDL : ι a₁ * ι (D b₂) + ι b₂ * ι (D a₁) = ι a₂ * ι (D b₁) + ι b₁ * ι (D a₂) := by
      simpa only [map_add, map_mul] using congr_arg ι hD
    have hnum : (ι (D a₁) * ι b₁ - ι a₁ * ι (D b₁)) * (ι b₂) ^ 2 =
        (ι (D a₂) * ι b₂ - ι a₂ * ι (D b₂)) * (ι b₁) ^ 2 := by
      linear_combination (ι b₁ * ι b₂) * hDL - (ι (D b₁) * ι b₂ + ι b₁ * ι (D b₂)) * hmulL
    calc (ι (D a₁) * ι b₁ - ι a₁ * ι (D b₁)) * (invS b₁) ^ 2
        = ((ι (D a₁) * ι b₁ - ι a₁ * ι (D b₁)) * (ι b₂) ^ 2) * (invS b₁) ^ 2 * (invS b₂) ^ 2 := by
            linear_combination -((ι (D a₁) * ι b₁ - ι a₁ * ι (D b₁)) * (invS b₁) ^ 2 *
              (invS b₂ * ι b₂ + 1)) * (hinv_mul b₂)
      _ = ((ι (D a₂) * ι b₂ - ι a₂ * ι (D b₂)) * (ι b₁) ^ 2) * (invS b₁) ^ 2 * (invS b₂) ^ 2 := by
            rw [hnum]
      _ = (ι (D a₂) * ι b₂ - ι a₂ * ι (D b₂)) * (invS b₂) ^ 2 := by
            linear_combination ((ι (D a₂) * ι b₂ - ι a₂ * ι (D b₂)) * (invS b₂) ^ 2 *
              (invS b₁ * ι b₁ + 1)) * (hinv_mul b₁)
  let hraw : R → S → L := fun a b => (ι (D a) * ι b - ι a * ι (D b)) * (invS b) ^ 2
  let f : L → L := fun x =>
    let p := Classical.choose (IsLocalization.mk'_surjective S x)
    hraw p.1 p.2
  have hf_mk : ∀ (a : R) (b : S), f (IsLocalization.mk' L a b) = hraw a b := fun a b =>
    hraw_eq _ a _ b (Classical.choose_spec (IsLocalization.mk'_surjective S (IsLocalization.mk' L a b)))
  have hf_add : ∀ x y : L, f (x + y) = f x + f y := by
    intro x y
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := IsLocalization.mk'_surjective S x
    obtain ⟨⟨a₂, b₂⟩, rfl⟩ := IsLocalization.mk'_surjective S y
    dsimp only
    rw [← IsLocalization.mk'_add, hf_mk, hf_mk, hf_mk]
    dsimp only [hraw]
    rw [hinv_hom, Submonoid.coe_mul, map_mul, map_add, Derivation.leibniz, Derivation.leibniz,
      Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]
    linear_combination
      ((ι (D a₁) * ι b₁ - ι a₁ * ι (D b₁)) * (invS b₁) ^ 2 * (invS b₂ * ι b₂ + 1)) * (hinv_mul b₂) +
      ((ι (D a₂) * ι b₂ - ι a₂ * ι (D b₂)) * (invS b₂) ^ 2 * (invS b₁ * ι b₁ + 1)) * (hinv_mul b₁)
  have hf_mul : ∀ x y : L, f (x * y) = x * f y + y * f x := by
    intro x y
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := IsLocalization.mk'_surjective S x
    obtain ⟨⟨a₂, b₂⟩, rfl⟩ := IsLocalization.mk'_surjective S y
    dsimp only
    rw [← IsLocalization.mk'_mul, hf_mk, hf_mk, hf_mk, hmk_eq a₁ b₁, hmk_eq a₂ b₂]
    dsimp only [hraw]
    rw [hinv_hom, Submonoid.coe_mul, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]
    linear_combination
      (ι a₁ * invS b₁ * (ι (D a₂) * ι b₂ - ι a₂ * ι (D b₂)) * (invS b₂) ^ 2) * (hinv_mul b₁) +
      (ι a₂ * invS b₂ * (ι (D a₁) * ι b₁ - ι a₁ * ι (D b₁)) * (invS b₁) ^ 2) * (hinv_mul b₂)
  have hf_one : f 1 = 0 := by
    have h1 : (1 : L) = IsLocalization.mk' L (1 : R) (1 : S) := by
      rw [IsLocalization.mk'_one, map_one]
    rw [h1, hf_mk]
    dsimp only [hraw]
    rw [Submonoid.coe_one, Derivation.map_one_eq_zero, map_zero, zero_mul, mul_zero, sub_self,
      zero_mul]
  have hf_smul : ∀ (q : ℚ) (x : L), f (q • x) = q • f x := by
    intro q x
    rw [Algebra.smul_def, Algebra.smul_def, hf_mul]
    have hq0 : f (algebraMap ℚ L q) = 0 := by
      have hq : algebraMap ℚ L q = IsLocalization.mk' L (algebraMap ℚ R q) (1 : S) := by
        rw [IsLocalization.mk'_one, ← IsScalarTower.algebraMap_apply ℚ R L]
      rw [hq, hf_mk]
      dsimp only [hraw]
      rw [Derivation.map_algebraMap, Submonoid.coe_one, Derivation.map_one_eq_zero,
        map_zero, zero_mul, mul_zero, sub_self, zero_mul]
    rw [hq0, mul_zero, add_zero]
  exact
    { toFun := f
      map_add' := hf_add
      map_smul' := hf_smul
      map_one_eq_zero' := hf_one
      leibniz' := fun x y => by
        change f (x * y) = x * f y + y * f x
        exact hf_mul x y }

lemma derivLoc_algebraMap {R L : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]
    [CommRing L] [Algebra R L] [Algebra ℚ L] [IsScalarTower ℚ R L]
    (S : Submonoid R) (hS : S ≤ nonZeroDivisors R) [IsLocalization S L]
    (D : Derivation ℚ R R) (a : R) :
    derivLoc S hS D (algebraMap R L a) = algebraMap R L (D a) := by
  classical
  let ι : R →+* L := algebraMap R L
  let invS : S → L := fun b => (((IsLocalization.map_units L b).unit)⁻¹ : Lˣ)
  have hinv_mul : ∀ b : S, invS b * ι b = 1 := fun b =>
    Units.inv_mul (IsLocalization.map_units L b).unit
  change (let p := Classical.choose (IsLocalization.mk'_surjective S (ι a));
    (ι (D p.1) * ι p.2 - ι p.1 * ι (D p.2)) * (invS p.2) ^ 2) = ι (D a)
  set p := Classical.choose (IsLocalization.mk'_surjective S (ι a))
  have hp : IsLocalization.mk' L p.1 p.2 = IsLocalization.mk' L a (1 : S) :=
    (Classical.choose_spec (IsLocalization.mk'_surjective S (ι a))).trans
      (IsLocalization.mk'_one L a).symm
  have hιeq : ι ((1 : S) * p.1) = ι (p.2 * a) :=
    (IsLocalization.mk'_eq_iff_eq (M := S)).mp hp
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists S L).mp hιeq
  have hmul : p.1 = a * p.2 := by
    have hc0 : (c : R) ≠ 0 := nonZeroDivisors.ne_zero (hS c.2)
    have hc' : (c : R) * p.1 = (c : R) * (a * p.2) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hc
    exact mul_left_cancel₀ hc0 hc'
  have hD := congr_arg D hmul
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
  have hmulL : ι p.1 = ι a * ι p.2 := by rw [hmul, map_mul]
  have hDL : ι (D p.1) = ι a * ι (D p.2) + ι p.2 * ι (D a) := by
    simpa only [map_add, map_mul] using congr_arg ι hD
  have hnum : ι (D p.1) * ι p.2 - ι p.1 * ι (D p.2) = ι (D a) * (ι p.2) ^ 2 := by
    linear_combination ι p.2 * hDL - ι (D p.2) * hmulL
  dsimp only
  rw [hnum]
  linear_combination (ι (D a) * (invS p.2 * ι p.2 + 1)) * (hinv_mul p.2)

lemma derivLoc_iterate_algebraMap {R L : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]
    [CommRing L] [Algebra R L] [Algebra ℚ L] [IsScalarTower ℚ R L]
    (S : Submonoid R) (hS : S ≤ nonZeroDivisors R) [IsLocalization S L]
    (D : Derivation ℚ R R) (a : R) (k : ℕ) :
    ((derivLoc S hS D)^[k]) (algebraMap R L a) = algebraMap R L ((D^[k]) a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivLoc_algebraMap, ih]

/-- Affine D-length wrapper: if `𝔮` is a nonzero admissible prime NOT containing `Δ̃`,
and homogeneous polynomials `g i ∈ 𝔮` (`i ∈ s`) generate an `affPrime 𝔮`-primary ideal of length
`≤ e` in `Localization.AtPrime (affPrime 𝔮)`, then some `(Dtilde^[j]) (g i) ∉ 𝔮` with `j ≤ e`. -/
theorem dlength_not_mem_prime
    {𝔮 : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ))}
    (h𝔮 : AdmissiblePrime 𝔮) (h𝔮_ne : 𝔮 ≠ ⊥)
    (hΔ : MvPolynomial.X 2 ^ 3 - MvPolynomial.X 0 * MvPolynomial.X 3 ^ 2 ∉ 𝔮)
    {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial (Fin 4) (Polynomial ℂ))
    {e : ℕ}
    (hg_mem : ∀ i ∈ s, g i ∈ 𝔮)
    (hrad :
      (letI : (affPrime 𝔮).IsPrime := affPrime_isPrime h𝔮;
      (Ideal.map (algebraMap (MvPolynomial (Fin 3) (Polynomial ℂ))
          (Localization.AtPrime (affPrime 𝔮)))
        (Ideal.span ((fun i => dehomogR (Polynomial ℂ) (g i)) '' (s : Set ι)))).radical =
        IsLocalRing.maximalIdeal (Localization.AtPrime (affPrime 𝔮))))
    (hlen :
      (letI : (affPrime 𝔮).IsPrime := affPrime_isPrime h𝔮;
      Module.length (Localization.AtPrime (affPrime 𝔮))
        (Localization.AtPrime (affPrime 𝔮) ⧸
          Ideal.map (algebraMap (MvPolynomial (Fin 3) (Polynomial ℂ))
              (Localization.AtPrime (affPrime 𝔮)))
            (Ideal.span ((fun i => dehomogR (Polynomial ℂ) (g i)) '' (s : Set ι)))) ≤ (e : ENat))) :
    ∃ i ∈ s, ∃ j ≤ e, (Dtilde^[j]) (g i) ∉ 𝔮 := by
  classical
  have : (affPrime 𝔮).IsPrime := affPrime_isPrime h𝔮
  let R := MvPolynomial (Fin 3) (Polynomial ℂ)
  let L := Localization.AtPrime (affPrime 𝔮)
  have hS : (affPrime 𝔮).primeCompl ≤ nonZeroDivisors R := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero fun h0 => hx (h0 ▸ (affPrime 𝔮).zero_mem)
  let Dloc : Derivation ℚ L L := derivLoc (affPrime 𝔮).primeCompl hS Daff
  -- Since `Δ̃ ∉ 𝔮`, `𝔮` is not `Dtilde`-invariant; pick a homogeneous `H ∈ 𝔮` with `Dtilde H ∉ 𝔮`.
  have hnot_inv : ∃ F ∈ 𝔮, Dtilde F ∉ 𝔮 := by
    by_contra hall
    push Not at hall
    exact hΔ (Dtilde_invariant_homog_prime_contains_delta 𝔮 h𝔮.isPrime h𝔮.isHomog
      h𝔮_ne hall h𝔮.X0_not_mem h𝔮.comap_C)
  obtain ⟨F, hF, hDF⟩ := hnot_inv
  have hex_hom : ∃ d : ℕ, Dtilde (MvPolynomial.homogeneousComponent d F) ∉ 𝔮 := by
    by_contra hall
    push Not at hall
    apply hDF
    rw [← MvPolynomial.sum_homogeneousComponent F, map_sum]
    exact 𝔮.sum_mem fun d _ => hall d
  obtain ⟨d, hDd⟩ := hex_hom
  set H := MvPolynomial.homogeneousComponent d F
  have hH_mem : H ∈ 𝔮 := h𝔮.isHomog F hF d
  have hH_hom : H.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d F
  have hDH_hom : (Dtilde H).IsHomogeneous (d + 1) := Dtilde_isHomogeneous hH_hom
  have hDH_aff : dehomogR (Polynomial ℂ) (Dtilde H) ∉ affPrime 𝔮 := by
    rwa [mem_affPrime_iff_of_isHomogeneous h𝔮 hDH_hom]
  let t : L := algebraMap R L (dehomogR (Polynomial ℂ) H)
  have ht : t ∈ IsLocalRing.maximalIdeal L := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hH_mem)
  have hDt : IsUnit (Dloc t) := by
    change IsUnit (derivLoc (affPrime 𝔮).primeCompl hS Daff (algebraMap R L (dehomogR (Polynomial ℂ) H)))
    rw [derivLoc_algebraMap, ← dehomogR_Dtilde]
    exact IsLocalization.map_units L (⟨dehomogR (Polynomial ℂ) (Dtilde H), hDH_aff⟩ : (affPrime 𝔮).primeCompl)
  let G_loc : Set L :=
    (algebraMap R L) '' ((fun i => dehomogR (Polynomial ℂ) (g i)) '' (s : Set ι))
  have hspan_eq : Ideal.span G_loc =
      Ideal.map (algebraMap R L)
        (Ideal.span ((fun i => dehomogR (Polynomial ℂ) (g i)) '' (s : Set ι))) :=
    (Ideal.map_span (algebraMap R L) _).symm
  have hGm : Ideal.span G_loc ≤ IsLocalRing.maximalIdeal L := by
    rw [hspan_eq, ← Localization.AtPrime.map_eq_maximalIdeal]
    refine Ideal.map_mono (Ideal.span_le.mpr ?_)
    rintro _ ⟨i, hi, rfl⟩
    exact Ideal.mem_map_of_mem _ (hg_mem i hi)
  have hrad' : (Ideal.span G_loc).radical = IsLocalRing.maximalIdeal L := by
    rw [hspan_eq]; exact hrad
  have hlen' : Module.length L (L ⧸ Ideal.span G_loc) ≤ (e : ENat) := by
    rw [hspan_eq]; exact hlen
  obtain ⟨x, hxG, j, hj, hnotm⟩ :=
    exists_iterate_deriv_not_mem_maximalIdeal Dloc t ht hDt G_loc hGm hrad' hlen'
  rcases hxG with ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  refine ⟨i, hi, j, hj, ?_⟩
  intro hmem
  apply hnotm
  change ((derivLoc (affPrime 𝔮).primeCompl hS Daff)^[j])
      (algebraMap R L (dehomogR (Polynomial ℂ) (g i))) ∈ IsLocalRing.maximalIdeal L
  rw [derivLoc_iterate_algebraMap, ← dehomogR_Dtilde_iterate,
    ← Localization.AtPrime.map_eq_maximalIdeal]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hmem)

end AffineDLength

section HypersurfaceBridge

/-- An irreducible homogeneous polynomial `F ∈ ℂ[z][X₀, X₁, X₂, X₃]` of degree `d₂ ≥ 1`
not divisible by `X₀` generates an admissible prime ideal `Ideal.span {F}`. -/
lemma admissiblePrime_span_irreducible
    {F : MvPolynomial (Fin 4) (Polynomial ℂ)} (hF_irr : Irreducible F)
    {d₂ : ℕ} (hd₂ : 1 ≤ d₂) (hF_hom : F.IsHomogeneous d₂)
    (hX0 : ¬ (MvPolynomial.X 0 ∣ F)) :
    AdmissiblePrime (Ideal.span {F}) where
  isPrime := by
    have hprime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF_irr
    exact (Ideal.span_singleton_prime hF_irr.ne_zero).mpr hprime
  isHomog := by
    intro G hG m
    obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton.mp hG
    have hsum : H * F = ∑ j ∈ Finset.range (H.totalDegree + 1),
        MvPolynomial.homogeneousComponent j H * F := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent H]
      rw [Finset.sum_mul]
    have hsum2 : F * H = ∑ j ∈ Finset.range (H.totalDegree + 1),
        MvPolynomial.homogeneousComponent j H * F := by
      rw [mul_comm]; exact hsum
    rw [hsum2, map_sum]
    refine (Ideal.span {F}).sum_mem fun j _ => ?_
    have hhom_j : (MvPolynomial.homogeneousComponent j H * F).IsHomogeneous (j + d₂) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous j H).mul hF_hom
    by_cases hjm : j + d₂ = m
    · subst hjm
      simp only [MvPolynomial.homogeneousComponent_of_mem hhom_j, ↓reduceIte]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_left F _)
    · have h0 : MvPolynomial.homogeneousComponent m (MvPolynomial.homogeneousComponent j H * F) = 0 := by
        apply MvPolynomial.ext; intro e
        rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        split_ifs with he
        · by_contra hc
          have h1 := hhom_j hc
          have h2 : ∑ i : Fin 4, e i = j + d₂ := by
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
          have h3 : Finsupp.degree e = ∑ i : Fin 4, e i :=
            Finsupp.sum_fintype e (fun _ n => n) (fun _ => rfl)
          exact hjm (h2.symm.trans (h3.symm.trans he))
        · rfl
      rw [h0]; exact (Ideal.span {F}).zero_mem
  comap_C := by
    intro p hp
    obtain ⟨G, hG⟩ := Ideal.mem_span_singleton.mp hp
    by_contra hp0
    have hG0 : G ≠ 0 := fun h0 => hp0 (MvPolynomial.C_eq_zero.mp (by rw [hG, h0, mul_zero]))
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hG0
    set k := Finsupp.degree e
    have hGk_ne : MvPolynomial.homogeneousComponent k G ≠ 0 := by
      intro h0
      have hc := congr_arg (fun q : MvPolynomial (Fin 4) (Polynomial ℂ) => q.coeff e) h0
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left_iff.mpr fun h => (h rfl).elim,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      exact Finsupp.mem_support_iff.mp he hc
    have hcomp_eq : MvPolynomial.homogeneousComponent (d₂ + k) (F * G) =
        F * MvPolynomial.homogeneousComponent k G := by
      have hGsum : F * G = ∑ j ∈ Finset.range (G.totalDegree + 1),
          F * MvPolynomial.homogeneousComponent j G := by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent G]
        rw [Finset.mul_sum]
      rw [hGsum, map_sum]
      have hk_le : k ≤ G.totalDegree := Finset.le_sup (f := fun u => u.sum fun _ n => n) he
      rw [Finset.sum_eq_single k]
      · simp only [MvPolynomial.homogeneousComponent_of_mem
          (hF_hom.mul (MvPolynomial.homogeneousComponent_isHomogeneous k G)), ↓reduceIte]
      · intro j _ hne
        have hhom_j := hF_hom.mul (MvPolynomial.homogeneousComponent_isHomogeneous j G)
        apply MvPolynomial.ext; intro u
        rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        split_ifs with hu
        · by_contra hc
          have h1 := hhom_j hc
          have h2 : ∑ i : Fin 4, u i = d₂ + j := by
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
          have h3 : Finsupp.degree u = ∑ i : Fin 4, u i :=
            Finsupp.sum_fintype u (fun _ n => n) (fun _ => rfl)
          exact hne (by omega)
        · rfl
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le))).elim
    have hFG_ne : MvPolynomial.homogeneousComponent (d₂ + k) (F * G) ≠ 0 := by
      rw [hcomp_eq]; exact mul_ne_zero hF_irr.ne_zero hGk_ne
    have hCp_0 : MvPolynomial.homogeneousComponent (d₂ + k) (MvPolynomial.C p : MvPolynomial (Fin 4) (Polynomial ℂ)) = 0 := by
      apply MvPolynomial.ext; intro u
      rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hu
      · rw [MvPolynomial.coeff_C]
        refine ite_eq_right_iff.mpr fun h0 => ?_
        subst h0
        simp at hu
        omega
      · rfl
    exact hFG_ne (by rw [← hG, hCp_0])
  X0_not_mem := by
    intro hmem
    obtain ⟨G, hG⟩ := Ideal.mem_span_singleton.mp hmem
    have hX0_irr : Irreducible (MvPolynomial.X 0 : MvPolynomial (Fin 4) (Polynomial ℂ)) := by
      let e := MvPolynomial.finSuccEquiv (Polynomial ℂ) 3
      rw [← MulEquiv.irreducible_iff e.toMulEquiv]
      change Irreducible (e (MvPolynomial.X 0))
      rw [MvPolynomial.finSuccEquiv_X_zero]
      exact Polynomial.irreducible_X
    rcases hX0_irr.isUnit_or_isUnit hG with hFu | hGu
    · exact hF_irr.not_isUnit hFu
    · obtain ⟨u, rfl⟩ := hGu
      let uinv : MvPolynomial (Fin 4) (Polynomial ℂ) := ↑u⁻¹
      refine hX0 ⟨uinv, ?_⟩
      calc F = F * ((u : MvPolynomial (Fin 4) (Polynomial ℂ)) * uinv) := by
              have huu : (u : MvPolynomial (Fin 4) (Polynomial ℂ)) * uinv = 1 := Units.mul_inv u
              rw [huu, mul_one]
        _ = F * (u : MvPolynomial (Fin 4) (Polynomial ℂ)) * uinv := (mul_assoc _ _ _).symm
        _ = MvPolynomial.X 0 * uinv := by rw [← hG]

lemma affPrime_span_singleton {R₀ : Type*} [CommRing R₀] (F : MvPolynomial (Fin 4) R₀) :
    affPrime (Ideal.span {F}) = Ideal.span {dehomogR R₀ F} := by
  simp [affPrime, Ideal.map_span]

lemma hasDim_two_span_irreducible
    {F : MvPolynomial (Fin 4) (Polynomial ℂ)} (hF_irr : Irreducible F)
    {d₂ : ℕ} (hd₂ : 1 ≤ d₂) (hF_hom : F.IsHomogeneous d₂)
    (hX0 : ¬ (MvPolynomial.X 0 ∣ F)) :
    HasDim (admissiblePrime_span_irreducible hF_irr hd₂ hF_hom hX0) 2 := by
  classical
  set 𝔭 := Ideal.span ({F} : Set (MvPolynomial (Fin 4) (Polynomial ℂ)))
  set h𝔭 := admissiblePrime_span_irreducible hF_irr hd₂ hF_hom hX0
  set g := dehomogR (Polynomial ℂ) F
  have haff : affPrime 𝔭 = Ideal.span {g} := affPrime_span_singleton F
  have hg_ne : g ≠ 0 := fun h0 => hF_irr.ne_zero (eq_zero_of_isHomogeneous_of_dehomogR_eq_zero hF_hom h0)
  -- `g` depends on at least one variable `i₀ : Fin 3` (otherwise `F = C p * X 0 ^ d₂`, so `X 0 ∣ F`)
  have hex_var : ∃ i₀ : Fin 3, ∃ e ∈ g.support, 0 < e i₀ := by
    by_contra hall
    push Not at hall
    have hg_eq : g = MvPolynomial.C (g.coeff 0) := by
      apply MvPolynomial.ext; intro e
      rw [MvPolynomial.coeff_C]
      by_cases he0 : e = 0
      · subst he0; simp
      · rw [ite_eq_right_iff.mpr fun h => (he0 h.symm).elim]
        by_contra hc
        obtain ⟨i, hi⟩ : ∃ i : Fin 3, e i ≠ 0 := by
          by_contra h0; push Not at h0; exact he0 (Finsupp.ext h0)
        have := hall i e (Finsupp.mem_support_iff.mpr hc)
        omega
    have hdiff_hom : (F - MvPolynomial.C (g.coeff 0) * (MvPolynomial.X 0 : MvPolynomial (Fin 4) (Polynomial ℂ)) ^ d₂).IsHomogeneous d₂ := by
      have h1 : (MvPolynomial.C (g.coeff 0) * (MvPolynomial.X 0 : MvPolynomial (Fin 4) (Polynomial ℂ)) ^ d₂).IsHomogeneous d₂ := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (g.coeff 0)).mul
          ((MvPolynomial.isHomogeneous_X (Polynomial ℂ) (0 : Fin 4)).pow d₂)
      exact hF_hom.sub h1
    have hdiff_deh : dehomogR (Polynomial ℂ) (F - MvPolynomial.C (g.coeff 0) * (MvPolynomial.X 0 : MvPolynomial (Fin 4) (Polynomial ℂ)) ^ d₂) = 0 := by
      rw [map_sub, map_mul, map_pow, dehomogR_X0, one_pow, mul_one,
        show dehomogR (Polynomial ℂ) (MvPolynomial.C (g.coeff 0)) = MvPolynomial.C (g.coeff 0) from by
          simp [dehomogR]]
      change g - MvPolynomial.C (g.coeff 0) = 0
      conv_lhs => arg 1; rw [hg_eq]
      rw [sub_self]
    have hF_eq : F = MvPolynomial.C (g.coeff 0) * MvPolynomial.X 0 ^ d₂ :=
      sub_eq_zero.mp (eq_zero_of_isHomogeneous_of_dehomogR_eq_zero hdiff_hom hdiff_deh)
    exact hX0 ⟨MvPolynomial.C (g.coeff 0) * MvPolynomial.X 0 ^ (d₂ - 1), by
      rw [hF_eq]
      conv_lhs => rw [show d₂ = (d₂ - 1) + 1 from (Nat.sub_add_cancel hd₂).symm, pow_succ]
      ring⟩
  obtain ⟨i₀, e₀, he₀, he₀_pos⟩ := hex_var
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (FractionRing (Polynomial ℂ)) (FuncField 𝔭) := (baseFieldMap h𝔭).toAlgebra
  let f : Fin 2 ↪ Fin 3 := Fin.succAboveEmb i₀
  -- 1. Prove `AlgebraicIndependent K₀ (xiAff 𝔭 ∘ f)`
  have hindep : AlgebraicIndependent (FractionRing (Polynomial ℂ)) (xiAff 𝔭 ∘ f) := by
    have : IsScalarTower (Polynomial ℂ) (FractionRing (Polynomial ℂ)) (FuncField 𝔭) :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext fun c => by
        change algebraMap (Polynomial ℂ) (FuncField 𝔭) c =
          baseFieldMap h𝔭 (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) c)
        rw [baseFieldMap, IsLocalization.lift_eq]
        rfl)
    refine algebraicIndependent_fractionRing_of_base (F := FuncField 𝔭) ?_
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hPne
    let emb : MvPolynomial (Fin 2) (Polynomial ℂ) →ₐ[Polynomial ℂ] MvPolynomial (Fin 3) (Polynomial ℂ) :=
      MvPolynomial.rename f
    have hemb_inj : Function.Injective emb := MvPolynomial.rename_injective f f.injective
    have hemb_ne : emb P ≠ 0 := fun h0 => hPne (hemb_inj (by rw [h0, map_zero]))
    have hmem : emb P ∈ affPrime 𝔭 := by
      have hcomp : (algebraMap (CoordRing 𝔭) (FuncField 𝔭)).comp
          ((Ideal.Quotient.mk (affPrime 𝔭)).comp emb.toRingHom) =
          (MvPolynomial.aeval (R := Polynomial ℂ) (xiAff 𝔭 ∘ f)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_C, emb, MvPolynomial.rename_C]
          rw [IsScalarTower.algebraMap_apply (Polynomial ℂ) (CoordRing 𝔭) (FuncField 𝔭)]
          rfl
        · intro j
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, Function.comp_apply, emb, MvPolynomial.rename_X]
          rfl
      have h0 : algebraMap (CoordRing 𝔭) (FuncField 𝔭)
          (Ideal.Quotient.mk (affPrime 𝔭) (emb P)) = 0 :=
        (RingHom.congr_fun hcomp P).trans hP
      exact Ideal.Quotient.eq_zero_iff_mem.mp
        (IsFractionRing.injective (CoordRing 𝔭) (FuncField 𝔭) (by rw [h0, map_zero]))
    rw [haff] at hmem
    have hdvd : g ∣ emb P := Ideal.mem_span_singleton.mp hmem
    have hindep_emb : ∀ e ∈ (emb P).support, e i₀ = 0 := by
      intro e he
      change e ∈ (MvPolynomial.rename f P).support at he
      rw [MvPolynomial.support_rename_of_injective f.injective] at he
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨j, hj⟩
      exact Fin.succAbove_ne i₀ j hj
    have h0 := indep_var_of_dvd hemb_ne hdvd hindep_emb e₀ he₀
    omega
  -- 2. Compare transcendence degree with `exists_hasDim h𝔭` (`2 ≤ trdeg ≤ m < 3`, so `m = 2`!)
  obtain ⟨m, _, hdim_m⟩ := exists_hasDim h𝔭
  have h𝔭_ne : 𝔭 ≠ ⊥ := by
    intro h0
    have hF_mem : F ∈ 𝔭 := Ideal.subset_span (Set.mem_singleton F)
    rw [h0, Ideal.mem_bot] at hF_mem
    exact hF_irr.ne_zero hF_mem
  have hm_lt : m < 3 := hasDim_lt_three_of_ne_bot h𝔭 h𝔭_ne hdim_m
  obtain ⟨fm, hfm⟩ := hdim_m
  have htrdeg_lo : (2 : Cardinal.{0}) ≤ Algebra.trdeg (FractionRing (Polynomial ℂ)) (FuncField 𝔭) := by
    have h1 := hindep.lift_cardinalMk_le_trdeg
    simpa [Cardinal.mk_fintype, Cardinal.lift_natCast] using h1
  have htrdeg_hi : Algebra.trdeg (FractionRing (Polynomial ℂ)) (FuncField 𝔭) ≤ (m : Cardinal.{0}) := by
    have : Algebra.IsAlgebraic
        (Algebra.adjoin (FractionRing (Polynomial ℂ)) (Set.range (xiAff 𝔭 ∘ fm))) (FuncField 𝔭) :=
      hfm.isAlgebraic
    have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk
      (FractionRing (Polynomial ℂ)) (Set.range (xiAff 𝔭 ∘ fm))
    have h2 : Cardinal.mk (Set.range (xiAff 𝔭 ∘ fm)) ≤ (m : Cardinal.{0}) := by
      have h3 := Cardinal.mk_range_le (f := xiAff 𝔭 ∘ fm)
      simpa [Cardinal.mk_fintype] using h3
    exact h1.trans h2
  have h2_le_m : 2 ≤ m := by exact_mod_cast (htrdeg_lo.trans htrdeg_hi)
  have hm2 : m = 2 := by omega
  exact hm2 ▸ ⟨fm, hfm⟩

/-- `3 × 3` minor matrix obtained from `u : Fin 3 → Fin 4 → A` by omitting column `k : Fin 4`. -/
abbrev minorMat {A : Type*} (u : Fin 3 → Fin 4 → A) (k : Fin 4) : Matrix (Fin 3) (Fin 3) A :=
  fun i j => u i (k.succAbove j)

/-- Projective cofactor vector `c_k = (-1)^k det(minorMat u k)` of a `3 × 4` matrix `u`. -/
def cofactorVec {A : Type*} [CommRing A] (u : Fin 3 → Fin 4 → A) (k : Fin 4) : A :=
  (-1 : A) ^ k.val * (minorMat u k).det

lemma cofactorVec_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (u : Fin 3 → Fin 4 → A) (k : Fin 4) :
    φ (cofactorVec u k) = cofactorVec (fun j r => φ (u j r)) k := by
  simp only [cofactorVec, map_mul, map_pow, map_neg, map_one]
  congr 1
  exact RingHom.map_det φ (minorMat u k)

/-- Cramer proportionality: if `v 0 = 1` and `u · v = 0`, then `cofactorVec u k = cofactorVec u 0 * v k`. -/
lemma cofactorVec_eq_zero_mul {A : Type*} [CommRing A] (u : Fin 3 → Fin 4 → A) (v : Fin 4 → A)
    (hv0 : v 0 = 1) (hdot : ∀ j : Fin 3, ∑ k : Fin 4, u j k * v k = 0) (k : Fin 4) :
    cofactorVec u k = cofactorVec u 0 * v k := by
  have hu0 : ∀ j : Fin 3, u j 0 = -(u j 1 * v 1 + u j 2 * v 2 + u j 3 * v 3) := fun j => by
    have h := hdot j
    rw [Fin.sum_univ_four, hv0, mul_one] at h
    linear_combination h
  have h0 := hu0 0
  have h1 := hu0 1
  have h2 := hu0 2
  have hdet0 : cofactorVec u 0 =
      u 0 1 * u 1 2 * u 2 3 - u 0 1 * u 1 3 * u 2 2 -
      u 0 2 * u 1 1 * u 2 3 + u 0 2 * u 1 3 * u 2 1 +
      u 0 3 * u 1 1 * u 2 2 - u 0 3 * u 1 2 * u 2 1 := by
    simp only [cofactorVec, minorMat, Matrix.det_fin_three, Fin.val_zero, pow_zero, one_mul]
    rfl
  match k with
  | 0 => simp [hv0]
  | 1 =>
    have hdet1 : cofactorVec u 1 = -(
        u 0 0 * u 1 2 * u 2 3 - u 0 0 * u 1 3 * u 2 2 -
        u 0 2 * u 1 0 * u 2 3 + u 0 2 * u 1 3 * u 2 0 +
        u 0 3 * u 1 0 * u 2 2 - u 0 3 * u 1 2 * u 2 0) := by
      simp only [cofactorVec, minorMat, Matrix.det_fin_three, Fin.val_one, pow_one, neg_one_mul]
      rfl
    rw [hdet1, hdet0, h0, h1, h2]
    ring
  | 2 =>
    have hdet2 : cofactorVec u 2 =
        u 0 0 * u 1 1 * u 2 3 - u 0 0 * u 1 3 * u 2 1 -
        u 0 1 * u 1 0 * u 2 3 + u 0 1 * u 1 3 * u 2 0 +
        u 0 3 * u 1 0 * u 2 1 - u 0 3 * u 1 1 * u 2 0 := by
      simp only [cofactorVec, minorMat, Matrix.det_fin_three]
      change (-1 : A) ^ 2 * _ = _
      rw [neg_one_sq, one_mul]
      rfl
    rw [hdet2, hdet0, h0, h1, h2]
    ring
  | 3 =>
    have hdet3 : cofactorVec u 3 = -(
        u 0 0 * u 1 1 * u 2 2 - u 0 0 * u 1 2 * u 2 1 -
        u 0 1 * u 1 0 * u 2 2 + u 0 1 * u 1 2 * u 2 0 +
        u 0 2 * u 1 0 * u 2 1 - u 0 2 * u 1 1 * u 2 0) := by
      simp only [cofactorVec, minorMat, Matrix.det_fin_three]
      change (-1 : A) ^ 3 * _ = _
      rw [show (-1 : A) ^ 3 = -1 by ring, neg_one_mul]
      rfl
    rw [hdet3, hdet0, h0, h1, h2]
    ring

private lemma eval₂_smul_isHomogeneous {R₀ A : Type*} [CommRing R₀] [CommRing A]
    (φ : R₀ →+* A) {d : ℕ} {H : MvPolynomial (Fin 4) R₀} (hHd : H.IsHomogeneous d)
    (c : A) (v : Fin 4 → A) :
    MvPolynomial.eval₂ φ (fun k => c * v k) H = c ^ d * MvPolynomial.eval₂ φ v H := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : ∑ k : Fin 4, e k = d := by
    have h1 := hHd (Finsupp.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
  have hprod : (∏ k : Fin 4, (c * v k) ^ e k) = c ^ d * ∏ k : Fin 4, v k ^ e k := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

private lemma det3_closed {A : Type*} [CommRing A] (P : A → Prop)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hsub : ∀ a b, P a → P b → P (a - b))
    (hmul : ∀ a b, P a → P b → P (a * b))
    (M : Matrix (Fin 3) (Fin 3) A) (hM : ∀ i j, P (M i j)) : P M.det := by
  rw [Matrix.det_fin_three]
  exact hsub _ _ (hadd _ _ (hadd _ _ (hsub _ _ (hsub _ _
    (hmul _ _ (hmul _ _ (hM 0 0) (hM 1 1)) (hM 2 2))
    (hmul _ _ (hmul _ _ (hM 0 0) (hM 1 2)) (hM 2 1)))
    (hmul _ _ (hmul _ _ (hM 0 1) (hM 1 0)) (hM 2 2)))
    (hmul _ _ (hmul _ _ (hM 0 1) (hM 1 2)) (hM 2 0)))
    (hmul _ _ (hmul _ _ (hM 0 2) (hM 1 0)) (hM 2 1)))
    (hmul _ _ (hmul _ _ (hM 0 2) (hM 1 1)) (hM 2 0))

private lemma polyZDeg_cofactor_zero (k : Fin 4) :
    polyZDeg (cofactorVec (fun (j : Fin 3) (r : Fin 4) =>
      (MvPolynomial.X (j, r) : R1 (Polynomial ℂ) 3)) k) = 0 := by
  have hdet : polyZDeg ((minorMat (fun (j : Fin 3) (r : Fin 4) =>
      (MvPolynomial.X (j, r) : R1 (Polynomial ℂ) 3)) k).det) = 0 :=
    det3_closed (fun g : R1 (Polynomial ℂ) 3 => polyZDeg g = 0)
      (fun a b ha hb => Nat.eq_zero_of_le_zero ((polyZDeg_add_le_aux a b).trans (by rw [ha, hb]; simp)))
      (fun a b ha hb => Nat.eq_zero_of_le_zero ((polyZDeg_sub_le_aux a b).trans (by rw [ha, hb]; simp)))
      (fun a b ha hb => Nat.eq_zero_of_le_zero ((polyZDeg_mul_le_aux a b).trans (by rw [ha, hb])))
      _ (fun _ _ => polyZDeg_X_aux _)
  unfold cofactorVec
  apply Nat.eq_zero_of_le_zero
  refine (polyZDeg_mul_le_aux _ _).trans ?_
  rw [hdet, add_zero]
  have h1 : (-1 : R1 (Polynomial ℂ) 3) ^ k.val = MvPolynomial.C (Polynomial.C ((-1 : ℂ) ^ k.val)) := by
    rw [map_pow, map_pow, map_neg, map_neg, map_one, map_one]
  rw [h1, polyZDeg_C, Polynomial.natDegree_C]

private lemma cofactorVec_isWeightedHomogeneous_row0 (k : Fin 4) :
    (cofactorVec (fun (j : Fin 3) (r : Fin 4) =>
      (MvPolynomial.X (j, r) : R1 (Polynomial ℂ) 3)) k).IsWeightedHomogeneous (rowWeight (0 : Fin 3)) 1 := by
  unfold cofactorVec
  have hsign : ((-1 : R1 (Polynomial ℂ) 3) ^ k.val).IsWeightedHomogeneous (rowWeight (0 : Fin 3)) 0 := by
    have h1 : (-1 : R1 (Polynomial ℂ) 3) = MvPolynomial.C (-1) := by simp
    rw [h1, ← map_pow]
    exact MvPolynomial.isWeightedHomogeneous_C _ _
  suffices hdet : ((minorMat (fun (j : Fin 3) (r : Fin 4) =>
      (MvPolynomial.X (j, r) : R1 (Polynomial ℂ) 3)) k).det).IsWeightedHomogeneous (rowWeight (0 : Fin 3)) 1 by
    simpa using hsign.mul hdet
  rw [Matrix.det_apply]
  refine (MvPolynomial.weightedHomogeneousSubmodule (Polynomial ℂ) (rowWeight (0 : Fin 3)) 1).sum_mem
    fun σ _ => ?_
  have hprod : (∏ i : Fin 3, (MvPolynomial.X (σ i, k.succAbove i) : R1 (Polynomial ℂ) 3)).IsWeightedHomogeneous
      (rowWeight (0 : Fin 3)) (∑ i : Fin 3, rowWeight (0 : Fin 3) (σ i, k.succAbove i)) := by
    have hfin : ∀ s : Finset (Fin 3),
        (∏ i ∈ s, (MvPolynomial.X (σ i, k.succAbove i) : R1 (Polynomial ℂ) 3)).IsWeightedHomogeneous
          (rowWeight (0 : Fin 3)) (∑ i ∈ s, rowWeight (0 : Fin 3) (σ i, k.succAbove i)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isWeightedHomogeneous_one (Polynomial ℂ) (rowWeight (0 : Fin 3))
      | @insert a s has ih =>
        rw [Finset.prod_insert has, Finset.sum_insert has]
        exact (MvPolynomial.isWeightedHomogeneous_X (Polynomial ℂ) (rowWeight (0 : Fin 3)) _).mul ih
    exact hfin Finset.univ
  have hsum1 : ∑ i : Fin 3, rowWeight (0 : Fin 3) (σ i, k.succAbove i) = 1 := by
    rw [Finset.sum_eq_single (σ.symm 0)]
    · simp [rowWeight]
    · intro i _ hne
      have hne' : σ i ≠ 0 := fun h => hne (σ.injective (by simpa using h))
      simp [rowWeight, hne']
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [hsum1] at hprod
  change (Equiv.Perm.sign σ : ℤ) •
      (∏ i : Fin 3, (MvPolynomial.X (σ i, k.succAbove i) : R1 (Polynomial ℂ) 3)) ∈
    MvPolynomial.weightedHomogeneousSubmodule (Polynomial ℂ) (rowWeight (0 : Fin 3)) 1
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, Units.val_one, one_zsmul]; exact hprod
  · rw [hs, Units.val_neg, Units.val_one, neg_one_zsmul]
    exact (MvPolynomial.weightedHomogeneousSubmodule (Polynomial ℂ) (rowWeight (0 : Fin 3)) 1).neg_mem hprod

private lemma eval_cVec_abstract {S A : Type*} [CommRing S] [CommRing A]
    (Φ : MvPolynomial (Fin 3 × Fin 4) S →+* A) (v : Fin 4 → A) (hv0 : v 0 = 1)
    (hdot : ∀ j : Fin 3, ∑ r : Fin 4, Φ (MvPolynomial.X (j, r)) * v r = 0)
    (c : A) (h0 : cofactorVec (fun j r => Φ (MvPolynomial.X (j, r))) 0 = c)
    (k : Fin 4) :
    Φ (cofactorVec (fun j r => (MvPolynomial.X (j, r) : MvPolynomial (Fin 3 × Fin 4) S)) k) =
      c * v k := by
  have hmap : Φ (cofactorVec (fun j r => (MvPolynomial.X (j, r) : MvPolynomial (Fin 3 × Fin 4) S)) k) =
      cofactorVec (fun j r => Φ (MvPolynomial.X (j, r))) k := by
    dsimp only [cofactorVec]
    rw [map_mul, map_pow, map_neg, map_one]
    congr 1
    simp only [Matrix.det_fin_three, map_sub, map_add, map_mul]
  have hres := cofactorVec_eq_zero_mul (fun j r => Φ (MvPolynomial.X (j, r))) v hv0 hdot k
  rw [h0] at hres
  exact hmap.trans hres

private lemma eval_cVec_at_mat {U₀ : Type*} [CommRing U₀]
    (M : Matrix (Fin 3) (Fin 3) U₀)
    (Φ : R1 (Polynomial ℂ) 3 →+* MvPolynomial (Fin 3) U₀)
    (hΦ0 : ∀ j : Fin 3, Φ (MvPolynomial.X (j, 0)) =
      - ∑ i : Fin 3, MvPolynomial.C (M j i) * MvPolynomial.X i)
    (hΦs : ∀ (j : Fin 3) (i : Fin 3), Φ (MvPolynomial.X (j, i.succ)) = MvPolynomial.C (M j i))
    (k : Fin 4) :
    Φ (cofactorVec (fun j r => (MvPolynomial.X (j, r) : R1 (Polynomial ℂ) 3)) k) =
      MvPolynomial.C M.det * Fin.cases (1 : MvPolynomial (Fin 3) U₀) MvPolynomial.X k := by
  refine eval_cVec_abstract Φ (Fin.cases (1 : MvPolynomial (Fin 3) U₀) MvPolynomial.X) rfl (fun j => ?_)
    (MvPolynomial.C M.det) ?_ k
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, mul_one, hΦ0, hΦs, neg_add_cancel]
  · simp only [cofactorVec, Fin.val_zero, pow_zero, one_mul]
    rw [RingHom.map_det MvPolynomial.C M]
    congr 1
    apply Matrix.ext; intro j i
    exact hΦs j i

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- Helper for `hypersurface_chow_bridge`: if `F_chow = chowForm h𝔭 hdim * H`, then `H` does not
depend on `u_{j, 0}` for any `j : Fin 3`. -/
private lemma hypersurface_factor_indep_u0
    {F : MvPolynomial (Fin 4) (Polynomial ℂ)} (hF_irr : Irreducible F)
    {d₂ : ℕ} (hd₂ : 1 ≤ d₂) (hF_hom : F.IsHomogeneous d₂)
    (hX0 : ¬ (MvPolynomial.X 0 ∣ F))
    {H : R1 (Polynomial ℂ) 3}
    (hFH : MvPolynomial.eval₂ MvPolynomial.C
        (cofactorVec (fun (j : Fin 3) (k : Fin 4) => (MvPolynomial.X (j, k) : R1 (Polynomial ℂ) 3))) F =
      chowForm (admissiblePrime_span_irreducible hF_irr hd₂ hF_hom hX0)
        (hasDim_two_span_irreducible hF_irr hd₂ hF_hom hX0) * H) :
    ∀ j : Fin 3, ∀ e ∈ H.support, e (j, 0) = 0 := by
  classical
  set 𝔭 := Ideal.span ({F} : Set (MvPolynomial (Fin 4) (Polynomial ℂ)))
  let h𝔭 : AdmissiblePrime 𝔭 := admissiblePrime_span_irreducible hF_irr hd₂ hF_hom hX0
  let hdim : HasDim h𝔭 2 := hasDim_two_span_irreducible hF_irr hd₂ hF_hom hX0
  let uVar : Fin 3 → Fin 4 → R1 (Polynomial ℂ) 3 := fun j k => MvPolynomial.X (j, k)
  let cVec : Fin 4 → R1 (Polynomial ℂ) 3 := cofactorVec uVar
  let F_chow : R1 (Polynomial ℂ) 3 := MvPolynomial.eval₂ MvPolynomial.C cVec F
  let U := MvPolynomial (Fin 3 × Fin 3) (Polynomial ℂ)
  let KU := FractionRing U
  let ιU : U →+* KU := algebraMap U KU
  let M : Matrix (Fin 3) (Fin 3) U := fun j i => MvPolynomial.X (j, i)
  have hM_det_ne : M.det ≠ 0 := by
    let evI : U →+* Polynomial ℂ := MvPolynomial.eval₂Hom (RingHom.id _) fun p : Fin 3 × Fin 3 =>
      if p.1 = p.2 then 1 else 0
    intro h0
    have h1 : evI M.det = 1 := by
      rw [RingHom.map_det evI M]
      have hmat : evI.mapMatrix M = (1 : Matrix (Fin 3) (Fin 3) (Polynomial ℂ)) := by
        apply Matrix.ext; intro j i
        change evI (MvPolynomial.X (j, i)) = (1 : Matrix (Fin 3) (Fin 3) (Polynomial ℂ)) j i
        dsimp only [evI]
        rw [MvPolynomial.eval₂Hom_X', Matrix.one_apply]
      rw [hmat, Matrix.det_one]
    exact one_ne_zero (by rw [← h1, h0, map_zero])
  let Φ : R1 (Polynomial ℂ) 3 →+* MvPolynomial (Fin 3) U :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) fun p : Fin 3 × Fin 4 =>
      Fin.cases (- ∑ i : Fin 3, MvPolynomial.C (M p.1 i) * MvPolynomial.X i)
        (fun i : Fin 3 => MvPolynomial.C (M p.1 i)) p.2
  have hΦ_Fchow : Φ F_chow = MvPolynomial.C (M.det ^ d₂) *
      MvPolynomial.map MvPolynomial.C (dehomogR (Polynomial ℂ) F) := by
    have hc_Φ : ∀ k : Fin 4, Φ (cVec k) =
        MvPolynomial.C M.det * Fin.cases (1 : MvPolynomial (Fin 3) U) MvPolynomial.X k := fun k =>
      eval_cVec_at_mat M Φ
        (fun j => by dsimp only [Φ]; rw [MvPolynomial.eval₂Hom_X', Fin.cases_zero])
        (fun j i => by dsimp only [Φ]; rw [MvPolynomial.eval₂Hom_X', Fin.cases_succ]) k
    dsimp only [F_chow]
    rw [MvPolynomial.hom_eval₂]
    have hfun : (fun k => Φ (cVec k)) =
        (fun k => MvPolynomial.C M.det * Fin.cases (1 : MvPolynomial (Fin 3) U) MvPolynomial.X k) :=
      funext hc_Φ
    rw [hfun]
    have hsmul := eval₂_smul_isHomogeneous (Φ.comp MvPolynomial.C) hF_hom (MvPolynomial.C M.det)
      (Fin.cases (1 : MvPolynomial (Fin 3) U) MvPolynomial.X)
    rw [hsmul, ← map_pow]
    refine congr_arg (MvPolynomial.C (M.det ^ d₂) * ·) ?_
    have hcomp : MvPolynomial.eval₂Hom (Φ.comp MvPolynomial.C)
        (Fin.cases (1 : MvPolynomial (Fin 3) U) MvPolynomial.X) =
        (MvPolynomial.map MvPolynomial.C).comp (dehomogR (Polynomial ℂ)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro p
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.eval₂Hom_C, RingHom.comp_apply, dehomogR, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
        dsimp only [Φ]
        rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
      · intro k
        refine Fin.cases ?_ (fun i => ?_) k
        · rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.eval₂Hom_X', Fin.cases_zero, dehomogR_X0, map_one]
        · rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.eval₂Hom_X', Fin.cases_succ, dehomogR_X_succ, MvPolynomial.map_X]
    exact RingHom.congr_fun hcomp F
  have hF_dvd_Φchow : MvPolynomial.map MvPolynomial.C (dehomogR (Polynomial ℂ) F) ∣
      Φ (chowForm h𝔭 hdim) := by
    let S3 := MvPolynomial (Fin 3) (Polynomial ℂ)
    let toSwap : MvPolynomial (Fin 3) U →+* MvPolynomial (Fin 3 × Fin 3) S3 :=
      MvPolynomial.eval₂Hom
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) MvPolynomial.X)
        (fun i : Fin 3 => MvPolynomial.C (MvPolynomial.X i))
    let fromSwap : MvPolynomial (Fin 3 × Fin 3) S3 →+* MvPolynomial (Fin 3) U :=
      MvPolynomial.eval₂Hom
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) MvPolynomial.X)
        (fun p : Fin 3 × Fin 3 => MvPolynomial.C (MvPolynomial.X p))
    have hfrom_to : fromSwap.comp toSwap = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro u
        have hinner : fromSwap.comp (MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
            (MvPolynomial.X : Fin 3 × Fin 3 → MvPolynomial (Fin 3 × Fin 3) S3)) = MvPolynomial.C := by
          apply MvPolynomial.ringHom_ext
          · intro p
            rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
            dsimp only [fromSwap]
            rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
          · intro p
            rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
            dsimp only [fromSwap]
            rw [MvPolynomial.eval₂Hom_X']
        rw [RingHom.comp_apply, RingHom.id_apply]
        dsimp only [toSwap]
        rw [MvPolynomial.eval₂Hom_C]
        exact RingHom.congr_fun hinner u
      · intro i
        rw [RingHom.comp_apply, RingHom.id_apply]
        dsimp only [toSwap, fromSwap]
        rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
    let evΞ : S3 →+* FuncField 𝔭 :=
      (algebraMap (CoordRing 𝔭) (FuncField 𝔭)).comp (Ideal.Quotient.mk (affPrime 𝔭))
    have hmap_phi : (MvPolynomial.map evΞ).comp (toSwap.comp Φ) = (phiChow 𝔭 2).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro p
        rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        dsimp only [Φ, toSwap]
        rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
          MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.map_C]
        change MvPolynomial.C (evΞ (MvPolynomial.C p)) = phiChow 𝔭 2 (MvPolynomial.C p)
        rw [phiChow, MvPolynomial.aeval_C]
        rfl
      · rintro ⟨j, r⟩
        rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        refine Fin.cases ?_ (fun i => ?_) r
        · dsimp only [Φ, toSwap, M]
          rw [MvPolynomial.eval₂Hom_X', Fin.cases_zero, map_neg, map_sum, map_neg, map_sum,
            phiChow, MvPolynomial.aeval_X, Fin.cases_zero, linForm]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
            map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
          rfl
        · dsimp only [Φ, toSwap, M]
          rw [MvPolynomial.eval₂Hom_X', Fin.cases_succ, MvPolynomial.eval₂Hom_C,
            MvPolynomial.eval₂Hom_X', MvPolynomial.map_X, phiChow, MvPolynomial.aeval_X,
            Fin.cases_succ]
    have hzero_swap : MvPolynomial.map evΞ (toSwap (Φ (chowForm h𝔭 hdim))) = 0 := by
      have h1 := RingHom.congr_fun hmap_phi (chowForm h𝔭 hdim)
      rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        (phiChow_eq_zero_iff_dvd h𝔭 hdim (chowForm h𝔭 hdim)).mpr dvd_rfl] at h1
      exact h1
    set Pswap := toSwap (Φ (chowForm h𝔭 hdim))
    have hcoeff_dvd : ∀ e : (Fin 3 × Fin 3) →₀ ℕ,
        dehomogR (Polynomial ℂ) F ∣ Pswap.coeff e := fun e => by
      have hc0 := congr_arg (fun q : MvPolynomial (Fin 3 × Fin 3) (FuncField 𝔭) => q.coeff e) hzero_swap
      rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0
      have hq0 : Ideal.Quotient.mk (affPrime 𝔭) (Pswap.coeff e) = 0 :=
        IsFractionRing.injective (CoordRing 𝔭) (FuncField 𝔭) (hc0.trans (map_zero _).symm)
      have hmem : Pswap.coeff e ∈ Ideal.span {dehomogR (Polynomial ℂ) F} := by
        rw [← affPrime_span_singleton F]
        exact Ideal.Quotient.eq_zero_iff_mem.mp hq0
      exact Ideal.mem_span_singleton.mp hmem
    let Qswap : MvPolynomial (Fin 3 × Fin 3) S3 :=
      ∑ e ∈ Pswap.support, MvPolynomial.monomial e (Classical.choose (hcoeff_dvd e))
    have hPswap_eq : Pswap = MvPolynomial.C (dehomogR (Polynomial ℂ) F) * Qswap := by
      apply MvPolynomial.ext; intro e
      rw [MvPolynomial.coeff_C_mul]
      dsimp only [Qswap]
      rw [MvPolynomial.coeff_sum]
      by_cases he : e ∈ Pswap.support
      · rw [Finset.sum_eq_single e]
        · rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h => (h rfl).elim]
          exact Classical.choose_spec (hcoeff_dvd e)
        · intro u _ hne; rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun h => (hne h).elim]
        · intro hnot; exact (hnot he).elim
      · rw [Finset.sum_eq_zero]
        · rw [mul_zero]; exact Finsupp.notMem_support_iff.mp he
        · intro u hu
          have hne : u ≠ e := fun h => he (h ▸ hu)
          rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun h => (hne h).elim]
    refine ⟨fromSwap Qswap, ?_⟩
    have h1 := congr_arg fromSwap hPswap_eq
    have h2 : fromSwap Pswap = Φ (chowForm h𝔭 hdim) := RingHom.congr_fun hfrom_to _
    rw [h2, map_mul] at h1
    have hfromC : fromSwap (MvPolynomial.C (dehomogR (Polynomial ℂ) F)) =
        MvPolynomial.map MvPolynomial.C (dehomogR (Polynomial ℂ) F) := by
      dsimp only [fromSwap]
      rw [MvPolynomial.eval₂Hom_C]
      have heq : MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
          (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) U) = MvPolynomial.map MvPolynomial.C := by
        apply MvPolynomial.ringHom_ext
        · intro p; rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.map_C]
        · intro i; rw [MvPolynomial.eval₂Hom_X', MvPolynomial.map_X]
      exact RingHom.congr_fun heq _
    rwa [hfromC] at h1
  obtain ⟨W, hW⟩ := hF_dvd_Φchow
  have hΦ_eq := congr_arg Φ hFH
  rw [map_mul, hΦ_Fchow, hW] at hΦ_eq
  have hdeh_ne : MvPolynomial.map (MvPolynomial.C : Polynomial ℂ →+* U) (dehomogR (Polynomial ℂ) F) ≠ 0 := by
    intro h0
    have h1 : dehomogR (Polynomial ℂ) F = 0 :=
      MvPolynomial.map_injective MvPolynomial.C (MvPolynomial.C_injective (Fin 3 × Fin 3) (Polynomial ℂ))
        (by simpa using h0)
    exact hF_irr.ne_zero (eq_zero_of_isHomogeneous_of_dehomogR_eq_zero hF_hom h1)
  have hWH : W * Φ H = MvPolynomial.C (M.det ^ d₂) := by
    apply mul_left_cancel₀ hdeh_ne
    linear_combination -hΦ_eq
  have hΦH_const : Φ H = MvPolynomial.C ((Φ H).coeff 0) := by
    have hW_ne : W ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hWH
      exact pow_ne_zero d₂ hM_det_ne (MvPolynomial.C_eq_zero.mp hWH.symm)
    have hΦH_ne : Φ H ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hWH
      exact pow_ne_zero d₂ hM_det_ne (MvPolynomial.C_eq_zero.mp hWH.symm)
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_C]
    by_cases he0 : e = 0
    · subst he0; simp
    · rw [ite_eq_right_iff.mpr fun h => (he0 h.symm).elim]
      by_contra hc
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, e i ≠ 0 := by
        by_contra h0; push Not at h0; exact he0 (Finsupp.ext h0)
      have hCne : (MvPolynomial.C (M.det ^ d₂) : MvPolynomial (Fin 3) U) ≠ 0 := by
        rw [← hWH]; exact mul_ne_zero hW_ne hΦH_ne
      have hdvd : Φ H ∣ (MvPolynomial.C (M.det ^ d₂) : MvPolynomial (Fin 3) U) :=
        ⟨W, by rw [← hWH, mul_comm]⟩
      have h0 := indep_var_of_dvd (p₀ := i) hCne hdvd
        (fun u hu => by
          have hu0 : u = 0 := by
            by_contra hne
            have hc' := Finsupp.mem_support_iff.mp hu
            rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr fun h => (hne h.symm).elim] at hc'
            exact hc' rfl
          subst hu0; simp) e (Finsupp.mem_support_iff.mpr hc)
      exact hi h0
  let MK : Matrix (Fin 3) (Fin 3) KU := M.map ιU
  have hMK_det : MK.det ≠ 0 := by
    have h1 : MK.det = ιU M.det := (RingHom.map_det ιU M).symm
    rw [h1]
    exact fun h0 => hM_det_ne (IsFractionRing.injective U KU (h0.trans (map_zero _).symm))
  have hMK_inv : MK * MK⁻¹ = 1 := Matrix.mul_nonsing_inv MK (isUnit_iff_ne_zero.mpr hMK_det)
  let MKI : Fin 3 → Fin 3 → KU := fun i r => MK⁻¹ i r
  let Ψ : MvPolynomial (Fin 3) U →+* MvPolynomial (Fin 3) KU :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp ιU) fun i : Fin 3 =>
      - ∑ r : Fin 3, MvPolynomial.C (MKI i r) * MvPolynomial.X r
  let splitU0 : R1 (Polynomial ℂ) 3 →+* MvPolynomial (Fin 3) U :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) fun p : Fin 3 × Fin 4 =>
      Fin.cases (MvPolynomial.X p.1) (fun i : Fin 3 => MvPolynomial.C (MvPolynomial.X (p.1, i))) p.2
  have hΨΦ : Ψ.comp Φ = (MvPolynomial.map ιU).comp splitU0 := by
    apply MvPolynomial.ringHom_ext
    · intro p; simp [Ψ, Φ, splitU0]
    · rintro ⟨j, r⟩
      refine Fin.cases ?_ (fun i => ?_) r
      · simp only [RingHom.comp_apply, Φ, splitU0, MvPolynomial.eval₂Hom_X', Fin.cases_zero,
          MvPolynomial.map_X, map_neg, map_sum, map_mul, Ψ, MvPolynomial.eval₂Hom_C, M]
        have hsum_eq : - ∑ i : Fin 3, MvPolynomial.C (ιU (MvPolynomial.X (j, i))) *
            (- ∑ r : Fin 3, MvPolynomial.C (MKI i r) * MvPolynomial.X r) =
            ∑ r : Fin 3, MvPolynomial.C ((MK * MK⁻¹) j r) * MvPolynomial.X r := by
          have hstep1 : - ∑ i : Fin 3, MvPolynomial.C (ιU (MvPolynomial.X (j, i))) *
              (- ∑ r : Fin 3, MvPolynomial.C (MKI i r) * MvPolynomial.X r) =
              ∑ i : Fin 3, ∑ r : Fin 3,
                MvPolynomial.C (ιU (MvPolynomial.X (j, i))) * (MvPolynomial.C (MKI i r) * MvPolynomial.X r) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]
            ring
          rw [hstep1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, ← MvPolynomial.C_mul]
          rfl
        rw [hsum_eq, hMK_inv]
        rw [Finset.sum_eq_single j]
        · simp
        · intro r _ hne; simp [hne.symm]
        · intro hnot; exact (hnot (Finset.mem_univ j)).elim
      · simp [Ψ, Φ, splitU0, M]
  have hsplit_eq : splitU0 H = MvPolynomial.C ((Φ H).coeff 0) := by
    apply MvPolynomial.map_injective ιU (IsFractionRing.injective U KU)
    have h1 := RingHom.congr_fun hΨΦ H
    rw [RingHom.comp_apply, RingHom.comp_apply] at h1
    rw [← h1, hΦH_const]
    simp [Ψ]
  let fromU : U →+* R1 (Polynomial ℂ) 3 :=
    (MvPolynomial.rename (fun p : Fin 3 × Fin 3 => (p.1, p.2.succ))).toRingHom
  let mergeU0 : MvPolynomial (Fin 3) U →+* R1 (Polynomial ℂ) 3 :=
    MvPolynomial.eval₂Hom fromU (fun j : Fin 3 => MvPolynomial.X (j, 0))
  have hmerge_split : mergeU0.comp splitU0 = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro p
      rw [RingHom.comp_apply, RingHom.id_apply]
      dsimp only [mergeU0, splitU0, fromU]
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C]
    · rintro ⟨j, r⟩
      rw [RingHom.comp_apply, RingHom.id_apply]
      refine Fin.cases ?_ (fun i => ?_) r
      · dsimp only [mergeU0, splitU0]
        rw [MvPolynomial.eval₂Hom_X', Fin.cases_zero, MvPolynomial.eval₂Hom_X']
      · dsimp only [mergeU0, splitU0, fromU]
        rw [MvPolynomial.eval₂Hom_X', Fin.cases_succ, MvPolynomial.eval₂Hom_C,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
  have hH_eq : H = MvPolynomial.rename (fun p : Fin 3 × Fin 3 => (p.1, p.2.succ)) ((Φ H).coeff 0) := by
    have h1 := RingHom.congr_fun hmerge_split H
    rw [RingHom.comp_apply, RingHom.id_apply, hsplit_eq] at h1
    simpa [mergeU0, fromU] using h1.symm
  intro j e he
  rw [hH_eq, MvPolynomial.support_rename_of_injective (fun p₁ p₂ h => by
    rcases p₁ with ⟨j₁, i₁⟩; rcases p₂ with ⟨j₂, i₂⟩
    injection h with hj hi
    exact Prod.ext hj (Fin.succ_injective _ hi))] at he
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨⟨j', i'⟩, h⟩
  injection h with _ h2
  exact Fin.succ_ne_zero i' h2

/-- Helper for weighted scaling of weighted-homogeneous polynomials over any commutative ring `R₀`. -/
private lemma scaleWeight_of_isWeightedHomogeneous {R₀ σ : Type*} [CommRing R₀] [Fintype σ]
    [DecidableEq σ] (w : σ → ℕ) (G : MvPolynomial σ R₀) (d : ℕ) (hGd : G.IsWeightedHomogeneous w d) :
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (fun p : σ => Polynomial.C (MvPolynomial.X p) * Polynomial.X ^ w p) G =
      Polynomial.C G * Polynomial.X ^ d := by
  change MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
    (fun p : σ => Polynomial.C (MvPolynomial.X p) * Polynomial.X ^ w p) G =
    Polynomial.C G * Polynomial.X ^ d
  rw [MvPolynomial.eval₂_eq']
  conv_rhs => rw [G.as_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  have hwt : Finsupp.weight w e = d := hGd (Finsupp.mem_support_iff.mp he)
  rw [MvPolynomial.monomial_eq, map_mul, RingHom.comp_apply,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    map_prod, mul_assoc]
  congr 1
  have hterm : ∀ p : σ,
      (Polynomial.C (MvPolynomial.X p : MvPolynomial σ R₀) * Polynomial.X ^ w p) ^ e p =
        Polynomial.C ((MvPolynomial.X p : MvPolynomial σ R₀) ^ e p) * Polynomial.X ^ (w p * e p) :=
    fun p => by rw [mul_pow, Polynomial.C_pow, ← pow_mul]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hsum_eq : ∑ p : σ, w p * e p = d := by
    rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun p _ => by simp [smul_eq_mul, mul_comm]
  rw [hsum_eq]

/-- **Hypersurface Chow Bridge (`m = 2`)**:
For an irreducible homogeneous `F ∈ ℂ[z][X₀, X₁, X₂, X₃]` of degree `d₂ ≥ 1` with `¬ (X₀ ∣ F)`,
the admissible prime `𝔭 = Ideal.span {F}` has dimension `2` and satisfies:
- `chowDeg h𝔭 hdim ≤ d₂`,
- `polyZDeg (chowForm h𝔭 hdim) ≤ polyZDeg F`,
- `(evalPQR4 F).order.toNat ≤ chowOrd h𝔭 hdim + polyZDeg F`. -/
theorem hypersurface_chow_bridge
    {F : MvPolynomial (Fin 4) (Polynomial ℂ)} (hF_irr : Irreducible F)
    {d₂ : ℕ} (hd₂ : 1 ≤ d₂) (hF_hom : F.IsHomogeneous d₂)
    (hX0 : ¬ (MvPolynomial.X 0 ∣ F)) :
    let h𝔭 := admissiblePrime_span_irreducible hF_irr hd₂ hF_hom hX0
    let hdim := hasDim_two_span_irreducible hF_irr hd₂ hF_hom hX0
    chowDeg h𝔭 hdim ≤ d₂ ∧
    polyZDeg (chowForm h𝔭 hdim) ≤ polyZDeg F ∧
    (evalPQR4 F).order.toNat ≤ chowOrd h𝔭 hdim + polyZDeg F := by
  classical
  set 𝔭 := Ideal.span ({F} : Set (MvPolynomial (Fin 4) (Polynomial ℂ)))
  let h𝔭 : AdmissiblePrime 𝔭 := admissiblePrime_span_irreducible hF_irr hd₂ hF_hom hX0
  let hdim : HasDim h𝔭 2 := hasDim_two_span_irreducible hF_irr hd₂ hF_hom hX0
  change chowDeg h𝔭 hdim ≤ d₂ ∧ polyZDeg (chowForm h𝔭 hdim) ≤ polyZDeg F ∧
    (evalPQR4 F).order.toNat ≤ chowOrd h𝔭 hdim + polyZDeg F
  let uVar : Fin 3 → Fin 4 → R1 (Polynomial ℂ) 3 := fun j k => MvPolynomial.X (j, k)
  let cVec : Fin 4 → R1 (Polynomial ℂ) 3 := cofactorVec uVar
  let F_chow : R1 (Polynomial ℂ) 3 := MvPolynomial.eval₂ MvPolynomial.C cVec F
  -- Step 1: `phiChow 𝔭 2 F_chow = 0`, so `F_chow = chowForm h𝔭 hdim * H`
  have hphi_zero : phiChow 𝔭 2 F_chow = 0 := by
    have hdot : ∀ j : Fin 3, ∑ k : Fin 4,
        phiChow 𝔭 2 (uVar j k) * MvPolynomial.C (xiProj 𝔭 k) = 0 := fun j => by
      rw [Fin.sum_univ_succ]
      simp only [uVar, phiChow, MvPolynomial.aeval_X, Fin.cases_zero, Fin.cases_succ, xiProj,
        map_one, mul_one, linForm, neg_add_cancel]
    have hc_phi : ∀ k : Fin 4, phiChow 𝔭 2 (cVec k) =
        phiChow 𝔭 2 (cVec 0) * MvPolynomial.C (xiProj 𝔭 k) := fun k => by
      change (phiChow 𝔭 2).toRingHom (cofactorVec uVar k) =
        (phiChow 𝔭 2).toRingHom (cofactorVec uVar 0) * MvPolynomial.C (xiProj 𝔭 k)
      rw [cofactorVec_map (phiChow 𝔭 2).toRingHom uVar k,
        cofactorVec_map (phiChow 𝔭 2).toRingHom uVar 0]
      exact cofactorVec_eq_zero_mul (fun j r => phiChow 𝔭 2 (uVar j r))
        (fun r => MvPolynomial.C (xiProj 𝔭 r)) (by simp [xiProj]) hdot k
    have hcomp : phiChow 𝔭 2 F_chow =
        MvPolynomial.eval₂ ((phiChow 𝔭 2).toRingHom.comp MvPolynomial.C)
          (fun k => phiChow 𝔭 2 (cVec 0) * MvPolynomial.C (xiProj 𝔭 k)) F := by
      dsimp only [F_chow]
      rw [← AlgHom.coe_toRingHom, MvPolynomial.hom_eval₂]
      refine congr_arg (fun v => MvPolynomial.eval₂ _ v F) (funext hc_phi)
    rw [hcomp, eval₂_smul_isHomogeneous _ hF_hom]
    have hF_xi : MvPolynomial.eval₂ ((phiChow 𝔭 2).toRingHom.comp MvPolynomial.C)
        (fun k => MvPolynomial.C (xiProj 𝔭 k)) F = 0 := by
      have hC_eq : (phiChow 𝔭 2).toRingHom.comp MvPolynomial.C =
          MvPolynomial.C.comp (algebraMap (Polynomial ℂ) (FuncField 𝔭)) := by
        refine RingHom.ext fun p => ?_
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          phiChow, MvPolynomial.aeval_C]
        rfl
      rw [hC_eq, ← MvPolynomial.hom_eval₂]
      have hmem : F ∈ 𝔭 := Ideal.subset_span (Set.mem_singleton F)
      rw [(eval₂_xiProj_eq_zero_iff h𝔭 hF_hom).mpr hmem, map_zero]
    rw [hF_xi, mul_zero]
  obtain ⟨H, hFH⟩ := (phiChow_eq_zero_iff_dvd h𝔭 hdim F_chow).mp hphi_zero
  -- Step 2: `evalSkew 3 F_chow = D_skew ^ d₂ * C (evalPQR4 F)` with `D_skew ≠ 0` and `psPolyOrd D_skew = 0`!
  let D_skew : MvPolynomial (Fin 3 × Fin 6) (PowerSeries ℂ) := evalSkew 3 (cVec 0)
  have hD_skew_ord : D_skew ≠ 0 ∧ psPolyOrd D_skew = 0 := by
    let spec : MvPolynomial (Fin 3 × Fin 6) (PowerSeries ℂ) →ₐ[PowerSeries ℂ]
        MvPolynomial (Fin 1) (PowerSeries ℂ) :=
      MvPolynomial.aeval fun q : Fin 3 × Fin 6 =>
        if q.1.val = q.2.val then (-1 : MvPolynomial (Fin 1) (PowerSeries ℂ)) else 0
    have hspec_one : spec D_skew = 1 := by
      change spec.toRingHom (evalSkew 3 (cofactorVec uVar 0)) = 1
      rw [cofactorVec_map (evalSkew 3) uVar 0, cofactorVec_map spec.toRingHom _ 0]
      simp only [cofactorVec, Fin.val_zero, pow_zero, one_mul]
      have hmat : minorMat (fun j r => spec.toRingHom (evalSkew 3 (uVar j r))) 0 =
          (1 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 1) (PowerSeries ℂ))) := by
        apply Matrix.ext; intro j i
        change spec (evalSkew 3 (MvPolynomial.X (j, i.succ))) = (1 : Matrix (Fin 3) (Fin 3) _) j i
        dsimp only [evalSkew, spec]
        rw [MvPolynomial.eval₂Hom_X']
        fin_cases j <;> fin_cases i <;> simp [skewVec, gammaPQR]
      rw [hmat, Matrix.det_one]
    have hD_ne : D_skew ≠ 0 := fun h0 => one_ne_zero (by rw [← hspec_one, h0, map_zero])
    refine ⟨hD_ne, Nat.eq_zero_of_le_zero ?_⟩
    have hle := psPolyOrd_le_eval _ hD_ne (by rw [hspec_one]; exact one_ne_zero)
    rw [hspec_one, show (1 : MvPolynomial (Fin 1) (PowerSeries ℂ)) = MvPolynomial.C 1 from (map_one _).symm,
      psPolyOrd_C, PowerSeries.order_one] at hle
    exact hle
  have hevalSkew_Fchow : evalSkew 3 F_chow = D_skew ^ d₂ * MvPolynomial.C (evalPQR4 F) := by
    have hdot : ∀ j : Fin 3, ∑ k : Fin 4,
        evalSkew 3 (uVar j k) * MvPolynomial.C (gammaPQR k) = 0 := fun j => by
      have h := skewVec_dot_self (fun r : Fin 6 => (MvPolynomial.X (j, r) :
        MvPolynomial (Fin 3 × Fin 6) (PowerSeries ℂ))) (fun k => MvPolynomial.C (gammaPQR k))
      simpa [uVar, evalSkew] using h
    have hc_skew : ∀ k : Fin 4, evalSkew 3 (cVec k) = D_skew * MvPolynomial.C (gammaPQR k) := fun k => by
      dsimp only [D_skew, cVec]
      rw [cofactorVec_map (evalSkew 3) uVar k, cofactorVec_map (evalSkew 3) uVar 0]
      exact cofactorVec_eq_zero_mul (fun j r => evalSkew 3 (uVar j r))
        (fun r => MvPolynomial.C (gammaPQR r)) (by simp [gammaPQR]) hdot k
    dsimp only [F_chow]
    rw [MvPolynomial.hom_eval₂]
    have hfun : (fun k => evalSkew 3 (cVec k)) = (fun k => D_skew * MvPolynomial.C (gammaPQR k)) :=
      funext hc_skew
    rw [hfun, eval₂_smul_isHomogeneous _ hF_hom]
    congr 1
    have hC_eq : (evalSkew 3).comp MvPolynomial.C = MvPolynomial.C.comp polyZToPS := by
      refine RingHom.ext fun p => ?_
      simp [evalSkew]
    rw [hC_eq, ← MvPolynomial.hom_eval₂]
    rfl
  have hF_eval_ne : evalPQR4 F ≠ 0 := evalPQR4_ne_zero_of_isHomogeneous hF_hom hF_irr.ne_zero
  have hev_Fchow_ne : evalSkew 3 F_chow ≠ 0 := by
    rw [hevalSkew_Fchow]
    exact mul_ne_zero (pow_ne_zero d₂ hD_skew_ord.1)
      (fun h0 => hF_eval_ne (MvPolynomial.C_eq_zero.mp h0))
  have hF_chow_ne : F_chow ≠ 0 := fun h0 => hev_Fchow_ne (by rw [h0, map_zero])
  have hH_ne : H ≠ 0 := fun h0 => hF_chow_ne (by rw [hFH, h0, mul_zero])
  -- Step 3: `polyZDeg F_chow ≤ polyZDeg F`, giving BOTH `polyZDeg (chowForm) ≤ polyZDeg F` and `polyZDeg H ≤ polyZDeg F`
  have hzdeg_Fchow : polyZDeg F_chow ≤ polyZDeg F := by
    dsimp only [F_chow]
    rw [MvPolynomial.eval₂_eq']
    have hsum : ∀ s : Finset (Fin 4 →₀ ℕ),
        (∀ e ∈ s, polyZDeg (MvPolynomial.C (F.coeff e) * ∏ k : Fin 4, cVec k ^ e k) ≤ polyZDeg F) →
        polyZDeg (∑ e ∈ s, MvPolynomial.C (F.coeff e) * ∏ k : Fin 4, cVec k ^ e k) ≤ polyZDeg F := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, polyZDeg_zero]; exact Nat.zero_le _
      | @insert e s hes ih =>
        rw [Finset.sum_insert hes]
        exact (polyZDeg_add_le_aux _ _).trans
          (max_le (hs e (Finset.mem_insert_self e s))
            (ih fun u hu => hs u (Finset.mem_insert_of_mem hu)))
    refine hsum F.support fun e _ => ?_
    refine (polyZDeg_mul_le_aux _ _).trans ?_
    have hprod0 : polyZDeg (∏ k : Fin 4, cVec k ^ e k) = 0 := by
      have hfin : ∀ t : Finset (Fin 4), polyZDeg (∏ k ∈ t, cVec k ^ e k) = 0 := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty, show (1 : R1 (Polynomial ℂ) 3) = MvPolynomial.C 1 from (map_one _).symm,
            polyZDeg_C, Polynomial.natDegree_one]
        | @insert k t hkt iht =>
          rw [Finset.prod_insert hkt]
          apply Nat.eq_zero_of_le_zero
          refine (polyZDeg_mul_le_aux _ _).trans ?_
          rw [iht, add_zero]
          have hpow0 : ∀ n : ℕ, polyZDeg (cVec k ^ n) = 0 := fun n => by
            induction n with
            | zero =>
              rw [pow_zero, show (1 : R1 (Polynomial ℂ) 3) = MvPolynomial.C 1 from (map_one _).symm,
                polyZDeg_C, Polynomial.natDegree_one]
            | succ n ihn =>
              rw [pow_succ]
              exact Nat.eq_zero_of_le_zero ((polyZDeg_mul_le_aux _ _).trans
                (by rw [ihn, polyZDeg_cofactor_zero k]))
          rw [hpow0]
      exact hfin Finset.univ
    rw [hprod0, add_zero, polyZDeg_C]
    exact coeff_natDegree_le_polyZDeg F e
  have hzdeg_chow : polyZDeg (chowForm h𝔭 hdim) ≤ polyZDeg F :=
    (polyZDeg_le_of_dvd hF_chow_ne ⟨H, hFH⟩).trans hzdeg_Fchow
  have hzdeg_H : polyZDeg H ≤ polyZDeg F :=
    (polyZDeg_le_of_dvd hF_chow_ne ⟨chowForm h𝔭 hdim, by rw [hFH, mul_comm]⟩).trans hzdeg_Fchow
  -- Step 4: `chowDeg h𝔭 hdim ≤ d₂` via row-0 scaling `scaleRow0`
  have hdeg_le : chowDeg h𝔭 hdim ≤ d₂ := by
    let scaleRow0 : R1 (Polynomial ℂ) 3 →+* Polynomial (R1 (Polynomial ℂ) 3) :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) fun p : Fin 3 × Fin 4 =>
        Polynomial.C (MvPolynomial.X p) * Polynomial.X ^ rowWeight (0 : Fin 3) p
    have hscale_cVec : ∀ k : Fin 4, scaleRow0 (cVec k) = Polynomial.C (cVec k) * Polynomial.X := fun k => by
      have h := scaleWeight_of_isWeightedHomogeneous (rowWeight (0 : Fin 3)) (cVec k) 1
        (cofactorVec_isWeightedHomogeneous_row0 k)
      rwa [pow_one] at h
    have hscale_Fchow : scaleRow0 F_chow = Polynomial.C F_chow * Polynomial.X ^ d₂ := by
      dsimp only [F_chow]
      rw [MvPolynomial.hom_eval₂]
      have hfun : (fun k => scaleRow0 (cVec k)) = (fun k => Polynomial.X * Polynomial.C (cVec k)) :=
        funext fun k => (hscale_cVec k).trans (mul_comm _ _)
      rw [hfun, eval₂_smul_isHomogeneous (scaleRow0.comp MvPolynomial.C) hF_hom Polynomial.X
        (fun k => Polynomial.C (cVec k))]
      have hC_eq : scaleRow0.comp MvPolynomial.C = Polynomial.C.comp MvPolynomial.C := by
        refine RingHom.ext fun p => ?_
        simp [scaleRow0]
      rw [hC_eq, ← MvPolynomial.hom_eval₂, mul_comm]
    have hscale_chow := scaleWeight_of_isWeightedHomogeneous (rowWeight (0 : Fin 3))
      (chowForm h𝔭 hdim) (chowDeg h𝔭 hdim) (chowForm_isWeightedHomogeneous h𝔭 hdim 0)
    have heq := congr_arg scaleRow0 hFH
    rw [map_mul, hscale_Fchow, hscale_chow] at heq
    have hscaleH_ne : scaleRow0 H ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at heq
      have hc := congr_arg (fun p : Polynomial (R1 (Polynomial ℂ) 3) => p.coeff d₂) heq
      simp [hF_chow_ne] at hc
    have hdeg1 : (Polynomial.C F_chow * Polynomial.X ^ d₂).natDegree = d₂ := by
      rw [Polynomial.natDegree_C_mul_X_pow d₂ F_chow hF_chow_ne]
    have hdeg2 : (Polynomial.C (chowForm h𝔭 hdim) * Polynomial.X ^ chowDeg h𝔭 hdim * scaleRow0 H).natDegree =
        chowDeg h𝔭 hdim + (scaleRow0 H).natDegree := by
      have h1 : Polynomial.C (chowForm h𝔭 hdim) * Polynomial.X ^ chowDeg h𝔭 hdim ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr (chowForm_ne_zero h𝔭 hdim)) (pow_ne_zero _ Polynomial.X_ne_zero)
      rw [Polynomial.natDegree_mul h1 hscaleH_ne,
        Polynomial.natDegree_C_mul_X_pow _ _ (chowForm_ne_zero h𝔭 hdim)]
    have := congr_arg Polynomial.natDegree heq
    rw [hdeg1, hdeg2] at this
    omega
  -- Step 5: `H` is independent of `u_{j, 0}` via `hypersurface_factor_indep_u0`!
  have hH_indep : ∀ j : Fin 3, ∀ e ∈ H.support, e (j, 0) = 0 :=
    hypersurface_factor_indep_u0 hF_irr hd₂ hF_hom hX0 hFH
  -- Step 6: Conclude `(evalPQR4 F).order.toNat ≤ chowOrd h𝔭 hdim + polyZDeg F`!
  have hord_le : (evalPQR4 F).order.toNat ≤ chowOrd h𝔭 hdim + polyZDeg F := by
    have hH_ev := evalSkew_indep_u0_ord_le hH_ne hH_indep
    have hchow_ev_ne : evalSkew 3 (chowForm h𝔭 hdim) ≠ 0 :=
      evalSkew_chowForm_ne_zero h𝔭 hdim (by omega)
    have hord1 : psPolyOrd (evalSkew 3 F_chow) = (evalPQR4 F).order.toNat := by
      rw [hevalSkew_Fchow, psPolyOrd_mul (pow_ne_zero d₂ hD_skew_ord.1)
        (fun h0 => hF_eval_ne (MvPolynomial.C_eq_zero.mp h0)),
        psPolyOrd_pow hD_skew_ord.1 d₂, hD_skew_ord.2, mul_zero, zero_add, psPolyOrd_C]
    have hord2 : psPolyOrd (evalSkew 3 F_chow) =
        chowOrd h𝔭 hdim + psPolyOrd (evalSkew 3 H) := by
      rw [hFH, map_mul, psPolyOrd_mul hchow_ev_ne hH_ev.1]
      rfl
    have hH_ord : psPolyOrd (evalSkew 3 H) ≤ polyZDeg H := hH_ev.2
    omega
  exact ⟨hdeg_le, hzdeg_chow, hord_le⟩

end HypersurfaceBridge

end Nesterenko1996.ZeroEst
