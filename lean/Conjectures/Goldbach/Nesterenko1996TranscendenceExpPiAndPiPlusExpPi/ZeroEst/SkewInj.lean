import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ZeroEst.Order
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Injectivity of `evalSkew` (for `m ≤ 3`), `chowOrd`, and `Dtilde` Order Monotonicity

1. `evalSkew_injective`: for `m ≤ 3`, `evalSkew m : R1 (Polynomial ℂ) m →+* MvPolynomial (Fin m × Fin 6) (PowerSeries ℂ)`
   is injective (using `evalPQR3_injective` and a non-vanishing `ℂ`-specialization).
2. `evalSkew_chowForm_ne_zero` & `chowOrd`: for `m ≤ 2`, `evalSkew (m + 1) (chowForm h𝔭 hdim) ≠ 0`,
   defining the exact `q`-adic order `chowOrd h𝔭 hdim : ℕ`.
3. `toFieldPS`: injective embedding `MvPolynomial σ (PowerSeries ℂ) →+* PowerSeries (FractionRing (MvPolynomial σ ℂ))`
   preserving `psPolyOrd`.
4. `evalPQR4_Dtilde`, `evalPQR4_Dtilde_iter_order_ge`, and `evalPQR4_delta_order`:
   `evalPQR4 (Dtilde G) = thetaOp (evalPQR4 G)`, hence `(evalPQR4 G).order ≤ (evalPQR4 (Dtilde^[k] G)).order`,
   and `(evalPQR4 (X 2 ^ 3 - X 0 * X 3 ^ 2)).order = 1`.
-/

namespace Nesterenko1996.ZeroEst

open MvPolynomial Nesterenko1996.ChowForm

section NonVanishing

/-- Every nonzero polynomial in `MvPolynomial (Fin n) ℂ` has a non-vanishing point in `ℂ^n`. -/
lemma exists_eval_ne_zero_fin : ∀ {n : ℕ} {p : MvPolynomial (Fin n) ℂ}, p ≠ 0 →
    ∃ c : Fin n → ℂ, MvPolynomial.eval c p ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro p hp
    refine ⟨Fin.elim0, ?_⟩
    have hpeq : p = MvPolynomial.C (p.coeff 0) := by
      ext e
      have he0 : e = 0 := by ext i; exact Fin.elim0 i
      subst he0; simp
    intro h0
    rw [hpeq, MvPolynomial.eval_C] at h0
    exact hp (by rw [hpeq, h0, map_zero])
  | succ n ih =>
    intro p hp
    let e := MvPolynomial.finSuccEquiv ℂ n
    have hep : e p ≠ 0 := fun h0 => hp (e.injective (h0.trans (map_zero _).symm))
    obtain ⟨k, hk⟩ : ∃ k, (e p).coeff k ≠ 0 := by
      by_contra hall; push Not at hall
      exact hep (by ext k m; simp [hall k])
    obtain ⟨c', hc'⟩ := ih hk
    let q : Polynomial ℂ := (e p).map (MvPolynomial.eval c')
    have hq0 : q ≠ 0 := by
      intro h0
      have := congr_arg (fun r : Polynomial ℂ => r.coeff k) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact hc' this
    have hfin : (q.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    obtain ⟨x₀, hx₀⟩ := (Set.infinite_univ.sdiff hfin).nonempty
    have hx₀_not : x₀ ∉ q.roots := fun hr => hx₀.2 (Multiset.mem_toFinset.mpr hr)
    have hqx₀ : q.eval x₀ ≠ 0 := fun hr => hx₀_not ((Polynomial.mem_roots hq0).mpr hr)
    refine ⟨Fin.cons x₀ c', ?_⟩
    have heval : MvPolynomial.eval (Fin.cons x₀ c') p = q.eval x₀ := by
      rw [← e.symm_apply_apply p]
      dsimp only [q]
      have hC : ∀ a : MvPolynomial (Fin n) ℂ,
          e.symm (Polynomial.C a) = MvPolynomial.rename Fin.succ a := by
        intro a
        apply e.injective
        rw [AlgEquiv.apply_symm_apply]
        induction a using MvPolynomial.induction_on with
        | C c =>
          rw [MvPolynomial.rename_C]
          exact (e.commutes c).symm
        | add a₁ a₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
        | mul_X a i ha =>
          rw [map_mul, map_mul, map_mul, MvPolynomial.rename_X, ha]
          congr 1
          exact MvPolynomial.finSuccEquiv_X_succ.symm
      have hX : e.symm Polynomial.X = MvPolynomial.X 0 := by
        apply e.injective
        rw [AlgEquiv.apply_symm_apply]
        exact (MvPolynomial.finSuccEquiv_X_zero).symm
      have hcomp : ∀ r : Polynomial (MvPolynomial (Fin n) ℂ),
          MvPolynomial.eval (Fin.cons x₀ c') (e.symm r) = (r.map (MvPolynomial.eval c')).eval x₀ := by
        intro r
        induction r using Polynomial.induction_on' with
        | add r₁ r₂ hr₁ hr₂ =>
          rw [map_add, map_add, Polynomial.map_add, Polynomial.eval_add, hr₁, hr₂]
        | monomial d a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
            Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            hC, hX, MvPolynomial.eval_rename, MvPolynomial.eval_X, Fin.cons_zero]
          congr 1
      exact hcomp (e p)
    rwa [heval]

/-- Every nonzero polynomial in `MvPolynomial σ ℂ` (for finite `σ`) has a non-vanishing point. -/
lemma exists_eval_ne_zero_fintype {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℂ} (hp : p ≠ 0) :
    ∃ c : σ → ℂ, MvPolynomial.eval c p ≠ 0 := by
  let eqv := Fintype.equivFin σ
  let p' : MvPolynomial (Fin (Fintype.card σ)) ℂ := MvPolynomial.rename eqv p
  have hp' : p' ≠ 0 := fun h0 =>
    hp (MvPolynomial.rename_injective _ eqv.injective (h0.trans (map_zero _).symm))
  obtain ⟨c, hc⟩ := exists_eval_ne_zero_fin hp'
  refine ⟨c ∘ eqv, ?_⟩
  rwa [← MvPolynomial.eval_rename]

end NonVanishing

section EvalSkewInjective

/-- Helper: splitting `R1 (Polynomial ℂ) m` into polynomials in `(z, u_{j,0})` over `ℂ[u_{j,1..3}]`. -/
private lemma exists_nonzero_spec_C {m : ℕ} {H : R1 (Polynomial ℂ) m} (hH : H ≠ 0) :
    ∃ p : MvPolynomial (Fin m × Fin 3) ℂ, p ≠ 0 ∧
      ∀ c : Fin m × Fin 3 → ℂ, MvPolynomial.eval c p ≠ 0 →
        MvPolynomial.eval₂Hom MvPolynomial.C
          (fun q : Fin m × Fin 4 =>
            Fin.cases (MvPolynomial.X q.1)
              (fun i : Fin 3 => MvPolynomial.C (Polynomial.C (c (q.1, i)))) q.2) H ≠ 0 := by
  classical
  -- Map `R1 (Polynomial ℂ) m →+* MvPolynomial (Option (Fin m)) (MvPolynomial (Fin m × Fin 3) ℂ)`
  let toZ : Polynomial ℂ →+* MvPolynomial (Option (Fin m)) (MvPolynomial (Fin m × Fin 3) ℂ) :=
    Polynomial.eval₂RingHom (MvPolynomial.C.comp MvPolynomial.C) (MvPolynomial.X none)
  let split0 : R1 (Polynomial ℂ) m →+*
      MvPolynomial (Option (Fin m)) (MvPolynomial (Fin m × Fin 3) ℂ) :=
    MvPolynomial.eval₂Hom toZ fun q : Fin m × Fin 4 =>
      Fin.cases (MvPolynomial.X (some q.1))
        (fun i : Fin 3 => MvPolynomial.C (MvPolynomial.X (q.1, i))) q.2
  let unsplit0 : MvPolynomial (Option (Fin m)) (MvPolynomial (Fin m × Fin 3) ℂ) →+*
      R1 (Polynomial ℂ) m :=
    MvPolynomial.eval₂Hom
      (MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
        (fun q : Fin m × Fin 3 => MvPolynomial.X (q.1, q.2.succ)))
      (Option.elim' (MvPolynomial.C Polynomial.X) (fun j : Fin m => MvPolynomial.X (j, 0)))
  have hleft : ∀ g : R1 (Polynomial ℂ) m, unsplit0 (split0 g) = g := by
    have hcomp : unsplit0.comp split0 = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro r
        induction r using Polynomial.induction_on' with
        | add r₁ r₂ h₁ h₂ =>
          rw [map_add, RingHom.comp_apply, map_add, map_add, RingHom.id_apply]
          have := congr_arg₂ (· + ·) h₁ h₂
          simpa only [RingHom.comp_apply, RingHom.id_apply] using this
        | monomial d a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          simp [split0, unsplit0, toZ]
      · rintro ⟨j, r⟩
        refine Fin.cases ?_ (fun i => ?_) r <;> simp [split0, unsplit0]
    exact fun g => RingHom.congr_fun hcomp g
  have hsp_ne : split0 H ≠ 0 := fun h0 => hH (by rw [← hleft H, h0, map_zero])
  obtain ⟨e₀, he₀⟩ := MvPolynomial.support_nonempty.mpr hsp_ne
  refine ⟨(split0 H).coeff e₀, Finsupp.mem_support_iff.mp he₀, fun c hc hspec0 => ?_⟩
  -- Compare `split0 H` evaluated at `c` with `P_c` mapped via `optionEquivRight.symm`
  let P_c : MvPolynomial (Fin m) (Polynomial ℂ) :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun q : Fin m × Fin 4 =>
        Fin.cases (MvPolynomial.X q.1)
          (fun i : Fin 3 => MvPolynomial.C (Polynomial.C (c (q.1, i)))) q.2) H
  let evC : MvPolynomial (Option (Fin m)) (MvPolynomial (Fin m × Fin 3) ℂ) →+*
      MvPolynomial (Option (Fin m)) ℂ :=
    MvPolynomial.map (MvPolynomial.eval c)
  let eqv := (MvPolynomial.optionEquivRight ℂ (Fin m)).symm.toRingHom
  have hcomm : evC.comp split0 = eqv.comp
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun q : Fin m × Fin 4 =>
          Fin.cases (MvPolynomial.X q.1)
            (fun i : Fin 3 => MvPolynomial.C (Polynomial.C (c (q.1, i)))) q.2)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      induction r using Polynomial.induction_on' with
      | add r₁ r₂ h₁ h₂ =>
        rw [map_add, RingHom.comp_apply, RingHom.comp_apply, map_add, map_add, map_add, map_add]
        have := congr_arg₂ (· + ·) h₁ h₂
        simpa only [RingHom.comp_apply] using this
      | monomial d a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        have hX : eqv (MvPolynomial.C Polynomial.X) = MvPolynomial.X none := by
          apply (MvPolynomial.optionEquivRight ℂ (Fin m)).injective; simp [eqv]
        have hCa : eqv (MvPolynomial.C (Polynomial.C a)) = MvPolynomial.C a := by
          apply (MvPolynomial.optionEquivRight ℂ (Fin m)).injective; simp [eqv]
        simp [split0, evC, toZ, hX, hCa]
    · rintro ⟨j, r⟩
      refine Fin.cases ?_ (fun i => ?_) r
      · have hXj : eqv (MvPolynomial.X j) = MvPolynomial.X (some j) := by
          apply (MvPolynomial.optionEquivRight ℂ (Fin m)).injective; simp [eqv]
        simp [split0, evC, hXj]
      · have hCc : eqv (MvPolynomial.C (Polynomial.C (c (j, i)))) = MvPolynomial.C (c (j, i)) := by
          apply (MvPolynomial.optionEquivRight ℂ (Fin m)).injective; simp [eqv]
        simp [split0, evC, hCc]
  have hzero : evC (split0 H) = 0 := by
    have := RingHom.congr_fun hcomm H
    rw [RingHom.comp_apply, RingHom.comp_apply] at this
    rw [this, hspec0, map_zero]
  have hce := congr_arg (fun g : MvPolynomial (Option (Fin m)) ℂ => g.coeff e₀) hzero
  rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hce
  exact hc hce

/-- Main injectivity theorem: `evalSkew m` is injective for every `m ≤ 3`! -/
theorem evalSkew_injective {m : ℕ} (hm : m ≤ 3) : Function.Injective (evalSkew m) := by
  classical
  intro H₁ H₂ hEq
  rw [← sub_eq_zero]
  by_contra hH0
  set H : R1 (Polynomial ℂ) m := H₁ - H₂
  have hev0 : evalSkew m H = 0 := by
    rw [show H = H₁ - H₂ from rfl, map_sub, hEq, sub_self]
  -- Pick `p_coeff ≠ 0` such that `p_coeff.eval c ≠ 0 ⇒ P_c ≠ 0`
  obtain ⟨p_coeff, hp_ne, hp_spec⟩ := exists_nonzero_spec_C hH0
  -- Define `detM : MvPolynomial (Fin m × Fin 3) ℂ` for the top-left `m × m` minor
  let M_poly : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin 3) ℂ) :=
    Matrix.of fun j i => MvPolynomial.X (j, i.castLE hm)
  let detM : MvPolynomial (Fin m × Fin 3) ℂ := M_poly.det
  have hdetM_ne : detM ≠ 0 := by
    let idC : Fin m × Fin 3 → ℂ := fun q => if q.1.val = q.2.val then 1 else 0
    intro h0
    have hev := congr_arg (MvPolynomial.eval idC) h0
    rw [map_zero] at hev
    have hmat : (MvPolynomial.eval idC).mapMatrix M_poly = (1 : Matrix (Fin m) (Fin m) ℂ) := by
      ext j i
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_poly, Matrix.of_apply,
        MvPolynomial.eval_X, idC, Matrix.one_apply, Fin.val_castLE, Fin.ext_iff]
    have h1 : MvPolynomial.eval idC detM = 1 := by
      change (MvPolynomial.eval idC) M_poly.det = 1
      rw [RingHom.map_det, hmat, Matrix.det_one]
    exact one_ne_zero (h1.symm.trans hev)
  obtain ⟨c, hc_prod⟩ := exists_eval_ne_zero_fintype (mul_ne_zero hp_ne hdetM_ne)
  rw [map_mul] at hc_prod
  have hc_p : MvPolynomial.eval c p_coeff ≠ 0 := left_ne_zero_of_mul hc_prod
  have hc_det : MvPolynomial.eval c detM ≠ 0 := right_ne_zero_of_mul hc_prod
  -- Form the specialized polynomial `P_c ∈ MvPolynomial (Fin m) (Polynomial ℂ)` (`P_c ≠ 0`)
  let P_c : MvPolynomial (Fin m) (Polynomial ℂ) :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun q : Fin m × Fin 4 =>
        Fin.cases (MvPolynomial.X q.1)
          (fun i : Fin 3 => MvPolynomial.C (Polynomial.C (c (q.1, i)))) q.2) H
  have hPc_ne : P_c ≠ 0 := hp_spec c hc_p
  -- Evaluate `evalSkew m H = 0` at `s (j, 0..2) ↦ -C (c (j, 0..2))`, `s (j, 3..5) ↦ 0`
  let evS : MvPolynomial (Fin m × Fin 6) (PowerSeries ℂ) →ₐ[PowerSeries ℂ] PowerSeries ℂ :=
    MvPolynomial.aeval fun q : Fin m × Fin 6 =>
      if h : q.2.val < 3 then -PowerSeries.C (c (q.1, ⟨q.2.val, h⟩)) else 0
  let wVec : Fin m → PowerSeries ℂ := fun j =>
    -(PowerSeries.C (c (j, 0)) * gammaPQR 1 +
      PowerSeries.C (c (j, 1)) * gammaPQR 2 +
      PowerSeries.C (c (j, 2)) * gammaPQR 3)
  have hPc_eval0 : MvPolynomial.eval₂ polyZToPS wVec P_c = 0 := by
    have hcomp : (MvPolynomial.eval₂Hom polyZToPS wVec).comp
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun q : Fin m × Fin 4 =>
            Fin.cases (MvPolynomial.X q.1)
              (fun i : Fin 3 => MvPolynomial.C (Polynomial.C (c (q.1, i)))) q.2)) =
        evS.toRingHom.comp (evalSkew m) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [evS, evalSkew]
      · rintro ⟨j, r⟩
        refine Fin.cases ?_ (fun i => ?_) r
        · simp [evS, evalSkew, skewVec, wVec, gammaPQR]; ring
        · rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Fin.cases_succ,
            MvPolynomial.eval₂Hom_C, evalSkew, MvPolynomial.eval₂Hom_X']
          fin_cases i <;> simp [evS, skewVec, gammaPQR, polyZToPS]
    have h1 := RingHom.congr_fun hcomp H
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      hev0, map_zero] at h1
    exact h1
  -- Build the invertible `3 × 3` matrix `A` over `ℂ` extending `-c` on rows `< m`
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun j i =>
    if h : j.val < m then -c (⟨j.val, h⟩, i) else if j = i then 1 else 0
  have hAdet_ne : A.det ≠ 0 := by
    have hdet_eq : MvPolynomial.eval c detM =
        (Matrix.of fun (j i : Fin m) => c (j, i.castLE hm)).det := by
      change (MvPolynomial.eval c) M_poly.det = _
      rw [RingHom.map_det]
      congr 1; ext j i; simp [M_poly]
    rw [hdet_eq] at hc_det
    interval_cases m
    · have hA1 : A = 1 := by ext j i; simp [A, Matrix.one_apply]
      rw [hA1, Matrix.det_one]; exact one_ne_zero
    · rw [Matrix.det_fin_three]
      rw [Matrix.det_fin_one] at hc_det
      simp only [A, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      simpa using hc_det
    · rw [Matrix.det_fin_three]
      rw [Matrix.det_fin_two] at hc_det
      simp only [A, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        Fin.castLE] at hc_det ⊢
      norm_num at hc_det ⊢
      intro h0
      apply hc_det
      linear_combination h0
    · have hAneg : A = -(Matrix.of fun (j i : Fin 3) => c (j, i)) := by
        ext j i
        simp [A]
      rw [hAneg, Matrix.det_neg, Fintype.card_fin]
      have hsame : (Matrix.of fun (j i : Fin 3) => c (j, i)) =
          (Matrix.of fun (j i : Fin 3) => c (j, i.castLE (le_refl 3))) := by
        ext j i; rfl
      rw [hsame]
      simpa using hc_det
  -- Use `A⁻¹` to construct an automorphism of `MvPolynomial (Fin 3) (Polynomial ℂ)`
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet_ne
  let linMap : Matrix (Fin 3) (Fin 3) ℂ →
      (MvPolynomial (Fin 3) (Polynomial ℂ) →ₐ[Polynomial ℂ] MvPolynomial (Fin 3) (Polynomial ℂ)) :=
    fun M => MvPolynomial.aeval fun j : Fin 3 =>
      ∑ i : Fin 3, MvPolynomial.C (Polynomial.C (M j i)) * MvPolynomial.X i
  have hlin_mul : ∀ (M N : Matrix (Fin 3) (Fin 3) ℂ) (f : MvPolynomial (Fin 3) (Polynomial ℂ)),
      linMap N (linMap M f) = linMap (M * N) f := by
    intro M N f
    have hcomp : (linMap N).comp (linMap M) = linMap (M * N) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.coe_comp, Function.comp_apply, linMap, MvPolynomial.aeval_X, map_sum,
        map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.mul_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
    exact AlgHom.congr_fun hcomp f
  have hlin_one : ∀ f : MvPolynomial (Fin 3) (Polynomial ℂ), linMap 1 f = f := by
    intro f
    have hcomp : linMap 1 = AlgHom.id _ _ := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [linMap, MvPolynomial.aeval_X, AlgHom.id_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hne; simp [hne.symm]
      · intro hnot; exact (hnot (Finset.mem_univ j)).elim
    exact AlgHom.congr_fun hcomp f
  have hlinA_inj : Function.Injective (linMap A) := by
    intro f g h
    have h1 := congr_arg (linMap A⁻¹) h
    rw [hlin_mul, hlin_mul, Matrix.mul_nonsing_inv A hAunit, hlin_one, hlin_one] at h1
    exact h1
  -- Lift `P_c ≠ 0` to `Q_c ∈ MvPolynomial (Fin 3) (Polynomial ℂ)` and apply `linMap A`!
  let Q_c : MvPolynomial (Fin 3) (Polynomial ℂ) := MvPolynomial.rename (Fin.castLE hm) P_c
  have hQc_ne : Q_c ≠ 0 := fun h0 =>
    hPc_ne (MvPolynomial.rename_injective _ (Fin.castLE_injective hm) (h0.trans (map_zero _).symm))
  have hlinQc_ne : linMap A Q_c ≠ 0 := fun h0 =>
    hQc_ne (hlinA_inj (h0.trans (map_zero _).symm))
  have hev_linQc : evalPQR3 (linMap A Q_c) = 0 := by
    have hcomp : evalPQR3.comp ((linMap A).toRingHom.comp (MvPolynomial.rename (Fin.castLE hm)).toRingHom) =
        MvPolynomial.eval₂Hom polyZToPS wVec := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [evalPQR3, linMap]
      · intro j
        have hj : (j.castLE hm).val < m := j.isLt
        have hfin : (⟨(j.castLE hm).val, hj⟩ : Fin m) = j := Fin.ext rfl
        rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
        dsimp only [linMap]
        rw [MvPolynomial.aeval_X, map_sum, Fin.sum_univ_three]
        simp only [map_mul, evalPQR3, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          A, Matrix.of_apply, hj, ↓reduceDIte, hfin, map_neg, polyZToPS,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
          Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl,
          wVec]
        ring
    have h1 := RingHom.congr_fun hcomp P_c
    simpa [Q_c, hPc_eval0] using h1
  exact hlinQc_ne (evalPQR3_injective (hev_linQc.trans (map_zero _).symm))

/-- For every admissible prime `𝔭` of dimension `m ≤ 2`, evaluating its Chow form at generic
skew-symmetric hyperplanes through `γ = (1, P, Q, R)` is nonzero! -/
theorem evalSkew_chowForm_ne_zero {𝔭 : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ))}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) (hm : m ≤ 2) :
    evalSkew (m + 1) (chowForm h𝔭 hdim) ≠ 0 := fun h0 =>
  chowForm_ne_zero h𝔭 hdim (evalSkew_injective (by omega) (h0.trans (map_zero _).symm))

/-- The `q`-adic order of `𝔭` along `(1, P(q), Q(q), R(q))` via its Chow form. -/
noncomputable def chowOrd {𝔭 : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ))}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) : ℕ :=
  psPolyOrd (evalSkew (m + 1) (chowForm h𝔭 hdim))

end EvalSkewInjective

section FieldPowerSeries

/-- Extract the `q^n`-coefficient polynomial in `MvPolynomial σ ℂ` from `MvPolynomial σ (PowerSeries ℂ)`. -/
noncomputable def sliceC {σ : Type*} (f : MvPolynomial σ (PowerSeries ℂ)) (n : ℕ) :
    MvPolynomial σ ℂ :=
  ∑ e ∈ f.support, MvPolynomial.monomial e (PowerSeries.coeff n (f.coeff e))

lemma sliceC_coeff {σ : Type*} (f : MvPolynomial σ (PowerSeries ℂ)) (n : ℕ) (e : σ →₀ ℕ) :
    (sliceC f n).coeff e = PowerSeries.coeff n (f.coeff e) := by
  classical
  change (MvPolynomial.lcoeff ℂ e) (sliceC f n) = _
  dsimp only [sliceC]
  rw [map_sum]
  by_cases he : e ∈ f.support
  · rw [Finset.sum_eq_single e]
    · rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial,
        ite_eq_left_iff.mpr fun h => (h rfl).elim]
    · intro u _ hne
      rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr fun h => (hne h).elim]
    · intro hnot; exact (hnot he).elim
  · rw [Finset.sum_eq_zero]
    · rw [Finsupp.notMem_support_iff.mp he, map_zero]
    · intro u hu
      have hne : u ≠ e := fun h => he (h ▸ hu)
      rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr fun h => (hne h).elim]

/-- Canonical embedding `MvPolynomial σ (PowerSeries ℂ) →+* PowerSeries (FractionRing (MvPolynomial σ ℂ))`
sending `f ↦ ∑_{n ≥ 0} (sliceC f n) q^n`. -/
noncomputable def toFieldPS (σ : Type*) :
    MvPolynomial σ (PowerSeries ℂ) →+* PowerSeries (FractionRing (MvPolynomial σ ℂ)) where
  toFun f := PowerSeries.mk fun n => algebraMap (MvPolynomial σ ℂ) _ (sliceC f n)
  map_one' := by
    classical
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with h
    · subst h
      have h1 : sliceC (1 : MvPolynomial σ (PowerSeries ℂ)) 0 = 1 := by
        ext e
        rw [sliceC_coeff, MvPolynomial.coeff_one, MvPolynomial.coeff_one]
        split_ifs <;> simp
      rw [h1, map_one]
    · have h0 : sliceC (1 : MvPolynomial σ (PowerSeries ℂ)) n = 0 := by
        ext e
        rw [sliceC_coeff, MvPolynomial.coeff_one, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        split_ifs
        · rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun hc => (h hc).elim]
        · simp
      rw [h0, map_zero]
  map_mul' f g := by
    classical
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simp_rw [PowerSeries.coeff_mk, ← map_mul, ← map_sum]
    congr 1
    ext e
    rw [sliceC_coeff, MvPolynomial.coeff_mul, map_sum, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_mul, sliceC_coeff, PowerSeries.coeff_mul]
    exact Finset.sum_comm
  map_zero' := by
    ext n
    rw [PowerSeries.coeff_mk, map_zero]
    have h0 : sliceC (0 : MvPolynomial σ (PowerSeries ℂ)) n = 0 := by
      ext e; simp [sliceC_coeff]
    rw [h0, map_zero]
  map_add' f g := by
    ext n
    rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← map_add]
    congr 1
    ext e
    rw [sliceC_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, sliceC_coeff, sliceC_coeff]

lemma toFieldPS_injective (σ : Type*) : Function.Injective (toFieldPS σ) := by
  intro f g h
  ext e n
  have hn := congr_arg (PowerSeries.coeff n) h
  rw [toFieldPS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hn
  have hs := IsFractionRing.injective (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) hn
  have hce := congr_arg (fun p : MvPolynomial σ ℂ => p.coeff e) hs
  rwa [sliceC_coeff, sliceC_coeff] at hce

lemma toFieldPS_C (σ : Type*) (s : PowerSeries ℂ) :
    toFieldPS σ (MvPolynomial.C s) =
      s.map (algebraMap ℂ (FractionRing (MvPolynomial σ ℂ))) := by
  ext n
  rw [toFieldPS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_map]
  have h1 : sliceC (MvPolynomial.C s : MvPolynomial σ (PowerSeries ℂ)) n =
      MvPolynomial.C (PowerSeries.coeff n s) := by
    classical
    ext e
    rw [sliceC_coeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
    split_ifs <;> simp
  rw [h1, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply ℂ (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))]

lemma toFieldPS_order_eq {σ : Type*} {f : MvPolynomial σ (PowerSeries ℂ)} (hf : f ≠ 0) :
    (toFieldPS σ f).order = (psPolyOrd f : ℕ∞) := by
  have htf_ne : toFieldPS σ f ≠ 0 := fun h0 =>
    hf (toFieldPS_injective σ (h0.trans (map_zero _).symm))
  obtain ⟨e₀, he₀, he₀_ord⟩ := exists_mem_support_order_eq hf
  have hcoeff_ne : PowerSeries.coeff (psPolyOrd f) (toFieldPS σ f) ≠ 0 := by
    rw [toFieldPS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
    intro h0
    have hs0 : sliceC f (psPolyOrd f) = 0 :=
      IsFractionRing.injective (MvPolynomial σ ℂ) _ (h0.trans (map_zero _).symm)
    have hce := congr_arg (fun p : MvPolynomial σ ℂ => p.coeff e₀) hs0
    rw [sliceC_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hce
    have hne := PowerSeries.coeff_order (φ := f.coeff e₀) (Finsupp.mem_support_iff.mp he₀)
    have hord : (f.coeff e₀).order.toNat = psPolyOrd f := by rw [he₀_ord]; rfl
    rw [hord] at hne
    exact hne hce
  have hle : (toFieldPS σ f).order ≤ (psPolyOrd f : ℕ∞) :=
    PowerSeries.order_le (psPolyOrd f) hcoeff_ne
  have hge : (psPolyOrd f : ℕ∞) ≤ (toFieldPS σ f).order := by
    refine PowerSeries.le_order _ _ fun k hk => ?_
    rw [toFieldPS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
    have hs0 : sliceC f k = 0 := by
      ext e
      rw [sliceC_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      exact PowerSeries.coeff_of_lt_order k (lt_of_lt_of_le hk (psPolyOrd_le_order hf e))
    rw [hs0, map_zero]
  exact le_antisymm hle hge

end FieldPowerSeries

section DtildeOrder

private lemma evalPQR4_C (p : Polynomial ℂ) : evalPQR4 (MvPolynomial.C p) = polyZToPS p :=
  MvPolynomial.eval₂Hom_C _ _ p

private lemma evalPQR4_X (r : Fin 4) : evalPQR4 (MvPolynomial.X r) = gammaPQR r :=
  MvPolynomial.eval₂Hom_X' _ _ r

private lemma evalPQR4_C_X : evalPQR4 (MvPolynomial.C Polynomial.X) = PowerSeries.X := by
  rw [evalPQR4_C, polyZToPS, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

private lemma evalPQR4_C_C (a : ℂ) : evalPQR4 (MvPolynomial.C (Polynomial.C a)) = PowerSeries.C a := by
  rw [evalPQR4_C, polyZToPS, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]

/-- Compatibility between `Dtilde` on `ℂ[z][X₀, X₁, X₂, X₃]` and `thetaOp = q d/dq` on `PowerSeries ℂ`. -/
theorem evalPQR4_Dtilde (G : MvPolynomial (Fin 4) (Polynomial ℂ)) :
    evalPQR4 (Dtilde G) = thetaOp (evalPQR4 G) := by
  have hCXpow : ∀ k : ℕ,
      evalPQR4 (Dtilde (MvPolynomial.C Polynomial.X ^ k)) =
        thetaOp (evalPQR4 (MvPolynomial.C Polynomial.X ^ k)) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Derivation.map_one_eq_zero, map_zero, map_one,
        show (1 : PowerSeries ℂ) = PowerSeries.C 1 from (map_one _).symm, thetaOp_C]
    | succ k ih =>
      rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        ih, map_mul, thetaOp_mul, add_comm (evalPQR4 (MvPolynomial.C Polynomial.X ^ k) * _)]
      refine congr_arg₂ (· + ·) (mul_comm _ _) ?_
      rw [Dtilde_C_X, map_mul, evalPQR4_X, gammaPQR, one_mul, evalPQR4_C_X, thetaOp_X]
  induction G using MvPolynomial.induction_on with
  | C p =>
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add, map_add, map_add, map_add, thetaOp_add, hp₁, hp₂]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul]
      have hCa : Dtilde (MvPolynomial.C (Polynomial.C a)) = 0 := by
        change Dtilde (algebraMap ℂ _ a) = 0
        exact Derivation.map_algebraMap Dtilde a
      rw [hCa, mul_zero, add_zero, map_mul, map_mul, hCXpow, thetaOp_mul, evalPQR4_C_C,
        thetaOp_C, zero_mul, zero_add]
  | add G₁ G₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, thetaOp_add, h₁, h₂]
  | mul_X G r hG =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hG,
      map_mul, thetaOp_mul, add_comm (evalPQR4 G * _)]
    refine congr_arg₂ (· + ·) (mul_comm _ _) ?_
    refine congr_arg (evalPQR4 G * ·) ?_
    fin_cases r <;> dsimp only
    · change evalPQR4 (Dtilde (MvPolynomial.X 0)) = thetaOp (evalPQR4 (MvPolynomial.X 0))
      rw [Dtilde_X0, map_zero, evalPQR4_X, gammaPQR,
        show (1 : PowerSeries ℂ) = PowerSeries.C 1 from (map_one _).symm, thetaOp_C]
    · change evalPQR4 (Dtilde (MvPolynomial.X 1)) = thetaOp (evalPQR4 (MvPolynomial.X 1))
      rw [Dtilde_X1, map_mul, map_sub, map_pow, map_mul, evalPQR4_C_C,
        evalPQR4_X, evalPQR4_X, evalPQR4_X, gammaPQR, gammaPQR, gammaPQR, one_mul,
        thetaOp_PserC, mul_comm]
    · change evalPQR4 (Dtilde (MvPolynomial.X 2)) = thetaOp (evalPQR4 (MvPolynomial.X 2))
      rw [Dtilde_X2, map_mul, map_sub, map_mul, map_mul, evalPQR4_C_C,
        evalPQR4_X, evalPQR4_X, evalPQR4_X, evalPQR4_X, gammaPQR, gammaPQR, gammaPQR, gammaPQR,
        one_mul, thetaOp_QserC, mul_comm]
    · change evalPQR4 (Dtilde (MvPolynomial.X 3)) = thetaOp (evalPQR4 (MvPolynomial.X 3))
      rw [Dtilde_X3, map_mul, map_sub, map_mul, map_pow, evalPQR4_C_C,
        evalPQR4_X, evalPQR4_X, evalPQR4_X, gammaPQR, gammaPQR, gammaPQR,
        thetaOp_RserC, mul_comm]

lemma thetaOp_order_ge (s : PowerSeries ℂ) : s.order ≤ (thetaOp s).order := by
  by_cases hs : s = 0
  · subst hs; rw [show thetaOp (0 : PowerSeries ℂ) = 0 from by ext n; simp [thetaOp]]
  · have hne : s.order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hs
    rw [← ENat.natCast_toNat hne]
    refine PowerSeries.le_order _ _ fun k hk => ?_
    have hklt : (k : ℕ∞) < s.order := by rwa [← ENat.natCast_toNat hne]
    have hc0 : PowerSeries.coeff k s = 0 := PowerSeries.coeff_of_lt_order k hklt
    rw [thetaOp, PowerSeries.coeff_mk, hc0, mul_zero]

theorem evalPQR4_Dtilde_iter_order_ge (G : MvPolynomial (Fin 4) (Polynomial ℂ)) (k : ℕ) :
    (evalPQR4 G).order ≤ (evalPQR4 (Dtilde^[k] G)).order := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', evalPQR4_Dtilde]
    exact le_trans ih (thetaOp_order_ge _)

/-- The discriminant `Δ̃ = X 2 ^ 3 - X 0 * X 3 ^ 2` satisfies `ord_q(Q(q)^3 - R(q)^2) = 1`. -/
theorem evalPQR4_delta_order :
    (evalPQR4 (MvPolynomial.X 2 ^ 3 - MvPolynomial.X 0 * MvPolynomial.X 3 ^ 2)).order = 1 := by
  have hev : evalPQR4 (MvPolynomial.X 2 ^ 3 - MvPolynomial.X 0 * MvPolynomial.X 3 ^ 2) =
      QserC ^ 3 - RserC ^ 2 := by
    rw [map_sub, map_pow, map_mul, map_pow, evalPQR4_X, evalPQR4_X, evalPQR4_X,
      gammaPQR, gammaPQR, gammaPQR, one_mul]
  rw [hev]
  have hQ0 : PowerSeries.coeff 0 QserC = 1 := by simp [QserC, Qser]
  have hQ1 : PowerSeries.coeff 1 QserC = 240 := by simp [QserC, Qser]
  have hR0 : PowerSeries.coeff 0 RserC = 1 := by simp [RserC, Rser]
  have hR1 : PowerSeries.coeff 1 RserC = -504 := by simp [RserC, Rser]
  have hanti0 : Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} := by decide
  have hanti1 : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  have hc0 : PowerSeries.coeff 0 (QserC ^ 3 - RserC ^ 2) = 0 := by
    rw [map_sub, show QserC ^ 3 = QserC * (QserC * QserC) from by ring,
      show RserC ^ 2 = RserC * RserC from by ring]
    simp only [PowerSeries.coeff_mul, hanti0, Finset.sum_singleton, hQ0, hR0]
    norm_num
  have hc1 : PowerSeries.coeff 1 (QserC ^ 3 - RserC ^ 2) = 1728 := by
    rw [map_sub, show QserC ^ 3 = QserC * (QserC * QserC) from by ring,
      show RserC ^ 2 = RserC * RserC from by ring]
    simp only [PowerSeries.coeff_mul, hanti1, Finset.sum_pair (show (0, 1) ≠ (1, 0) by decide),
      hanti0, Finset.sum_singleton, hQ0, hQ1, hR0, hR1]
    norm_num
  have hle : (QserC ^ 3 - RserC ^ 2).order ≤ (1 : ℕ∞) :=
    PowerSeries.order_le 1 (by rw [hc1]; norm_num)
  have hge : (1 : ℕ∞) ≤ (QserC ^ 3 - RserC ^ 2).order :=
    PowerSeries.le_order _ 1 fun k hk => by
      have hk1 : k < 1 := Nat.cast_lt.mp hk
      have hk0 : k = 0 := by omega
      subst hk0; exact hc0
  exact le_antisymm hle hge

end DtildeOrder

end Nesterenko1996.ZeroEst
