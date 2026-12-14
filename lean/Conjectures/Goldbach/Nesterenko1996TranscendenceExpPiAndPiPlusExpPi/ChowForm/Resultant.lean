import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ChowForm.LinearFactors
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Chow Form Resultant `R(𝔭, Q)` and Exact Row-Degree Formula

Over any char-0 PID `R₀`, for an admissible prime `𝔭 ⊂ R₀[X₀, X₁, X₂, X₃]` of dimension `m`
and a homogeneous polynomial `Q ∈ R₀[X₀, X₁, X₂, X₃]` of degree `D`, we establish:
1. Kronecker-Dedekind integrality lemma over an algebraically closed field `Ω`.
2. `chowLead_mul_prod_betaPoint_isIntegral`: for any choice of coordinates `k : (L₁ →ₐ[E₁] Ω) → Fin 4`,
   `algebraMap R₁ Ω (chowLead h𝔭 hdim) * ∏ σ, β_σ(k σ)` is integral over `R₁`.
3. `resultant h𝔭 hdim hQ_hom : R1 R₀ m`, satisfying
   `algebraMap R₁ Ω (resultant ...) = (algebraMap R₁ Ω c_𝔭) ^ D * ∏ σ, Q(β_σ)`.
4. `resultant_ne_zero` (when `Q ∉ 𝔭`).
5. `resultant_isWeightedHomogeneous`: for every row `j : Fin m`, `resultant` is homogeneous of
   degree `chowDeg h𝔭 hdim * D` in row `j`.
-/

namespace Nesterenko1996.ChowForm

universe u

open MvPolynomial

section KroneckerDedekind

/-- One linear factor step of Kronecker-Dedekind: if `p * (X - C α) ∈ Ω[X]` has all coefficients
integral over `R`, then for every `i`, both `p.coeff i` and `p.coeff i * α` are integral over `R`. -/
lemma kronecker_dedekind_linear {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω]
    {p : Polynomial Ω} {α : Ω}
    (h : ∀ k : ℕ, IsIntegral R ((p * (Polynomial.X - Polynomial.C α)).coeff k)) :
    ∀ i : ℕ, IsIntegral R (p.coeff i) ∧ IsIntegral R (p.coeff i * α) := by
  classical
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hp0 : p = 0
    · intro i; subst hp0; simp [isIntegral_zero]
    set a : Ω := p.leadingCoeff
    set hpoly : Polynomial Ω := p * (Polynomial.X - Polynomial.C α)
    have hXsub_mon : (Polynomial.X - Polynomial.C α : Polynomial Ω).Monic :=
      Polynomial.monic_X_sub_C α
    have hXsub_ne : (Polynomial.X - Polynomial.C α : Polynomial Ω) ≠ 0 := hXsub_mon.ne_zero
    have hXsub_deg : (Polynomial.X - Polynomial.C α : Polynomial Ω).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C α
    have hh_deg : hpoly.natDegree = n + 1 := by
      rw [show hpoly = p * (Polynomial.X - Polynomial.C α) from rfl,
        Polynomial.natDegree_mul hp0 hXsub_ne, hn, hXsub_deg]
    have hh_lead : hpoly.coeff (n + 1) = a := by
      rw [← hh_deg, ← Polynomial.leadingCoeff,
        show hpoly = p * (Polynomial.X - Polynomial.C α) from rfl,
        Polynomial.leadingCoeff_mul, hXsub_mon.leadingCoeff, mul_one]
    have ha_int : IsIntegral R a := by
      rw [← hh_lead]; exact h (n + 1)
    -- Show `a * α` is integral over `integralClosure R Ω`, hence over `R`
    have hh_root : hpoly.eval α = 0 := by
      rw [show hpoly = p * (Polynomial.X - Polynomial.C α) from rfl,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_self, mul_zero]
    let I := integralClosure R Ω
    let pMonic : Polynomial I :=
      Polynomial.X ^ (n + 1) + ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (⟨hpoly.coeff k * a ^ (n - k),
          IsIntegral.mul (h k) (IsIntegral.pow ha_int _)⟩ : I) * Polynomial.X ^ k
    have hpMonic_monic : pMonic.Monic := by
      have hsum_deg : (∑ k ∈ Finset.range (n + 1),
          Polynomial.C (⟨hpoly.coeff k * a ^ (n - k),
            IsIntegral.mul (h k) (IsIntegral.pow ha_int _)⟩ : I) * Polynomial.X ^ k).degree <
          (Polynomial.X ^ (n + 1) : Polynomial I).degree := by
        rw [Polynomial.degree_X_pow]
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (n + 1))).mpr fun k hk => ?_
        exact (Polynomial.degree_C_mul_X_pow_le k _).trans_lt
          (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
      exact (Polynomial.monic_X_pow (n + 1)).add_of_left hsum_deg
    have hpMonic_root : Polynomial.aeval (a * α) pMonic = 0 := by
      have hcalc : Polynomial.aeval (a * α) pMonic = a ^ n * hpoly.eval α := by
        dsimp only [pMonic]
        rw [map_add, map_pow, Polynomial.aeval_X, map_sum]
        conv_rhs => rw [hpoly.as_sum_range_C_mul_X_pow, hh_deg, Finset.sum_range_succ,
          Polynomial.eval_add, show Polynomial.eval α (∑ x ∈ Finset.range (n + 1),
            Polynomial.C (hpoly.coeff x) * Polynomial.X ^ x) =
            ∑ x ∈ Finset.range (n + 1), Polynomial.eval α (Polynomial.C (hpoly.coeff x) * Polynomial.X ^ x) from
            map_sum (Polynomial.evalRingHom α) _ _,
          Polynomial.eval_mul, Polynomial.eval_C, hh_lead, Polynomial.eval_pow, Polynomial.eval_X, mul_add]
        rw [add_comm]
        refine congr_arg₂ (· + ·) ?_ ?_
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hklt : k < n + 1 := Finset.mem_range.mp hk
          rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            mul_pow]
          change hpoly.coeff k * a ^ (n - k) * (a ^ k * α ^ k) =
            a ^ n * (hpoly.coeff k * α ^ k)
          have hexp : n - k + k = n := Nat.sub_add_cancel (by omega)
          calc hpoly.coeff k * a ^ (n - k) * (a ^ k * α ^ k)
              = hpoly.coeff k * (a ^ (n - k) * a ^ k) * α ^ k := by ring
            _ = hpoly.coeff k * a ^ n * α ^ k := by rw [← pow_add, hexp]
            _ = a ^ n * (hpoly.coeff k * α ^ k) := by ring
        · rw [mul_pow, ← mul_assoc, ← pow_succ]
      rw [hcalc, hh_root, mul_zero]
    have haα_int : IsIntegral R (a * α) :=
      isIntegral_trans (R := R) (A := I) (a * α) ⟨pMonic, hpMonic_monic, hpMonic_root⟩
    -- If `n = 0`, `p = C a` and we are done!
    by_cases hn0 : n = 0
    · have hpC : p = Polynomial.C a := by
        have h1 := Polynomial.eq_C_of_natDegree_eq_zero (hn.trans hn0)
        have ha_eq : p.coeff 0 = a := by rw [← hn0, ← hn]; rfl
        rwa [ha_eq] at h1
      intro i
      rw [hpC, Polynomial.coeff_C]
      split_ifs
      · exact ⟨ha_int, haα_int⟩
      · simp [isIntegral_zero]
    -- Otherwise subtract `C a * X ^ n` and recurse on `p' = p.eraseLead`!
    set p' : Polynomial Ω := p.eraseLead
    have hp_decomp : p = p' + Polynomial.C a * Polynomial.X ^ n := by
      have h1 := Polynomial.eraseLead_add_C_mul_X_pow p
      rw [hn] at h1
      exact h1.symm
    have hp'_mul : p' * (Polynomial.X - Polynomial.C α) =
        hpoly - Polynomial.C a * Polynomial.X ^ (n + 1) +
          Polynomial.C (a * α) * Polynomial.X ^ n := by
      have hmul : hpoly = p' * (Polynomial.X - Polynomial.C α) +
          Polynomial.C a * Polynomial.X ^ n * (Polynomial.X - Polynomial.C α) := by
        rw [show hpoly = p * (Polynomial.X - Polynomial.C α) from rfl, hp_decomp, add_mul]
      have hterm : Polynomial.C a * Polynomial.X ^ n * (Polynomial.X - Polynomial.C α) =
          Polynomial.C a * Polynomial.X ^ (n + 1) - Polynomial.C (a * α) * Polynomial.X ^ n := by
        rw [mul_sub, map_mul, pow_succ]
        ring
      rw [hterm] at hmul
      linear_combination -hmul
    have hp'_int : ∀ k : ℕ, IsIntegral R ((p' * (Polynomial.X - Polynomial.C α)).coeff k) := by
      intro k
      rw [hp'_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
      refine IsIntegral.add (IsIntegral.sub (h k) ?_) ?_
      · split_ifs
        · exact ha_int
        · exact isIntegral_zero
      · split_ifs
        · exact haα_int
        · exact isIntegral_zero
    have hp'_lt : p'.natDegree < n := by
      have hle := Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero p
      rcases hle with hlt | heq
      · rwa [hn] at hlt
      · rw [show p' = 0 from heq, Polynomial.natDegree_zero]
        exact Nat.pos_of_ne_zero hn0
    have hrec := ih p'.natDegree hp'_lt hp'_int rfl
    intro i
    by_cases hin : i = n
    · have hci : p.coeff i = a := by rw [hin, ← hn]; rfl
      rw [hci]
      exact ⟨ha_int, haα_int⟩
    · have hci : p.coeff i = p'.coeff i := by
        rw [hp_decomp, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
          ite_eq_right_iff.mpr fun h0 => (hin h0).elim, add_zero]
      rw [hci]
      exact hrec i

/-- Two-factor Kronecker-Dedekind lemma over an algebraically closed field `Ω`: if every coefficient
of `p * q` is integral over `R`, then every pairwise product `p.coeff i * q.coeff j` is integral
over `R`. -/
lemma kronecker_dedekind_mul {R Ω : Type*} [CommRing R] [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    {p q : Polynomial Ω}
    (h : ∀ k : ℕ, IsIntegral R ((p * q).coeff k)) :
    ∀ i j : ℕ, IsIntegral R (p.coeff i * q.coeff j) := by
  induction hn : q.natDegree generalizing p q with
  | zero =>
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
    intro i j
    by_cases hj : j = 0
    · subst hj
      have h1 := h i
      rw [hqC, Polynomial.coeff_mul_C] at h1
      exact h1
    · have h0 : q.coeff j = 0 := by rw [hqC, Polynomial.coeff_C]; simp [hj]
      rw [h0, mul_zero]
      exact isIntegral_zero
  | succ n ih =>
    have hq_deg : q.degree ≠ 0 := by
      intro h0
      have hnd : q.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root q hq_deg
    have hdvd : Polynomial.X - Polynomial.C α ∣ q := Polynomial.dvd_iff_isRoot.mpr hα
    obtain ⟨q₁, hq₁⟩ := hdvd
    have hq₁_ne : q₁ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq₁
      rw [hq₁, Polynomial.natDegree_zero] at hn
      omega
    have hq₁_deg : q₁.natDegree = n := by
      have h1 := congr_arg Polynomial.natDegree hq₁
      rw [hn, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C α).ne_zero hq₁_ne,
        Polynomial.natDegree_X_sub_C] at h1
      omega
    have hlin : ∀ k : ℕ, IsIntegral R (((p * q₁) * (Polynomial.X - Polynomial.C α)).coeff k) := by
      intro k
      have heq : (p * q₁) * (Polynomial.X - Polynomial.C α) = p * q := by
        rw [hq₁]; ring
      rw [heq]
      exact h k
    have hstep := kronecker_dedekind_linear hlin
    have h1 : ∀ k : ℕ, IsIntegral R ((p * q₁).coeff k) := fun k => (hstep k).1
    have h2 : ∀ k : ℕ, IsIntegral R (((p * Polynomial.C α) * q₁).coeff k) := by
      intro k
      have heq : ((p * Polynomial.C α) * q₁).coeff k = (p * q₁).coeff k * α := by
        rw [show (p * Polynomial.C α) * q₁ = (p * q₁) * Polynomial.C α by ring,
          Polynomial.coeff_mul_C]
      rw [heq]
      exact (hstep k).2
    have ih1 := ih h1 hq₁_deg
    have ih2 := ih h2 hq₁_deg
    intro i j
    have hqj : q.coeff j = (if j = 0 then 0 else q₁.coeff (j - 1)) - α * q₁.coeff j := by
      rw [hq₁, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases j with
      | zero => simp
      | succ j' => simp
    rw [hqj, mul_sub]
    refine IsIntegral.sub ?_ ?_
    · cases j with
      | zero => simp [isIntegral_zero]
      | succ j' => simpa using ih1 i j'
    · have hEq : p.coeff i * (α * q₁.coeff j) = (p * Polynomial.C α).coeff i * q₁.coeff j := by
        rw [Polynomial.coeff_mul_C]; ring
      rw [hEq]
      exact ih2 i j

/-- Multi-factor Kronecker-Dedekind lemma over an algebraically closed field `Ω`. -/
lemma kronecker_dedekind_prod {R Ω ι : Type*} [CommRing R] [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (s : Finset ι) (c : Ω) (f : ι → Polynomial Ω)
    (h : ∀ k : ℕ, IsIntegral R ((Polynomial.C c * ∏ σ ∈ s, f σ).coeff k))
    (idx : ι → ℕ) :
    IsIntegral R (c * ∏ σ ∈ s, (f σ).coeff (idx σ)) := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty =>
    simpa [Polynomial.coeff_C] using h 0
  | @insert a s has ih =>
    have hmul : ∀ k : ℕ, IsIntegral R (((Polynomial.C c * ∏ σ ∈ s, f σ) * f a).coeff k) := by
      intro k
      have heq : (Polynomial.C c * ∏ σ ∈ s, f σ) * f a =
          Polynomial.C c * ∏ σ ∈ insert a s, f σ := by
        rw [Finset.prod_insert has]; ring
      rw [heq]
      exact h k
    have hstep := kronecker_dedekind_mul hmul
    have hcoeff : ∀ k : ℕ, IsIntegral R ((Polynomial.C (c * (f a).coeff (idx a)) * ∏ σ ∈ s, f σ).coeff k) := by
      intro k
      have heq : (Polynomial.C (c * (f a).coeff (idx a)) * ∏ σ ∈ s, f σ).coeff k =
          (Polynomial.C c * ∏ σ ∈ s, f σ).coeff k * (f a).coeff (idx a) := by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
        ring
      rw [heq]
      exact hstep k (idx a)
    have hrec := ih (c * (f a).coeff (idx a)) hcoeff
    rw [Finset.prod_insert has]
    simpa [mul_assoc] using hrec

end KroneckerDedekind

section ResultantDef

variable {R₀ : Type u} [CommRing R₀] [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀]

/-- `R1 R₀ m = MvPolynomial (Fin m × Fin 4) R₀` is integrally closed (being a UFD). -/
instance instIsIntegrallyClosedR1 (m : ℕ) : IsIntegrallyClosed (R1 R₀ m) :=
  UniqueFactorizationMonoid.instIsIntegrallyClosed

/-- Key integrality consequence of Kronecker-Dedekind + `chowForm_splits`: for ANY choice of
coordinates `k : (L₁ →ₐ[E₁] Ω) → Fin 4`, the product `c_𝔭 * ∏_σ β_σ(k σ)` is integral over `R₁`. -/
theorem chowLead_mul_prod_betaPoint_isIntegral
    {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m)
    (k : (letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra;
      L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m) → Fin 4) :
    haveI : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
    letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
    haveI : FiniteDimensional (E1 R₀ m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
    IsIntegral (R1 R₀ m)
      (algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔭 hdim) *
        ∏ σ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m), betaPoint h𝔭 hdim σ (k σ)) := by
  classical
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have : FiniteDimensional (E1 R₀ m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
  -- Map `X r ↦ Polynomial.X ^ r.val` from `MvPolynomial (Fin 4) Ω` to `Polynomial Ω`
  let toUniΩ : MvPolynomial (Fin 4) (Omega R₀ m) →+* Polynomial (Omega R₀ m) :=
    MvPolynomial.eval₂Hom Polynomial.C (fun r : Fin 4 => Polynomial.X ^ r.val)
  let toUniR1 : MvPolynomial (Fin (m + 1) × Fin 4) R₀ →ₐ[R₀] Polynomial (R1 R₀ m) :=
    MvPolynomial.aeval fun p : Fin (m + 1) × Fin 4 =>
      Fin.lastCases (Polynomial.X ^ p.2.val) (fun j => Polynomial.C (MvPolynomial.X (j, p.2))) p.1
  have hcompat : (Polynomial.mapRingHom (algebraMap (R1 R₀ m) (Omega R₀ m))).comp toUniR1.toRingHom =
      toUniΩ.comp (evalRowsLtOmega R₀ m).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalRowsLtOmega_C, Polynomial.coe_mapRingHom]
      dsimp only [toUniR1, toUniΩ]
      rw [MvPolynomial.aeval_C, MvPolynomial.eval₂Hom_C,
        IsScalarTower.algebraMap_apply R₀ (R1 R₀ m) (Polynomial (R1 R₀ m)),
        Polynomial.algebraMap_eq, Polynomial.map_C,
        ← IsScalarTower.algebraMap_apply R₀ (R1 R₀ m) (Omega R₀ m)]
    · intro p
      rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.coe_mapRingHom]
      rcases p with ⟨j, r⟩
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [evalRowsLtOmega_X_last]
        dsimp only [toUniR1, toUniΩ]
        rw [MvPolynomial.aeval_X, Fin.lastCases_last, MvPolynomial.eval₂Hom_X',
          Polynomial.map_pow, Polynomial.map_X]
      · rw [evalRowsLtOmega_X_castSucc]
        dsimp only [toUniR1, toUniΩ]
        rw [MvPolynomial.aeval_X, Fin.lastCases_castSucc, Polynomial.map_C, MvPolynomial.eval₂Hom_C]
  set f : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m) → Polynomial (Omega R₀ m) := fun σ =>
    ∑ r : Fin 4, Polynomial.C (betaPoint h𝔭 hdim σ r) * Polynomial.X ^ r.val
  have hf_img : toUniΩ (evalRowsLtOmega R₀ m (chowForm h𝔭 hdim)) =
      Polynomial.C (algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔭 hdim)) *
        ∏ σ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m), f σ := by
    rw [chowForm_splits h𝔭 hdim, map_mul]
    dsimp only [toUniΩ]
    rw [MvPolynomial.eval₂Hom_C, splitProd, map_prod]
    refine congr_arg (Polynomial.C (algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔭 hdim)) * ·)
      (Finset.prod_congr rfl fun σ _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, mul_comm]
  have hint_coeffs : ∀ n : ℕ, IsIntegral (R1 R₀ m)
      ((Polynomial.C (algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔭 hdim)) *
        ∏ σ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m), f σ).coeff n) := by
    intro n
    rw [← hf_img]
    have h1 := RingHom.congr_fun hcompat (chowForm h𝔭 hdim)
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.coe_mapRingHom] at h1
    rw [← h1, Polynomial.coeff_map]
    exact isIntegral_algebraMap
  have hprod := kronecker_dedekind_prod (R := R1 R₀ m) (Ω := Omega R₀ m) Finset.univ
    (algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔭 hdim)) f hint_coeffs (fun σ => (k σ).val)
  have hf_coeff : ∀ σ, (f σ).coeff (k σ).val = betaPoint h𝔭 hdim σ (k σ) := by
    intro σ
    change (Polynomial.lcoeff (Omega R₀ m) (k σ).val) (f σ) = _
    dsimp only [f]
    rw [map_sum, Finset.sum_eq_single (k σ)]
    · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      simp
    · intro r _ hne
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      have hne' : (k σ).val ≠ r.val := fun h0 => hne (Fin.ext h0.symm)
      exact ite_eq_right_iff.mpr fun h0 => (hne' h0).elim
    · intro hnot; exact (hnot (Finset.mem_univ (k σ))).elim
  simpa [hf_coeff] using hprod

/-- Expand a monomial `∏ k : Fin 4, x k ^ e k` of total degree `D` into a `Fin D`-indexed product. -/
private lemma exists_fin_coords_of_deg {e : Fin 4 →₀ ℕ} {D : ℕ}
    (he : ∑ k : Fin 4, e k = D) :
    ∃ coords : Fin D → Fin 4, ∀ {A : Type*} [CommMonoid A] (x : Fin 4 → A),
      ∏ k : Fin 4, x k ^ e k = ∏ r : Fin D, x (coords r) := by
  let a0 := e 0
  let a1 := e 1
  let a2 := e 2
  have hsum : a0 + a1 + a2 + e 3 = D := by
    simpa [a0, a1, a2, Fin.sum_univ_four, add_assoc] using he
  let coords : Fin D → Fin 4 := fun r =>
    if r.val < a0 then 0
    else if r.val < a0 + a1 then 1
    else if r.val < a0 + a1 + a2 then 2
    else 3
  refine ⟨coords, fun {A} _ x => ?_⟩
  have hprod_range : ∀ (n : ℕ) (f : ℕ → A),
      (∏ r : Fin n, f r.val) = ∏ r ∈ Finset.range n, f r := fun n f =>
    (Fin.prod_univ_eq_prod_range f n)
  let g : ℕ → A := fun r =>
    if r < a0 then x 0
    else if r < a0 + a1 then x 1
    else if r < a0 + a1 + a2 then x 2
    else x 3
  have hcoords_eq : (∏ r : Fin D, x (coords r)) = ∏ r ∈ Finset.range D, g r := by
    rw [← hprod_range D g]
    refine Finset.prod_congr rfl fun r _ => ?_
    dsimp only [coords, g]
    split_ifs <;> rfl
  rw [hcoords_eq, ← hsum, Fin.prod_univ_four]
  have hsplit : ∀ (p q : ℕ), ∏ r ∈ Finset.range (p + q), g r =
      (∏ r ∈ Finset.range p, g r) * ∏ r ∈ Finset.range q, g (p + r) := fun p q =>
    Finset.prod_range_add g p q
  rw [hsplit (a0 + a1 + a2) (e 3), hsplit (a0 + a1) a2, hsplit a0 a1]
  have h0 : ∏ r ∈ Finset.range a0, g r = x 0 ^ a0 := by
    calc ∏ r ∈ Finset.range a0, g r = ∏ _r ∈ Finset.range a0, x 0 := by
          refine Finset.prod_congr rfl fun r hr => ?_
          have hlt : r < a0 := Finset.mem_range.mp hr
          simp [g, hlt]
      _ = x 0 ^ a0 := by simp
  have h1 : ∏ r ∈ Finset.range a1, g (a0 + r) = x 1 ^ a1 := by
    calc ∏ r ∈ Finset.range a1, g (a0 + r) = ∏ _r ∈ Finset.range a1, x 1 := by
          refine Finset.prod_congr rfl fun r hr => ?_
          have hlt : r < a1 := Finset.mem_range.mp hr
          have hge : ¬ a0 + r < a0 := by omega
          have hlt1 : a0 + r < a0 + a1 := by omega
          simp [g, hge, hlt1]
      _ = x 1 ^ a1 := by simp
  have h2 : ∏ r ∈ Finset.range a2, g (a0 + a1 + r) = x 2 ^ a2 := by
    calc ∏ r ∈ Finset.range a2, g (a0 + a1 + r) = ∏ _r ∈ Finset.range a2, x 2 := by
          refine Finset.prod_congr rfl fun r hr => ?_
          have hlt : r < a2 := Finset.mem_range.mp hr
          have hge0 : ¬ a0 + a1 + r < a0 := by omega
          have hge1 : ¬ a0 + a1 + r < a0 + a1 := by omega
          have hlt2 : a0 + a1 + r < a0 + a1 + a2 := by omega
          simp [g, hge0, hge1, hlt2]
      _ = x 2 ^ a2 := by simp
  have h3 : ∏ r ∈ Finset.range (e 3), g (a0 + a1 + a2 + r) = x 3 ^ e 3 := by
    calc ∏ r ∈ Finset.range (e 3), g (a0 + a1 + a2 + r) = ∏ _r ∈ Finset.range (e 3), x 3 := by
          refine Finset.prod_congr rfl fun r _ => ?_
          have hge0 : ¬ a0 + a1 + a2 + r < a0 := by omega
          have hge1 : ¬ a0 + a1 + a2 + r < a0 + a1 := by omega
          have hge2 : ¬ a0 + a1 + a2 + r < a0 + a1 + a2 := by omega
          simp [g, hge0, hge1, hge2]
      _ = x 3 ^ e 3 := by simp
  rw [h0, h1, h2, h3]

/-- The element `c_𝔭 ^ D * N_{L₁/E₁}(Q(1, ξ))` in `E₁` lies in `R₁`! -/
private lemma exists_resultant {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    {D : ℕ} {Q : MvPolynomial (Fin 4) R₀} (hQ_hom : Q.IsHomogeneous D) :
    haveI : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
    letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
    ∃ R : R1 R₀ m, algebraMap (R1 R₀ m) (E1 R₀ m) R =
      (algebraMap (R1 R₀ m) (E1 R₀ m) (chowLead h𝔭 hdim)) ^ D *
        Algebra.norm (E1 R₀ m)
          (algebraMap (FuncField 𝔭) (L1 𝔭 m)
            (MvPolynomial.eval₂ (algebraMap R₀ (FuncField 𝔭)) (xiProj 𝔭) Q)) := by
  classical
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have : FiniteDimensional (E1 R₀ m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
  have : Algebra.IsSeparable (E1 R₀ m) (L1 𝔭 m) := L1_isSeparable h𝔭 hdim
  set qL1 : L1 𝔭 m := algebraMap (FuncField 𝔭) (L1 𝔭 m)
    (MvPolynomial.eval₂ (algebraMap R₀ (FuncField 𝔭)) (xiProj 𝔭) Q)
  set valE1 : E1 R₀ m :=
    (algebraMap (R1 R₀ m) (E1 R₀ m) (chowLead h𝔭 hdim)) ^ D * Algebra.norm (E1 R₀ m) qL1
  refine IsIntegrallyClosed.algebraMap_eq_of_integral ?_
  -- Pass to `Omega R₀ m` via the injective `R₁`-algebra map `E₁ → Ω`
  have hvalΩ : algebraMap (E1 R₀ m) (Omega R₀ m) valE1 =
      (algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔭 hdim)) ^ D *
        ∏ σ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m),
          MvPolynomial.eval₂ (algebraMap R₀ (Omega R₀ m)) (betaPoint h𝔭 hdim σ) Q := by
    dsimp only [valE1]
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply (R1 R₀ m) (E1 R₀ m) (Omega R₀ m),
      Algebra.norm_eq_prod_embeddings (E1 R₀ m) (Omega R₀ m) qL1]
    refine congr_arg (_ * ·) (Finset.prod_congr rfl fun σ _ => ?_)
    -- Show `σ qL1 = eval₂ (algebraMap R₀ Ω) (betaPoint σ) Q`
    let fL : FuncField 𝔭 →+* Omega R₀ m :=
      σ.toRingHom.comp (algebraMap (FuncField 𝔭) (L1 𝔭 m))
    have hfL_compat : ∀ c : R₀, fL (algebraMap R₀ (FuncField 𝔭) c) = algebraMap R₀ (Omega R₀ m) c := by
      intro c
      have h1 : algebraMap (FuncField 𝔭) (L1 𝔭 m) (algebraMap R₀ (FuncField 𝔭) c) =
          algebraMap (E1 R₀ m) (L1 𝔭 m) (algebraMap (R1 R₀ m) (E1 R₀ m) (MvPolynomial.C c)) := by
        change _ = embE1 h𝔭 hdim (algebraMap (R1 R₀ m) (E1 R₀ m) (MvPolynomial.C c))
        rw [embE1_algebraMap, phiRowsLt, MvPolynomial.aeval_C,
          IsScalarTower.algebraMap_apply (FuncField 𝔭) (S1 𝔭 m) (L1 𝔭 m)]
        rfl
      dsimp only [fL]
      rw [RingHom.comp_apply, h1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, σ.commutes,
        IsScalarTower.algebraMap_apply R₀ (R1 R₀ m) (Omega R₀ m),
        IsScalarTower.algebraMap_apply (R1 R₀ m) (E1 R₀ m) (Omega R₀ m)]
      rfl
    change fL (MvPolynomial.eval₂ (algebraMap R₀ (FuncField 𝔭)) (xiProj 𝔭) Q) = _
    rw [MvPolynomial.hom_eval₂]
    congr 1
    · ext c; exact hfL_compat c
    · ext k; refine Fin.cases ?_ (fun i => ?_) k
      · simp [betaPoint, xiProj]
      · simp [betaPoint, xiProj, fL]
  refine (isIntegral_algHom_iff (IsScalarTower.toAlgHom (R1 R₀ m) (E1 R₀ m) (Omega R₀ m))
    (algebraMap (E1 R₀ m) (Omega R₀ m)).injective).mp ?_
  change IsIntegral (R1 R₀ m) (algebraMap (E1 R₀ m) (Omega R₀ m) valE1)
  rw [hvalΩ]
  -- Expand each `eval₂ (betaPoint σ) Q` as a sum over `Q.support`, then expand the product over `σ`!
  have hQ_eval : ∀ σ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m),
      MvPolynomial.eval₂ (algebraMap R₀ (Omega R₀ m)) (betaPoint h𝔭 hdim σ) Q =
        ∑ e ∈ Q.support, algebraMap R₀ (Omega R₀ m) (Q.coeff e) *
          ∏ k : Fin 4, betaPoint h𝔭 hdim σ k ^ e k := fun σ =>
    MvPolynomial.eval₂_eq' (algebraMap R₀ (Omega R₀ m)) (betaPoint h𝔭 hdim σ) Q
  simp_rw [hQ_eval]
  rw [Finset.prod_sum, Finset.mul_sum]
  refine IsIntegral.sum _ fun E hE => ?_
  have hE_mem : ∀ σ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m), E σ (Finset.mem_univ σ) ∈ Q.support := fun σ =>
    Finset.mem_pi.mp hE σ (Finset.mem_univ σ)
  let eOf : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m) → (Fin 4 →₀ ℕ) := fun σ => E σ (Finset.mem_univ σ)
  have hcoords : ∀ σ, ∃ coords : Fin D → Fin 4,
      ∏ k : Fin 4, betaPoint h𝔭 hdim σ k ^ eOf σ k =
        ∏ r : Fin D, betaPoint h𝔭 hdim σ (coords r) := by
    intro σ
    have hdeg : ∑ k : Fin 4, eOf σ k = D := by
      have h1 := hQ_hom (Finsupp.mem_support_iff.mp (hE_mem σ))
      have h2 : Finsupp.weight (fun _ : Fin 4 => (1 : ℕ)) (eOf σ) = ∑ k : Fin 4, eOf σ k := by
        rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp)]
        simp
      exact h2.symm.trans h1
    obtain ⟨coords, hc⟩ := exists_fin_coords_of_deg hdeg
    exact ⟨coords, hc (betaPoint h𝔭 hdim σ)⟩
  let cOf : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m) → Fin D → Fin 4 := fun σ =>
    Classical.choose (hcoords σ)
  have hcOf_spec : ∀ σ, ∏ k : Fin 4, betaPoint h𝔭 hdim σ k ^ eOf σ k =
      ∏ r : Fin D, betaPoint h𝔭 hdim σ (cOf σ r) := fun σ =>
    Classical.choose_spec (hcoords σ)
  have hrewrite :
      (algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔭 hdim)) ^ D *
        ∏ σ ∈ Finset.univ.attach,
          algebraMap R₀ (Omega R₀ m) (Q.coeff (E σ.1 σ.2)) *
            ∏ k : Fin 4, betaPoint h𝔭 hdim σ.1 k ^ E σ.1 σ.2 k =
      (∏ σ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m), algebraMap R₀ (Omega R₀ m) (Q.coeff (eOf σ))) *
        ∏ r : Fin D,
          (algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔭 hdim) *
            ∏ σ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m), betaPoint h𝔭 hdim σ (cOf σ r)) := by
    rw [Finset.prod_mul_distrib]
    have h1 : (∏ σ ∈ Finset.univ.attach, algebraMap R₀ (Omega R₀ m) (Q.coeff (E σ.1 σ.2))) =
        ∏ σ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m), algebraMap R₀ (Omega R₀ m) (Q.coeff (eOf σ)) :=
      Finset.prod_attach Finset.univ (fun σ => algebraMap R₀ (Omega R₀ m) (Q.coeff (eOf σ)))
    have h2 : (∏ σ ∈ Finset.univ.attach, ∏ k : Fin 4, betaPoint h𝔭 hdim σ.1 k ^ E σ.1 σ.2 k) =
        ∏ σ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m), ∏ r : Fin D, betaPoint h𝔭 hdim σ (cOf σ r) := by
      rw [Finset.prod_attach Finset.univ (fun σ => ∏ k : Fin 4, betaPoint h𝔭 hdim σ k ^ eOf σ k)]
      exact Finset.prod_congr rfl fun σ _ => hcOf_spec σ
    rw [h1, h2, Finset.prod_comm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    ring
  rw [hrewrite]
  refine IsIntegral.mul ?_ ?_
  · refine IsIntegral.prod _ fun σ _ => ?_
    rw [IsScalarTower.algebraMap_apply R₀ (R1 R₀ m) (Omega R₀ m)]
    exact isIntegral_algebraMap
  · refine IsIntegral.prod _ fun r _ => ?_
    exact chowLead_mul_prod_betaPoint_isIntegral h𝔭 hdim (fun σ => cOf σ r)

/-- The Chow resultant `R(𝔭, Q) ∈ R1 R₀ m` of an admissible prime `𝔭` of dimension `m` with a
homogeneous polynomial `Q` of degree `D`. -/
noncomputable def resultant {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    {D : ℕ} {Q : MvPolynomial (Fin 4) R₀} (hQ_hom : Q.IsHomogeneous D) : R1 R₀ m :=
  Classical.choose (exists_resultant h𝔭 hdim hQ_hom)

lemma resultant_algebraMap_E1 {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    {D : ℕ} {Q : MvPolynomial (Fin 4) R₀} (hQ_hom : Q.IsHomogeneous D) :
    haveI : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
    letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
    algebraMap (R1 R₀ m) (E1 R₀ m) (resultant h𝔭 hdim hQ_hom) =
      (algebraMap (R1 R₀ m) (E1 R₀ m) (chowLead h𝔭 hdim)) ^ D *
        Algebra.norm (E1 R₀ m)
          (algebraMap (FuncField 𝔭) (L1 𝔭 m)
            (MvPolynomial.eval₂ (algebraMap R₀ (FuncField 𝔭)) (xiProj 𝔭) Q)) :=
  Classical.choose_spec (exists_resultant h𝔭 hdim hQ_hom)

/-- Splitting formula for `resultant h𝔭 hdim hQ_hom` in `Ω = AlgebraicClosure E₁`. -/
theorem resultant_algebraMap_Omega {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    {D : ℕ} {Q : MvPolynomial (Fin 4) R₀} (hQ_hom : Q.IsHomogeneous D) :
    haveI : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
    letI : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
    haveI : FiniteDimensional (E1 R₀ m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
    algebraMap (R1 R₀ m) (Omega R₀ m) (resultant h𝔭 hdim hQ_hom) =
      (algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔭 hdim)) ^ D *
        ∏ σ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m),
          MvPolynomial.eval₂ (algebraMap R₀ (Omega R₀ m)) (betaPoint h𝔭 hdim σ) Q := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have : FiniteDimensional (E1 R₀ m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
  have : Algebra.IsSeparable (E1 R₀ m) (L1 𝔭 m) := L1_isSeparable h𝔭 hdim
  rw [IsScalarTower.algebraMap_apply (R1 R₀ m) (E1 R₀ m) (Omega R₀ m),
    resultant_algebraMap_E1 h𝔭 hdim hQ_hom, map_mul, map_pow,
    ← IsScalarTower.algebraMap_apply (R1 R₀ m) (E1 R₀ m) (Omega R₀ m),
    Algebra.norm_eq_prod_embeddings (E1 R₀ m) (Omega R₀ m)]
  refine congr_arg (_ * ·) (Finset.prod_congr rfl fun σ _ => ?_)
  let fL : FuncField 𝔭 →+* Omega R₀ m :=
    σ.toRingHom.comp (algebraMap (FuncField 𝔭) (L1 𝔭 m))
  have hfL_compat : ∀ c : R₀, fL (algebraMap R₀ (FuncField 𝔭) c) = algebraMap R₀ (Omega R₀ m) c := by
    intro c
    have h1 : algebraMap (FuncField 𝔭) (L1 𝔭 m) (algebraMap R₀ (FuncField 𝔭) c) =
        algebraMap (E1 R₀ m) (L1 𝔭 m) (algebraMap (R1 R₀ m) (E1 R₀ m) (MvPolynomial.C c)) := by
      change _ = embE1 h𝔭 hdim (algebraMap (R1 R₀ m) (E1 R₀ m) (MvPolynomial.C c))
      rw [embE1_algebraMap, phiRowsLt, MvPolynomial.aeval_C,
        IsScalarTower.algebraMap_apply (FuncField 𝔭) (S1 𝔭 m) (L1 𝔭 m)]
      rfl
    dsimp only [fL]
    rw [RingHom.comp_apply, h1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, σ.commutes,
      IsScalarTower.algebraMap_apply R₀ (R1 R₀ m) (Omega R₀ m),
      IsScalarTower.algebraMap_apply (R1 R₀ m) (E1 R₀ m) (Omega R₀ m)]
    rfl
  change fL (MvPolynomial.eval₂ (algebraMap R₀ (FuncField 𝔭)) (xiProj 𝔭) Q) = _
  rw [MvPolynomial.hom_eval₂]
  congr 1
  · ext c; exact hfL_compat c
  · ext k; refine Fin.cases ?_ (fun i => ?_) k
    · simp [betaPoint, xiProj]
    · simp [betaPoint, xiProj, fL]

/-- If `Q ∉ 𝔭`, then `resultant h𝔭 hdim hQ_hom ≠ 0`. -/
theorem resultant_ne_zero {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    {D : ℕ} {Q : MvPolynomial (Fin 4) R₀} (hQ_hom : Q.IsHomogeneous D) (hQ : Q ∉ 𝔭) :
    resultant h𝔭 hdim hQ_hom ≠ 0 := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have : FiniteDimensional (E1 R₀ m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
  intro h0
  have hΩ := resultant_algebraMap_Omega h𝔭 hdim hQ_hom
  rw [h0, map_zero] at hΩ
  have hc_ne : algebraMap (R1 R₀ m) (Omega R₀ m) (chowLead h𝔭 hdim) ≠ 0 := by
    intro hc0
    rw [IsScalarTower.algebraMap_apply (R1 R₀ m) (E1 R₀ m) (Omega R₀ m)] at hc0
    have h1 : algebraMap (R1 R₀ m) (E1 R₀ m) (chowLead h𝔭 hdim) = 0 :=
      (algebraMap (E1 R₀ m) (Omega R₀ m)).injective (by rw [hc0, map_zero])
    exact chowLead_ne_zero h𝔭 hdim (IsFractionRing.injective (R1 R₀ m) (E1 R₀ m) (by rw [h1, map_zero]))
  have hprod_ne : (∏ σ : (L1 𝔭 m →ₐ[E1 R₀ m] Omega R₀ m),
      MvPolynomial.eval₂ (algebraMap R₀ (Omega R₀ m)) (betaPoint h𝔭 hdim σ) Q) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun σ _ hσ => ?_
    exact hQ ((eval₂_betaPoint_eq_zero_iff h𝔭 hdim σ hQ_hom).mp hσ)
  exact mul_ne_zero (pow_ne_zero D hc_ne) hprod_ne hΩ.symm

end ResultantDef

section ResultantHomogeneity

variable {R₀ : Type u} [CommRing R₀] [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀]

/-- Row weight function on `Fin m × Fin 4` picking out row `j : Fin m`. -/
def rowWeightLt {m : ℕ} (j : Fin m) (p : Fin m × Fin 4) : ℕ :=
  if p.1 = j then 1 else 0

/-- Scaling row `j` by `2` on `R1 R₀ m`. -/
private noncomputable def scaleRow2Lt (R₀ : Type u) [CommRing R₀] {m : ℕ} (j : Fin m) :
    R1 R₀ m →ₐ[R₀] R1 R₀ m :=
  MvPolynomial.aeval fun p : Fin m × Fin 4 =>
    if p.1 = j then (2 : R1 R₀ m) * MvPolynomial.X p else MvPolynomial.X p

omit [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀] in
private lemma scaleRow2Lt_monomial {m : ℕ} (j : Fin m) (e : (Fin m × Fin 4) →₀ ℕ) (c : R₀) :
    scaleRow2Lt R₀ j (MvPolynomial.monomial e c) =
      MvPolynomial.monomial e ((2 : R₀) ^ Finsupp.weight (rowWeightLt j) e * c) := by
  rw [MvPolynomial.monomial_eq, map_mul, scaleRow2Lt, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod]
  have hprod : ∏ p ∈ e.support,
      (MvPolynomial.aeval (R := R₀) (fun q : Fin m × Fin 4 =>
        if q.1 = j then (2 : R1 R₀ m) * MvPolynomial.X q else MvPolynomial.X q))
        (MvPolynomial.X p ^ e p) =
      MvPolynomial.C ((2 : R₀) ^ Finsupp.weight (rowWeightLt j) e) *
        ∏ p ∈ e.support, MvPolynomial.X p ^ e p := by
    have hsum : Finsupp.weight (rowWeightLt j) e = ∑ p ∈ e.support, e p * rowWeightLt j p := by
      simp [Finsupp.weight_apply, Finsupp.sum]
    rw [hsum, ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [map_pow, MvPolynomial.aeval_X]
    unfold rowWeightLt
    split_ifs with h
    · rw [mul_pow, mul_one, map_pow, map_ofNat]
    · simp
  rw [hprod, MvPolynomial.monomial_eq, map_mul, Finsupp.prod]
  ring

omit [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀] in
private lemma scaleRow2Lt_coeff {m : ℕ} (j : Fin m) (g : R1 R₀ m) (e : (Fin m × Fin 4) →₀ ℕ) :
    (scaleRow2Lt R₀ j g).coeff e = (2 : R₀) ^ Finsupp.weight (rowWeightLt j) e * g.coeff e := by
  conv_lhs => rw [g.as_sum, map_sum]
  change (MvPolynomial.lcoeff R₀ e) (∑ u ∈ g.support, scaleRow2Lt R₀ j (MvPolynomial.monomial u (g.coeff u))) = _
  rw [map_sum]
  by_cases he : e ∈ g.support
  · rw [Finset.sum_eq_single e]
    · rw [MvPolynomial.lcoeff_apply, scaleRow2Lt_monomial, MvPolynomial.coeff_monomial]
      simp
    · intro u _ hne
      rw [MvPolynomial.lcoeff_apply, scaleRow2Lt_monomial, MvPolynomial.coeff_monomial]
      exact ite_eq_right_iff.mpr fun h0 => (hne h0).elim
    · intro hnot; exact (hnot he).elim
  · rw [Finset.sum_eq_zero]
    · rw [Finsupp.notMem_support_iff.mp he, mul_zero]
    · intro u hu
      have hne : u ≠ e := fun h0 => he (h0 ▸ hu)
      rw [MvPolynomial.lcoeff_apply, scaleRow2Lt_monomial, MvPolynomial.coeff_monomial]
      exact ite_eq_right_iff.mpr fun h0 => (hne h0).elim

/-- `chowLead` is homogeneous of degree `chowDeg` in every row `j : Fin m`. -/
lemma chowLead_isWeightedHomogeneous {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) (j : Fin m) :
    (chowLead h𝔭 hdim).IsWeightedHomogeneous (rowWeightLt j) (chowDeg h𝔭 hdim) := by
  classical
  have hF := chowForm_isWeightedHomogeneous h𝔭 hdim j.castSucc
  rw [chowLead, (chowForm h𝔭 hdim).as_sum, map_sum]
  refine (MvPolynomial.weightedHomogeneousSubmodule R₀ (rowWeightLt j) (chowDeg h𝔭 hdim)).sum_mem
    fun e he => ?_
  have hed : Finsupp.weight (rowWeight j.castSucc) e = chowDeg h𝔭 hdim :=
    hF (Finsupp.mem_support_iff.mp he)
  rw [MvPolynomial.monomial_eq, map_mul, evalLastAtE0, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod]
  have hprod : (∏ p ∈ e.support,
      evalLastAtE0 R₀ m (MvPolynomial.X p ^ e p)).IsWeightedHomogeneous
      (rowWeightLt j) (Finsupp.weight (rowWeight j.castSucc) e) := by
    have hsum : Finsupp.weight (rowWeight j.castSucc) e =
        ∑ p ∈ e.support, e p * rowWeight j.castSucc p := by
      simp [Finsupp.weight_apply, Finsupp.sum]
    rw [hsum]
    have haux : ∀ s : Finset (Fin (m + 1) × Fin 4),
        (∏ p ∈ s, evalLastAtE0 R₀ m (MvPolynomial.X p ^ e p)).IsWeightedHomogeneous
          (rowWeightLt j) (∑ p ∈ s, e p * rowWeight j.castSucc p) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isWeightedHomogeneous_one R₀ (rowWeightLt j)
      | @insert p s hps ih =>
        rw [Finset.prod_insert hps, Finset.sum_insert hps]
        have hp : (evalLastAtE0 R₀ m (MvPolynomial.X p ^ e p)).IsWeightedHomogeneous
            (rowWeightLt j) (e p * rowWeight j.castSucc p) := by
          rw [map_pow, evalLastAtE0, MvPolynomial.aeval_X]
          rcases p with ⟨j', k⟩
          by_cases hj' : j' = Fin.last m
          · subst hj'
            have hne : Fin.last m ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
            simp only [Fin.lastCases_last, rowWeight, hne, ↓reduceIte, mul_zero]
            rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
            · simp [MvPolynomial.isWeightedHomogeneous_one]
            · by_cases he0 : e (Fin.last m, i.succ) = 0
              · simp [he0, MvPolynomial.isWeightedHomogeneous_one]
              · simp [zero_pow he0, MvPolynomial.isWeightedHomogeneous_zero]
          · obtain ⟨j'', rfl⟩ := Fin.exists_castSucc_eq.mpr hj'
            simp only [Fin.lastCases_castSucc]
            have hwt : rowWeight j.castSucc (j''.castSucc, k) = rowWeightLt j (j'', k) := by
              unfold rowWeight rowWeightLt
              by_cases h : j'' = j
              · subst h; simp
              · have h' : j''.castSucc ≠ j.castSucc := fun h0 => h (Fin.castSucc_injective m h0)
                simp [h, h']
            rw [hwt]
            simpa [smul_eq_mul] using
              (MvPolynomial.isWeightedHomogeneous_X R₀ (rowWeightLt j) (j'', k)).pow (e (j''.castSucc, k))
        exact hp.mul ih
    exact haux e.support
  have hmul := (MvPolynomial.isWeightedHomogeneous_C (rowWeightLt j) ((chowForm h𝔭 hdim).coeff e)).mul hprod
  rw [zero_add, hed] at hmul
  exact hmul

set_option maxHeartbeats 400000 in
/-- Row-degree Bézout theorem: `resultant h𝔭 hdim hQ_hom` is homogeneous of exact degree
`chowDeg h𝔭 hdim * D` in every row `j : Fin m`! -/
theorem resultant_isWeightedHomogeneous {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    {D : ℕ} {Q : MvPolynomial (Fin 4) R₀} (hQ_hom : Q.IsHomogeneous D) (j : Fin m) :
    (resultant h𝔭 hdim hQ_hom).IsWeightedHomogeneous (rowWeightLt j) (chowDeg h𝔭 hdim * D) := by
  classical
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 R₀ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have : FiniteDimensional (E1 R₀ m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
  -- Build scaling-by-2 automorphisms `τE : E1 ≃+* E1` and `τL : L1 ≃+* L1` fixing `FuncField 𝔭`!
  have h2R₀ : (2 : R₀) ≠ 0 := by norm_num
  have h2E1 : (2 : E1 R₀ m) ≠ 0 := by
    have h2eq : algebraMap (R1 R₀ m) (E1 R₀ m) (MvPolynomial.C (2 : R₀)) = (2 : E1 R₀ m) := by
      rw [map_ofNat, map_ofNat]
    rw [← h2eq]
    intro h0
    have h1 : (MvPolynomial.C (2 : R₀) : R1 R₀ m) = MvPolynomial.C (0 : R₀) :=
      IsFractionRing.injective (R1 R₀ m) (E1 R₀ m) (by rw [h0, map_zero, map_zero])
    exact h2R₀ (MvPolynomial.C_injective _ _ h1)
  have h2L1 : (2 : L1 𝔭 m) ≠ 0 := fun h0 => h2E1 ((algebraMap (E1 R₀ m) (L1 𝔭 m)).injective
    (by rw [map_ofNat, h0, map_zero]))
  let sE_fwd : R1 R₀ m →+* E1 R₀ m :=
    (algebraMap (R1 R₀ m) (E1 R₀ m)).comp (scaleRow2Lt R₀ j).toRingHom
  have hsE_fwd_inj : Function.Injective sE_fwd := by
    intro g₁ g₂ h
    have h1 : scaleRow2Lt R₀ j g₁ = scaleRow2Lt R₀ j g₂ :=
      IsFractionRing.injective (R1 R₀ m) (E1 R₀ m) h
    ext e
    have he := congr_arg (fun g : R1 R₀ m => g.coeff e) h1
    rw [scaleRow2Lt_coeff, scaleRow2Lt_coeff] at he
    exact mul_left_cancel₀ (pow_ne_zero _ h2R₀) he
  have hunit_Efwd : ∀ y : nonZeroDivisors (R1 R₀ m), IsUnit (sE_fwd y) := fun y =>
    isUnit_iff_ne_zero.mpr fun h0 =>
      nonZeroDivisors.ne_zero y.2 (hsE_fwd_inj (by rw [h0, map_zero]))
  let τE_fwd : E1 R₀ m →+* E1 R₀ m := IsLocalization.lift (M := nonZeroDivisors (R1 R₀ m)) hunit_Efwd
  -- Inverse map sending row `j` to `2⁻¹ * X p`
  let sE_inv : R1 R₀ m →+* E1 R₀ m :=
    MvPolynomial.eval₂Hom (algebraMap R₀ (E1 R₀ m)) fun p : Fin m × Fin 4 =>
      if p.1 = j then (2 : E1 R₀ m)⁻¹ * algebraMap (R1 R₀ m) (E1 R₀ m) (MvPolynomial.X p)
      else algebraMap (R1 R₀ m) (E1 R₀ m) (MvPolynomial.X p)
  have hE_lr : ∀ g : R1 R₀ m, τE_fwd (sE_inv g) = algebraMap (R1 R₀ m) (E1 R₀ m) g := by
    intro g
    have hcomp : τE_fwd.comp sE_inv = algebraMap (R1 R₀ m) (E1 R₀ m) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [RingHom.comp_apply]
        dsimp only [sE_inv]
        rw [MvPolynomial.eval₂Hom_C, IsScalarTower.algebraMap_apply R₀ (R1 R₀ m) (E1 R₀ m),
          IsLocalization.lift_eq hunit_Efwd]
        dsimp only [sE_fwd]
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, scaleRow2Lt,
          MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      · intro p
        rw [RingHom.comp_apply]
        dsimp only [sE_inv]
        rw [MvPolynomial.eval₂Hom_X']
        split_ifs with h
        · rw [map_mul, map_inv₀, map_ofNat, IsLocalization.lift_eq hunit_Efwd]
          dsimp only [sE_fwd]
          rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, scaleRow2Lt,
            MvPolynomial.aeval_X, ite_eq_left_iff.mpr fun h0 => (h0 h).elim, map_mul, map_ofNat,
            ← mul_assoc, inv_mul_cancel₀ h2E1, one_mul]
        · rw [IsLocalization.lift_eq hunit_Efwd]
          dsimp only [sE_fwd]
          rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, scaleRow2Lt,
            MvPolynomial.aeval_X, ite_eq_right_iff.mpr fun h0 => (h h0).elim]
    exact RingHom.congr_fun hcomp g
  have hunit_Einv : ∀ y : nonZeroDivisors (R1 R₀ m), IsUnit (sE_inv y) := fun y =>
    isUnit_iff_ne_zero.mpr fun h0 => by
      have h1 := congr_arg τE_fwd h0
      rw [hE_lr, map_zero] at h1
      exact nonZeroDivisors.ne_zero y.2 (IsFractionRing.injective (R1 R₀ m) (E1 R₀ m) (by rw [h1, map_zero]))
  let τE_inv : E1 R₀ m →+* E1 R₀ m := IsLocalization.lift (M := nonZeroDivisors (R1 R₀ m)) hunit_Einv
  have hτE_rl : ∀ x : E1 R₀ m, τE_fwd (τE_inv x) = x := by
    intro x
    obtain ⟨⟨a, d⟩, hx⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (R1 R₀ m)) x
    dsimp only at hx
    rw [← hx, IsFractionRing.mk'_eq_div, map_div₀, map_div₀, IsLocalization.lift_eq hunit_Einv,
      IsLocalization.lift_eq hunit_Einv, hE_lr, hE_lr]
  -- Similarly build `τL_fwd` and `τL_inv` on `L1 𝔭 m` scaling row `j` of `S1 𝔭 m` by `2` and `2⁻¹`
  let sL_fwd : S1 𝔭 m →+* L1 𝔭 m :=
    MvPolynomial.eval₂Hom (algebraMap (FuncField 𝔭) (L1 𝔭 m)) fun p : Fin m × Fin 3 =>
      if p.1 = j then (2 : L1 𝔭 m) * algebraMap (S1 𝔭 m) (L1 𝔭 m) (MvPolynomial.X p)
      else algebraMap (S1 𝔭 m) (L1 𝔭 m) (MvPolynomial.X p)
  let sL_inv : S1 𝔭 m →+* L1 𝔭 m :=
    MvPolynomial.eval₂Hom (algebraMap (FuncField 𝔭) (L1 𝔭 m)) fun p : Fin m × Fin 3 =>
      if p.1 = j then (2 : L1 𝔭 m)⁻¹ * algebraMap (S1 𝔭 m) (L1 𝔭 m) (MvPolynomial.X p)
      else algebraMap (S1 𝔭 m) (L1 𝔭 m) (MvPolynomial.X p)
  have hsL_fwd_inj : Function.Injective sL_fwd := by
    let scS1 : S1 𝔭 m →ₐ[FuncField 𝔭] S1 𝔭 m := MvPolynomial.aeval fun p : Fin m × Fin 3 =>
      if p.1 = j then (2 : S1 𝔭 m) * MvPolynomial.X p else MvPolynomial.X p
    let scS1_inv : S1 𝔭 m →ₐ[FuncField 𝔭] S1 𝔭 m := MvPolynomial.aeval fun p : Fin m × Fin 3 =>
      if p.1 = j then MvPolynomial.C ((2 : FuncField 𝔭)⁻¹) * MvPolynomial.X p else MvPolynomial.X p
    have h2L : (2 : FuncField 𝔭) ≠ 0 := fun h0 => h2L1 (by
      have : (2 : L1 𝔭 m) = algebraMap (FuncField 𝔭) (L1 𝔭 m) 2 := (map_ofNat _ 2).symm
      rw [this, h0, map_zero])
    have hsc_inv : ∀ q : S1 𝔭 m, scS1_inv (scS1 q) = q := by
      intro q
      have hcomp : scS1_inv.comp scS1 = AlgHom.id _ _ := by
        ext p
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, scS1, scS1_inv,
          MvPolynomial.aeval_X]
        split_ifs with h
        · rw [map_mul, map_ofNat, MvPolynomial.aeval_X, ite_eq_left_iff.mpr fun h0 => (h0 h).elim,
            ← mul_assoc]
          have h2C : (2 : S1 𝔭 m) * MvPolynomial.C ((2 : FuncField 𝔭)⁻¹) = 1 := by
            rw [show (2 : S1 𝔭 m) = MvPolynomial.C (2 : FuncField 𝔭) from (map_ofNat _ 2).symm,
              ← map_mul, mul_inv_cancel₀ h2L, map_one]
          rw [h2C, one_mul]
        · rw [MvPolynomial.aeval_X, ite_eq_right_iff.mpr fun h0 => (h h0).elim]
      exact AlgHom.congr_fun hcomp q
    have hfact : sL_fwd = (algebraMap (S1 𝔭 m) (L1 𝔭 m)).comp scS1.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        dsimp only [sL_fwd, scS1]
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.eval₂Hom_C,
          MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply (FuncField 𝔭) (S1 𝔭 m) (L1 𝔭 m)]
      · intro p
        dsimp only [sL_fwd, scS1]
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.eval₂Hom_X',
          MvPolynomial.aeval_X]
        split_ifs
        · rw [map_mul, map_ofNat]
        · rfl
    rw [hfact]
    exact (IsFractionRing.injective (S1 𝔭 m) (L1 𝔭 m)).comp (Function.LeftInverse.injective hsc_inv)
  have hunit_Lfwd : ∀ y : nonZeroDivisors (S1 𝔭 m), IsUnit (sL_fwd y) := fun y =>
    isUnit_iff_ne_zero.mpr fun h0 =>
      nonZeroDivisors.ne_zero y.2 (hsL_fwd_inj (by rw [h0, map_zero]))
  let τL_fwd : L1 𝔭 m →+* L1 𝔭 m := IsLocalization.lift (M := nonZeroDivisors (S1 𝔭 m)) hunit_Lfwd
  have hL_lr : ∀ q : S1 𝔭 m, τL_fwd (sL_inv q) = algebraMap (S1 𝔭 m) (L1 𝔭 m) q := by
    intro q
    have hcomp : τL_fwd.comp sL_inv = algebraMap (S1 𝔭 m) (L1 𝔭 m) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        rw [RingHom.comp_apply]
        dsimp only [sL_inv]
        rw [MvPolynomial.eval₂Hom_C, IsScalarTower.algebraMap_apply (FuncField 𝔭) (S1 𝔭 m) (L1 𝔭 m),
          IsLocalization.lift_eq hunit_Lfwd]
        dsimp only [sL_fwd]
        rw [MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C,
          IsScalarTower.algebraMap_apply (FuncField 𝔭) (S1 𝔭 m) (L1 𝔭 m)]
        rfl
      · intro p
        rw [RingHom.comp_apply]
        dsimp only [sL_inv]
        rw [MvPolynomial.eval₂Hom_X']
        split_ifs with h
        · rw [map_mul, map_inv₀, map_ofNat, IsLocalization.lift_eq hunit_Lfwd]
          dsimp only [sL_fwd]
          rw [MvPolynomial.eval₂Hom_X', ite_eq_left_iff.mpr fun h0 => (h0 h).elim, ← mul_assoc,
            inv_mul_cancel₀ h2L1, one_mul]
        · rw [IsLocalization.lift_eq hunit_Lfwd]
          dsimp only [sL_fwd]
          rw [MvPolynomial.eval₂Hom_X', ite_eq_right_iff.mpr fun h0 => (h h0).elim]
    exact RingHom.congr_fun hcomp q
  have hunit_Linv : ∀ y : nonZeroDivisors (S1 𝔭 m), IsUnit (sL_inv y) := fun y =>
    isUnit_iff_ne_zero.mpr fun h0 => by
      have h1 := congr_arg τL_fwd h0
      rw [hL_lr, map_zero] at h1
      exact nonZeroDivisors.ne_zero y.2 (IsFractionRing.injective (S1 𝔭 m) (L1 𝔭 m) (by rw [h1, map_zero]))
  let τL_inv : L1 𝔭 m →+* L1 𝔭 m := IsLocalization.lift (M := nonZeroDivisors (S1 𝔭 m)) hunit_Linv
  have hτL_rl : ∀ x : L1 𝔭 m, τL_fwd (τL_inv x) = x := by
    intro x
    obtain ⟨⟨a, d⟩, hx⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (S1 𝔭 m)) x
    dsimp only at hx
    rw [← hx, IsFractionRing.mk'_eq_div, map_div₀, map_div₀, IsLocalization.lift_eq hunit_Linv,
      IsLocalization.lift_eq hunit_Linv, hL_lr, hL_lr]
  -- Compatibility: `τL_fwd (algebraMap E₁ L₁ e) = algebraMap E₁ L₁ (τE_fwd e)` and `τL_fwd` fixes `FuncField 𝔭`!
  have hτ_comm_R1 : ∀ g : R1 R₀ m,
      τL_fwd (algebraMap (E1 R₀ m) (L1 𝔭 m) (algebraMap (R1 R₀ m) (E1 R₀ m) g)) =
        algebraMap (E1 R₀ m) (L1 𝔭 m) (τE_fwd (algebraMap (R1 R₀ m) (E1 R₀ m) g)) := by
    intro g
    have hcomp : (τL_fwd.comp ((algebraMap (E1 R₀ m) (L1 𝔭 m)).comp (algebraMap (R1 R₀ m) (E1 R₀ m)))) =
        ((algebraMap (E1 R₀ m) (L1 𝔭 m)).comp (τE_fwd.comp (algebraMap (R1 R₀ m) (E1 R₀ m)))) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
        rw [IsLocalization.lift_eq hunit_Efwd]
        dsimp only [sE_fwd]
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, scaleRow2Lt,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        have hC : algebraMap (E1 R₀ m) (L1 𝔭 m) (algebraMap (R1 R₀ m) (E1 R₀ m) (MvPolynomial.C c)) =
            algebraMap (S1 𝔭 m) (L1 𝔭 m) (MvPolynomial.C (algebraMap R₀ (FuncField 𝔭) c)) := by
          change embE1 h𝔭 hdim (algebraMap (R1 R₀ m) (E1 R₀ m) (MvPolynomial.C c)) = _
          rw [embE1_algebraMap, phiRowsLt, MvPolynomial.aeval_C]; rfl
        rw [hC, IsLocalization.lift_eq hunit_Lfwd]
        dsimp only [sL_fwd]
        rw [MvPolynomial.eval₂Hom_C, IsScalarTower.algebraMap_apply (FuncField 𝔭) (S1 𝔭 m) (L1 𝔭 m)]
        rfl
      · intro p
        rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
        rw [IsLocalization.lift_eq hunit_Efwd]
        dsimp only [sE_fwd]
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, scaleRow2Lt,
          MvPolynomial.aeval_X]
        change τL_fwd (embE1 h𝔭 hdim (algebraMap (R1 R₀ m) (E1 R₀ m) (MvPolynomial.X p))) =
          embE1 h𝔭 hdim (algebraMap (R1 R₀ m) (E1 R₀ m) _)
        rw [embE1_algebraMap, IsLocalization.lift_eq hunit_Lfwd]
        rcases p with ⟨j', k⟩
        refine Fin.cases ?_ (fun i => ?_) k
        · split_ifs with h
          · rw [map_mul, map_ofNat, map_mul, map_ofNat, embE1_algebraMap]
            have h0 : phiRowsLt 𝔭 m (MvPolynomial.X (j', 0)) = linForm (FuncField 𝔭) (xiAff 𝔭) m j' := by
              rw [phiRowsLt, MvPolynomial.aeval_X]; rfl
            rw [h0, linForm, map_neg, map_sum, map_neg, map_sum, mul_neg, Finset.mul_sum]
            refine congr_arg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
            dsimp only [sL_fwd]
            rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
              ite_eq_left_iff.mpr fun h0 => (h0 h).elim, map_mul,
              IsScalarTower.algebraMap_apply (FuncField 𝔭) (S1 𝔭 m) (L1 𝔭 m),
              MvPolynomial.algebraMap_eq, mul_assoc]
          · rw [embE1_algebraMap]
            have h0 : phiRowsLt 𝔭 m (MvPolynomial.X (j', 0)) = linForm (FuncField 𝔭) (xiAff 𝔭) m j' := by
              rw [phiRowsLt, MvPolynomial.aeval_X]; rfl
            rw [h0, linForm, map_neg, map_sum, map_neg, map_sum]
            refine congr_arg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
            dsimp only [sL_fwd]
            rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
              ite_eq_right_iff.mpr fun h0 => (h h0).elim, map_mul,
              IsScalarTower.algebraMap_apply (FuncField 𝔭) (S1 𝔭 m) (L1 𝔭 m)]
            rfl
        · split_ifs with h
          · rw [map_mul, map_ofNat, map_mul, map_ofNat, embE1_algebraMap]
            have h1 : phiRowsLt 𝔭 m (MvPolynomial.X (j', i.succ)) = MvPolynomial.X (j', i) := by
              rw [phiRowsLt, MvPolynomial.aeval_X]; rfl
            rw [h1]
            dsimp only [sL_fwd]
            rw [MvPolynomial.eval₂Hom_X', ite_eq_left_iff.mpr fun h0 => (h0 h).elim]
          · rw [embE1_algebraMap]
            have h1 : phiRowsLt 𝔭 m (MvPolynomial.X (j', i.succ)) = MvPolynomial.X (j', i) := by
              rw [phiRowsLt, MvPolynomial.aeval_X]; rfl
            rw [h1]
            dsimp only [sL_fwd]
            rw [MvPolynomial.eval₂Hom_X', ite_eq_right_iff.mpr fun h0 => (h h0).elim]
    exact RingHom.congr_fun hcomp g
  have hτ_comm : ∀ e : E1 R₀ m,
      τL_fwd (algebraMap (E1 R₀ m) (L1 𝔭 m) e) = algebraMap (E1 R₀ m) (L1 𝔭 m) (τE_fwd e) := by
    intro e
    obtain ⟨⟨a, d⟩, he⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (R1 R₀ m)) e
    dsimp only at he
    rw [← he, IsFractionRing.mk'_eq_div, map_div₀, map_div₀, map_div₀, map_div₀, hτ_comm_R1, hτ_comm_R1]
  have hτL_fix : ∀ a : FuncField 𝔭,
      τL_fwd (algebraMap (FuncField 𝔭) (L1 𝔭 m) a) = algebraMap (FuncField 𝔭) (L1 𝔭 m) a := by
    intro a
    conv_lhs => rw [IsScalarTower.algebraMap_apply (FuncField 𝔭) (S1 𝔭 m) (L1 𝔭 m)]
    rw [IsLocalization.lift_eq hunit_Lfwd]
    dsimp only [sL_fwd]
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C]
  -- Show `τE_fwd (Algebra.norm E₁ qL1) = Algebra.norm E₁ qL1` via change of basis `b' r = τL_fwd (b r)`!
  set qL1 : L1 𝔭 m := algebraMap (FuncField 𝔭) (L1 𝔭 m)
    (MvPolynomial.eval₂ (algebraMap R₀ (FuncField 𝔭)) (xiProj 𝔭) Q)
  have hqL1_fix : τL_fwd qL1 = qL1 := hτL_fix _
  have hnorm_inv : τE_fwd (Algebra.norm (E1 R₀ m) qL1) = Algebra.norm (E1 R₀ m) qL1 := by
    set d := Module.finrank (E1 R₀ m) (L1 𝔭 m)
    let b : Module.Basis (Fin d) (E1 R₀ m) (L1 𝔭 m) := Module.finBasis (E1 R₀ m) (L1 𝔭 m)
    have hb'_li : LinearIndependent (E1 R₀ m) (fun r : Fin d => τL_fwd (b r)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : τL_fwd (∑ r : Fin d, (τE_inv (g r)) • b r) = 0 := by
        rw [map_sum]
        convert hg using 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, hτ_comm, hτE_rl]
      have hsum0 : ∑ r : Fin d, (τE_inv (g r)) • b r = 0 :=
        τL_fwd.injective (by rw [h0, map_zero])
      have hcoeff0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum0
      intro r
      have hr := congr_arg τE_fwd (hcoeff0 r)
      rw [hτE_rl, map_zero] at hr
      exact hr
    have hb'_sp : ⊤ ≤ Submodule.span (E1 R₀ m) (Set.range (fun r : Fin d => τL_fwd (b r))) := by
      intro x _
      have hmem := b.sum_repr (τL_inv x)
      have hx : x = ∑ r : Fin d, τE_fwd (b.repr (τL_inv x) r) • τL_fwd (b r) := by
        conv_lhs => rw [← hτL_rl x, ← hmem]
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, hτ_comm]
      rw [hx]
      exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    let b' : Module.Basis (Fin d) (E1 R₀ m) (L1 𝔭 m) := Module.Basis.mk hb'_li hb'_sp
    let M : Matrix (Fin d) (Fin d) (E1 R₀ m) :=
      LinearMap.toMatrix b b (Algebra.lmul (E1 R₀ m) (L1 𝔭 m) qL1)
    have hM' : LinearMap.toMatrix b' b' (Algebra.lmul (E1 R₀ m) (L1 𝔭 m) qL1) = M.map τE_fwd := by
      refine Matrix.ext fun s r => ?_
      have hmul_b : qL1 * b r = ∑ t : Fin d, M t r • b t := by
        have h1 := b.sum_repr (Algebra.lmul (E1 R₀ m) (L1 𝔭 m) qL1 (b r))
        simp [M, LinearMap.toMatrix_apply]
      have hmul_b' : qL1 * b' r = ∑ t : Fin d, τE_fwd (M t r) • b' t := by
        have hb'eq : ∀ u, b' u = τL_fwd (b u) := fun u => Module.Basis.mk_apply hb'_li hb'_sp u
        rw [hb'eq r, ← hqL1_fix, ← map_mul, hmul_b, map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hb'eq t, Algebra.smul_def, Algebra.smul_def, map_mul, hτ_comm]
      have hrepr : b'.repr (qL1 * b' r) s = τE_fwd (M s r) := by
        rw [hmul_b', map_sum]
        simp [Finsupp.single_apply]
      simpa [LinearMap.toMatrix_apply, Matrix.map_apply] using hrepr
    rw [Algebra.norm_apply]
    calc τE_fwd (LinearMap.det (Algebra.lmul (E1 R₀ m) (L1 𝔭 m) qL1))
        = τE_fwd M.det := by rw [LinearMap.det_toMatrix b]
      _ = (M.map τE_fwd).det := RingHom.map_det τE_fwd M
      _ = (LinearMap.toMatrix b' b' (Algebra.lmul (E1 R₀ m) (L1 𝔭 m) qL1)).det := by rw [hM']
      _ = LinearMap.det (Algebra.lmul (E1 R₀ m) (L1 𝔭 m) qL1) := LinearMap.det_toMatrix b' _
  -- Combine `chowLead` scaling + norm invariance to get `scaleRow2Lt j R = 2^(d*D) * R`!
  have hlead_scale : scaleRow2Lt R₀ j (chowLead h𝔭 hdim) =
      MvPolynomial.C ((2 : R₀) ^ chowDeg h𝔭 hdim) * chowLead h𝔭 hdim := by
    ext e
    rw [scaleRow2Lt_coeff, MvPolynomial.coeff_C_mul]
    by_cases he : (chowLead h𝔭 hdim).coeff e = 0
    · simp [he]
    · rw [chowLead_isWeightedHomogeneous h𝔭 hdim j he]
  have hres_scale : scaleRow2Lt R₀ j (resultant h𝔭 hdim hQ_hom) =
      MvPolynomial.C ((2 : R₀) ^ (chowDeg h𝔭 hdim * D)) * resultant h𝔭 hdim hQ_hom := by
    apply IsFractionRing.injective (R1 R₀ m) (E1 R₀ m)
    have hlhs : algebraMap (R1 R₀ m) (E1 R₀ m) (scaleRow2Lt R₀ j (resultant h𝔭 hdim hQ_hom)) =
        τE_fwd (algebraMap (R1 R₀ m) (E1 R₀ m) (resultant h𝔭 hdim hQ_hom)) :=
      (IsLocalization.lift_eq hunit_Efwd (resultant h𝔭 hdim hQ_hom)).symm
    rw [hlhs, resultant_algebraMap_E1 h𝔭 hdim hQ_hom, map_mul, map_pow, hnorm_inv,
      IsLocalization.lift_eq hunit_Efwd]
    dsimp only [sE_fwd]
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hlead_scale, map_mul,
      mul_pow, ← map_pow, ← map_pow, ← pow_mul, mul_assoc, map_mul,
      resultant_algebraMap_E1 h𝔭 hdim hQ_hom]
  intro e he
  have hce := congr_arg (fun g : R1 R₀ m => g.coeff e) hres_scale
  rw [scaleRow2Lt_coeff, MvPolynomial.coeff_C_mul] at hce
  have hpow : (2 : R₀) ^ Finsupp.weight (rowWeightLt j) e = (2 : R₀) ^ (chowDeg h𝔭 hdim * D) :=
    mul_right_cancel₀ he hce
  have hnat : ((2 ^ Finsupp.weight (rowWeightLt j) e : ℕ) : R₀) =
      ((2 ^ (chowDeg h𝔭 hdim * D) : ℕ) : R₀) := by
    simpa using hpow
  exact Nat.pow_right_injective (by norm_num : 1 < 2) (Nat.cast_injective hnat)

end ResultantHomogeneity

end Nesterenko1996.ChowForm
