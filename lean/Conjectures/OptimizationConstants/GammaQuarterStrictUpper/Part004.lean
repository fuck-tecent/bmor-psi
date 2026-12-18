import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part000
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part001B
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part002
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part003

-- 来源单元：GammaOuterGrowth
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Complex LSG.Weierstrass

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem outer_monomial_bound (L : PeriodPair) (θ z : ℂ) {a b i j : ℕ}
    (hi : i ≤ a) (hj : j ≤ b) {R W : ℝ} (hz : ‖z‖ ≤ R)
    (hθ : ‖θ‖ ≤ 2) (hW : 0 ≤ W) (outer : ∀ u : ℂ, ‖u‖ ≤ R+1 → ‖sigma L u‖ ≤ W) :
    ‖entireMonomial L θ a b i j z‖ ≤ W^(2*a+b)*3^a*(1+2*R)^b := by
  have hR := (norm_nonneg z).trans hz
  have hs := outer z (by linarith)
  have d (k : ℕ) := normalized_jet_at_node k (F := sigma L) (z := z)
    (differentiable_sigma L).differentiableOn.diffContOnCl (by linarith : ‖z‖+1 ≤ R+1) outer
  have h1 : ‖deriv (sigma L) z‖ ≤ W := by simpa using d 1
  have h2 : ‖deriv (deriv (sigma L)) z‖ ≤ 2*W := by
    have two := d 2
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)] at two
    simpa [iteratedDeriv_succ, mul_comm] using two
  have x : ‖deriv (sigma L) z^2 - sigma L z*deriv (deriv (sigma L)) z‖ ≤ 3*W^2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_pow,norm_mul]
    nlinarith [mul_le_mul hs h2 (norm_nonneg _) hW, pow_le_pow_left₀ (norm_nonneg _) h1 2]
  have y : ‖(deriv (sigma L) z-θ*z*sigma L z)/I‖ ≤ (1+2*R)*W := by
    rw [norm_div,norm_I,div_one]
    apply (norm_sub_le _ _).trans
    simp only [norm_mul]
    have hp := mul_le_mul (mul_le_mul hθ hz (norm_nonneg _) (by norm_num)) hs
      (norm_nonneg _) (by positivity)
    linarith
  have deg : 2*a+b-2*i-j + 2*i+j=2*a+b := by omega
  unfold entireMonomial
  simp only [norm_mul,norm_pow] at *
  calc
    _ ≤ W^(2*a+b-2*i-j)*(3*W^2)^i*((1+2*R)*W)^j :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hs _) (pow_le_pow_left₀
          (norm_nonneg _) x _)
        (by positivity) (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) y _) (by positivity)
            (by positivity)
    _ = W^(2*a+b)*3^i*(1+2*R)^j := by
      rw [mul_pow,mul_pow,← pow_mul]
      conv_rhs => rw [← deg,pow_add,pow_add]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) (by
        positivity))
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1+2*R) hj) (by positivity) (by positivity)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem euclidean_norm_of_component_bounds {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℂ ι) {B : ℝ} (hB : 0 ≤ B) (components : ∀ i, ‖f i‖ ≤ B) :
    ‖f‖ ≤ Real.sqrt (Fintype.card ι) * B := by
  have squares := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg (f i)) (components i) 2)
  rw [← PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ) f] at squares
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at squares
  have bound : 0 ≤ Real.sqrt (Fintype.card ι) * B := by positivity
  have sq : (Real.sqrt (Fintype.card ι) * B)^2 = Fintype.card ι * B^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith

end GammaMeasure

end
end

-- 来源单元：GammaLocalContact
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
namespace GammaMeasure
open PowerSeries Finset
noncomputable section

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem derivative_contact {K : Type*} [Field K] (F : K⟦X⟧) (n : ℕ)
    (h : X ^ (n + 1) ∣ F) : X ^ n ∣ derivative F := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeff_derivative, X_pow_dvd_iff.mp h (j + 1) (by omega), zero_mul]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem intersection_contact {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (φ : R →ₐ[K] K⟦X⟧) (onto : Function.Surjective φ) (Q DQ : R) (n : ℕ)
    (contact : X ^ (n + 1) ∣ φ Q) (chain : φ DQ = derivative (φ Q))
    [Module.Finite K (R ⧸ Ideal.span {Q, DQ})] :
    n ≤ Module.finrank K (R ⧸ Ideal.span {Q, DQ}) := by
  let I : Ideal R := Ideal.span {Q, DQ}
  let J : Ideal K⟦X⟧ := Ideal.span {X ^ n}
  let g := (Ideal.Quotient.mkₐ K J).comp φ
  have hk : I ≤ RingHom.ker g := by
    apply Ideal.span_le.mpr
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact Ideal.mem_span_singleton.mpr ((pow_dvd_pow X (by omega : n ≤ n + 1)).trans contact)
    · obtain rfl := Set.mem_singleton_iff.mp hv
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact Ideal.mem_span_singleton.mpr (chain ▸ derivative_contact _ n contact)
  let h := Ideal.Quotient.liftₐ I g hk
  have hh : Function.Surjective h := by
    intro y
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mkₐ_surjective K J y
    obtain ⟨v, rfl⟩ := onto u
    exact ⟨Ideal.Quotient.mk I v, rfl⟩
  let jets : K⟦X⟧ →ₗ[K] (Fin n → K) := LinearMap.pi fun i : Fin n ↦ coeff i
  have hj : J.restrictScalars K ≤ LinearMap.ker jets := by
    intro f hf
    apply funext; intro i
    exact X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp (show f ∈ J from hf)) i i.isLt
  let trunc := (J.restrictScalars K).liftQ jets hj
  have ht : Function.Surjective trunc := by
    intro u
    let f := PowerSeries.mk (fun j ↦ if hj : j < n then u ⟨j,hj⟩ else 0)
    refine ⟨Submodule.Quotient.mk f, ?_⟩
    ext i
    change coeff i f = u i
    simp [f]
  let L := trunc.comp h.toLinearMap
  have hl := LinearMap.finrank_le_finrank_of_surjective (f := L) (ht.comp hh)
  simpa [Module.finrank_fintype_fun_eq_card, I] using hl


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shift_orbit_root_obstruction {K : Type*} [Field K] [CharZero K]
    (c Δ : K) (hΔ : Δ ≠ 0) (P : Polynomial K)
    (zeros : ∀ m : ℕ, P.eval (c + m * Δ) = 0) : P = 0 := by
  classical
  by_contra hP
  have inj : Function.Injective (fun m : ℕ ↦ c + (m : K) * Δ) := by
    intro x y h
    exact_mod_cast mul_right_cancel₀ hΔ (add_left_cancel h)
  have hf := P.roots.toFinset.finite_toSet
  apply (Set.infinite_range_of_injective inj)
  apply hf.subset
  rintro _ ⟨m, rfl⟩
  simpa [Polynomial.mem_roots hP] using zeros m



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem contact_budget_of_intersections {K : Type*} [Field K] (M a b : ℕ)
    (c : Fin M → K) (hc : Function.Injective c)
    (P : Polynomial K) (hP : P ≠ 0) (hb : P.natDegree ≤ b)
    (l e : Fin M → ℕ) (meets : ∀ i, 0 < l i → P.eval (c i) = 0)
    (localBound : ∀ i, l i - 1 ≤ e i) (total : ∑ i, e i ≤ 4 * a * b + 2 * b) :
    ∑ i, l i ≤ 4*a*b + 2*b + min M b := by
  classical
  let Z := univ.filter (fun i : Fin M ↦ 0 < l i)
  have image : Z.image c ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    simpa [Polynomial.mem_roots hP] using meets i (mem_filter.mp hi).2
  have cardRoots := (card_le_card image).trans (Multiset.toFinset_card_le _)
  rw [card_image_of_injective _ hc] at cardRoots
  have hz : Z.card ≤ min M b := le_min (by simpa using card_le_univ Z)
    (cardRoots.trans (P.card_roots'.trans hb))
  have h : ∑ i, l i ≤ ∑ i : Fin M, (e i + if i ∈ Z then 1 else 0) := by
    apply sum_le_sum; intro i _
    by_cases h : i ∈ Z
    · simp [h]; have := localBound i; omega
    · have hi : l i = 0 := by simpa [Z] using h
      simp [hi]
  simp only [sum_add_distrib] at h
  have cnt : (∑ i : Fin M, if i ∈ Z then 1 else 0 : ℕ) = Z.card := by simp
  rw [cnt] at h
  exact h.trans (Nat.add_le_add total hz)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem det_row_orders {R : Type*} [CommRing R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (π : R) (e : Fin m → ℕ) (h : ∀ i j, π ^ e i ∣ A i j) : π ^ (∑ i, e i) ∣ A.det := by
  classical
  choose B eq using h
  have ha : A = Matrix.of (fun i j ↦ π ^ e i * B i j) := Matrix.ext fun i j ↦ eq i j
  rw [ha]
  change π ^ (∑ i, e i) ∣ (Matrix.of (fun i j ↦ π ^ e i * (Matrix.of B) i j)).det
  rw [Matrix.det_mul_column, prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem evaluated_columns_contact {K : Type*} [Field K] {m : ℕ}
    (P : Fin m → Polynomial K⟦X⟧) (z : Fin m → K⟦X⟧) (e : Fin m → ℕ)
    (hz : Function.Injective (fun i ↦ constantCoeff (z i)))
    (deg : ∀ j, (P j).degree < m) (hit : ∀ i j, X ^ e i ∣ (P j).eval (z i)) :
    X ^ (∑ i, e i) ∣ (Matrix.of fun (i j : Fin m) ↦ (P j).coeff i).det := by
  classical
  let A := Matrix.of fun (i j : Fin m) ↦ (P j).coeff i
  have unit : IsUnit (Matrix.vandermonde z).det := by
    apply isUnit_iff_constantCoeff.mpr
    rw [RingHom.map_det]
    have hm : constantCoeff.mapMatrix (Matrix.vandermonde z) =
        Matrix.vandermonde (fun i ↦ constantCoeff (z i)) := by ext; simp [Matrix.vandermonde]
    rw [hm]
    exact isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hz)
  apply unit.dvd_mul_left.mp
  rw [← Matrix.det_mul]
  apply det_row_orders
  intro i j
  change X ^ e i ∣ ∑ k : Fin m, (z i)^k.val * (P j).coeff k.val
  by_cases hp : P j = 0
  · simp [hp]
  have hdeg : (P j).natDegree < m := (Polynomial.natDegree_lt_iff_degree_lt hp).mpr (deg j)
  have hv := hit i j
  rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range] at hv
  simpa only [mul_comm] using hv



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sylvester_coeff_columns {R : Type*} [CommRing R] (f g : Polynomial R)
    (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    f.sylvester g m n = Matrix.of (fun (i j : Fin (m+n)) ↦
      (j.addCases (fun k ↦ g * Polynomial.X ^ k.val)
        (fun k ↦ f * Polynomial.X ^ k.val) : Polynomial R).coeff i) := by
  ext i j
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left,
        Polynomial.coeff_mul_X_pow',
      Set.mem_Icc]
    split_ifs <;> first | rfl | omega | exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by
        omega)).symm
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right,
        Polynomial.coeff_mul_X_pow',
      Set.mem_Icc]
    split_ifs <;> first | rfl | omega | exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by
        omega)).symm




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem resultant_parallel_contact {K : Type*} [Field K] (f g : Polynomial K⟦X⟧)
    (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (z : Fin (m + n) → K⟦X⟧) (e : Fin (m + n) → ℕ)
    (hz : Function.Injective (fun i ↦ constantCoeff (z i)))
    (h₁ : ∀ i, X ^ e i ∣ f.eval (z i)) (h₂ : ∀ i, X ^ e i ∣ g.eval (z i)) :
    X ^ (∑ i, e i) ∣ f.resultant g m n := by
  rw [Polynomial.resultant, sylvester_coeff_columns f g m n hf hg]
  apply evaluated_columns_contact _ z e hz
  · intro j
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.addCases_left]
      by_cases h : g = 0
      · simp [h]
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero h (pow_ne_zero _ Polynomial.X_ne_zero)),
        Polynomial.natDegree_mul_X_pow _ h, Nat.cast_lt]
      omega
    | right j =>
      simp only [Fin.addCases_right]
      by_cases h : f = 0
      · simp [h]
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero h (pow_ne_zero _ Polynomial.X_ne_zero)),
        Polynomial.natDegree_mul_X_pow _ h, Nat.cast_lt]
      omega
  · intro i j
    induction j using Fin.addCases with
    | left j => simpa only [Fin.addCases_left, Polynomial.eval_mul] using Dvd.dvd.mul_right (h₂ i) _
    | right j =>
        simpa only [Fin.addCases_right, Polynomial.eval_mul] using Dvd.dvd.mul_right (h₁ i) _




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pad_contact_nodes {K : Type*} [Field K] [Infinite K] {M N : ℕ} (h : M ≤ N)
    (z : Fin M → K⟦X⟧) (e : Fin M → ℕ)
    (hz : Function.Injective (fun i ↦ constantCoeff (z i)))
    (P : K⟦X⟧ → ℕ → Prop) (hit : ∀ i, P (z i) (e i)) (zero : ∀ w, P w 0) :
    ∃ (w : Fin N → K⟦X⟧) (n : Fin N → ℕ), Function.Injective (fun i ↦ constantCoeff (w i)) ∧
      (∑ i, n i) = ∑ i, e i ∧ ∀ i, P (w i) (n i) := by
  classical
  induction N, h using Nat.le_induction with
  | base => exact ⟨z, e, hz, rfl, hit⟩
  | succ k _ ih =>
    obtain ⟨w, v, hw, hsum, hp⟩ := ih
    obtain ⟨c, hc⟩ := (Set.finite_range (fun i ↦ constantCoeff (w i))).exists_notMem
    refine ⟨Fin.snoc w (C c), Fin.snoc v 0, ?_, ?_, ?_⟩
    · have eq : (fun i ↦ constantCoeff (Fin.snoc (α := fun _ ↦ K⟦X⟧) w (C c) i)) =
          Fin.snoc (fun i ↦ constantCoeff (w i)) c := by
        funext i; induction i using Fin.lastCases <;> simp
      rw [eq]; exact Fin.snoc_injective_iff.mpr ⟨hw, hc⟩
    · simpa [Fin.sum_univ_castSucc] using hsum
    · intro i; induction i using Fin.lastCases with
      | last => simpa using zero (C c)
      | cast i => simpa using hp i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem resultant_germ_orders {K : Type*} [Field K] [Infinite K] (f g : Polynomial K⟦X⟧)
    (m n M : ℕ) (hm : M ≤ m + n) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (z : Fin M → K⟦X⟧) (e : Fin M → ℕ)
    (hz : Function.Injective (fun i ↦ constantCoeff (z i)))
    (h₁ : ∀ i, X ^ e i ∣ f.eval (z i)) (h₂ : ∀ i, X ^ e i ∣ g.eval (z i)) :
    X ^ (∑ i, e i) ∣ f.resultant g m n := by
  obtain ⟨w, n', hconst, hsum, hval⟩ := pad_contact_nodes hm z e hz
    (fun w r ↦ X ^ r ∣ f.eval w ∧ X ^ r ∣ g.eval w)
    (fun i ↦ ⟨h₁ i, h₂ i⟩) (by simp)
  rw [← hsum]
  exact resultant_parallel_contact f g m n hf hg w n' hconst (fun i ↦ (hval i).1) (fun i ↦
    (hval i).2)

end
end GammaMeasure

end
end

-- 来源单元：GammaCommunityInputs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
namespace GammaMeasure



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_lcm_of_psi
    (rs : ∀ x : ℝ, 0 < x → Chebyshev.psi x < 1.03883 * x) (n : ℕ) :
    Real.log ((Finset.Icc 1 n).lcm id : ℕ) ≤ (1.03883 : ℝ) * n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← Nat.lcmUpto, ← Chebyshev.psi_eq_log_lcmUpto]
    exact (rs _ (by positivity)).le



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zeta_leaf_derivative (L : PeriodPair) (α c z : ℂ) (hz : z ∉ L.lattice) :
    HasDerivAt (fun w ↦ LSG.Weierstrass.zeta L w - α * w + c)
      (-L.weierstrassP z - α) z := by
  simpa using (((LSG.Weierstrass.hasDerivAt_zeta L hz).sub
    ((hasDerivAt_id z).const_mul α)).add_const c)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem period_increment_ne {K : Type*} [Field K] (η₁ η₂ ω₁ ω₂ α : K)
    (h : η₁ * ω₂ - η₂ * ω₁ ≠ 0) :
    η₁ - α * ω₁ ≠ 0 ∨ η₂ - α * ω₂ ≠ 0 := by
  by_contra! hzero
  apply h
  rw [sub_eq_zero.mp hzero.1, sub_eq_zero.mp hzero.2]
  ring



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem period_orbit_polynomial {K : Type*} [Field K] [CharZero K]
    (η₁ η₂ ω₁ ω₂ α c : K) (P : Polynomial K)
    (h : η₁ * ω₂ - η₂ * ω₁ ≠ 0)
    (h₁ : ∀ m : ℕ, P.eval (c + m * (η₁ - α * ω₁)) = 0)
    (h₂ : ∀ m : ℕ, P.eval (c + m * (η₂ - α * ω₂)) = 0) : P = 0 := by
  rcases period_increment_ne η₁ η₂ ω₁ ω₂ α h with h | h
  · exact shift_orbit_root_obstruction c _ h P h₁
  · exact shift_orbit_root_obstruction c _ h P h₂

end GammaMeasure

end
end

-- 来源单元：GammaPeriodOrbit
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
open LSG.Weierstrass
namespace GammaMeasure

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem legendre_determinant_ne (L : PeriodPair) :
    eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁ ≠ 0 := by
  rw [legendre]
  split_ifs <;> simp [Real.pi_ne_zero, Complex.I_ne_zero]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zeta_leaf_polynomial (L : PeriodPair) (α c : ℂ) (Q : ℂ → Polynomial ℂ)
    (period : ∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, Q (z + ω) = Q z)
    (vanish : ∀ z ∉ L.lattice, (Q z).eval (zeta L z - α * z + c) = 0)
    (z : ℂ) (hz : z ∉ L.lattice) : Q z = 0 := by
  have orbit (ω : ℂ) (hω : ω ∈ L.lattice) (n : ℕ) :
      (Q z).eval (zeta L z - α * z + c + n * (eta L ω - α * ω)) = 0 := by
    have hn : (n : ℂ) * ω ∈ L.lattice := natCast_mul_mem L hω n
    have hη : eta L ((n : ℂ) * ω) = n * eta L ω := by
      simpa using eta_zsmul L hω (n : ℤ)
    have h := vanish _ (add_notMem_lattice L hz hn)
    rw [period _ hn z hz, zeta_add_eta L hn hz, hη] at h
    convert h using 2
    ring
  exact period_orbit_polynomial _ _ _ _ α _ _ (legendre_determinant_ne L)
    (orbit _ L.ω₁_mem_lattice) (orbit _ L.ω₂_mem_lattice)

end GammaMeasure

end
end

-- 来源单元：GammaPrimitive
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
namespace GammaMeasure
open LSG.Weierstrass Set Filter
open scoped Topology



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_periodic_quotient_primitive (L : PeriodPair) (α : ℂ) (A B : ℂ → ℂ)
    (hA : AnalyticOnNhd ℂ A (L.lattice : Set ℂ)ᶜ)
    (hB : AnalyticOnNhd ℂ B (L.lattice : Set ℂ)ᶜ)
    (pA : ∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, A (z + ω) = A z)
    (pB : ∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, B (z + ω) = B z)
    (z₀ : ℂ) (R : ℝ) (pos : 0 < R)
    (reg : ∀ z ∈ Metric.ball z₀ R, z ∉ L.lattice ∧ B z ≠ 0) :
    ¬ ∀ z ∈ Metric.ball z₀ R, HasDerivAt (fun w ↦ A w / B w) (-L.weierstrassP z - α) z := by
  intro primitive
  let F := fun z ↦ zeta L z - α * z + 0
  have leaf (z) (hz : z ∉ L.lattice) : HasDerivAt F (-L.weierstrassP z - α) z :=
    zeta_leaf_derivative L α 0 z hz
  obtain ⟨c, eq⟩ := Metric.isOpen_ball.exists_eq_add_of_deriv_eq
    (𝕜 := ℂ) (convex_ball z₀ R).isPreconnected
    (fun z hz ↦ (primitive z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (leaf z (reg z hz).1).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (primitive z hz).deriv.trans (leaf z (reg z hz).1).deriv.symm)
  have hz₀ := reg z₀ (Metric.mem_ball_self pos)
  have diffF : DifferentiableOn ℂ F (L.lattice : Set ℂ)ᶜ :=
    fun z hz ↦ (leaf z hz).differentiableAt.differentiableWithinAt
  have analyticF := diffF.analyticOnNhd (isOpen_compl_coe_lattice L)
  have eqAll : EqOn A (fun z ↦ (F z + c) * B z) (L.lattice : Set ℂ)ᶜ := by
    apply hA.eqOn_of_preconnected_of_eventuallyEq ((analyticF.add analyticOnNhd_const).mul hB)
      (isConnected_compl_lattice L).isPreconnected hz₀.1
    filter_upwards [Metric.ball_mem_nhds z₀ pos] with z hz
    exact (div_eq_iff (reg z hz).2).mp (eq hz)
  let Q := fun z ↦ Polynomial.C (B z) * Polynomial.X - Polynomial.C (A z)
  have vanish := zeta_leaf_polynomial L α c Q
    (fun ω hω z hz ↦ by simp only [Q, pA ω hω z hz, pB ω hω z hz])
    (fun z hz ↦ by
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [sub_eq_zero, eqAll hz]
      simp [F, mul_comm]) z₀ hz₀.1
  have cf := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) vanish
  exact hz₀.2 (by simpa [Q] using cf)

end GammaMeasure

end
end

-- 来源单元：GammaInvariantFactor
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
namespace GammaMeasure
open Polynomial
open scoped Differential

section
variable {K : Type*} [CommRing K] [Differential K]


noncomputable abbrev leafDeriv (v : K) := Differential.implicitDeriv (C v)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leafDeriv_coeff (v : K) (p : Polynomial K) (i : ℕ) :
    (leafDeriv v p).coeff i = (p.coeff i)′ + v * (p.coeff (i + 1) * (i + 1 : ℕ)) := by
  simp [leafDeriv, Differential.implicitDeriv, Polynomial.coeff_derivative]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leafDeriv_map {B : Type*} [CommRing B] [Differential B] [Algebra K B]
    [DifferentialAlgebra K B] (v : K) (p : Polynomial K) :
    (leafDeriv v p).map (algebraMap K B) =
      leafDeriv (algebraMap K B v) (p.map (algebraMap K B)) := by
  ext i
  simp [leafDeriv_coeff, deriv_algebraMap]

end

variable {K : Type*} [Field K] [Differential K]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leafDeriv_natDegree_le (v : K) (p : Polynomial K) :
    (leafDeriv v p).natDegree ≤ p.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [leafDeriv_coeff, coeff_eq_zero_of_natDegree_lt hi,
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i + 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leafDeriv_degree_lt (v : K) {p : Polynomial K} (hp : p.Monic) :
    (leafDeriv v p).degree < p.natDegree := by
  apply (Polynomial.degree_lt_iff_coeff_zero ..).mpr
  intro i hi
  rw [leafDeriv_coeff, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i + 1)]
  rcases eq_or_lt_of_le hi with rfl | h
  · simp [coeff_natDegree, hp.leadingCoeff]
  · simp [coeff_eq_zero_of_natDegree_lt h]

variable [CharZero K]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primitive_of_invariant (v : K) {p : Polynomial K}
    (hp : p.Monic) (hn : 0 < p.natDegree) (hd : p ∣ leafDeriv v p) :
    ∃ c : K, c′ = v := by
  have dz : leafDeriv v p = 0 := by
    by_contra h
    have bound := Polynomial.natDegree_le_of_dvd hd h
    have lt := leafDeriv_degree_lt v hp
    rw [Polynomial.degree_eq_natDegree h, Nat.cast_lt] at lt
    omega
  have coef := congrArg (fun f : Polynomial K ↦ f.coeff (p.natDegree - 1)) dz
  rw [leafDeriv_coeff, Nat.sub_add_cancel hn, coeff_natDegree, hp.leadingCoeff,
    Polynomial.coeff_zero, one_mul] at coef
  refine ⟨-p.coeff (p.natDegree - 1) / (p.natDegree : K), ?_⟩
  rw [Derivation.leibniz_div_const _ _ _ (Derivation.map_natCast _ _), map_neg, smul_eq_mul]
  have nz : (p.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  linear_combination -coef


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coprime_leafDeriv (v : K) (noPrimitive : ¬ ∃ c : K, c′ = v)
    (f : Polynomial K) (sf : Squarefree f) : IsCoprime f (leafDeriv v f) := by
  classical
  apply isRelPrime_iff_isCoprime.mp
  intro d hd hD
  by_contra hunit
  obtain ⟨p, hp, hirr, hpd⟩ := exists_monic_irreducible_factor d hunit
  have hits := hpd.trans hD
  obtain ⟨g, rfl⟩ := hpd.trans hd
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hits
  have hprod := (dvd_add_right (dvd_mul_right p _)).mp hits
  have hnot : ¬ p ∣ g := fun h ↦ hirr.not_isUnit (sf p (mul_dvd_mul_left p h))
  have inv : p ∣ leafDeriv v p := (hirr.prime.dvd_mul.mp hprod).resolve_left hnot
  exact noPrimitive (primitive_of_invariant v hp hirr.natDegree_pos inv)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leaf_resultant_ne (v : K) (noPrimitive : ¬ ∃ c : K, c′ = v)
    (f : Polynomial K) (sf : Squarefree f) (hf : f ≠ 0) :
    f.resultant (leafDeriv v f) f.natDegree f.natDegree ≠ 0 := by
  have bound := leafDeriv_natDegree_le v f
  let g := leafDeriv v f
  have h := resultant_add_right_deg f g f.natDegree g.natDegree
    (f.natDegree - g.natDegree) le_rfl
  rw [Nat.add_sub_of_le bound, coeff_natDegree] at h
  rw [show f.resultant (leafDeriv v f) f.natDegree f.natDegree = _ from h]
  exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf))
    (resultant_ne_zero _ _ (coprime_leafDeriv v noPrimitive f sf))

end GammaMeasure

end
end

-- 来源单元：GammaFractionLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
namespace GammaMeasure
open scoped Differential Topology
open Filter Set Polynomial

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [Differential R] [Differential K] [DifferentialAlgebra R K]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem elliptic_fraction_no_primitive (L : PeriodPair) (α : ℂ) (u : R)
    (ev : ℂ → R →+* ℂ)
    (regular : ∀ a z, z ∉ L.lattice → HasDerivAt (fun w ↦ ev w a) (ev z a′) z)
    (period : ∀ a ω, ω ∈ L.lattice → ∀ z ∉ L.lattice, ev (z + ω) a = ev z a)
    (detect : ∀ b : R, b ≠ 0 → ∃ z ∉ L.lattice, ev z b ≠ 0)
    (velocity : ∀ z ∉ L.lattice, ev z u = -L.weierstrassP z - α) :
    ¬ ∃ c : K, c′ = algebraMap R K u := by
  rintro ⟨c, hc⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R c
  have bn : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have bk := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr bn
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← algebraMap.coe_deriv,
    ← algebraMap.coe_deriv] at hc
  have ident : b * a′ - a * b′ = u * b^2 := by
    apply IsFractionRing.injective R K
    simp only [map_sub, map_mul, map_pow]
    field_simp [bk] at hc
    linear_combination hc
  obtain ⟨z₀, hz₀, hden⟩ := detect b bn
  have analytics (a : R) : AnalyticOnNhd ℂ (fun z ↦ ev z a) (L.lattice : Set ℂ)ᶜ := by
    apply DifferentiableOn.analyticOnNhd _ (LSG.Weierstrass.isOpen_compl_coe_lattice L)
    exact fun z hz ↦ (regular a z hz).differentiableAt.differentiableWithinAt
  have nb := (regular b z₀ hz₀).continuousAt.eventually_ne hden
  have dom : ∀ᶠ z in 𝓝 z₀, z ∉ L.lattice :=
    (LSG.Weierstrass.isOpen_compl_coe_lattice L).mem_nhds hz₀
  have both := dom.and nb
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp both
  apply no_periodic_quotient_primitive L α _ _ (analytics a) (analytics b)
    (period a) (period b) z₀ r hr (fun z hz ↦ ball hz)
  intro z hz
  obtain ⟨off, nz⟩ := ball hz
  apply ((regular a z off).div (regular b z off) nz).congr_deriv
  rw [← velocity z off]
  apply (div_eq_iff (pow_ne_zero 2 nz)).mpr
  have eq := congrArg (ev z) ident
  simpa [mul_comm, map_sub, map_mul, map_pow] using eq

end GammaMeasure

end
end

-- 来源单元：GammaExtendDeriv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
namespace GammaMeasure
open scoped Differential

variable (R K : Type*) [CommRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Differential R]

noncomputable abbrev fractionDifferential : Differential K := by
  let := Algebra.FormallyEtale.of_isLocalization (Rₘ := K) (nonZeroDivisors R)
  let E := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ R K
  let D := ((Algebra.linearMap R K).compDer Differential.deriv).liftKaehlerDifferential
  exact ⟨((D.liftBaseChange K).comp E.symm.toLinearMap).compDer (KaehlerDifferential.D ℤ K)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fractionDifferential_compatible :
    letI := fractionDifferential R K
    DifferentialAlgebra R K := by
  let := Algebra.FormallyEtale.of_isLocalization (Rₘ := K) (nonZeroDivisors R)
  let := fractionDifferential R K
  constructor
  intro r
  change LinearMap.liftBaseChange K _
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ R K).symm
      (KaehlerDifferential.D ℤ K (algebraMap R K r))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
  rfl

end GammaMeasure

end
end

-- 来源单元：GammaPeriodicField
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
noncomputable section
namespace GammaMeasure
open scoped Topology Differential
open Set Filter LSG.Weierstrass

namespace Periodic
variable (L : PeriodPair)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Ring : Subring (ℂ → ℂ) := {
  carrier := {f | AnalyticOnNhd ℂ f (L.lattice : Set ℂ)ᶜ ∧
    (∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, f (z + ω) = f z) ∧
    (∀ z ∈ L.lattice, f z = f (L.ω₁ / 2))},
  zero_mem' := ⟨analyticOnNhd_const, by simp, by simp⟩,
  one_mem' := ⟨analyticOnNhd_const, by simp, by simp⟩, add_mem' := fun hf hg ↦
    ⟨hf.1.add hg.1, fun ω h z hz ↦ congrArg₂ (· + ·)
    (hf.2.1 ω h z hz) (hg.2.1 ω h z hz), fun z hz ↦ congrArg₂ (· + ·)
    (hf.2.2 z hz) (hg.2.2 z hz)⟩,
  neg_mem' := fun hf ↦ ⟨hf.1.neg, fun ω h z hz ↦ congrArg Neg.neg (hf.2.1 ω h z hz),
    fun z hz ↦ congrArg Neg.neg (hf.2.2 z hz)⟩,
  mul_mem' := fun hf hg ↦ ⟨hf.1.mul hg.1, fun ω h z hz ↦ congrArg₂ (· * ·)
    (hf.2.1 ω h z hz) (hg.2.1 ω h z hz), fun z hz ↦ congrArg₂ (· * ·)
    (hf.2.2 z hz) (hg.2.2 z hz)⟩
}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ev (z : ℂ) : Ring L →+* ℂ := (Pi.evalRingHom _ z).comp (Ring L).subtype

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ext_regular {a b : Ring L} (h : ∀ z ∉ L.lattice, ev L z a = ev L z b) : a = b := by
  apply Subtype.ext
  funext z
  by_cases hz : z ∈ L.lattice
  · rw [a.property.2.2 z hz, b.property.2.2 z hz]
    exact h _ L.ω₁_div_two_notMem_lattice
  · exact h z hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance : NoZeroDivisors (Ring L) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have zero : ∀ z ∈ (L.lattice : Set ℂ)ᶜ, a.val z * b.val z = 0 :=
      fun z _ ↦ congrArg (ev L z) hab
    rcases a.property.1.eq_zero_or_eq_zero_of_mul_eq_zero b.property.1 zero
      (isConnected_compl_lattice L).isPreconnected with h | h
    · exact Or.inl (ext_regular L h)
    · exact Or.inr (ext_regular L h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance : IsDomain (Ring L) := NoZeroDivisors.to_isDomain _


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ofRegular (f : ℂ → ℂ) (ha : AnalyticOnNhd ℂ f (L.lattice : Set ℂ)ᶜ)
    (hp : ∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, f (z + ω) = f z) : Ring L := by
  classical
  let g := fun z ↦ if z ∈ L.lattice then f (L.ω₁ / 2) else f z
  refine ⟨g, fun z hz ↦ (ha z hz).congr ?_, ?_, ?_⟩
  · filter_upwards [(isOpen_compl_coe_lattice L).mem_nhds hz] with w hw
    simp [g, show w ∉ L.lattice from hw]
  · intro ω hω z hz
    simpa [g, hz, add_notMem_lattice L hz hω] using hp ω hω z hz
  · intro z hz
    simp [g, hz]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem ofRegular_apply (f ha hp z) (hz : z ∉ L.lattice) :
    ev L z (ofRegular L f ha hp) = f z := by
  classical
  change (if z ∈ L.lattice then _ else _) = _
  simp [hz]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def diff (a : Ring L) : Ring L := ofRegular L (deriv a.val)
  (fun z hz ↦ (a.property.1 z hz).deriv) (by
    intro ω hω z hz
    have same : (fun w ↦ a.val (w + ω)) =ᶠ[𝓝 z] a.val := by
      filter_upwards [(isOpen_compl_coe_lattice L).mem_nhds hz] with w hw
      exact a.property.2.1 ω hω w hw
    have hd := (a.property.1 _ (add_notMem_lattice L hz hω)).differentiableAt.hasDerivAt
    have hc := hd.comp z ((hasDerivAt_id z).add_const ω)
    simpa using ((hc.congr_of_eventuallyEq same.symm).deriv.symm))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hasDerivAt_ev (a : Ring L) (z : ℂ) (hz : z ∉ L.lattice) :
    HasDerivAt (fun w ↦ ev L w a) (ev L z (diff L a)) z := by
  classical
  change HasDerivAt a.val (if z ∈ L.lattice then _ else deriv a.val z) z
  rw [ite_eq_right hz]
  exact (a.property.1 z hz).differentiableAt.hasDerivAt

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance : Differential (Ring L) where
  deriv := Derivation.mk'
    (AddMonoidHom.toIntLinearMap
      { toFun := diff L
        map_zero' := by
          apply ext_regular L
          intro z hz
          exact (hasDerivAt_ev L 0 z hz).unique (hasDerivAt_const z 0)
        map_add' := by
          intro a b
          apply ext_regular L
          intro z hz
          rw [map_add]
          exact (hasDerivAt_ev L (a + b) z hz).unique ((hasDerivAt_ev L a z hz).add
            (hasDerivAt_ev L b z hz)) })
    (by
      intro a b
      apply ext_regular L
      intro z hz
      change ev L z (diff L (a * b)) = _
      simp only [smul_eq_mul, map_add, map_mul]
      have h := (hasDerivAt_ev L (a * b) z hz).unique
        ((hasDerivAt_ev L a z hz).mul (hasDerivAt_ev L b z hz))
      change ev L z (diff L (a * b)) = ev L z (diff L a) * ev L z b +
        ev L z a * ev L z (diff L b) at h
      change ev L z (diff L (a * b)) = ev L z a * ev L z (diff L b) +
        ev L z b * ev L z (diff L a)
      linear_combination h)

end Periodic
end GammaMeasure

end
end
end

-- 来源单元：GammaLeafResultant
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
noncomputable section
namespace GammaMeasure.Periodic
open Polynomial LSG.Weierstrass
open scoped Differential

variable (L : PeriodPair)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def constants : ℂ →+* Ring L where
  toFun a := ⟨fun _ ↦ a, analyticOnNhd_const, by simp, by simp⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def wp : Ring L := ofRegular L L.weierstrassP
  L.analyticOnNhd_weierstrassP
  (fun ω hω z _ ↦ L.weierstrassP_add_coe z ⟨ω,hω⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def horizontal : Polynomial ℂ →+* Ring L := eval₂RingHom (constants L) (wp L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem horizontal_injective : Function.Injective (horizontal L) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  apply p.eq_zero_of_infinite_isRoot
  apply (infinite_image_weierstrassP L).mono
  rintro _ ⟨z, hz, rfl⟩
  have h := congrArg (ev L z) hp
  change ev L z (p.eval₂ (constants L) (wp L)) = ev L z 0 at h
  rw [hom_eval₂, map_zero] at h
  change p.eval₂ (RingHom.id ℂ) (ev L z (wp L)) = 0 at h
  have hw : ev L z (wp L) = L.weierstrassP z := ofRegular_apply L _ _ _ z hz
  simpa [Polynomial.IsRoot, hw] using h

abbrev CoeffField := FractionRing (Ring L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance : CharZero (Ring L) := RingHom.charZero (ev L 0)

local instance : Differential (CoeffField L) := fractionDifferential (Ring L) (CoeffField L)
local instance : DifferentialAlgebra (Ring L) (CoeffField L) :=
  fractionDifferential_compatible (Ring L) (CoeffField L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slope (α : ℂ) : Ring L := -wp L - constants L α

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope_no_primitive (α : ℂ) :
    ¬ ∃ c : CoeffField L, c′ = algebraMap _ _ (slope L α) := by
  apply elliptic_fraction_no_primitive L α (slope L α) (ev L) (hasDerivAt_ev L)
    (fun a ↦ a.property.2.1)
  · intro b hb
    by_contra! h
    exact hb (ext_regular L h)
  · intro z hz
    simp only [slope, map_sub, map_neg]
    change -(ev L z (wp L)) - α = _
    rw [show ev L z (wp L) = L.weierstrassP z from ofRegular_apply L _ _ _ z hz]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem squarefree_horizontal_map {K : Type*} [Field K] [CharZero K]
    (ρ : Polynomial ℂ →+* K) (inj : Function.Injective ρ)
    (Q : Polynomial (Polynomial ℂ)) (irr : Irreducible Q) (hb : Q.natDegree ≠ 0) :
    Squarefree (Q.map ρ) := by
  let F := FractionRing (Polynomial ℂ)
  let j : F →+* K := IsFractionRing.lift inj
  have hj : j.comp (algebraMap _ F) = ρ := RingHom.ext (IsFractionRing.lift_algebraMap inj)
  have ir := ((irr.isPrimitive hb).irreducible_iff_irreducible_map_fraction_map (K := F)).mp irr
  have sep := ir.separable.map (f := j)
  rw [Polynomial.map_map, hj] at sep
  exact sep.squarefree

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem resultant_over_domain {A K : Type*} [CommRing A] [Field K] [CharZero K]
    [Algebra A K] [Differential A] [Differential K] [DifferentialAlgebra A K]
    (hι : Function.Injective (algebraMap A K))
    (x : Polynomial ℂ →+* A) (hx : Function.Injective x)
    (v : A) (hv : ¬ ∃ c : K, c′ = algebraMap A K v)
    (Q : Polynomial (Polynomial ℂ)) (irr : Irreducible Q) (hb : Q.natDegree ≠ 0) :
    (Q.map x).resultant (leafDeriv v (Q.map x)) Q.natDegree Q.natDegree ≠ 0 := by
  let ρ := (algebraMap A K).comp x
  have inj : Function.Injective ρ := hι.comp hx
  have nd := Polynomial.natDegree_map_eq_of_injective (p := Q) inj
  have nz : Q.map ρ ≠ 0 := by
    intro h
    exact hb (by simpa [h] using nd.symm)
  have h := leaf_resultant_ne _ hv _ (squarefree_horizontal_map ρ inj Q irr hb) nz
  rw [nd] at h
  intro bad
  apply h
  have hm := congrArg (algebraMap A K) bad
  rw [← Polynomial.resultant_map_map, leafDeriv_map, Polynomial.map_map, map_zero] at hm
  exact hm



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem elliptic_leaf_resultant (α : ℂ) (Q : Polynomial (Polynomial ℂ))
    (irr : Irreducible Q) (hb : Q.natDegree ≠ 0) :
    (Q.map (horizontal L)).resultant (leafDeriv (slope L α) (Q.map (horizontal L)))
      Q.natDegree Q.natDegree ≠ 0 :=
  resultant_over_domain (K := CoeffField L) (IsFractionRing.injective _ _)
    (horizontal L) (horizontal_injective L) (slope L α) (slope_no_primitive L α) Q irr hb

end GammaMeasure.Periodic

end
end
end

-- 来源单元：GammaEllipticContact
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
namespace GammaMeasure
noncomputable section
open PowerSeries Finset
open WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def poleBound (d : ℕ) (r : W.CoordinateRing) : Prop :=
  (Algebra.norm (Polynomial K) r).degree ≤ d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pole_zero (d : ℕ) : poleBound W d 0 := by
  have h := CoordinateRing.degree_norm_smul_basis (W' := W) (0 : Polynomial K) (0 : Polynomial K)
  simpa [poleBound] using h.le.trans (show max (2 • (0 : Polynomial K).degree)
      (2 • (0 : Polynomial K).degree + 3) ≤ (d : WithBot ℕ) by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pole_one : poleBound W 0 1 := by simp [poleBound]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pole_add {p q : W.CoordinateRing} {d : ℕ}
    (hp : poleBound W d p) (hq : poleBound W d q) : poleBound W d (p+q) := by
  obtain ⟨a,b,rfl⟩ := CoordinateRing.exists_smul_basis_eq p
  obtain ⟨c,e,rfl⟩ := CoordinateRing.exists_smul_basis_eq q
  have comb : (a • (1 : W.CoordinateRing) + b • CoordinateRing.mk W Polynomial.X) +
      (c • 1 + e • CoordinateRing.mk W Polynomial.X) =
      (a+c) • 1 + (b+e) • CoordinateRing.mk W Polynomial.X := by
    rw [add_smul,add_smul]; abel
  rw [comb]
  simp only [poleBound,CoordinateRing.degree_norm_smul_basis,max_le_iff] at hp hq ⊢
  constructor
  · grw [Polynomial.degree_add_le]
    rcases le_total a.degree c.degree with h | h
    · simpa [max_eq_right h] using hq.1
    · simpa [max_eq_left h] using hp.1
  · grw [Polynomial.degree_add_le]
    rcases le_total b.degree e.degree with h | h
    · simpa [max_eq_right h] using hq.2
    · simpa [max_eq_left h] using hp.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pole_mul {p q : W.CoordinateRing} {a b : ℕ}
    (hp : poleBound W a p) (hq : poleBound W b q) : poleBound W (a+b) (p*q) := by
  unfold poleBound at *
  rw [map_mul, Polynomial.degree_mul, Nat.cast_add]
  exact add_le_add hp hq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pole_neg {p : W.CoordinateRing} {d : ℕ} (hp : poleBound W d p) :
    poleBound W d (-p) := by
  obtain ⟨a,b,rfl⟩ := CoordinateRing.exists_smul_basis_eq p
  rw [neg_add,← neg_smul,← neg_smul]
  simpa only [poleBound,CoordinateRing.degree_norm_smul_basis,Polynomial.degree_neg] using hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pole_det {m : ℕ} (A : Matrix (Fin m) (Fin m) W.CoordinateRing) (d : Fin m → ℕ)
    (bound : ∀ i j, poleBound W (d j) (A i j)) : poleBound W (∑ i, d i) A.det := by
  classical
  have terms (σ : Equiv.Perm (Fin m)) (s : Finset (Fin m)) :
      poleBound W (∑ j ∈ s, d j) (∏ j ∈ s, A (σ j) j) := by
    induction s using Finset.induction_on with
    | empty => simpa using pole_one W
    | insert j s hj ih => simpa [hj] using pole_mul W (bound (σ j) j) ih
  rw [Matrix.det_apply]
  apply sum_induction _ (fun z ↦ poleBound W (∑ i, d i) z) (fun _ _ ↦ pole_add W) (pole_zero W _)
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using terms σ univ
  · simpa [h] using pole_neg W (terms σ univ)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem elliptic_resultant_pole (f g : Polynomial W.CoordinateRing) (m n a b : ℕ)
    (hf : ∀ j, poleBound W a (f.coeff j)) (hg : ∀ j, poleBound W b (g.coeff j)) :
    poleBound W (m*b+n*a) (f.resultant g m n) := by
  let d (j : Fin (m+n)) := Fin.addCases (m := m) (n := n) (motive := fun _ ↦ ℕ) (fun _ ↦
    b) (fun _ ↦ a) j
  have sumd : ∑ i, d i = m*b+n*a := by simp [d, Fin.sum_univ_add]
  rw [← sumd,Polynomial.resultant]
  apply pole_det
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, d, Fin.addCases_left]
    split <;> first | apply hg | apply pole_zero
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, d, Fin.addCases_right]
    split <;> first | apply hf | apply pole_zero



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem elliptic_order_le_norm (φ : W.CoordinateRing →ₐ[K] K⟦X⟧)
    (u r : W.CoordinateRing) (hu : φ u = X) (hr : r ≠ 0) (n : ℕ)
    (ord : X ^ n ∣ φ r) : n ≤ (Algebra.norm (Polynomial K) r).natDegree := by
  classical
  let I : Ideal W.CoordinateRing := Ideal.span {r}
  have hI : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hr
  let basis := CoordinateRing.basis W
  let : Module.Finite K (W.CoordinateRing ⧸ I) :=
    Module.Finite.equiv (I.quotientEquivDirectSum K basis hI).symm
  let jets : W.CoordinateRing →ₗ[K] (Fin n → K) :=
    LinearMap.pi fun i : Fin n ↦ (coeff i).comp φ.toLinearMap
  have ker : I.restrictScalars K ≤ LinearMap.ker jets := by
    intro v hv
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp (show v ∈ I from hv)
    funext i
    change coeff i (φ (r*s)) = 0
    rw [map_mul]
    exact X_pow_dvd_iff.mp (ord.mul_right _) i i.isLt
  let L := (I.restrictScalars K).liftQ jets ker
  have surj : Function.Surjective L := by
    intro a
    refine ⟨Submodule.Quotient.mk (∑ j : Fin n, algebraMap K _ (a j) * u^j.val), ?_⟩
    funext i
    change coeff i (φ _) = a i
    simp only [map_sum,map_mul, AlgHom.commutes,map_pow,hu, PowerSeries.algebraMap_apply,
      coeff_C_mul, coeff_X_pow]
    simp [Fin.val_inj, mul_ite]
  let E := Submodule.Quotient.restrictScalarsEquiv K I
  have h := LinearMap.finrank_le_finrank_of_surjective (f := L.comp E.symm.toLinearMap)
    (surj.comp E.symm.surjective)
  rw [← finrank_quotient_span_eq_natDegree_norm basis hr]
  simpa [Module.finrank_fintype_fun_eq_card, I] using h



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem elliptic_parallel_budget [Infinite K] (φ : W.CoordinateRing →ₐ[K] K⟦X⟧)
    (u : W.CoordinateRing) (hu : φ u = X) (f g : Polynomial W.CoordinateRing)
    (m n a b M : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (cf : ∀ j, poleBound W a (f.coeff j)) (cg : ∀ j, poleBound W b (g.coeff j))
    (hne : f.resultant g m n ≠ 0) (hm : M ≤ m + n)
    (z : Fin M → K⟦X⟧) (e : Fin M → ℕ)
    (hz : Function.Injective (fun i ↦ constantCoeff (z i)))
    (h₁ : ∀ i, X ^ e i ∣ (f.map φ.toRingHom).eval (z i))
    (h₂ : ∀ i, X ^ e i ∣ (g.map φ.toRingHom).eval (z i)) :
    ∑ i, e i ≤ m*b+n*a := by
  have ord := resultant_germ_orders _ _ m n M hm (Polynomial.natDegree_map_le.trans hf)
      (Polynomial.natDegree_map_le.trans hg) z e hz h₁ h₂
  rw [Polynomial.resultant_map_map] at ord
  have first := elliptic_order_le_norm W φ u _ hu hne _ ord
  exact first.trans (Polynomial.natDegree_le_of_degree_le (elliptic_resultant_pole W f g m n a b
      cf cg))




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem elliptic_factor_contact [Infinite K] (φ : W.CoordinateRing →ₐ[K] K⟦X⟧)
    (u : W.CoordinateRing) (hu : φ u = X) (f g : Polynomial W.CoordinateRing)
    (a b M : ℕ) (hf : f.natDegree ≤ b) (hg : g.natDegree ≤ b)
    (cf : ∀ j, poleBound W (2 * a) (f.coeff j))
    (cg : ∀ j, poleBound W (2 * a + 2) (g.coeff j)) (hne : f.resultant g b b ≠ 0)
    (z : Fin M → K⟦X⟧) (l : Fin M → ℕ) (s : Fin M → K⟦X⟧)
    (hz : Function.Injective (fun i ↦ constantCoeff (z i)))
    (special : (f.map φ.toRingHom).map constantCoeff ≠ 0)
    (hit : ∀ i, X ^ l i ∣ (f.map φ.toRingHom).eval (z i))
    (chain : ∀ i, (g.map φ.toRingHom).eval (z i) =
      derivative ((f.map φ.toRingHom).eval (z i)) * s i) :
    ∑ i, l i ≤ 4*a*b+2*b+min M b := by
  classical
  let P := (f.map φ.toRingHom).map constantCoeff
  have hP : P ≠ 0 := special
  let c := fun i ↦ constantCoeff (z i)
  have hb : P.natDegree ≤ b := Polynomial.natDegree_map_le.trans
      (Polynomial.natDegree_map_le.trans hf)
  have meets (i) (pos : 0 < l i) : P.eval (c i) = 0 := by
    rw [show P.eval (c i) = constantCoeff ((f.map φ.toRingHom).eval (z i)) by
      simp [P, c, Polynomial.eval_map, Polynomial.eval₂_at_apply]]
    simpa using X_pow_dvd_iff.mp (hit i) 0 pos
  let Z := univ.filter fun i : Fin M ↦ 0 < l i
  have sub : Z.image c ⊆ P.roots.toFinset := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    simpa [Polynomial.mem_roots hP] using meets i (mem_filter.mp hi).2
  have cnt := (card_le_card sub).trans (Multiset.toFinset_card_le _)
  rw [card_image_of_injective _ hz] at cnt
  have size : Fintype.card ↥Z ≤ b+b := by
    rw [Fintype.card_coe]
    exact (cnt.trans (P.card_roots'.trans hb)).trans (by omega)
  let E := (Fintype.equivFin ↥Z).symm
  let idx := fun i ↦ (E i).val
  let e := fun i ↦ l i - 1
  have bound := elliptic_parallel_budget W φ u hu f g b b (2*a) (2*a+2) _ hf hg cf cg hne size
      (z ∘ idx) (e ∘ idx) (hz.comp (Subtype.val_injective.comp E.injective))
      (fun i ↦ (pow_dvd_pow X (Nat.sub_le _ _)).trans (hit (idx i))) (by
        intro i
        change X ^ (l (idx i) - 1) ∣ _
        simp only [Function.comp_apply, chain]
        apply Dvd.dvd.mul_right
        apply derivative_contact
        have hp := (mem_filter.mp (E i).property).2
        convert hit (idx i) using 1
        simp [idx, Nat.sub_add_cancel (show 1 ≤ l (E i).val from hp)])
  have eq : ∑ i, (e ∘ idx) i = ∑ i, e i := by
    calc
      _ = ∑ i : ↥Z, e i.val := E.sum_comp _
      _ = ∑ i ∈ Z, e i := sum_attach Z e
      _ = ∑ i, e i := sum_subset (subset_univ _) (by
        intro i _ hi; have hh : l i = 0 := by simpa [Z] using hi
        simp [e, hh])
  rw [eq] at bound
  apply contact_budget_of_intersections M a b c hz P special hb l e meets (fun _ ↦ le_rfl)
  convert bound using 1
  ring

end
end GammaMeasure

end
end

-- 来源单元：GammaCoordinateResultant
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
namespace EllipticModel
open Polynomial Periodic LSG.Weierstrass
open scoped Differential
variable (L : PeriodPair)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def model : WeierstrassCurve.Affine ℂ := ⟨0,0,0,-L.g₂/4,-L.g₃/4⟩
abbrev R := (model L).CoordinateRing
abbrev coord : Polynomial ℂ →+* R L := AdjoinRoot.of _
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ordinate : R L := AdjoinRoot.root (model L).polynomial

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def analyticY : Periodic.Ring L := diff L (wp L) * constants L (1/2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wp_val (z : ℂ) (hz : z ∉ L.lattice) : ev L z (wp L) = L.weierstrassP z :=
  ofRegular_apply L _ _ _ _ hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem analyticY_val (z : ℂ) (hz : z ∉ L.lattice) :
    ev L z (analyticY L) = L.derivWeierstrassP z * (1/2) := by
  rw [analyticY,map_mul]
  congr 1
  have := (hasDerivAt_ev L (wp L) z hz).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_compl_lattice L).mem_nhds hz)
      (fun w hw => (wp_val L w hw).symm))
  exact this.unique (hasDerivAt_weierstrassP L hz)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem horizontal_val (p : Polynomial ℂ) (z : ℂ) (hz : z ∉ L.lattice) :
    ev L z (horizontal L p) = p.eval (L.weierstrassP z) := by
  change ev L z (p.eval₂ (constants L) (wp L)) = _
  rw [hom_eval₂,wp_val L z hz]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem analyticY_equation : (model L).polynomial.eval₂ (horizontal L) (analyticY L) = 0 := by
  apply ext_regular L
  intro z hz
  simp only [WeierstrassCurve.Affine.polynomial,eval₂_sub,eval₂_add,eval₂_pow,eval₂_mul,eval₂_X,
    eval₂_C,map_sub,map_add,map_pow,map_mul,map_zero,horizontal_val _ _ _ hz,analyticY_val _ _ hz,
    eval_X,eval_C,model]
  simp only [eval₂_zero,map_zero] at *
  linear_combination (L.derivWeierstrassP_sq z hz)/4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def uniformize : R L →+* Periodic.Ring L :=
  AdjoinRoot.lift (horizontal L) (analyticY L) (analyticY_equation L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uniformize_coord (p : Polynomial ℂ) : uniformize L (coord L p) = horizontal L p :=
  AdjoinRoot.lift_of (analyticY_equation L)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uniformize_ordinate : uniformize L (ordinate L) = analyticY L :=
  AdjoinRoot.lift_root (analyticY_equation L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem diff_horizontal (p : Polynomial ℂ) :
    diff L (horizontal L p) = 2 * analyticY L * horizontal L p.derivative := by
  apply ext_regular L
  intro z hz
  have h₁ := (hasDerivAt_ev L (horizontal L p) z hz).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_compl_lattice L).mem_nhds hz)
      (fun w hw => (horizontal_val L p w hw).symm))
  have h₂ := (p.hasDerivAt (L.weierstrassP z)).comp z (hasDerivAt_weierstrassP L hz)
  rw [h₁.unique h₂,map_mul,map_mul,map_ofNat,analyticY_val L z hz,horizontal_val L _ z hz]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def derivativeCoeff (Q : Polynomial (Polynomial ℂ)) (α : ℂ) (i : ℕ) : R L :=
  2 * ordinate L * coord L (Q.coeff i).derivative +
    coord L (-X-C α) * (coord L (Q.coeff (i+1)) * (i+1 : ℕ))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def leaf (Q : Polynomial (Polynomial ℂ)) (α : ℂ) : Polynomial (R L) :=
  ∑ i ∈ Finset.range (Q.natDegree+1), monomial i (derivativeCoeff L Q α i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leaf_coeff (Q : Polynomial (Polynomial ℂ)) (α : ℂ) (i : ℕ) :
    (leaf L Q α).coeff i = derivativeCoeff L Q α i := by
  classical
  simp only [leaf,finsetSum_coeff,coeff_monomial_apply,Finset.sum_ite_eq',Finset.mem_range]
  by_cases hi : i < Q.natDegree + 1
  · simp [hi]
  · have hz := Q.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega)
    have hz' := Q.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i+1 by omega)
    simp [hi,derivativeCoeff,hz,hz']

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uniformize_leaf (Q : Polynomial (Polynomial ℂ)) (α : ℂ) :
    (leaf L Q α).map (uniformize L) = leafDeriv (slope L α) (Q.map (horizontal L)) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  simp only [coeff_map,leaf_coeff,leafDeriv_coeff,derivativeCoeff,map_add,map_mul,map_natCast,
    map_ofNat,uniformize_coord,uniformize_ordinate]
  change _ = diff L (horizontal L _) + _
  rw [diff_horizontal]
  simp [Periodic.slope,horizontal]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coordinate_resultant_ne (α : ℂ) (Q : Polynomial (Polynomial ℂ))
    (irr : Irreducible Q) (hb : Q.natDegree ≠ 0) :
    (Q.map (coord L)).resultant (leaf L Q α) Q.natDegree Q.natDegree ≠ 0 := by
  intro h
  have H := congrArg (uniformize L) h
  have id : (uniformize L).comp (coord L) = horizontal L := RingHom.ext (uniformize_coord L)
  rw [← resultant_map_map,Polynomial.map_map,id,uniformize_leaf,map_zero] at H
  exact elliptic_leaf_resultant L α Q irr hb H
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primitive_fibre_ne (Q : Polynomial (Polynomial ℂ)) (irr : Irreducible Q)
    (hb : Q.natDegree ≠ 0) (x : ℂ) : Q.map (evalRingHom x) ≠ 0 := by
  intro h
  apply not_isUnit_X_sub_C x ((irr.isPrimitive hb) (X-C x) _)
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  apply dvd_iff_isRoot.mpr
  have := congrArg (fun q : Polynomial ℂ => q.coeff i) h
  simpa [Polynomial.IsRoot] using this


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coord_pole (p : Polynomial ℂ) (a : ℕ) (hp : p.natDegree ≤ a) :
    poleBound (model L) (2*a) (coord L p) := by
  have eqn : coord L p = p • (1 : R L) + (0 : Polynomial ℂ) • ordinate L := by
    rw [zero_smul,add_zero,Algebra.smul_def,mul_one]; rfl
  rw [eqn]
  unfold poleBound
  rw [show ordinate L = WeierstrassCurve.Affine.CoordinateRing.mk (model L) Polynomial.X from rfl,
    WeierstrassCurve.Affine.CoordinateRing.degree_norm_smul_basis]
  simp only [degree_zero, two_nsmul, WithBot.bot_add, WithBot.add_bot, max_bot_right, two_mul,
      Nat.cast_add]
  exact add_le_add (degree_le_of_natDegree_le hp) (degree_le_of_natDegree_le hp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ordinate_pole (p : Polynomial ℂ) (a : ℕ) (hp : p.natDegree ≤ a) :
    poleBound (model L) (2*a+3) (coord L p * ordinate L) := by
  have eqn : coord L p * ordinate L = (0 : Polynomial ℂ) • (1 : R L) + p • ordinate L := by
    rw [zero_smul,zero_add,Algebra.smul_def]; rfl
  rw [eqn]
  unfold poleBound
  rw [show ordinate L = WeierstrassCurve.Affine.CoordinateRing.mk (model L) Polynomial.X from rfl,
    WeierstrassCurve.Affine.CoordinateRing.degree_norm_smul_basis]
  simp only [degree_zero,two_nsmul,WithBot.bot_add,max_bot_left,two_mul,Nat.cast_add,Nat.cast_ofNat]
  exact add_le_add (add_le_add (degree_le_of_natDegree_le hp) (degree_le_of_natDegree_le hp)) le_rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leaf_pole (Q : Polynomial (Polynomial ℂ)) (α : ℂ) (a i : ℕ)
    (ha : ∀ j, (Q.coeff j).natDegree ≤ a) :
    poleBound (model L) (2*a+2) ((leaf L Q α).coeff i) := by
  rw [leaf_coeff,derivativeCoeff]
  apply pole_add
  · let p := Q.coeff i
    by_cases hp : p.natDegree = 0
    · have hconst := eq_C_of_natDegree_eq_zero hp
      change poleBound _ _ (2*ordinate L*coord L p.derivative)
      rw [hconst,derivative_C,map_zero,mul_zero]
      exact pole_zero _ _
    · have hp' : p.derivative.natDegree ≤ a-1 := (natDegree_derivative_le p).trans
          (Nat.sub_le_sub_right (ha i) 1)
      have hb : ((2:Polynomial ℂ)*p.derivative).natDegree ≤ a-1 := by
        apply natDegree_mul_le.trans
        simpa using hp'
      have h := ordinate_pole L _ _ hb
      have hdeg : 2*(a-1)+3 ≤ 2*a+2 := by have := ha i; change p.natDegree ≤ a at this; omega
      change poleBound _ _ (2*ordinate L*coord L p.derivative)
      rw [show 2*ordinate L*coord L p.derivative =
          coord L ((2:Polynomial ℂ)*p.derivative)*ordinate L by rw [map_mul,map_ofNat]; ring]
      exact h.trans (by exact_mod_cast hdeg)
  · let b : Polynomial ℂ := -X-C α
    have hb : b.natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have hi : ((i+1 : ℕ) : Polynomial ℂ).natDegree ≤ 0 := by simp
    have hd := (natDegree_mul_le (p := b) (q := (Q.coeff (i+1))*((i+1 : ℕ):Polynomial ℂ))).trans
      (add_le_add hb ((natDegree_mul_le.trans (add_le_add (ha _) hi))))
    have bound := coord_pole L (b*((Q.coeff (i+1))*((i+1 : ℕ):Polynomial ℂ))) (a+1) (by omega)
    simpa [b,map_mul, Nat.mul_add] using bound

end EllipticModel
end GammaMeasure

end
end

-- 来源单元：GammaHexJets
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
namespace GammaMeasure
open Finset PowerSeries NumberField
noncomputable section


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hexKernelCoeff (n : ℕ) : ℕ := if 3 ∣ n then (n / 3).centralBinom else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_kernel_recurrence (n : ℕ) :
    (n + 3) * hexKernelCoeff (n + 3) = (4 * n + 6) * hexKernelCoeff n := by
  by_cases h : 3 ∣ n
  · obtain ⟨k, rfl⟩ := h
    have step := Nat.succ_mul_centralBinom_succ k
    have h : 3 ∣ 3*k + 3 := by omega
    simp only [hexKernelCoeff, ite_eq_left h, Nat.dvd_mul_right, ite_true,
      show (3*k+3)/3=k+1 by omega, show 3*k/3=k by omega]
    nlinarith only [step]
  · have hn : ¬ 3 ∣ n + 3 := by omega
    simp [hexKernelCoeff, h, hn]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_kernel_le (n : ℕ) : hexKernelCoeff n ≤ 2^n := by
  unfold hexKernelCoeff
  split
  · rename_i h
    obtain ⟨k,rfl⟩ := h
    simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    exact (Nat.centralBinom_le_four_pow k).trans (by
      rw [show 4=2^2 by decide, ← pow_mul]; gcongr; omega)
  · exact Nat.zero_le _



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hexLinear {K : Type*} [Field K] [CharZero K] (row : ℤ) (sign x y h : K) : K⟦X⟧ :=
  PowerSeries.mk fun t ↦ match t with
    | 0 => -2 * ((row : K) + 1/3) * x
    | n+1 => sign * (y * hexKernelCoeff n +
        h * (if n = 0 then 0 else (hexKernelCoeff (n-1) : K))) / (n+1)

abbrev hexVertical {K : Type*} [Field K] [CharZero K] (row : ℤ) (sign x y : K) : K⟦X⟧ :=
  hexLinear row sign x y 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hexRawJet {K : Type*} [Field K] [CharZero K] (row : ℤ) (sign x y : K) (i j t : ℕ) : K :=
  coeff t (X^i * (hexVertical row sign x y)^j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_primitive_ode {K : Type*} [Field K] [CharZero K] (row : ℤ) (sign x y : K) :
    derivative (hexVertical row sign x y) = C sign * (C y + X) *
      PowerSeries.mk (fun n ↦ (hexKernelCoeff n : K)) := by
  ext n
  rw [coeff_derivative]
  rw [mul_assoc, coeff_C_mul, add_mul, map_add, coeff_C_mul, coeff_mk]
  simp only [hexVertical, hexLinear, coeff_mk]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right,
        one_mul, Nat.cast_add, Nat.cast_one, coeff_succ_X_mul, coeff_mk]
    exact div_mul_cancel₀ _ (by exact_mod_cast (Nat.succ_ne_zero (n+1)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_raw_map {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (e : K →+* L) (row : ℤ) (sign x y : K) (i j t : ℕ) :
    e (hexRawJet row sign x y i j t) = hexRawJet row (e sign) (e x) (e y) i j t := by
  have hmap : (hexVertical row sign x y).map e = hexVertical row (e sign) (e x) (e y) := by
    ext n
    cases n with
    | zero => norm_num [hexVertical, hexLinear,map_ofNat]
    | succ n => by_cases h : n = 0 <;> simp [hexVertical, hexLinear,h]
  simp only [hexRawJet, ← coeff_map, map_mul, map_pow, map_X, hmap]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jet_mul_bound (f g : ℂ⟦X⟧) (U V : ℝ) (hU : 0 ≤ U)
    (hf : ∀ n, ‖coeff n f‖ ≤ 4 ^ n * U)
    (hg : ∀ t, ∑ l ∈ range (t + 1), ‖coeff l g‖ / 4 ^ l ≤ V) (t : ℕ) :
    ‖coeff t (f*g)‖ ≤ 4^t * (U*V) := by
  rw [mul_comm f g, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ l ∈ range (t+1), (4^t*U) * (‖coeff l g‖ / 4^l) := by
      apply sum_le_sum; intro l hl
      have le : l ≤ t := Nat.le_of_lt_succ (mem_range.mp hl)
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)).trans_eq
      rw [show (4:ℝ)^t = 4^(t-l)*4^l by rw [← pow_add, Nat.sub_add_cancel le]]
      field_simp
    _ ≤ _ := by rw [← mul_sum, ← mul_assoc]; gcongr; exact hg t

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem geometric_half (t : ℕ) : ∑ l ∈ range t, ((1/2:ℝ)^l) ≤ 2 := by
  have h := geom_sum_mul ((1/2):ℝ) t
  linarith [pow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) t]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_vertical_mass (row : ℤ) (s x y h : ℂ) (M A : ℝ)
    (hs : ‖s‖ ≤ 1) (hA : 0 ≤ A) (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) (hh : ‖h‖ ≤ A)
    (hr : 2 * |(row : ℝ) + 1 / 3| ≤ M) (t : ℕ) :
    ∑ l ∈ range (t+1), ‖coeff l (hexLinear row s x y h)‖ / 4^l ≤ (M+4)*A := by
  rw [sum_range_succ']
  have base : ‖coeff 0 (hexLinear row s x y h)‖ ≤ M*A := by
    have eq : ((row:ℂ)+1/3) = (((row:ℝ)+1/3:ℝ):ℂ) := by push_cast; rfl
    simp only [hexLinear, coeff_mk, norm_mul, norm_neg, eq, Complex.norm_real, Real.norm_eq_abs]
    norm_num
    exact mul_le_mul hr hx (norm_nonneg _) (by linarith [abs_nonneg ((row:ℝ)+1/3)])
  have pos (n : ℕ) : ‖coeff (n+1) (hexLinear row s x y h)‖ ≤ (2:ℝ)^n*(2*A) := by
    simp only [hexLinear, coeff_mk, norm_div, norm_mul]
    have k (i : ℕ) : ‖(hexKernelCoeff i : ℂ)‖ ≤ (2:ℝ)^i := by
      rw [Complex.norm_natCast]; exact_mod_cast hex_kernel_le i
    have m : ‖(if n = 0 then 0 else (hexKernelCoeff (n-1):ℂ))‖ ≤ (2:ℝ)^n := by
      split
      · simp
      · exact (k _).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    have num := (norm_add_le (y*(hexKernelCoeff n:ℂ))
      (h*(if n=0 then 0 else (hexKernelCoeff (n-1):ℂ)))).trans (add_le_add
        ((norm_mul _ _).le.trans (mul_le_mul hy (k n) (norm_nonneg _) hA))
        ((norm_mul _ _).le.trans (mul_le_mul hh m (norm_nonneg _) hA)))
    have den : ‖(n:ℂ)+1‖ = n+1 := by simpa using Complex.norm_natCast (n+1)
    rw [den,div_le_iff₀ (by positivity)]
    calc
      _ ≤ 1 * (A * 2^n + A * 2^n) := mul_le_mul hs num (norm_nonneg _) zero_le_one
      _ = 2^n*(2*A) := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have term (n : ℕ) : ‖coeff (n+1) (hexLinear row s x y h)‖ / 4^(n+1) ≤ A*(1/2:ℝ)^n := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply (pos n).trans
    rw [div_pow, one_pow, pow_succ, show (4:ℝ)^n = 2^n*2^n by rw [← mul_pow]; norm_num]
    field_simp
    nlinarith [mul_nonneg hA (sq_nonneg ((2:ℝ)^n))]
  have ht : (∑ n ∈ range t, ‖coeff (n+1) (hexLinear row s x y h)‖ / 4^(n+1)) ≤ A*2 := by
    apply (sum_le_sum (fun n (_ : n ∈ range t) ↦ term n)).trans
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (geometric_half t) hA
  simp only [pow_zero,div_one]
  linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem power_jet_bound (f : ℂ⟦X⟧) (U : ℝ) (hU : 0 ≤ U)
    (mass : ∀ t, ∑ l ∈ range (t + 1), ‖coeff l f‖ / 4 ^ l ≤ U) (j t : ℕ) :
    ‖coeff t (f^j)‖ ≤ 4^t*U^j := by
  induction j generalizing t with
  | zero => cases t <;> simp [coeff_one]
  | succ j ih =>
    simpa [pow_succ] using jet_mul_bound (f^j) f (U^j) U (pow_nonneg hU _) ih mass t

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hex_vertical_sub (row : ℤ) (s x y x' y' : ℂ) :
    hexVertical row s x y - hexVertical row s x' y' = hexLinear row s (x-x') (y-y') 0 := by
  ext t
  cases t <;> simp [hexVertical,hexLinear,div_eq_mul_inv] <;> ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_raw_arch (row : ℤ) (s x y : ℂ) (M A : ℝ) (hA : 1 ≤ A)
    (hs : ‖s‖ ≤ 1) (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A)
    (hr : 2 * |(row : ℝ) + 1 / 3| ≤ M) (i j t : ℕ) :
    ‖hexRawJet row s x y i j t‖ ≤ 4^t * ((M+4)*A)^j := by
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  have mass := hex_vertical_mass row s x y 1 M A hs (by linarith) hx hy (by simpa using hA) hr
  rw [hexRawJet,coeff_X_pow_mul']
  split
  · exact (power_jet_bound _ _ (by positivity) mass j _).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by
          positivity))
  · simp only [norm_zero, Nat.ofNat_pos, pow_pos, mul_nonneg_iff_of_pos_left, ge_iff_le]; positivity

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem power_jet_difference (f g : ℂ⟦X⟧) (U δ : ℝ) (hU : 0 ≤ U) (hδ : 0 ≤ δ)
    (mf : ∀ t, ∑ l ∈ range (t + 1), ‖coeff l f‖ / 4 ^ l ≤ U)
    (mg : ∀ t, ∑ l ∈ range (t + 1), ‖coeff l g‖ / 4 ^ l ≤ U)
    (md : ∀ t, ∑ l ∈ range (t + 1), ‖coeff l (f - g)‖ / 4 ^ l ≤ U * δ) (j t : ℕ) :
    ‖coeff t (f^j - g^j)‖ ≤ 4^t * (j * U^j * δ) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [show f^(j+1)-g^(j+1) = (f^j-g^j)*f + g^j*(f-g) by ring, map_add]
    apply (norm_add_le _ _).trans
    have a := jet_mul_bound _ _ _ U (by positivity) ih mf t
    have b := jet_mul_bound _ _ _ (U*δ) (pow_nonneg hU j) (power_jet_bound g U hU mg j) md t
    exact (add_le_add a b).trans_eq (by push_cast; ring)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_raw_error (row : ℤ) (s x y x' y' : ℂ) (M δ : ℝ)
    (hs : ‖s‖ ≤ 1) (hx : ‖x‖ ≤ 4) (hy : ‖y‖ ≤ 4) (hx' : ‖x'‖ ≤ 4) (hy' : ‖y'‖ ≤ 4)
    (dx : ‖x - x'‖ ≤ δ) (dy : ‖y - y'‖ ≤ δ) (hr : 2 * |(row : ℝ) + 1 / 3| ≤ M)
    (i j b t : ℕ) (hj : j ≤ b) :
    ‖hexRawJet row s x y i j t - hexRawJet row s x' y' i j t‖ ≤
      4^t * b * (4*(M+4))^b * δ := by
  have hd := (norm_nonneg _).trans dx
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  let U := (M+4)*4
  have hU : 1 ≤ U := by dsimp [U]; linarith
  have mass := hex_vertical_mass row s x y 1 M 4 hs (by norm_num) hx hy (by norm_num) hr
  have mass' := hex_vertical_mass row s x' y' 1 M 4 hs (by norm_num) hx' hy' (by norm_num) hr
  have diff (n : ℕ) : ∑ l ∈ range (n+1),
      ‖coeff l (hexVertical row s x y - hexVertical row s x' y')‖ / 4^l ≤ U*δ := by
    rw [hex_vertical_sub]
    apply (hex_vertical_mass row s (x-x') (y-y') 0 M δ hs hd dx dy (by simpa using hd) hr n).trans
    exact mul_le_mul_of_nonneg_right (by dsimp [U]; linarith) hd
  simp only [hexRawJet, coeff_X_pow_mul']
  split
  · rw [← map_sub]
    have res := power_jet_difference _ _ U δ (by linarith) hd mass mass' diff j (t-i)
    rw [mul_comm 4 (M+4)]
    apply res.trans
    change _ ≤ 4^t * b * U^b * δ
    calc
      _ = 4^(t-i) * j * U^j * δ := by ring
      _ ≤ _ := by gcongr <;> first | exact Nat.sub_le _ _ | norm_num
  · simp only [sub_self, norm_zero, ge_iff_le]; positivity


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_leibniz_error (t : ℕ) (a e : ℕ → ℂ) (W B δ : ℝ) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hd : 0 ≤ δ) (ha : ∀ l ≤ t, ‖a l‖ ≤ 16 ^ t * W * (1 / 8 : ℝ) ^ l)
    (he : ∀ l ≤ t, ‖e l‖ ≤ 4 ^ l * B * δ) :
    ‖∑ l ∈ range (t+1), a l * e l‖ ≤ (8/7) * 64^t * W * B * δ := by
  have series := geom_sum_mul ((1/8):ℝ) (t+1)
  have total : ∑ l ∈ range (t+1), (1/8:ℝ)^l ≤ 8/7 := by
    linarith [pow_nonneg (by norm_num : 0 ≤ (1/8:ℝ)) (t+1)]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ l ∈ range (t+1), (64^t*W*B*δ) * (1/8:ℝ)^l := by
      apply sum_le_sum; intro l hl
      have lt := Nat.le_of_lt_succ (mem_range.mp hl)
      rw [norm_mul]
      have u := (he l lt).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) lt) hB) hd)
      apply (mul_le_mul (ha l lt) u (norm_nonneg _) (by positivity)).trans_eq
      rw [show (64:ℝ)^t=16^t*4^t by rw [← mul_pow]; norm_num]; ring
    _ ≤ _ := by rw [← mul_sum]; nlinarith [mul_le_mul_of_nonneg_left total
                  (show 0 ≤ (64:ℝ)^t*W*B*δ by positivity)]

end
end GammaMeasure

end
end

-- 来源单元：GammaHexHeight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
namespace GammaMeasure
open Finset PowerSeries NumberField
noncomputable section


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def jetDen (b t : ℕ) := 3^b * ∏ j : Fin b, (Icc 1 (t/(j.val+1))).lcm id

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jetDen_succ (b t : ℕ) :
    jetDen (b+1) t = jetDen b t * (3*(Icc 1 (t/(b+1))).lcm id) := by
  unfold jetDen
  rw [Fin.prod_univ_castSucc, pow_succ]
  simp only [Fin.val_castSucc, Fin.val_last]; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jetDen_dvd {j b : ℕ} (h : j ≤ b) (t : ℕ) : jetDen j t ∣ jetDen b t := by
  induction b, h using Nat.le_induction with
  | base => rfl
  | succ k _ ih => exact ih.trans (by rw [jetDen_succ]; exact dvd_mul_right _ _)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jetDen_pos (b t : ℕ) : 0 < jetDen b t := by
  induction b with
  | zero => simp [jetDen]
  | succ b ih =>
    rw [jetDen_succ]
    apply Nat.mul_pos ih (Nat.mul_pos (by decide) _)
    apply Nat.pos_of_ne_zero
    simp [Finset.lcm_eq_zero_iff]

variable {K : Type*} [Field K] [NumberField K]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_nat (v : FinitePlace K) (n : ℕ) : v (n:K) ≤ 1 :=
  (show IsNonarchimedean (v ·) from FinitePlace.add_le v).apply_natCast_le_one
    (map_zero_le v 1) (map_one v)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_integer (v : FinitePlace K) (n : ℤ) : v (n:K) ≤ 1 :=
  (show IsNonarchimedean (v ·) from FinitePlace.add_le v).apply_intCast_le_one
    (map_zero_le v 1) (map_one v) (map_neg_eq_map v)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_vertical_finite (v : FinitePlace K) (row : ℤ) (s x y : K) (A : ℝ)
    (hA : 1 ≤ A) (hs : v s ≤ 1) (hx : v x ≤ A) (hy : v y ≤ A) (l : ℕ) :
    v (((3*max 1 l : ℕ):K) * coeff l (hexVertical row s x y)) ≤ A := by
  have hA₀ := zero_le_one.trans hA
  cases l with
  | zero =>
    have eq : (((3*max 1 0 : ℕ):K) * coeff 0 (hexVertical row s x y)) =
        (((-2*(3*row+1):ℤ):K) * x) := by simp [hexVertical,hexLinear]; ring
    rw [eq,map_mul]
    exact (mul_le_mul (finite_integer v _) hx (apply_nonneg v.val x) zero_le_one).trans_eq
        (one_mul _)
  | succ n =>
    let z : ℕ := if n=0 then 0 else hexKernelCoeff (n-1)
    have eq : (((3*max 1 (n+1):ℕ):K) * coeff (n+1) (hexVertical row s x y)) =
        (3:K)*s*(y*hexKernelCoeff n + z) := by
      have nz : (n:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      simp [hexVertical, hexLinear, z, apply_ite Nat.cast]
      field_simp
    rw [eq,map_mul,map_mul]
    have h3 : v (3:K) ≤ 1 := by exact_mod_cast finite_nat v 3
    have h3s := (mul_le_mul h3 hs (apply_nonneg v.val s) zero_le_one).trans_eq (one_mul _)
    have hyc : v (y * (hexKernelCoeff n : K)) ≤ A := by
      rw [map_mul]
      exact (mul_le_mul hy (finite_nat v _) (apply_nonneg v.val _) hA₀).trans_eq (mul_one _)
    have hz := (FinitePlace.add_le v (y*(hexKernelCoeff n:K)) (z:K)).trans
      (max_le hyc ((finite_nat v z).trans hA))
    exact (mul_le_mul h3s hz (apply_nonneg v.val _) zero_le_one).trans_eq (one_mul _)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jetDen_power (v : FinitePlace K) (f : K⟦X⟧) (A : ℝ) (hA : 1 ≤ A)
    (boundCoeff : ∀ l, v (((3 * max 1 l : ℕ) : K) * coeff l f) ≤ A)
    (j b q t : ℕ) (hj : j ≤ b) (hq : q ≤ t) :
    v ((jetDen b t : K) * coeff q (f^j)) ≤ A^b := by
  classical
  have hA₀ := zero_le_one.trans hA
  rw [show f^j = ∏ _a : Fin j, f by simp, coeff_prod, mul_sum]
  apply finitePlace_finset_sum_le _ _ _ _ (pow_nonneg hA₀ _)
  intro l hl
  let d (a : Fin j) := 3*max 1 (l a)
  have ht : ∑ a : Fin j, l a ≤ t  := (mem_finsuppAntidiag.mp hl).1.le.trans hq
  obtain ⟨c,hc⟩ := (column_denominator (fun a ↦ l a) d ht (fun _ ↦ dvd_refl _)).trans
    (jetDen_dvd hj t)
  have eq : (jetDen b t : K) * (∏ a : Fin j, coeff (l a) f) =
      (c:K) * ∏ a : Fin j, (d a : K) * coeff (l a) f := by
    rw [hc, Nat.cast_mul, Nat.cast_prod, prod_mul_distrib]; ring
  rw [eq,map_mul,map_prod]
  have bound := Finset.prod_le_prod₀ (s := univ) (fun (a : Fin j) _ ↦
    apply_nonneg v.val ((d a : K)*coeff (l a) f))
    (fun a _ ↦ boundCoeff (l a))
  simp only [prod_const,card_univ,Fintype.card_fin] at bound
  exact ((mul_le_mul (finite_nat v c) bound (prod_nonneg fun a _ ↦ apply_nonneg v.val _) zero_le_one
    ).trans_eq (one_mul _)).trans (pow_le_pow_right₀ hA hj)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_raw_finite (v : FinitePlace K) (row : ℤ) (s x y : K) (A : ℝ)
    (hA : 1 ≤ A) (hs : v s ≤ 1) (hx : v x ≤ A) (hy : v y ≤ A)
    (i j b t : ℕ) (hj : j ≤ b) :
    v ((jetDen b t : K) * hexRawJet row s x y i j t) ≤ A^b := by
  rw [hexRawJet, coeff_X_pow_mul']
  split
  · exact jetDen_power v _ A hA (hex_vertical_finite v row s x y A hA hs hx hy) j b _ t hj
      (Nat.sub_le _ _)
  · simpa using pow_nonneg (zero_le_one.trans hA) b



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem height_of_local_budgets {ι κ : Type*} [Finite ι] [Finite κ]
    (raw : ι → K) (param : κ → K) (D b : ℕ) (C : ℝ) (hD : 0 < D) (hC : 1 ≤ C)
    (arch : ∀ (v : InfinitePlace K) i, v (raw i) ≤ C * (⨆ k, v (affineLift param k)) ^ b)
    (finite : ∀ (v : FinitePlace K) i, v ((D : K) * raw i) ≤ (⨆ k, v (affineLift param k)) ^ b) :
    absAffLogHeight raw ≤ Real.log D + Real.log C + b * absAffLogHeight param := by
  classical
  let a (v : AbsoluteValue K ℝ) := ⨆ k, v (affineLift param k)
  let u (v : AbsoluteValue K ℝ) := ⨆ k, v (affineLift raw k)
  let n := Module.finrank ℚ K
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  have hd : (D:K) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hc₀ := zero_lt_one.trans_le hC
  have arch' (v : InfinitePlace K) : u v.val ≤ C*(a v.val)^b := by
    apply ciSup_le; intro i
    cases i with
    | none =>
      simpa [a, affineLift, InfinitePlace.coe_apply] using one_le_mul_of_one_le_of_one_le hC
        (one_le_pow₀ (one_le_iSup_affineLift v.val param) (n:=b))
    | some i => exact arch v i
  have finite' (v : FinitePlace K) : v (D:K)*u v.val ≤ (a v.val)^b := by
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ v (affineLift raw k))
    change v _ * (⨆ k, v (affineLift raw k)) ≤ _
    rw [← hi]
    cases i with
    | none =>
      simpa [a, affineLift, FinitePlace.coe_apply] using (finite_nat v D).trans
        (one_le_pow₀ (one_le_iSup_affineLift v.val param) (n:=b))
    | some i => simpa [a, affineLift,map_mul, FinitePlace.coe_apply] using finite v i
  have hu : Function.HasFiniteMulSupport (fun v : FinitePlace K ↦ u v.val) :=
    hasFiniteMulSupport_iSup_affineLift raw
  have ha : Function.HasFiniteMulSupport (fun v : FinitePlace K ↦ a v.val) :=
    hasFiniteMulSupport_iSup_affineLift param
  have hdv := FinitePlace.hasFiniteMulSupport hd
  have hf : (∏ᶠ v : FinitePlace K, v (D:K)) * (∏ᶠ v : FinitePlace K, u v.val) ≤
      (∏ᶠ v : FinitePlace K, a v.val)^b := by
    rw [← finprod_mul_distrib hdv hu, finprod_pow ha]
    apply finprod_le_finprod₀ (hdv.mul hu) (fun v ↦ mul_nonneg (apply_nonneg v.val _)
      (iSup_affineLift_nonneg v.val raw)) _ finite'
    exact ha.pow b
  have hi : (∏ v : InfinitePlace K, (u v.val)^v.mult) ≤
      C^n * (∏ v : InfinitePlace K, (a v.val)^v.mult)^b := by
    calc
      _ ≤ ∏ v : InfinitePlace K, (C*(a v.val)^b)^v.mult :=
        prod_le_prod₀ (fun v _ ↦ pow_nonneg (iSup_affineLift_nonneg v.val raw) _)
          (fun v _ ↦ pow_le_pow_left₀ (iSup_affineLift_nonneg v.val raw) (arch' v) _)
      _ = _ := by simp_rw [mul_pow, pow_right_comm (a _ ) b]; rw [prod_mul_distrib,
                       prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, prod_pow]
  have pf := NumberField.prod_abs_eq_one hd
  have dinf (v : InfinitePlace K) : v (D:K) = D := by
    rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
  simp_rw [dinf] at pf
  rw [prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq] at pf
  have mulbd : mulAffHeight raw ≤ (D:ℝ)^n * C^n * (mulAffHeight param)^b := by
    rw [mulAffHeight_eq, mulAffHeight_eq, mul_pow]
    change (∏ v : InfinitePlace K, (u v.val)^v.mult) * (∏ᶠ v : FinitePlace K, u v.val) ≤
      (D:ℝ)^n*C^n*((∏ v : InfinitePlace K, (a v.val)^v.mult)^b * (∏ᶠ v : FinitePlace K, a v.val)^b)
    calc
      _ = (D:ℝ)^n * ((∏ v : InfinitePlace K, (u v.val)^v.mult) *
          ((∏ᶠ v : FinitePlace K, v (D:K)) * (∏ᶠ v : FinitePlace K, u v.val))) := by
            have h := congrArg (fun z : ℝ ↦ z * (∏ v : InfinitePlace K, (u v.val)^v.mult) *
                (∏ᶠ v : FinitePlace K, u v.val)) pf
            simp only [one_mul] at h
            simpa only [mul_assoc,mul_left_comm,mul_comm,n] using h.symm
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left (mul_le_mul hi hf
          (mul_nonneg (finprod_nonneg fun v ↦ apply_nonneg v.val _)
            (finprod_nonneg fun v ↦ iSup_affineLift_nonneg v.val raw))
          (mul_nonneg (pow_nonneg hc₀.le _) (pow_nonneg (prod_nonneg fun v _ ↦
            pow_nonneg (iSup_affineLift_nonneg v.val param) _) _))) (by positivity)).trans_eq
        ring
  have logs := Real.log_le_log (mulAffHeight_pos raw) mulbd
  rw [Real.log_mul (by positivity) (pow_pos (mulAffHeight_pos param) b).ne',
      Real.log_mul (by positivity) (pow_pos hc₀ n).ne', Real.log_pow, Real.log_pow,
          Real.log_pow] at logs
  change Real.log (mulAffHeight raw) / n ≤ _ + _ + _ * (Real.log (mulAffHeight param) / n)
  rw [div_le_iff₀ hn]
  convert logs using 1
  field_simp



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jetDen_log (b t : ℕ)
    (rs : ∀ n : ℕ, Real.log ((Icc 1 n).lcm id : ℕ) ≤ (1.03883:ℝ)*n) :
    Real.log (jetDen b t) ≤ b*Real.log 3 + 1.03883*t*(1+Real.log b) := by
  have positive (n : ℕ) : (0:ℝ) < ((Icc 1 n).lcm id : ℕ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by simp [Finset.lcm_eq_zero_iff])
  have denom (j : Fin b) : Real.log ((Icc 1 (t/(j.val+1))).lcm id : ℕ) ≤
      (1.03883*t)*((j.val:ℝ)+1)⁻¹ := by
    apply (rs _).trans
    convert mul_le_mul_of_nonneg_left (Nat.cast_div_le (α:=ℝ) (m:=t) (n:=j.val+1)) (by norm_num :
      (0:ℝ) ≤ 1.03883) using 1
    push_cast; rw [div_eq_mul_inv]; ring
  have harmonic' : ∑ j : Fin b, ((j.val:ℝ)+1)⁻¹ ≤ 1+Real.log b := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((j:ℝ)+1)⁻¹)]
    simpa [harmonic] using harmonic_le_one_add_log b
  simp only [jetDen, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_ofNat]
  rw [Real.log_mul (by positivity) (prod_pos (fun _ _ ↦ positive _)).ne', Real.log_pow,
    Real.log_prod (fun _ _ ↦ (positive _).ne')]
  apply add_le_add_right
  apply (sum_le_sum (fun j _ ↦ denom j)).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left harmonic' (by positivity)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_column_height (row : ℤ) (sign : Bool) (p : Fin 2 → K) (M : ℝ)
    (hr : 2 * |(row : ℝ) + 1 / 3| ≤ M) (a b t : ℕ)
    (rs : ∀ n : ℕ, Real.log ((Icc 1 n).lcm id : ℕ) ≤ (1.03883:ℝ)*n) :
    absAffLogHeight (fun ij : Fin (a+1) × Fin (b+1) ↦
      hexRawJet row (if sign then 1 else -1) (p 0) (p 1) ij.1 ij.2 t) ≤
        t*(Real.log 4+1.03883*(1+Real.log b)) +
        b*(absAffLogHeight p + Real.log (3*(M+4))) := by
  let s : K := if sign then 1 else -1
  let raw := fun ij : Fin (a+1) × Fin (b+1) ↦ hexRawJet row s (p 0) (p 1) ij.1 ij.2 t
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  have hc : 1 ≤ (4:ℝ)^t*(M+4)^b := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith))
  have bound := height_of_local_budgets raw p (jetDen b t) b _ (jetDen_pos b t) hc
  apply (bound ?_ ?_).trans
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_mul (by norm_num : (3:ℝ)≠0) (by positivity)]
    linarith only [jetDen_log b t rs]
  · intro v ij
    let A := ⨆ k, v (affineLift p k)
    have hA : 1 ≤ A := one_le_iSup_affineLift v.val p
    have hs : ‖v.embedding s‖ ≤ 1 := by cases sign <;> simp [s]
    change v (hexRawJet row s (p 0) (p 1) ij.1 ij.2 t) ≤ _
    rw [← InfinitePlace.norm_embedding_eq, hex_raw_map]
    apply (hex_raw_arch row _ _ _ M A hA hs
      (by rw [InfinitePlace.norm_embedding_eq]; exact apply_le_iSup_affineLift v.val p 0)
      (by rw [InfinitePlace.norm_embedding_eq]; exact apply_le_iSup_affineLift v.val p 1)
      hr ij.1 ij.2 t).trans
    have h1 : 1 ≤ (M+4)*A := one_le_mul_of_one_le_of_one_le (by linarith) hA
    have hb : ij.2.val ≤ b := Nat.le_of_lt_succ ij.2.isLt
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hb) (by positivity : (0:ℝ) ≤
        4^t)).trans_eq
    rw [mul_pow,mul_assoc]
  · intro v ij
    have hs : v s ≤ 1 := by cases sign <;> simp [s]
    exact hex_raw_finite v row s _ _ _ (one_le_iSup_affineLift v.val p) hs
      (apply_le_iSup_affineLift v.val p 0) (apply_le_iSup_affineLift v.val p 1)
      ij.1 ij.2 b t (Nat.le_of_lt_succ ij.2.isLt)

end
end GammaMeasure

end
end

-- 来源单元：GammaHexGerm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
namespace GammaMeasure
open PowerSeries Finset
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
abbrev hexKernel (K : Type*) [Field K] := PowerSeries.mk (fun n ↦ (hexKernelCoeff n : K))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_kernel_ode :
    derivative (hexKernel K) - C 4 * (X^3 * derivative (hexKernel K)) =
      C 6 * (X^2 * hexKernel K) := by
  ext n
  rw [map_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul', coeff_derivative]
  cases n with
  | zero => norm_num [hexKernel,hexKernelCoeff]
  | succ n =>
    cases n with
    | zero => norm_num [hexKernel,hexKernelCoeff]
    | succ n =>
      cases n with
      | zero => norm_num [hexKernel,hexKernelCoeff,Nat.centralBinom]
      | succ n =>
        simp only [hexKernel, coeff_mk, Nat.cast_add, Nat.cast_one, le_add_iff_nonneg_left, zero_le,
            ↓reduceIte, Nat.reduceSubDiff, coeff_derivative]
        have hn : ((n:K)+3+1)*(hexKernelCoeff (n+1+3):K) =
            (4*((n:K)+1)+6)*(hexKernelCoeff (n+1):K) := by
          exact_mod_cast hex_kernel_recurrence (n+1)
        simp only [show n+1+3=n+3+1 by omega] at hn
        linear_combination hn

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem series_eq_of_derivative {f g : K⟦X⟧}
    (h : derivative f = derivative g) (h0 : coeff 0 f = coeff 0 g) : f = g := by
  ext n
  cases n with
  | zero => exact h0
  | succ n =>
    have he := congrArg (coeff (R:=K) n) h
    simp only [coeff_derivative] at he
    exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n) he

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_kernel_square :
    (1 - C (4:K) * X^3) * hexKernel K ^ 2 = 1 := by
  apply series_eq_of_derivative
  · have he := hex_kernel_ode (K:=K)
    norm_num [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, derivative_X] at he ⊢
    simp only [map_ofNat] at he ⊢
    linear_combination 2 * hexKernel K * he
  · norm_num [coeff_zero_eq_constantCoeff,hexKernel,hexKernelCoeff]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_kernel_unique (B : K⟦X⟧) (hb : coeff 0 B = 1)
    (hsq : (1 - C (4 : K) * X ^ 3) * B ^ 2 = 1) : B = hexKernel K := by
  have h₁ := hex_kernel_square (K:=K)
  have hz : (1-C (4:K)*X^3)*(B-hexKernel K)*(B+hexKernel K) = 0 := by
    linear_combination hsq - h₁
  rcases mul_eq_zero.mp hz with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rw [h,zero_mul] at hsq; exact (zero_ne_one hsq).elim
    · exact sub_eq_zero.mp h
  · have h := congrArg (coeff (R:=K) 0) h
    rw [coeff_zero_eq_constantCoeff] at hb
    norm_num [hexKernel,hexKernelCoeff,hb] at h



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_vertical_identification (row : ℤ) (s x y : K) (B Z : K⟦X⟧)
    (hb : coeff 0 B = 1) (hsq : (1 - C (4 : K) * X ^ 3) * B ^ 2 = 1)
    (hz : coeff 0 Z = -2 * ((row : K) + 1 / 3) * x)
    (hd : derivative Z = C s * (C y + X) * B) : Z = hexVertical row s x y := by
  rw [hex_kernel_unique _ hb hsq] at hd
  exact series_eq_of_derivative (hd.trans (hex_primitive_ode row s x y).symm)
    (hz.trans (by simp [hexVertical,hexLinear]))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_row_budget (row : ℤ) (M : ℝ) (hr : |(row : ℝ)| ≤ (M - 1) / 2) :
    2 * |(row : ℝ) + 1/3| ≤ M := by
  have h := abs_add_le (row:ℝ) (1/3:ℝ)
  rw [abs_of_nonneg (by norm_num : 0 ≤ (1/3:ℝ))] at h
  linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_distinct_rows {K : Type*} [Field K] [CharZero K] (s x y : K) (hx : x ≠ 0) :
    Function.Injective (fun row : ℤ ↦ coeff 0 (hexVertical row s x y)) := by
  intro row row' he
  simp only [hexVertical,hexLinear,coeff_mk] at he
  have h := mul_right_cancel₀ hx he
  have hi : (row:K) = row' := by linear_combination -(1/2:K) * h
  exact_mod_cast hi



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_parameter_coeff (V : ℂ⟦X⟧) (atZero : coeff 0 V = 0)
    (unit : ‖coeff 1 V‖ ≤ 1) (ode : derivative (derivative V) = C 6 * V ^ 2) (n : ℕ) :
    ‖coeff n V‖ ≤ 8^(n-1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp [atZero]
    rcases n with _ | n
    · simpa using unit
    have recur := congrArg (coeff (R:=ℂ) n) ode
    rw [coeff_C_mul] at recur
    simp only [coeff_derivative,pow_two,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at recur
    have le8 (k : ℕ) (hk : k ≤ n) : ‖coeff k V‖ ≤ 8^k :=
      (ih k (by omega)).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    have prodBound : ‖∑ l ∈ range (n+1), coeff l V * coeff (n-l) V‖ ≤ (n+1)*8^n := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _l ∈ range (n+1), (8:ℝ)^n := by
          apply sum_le_sum; intro l hl
          have hl' : l ≤ n := by simpa using hl
          rw [norm_mul]
          exact (mul_le_mul (le8 l hl') (le8 _ (Nat.sub_le _ _)) (norm_nonneg _) (by
              positivity)).trans_eq
            (by rw [← pow_add]; congr 1; omega)
        _ = _ := by simp
    have hnorm := congrArg norm recur
    have toR (k : ℕ) : ‖(k:ℂ)+1‖ = k+1 := by simpa using Complex.norm_natCast (k+1)
    simp only [norm_mul,toR] at hnorm
    norm_num at hnorm
    have h := mul_le_mul_of_nonneg_left prodBound (by norm_num : (0:ℝ) ≤ 6)
    rw [← hnorm] at h
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have h' : ‖coeff (n+1+1) V‖ * ((n:ℝ)+1+1) ≤ 6*8^n := by
      apply le_of_mul_le_mul_right (a:= (n:ℝ)+1) _ (by positivity)
      convert h using 1
      ring
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 8) n,
      norm_nonneg (coeff (n+1+1) V), mul_nonneg (norm_nonneg (coeff (n+1+1) V)) hn]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_parameter_mass (V : ℂ⟦X⟧) (atZero : coeff 0 V = 0)
    (unit : ‖coeff 1 V‖ ≤ 1) (ode : derivative (derivative V) = C 6 * V ^ 2) (t : ℕ) :
    ∑ l ∈ range (t+1), ‖coeff l V‖ / 16^l ≤ 1/8 := by
  rw [sum_range_succ']; simp only [atZero,norm_zero,zero_div,add_zero]
  have h := sum_le_sum (s:=range t) (fun n _ ↦
    div_le_div_of_nonneg_right (hex_parameter_coeff V atZero unit ode (n+1)) (by positivity :
      (0:ℝ) ≤ 16^(n+1)))
  apply h.trans
  simp only [Nat.add_sub_cancel]
  have eq (n:ℕ) : (8:ℝ)^n/16^(n+1) = (1/16)*(1/2)^n := by
    rw [pow_succ, ← show (8:ℝ)/16 = 1/2 by norm_num, div_pow]; ring
  simp_rw [eq]
  rw [← mul_sum]
  have geom := geom_sum_mul (1/2:ℝ) t
  linarith [pow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) t]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scaled_power_coeff (S V : ℂ⟦X⟧) (W : ℝ) (hW : 0 ≤ W)
    (hS : ∀ n, ‖coeff n S‖ ≤ 16 ^ n * W)
    (mass : ∀ n, ∑ k ∈ range (n + 1), ‖coeff k V‖ / 16 ^ k ≤ 1 / 8) (l t : ℕ) :
    ‖coeff t (S*V^l)‖ ≤ 16^t*W*(1/8:ℝ)^l := by
  induction l generalizing t with
  | zero => simpa using hS t
  | succ l ih =>
    rw [pow_succ,mul_comm (V^l) V, ← mul_assoc, mul_right_comm S V (V^l), mul_comm _ V,
      coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ k ∈ range (t+1), (16^t*W*(1/8:ℝ)^l)*(‖coeff k V‖/16^k) := by
        apply sum_le_sum; intro k hk
        have le : k ≤ t := by simpa using hk
        rw [norm_mul]
        apply (mul_le_mul_of_nonneg_left (ih (t-k)) (norm_nonneg _)).trans_eq
        rw [show (16:ℝ)^t = 16^(t-k)*16^k by rw [← pow_add,Nat.sub_add_cancel le]]
        field_simp
      _ ≤ _ := by
        rw [← mul_sum,pow_succ]
        apply (mul_le_mul_of_nonneg_left (mass t) (by positivity)).trans_eq
        ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_sigma_coeff (S V : ℂ⟦X⟧) (W : ℝ) (hW : 0 ≤ W)
    (hS : ∀ n, ‖coeff n S‖ ≤ 16 ^ n * W)
    (atZero : coeff 0 V = 0) (unit : ‖coeff 1 V‖ ≤ 1)
    (ode : derivative (derivative V) = C 6 * V ^ 2) (l t : ℕ) :
    ‖coeff t (S*V^l)‖ ≤ 16^t*W*(1/8:ℝ)^l :=
  scaled_power_coeff S V W hW hS (hex_parameter_mass V atZero unit ode) l t



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scaled_jet_subst {K : Type*} [Field K] (S V F : K⟦X⟧)
    (h0 : coeff 0 V = 0) (t : ℕ) :
    coeff t (S * subst V F) =
      ∑ l ∈ range (t+1), coeff t (S*V^l) * coeff l F := by
  have const0 : constantCoeff V = 0 := by simpa only [coeff_zero_eq_constantCoeff] using h0
  have hV := HasSubst.of_constantCoeff_zero' const0
  have trunc (n : ℕ) (hn : n ≤ t) : coeff n (subst V F) =
      ∑ l ∈ range (t+1), coeff l F * coeff n (V^l) := by
    rw [coeff_subst' hV]; simp only [smul_eq_mul]
    apply finsum_eq_sum_of_support_subset
    intro l hl
    change l ∈ range (t+1)
    by_contra outside
    have hlt : n < l := by simp at outside; omega
    have hz := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr const0) l) n hlt
    exact hl (by simp [hz])
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ q ∈ range (t+1), ∑ l ∈ range (t+1),
        coeff q S * (coeff l F * coeff (t-q) (V^l)) := by
      apply sum_congr rfl; intro q _
      rw [trunc _ (Nat.sub_le _ _),mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl; intro l _
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_mul]
      apply sum_congr rfl; intros; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scaled_jet_diagonal {K : Type*} [Field K] (S V : K⟦X⟧) (h0 : coeff 0 V = 0) (t : ℕ) :
    coeff t (S*V^t) = coeff 0 S * (coeff 1 V)^t := by
  obtain ⟨U,hU⟩ := X_dvd_iff.mpr (show constantCoeff V = 0 by
    simpa only [coeff_zero_eq_constantCoeff] using h0)
  rw [hU,mul_pow,show S * (X^t * U^t) = X^t*(S*U^t) by ring,coeff_X_pow_mul',
    ite_eq_left le_rfl,Nat.sub_self,coeff_succ_X_mul,coeff_zero_eq_constantCoeff]
  simp



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scaled_jet_kernel {K : Type*} [Field K] (S V F : K⟦X⟧)
    (h0 : coeff 0 V = 0) (h1 : coeff 1 V ≠ 0) (hs : coeff 0 S ≠ 0) (T : ℕ) :
    (∀ n < T, coeff n (S*subst V F) = 0) ↔ (∀ n < T, coeff n F = 0) := by
  constructor
  · intro h n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have step := h n hn
      rw [scaled_jet_subst _ _ _ h0, sum_range_succ, scaled_jet_diagonal S V h0] at step
      have hz : (∑ l ∈ range n, coeff n (S*V^l)*coeff l F) = 0 := by
        apply sum_eq_zero; intro l hl
        have lt := mem_range.mp hl
        rw [ih l lt (lt.trans hn),mul_zero]
      rw [hz,zero_add] at step
      exact (mul_eq_zero.mp step).resolve_left (mul_ne_zero hs (pow_ne_zero _ h1))
  · intro h n hn
    rw [scaled_jet_subst _ _ _ h0]
    apply sum_eq_zero; intro l hl
    rw [h l ((Nat.le_of_lt_succ (mem_range.mp hl)).trans_lt hn),mul_zero]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_composed_error (row : ℤ) (s x y x' y' : ℂ) (M δ W : ℝ)
    (hs : ‖s‖ ≤ 1) (hx : ‖x‖ ≤ 4) (hy : ‖y‖ ≤ 4) (hx' : ‖x'‖ ≤ 4) (hy' : ‖y'‖ ≤ 4)
    (dx : ‖x - x'‖ ≤ δ) (dy : ‖y - y'‖ ≤ δ) (hr : 2 * |(row : ℝ) + 1 / 3| ≤ M)
    (S V : ℂ⟦X⟧) (hW : 0 ≤ W) (sigma : ∀ n, ‖coeff n S‖ ≤ 16 ^ n * W)
    (vz : coeff 0 V = 0) (unit : ‖coeff 1 V‖ ≤ 1)
    (ode : derivative (derivative V) = C 6 * V ^ 2) (i j b t : ℕ) (hj : j ≤ b) :
    ‖coeff t (S * subst V (X^i*(hexVertical row s x y)^j)) -
       ∑ l ∈ range (t+1), coeff t (S*V^l) * hexRawJet row s x' y' i j l‖ ≤
      (8/7)*64^t*W*(b*(4*(M+4))^b)*δ := by
  have hd := (norm_nonneg _).trans dx
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  rw [scaled_jet_subst _ _ _ vz, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply hex_leibniz_error t _ _ _ _ _ hW (by positivity) hd
  · intro l _; exact hex_sigma_coeff S V W hW sigma vz unit ode l t
  · intro l _
    exact (hex_raw_error row s x y x' y' M δ hs hx hy hx' hy' dx dy hr i j b l hj).trans_eq
      (by ring)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_sigma_taylor {S : ℂ⟦X⟧} {f : ℂ → ℂ} {z : ℂ} {R W : ℝ}
    (hW : 0 ≤ W) (analytic : DiffContOnCl ℂ f (Metric.ball z 1)) (node : ‖z‖ + 1 ≤ R)
    (bound : ∀ w : ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ W)
    (taylor : ∀ n, coeff n S = iteratedDeriv n f z / (n.factorial : ℂ)) (n : ℕ) :
    ‖coeff n S‖ ≤ 16^n*W := by
  rw [taylor]
  exact (normalized_jet_at_node n analytic node bound).trans
    (le_mul_of_one_le_left hW (one_le_pow₀ (by norm_num)))

end
end GammaMeasure

end
end

