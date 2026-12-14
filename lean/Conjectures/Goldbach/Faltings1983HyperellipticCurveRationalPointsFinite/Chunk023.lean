import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk022

-- FaltRothLeadingCoefficient
section
namespace DotFaltRothLeadingCoefficient
open MvPowerSeries
theorem exists_rectangular_minimal {R : Type*} [Semiring R]
    (S : MvPowerSeries (Fin 2) R) (J : Fin 2 →₀ ℕ) (hJ : coeff J S ≠ 0) :
    ∃ K ≤ J, coeff K S ≠ 0 ∧
      ∀ L ≤ K, L ≠ K → coeff L S = 0 := by
  classical
  let P (n : ℕ) := ∃ K : Fin 2 →₀ ℕ, K ≤ J ∧ coeff K S ≠ 0 ∧ K 0+K 1=n
  have hP : ∃ n, P n := ⟨J 0+J 1,J,le_rfl,hJ,rfl⟩
  obtain ⟨K,hKJ,hKS,hKn⟩ := Nat.find_spec hP
  refine ⟨K,hKJ,hKS,?_⟩
  intro L hLK hne
  by_contra hLS
  have hmin : Nat.find hP ≤ L 0+L 1 := Nat.find_min' hP ⟨L,hLK.trans hKJ,hLS,rfl⟩
  have h0 := hLK 0
  have h1 := hLK 1
  have H0 : L 0 = K 0 := by omega
  have H1 : L 1 = K 1 := by omega
  apply hne
  apply Finsupp.ext
  intro i
  fin_cases i
  · exact H0
  · exact H1
theorem coeff_mul_of_rectangular_minimal {R : Type*} [Semiring R]
    (U S : MvPowerSeries (Fin 2) R) (K : Fin 2 →₀ ℕ)
    (hK : ∀ L ≤ K, L ≠ K → coeff L S = 0) :
    coeff K (U*S) = constantCoeff U * coeff K S := by
  classical
  rw [coeff_mul]
  refine (Finset.sum_eq_single (0,K) ?_ ?_).trans ?_
  · rintro ⟨P,Q⟩ hpq hn
    have hsum : P+Q=K := Finset.mem_antidiagonal.mp hpq
    have hq : Q ≤ K := by
      intro i
      have H := congrArg (fun f : Fin 2 →₀ ℕ => f i) hsum
      simp only [Finsupp.add_apply] at H
      omega
    have hqK : Q ≠ K := by
      intro e
      have hP : P = 0 := by
        apply Finsupp.ext
        intro i
        have H := congrArg (fun f : Fin 2 →₀ ℕ => f i) hsum
        simp only [e,Finsupp.add_apply,Finsupp.zero_apply] at H ⊢
        omega
      exact hn (Prod.ext hP e)
    rw [hK Q hq hqK,mul_zero]
  · intro H
    exact (H (Finset.mem_antidiagonal.mpr (zero_add K))).elim
  · rw [coeff_zero_eq_constantCoeff]
theorem rectangular_minimal_mul_unit {R : Type*} [Semiring R]
    (U S : MvPowerSeries (Fin 2) R) (K : Fin 2 →₀ ℕ)
    (hU : IsUnit (constantCoeff U)) (hKS : coeff K S ≠ 0)
    (hK : ∀ L ≤ K, L ≠ K → coeff L S = 0) :
    coeff K (U*S) ≠ 0 ∧ ∀ L ≤ K, L ≠ K → coeff L (U*S) = 0 := by
  constructor
  · rw [coeff_mul_of_rectangular_minimal U S K hK]
    intro H
    obtain ⟨u,hu⟩ := hU
    have H' := congrArg (fun z : R => (↑(u⁻¹) : R)*z) H
    rw [← hu,← mul_assoc,Units.inv_mul,mul_zero,one_mul] at H'
    exact hKS H'
  · intro L hLK hne
    have hmin (M : Fin 2 →₀ ℕ) (hML : M ≤ L) (_ : M ≠ L) : coeff M S = 0 := by
      apply hK M (hML.trans hLK)
      intro h
      apply hne
      exact le_antisymm hLK (h ▸ hML)
    rw [coeff_mul_of_rectangular_minimal U S L hmin,hK L hLK hne,mul_zero]
end DotFaltRothLeadingCoefficient
end

-- FaltMinimalJetFullGraphFactor
section
namespace DotFaltRothLeadingCoefficient
open MvPowerSeries
theorem minimal_jet_full_graph_factor {K : Type*} [Field K]
    (U S τ G : MvPowerSeries (Fin 2) K) (J : Fin 2 →₀ ℕ) (m : ℕ)
    (hτ : constantCoeff τ ≠ 0)
    (hS : coeff J S ≠ 0)
    (hJ : ∀ I ≤ J, I ≠ J → coeff I S = 0)
    (hProduct : U*S = τ^m*G) (hU : constantCoeff U ≠ 0) :
    (∀ I ≤ J, I ≠ J → coeff I G = 0) ∧ coeff J G ≠ 0 ∧
      constantCoeff U * coeff J S = (constantCoeff τ)^m * coeff J G := by
  have hpow : constantCoeff (τ^m) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hτ
  have hA := rectangular_minimal_mul_unit U S J (isUnit_iff_ne_zero.mpr hU) hS hJ
  have hInv : IsUnit (constantCoeff ((τ^m)⁻¹)) := by
    rw [constantCoeff_inv]
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hpow)
  have hLeft : (τ^m)⁻¹ * (U*S) = G := by
    rw [hProduct,← mul_assoc, MvPowerSeries.inv_mul_cancel _ hpow,one_mul]
  have hB := rectangular_minimal_mul_unit ((τ^m)⁻¹) (U*S) J hInv hA.1 hA.2
  rw [hLeft] at hB
  refine ⟨hB.2,hB.1,?_⟩
  calc
    _ = coeff J (U*S) := (coeff_mul_of_rectangular_minimal U S J hJ).symm
    _ = coeff J (τ^m*G) := congrArg (coeff J) hProduct
    _ = _ := by rw [coeff_mul_of_rectangular_minimal _ _ J hB.2,map_pow]
theorem minimal_jet_full_graph_norm_bound {K : Type*} [NormedField K]
    (U S τ G : MvPowerSeries (Fin 2) K) (J : Fin 2 →₀ ℕ) (m : ℕ)
    (hτ : constantCoeff τ ≠ 0) (hS : coeff J S ≠ 0)
    (hJ : ∀ I ≤ J, I ≠ J → coeff I S = 0)
    (hProduct : U*S = τ^m*G) (hU : constantCoeff U ≠ 0)
    (C : ℝ) (hC : ‖coeff J G‖ ≤ C) :
    ‖constantCoeff U‖ * ‖coeff J S‖ ≤ ‖constantCoeff τ‖^m * C := by
  have h := (minimal_jet_full_graph_factor U S τ G J m hτ hS hJ hProduct hU).2.2
  have hn := congrArg (fun x : K => ‖x‖) h
  simp only [norm_mul,norm_pow] at hn
  rw [hn]
  exact mul_le_mul_of_nonneg_left hC (pow_nonneg (norm_nonneg _) _)
end DotFaltRothLeadingCoefficient
end

-- FaltRawMixedSeries
section
namespace DotFaltRothLeadingCoefficient
open MvPowerSeries DotFaltIntegralJet
variable {K : Type*} [CommRing K]
noncomputable def pairIndex (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j
theorem pairIndex_zero (i j : ℕ) : pairIndex i j 0 = i := by
  simp [pairIndex]
theorem pairIndex_one (i j : ℕ) : pairIndex i j 1 = j := by
  simp [pairIndex]
theorem pairIndex_eta (J : Fin 2 →₀ ℕ) : pairIndex (J 0) (J 1) = J := by
  ext i
  fin_cases i
  · exact pairIndex_zero _ _
  · exact pairIndex_one _ _
noncomputable def rawMixedSeries {R : Type*} [CommRing R]
    (d : ℕ) (z : Fin 4 → R) (P : FourPoly) : MvPowerSeries (Fin 2) R :=
  fun J => evalFour z (freeMixed d (J 0) (J 1) P)
theorem coeff_rawMixedSeries_index (d : ℕ) (J : Fin 2 →₀ ℕ) (z : Fin 4 → K) (P : FourPoly) :
    coeff J (rawMixedSeries d z P) = evalFour z (freeMixed d (J 0) (J 1) P) := rfl
theorem coeff_rawMixedSeries (d i j : ℕ) (z : Fin 4 → K) (P : FourPoly) :
    coeff (pairIndex i j) (rawMixedSeries d z P) = evalFour z (freeMixed d i j P) := by
  rw [coeff_rawMixedSeries_index,pairIndex_zero,pairIndex_one]
theorem choose_rectangular_minimal_mixed (d i j : ℕ) (z : Fin 4 → K) (P : FourPoly)
    (h : evalFour z (freeMixed d i j P) ≠ 0) :
    ∃ i' ≤ i, ∃ j' ≤ j,
      evalFour z (freeMixed d i' j' P) ≠ 0 ∧
      ∀ a ≤ i', ∀ b ≤ j', (a,b) ≠ (i',j') →
        evalFour z (freeMixed d a b P) = 0 := by
  have h0 : coeff (pairIndex i j) (rawMixedSeries d z P) ≠ 0 := by
    rwa [coeff_rawMixedSeries]
  obtain ⟨L,hL,hne,hvan⟩ := exists_rectangular_minimal _ _ h0
  refine ⟨L 0, ?_, L 1, ?_, hne, ?_⟩
  · simpa only [pairIndex_zero] using hL 0
  · simpa only [pairIndex_one] using hL 1
  · intro a ha b hb hab
    rw [← coeff_rawMixedSeries]
    apply hvan
    · intro k
      fin_cases k
      · change pairIndex a b 0 ≤ L 0
        rwa [pairIndex_zero]
      · change pairIndex a b 1 ≤ L 1
        rwa [pairIndex_one]
    · intro e
      apply hab
      exact Prod.ext
        ((pairIndex_zero a b).symm.trans (congrArg (fun T : Fin 2 →₀ ℕ => T 0) e))
        ((pairIndex_one a b).symm.trans (congrArg (fun T : Fin 2 →₀ ℕ => T 1) e))
theorem rawMixedSeries_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (d : ℕ) (z : Fin 4 → R) (P : FourPoly) :
    MvPowerSeries.map f (rawMixedSeries d z P) = rawMixedSeries d (f ∘ z) P := by
  ext J
  rw [MvPowerSeries.coeff_map,coeff_rawMixedSeries_index,coeff_rawMixedSeries_index]
  change (f.comp (evalFour z)) (freeMixed d (J 0) (J 1) P) =
    evalFour (f ∘ z) (freeMixed d (J 0) (J 1) P)
  have h : f.comp (evalFour z) = evalFour (f ∘ z) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalFour, RingHom.comp_apply]
    · intro k
      simp [evalFour, RingHom.comp_apply]
  rw [h]
end DotFaltRothLeadingCoefficient
end

-- FaltNestedSeriesEquiv
section
noncomputable section
open Finsupp Finset Function
namespace MvPowerSeries
section CommSemiring
variable {σ R : Type*} [CommSemiring R]
section dotOptionEquivLeft
variable (R σ) in
private def optionFunLeft (p : MvPowerSeries (Option σ) R) : PowerSeries (MvPowerSeries σ R) :=
  .mk fun n ↦ fun x ↦ p.coeff (x.optionElim n)
private lemma coeff_coeff_optionFunLeft (p : MvPowerSeries (Option σ) R) (n : ℕ) (x : σ →₀ ℕ) :
    coeff x (PowerSeries.coeff n (optionFunLeft σ R p)) = coeff (x.optionElim n) p := by
  let F : ℕ → MvPowerSeries σ R := fun m y => p.coeff (y.optionElim m)
  have hf : PowerSeries.coeff n (optionFunLeft σ R p) = F n := PowerSeries.coeff_mk n F
  calc
    _ = coeff x (F n) := congrArg (fun q : MvPowerSeries σ R => coeff x q) hf
    _ = _ := by rfl
private theorem optionFunLeft_monomial (x : Option σ →₀ ℕ) (r : R) :
    optionFunLeft σ R (monomial x r) = PowerSeries.monomial (x none) (monomial x.some r) := by
  classical
  ext n y
  rw [PowerSeries.coeff_monomial, coeff_coeff_optionFunLeft, coeff_monomial]
  split_ifs with h1 h2 h3
  · simp [← h1]
  · absurd h2
    rw [← optionElim_apply_none n, h1]
  · replace h1 : ¬ y = x.some := fun h ↦ by
      absurd h1; ext u
      cases u <;> simp_all
    rw [coeff_monomial, ite_eq_right h1]
  · rw [coeff_zero]
private lemma optionFunLeft_mul (p q : MvPowerSeries (Option σ) R) :
    optionFunLeft σ R (p * q) = optionFunLeft σ R p * optionFunLeft σ R q := by
  classical
  ext k x
  simp only [coeff_coeff_optionFunLeft, coeff_mul, PowerSeries.coeff_mul, map_sum, sum_sigma']
  refine sum_bij (fun y _ ↦ ⟨(y.1 none, y.2 none), (y.1.some, y.2.some)⟩) ?_ ?_ ?_ ?_
  · intros; simp_all [Finsupp.ext_iff]
  · intros; ext t <;> cases t
    all_goals simp_all [Finsupp.ext_iff]
  · rintro ⟨⟨m, n⟩, ⟨u, v⟩⟩ h
    suffices ∃ a b, (a none = m ∧ b none = n) ∧ a.some = u ∧ a + b = optionElim k x ∧
      b.some = v by simpa
    use u.optionElim m, v.optionElim n
    suffices optionElim m u + optionElim n v = optionElim k x by simp_all
    ext t; cases t <;> simp_all [Finsupp.ext_iff]
  · intros; simp_all [Finsupp.ext_iff]
variable (R σ) in
private def optionInvFunLeft (p : PowerSeries (MvPowerSeries σ R)) :
    MvPowerSeries (Option σ) R := fun x ↦ (p.coeff (x none)).coeff x.some
private lemma coeff_optionInvFunLeft (p : PowerSeries (MvPowerSeries σ R)) (x : Option σ →₀ ℕ) :
    coeff x (optionInvFunLeft σ R p) = (p.coeff (x none)).coeff x.some := rfl
variable (R σ) in
def dotOptionEquivLeft : MvPowerSeries (Option σ) R ≃ₐ[R] PowerSeries (MvPowerSeries σ R) where
  toFun := optionFunLeft σ R
  invFun := optionInvFunLeft σ R
  left_inv _ := by ext; simp [coeff_optionInvFunLeft, coeff_coeff_optionFunLeft]
  right_inv _ := by ext; simp [coeff_optionInvFunLeft, coeff_coeff_optionFunLeft]
  map_mul' := optionFunLeft_mul
  map_add' _ _ := by ext; simp [coeff_coeff_optionFunLeft]
  commutes' := by
    simpa [MvPowerSeries.algebraMap_apply, PowerSeries.C] using
      optionFunLeft_monomial (0 : Option σ →₀ ℕ)
lemma coeff_coeff_dotOptionEquivLeft (p : MvPowerSeries (Option σ) R) (n : ℕ) (x : σ →₀ ℕ) :
    coeff x (PowerSeries.coeff n (dotOptionEquivLeft σ R p)) = coeff (x.optionElim n) p :=
  coeff_coeff_optionFunLeft ..
theorem dotOptionEquivLeft_monomial (x : Option σ →₀ ℕ) (r : R) :
    dotOptionEquivLeft σ R (monomial x r) = PowerSeries.monomial (x none) (monomial x.some r) :=
  optionFunLeft_monomial ..
@[simp]
lemma dotOptionEquivLeft_X_some (i : σ) :
    dotOptionEquivLeft σ R (X (Option.some i)) = (PowerSeries.C (X i)) := by
  have : (optionElim 0 (single i 1)) = single (Option.some i) 1 := by
    classical
    ext a; cases a <;> simp [single_apply]
  simpa [← X_def, PowerSeries.monomial_eq_C_mul_X_pow, this] using
    dotOptionEquivLeft_monomial (single (Option.some i) 1 : Option σ →₀ ℕ) (1 : R)
@[simp]
lemma dotOptionEquivLeft_X_none : dotOptionEquivLeft σ R (X none) = PowerSeries.X := by
  simpa [PowerSeries.monomial_eq_C_mul_X_pow, ← X_def] using
    dotOptionEquivLeft_monomial (single none 1 : Option σ →₀ ℕ) (1 : R)
@[simp]
lemma dotOptionEquivLeft_C (r : R) : (dotOptionEquivLeft σ R) (C r) = PowerSeries.C (C r) := by
  simpa using dotOptionEquivLeft_monomial (0 : Option σ →₀ ℕ) (r : R)
end dotOptionEquivLeft
section dotFinSuccEquiv
variable {n : ℕ}
private lemma embDomain_finSuccEquiv_cons {M : Type*} [AddCommMonoid M] {n : ℕ} (i : M)
    (x : Fin n →₀ M) : embDomain (finSuccEquiv n).toEmbedding (cons i x) = optionElim i x := by
  ext a; cases a <;> simp [embDomain_eq_mapDomain]
variable (n R) in
def dotFinSuccEquiv : MvPowerSeries (Fin (n + 1)) R ≃ₐ[R] PowerSeries (MvPowerSeries (Fin n) R) :=
  (renameEquiv R (finSuccEquiv n)).trans (dotOptionEquivLeft (Fin n) R)
theorem coeff_coeff_dotFinSuccEquiv (p : MvPowerSeries (Fin (n + 1)) R) {k : ℕ} {x : Fin n →₀ ℕ} :
    coeff x (PowerSeries.coeff k (dotFinSuccEquiv R n p)) = coeff (x.cons k) p := by
  suffices coeff x (PowerSeries.coeff k (dotOptionEquivLeft (Fin n) R
    (rename (finSuccEquiv n) p))) = coeff (Finsupp.cons k x) p by simpa [dotFinSuccEquiv]
  simp_rw [← Equiv.coe_toEmbedding, coeff_coeff_dotOptionEquivLeft, ← embDomain_finSuccEquiv_cons,
    coeff_embDomain_rename]
@[simp]
theorem dotFinSuccEquiv_X_zero : dotFinSuccEquiv R n (X 0) = .X := by
  ext k x
  simp_rw [coeff_coeff_dotFinSuccEquiv, PowerSeries.coeff_X, coeff_X, cons_eq_single_zero_iff]
  split_ifs with h1 h2 h3
  · simp [h1.left]
  · tauto
  · rw [coeff_one, ite_eq_right (by tauto)]
  · rw [coeff_zero]
@[simp]
theorem dotFinSuccEquiv_X_succ (j : Fin n) : dotFinSuccEquiv R n (X j.succ) = .C (X j) := by
  ext k x
  simp_rw [coeff_coeff_dotFinSuccEquiv, PowerSeries.coeff_C, coeff_X, cons_eq_single_succ_iff]
  split_ifs with h1 h2 h3
  · simp [h1.left]
  · tauto
  · rw [coeff_X, ite_eq_right (by tauto)]
  · rw [coeff_zero]
@[simp]
theorem dotFinSuccEquiv_C (r : R) : (dotFinSuccEquiv R n) (C r) = PowerSeries.C (C r) := by
  ext k x
  simp_rw [coeff_coeff_dotFinSuccEquiv, PowerSeries.coeff_C, coeff_C, ← cons_zero_zero,
    cons_injective2.eq_iff]
  split_ifs with h1 h2 h3
  · simp [h1.right]
  · tauto
  · rw [coeff_C, ite_eq_right (by tauto)]
  · rw [coeff_zero]
theorem dotFinSuccEquiv_comp_C : (MvPowerSeries.dotFinSuccEquiv R n).symm.toRingHom.comp
    (PowerSeries.C.comp MvPowerSeries.C) = MvPowerSeries.C := by
  ext1; simp [AlgEquiv.symm_apply_eq]
end dotFinSuccEquiv
end CommSemiring
end MvPowerSeries
end
end

-- FaltRawMixedNested
section
namespace DotFaltIntegralJet
open DotFaltRothLeadingCoefficient
variable {R : Type*} [CommRing R]
theorem map_freeLeft_eval (d : ℕ) (z : Fin 4 → R) (P : FourPoly) :
    PowerSeries.map (evalFour z) (freeLeft d P) = evalFour (leftVariables d z) P := by
  have h := DFunLike.congr_fun
    (evalFour_comp (PowerSeries.map (evalFour z)) (leftVariables d MvPolynomial.X)) P
  change _ = evalFour (fun i => PowerSeries.map (evalFour z) (leftVariables d MvPolynomial.X i)) _ at h
  have h' : (fun i => PowerSeries.map (evalFour z) (leftVariables d MvPolynomial.X i)) =
      leftVariables d z := by
    funext i
    fin_cases i <;> simp [leftVariables,map_jetX,map_jetY,PowerSeries.map_C,evalFour]
  rw [h'] at h
  exact h
theorem map_freeRight_eval (d : ℕ) (z : Fin 4 → R) (P : FourPoly) :
    PowerSeries.map (evalFour z) (freeRight d P) = evalFour (rightVariables d z) P := by
  have h := DFunLike.congr_fun
    (evalFour_comp (PowerSeries.map (evalFour z)) (rightVariables d MvPolynomial.X)) P
  change _ = evalFour (fun i => PowerSeries.map (evalFour z) (rightVariables d MvPolynomial.X i)) _ at h
  have h' : (fun i => PowerSeries.map (evalFour z) (rightVariables d MvPolynomial.X i)) =
      rightVariables d z := by
    funext i
    fin_cases i <;> simp [rightVariables,map_jetX,map_jetY,PowerSeries.map_C,evalFour]
  rw [h'] at h
  exact h
theorem coeff_eval_nested (d i j : ℕ) (z : Fin 4 → R) (P : FourPoly) :
    PowerSeries.coeff j (PowerSeries.coeff i
      (evalFour (leftVariables d (rightVariables d z)) P)) =
        evalFour z (freeMixed d i j P) := by
  rw [← map_freeLeft_eval, PowerSeries.coeff_map, ← map_freeRight_eval, PowerSeries.coeff_map]
  rfl
end DotFaltIntegralJet
end

-- FaltIntegralJetCurve
section
namespace DotFaltIntegralJet
open PowerSeries DotFaltAuxiliarySection
variable {R : Type*} [CommRing R]
theorem jetX_constant (x y : R) : (jetX x y).constantCoeff = x := by
  simp [jetX]
theorem jetY_constant (d : ℕ) (x y : R) : (jetY d x y).constantCoeff = y := by
  have h0 : (jetInput d x y).constantCoeff = 0 := by simp [jetInput]
  have h := constantCoeff_subst_of_constantCoeff_zero h0 (signedCatalanRoot : PowerSeries R)
  have hr : (signedCatalanRoot : PowerSeries R).constantCoeff = 1 := by
    rw [← coeff_zero_eq_constantCoeff,coeff_signedCatalanRoot_zero]
  have hs : PowerSeries.constantCoeff ((signedCatalanRoot : PowerSeries R).subst (jetInput d x y)) = 1 := by
    rw [PowerSeries.constantCoeff_eq, h, hr, map_one]
  rw [jetY,map_mul,constantCoeff_C,hs,mul_one]
theorem jet_curve (d : ℕ) (c x y : R) (hc : y^2 = x^d+c) :
    (jetY d x y)^2 = (jetX x y)^d + PowerSeries.C c := by
  let B := jetX x y
  let A := jetInput d x y
  have h0 : A.constantCoeff = 0 := by simp [A,jetInput]
  have hS := PowerSeries.HasSubst.of_constantCoeff_zero h0
  have hr : ((signedCatalanRoot : PowerSeries R).subst A)^2 = 1+4*A := by
    rw [← PowerSeries.subst_pow hS, signedCatalanRoot_sq,
      ← PowerSeries.coe_substAlgHom hS, map_add, map_mul, map_one, map_ofNat,
      PowerSeries.substAlgHom_X]
  have hsec : secantSum d B (C x) * (C x - B) = (C x)^d - B^d := by
    unfold secantSum
    exact (Commute.all (C x) B).geom_sum₂_mul d
  have hB : C x - B = -(C (4*y^2)*PowerSeries.X) := by
    dsimp [B,jetX]
    ring
  rw [hB,map_mul,map_ofNat,map_pow] at hsec
  have hbase : (C y)^2 = (C x)^d + C c := by
    rw [← map_pow,hc,map_add,map_pow]
  change (C y * (signedCatalanRoot : PowerSeries R).subst A)^2 = B^d+C c
  rw [mul_pow,hr]
  dsimp only [A,jetInput]
  linear_combination -hsec+hbase
end DotFaltIntegralJet
end

-- FaltMixedAffineFlatten
section
namespace DotFaltIntegralJet
open MvPowerSeries
variable {R : Type*} [CommRing R]
private def unitFinOne : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
private noncomputable def innerOne :
    PowerSeries R →+* MvPowerSeries (Fin 1) R :=
  (renameEquiv R unitFinOne).toRingHom
noncomputable def flattenTwo : PowerSeries (PowerSeries R) →+* MvPowerSeries (Fin 2) R :=
  (dotFinSuccEquiv R 1).symm.toRingHom.comp (PowerSeries.map innerOne)
private theorem innerOne_coeff (P : PowerSeries R) (j : ℕ) :
    coeff (Finsupp.single (0 : Fin 1) j) (innerOne P) = PowerSeries.coeff j P := by
  have h := coeff_embDomain_rename unitFinOne.toEmbedding P (Finsupp.single () j)
  simpa [innerOne,unitFinOne,PowerSeries.coeff] using h
theorem flattenTwo_coeff (P : PowerSeries (PowerSeries R)) (J : Fin 2 →₀ ℕ) :
    coeff J (flattenTwo P) = PowerSeries.coeff (J 1) (PowerSeries.coeff (J 0) P) := by
  have hJ : (Finsupp.single (0 : Fin 1) (J 1)).cons (J 0) = J := by
    ext i
    fin_cases i
    · simp
    · change (Finsupp.cons (J 0) (Finsupp.single 0 (J 1))) (Fin.succ (0:Fin 1)) = J 1
      simp only [Finsupp.cons_succ,Finsupp.single_eq_same]
  have h := coeff_coeff_dotFinSuccEquiv (flattenTwo P)
    (k:=J 0) (x:=Finsupp.single (0 : Fin 1) (J 1))
  rw [hJ] at h
  rw [←h]
  have he : dotFinSuccEquiv R 1 (flattenTwo P) = PowerSeries.map innerOne P := by
    change dotFinSuccEquiv R 1 ((dotFinSuccEquiv R 1).symm _) = _
    simp
  rw [he, PowerSeries.coeff_map,innerOne_coeff]
theorem flattenTwo_constant (P : PowerSeries (PowerSeries R)) :
    constantCoeff (flattenTwo P) = PowerSeries.constantCoeff (PowerSeries.constantCoeff P) := by
  simpa only [Finsupp.zero_apply,PowerSeries.coeff_zero_eq_constantCoeff,
    MvPowerSeries.coeff_zero_eq_constantCoeff] using flattenTwo_coeff P 0
theorem flatten_eval_nested (d : ℕ) (z : Fin 4 → R) (P : FourPoly) :
    flattenTwo (evalFour (leftVariables d (rightVariables d z)) P) =
      DotFaltRothLeadingCoefficient.rawMixedSeries d z P := by
  ext J
  rw [flattenTwo_coeff, DotFaltRothLeadingCoefficient.coeff_rawMixedSeries_index,coeff_eval_nested]
end DotFaltIntegralJet
end

-- FaltInfiniteGraphSeriesNorm
section
namespace DotFaltGraphSeriesNorm
abbrev Series := PowerSeries (PowerSeries ℝ)
noncomputable def rowMass (r : ℝ) (F : Series) (w : ℕ) : ℝ :=
  ∑' b : ℕ, |PowerSeries.coeff b (PowerSeries.coeff w F)| * r^b
noncomputable def weightedMass (r : ℝ) (F : Series) : ℝ :=
  ∑' w : ℕ, rowMass r F w * r^w
def HasFiniteMass (r : ℝ) (F : Series) : Prop :=
  (∀ w : ℕ, Summable (fun b : ℕ => |PowerSeries.coeff b (PowerSeries.coeff w F)| * r^b)) ∧
  Summable (fun w : ℕ => rowMass r F w * r^w)
theorem shift_exact (r : ℝ) (hr : 0 < r) (m : ℕ) (N G : Series)
    (hN : HasFiniteMass r N) (hF : N = (PowerSeries.X : Series)^m * G) :
    HasFiniteMass r G ∧ weightedMass r G = (r^m)⁻¹ * weightedMass r N := by
  have hcoeff (w : ℕ) :
      PowerSeries.coeff (w+m) N = PowerSeries.coeff w G := by
    rw [hF, PowerSeries.coeff_X_pow_mul]
  have hlow (w : ℕ) (hw : w < m) : PowerSeries.coeff w N = 0 := by
    rw [hF, PowerSeries.coeff_X_pow_mul']
    simp [not_le.mpr hw]
  have hmass (w : ℕ) : rowMass r N (w+m) = rowMass r G w := by
    unfold rowMass
    rw [hcoeff]
  have hrow (w : ℕ) (hw : w < m) : rowMass r N w = 0 := by
    unfold rowMass
    simp [hlow w hw]
  have ht (w : ℕ) :
      rowMass r N (w+m)*r^(w+m) = r^m*(rowMass r G w*r^w) := by
    rw [hmass,pow_add]
    ring
  have htail : Summable (fun w : ℕ => rowMass r N (w+m)*r^(w+m)) :=
    (summable_nat_add_iff m).mpr hN.2
  have hscaled : Summable (fun w : ℕ => r^m*(rowMass r G w*r^w)) := by
    simp_rw [← ht]
    exact htail
  have hpow : r^m ≠ 0 := pow_ne_zero _ hr.ne'
  have hG : HasFiniteMass r G := by
    refine ⟨?_, (summable_mul_left_iff hpow).mp hscaled⟩
    intro w
    simpa only [hcoeff] using hN.1 (w+m)
  have hpref : (∑ w ∈ Finset.range m, rowMass r N w*r^w) = 0 := by
    apply Finset.sum_eq_zero
    intro w hw
    rw [hrow w (Finset.mem_range.mp hw),zero_mul]
  have hh := hN.2.sum_add_tsum_nat_add m
  change (∑ w ∈ Finset.range m, rowMass r N w*r^w) +
    (∑' w : ℕ, rowMass r N (w+m)*r^(w+m)) = weightedMass r N at hh
  rw [hpref,zero_add] at hh
  simp_rw [ht,tsum_mul_left] at hh
  refine ⟨hG,?_⟩
  rw [← hh]
  change weightedMass r G = (r^m)⁻¹*(r^m*weightedMass r G)
  rw [← mul_assoc, inv_mul_cancel₀ hpow,one_mul]
theorem exists_graph_quotient (r : ℝ) (hr : 0 < r) (m : ℕ) (N : Series)
    (hN : HasFiniteMass r N) (hvan : ∀ w < m, PowerSeries.coeff w N = 0) :
    ∃ G : Series, N = (PowerSeries.X : Series)^m*G ∧
      HasFiniteMass r G ∧ weightedMass r G = (r^m)⁻¹*weightedMass r N := by
  obtain ⟨G,hG⟩ := PowerSeries.X_pow_dvd_iff.mpr hvan
  exact ⟨G,hG,shift_exact r hr m N G hN hG⟩
end DotFaltGraphSeriesNorm
end

-- FaltPowerSeriesMassProduct
section
namespace DotFaltPowerSeriesMass
open PowerSeries
variable {R : Type*} [NormedRing R]
noncomputable def weightedTerm (r : ℝ) (F : PowerSeries R) (n : ℕ) : ℝ :=
  ‖coeff n F‖ * r^n
noncomputable def mass (r : ℝ) (F : PowerSeries R) : ℝ :=
  ∑' n : ℕ, weightedTerm r F n
def FiniteMass (r : ℝ) (F : PowerSeries R) : Prop :=
  Summable (weightedTerm r F)
theorem weightedTerm_nonneg {r : ℝ} (hr : 0 ≤ r) (F : PowerSeries R) (n : ℕ) :
    0 ≤ weightedTerm r F n :=
  mul_nonneg (norm_nonneg _) (pow_nonneg hr _)
theorem mass_nonneg {r : ℝ} (hr : 0 ≤ r) (F : PowerSeries R) : 0 ≤ mass r F :=
  tsum_nonneg (weightedTerm_nonneg hr F)
theorem weightedTerm_mul_le {r : ℝ} (hr : 0 ≤ r) (F G : PowerSeries R) (n : ℕ) :
    weightedTerm r (F*G) n ≤ ∑ k ∈ Finset.antidiagonal n,
      weightedTerm r F k.1 * weightedTerm r G k.2 := by
  unfold weightedTerm
  rw [PowerSeries.coeff_mul]
  calc
    _ ≤ (∑ k ∈ Finset.antidiagonal n, ‖coeff k.1 F * coeff k.2 G‖) * r^n :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr _)
    _ ≤ (∑ k ∈ Finset.antidiagonal n, ‖coeff k.1 F‖ * ‖coeff k.2 G‖) * r^n :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun _ _ => norm_mul_le _ _)) (pow_nonneg hr _)
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      have H : k.1+k.2=n := Finset.mem_antidiagonal.mp hk
      rw [← H,pow_add]
      ring
theorem mul_bound {r : ℝ} (hr : 0 ≤ r) (F G : PowerSeries R)
    (hF : FiniteMass r F) (hG : FiniteMass r G) :
    FiniteMass r (F*G) ∧ mass r (F*G) ≤ mass r F * mass r G := by
  have hf : Summable (weightedTerm r F) := hF
  have hg : Summable (weightedTerm r G) := hG
  have hp := Summable.mul_of_nonneg hf hg
    (weightedTerm_nonneg hr F) (weightedTerm_nonneg hr G)
  have hc := summable_sum_mul_antidiagonal_of_summable_mul hp
  have hP : Summable (weightedTerm r (F*G)) :=
    hc.of_nonneg_of_le (weightedTerm_nonneg hr _) (weightedTerm_mul_le hr F G)
  refine ⟨hP,?_⟩
  unfold mass
  exact (hP.tsum_le_tsum (weightedTerm_mul_le hr F G) hc).trans_eq
    (hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hp).symm
theorem add_bound {r : ℝ} (hr : 0 ≤ r) (F G : PowerSeries R)
    (hF : FiniteMass r F) (hG : FiniteMass r G) :
    FiniteMass r (F+G) ∧ mass r (F+G) ≤ mass r F + mass r G := by
  have h (n : ℕ) : weightedTerm r (F+G) n ≤ weightedTerm r F n+weightedTerm r G n := by
    unfold weightedTerm
    rw [map_add,← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr _)
  have hf : Summable (weightedTerm r F) := hF
  have hg : Summable (weightedTerm r G) := hG
  have hS : Summable (fun n => weightedTerm r F n+weightedTerm r G n) := hf.add hg
  have hP : Summable (weightedTerm r (F+G)) := hS.of_nonneg_of_le (weightedTerm_nonneg hr _) h
  refine ⟨hP,?_⟩
  unfold mass
  exact (hP.tsum_le_tsum h hS).trans_eq (hf.tsum_add hg)
private theorem one_terms [NormOneClass R] (r : ℝ) :
    weightedTerm r (1 : PowerSeries R) = fun n => if n = 0 then 1 else 0 := by
  funext n
  by_cases hn : n = 0 <;> simp [weightedTerm,PowerSeries.coeff_one,hn]
theorem one_mass [NormOneClass R] (r : ℝ) :
    FiniteMass r (1 : PowerSeries R) ∧ mass r (1 : PowerSeries R) = 1 := by
  unfold FiniteMass mass
  rw [one_terms]
  exact ⟨(hasSum_ite_eq 0 (1:ℝ)).summable, (hasSum_ite_eq 0 (1:ℝ)).tsum_eq⟩
theorem pow_bound [NormOneClass R] {r : ℝ} (hr : 0 ≤ r)
    (F : PowerSeries R) (hF : FiniteMass r F) (n : ℕ) :
    FiniteMass r (F^n) ∧ mass r (F^n) ≤ (mass r F)^n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    exact ⟨(one_mass r).1,(one_mass r).2.le⟩
  | succ n ih =>
    rw [pow_succ,pow_succ]
    obtain ⟨H,h⟩ := mul_bound hr (F^n) F ih.1 hF
    exact ⟨H,h.trans (mul_le_mul_of_nonneg_right ih.2 (mass_nonneg hr F))⟩
end DotFaltPowerSeriesMass
end

-- FaltInfiniteGraphSeriesProduct
section
namespace DotFaltPowerSeriesMass
open PowerSeries
variable {R : Type*} [NormedRing R]
theorem sum_bound {ι : Type*} {r : ℝ} (hr : 0 ≤ r)
    (s : Finset ι) (F : ι → PowerSeries R) (hF : ∀ i ∈ s, FiniteMass r (F i)) :
    FiniteMass r (∑ i ∈ s, F i) ∧ mass r (∑ i ∈ s, F i) ≤ ∑ i ∈ s, mass r (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : weightedTerm r (0 : PowerSeries R) = 0 := by
      funext n
      simp [weightedTerm]
    simp [FiniteMass,mass,hzero,Pi.zero_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    have ha' := hF a (Finset.mem_insert_self _ _)
    obtain ⟨hs,hS⟩ := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    obtain ⟨hP,h⟩ := add_bound hr _ _ ha' hs
    exact ⟨hP,by linarith only [h,hS]⟩
end DotFaltPowerSeriesMass
namespace DotFaltGraphSeriesNorm
open DotFaltPowerSeriesMass
private theorem row_eq_mass (r : ℝ) (F : Series) (n : ℕ) :
    rowMass r F n = mass r (PowerSeries.coeff n F) := by
  simp only [rowMass,mass,weightedTerm,Real.norm_eq_abs]
theorem graph_mass_mul_bound (r : ℝ) (hr : 0 ≤ r) (F G : Series)
    (hF : HasFiniteMass r F) (hG : HasFiniteMass r G) :
    HasFiniteMass r (F*G) ∧ weightedMass r (F*G) ≤ weightedMass r F * weightedMass r G := by
  have HF (n : ℕ) : FiniteMass r (PowerSeries.coeff n F) := by
    change Summable (fun k => ‖PowerSeries.coeff k (PowerSeries.coeff n F)‖ * r^k)
    simpa only [Real.norm_eq_abs] using hF.1 n
  have HG (n : ℕ) : FiniteMass r (PowerSeries.coeff n G) := by
    change Summable (fun k => ‖PowerSeries.coeff k (PowerSeries.coeff n G)‖ * r^k)
    simpa only [Real.norm_eq_abs] using hG.1 n
  have hrow (n : ℕ) :
      FiniteMass r (PowerSeries.coeff n (F*G)) ∧
      rowMass r (F*G) n ≤ ∑ p ∈ Finset.antidiagonal n, rowMass r F p.1*rowMass r G p.2 := by
    have hP (p : ℕ × ℕ) := mul_bound hr _ _ (HF p.1) (HG p.2)
    rw [row_eq_mass,PowerSeries.coeff_mul]
    obtain ⟨hS,h⟩ := sum_bound hr (Finset.antidiagonal n)
      (fun p => PowerSeries.coeff p.1 F*PowerSeries.coeff p.2 G) (fun p _ => (hP p).1)
    exact ⟨hS,h.trans (Finset.sum_le_sum fun p _ => by simpa only [row_eq_mass] using (hP p).2)⟩
  let f (n : ℕ) := rowMass r F n*r^n
  let g (n : ℕ) := rowMass r G n*r^n
  have hnonneg (S : Series) (n : ℕ) : 0 ≤ rowMass r S n*r^n := by
    rw [row_eq_mass]
    exact mul_nonneg (mass_nonneg hr _) (pow_nonneg hr _)
  have hf : Summable f := hF.2
  have hg : Summable g := hG.2
  have hp := Summable.mul_of_nonneg hf hg (hnonneg F) (hnonneg G)
  have hc := summable_sum_mul_antidiagonal_of_summable_mul hp
  have hle (n : ℕ) : rowMass r (F*G) n*r^n ≤
      ∑ p ∈ Finset.antidiagonal n, f p.1*g p.2 := by
    refine (mul_le_mul_of_nonneg_right (hrow n).2 (pow_nonneg hr _)).trans_eq ?_
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp'
    have H : p.1+p.2=n := Finset.mem_antidiagonal.mp hp'
    dsimp [f,g]
    rw [← H,pow_add]
    ring
  have hS : Summable (fun n => rowMass r (F*G) n*r^n) :=
    hc.of_nonneg_of_le (hnonneg _) hle
  refine ⟨⟨fun n => ?_, hS⟩,?_⟩
  · have htail : Summable (fun k => ‖PowerSeries.coeff k (PowerSeries.coeff n (F*G))‖ * r^k) := (hrow n).1
    simpa only [Real.norm_eq_abs] using htail
  · exact (hS.tsum_le_tsum hle hc).trans_eq
      (hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hp).symm
end DotFaltGraphSeriesNorm
end

-- FaltArchMassBase
section
namespace DotFaltPowerSeriesMass
open PowerSeries
open scoped BigOperators
variable {R : Type*} [NormedRing R]
theorem finiteMass_C (r : ℝ) (a : R) :
    FiniteMass r (C a : PowerSeries R) ∧ mass r (C a : PowerSeries R) = ‖a‖ := by
  have h : weightedTerm r (C a : PowerSeries R) = fun n => if n=0 then ‖a‖ else 0 := by
    funext n
    by_cases hn : n=0 <;> simp [weightedTerm,PowerSeries.coeff_C,hn]
  unfold FiniteMass mass
  rw [h]
  exact ⟨(hasSum_ite_eq 0 ‖a‖).summable,(hasSum_ite_eq 0 ‖a‖).tsum_eq⟩
theorem finiteMass_X [NormOneClass R] (r : ℝ) :
    FiniteMass r (X : PowerSeries R) ∧ mass r (X : PowerSeries R) = r := by
  have h : weightedTerm r (X : PowerSeries R) = fun n => if n=1 then r else 0 := by
    funext n
    by_cases hn : n=1 <;> simp [weightedTerm,PowerSeries.coeff_X,hn]
  unfold FiniteMass mass
  rw [h]
  exact ⟨(hasSum_ite_eq 1 r).summable,(hasSum_ite_eq 1 r).tsum_eq⟩
theorem coeff_mass_le {r : ℝ} (hr : 0≤r) (F : PowerSeries R) (hF : FiniteMass r F) (n : ℕ) :
    ‖coeff n F‖*r^n ≤ mass r F :=
  hF.le_tsum n (fun i _ => weightedTerm_nonneg hr F i)
noncomputable def truncMass (r : ℝ) (N : ℕ) (F : PowerSeries R) : ℝ :=
  ∑ n ∈ Finset.range N, weightedTerm r F n
theorem trunc_mass_eq (r : ℝ) (N : ℕ) (F : PowerSeries R) :
    FiniteMass r (trunc N F : PowerSeries R) ∧
      mass r (trunc N F : PowerSeries R) = truncMass r N F := by
  have h (n : ℕ) : weightedTerm r (trunc N F : PowerSeries R) n =
      if n ∈ Finset.range N then weightedTerm r F n else 0 := by
    simp only [weightedTerm,Polynomial.coeff_coe,coeff_trunc,Finset.mem_range]
    split <;> simp
  have H : HasSum (weightedTerm r (trunc N F : PowerSeries R)) (truncMass r N F) := by
    have hz : ∀ n ∉ Finset.range N, weightedTerm r (trunc N F : PowerSeries R) n = 0 := by
      intro n hn
      rw [h,ite_eq_right hn]
    have hs : HasSum (weightedTerm r (trunc N F : PowerSeries R))
        (∑ n ∈ Finset.range N, weightedTerm r (trunc N F : PowerSeries R) n) :=
      hasSum_sum_of_ne_finset_zero hz
    have he : (∑ n ∈ Finset.range N, weightedTerm r (trunc N F : PowerSeries R) n) =
        truncMass r N F := by
      unfold truncMass
      exact Finset.sum_congr rfl fun n hn => by rw [h,ite_eq_left hn]
    exact he ▸ hs
  exact ⟨H.summable,H.tsum_eq⟩
end DotFaltPowerSeriesMass
end

-- FaltArchTruncMassProduct
section
namespace DotFaltPowerSeriesMass
open PowerSeries
variable {R : Type*} [NormedCommRing R]
theorem truncMass_le_mass {r : ℝ} (hr : 0≤r) (N : ℕ) (F : PowerSeries R) (h : FiniteMass r F) :
    truncMass r N F ≤ mass r F :=
  h.sum_le_tsum (Finset.range N) (fun i _ => weightedTerm_nonneg hr F i)
theorem truncMass_congr {N : ℕ} {F G : PowerSeries R} (r : ℝ) (h : trunc N F = trunc N G) :
    truncMass r N F = truncMass r N G := by
  unfold truncMass
  exact Finset.sum_congr rfl (fun n hn => by
    have hc := congrArg (fun f : Polynomial R => f.coeff n) h
    rw [coeff_trunc,coeff_trunc,ite_eq_left (Finset.mem_range.mp hn),
      ite_eq_left (Finset.mem_range.mp hn)] at hc
    simp only [weightedTerm,hc])
theorem truncMass_mul_bound {r : ℝ} (hr : 0≤r) (N : ℕ) (F G : PowerSeries R) :
    truncMass r N (F*G) ≤ truncMass r N F * truncMass r N G := by
  let Ft := (trunc N F : PowerSeries R)
  let Gt := (trunc N G : PowerSeries R)
  have htr := trunc_trunc_mul_trunc (n:=N) F G
  have he : truncMass r N (F*G) = truncMass r N (Ft*Gt) :=
    truncMass_congr r htr.symm
  have hF := trunc_mass_eq r N F
  have hG := trunc_mass_eq r N G
  have ht := mul_bound hr Ft Gt hF.1 hG.1
  rw [he,←hF.2,←hG.2]
  exact (truncMass_le_mass hr _ _ ht.1).trans ht.2
end DotFaltPowerSeriesMass
end

-- FaltArchRectMass
section
namespace DotFaltArchRootMass
open Polynomial
open scoped BigOperators
theorem finiteSeriesSeminorm_C {R : Type*} [CommRing R] [Nontrivial R]
    (μ : RingSeminorm R) (r : ℝ) (hr : 0≤r) (h1 : μ 1≤1) (N : ℕ) (hN : 0<N) (a : R) :
    finiteSeriesSeminorm μ r hr h1 N hN (PowerSeries.C a) = μ a := by
  rw [finiteSeriesSeminorm_coeffs,Finset.sum_eq_single 0]
  · simp
  · intro n _ hn
    simp [PowerSeries.coeff_C,hn]
  · intro hn
    exact (hn (Finset.mem_range.mpr hN)).elim
noncomputable def realInnerMass (r : ℝ) (hr : 0≤r) (j : ℕ) : RingSeminorm (PowerSeries ℝ) :=
  finiteSeriesSeminorm (normRingSeminorm ℝ) r hr (by change ‖(1:ℝ)‖≤1; norm_num) (j+1) (by omega)
noncomputable def realRectMass (r s : ℝ) (hr : 0≤r) (hs : 0≤s) (i j : ℕ) :
    RingSeminorm (PowerSeries (PowerSeries ℝ)) :=
  finiteSeriesSeminorm (realInnerMass s hs j) r hr
    (by unfold realInnerMass; rw [finiteSeriesSeminorm_one]; change ‖(1:ℝ)‖≤1; norm_num) (i+1) (by omega)
theorem realRectMass_one (r s : ℝ) (hr : 0≤r) (hs : 0≤s) (i j : ℕ) :
    realRectMass r s hr hs i j 1=1 := by
  have h : realRectMass r s hr hs i j 1=realInnerMass s hs j 1 :=
    finiteSeriesSeminorm_one _ _ _ _ _ _
  rw [h]
  have he : realInnerMass s hs j 1 = normRingSeminorm ℝ 1 :=
    finiteSeriesSeminorm_one _ _ _ _ _ _
  rw [he]
  change ‖(1:ℝ)‖=1
  norm_num
theorem realRectMass_coefficient (r s : ℝ) (hr : 0≤r) (hs : 0≤s) (F : PowerSeries (PowerSeries ℝ))
    (i j : ℕ) :
    ‖PowerSeries.coeff j (PowerSeries.coeff i F)‖*r^i*s^j≤realRectMass r s hr hs i j F := by
  let μ := realInnerMass s hs j
  have hI : μ (PowerSeries.coeff i F)*r^i ≤ realRectMass r s hr hs i j F := by
    unfold realRectMass
    rw [finiteSeriesSeminorm_coeffs]
    exact Finset.single_le_sum (f := fun n => μ (PowerSeries.coeff n F)*r^n)
      (fun n _ => mul_nonneg (apply_nonneg _ _) (pow_nonneg hr _)) (Finset.mem_range.mpr (by omega))
  have hJ : ‖PowerSeries.coeff j (PowerSeries.coeff i F)‖*s^j ≤ μ (PowerSeries.coeff i F) := by
    change _ ≤ finiteSeriesSeminorm (normRingSeminorm ℝ) s hs _ _ _ _
    rw [finiteSeriesSeminorm_coeffs]
    exact Finset.single_le_sum (f := fun n => ‖PowerSeries.coeff n (PowerSeries.coeff i F)‖*s^n)
      (fun n _ => mul_nonneg (norm_nonneg _) (pow_nonneg hs _)) (Finset.mem_range.mpr (by omega))
  calc
    _ = (‖PowerSeries.coeff j (PowerSeries.coeff i F)‖*s^j)*r^i := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hJ (pow_nonneg hr _)).trans hI
theorem realRectMass_left (r s : ℝ) (hr : 0≤r) (hs : 0≤s) (i j : ℕ) (F : PowerSeries ℝ) :
    realRectMass r s hr hs i j (PowerSeries.map PowerSeries.C F) =
      DotFaltPowerSeriesMass.truncMass r (i+1) F := by
  unfold realRectMass
  rw [finiteSeriesSeminorm_coeffs]
  unfold DotFaltPowerSeriesMass.truncMass
  apply Finset.sum_congr rfl
  intro k _
  rw [PowerSeries.coeff_map]
  unfold realInnerMass
  rw [finiteSeriesSeminorm_C]
  rfl
theorem realRectMass_right (r s : ℝ) (hr : 0≤r) (hs : 0≤s) (i j : ℕ) (F : PowerSeries ℝ) :
    realRectMass r s hr hs i j (PowerSeries.C F) =
      DotFaltPowerSeriesMass.truncMass s (j+1) F := by
  unfold realRectMass
  rw [finiteSeriesSeminorm_C]
  unfold realInnerMass
  rw [finiteSeriesSeminorm_coeffs]
  rfl
end DotFaltArchRootMass
end

-- FaltArchQuotientMassBound
section
namespace DotFaltArchRootMass
open DotFaltIntegralJet DotFaltRothLeadingCoefficient MvPowerSeries
variable {R : Type*} [CommRing R]
theorem real_full_graph_via_quotient_mass
    (μ : RingSeminorm R) (r s : ℝ) (hr : 0<r) (hs : 0<s)
    (J : Fin 2 →₀ ℕ) (m : ℕ)
    (E : R →+* PowerSeries (PowerSeries ℝ))
    (hE : ∀ a, realRectMass r s hr.le hs.le (J 0) (J 1) (E a) ≤ μ a)
    (τ U N : R) (hdiv : τ^m ∣ U*N)
    (D B : ℝ) (hD : 0<D) (hShift : ∀ a, μ (τ^m*a)=D*μ a)
    (hbound : μ (U*N)≤B)
    (hτ : constantCoeff (flattenTwo (E τ)) ≠ 0)
    (hU : constantCoeff (flattenTwo (E U)) ≠ 0)
    (hN : coeff J (flattenTwo (E N)) ≠ 0)
    (hmin : ∀ I ≤ J, I≠J → coeff I (flattenTwo (E N))=0) :
    ‖constantCoeff (flattenTwo (E U))‖ * ‖coeff J (flattenTwo (E N))‖ *
      (r^(J 0)*s^(J 1)) ≤
    ‖constantCoeff (flattenTwo (E τ))‖^m*(B/D) := by
  obtain ⟨G,hG⟩ := hdiv
  have hμ : μ G≤B/D := by
    rw [le_div_iff₀ hD,mul_comm]
    rwa [hG,hShift] at hbound
  have hgeom : 0<r^(J 0)*s^(J 1) := by positivity
  have hg := (realRectMass_coefficient r s hr.le hs.le (E G) (J 0) (J 1)).trans
    ((hE G).trans hμ)
  have hc : ‖coeff J (flattenTwo (E G))‖ ≤ (B/D)/(r^(J 0)*s^(J 1)) := by
    rw [le_div_iff₀ hgeom,flattenTwo_coeff]
    simpa only [mul_assoc] using hg
  have heq := congrArg (flattenTwo.comp E) hG
  have heq' : flattenTwo (E U)*flattenTwo (E N) =
      (flattenTwo (E τ))^m*flattenTwo (E G) := by
    simpa only [map_mul,map_pow,RingHom.comp_apply] using heq
  have h := minimal_jet_full_graph_norm_bound (flattenTwo (E U)) (flattenTwo (E N))
    (flattenTwo (E τ)) (flattenTwo (E G)) J m hτ hN hmin heq' hU _ hc
  have hh := mul_le_mul_of_nonneg_right h hgeom.le
  rwa [mul_assoc (‖constantCoeff (flattenTwo (E τ))‖^m),div_mul_cancel₀ _ hgeom.ne'] at hh
end DotFaltArchRootMass
end

-- FaltGraphSaturationBoth
section
open Polynomial
namespace DotFaltGraphSaturation
noncomputable section
variable {R K S : Type*} [CommRing R] [CommRing K] [CommRing S]
abbrev GraphBase (R : Type*) [CommRing R] (m : ℕ) := Trunc R[X] m
def baseX (R : Type*) [CommRing R] (m : ℕ) : GraphBase R m :=
  AdjoinRoot.of _ (X : R[X])
def baseW (R : Type*) [CommRing R] (m : ℕ) : GraphBase R m :=
  AdjoinRoot.root _
abbrev GraphFirst (R : Type*) [CommRing R] (m d : ℕ) (a : GraphBase R m) :=
  AdjoinRoot (X^d - C a)
abbrev GraphBoth (R : Type*) [CommRing R] (m d : ℕ) (a b : GraphBase R m) :=
  AdjoinRoot (X^d - C (AdjoinRoot.of (X^d - C a) b))
def bothOf (m d : ℕ) (a b : GraphBase R m) :
    GraphBase R m →+* GraphBoth R m d a b :=
  (AdjoinRoot.of _).comp (AdjoinRoot.of _)
def bothFirst (m d : ℕ) (a b : GraphBase R m) : GraphBoth R m d a b :=
  AdjoinRoot.of _ (AdjoinRoot.root (X^d - C a))
def bothSecond (m d : ℕ) (a b : GraphBase R m) : GraphBoth R m d a b :=
  AdjoinRoot.root _
theorem bothFirst_pow (m d : ℕ) (a b : GraphBase R m) :
    (bothFirst m d a b)^d = bothOf m d a b a := by
  simp only [bothFirst, bothOf, RingHom.comp_apply, ← map_pow, rootPower_eq]
theorem bothSecond_pow (m d : ℕ) (a b : GraphBase R m) :
    (bothSecond m d a b)^d = bothOf m d a b b := rootPower_eq _ _
theorem bothW_pow (m d : ℕ) (a b : GraphBase R m) :
    (bothOf m d a b (baseW R m))^m = 0 := by
  rw [←map_pow]
  change bothOf m d a b ((AdjoinRoot.root ((X : R[X][X])^m))^m) = 0
  rw [trunc_root_pow,map_zero]
def bothLift (m d : ℕ) (a b : GraphBase R m) (f : GraphBase R m →+* S)
    (y z : S) (hy : y^d = f a) (hz : z^d = f b) :
    GraphBoth R m d a b →+* S :=
  rootPowerLift (rootPowerLift f y d a hy) z d (AdjoinRoot.of _ b)
    (by simpa [rootPowerLift] using hz)
@[simp] theorem bothLift_of (m d : ℕ) (a b : GraphBase R m) (f : GraphBase R m →+* S)
    (y z : S) (hy : y^d = f a) (hz : z^d = f b) (r : GraphBase R m) :
    bothLift m d a b f y z hy hz (bothOf m d a b r) = f r := by
  simp [bothLift,bothOf,rootPowerLift]
@[simp] theorem bothLift_first (m d : ℕ) (a b : GraphBase R m) (f : GraphBase R m →+* S)
    (y z : S) (hy : y^d = f a) (hz : z^d = f b) :
    bothLift m d a b f y z hy hz (bothFirst m d a b) = y := by
  simp [bothLift,bothFirst,rootPowerLift]
@[simp] theorem bothLift_second (m d : ℕ) (a b : GraphBase R m) (f : GraphBase R m →+* S)
    (y z : S) (hy : y^d = f a) (hz : z^d = f b) :
    bothLift m d a b f y z hy hz (bothSecond m d a b) = z := by
  simp [bothLift,bothSecond,rootPowerLift]
end
end DotFaltGraphSaturation
end

-- FaltGraphSaturationBaseChange
section
open Polynomial
namespace DotFaltGraphSaturation
noncomputable section
variable {R K : Type*} [CommRing R] [CommRing K]
def baseMap (f : R →+* K) (m : ℕ) : GraphBase R m →+* GraphBase K m :=
  truncMap (Polynomial.mapRingHom f) m
theorem baseMap_inj (f : R →+* K) (hf : Function.Injective f) (m : ℕ) :
    Function.Injective (baseMap f m) :=
  truncMap_inj _ (Polynomial.map_injective f hf) m
@[simp] theorem baseMap_X (f : R →+* K) (m : ℕ) :
    baseMap f m (baseX R m) = baseX K m := by
  simp [baseMap, baseX, truncMap]
@[simp] theorem baseMap_W (f : R →+* K) (m : ℕ) :
    baseMap f m (baseW R m) = baseW K m :=
  truncMap_root _ _
def bothMap (m d : ℕ) (a b : GraphBase R m) (f : GraphBase R m →+* GraphBase K m) :
    GraphBoth R m d a b →+* GraphBoth K m d (f a) (f b) :=
  AdjoinRoot.map (rootPowerMap f d a) _ _ (by simp [rootPowerMap])
private theorem monic_same_map_inj {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Injective f) (p : A[X]) (q : B[X])
    (hp : p.Monic) (h : p.map f = q) (hq : q ∣ p.map f) :
    Function.Injective (AdjoinRoot.map f p q hq) := by
  subst q
  exact monic_adjoinRoot_map_injective f hf _ hp
theorem bothMap_inj (m d : ℕ) (hd : 0 < d) (a b : GraphBase R m)
    (f : GraphBase R m →+* GraphBase K m) (hf : Function.Injective f) :
    Function.Injective (bothMap m d a b f) := by
  unfold bothMap
  exact monic_same_map_inj _ (rootPowerMap_inj f hf d hd a) _ _
    (monic_X_pow_sub_C _ hd.ne') (by simp [rootPowerMap]) _
@[simp] theorem bothMap_of (m d : ℕ) (a b : GraphBase R m)
    (f : GraphBase R m →+* GraphBase K m) (r : GraphBase R m) :
    bothMap m d a b f (bothOf m d a b r) = bothOf m d (f a) (f b) (f r) := by
  simp [bothMap,bothOf,rootPowerMap]
@[simp] theorem bothMap_first (m d : ℕ) (a b : GraphBase R m)
    (f : GraphBase R m →+* GraphBase K m) :
    bothMap m d a b f (bothFirst m d a b) = bothFirst m d (f a) (f b) := by
  simp [bothMap,bothFirst,rootPowerMap]
@[simp] theorem bothMap_second (m d : ℕ) (a b : GraphBase R m)
    (f : GraphBase R m →+* GraphBase K m) :
    bothMap m d a b f (bothSecond m d a b) = bothSecond m d (f a) (f b) := by
  simp [bothMap,bothSecond]
end
end DotFaltGraphSaturation
end

-- FaltRawAuxiliaryGraphMembership
section
namespace DotFaltActualTensorJet
open DotFaltIntegralJet DotFaltActualAntidiagonal DotFaltAffineCatalan DotFaltOverlap
open DotFaltAuxiliarySection
open scoped TensorProduct
theorem raw_auxiliary_graph_membership
    {S : Type*} [CommRing S] [Algebra ℚ S]
    {g A B : ℕ} (c : ℚ) (w : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator c w ∈ (affineAntidiagonalIdeal g c)^m)
    (z : Fin 4 → S)
    (hL : z 1 ^ 2 = z 0 ^ (2*g+1) + algebraMap ℚ S c)
    (hR : z 3 ^ 2 = z 2 ^ (2*g+1) + algebraMap ℚ S c)
     :
    evalFour z (freeColumnNumerator w) ∈ (Ideal.span ({z 2-z 0, z 3+z 1} : Set S))^m := by
  let L := curveEval g c (z 0) (z 1) hL
  let R' := curveEval g c (z 2) (z 3) hR
  let E := (liftQ L R').toRingHom
  have hcoords (n : Fin 4) : E (actualVariables g c n) = z n := by
    fin_cases n <;> simp [E,L,R',actualVariables,pair_eval_left,pair_eval_right,curveEval_x,curveEval_y]
  have hcomp : E (evalFour (actualVariables g c) (freeColumnNumerator w)) =
      evalFour z (freeColumnNumerator w) := by
    have h := DFunLike.congr_fun (evalFour_comp E (actualVariables g c)) (freeColumnNumerator w)
    change _ = evalFour (fun n => E (actualVariables g c n)) (freeColumnNumerator w) at h
    rwa [funext hcoords] at h
  let E' : AffineProduct g c →+* S := E
  have hcomp' : E' (evalFour (actualVariables g c) (freeColumnNumerator w)) =
      evalFour z (freeColumnNumerator w) := hcomp
  have hx : E' (affinePairRight g c (x (affine g c)) -
      affinePairLeft g c (x (affine g c))) = z 2-z 0 := by
    rw [map_sub]
    exact congrArg₂ Sub.sub (hcoords 2) (hcoords 0)
  have hy : E' (affinePairRight g c (y (affine g c)) +
      affinePairLeft g c (y (affine g c))) = z 3+z 1 := by
    rw [map_add]
    exact congrArg₂ Add.add (hcoords 3) (hcoords 1)
  have h := Ideal.mem_map_of_mem E' hN
  rw [Ideal.map_pow, affineAntidiagonalIdeal, Ideal.map_span, Set.image_pair,
    hx, hy, ← eval_freeColumnNumerator c w, hcomp'] at h
  exact h
end DotFaltActualTensorJet
end

-- FaltGraphSaturationAffine
section
open Polynomial
namespace DotFaltGraphSaturation
noncomputable section
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
variable {S : Type*} [CommRing S]
set_option maxHeartbeats 1000000 in
theorem auxiliary_first_pivot_nilpotent {g A B : ℕ}
    (c : ℤ) (v : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) v ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y z t : S) (hL : y^2 = x^(2*g+1)+(c:S))
    (hR : t^2 = z^(2*g+1)+(c:S)) (hw : (z-x)^m = 0) :
    (t-y)^m * evalFour (![x,y,z,t] : Fin 4 → S) (freeColumnNumerator v) = 0 := by
  let X₀ := baseX ℤ m
  let W₀ := baseW ℤ m
  let a := X₀^(2*g+1) + (c:GraphBase ℤ m)
  let b := (X₀+W₀)^(2*g+1) + (c:GraphBase ℤ m)
  let D := GraphBoth ℤ m 2 a b
  let ψ : GraphBase ℤ m →+* GraphBase ℚ m := baseMap (Int.castRingHom ℚ) m
  let K := GraphBoth ℚ m 2 (ψ a) (ψ b)
  let F : D →+* K := bothMap m 2 a b ψ
  have hF : Function.Injective F := bothMap_inj m 2 (by decide) a b ψ
    (baseMap_inj _ Rat.intCast_injective m)
  let X : D := bothOf m 2 a b X₀
  let W : D := bothOf m 2 a b W₀
  let Y : D := bothFirst m 2 a b
  let T : D := bothSecond m 2 a b
  let N : D := evalFour (![X,Y,X+W,T] : Fin 4 → D) (freeColumnNumerator v)
  have hY : Y^2 = X^(2*g+1)+(c:D) := by
    dsimp [Y]
    rw [bothFirst_pow]
    simp only [a,map_add,map_pow,map_intCast,X]
  have hT : T^2 = (X+W)^(2*g+1)+(c:D) := by
    dsimp [T]
    rw [bothSecond_pow]
    simp only [b,map_add,map_pow,map_intCast,X,W]
  have hYK : (F Y)^2 = (F X)^(2*g+1)+algebraMap ℚ K (c:ℚ) := by
    simpa only [map_pow,map_add,map_intCast] using congrArg F hY
  have hTK : (F T)^2 = (F (X+W))^(2*g+1)+algebraMap ℚ K (c:ℚ) := by
    simpa only [map_pow,map_add,map_intCast] using congrArg F hT
  have hmem := raw_auxiliary_graph_membership (c:ℚ) v m hN
    (![F X,F Y,F (X+W),F T] : Fin 4 → K) hYK hTK
  have hcomp : F N = evalFour (![F X,F Y,F (X+W),F T] : Fin 4 → K)
      (freeColumnNumerator v) := by
    change F (evalFour (![X,Y,X+W,T] : Fin 4 → D) _) = _
    have hmap := DFunLike.congr_fun (evalFour_comp F (![X,Y,X+W,T] : Fin 4 → D))
      (freeColumnNumerator v)
    change _ = evalFour (fun i => F ((![X,Y,X+W,T] : Fin 4 → D) i)) _ at hmap
    have hv : (fun i => F ((![X,Y,X+W,T] : Fin 4 → D) i)) = ![F X,F Y,F (X+W),F T] := by
      funext i
      fin_cases i <;> rfl
    rwa [hv] at hmap
  have hdiff : F (X+W) - F X = F W := calc
    _ = (F X + F W) - F X := congrArg (fun u : K => u-F X) (F.map_add X W)
    _ = _ := by abel
  have hb : F W ∣ F (T-Y) * F (T+Y) := by
    have hsec := secant_identity (2*g+1) (algebraMap ℚ K (c:ℚ))
      (F X) (F Y) (F (X+W)) (F T) hYK hTK
    refine ⟨secantSum (2*g+1) (F X) (F (X+W)), ?_⟩
    calc
      _ = (F T - F Y) * (F T + F Y) :=
        congrArg₂ (fun s t : K => s*t) (F.map_sub T Y) (F.map_add T Y)
      _ = secantSum (2*g+1) (F X) (F (X+W)) * (F (X+W)-F X) := hsec
      _ = _ := (congrArg (fun u : K => secantSum (2*g+1) (F X) (F (X+W)) * u) hdiff).trans (mul_comm _ _)
  have hn : F N ∈ (Ideal.span ({F W,F (T+Y)} : Set K))^m := by
    change evalFour (![F X,F Y,F (X+W),F T] : Fin 4 → K) (freeColumnNumerator v) ∈
      (Ideal.span ({F (X+W)-F X,F T+F Y} : Set K))^m at hmem
    simpa only [← hcomp, hdiff, ← F.map_add T Y] using hmem
  have hz := pivot_nilpotent_descent F hF W (T+Y) (T-Y) N m
    (bothW_pow m 2 a b) hb hn
  let E₀ : GraphBase ℤ m →+* S :=
    truncLift (Polynomial.eval₂RingHom (Int.castRingHom S) x) (z-x) m hw
  have hx : E₀ X₀ = x := by simp [E₀, X₀, baseX,truncLift]
  have hww : E₀ W₀ = z-x := by simp [E₀,W₀,baseW,truncLift]
  have ha : y^2 = E₀ a := by simpa only [a,map_add,map_pow,map_intCast,hx] using hL
  have hbb : t^2 = E₀ b := by
    have he : x+(z-x)=z := by abel
    simpa only [b,map_add,map_pow,map_intCast,hx,hww,he] using hR
  let E : D →+* S := bothLift m 2 a b E₀ y t ha hbb
  have hx' : E X = x := (bothLift_of m 2 a b E₀ y t ha hbb X₀).trans hx
  have hw' : E W = z-x := (bothLift_of m 2 a b E₀ y t ha hbb W₀).trans hww
  have hy' : E Y = y := bothLift_first ..
  have ht' : E T = t := bothLift_second ..
  have hcomp' : E N = evalFour (![x,y,z,t] : Fin 4 → S) (freeColumnNumerator v) := by
    change E (evalFour (![X,Y,X+W,T] : Fin 4 → D) _) = _
    have hmap := DFunLike.congr_fun (evalFour_comp E (![X,Y,X+W,T] : Fin 4 → D))
      (freeColumnNumerator v)
    change _ = evalFour (fun i => E ((![X,Y,X+W,T] : Fin 4 → D) i)) _ at hmap
    have hv : (fun i => E ((![X,Y,X+W,T] : Fin 4 → D) i)) = ![x,y,z,t] := by
      funext i
      fin_cases i
      · exact hx'
      · exact hy'
      · change E (X+W) = z
        rw [map_add,hx',hw']
        ring
      · exact ht'
    rwa [hv] at hmap
  simpa only [map_mul,map_pow,map_sub,map_zero,ht',hy',hcomp'] using congrArg E hz
end
end DotFaltGraphSaturation
end

-- FaltGraphSaturationAffineDvd
section
namespace DotFaltGraphSaturation
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
variable {S : Type*} [CommRing S]
theorem auxiliary_first_pivot_dvd {g A B : ℕ}
    (c : ℤ) (v : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) v ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y z t : S) (hL : y^2 = x^(2*g+1)+(c:S))
    (hR : t^2 = z^(2*g+1)+(c:S)) :
    (z-x)^m ∣ (t-y)^m * evalFour (![x,y,z,t] : Fin 4 → S) (freeColumnNumerator v) := by
  let I : Ideal S := Ideal.span ({(z-x)^m} : Set S)
  let f := Ideal.Quotient.mk I
  have hw : (f z-f x)^m = 0 := by
    rw [←map_sub, ←map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have h := auxiliary_first_pivot_nilpotent c v m hN (f x) (f y) (f z) (f t)
    (by simpa only [map_pow,map_add,map_intCast] using congrArg f hL)
    (by simpa only [map_pow,map_add,map_intCast] using congrArg f hR) hw
  have he := DFunLike.congr_fun (evalFour_comp f (![x,y,z,t] : Fin 4 → S))
    (freeColumnNumerator v)
  change f (evalFour (![x,y,z,t] : Fin 4 → S) (freeColumnNumerator v)) =
    evalFour (fun i => f ((![x,y,z,t] : Fin 4 → S) i)) (freeColumnNumerator v) at he
  have ht : (fun i => f ((![x,y,z,t] : Fin 4 → S) i)) = ![f x,f y,f z,f t] := by
    funext i
    fin_cases i <;> rfl
  rw [ht] at he
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f ((t-y)^m * evalFour (![x,y,z,t] : Fin 4 → S) (freeColumnNumerator v)) = 0
  rw [map_mul, map_pow, map_sub, he]
  exact h
end DotFaltGraphSaturation
end
