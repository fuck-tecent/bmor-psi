import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPR02

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module TwoAdicResidueFields.PadicAlgClBase -/
section
noncomputable section

namespace Arithmetic.TwoAdicEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs


namespace padicAlgCl_5

def mk (a : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (a, -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem multiplicativeEqR (a : ℝ) (n : ℤ) : logLeNatAbs (mk a n) = a := by simp [logLeNatAbs, mk]

theorem primrecSuccIdentity_3 (a : ℝ) (n : ℤ) : primrecSucc (mk a n) = n := by simp [primrecSucc, mk]

theorem multiplicativeIdentity (γ : Γ) (h : γ ≠ 0) : γ = mk (logLeNatAbs γ) (primrecSucc γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [mk, logLeNatAbs, primrecSucc]

theorem mulEqAdd_5 (a b : ℝ) (m n : ℤ) : mk a m * mk b n = mk (a + b) (m + n) := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  show toLex ((a, -m) + (b, -n)) = toLex (a + b, -(m + n))
  simp only [Prod.mk_add_mk, neg_add]

theorem powEqMul_98 (a : ℝ) (n m : ℤ) : mk a n ^ m = mk (m * a) (m * n) := by
  simp only [mk, ← WithZero.coe_zpow, ← ofAdd_zsmul]
  congr 2
  show toLex (m • (a, -n)) = _
  simp [zsmul_eq_mul]

theorem iffWithZeroCoeLeCoe (a b : ℝ) (m n : ℤ) : mk a m ≤ mk b n ↔ a < b ∨ a = b ∧ n ≤ m := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem ackMembershipEqExp : (1 : Γ) = mk 0 0 := by
  simp [mk]; rfl

theorem maximalIdealIff_4 (γ : Γ) (h : logLeNatAbs γ = 0) : γ ≤ 1 ↔ 0 ≤ primrecSucc γ := by
  by_cases h0 : γ = 0
  · subst h0; simp [primrecSucc]
  rw [multiplicativeIdentity γ h0, h, ackMembershipEqExp, iffWithZeroCoeLeCoe, primrecSuccIdentity_3]
  simp

theorem valueNonpos_15 {γ : Γ} (h : γ ≤ 1) : logLeNatAbs γ ≤ 0 := by
  by_cases h0 : γ = 0
  · subst h0; simp [logLeNatAbs]
  rw [multiplicativeIdentity γ h0, ackMembershipEqExp, iffWithZeroCoeLeCoe] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem oneIdentity_267 {γ : Γ} (h0 : γ ≠ 0) (h1 : logLeNatAbs γ = 0) (h2 : primrecSucc γ = 0) : γ = 1 := by
  rw [multiplicativeIdentity γ h0, h1, h2, ackMembershipEqExp]

theorem primrecSuccIdentity {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (a * b) = primrecSucc a + primrecSucc b := by
  rw [multiplicativeIdentity a ha, multiplicativeIdentity b hb, mulEqAdd_5, primrecSuccIdentity_3, primrecSuccIdentity_3, primrecSuccIdentity_3]

theorem mulBoundInProof_5 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b := by
  rw [multiplicativeIdentity a ha, multiplicativeIdentity b hb, mulEqAdd_5, multiplicativeEqR, multiplicativeEqR, multiplicativeEqR]

theorem oneStrictBound_102 {γ γ' : Γ} (len : ℝ) (hg0 : γ ≠ 0) (h1 : primrecSucc γ' = -primrecSucc γ)
    (h2 : logLeNatAbs γ' = logLeNatAbs γ - len * primrecSucc γ) (h3 : γ ≤ 1 ↔ γ' ≤ 1) (h : γ < 1) : γ' < 1 := by
  refine lt_of_le_of_ne (h3.1 h.le) fun he => ?_
  have hl : logLeNatAbs γ' = 0 := by rw [he, ackMembershipEqExp, multiplicativeEqR]
  have ho : primrecSucc γ' = 0 := by rw [he, ackMembershipEqExp, primrecSuccIdentity_3]
  have subgroupZMod_3 : primrecSucc γ = 0 := by omega
  have hlg : logLeNatAbs γ = 0 := by rw [subgroupZMod_3] at h2; simp at h2; linarith
  exact (ne_of_lt h) (oneIdentity_267 hg0 hlg subgroupZMod_3)

end padicAlgCl_5

namespace padicAlgCl_5

section
variable {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]

theorem algebraMapLeOne_2 {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl 2) u) (r : PadicAlgCl 2) :
    u (algebraMap (PadicAlgCl 2) F r) ≤ 1 :=
  (maximalIdealIff_4 _ (hu.1 _)).2 (hu.2 r).ge

theorem dEqOne {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl 2) u) {g : F} (hg : g ≠ 0)
    (h : primrecSucc (u g) = 0) : u g = 1 := by
  rw [multiplicativeIdentity _ ((Valuation.ne_zero_iff u).2 hg), hu.1, h, ackMembershipEqExp]

theorem coeffIdentity_2 {D : Derivation (PadicAlgCl 2) F F} (hF : PairSpaceCondition D) {u : Valuation F Γ}
    (hu : PlaceImpl (PadicAlgCl 2) u) {π : F} (hπ : primrecSucc (u π) = 1) (g : F) (hg : D g ≠ 0) :
    primrecSucc (u g) - 1 ≤ primrecSucc (u (D g)) := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hValueNeZero : π ≠ 0 := by rintro rfl; simp [primrecSucc] at hπ
  have hValuationIdentity_40 : u π = mk 0 1 := by rw [multiplicativeIdentity _ ((Valuation.ne_zero_iff u).2 hValueNeZero), hu.1, hπ]
  set k := primrecSucc (u g) with hk
  have hugImpl : u g = mk 0 k := by rw [multiplicativeIdentity _ ((Valuation.ne_zero_iff u).2 hg0), hu.1]
  set h := g * π ^ (-k) with hh
  have hUpperRightHomIdentity : u h = 1 := by
    rw [hh, map_mul, map_zpow₀, hugImpl, hValuationIdentity_40, powEqMul_98, mulEqAdd_5, ackMembershipEqExp]
    simp
  have hDenLeH : u (D h) ≤ 1 := hF.reg u hu h hUpperRightHomIdentity.le
  have hLeAntisymmIdentity_5 : u (D π) ≤ 1 := hF.reg u hu π (by rw [hValuationIdentity_40, ackMembershipEqExp, iffWithZeroCoeLeCoe]; simp)
  have hgh : g = h * π ^ k := by
    rw [hh, mul_assoc, ← zpow_add₀ hValueNeZero]; simp
  have hidImpl : π * D g = (k : F) * h * π ^ k * D π + π * π ^ k * D h := by
    rw [hgh, Derivation.leibniz, Derivation.leibniz_zpow, zpow_sub_one₀ hValueNeZero]
    simp only [smul_eq_mul, zsmul_eq_mul]
    field_simp
  have hpk : u (π ^ k) = u g := by rw [map_zpow₀, hValuationIdentity_40, powEqMul_98, hugImpl]; simp
  have realInProof_40 : u (k : F) ≤ 1 := by
    rw [show (k : F) = algebraMap (PadicAlgCl 2) F (k : PadicAlgCl 2) by simp]
    exact algebraMapLeOne_2 hu _
  have hle : u (π * D g) ≤ u g := by
    rw [hidImpl]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_mul, map_mul, hUpperRightHomIdentity, hpk]
      calc u (k : F) * 1 * u g * u (D π) ≤ 1 * 1 * u g * 1 := by gcongr
        _ = u g := by simp
    · rw [map_mul, map_mul, hpk]
      calc u π * u g * u (D h) ≤ 1 * u g * 1 := by
            gcongr
            rw [hValuationIdentity_40, ackMembershipEqExp, iffWithZeroCoeLeCoe]; simp
        _ = u g := by simp
  have hCastSuccIdentity : u (D g) = mk 0 (primrecSucc (u (D g))) := by
    have := multiplicativeIdentity _ ((Valuation.ne_zero_iff u).2 hg)
    rwa [hu.1] at this
  rw [map_mul, hValuationIdentity_40, hCastSuccIdentity, hugImpl, mulEqAdd_5, iffWithZeroCoeLeCoe] at hle
  rcases hle with h1 | ⟨_, h1⟩
  · simp at h1
  · omega

theorem algebraMapBound {D : Derivation (PadicAlgCl 2) F F} {z : F} {c : PadicAlgCl 2} (H : submoduleInProof_22 D z c)
    (a ρ x y : PadicAlgCl 2) (hxy : ‖x‖ ≤ ‖y‖) :
    H.v a ρ (algebraMap (PadicAlgCl 2) F x) ≤ H.v a ρ (algebraMap (PadicAlgCl 2) F y) := by
  by_cases hx : x = 0
  · simp [hx]
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (norm_le_zero_iff.mp (by simpa using hxy))
  have h1 : H.v a ρ (algebraMap (PadicAlgCl 2) F x) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hx)
  have h2 : H.v a ρ (algebraMap (PadicAlgCl 2) F y) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hy)
  rw [multiplicativeIdentity _ h1, multiplicativeIdentity _ h2, H.real, H.real, H.norm, H.norm, iffWithZeroCoeLeCoe]
  rcases (Real.log_le_log (norm_pos_iff.2 hx) hxy).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

variable {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : GenIndexLocRedData l D}

theorem baseInProof_9 (hF : PairSpaceCondition D) {base base' : Set F} (hb : base ⊆ base')
    {T : A.I × PadicAlgCl 2 → Set F} (N : InjInjectiveCatData A base' T) (e : Σ x, (N.S x).Dir)
    (h : A.HyperbolicNumberFieldCondition base' (N.src e) ((N.S e.1).w e.2)) : (N.S e.1).LeadInlCarrier base e.2 := by
  obtain ⟨P, hP, hw⟩ := h
  have hplImpl : ∀ b ∈ P, PlaceImpl (PadicAlgCl 2) ((A.H (N.src e).1).u b) := fun b hb =>
    ((A.H (N.src e).1).place b (hP b hb).1).1
  let R : Subalgebra (PadicAlgCl 2) F :=
    { carrier := {g | ∀ b ∈ P, (A.H (N.src e).1).u b g ≤ 1}
      mul_mem' := fun {x y} hx hy b hb => by
        rw [map_mul]; exact mul_le_one' (hx b hb) (hy b hb), add_mem' := fun {x y} hx hy b hb =>
        (Valuation.map_add _ _ _).trans (max_le (hx b hb) (hy b hb))
      algebraMap_mem' := fun r b hb => algebraMapLeOne_2 (hplImpl b hb) r }
  refine ⟨R, fun g hg => ⟨fun b hb => ?_, fun b hb => ?_⟩,
    fun g hg => ⟨fun b hb => ?_, fun b hb => ?_, hw g hg⟩⟩
  · exact (maximalIdealIff_4 _ ((hplImpl b hb).1 g)).2 ((hP b hb).2 g (hb' hg)).ge
  · by_cases hg0 : g = 0
    · simp [hg0]
    rw [map_inv₀, dEqOne (hplImpl b hb) hg0 ((hP b hb).2 g (hb' hg)), inv_one]
  · exact hF.reg _ (hplImpl b hb) g (hg b hb)
  · rw [(N.mvPolynomialEqLam e).2.1]
    exact (A.H (N.src e).1).fueterPolyaConjectureStatement _ b g (hP b hb).1 (hg b hb)
where hb' {g : F} (hg : g ∈ base) : g ∈ base' := hb hg

end
end padicAlgCl_5

namespace padicAlgCl_5
section
variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
section algebraicIndependentIdentity
variable [IsUltrametricDist K] [IsAlgClosed K]

omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem normedFieldEqNorm (x : K) : NormedField.toAbsoluteValue K x = ‖x‖ := rfl

omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem polynomialEqMax (r : K) :
    (Polynomial.X - Polynomial.C r).gaussNorm (NormedField.toAbsoluteValue K) 1 = max 1 ‖r‖ := by
  have c0 : (Polynomial.X - Polynomial.C r).coeff 0 = -r := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
  have c1 : (Polynomial.X - Polynomial.C r).coeff 1 = 1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C, ite_eq_right one_ne_zero, sub_zero]
  have c2 : ∀ i, (Polynomial.X - Polynomial.C r).coeff (i + 2) = 0 := fun i => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · unfold Polynomial.gaussNorm
    split_ifs with h
    · refine Finset.sup'_le _ _ fun i _ => ?_
      match i with
      | 0 => rw [c0, normedFieldEqNorm, norm_neg, pow_zero, mul_one]; exact le_max_right _ _
      | 1 => rw [c1, normedFieldEqNorm, norm_one, one_pow, mul_one]; exact le_max_left _ _
      | i + 2 => rw [c2 i, normedFieldEqNorm, norm_zero, zero_mul]; exact le_trans zero_le_one (le_max_left _ _)
    · exact le_trans zero_le_one (le_max_left _ _)
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1)
      (p := Polynomial.X - Polynomial.C r) (hc := zero_le_one) (i := 1)
    rwa [c1, normedFieldEqNorm, norm_one, one_pow, mul_one] at this
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1)
      (p := Polynomial.X - Polynomial.C r) (hc := zero_le_one) (i := 0)
    rwa [c0, normedFieldEqNorm, norm_neg, pow_zero, mul_one] at this

omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem normEqMax (w : Valuation F Γ) (hN : InfDetFinDimData K w) {t : F} (h1 : w t = 1) (hs : ∀ c : K, ¬ w (t - (algebraMap K F) c) < 1)
    (r : K) : ∃ m : K, ‖m‖ = max 1 ‖r‖ ∧ w (t - (algebraMap K F) r) = w ((algebraMap K F) m) := by
  by_cases hr : ‖r‖ ≤ 1
  · refine ⟨1, by simp [max_eq_left hr], ?_⟩
    rw [map_one, map_one]
    refine le_antisymm ((w.map_sub _ _).trans (max_le h1.le ?_)) (not_lt.1 (hs r))
    simpa using (hN r 1).2 (by simpa using hr)
  · push Not at hr
    refine ⟨r, (max_eq_right hr.le).symm, w.map_sub_eq_of_lt_right ?_⟩
    rw [h1]
    have : ¬ w ((algebraMap K F) r) ≤ w ((algebraMap K F) 1) := fun h => (not_le.2 hr) (by simpa using (hN r 1).1 h)
    simpa using lt_of_not_ge this

theorem normEqGaussNorm (w : Valuation F Γ) (hN : InfDetFinDimData K w) {t : F} (h1 : w t = 1)
    (hs : ∀ c : K, ¬ w (t - (algebraMap K F) c) < 1) (P : Polynomial K) :
    ∃ m : K, ‖m‖ = P.gaussNorm (NormedField.toAbsoluteValue K) 1 ∧ w (Polynomial.aeval t P) = w ((algebraMap K F) m) := by
  have hna : IsNonarchimedean (NormedField.toAbsoluteValue K) := IsUltrametricDist.isNonarchimedean_norm
  have hm : ∀ P Q : Polynomial K, (P * Q).gaussNorm (NormedField.toAbsoluteValue K) 1 =
      P.gaussNorm (NormedField.toAbsoluteValue K) 1 * Q.gaussNorm (NormedField.toAbsoluteValue K) 1 :=
    fun P Q => Polynomial.gaussNorm_mul (c := 1) (hna := hna) (hc := one_pos) (p := P) (q := Q)
  have hprodImpl : ∀ s : Multiset K, ∃ m : K,
      ‖m‖ = (s.map fun a => Polynomial.X - Polynomial.C a).prod.gaussNorm (NormedField.toAbsoluteValue K) 1 ∧
      w (Polynomial.aeval t (s.map fun a => Polynomial.X - Polynomial.C a).prod) = w ((algebraMap K F) m) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      refine ⟨1, ?_, by simp⟩
      rw [Multiset.map_zero, Multiset.prod_zero, ← map_one Polynomial.C, Polynomial.gaussNorm_C, normedFieldEqNorm]
    | cons r s ih =>
      obtain ⟨m, hm1, hm2Impl⟩ := ih
      obtain ⟨m', hAStrictBound, hMulLeMulOfNonnegLeftIdentity_9⟩ := normEqMax w hN h1 hs r
      refine ⟨m' * m, ?_, ?_⟩
      · rw [Multiset.map_cons, Multiset.prod_cons, hm, polynomialEqMax, norm_mul, hAStrictBound, hm1]
      · simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, Polynomial.aeval_X,
          Polynomial.aeval_C]
        rw [hm2Impl, hMulLeMulOfNonnegLeftIdentity_9]
  obtain ⟨m, h1Impl, h2'⟩ := hprodImpl P.roots
  have e := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) IsAlgClosed.card_roots_eq_natDegree
  refine ⟨P.leadingCoeff * m, ?_, ?_⟩
  · conv_rhs => rw [← e]
    rw [hm, Polynomial.gaussNorm_C, normedFieldEqNorm, norm_mul, h1Impl]
  · conv_lhs => rw [← e]
    simp only [map_mul, Polynomial.aeval_C]
    rw [h2']

theorem valuationInProof_8 (w : Valuation F Γ) (hN : InfDetFinDimData K w) {t : F} (h1 : w t = 1)
    (hs : ∀ c : K, ¬ w (t - (algebraMap K F) c) < 1) : w ∈ valuationInProof K t := by
  refine ⟨hN, fun P => ?_⟩
  obtain ⟨m, hm, e⟩ := normEqGaussNorm w hN h1 hs P
  rw [e]
  refine le_antisymm ?_ (Finset.sup_le fun n _ => (hN _ _).2 ?_)
  · obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1) (p := P)
    rw [normedFieldEqNorm, one_pow, mul_one] at hi
    by_cases h0 : P.coeff i = 0
    · rw [h0, norm_zero] at hi
      rw [hi, norm_eq_zero] at hm
      simp [hm]
    · refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun n => w ((algebraMap K F) (P.coeff n)))
        (Polynomial.mem_support_iff.2 h0))
      exact le_antisymm ((hN _ _).2 (by rw [hm, hi])) ((hN _ _).2 (by rw [hm, hi]))
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1) (p := P) (hc := zero_le_one) (i := n)
    rw [normedFieldEqNorm, one_pow, mul_one] at this
    rw [hm]; exact this
end algebraicIndependentIdentity

end
end padicAlgCl_5

namespace padicAlgCl_5

section
variable {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {l : PadicAlgCl 2 → PadicAlgCl 2}
  {D : Derivation (PadicAlgCl 2) F F} {A : GenIndexLocRedData l D}

theorem hTSrc {algebraMapIff : (F → F) → Set F} {base' : Set F} {T : A.I × PadicAlgCl 2 → Set F}
    (hF : PairSpaceCondition D) (hT : ∀ σ, algebraMapIff ((A.H σ.1).δ σ.2) ⊆ T σ) (N : InjInjectiveCatData A base' T)
    (e : Σ x, (N.S x).Dir) (h : A.PlacePrimrecSuccCondition_2 (T (N.src e)) (N.src e) ((N.S e.1).w e.2)) :
    (N.S e.1).AddSubgroupRealCondition (algebraMapIff ((N.S e.1).δ e.2)) 0 e.2 := by
  obtain ⟨hIn, hT'⟩ := h
  obtain ⟨hplImpl, hπ⟩ := (A.H (N.src e).1).place (N.src e).2 hIn
  refine ⟨(A.H (N.src e).1).u (N.src e).2, hplImpl.1, hplImpl.2, fun g hg => ⟨fun h0 => ?_, ?_⟩,
    fun g => ?_, ?_⟩
  · exact (maximalIdealIff_4 _ (hplImpl.1 _)).1 (hF.reg _ hplImpl g ((maximalIdealIff_4 _ (hplImpl.1 _)).2 h0))
  · have := coeffIdentity_2 hF hplImpl hπ g hg
    omega
  · rw [(N.mvPolynomialEqLam e).2.1]
    exact ((A.H (N.src e).1).centre _ g hIn).1
  · rw [(N.mvPolynomialEqLam e).2.1]
    exact fun g hg => ⟨(hT' g (hT _ hg)).1, (hT' g (hT _ hg)).2.1⟩

def ofRealIdentity (hF : PairSpaceCondition D) {base base' : Set F} (hb : base ⊆ base') {algebraMapIff : (F → F) → Set F}
    {T : A.I × PadicAlgCl 2 → Set F} (hT : ∀ σ, algebraMapIff ((A.H σ.1).δ σ.2) ⊆ T σ)
    (N : InjInjectiveCatData A base' T) : Complex 2 (PadicAlgCl 2) F D base algebraMapIff where
  V := N.V
  finite := N.finite
  root := N.root
  S := N.S
  Edge := N.Edge
  symm := N.symm
  kinds := fun x d => by
    rcases N.kinds ⟨x, d⟩ with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (baseInProof_9 hF hb N ⟨x, d⟩ h))
    · exact Or.inr (Or.inr ⟨0, le_rfl, hTSrc hF hT N ⟨x, d⟩ h⟩)
  edge := fun e e' hE => by
    obtain ⟨hs, len, hlen, hg⟩ := N.edge e e' hE
    have h1 := (N.mvPolynomialEqLam e).2.1
    have h2 := (N.mvPolynomialEqLam e').2.1
    refine ⟨by rw [h1, h2, hs], len, hlen, fun g hg' => hg g (hT _ ?_)⟩
    rw [h1] at hg'
    exact hg'
  conn := N.conn

theorem existsPadicAlgCl_4 {base base' : Set F} (hb : base ⊆ base') {algebraMapIff : (F → F) → Set F}
    {T : A.I × PadicAlgCl 2 → Set F} (hT : ∀ σ, algebraMapIff ((A.H σ.1).δ σ.2) ⊆ T σ)
    (N : InjInjectiveCatData A base' T) (u : Valuation F Γ) (hu : PlaceImpl (PadicAlgCl 2) u)
    (hbu : ∃ g ∈ base, primrecSucc (u g) ≠ 0) : ∃ x d, generatorsCondition 2 (PadicAlgCl 2) (algebraMapIff ((N.S x).δ d)) ((N.S x).w d)
      ((N.S x).δ d) u := by
  obtain ⟨g, hg, subgroupZMod_3⟩ := hbu
  obtain ⟨i, a, hIn, hiff⟩ := A.all u hu ⟨g, subgroupZMod_3⟩
  have hvImpl : u.IsEquiv ((A.H i).u a) := Valuation.isEquiv_of_val_le_one hiff
  have hplImpl := ((A.H i).place a hIn).1
  have hg0 : g ≠ 0 := by rintro rfl; simp [primrecSucc] at subgroupZMod_3
  have hPrimrecSuccDistinct : primrecSucc ((A.H i).u a g) ≠ 0 := by
    intro h0
    have h1 := dEqOne hplImpl hg0 h0
    have h2 : u g ≤ 1 := (hiff g).2 h1.le
    have h3 : u g⁻¹ ≤ 1 := (hiff g⁻¹).2 (by rw [map_inv₀, h1, inv_one])
    have h4 : 0 ≤ primrecSucc (u g) := (maximalIdealIff_4 _ (hu.1 _)).1 h2
    have h5 : 0 ≤ primrecSucc (u g⁻¹) := (maximalIdealIff_4 _ (hu.1 _)).1 h3
    have h6Impl : u g * u g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg0, map_one]
    rw [multiplicativeIdentity _ ((Valuation.ne_zero_iff u).2 hg0), multiplicativeIdentity _ ((Valuation.ne_zero_iff u).2
      (inv_ne_zero hg0)), mulEqAdd_5, ackMembershipEqExp] at h6Impl
    have h7 := congrArg primrecSucc h6Impl
    rw [primrecSuccIdentity_3, primrecSuccIdentity_3] at h7
    omega
  obtain ⟨e, constantZeroNumberField, hend⟩ := N.marks i a hIn ⟨g, hb hg, hPrimrecSuccDistinct⟩
  have hδ : (N.S e.1).δ e.2 = (A.H i).δ a := by rw [(N.mvPolynomialEqLam e).2.1, constantZeroNumberField]
  have logInProof_154 := (N.mvPolynomialEqLam e).1
  rw [constantZeroNumberField] at logInProof_154
  refine ⟨e.1, e.2, ?_⟩
  rw [hδ]
  refine ⟨fun g hg => ⟨fun hw => (hiff g).2 ((hend.2 g (hT (i, a) hg)).2.1 hw),
    fun c hc hlt => (hend.2 g (hT (i, a) hg)).2.2 c hc (hvImpl.lt_one_iff_lt_one.1 hlt)⟩, ?_⟩
  intro g c hc hlt
  obtain ⟨t', ht', hnorm⟩ := ((A.H i).centre a g hIn).2 c hc (hvImpl.lt_one_iff_lt_one.1 hlt)
  refine ⟨t', hvImpl.lt_one_iff_lt_one.2 ht', ?_⟩
  rw [(A.H i).coeffEqSupport a c, ← map_sub, show ((2 : ℕ) : F) = algebraMap (PadicAlgCl 2) F ((2 : ℕ) : PadicAlgCl 2) from (map_natCast _ 2).symm,
    ← map_mul, ← map_mul]
  refine logInProof_154.2.2 _ _ fun ρ _ => algebraMapBound (A.H i).tosubmoduleInProof_22 a ρ _ _ ?_
  rw [norm_mul]
  exact hnorm

def sMemEval (hF : PairSpaceCondition D) {base base' : Set F} (hb : base ⊆ base') {algebraMapIff : (F → F) → Set F}
    {T : A.I × PadicAlgCl 2 → Set F} (hT : ∀ σ, algebraMapIff ((A.H σ.1).δ σ.2) ⊆ T σ)
    (N : InjInjectiveCatData A base' T) : Core (ofRealIdentity hF hb hT N) where
  core := N.core
  up := N.up
  toFunInvFun := N.toFunInvFun
  height := N.height
  side := fun e e' hE => by
    rcases N.side e e' hE with h | h | ⟨h1, h2, h3, _, h4⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1, h2, h3, h4⟩)
  full := fun g hg h hh hD => N.full g (hb hg) h (hb hh) hD
  marks := fun u hu hbu => existsPadicAlgCl_4 hb hT N u hu hbu

end

theorem polynomialSupport {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {w : Valuation F Γ}
    {c : PadicAlgCl 2} (hw : w ∈ valuationInProof (PadicAlgCl 2) (algebraMap (PadicAlgCl 2) F c)) : False := by
  have h := hw.2 (Polynomial.X - Polynomial.C c)
  have h1 : (1 : ℕ) ∈ (Polynomial.X - Polynomial.C c).support := by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C]
    simp
  have h2 := Finset.le_sup (f := fun n => w (algebraMap (PadicAlgCl 2) F
    ((Polynomial.X - Polynomial.C c).coeff n))) h1
  rw [← h] at h2
  simp [Polynomial.coeff_X_one] at h2

end padicAlgCl_5

namespace padicAlgCl_5

def lam {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {D : Derivation (PadicAlgCl 2) F F}
    (S : DualNumberInProof 2 (PadicAlgCl 2) F D) (s t : F) (k : ℕ) : ℝ :=
  logLeNatAbs (S.finsuppStrictBound s) - k * max 0 (logLeNatAbs (S.finsuppStrictBound t))

def ArithmeticActionCondition {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {D : Derivation (PadicAlgCl 2) F F}
    (S : DualNumberInProof 2 (PadicAlgCl 2) F D) (t : F) : Prop :=
  S.finsuppStrictBound t = 1 ∧ ∀ c : PadicAlgCl 2, ¬ S.finsuppStrictBound (t - algebraMap (PadicAlgCl 2) F c) < 1

theorem algebraMapBound_33 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : GenIndexLocRedData l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : InjInjectiveCatData A base T) (x : N.V)
    (c c' : PadicAlgCl 2) (h : ‖c‖ ≤ ‖c'‖) :
    (N.S x).finsuppStrictBound (algebraMap (PadicAlgCl 2) F c) ≤ (N.S x).finsuppStrictBound (algebraMap (PadicAlgCl 2) F c') := by
  refine lamLeB (N.S x) (N.up x) ?_
  exact (N.mvPolynomialEqLam ⟨x, N.up x⟩).1.2.2 _ _ fun ρ _ =>
    algebraMapBound (A.H (N.src ⟨x, N.up x⟩).1).tosubmoduleInProof_22 _ ρ _ _ h

theorem algebraMapLtOne_14 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : GenIndexLocRedData l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : InjInjectiveCatData A base T) (x : N.V)
    (m : PadicAlgCl 2) (hm : ‖m‖ < 1) :
    (N.S x).finsuppStrictBound (algebraMap (PadicAlgCl 2) F m) < 1 := by
  have h2 : (0 : ℝ) < ‖(2 : PadicAlgCl 2)‖ := norm_pos_iff.2 two_ne_zero
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h2 hm
  have hle := algebraMapBound_33 N x (m ^ k) 2 (by rw [norm_pow]; exact hk.le)
  have hs := (N.S x).small
  replace hs : (N.S x).finsuppStrictBound (algebraMap (PadicAlgCl 2) F 2) < 1 := by
    rw [map_ofNat]; simpa using hs
  have hpowImpl : (N.S x).finsuppStrictBound (algebraMap (PadicAlgCl 2) F m) ^ k < 1 := by
    rw [← map_pow, ← map_pow]; exact lt_of_le_of_lt hle hs
  by_contra hc
  exact (not_lt.2 (one_le_pow_of_one_le' (not_lt.1 hc) k)) hpowImpl

theorem padicAlgCl_10 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : GenIndexLocRedData l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : InjInjectiveCatData A base T) (x : N.V) :
    InfDetFinDimData (PadicAlgCl 2) (N.S x).finsuppStrictBound := by
  intro c c'
  refine ⟨fun h => ?_, algebraMapBound_33 N x c c'⟩
  by_contra hlt'
  have hlt : ‖c'‖ < ‖c‖ := lt_of_not_ge hlt'
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hlt
    exact absurd hlt (not_lt.2 (norm_nonneg _))
  have hm : ‖c' / c‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hc)]; exact hlt
  have h1 := algebraMapLtOne_14 N x _ hm
  have hw : (N.S x).finsuppStrictBound (algebraMap (PadicAlgCl 2) F c) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc)
  have e : algebraMap (PadicAlgCl 2) F c' =
      algebraMap (PadicAlgCl 2) F (c' / c) * algebraMap (PadicAlgCl 2) F c := by
    rw [← map_mul, div_mul_cancel₀ _ hc]
  rw [e, map_mul] at h
  have := mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hw)
  rw [one_mul] at this
  exact absurd h (not_le.2 this)

theorem algebraMapBound_23 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} (A : GenIndexLocRedData l D)
    {s : A.I × PadicAlgCl 2} {w : Valuation F Γ} (hR : A.SubmoduleMatrixCondition_3 s w) {x y : PadicAlgCl 2}
    (h : ‖x‖ ≤ ‖y‖) : w (algebraMap (PadicAlgCl 2) F x) ≤ w (algebraMap (PadicAlgCl 2) F y) :=
  hR.2.2 _ _ fun ρ _ => algebraMapBound (A.H s.1).tosubmoduleInProof_22 s.2 ρ x y h

theorem algebraMapStrictBound_19 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {w : Valuation F Γ}
    (hs : ∀ c : PadicAlgCl 2, ‖c‖ < 1 → w (algebraMap (PadicAlgCl 2) F c) < 1)
    {x y : PadicAlgCl 2} (h : ‖x‖ < ‖y‖) :
    w (algebraMap (PadicAlgCl 2) F x) < w (algebraMap (PadicAlgCl 2) F y) := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at h
    exact absurd h (not_lt.2 (norm_nonneg x))
  have h1 : ‖x / y‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 hy)]; exact h
  have h2 : w (algebraMap (PadicAlgCl 2) F y) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hy)
  have e : algebraMap (PadicAlgCl 2) F x =
      algebraMap (PadicAlgCl 2) F (x / y) * algebraMap (PadicAlgCl 2) F y := by
    rw [← map_mul, div_mul_cancel₀ _ hy]
  rw [e, map_mul]
  calc _ < 1 * w (algebraMap (PadicAlgCl 2) F y) :=
        mul_lt_of_lt_one_left (zero_lt_iff.2 h2) (hs _ h1) |>.trans_eq (one_mul _).symm
    _ = _ := one_mul _

theorem primrecSuccIdentity_123 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : primrecSucc (γ ^ n) = n * primrecSucc γ := by
  rw [multiplicativeIdentity γ h, ← zpow_natCast, powEqMul_98, primrecSuccIdentity_3, primrecSuccIdentity_3]

theorem aLtB_13 {a b c : Γ} (h : a * c < b * c) : a < b := by
  by_contra hn
  exact (not_lt.2 (mul_le_mul_of_nonneg_right (not_lt.1 hn) zero_le)) h

theorem polynomialLtAlgebraMap {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] (w : Valuation F Γ)
    (h0 : ∀ c : PadicAlgCl 2, primrecSucc (w (algebraMap (PadicAlgCl 2) F c)) = 0) {x : F}
    (hx : primrecSucc (w x) ≠ 0) {R : Polynomial (PadicAlgCl 2)} (hR : R ≠ 0) :
    ∃ i ∈ R.support, w (Polynomial.aeval x R - algebraMap (PadicAlgCl 2) F (R.coeff i) * x ^ i) <
      w (algebraMap (PadicAlgCl 2) F (R.coeff i) * x ^ i) := by
  have hx0 : w x ≠ 0 := by
    intro h
    rw [h] at hx
    exact hx (by simp [primrecSucc])
  have hNeInProof : ∀ n ∈ R.support, w (algebraMap (PadicAlgCl 2) F (R.coeff n) * x ^ n) ≠ 0 := by
    intro n hn
    rw [map_mul, map_pow]
    exact mul_ne_zero ((Valuation.ne_zero_iff _).2
      ((map_ne_zero _).2 (Polynomial.mem_support_iff.1 hn))) (pow_ne_zero _ hx0)
  have subgroupZMod_3 : ∀ n ∈ R.support,
      primrecSucc (w (algebraMap (PadicAlgCl 2) F (R.coeff n) * x ^ n)) = n * primrecSucc (w x) := by
    intro n hn
    have ha := (Valuation.ne_zero_iff w).2
      ((map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 (Polynomial.mem_support_iff.1 hn))
    rw [map_mul, map_pow, primrecSuccIdentity ha (pow_ne_zero _ hx0), h0, primrecSuccIdentity_123 hx0, zero_add]
  obtain ⟨i, hi, hmax⟩ := R.support.exists_max_image
    (fun n => w (algebraMap (PadicAlgCl 2) F (R.coeff n) * x ^ n))
    (Polynomial.support_nonempty.2 hR)
  refine ⟨i, hi, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    ← Finset.sum_erase_eq_sub hi]
  refine Valuation.map_sum_lt w (hNeInProof i hi) fun n hn => lt_of_le_of_ne
    (hmax n (Finset.mem_of_mem_erase hn)) fun he => (Finset.ne_of_mem_erase hn) ?_
  have := congrArg primrecSucc he
  rw [subgroupZMod_3 n (Finset.mem_of_mem_erase hn), subgroupZMod_3 i hi] at this
  exact_mod_cast mul_right_cancel₀ hx this

theorem mvPolynomialLtOne_19 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] (w : Valuation F Γ)
    (hle : ∀ c : PadicAlgCl 2, ‖c‖ ≤ 1 → w (algebraMap (PadicAlgCl 2) F c) ≤ 1)
    {x : Fin 3 → F} (hx : ∀ k, w (x k) < 1) {B : MvPolynomial (Fin 3) (PadicAlgCl 2)}
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) :
    w (MvPolynomial.aeval x B - algebraMap (PadicAlgCl 2) F (B.coeff 0)) < 1 := by
  have e : MvPolynomial.aeval x B - algebraMap (PadicAlgCl 2) F (B.coeff 0) =
      ∑ m ∈ B.support.erase 0,
        algebraMap (PadicAlgCl 2) F (B.coeff m) * m.prod fun k n => x k ^ n := by
    nth_rewrite 1 [B.as_sum]
    rw [map_sum]
    simp only [MvPolynomial.aeval_monomial]
    by_cases h0 : (0 : Fin 3 →₀ ℕ) ∈ B.support
    · rw [Finset.sum_erase_eq_sub h0, Finsupp.prod_zero_index, mul_one]
    · have : B.coeff 0 = 0 := by simpa using h0
      rw [this, map_zero, sub_zero, Finset.erase_eq_of_notMem h0]
  rw [e]
  refine Valuation.map_sum_lt w one_ne_zero fun m hm => ?_
  have hm0 : m ≠ 0 := Finset.ne_of_mem_erase hm
  obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.2 hm0
  have hp : w (m.prod fun k n => x k ^ n) < 1 := by
    rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hk, map_mul, map_prod]
    have h1 : ∏ j ∈ m.support.erase k, w (x j ^ m j) ≤ 1 :=
      Finset.prod_le_one fun j _ => by rw [map_pow]; exact pow_le_one' (hx j).le _
    have h2 : w (x k ^ m k) < 1 := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.1 hk)
      rw [hn, pow_succ, map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' (hx k).le _)) (hx k)
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (hle _ (hB m))) hp

theorem mvPolynomialBound_36 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] (w : Valuation F Γ)
    (hle : ∀ c : PadicAlgCl 2, ‖c‖ ≤ 1 → w (algebraMap (PadicAlgCl 2) F c) ≤ 1)
    (honeImpl : ∀ c : PadicAlgCl 2, ‖c‖ = 1 → w (algebraMap (PadicAlgCl 2) F c) = 1)
    {x : Fin 3 → F} (hx : ∀ k, w (x k) < 1) {A B : MvPolynomial (Fin 3) (PadicAlgCl 2)}
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) :
    w (MvPolynomial.aeval x A / MvPolynomial.aeval x B) ≤ 1 ∧
    w (MvPolynomial.aeval x A / MvPolynomial.aeval x B -
      algebraMap (PadicAlgCl 2) F (A.coeff 0 / B.coeff 0)) < 1 := by
  have hA' := mvPolynomialLtOne_19 w hle hx hA
  have hB' := mvPolynomialLtOne_19 w hle hx hB
  have hb : w (algebraMap (PadicAlgCl 2) F (B.coeff 0)) = 1 := honeImpl _ hB0
  have hordle : w (MvPolynomial.aeval x B) = 1 :=
    (Valuation.map_eq_of_sub_lt w (by rwa [hb])).trans hb
  have hMulEqMulNonneg_26 : MvPolynomial.aeval x B ≠ 0 := by
    intro h
    rw [h, map_zero] at hordle
    exact zero_ne_one hordle
  have hb0Impl : B.coeff 0 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hB0
    exact zero_ne_one hB0
  have hAlgebraMapNeMapNeZero : algebraMap (PadicAlgCl 2) F (B.coeff 0) ≠ 0 := (map_ne_zero _).2 hb0Impl
  have ha : w (algebraMap (PadicAlgCl 2) F (A.coeff 0)) ≤ 1 := hle _ (hA 0)
  refine ⟨?_, ?_⟩
  · rw [map_div₀, hordle, div_one]
    have e : MvPolynomial.aeval x A = (MvPolynomial.aeval x A -
        algebraMap (PadicAlgCl 2) F (A.coeff 0)) + algebraMap (PadicAlgCl 2) F (A.coeff 0) := by
      ring
    rw [e]
    exact Valuation.map_add_le w hA'.le ha
  · have e : MvPolynomial.aeval x A / MvPolynomial.aeval x B -
        algebraMap (PadicAlgCl 2) F (A.coeff 0 / B.coeff 0) =
        ((MvPolynomial.aeval x A - algebraMap (PadicAlgCl 2) F (A.coeff 0)) *
          algebraMap (PadicAlgCl 2) F (B.coeff 0) - algebraMap (PadicAlgCl 2) F (A.coeff 0) *
          (MvPolynomial.aeval x B - algebraMap (PadicAlgCl 2) F (B.coeff 0))) /
        (MvPolynomial.aeval x B * algebraMap (PadicAlgCl 2) F (B.coeff 0)) := by
      rw [map_div₀]
      field_simp
      ring
    rw [e, map_div₀, map_mul, hordle, hb, mul_one, div_one]
    refine Valuation.map_sub_lt w ?_ ?_
    · rw [map_mul, hb, mul_one]
      exact hA'
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) hB'

theorem algebraMapLePolynomial {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} {z : F} {c : PadicAlgCl 2} (H : submoduleInProof_22 D z c)
    {a ρ : PadicAlgCl 2} (hρ : IntegralIdentityLogCondition c a ρ) (P : Polynomial (PadicAlgCl 2)) {n : ℕ}
    (hn : n ∈ P.support) : H.v a ρ (algebraMap (PadicAlgCl 2) F (P.coeff n)) ≤
      H.v a ρ (Polynomial.aeval ((z - algebraMap (PadicAlgCl 2) F a) /
        algebraMap (PadicAlgCl 2) F ρ) P) := by
  rw [H.algebraicIndependentIdentity a ρ hρ P]
  exact Finset.le_sup (f := fun n => H.v a ρ (algebraMap (PadicAlgCl 2) F (P.coeff n))) hn

theorem polynomialLeAlgebraMap {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} {z : F} {c : PadicAlgCl 2} (H : submoduleInProof_22 D z c)
    {a ρ : PadicAlgCl 2} (hρ : IntegralIdentityLogCondition c a ρ) (P : Polynomial (PadicAlgCl 2)) (t : PadicAlgCl 2)
    (h : ∀ n, ‖P.coeff n‖ ≤ ‖t‖) : H.v a ρ (Polynomial.aeval ((z - algebraMap (PadicAlgCl 2) F a) /
        algebraMap (PadicAlgCl 2) F ρ) P) ≤ H.v a ρ (algebraMap (PadicAlgCl 2) F t) := by
  rw [H.algebraicIndependentIdentity a ρ hρ P]
  exact Finset.sup_le fun n _ => algebraMapBound H a ρ _ _ (h n)

theorem primrecSuccIdentity_33 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] (w : Valuation F Γ)
    (h0 : ∀ c : PadicAlgCl 2, primrecSucc (w (algebraMap (PadicAlgCl 2) F c)) = 0) {x : F} (hx : w x ≠ 0)
    {p : PadicAlgCl 2} (hp : p ≠ 0) (n : ℕ) :
    primrecSucc (w (algebraMap (PadicAlgCl 2) F p * x ^ n)) = n * primrecSucc (w x) := by
  have ha := (Valuation.ne_zero_iff w).2 ((map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 hp)
  rw [map_mul, map_pow, primrecSuccIdentity ha (pow_ne_zero _ hx), h0, primrecSuccIdentity_123 hx, zero_add]

theorem polynomialLtOne_2 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] (w : Valuation F Γ)
    (h0 : ∀ c : PadicAlgCl 2, primrecSucc (w (algebraMap (PadicAlgCl 2) F c)) = 0)
    (hle : ∀ x y : PadicAlgCl 2, ‖x‖ ≤ ‖y‖ →
      w (algebraMap (PadicAlgCl 2) F x) ≤ w (algebraMap (PadicAlgCl 2) F y))
    {z g u : F} {a u0 c : PadicAlgCl 2} {P Q : Polynomial (PadicAlgCl 2)}
    (subgroupZMod_3 : primrecSucc (w (z - algebraMap (PadicAlgCl 2) F a)) ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (e : g * Polynomial.aeval z Q = u * Polynomial.aeval z P)
    (hu0 : w (u - algebraMap (PadicAlgCl 2) F u0) < 1) (hu : w u = 1)
    (hc1 : w (algebraMap (PadicAlgCl 2) F c) = 1)
    (hc : w (g - algebraMap (PadicAlgCl 2) F c) < 1) :
    ∃ i ∈ (Polynomial.taylor a P).support,
      ‖c - u0 * (Polynomial.taylor a P).coeff i / (Polynomial.taylor a Q).coeff i‖ < 1 := by
  set x := z - algebraMap (PadicAlgCl 2) F a with hx
  have hx0 : w x ≠ 0 := fun h => subgroupZMod_3 (by rw [h]; simp [primrecSucc])
  have ht : ∀ R : Polynomial (PadicAlgCl 2),
      Polynomial.aeval z R = Polynomial.aeval x (Polynomial.taylor a R) := by
    intro R
    rw [Polynomial.taylor_apply, Polynomial.aeval_comp]
    simp [hx]
  have hP' : Polynomial.taylor a P ≠ 0 := by rwa [Ne, Polynomial.taylor_eq_zero]
  have hQ' : Polynomial.taylor a Q ≠ 0 := by rwa [Ne, Polynomial.taylor_eq_zero]
  obtain ⟨i, hi, hPi⟩ := polynomialLtAlgebraMap w h0 subgroupZMod_3 hP'
  obtain ⟨j, hj, hQj⟩ := polynomialLtAlgebraMap w h0 subgroupZMod_3 hQ'
  have hp0 := Polynomial.mem_support_iff.1 hi
  have hq0Impl := Polynomial.mem_support_iff.1 hj
  rw [ht P, ht Q] at e
  set p := (Polynomial.taylor a P).coeff i with hp
  set q := (Polynomial.taylor a Q).coeff j with hq
  set MvPolynomialCarrier_2 := Polynomial.aeval x (Polynomial.taylor a P) with hPx
  set tgtInProof := Polynomial.aeval x (Polynomial.taylor a Q) with hQx
  have hPv : w MvPolynomialCarrier_2 = w (algebraMap (PadicAlgCl 2) F p * x ^ i) := Valuation.map_eq_of_sub_lt w hPi
  have comapAlgebraMap_11 : w tgtInProof = w (algebraMap (PadicAlgCl 2) F q * x ^ j) := Valuation.map_eq_of_sub_lt w hQj
  have hw0 : w (algebraMap (PadicAlgCl 2) F u0) = 1 := by
    rw [← hu]
    exact Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap, hu]; exact hu0)
  have hg1 : w g = 1 := by
    rw [← hc1]
    exact Valuation.map_eq_of_sub_lt w (by rwa [hc1])
  have hvv : w (algebraMap (PadicAlgCl 2) F p * x ^ i) =
      w (algebraMap (PadicAlgCl 2) F q * x ^ j) := by
    have h := congrArg w e
    rw [map_mul, map_mul, hg1, hu, one_mul, one_mul, hPv, comapAlgebraMap_11] at h
    exact h.symm
  obtain rfl : j = i := by
    have h := congrArg primrecSucc hvv
    rw [primrecSuccIdentity_33 w h0 hx0 hp0, primrecSuccIdentity_33 w h0 hx0 hq0Impl] at h
    exact_mod_cast (mul_right_cancel₀ subgroupZMod_3 h).symm
  have hm0 : w (algebraMap (PadicAlgCl 2) F q * x ^ j) ≠ 0 := by
    rw [map_mul, map_pow]
    exact mul_ne_zero ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hq0Impl)) (pow_ne_zero _ hx0)
  have hpos := zero_lt_iff.2 hm0
  have hAlgebraMapIdentity_264 : algebraMap (PadicAlgCl 2) F (c * q - u0 * p) * x ^ j =
      algebraMap (PadicAlgCl 2) F c * (algebraMap (PadicAlgCl 2) F q * x ^ j - tgtInProof) +
      (algebraMap (PadicAlgCl 2) F c - g) * tgtInProof + (g * tgtInProof - u * MvPolynomialCarrier_2) +
      (u - algebraMap (PadicAlgCl 2) F u0) * MvPolynomialCarrier_2 +
      algebraMap (PadicAlgCl 2) F u0 * (MvPolynomialCarrier_2 - algebraMap (PadicAlgCl 2) F p * x ^ j) := by
    rw [map_sub, map_mul, map_mul]
    ring
  have hlt : w (algebraMap (PadicAlgCl 2) F (c * q - u0 * p) * x ^ j) <
      w (algebraMap (PadicAlgCl 2) F q * x ^ j) := by
    rw [hAlgebraMapIdentity_264, e, sub_self, add_zero]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w ?_ ?_) ?_) ?_
    · rw [map_mul, hc1, one_mul, Valuation.map_sub_swap]
      exact hQj
    · rw [map_mul, comapAlgebraMap_11, Valuation.map_sub_swap]
      exact mul_lt_of_lt_one_left hpos hc
    · rw [map_mul, hPv, hvv]
      exact mul_lt_of_lt_one_left hpos hu0
    · rw [map_mul, hw0, one_mul, ← hvv]
      exact hPi
  rw [map_mul, map_mul] at hlt
  have h1 := aLtB_13 hlt
  have h2 : ‖c * q - u0 * p‖ < ‖q‖ := by
    by_contra hn
    exact (not_lt.2 (hle _ _ (not_lt.1 hn))) h1
  refine ⟨j, hi, ?_⟩
  have e2 : c - u0 * p / q = (c * q - u0 * p) / q := by field_simp
  rw [e2, norm_div, div_lt_one (norm_pos_iff.2 hq0Impl)]
  exact h2

theorem algebraMapStrictBound_18 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} (A : GenIndexLocRedData l D)
    (hA : A.AtTopMeasureCondition) (s : A.I × PadicAlgCl 2) (g : F) :
    ∃ S : Finset (PadicAlgCl 2), ∀ w : Valuation F Γ, A.SubmoduleMatrixCondition_3 s w →
      (∀ c : PadicAlgCl 2, primrecSucc (w (algebraMap (PadicAlgCl 2) F c)) = 0) →
      (∀ c : PadicAlgCl 2, ‖c‖ < 1 → w (algebraMap (PadicAlgCl 2) F c) < 1) →
      (∀ h, w h ≤ 1 → ∃ c : PadicAlgCl 2, w (h - algebraMap (PadicAlgCl 2) F c) < 1) →
      w g ≤ 1 → ∀ c : PadicAlgCl 2, w (g - algebraMap (PadicAlgCl 2) F c) < 1 →
      ∃ c' ∈ S, ‖c - c'‖ < 1 ∧ w (g - algebraMap (PadicAlgCl 2) F c') < 1 := by
  classical
  obtain ⟨η, Φ, hE, hFtImpl, primeInProof_32⟩ := hA s.1
  have hz0Impl : A.z s.1 ≠ 0 := fun h => hE.free (h ▸ isAlgebraic_zero)
  have hPz : ∀ R : Polynomial (PadicAlgCl 2), R ≠ 0 → Polynomial.aeval (A.z s.1) R ≠ 0 :=
    fun R hR h => hE.free ⟨R, hR, h⟩
  by_cases hg : g = 0
  · refine ⟨{0}, fun w hR _ hs _ _ c hc => ⟨0, Finset.mem_singleton_self _, ?_, ?_⟩⟩
    · rw [sub_zero]
      by_contra hn
      have h1 := algebraMapBound_23 A hR (x := 1) (y := c) (by simpa using not_lt.1 hn)
      rw [hg, zero_sub, Valuation.map_neg] at hc
      rw [map_one, map_one] at h1
      exact (lt_irrefl _) (lt_of_le_of_lt h1 hc)
    · simp [hg]
  obtain ⟨P, Q, -, hP0, hAevalGtElim, hu, hu'⟩ := primeInProof_32 g hg
  obtain ⟨A1, B1Impl, hA1, hB1, hMulZeroDistinct_2, he1⟩ := hu
  obtain ⟨A2, B2Impl, hA2, hB2, hOneLeMulOfOneLeOfOneLe, he2Impl⟩ := hu'
  refine ⟨insert 0 ((Polynomial.taylor s.2 P).support.image fun i => A1.coeff 0 / B1Impl.coeff 0 *
    (Polynomial.taylor s.2 P).coeff i / (Polynomial.taylor s.2 Q).coeff i), ?_⟩
  intro w hR h0 hs hres hg1 c hc
  have hle : ∀ x y : PadicAlgCl 2, ‖x‖ ≤ ‖y‖ →
      w (algebraMap (PadicAlgCl 2) F x) ≤ w (algebraMap (PadicAlgCl 2) F y) :=
    fun x y h => algebraMapBound_23 A hR h
  have hle1 : ∀ x : PadicAlgCl 2, ‖x‖ ≤ 1 → w (algebraMap (PadicAlgCl 2) F x) ≤ 1 :=
    fun x h => by simpa using hle x 1 (by simpa using h)
  have honeImpl : ∀ x : PadicAlgCl 2, ‖x‖ = 1 → w (algebraMap (PadicAlgCl 2) F x) = 1 :=
    fun x h => le_antisymm (hle1 x h.le) (by simpa using hle 1 x (by simp [h]))
  by_cases hc1 : ‖c‖ < 1
  · refine ⟨0, Finset.mem_insert_self _ _, by simpa using hc1, ?_⟩
    rw [map_zero, sub_zero]
    have e : g = (g - algebraMap (PadicAlgCl 2) F c) + algebraMap (PadicAlgCl 2) F c := by ring
    rw [e]
    exact Valuation.map_add_lt w hc (hs c hc1)
  have hwc : w (algebraMap (PadicAlgCl 2) F c) = 1 := by
    have h1 : w 1 ≤ w (algebraMap (PadicAlgCl 2) F c) := by simpa using hle 1 c (by simpa using hc1)
    have hgcImpl : w g = w (algebraMap (PadicAlgCl 2) F c) :=
      Valuation.map_eq_of_sub_lt w (lt_of_lt_of_le (by simpa using hc) h1)
    refine honeImpl c (le_antisymm (not_lt.1 fun h => ?_) (by simpa using hc1))
    have h2 := algebraMapStrictBound_19 hs (x := 1) (y := c) (by simpa using h)
    rw [map_one, map_one, ← hgcImpl] at h2
    exact (not_lt.2 hg1) h2
  obtain ⟨ackBound_4, kInProof⟩ : ∃ ρ, IntegralIdentityLogCondition (A.c s.1) s.2 ρ := by
    by_contra hn
    have h1 := hR.2.2 1 0 fun ρ hρ => absurd ⟨ρ, hρ⟩ hn
    simp at h1
  have hodd := hR.2.1
  have subgroupZMod_3 : primrecSucc (w (A.z s.1 - algebraMap (PadicAlgCl 2) F s.2)) ≠ 0 := fun h => by
    rw [h] at hodd
    simp at hodd
  have ha1Impl : ‖s.2‖ < 1 := by
    rcases hR.1 with h | h
    · exact h.1
    · simp [h]
  have hza : w (A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) < 1 := by
    have h1 : w (A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) ≤ w 1 := hR.2.2 _ _ fun ρ hρ => by
      have e : A.z s.1 - algebraMap (PadicAlgCl 2) F s.2 = Polynomial.aeval
          ((A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) / algebraMap (PadicAlgCl 2) F ρ)
          (Polynomial.C ρ * Polynomial.X) := by
        simp [mul_div_cancel₀ _ ((map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 hρ.2.1)]
      rw [e, ← map_one (algebraMap (PadicAlgCl 2) F)]
      refine polynomialLeAlgebraMap (A.H s.1).tosubmoduleInProof_22 hρ _ 1 fun n => ?_
      rw [Polynomial.coeff_C_mul_X]
      split_ifs
      · simpa using hρ.2.2.1.le
      · simp
    rw [map_one] at h1
    refine lt_of_le_of_ne h1 fun he => ?_
    rw [he] at hodd
    simp [ackMembershipEqExp, primrecSuccIdentity_3] at hodd
  have hz1Impl : w (A.z s.1) < 1 := by
    have e : A.z s.1 = (A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) +
        algebraMap (PadicAlgCl 2) F s.2 := by ring
    rw [e]
    exact Valuation.map_add_lt w hza (hs _ ha1Impl)
  have hwz : w (A.z s.1) ≠ 0 := (Valuation.ne_zero_iff _).2 hz0Impl
  have hcz : w (algebraMap (PadicAlgCl 2) F (A.c s.1) / A.z s.1) < 1 := by
    by_cases hc0 : A.c s.1 = 0
    · simp [hc0]
    by_cases ha0 : s.2 = 0
    · have h1 : w (algebraMap (PadicAlgCl 2) F (A.c s.1)) ≤ w (A.z s.1) :=
        hR.2.2 _ _ fun ρ hρ => by
          have e : A.z s.1 = Polynomial.aeval
              ((A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) / algebraMap (PadicAlgCl 2) F ρ)
              (Polynomial.C ρ * Polynomial.X) := by
            simp [ha0, mul_div_cancel₀ _ ((map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 hρ.2.1)]
          have hcoImpl : (Polynomial.C ρ * Polynomial.X).coeff 1 = ρ := by simp
          refine le_trans (le_trans (algebraMapBound _ _ _ _ ((Polynomial.C ρ * Polynomial.X).coeff 1) ?_)
            (algebraMapLePolynomial _ hρ _ ?_)) (le_of_eq (congrArg ((A.H s.1).v s.2 ρ) e.symm))
          · have h4 := hρ.2.2.2
            rw [ha0, norm_zero, max_eq_right (norm_nonneg _)] at h4
            rw [hcoImpl]
            exact h4.le
          · rw [Polynomial.mem_support_iff, hcoImpl]
            exact hρ.2.1
      have h2 : w (algebraMap (PadicAlgCl 2) F (A.c s.1)) < w (A.z s.1) := by
        refine lt_of_le_of_ne h1 fun he => subgroupZMod_3 ?_
        rw [ha0, map_zero, sub_zero, ← he, h0]
      rw [map_div₀]
      refine aLtB_13 (c := w (A.z s.1)) ?_
      rw [div_mul_cancel₀ _ hwz, one_mul]
      exact h2
    · have hIn : subalgebraInProof (A.c s.1) s.2 := hR.1.resolve_right ha0
      have hca : ‖A.c s.1‖ < ‖s.2‖ := hIn.2.resolve_left hc0
      have hq : ‖A.c s.1 / s.2‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.2 ha0)]
        exact hca
      have h1 : w (algebraMap (PadicAlgCl 2) F (A.c s.1)) ≤
          w (A.z s.1 * algebraMap (PadicAlgCl 2) F (A.c s.1 / s.2)) :=
        hR.2.2 _ _ fun ρ hρ => by
          have e : A.z s.1 * algebraMap (PadicAlgCl 2) F (A.c s.1 / s.2) = Polynomial.aeval
              ((A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) / algebraMap (PadicAlgCl 2) F ρ)
              (Polynomial.C (ρ * (A.c s.1 / s.2)) * Polynomial.X + Polynomial.C (A.c s.1)) := by
            have h5 := (map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 hρ.2.1
            have h6Impl := (map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 ha0
            simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_div₀]
            field_simp
            ring
          have hcoImpl : (Polynomial.C (ρ * (A.c s.1 / s.2)) * Polynomial.X +
              Polynomial.C (A.c s.1)).coeff 0 = A.c s.1 := by simp
          rw [e]
          refine le_trans (algebraMapBound _ _ _ _ _ (le_of_eq (congrArg norm hcoImpl.symm)))
            (algebraMapLePolynomial _ hρ _ ?_)
          rw [Polynomial.mem_support_iff, hcoImpl]
          exact hc0
      rw [map_mul] at h1
      rw [map_div₀]
      refine aLtB_13 (c := w (A.z s.1)) ?_
      rw [div_mul_cancel₀ _ hwz, one_mul]
      calc _ ≤ w (A.z s.1) * w (algebraMap (PadicAlgCl 2) F (A.c s.1 / s.2)) := h1
        _ < w (A.z s.1) * 1 := by
          rw [mul_comm, mul_comm _ (1 : Γ)]
          exact mul_lt_of_lt_one_left (zero_lt_iff.2 hwz) (hs _ hq) |>.trans_eq (one_mul _).symm
        _ = _ := mul_one _
  have hη : w η < 1 := by
    have h1 : w η ≤ 1 := by
      have h2 := hR.2.2 η 1 fun ρ hρ => by rw [map_one]; exact (hFtImpl.small _ ρ hρ).le
      rwa [map_one] at h2
    obtain ⟨r, hr⟩ := hres η h1
    by_cases hr1 : ‖r‖ < 1
    · have e : η = (η - algebraMap (PadicAlgCl 2) F r) + algebraMap (PadicAlgCl 2) F r := by ring
      rw [e]
      exact Valuation.map_add_lt w hr (hs r hr1)
    exfalso
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp at hr1
    have hvImpl : ∀ ρ, IntegralIdentityLogCondition (A.c s.1) s.2 ρ → (A.H s.1).v s.2 ρ (η - algebraMap (PadicAlgCl 2) F r) =
        (A.H s.1).v s.2 ρ (algebraMap (PadicAlgCl 2) F r) := fun ρ hρ =>
      Valuation.map_sub_eq_of_lt_right _ (lt_of_lt_of_le (hFtImpl.small _ ρ hρ)
        (by simpa using algebraMapBound (A.H s.1).tosubmoduleInProof_22 s.2 ρ 1 r (by simpa using not_lt.1 hr1)))
    have hNeInProof : η - algebraMap (PadicAlgCl 2) F r ≠ 0 := by
      intro h
      have h2 := hvImpl ackBound_4 kInProof
      rw [h, map_zero] at h2
      exact ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hr0)) h2.symm
    have h2 : w ((η - algebraMap (PadicAlgCl 2) F r)⁻¹) ≤ w (algebraMap (PadicAlgCl 2) F r⁻¹) :=
      hR.2.2 _ _ fun ρ hρ => by
        simp only [map_inv₀]
        rw [hvImpl ρ hρ]
    have h3 : w (algebraMap (PadicAlgCl 2) F r⁻¹) ≤ 1 :=
      hle1 _ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_lt.1 hr1))
    have h4 : (1 : Γ) ≤ w (η - algebraMap (PadicAlgCl 2) F r) := by
      calc (1 : Γ) = w ((η - algebraMap (PadicAlgCl 2) F r)⁻¹) *
            w (η - algebraMap (PadicAlgCl 2) F r) := by
            rw [← map_mul, inv_mul_cancel₀ hNeInProof, map_one]
        _ ≤ 1 * w (η - algebraMap (PadicAlgCl 2) F r) :=
            mul_le_mul_of_nonneg_right (h2.trans h3) zero_le
        _ = _ := one_mul _
    exact (not_lt.2 h4) hr
  have hx3 : ∀ k, w (![A.z s.1, algebraMap (PadicAlgCl 2) F (A.c s.1) / A.z s.1, η] k) < 1 := by
    intro k
    fin_cases k
    · exact hz1Impl
    · exact hcz
    · exact hη
  obtain ⟨hu1, hu0⟩ := mvPolynomialBound_36 w hle1 honeImpl hx3 hA1 hB1 hMulZeroDistinct_2
  obtain ⟨hAlgOfSizeIdentity_2, -⟩ := mvPolynomialBound_36 w hle1 honeImpl hx3 hA2 hB2 hOneLeMulOfOneLeOfOneLe
  rw [← he1] at hu1 hu0
  rw [← he2Impl] at hAlgOfSizeIdentity_2
  have hSqNorm := hPz P hP0
  have hAevalEqZeroLtIff := hPz Q hAevalGtElim
  have hw1 : w (g * Polynomial.aeval (A.z s.1) Q / Polynomial.aeval (A.z s.1) P) = 1 := by
    refine le_antisymm hu1 (not_lt.1 fun h => ?_)
    have h2 := mul_lt_one_of_lt_of_le h hAlgOfSizeIdentity_2
    have e1 : g * Polynomial.aeval (A.z s.1) Q / Polynomial.aeval (A.z s.1) P *
        (Polynomial.aeval (A.z s.1) P / (g * Polynomial.aeval (A.z s.1) Q)) = 1 := by
      field_simp
    rw [← map_mul, e1, map_one] at h2
    exact lt_irrefl _ h2
  have e : g * Polynomial.aeval (A.z s.1) Q =
      g * Polynomial.aeval (A.z s.1) Q / Polynomial.aeval (A.z s.1) P *
        Polynomial.aeval (A.z s.1) P := by
    rw [div_mul_cancel₀ _ hSqNorm]
  obtain ⟨i, hi, hci⟩ := polynomialLtOne_2 w h0 hle subgroupZMod_3 hP0 hAevalGtElim e hu0 hw1 hwc hc
  refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi), hci, ?_⟩
  have e2 : ∀ c' : PadicAlgCl 2, g - algebraMap (PadicAlgCl 2) F c' =
      (g - algebraMap (PadicAlgCl 2) F c) + algebraMap (PadicAlgCl 2) F (c - c') := by
    intro c'
    rw [map_sub]
    ring
  rw [e2]
  exact Valuation.map_add_lt w hc (hs _ hci)

theorem multiplicativeEqR_6 (r : ℝ) (s : ℤ) :
    logLeNatAbs (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = r := by
  unfold logLeNatAbs
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem primrecSuccIdentity_135 (r : ℝ) (s : ℤ) :
    primrecSucc (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = -s := by
  unfold primrecSucc
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem multiplicativeIdentity_13 (γ : Γ) (hγ : γ ≠ 0) :
    ∃ (r : ℝ) (s : ℤ), γ = (((Multiplicative.ofAdd (toLex (r, s)) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  exact ⟨(ofLex (Multiplicative.toAdd x)).1, (ofLex (Multiplicative.toAdd x)).2, by simp⟩

theorem multiplicativeIdentity_28 :
    (1 : Γ) = (((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  rfl

theorem primrecSuccIdentity_42 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    logLeNatAbs (γ * δ) = logLeNatAbs γ + logLeNatAbs δ ∧ primrecSucc (γ * δ) = primrecSucc γ + primrecSucc δ ∧ logLeNatAbs γ⁻¹ = -logLeNatAbs γ ∧ primrecSucc γ⁻¹ = -primrecSucc γ ∧
    (γ ≤ δ ↔ logLeNatAbs γ < logLeNatAbs δ ∨ (logLeNatAbs γ = logLeNatAbs δ ∧ primrecSucc δ ≤ primrecSucc γ)) ∧
    (logLeNatAbs γ = logLeNatAbs δ → primrecSucc γ = primrecSucc δ → γ = δ) ∧ logLeNatAbs 1 = 0 ∧ primrecSucc 1 = 0 := by
  obtain ⟨a, m, rfl⟩ := multiplicativeIdentity_13 γ hγ
  obtain ⟨b, n, rfl⟩ := multiplicativeIdentity_13 δ hδ
  have hmul : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) *
      (((Multiplicative.ofAdd (toLex (b, n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ)) =
      (((Multiplicative.ofAdd (toLex (a + b, m + n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_mul, ← ofAdd_add]
    rfl
  have hinv : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ))⁻¹ =
      (((Multiplicative.ofAdd (toLex (-a, -m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_inv, ← ofAdd_neg]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmul, multiplicativeEqR_6, multiplicativeEqR_6, multiplicativeEqR_6]
  · rw [hmul, primrecSuccIdentity_135, primrecSuccIdentity_135, primrecSuccIdentity_135]
    ring
  · rw [hinv, multiplicativeEqR_6, multiplicativeEqR_6]
  · rw [hinv, primrecSuccIdentity_135, primrecSuccIdentity_135]
  · rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff, multiplicativeEqR_6,
      multiplicativeEqR_6, primrecSuccIdentity_135, primrecSuccIdentity_135]
    simp only [ofLex_toLex, neg_le_neg_iff]
  · rw [multiplicativeEqR_6, multiplicativeEqR_6, primrecSuccIdentity_135, primrecSuccIdentity_135]
    intro h1 h2
    rw [h1, neg_inj.mp h2]
  · rw [multiplicativeIdentity_28, multiplicativeEqR_6]
  · rw [multiplicativeIdentity_28, primrecSuccIdentity_135]
    simp

theorem mapZeroZeroLeLe {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof p K F D) (d : S.Dir) :
    (∀ x y, S.w d x ≤ S.w d y → S.finsuppStrictBound x ≤ S.finsuppStrictBound y) ∧ S.w d (p : F) < 1 := by
  refine ⟨fun x y hxy => ?_, ?_⟩
  · by_cases hx : x = 0
    · rw [hx, map_zero]
      exact zero_le
    by_cases hy : y = 0
    · rw [hy, map_zero] at hxy
      exact absurd ((S.w d).zero_iff.1 (le_antisymm hxy zero_le)) hx
    have hx0 : S.finsuppStrictBound x ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.2 hx
    have hy0 : S.finsuppStrictBound y ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.2 hy
    have hxd : S.w d x ≠ 0 := (S.w d).ne_zero_iff.2 hx
    have distInProof_13 : S.w d y ≠ 0 := (S.w d).ne_zero_iff.2 hy
    obtain ⟨-, -, -, -, hle, -, -, -⟩ := primrecSuccIdentity_42 _ _ hxd distInProof_13
    obtain ⟨-, -, -, -, hle0, hCastNonnegIdentity_4, -, -⟩ := primrecSuccIdentity_42 _ _ hx0 hy0
    rw [hle, S.size, S.size] at hxy
    rcases hxy with h | ⟨h, -⟩
    · exact hle0.2 (Or.inl h)
    · exact (hCastNonnegIdentity_4 h ((S.hPrimrecSuccEqZero x).trans (S.hPrimrecSuccEqZero y).symm)).le
  · by_cases hp : (p : F) = 0
    · rw [hp, map_zero]
      exact zero_lt_one
    have h0 : S.finsuppStrictBound (p : F) ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.2 hp
    have hd : S.w d (p : F) ≠ 0 := (S.w d).ne_zero_iff.2 hp
    obtain ⟨-, -, -, -, hle, -, h1, oneMemPow⟩ := primrecSuccIdentity_42 1 (S.finsuppStrictBound (p : F)) one_ne_zero h0
    have hlg : logLeNatAbs (S.finsuppStrictBound (p : F)) < 0 := by
      by_contra hc
      rw [not_lt] at hc
      refine absurd S.small (not_lt.2 ?_)
      rw [hle, h1, oneMemPow, S.hPrimrecSuccEqZero]
      rcases hc.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, le_rfl⟩
    obtain ⟨-, -, -, -, hle', -, h1Impl, -⟩ := primrecSuccIdentity_42 1 (S.w d (p : F)) one_ne_zero hd
    refine lt_of_not_ge ?_
    rw [hle', h1Impl, S.size]
    rintro (h | ⟨h, -⟩) <;> linarith

theorem leAntisymmEq_12 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (d : S.Dir) (x y : F)
    (h : S.w d x = S.w d y) : S.finsuppStrictBound x = S.finsuppStrictBound y :=
  le_antisymm ((mapZeroZeroLeLe S d).1 x y h.le) ((mapZeroZeroLeLe S d).1 y x h.ge)

theorem levelSevenAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} (S : DualNumberInProof 2 (PadicAlgCl p) F D) (d : S.Dir) {z : F}
    {c a : PadicAlgCl p} (H : submoduleInProof_22 D z c) (A B C : F → F)
    (hd1Impl : ∀ g, g = A g ^ 2 + (z - algebraMap _ F a) * B g ^ 2 + 2 * C g)
    (hd2Impl : ∀ ρ, IntegralIdentityLogCondition c a ρ → LevelSeven.ClsPrimesCondition (z - algebraMap _ F a) A B C (H.v a ρ))
    (hodd : Odd (primrecSucc (S.w d (z - algebraMap _ F a))))
    (logInProof_154 : ∀ g h, (∀ ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ g ≤ H.v a ρ h) → S.w d g ≤ S.w d h) :
    LevelSeven.MaxCondition_4 S.finsuppStrictBound (z - algebraMap _ F a) := by
  set t := z - algebraMap _ F a with ht
  have hB := (mapZeroZeroLeLe S d).1
  have fromBlocksEqCardIdentity : primrecSucc (0 : Γ) = 0 := by simp [primrecSucc]
  have ht0Impl : t ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, fromBlocksEqCardIdentity] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hwt : S.w d t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0Impl
  refine ⟨ht0Impl, ?_, ?_⟩
  · intro x y
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    have hwx : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    have hwy : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    have hNeInProof : S.w d (x ^ 2) ≠ S.w d (t * y ^ 2) := by
      intro heq
      have h1 := congrArg primrecSucc heq
      rw [Valuation.map_pow, Valuation.map_mul, Valuation.map_pow, pow_two, pow_two,
        (primrecSuccIdentity_42 _ _ hwx hwx).2.1, (primrecSuccIdentity_42 _ _ hwt (mul_ne_zero hwy hwy)).2.1,
        (primrecSuccIdentity_42 _ _ hwy hwy).2.1] at h1
      obtain ⟨k, hk⟩ := hodd
      omega
    have hsum := Valuation.map_add_of_distinct_val (S.w d) hNeInProof
    rw [← Valuation.map_pow, ← Valuation.map_pow, ← Valuation.map_mul]
    rcases le_total (S.w d (x ^ 2)) (S.w d (t * y ^ 2)) with h | h
    · rw [max_eq_right h] at hsum
      rw [max_eq_right (hB _ _ h)]
      exact leAntisymmEq_12 S d _ _ hsum
    · rw [max_eq_left h] at hsum
      rw [max_eq_left (hB _ _ h)]
      exact leAntisymmEq_12 S d _ _ hsum
  · intro g
    refine ⟨A g, B g, ?_⟩
    have h1 : g - A g ^ 2 - t * B g ^ 2 = 2 * C g := by
      have := hd1Impl g
      linear_combination this
    rw [h1, ← Valuation.map_mul]
    apply hB
    rw [Valuation.map_mul, Valuation.map_mul]
    gcongr
    exact logInProof_154 _ _ fun ρ hρ => ((hd2Impl ρ hρ) g).2.2

theorem algebraMapBound_44 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c a : PadicAlgCl p} (H : submoduleInProof_22 D z c)
    (w : Valuation F Γ) (logInProof_154 : ∀ g h, (∀ ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ g ≤ H.v a ρ h) → w g ≤ w h)
    (g : F) : w (D g * (z - algebraMap _ F a)) ≤ w (g * D (z - algebraMap _ F a)) := by
  have hD : D (z - algebraMap _ F a) = D z := by simp
  rw [hD]
  apply logInProof_154
  intro ρ hρ
  have kInProof : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    exact hρ.2.1
  have hg := H.algebraicIndependentIdentity a ρ hρ Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_one, map_one, map_div₀] at hg
  have hvImpl : H.v a ρ (z - algebraMap _ F a) = H.v a ρ (algebraMap _ F ρ) := by
    have hNeInProof : H.v a ρ (algebraMap _ F ρ) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact kInProof
    rw [div_eq_one_iff_eq hNeInProof] at hg
    exact hg
  have hl := H.evalBoundInProof a ρ hρ g
  rw [map_mul, map_mul, hvImpl]
  rw [map_mul] at hl
  exact hl

theorem mulIdentity_1564 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (t : F) (hB : LevelSeven.FieldCharZeroCharZeroQuotData S t) (τ : S.Dir → F)
    (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d))) (d : S.Dir) :
    S.finsuppStrictBound (D (τ d)) * S.finsuppStrictBound t = S.finsuppStrictBound (τ d) * S.finsuppStrictBound (D t) := by
  have h1 := hB.2 (τ d)
  have h2 := (mapZeroZeroLeLe S d).1 _ _ (hlip d t)
  rw [map_mul] at h1
  rw [map_mul, map_mul] at h2
  apply le_antisymm h1
  rw [mul_comm (S.finsuppStrictBound (τ d)), mul_comm (S.finsuppStrictBound (D (τ d)))]
  exact h2

theorem primrecSuccDistinct_9 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (t : F) (hB : LevelSeven.FieldCharZeroCharZeroQuotData S t) (hDt : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (g : F) (hg : g ≠ 0) (heq : S.finsuppStrictBound (D g * t) = S.finsuppStrictBound g * S.finsuppStrictBound (D t)) (d : S.Dir) :
    D g ≠ 0 ∧
      primrecSucc (S.w d g) + primrecSucc (S.w d (D (τ d))) ≤ primrecSucc (S.w d (D g)) + primrecSucc (S.w d (τ d)) := by
  have ht : t ≠ 0 := by
    rintro rfl
    exact hDt (map_zero D)
  have hCastSuccIdentity : D g ≠ 0 := by
    intro h
    rw [h, zero_mul, map_zero] at heq
    exact (mul_ne_zero ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hDt))
      heq.symm
  refine ⟨hCastSuccIdentity, ?_⟩
  obtain ⟨inlInProof_57, hPadicAlgCl_19⟩ := hτ d
  have hrel := mulIdentity_1564 S t hB τ hlip d
  have hw0 : S.finsuppStrictBound (D g * τ d) = S.finsuppStrictBound (g * D (τ d)) := by
    rw [map_mul, map_mul]
    have hc : S.finsuppStrictBound t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
    apply mul_right_cancel₀ hc
    rw [map_mul] at heq
    calc S.finsuppStrictBound (D g) * S.finsuppStrictBound (τ d) * S.finsuppStrictBound t = (S.finsuppStrictBound (D g) * S.finsuppStrictBound t) * S.finsuppStrictBound (τ d) := by ac_rfl
      _ = S.finsuppStrictBound g * (S.finsuppStrictBound (τ d) * S.finsuppStrictBound (D t)) := by rw [heq]; ac_rfl
      _ = S.finsuppStrictBound g * S.finsuppStrictBound (D (τ d)) * S.finsuppStrictBound t := by rw [← hrel]; ac_rfl
  have hlg : logLeNatAbs (S.w d (D g * τ d)) = logLeNatAbs (S.w d (g * D (τ d))) := by
    rw [S.size, S.size, hw0]
  have n1 : S.w d (D g * τ d) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero hCastSuccIdentity inlInProof_57)
  have n2Impl : S.w d (g * D (τ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero hg hPadicAlgCl_19)
  rcases ((primrecSuccIdentity_42 _ _ n1 n2Impl).2.2.2.2.1).1 (hlip d g) with h | ⟨-, h⟩
  · exact absurd hlg (ne_of_lt h)
  · rw [map_mul, map_mul,
      (primrecSuccIdentity_42 _ _ ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hPadicAlgCl_19)).2.1,
      (primrecSuccIdentity_42 _ _ ((Valuation.ne_zero_iff _).2 hCastSuccIdentity) ((Valuation.ne_zero_iff _).2 inlInProof_57)).2.1]
      at h
    linarith

theorem primrecSuccNonneg_41 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (t : F) (hB : LevelSeven.FieldCharZeroCharZeroQuotData S t) (hDt : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (h1 : ∀ d, primrecSucc (S.w d (τ d)) - primrecSucc (S.w d (D (τ d))) ≤ 1)
    (g : F) (hg : g ≠ 0) (heq : S.finsuppStrictBound (D g * t) = S.finsuppStrictBound g * S.finsuppStrictBound (D t)) (d : S.Dir)
    (hz : primrecSucc (S.w d g) = 0) : 0 ≤ primrecSucc (S.w d (D g)) := by
  have hCastSuccIdentity := (primrecSuccDistinct_9 S t hB hDt τ hτ hlip g hg heq d).1
  have hValuationDistinct_8 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨c, hc⟩ := S.scale g
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hc
    exact hValuationDistinct_8 hc
  have hci : algebraMap K F c⁻¹ ≠ 0 := (map_ne_zero _).2 (inv_ne_zero hc0)
  have hA1 := primrecSuccIdentity_42 (1 : Γ) 1 one_ne_zero one_ne_zero
  have hAddEqSize : logLeNatAbs (1 : Γ) = 0 := hA1.2.2.2.2.2.2.1
  have hPrimrecSuccIdentity_4 : primrecSucc (1 : Γ) = 0 := hA1.2.2.2.2.2.2.2
  have hAlgebraMapIdentity_93 : D (algebraMap K F c⁻¹ * g) = algebraMap K F c⁻¹ * D g := by
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have hAlgebraMapIdentity_156 : S.finsuppStrictBound (algebraMap K F c⁻¹ * g) = 1 := by
    rw [map_mul, hc, ← map_mul, ← RingHom.map_mul, inv_mul_cancel₀ hc0, map_one, map_one]
  have hPrimrecSuccEqConst : primrecSucc (S.w d (algebraMap K F c⁻¹)) = 0 := S.const d _
  have hAlgebraMapNeValuation_3 : S.w d (algebraMap K F c⁻¹) ≠ 0 := (Valuation.ne_zero_iff _).2 hci
  have hOneLeWd : S.w d (algebraMap K F c⁻¹ * g) = 1 := by
    have hNeInProof : S.w d (algebraMap K F c⁻¹ * g) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero hci hg)
    refine (primrecSuccIdentity_42 _ _ hNeInProof one_ne_zero).2.2.2.2.2.1 ?_ ?_
    · rw [S.size, hAlgebraMapIdentity_156, hAddEqSize]
    · rw [map_mul, (primrecSuccIdentity_42 _ _ hAlgebraMapNeValuation_3 ((Valuation.ne_zero_iff _).2 hg)).2.1, hPrimrecSuccEqConst, hz,
        hPrimrecSuccIdentity_4, add_zero]
  obtain ⟨c', hc'⟩ := S.value d _ (le_of_eq hOneLeWd)
  set h := algebraMap K F c⁻¹ * g - algebraMap K F c' with hh
  have isHomogeneousTotalDegree_4 : D h = algebraMap K F c⁻¹ * D g := by
    rw [hh, map_sub, Derivation.map_algebraMap, sub_zero, hAlgebraMapIdentity_93]
  have listHeightLog : h ≠ 0 := by
    intro h0
    have := isHomogeneousTotalDegree_4
    rw [h0, map_zero] at this
    exact mul_ne_zero hci hCastSuccIdentity this.symm
  have hValuationDistinct_28 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 listHeightLog
  have hByIdentity_96 : logLeNatAbs (S.w d h) ≤ 0 := by
    rcases ((primrecSuccIdentity_42 _ _ hValuationDistinct_28 one_ne_zero).2.2.2.2.1).1 (le_of_lt hc') with h' | ⟨h', -⟩
    · linarith
    · linarith
  have hValuationDistinct_16 : S.finsuppStrictBound h ≤ 1 := by
    refine ((primrecSuccIdentity_42 _ _ ((Valuation.ne_zero_iff _).2 listHeightLog) one_ne_zero).2.2.2.2.1).2 ?_
    rw [hAddEqSize, hPrimrecSuccIdentity_4, S.hPrimrecSuccEqZero, ← S.size d]
    rcases lt_or_eq_of_le hByIdentity_96 with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_refl _⟩
  have hValuationDistinct_29 : S.finsuppStrictBound (D t) ≠ 0 := (Valuation.ne_zero_iff _).2 hDt
  have hMulIdentity_183 : S.finsuppStrictBound (D h * t) = S.finsuppStrictBound (D t) := by
    rw [isHomogeneousTotalDegree_4, mul_assoc, map_mul, heq, ← mul_assoc, ← map_mul, hAlgebraMapIdentity_156, one_mul]
  have hbdImpl : S.finsuppStrictBound (D h * t) ≤ S.finsuppStrictBound h * S.finsuppStrictBound (D t) := hB.2 h
  have hbd2 : S.finsuppStrictBound h * S.finsuppStrictBound (D t) ≤ S.finsuppStrictBound (D t) := mul_le_of_le_one_left' hValuationDistinct_16
  have hMulIdentity_144 : S.finsuppStrictBound (D h * t) = S.finsuppStrictBound h * S.finsuppStrictBound (D t) :=
    le_antisymm hbdImpl (by rw [hMulIdentity_183]; exact hbd2)
  have hPadicAlgCl_5 : S.finsuppStrictBound h = 1 := by
    apply mul_right_cancel₀ hValuationDistinct_29
    rw [one_mul, ← hMulIdentity_144, hMulIdentity_183]
  have hPrimrecSuccEqBy : 1 ≤ primrecSucc (S.w d h) := by
    by_contra hcon
    refine absurd hc'
      (not_lt.2 (((primrecSuccIdentity_42 _ _ one_ne_zero hValuationDistinct_28).2.2.2.2.1).2 (Or.inr ⟨?_, ?_⟩)))
    · rw [hAddEqSize, S.size, hPadicAlgCl_5, hAddEqSize]
    · rw [hPrimrecSuccIdentity_4]; omega
  obtain ⟨-, hk⟩ := primrecSuccDistinct_9 S t hB hDt τ hτ hlip h listHeightLog hMulIdentity_144 d
  have hPrimrecSuccIdentity_8 : primrecSucc (S.w d (D h)) = primrecSucc (S.w d (D g)) := by
    rw [isHomogeneousTotalDegree_4, map_mul, (primrecSuccIdentity_42 _ _ hAlgebraMapNeValuation_3 ((Valuation.ne_zero_iff _).2 hCastSuccIdentity)).2.1, hPrimrecSuccEqConst,
      zero_add]
  have := h1 d
  linarith

theorem levelSeven_5 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (t : F) (hB : LevelSeven.FieldCharZeroCharZeroQuotData S t) (hDt : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (X : Set S.Dir) (h1 : ∀ d, primrecSucc (S.w d (τ d)) - primrecSucc (S.w d (D (τ d))) ≤ 1)
    (h0 : ∀ d ∈ X, primrecSucc (S.w d (τ d)) - primrecSucc (S.w d (D (τ d))) ≤ 0) : LevelSeven.PrimrecSuccBaseCondition S X := by
  refine ⟨t, hB, hDt, fun g hg heq d => ?_⟩
  obtain ⟨-, hk⟩ := primrecSuccDistinct_9 S t hB hDt τ hτ hlip g hg heq d
  have ha : primrecSucc (S.w d g) - 1 ≤ primrecSucc (S.w d (D g)) := by
    have := h1 d
    linarith
  refine ⟨ha, fun hValuationDistinct_19 => ?_, fun hX => ?_⟩
  · rcases lt_or_eq_of_le hValuationDistinct_19 with hpos | hzeroImpl
    · linarith
    · exact primrecSuccNonneg_41 S t hB hDt τ hτ hlip h1 g hg heq d hzeroImpl.symm
  · have := h0 d hX
    linarith

theorem valueNeZero_390 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D)
    (hA : A.AtTopMeasureCondition) (hfl : PairSpaceCondition D) (i : A.I) : D (A.z i) ≠ 0 := by
  obtain ⟨η, Φ, he, -, -⟩ := hA i
  intro h
  obtain ⟨c, hc⟩ := hfl.ker _ h
  exact he.free (hc ▸ isAlgebraic_algebraMap c)


theorem levelSeven_4 (hS : LevelSeven.SubmoduleConditionDetCondition) {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} (A : GenIndexLocRedData l D)
    (hA : A.AtTopMeasureCondition) (hF : PairSpaceCondition D) {base : Set F} {T : A.I × PadicAlgCl 2 → Set F}
    (N : InjInjectiveCatData A base T) (x : N.V) : LevelSeven.PrimrecSuccBaseCondition (N.S x) ∅ := by
  set d0 := N.up x with hd0Impl
  have logInProof_154 : ∀ d, A.SubmoduleMatrixCondition_3 (N.src ⟨x, d⟩) ((N.S x).w d) := fun d => (N.mvPolynomialEqLam ⟨x, d⟩).1
  have hDz : ∀ d : (N.S x).Dir,
      D (A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) = D (A.z (N.src ⟨x, d⟩).1) := by
    intro d
    simp
  have hNeInProof : ∀ d : (N.S x).Dir,
      A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2 ≠ 0 := by
    intro d h
    have := (logInProof_154 d).2.1
    rw [h, map_zero] at this
    simp [primrecSucc] at this
  obtain ⟨η, Φ, he, elimSym_2, hpr⟩ := hA (N.src ⟨x, d0⟩).1
  obtain ⟨A', B', C', h1, h2, -⟩ := hS 2 F D rfl (A.z (N.src ⟨x, d0⟩).1) (A.c (N.src ⟨x, d0⟩).1)
    η Φ (A.H (N.src ⟨x, d0⟩).1).tosubmoduleInProof_22 he elimSym_2 hpr (N.src ⟨x, d0⟩).2 (logInProof_154 d0).1
  refine levelSeven_5 (N.S x)
    (A.z (N.src ⟨x, d0⟩).1 - algebraMap _ F (N.src ⟨x, d0⟩).2) ⟨?_, ?_⟩ ?_
    (fun d => A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) ?_ ?_ ∅ ?_
    (fun d hd => absurd hd (Set.notMem_empty d))
  · exact levelSevenAlgebraMap (N.S x) d0 (A.H _).tosubmoduleInProof_22 A' B' C' h1 h2 (logInProof_154 d0).2.1 (logInProof_154 d0).2.2
  · intro g
    rw [← map_mul]
    exact (mapZeroZeroLeLe (N.S x) d0).1 _ _
      (algebraMapBound_44 (A.H _).tosubmoduleInProof_22 _ (logInProof_154 d0).2.2 g)
  · rw [hDz]
    exact valueNeZero_390 A hA hF _
  · intro d
    refine ⟨hNeInProof d, ?_⟩
    rw [hDz]
    exact valueNeZero_390 A hA hF _
  · intro d g
    exact algebraMapBound_44 (A.H _).tosubmoduleInProof_22 _ (logInProof_154 d).2.2 g
  · intro d
    rw [hDz]
    exact (N.mvPolynomialEqLam ⟨x, d⟩).2.2

theorem polynomialMembership_13 {K F : Type} [NormedField K] [Field F] [Algebra K F] (t : F)
    (P : Polynomial K) {k : ℕ} (hk : P.natDegree ≤ k) : Polynomial.aeval t P ∈ placeMax K t k := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Finset.sum_induction _ (· ∈ placeMax K t k) (fun a b ha hb => by simpa using placeMax.add ha hb)
    (placeMax.mono (by simpa using placeMax.c (K := K) (t := t) (0 : K)) (Nat.zero_le k)) fun i hi => ?_
  rw [Algebra.smul_def]
  have hi' : i ≤ k := by have := Finset.mem_range.1 hi; omega
  have h1 : algebraMap K F (P.coeff i) ∈ placeMax K t 0 := placeMax.c (P.coeff i)
  have h2 : t ^ i ∈ placeMax K t (1 * i) := placeMax.pow placeMax.sumIffAeval i
  have h3 := placeMax.mul h1 h2
  rw [zero_add, one_mul] at h3
  exact placeMax.mono h3 hi'

theorem gMembership_39 {K F : Type} [NormedField K] [Field F] [Algebra K F] {t g : F}
    (n : ℕ) (a : ℕ → Polynomial K) {k : ℕ} (hk : ∀ i < n, (a i).natDegree ≤ k)
    (hg : g ^ n + ∑ i ∈ Finset.range n, Polynomial.aeval t (a i) * g ^ i = 0) :
    g ∈ placeMax K t k := by
  intro u hu
  by_contra hlt
  rw [not_le] at hlt
  have hM : (1 : Γ) ≤ max 1 (u t) ^ k := one_le_pow₀ (le_max_left _ _)
  have hg1 : 1 < u g := lt_of_le_of_lt hM hlt
  have hsum : u (∑ i ∈ Finset.range n, Polynomial.aeval t (a i) * g ^ i) < u (g ^ n) := by
    refine Valuation.map_sum_lt u
      (by rw [map_pow]; exact pow_ne_zero _ (lt_trans zero_lt_one hg1).ne') fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [map_mul, map_pow, map_pow]
    have h1 := polynomialMembership_13 (K := K) t (a i) (hk i hi') u hu
    calc u (Polynomial.aeval t (a i)) * u g ^ i < u g * u g ^ i :=
          mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 hlt)
            (pow_pos (lt_trans zero_lt_one hg1) i)
      _ = u g ^ (i + 1) := by rw [pow_succ, mul_comm]
      _ ≤ u g ^ n := pow_le_pow_right₀ hg1.le hi'
  have he : g ^ n = -∑ i ∈ Finset.range n, Polynomial.aeval t (a i) * g ^ i :=
    eq_neg_of_add_eq_zero_left hg
  rw [he, Valuation.map_neg] at hsum
  exact lt_irrefl _ hsum

theorem primrecSuccIdentity_34 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : primrecSucc (γ * δ) = primrecSucc γ + primrecSucc δ := by
  rw [multiplicativeIdentity γ hγ, multiplicativeIdentity δ hδ, mulEqAdd_5, primrecSuccIdentity_3, primrecSuccIdentity_3, primrecSuccIdentity_3]

theorem primrecSuccIdentity_220 (γ : Γ) (n : ℕ) : primrecSucc (γ ^ n) = n * primrecSucc γ := by
  rcases eq_or_ne γ 0 with rfl | h
  · rcases n with _ | n
    · simp [primrecSucc]; rfl
    · simp [primrecSucc]
  · induction n with
    | zero => simp [primrecSucc]; rfl
    | succ n ih =>
      rw [pow_succ, primrecSuccIdentity_34 (pow_ne_zero _ h) h, ih]
      push_cast; ring

theorem primrecSuccEqZero_77 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (c : K) : primrecSucc (w (algebraMap K F c)) = 0 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c
    (show 0 < (primrecSucc (w (algebraMap K F c))).natAbs + 1 by omega)
  have e := primrecSuccIdentity_220 (w (algebraMap K F d)) ((primrecSucc (w (algebraMap K F c))).natAbs + 1)
  rw [← map_pow, ← map_pow, hd] at e
  set m := primrecSucc (w (algebraMap K F c))
  set m' := primrecSucc (w (algebraMap K F d))
  push_cast at e
  rcases eq_or_ne m' 0 with h0 | h0
  · simpa [h0] using e
  · exfalso
    have a := congrArg abs e
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < |m| + 1)] at a
    have : 1 ≤ |m'| := Int.one_le_abs h0
    nlinarith [abs_nonneg m]

namespace existsValuationPadicAlgCl

theorem isAlgebraicIntermediateField_24 {K F : Type} [Field K] [Field F] [Algebra K F] {t t₀ : F}
    (hfin : FiniteDimensional (IntermediateField.adjoin K ({t₀} : Set F)) F)
    (ht : Transcendental K t) : IsAlgebraic (IntermediateField.adjoin K ({t} : Set F)) t₀ := by
  classical
  by_contra h
  have h1 : Transcendental (Algebra.adjoin K ({t} : Set F)) t₀ := by
    open IntermediateField.algebraAdjoinAdjoin in
    exact IntermediateField.transcendental_adjoin_iff.mp h
  have hx : AlgebraicIndependent K (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have h2 : AlgebraicIndependent K (fun o : Option Unit => o.elim t₀ (fun _ => t)) := by
    refine AlgebraicIndependent.option_iff.mpr ⟨hx, ?_⟩
    have e : Set.range (fun _ : Unit => t) = {t} := Set.range_const
    rw [e]
    exact h1
  have h3 := h2.cardinalMk_le_trdeg
  have ha : Algebra.IsAlgebraic (IntermediateField.adjoin K ({t₀} : Set F)) F := inferInstance
  have hb : Algebra.IsAlgebraic (Algebra.adjoin K ({t₀} : Set F)) F := by
    open IntermediateField.algebraAdjoinAdjoin in
    exact IntermediateField.isAlgebraic_adjoin_iff_top.mp ha
  have h4 := Algebra.IsAlgebraic.trdeg_le_cardinalMk K ({t₀} : Set F)
  have h5 := h3.trans h4
  simp at h5

theorem finiteDimensionalIntermediateField_16 {K F : Type} [Field K] [Field F] [Algebra K F] {t t₀ : F}
    (hfin : FiniteDimensional (IntermediateField.adjoin K ({t₀} : Set F)) F)
    (halg : IsAlgebraic (IntermediateField.adjoin K ({t} : Set F)) t₀) :
    FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F := by
  set E := IntermediateField.adjoin K ({t} : Set F)
  set subalgebraInProof_4 := IntermediateField.adjoin K ({t₀} : Set F)
  set M : IntermediateField E F := IntermediateField.adjoin E ({t₀} : Set F)
  have hM : FiniteDimensional E M := IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have hle : subalgebraInProof_4 ≤ M.restrictScalars K := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.mem_adjoin_simple_self E t₀
  let _ : SMul subalgebraInProof_4 M := ⟨fun r m => ⟨(r : F) * m, M.mul_mem (hle r.2) m.2⟩⟩
  have : IsScalarTower subalgebraInProof_4 M F := ⟨fun r m x => by
    show ((r : F) * m) * x = r * (m * x)
    exact mul_assoc _ _ _⟩
  have : FiniteDimensional M F := Module.Finite.of_restrictScalars_finite subalgebraInProof_4 M F
  exact Module.Finite.trans M F

theorem valuationEqAlgebraMap_7 {K F : Type} [NormedField K] [Field F] [Algebra K F] (t : F)
    (P : Polynomial K) :
    ∃ c : K, ∀ w ∈ valuationInProof K t, w (Polynomial.aeval t P) = w (algebraMap K F c) := by
  rcases eq_or_ne P 0 with rfl | hP
  · exact ⟨0, fun w _ => by simp⟩
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image P.support (fun m => ‖P.coeff m‖)
    (Polynomial.support_nonempty.2 hP)
  refine ⟨P.coeff n, fun w hw => ?_⟩
  rw [hw.2 P]
  exact le_antisymm (Finset.sup_le fun m hm => (hw.1 _ _).2 (hmax m hm))
    (Finset.le_sup (f := fun m => w (algebraMap K F (P.coeff m))) hn)

theorem polynomialIff_10 {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F}
    {w w' : Valuation F Γ} (hw : w ∈ valuationInProof K t) (hw' : w' ∈ valuationInProof K t) (P R : Polynomial K) :
    w (Polynomial.aeval t P) ≤ w (Polynomial.aeval t R) ↔
      w' (Polynomial.aeval t P) ≤ w' (Polynomial.aeval t R) := by
  obtain ⟨c, hc⟩ := valuationEqAlgebraMap_7 t P
  obtain ⟨d, hd⟩ := valuationEqAlgebraMap_7 t R
  rw [hc w hw, hd w hw, hc w' hw', hd w' hw', hw.1, hw'.1]

theorem mulIff_51 {F : Type} [Field F] (v : Valuation F Γ) {a b c d : F}
    (hb : b ≠ 0) (hd : d ≠ 0) : v (a / b) ≤ v (c / d) ↔ v (a * d) ≤ v (c * b) := by
  have hpos : 0 < v (b * d) := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff v).2 (mul_ne_zero hb hd)
  rw [← mul_le_mul_iff_of_pos_right hpos, ← map_mul, ← map_mul]
  have e1 : a / b * (b * d) = a * d := by field_simp
  have e2 : c / d * (b * d) = c * b := by field_simp
  rw [e1, e2]

theorem iffIntermediateFieldMemAdjoinSimple {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F}
    {w w' : Valuation F Γ} (hw : w ∈ valuationInProof K t) (hw' : w' ∈ valuationInProof K t) {x y : F}
    (hx : x ∈ IntermediateField.adjoin K ({t} : Set F))
    (hy : y ∈ IntermediateField.adjoin K ({t} : Set F)) :
    w x ≤ w y ↔ w' x ≤ w' y := by
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K x).1 hx
  obtain ⟨R, S, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K y).1 hy
  rcases eq_or_ne (Polynomial.aeval t Q) 0 with hQ | hQ
  · simp [hQ]
  rcases eq_or_ne (Polynomial.aeval t S) 0 with hS | hS
  · simp only [hS, div_zero, map_zero, le_zero_iff, Valuation.zero_iff]
  rw [mulIff_51 w hQ hS, mulIff_51 w' hQ hS, ← map_mul, ← map_mul]
  exact polynomialIff_10 hw hw' _ _

theorem primrecSuccEqZero_90 {K F : Type} [NormedField K] [IsAlgClosed K] [Field F]
    [Algebra K F] {t : F} {w : Valuation F Γ} (hw : w ∈ valuationInProof K t) (P : Polynomial K) :
    primrecSucc (w (Polynomial.aeval t P)) = 0 := by
  rw [hw.2 P]
  refine Finset.sup_induction (p := fun γ : Γ => primrecSucc γ = 0) ?_ ?_ ?_
  · show primrecSucc (⊥ : Γ) = 0
    have h : (⊥ : Γ) = 0 := rfl
    rw [h]; simp [primrecSucc]
  · intro a ha b hb
    rcases le_total a b with h | h
    · rw [sup_of_le_right h]; exact hb
    · rw [sup_of_le_left h]; exact ha
  · intro n _
    exact primrecSuccEqZero_77 w (P.coeff n)

theorem primrecSuccIdentity_226 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    primrecSucc (γ / δ) = primrecSucc γ - primrecSucc δ := by
  have h1 : primrecSucc (δ * δ⁻¹) = 0 := by rw [mul_inv_cancel₀ hδ, ackMembershipEqExp, primrecSuccIdentity_3]
  rw [primrecSuccIdentity_34 hδ (inv_ne_zero hδ)] at h1
  rw [div_eq_mul_inv, primrecSuccIdentity_34 hγ (inv_ne_zero hδ)]
  omega

theorem primrecSuccEqZero_132 {K F : Type} [NormedField K] [IsAlgClosed K] [Field F]
    [Algebra K F] {t : F} {w : Valuation F Γ} (hw : w ∈ valuationInProof K t) {x : F}
    (hx : x ∈ IntermediateField.adjoin K ({t} : Set F)) : primrecSucc (w x) = 0 := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K x).1 hx
  rcases eq_or_ne (Polynomial.aeval t r) 0 with hr | hr
  · rw [hr, zero_div, map_zero]; simp [primrecSucc]
  rcases eq_or_ne (Polynomial.aeval t s) 0 with hs | hs
  · rw [hs, div_zero, map_zero]; simp [primrecSucc]
  rw [map_div₀, primrecSuccIdentity_226 ((w.ne_zero_iff).2 hr) ((w.ne_zero_iff).2 hs),
    primrecSuccEqZero_90 hw, primrecSuccEqZero_90 hw, sub_zero]

theorem primrecSuccEqZero_86 {K F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F]
    {t : F} (hfin : FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F)
    {w : Valuation F Γ} (hw : w ∈ valuationInProof K t) (g : F) : primrecSucc (w g) = 0 := by
  classical
  set E := IntermediateField.adjoin K ({t} : Set F)
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero]; simp [primrecSucc]
  by_contra hm
  have hint : IsIntegral E g := IsIntegral.of_finite E g
  set p := minpoly E g
  have hmonImpl : p.Monic := minpoly.monic hint
  have hp : Polynomial.aeval g p = 0 := minpoly.aeval E g
  set n := p.natDegree
  set T : ℕ → F := fun i => ((p.coeff i : E) : F) * g ^ i
  have hsum : ∑ i ∈ Finset.range (n + 1), T i = 0 := by
    rw [← hp, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]; rfl
  have hMem_25 : w g ≠ 0 := (w.ne_zero_iff).2 hg
  have subgroupZMod_3 : ∀ i, T i ≠ 0 → primrecSucc (w (T i)) = i * primrecSucc (w g) := by
    intro i hi
    have hc : ((p.coeff i : E) : F) ≠ 0 := fun h => hi (by simp only [T, h, zero_mul])
    simp only [T]
    rw [map_mul, map_pow, primrecSuccIdentity_34 ((w.ne_zero_iff).2 hc) (pow_ne_zero _ hMem_25),
      primrecSuccIdentity_220, primrecSuccEqZero_132 hw (p.coeff i).2, zero_add]
  have hTn : T n ≠ 0 := by
    simp only [T]
    rw [show ((p.coeff n : E) : F) = 1 by
      rw [show p.coeff n = 1 from hmonImpl.coeff_natDegree]; rfl, one_mul]
    exact pow_ne_zero _ hg
  obtain ⟨i0, hi0Impl, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1)) (fun i => w (T i))
    ⟨n, Finset.self_mem_range_succ n⟩
  have hpos : w (T i0) ≠ 0 := by
    intro h0
    have := hmax n (Finset.self_mem_range_succ n)
    rw [h0] at this
    exact (w.ne_zero_iff).2 hTn (le_antisymm this zero_le)
  have hT0Impl : T i0 ≠ 0 := (w.ne_zero_iff).1 hpos
  have hlt : ∀ i ∈ (Finset.range (n + 1)).erase i0, w (T i) < w (T i0) := by
    intro i hi
    obtain ⟨hNeInProof, hi'⟩ := Finset.mem_erase.1 hi
    refine lt_of_le_of_ne (hmax i hi') fun heq => ?_
    by_cases hTi : T i = 0
    · exact hpos (by rw [← heq, hTi, map_zero])
    · have h1 := subgroupZMod_3 i hTi
      rw [heq, subgroupZMod_3 i0 hT0Impl] at h1
      have h2 : ((i0 : ℤ) - i) * primrecSucc (w g) = 0 := by rw [sub_mul]; omega
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact hNeInProof (by omega)
      · exact hm h3
  have hrestImpl := Valuation.map_sum_lt w hpos hlt
  have hw0 := congrArg w hsum
  rw [← Finset.add_sum_erase _ _ hi0Impl, Valuation.map_add_eq_of_lt_left w hrestImpl, map_zero] at hw0
  exact hpos hw0

theorem convLhsValuationEq {F : Type} [Field F] {w : Valuation F Γ} (h : ∀ g, primrecSucc (w g) = 0)
    {g : F} (hg : g ≠ 0) : w g = mk (logLeNatAbs (w g)) 0 := by
  conv_lhs => rw [multiplicativeIdentity (w g) ((Valuation.ne_zero_iff w).mpr hg), h g]

theorem iffNotLeLtTrichotomy_2 {F : Type} [Field F] {w : Valuation F Γ}
    (h : ∀ g, primrecSucc (w g) = 0) {g : F} (hg : g ≠ 0) : w g < 1 ↔ logLeNatAbs (w g) < 0 := by
  have e := convLhsValuationEq h hg
  generalize logLeNatAbs (w g) = a at e ⊢
  rw [e, ackMembershipEqExp, ← not_le, iffWithZeroCoeLeCoe]
  constructor
  · intro hh
    rcases lt_trichotomy a 0 with h1 | h1 | h1
    · exact h1
    · exact absurd (Or.inr ⟨h1.symm, le_rfl⟩) hh
    · exact absurd (Or.inl h1) hh
  · rintro hh (h1 | ⟨h1, -⟩) <;> linarith

theorem iffNotLeLtTrichotomy {F : Type} [Field F] {w : Valuation F Γ}
    (h : ∀ g, primrecSucc (w g) = 0) {g : F} (hg : g ≠ 0) : 1 < w g ↔ 0 < logLeNatAbs (w g) := by
  have e := convLhsValuationEq h hg
  generalize logLeNatAbs (w g) = a at e ⊢
  rw [e, ackMembershipEqExp, ← not_le, iffWithZeroCoeLeCoe]
  constructor
  · intro hh
    rcases lt_trichotomy a 0 with h1 | h1 | h1
    · exact absurd (Or.inl h1) hh
    · exact absurd (Or.inr ⟨h1, le_rfl⟩) hh
    · exact h1
  · rintro hh (h1 | ⟨h1, -⟩) <;> linarith

theorem mulEqAdd_127 {F : Type} [Field F] {w : Valuation F Γ}
    (h : ∀ g, primrecSucc (w g) = 0) {g k : F} (hg : g ≠ 0) (hk : k ≠ 0) :
    logLeNatAbs (w (g * k)) = logLeNatAbs (w g) + logLeNatAbs (w k) := by
  have eg := convLhsValuationEq h hg
  have algebraMapIdentity_6 := convLhsValuationEq h hk
  generalize logLeNatAbs (w g) = a at eg ⊢
  generalize logLeNatAbs (w k) = b at algebraMapIdentity_6 ⊢
  rw [map_mul, eg, algebraMapIdentity_6, mulEqAdd_5, multiplicativeEqR]

theorem invNeZeroMulInvCancelEq_3 {F : Type} [Field F] {w : Valuation F Γ}
    (h : ∀ g, primrecSucc (w g) = 0) {g : F} (hg : g ≠ 0) : logLeNatAbs (w g⁻¹) = -logLeNatAbs (w g) := by
  have e := mulEqAdd_127 h hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, map_one, ackMembershipEqExp, multiplicativeEqR] at e
  linarith

theorem powEqAdd_17 {F : Type} [Field F] {w : Valuation F Γ}
    (h : ∀ g, primrecSucc (w g) = 0) {b x : F} (hb : b ≠ 0) (hx : x ≠ 0) (n : ℕ) :
    logLeNatAbs (w (b * x ^ n)) = logLeNatAbs (w b) + n * logLeNatAbs (w x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, mulEqAdd_127 h (mul_ne_zero hb (pow_ne_zero _ hx)) hx,
      ih]
    push_cast; ring

theorem existsKeyPushNeg {F : Type} [Field F] {w₁ w₂ : Valuation F Γ}
    (h₁ : ∀ g, primrecSucc (w₁ g) = 0) (h₂ : ∀ g, primrecSucc (w₂ g) = 0)
    (n₁ : ∃ g, g ≠ 0 ∧ w₁ g < 1) (n₂ : ∃ g, g ≠ 0 ∧ w₂ g < 1)
    (hNeInProof : ¬ w₁.IsEquiv w₂) : ∃ c, w₁ c < 1 ∧ 1 < w₂ c := by
  have key : ∃ x, (w₁ x ≤ 1 ∧ 1 < w₂ x) ∨ (1 < w₁ x ∧ w₂ x ≤ 1) := by
    by_contra hc
    push Not at hc
    apply hNeInProof
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    rcases hc x with ⟨h1, h2⟩
    constructor
    · intro hx
      by_contra hx'
      exact (not_le.mp hx') |> fun hx'' => absurd (h1 hx) (not_le.mpr hx'')
    · intro hx
      by_contra hx'
      exact absurd hx (not_le.mpr (h2 (not_le.mp hx')))
  obtain ⟨x, hx⟩ := key
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · have x0 : x ≠ 0 := by
      rintro rfl
      simp at hx2
    obtain ⟨b, b0Impl, hb⟩ := n₁
    have s2 := (iffNotLeLtTrichotomy h₂ x0).mp hx2
    have s1 := valueNonpos_15 hx1
    have t1 := (iffNotLeLtTrichotomy_2 h₁ b0Impl).mp hb
    obtain ⟨n, hn⟩ := exists_nat_gt (-logLeNatAbs (w₂ b) / logLeNatAbs (w₂ x))
    have c0 : b * x ^ n ≠ 0 := mul_ne_zero b0Impl (pow_ne_zero _ x0)
    refine ⟨b * x ^ n, ?_, ?_⟩
    · rw [iffNotLeLtTrichotomy_2 h₁ c0, powEqAdd_17 h₁ b0Impl x0]
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith
    · rw [iffNotLeLtTrichotomy h₂ c0, powEqAdd_17 h₂ b0Impl x0]
      rw [div_lt_iff₀ s2] at hn
      linarith
  · have x0 : x ≠ 0 := by
      rintro rfl
      simp at hx1
    obtain ⟨b, b0Impl, hb⟩ := n₂
    have s1 := (iffNotLeLtTrichotomy h₁ x0).mp hx1
    have s2 := valueNonpos_15 hx2
    have t2 := (iffNotLeLtTrichotomy_2 h₂ b0Impl).mp hb
    obtain ⟨n, hn⟩ := exists_nat_gt (-logLeNatAbs (w₁ b) / logLeNatAbs (w₁ x))
    have bi : b⁻¹ ≠ 0 := inv_ne_zero b0Impl
    have xiImpl : x⁻¹ ≠ 0 := inv_ne_zero x0
    have c0 : b⁻¹ * x⁻¹ ^ n ≠ 0 := mul_ne_zero bi (pow_ne_zero _ xiImpl)
    refine ⟨b⁻¹ * x⁻¹ ^ n, ?_, ?_⟩
    · rw [iffNotLeLtTrichotomy_2 h₁ c0, powEqAdd_17 h₁ bi xiImpl,
        invNeZeroMulInvCancelEq_3 h₁ b0Impl, invNeZeroMulInvCancelEq_3 h₁ x0]
      rw [div_lt_iff₀ s1] at hn
      rw [mul_neg]
      linarith
    · rw [iffNotLeLtTrichotomy h₂ c0, powEqAdd_17 h₂ bi xiImpl,
        invNeZeroMulInvCancelEq_3 h₂ b0Impl, invNeZeroMulInvCancelEq_3 h₂ x0]
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith

theorem powLtOne_17 {a b : Γ} (ha : a < 1) (hPrimrecSuccEqZero_4 : primrecSucc a = 0) (hobImpl : primrecSucc b = 0) :
    ∀ᶠ n : ℕ in Filter.atTop, a ^ n * b < 1 := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact Filter.Eventually.of_forall fun n => by simp
  rcases eq_or_ne a 0 with rfl | ha0
  · exact Filter.eventually_atTop.2 ⟨1, fun n hn => by simp [zero_pow (by omega : n ≠ 0)]⟩
  obtain ⟨α, rfl⟩ : ∃ α, a = mk α 0 := ⟨logLeNatAbs a, hPrimrecSuccEqZero_4 ▸ multiplicativeIdentity a ha0⟩
  obtain ⟨β, rfl⟩ : ∃ β, b = mk β 0 := ⟨logLeNatAbs b, hobImpl ▸ multiplicativeIdentity b hb⟩
  have hα : α < 0 := by
    by_contra h
    replace h := not_lt.1 h
    refine ha.not_ge ?_
    rw [ackMembershipEqExp, iffWithZeroCoeLeCoe]
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (β / -α)
  refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hpowImpl : mk α 0 ^ n = mk (n * α) 0 := by
    rw [← zpow_natCast, powEqMul_98]
    simp
  have hβ : β < n * -α := by
    have h1 := (div_lt_iff₀ (neg_pos.2 hα)).1 hN
    have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [hpowImpl, mulEqAdd_5, add_zero]
  refine lt_of_not_ge fun h => ?_
  rw [ackMembershipEqExp, iffWithZeroCoeLeCoe] at h
  rcases h with h | ⟨h, -⟩ <;> linarith

theorem oneStrictBound_122 {F : Type} [Field F] {m : ℕ} (ws : Fin m → Valuation F Γ)
    (hr : ∀ i g, primrecSucc (ws i g) = 0) (hn : ∀ i, ∃ g, g ≠ 0 ∧ ws i g < 1)
    (hNeInProof : ∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j)) (i : Fin m) (S : Finset (Fin m))
    (hS : i ∉ S) : ∃ z, 1 < ws i z ∧ ∀ j ∈ S, ws j z < 1 := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨g, hg0, hg⟩ := hn i
    refine ⟨g⁻¹, ?_, by simp⟩
    rw [map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.2 ((ws i).ne_zero_iff.2 hg0))).2 hg
  | insert k S hk ih =>
    obtain ⟨z, hzi, hCoeffMemS⟩ := ih (fun h => hS (Finset.mem_insert_of_mem h))
    have hki : k ≠ i := fun h => hS (h ▸ Finset.mem_insert_self k S)
    obtain ⟨y, hyk, hyi⟩ := existsKeyPushNeg (hr k) (hr i) (hn k) (hn i) (hNeInProof k i hki)
    have logHeightLeFinrank : ∀ᶠ n : ℕ in Filter.atTop, ∀ j ∈ S, ws j z ^ n * ws j y < 1 :=
      (Filter.eventually_all_finset S).2 fun j hj =>
        powLtOne_17 (hCoeffMemS j hj) (hr j z) (hr j y)
    obtain ⟨n, hnS, hn1⟩ := (logHeightLeFinrank.and (Filter.eventually_ge_atTop 1)).exists
    have hInvEqZeroDistinct : ws i z ≠ 0 := (zero_lt_one.trans hzi).ne'
    rcases lt_trichotomy (ws k z) 1 with h | h | h
    · refine ⟨z, hzi, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      exacts [h, hCoeffMemS j hj]
    · refine ⟨z ^ n * y, ?_, fun j hj => ?_⟩
      · rw [map_mul, map_pow]
        exact lt_of_lt_of_le hyi (le_mul_of_one_le_left' (one_le_pow₀ hzi.le))
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [map_mul, map_pow, h, one_pow, one_mul]
          exact hyk
        · rw [map_mul, map_pow]
          exact hnS j hj
    · have hbig : ∀ l, 1 < ws l z → ws l (z ^ n * y / (1 + z ^ n)) = ws l y := by
        intro l hl
        have hAlgebraMapNeZero : ws l z ^ n ≠ 0 := pow_ne_zero _ (zero_lt_one.trans hl).ne'
        have hl1Impl : ws l 1 < ws l (z ^ n) := by
          rw [map_one, map_pow]
          exact one_lt_pow₀ hl (by omega)
        have e : ws l (1 + z ^ n) = ws l z ^ n := by
          rw [(ws l).map_add_eq_of_lt_right hl1Impl, map_pow]
        rw [map_div₀, map_mul, map_pow, e, mul_comm, mul_div_assoc, div_self hAlgebraMapNeZero, mul_one]
      refine ⟨z ^ n * y / (1 + z ^ n), by rw [hbig i hzi]; exact hyi, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [hbig j h]
        exact hyk
      · have hj1 : ws j (z ^ n) < ws j 1 := by
          rw [map_one, map_pow]
          exact pow_lt_one₀ zero_le (hCoeffMemS j hj) (by omega)
        have e : ws j (1 + z ^ n) = 1 := by
          rw [(ws j).map_add_eq_of_lt_left hj1, map_one]
        rw [map_div₀, e, div_one, map_mul, map_pow]
        exact hnS j hj

theorem oneStrictBound_60 {F : Type} [Field F] {m : ℕ} (ws : Fin m → Valuation F Γ)
    (hr : ∀ i g, primrecSucc (ws i g) = 0) (hn : ∀ i, ∃ g, g ≠ 0 ∧ ws i g < 1)
    (hNeInProof : ∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j)) (i : Fin m) :
    ∃ f, ws i (f - 1) < 1 ∧ ∀ j, j ≠ i → ws j f < 1 := by
  obtain ⟨z, hzi, hCoeffMemS⟩ := oneStrictBound_122 ws hr hn hNeInProof i (Finset.univ.erase i) (by simp)
  have hz0Impl : ws i z ≠ 0 := (zero_lt_one.trans hzi).ne'
  have hi1 : ws i 1 < ws i z := by rw [map_one]; exact hzi
  have h1 : ws i (1 + z) = ws i z := (ws i).map_add_eq_of_lt_right hi1
  have h10Impl : (1 + z) ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact hz0Impl h1.symm
  refine ⟨z / (1 + z), ?_, fun j hj => ?_⟩
  · have e : z / (1 + z) - 1 = -(1 + z)⁻¹ := by
      field_simp
      ring
    rw [e, Valuation.map_neg, map_inv₀, h1]
    exact (inv_lt_one₀ (zero_lt_iff.2 hz0Impl)).2 hzi
  · have hj' := hCoeffMemS j (by simp [hj])
    have hj1 : ws j z < ws j 1 := by rw [map_one]; exact hj'
    have e : ws j (1 + z) = 1 := by rw [(ws j).map_add_eq_of_lt_left hj1, map_one]
    rw [map_div₀, e, div_one]
    exact hj'

theorem linearIndependentIntermediateField_4 {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} {m : ℕ}
    (ws : Fin m → Valuation F Γ) (hw : ∀ i, ws i ∈ valuationInProof K t) (f : Fin m → F)
    (h1 : ∀ i, ws i (f i - 1) < 1) (h2 : ∀ i j, j ≠ i → ws j (f i) < 1) :
    LinearIndependent (IntermediateField.adjoin K ({t} : Set F)) f := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a hsum
  by_contra hNeInProof
  push Not at hNeInProof
  obtain ⟨k, hk⟩ := hNeInProof
  have hvalImpl : ∀ i j, ws j (a i • f i) = ws j (a i : F) * ws j (f i) := fun i j => by
    rw [Algebra.smul_def, map_mul, IntermediateField.algebraMap_apply]
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ws k (a i : F))
    ⟨k, Finset.mem_univ _⟩
  have hle : ∀ i, ws i0 (a i : F) ≤ ws i0 (a i0 : F) := fun i =>
    (iffIntermediateFieldMemAdjoinSimple (hw k) (hw i0) (a i).2 (a i0).2).1 (hmax i (Finset.mem_univ _))
  have hk0Impl : (a k : F) ≠ 0 := fun h => hk (Subtype.ext h)
  have hpos : ws i0 (a i0 : F) ≠ 0 := by
    intro h0
    have h' : ws i0 (a k : F) = 0 := le_antisymm (h0 ▸ hle k) zero_le
    exact hk0Impl ((Valuation.zero_iff _).1 h')
  have hf1 : ws i0 (f i0) = 1 := by
    have := Valuation.map_eq_of_sub_lt (ws i0) (x := 1) (y := f i0) (by rw [map_one]; exact h1 i0)
    simpa using this
  have hT : ws i0 (a i0 • f i0) = ws i0 (a i0 : F) := by rw [hvalImpl, hf1, mul_one]
  have hrestImpl : ws i0 (∑ i ∈ Finset.univ.erase i0, a i • f i) < ws i0 (a i0 : F) := by
    refine Valuation.map_sum_lt _ hpos fun i hi => ?_
    have hi0Impl : i ≠ i0 := Finset.ne_of_mem_erase hi
    rw [hvalImpl]
    rcases eq_or_ne (ws i0 (a i : F)) 0 with h0 | h0
    · rw [h0, zero_mul]; exact lt_of_le_of_ne zero_le (Ne.symm hpos)
    · calc ws i0 (a i : F) * ws i0 (f i) < ws i0 (a i : F) * 1 :=
            mul_lt_mul_of_pos_left (h2 i i0 (Ne.symm hi0Impl)) (lt_of_le_of_ne zero_le (Ne.symm h0))
        _ ≤ ws i0 (a i0 : F) := by rw [mul_one]; exact hle i
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => a i • f i) (Finset.mem_univ i0)
  rw [hsum] at hsplit
  have he : a i0 • f i0 = -∑ i ∈ Finset.univ.erase i0, a i • f i :=
    eq_neg_of_add_eq_zero_left hsplit
  rw [← hT, he, Valuation.map_neg] at hrestImpl
  exact lt_irrefl _ hrestImpl

theorem isEquivMembership {F : Type} [Field F] (S : Set (Valuation F Γ)) (N : ℕ)
    (hN : ∀ (m : ℕ) (ws : Fin m → Valuation F Γ), (∀ i, ws i ∈ S) →
      (∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j)) → m ≤ N) :
    ∃ (m : ℕ) (ws : Fin m → Valuation F Γ), (∀ i, ws i ∈ S) ∧
      (∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j)) ∧ ∀ w ∈ S, ∃ i, (ws i).IsEquiv w := by
  classical
  let P : ℕ → Prop := fun m => ∃ ws : Fin m → Valuation F Γ, (∀ i, ws i ∈ S) ∧
    (∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j))
  have h0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨ws, hS, hNeInProof⟩ : P (Nat.findGreatest P N) := Nat.findGreatest_spec (Nat.zero_le N) h0
  refine ⟨_, ws, hS, hNeInProof, ?_⟩
  intro w hw
  by_contra hc
  push Not at hc
  have hP1 : P (Nat.findGreatest P N + 1) := by
    refine ⟨Fin.snoc (α := fun _ => Valuation F Γ) ws w, ?_, ?_⟩
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
      · simpa only [Fin.snoc_castSucc] using hS i
      · simpa only [Fin.snoc_last] using hw
    · intro i j hij
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc]
        exact hNeInProof i j (fun h => hij (by rw [h]))
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact hc i
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact fun h => hc j h.symm
      · exact absurd rfl hij
  obtain ⟨ws', hS', hne'⟩ := hP1
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hN _ ws' hS' hne') ⟨ws', hS', hne'⟩

theorem qNePolynomial_2 {K F : Type} [Field K] [Field F] [Algebra K F] {t x : F}
    (ht : Transcendental K t) (hx : x ∈ IntermediateField.adjoin K ({t} : Set F)) :
    ∃ Q P : Polynomial K, Q ≠ 0 ∧ x * Polynomial.aeval t Q = Polynomial.aeval t P := by
  rw [IntermediateField.mem_adjoin_simple_iff] at hx
  obtain ⟨r, s, rfl⟩ := hx
  by_cases hs : s = 0
  · exact ⟨1, 0, one_ne_zero, by simp [hs]⟩
  · have h0 : Polynomial.aeval t s ≠ 0 := fun h => ht ⟨s, hs, h⟩
    exact ⟨s, r, hs, div_mul_cancel₀ _ h0⟩

theorem rangeDistinct_5 {K F : Type} [Field K] [Field F] [Algebra K F] {t : F}
    (ht : Transcendental K t) (n : ℕ) (c : ℕ → F)
    (hc : ∀ i, c i ∈ IntermediateField.adjoin K ({t} : Set F)) :
    ∃ Δ : Polynomial K, Δ ≠ 0 ∧ ∀ i ∈ Finset.range n, ∃ b : Polynomial K,
      c i * Polynomial.aeval t Δ = Polynomial.aeval t b := by
  choose Q P hQ hP using fun i => qNePolynomial_2 ht (hc i)
  refine ⟨∏ i ∈ Finset.range n, Q i, Finset.prod_ne_zero_iff.mpr fun i _ => hQ i,
    fun i hi => ⟨P i * ∏ j ∈ (Finset.range n).erase i, Q j, ?_⟩⟩
  rw [← Finset.mul_prod_erase _ _ hi, map_mul, map_mul, ← mul_assoc, hP]

theorem polynomialDistinct_11 {K F : Type} [Field K] [Field F] [Algebra K F] {t f : F}
    (ht : Transcendental K t) (hf : IsAlgebraic (IntermediateField.adjoin K ({t} : Set F)) f) :
    ∃ (Δ : Polynomial K) (n : ℕ) (a : ℕ → Polynomial K), Δ ≠ 0 ∧
      (Polynomial.aeval t Δ * f) ^ n + ∑ i ∈ Finset.range n,
        Polynomial.aeval t (a i) * (Polynomial.aeval t Δ * f) ^ i = 0 := by
  classical
  have hi : IsIntegral (IntermediateField.adjoin K ({t} : Set F)) f := hf.isIntegral
  obtain ⟨q, hNatDegreeStrictBound⟩ : ∃ q, q = minpoly (IntermediateField.adjoin K ({t} : Set F)) f := ⟨_, rfl⟩
  have hm : q.Monic := hNatDegreeStrictBound ▸ minpoly.monic hi
  have hq : f ^ q.natDegree + ∑ i ∈ Finset.range q.natDegree,
      algebraMap (IntermediateField.adjoin K ({t} : Set F)) F (q.coeff i) * f ^ i = 0 := by
    have h : Polynomial.aeval f q = 0 := hNatDegreeStrictBound ▸ minpoly.aeval _ f
    rw [hm.as_sum] at h
    simpa only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul,
      Polynomial.aeval_C] using h
  obtain ⟨Δ, hΔ, hb⟩ := rangeDistinct_5 ht q.natDegree
    (fun i => algebraMap (IntermediateField.adjoin K ({t} : Set F)) F (q.coeff i))
    (fun i => (q.coeff i).2)
  choose! b hb using hb
  refine ⟨Δ, q.natDegree, fun i => b i * Δ ^ (q.natDegree - 1 - i), hΔ, ?_⟩
  have key : ∀ i ∈ Finset.range q.natDegree,
      Polynomial.aeval t (b i * Δ ^ (q.natDegree - 1 - i)) * (Polynomial.aeval t Δ * f) ^ i =
      Polynomial.aeval t Δ ^ q.natDegree *
        (algebraMap (IntermediateField.adjoin K ({t} : Set F)) F (q.coeff i) * f ^ i) := by
    intro i hi
    have hinImpl := Finset.mem_range.mp hi
    have e : Polynomial.aeval t Δ ^ q.natDegree = Polynomial.aeval t Δ ^ (q.natDegree - 1 - i) *
        Polynomial.aeval t Δ ^ i * Polynomial.aeval t Δ := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    rw [map_mul, map_pow, ← hb i hi, mul_pow, e]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_pow, ← mul_add, hq, mul_zero]

theorem valuationMembership_9 {K F : Type} [NormedField K] [Field F] [Algebra K F] {t f : F}
    (Δ : Polynomial K) (n : ℕ) (a : ℕ → Polynomial K) (hΔ : Δ ≠ 0)
    (he : (Polynomial.aeval t Δ * f) ^ n + ∑ i ∈ Finset.range n,
        Polynomial.aeval t (a i) * (Polynomial.aeval t Δ * f) ^ i = 0) :
    ∃ (D : F) (k : ℕ), (∀ w ∈ valuationInProof K t, w D = 1) ∧ D * f ∈ placeMax K t k := by
  classical
  obtain ⟨i0, hi0Impl, hmax⟩ := Finset.exists_max_image Δ.support (fun i => ‖Δ.coeff i‖)
    (Polynomial.support_nonempty.2 hΔ)
  have hc0 : Δ.coeff i0 ≠ 0 := Polynomial.mem_support_iff.1 hi0Impl
  refine ⟨algebraMap K F (Δ.coeff i0)⁻¹ * Polynomial.aeval t Δ,
    (Finset.range n).sup fun i => (a i).natDegree, ?_, ?_⟩
  · intro w hw
    have hs : w (Polynomial.aeval t Δ) = w (algebraMap K F (Δ.coeff i0)) := by
      rw [hw.2 Δ]
      apply le_antisymm
      · exact Finset.sup_le fun i hi => (hw.1 _ _).2 (hmax i hi)
      · exact Finset.le_sup (f := fun m => w (algebraMap K F (Δ.coeff m))) hi0Impl
    have hNeInProof : w (algebraMap K F (Δ.coeff i0)) ≠ 0 := by
      rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc0
    rw [map_mul, hs, map_inv₀, map_inv₀, inv_mul_cancel₀ hNeInProof]
  · apply gMembership_39 n (fun i => a i * Polynomial.C ((Δ.coeff i0)⁻¹ ^ (n - i)))
    · intro i hi
      exact (Polynomial.natDegree_mul_C_le _ _).trans
        (Finset.le_sup (f := fun m => (a m).natDegree) (Finset.mem_range.2 hi))
    · have key : ∀ i ∈ Finset.range n,
          Polynomial.aeval t (a i * Polynomial.C ((Δ.coeff i0)⁻¹ ^ (n - i))) *
            (algebraMap K F (Δ.coeff i0)⁻¹ * Polynomial.aeval t Δ * f) ^ i =
          algebraMap K F (Δ.coeff i0)⁻¹ ^ n *
            (Polynomial.aeval t (a i) * (Polynomial.aeval t Δ * f) ^ i) := by
        intro i hi
        rw [map_mul, Polynomial.aeval_C, map_pow]
        conv_rhs => rw [← Nat.sub_add_cancel (Finset.mem_range.1 hi).le]
        ring
      rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_assoc, mul_pow, ← mul_add, he,
        mul_zero]

theorem algebraMapLtOne_41 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {t : F}
    {w : Valuation F Γ} (hw : w ∈ valuationInProof (PadicAlgCl 2) t) :
    w (algebraMap (PadicAlgCl 2) F 2) < 1 := by
  obtain ⟨hN, -⟩ := hw
  have h2 : ‖(2 : PadicAlgCl 2)‖ < 1 := by
    have e : (2 : PadicAlgCl 2) = algebraMap ℚ_[2] (PadicAlgCl 2) ((2 : ℕ) : ℚ_[2]) := by
      rw [map_natCast]; norm_num
    rw [e, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  have h := (hN 1 2).not.2 (by rw [norm_one]; exact not_le.2 h2)
  rw [map_one, map_one] at h
  exact not_le.1 h

end existsValuationPadicAlgCl

theorem existsValuationPadicAlgCl {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    (hC : IsCurveFunctionField (PadicAlgCl 2) F) (t : F) (ht : Transcendental (PadicAlgCl 2) t) :
    ∃ E : Finset (ℕ × F), ∀ w ∈ valuationInProof (PadicAlgCl 2) t, ∃ q ∈ E,
      q.2 ∈ placeMax (PadicAlgCl 2) t q.1 ∧ Le (PadicAlgCl 2) t q.2 1 ∧ w q.2 = 1 ∧
      ∀ w' ∈ valuationInProof (PadicAlgCl 2) t, w' q.2 = 1 → w'.IsEquiv w := by
  classical
  obtain ⟨⟨t₀, -, hHball_26⟩, -⟩ := hC
  have hfin : FiniteDimensional (IntermediateField.adjoin (PadicAlgCl 2) ({t} : Set F)) F :=
    existsValuationPadicAlgCl.finiteDimensionalIntermediateField_16 hHball_26 (existsValuationPadicAlgCl.isAlgebraicIntermediateField_24 hHball_26 ht)
  have hr : ∀ w ∈ valuationInProof (PadicAlgCl 2) t, ∀ g, primrecSucc (w g) = 0 :=
    fun w hw g => existsValuationPadicAlgCl.primrecSuccEqZero_86 hfin hw g
  have hn : ∀ w ∈ valuationInProof (PadicAlgCl 2) t, ∃ g : F, g ≠ 0 ∧ w g < 1 := fun w hw =>
    ⟨algebraMap (PadicAlgCl 2) F 2, (map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 two_ne_zero,
      existsValuationPadicAlgCl.algebraMapLtOne_41 hw⟩
  have hbound : ∀ (m : ℕ) (ws : Fin m → Valuation F Γ), (∀ i, ws i ∈ valuationInProof (PadicAlgCl 2) t) →
      (∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j)) →
      m ≤ Module.finrank (IntermediateField.adjoin (PadicAlgCl 2) ({t} : Set F)) F := by
    intro m ws hws hNeInProof
    choose f hf1 hf2 using fun i =>
      existsValuationPadicAlgCl.oneStrictBound_60 ws (fun i => hr _ (hws i)) (fun i => hn _ (hws i)) hNeInProof i
    have hli := existsValuationPadicAlgCl.linearIndependentIntermediateField_4 ws hws f hf1 hf2
    simpa using hli.fintype_card_le_finrank
  obtain ⟨m, ws, hws, hNeInProof, hallImpl⟩ := existsValuationPadicAlgCl.isEquivMembership _ _ hbound
  choose f hf1 hf2 using fun i =>
    existsValuationPadicAlgCl.oneStrictBound_60 ws (fun i => hr _ (hws i)) (fun i => hn _ (hws i)) hNeInProof i
  choose Δ n a hΔ he using fun i =>
    existsValuationPadicAlgCl.polynomialDistinct_11 ht (Algebra.IsAlgebraic.isAlgebraic (R :=
      IntermediateField.adjoin (PadicAlgCl 2) ({t} : Set F)) (f i))
  choose D k hD hk using fun i => existsValuationPadicAlgCl.valuationMembership_9 (Δ i) (n i) (a i) (hΔ i) (he i)
  have hfi : ∀ i, ws i (f i) = 1 := fun i => by
    have h := (ws i).map_eq_of_sub_lt (x := 1) (y := f i) (by rw [map_one]; exact hf1 i)
    rwa [map_one] at h
  have hvalImpl : ∀ i, ∀ w' ∈ valuationInProof (PadicAlgCl 2) t, w' (D i * f i) = w' (f i) := fun i w' hw' => by
    rw [map_mul, hD i w' hw', one_mul]
  have hle : ∀ i, ∀ w' ∈ valuationInProof (PadicAlgCl 2) t, w' (f i) ≤ 1 := by
    intro i w' hw'
    obtain ⟨j, hj⟩ := hallImpl w' hw'
    have h1 : ws j (f i) ≤ ws j 1 := by
      rw [map_one]
      by_cases hji : j = i
      · subst hji; exact (hfi j).le
      · exact (hf2 i j hji).le
    simpa using (hj (f i) 1).1 h1
  refine ⟨Finset.univ.image (fun i => (k i, D i * f i)), ?_⟩
  intro w hw
  obtain ⟨i, hi⟩ := hallImpl w hw
  refine ⟨(k i, D i * f i), Finset.mem_image_of_mem _ (Finset.mem_univ i), hk i, ?_, ?_, ?_⟩
  · intro w' hw' c hc
    rw [hvalImpl i w' hw']
    have h1 : w' (algebraMap (PadicAlgCl 2) F 1) ≤ w' (algebraMap (PadicAlgCl 2) F c) :=
      (hw'.1 1 c).2 (by simpa using hc)
    rw [map_one, map_one] at h1
    exact (hle i w' hw').trans h1
  · show w (D i * f i) = 1
    rw [hvalImpl i w hw]
    refine le_antisymm (hle i w hw) ?_
    have h1 : ws i 1 ≤ ws i (f i) := by rw [hfi i, map_one]
    simpa using (hi 1 (f i)).1 h1
  · intro w' hw' h1
    rw [hvalImpl i w' hw'] at h1
    obtain ⟨j, hj⟩ := hallImpl w' hw'
    have hji : j = i := by
      by_contra hji
      have h2 : w' 1 ≤ w' (f i) := by rw [h1, map_one]
      have h3 := (hj 1 (f i)).2 h2
      rw [map_one] at h3
      exact absurd (hf2 i j hji) (not_lt.2 h3)
    subst hji
    exact hj.symm.trans hi

theorem valueNonneg_327 {γ : Γ} (h : 1 ≤ γ) : 0 ≤ logLeNatAbs γ := by
  have h0 : γ ≠ 0 := by
    rintro rfl
    exact absurd h (not_le.2 zero_lt_one)
  rw [multiplicativeIdentity γ h0, ackMembershipEqExp, iffWithZeroCoeLeCoe] at h
  rcases h with h | ⟨h, _⟩ <;> linarith

theorem lamNonneg_11 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : GenIndexLocRedData l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : InjInjectiveCatData A base T)
    (hn : ∀ x, InfDetFinDimData (PadicAlgCl 2) (N.S x).finsuppStrictBound) (s t : F) (k : ℕ) (b c : PadicAlgCl 2)
    (u : Valuation F Γ) (hu : PlaceImpl (PadicAlgCl 2) u) (hb : ‖b‖ ≤ 1) (hc : 1 ≤ ‖c‖)
    (hut : u (t - algebraMap (PadicAlgCl 2) F b) < 1)
    (hus : u (s - algebraMap (PadicAlgCl 2) F c) < 1)
    (hbase : t - algebraMap (PadicAlgCl 2) F b ∈ base)
    (hNeInProof : t - algebraMap (PadicAlgCl 2) F b ≠ 0) (hT : ∀ σ, s ∈ T σ ∧ t ∈ T σ ∧ t - 1 ∈ T σ) :
    ∃ x, 0 ≤ lam (N.S x) s t k := by
  set g := t - algebraMap (PadicAlgCl 2) F b with hg
  obtain ⟨i, a, hIn, hiff⟩ := A.all u hu ⟨g, fun h0 => by
    have h1 := dEqOne hu hNeInProof h0
    rw [h1] at hut
    exact lt_irrefl _ hut⟩
  have hvImpl : u.IsEquiv ((A.H i).u a) := Valuation.isEquiv_of_val_le_one hiff
  have hplImpl := ((A.H i).place a hIn).1
  have hMulEqMulNonneg : (A.H i).u a g < 1 := hvImpl.lt_one_iff_lt_one.1 hut
  have hPrimrecSuccDistinct : primrecSucc ((A.H i).u a g) ≠ 0 := fun h0 => by
    have h1 := dEqOne hplImpl hNeInProof h0
    rw [h1] at hMulEqMulNonneg
    exact lt_irrefl _ hMulEqMulNonneg
  obtain ⟨e, -, hend⟩ := N.marks i a hIn ⟨g, hbase, hPrimrecSuccDistinct⟩
  obtain ⟨-, hE⟩ := hend
  refine ⟨e.1, ?_⟩
  have hS := (N.S e.1).size e.2
  have hTs := hT (i, a)
  have hcneImpl : c ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hc
    linarith
  have hws : (N.S e.1).w e.2 s = (N.S e.1).w e.2 (algebraMap (PadicAlgCl 2) F c) :=
    (hE s hTs.1).2.2 c hcneImpl (hvImpl.lt_one_iff_lt_one.1 hus)
  have hs0 : 0 ≤ logLeNatAbs ((N.S e.1).finsuppStrictBound s) := by
    rw [← hS s, hws, hS]
    apply valueNonneg_327
    have := ((hn e.1) 1 c).2 (by simpa using hc)
    simpa using this
  have ht0Impl : logLeNatAbs ((N.S e.1).finsuppStrictBound t) ≤ 0 := by
    rw [← hS t]
    by_cases hb0Impl : b = 0
    · have h1 : (A.H i).u a (t - 1 - algebraMap (PadicAlgCl 2) F (-1)) < 1 := by
        have : t - 1 - algebraMap (PadicAlgCl 2) F (-1) = g := by simp [hg, hb0Impl]
        rw [this]
        exact hMulEqMulNonneg
      have h2 := (hE (t - 1) hTs.2.2).2.2 (-1) (neg_ne_zero.2 one_ne_zero) h1
      apply valueNonpos_15
      have : t = (t - 1) + 1 := by ring
      rw [this]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [h2]
        simp
      · simp
    · have h2 := (hE t hTs.2.1).2.2 b hb0Impl hMulEqMulNonneg
      rw [h2, hS]
      apply valueNonpos_15
      have := ((hn e.1) b 1).2 (by simpa using hb)
      simpa using this
  unfold lam
  rw [max_eq_left ht0Impl, mul_zero, sub_zero]
  exact hs0

theorem oneBound_424 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} {S : DualNumberInProof 2 (PadicAlgCl 2) F D} (d : S.Dir) {g : F}
    (h : S.finsuppStrictBound g ≤ 1) (ho : primrecSucc (S.w d g) = 0) : S.w d g ≤ 1 := by
  by_cases g0Impl : g = 0
  · simp [g0Impl]
  have hx : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 g0Impl
  have hx0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 g0Impl
  rw [multiplicativeIff hx0 one_ne_zero] at h
  rw [multiplicativeIff hx one_ne_zero, S.size d g, ho]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by rwa [S.hPrimrecSuccEqZero g] at h'⟩

theorem ltTrichotomyInlLe_2 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} (S : DualNumberInProof 2 (PadicAlgCl 2) F D) {t : F}
    (hspImpl : ¬ (S.finsuppStrictBound t = 1 ∧ ∀ c : PadicAlgCl 2, ¬ S.finsuppStrictBound (t - algebraMap (PadicAlgCl 2) F c) < 1)) :
    (∀ d, S.w d t ≤ 1) ∨ ∀ d, 1 < S.w d t := by
  rcases lt_trichotomy (S.finsuppStrictBound t) 1 with h | h | h
  · exact Or.inl fun d => (oneStrictBound_2 (S := S) d h).le
  · push Not at hspImpl
    obtain ⟨c, hc⟩ := hspImpl h
    left
    intro d
    have hc1 : S.finsuppStrictBound (algebraMap (PadicAlgCl 2) F c) ≤ 1 := by
      have := S.finsuppStrictBound.map_sub t (t - algebraMap (PadicAlgCl 2) F c)
      rw [sub_sub_cancel, h] at this
      exact this.trans (max_le le_rfl hc.le)
    have := (S.w d).map_add (t - algebraMap (PadicAlgCl 2) F c) (algebraMap (PadicAlgCl 2) F c)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (oneStrictBound_2 (S := S) d hc).le (oneBound_424 d hc1 (S.const d c)))
  · exact Or.inr fun d => by simpa using ltOfNotGeNotGeLt (S := S) d (show S.finsuppStrictBound 1 < S.finsuppStrictBound t by simpa using h)

theorem existsKerIsAlgebraicAlgebraMap {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : GenIndexLocRedData l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : InjInjectiveCatData A base T) (hF : PairSpaceCondition D) (t : F)
    (htrImpl : Transcendental (PadicAlgCl 2) t) (h1 : (1 : F) ∈ base) (htbImpl : t ∈ base)
    (hT : ∀ σ, t ∈ T σ) : ∃ x, ArithmeticActionCondition (N.S x) t := by
  have hD : D t ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := hF.ker t h
    exact htrImpl (by rw [hc]; exact isAlgebraic_algebraMap c)
  have t0 : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  by_contra hno
  have sg : ∀ x, (∀ d, (N.S x).w d t ≤ 1) ∨ ∀ d, 1 < (N.S x).w d t :=
    fun x => ltTrichotomyInlLe_2 (N.S x) fun h => hno ⟨x, h⟩
  obtain ⟨x, d, hx⟩ := N.full t htbImpl 1 h1 (by rwa [div_one])
  obtain ⟨x', d', hx'⟩ := N.full 1 h1 t htbImpl (by
    intro h
    have := D.leibniz t (1 / t)
    rw [mul_one_div_cancel t0, D.map_one_eq_zero, h, smul_zero, zero_add, smul_eq_mul] at this
    exact hD (by simpa [t0] using this.symm))
  rw [map_one] at hx hx'
  have step : ∀ y z, (∃ d d', N.Edge ⟨y, d⟩ ⟨z, d'⟩) →
      ((∀ d, (N.S y).w d t ≤ 1) ↔ ∀ d, (N.S z).w d t ≤ 1) := by
    rintro y z ⟨e1, e2, he⟩
    obtain ⟨-, len, -, hl⟩ := N.edge _ _ he
    have key := (hl t (hT _)).2.2
    constructor
    · intro hy
      exact (sg z).resolve_right fun h => not_le.2 (h e2) (key.1 (hy e1))
    · intro hz
      exact (sg y).resolve_right fun h => not_le.2 (h e1) (key.2 (hz e2))
  have hallImpl : ∀ z, ((∀ d, (N.S N.root).w d t ≤ 1) ↔ ∀ d, (N.S z).w d t ≤ 1) := by
    intro z
    have hz := N.conn z
    induction hz with
    | refl => exact Iff.rfl
    | tail _ hyz ih => exact ih.trans (step _ _ hyz)
  have pxImpl : ∀ d, (N.S x).w d t ≤ 1 := (sg x).resolve_right fun h => lt_asymm hx (h d)
  exact not_lt.2 ((hallImpl x').1 ((hallImpl x).2 pxImpl) d') hx'
end padicAlgCl_5
end Arithmetic.TwoAdicEighthPowers
end
end
