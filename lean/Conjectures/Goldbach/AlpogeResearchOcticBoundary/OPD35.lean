import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD34

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.PadicAlgClMultiplicative -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers
open Classical
namespace CyclicRatioAtlas

theorem bBound_24 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : EtaleCoordinates l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {g : F} (hg : g ≠ 0) {B : ℝ}
    (N : ℕ) (hB : ∀ ρ, IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 ρ → B + N * Real.log ‖ρ‖ ≤ logLeNatAbs (H.v 0 ρ g)) :
    B ≤ logLeNatAbs (W g) := by
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  by_contra hcon
  push Not at hcon
  set k : ℝ := (primrecSucc (W g) : ℝ)
  set ε : ℝ := (B - logLeNatAbs (W g)) / (|k - N| + 1) with hPowIdentity_24
  have hk1Impl : 0 < |k - N| + 1 := by positivity
  have hε : 0 < ε := div_pos (by linarith) hk1Impl
  obtain ⟨ρ, kInProof, algebraMapInProof_148, hρr⟩ := normDistinct_6 p (max r (Real.exp (-ε)))
    (max_lt hr1 (by rw [Real.exp_lt_one_iff]; linarith))
  have hadm : IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 ρ := padicAlgCl_12 kInProof algebraMapInProof_148
  have he := hr ρ hadm (by simpa using (le_max_left _ _).trans_lt hρr)
  simp only [ite_true] at he
  have hx0 : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 kInProof) algebraMapInProof_148
  have hx1 : -ε < Real.log ‖ρ‖ :=
    (Real.lt_log_iff_exp_lt (norm_pos_iff.2 kInProof)).2 ((le_max_right _ _).trans_lt hρr)
  have hB' := hB ρ hadm
  have hk : k * Real.log ‖ρ‖ - N * Real.log ‖ρ‖ ≤ |k - N| * ε := by
    rcases abs_cases (k - N) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have h3 : |k - N| * ε < B - logLeNatAbs (W g) := by
    rw [hPowIdentity_24, mul_div_assoc', div_lt_iff₀ hk1Impl]
    nlinarith [abs_nonneg (k - N)]
  linarith

theorem algebraMapEqLog_10 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : EtaleCoordinates l D z 0} {W : Valuation F Γ} (hG : H.Germ true W)
    (hc : ∀ t : PadicAlgCl p, primrecSucc (W (algebraMap (PadicAlgCl p) F t)) = 0) (t : PadicAlgCl p) :
    logLeNatAbs (W (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  by_cases ht : t = 0
  · subst ht; simp [logLeNatAbs]
  have hg : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).2 ht
  obtain ⟨r, hr1, hr⟩ := hG.2 _ hg
  obtain ⟨ρ, kInProof, algebraMapInProof_148, hρr⟩ := normDistinct_6 p r hr1
  have he := hr ρ (padicAlgCl_12 kInProof algebraMapInProof_148) (by simpa using hρr)
  rw [hc t, H.norm 0 ρ t] at he
  simpa using he.symm

theorem polynomialEqLog_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : EtaleCoordinates l D z 0} {W : Valuation F Γ} (hG : H.Germ true W)
    (hz : Transcendental (PadicAlgCl p) z) (P : Polynomial (PadicAlgCl p)) (n1 : ℕ)
    (hn1 : n1 ∈ P.support) (hmax : ∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) :
    logLeNatAbs (W (Polynomial.aeval z P)) = Real.log ‖P.coeff n1‖ := by
  have hP : P ≠ 0 := by
    rintro rfl
    simp at hn1
  have hNeInProof : Polynomial.aeval z P ≠ 0 := fun h0 => hz ⟨P, hP, h0⟩
  have hc1 : P.coeff n1 ≠ 0 := Polynomial.mem_support_iff.1 hn1
  have hzvImpl : ∀ ρ, IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 ρ →
      H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    intro ρ hρ
    have h1 := H.algebraicIndependentIdentity 0 ρ hρ Polynomial.X
    simp only [map_zero, sub_zero, Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
      Polynomial.coeff_X_one, map_one] at h1
    have hLamBound_4 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hρ.2.1)
    rw [map_div₀, div_eq_one_iff_eq hLamBound_4] at h1
    exact h1
  apply le_antisymm
  · apply bBound_33 hG hNeInProof
    intro ρ hρ
    have subgroupZMod_3 := H.real 0 ρ
    have hlg := H.norm 0 ρ
    have hPowerSeriesBound : H.v 0 ρ z ≤ 1 := by
      rw [hzvImpl ρ hρ, ← map_one (H.v 0 ρ), ← map_one (algebraMap (PadicAlgCl p) F)]
      exact algebraMapBound_28 subgroupZMod_3 hlg (by rw [norm_one]; exact hρ.2.2.1.le)
    have hle : H.v 0 ρ (Polynomial.aeval z P) ≤ H.v 0 ρ (algebraMap _ F (P.coeff n1)) := by
      rw [Polynomial.aeval_eq_sum_range]
      apply Valuation.map_sum_le
      intro n _
      rw [Algebra.smul_def, map_mul, map_pow]
      refine (mul_le_of_le_one_right' (pow_le_one' hPowerSeriesBound n)).trans ?_
      by_cases hn : n ∈ P.support
      · exact algebraMapBound_28 subgroupZMod_3 hlg (hmax n hn)
      · rw [Polynomial.notMem_support_iff.1 hn, map_zero, map_zero]
        exact zero_le
    rw [aIdentity_137 ((Valuation.ne_zero_iff _).2 hNeInProof) (subgroupZMod_3 _),
      algebraMapEqLog_5 subgroupZMod_3 hlg hc1, iffUnfoldWithZero_11] at hle
    exact hle
  · apply bBound_24 hG hNeInProof n1
    intro ρ hρ
    have subgroupZMod_3 := H.real 0 ρ
    have hlg := H.norm 0 ρ
    have kInProof : ρ ≠ 0 := hρ.2.1
    have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (map_ne_zero _).2 kInProof
    have hcomp : Polynomial.aeval z P = Polynomial.aeval
        ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
        (P.comp (Polynomial.C ρ * Polynomial.X)) := by
      rw [Polynomial.aeval_comp]
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_zero, sub_zero]
      rw [mul_div_cancel₀ _ hι]
    have hg := H.algebraicIndependentIdentity 0 ρ hρ (P.comp (Polynomial.C ρ * Polynomial.X))
    rw [← hcomp] at hg
    have hcoefImpl : (P.comp (Polynomial.C ρ * Polynomial.X)).coeff n1 = P.coeff n1 * ρ ^ n1 :=
      Polynomial.comp_C_mul_X_coeff
    have hmem : n1 ∈ (P.comp (Polynomial.C ρ * Polynomial.X)).support := by
      rw [Polynomial.mem_support_iff, hcoefImpl]
      exact mul_ne_zero hc1 (pow_ne_zero _ kInProof)
    have hle := Finset.le_sup (f := fun n =>
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ((P.comp (Polynomial.C ρ * Polynomial.X)).coeff n))) hmem
    rw [← hg] at hle
    simp only [hcoefImpl] at hle
    rw [aIdentity_137 ((Valuation.ne_zero_iff _).2 hNeInProof) (subgroupZMod_3 (Polynomial.aeval z P)),
      algebraMapEqLog_5 subgroupZMod_3 hlg (mul_ne_zero hc1 (pow_ne_zero _ kInProof)),
      iffUnfoldWithZero_11] at hle
    rw [norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 hc1)
      (pow_ne_zero _ (norm_ne_zero_iff.2 kInProof)), Real.log_pow] at hle
    exact hle

theorem logBound_522 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : EtaleCoordinates l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {η : F} (hη : η ≠ 0)
    {c : PadicAlgCl p} (hc : c ≠ 0)
    (h : ∀ ρ, IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 ρ → H.v 0 ρ η ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F c)) :
    logLeNatAbs (W η) ≤ Real.log ‖c‖ := by
  apply bBound_33 hG hη
  intro ρ hρ
  have h1 := h ρ hρ
  rw [algebraMapEqLog_5 (H.real 0 ρ) (H.norm 0 ρ) hc,
    aIdentity_137 ((Valuation.ne_zero_iff _).2 hη) (H.real 0 ρ η),
    iffUnfoldWithZero_11] at h1
  exact h1

theorem monotoneProjMapMax {p : ℕ} {F : Type} [Field F] {u w' : Valuation F Γ} {δ : F → F}
    (hu : IsHomogeneousSubalgebraCondition p u δ) (h : ∀ g, proj (u g) = w' g) : IsHomogeneousSubalgebraCondition p w' δ := by
  refine ⟨fun g k => ?_, fun g k => ?_, ?_⟩
  · simp only [← h]
    rw [← monotoneProj.map_max, ← map_mul]
    exact monotoneProj (hu.add g k)
  · simp only [← h]
    rw [← map_mul, ← map_mul]
    exact monotoneProj (hu.mul g k)
  · simp only [← h]
    rw [← map_mul]
    exact monotoneProj hu.prime

theorem oneBound_287 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (subgroupZMod_3 : ∀ g, primrecSucc (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, logLeNatAbs (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {z η : F} (hgzImpl : ∀ (P : Polynomial (PadicAlgCl p)) (n1 : ℕ), n1 ∈ P.support →
      (∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) →
      u (Polynomial.aeval z P) = multiplicativeOfAdd_6 (Real.log ‖P.coeff n1‖))
    (hz : u z ≤ 1) (hη : u η < 1) : ∀ g ∈ detLog z (0 : PadicAlgCl p) η, u g ≤ 1 := by
  rintro g ⟨A, B, hA, hB, hB0, rfl⟩
  have hc1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → u (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro t ht
    rw [← map_one u, ← map_one (algebraMap (PadicAlgCl p) F)]
    exact algebraMapBound_28 subgroupZMod_3 hlg (by rwa [norm_one])
  have he : ∀ m : Fin 3 →₀ ℕ,
      ∏ i, (![z, algebraMap (PadicAlgCl p) F 0 / z, η] : Fin 3 → F) i ^ m i =
        z ^ m 0 * (0 : F) ^ m 1 * η ^ m 2 := by
    intro m
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, map_zero, zero_div]
  have heImpl : ∀ m : Fin 3 →₀ ℕ, ∏ i, (![z, 0, 0] : Fin 3 → F) i ^ m i =
      z ^ m 0 * (0 : F) ^ m 1 * (0 : F) ^ m 2 := by
    intro m
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  have h0 : u ((0 : F) ^ 0) ≤ 1 ∧ ∀ k : ℕ, u ((0 : F) ^ k) ≤ 1 := by
    refine ⟨by simp, fun k => ?_⟩
    rw [map_pow]
    exact pow_le_one' (by rw [map_zero]; exact zero_le) k
  have hA1 : u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A) ≤ 1 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    apply Valuation.map_sum_le
    intro m _
    rw [he, map_mul, map_mul, map_mul]
    exact mul_le_one' (hc1 _ (hA m))
      (mul_le_one' (mul_le_one' (by rw [map_pow]; exact pow_le_one' hz _) (h0.2 _))
        (by rw [map_pow]; exact pow_le_one' hη.le _))
  set B' : Polynomial (PadicAlgCl p) :=
    MvPolynomial.aeval (![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) B with hB'
  have hunitInProof_5 : Polynomial.aeval z B' = MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B := by
    rw [hB', MvPolynomial.comp_aeval_apply]
    have hf : (fun i => Polynomial.aeval z
        ((![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) = ![z, 0, 0] := by
      funext i
      fin_cases i <;> simp
    rw [hf]
  have hMulNonneg_3 : B'.coeff 0 = B.coeff 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_aeval_eq_eval, hB',
      MvPolynomial.comp_aeval_apply]
    have h00Impl : (fun i => Polynomial.aeval (0 : PadicAlgCl p)
        ((![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) = 0 := by
      funext i
      fin_cases i <;> simp
    rw [h00Impl, MvPolynomial.aeval_zero]
    rfl
  have hmem0 : 0 ∈ B'.support := by
    rw [Polynomial.mem_support_iff, hMulNonneg_3]
    exact norm_ne_zero_iff.1 (by rw [hB0]; exact one_ne_zero)
  have hByIdentity_242 : 1 ≤ u (MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) := by
    rw [← hunitInProof_5]
    obtain ⟨n1, hn1, hmax⟩ := Finset.exists_max_image B'.support (fun n => ‖B'.coeff n‖) ⟨0, hmem0⟩
    rw [hgzImpl B' n1 hn1 hmax, ← oneIdentity_225, iffUnfoldWithZero_11]
    apply Real.log_nonneg
    have := hmax 0 hmem0
    rw [hMulNonneg_3, hB0] at this
    exact this
  have hdiff : u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B -
      MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) < 1 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
      MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
    apply Valuation.map_sum_lt _ one_ne_zero
    intro m _
    rw [← mul_sub, he, heImpl]
    have hfac : z ^ m 0 * (0 : F) ^ m 1 * η ^ m 2 - z ^ m 0 * (0 : F) ^ m 1 * (0 : F) ^ m 2 =
        z ^ m 0 * (0 : F) ^ m 1 * (η ^ m 2 - (0 : F) ^ m 2) := by ring
    rw [hfac, map_mul, map_mul, map_mul]
    have hlast : u (η ^ m 2 - (0 : F) ^ m 2) < 1 := by
      by_cases hm : m 2 = 0
      · rw [hm, pow_zero, pow_zero, sub_self, map_zero]
        exact zero_lt_one
      · rw [zero_pow hm, sub_zero, map_pow]
        exact pow_lt_one' hη hm
    have hFrontierEqSphere : u (z ^ m 0) * u ((0 : F) ^ m 1) ≤ 1 :=
      mul_le_one' (by rw [map_pow]; exact pow_le_one' hz _) (h0.2 _)
    have hinImpl : u (z ^ m 0) * u ((0 : F) ^ m 1) * u (η ^ m 2 - (0 : F) ^ m 2) < 1 :=
      (mul_le_mul' hFrontierEqSphere le_rfl).trans_lt (by rw [one_mul]; exact hlast)
    exact (mul_le_mul' (hc1 _ (hB m)) le_rfl).trans_lt (by rw [one_mul]; exact hinImpl)
  have hBe : 1 ≤ u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) := by
    have hsplit : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B =
        MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B +
          (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B -
            MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) := by ring
    rw [hsplit, Valuation.map_add_eq_of_lt_left _ (hdiff.trans_le hByIdentity_242)]
    exact hByIdentity_242
  have hBDistinct : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B ≠ 0 := by
    intro h0Impl
    rw [h0Impl, map_zero] at hBe
    exact absurd hBe (not_le.2 zero_lt_one)
  calc u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A /
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B)
      ≤ u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A /
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) *
          u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) :=
        le_mul_of_one_le_right' hBe
    _ = u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A) := by
        rw [← map_mul, div_mul_cancel₀ _ hBDistinct]
    _ ≤ 1 := hA1


theorem quotientCarrierValuation_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)} {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w) (hU : OverValuationCondition_4) :
    ∀ d, ∃ φ : F, ∀ g, finsuppStrictBound w (quotientCarrier_6 etaleCoordinates_18 etaleCoordinates_19 HdImpl d g - (HdImpl (ackMembership p)).δ 0 g - φ * D g) ≤
      finsuppStrictBound w (p : F) * finsuppStrictBound w g := by
  intro d
  have hBt := algebraMapNeZero_34 h.triImpl h.factorialBound
  have hEt := hBt.2.1 (rep (ackMembership p)) (repEqOne_2 _)
  have hDz : D (X / Y - algebraMap (PadicAlgCl p) F (rep (ackMembership p))) ≠ 0 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
    exact hBt.2.2
  have mDifferentiableAt := quotientCarrierValuation h
  have hE := quotientCarrierValuation_3 h
  have hG := (h.padicAlgCl_16 (ackMembership p)).1
  have hPolynomialGtAlgebraMap : ∀ g, finsuppStrictBound w g = proj (w (some (some (ackMembership p))) g) := fun g => rfl
  have subgroupZMod_3 : ∀ g, primrecSucc (finsuppStrictBound w g) = 0 := mDifferentiableAt.2.1
  have hPadicAlgCl_12 := algebraMapEqLog_10 hG (mDifferentiableAt.2.2.2.2 _)
  have hlg : ∀ t : PadicAlgCl p, logLeNatAbs (finsuppStrictBound w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
    intro t
    rw [hPolynomialGtAlgebraMap, projIdentity_28, hPadicAlgCl_12]
  have hz := hEt.free
  have hEvalEqZero : ∀ (P : Polynomial (PadicAlgCl p)) (n1 : ℕ), n1 ∈ P.support →
      (∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) →
      finsuppStrictBound w (Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (ackMembership p))) P) =
        multiplicativeOfAdd_6 (Real.log ‖P.coeff n1‖) := by
    intro P n1 hn1 hmax
    have hP : P ≠ 0 := by
      rintro rfl
      simp at hn1
    have hNeInProof : Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (ackMembership p))) P ≠ 0 :=
      fun h0 => hz ⟨P, hP, h0⟩
    rw [aIdentity_137 ((Valuation.ne_zero_iff _).2 hNeInProof) (subgroupZMod_3 _), hPolynomialGtAlgebraMap, projIdentity_28,
      polynomialEqLog_4 hG hz P n1 hn1 hmax]
  have mvPolynomialInProof_1021 : ∀ P : Polynomial (PadicAlgCl p),
      finsuppStrictBound w (Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (ackMembership p))) P) =
        P.support.sup fun n => finsuppStrictBound w (algebraMap (PadicAlgCl p) F (P.coeff n)) := by
    intro P
    by_cases hP : P = 0
    · subst hP
      simp only [map_zero, Polynomial.support_zero, Finset.sup_empty]
      exact le_antisymm zero_le bot_le
    obtain ⟨n1, hn1, hmax⟩ := Finset.exists_max_image P.support (fun n => ‖P.coeff n‖)
      (Polynomial.support_nonempty.2 hP)
    rw [hEvalEqZero P n1 hn1 hmax]
    have hc1 : P.coeff n1 ≠ 0 := Polynomial.mem_support_iff.1 hn1
    apply le_antisymm
    · rw [← algebraMapEqLog_5 subgroupZMod_3 hlg hc1]
      exact Finset.le_sup (f := fun n => finsuppStrictBound w (algebraMap (PadicAlgCl p) F (P.coeff n))) hn1
    · apply Finset.sup_le
      intro n hn
      rw [← algebraMapEqLog_5 subgroupZMod_3 hlg hc1]
      exact algebraMapBound_28 subgroupZMod_3 hlg (hmax n hn)
  have hz1Impl : finsuppStrictBound w (X / Y - algebraMap (PadicAlgCl p) F (rep (ackMembership p))) ≤ 1 := by
    have h1 := hEvalEqZero Polynomial.X 1 (by rw [Polynomial.support_X]; exact Finset.mem_singleton_self 1)
      (by
        intro n hn
        rw [Polynomial.support_X, Finset.mem_singleton] at hn
        rw [hn])
    rw [Polynomial.aeval_X, Polynomial.coeff_X_one, norm_one, Real.log_one,
      oneIdentity_225] at h1
    exact h1.le
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.factorialBound
    rw [norm_zero] at this
    linarith
  have hXLeAdd := h.triImpl.prod
  have hY : Y ≠ 0 := by
    rintro rfl
    simp at hXLeAdd
  have hZImpl : Z ≠ 0 := by
    rintro rfl
    simp at hXLeAdd
  have hAlgebraMapNeMapNeZero_14 : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).2 hα0
  have hValueNonneg_21 : Z / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero hZImpl hAlgebraMapNeMapNeZero_14
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  have hkeyImpl : X / Y * (Z / algebraMap (PadicAlgCl p) F α) *
      (1 - Z / algebraMap (PadicAlgCl p) F α) ^ 2 =
      algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) * (1 + X / Y) ^ 2 := by
    have hs := h.triImpl.sum
    have hX : X ≠ 0 := by
      rintro rfl
      simp at hXLeAdd
    have hZ' : Z = (X * Y)⁻¹ := eq_inv_of_mul_eq_one_right hXLeAdd
    have h1 : 1 - Z / algebraMap (PadicAlgCl p) F α = (X + Y) / algebraMap (PadicAlgCl p) F α := by
      rw [eq_div_iff hAlgebraMapNeMapNeZero_14, sub_mul, div_mul_cancel₀ _ hAlgebraMapNeMapNeZero_14, one_mul]
      linear_combination -hs
    have h2 : 1 + X / Y = (X + Y) / Y := by
      rw [one_add_div hY, add_comm]
    rw [h1, h2, hZ', map_pow, map_inv₀]
    field_simp
  have hvImpl : ∀ ρ, IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 ρ →
      (HdImpl (ackMembership p)).v 0 ρ (Z / algebraMap (PadicAlgCl p) F α) ≤
        (HdImpl (ackMembership p)).v 0 ρ (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) := by
    intro ρ hρ
    have hPrimrecSuccEqZero_8 := (HdImpl (ackMembership p)).real 0 ρ
    have hAckMembershipIdentity_2 := (HdImpl (ackMembership p)).norm 0 ρ
    have kInProof : ρ ≠ 0 := hρ.2.1
    have h1 := (HdImpl (ackMembership p)).algebraicIndependentIdentity 0 ρ hρ Polynomial.X
    simp only [map_zero, sub_zero, Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
      Polynomial.coeff_X_one, map_one] at h1
    have hLamBound_4 : (HdImpl (ackMembership p)).v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 kInProof)
    rw [map_div₀, div_eq_one_iff_eq hLamBound_4] at h1
    have hzlImpl : (HdImpl (ackMembership p)).v 0 ρ (X / Y - algebraMap (PadicAlgCl p) F (rep (ackMembership p))) < 1 := by
      rw [h1, algebraMapEqLog_5 hPrimrecSuccEqZero_8 hAckMembershipIdentity_2 kInProof, ← oneIdentity_225, iffLtIffNotGe_3]
      exact Real.log_neg (norm_pos_iff.2 kInProof) hρ.2.2.1
    have ha0 : rep (ackMembership p) ≠ 0 := norm_ne_zero_iff.1 (by rw [repEqOne_2]; exact one_ne_zero)
    have ha1Impl : (HdImpl (ackMembership p)).v 0 ρ (algebraMap (PadicAlgCl p) F (rep (ackMembership p))) = 1 := by
      rw [algebraMapEqLog_5 hPrimrecSuccEqZero_8 hAckMembershipIdentity_2 ha0, repEqOne_2, Real.log_one, oneIdentity_225]
    have hs : (HdImpl (ackMembership p)).v 0 ρ (X / Y) = 1 := by
      have h3 := Valuation.map_add_eq_of_lt_right ((HdImpl (ackMembership p)).v 0 ρ)
        (x := X / Y - algebraMap (PadicAlgCl p) F (rep (ackMembership p)))
        (y := algebraMap (PadicAlgCl p) F (rep (ackMembership p))) (by rw [ha1Impl]; exact hzlImpl)
      rw [sub_add_cancel, ha1Impl] at h3
      exact h3
    have hAckMembershipIdentity : (HdImpl (ackMembership p)).v 0 ρ (Z / algebraMap (PadicAlgCl p) F α) < 1 :=
      (h.algebraMapPadicAlgCl_9 (ackMembership p)).small 0 ρ hρ
    have hAckMembershipIdentity_3 : (HdImpl (ackMembership p)).v 0 ρ (1 - Z / algebraMap (PadicAlgCl p) F α) = 1 :=
      Valuation.map_one_sub_of_lt _ hAckMembershipIdentity
    have h1s : (HdImpl (ackMembership p)).v 0 ρ (1 + X / Y) ≤ 1 :=
      (Valuation.map_add _ _ _).trans (max_le (by rw [map_one]) hs.le)
    have hk := congrArg (⇑((HdImpl (ackMembership p)).v 0 ρ)) hkeyImpl
    rw [map_mul, map_mul, map_pow, hs, hAckMembershipIdentity_3, one_pow, one_mul, mul_one, map_mul, map_pow] at hk
    rw [hk]
    refine (mul_le_of_le_one_right' ?_).trans (le_of_eq ?_)
    · rw [map_pow]
      exact pow_le_one' h1s 2
    · rw [map_pow (algebraMap (PadicAlgCl p) F)]
  have hAlgebraMapEqBy_20 : finsuppStrictBound w (Z / algebraMap (PadicAlgCl p) F α) < 1 := by
    have hsmImpl := logBound_522 hG hValueNonneg_21 hc0 hvImpl
    rw [aIdentity_137 ((Valuation.ne_zero_iff _).2 hValueNonneg_21) (subgroupZMod_3 _), hPolynomialGtAlgebraMap, projIdentity_28,
      ← oneIdentity_225, iffLtIffNotGe_3]
    refine hsmImpl.trans_lt ?_
    apply Real.log_neg (norm_pos_iff.2 hc0)
    rw [norm_pow, norm_inv]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ h.factorialBound) (by norm_num)
  have hproj : ∀ d' g, proj (w d' g) = finsuppStrictBound w g := by
    intro d' g
    by_cases hg : g = 0
    · subst hg
      simp
    rw [projIdentity_20 ((Valuation.ne_zero_iff _).2 hg), hE d' g,
      ← aIdentity_137 ((Valuation.ne_zero_iff _).2 hg) (subgroupZMod_3 g)]
  have hDetFinThree_3 : IsHomogeneousSubalgebraCondition p (finsuppStrictBound w) (quotientCarrier_6 etaleCoordinates_18 etaleCoordinates_19 HdImpl d) := by
    rcases d with _ | _ | q
    · exact monotoneProjMapMax h.matrixIdentity_579.2.1 (hproj none)
    · exact monotoneProjMapMax h.padicAlgCl_15.2.1 (hproj (some none))
    · exact monotoneProjMapMax (h.padicAlgCl_16 q).2.1 (hproj (some (some q)))
  have hagreeImpl : ∀ t : PadicAlgCl p, (HdImpl (ackMembership p)).δ 0 (algebraMap (PadicAlgCl p) F t) =
      quotientCarrier_6 etaleCoordinates_18 etaleCoordinates_19 HdImpl d (algebraMap (PadicAlgCl p) F t) := by
    intro t
    rcases d with _ | _ | q
    · exact ((HdImpl (ackMembership p)).coeffEqSupport 0 t).trans (etaleCoordinates_18.coeffEqSupport 0 t).symm
    · exact ((HdImpl (ackMembership p)).coeffEqSupport 0 t).trans (etaleCoordinates_19.coeffEqSupport 0 t).symm
    · exact ((HdImpl (ackMembership p)).coeffEqSupport 0 t).trans ((HdImpl q).coeffEqSupport 0 t).symm
  exact hU p F D _ _ _ (finsuppStrictBound w) ((HdImpl (ackMembership p)).δ 0) (quotientCarrier_6 etaleCoordinates_18 etaleCoordinates_19 HdImpl d) hEt (h.hAlgebraMapEqPadicAlgCl (ackMembership p)) hDz
    subgroupZMod_3 hlg mvPolynomialInProof_1021 (oneBound_287 subgroupZMod_3 hlg hEvalEqZero hz1Impl hAlgebraMapEqBy_20) mDifferentiableAt.2.2.2.1 hDetFinThree_3 hagreeImpl

theorem iffWithZeroNeZeroIffExists_4 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (elimSubmodule : primrecSucc a = 0)
    (rangeLeStar : primrecSucc b = 0) : a ≤ b ↔ logLeNatAbs a ≤ logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [primrecSucc, logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at elimSubmodule rangeLeStar ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [elimSubmodule, rangeLeStar]⟩

theorem iffNotLeElimSubmodule (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (elimSubmodule : primrecSucc a = 0)
    (rangeLeStar : primrecSucc b = 0) : a < b ↔ logLeNatAbs a < logLeNatAbs b := by
  rw [← not_le, ← not_le, iffWithZeroNeZeroIffExists_4 b a hb ha rangeLeStar elimSubmodule]

theorem primrecSuccIdentity_125 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  constructor <;> simp [logLeNatAbs, primrecSucc, ← WithZero.coe_one, WithZero.unzero_coe]

theorem projEqPrimrecSucc (γ : Γ) (h : γ ≠ 0) :
    logLeNatAbs (proj γ) = logLeNatAbs γ ∧ primrecSucc (proj γ) = 0 ∧ proj γ ≠ 0 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [proj, basePoint, logLeNatAbs, primrecSucc, WithZero.unzero_coe]

theorem aLtNorm_3 {p : ℕ} [Fact p.Prime] (A : ℝ) (hA : A < 1) :
    ∃ σ : PadicAlgCl p, A < ‖σ‖ ∧ ‖σ‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
    have h := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
    rw [PadicAlgCl.valuation_p] at h
    rw [← h]
    simp
  have hAlgebraMapNeZero : 0 < ‖(p : PadicAlgCl p)‖ := by rw [hpn]; positivity
  have hl1Impl : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [hpn, div_lt_one (by linarith)]
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hAlgebraMapNeZero (max_lt hA one_pos)
  have hn0Impl : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    linarith
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero hn0Impl)
  have hxn : ‖x‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hx]
  refine ⟨x, ?_, ?_⟩
  · by_contra hc
    rw [not_lt] at hc
    have h1 : ‖x‖ ^ n ≤ (max A 0) ^ n :=
      pow_le_pow_left₀ (norm_nonneg x) (hc.trans (le_max_left _ _)) n
    linarith
  · by_contra hc
    rw [not_lt] at hc
    have h1 : (1 : ℝ) ≤ ‖x‖ ^ n := one_le_pow₀ hc
    linarith

theorem subStrictBound_19 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : EtaleCoordinates l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ σ : PadicAlgCl p, IntegralIdentityLogCondition 0 0 σ ∧ |logLeNatAbs (H.v 0 σ f) - logLeNatAbs (w f)| < ε := by
  obtain ⟨r, hr1, hr⟩ := hw.2 f hf
  set m : ℝ := (primrecSucc (w f) : ℝ) with hm
  have hδ : 0 < ε / (|m| + 1) := by positivity
  obtain ⟨σ, hAdjoinRootIdentity, hMapZeroDistinct⟩ := aLtNorm_3 (p := p) (max r (Real.exp (-(ε / (|m| + 1)))))
    (max_lt hr1 (by
      have h5 := Real.exp_lt_exp.mpr (show -(ε / (|m| + 1)) < 0 by linarith)
      simpa using h5))
  have hSpaceMvPolynomial : 0 < ‖σ‖ :=
    lt_of_le_of_lt (Real.exp_pos _).le (lt_of_le_of_lt (le_max_right _ _) hAdjoinRootIdentity)
  have algebraMapInProof_146 : σ ≠ 0 := norm_pos_iff.mp hSpaceMvPolynomial
  have hadm : IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 σ := ⟨Or.inr rfl, algebraMapInProof_146, hMapZeroDistinct, by simpa using hSpaceMvPolynomial⟩
  refine ⟨σ, hadm, ?_⟩
  have h1 := hr σ hadm (by simpa using lt_of_le_of_lt (le_max_left _ _) hAdjoinRootIdentity)
  simp only [↓reduceIte] at h1
  rw [h1]
  have hLogNonneg : Real.log ‖σ‖ < 0 := Real.log_neg hSpaceMvPolynomial hMapZeroDistinct
  have logInProof_152 : -(ε / (|m| + 1)) < Real.log ‖σ‖ := by
    rw [Real.lt_log_iff_exp_lt hSpaceMvPolynomial]
    exact lt_of_le_of_lt (le_max_right _ _) hAdjoinRootIdentity
  have key : |m * Real.log ‖σ‖| < ε := by
    rw [abs_mul, abs_of_neg hLogNonneg]
    have h2 : |m| * -Real.log ‖σ‖ ≤ |m| * (ε / (|m| + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg m)
    have h3 : |m| * (ε / (|m| + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg m]
    linarith
  have h4 : logLeNatAbs (w f) + m * Real.log ‖σ‖ - logLeNatAbs (w f) = m * Real.log ‖σ‖ := by ring
  rw [h4]
  exact key

theorem lBound_20 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : EtaleCoordinates l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (L : ℝ)
    (hL : ∀ σ, IntegralIdentityLogCondition 0 0 σ → logLeNatAbs (H.v 0 σ f) ≤ L) : logLeNatAbs (w f) ≤ L := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, hσ, h1⟩ := subStrictBound_19 H w hw f hf (logLeNatAbs (w f) - L) (by linarith)
  have h2 := hL σ hσ
  rw [abs_lt] at h1
  linarith [h1.1]

theorem lBound_18 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : EtaleCoordinates l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (L : ℝ)
    (hL : ∀ σ, IntegralIdentityLogCondition 0 0 σ → L ≤ logLeNatAbs (H.v 0 σ f)) : L ≤ logLeNatAbs (w f) := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, hσ, h1⟩ := subStrictBound_19 H w hw f hf (L - logLeNatAbs (w f)) (by linarith)
  have h2 := hL σ hσ
  rw [abs_lt] at h1
  linarith [h1.2]

theorem iffOneNeZero (γ : Γ) (h0 : γ ≠ 0) (ho : primrecSucc γ = 0) :
    (γ ≤ 1 ↔ logLeNatAbs γ ≤ 0) ∧ (γ < 1 ↔ logLeNatAbs γ < 0) ∧ (1 ≤ γ ↔ 0 ≤ logLeNatAbs γ) := by
  obtain ⟨l1, oneMemPow⟩ := primrecSuccIdentity_125
  refine ⟨?_, ?_, ?_⟩
  · rw [iffWithZeroNeZeroIffExists_4 γ 1 h0 one_ne_zero ho oneMemPow, l1]
  · rw [iffNotLeElimSubmodule γ 1 h0 one_ne_zero ho oneMemPow, l1]
  · rw [iffWithZeroNeZeroIffExists_4 1 γ one_ne_zero h0 oneMemPow ho, l1]

theorem oneStrictBound_136 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : EtaleCoordinates l D z 0) (σ : PadicAlgCl p)
    (hσ : IntegralIdentityLogCondition 0 0 σ) : H.v 0 σ z < 1 := by
  have hg := H.algebraicIndependentIdentity 0 σ hσ Polynomial.X
  simp only [Polynomial.aeval_X, map_zero, sub_zero, Polynomial.support_X,
    Finset.sup_singleton, Polynomial.coeff_X_one, map_one] at hg
  have algebraMapInProof_146 : algebraMap (PadicAlgCl p) F σ ≠ 0 := (map_ne_zero _).mpr hσ.2.1
  have hv0Impl : H.v 0 σ (algebraMap (PadicAlgCl p) F σ) ≠ 0 := (Valuation.ne_zero_iff _).mpr algebraMapInProof_146
  rw [map_div₀, div_eq_one_iff_eq hv0Impl] at hg
  rw [hg, (iffOneNeZero _ hv0Impl (H.real 0 σ _)).2.1, H.norm]
  exact Real.log_neg (norm_pos_iff.mpr hσ.2.1) hσ.2.2.1

theorem prodLeB_2 {F : Type} [Field F] (V : Valuation F Γ) (f : Fin 3 → F) (B : Γ)
    (hf : ∀ i, V (f i) ≤ 1) (j : Fin 3) (hj : V (f j) ≤ B) (m : Fin 3 →₀ ℕ) (hm : m j ≠ 0) :
    V (∏ i, f i ^ m i) ≤ B := by
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm
  calc V (f j ^ m j) * ∏ i ∈ Finset.univ.erase j, V (f i ^ m i) ≤ V (f j) * 1 := by
        apply mul_le_mul'
        · rw [map_pow, hk, pow_succ]
          calc V (f j) ^ k * V (f j) ≤ 1 * V (f j) :=
                mul_le_mul' (pow_le_one' (hf j) k) le_rfl
            _ = V (f j) := one_mul _
        · apply Finset.prod_le_one
          intro i _
          rw [map_pow]
          exact pow_le_one' (hf i) _
    _ = V (f j) := mul_one _
    _ ≤ B := hj

theorem prodLeB {F : Type} [Field F] (V : Valuation F Γ) (f : Fin 3 → F) (B : Γ)
    (hB : B ≤ 1) (hf : ∀ i, V (f i) ≤ B) (m : Fin 3 →₀ ℕ) :
    V (∏ i, f i ^ m i - ∏ i, (fun _ => (0 : F)) i ^ m i) ≤ B := by
  by_cases hm : m = 0
  · subst hm
    simp
  · obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hm (Finsupp.ext hc)
    have h0 : ∏ i, (fun _ => (0 : F)) i ^ m i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
    rw [h0, sub_zero]
    exact prodLeB_2 V f B (fun i => (hf i).trans hB) j (hf j) m hj

theorem prodBound_42 {F : Type} [Field F] (V : Valuation F Γ) (x y : F) (hx : V x ≤ 1)
    (hy : V y ≤ 1) (m : Fin 3 →₀ ℕ) :
    V (∏ i, ![x, 0, y] i ^ m i - ∏ i, ![x, 0, 0] i ^ m i) ≤ V y := by
  by_cases hm : m 2 = 0
  · have h1 : ∏ i, ![x, 0, y] i ^ m i = ∏ i, ![x, 0, (0 : F)] i ^ m i := by
      simp [Fin.prod_univ_three, hm]
    rw [h1, sub_self, map_zero]
    exact zero_le
  · have h0 : ∏ i, ![x, 0, (0 : F)] i ^ m i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 2) (by simp [hm])
    rw [h0, sub_zero]
    refine prodLeB_2 V _ _ ?_ 2 (by simp) m hm
    intro i
    fin_cases i <;> simp [hx, hy]

theorem mvPolynomialLeB_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (V : Valuation F Γ)
    (hc : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → V (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (f f' : Fin 3 → F) (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM : ∀ m, ‖M.coeff m‖ ≤ 1)
    (B : Γ) (hB : ∀ m : Fin 3 →₀ ℕ, V (∏ i, f i ^ m i - ∏ i, f' i ^ m i) ≤ B) :
    V (MvPolynomial.aeval f M - MvPolynomial.aeval f' M) ≤ B := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  apply V.map_sum_le
  intro m _
  rw [← mul_sub, map_mul]
  calc _ ≤ 1 * B := mul_le_mul' (hc _ (hM m)) (hB m)
    _ = B := one_mul B

theorem algebraMapIdentity_574 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {X Y Z : F} (ht : ConstVarSaturationData D α X Y Z) (hα : α ≠ 0) :
    Z / algebraMap (PadicAlgCl p) F α * (1 - Z / algebraMap (PadicAlgCl p) F α) ^ 2 * (X / Y) =
      algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) * (1 + X / Y) ^ 2 := by
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).mpr hα
  have hp := ht.prod
  have hs := ht.sum
  have hY : Y ≠ 0 := by
    rintro rfl
    simp at hp
  rw [map_pow, map_inv₀]
  set A := algebraMap (PadicAlgCl p) F α
  have h1 : 1 - Z / A = (X + Y) / A := by
    field_simp
    linear_combination -hs
  rw [h1]
  field_simp
  linear_combination (X + Y) ^ 2 * hp

theorem pNePolynomial_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)} {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w) :
    ∀ g, g ≠ 0 → ∃ P Q : Polynomial (PadicAlgCl p), P ≠ 0 ∧ Q ≠ 0 ∧
      finsuppStrictBound w (g * Polynomial.aeval (X / Y) Q / Polynomial.aeval (X / Y) P - 1) < 1 := by
  intro g hg
  have ha1Impl : ‖rep (ackMembership p)‖ = 1 := repEqOne_2 _
  have transcendentalAlgebraMap_9 : Transcendental (PadicAlgCl p) (X / Y - algebraMap (PadicAlgCl p) F (rep (ackMembership p))) :=
    ((algebraMapNeZero_34 h.triImpl h.factorialBound).2.1 _ ha1Impl).free
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.factorialBound
    simp at this
    linarith
  have he := algebraMapIdentity_574 h.triImpl hα0
  have hLogIdentity_68 := fun σ (hσ : IntegralIdentityLogCondition 0 0 σ) => (h.algebraMapPadicAlgCl_9 (ackMembership p)).small 0 σ hσ
  have hG : (HdImpl (ackMembership p)).Germ true (w (some (some (ackMembership p)))) := (h.padicAlgCl_16 (ackMembership p)).1
  have padicAlgCl_22 := h.hAlgebraMapEqPadicAlgCl (ackMembership p) g hg
  have hXY : X / Y ≠ 0 := by
    have hp := h.triImpl.prod
    intro h0
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0 <;> simp [h0] at hp
  set a : PadicAlgCl p := rep (ackMembership p) with ha
  set z1Impl := X / Y - algebraMap (PadicAlgCl p) F a with hz1Impl
  set η := Z / algebraMap (PadicAlgCl p) F α with hη
  set H := HdImpl (ackMembership p) with hH
  set w1Impl := w (some (some (ackMembership p))) with hw1
  have hW : ∀ f, finsuppStrictBound w f = proj (w1Impl f) := fun f => rfl
  have hPadicAlgCl_9 : ∀ f, f ≠ 0 → (finsuppStrictBound w f ≤ 1 ↔ logLeNatAbs (w1Impl f) ≤ 0) ∧ (finsuppStrictBound w f < 1 ↔ logLeNatAbs (w1Impl f) < 0) ∧
      (1 ≤ finsuppStrictBound w f ↔ 0 ≤ logLeNatAbs (w1Impl f)) := by
    intro f hf
    obtain ⟨h1, h2, h3⟩ := projEqPrimrecSucc _ ((Valuation.ne_zero_iff _).mpr hf)
    rw [hW, ← h1]
    exact iffOneNeZero _ h3 h2
  have hPadicAlgCl_16 : ∀ σ f, f ≠ 0 → (H.v 0 σ f ≤ 1 ↔ logLeNatAbs (H.v 0 σ f) ≤ 0) ∧
      (H.v 0 σ f < 1 ↔ logLeNatAbs (H.v 0 σ f) < 0) ∧ (1 ≤ H.v 0 σ f ↔ 0 ≤ logLeNatAbs (H.v 0 σ f)) :=
    fun σ f hf => iffOneNeZero _ ((Valuation.ne_zero_iff _).mpr hf) (H.real 0 σ f)
  have hle : ∀ f, (∀ σ, IntegralIdentityLogCondition 0 0 σ → H.v 0 σ f ≤ 1) → finsuppStrictBound w f ≤ 1 := by
    intro f hf
    by_cases h0 : f = 0
    · simp [h0]
    rw [(hPadicAlgCl_9 f h0).1]
    exact lBound_20 H w1Impl hG f h0 0 (fun σ hσ => ((hPadicAlgCl_16 σ f h0).1).mp (hf σ hσ))
  have hgeImpl : ∀ f, f ≠ 0 → (∀ σ, IntegralIdentityLogCondition 0 0 σ → 1 ≤ H.v 0 σ f) → 1 ≤ finsuppStrictBound w f := by
    intro f h0 hf
    rw [(hPadicAlgCl_9 f h0).2.2]
    exact lBound_18 H w1Impl hG f h0 0 (fun σ hσ => ((hPadicAlgCl_16 σ f h0).2.2).mp (hf σ hσ))
  have hlt : ∀ f, f ≠ 0 → finsuppStrictBound w f < 1 → ∃ σ, IntegralIdentityLogCondition 0 0 σ ∧ H.v 0 σ f < 1 := by
    intro f h0 hf
    rw [(hPadicAlgCl_9 f h0).2.1] at hf
    obtain ⟨σ, hσ, h1⟩ := subStrictBound_19 H w1Impl hG f h0 (-(logLeNatAbs (w1Impl f))) (by linarith)
    refine ⟨σ, hσ, (hPadicAlgCl_16 σ f h0).2.1.mpr ?_⟩
    rw [abs_lt] at h1
    linarith [h1.2]
  have hvc : ∀ σ, IntegralIdentityLogCondition 0 0 σ → ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 →
      H.v 0 σ (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro σ hσ t ht
    by_cases t0 : t = 0
    · simp [t0]
    rw [(hPadicAlgCl_16 σ _ ((map_ne_zero _).mpr t0)).1, H.norm]
    exact Real.log_nonpos (norm_nonneg t) ht
  have hAlgebraMapIdentity_91 : ∀ σ, IntegralIdentityLogCondition 0 0 σ → ∀ t : PadicAlgCl p, ‖t‖ = 1 →
      H.v 0 σ (algebraMap (PadicAlgCl p) F t) = 1 := by
    intro σ hσ t ht
    have t0 : t ≠ 0 := by
      rintro rfl
      simp at ht
    apply le_antisymm (hvc σ hσ t ht.le)
    rw [(hPadicAlgCl_16 σ _ ((map_ne_zero _).mpr t0)).2.2, H.norm, ht, Real.log_one]
  have hWcImpl : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → finsuppStrictBound w (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => hle _ (fun σ hσ => hvc σ hσ t ht)
  have hAlgebraMapEqBy_63 : ∀ t : PadicAlgCl p, ‖t‖ < 1 → finsuppStrictBound w (algebraMap (PadicAlgCl p) F t) < 1 := by
    intro t ht
    by_cases t0 : t = 0
    · simp [t0]
    have ne : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).mpr t0
    rw [(hPadicAlgCl_9 _ ne).2.1]
    have h1 := lBound_20 H w1Impl hG _ ne (Real.log ‖t‖) (fun σ hσ => by rw [H.norm])
    linarith [Real.log_neg (norm_pos_iff.mpr t0) ht]
  have hValuationEqOne_3 : ∀ σ, IntegralIdentityLogCondition 0 0 σ → H.v 0 σ z1Impl < 1 := oneStrictBound_136 H
  have hCommuteIdentity : finsuppStrictBound w z1Impl ≤ 1 := hle _ (fun σ hσ => (hValuationEqOne_3 σ hσ).le)
  have hPadicAlgCl_17 : finsuppStrictBound w η ≤ 1 := hle _ (fun σ hσ => (hLogIdentity_68 σ hσ).le)
  have hvs : ∀ σ, IntegralIdentityLogCondition 0 0 σ → H.v 0 σ (X / Y) = 1 := by
    intro σ hσ
    have e : X / Y = z1Impl + algebraMap (PadicAlgCl p) F a := by rw [hz1Impl]; ring
    rw [congrArg (fun x => H.v 0 σ x) e,
      Valuation.map_add_eq_of_lt_right _ (by rw [hAlgebraMapIdentity_91 σ hσ a ha1Impl]; exact hValuationEqOne_3 σ hσ),
      hAlgebraMapIdentity_91 σ hσ a ha1Impl]
  have hWs : finsuppStrictBound w (X / Y) = 1 :=
    le_antisymm (hle _ (fun σ hσ => (hvs σ hσ).le)) (hgeImpl _ hXY (fun σ hσ => (hvs σ hσ).ge))
  obtain ⟨hValueNonneg_29, hAdjoinRootIdentity, hMapZeroDistinct⟩ := aLtNorm_3 (p := p) 0 one_pos
  have algebraMapInProof_146 : IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 hValueNonneg_29 :=
    ⟨Or.inr rfl, norm_pos_iff.mp hAdjoinRootIdentity, hMapZeroDistinct, by simpa using hAdjoinRootIdentity⟩
  have hLogEqBy_42 : finsuppStrictBound w η < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have hOneBound_22 : finsuppStrictBound w η = 1 := le_antisymm hPadicAlgCl_17 hc
    have hc3 : ‖α⁻¹ ^ 3‖ < 1 := by
      rw [norm_pow, norm_inv]
      exact pow_lt_one₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_lt_one_of_one_lt₀ h.factorialBound) (by norm_num)
    have h1 : finsuppStrictBound w (1 - η) < 1 := by
      have h2 : finsuppStrictBound w (1 - η) ^ 2 = finsuppStrictBound w (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) *
          finsuppStrictBound w (1 + X / Y) ^ 2 := by
        have h5 := congrArg (finsuppStrictBound w) he
        simpa only [map_mul, map_pow, hOneBound_22, hWs, one_mul, mul_one] using h5
      have hr : finsuppStrictBound w (1 - η) ^ 2 < 1 := by
        rw [h2]
        calc _ ≤ finsuppStrictBound w (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) * 1 :=
              mul_le_mul' le_rfl (pow_le_one' (le_trans (Valuation.map_add _ _ _)
                (max_le (by simp) hWs.le)) 2)
          _ < 1 := by rw [mul_one]; exact hAlgebraMapEqBy_63 _ hc3
      by_contra h3
      rw [not_lt] at h3
      exact absurd hr (not_lt.mpr (one_le_pow_of_one_le' h3 2))
    have hNeInProof : 1 - η ≠ 0 := by
      intro h0
      have h4 := hLogIdentity_68 hValueNonneg_29 algebraMapInProof_146
      rw [show η = 1 by linear_combination -h0, map_one] at h4
      exact lt_irrefl _ h4
    obtain ⟨σ, hσ, h2⟩ := hlt _ hNeInProof h1
    have h3 : H.v 0 σ 1 < 1 := by
      calc H.v 0 σ 1 = H.v 0 σ (η + (1 - η)) := by ring_nf
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ < 1 := max_lt (hLogIdentity_68 σ hσ) h2
    rw [map_one] at h3
    exact lt_irrefl _ h3

  have hfv : (![z1Impl, algebraMap (PadicAlgCl p) F 0 / z1Impl, η] : Fin 3 → F) = ![z1Impl, 0, η] := by
    simp
  have hAevalIdentity_42 : ∀ V : Valuation F Γ,
      (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → V (algebraMap (PadicAlgCl p) F t) ≤ 1) →
      V z1Impl ≤ 1 → V η ≤ 1 → ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      V (MvPolynomial.aeval ![z1Impl, 0, η] M - algebraMap (PadicAlgCl p) F (M.coeff 0)) ≤
        max (V z1Impl) (V η) := by
    intro V hc hz existsCongr M hM
    have h1 := mvPolynomialLeB_5 V hc ![z1Impl, 0, η] (fun _ => 0) M hM (max (V z1Impl) (V η))
      (prodLeB V _ _ (max_le hz existsCongr) (by intro i; fin_cases i <;> simp))
    rwa [MvPolynomial.aeval_zero', MvPolynomial.constantCoeff_eq] at h1
  have hCoeffBound_5 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      ‖M.coeff 0‖ = 1 → finsuppStrictBound w (MvPolynomial.aeval ![z1Impl, 0, η] M) = 1 := by
    intro M hM h0
    have hvImpl : ∀ σ, IntegralIdentityLogCondition 0 0 σ → H.v 0 σ (MvPolynomial.aeval ![z1Impl, 0, η] M) = 1 := by
      intro σ hσ
      have h1 := hAevalIdentity_42 (H.v 0 σ) (hvc σ hσ) (hValuationEqOne_3 σ hσ).le (hLogIdentity_68 σ hσ).le M hM
      rw [← hAlgebraMapIdentity_91 σ hσ _ h0]
      apply Valuation.map_eq_of_sub_lt
      rw [hAlgebraMapIdentity_91 σ hσ _ h0]
      exact lt_of_le_of_lt h1 (max_lt (hValuationEqOne_3 σ hσ) (hLogIdentity_68 σ hσ))
    have hNeInProof : MvPolynomial.aeval ![z1Impl, 0, η] M ≠ 0 := by
      intro h0Impl
      have h2 := hvImpl hValueNonneg_29 algebraMapInProof_146
      rw [h0Impl, map_zero] at h2
      exact zero_ne_one h2
    exact le_antisymm (hle _ (fun σ hσ => (hvImpl σ hσ).le)) (hgeImpl _ hNeInProof (fun σ hσ => (hvImpl σ hσ).ge))
  have hEle : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      finsuppStrictBound w (MvPolynomial.aeval ![z1Impl, 0, η] M) ≤ 1 := by
    intro M hM
    have h1 := hAevalIdentity_42 (finsuppStrictBound w) hWcImpl hCommuteIdentity hPadicAlgCl_17 M hM
    calc finsuppStrictBound w (MvPolynomial.aeval ![z1Impl, 0, η] M)
        = finsuppStrictBound w ((MvPolynomial.aeval ![z1Impl, 0, η] M - algebraMap (PadicAlgCl p) F (M.coeff 0)) +
          algebraMap (PadicAlgCl p) F (M.coeff 0)) := by rw [sub_add_cancel]
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ 1 := max_le (h1.trans (max_le hCommuteIdentity hPadicAlgCl_17)) (hWcImpl _ (hM 0))
  have hCoeffBound_4 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      finsuppStrictBound w (MvPolynomial.aeval ![z1Impl, 0, η] M - MvPolynomial.aeval ![z1Impl, 0, 0] M) ≤ finsuppStrictBound w η :=
    fun M hM => mvPolynomialLeB_5 (finsuppStrictBound w) hWcImpl _ _ M hM _ (prodBound_42 (finsuppStrictBound w) z1Impl η hCommuteIdentity hPadicAlgCl_17)
  have aevalEqEvalEval : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), Polynomial.aeval (X / Y)
      (MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] M) =
        MvPolynomial.aeval ![z1Impl, 0, 0] M := by
    intro M
    have h1 := DFunLike.congr_fun (MvPolynomial.comp_aeval ![Polynomial.X - Polynomial.C a, 0, 0]
      (Polynomial.aeval (R := PadicAlgCl p) (X / Y))) M
    rw [AlgHom.comp_apply] at h1
    have hvImpl : (fun i => Polynomial.aeval (X / Y)
        ((![Polynomial.X - Polynomial.C a, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) =
        ![z1Impl, 0, 0] := by
      funext i
      fin_cases i <;> simp [hz1Impl]
    rw [h1, hvImpl]
  have hcomp : ∀ R : Polynomial (PadicAlgCl p),
      Polynomial.aeval (X / Y) (R.comp (Polynomial.X - Polynomial.C a)) =
        Polynomial.aeval z1Impl R := by
    intro R
    rw [Polynomial.aeval_comp]
    simp [hz1Impl]
  obtain ⟨P, Q, -, hP0, hAevalGtElim, hu, hu'⟩ := padicAlgCl_22
  unfold detLog at hu hu'
  obtain ⟨A, B, hA, hB, hB0, hu⟩ := hu
  obtain ⟨A', B', hA', hB', hB0', hu'⟩ := hu'
  rw [hfv] at hu hu'
  have hPz : Polynomial.aeval z1Impl P ≠ 0 := fun h0 => transcendentalAlgebraMap_9 ⟨P, hP0, h0⟩
  have hQz : Polynomial.aeval z1Impl Q ≠ 0 := fun h0 => transcendentalAlgebraMap_9 ⟨Q, hAevalGtElim, h0⟩
  have supportCoeff_38 := hCoeffBound_5 B hB hB0
  have hHBIdentity_6 := hCoeffBound_5 B' hB' hB0'
  have hMvPolynomialDistinct_28 : MvPolynomial.aeval ![z1Impl, 0, η] B ≠ 0 := by
    intro h0
    rw [h0, map_zero] at supportCoeff_38
    exact zero_ne_one supportCoeff_38
  have hIsUnitEqBy : finsuppStrictBound w (g * Polynomial.aeval z1Impl Q / Polynomial.aeval z1Impl P) = 1 := by
    have h1 : finsuppStrictBound w (g * Polynomial.aeval z1Impl Q / Polynomial.aeval z1Impl P) ≤ 1 := by
      rw [hu, map_div₀, supportCoeff_38, div_one]
      exact hEle A hA
    have h2 : finsuppStrictBound w (Polynomial.aeval z1Impl P / (g * Polynomial.aeval z1Impl Q)) ≤ 1 := by
      rw [hu', map_div₀, hHBIdentity_6, div_one]
      exact hEle A' hA'
    have h3 : g * Polynomial.aeval z1Impl Q / Polynomial.aeval z1Impl P *
        (Polynomial.aeval z1Impl P / (g * Polynomial.aeval z1Impl Q)) = 1 := by
      field_simp
    have h4 := congrArg (finsuppStrictBound w) h3
    rw [map_mul, map_one] at h4
    by_contra hNeInProof
    have h5 : finsuppStrictBound w (g * Polynomial.aeval z1Impl Q / Polynomial.aeval z1Impl P) < 1 := lt_of_le_of_ne h1 hNeInProof
    have h6Impl : finsuppStrictBound w (g * Polynomial.aeval z1Impl Q / Polynomial.aeval z1Impl P) *
        finsuppStrictBound w (Polynomial.aeval z1Impl P / (g * Polynomial.aeval z1Impl Q)) < 1 :=
      calc _ ≤ finsuppStrictBound w (g * Polynomial.aeval z1Impl Q / Polynomial.aeval z1Impl P) * 1 := mul_le_mul' le_rfl h2
        _ < 1 := by rw [mul_one]; exact h5
    rw [h4] at h6Impl
    exact lt_irrefl _ h6Impl
  have hAMembership : finsuppStrictBound w (MvPolynomial.aeval ![z1Impl, 0, η] A) = 1 := by
    have h1 : MvPolynomial.aeval ![z1Impl, 0, η] A =
        g * Polynomial.aeval z1Impl Q / Polynomial.aeval z1Impl P * MvPolynomial.aeval ![z1Impl, 0, η] B := by
      rw [hu]
      field_simp
    rw [h1, map_mul, hIsUnitEqBy, supportCoeff_38, one_mul]
  have locInProof_63 := lt_of_le_of_lt (hCoeffBound_4 A hA) hLogEqBy_42
  have hlowerEq := lt_of_le_of_lt (hCoeffBound_4 B hB) hLogEqBy_42
  have hMvPolynomialIdentity_114 : finsuppStrictBound w (MvPolynomial.aeval ![z1Impl, 0, 0] A) = 1 := by
    rw [← hAMembership]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, hAMembership]
    exact locInProof_63
  have hMvPolynomialIdentity_115 : finsuppStrictBound w (MvPolynomial.aeval ![z1Impl, 0, 0] B) = 1 := by
    rw [← supportCoeff_38]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, supportCoeff_38]
    exact hlowerEq
  have hMvPolynomialDistinct_9 : MvPolynomial.aeval ![z1Impl, 0, 0] A ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hMvPolynomialIdentity_114
    exact zero_ne_one hMvPolynomialIdentity_114
  have hMvPolynomialDistinct_16 : MvPolynomial.aeval ![z1Impl, 0, 0] B ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hMvPolynomialIdentity_115
    exact zero_ne_one hMvPolynomialIdentity_115
  obtain ⟨ContainsSpecialLinearCharZero, hEAImpl⟩ : ∃ x, x = MvPolynomial.aeval ![z1Impl, 0, η] A := ⟨_, rfl⟩
  obtain ⟨EB, algebraMapInProof_155⟩ : ∃ x, x = MvPolynomial.aeval ![z1Impl, 0, η] B := ⟨_, rfl⟩
  obtain ⟨A0Impl, hA0Impl⟩ : ∃ x, x = MvPolynomial.aeval ![z1Impl, 0, 0] A := ⟨_, rfl⟩
  obtain ⟨constantZeroImpl, hB0'⟩ : ∃ x, x = MvPolynomial.aeval ![z1Impl, 0, 0] B := ⟨_, rfl⟩
  rw [← hEAImpl, ← algebraMapInProof_155] at hu
  rw [← algebraMapInProof_155] at supportCoeff_38 hMvPolynomialDistinct_28
  rw [← hA0Impl] at hMvPolynomialIdentity_114 hMvPolynomialDistinct_9
  rw [← hB0'] at hMvPolynomialIdentity_115 hMvPolynomialDistinct_16
  rw [← hEAImpl, ← hA0Impl] at locInProof_63
  rw [← algebraMapInProof_155, ← hB0'] at hlowerEq
  refine ⟨P.comp (Polynomial.X - Polynomial.C a) *
      MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] A,
    Q.comp (Polynomial.X - Polynomial.C a) *
      MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] B, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (Polynomial.aeval (X / Y)) h0
    rw [map_mul, hcomp, aevalEqEvalEval, ← hA0Impl, map_zero] at h1
    exact mul_ne_zero hPz hMvPolynomialDistinct_9 h1
  · intro h0
    have h1 := congrArg (Polynomial.aeval (X / Y)) h0
    rw [map_mul, hcomp, aevalEqEvalEval, ← hB0', map_zero] at h1
    exact mul_ne_zero hQz hMvPolynomialDistinct_16 h1
  · rw [map_mul, map_mul, hcomp, hcomp, aevalEqEvalEval, aevalEqEvalEval, ← hA0Impl, ← hB0']
    have key : g * (Polynomial.aeval z1Impl Q * constantZeroImpl) / (Polynomial.aeval z1Impl P * A0Impl) - 1 =
        ((ContainsSpecialLinearCharZero - A0Impl) * constantZeroImpl - A0Impl * (EB - constantZeroImpl)) / (EB * A0Impl) := by
      have h1 : g * (Polynomial.aeval z1Impl Q * constantZeroImpl) / (Polynomial.aeval z1Impl P * A0Impl) =
          g * Polynomial.aeval z1Impl Q / Polynomial.aeval z1Impl P * constantZeroImpl / A0Impl := by
        ring
      rw [h1, hu]
      field_simp
      ring
    rw [key, map_div₀, map_mul, supportCoeff_38, hMvPolynomialIdentity_114, mul_one, div_one]
    calc finsuppStrictBound w ((ContainsSpecialLinearCharZero - A0Impl) * constantZeroImpl - A0Impl * (EB - constantZeroImpl))
        ≤ max (finsuppStrictBound w ((ContainsSpecialLinearCharZero - A0Impl) * constantZeroImpl)) (finsuppStrictBound w (A0Impl * (EB - constantZeroImpl))) := Valuation.map_sub _ _ _
      _ < 1 := by
        rw [map_mul, map_mul, hMvPolynomialIdentity_115, hMvPolynomialIdentity_114, mul_one, one_mul]
        exact max_lt locInProof_63 hlowerEq

theorem multiplicativeIdentity_24 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem mulEqPrimrecSucc_9 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    logLeNatAbs (γ * δ) = logLeNatAbs γ + logLeNatAbs δ ∧ primrecSucc (γ * δ) = primrecSucc γ + primrecSucc δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add, Prod.snd_add, neg_add, and_self]

theorem primrecSuccIff_69 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    γ < δ ↔ logLeNatAbs γ < logLeNatAbs δ ∨ (logLeNatAbs γ = logLeNatAbs δ ∧ primrecSucc δ < primrecSucc γ) := by
  rw [multiplicativeIdentity_24 γ hγ, multiplicativeIdentity_24 δ hδ, WithZero.coe_lt_coe,
    ← Multiplicative.toAdd_lt]
  simp only [toAdd_ofAdd, Prod.Lex.toLex_lt_toLex, neg_lt_neg_iff]
  rw [← multiplicativeIdentity_24 γ hγ, ← multiplicativeIdentity_24 δ hδ]

theorem primrecSuccIdentity_38 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  simp only [logLeNatAbs, primrecSucc, one_ne_zero, dite_false]
  exact ⟨rfl, rfl⟩

theorem primrecSuccIff_60 (γ : Γ) (hγ : γ ≠ 0) :
    γ < 1 ↔ logLeNatAbs γ < 0 ∨ (logLeNatAbs γ = 0 ∧ 0 < primrecSucc γ) := by
  rw [primrecSuccIff_69 γ 1 hγ one_ne_zero, primrecSuccIdentity_38.1, primrecSuccIdentity_38.2]

theorem primrecSuccIff_14 (γ : Γ) (hγ : γ ≠ 0) :
    1 < γ ↔ 0 < logLeNatAbs γ ∨ (logLeNatAbs γ = 0 ∧ primrecSucc γ < 0) := by
  rw [primrecSuccIff_69 1 γ one_ne_zero hγ, primrecSuccIdentity_38.1, primrecSuccIdentity_38.2]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, h2⟩

theorem mLtNorm {p : ℕ} [Fact p.Prime] (m : ℝ) (hm : m < 1) :
    ∃ t : PadicAlgCl p, m < ‖t‖ ∧ ‖t‖ < 1 := by
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  set y := max m 0 with hy
  have hy1 : y < 1 := max_lt hm one_pos
  have hy0 : 0 ≤ y := le_max_right _ _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 hy1
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.succ_pos n)
  have hnt : ‖t‖ ^ (n + 1) = ‖x‖ := by rw [← norm_pow, ht]
  refine ⟨t, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have h1 : ‖t‖ ≤ y := hc.trans (le_max_left _ _)
    have h2 : ‖t‖ ^ (n + 1) ≤ y ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) h1 _
    have h3 : y ^ (n + 1) ≤ y ^ n := pow_le_pow_of_le_one hy0 hy1.le (Nat.le_succ n)
    linarith
  · by_contra hc
    push Not at hc
    have : 1 ≤ ‖t‖ ^ (n + 1) := one_le_pow₀ hc
    linarith


theorem primrecSuccIdentity_203 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : EtaleCoordinates l D z c) (b : Bool)
    (w : Valuation F Γ) (hG : H.Germ b w) (g : F) (hg : g ≠ 0) (A : ℝ) (B : ℤ) (m : ℝ)
    (hm : m < 1) (hA : ∀ ρ, IntegralIdentityLogCondition c 0 ρ → m < ‖if b then ρ else c / ρ‖ →
      logLeNatAbs (H.v 0 ρ g) = A + B * Real.log ‖if b then ρ else c / ρ‖) :
    logLeNatAbs (w g) = A ∧ primrecSucc (w g) = B := by
  obtain ⟨r, hr, hρ⟩ := hG.2 g hg
  have hc := H.thin
  have key : ∀ t : PadicAlgCl p, max (max m r) ‖c‖ < ‖t‖ → ‖t‖ < 1 →
      ∃ ρ, IntegralIdentityLogCondition c 0 ρ ∧ ‖if b then ρ else c / ρ‖ = ‖t‖ := by
    intro t ht1Impl ht2Impl
    have hct : ‖c‖ < ‖t‖ := lt_of_le_of_lt (le_max_right _ _) ht1Impl
    have ht0Impl : t ≠ 0 := by
      rintro rfl
      simp only [norm_zero] at hct
      linarith [norm_nonneg c]
    cases b with
    | true =>
      refine ⟨t, ⟨Or.inr rfl, ht0Impl, ht2Impl, ?_⟩, by simp⟩
      simpa using hct
    | false =>
      have hc0 : c ≠ 0 := hG.1 rfl
      have hn : ‖c / t‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr ht0Impl)]
        exact hct
      refine ⟨c / t, ⟨Or.inr rfl, div_ne_zero hc0 ht0Impl, hn, ?_⟩, ?_⟩
      · simp only [norm_zero, norm_div]
        rw [max_eq_right (by positivity), lt_div_iff₀ (norm_pos_iff.mpr ht0Impl)]
        calc ‖c‖ * ‖t‖ < ‖c‖ * 1 := mul_lt_mul_of_pos_left ht2Impl (norm_pos_iff.mpr hc0)
          _ = ‖c‖ := mul_one _
      · simp only [Bool.false_eq_true, ite_false]
        rw [div_div_cancel₀ hc0]
  have hM : max (max m r) ‖c‖ < 1 := max_lt (max_lt hm hr) hc
  obtain ⟨t1, h11Impl, h12⟩ := mLtNorm (p := p) _ hM
  obtain ⟨t2, h21, memComplSingletonIff_2⟩ := mLtNorm (p := p) _ (max_lt hM h12)
  have h21' : max (max m r) ‖c‖ < ‖t2‖ := lt_of_le_of_lt (le_max_left _ _) h21
  have hValuationIdentity_11 : ‖t1‖ < ‖t2‖ := lt_of_le_of_lt (le_max_right _ _) h21
  obtain ⟨realInProof_37, hA1, hn1⟩ := key t1 h11Impl h12
  obtain ⟨impCastHomEq, hA2, hn2⟩ := key t2 h21' memComplSingletonIff_2
  have hm1 : m < ‖t1‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h11Impl
  have hm2Impl : m < ‖t2‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h21'
  have hr1 : r < ‖t1‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h11Impl
  have hr2Impl : r < ‖t2‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h21'
  have e1 := hA realInProof_37 hA1 (hn1 ▸ hm1)
  have e2 := hA impCastHomEq hA2 (hn2 ▸ hm2Impl)
  have f1 := hρ realInProof_37 hA1 (hn1 ▸ hr1)
  have f2 := hρ impCastHomEq hA2 (hn2 ▸ hr2Impl)
  rw [hn1] at e1 f1
  rw [hn2] at e2 f2
  have hpos : 0 < ‖t1‖ := lt_of_le_of_lt (le_trans (norm_nonneg c) (le_max_right _ _)) h11Impl
  have hx : Real.log ‖t1‖ < Real.log ‖t2‖ := Real.log_lt_log hpos hValuationIdentity_11
  have hBSubsetO : ((B : ℝ) - primrecSucc (w g)) * (Real.log ‖t2‖ - Real.log ‖t1‖) = 0 := by
    linear_combination f2 - e2 - f1 + e1
  rcases mul_eq_zero.mp hBSubsetO with h | h
  · have hB : (primrecSucc (w g) : ℝ) = B := by linarith
    refine ⟨?_, by exact_mod_cast hB⟩
    rw [hB] at f1
    linarith
  · linarith

theorem algebraMapIdentity_314 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c) (ρ : PadicAlgCl p)
    (hA : IntegralIdentityLogCondition c 0 ρ) : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have hρ : ρ ≠ 0 := hA.2.1
  have := H.algebraicIndependentIdentity 0 ρ hA (Polynomial.monomial 1 ρ)
  rw [Polynomial.support_monomial _ hρ, Finset.sup_singleton, Polynomial.coeff_monomial_same,
    Polynomial.aeval_monomial, pow_one, map_zero, sub_zero] at this
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by simpa using hρ
  rwa [mul_div_cancel₀ _ hι] at this

theorem algebraMapStrictBound_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c) (a ρ s t : PadicAlgCl p)
    (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at h
    linarith [norm_nonneg s]
  have hvt : H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 := by simpa using ht
  by_cases hs : s = 0
  · subst hs
    simpa [zero_lt_iff] using hvt
  have hvs : H.v a ρ (algebraMap (PadicAlgCl p) F s) ≠ 0 := by simpa using hs
  rw [primrecSuccIff_69 _ _ hvs hvt, H.norm, H.norm]
  exact Or.inl (Real.log_lt_log (norm_pos_iff.mpr hs) h)

theorem algebraMapEqLog_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : EtaleCoordinates l D z c) (b : Bool)
    (w : Valuation F Γ) (hG : H.Germ b w) (t : PadicAlgCl p) (ht : t ≠ 0) :
    logLeNatAbs (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ ∧
      primrecSucc (w (algebraMap (PadicAlgCl p) F t)) = 0 := by
  have := primrecSuccIdentity_203 H b w hG (algebraMap (PadicAlgCl p) F t) (by simpa using ht)
    (Real.log ‖t‖) 0 0 zero_lt_one
    (fun ρ _ _ => by simp [H.norm])
  exact_mod_cast this

theorem primrecSuccEqNorm {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : EtaleCoordinates l D z c) (w : Valuation F Γ)
    (hG : H.Germ true w) (b : PadicAlgCl p) (hz : z - algebraMap (PadicAlgCl p) F b ≠ 0) :
    primrecSucc (w (z - algebraMap (PadicAlgCl p) F b)) = if ‖b‖ < 1 then 1 else 0 := by
  by_cases hb : ‖b‖ < 1
  · simp only [hb, ↓reduceIte]
    refine (primrecSuccIdentity_203 H true w hG _ hz 0 1 ‖b‖ hb ?_).2
    intro ρ hA hρ
    simp only [ite_true] at hρ ⊢
    rw [Valuation.map_sub_eq_of_lt_left, algebraMapIdentity_314 H.tosubmoduleInProof_22 ρ hA, H.norm]
    · simp
    · rw [algebraMapIdentity_314 H.tosubmoduleInProof_22 ρ hA]
      exact algebraMapStrictBound_5 H.tosubmoduleInProof_22 0 ρ b ρ hρ
  · simp only [hb, ↓reduceIte]
    push Not at hb
    refine (primrecSuccIdentity_203 H true w hG _ hz (Real.log ‖b‖) 0 0 zero_lt_one ?_).2
    intro ρ hA _
    rw [Valuation.map_sub_eq_of_lt_right, H.norm]
    · simp
    · rw [algebraMapIdentity_314 H.tosubmoduleInProof_22 ρ hA]
      exact algebraMapStrictBound_5 H.tosubmoduleInProof_22 0 ρ ρ b (lt_of_lt_of_le hA.2.2.1 hb)

theorem logIdentity_242 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : EtaleCoordinates l D z c) (w : Valuation F Γ)
    (hG : H.Germ false w) (hz : z ≠ 0) : logLeNatAbs (w z) = Real.log ‖c‖ ∧ primrecSucc (w z) = -1 := by
  have hc0 : c ≠ 0 := hG.1 rfl
  refine primrecSuccIdentity_203 H false w hG z hz (Real.log ‖c‖) (-1) 0 zero_lt_one ?_
  intro ρ hA _
  have hρ : ρ ≠ 0 := hA.2.1
  simp only [Bool.false_eq_true, ite_false]
  rw [algebraMapIdentity_314 H.tosubmoduleInProof_22 ρ hA, H.norm, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr hρ)]
  push_cast
  ring


def quotientCarrier_9 {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    Option (Option (QuotientCarrier_2 p)) → ℤ
  | none => if ‖r‖ < 1 then 1 else 0
  | some none => if ‖r‖ ≤ 1 then -1 else 0
  | some (some q) => if ‖r - rep q‖ < 1 then 1 else 0

theorem normEqOne_51 {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) (q : QuotientCarrier_2 p)
    (h : ‖r - rep q‖ < 1) : ‖r‖ = 1 := by
  have hq := repEqOne_2 q
  apply le_antisymm
  · calc ‖r‖ = ‖(r - rep q) + rep q‖ := by ring_nf
      _ ≤ max ‖r - rep q‖ ‖rep q‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = 1 := by rw [hq]; exact max_eq_right h.le
  · by_contra hr
    push Not at hr
    have : ‖rep q‖ < 1 :=
      calc ‖rep q‖ = ‖(rep q - r) + r‖ := by ring_nf
        _ ≤ max ‖rep q - r‖ ‖r‖ := IsUltrametricDist.norm_add_le_max _ _
        _ < 1 := max_lt (by rwa [norm_sub_rev]) hr
    linarith

theorem qIdentity_25 {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) (q q' : QuotientCarrier_2 p)
    (h1 : ‖r - rep q‖ < 1) (h2 : ‖r - rep q'‖ < 1) : q = q' := by
  have h : ‖rep q - rep q'‖ < 1 :=
    calc ‖rep q - rep q'‖ = ‖(r - rep q') + -(r - rep q)‖ := by ring_nf
      _ ≤ max ‖r - rep q'‖ ‖-(r - rep q)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := by rw [norm_neg]; exact max_lt h2 h1
  exact (Quotient.out_equiv_out (s := setoidPadicAlgCl p)).mp h

theorem quotientCarrierStrictBound {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    {q : QuotientCarrier_2 p | ‖r - rep q‖ < 1}.Finite :=
  Set.Subsingleton.finite fun q hq q' hq' => qIdentity_25 r q q' hq hq'

theorem supportEqZero_6 {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    (Function.support (quotientCarrier_9 r)).Finite ∧ ∑ᶠ d, quotientCarrier_9 r d = 0 := by
  have hinImpl : (Function.support fun q : QuotientCarrier_2 p => quotientCarrier_9 r (some (some q))).Finite := by
    refine (quotientCarrierStrictBound r).subset ?_
    intro q hq
    simp only [Function.mem_support, quotientCarrier_9, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at hq
    exact hq
  have hmid :
      (Function.support fun o : Option (QuotientCarrier_2 p) => quotientCarrier_9 r (some o)).Finite := by
    refine ((hinImpl.image some).insert none).subset ?_
    rintro (_ | q) hq
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩
  have hallImpl : (Function.support (quotientCarrier_9 r)).Finite := by
    refine ((hmid.image some).insert none).subset ?_
    rintro (_ | o) ho
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨o, ho, rfl⟩
  refine ⟨hallImpl, ?_⟩
  rw [finsum_option (f := quotientCarrier_9 r) hmid,
    finsum_option (f := fun o => quotientCarrier_9 r (some o)) hinImpl]
  have hq : (∑ᶠ q : QuotientCarrier_2 p, quotientCarrier_9 r (some (some q))) =
      if ‖r‖ = 1 then 1 else 0 := by
    split_ifs with hr
    · set q0 : QuotientCarrier_2 p := Quotient.mk (setoidPadicAlgCl p) ⟨r, hr⟩
      have h0 : ‖r - rep q0‖ < 1 := by
        have := Quotient.mk_out (s := setoidPadicAlgCl p) ⟨r, hr⟩
        rw [norm_sub_rev]
        exact this
      rw [finsum_eq_single _ q0]
      · simp [quotientCarrier_9, h0]
      · intro q hq
        simp only [quotientCarrier_9]
        exact ite_eq_right_iff.mpr fun h' => (hq (qIdentity_25 r q q0 h' h0)).elim
    · rw [finsum_eq_zero_of_forall_eq_zero]
      intro q
      simp only [quotientCarrier_9]
      exact ite_eq_right_iff.mpr fun h' => (hr (normEqOne_51 r q h')).elim
  rw [hq]
  simp only [quotientCarrier_9]
  rcases lt_trichotomy ‖r‖ 1 with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [not_le.mpr h, not_lt.mpr h.le, h.ne']

theorem powIdentity_464 {F : Type} [Field F] (A X Y Z zp c : F) (hA : A ≠ 0) (hX : X ≠ 0)
    (hZImpl : Z ≠ 0) (hPowEqPolynomial_2 : zp = Z / X) (e3Impl : (X * Z)⁻¹ = Y) (hc : c = A⁻¹ ^ 3) :
    Y / A * ((X + Z) / A) ^ 2 = c / zp * ((X + Z) / X) ^ 2 := by
  rw [← e3Impl, hPowEqPolynomial_2, hc]
  field_simp

theorem primrecSuccIdentity_72 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)}
    {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w) :
    logLeNatAbs (w (some none) (X / Y)) = 0 ∧ primrecSucc (w (some none) (X / Y)) = -1 := by
  have hG := h.padicAlgCl_15.1
  have hsum := h.padicAlgCl_19.sum
  have hprodImpl := h.padicAlgCl_19.prod
  have hX : X ≠ 0 := by rintro rfl; simp at hprodImpl
  have hY : Y ≠ 0 := by rintro rfl; simp at hprodImpl
  have hZImpl : Z ≠ 0 := by rintro rfl; simp at hprodImpl
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.factorialBound
    simp at this
    linarith
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := by simpa using hα0
  have hPowEqPolynomial_2 : zp ≠ 0 := by rw [h.residueIdentityEqPow]; exact div_ne_zero hZImpl hX
  have hc : (α⁻¹ ^ 3 : PadicAlgCl p) ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  obtain ⟨hzlImpl, hzo⟩ := logIdentity_242 etaleCoordinates_19 (w (some none)) hG hPowEqPolynomial_2
  obtain ⟨hclImpl, hcoImpl⟩ := algebraMapEqLog_8 etaleCoordinates_19 false (w (some none)) hG (α⁻¹ ^ 3) hc
  set v := w (some none) with hvImpl
  set A := algebraMap (PadicAlgCl p) F α with hAEqAdd
  set u := algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / zp with hu
  set η := Y / A with hη
  have hu0 : u ≠ 0 := div_ne_zero (by simpa using hc) hPowEqPolynomial_2
  have hvu : logLeNatAbs (v u) = 0 ∧ primrecSucc (v u) = 1 := by
    have e : u * zp = algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) := div_mul_cancel₀ _ hPowEqPolynomial_2
    have m := mulEqPrimrecSucc_9 (v u) (v zp) ((Valuation.ne_zero_iff v).mpr hu0)
      ((Valuation.ne_zero_iff v).mpr hPowEqPolynomial_2)
    rw [← map_mul, e, hclImpl, hcoImpl, hzlImpl, hzo] at m
    constructor <;> linarith [m.1, m.2]
  have hByIdentity_257 : v zp < 1 := by
    rw [primrecSuccIff_60 _ ((Valuation.ne_zero_iff v).mpr hPowEqPolynomial_2), hzlImpl]
    left
    apply Real.log_neg (norm_pos_iff.mpr hc) etaleCoordinates_19.thin
  have hSubDistinct : v (1 + zp) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left] <;> rw [Valuation.map_one]
    exact hByIdentity_257
  have hAddDistinct_12 : 1 + zp ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hSubDistinct
    exact zero_ne_one hSubDistinct
  have e1 : 1 - η = (X + Z) / A := by
    rw [hη, eq_div_iff hA, sub_mul, one_mul, div_mul_cancel₀ _ hA]
    linear_combination -hsum
  have e2 : 1 + zp = (X + Z) / X := by
    rw [h.residueIdentityEqPow]
    field_simp
  have e3Impl : (X * Z)⁻¹ = Y := by
    symm
    apply eq_inv_of_mul_eq_one_left
    linear_combination hprodImpl
  have hidImpl : η * (1 - η) ^ 2 = u * (1 + zp) ^ 2 := by
    rw [e1, e2, hη, hu]
    exact powIdentity_464 A X Y Z zp _ hA hX hZImpl h.residueIdentityEqPow e3Impl (by rw [map_pow, map_inv₀, hAEqAdd])
  have hs : X / Y * ((1 + zp) * η) = 1 - η := by
    rw [e1, e2, hη]
    field_simp
  have hValueNonneg_21 : η ≠ 0 := div_ne_zero hY hA
  have hAckMembershipIdentity_3 : 1 - η ≠ 0 := by
    intro h0
    have : u * (1 + zp) ^ 2 = 0 := by rw [← hidImpl, h0]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · exact hu0 h'
    · exact hAddDistinct_12 (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h')
  have hNonnegativeEqMatrixSubfield : v η ≠ 0 := (Valuation.ne_zero_iff v).mpr hValueNonneg_21
  have hSubNeValuation_2 : v (1 - η) ≠ 0 := (Valuation.ne_zero_iff v).mpr hAckMembershipIdentity_3
  have hvalImpl : logLeNatAbs (v η) + (logLeNatAbs (v (1 - η)) + logLeNatAbs (v (1 - η))) = 0 ∧
      primrecSucc (v η) + (primrecSucc (v (1 - η)) + primrecSucc (v (1 - η))) = 1 := by
    have hl := congrArg v hidImpl
    rw [map_mul, map_mul, pow_two, pow_two, map_mul, map_mul, hSubDistinct, one_mul, mul_one] at hl
    have m1 := mulEqPrimrecSucc_9 (v (1 - η)) (v (1 - η)) hSubNeValuation_2 hSubNeValuation_2
    have prodEqMul := mulEqPrimrecSucc_9 (v η) (v (1 - η) * v (1 - η)) hNonnegativeEqMatrixSubfield (mul_ne_zero hSubNeValuation_2 hSubNeValuation_2)
    rw [hl, hvu.1, hvu.2, m1.1, m1.2] at prodEqMul
    exact ⟨prodEqMul.1.symm, prodEqMul.2.symm⟩
  have hb1 : v η < 1 ∧ v (1 - η) = 1 := by
    rcases lt_trichotomy (v η) 1 with hlt | heq | hgt
    · exact ⟨hlt, Valuation.map_one_sub_of_lt v hlt⟩
    · exfalso
      rw [heq, primrecSuccIdentity_38.2] at hvalImpl
      omega
    · exfalso
      have e : v (1 - η) = v η := by
        rw [Valuation.map_sub_eq_of_lt_right]
        rwa [Valuation.map_one]
      rw [e] at hvalImpl
      rcases (primrecSuccIff_14 _ hNonnegativeEqMatrixSubfield).mp hgt with h' | ⟨h', _⟩
      · linarith [hvalImpl.1]
      · omega
  obtain ⟨_, hb⟩ := hb1
  rw [hb, primrecSuccIdentity_38.1, primrecSuccIdentity_38.2] at hvalImpl
  have hslImpl := congrArg v hs
  rw [map_mul, map_mul, hSubDistinct, one_mul, hb] at hslImpl
  have hs0 : v (X / Y) ≠ 0 := (Valuation.ne_zero_iff v).mpr (div_ne_zero hX hY)
  have m := mulEqPrimrecSucc_9 _ _ hs0 hNonnegativeEqMatrixSubfield
  rw [hslImpl, primrecSuccIdentity_38.1, primrecSuccIdentity_38.2] at m
  constructor <;> linarith [m.1, m.2, hvalImpl.1, hvalImpl.2]

theorem primrecSuccEqQuotientCarrier {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)}
    {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w)
    (r : PadicAlgCl p) (d : Option (Option (QuotientCarrier_2 p))) :
    primrecSucc (w d (X / Y - algebraMap (PadicAlgCl p) F r)) = quotientCarrier_9 r d := by
  have hz : X / Y - algebraMap (PadicAlgCl p) F r ≠ 0 := fun h0 =>
    h.triImpl.free (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap r)
  rcases d with _ | _ | q
  · exact primrecSuccEqNorm etaleCoordinates_18 (w none) h.matrixIdentity_579.1 r hz
  · obtain ⟨hl, ho⟩ := primrecSuccIdentity_72 h
    simp only [quotientCarrier_9]
    have hX : X / Y ≠ 0 := by
      intro h0
      apply h.triImpl.free
      rw [h0]
      exact isAlgebraic_zero
    have hs0 : w (some none) (X / Y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hX
    have hs1 : 1 < w (some none) (X / Y) :=
      (primrecSuccIff_14 _ hs0).mpr (Or.inr ⟨hl, by omega⟩)
    split_ifs with hr
    · have hlt : w (some none) (algebraMap (PadicAlgCl p) F r) < w (some none) (X / Y) := by
        by_cases tendstoGtAtTop : r = 0
        · rw [tendstoGtAtTop, map_zero, map_zero]
          exact lt_trans zero_lt_one hs1
        · obtain ⟨cl, co⟩ := algebraMapEqLog_8 etaleCoordinates_19 false _ h.padicAlgCl_15.1 r tendstoGtAtTop
          have hn : w (some none) (algebraMap (PadicAlgCl p) F r) ≠ 0 :=
            (Valuation.ne_zero_iff _).mpr (by simpa using tendstoGtAtTop)
          refine lt_of_le_of_lt (not_lt.mp fun h1 => ?_) hs1
          rcases (primrecSuccIff_14 _ hn).mp h1 with h' | ⟨_, h'⟩
          · rw [cl] at h'
            linarith [Real.log_nonpos (norm_nonneg r) hr]
          · rw [co] at h'
            exact lt_irrefl _ h'
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, ho]
    · push Not at hr
      have tendstoGtAtTop : r ≠ 0 := by
        rintro rfl
        simp at hr
        linarith
      obtain ⟨cl, co⟩ := algebraMapEqLog_8 etaleCoordinates_19 false _ h.padicAlgCl_15.1 r tendstoGtAtTop
      have hn : w (some none) (algebraMap (PadicAlgCl p) F r) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (by simpa using tendstoGtAtTop)
      have hlt : w (some none) (X / Y) < w (some none) (algebraMap (PadicAlgCl p) F r) := by
        rw [primrecSuccIff_69 _ _ hs0 hn, hl, cl]
        exact Or.inl (Real.log_pos hr)
      rw [Valuation.map_sub_eq_of_lt_right _ hlt, co]
  · have e : X / Y - algebraMap (PadicAlgCl p) F r =
        (X / Y - algebraMap (PadicAlgCl p) F (rep q)) -
          algebraMap (PadicAlgCl p) F (r - rep q) := by
      rw [map_sub]
      ring
    rw [e]
    exact primrecSuccEqNorm (HdImpl q) _ (h.padicAlgCl_16 q).1 (r - rep q) (e ▸ hz)

theorem algebraMapNePrimrecSucc_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)}
    {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w)
    (M : Multiset (PadicAlgCl p)) :
    (M.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod ≠ 0 ∧
      ∀ d, primrecSucc (w d (M.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod) =
        (M.map fun r => quotientCarrier_9 r d).sum := by
  induction M using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, fun d => ?_⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, map_one]
    exact primrecSuccIdentity_38.2
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have ha : X / Y - algebraMap (PadicAlgCl p) F a ≠ 0 := fun h0 =>
      h.triImpl.free (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap a)
    refine ⟨mul_ne_zero ha ih.1, fun d => ?_⟩
    rw [map_mul, (mulEqPrimrecSucc_9 _ _ ((Valuation.ne_zero_iff _).mpr ha)
      ((Valuation.ne_zero_iff _).mpr ih.1)).2, primrecSuccEqQuotientCarrier h a d, ih.2 d]

theorem polynomialNePrimrecSucc {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)}
    {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w)
    (P : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) :
    Polynomial.aeval (X / Y) P ≠ 0 ∧ ∀ d, primrecSucc (w d (Polynomial.aeval (X / Y) P)) =
      (P.roots.map fun r => quotientCarrier_9 r d).sum := by
  have e : Polynomial.aeval (X / Y) P = algebraMap (PadicAlgCl p) F P.leadingCoeff *
      (P.roots.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
      (IsAlgClosed.card_roots_eq_natDegree (k := PadicAlgCl p))]
    rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro r _
    simp
  have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hl' : algebraMap (PadicAlgCl p) F P.leadingCoeff ≠ 0 := by simpa using hl
  obtain ⟨h0, hd⟩ := algebraMapNePrimrecSucc_5 h P.roots
  refine ⟨e ▸ mul_ne_zero hl' h0, fun d => ?_⟩
  rw [e, map_mul, (mulEqPrimrecSucc_9 _ _ ((Valuation.ne_zero_iff _).mpr hl')
    ((Valuation.ne_zero_iff _).mpr h0)).2, (quotientCarrierValuation h).2.2.2.2 d _, hd d, zero_add]

theorem supportEqZero_7 {p : ℕ} [Fact p.Prime] (M : Multiset (PadicAlgCl p)) :
    (Function.support fun d => (M.map fun r => quotientCarrier_9 r d).sum).Finite ∧
      ∑ᶠ d, (M.map fun r => quotientCarrier_9 r d).sum = 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    obtain ⟨hf, hs⟩ := supportEqZero_6 a
    refine ⟨(hf.union ih.1).subset (Function.support_add _ _), ?_⟩
    rw [finsum_add_distrib hf ih.1, hs, ih.2, add_zero]

theorem primrecSuccEqZero_66 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)}
    {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w)
    (P Q : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    {d | primrecSucc (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) ≠ 0}.Finite ∧
      ∑ᶠ d, primrecSucc (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) = 0 := by
  obtain ⟨hP0, hNatDegreeLeN⟩ := polynomialNePrimrecSucc h P hP
  obtain ⟨hAevalGtElim, hNatDegreeLeN_2⟩ := polynomialNePrimrecSucc h Q hQ
  have key : ∀ d, primrecSucc (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) =
      (P.roots.map fun r => quotientCarrier_9 r d).sum -
        (Q.roots.map fun r => quotientCarrier_9 r d).sum := by
    intro d
    have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q *
        Polynomial.aeval (X / Y) Q = Polynomial.aeval (X / Y) P := div_mul_cancel₀ _ hAevalGtElim
    have m := mulEqPrimrecSucc_9 _ _
      ((Valuation.ne_zero_iff (w d)).mpr (div_ne_zero hP0 hAevalGtElim))
      ((Valuation.ne_zero_iff (w d)).mpr hAevalGtElim)
    rw [← map_mul, e, hNatDegreeLeN d, hNatDegreeLeN_2 d] at m
    omega
  obtain ⟨f1, s1⟩ := supportEqZero_7 (p := p) P.roots
  obtain ⟨f2, s2⟩ := supportEqZero_7 (p := p) Q.roots
  constructor
  · change (Function.support fun d =>
      primrecSucc (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q))).Finite
    rw [funext key]
    exact (f1.union f2).subset (Function.support_sub _ _)
  · rw [finsum_congr key, finsum_sub_distrib f1 f2, s1, s2, sub_zero]

theorem qNePrimrecSucc {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)} {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w) :
    ∀ P Q : Polynomial (PadicAlgCl p), P ≠ 0 → Q ≠ 0 →
      {d | primrecSucc (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) ≠ 0}.Finite ∧
      ∑ᶠ d, primrecSucc (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) = 0 ∧
      ((∀ d, w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) ≤ 1) →
        ∃ c : PadicAlgCl p, finsuppStrictBound w (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
          algebraMap (PadicAlgCl p) F c) < 1) := by
  intro P Q hP hQ
  obtain ⟨hfin, hsum⟩ := primrecSuccEqZero_66 h P Q hP hQ
  refine ⟨hfin, hsum, ?_⟩
  intro hle
  have hAevalGtElim := (polynomialNePrimrecSucc h Q hQ).1
  obtain ⟨t, ht⟩ := h.padicAlgCl_15.2.2.2 _ (hle (some none))
  refine ⟨t, ?_⟩
  by_cases hEvalGtElim : P - Polynomial.C t * Q = 0
  · have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
        algebraMap (PadicAlgCl p) F t = 0 := by
      rw [sub_eq_zero.mp hEvalGtElim, map_mul, Polynomial.aeval_C, mul_div_cancel_right₀ _ hAevalGtElim, sub_self]
    rw [e, map_zero]
    exact zero_lt_one
  have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
      algebraMap (PadicAlgCl p) F t =
        Polynomial.aeval (X / Y) (P - Polynomial.C t * Q) / Polynomial.aeval (X / Y) Q := by
    rw [map_sub, map_mul, Polynomial.aeval_C, sub_div, mul_div_cancel_right₀ _ hAevalGtElim]
  obtain ⟨hfin', hsum'⟩ := primrecSuccEqZero_66 h _ Q hEvalGtElim hQ
  have hg0 : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
      algebraMap (PadicAlgCl p) F t ≠ 0 := by
    rw [e]
    exact div_ne_zero (polynomialNePrimrecSucc h _ hEvalGtElim).1 hAevalGtElim
  rw [← e] at hfin' hsum'
  set f := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with hf
  set g := f - algebraMap (PadicAlgCl p) F t with hg
  have hE := quotientCarrierValuation_3 h
  have hD := quotientCarrierValuation h
  by_contra hcon
  have hw0 : finsuppStrictBound w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
  have hL : 0 ≤ logLeNatAbs (finsuppStrictBound w g) := by
    by_contra hneg
    push Not at hneg
    exact hcon ((primrecSuccIff_60 _ hw0).mpr (Or.inl hneg))
  have hgt : w (some none) g < 1 := ht
  have hct : ∀ d, w d (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro d
    by_cases t0 : t = 0
    · rw [t0, map_zero, map_zero]
      exact zero_le
    have hι : algebraMap (PadicAlgCl p) F t ≠ 0 := by simpa using t0
    have hn : w d (algebraMap (PadicAlgCl p) F t) ≠ 0 := (Valuation.ne_zero_iff _).mpr hι
    have hn' : w (some none) (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr hι
    have h1 : w (some none) (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
      have e' : algebraMap (PadicAlgCl p) F t = f - g := by rw [hg]; ring
      rw [e']
      exact (Valuation.map_sub _ _ _).trans (max_le (hle _) hgt.le)
    have hl1Impl : logLeNatAbs (w (some none) (algebraMap (PadicAlgCl p) F t)) ≤ 0 := by
      by_contra hc
      push Not at hc
      exact not_lt.mpr h1 ((primrecSuccIff_14 _ hn').mpr (Or.inl hc))
    refine not_lt.mp fun h2 => ?_
    rcases (primrecSuccIff_14 _ hn).mp h2 with h' | ⟨_, h'⟩
    · rw [hE d, ← hE (some none)] at h'
      linarith
    · rw [hD.2.2.2.2 d t] at h'
      exact lt_irrefl _ h'
  have hle' : ∀ d, w d g ≤ 1 := fun d =>
    (Valuation.map_sub _ _ _).trans (max_le (hle d) (hct d))
  have hlg : ∀ d, logLeNatAbs (w d g) = 0 ∧ 0 ≤ primrecSucc (w d g) := by
    intro d
    have hn : w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
    have h1 : ¬ 1 < w d g := not_lt.mpr (hle' d)
    rw [primrecSuccIff_14 _ hn] at h1
    have hl : logLeNatAbs (w d g) = 0 :=
      le_antisymm (not_lt.mp fun hc => h1 (Or.inl hc)) (by rw [hE d]; exact hL)
    exact ⟨hl, not_lt.mp fun hc => h1 (Or.inr ⟨hl, hc⟩)⟩
  have hpos : 0 < primrecSucc (w (some none) g) := by
    have hn : w (some none) g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
    rcases (primrecSuccIff_60 _ hn).mp hgt with h' | ⟨_, h'⟩
    · linarith [(hlg (some none)).1]
    · exact h'
  have hfsImpl : (Function.support fun d => primrecSucc (w d g)).Finite := hfin'
  rw [finsum_eq_sum _ hfsImpl] at hsum'
  have hmem : some none ∈ hfsImpl.toFinset := hfsImpl.mem_toFinset.mpr (ne_of_gt hpos)
  have := Finset.single_le_sum (f := fun d => primrecSucc (w d g)) (fun d _ => (hlg d).2) hmem
  simp only at this
  omega

theorem valueNeg_7 {γ : Γ} (h0 : γ ≠ 0) (subgroupZMod_3 : primrecSucc γ = 0) (h1 : γ < 1) : logLeNatAbs γ < 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe a =>
    have hPrimrecSuccEqZero_8 : (ofLex (Multiplicative.toAdd a)).2 = 0 := by simpa [primrecSucc] using subgroupZMod_3
    simp only [logLeNatAbs, WithZero.coe_ne_zero, WithZero.unzero_coe] at ⊢
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
      Prod.Lex.lt_iff] at h1
    rcases h1 with h | ⟨_, h⟩
    · simpa using h
    · simp only [ofLex_zero, Prod.snd_zero] at h
      omega

theorem oneStrictBound_125 {γ : Γ} (h0 : γ ≠ 0) (hlg : logLeNatAbs γ < 0) : γ < 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe a =>
    simp only [logLeNatAbs, WithZero.coe_ne_zero, WithZero.unzero_coe] at hlg
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
      Prod.Lex.lt_iff]
    left
    simpa using hlg

theorem pNePolynomial_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z zp : F}
    {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)} {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w)
    (g : F) (hg : g ≠ 0) :
    ∃ P Q : Polynomial (PadicAlgCl p), P ≠ 0 ∧ Q ≠ 0 ∧
      Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q ≠ 0 ∧
      finsuppStrictBound w (g / (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) - 1) < 1 ∧
      ∀ d, w d g = w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) := by
  obtain ⟨P, Q, hP, hQ, hlt⟩ := pNePolynomial_4 h g hg
  set r := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with aevalCoeff_6
  have hgr : g * Polynomial.aeval (X / Y) Q / Polynomial.aeval (X / Y) P = g / r := by
    rw [aevalCoeff_6, div_div_eq_mul_div]
  rw [hgr] at hlt
  have hr : r ≠ 0 := by
    intro hr0
    rw [hr0, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at hlt
    exact lt_irrefl _ hlt
  refine ⟨P, Q, hP, hQ, hr, hlt, fun d => ?_⟩
  by_cases hu : g / r - 1 = 0
  · rw [sub_eq_zero, div_eq_one_iff_eq hr] at hu
    rw [hu]
  · have hneg := valueNeg_7 ((Valuation.ne_zero_iff _).2 hu)
      ((quotientCarrierValuation h).2.1 _) hlt
    have hd : w d (g / r - 1) < 1 :=
      oneStrictBound_125 ((Valuation.ne_zero_iff _).2 hu) (by rw [quotientCarrierValuation_3 h]; exact hneg)
    have h1 : w d (g / r) = 1 := by
      have : g / r = (g / r - 1) + 1 := by ring
      rw [this, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_one]),
        Valuation.map_one]
    calc w d g = w d (g / r * r) := by rw [div_mul_cancel₀ _ hr]
      _ = w d r := by rw [Valuation.map_mul, h1, one_mul]

theorem algebraMapLtOne_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)} {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w) :
    (∀ g, {d | primrecSucc (w d g) ≠ 0}.Finite) ∧ (∀ g, ∑ᶠ d, primrecSucc (w d g) = 0) ∧
    ∀ g, (∀ d, w d g ≤ 1) → ∃ c : PadicAlgCl p, finsuppStrictBound w (g - algebraMap (PadicAlgCl p) F c) < 1 := by
  refine ⟨fun g => ?_, fun g => ?_, fun g hg => ?_⟩
  · by_cases hg : g = 0
    · subst hg; simp [primrecSucc]
    · obtain ⟨P, Q, hP, hQ, -, -, hw⟩ := pNePolynomial_2 h g hg
      simp_rw [hw]
      exact (qNePrimrecSucc h P Q hP hQ).1
  · by_cases hg : g = 0
    · subst hg; simp [primrecSucc]
    · obtain ⟨P, Q, hP, hQ, -, -, hw⟩ := pNePolynomial_2 h g hg
      simp_rw [hw]
      exact (qNePrimrecSucc h P Q hP hQ).2.1
  · by_cases hg0 : g = 0
    · exact ⟨0, by simp [hg0]⟩
    obtain ⟨P, Q, hP, hQ, hr, hlt, hw⟩ := pNePolynomial_2 h g hg0
    set r := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with aevalCoeff_6
    have hr1 : ∀ d, w d r ≤ 1 := fun d => by rw [← hw d]; exact hg d
    obtain ⟨c, hc⟩ := (qNePrimrecSucc h P Q hP hQ).2.2 hr1
    have hSpaceEqMemBallSelf : finsuppStrictBound w r ≤ 1 := by
      show proj (w (some (some (ackMembership p))) r) ≤ 1
      calc proj (w (some (some (ackMembership p))) r) ≤ proj 1 := monotoneProj (hr1 _)
        _ = 1 := map_one proj
    have hgr : finsuppStrictBound w (g - r) < 1 := by
      have : g - r = (g / r - 1) * r := by rw [sub_mul, div_mul_cancel₀ _ hr, one_mul]
      rw [this, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hSpaceEqMemBallSelf) hlt
    refine ⟨c, ?_⟩
    have : g - algebraMap (PadicAlgCl p) F c = (g - r) + (r - algebraMap (PadicAlgCl p) F c) := by
      ring
    rw [this]
    exact Valuation.map_add_lt _ hgr hc

theorem ofLexIdentity_16 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 ∧
      primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  constructor <;> simp [logLeNatAbs, primrecSucc]

theorem primrecSuccEqZero_158 : primrecSucc (0 : Γ) = 0 := by simp [primrecSucc]

theorem primrecSuccEqZero_126 : primrecSucc (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, (ofLexIdentity_16 1).2]
  simp

theorem oneStrictBound_32 {γ : Γ} (hl : logLeNatAbs γ = 0) (ho : 0 < primrecSucc γ) : γ < 1 := by
  have hγ : γ ≠ 0 := by
    rintro rfl
    rw [primrecSuccEqZero_158] at ho
    exact lt_irrefl _ ho
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  rw [(ofLexIdentity_16 x).1] at hl
  rw [(ofLexIdentity_16 x).2] at ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
    Prod.Lex.lt_iff]
  right
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero]
  exact ⟨hl, by omega⟩

theorem algebraMapEqOne_10 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {c : PadicAlgCl p} (hc : c ≠ 0) :
    u (algebraMap (PadicAlgCl p) F c) = 1 := by
  have hNeInProof : u (algebraMap (PadicAlgCl p) F c) ≠ 0 :=
    (Valuation.ne_zero_iff u).mpr ((map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr hc)
  have hl := hu.1 (algebraMap (PadicAlgCl p) F c)
  have ho := hu.2 c
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp hNeInProof
  rw [← hx] at hl ho ⊢
  rw [(ofLexIdentity_16 x).1] at hl
  rw [(ofLexIdentity_16 x).2, neg_eq_zero] at ho
  have h0 : Multiplicative.toAdd x = 0 := by
    apply ofLex.injective
    ext
    · simpa using hl
    · simpa using ho
  rw [show x = 1 from Multiplicative.toAdd.injective (by simpa using h0)]
  rfl

theorem polynomialLeOne_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) (P : Polynomial (PadicAlgCl p)) :
    u (Polynomial.aeval s P) ≤ 1 := by
  have hc : ∀ c : PadicAlgCl p, u (algebraMap (PadicAlgCl p) F c) ≤ 1 := by
    intro c
    by_cases h : c = 0
    · rw [h, map_zero, map_zero]
      exact zero_le
    · rw [algebraMapEqOne_10 hu h]
  have hs1 : u s ≤ 1 := by
    have : s = (s - algebraMap (PadicAlgCl p) F s0) + algebraMap (PadicAlgCl p) F s0 := by ring
    rw [this]
    exact (Valuation.map_add u _ _).trans (max_le hs.le (hc s0))
  rw [Polynomial.aeval_eq_sum_range]
  refine Valuation.map_sum_le u fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hc _) (pow_le_one' hs1 _)

theorem polynomialEqOne_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) (P : Polynomial (PadicAlgCl p))
    (hP : P.eval s0 ≠ 0) : u (Polynomial.aeval s P) = 1 := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := s0) (p := P)
  have hPQ : Polynomial.aeval s P = (s - algebraMap (PadicAlgCl p) F s0) * Polynomial.aeval s Q +
      algebraMap (PadicAlgCl p) F (P.eval s0) := by
    have h2 : P = (Polynomial.X - Polynomial.C s0) * Q + Polynomial.C (P.eval s0) := by
      rw [← hQ]; ring
    conv_lhs => rw [h2]
    simp [map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [hPQ, Valuation.map_add_eq_of_lt_right, algebraMapEqOne_10 hu hP]
  rw [algebraMapEqOne_10 hu hP, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (polynomialLeOne_5 hu hs Q)) hs

theorem polynomialNeRange {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {s : F} (hd : Module.finrank (IntermediateField.adjoin (PadicAlgCl p) {s}) F = 3)
    {g : F} (hg : g ≠ 0) :
    ∃ (n : ℕ) (A : ℕ → Polynomial (PadicAlgCl p)), A 0 ≠ 0 ∧ A n ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k = 0 := by
  classical
  set E := IntermediateField.adjoin (PadicAlgCl p) {s} with hE
  have : Module.Finite E F := Module.finite_of_finrank_pos (by rw [hd]; norm_num)
  have hint : IsIntegral E g := IsIntegral.of_finite E g
  set P := minpoly E g with hP
  set n := P.natDegree with hn
  have hc : ∀ k, ∃ r t : Polynomial (PadicAlgCl p), Polynomial.aeval s t ≠ 0 ∧
      ((P.coeff k : E) : F) = Polynomial.aeval s r / Polynomial.aeval s t := by
    intro k
    obtain ⟨r, t, h⟩ :=
      (IntermediateField.mem_adjoin_simple_iff (F := PadicAlgCl p) ((P.coeff k : E) : F)).mp
        (P.coeff k).2
    by_cases ht : Polynomial.aeval s t = 0
    · exact ⟨0, 1, by simp, by rw [h, ht]; simp⟩
    · exact ⟨r, t, ht, h⟩
  choose r t ht hrtImpl using hc
  have hT : Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ht i
  have hA : ∀ k ∈ Finset.range (n + 1),
      Polynomial.aeval s (r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i) =
        ((P.coeff k : E) : F) * Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) := by
    intro k hk
    rw [← Finset.mul_prod_erase (Finset.range (n + 1)) t hk, hrtImpl k, map_mul, map_mul,
      div_mul_eq_mul_div, eq_div_iff (ht k)]
    ring
  refine ⟨n, fun k => r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i, ?_, ?_, ?_⟩
  · intro h0
    beta_reduce at h0
    have h1 := hA 0 (by simp)
    rw [h0, map_zero] at h1
    have hc0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hg
    exact mul_ne_zero (fun h => hc0 (by exact_mod_cast h)) hT h1.symm
  · intro h0
    beta_reduce at h0
    have h1 := hA n (by simp)
    rw [h0, map_zero] at h1
    have hc1 : P.coeff n = 1 := (minpoly.monic hint).coeff_natDegree
    rw [hc1] at h1
    simp only [OneMemClass.coe_one, one_mul] at h1
    exact hT h1.symm
  · calc ∑ k ∈ Finset.range (n + 1),
          Polynomial.aeval s (r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i) * g ^ k
        = ∑ k ∈ Finset.range (n + 1),
            Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) * (P.coeff k • g ^ k) :=
          Finset.sum_congr rfl fun k hk => by
            rw [hA k hk, Algebra.smul_def, IntermediateField.algebraMap_apply]; ring
      _ = Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) * Polynomial.aeval g P := by
          rw [← Finset.mul_sum, Polynomial.aeval_eq_sum_range (p := P), ← hn]
      _ = 0 := by rw [hP, minpoly.aeval, mul_zero]

theorem isRootInProof_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) {g : F} {n : ℕ}
    {A : ℕ → Polynomial (PadicAlgCl p)}
    (hsum : ∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k = 0)
    (subgroupZMod_3 : primrecSucc (u g) ≠ 0) : (A 0 * A n).IsRoot s0 := by
  by_contra hr
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero, not_or] at hr
  have h1 : u g ≠ 1 := fun h => subgroupZMod_3 (by rw [h]; exact primrecSuccEqZero_126)
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · have hvImpl : u (∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k) = 1 := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Valuation.map_add_eq_of_lt_right,
        polynomialEqOne_2 hu hs _ hr.1]
      rw [polynomialEqOne_2 hu hs _ hr.1]
      refine Valuation.map_sum_lt u one_ne_zero fun k _ => ?_
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (polynomialLeOne_5 hu hs _))
        (pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero k))
    rw [hsum, map_zero] at hvImpl
    exact zero_ne_one hvImpl
  · have hg0 : u g ≠ 0 := ne_of_gt (lt_trans zero_lt_one hgt)
    have hvImpl : u (∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k) = u g ^ n := by
      rw [Finset.sum_range_succ, Valuation.map_add_eq_of_lt_right, map_mul, map_pow,
        polynomialEqOne_2 hu hs _ hr.2, one_mul]
      rw [map_mul, map_pow, polynomialEqOne_2 hu hs _ hr.2, one_mul]
      refine Valuation.map_sum_lt u (pow_ne_zero _ hg0) fun k hk => ?_
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (polynomialLeOne_5 hu hs _))
        (pow_lt_pow_right₀ hgt (Finset.mem_range.mp hk))
    rw [hsum, map_zero] at hvImpl
    exact pow_ne_zero _ hg0 hvImpl.symm

theorem famSubalgebra {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {v : Fin 3 → F} {etaleCoordinates_18 : ∀ j : Fin 3, EtaleCoordinates l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {HdImpl : ∀ (j : Fin 3) (q : QuotientCarrier_2 p), EtaleCoordinates l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : FamImpl α v etaleCoordinates_18 HdImpl) :
    ∀ g : F, {i | ∃ a, subalgebraInProof (padicAlgCl_3 α i) a ∧ primrecSucc ((etaleCoordinates_17 etaleCoordinates_18 HdImpl i).u a g) ≠ 0}.Finite := by
  intro g
  classical
  by_cases hg : g = 0
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro i ⟨a, -, h⟩
    rw [hg, map_zero] at h
    exact h primrecSuccEqZero_158
  have hrel : ∀ j : Fin 3, ∃ (n : ℕ) (A : ℕ → Polynomial (PadicAlgCl p)), A 0 ≠ 0 ∧ A n ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), Polynomial.aeval (v j / v (j + 1)) (A k) * g ^ k = 0 :=
    fun j => polynomialNeRange (h.triImpl j).deg hg
  choose n A hA0Impl hAn hsum using hrel
  let B : Finset (PadicAlgCl p) :=
    Finset.univ.biUnion fun j : Fin 3 => (A j 0 * A j (n j)).roots.toFinset
  let cls : PadicAlgCl p → QuotientCarrier_2 p := fun x =>
    if hx : ‖x‖ = 1 then Quotient.mk (setoidPadicAlgCl p) ⟨x, hx⟩ else ackMembership p
  let f : Fin 3 × Option (PadicAlgCl p) → Fin 3 × Option (QuotientCarrier_2 p) := fun i => (i.1, i.2.map cls)
  refine (Finset.finite_toSet
    ((Finset.univ ×ˢ insert none (B.image some)).image f)).subset ?_
  rintro ⟨j, o⟩ ⟨a, ha, subgroupZMod_3⟩
  rw [Finset.coe_image, Set.mem_image]
  cases o with
  | none => exact ⟨(j, none), by simp, rfl⟩
  | some q =>
    change subalgebraInProof 0 a at ha
    change primrecSucc ((HdImpl j q).u a g) ≠ 0 at subgroupZMod_3
    obtain ⟨hplImpl, hordImpl⟩ := (HdImpl j q).place a ha
    have hs : (HdImpl j q).u a (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q + a)) < 1 := by
      have he : v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q + a) =
          v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q) -
            algebraMap (PadicAlgCl p) F a := by
        rw [map_add]; ring
      rw [he]
      exact oneStrictBound_32 (hplImpl.1 _) (by rw [hordImpl]; norm_num)
    have oneLeExpExp := isRootInProof_8 hplImpl hs (hsum j) subgroupZMod_3
    have hmem : rep q + a ∈ B := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero (hA0Impl j) (hAn j))).mpr oneLeExpExp)⟩
    refine ⟨(j, some (rep q + a)), by simp [hmem], ?_⟩
    have ha1Impl : ‖a‖ < 1 := ha.1
    have hq := repEqOne_2 q
    have hn1 : ‖rep q + a‖ = 1 := by
      have h1 := IsUltrametricDist.norm_add_le_max (rep q) a
      have h2 := IsUltrametricDist.norm_add_le_max (rep q + a) (-a)
      rw [add_neg_cancel_right, norm_neg, hq] at h2
      rw [hq] at h1
      apply le_antisymm
      · exact h1.trans (max_le le_rfl ha1Impl.le)
      · rcases le_max_iff.mp h2 with h | h
        · exact h
        · exact absurd (lt_of_le_of_lt h ha1Impl) (lt_irrefl _)
    have hc0 : cls (rep q + a) = Quotient.mk (setoidPadicAlgCl p) ⟨rep q + a, hn1⟩ := dite_eq_left hn1
    have hc : cls (rep q + a) = q := by
      rw [hc0]
      refine (Quotient.sound (s := setoidPadicAlgCl p) ?_).trans (Quotient.out_eq q)
      show ‖(rep q + a) - rep q‖ < 1
      rw [add_sub_cancel_left]
      exact ha1Impl
    show (j, some (cls (rep q + a))) = (j, some q)
    rw [hc]

theorem oneIdentity_412 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : primrecSucc γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe g =>
    simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
    have h2 : ofLex (Multiplicative.toAdd g) = (0, 0) := Prod.ext hl (by simpa using ho)
    have hg : g = 1 := by
      apply Multiplicative.toAdd.injective
      apply ofLex.injective
      rw [h2]
      rfl
    rw [hg]
    rfl

theorem primrecSuccEqZero_22 : primrecSucc (1 : Γ) = 0 := by
  simp [primrecSucc]
  rfl

theorem primrecSuccEqZero_135 : primrecSucc (0 : Γ) = 0 := by
  simp [primrecSucc]

theorem algebraMapEqOne_65 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  oneIdentity_412 (by simpa using hc) (hu.1 _) (hu.2 c)

theorem algebraMapLeOne_40 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (algebraMapEqOne_65 hu hc).le

theorem cEqZero_24 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {c : K} (h : u (algebraMap K F c) < 1) : c = 0 := by
  by_contra hc
  rw [algebraMapEqOne_65 hu hc] at h
  exact lt_irrefl _ h

theorem polynomialLtAlgebraMap_2 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {g : F} (hg : u g ≤ 1) :
    ∀ (n : ℕ) (P : Polynomial K), P.natDegree = n → P ≠ 0 → u (Polynomial.aeval g P) < 1 →
      ∃ r : K, u (g - algebraMap K F r) < 1 := by
  intro n
  induction n with
  | zero =>
    intro P hn hP hlt
    rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    simp only [Polynomial.aeval_C] at hlt
    have hc : c ≠ 0 := by rintro rfl; simp at hP
    exact absurd hlt (by rw [algebraMapEqOne_65 hu hc]; exact lt_irrefl _)
  | succ n ih =>
    intro P hn hP hlt
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP, hn]; exact_mod_cast Nat.succ_ne_zero n)
    have hmul := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hr
    by_cases h1 : u (g - algebraMap K F r) < 1
    · exact ⟨r, h1⟩
    · have hle : u (g - algebraMap K F r) ≤ 1 :=
        (Valuation.map_sub _ _ _).trans (max_le hg (algebraMapLeOne_40 hu r))
      have heq : u (g - algebraMap K F r) = 1 := le_antisymm hle (not_lt.mp h1)
      have hAevalGtElim : P /ₘ (Polynomial.X - Polynomial.C r) ≠ 0 := by
        intro hQ
        rw [hQ, mul_zero] at hmul
        exact hP hmul.symm
      have hX : Polynomial.aeval g (Polynomial.X - Polynomial.C r) = g - algebraMap K F r := by
        simp
      refine ih _ ?_ hAevalGtElim ?_
      · rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C r), hn,
          Polynomial.natDegree_X_sub_C]
        rfl
      · rw [← hmul, map_mul, map_mul, hX, heq, one_mul] at hlt
        exact hlt

theorem polynomialLeOne_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {g : F} (hg : u g ≤ 1) (P : Polynomial K) :
    u (Polynomial.aeval g P) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply Valuation.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (algebraMapLeOne_40 hu _) (pow_le_one' hg _)

theorem oneBound_348 {K F : Type} [Field K] [Field F] [Algebra K F] (u : Valuation F Γ)
    (E : IntermediateField K F) [FiniteDimensional E F] (hE : ∀ e : E, e ≠ 0 → u (e : F) = 1)
    (g : F) : u g ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hint : IsIntegral E g := IsIntegral.of_finite E g
  have h0 := minpoly.aeval E g
  rw [(minpoly.monic hint).as_sum] at h0
  simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C] at h0
  have hsum : u (∑ i ∈ Finset.range (minpoly E g).natDegree,
      algebraMap E F ((minpoly E g).coeff i) * g ^ i) < u g ^ (minpoly E g).natDegree := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hlt)))
    intro i hi
    rw [map_mul, map_pow]
    have hc : u (algebraMap E F ((minpoly E g).coeff i)) ≤ 1 := by
      by_cases h : (minpoly E g).coeff i = 0
      · simp [h]
      · exact (hE _ h).le
    calc u (algebraMap E F ((minpoly E g).coeff i)) * u g ^ i ≤ u g ^ i :=
          mul_le_of_le_one_left' hc
      _ < u g ^ (minpoly E g).natDegree := pow_lt_pow_right₀ hlt (Finset.mem_range.mp hi)
  have h1 := eq_neg_of_add_eq_zero_left h0
  rw [← map_pow, h1, Valuation.map_neg] at hsum
  exact lt_irrefl _ hsum

theorem gDistinct_2 {F : Type} [Field F] {u : Valuation F Γ} {g : F}
    (hg : primrecSucc (u g) ≠ 0) : g ≠ 0 ∧ u g ≠ 1 := by
  constructor
  · rintro rfl
    rw [map_zero, primrecSuccEqZero_135] at hg
    exact hg rfl
  · intro h
    rw [h, primrecSuccEqZero_22] at hg
    exact hg rfl

theorem algebraMapLtOne_28 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {g0Impl : F} (hValueNeZero_55 : g0Impl ≠ 0) (hg0 : u g0Impl ≠ 1) {s : F}
    (hfin : FiniteDimensional (IntermediateField.adjoin K {s}) F) (hs : u s ≤ 1) :
    ∃ b : K, u (s - algebraMap K F b) < 1 := by
  by_contra hno
  simp only [not_exists, not_lt] at hno
  have hP : ∀ P : Polynomial K, P ≠ 0 → u (Polynomial.aeval s P) = 1 := by
    intro P hP
    refine le_antisymm (polynomialLeOne_13 hu hs P) (not_lt.mp fun hlt => ?_)
    obtain ⟨b, hb⟩ := polynomialLtAlgebraMap_2 hu hs _ P rfl hP hlt
    exact (not_lt.mpr (hno b)) hb
  have hE : ∀ e : IntermediateField.adjoin K {s}, e ≠ 0 → u (e : F) = 1 := by
    intro e he
    obtain ⟨r, t, hrtImpl⟩ := (IntermediateField.mem_adjoin_simple_iff K (e : F)).mp e.2
    have heImpl : (e : F) ≠ 0 := by simpa using he
    have hr : r ≠ 0 := by rintro rfl; simp at hrtImpl; exact he hrtImpl
    have ht : t ≠ 0 := by rintro rfl; simp at hrtImpl; exact he hrtImpl
    rw [hrtImpl, map_div₀, hP r hr, hP t ht, div_one]
  have h1 := oneBound_348 u _ hE g0Impl
  have h2 := oneBound_348 u _ hE g0Impl⁻¹
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff u).mpr hValueNeZero_55))] at h2
  exact hg0 (le_antisymm h1 h2)

theorem algebraMapLtOne_22 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {g h : F} {c d : K}
    (hg : u (g - algebraMap K F c) < 1) (hh : u (h - algebraMap K F d) < 1) (hh1Impl : u h ≤ 1) :
    u (g * h - algebraMap K F (c * d)) < 1 := by
  have e : g * h - algebraMap K F (c * d) =
      (g - algebraMap K F c) * h + algebraMap K F c * (h - algebraMap K F d) := by
    rw [map_mul]; ring
  rw [e]
  apply Valuation.map_add_lt
  · rw [map_mul]; exact mul_lt_one_of_lt_of_le hg hh1Impl
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hh (algebraMapLeOne_40 hu c)

theorem algebraMapLtOne_49 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {g h : F} {c d : K}
    (hg : u (g - algebraMap K F c) < 1) (hh : u (h - algebraMap K F d) < 1) (h1 : u h = 1) :
    u (g / h - algebraMap K F (c / d)) < 1 := by
  have hd : d ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, h1] at hh
    exact lt_irrefl _ hh
  have listHeightLog : h ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hd' : algebraMap K F d ≠ 0 := by simpa using hd
  have e : g / h - algebraMap K F (c / d) = ((g - algebraMap K F c) * algebraMap K F d
      - algebraMap K F c * (h - algebraMap K F d)) / (h * algebraMap K F d) := by
    rw [map_div₀]
    field_simp
    ring
  rw [e, map_div₀, map_mul, h1, algebraMapEqOne_65 hu hd, one_mul, div_one]
  apply lt_of_le_of_lt (Valuation.map_sub _ _ _)
  apply max_lt
  · rw [map_mul, algebraMapEqOne_65 hu hd, mul_one]; exact hg
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hh (algebraMapLeOne_40 hu c)
end CyclicRatioAtlas
end Arithmetic.PadicValuationGraphs
end
end
