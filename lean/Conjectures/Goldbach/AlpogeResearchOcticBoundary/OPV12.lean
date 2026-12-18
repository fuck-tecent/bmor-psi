import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPV11

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module PadicValuationGraphs.PadicAlgClIsUltrametricDist -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField Module
namespace uniformPointsCard

theorem matrixIdentityLeOne {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p) (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c)
    (hF : H.SignIdentityWittVectorCondition η) (hP : SubElimCondition z c η) (a b : PadicAlgCl p) (g : F) (hb : subalgebraInProof c b)
    (hg : H.u b g ≤ 1) :
    H.u b (matrixIdentity_10 l H η Φ a g) ≤ 1 := by
  obtain ⟨-, hI2, powIdentity_9, hIsIntegralEqBy_4, -, hPowIdentity_63, hPowIdentity_991, hPowIdentity_986, hCoeffConditionEqBy, -⟩ := padicAlgClBound_3 hE H hF b hb
  have rc : ∀ t : PadicAlgCl p,
      ∃ s : PadicAlgCl p, H.u b (algebraMap _ F t - algebraMap _ F s) < 1 :=
    fun t => ⟨t, by simp⟩
  have addIdentity_113 : ∀ f g : F, (∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1) →
      (∃ s : PadicAlgCl p, H.u b (g - algebraMap _ F s) < 1) →
      ∃ s : PadicAlgCl p, H.u b (f + g - algebraMap _ F s) < 1 :=
    fun f g ⟨s, hs⟩ ⟨r, hr⟩ => ⟨s + r, (hI2 f g s r hs hr).1⟩
  have rangeIdentity_19 : ∀ f g : F, (∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1) →
      (∃ s : PadicAlgCl p, H.u b (g - algebraMap _ F s) < 1) →
      ∃ s : PadicAlgCl p, H.u b (f * g - algebraMap _ F s) < 1 :=
    fun f g ⟨s, hs⟩ ⟨r, hr⟩ => ⟨s * r, (hI2 f g s r hs hr).2⟩
  have hsub : ∀ (f g : F) (s r : PadicAlgCl p), H.u b (f - algebraMap _ F s) < 1 →
      H.u b (g - algebraMap _ F r) < 1 → H.u b (f - g - algebraMap _ F (s - r)) < 1 := by
    intro f g s r hf hg
    have hn := (hI2 (algebraMap _ F (-1)) g (-1) r (by simp) hg).2
    have h := (hI2 f _ s _ hf hn).1
    have e : f + algebraMap _ F (-1) * g - algebraMap _ F (s + -1 * r) =
        f - g - algebraMap _ F (s - r) := by
      simp only [map_neg, map_one, map_add, map_mul, map_sub]
      ring
    rwa [e] at h
  have instSubring : ∀ f g : F, (∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1) →
      (∃ s : PadicAlgCl p, H.u b (g - algebraMap _ F s) < 1) →
      ∃ s : PadicAlgCl p, H.u b (f - g - algebraMap _ F s) < 1 :=
    fun f g ⟨s, hs⟩ ⟨r, hr⟩ => ⟨s - r, hsub f g s r hs hr⟩
  have rpow : ∀ (f : F) (n : ℕ), (∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1) →
      ∃ s : PadicAlgCl p, H.u b (f ^ n - algebraMap _ F s) < 1 := by
    intro f n hf
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      rw [pow_succ]
      exact rangeIdentity_19 _ _ ih hf
  have submoduleIdentity_55 : ∀ f g : F, (∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1) →
      (∃ s : PadicAlgCl p, H.u b (g⁻¹ - algebraMap _ F s) < 1) →
      ∃ s : PadicAlgCl p, H.u b (f / g - algebraMap _ F s) < 1 := by
    intro f g hf hg
    rw [div_eq_mul_inv]
    exact rangeIdentity_19 _ _ hf hg
  have hPadicAlgClStrictBound : ∀ f g : F, (∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1) →
      (∃ s : PadicAlgCl p, H.u b (g⁻¹ - algebraMap _ F s) < 1) →
      ∃ s : PadicAlgCl p, H.u b (f / g ^ 2 - algebraMap _ F s) < 1 := by
    intro f g hf hg
    rw [div_eq_mul_inv, ← inv_pow]
    exact rangeIdentity_19 _ _ hf (rpow _ 2 hg)
  have rev : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p),
      ∃ s : PadicAlgCl p, H.u b (ev z c η A - algebraMap _ F s) < 1 := fun A => ⟨_, hPowIdentity_986 A⟩
  have hPadicAlgCl_13 : ∀ P : (PadicAlgCl p)[X],
      ∃ s : PadicAlgCl p, H.u b (aeval z P - algebraMap _ F s) < 1 :=
    fun P => ⟨_, hCoeffConditionEqBy P⟩
  have hCoeffBound_7 : ∀ B : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖B.coeff m‖ ≤ 1) →
      ‖B.coeff 0‖ = 1 → ∃ s : PadicAlgCl p, H.u b ((ev z c η B)⁻¹ - algebraMap _ F s) < 1 :=
    fun B hB hB0 => ⟨_, powIdentity_9 _ _ (mvPolynomialNeZero_53 B hB hB0 _ hPowIdentity_63) (hPowIdentity_986 B)⟩
  have hPadicAlgClEqBy_2 : ∀ f ∈ detLog z c η, ∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1 := by
    rintro f ⟨A, B, -, hB, hB0, rfl⟩
    exact submoduleIdentity_55 _ _ (rev A) (hCoeffBound_7 B hB hB0)
  have reLmEqV : ∃ s : PadicAlgCl p, H.u b (expIdentity_5 l z c a - algebraMap _ F s) < 1 := by
    unfold expIdentity_5
    by_cases hc0 : c = 0
    · subst hc0
      simp only [map_zero, zero_div, zero_mul, zero_sub]
      exact instSubring _ _ (rc 0) (rc _) |>.imp fun s hs => by simpa using hs
    · have hb0Impl : b ≠ 0 := by
        rintro rfl
        rcases hb with ⟨-, h | h⟩
        · exact hc0 h
        · rw [norm_zero] at h
          exact absurd h (not_lt.mpr (norm_nonneg c))
      have algebraMapEqSingle : ∃ s : PadicAlgCl p, H.u b (z⁻¹ - algebraMap _ F s) < 1 := ⟨_, powIdentity_9 z b hb0Impl hPowIdentity_991⟩
      exact instSubring _ _ (rangeIdentity_19 _ _ (submoduleIdentity_55 _ _ (rc _) algebraMapEqSingle) (instSubring _ _ (rc _) (submoduleIdentity_55 _ _ (rc _) algebraMapEqSingle))) (rc _)
  have rden : ∃ s : PadicAlgCl p,
      H.u b ((1 - ev z c η (MvPolynomial.pderiv 2 Φ))⁻¹ - algebraMap _ F s) < 1 := by
    have h1 : H.u b ((1 : F) - algebraMap (PadicAlgCl p) F 1) < 1 := by simp
    exact ⟨_, powIdentity_9 _ _ (mvPolynomialNeZero_76 Φ hE.int hE.one _ hPowIdentity_63)
      (hsub 1 _ 1 _ h1 (hPowIdentity_986 (MvPolynomial.pderiv 2 Φ)))⟩
  have hAlgebraMapEqBy_35 : ∃ s : PadicAlgCl p, H.u b (e2 l H η Φ a - algebraMap _ F s) < 1 := by
    unfold e2
    exact submoduleIdentity_55 _ _ (addIdentity_113 _ _ (instSubring _ _ (rev _) (rev _)) (rangeIdentity_19 _ _ (rev _) reLmEqV)) rden
  have hPadicAlgClEqBy : ∀ A, ∃ s : PadicAlgCl p, H.u b (derivationInProof_11 l H η Φ a A - algebraMap _ F s) < 1 := by
    intro A
    unfold derivationInProof_11
    exact addIdentity_113 _ _ (addIdentity_113 _ _ (rev _) (rangeIdentity_19 _ _ (rev _) reLmEqV)) (rangeIdentity_19 _ _ (rev _) hAlgebraMapEqBy_35)
  suffices hs : ∃ s : PadicAlgCl p, H.u b (matrixIdentity_10 l H η Φ a g - algebraMap _ F s) < 1 by
    obtain ⟨s, hs⟩ := hs
    exact hIsIntegralEqBy_4 _ s hs
  unfold matrixIdentity_10
  split_ifs with hcst
  · exact rc _
  have hg0 : g ≠ 0 := fun h => hcst ⟨0, by rw [h, map_zero]⟩
  have hR := valuationCondition_67 hP hg0
  have hPz : aeval z (comapEqValuation z c η g).P ≠ 0 := fun h => hE.free ⟨_, hR.P0, h⟩
  have hQz : aeval z (comapEqValuation z c η g).Q ≠ 0 := fun h => hE.free ⟨_, hR.LatticeSubmoduleCondition, h⟩
  have hPQ : H.u b (aeval z (comapEqValuation z c η g).P / aeval z (comapEqValuation z c η g).Q) ≤ 1 := by
    have e : aeval z (comapEqValuation z c η g).P / aeval z (comapEqValuation z c η g).Q =
        g * (aeval z (comapEqValuation z c η g).P / (g * aeval z (comapEqValuation z c η g).Q)) := by
      field_simp
    rw [e, map_mul]
    obtain ⟨s, hs⟩ := hPadicAlgClEqBy_2 _ hR.inv
    exact mul_le_one' hg (hIsIntegralEqBy_4 _ s hs)
  have hQb : (comapEqValuation z c η g).Q.eval b ≠ 0 := by
    intro hQ
    obtain ⟨a', c', hac⟩ := hR.isRelPrimeBind
    have hPb : (comapEqValuation z c η g).P.eval b ≠ 0 := by
      intro hP'
      have := congrArg (Polynomial.eval b) hac
      simp [hP', hQ] at this
    have hQs : H.u b (aeval z (comapEqValuation z c η g).Q) < 1 := by
      simpa [hQ] using hCoeffConditionEqBy (comapEqValuation z c η g).Q
    have hPi : H.u b (aeval z (comapEqValuation z c η g).P)⁻¹ ≤ 1 := hIsIntegralEqBy_4 _ _ (powIdentity_9 _ _ hPb (hCoeffConditionEqBy _))
    have e : (1 : F) = aeval z (comapEqValuation z c η g).Q * ((aeval z (comapEqValuation z c η g).P)⁻¹ *
        (aeval z (comapEqValuation z c η g).P / aeval z (comapEqValuation z c η g).Q)) := by
      field_simp
    have h1 := congrArg (H.u b) e
    rw [map_one, map_mul, map_mul] at h1
    have hlt := mul_lt_one_of_lt_of_le hQs (mul_le_one' hPi hPQ)
    rw [← h1] at hlt
    exact lt_irrefl _ hlt
  have hAevalIdentity_201 : ∃ s : PadicAlgCl p, H.u b ((aeval z (comapEqValuation z c η g).Q)⁻¹ - algebraMap _ F s) < 1 :=
    ⟨_, powIdentity_9 _ _ hQb (hCoeffConditionEqBy _)⟩
  have arithmeticConstantTuple := hCoeffBound_7 _ hR.hCoeffLeOne hR.constantZeroImpl
  exact addIdentity_113 _ _
    (hPadicAlgClStrictBound _ _ (rangeIdentity_19 _ _ (submoduleIdentity_55 _ _ (rev _) arithmeticConstantTuple)
      (instSubring _ _ (rangeIdentity_19 _ _ (hPadicAlgCl_13 _) (hPadicAlgCl_13 _)) (rangeIdentity_19 _ _ (hPadicAlgCl_13 _) (hPadicAlgCl_13 _)))) hAevalIdentity_201)
    (hPadicAlgClStrictBound _ _ (rangeIdentity_19 _ _ (submoduleIdentity_55 _ _ (hPadicAlgCl_13 _) hAevalIdentity_201)
      (instSubring _ _ (rangeIdentity_19 _ _ (hPadicAlgClEqBy _) (rev _)) (rangeIdentity_19 _ _ (rev _) (hPadicAlgClEqBy _)))) arithmeticConstantTuple)

theorem sumLtOne_16 {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact hle.trans_lt (h i hi)

theorem supportLtOne {p : ℕ} [Fact p.Prime] (q : Fin 3 → PadicAlgCl p)
    (hq : ∀ i, ‖q i‖ < 1) (d : Fin 3 →₀ ℕ) (hd : d ≠ 0) : ‖∏ i ∈ d.support, q i ^ d i‖ < 1 := by
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (Finsupp.ext fun j => by simp [h j])
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finsupp.mem_support_iff.mpr hi)]
  have h1 : ‖q i ^ d i‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (hq i) hi
  have h2 : ∏ j ∈ d.support.erase i, ‖q j ^ d j‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hq j).le)
  exact (mul_le_of_le_one_right (norm_nonneg _) h2).trans_lt h1

theorem mvPolynomialLtOne_5 {p : ℕ} [Fact p.Prime] (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1) :
    ‖MvPolynomial.eval q B - B.coeff 0‖ < 1 := by
  have e : MvPolynomial.eval q B - B.coeff 0 =
      MvPolynomial.eval q (B - MvPolynomial.C (B.coeff 0)) := by simp
  rw [e, MvPolynomial.eval_eq]
  apply sumLtOne_16
  intro d hd
  have hd0Impl : d ≠ 0 := by
    rintro rfl
    rw [MvPolynomial.mem_support_iff] at hd
    apply hd
    simp
  have hc : ‖(B - MvPolynomial.C (B.coeff 0)).coeff d‖ ≤ 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, ite_eq_right (Ne.symm hd0Impl), sub_zero]
    exact hB d
  rw [norm_mul]
  calc _ ≤ 1 * ‖∏ i ∈ d.support, q i ^ d i‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ = ‖∏ i ∈ d.support, q i ^ d i‖ := one_mul _
    _ < 1 := supportLtOne q hq d hd0Impl

theorem mvPolynomialNeZero_52 {p : ℕ} [Fact p.Prime] (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) (q : Fin 3 → PadicAlgCl p)
    (hq : ∀ i, ‖q i‖ < 1) : MvPolynomial.eval q B ≠ 0 := by
  intro h
  have hs := mvPolynomialLtOne_5 B hB q hq
  rw [h, zero_sub, norm_neg, hB0] at hs
  exact lt_irrefl _ hs

theorem mvPolynomialNeZero_46 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hΦ : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1) :
    MvPolynomial.eval q (1 - MvPolynomial.pderiv 2 Φ) ≠ 0 := by
  have hint : ∀ m, ‖(MvPolynomial.pderiv 2 Φ).coeff m‖ ≤ 1 := by
    intro m
    rw [MvPolynomial.coeff_pderiv, norm_mul]
    have hn : ‖((m 2 : PadicAlgCl p) + 1)‖ ≤ 1 := by
      have h := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (m 2 + 1)
      push_cast at h
      exact h
    calc _ ≤ 1 * 1 := mul_le_mul (hΦ _) hn (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h0 : ‖(MvPolynomial.pderiv 2 Φ).coeff 0‖ < 1 := by
    rw [MvPolynomial.coeff_pderiv]
    simpa using h1
  have hs := mvPolynomialLtOne_5 _ hint q hq
  have hlt : ‖MvPolynomial.eval q (MvPolynomial.pderiv 2 Φ)‖ < 1 := by
    have e : MvPolynomial.eval q (MvPolynomial.pderiv 2 Φ) =
        (MvPolynomial.eval q (MvPolynomial.pderiv 2 Φ) - (MvPolynomial.pderiv 2 Φ).coeff 0) +
          (MvPolynomial.pderiv 2 Φ).coeff 0 := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hs h0)
  intro h
  rw [map_sub, map_one, sub_eq_zero] at h
  rw [← h, norm_one] at hlt
  exact lt_irrefl _ hlt

theorem algebraMapLeOne_52 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (u : Valuation F Γ)
    (h1 : ∀ t : PadicAlgCl p, t ≠ 0 → u (algebraMap (PadicAlgCl p) F t) = 1)
    (t : PadicAlgCl p) : u (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht]
  · exact (h1 t ht).le

theorem oneIdentity_443 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (u : Valuation F Γ)
    (h1 : ∀ t : PadicAlgCl p, t ≠ 0 → u (algebraMap (PadicAlgCl p) F t) = 1)
    (f : F) (s : PadicAlgCl p) (hs : s ≠ 0)
    (h : u (f - algebraMap (PadicAlgCl p) F s) < 1) : u f = 1 := by
  have hlt : u (f - algebraMap (PadicAlgCl p) F s) < u (algebraMap (PadicAlgCl p) F s) := by
    rw [h1 s hs]
    exact h
  have e : f = (f - algebraMap (PadicAlgCl p) F s) + algebraMap (PadicAlgCl p) F s := by ring
  rw [e, u.map_add_eq_of_lt_right hlt, h1 s hs]

theorem oneBound_426 {F : Type} [Field F] (u : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : u x ≤ u y) : u (x / y) ≤ 1 := by
  have hy' : u y ≠ 0 := (Valuation.ne_zero_iff u).2 hy
  rw [u.map_div, div_eq_mul_inv]
  calc u x * (u y)⁻¹ ≤ u y * (u y)⁻¹ := mul_le_mul' h le_rfl
    _ = 1 := mul_inv_cancel₀ hy'

theorem aevalBound_16 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p)
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η) (a : PadicAlgCl p) (ha : subalgebraInProof c a)
    (P : (PadicAlgCl p)[X]) : H.u a (aeval z (sumIdentity_78 l a P)) ≤ H.u a (aeval z P) := by
  obtain ⟨hI1, -, -, -, -, -, hPowIdentity_991, -, hCoeffConditionEqBy, -⟩ := padicAlgClBound_3 hE H hF a ha
  by_cases hP0 : P = 0
  · subst hP0
    simp [sumIdentity_78]
  obtain ⟨q, realInProof_31, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 a
  set k := P.rootMultiplicity a with hk
  have hqa : q.eval a ≠ 0 := fun h => hnd (Polynomial.dvd_iff_isRoot.mpr h)
  have huqImpl : H.u a (aeval z q) = 1 := oneIdentity_443 _ hI1 _ _ hqa (hCoeffConditionEqBy q)
  have hPz : H.u a (aeval z P) = H.u a (z - algebraMap (PadicAlgCl p) F a) ^ k := by
    conv_lhs => rw [realInProof_31]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C, huqImpl, mul_one]
  rw [hPz]
  unfold sumIdentity_78
  rw [map_sum]
  apply Valuation.map_sum_le
  intro n hn
  have hknImpl : k ≤ n := by
    rw [hk, Polynomial.rootMultiplicity_eq_natTrailingDegree]
    exact Polynomial.natTrailingDegree_le_of_mem_supp n hn
  have hz1Impl : H.u a (z - algebraMap (PadicAlgCl p) F a) ≤ 1 := hPowIdentity_991.le
  simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
  exact (mul_le_mul' (algebraMapLeOne_52 _ hI1 _) (pow_le_pow_right_of_le_one' hz1Impl hknImpl)).trans_eq
    (one_mul _)

theorem derivationLeOne {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p)
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η) (a : PadicAlgCl p) (ha : subalgebraInProof c a)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) : H.u a (derivationInProof_11 l H η Φ a A) ≤ 1 := by
  obtain ⟨hI1, -, powIdentity_9, hIsIntegralEqBy_4, -, hPowIdentity_63, hPowIdentity_991, hPowIdentity_986, -, -⟩ := padicAlgClBound_3 hE H hF a ha
  have logHeightLeFinrank : ∀ B, H.u a (ev z c η B) ≤ 1 := fun B => hIsIntegralEqBy_4 _ _ (hPowIdentity_986 B)
  have hcst := algebraMapLeOne_52 (H.u a) hI1
  have he1 : H.u a (expIdentity_5 l z c a) ≤ 1 := by
    by_cases hc : c = 0
    · simp [expIdentity_5, hc, E]
    · have ha0 : a ≠ 0 := by
        rintro rfl
        rcases ha.2 with h | h
        · exact hc h
        · rw [norm_zero] at h
          exact absurd h (not_lt.mpr (norm_nonneg c))
      have hzi : H.u a z⁻¹ ≤ 1 := hIsIntegralEqBy_4 _ _ (powIdentity_9 z a ha0 hPowIdentity_991)
      unfold expIdentity_5
      simp only [div_eq_mul_inv]
      refine ((H.u a).map_sub _ _).trans (max_le ?_ (hcst _))
      rw [(H.u a).map_mul, (H.u a).map_mul]
      refine mul_le_one' (mul_le_one' (hcst _) hzi) (((H.u a).map_sub _ _).trans (max_le
        (hcst _) ?_))
      rw [(H.u a).map_mul]
      exact mul_le_one' (hcst _) hzi
  have hden : H.u a (1 - ev z c η (MvPolynomial.pderiv 2 Φ)) = 1 := by
    have hNeInProof := mvPolynomialNeZero_46 Φ hE.int hE.one (mvPolynomialEqAeval H η a) hPowIdentity_63
    have h1 := hPowIdentity_986 (1 - MvPolynomial.pderiv 2 Φ)
    have hMvPolynomialIdentity_12 : ev z c η (1 - MvPolynomial.pderiv 2 Φ) = 1 - ev z c η (MvPolynomial.pderiv 2 Φ) :=
      by unfold ev; rw [map_sub, map_one]
    rw [hMvPolynomialIdentity_12] at h1
    exact oneIdentity_443 _ hI1 _ _ hNeInProof h1
  have he2Impl : H.u a (e2 l H η Φ a) ≤ 1 := by
    unfold e2
    rw [(H.u a).map_div, hden, div_one]
    refine ((H.u a).map_add _ _).trans (max_le (((H.u a).map_sub _ _).trans
      (max_le (logHeightLeFinrank _) (logHeightLeFinrank _))) ?_)
    rw [(H.u a).map_mul]
    exact mul_le_one' (logHeightLeFinrank _) he1
  unfold derivationInProof_11
  refine ((H.u a).map_add _ _).trans (max_le (((H.u a).map_add _ _).trans
    (max_le (logHeightLeFinrank _) ?_)) ?_)
  · rw [(H.u a).map_mul]
    exact mul_le_one' (logHeightLeFinrank _) he1
  · rw [(H.u a).map_mul]
    exact mul_le_one' (logHeightLeFinrank _) he2Impl

theorem matrixIdentityBound_10 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p) (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c)
    (hF : H.SignIdentityWittVectorCondition η) (hP : SubElimCondition z c η) (a : PadicAlgCl p) (ha : subalgebraInProof c a) (g : F) :
    H.u a (matrixIdentity_10 l H η Φ a g) ≤ H.u a g := by
  obtain ⟨hI1, -, -, hIsIntegralEqBy_4, -, hPowIdentity_63, -, hPowIdentity_986, -, -⟩ := padicAlgClBound_3 hE H hF a ha
  by_cases hc : ∃ t : PadicAlgCl p, g = algebraMap (PadicAlgCl p) F t
  · obtain ⟨t, rfl⟩ := hc
    rw [matrixIdentityEqAlgebraMap_3]
    by_cases ht : t = 0
    · simp [ht]
    · rw [hI1 t ht]
      exact algebraMapLeOne_52 _ hI1 _
  have hg0 : g ≠ 0 := fun h => hc ⟨0, by rw [h, map_zero]⟩
  have hgood := valuationCondition_67 hP hg0
  unfold matrixIdentity_10
  rw [dite_eq_right hc]
  generalize comapEqValuation z c η g = R at hgood ⊢
  obtain ⟨-, hP0, hAevalGtElim, hA, hB, hB0, heq, hinv⟩ := hgood
  have hp : aeval z R.P ≠ 0 := fun h => hE.free ⟨R.P, hP0, h⟩
  have hq : aeval z R.Q ≠ 0 := fun h => hE.free ⟨R.Q, hAevalGtElim, h⟩
  have hBuImpl : H.u a (ev z c η R.B) = 1 :=
    oneIdentity_443 _ hI1 _ _ (mvPolynomialNeZero_52 R.B hB hB0 _ hPowIdentity_63) (hPowIdentity_986 R.B)
  have hB' : ev z c η R.B ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hBuImpl
    exact zero_ne_one hBuImpl
  have hA0Impl : ev z c η R.A ≠ 0 := by
    intro h
    rw [h, zero_div] at heq
    exact div_ne_zero (mul_ne_zero hg0 hq) hp heq
  have hYMembership : H.u a (ev z c η R.A) = 1 := by
    obtain ⟨A', B', -, hB1, hLeTransIdentity_44, heImpl⟩ := hinv
    have hPadicAlgCl_3 : H.u a (ev z c η B') = 1 :=
      oneIdentity_443 _ hI1 _ _ (mvPolynomialNeZero_52 B' hB1 hLeTransIdentity_44 _ hPowIdentity_63) (hPowIdentity_986 B')
    have hx : H.u a (aeval z R.P / (g * aeval z R.Q)) ≤ 1 := by
      rw [heImpl]
      change H.u a (ev z c η A' / ev z c η B') ≤ 1
      rw [(H.u a).map_div, hPadicAlgCl_3, div_one]
      exact hIsIntegralEqBy_4 _ _ (hPowIdentity_986 A')
    have hAevalIdentity_193 : aeval z R.P / (g * aeval z R.Q) = (ev z c η R.A / ev z c η R.B)⁻¹ := by
      rw [← heq, inv_div]
    have hy : H.u a (ev z c η R.A / ev z c η R.B) ≤ 1 := by
      rw [(H.u a).map_div, hBuImpl, div_one]
      exact hIsIntegralEqBy_4 _ _ (hPowIdentity_986 _)
    have hyneImpl : H.u a (ev z c η R.A / ev z c η R.B) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (div_ne_zero hA0Impl hB')
    rw [hAevalIdentity_193, (H.u a).map_inv] at hx
    have h1 : H.u a (ev z c η R.A / ev z c η R.B) = 1 := by
      refine le_antisymm hy ?_
      calc (1 : Γ) = H.u a (ev z c η R.A / ev z c η R.B) *
            (H.u a (ev z c η R.A / ev z c η R.B))⁻¹ := (mul_inv_cancel₀ hyneImpl).symm
        _ ≤ H.u a (ev z c η R.A / ev z c η R.B) * 1 := mul_le_mul' le_rfl hx
        _ = H.u a (ev z c η R.A / ev z c η R.B) := mul_one _
    rw [(H.u a).map_div, hBuImpl, div_one] at h1
    exact h1
  have hg : g = ev z c η R.A / ev z c η R.B * (aeval z R.P / aeval z R.Q) := by
    rw [← heq]
    field_simp
  have hW : H.u a (g * (aeval z (sumIdentity_78 l a R.P) / aeval z R.P - aeval z (sumIdentity_78 l a R.Q) / aeval z R.Q
      + derivationInProof_11 l H η Φ a R.A / ev z c η R.A - derivationInProof_11 l H η Φ a R.B / ev z c η R.B)) ≤ H.u a g := by
    rw [(H.u a).map_mul]
    refine (mul_le_mul' le_rfl ?_).trans_eq (mul_one _)
    refine ((H.u a).map_sub _ _).trans (max_le (((H.u a).map_add _ _).trans (max_le
      (((H.u a).map_sub _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · exact oneBound_426 _ hp (aevalBound_16 l hE H hF a ha R.P)
    · exact oneBound_426 _ hq (aevalBound_16 l hE H hF a ha R.Q)
    · exact oneBound_426 _ hA0Impl ((derivationLeOne l hE H hF a ha R.A).trans_eq hYMembership.symm)
    · exact oneBound_426 _ hB' ((derivationLeOne l hE H hF a ha R.B).trans_eq hBuImpl.symm)
  convert hW using 2
  rw [hg]
  field_simp
  ring

theorem normLeMax_24 {p : ℕ} [Fact p.Prime] (x y : PadicAlgCl p) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa using IsUltrametricDist.norm_add_le_max x (-y)

theorem normLeC_19 {p : ℕ} [Fact p.Prime] (x1 x2Impl powBoundInProof_2 powBoundInProof_8 : PadicAlgCl p) (C : ℝ)
    (h1 : ‖x1‖ ≤ C) (h2 : ‖x2Impl‖ ≤ C) (h3 : ‖powBoundInProof_2‖ ≤ C) (h4 : ‖powBoundInProof_8‖ ≤ C) :
    ‖x1 + x2Impl - powBoundInProof_2 - powBoundInProof_8‖ ≤ C :=
  (normLeMax_24 _ _).trans (max_le ((normLeMax_24 _ _).trans (max_le
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)) h3)) h4)

theorem sumLtOne_7 {p : ℕ} [Fact p.Prime] {α : Type} (s : Finset α)
    (f : α → PadicAlgCl p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem mvPolynomialLeOne_54 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ ≤ 1) :
    ‖MvPolynomial.eval q A‖ ≤ 1 := by
  rw [MvPolynomial.eval_eq']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun m _ => ?_
  rw [norm_mul, norm_prod]
  refine (mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => norm_nonneg _) (hA m)).trans
    (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ?_)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hq i)

theorem mvPolynomialLtOne_22 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1) :
    ‖MvPolynomial.eval q A - A.coeff 0‖ < 1 := by
  have e : MvPolynomial.eval q A - A.coeff 0 =
      MvPolynomial.eval q (A - MvPolynomial.C (A.coeff 0)) := by
    rw [map_sub, MvPolynomial.eval_C]
  rw [e, MvPolynomial.eval_eq']
  refine sumLtOne_7 _ _ fun m hm => ?_
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_C,
      ite_eq_left rfl, sub_self] at hm
    exact hm rfl
  have hc : ‖(A - MvPolynomial.C (A.coeff 0)).coeff m‖ ≤ 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm0), sub_zero]
    exact hA m
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h
    push Not at h
    exact hm0 (Finsupp.ext h)
  rw [norm_mul, ← Finset.mul_prod_erase Finset.univ (fun j => q j ^ m j) (Finset.mem_univ i),
    norm_mul]
  have h1 : ‖q i ^ m i‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (hq i) hi
  have h2 : ‖∏ j ∈ Finset.univ.erase i, q j ^ m j‖ ≤ 1 := by
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun j _ => norm_nonneg _) fun j _ => ?_
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hq j).le
  refine lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hc) ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) h2).trans_lt h1

theorem mvPolynomialEqOne_31 {p : ℕ} [Fact p.Prime] (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) (q : Fin 3 → PadicAlgCl p)
    (hq : ∀ i, ‖q i‖ < 1) : ‖MvPolynomial.eval q B‖ = 1 := by
  have h := mvPolynomialLtOne_22 B hB q hq
  have e : MvPolynomial.eval q B = B.coeff 0 + (MvPolynomial.eval q B - B.coeff 0) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hB0]; exact h.ne'), hB0]
  exact max_eq_left h.le

theorem mvPolynomialLeOne_62 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (i : Fin 3) :
    ∀ m, ‖(MvPolynomial.pderiv i A).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_pderiv, norm_mul]
  have h := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (m i + 1)
  push_cast at h
  exact (mul_le_of_le_one_left (norm_nonneg _) (hA _)).trans h

theorem sumIdentityEqEval {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) (P : (PadicAlgCl p)[X]) : (sumIdentity_78 l a P).eval a = E l (P.eval a) := by
  have h0 : (P.comp (X + C a)).coeff 0 = P.eval a := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    simp
  unfold sumIdentity_78
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, sub_self]
  by_cases hs : 0 ∈ (P.comp (X + C a)).support
  · rw [Finset.sum_eq_single 0 (fun n _ hn => by rw [zero_pow hn, mul_zero])
      (fun h => absurd hs h), pow_zero, mul_one, h0]
  · rw [Finset.sum_eq_zero (fun n hn => by
      rw [zero_pow (fun h => hs (h ▸ hn)), mul_zero])]
    rw [Polynomial.notMem_support_iff.mp hs] at h0
    rw [← h0]
    simp [E]

theorem mvPolynomialIdentity_436 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (q : Fin 3 → PadicAlgCl p) (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    MvPolynomial.eval q (mvPolynomialPadicAlgCl_2 l q A) = E l (MvPolynomial.eval q A) := by
  have hr : MvPolynomial.constantCoeff.comp (MvPolynomial.aeval
      (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) :
        MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p]
          MvPolynomial (Fin 3) (PadicAlgCl p)).toRingHom = MvPolynomial.eval q :=
    MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by simp)
  have h0 : (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A).coeff 0 =
      MvPolynomial.eval q A := DFunLike.congr_fun hr A
  unfold mvPolynomialPadicAlgCl_2
  rw [map_sum]
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, map_sub, MvPolynomial.eval_X,
    sub_self]
  by_cases hs : (0 : Fin 3 →₀ ℕ) ∈
      (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A).support
  · rw [Finset.sum_eq_single 0 (fun m _ hm => ?_) (fun h => absurd hs h), h0]
    · simp
    · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra h
        push Not at h
        exact hm (Finsupp.ext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]
  · rw [Finset.sum_eq_zero (fun m hm => ?_)]
    · rw [MvPolynomial.notMem_support_iff.mp hs] at h0
      rw [← h0]
      simp [E]
    · have hm0 : m ≠ 0 := fun h => hs (h ▸ hm)
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra h
        push Not at h
        exact hm0 (Finsupp.ext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]

theorem algebraMapLtOne_20 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) {f g : F} {s r : PadicAlgCl p}
    (hf : w (f - algebraMap (PadicAlgCl p) F s) < 1)
    (hg : w (g - algebraMap (PadicAlgCl p) F r) < 1) :
    w (f + g - algebraMap (PadicAlgCl p) F (s + r)) < 1 := by
  have e : f + g - algebraMap (PadicAlgCl p) F (s + r) =
      (f - algebraMap (PadicAlgCl p) F s) + (g - algebraMap (PadicAlgCl p) F r) := by
    rw [map_add]; ring
  rw [e]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt hf hg)

theorem algebraMapLtOne_31 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) {f g : F} {s r : PadicAlgCl p}
    (hf : w (f - algebraMap (PadicAlgCl p) F s) < 1)
    (hg : w (g - algebraMap (PadicAlgCl p) F r) < 1) :
    w (f - g - algebraMap (PadicAlgCl p) F (s - r)) < 1 := by
  have e : f - g - algebraMap (PadicAlgCl p) F (s - r) =
      (f - algebraMap (PadicAlgCl p) F s) - (g - algebraMap (PadicAlgCl p) F r) := by
    rw [map_sub]; ring
  rw [e]
  exact lt_of_le_of_lt (w.map_sub _ _) (max_lt hf hg)

theorem algebraMapLtOne_32 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (s : PadicAlgCl p) :
    w (algebraMap (PadicAlgCl p) F s - algebraMap (PadicAlgCl p) F s) < 1 := by
  rw [sub_self, map_zero]
  exact zero_lt_one

theorem algebraMapLtOne_19 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ)
    (hm : ∀ (f g : F) (s r : PadicAlgCl p), w (f - algebraMap (PadicAlgCl p) F s) < 1 →
      w (g - algebraMap (PadicAlgCl p) F r) < 1 →
      w (f + g - algebraMap (PadicAlgCl p) F (s + r)) < 1 ∧
        w (f * g - algebraMap (PadicAlgCl p) F (s * r)) < 1)
    (hi : ∀ (f : F) (s : PadicAlgCl p), s ≠ 0 → w (f - algebraMap (PadicAlgCl p) F s) < 1 →
      w (f⁻¹ - algebraMap (PadicAlgCl p) F s⁻¹) < 1)
    {f g : F} {s r : PadicAlgCl p} (hr : r ≠ 0)
    (hf : w (f - algebraMap (PadicAlgCl p) F s) < 1)
    (hg : w (g - algebraMap (PadicAlgCl p) F r) < 1) :
    w (f / g - algebraMap (PadicAlgCl p) F (s / r)) < 1 := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact (hm _ _ _ _ hf (hi _ _ hr hg)).2

theorem expIdentityLtPadicAlgCl {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p)
    (hl : MaxCondition_5 p l) (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η)
    (a : PadicAlgCl p) (ha : subalgebraInProof c a) :
    ∃ v : PadicAlgCl p, H.u a (expIdentity_5 l z c a - algebraMap (PadicAlgCl p) F v) < 1 ∧
      ‖v‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨-, i2Impl, i3Impl, -, -, -, mulLePow_6, -, -, -⟩ := padicAlgClBound_3 hE H hF a ha
  by_cases hc : c = 0
  · refine ⟨0, ?_, by simp⟩
    have e : expIdentity_5 l z c a = 0 := by simp [expIdentity_5, E, hc]
    rw [e, map_zero, sub_zero, map_zero]
    exact zero_lt_one
  have ha0 : a ≠ 0 := by
    rintro rfl
    rcases ha.2 with h | h
    · exact hc h
    · rw [norm_zero] at h
      exact absurd h (not_lt.mpr (norm_nonneg c))
  have hzi := i3Impl _ _ ha0 mulLePow_6
  have hcz : H.u a (algebraMap (PadicAlgCl p) F c / z -
      algebraMap (PadicAlgCl p) F (c / a)) < 1 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact (i2Impl _ _ _ _ (algebraMapLtOne_32 _ c) hzi).2
  have hEqInProof_43 : H.u a (algebraMap (PadicAlgCl p) F (E l a) / z -
      algebraMap (PadicAlgCl p) F (E l a / a)) < 1 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact (i2Impl _ _ _ _ (algebraMapLtOne_32 _ _) hzi).2
  have hinImpl := algebraMapLtOne_31 _ (algebraMapLtOne_32 (H.u a) (l c)) hEqInProof_43
  have hvImpl := algebraMapLtOne_31 _ (i2Impl _ _ _ _ hcz hinImpl).2 (algebraMapLtOne_32 (H.u a) (E l (c / a)))
  refine ⟨_, hvImpl, ?_⟩
  have hEa : E l a / a = l a := by
    unfold E
    rw [mul_comm, mul_div_assoc, div_self ha0, mul_one]
  have hca : a * (c / a) = c := by field_simp
  have e : c / a * (l c - E l a / a) - E l (c / a) =
      c / a * (l (a * (c / a)) - l a - l (c / a)) := by
    rw [hEa, hca]
    unfold E
    ring
  rw [e, norm_mul]
  have h1 : ‖c / a‖ ≤ 1 := by
    rw [norm_div]
    rcases ha.2 with h | h
    · exact absurd h hc
    · exact (div_le_one (norm_pos_iff.mpr ha0)).mpr h.le
  calc ‖c / a‖ * ‖l (a * (c / a)) - l a - l (c / a)‖ ≤ 1 * ‖(p : PadicAlgCl p)‖ :=
        mul_le_mul h1 (hl.1 a (c / a) ha0 (div_ne_zero hc ha0)) (norm_nonneg _) zero_le_one
    _ = ‖(p : PadicAlgCl p)‖ := one_mul _

theorem algebraMapLtPadicAlgCl {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p)
    (hl : MaxCondition_5 p l) (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η)
    (a : PadicAlgCl p) (ha : subalgebraInProof c a) :
    ∃ v : PadicAlgCl p, H.u a (e2 l H η Φ a - algebraMap (PadicAlgCl p) F v) < 1 ∧
      ‖v‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨-, i2Impl, i3Impl, -, -, powDivisibility, -, addBound_23, -, powBoundInProof_48⟩ := padicAlgClBound_3 hE H hF a ha
  obtain ⟨v1, h1, hv1⟩ := expIdentityLtPadicAlgCl l hl hE H hF a ha
  have hT := addBound_23 (mvPolynomialPadicAlgCl_2 l (mvPolynomialEqAeval H η a) Φ)
  rw [mvPolynomialIdentity_436] at hT
  have hX := addBound_23 (mvPolynomialPadicAlgCl_2 l (mvPolynomialEqAeval H η a) (MvPolynomial.X 2))
  rw [mvPolynomialIdentity_436, MvPolynomial.eval_X] at hX
  have hd1Impl := addBound_23 (MvPolynomial.pderiv 1 Φ)
  have hd2Impl := addBound_23 (MvPolynomial.pderiv 2 Φ)
  have honeImpl : H.u a (1 - algebraMap (PadicAlgCl p) F 1) < 1 := by
    rw [map_one, sub_self, map_zero]
    exact zero_lt_one
  have hden := algebraMapLtOne_31 _ honeImpl hd2Impl
  have hnum := algebraMapLtOne_20 _ (algebraMapLtOne_31 _ hT hX) (i2Impl _ _ _ _ hd1Impl h1).2
  have hn2 : ‖MvPolynomial.eval (mvPolynomialEqAeval H η a) (MvPolynomial.pderiv 2 Φ)‖ < 1 := by
    have h := mvPolynomialLtOne_22 _ (mvPolynomialLeOne_62 Φ hE.int 2) (mvPolynomialEqAeval H η a) powDivisibility
    have h0 : ‖(MvPolynomial.pderiv 2 Φ).coeff 0‖ < 1 := by
      rw [MvPolynomial.coeff_pderiv]
      simpa using hE.one
    have e : MvPolynomial.eval (mvPolynomialEqAeval H η a) (MvPolynomial.pderiv 2 Φ) =
        (MvPolynomial.eval (mvPolynomialEqAeval H η a) (MvPolynomial.pderiv 2 Φ) -
          (MvPolynomial.pderiv 2 Φ).coeff 0) + (MvPolynomial.pderiv 2 Φ).coeff 0 := by ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h h0)
  have hMvPolynomialIdentity_49 : ‖1 - MvPolynomial.eval (mvPolynomialEqAeval H η a) (MvPolynomial.pderiv 2 Φ)‖ = 1 := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, norm_one, norm_neg,
      max_eq_left hn2.le]
    rw [norm_one, norm_neg]
    exact hn2.ne'
  have hden0Impl : 1 - MvPolynomial.eval (mvPolynomialEqAeval H η a) (MvPolynomial.pderiv 2 Φ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hMvPolynomialIdentity_49
    exact zero_ne_one hMvPolynomialIdentity_49
  unfold e2
  refine ⟨_, algebraMapLtOne_19 _ i2Impl i3Impl hden0Impl hnum hden, ?_⟩
  rw [powBoundInProof_48, sub_self, zero_add, norm_div, hMvPolynomialIdentity_49, div_one, norm_mul]
  have hb := mvPolynomialLeOne_54 _ (mvPolynomialLeOne_62 Φ hE.int 1) (mvPolynomialEqAeval H η a)
    (fun i => (powDivisibility i).le)
  calc _ ≤ 1 * ‖(p : PadicAlgCl p)‖ := mul_le_mul hb hv1 (norm_nonneg _) zero_le_one
    _ = ‖(p : PadicAlgCl p)‖ := one_mul _

theorem derivationLtMvPolynomial_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p)
    (hl : MaxCondition_5 p l) (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η)
    (a : PadicAlgCl p) (ha : subalgebraInProof c a) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    ∃ v : PadicAlgCl p, H.u a (derivationInProof_11 l H η Φ a A - algebraMap (PadicAlgCl p) F v) < 1 ∧
      ‖v - E l (MvPolynomial.eval (mvPolynomialEqAeval H η a) A)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨-, i2Impl, -, -, -, powDivisibility, -, addBound_23, -, -⟩ := padicAlgClBound_3 hE H hF a ha
  obtain ⟨v1, h1, hv1⟩ := expIdentityLtPadicAlgCl l hl hE H hF a ha
  obtain ⟨v2, h2, hv2Impl⟩ := algebraMapLtPadicAlgCl l hl hE H hF a ha
  have hT := addBound_23 (mvPolynomialPadicAlgCl_2 l (mvPolynomialEqAeval H η a) A)
  rw [mvPolynomialIdentity_436] at hT
  have k1Impl := (i2Impl _ _ _ _ (addBound_23 (MvPolynomial.pderiv 1 A)) h1).2
  have k2Impl := (i2Impl _ _ _ _ (addBound_23 (MvPolynomial.pderiv 2 A)) h2).2
  unfold derivationInProof_11
  refine ⟨_, algebraMapLtOne_20 _ (algebraMapLtOne_20 _ hT k1Impl) k2Impl, ?_⟩
  rw [add_assoc, add_sub_cancel_left]
  have b1Impl := mvPolynomialLeOne_54 _ (mvPolynomialLeOne_62 A hA 1) (mvPolynomialEqAeval H η a)
    (fun i => (powDivisibility i).le)
  have b2Impl := mvPolynomialLeOne_54 _ (mvPolynomialLeOne_62 A hA 2) (mvPolynomialEqAeval H η a)
    (fun i => (powDivisibility i).le)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
  · exact (mul_le_mul b1Impl hv1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · exact (mul_le_mul b2Impl hv2Impl (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem mvPolynomialIdentity_356 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c)
    (hF : H.SignIdentityWittVectorCondition η) (a : PadicAlgCl p) (ha : subalgebraInProof c a) (g : F) (t : PadicAlgCl p) (ht : t ≠ 0)
    (hg : H.u a (g - algebraMap (PadicAlgCl p) F t) < 1) (R : InlCondition p) (hR : R.ValuationCondition z c η g) :
    ‖MvPolynomial.eval (mvPolynomialEqAeval H η a) R.A‖ = 1 ∧ ‖MvPolynomial.eval (mvPolynomialEqAeval H η a) R.B‖ = 1 ∧
      R.Q.eval a ≠ 0 ∧ t = MvPolynomial.eval (mvPolynomialEqAeval H η a) R.A /
        MvPolynomial.eval (mvPolynomialEqAeval H η a) R.B * (R.P.eval a / R.Q.eval a) := by
  obtain ⟨i1Impl, i2Impl, i3Impl, -, powBoundInProof_12, powDivisibility, -, addBound_23, oneBound_24, -⟩ := padicAlgClBound_3 hE H hF a ha
  have huniq : ∀ (f : F) (s r : PadicAlgCl p), H.u a (f - algebraMap (PadicAlgCl p) F s) < 1 →
      H.u a (f - algebraMap (PadicAlgCl p) F r) < 1 → s = r := by
    intro f s r hs hr
    apply powBoundInProof_12
    have e : algebraMap (PadicAlgCl p) F s - algebraMap (PadicAlgCl p) F r =
        (f - algebraMap (PadicAlgCl p) F r) - (f - algebraMap (PadicAlgCl p) F s) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hr hs)
  have hβ : ‖MvPolynomial.eval (mvPolynomialEqAeval H η a) R.B‖ = 1 :=
    mvPolynomialEqOne_31 _ hR.hCoeffLeOne hR.constantZeroImpl _ powDivisibility
  have filterInProof_54 : MvPolynomial.eval (mvPolynomialEqAeval H η a) R.B ≠ 0 := by
    intro h
    rw [h, norm_zero] at hβ
    exact zero_ne_one hβ
  have hx := algebraMapLtOne_19 _ i2Impl i3Impl filterInProof_54 (addBound_23 R.A) (addBound_23 R.B)
  have hP0 : aeval z R.P ≠ 0 := fun h => hE.free ⟨R.P, hR.P0, h⟩
  have hAevalGtElim : aeval z R.Q ≠ 0 := fun h => hE.free ⟨R.Q, hR.LatticeSubmoduleCondition, h⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_sub, Valuation.map_neg, i1Impl t ht] at hg
    exact lt_irrefl _ hg
  have heq : g * aeval z R.Q = ev z c η R.A / ev z c η R.B * aeval z R.P := by
    rw [← hR.eq, div_mul_cancel₀ _ hP0]
  have k1Impl := (i2Impl _ _ _ _ hg (oneBound_24 R.Q)).2
  have k2Impl := (i2Impl _ _ _ _ hx (oneBound_24 R.P)).2
  rw [heq] at k1Impl
  have hmainImpl := huniq _ _ _ k1Impl k2Impl
  obtain ⟨A', B', hA', hB', hB0', hy⟩ := hR.inv
  have hβ' : ‖MvPolynomial.eval (mvPolynomialEqAeval H η a) B'‖ = 1 := mvPolynomialEqOne_31 _ hB' hB0' _ powDivisibility
  have hMvPolynomialDistinct_19 : MvPolynomial.eval (mvPolynomialEqAeval H η a) B' ≠ 0 := by
    intro h
    rw [h, norm_zero] at hβ'
    exact zero_ne_one hβ'
  have hy' := algebraMapLtOne_19 _ i2Impl i3Impl hMvPolynomialDistinct_19 (addBound_23 A') (addBound_23 B')
  have hy2 : ev z c η A' / ev z c η B' = aeval z R.P / (g * aeval z R.Q) := hy.symm
  have hxy : ev z c η R.A / ev z c η R.B * (ev z c η A' / ev z c η B') = 1 := by
    rw [hy2, ← hR.eq, div_mul_div_comm,
      div_eq_one_iff_eq (mul_ne_zero hP0 (mul_ne_zero hg0 hAevalGtElim))]
    ring
  have k3 := (i2Impl _ _ _ _ hx hy').2
  rw [hxy] at k3
  have honeImpl : H.u a (1 - algebraMap (PadicAlgCl p) F 1) < 1 := by
    rw [map_one, sub_self, map_zero]
    exact zero_lt_one
  have h1 := huniq _ _ _ k3 honeImpl
  have hα1 : ‖MvPolynomial.eval (mvPolynomialEqAeval H η a) R.A‖ ≤ 1 :=
    mvPolynomialLeOne_54 _ hR.hCoeffLeOne_2 _ (fun i => (powDivisibility i).le)
  have hValuationEqLeAntisymm : ‖MvPolynomial.eval (mvPolynomialEqAeval H η a) A'‖ ≤ 1 :=
    mvPolynomialLeOne_54 _ hA' _ (fun i => (powDivisibility i).le)
  have hn := congrArg norm h1
  rw [norm_mul, norm_div, norm_div, hβ, hβ', div_one, div_one, norm_one] at hn
  have hα : ‖MvPolynomial.eval (mvPolynomialEqAeval H η a) R.A‖ = 1 := by
    refine le_antisymm hα1 ?_
    nlinarith [norm_nonneg (MvPolynomial.eval (mvPolynomialEqAeval H η a) R.A),
      norm_nonneg (MvPolynomial.eval (mvPolynomialEqAeval H η a) A')]
  have hα0 : MvPolynomial.eval (mvPolynomialEqAeval H η a) R.A ≠ 0 := by
    intro h
    rw [h, norm_zero] at hα
    exact zero_ne_one hα
  have hQa : R.Q.eval a ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmainImpl
    have hPa : R.P.eval a = 0 :=
      (mul_eq_zero.mp hmainImpl.symm).resolve_left (div_ne_zero hα0 filterInProof_54)
    obtain ⟨u, v, huv⟩ := hR.isRelPrimeBind
    have := congrArg (Polynomial.eval a) huv
    simp [Polynomial.eval_add, Polynomial.eval_mul, hPa, h] at this
  refine ⟨hα, hβ, hQa, ?_⟩
  rw [← mul_div_assoc, eq_div_iff hQa, hmainImpl]

theorem normLePadicAlgCl_11 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (hl : MaxCondition_5 p l) (α β Pa naturalInProof_63 dα hSymplecticGroupIdentity : PadicAlgCl p) (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (hQ : naturalInProof_63 ≠ 0) (hNormLePadicAlgCl_2 : ‖dα - E l α‖ ≤ ‖(p : PadicAlgCl p)‖)
    (hNormLePadicAlgCl : ‖hSymplecticGroupIdentity - E l β‖ ≤ ‖(p : PadicAlgCl p)‖) :
    ‖α / β * (E l Pa * naturalInProof_63 - Pa * E l naturalInProof_63) / naturalInProof_63 ^ 2 + Pa / naturalInProof_63 * (dα * β - α * hSymplecticGroupIdentity) / β ^ 2 -
      α / β * (Pa / naturalInProof_63) * l (α / β * (Pa / naturalInProof_63))‖ ≤
      ‖(p : PadicAlgCl p)‖ * ‖α / β * (Pa / naturalInProof_63)‖ := by
  obtain ⟨-, -, -, hm, hd, -, -⟩ := padicAlgClIdentity_9 l hl
  have filterInProof_54 : β ≠ 0 := by
    intro h
    rw [h, norm_zero] at hβ
    exact zero_ne_one hβ
  have k1Impl := hd Pa naturalInProof_63 hQ
  have k2Impl := hd α β filterInProof_54
  have k3 := hm (α / β) (Pa / naturalInProof_63)
  have hsn : ‖α / β‖ = 1 := by rw [norm_div, hα, hβ, div_one]
  set s := α / β with hs
  set r := Pa / naturalInProof_63 with hr
  have e : s * (E l Pa * naturalInProof_63 - Pa * E l naturalInProof_63) / naturalInProof_63 ^ 2 + r * (dα * β - α * hSymplecticGroupIdentity) / β ^ 2 -
      s * r * l (s * r) =
      s * ((E l Pa * naturalInProof_63 - Pa * E l naturalInProof_63) / naturalInProof_63 ^ 2 - E l r) +
        r * (((dα - E l α) * β - α * (hSymplecticGroupIdentity - E l β)) / β ^ 2) -
        r * (E l s - (E l α * β - α * E l β) / β ^ 2) -
        (E l (s * r) - s * E l r - r * E l s) := by
    simp only [E]
    ring
  have hsr : ‖s * r‖ = ‖r‖ := by rw [norm_mul, hsn, one_mul]
  rw [e, hsr]
  have hp := norm_nonneg ((p : ℕ) : PadicAlgCl p)
  refine normLeC_19 _ _ _ _ _ ?_ ?_ ?_ ?_
  · rw [norm_mul, hsn, one_mul, norm_sub_rev]
    exact k1Impl
  · have hb2 : ∀ x : PadicAlgCl p, ‖x / β ^ 2‖ = ‖x‖ := fun x => by
      rw [norm_div, norm_pow, hβ, one_pow, div_one]
    rw [norm_mul, hb2, mul_comm]
    refine mul_le_mul_of_nonneg_right ((normLeMax_24 _ _).trans (max_le ?_ ?_))
      (norm_nonneg _)
    · rw [norm_mul, hβ, mul_one]
      exact hNormLePadicAlgCl_2
    · rw [norm_mul, hα, one_mul]
      exact hNormLePadicAlgCl
  · rw [norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right (k2Impl.trans ?_) (norm_nonneg _)
    rw [hsn, mul_one]
  · refine k3.trans (le_of_eq ?_)
    rw [hsn, one_mul]

theorem matrixIdentityLtPadicAlgCl {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p) (hl : MaxCondition_5 p l)
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η) (hP : SubElimCondition z c η)
    (a : PadicAlgCl p) (ha : subalgebraInProof c a) (g : F) (t : PadicAlgCl p) (ht : t ≠ 0)
    (hg : H.u a (g - algebraMap (PadicAlgCl p) F t) < 1) :
    ∃ t' : PadicAlgCl p, H.u a (matrixIdentity_10 l H η Φ a g - algebraMap (PadicAlgCl p) F t') < 1 ∧
      ‖t' - t * l t‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖t‖ := by
  obtain ⟨-, i2Impl, i3Impl, -, powBoundInProof_12, -, -, addBound_23, oneBound_24, -⟩ := padicAlgClBound_3 hE H hF a ha
  by_cases hcst : ∃ s : PadicAlgCl p, g = algebraMap (PadicAlgCl p) F s
  · obtain ⟨s, rfl⟩ := hcst
    have hs : s = t := powBoundInProof_12 _ _ hg
    refine ⟨t * l t, ?_, by rw [sub_self, norm_zero]; positivity⟩
    rw [matrixIdentityEqAlgebraMap_3, hs, sub_self, map_zero]
    exact zero_lt_one
  have hg0 : g ≠ 0 := fun h => hcst ⟨0, by rw [h, map_zero]⟩
  have hR := valuationCondition_67 hP hg0
  obtain ⟨hα, hβ, hQa, cardLeOfAddLeRight⟩ := mvPolynomialIdentity_356 hE H hF a ha g t ht hg _ hR
  obtain ⟨dα, hNormLePadicAlgCl_2, hPadicAlgCl_49⟩ := derivationLtMvPolynomial_2 l hl hE H hF a ha _ hR.hCoeffLeOne_2
  obtain ⟨hSymplecticGroupIdentity, hNormLePadicAlgCl, hPadicAlgCl_22⟩ := derivationLtMvPolynomial_2 l hl hE H hF a ha _ hR.hCoeffLeOne
  have filterInProof_54 : MvPolynomial.eval (mvPolynomialEqAeval H η a) (comapEqValuation z c η g).B ≠ 0 := by
    intro h
    rw [h, norm_zero] at hβ
    exact zero_ne_one hβ
  have submoduleValuationSubring := addBound_23 (comapEqValuation z c η g).A
  have arithmeticConstantTuple := addBound_23 (comapEqValuation z c η g).B
  have toLocInProof_2 := oneBound_24 (comapEqValuation z c η g).P
  have powIdentity_18 := oneBound_24 (comapEqValuation z c η g).Q
  have hOneBoundIdentity_12 := oneBound_24 (sumIdentity_78 l a (comapEqValuation z c η g).P)
  have hOneBoundIdentity_13 := oneBound_24 (sumIdentity_78 l a (comapEqValuation z c η g).Q)
  rw [sumIdentityEqEval] at hOneBoundIdentity_12 hOneBoundIdentity_13
  have x1 := algebraMapLtOne_19 _ i2Impl i3Impl filterInProof_54 submoduleValuationSubring arithmeticConstantTuple
  have x2Impl := algebraMapLtOne_31 _ (i2Impl _ _ _ _ hOneBoundIdentity_12 powIdentity_18).2 (i2Impl _ _ _ _ toLocInProof_2 hOneBoundIdentity_13).2
  have xQ := (i2Impl _ _ _ _ powIdentity_18 powIdentity_18).2
  rw [← pow_two, ← pow_two] at xQ
  have powBoundInProof_8 := algebraMapLtOne_19 _ i2Impl i3Impl (pow_ne_zero 2 hQa) (i2Impl _ _ _ _ x1 x2Impl).2 xQ
  have y1Impl := algebraMapLtOne_19 _ i2Impl i3Impl hQa toLocInProof_2 powIdentity_18
  have y2 := algebraMapLtOne_31 _ (i2Impl _ _ _ _ hNormLePadicAlgCl_2 arithmeticConstantTuple).2 (i2Impl _ _ _ _ submoduleValuationSubring hNormLePadicAlgCl).2
  have ofApplyExtIffEq := (i2Impl _ _ _ _ arithmeticConstantTuple arithmeticConstantTuple).2
  rw [← pow_two, ← pow_two] at ofApplyExtIffEq
  have maxInProof := algebraMapLtOne_19 _ i2Impl i3Impl (pow_ne_zero 2 filterInProof_54) (i2Impl _ _ _ _ y1Impl y2).2 ofApplyExtIffEq
  unfold matrixIdentity_10
  rw [dite_eq_right hcst]
  refine ⟨_, algebraMapLtOne_20 _ powBoundInProof_8 maxInProof, ?_⟩
  subst cardLeOfAddLeRight
  exact normLePadicAlgCl_11 l hl _ _ _ _ _ _ hα hβ hQa hPadicAlgCl_49 hPadicAlgCl_22

end uniformPointsCard

theorem uniformPointsCard : GermCondition := by
  intro hS hW hX p _ F _ _ D l z c η Φ hl hE hDz
  obtain ⟨H, hF⟩ := hS p F D z c η Φ hE
  have hP : SubElimCondition z c η := hW p F D z c η Φ hE H hF
  have hap : ∀ a ρ, IntegralIdentityLogCondition c a ρ → IsHomogeneousSubalgebraCondition p (H.v a ρ) (uniformPointsCard.matrixIdentity_10 l H η Φ a) := by
    intro a ρ ha
    obtain ⟨δ', hLe_2, h0, hc⟩ := hX p F D l z c η Φ hl hE H hF a ρ ha
    have hd := uniformPointsCard.matrixIdentityLeMul_7 l hl hE H hF hP a ρ ha δ' hLe_2 h0 hc
    refine uniformPointsCard.sizeCarrier (H.v a ρ) _ δ' hLe_2 hd ?_
    have e : uniformPointsCard.matrixIdentity_10 l H η Φ a (p : F) - (p : F) =
        (uniformPointsCard.matrixIdentity_10 l H η Φ a (p : F) - δ' (p : F)) + (δ' (p : F) - (p : F)) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le (hd _) hLe_2.prime)
  refine ⟨⟨H, uniformPointsCard.matrixIdentity_10 l H η Φ, hap,
    fun a t => uniformPointsCard.matrixIdentityEqAlgebraMap_3 l H η Φ a t,
    fun a b ρ ha hb hab => ?_,
    fun a b g hb hg => uniformPointsCard.matrixIdentityLeOne l hE H hF hP a b g hb hg,
    fun a g ha => ⟨uniformPointsCard.matrixIdentityBound_10 l hE H hF hP a ha g,
      fun t ht hg => uniformPointsCard.matrixIdentityLtPadicAlgCl l hl hE H hF hP a ha g t ht hg⟩⟩, hF, hP⟩
  have hValuationIff : H.v a ρ = H.v b ρ := H.statement_eq_proof_type a ρ b ρ ha hb rfl hab
  have hb' := hap b ρ hb
  rw [← hValuationIff] at hb'
  exact uniformPointsCard.mulBoundInProof_513 hE H hF hP hDz a ρ ha _ _ (hap a ρ ha) hb'
    (fun t => by rw [uniformPointsCard.matrixIdentityEqAlgebraMap_3, uniformPointsCard.matrixIdentityEqAlgebraMap_3])

end Arithmetic.PadicValuationGraphs
end
end
