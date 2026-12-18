import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPR07

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module WronskianRatioBounds.MvPolynomialHaveI -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem xEqY_103 {κ : Type} [Field κ] (two : (2 : κ) = 0) {x y : κ} (e : x ^ 8 = y ^ 8) : x = y :=
  sub_eq_zero.1 (pow_eq_zero_iff (by norm_num : 8 ≠ 0) |>.1 (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, neg_zero, sub_self])) e))
theorem maxBound_29 {F : Type} [Field F] {w : Valuation F Γ} {c : Fin 4 → F} (h : ¬ FourTermEighthPowers.firstPairValuationRatio w c < 1) (i : Fin 4) :
    w (c i) ≤ max (w (c 0)) (w (c 1)) := by
  refine le_of_not_gt fun b => h ?_
  have b' := b.trans_le (leSupMemUnivLe_2 w c i)
  exact (div_lt_one₀ (zero_le.trans_lt b')).2 b'

theorem mvPolynomialHaveI_2 (p1 : binaryPolynomialBinaryPolynomial_4.colIdentityMemValuationSubring) (p2 : binaryPolynomialBinaryPolynomial_4.BinaryPolynomialImpl) (hg : binaryPolynomialBinaryPolynomial_4.ValuationCondition) : binaryPolynomialBinaryPolynomial_4.NormedFieldIsUltrametricDist_4 := by
  rintro K F _ _ _ _ _ _ D S a ζ X mvPolynomialInProof polynomialMvPolynomial h2 hζ hs - hN hd hO hk t3Impl t0 tendstoGtCoeff s0 sd ⟨w, hw, he⟩
  have : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have hPowIdentity_39 : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have toNNRealSubmodule := hs.ne 3
  have q3Impl : ∀ v : Valuation F Γ, 0 < v (a 3) := fun v => zero_lt_iff.2 (v.ne_zero_iff.2 toNNRealSubmodule)
  have cardLeM : ∀ {c : K}, ‖c‖ ≤ 1 → S.finsuppStrictBound (algebraMap K F c) ≤ 1 := fun {c} h => by
    simpa using (hN c 1).2 (by simpa using h)
  have hAlgebraMapIffNorm : ∀ {c : K}, S.finsuppStrictBound (algebraMap K F c) < 1 ↔ ‖c‖ < 1 := fun {c} => by
    rw [← not_le, ← not_le, not_iff_not]; simpa using hN 1 c
  have t1 : S.finsuppStrictBound (a 1 / a 3) = 1 := he.eq_one_iff_eq_one.2 (oneIdentity_91 hw)
  have signIdentity : ∀ c : K, ¬ S.finsuppStrictBound (a 1 / a 3 - algebraMap K F c) < 1 := fun c b => by
    have := hw.2 (Polynomial.X - Polynomial.C c)
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
    refine (he.lt_one_iff_lt_one.1 b).not_ge ?_
    rw [this]
    refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
    simp
  obtain ⟨d, hd0Impl⟩ : ∃ d, S.w d (a 1 / a 3) < 1 := by
    by_contra b
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3)⁻¹ fun d => by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_gt fun z => b ⟨d, z⟩)
    have c1 : S.finsuppStrictBound (algebraMap K F c) = 1 := by
      rw [Valuation.map_sub_swap] at hc
      rw [S.finsuppStrictBound.map_eq_of_sub_lt (by rwa [map_inv₀, t1, inv_one]), map_inv₀, t1, inv_one]
    have c0 : algebraMap K F c ≠ 0 := fun z => by simp [z] at c1
    have b0Impl := div_ne_zero (hs.ne 1) toNNRealSubmodule
    refine signIdentity c⁻¹ ?_
    rw [map_inv₀, show a 1 / a 3 - (algebraMap K F c)⁻¹ =
      -(((a 1 / a 3)⁻¹ - algebraMap K F c) * (a 1 / a 3) * (algebraMap K F c)⁻¹) by
        generalize a 1 / a 3 = t at b0Impl; field_simp; ring,
      Valuation.map_neg, map_mul, map_mul, t1, map_inv₀ S.finsuppStrictBound, c1, inv_one, mul_one, mul_one]
    exact hc
  obtain ⟨u0, primrecGtUnpair⟩ : S.w d (a 0) = S.w d (a 3) ∧ S.w d (a 2) = S.w d (a 3) := by
    have notBallCountable := (p1 K F D _ _ a _ X (oneStrictBound_2 S d normBoundInProof_5) hPowIdentity_39 hs (hO d)).1
    have wz : S.w d (algebraMap K F ζ) = 1 := (pow_eq_one_iff_of_nonneg zero_le (by norm_num : 8 ≠ 0)).1 (by
      rw [← map_pow, hPowIdentity_39, Valuation.map_neg, map_one])
    rw [map_div₀, div_lt_one₀ (q3Impl _)] at hd0Impl
    have b1Impl : S.w d (a 3) ≤ max (S.w d (a 0)) (S.w d (a 1)) := maxBound_29 (notBallCountable (0, false)) 3
    have b2Impl : S.w d (a 0) ≤ max (S.w d (a 1)) (S.w d (a 3)) := maxBound_29 (notBallCountable (1, true)) 2
    have b3Impl : S.w d (a 2) ≤ max (S.w d (a 1)) (S.w d (a 3)) := maxBound_29 (notBallCountable (1, true)) 3
    have b4Impl : S.w d (algebraMap K F ζ * a 3) ≤ max (S.w d (a 2)) (S.w d (algebraMap K F ζ * a 1)) :=
      maxBound_29 (notBallCountable (2, true)) 3
    rw [map_mul, map_mul, wz, one_mul, one_mul] at b4Impl
    rw [max_eq_right hd0Impl.le] at b2Impl b3Impl
    exact ⟨le_antisymm b2Impl ((le_max_iff.1 b1Impl).resolve_right hd0Impl.not_ge),
      le_antisymm b3Impl ((le_max_iff.1 b4Impl).resolve_right hd0Impl.not_ge)⟩
  have evalElimGt : ∀ i, S.finsuppStrictBound (a i) = S.finsuppStrictBound (a 3) := fun i => by
    fin_cases i
    · exact le_antisymm (lamLeB S d u0.le) (lamLeB S d u0.ge)
    · rwa [map_div₀, div_eq_one_iff_eq (q3Impl _).ne'] at t1
    · exact le_antisymm (lamLeB S d primrecGtUnpair.le) (lamLeB S d primrecGtUnpair.ge)
    · rfl
  have top : ∀ v : Valuation F Γ, (∀ i, v (a i) = v (a 3)) → ∀ i, v (a i) = maxCoordinateValuation v a := fun v h i => by
    obtain ⟨j, hj⟩ := existsExistsMemEqSupUniv v a
    rw [← hj, h, h j]
  have all := top _ evalElimGt
  have one : ∀ i, S.finsuppStrictBound (a i / a 3) = 1 := fun i => by rw [map_div₀, evalElimGt, div_self (q3Impl _).ne']
  have nd : ∀ i j, ‖polynomialMvPolynomial j - polynomialMvPolynomial i‖ ≤ max ‖polynomialMvPolynomial j‖ ‖polynomialMvPolynomial i‖ := fun i j => by
    rw [sub_eq_add_neg, ← norm_neg (polynomialMvPolynomial i)]; exact IsUltrametricDist.norm_add_le_max _ _
  obtain ⟨hAlgebraMapDistinct_12, factorialBound⟩ : algebraMap K F mvPolynomialInProof ≠ 0 ∧ ¬ (‖polynomialMvPolynomial 1‖ < 1 ∧ ‖polynomialMvPolynomial 2‖ < 1) := by
    obtain ⟨e, heImpl⟩ := hg K F D S (Finset.univ.image a) (by simpa using hs.ne) hd
    have cmp : ∀ {g : F}, primrecSucc (S.w e g) = 0 → S.w e g = S.finsuppStrictBound g := fun {g} h => by
      rcases eq_or_ne g 0 with rfl | g0Impl
      · simp
      · have b1Impl := (S.w e).ne_zero_iff.2 g0Impl
        have b2Impl := S.finsuppStrictBound.ne_zero_iff.2 g0Impl
        exact le_antisymm ((multiplicativeIff b1Impl b2Impl).2 (Or.inr ⟨S.size _ _, by rw [h, S.hPrimrecSuccEqZero]⟩))
          ((multiplicativeIff b2Impl b1Impl).2 (Or.inr ⟨(S.size _ _).symm, by rw [h, S.hPrimrecSuccEqZero]⟩))
    have al := top (S.w e) fun i => by rw [cmp (heImpl _ (by simp)), cmp (heImpl (a 3) (by simp)), evalElimGt]
    have b1Impl := (p2 K F D _ _ a _ X (oneStrictBound_2 S e normBoundInProof_5) hPowIdentity_39 hs (hO e) al).2.1
    rw [← hk, ← cmp (S.const e mvPolynomialInProof), pow_left_inj₀ zero_le zero_le two_ne_zero, maxWronskianRatio,
      div_eq_iff (pow_ne_zero 2 (al 3 ▸ (q3Impl _).ne'))] at b1Impl
    obtain ⟨⟨i, j⟩, -, b2Impl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun q : Fin 4 × Fin 4 => S.w e (coordinateWronskian D a q.1 q.2)
    have hAlgebraMapDistinct_12 : algebraMap K F mvPolynomialInProof ≠ 0 := fun z => by
      have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w e (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (0, 1))
      rw [b1Impl, z, map_zero, zero_mul] at this
      exact hs.atTopAlgebraMap 0 1 (by decide) ((S.w e).zero_iff.1 (le_antisymm this zero_le))
    refine ⟨hAlgebraMapDistinct_12, fun ⟨c1, c3Impl⟩ => ?_⟩
    have smImpl : ∀ i, ‖polynomialMvPolynomial i‖ < 1 := fun i => by
      fin_cases i
      · exact (congrArg norm t0).trans_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt c1 c3Impl))
      · exact c1
      · exact c3Impl
      · exact (congrArg norm t3Impl).trans_lt (by simp)
    have b3Impl := (S.w e).map_add_lt (sd e i j (al i) (al j))
      (oneStrictBound_2 S e (hAlgebraMapIffNorm.2 ((nd i j).trans_lt (max_lt (smImpl j) (smImpl i)))))
    rw [sub_add_cancel, la, map_div₀, map_div₀, map_mul, al i, al j, ← pow_two, ← b2Impl, b1Impl,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (al 3 ▸ (q3Impl _).ne')), div_self ((S.w e).ne_zero_iff.2 hAlgebraMapDistinct_12)] at b3Impl
    exact b3Impl.false
  have powBoundInProof_181 : ∀ i j, S.finsuppStrictBound (la D a i j / algebraMap K F mvPolynomialInProof) ≤ 1 := fun i j => by
    have := S.finsuppStrictBound.map_add_le (s0 i j (all i) (all j)).le (cardLeM ((nd i j).trans (max_le (tendstoGtCoeff j) (tendstoGtCoeff i))))
    rwa [sub_add_cancel] at this
  let ρ := IsLocalRing.residue S.finsuppStrictBound.valuationSubring
  have hz : ∀ y : S.finsuppStrictBound.valuationSubring, ρ y = 0 ↔ S.finsuppStrictBound y < 1 := fun y => by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  have two : (2 : IsLocalRing.ResidueField S.finsuppStrictBound.valuationSubring) = 0 := (map_ofNat ρ 2).symm.trans ((hz 2).2 normBoundInProof_5)
  let Y : Fin 4 → S.finsuppStrictBound.valuationSubring := fun i => ⟨a i / a 3, (one i).le⟩
  let L : Fin 4 → S.finsuppStrictBound.valuationSubring := fun i => ⟨la D a 3 i / algebraMap K F mvPolynomialInProof, powBoundInProof_181 3 i⟩
  let Θ : Fin 4 → S.finsuppStrictBound.valuationSubring := fun i => ⟨algebraMap K F (polynomialMvPolynomial i), cardLeM (tendstoGtCoeff i)⟩
  have r1 : ∀ i, ρ (L i) = ρ (Θ i) := fun i => by
    have := s0 3 i (all 3) (all i)
    rw [t3Impl, sub_zero] at this
    exact sub_eq_zero.1 ((map_sub ρ _ _).symm.trans ((hz _).2 this))
  have r2 := congrArg ρ (show Θ 0 = Θ 1 + Θ 2 from Subtype.ext ((congrArg (algebraMap K F) t0).trans
    (map_add (algebraMap K F) _ _)))
  have addBound := congrArg ρ (show Y 0 ^ 8 + 1 = Y 1 ^ 8 + Y 2 ^ 8 from Subtype.ext (by
    show (a 0 / a 3) ^ 8 + 1 = (a 1 / a 3) ^ 8 + (a 2 / a 3) ^ 8
    field_simp
    exact hs.eq))
  have zMod_4 := congrArg ρ (show Y 0 ^ 8 * L 0 = Y 1 ^ 8 * L 1 + Y 2 ^ 8 * L 2 from Subtype.ext (by
    show (a 0 / a 3) ^ 8 * (la D a 3 0 / _) = (a 1 / a 3) ^ 8 * (la D a 3 1 / _) + (a 2 / a 3) ^ 8 * (la D a 3 2 / _)
    have h := congrArg D hs.eq
    have := hs.ne 0; have := hs.ne 1; have := hs.ne 2
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one] at h
    simp only [la, coordinateWronskian]
    field_simp
    linear_combination (a 3 / 8) * h - D (a 3) * hs.eq))
  simp only [map_add, map_mul, map_pow, map_one] at r2 addBound zMod_4
  rw [r1, r1, r1, r2] at zMod_4
  have hboundaryEq : ρ (Θ 1) * (ρ (Y 0) - ρ (Y 1)) ^ 8 = ρ (Θ 2) * (1 + ρ (Y 1)) ^ 8 := by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, neg_zero, sub_self])) zMod_4 + ρ (Θ 2) * addBound
  have hideal : ρ (Y 2) - 1 = ρ (Y 0) - ρ (Y 1) := xEqY_103 two (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, neg_zero, sub_self])) addBound)
  have baseInProof_2 : ρ (Θ 1) ≠ 0 := fun z => by
    rw [z, zero_mul] at hboundaryEq
    rcases mul_eq_zero.1 hboundaryEq.symm with b | b
    · exact factorialBound ⟨hAlgebraMapIffNorm.1 ((hz _).1 z), hAlgebraMapIffNorm.1 ((hz _).1 b)⟩
    · refine signIdentity 1 ?_
      rw [map_one]
      exact (hz (Y 1 - 1)).1 (by
        rw [map_sub, map_one]; linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, neg_zero])) (pow_eq_zero_iff (by norm_num : 8 ≠ 0) |>.1 b))
  have n1 : ‖polynomialMvPolynomial 1‖ = 1 := le_antisymm (tendstoGtCoeff 1) (le_of_not_gt fun b => baseInProof_2 ((hz _).2 (hAlgebraMapIffNorm.2 b)))
  have w1Impl : S.finsuppStrictBound (algebraMap K F (polynomialMvPolynomial 1)) = 1 := le_antisymm (cardLeM n1.le) (le_of_not_gt fun b => (hAlgebraMapIffNorm.1 b).ne n1)
  have h10Impl : polynomialMvPolynomial 1 ≠ 0 := fun z => by simp [z] at n1
  have h1Impl : algebraMap K F (polynomialMvPolynomial 1) ≠ 0 := (map_ne_zero _).2 h10Impl
  refine ⟨n1, all, fun i j => ?_, ?_, fun v hvImpl => ?_⟩
  · have := hs.ne i; have := hs.ne j
    rw [show coordinateWronskian D a i j / a 3 ^ 2 = la D a i j / algebraMap K F mvPolynomialInProof * (a i / a 3) * (a j / a 3) * algebraMap K F mvPolynomialInProof by
      rw [la]; field_simp, map_mul, map_mul, map_mul, one, one, mul_one, mul_one, map_mul, map_mul, w1Impl, mul_one]
    exact mul_le_of_le_one_left' (powBoundInProof_181 i j)
  · have b := s0 2 0 (all 2) (all 0)
    have := hs.ne 0; have := hs.ne 2
    rw [t0, add_sub_cancel_right] at b
    rw [show coordinateWronskian D a 2 0 / (a 3 ^ 2 * algebraMap K F (mvPolynomialInProof * polynomialMvPolynomial 1)) - a 0 / a 3 * (a 2 / a 3) =
      (la D a 2 0 / algebraMap K F mvPolynomialInProof - algebraMap K F (polynomialMvPolynomial 1)) * (a 0 / a 3) * (a 2 / a 3) / algebraMap K F (polynomialMvPolynomial 1) by
        rw [la, map_mul]; field_simp, map_div₀, map_mul, map_mul, one, one, w1Impl, mul_one, mul_one, div_one]
    exact b
  · have v1 : ‖v‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) (by norm_num : 8 ≠ 0)).1 (by
      rw [← norm_pow, hvImpl, norm_div, n1, div_one]; exact tendstoGtCoeff 2)
    let V : S.finsuppStrictBound.valuationSubring := ⟨algebraMap K F v, cardLeM v1⟩
    have baseInProof_4 := congrArg ρ (show V ^ 8 * Θ 1 = Θ 2 from Subtype.ext (by
      show algebraMap K F v ^ 8 * algebraMap K F (polynomialMvPolynomial 1) = algebraMap K F (polynomialMvPolynomial 2)
      rw [← map_pow, ← map_mul, hvImpl, div_mul_cancel₀ _ h10Impl]))
    rw [map_mul, map_pow] at baseInProof_4
    have hENNRealIdentity_3 : ρ (Y 0) - ρ (Y 1) = ρ V * (1 + ρ (Y 1)) :=
      xEqY_103 two (mul_left_cancel₀ baseInProof_2 (by rw [hboundaryEq, ← baseInProof_4]; ring))
    have no : ∀ i, S.w d (a i) = S.w d (a 3) → ρ (Y i) - ρ (Y 1) ≠ 0 := fun i h z => by
      have b : S.finsuppStrictBound (a i / a 3 - a 1 / a 3) < 1 := (hz (Y i - Y 1)).1 ((map_sub ρ _ _).trans z)
      have := (S.w d).map_add_lt (oneStrictBound_2 S d b) hd0Impl
      rw [sub_add_cancel, map_div₀, h, div_self (q3Impl _).ne'] at this
      exact this.false
    refine ⟨le_antisymm v1 (le_of_not_gt fun b => no 0 u0 (by rw [hENNRealIdentity_3, (hz V).2 (hAlgebraMapIffNorm.2 b), zero_mul])),
      le_antisymm ?_ (le_of_not_gt fun b => no 2 primrecGtUnpair ?_), (hz (Y 2 - 1 - V * (1 + Y 1))).1 ?_,
      (hz (Y 0 - Y 1 - V * (1 + Y 1))).1 ?_⟩
    · rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le v1 (by simp))
    · have b' := hAlgebraMapIffNorm.2 b
      rw [map_sub, map_one] at b'
      have := (hz (V - 1)).2 b'
      rw [map_sub, map_one] at this
      linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two])) hideal + hENNRealIdentity_3 + (1 + ρ (Y 1)) * this
    · simp only [map_add, map_sub, map_mul, map_one]
      linear_combination hideal + hENNRealIdentity_3
    · simp only [map_add, map_sub, map_mul, map_one]
      linear_combination hENNRealIdentity_3

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicOcticApproximation.NonnegativeLtOne -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.RealDepData
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
  (C : RealDepData K t) {k : ℕ} {f f' f'' g : subringInProof_32 K t}
include C
theorem nonnegativeLtOne_2 (hf : subgroupEquiv k f) (h : ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v f ≠ 0) (hg : subgroupEquiv k g) : ∃ c, addSubgroupLam c ∧ pairedWronskianRatio c ≤ pairedWronskianRatio g ∧
    ∀ π s d, addSubgroupLam π → π ≠ 0 → g - c * f = π * s → addSubgroupLam d → pairedWronskianRatio (s - d * f) < 1 → pairedWronskianRatio s < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  obtain ⟨c, hc, ho⟩ := opt C.h2 C.spec R (fun _ : Fin 1 => f) (fun _ => hf) R.root (fun a _ e i => by
    rw [Fin.sum_univ_one] at e
    rw [Subsingleton.elim i 0]; exact (mul_eq_zero.1 e).resolve_right (h R _)) hg
  exact ⟨c 0, (hc 0).1, (hc 0).2, fun π s d a1 a2 a3 a4Impl ackBound_2 => ho π s (fun _ => d) a1 a2
    (by rwa [Fin.sum_univ_one]) (fun _ => a4Impl) (by rwa [Fin.sum_univ_one])⟩
theorem nonnegativeStrictBound_3 (hf : subgroupEquiv k f) (hf' : subgroupEquiv k f') (h : ∀ (R : KillingFormToSubmoduleCondition K t) v, ∀ a ∈ (R.G v).C, ∀ b ∈ (R.G v).C,
    a * R.ρ v f + b * R.ρ v f' = 0 → a = 0 ∧ b = 0) (hg : subgroupEquiv k g) : ∃ c c', addSubgroupLam c ∧ addSubgroupLam c' ∧ pairedWronskianRatio c ≤ pairedWronskianRatio g ∧ pairedWronskianRatio c' ≤ pairedWronskianRatio g ∧
    ∀ π s d d', addSubgroupLam π → π ≠ 0 → g - (c * f + c' * f') = π * s → addSubgroupLam d → addSubgroupLam d' → pairedWronskianRatio (s - (d * f + d' * f')) < 1 →
      pairedWronskianRatio s < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  obtain ⟨c, hc, ho⟩ := opt C.h2 C.spec R ![f, f'] (Fin.forall_fin_two.2 ⟨hf, hf'⟩) R.root (fun a m e => by
    rw [Fin.sum_univ_two] at e
    exact Fin.forall_fin_two.2 (h R _ _ (m 0) _ (m 1) e)) hg
  exact ⟨c 0, c 1, (hc 0).1, (hc 1).1, (hc 0).2, (hc 1).2, fun π s d d' a1 a2 a3 a4Impl ackBound_2 ackBound_3 => ho π s ![d, d'] a1 a2
    (by rw [Fin.sum_univ_two]; exact a3) (Fin.forall_fin_two.2 ⟨a4Impl, ackBound_2⟩) (by rw [Fin.sum_univ_two]; exact ackBound_3)⟩
theorem nonnegativeLtOne_3 (hf : subgroupEquiv k f) (hf' : subgroupEquiv k f') (hf'' : subgroupEquiv k f'') (h : ∀ (R : KillingFormToSubmoduleCondition K t) v, ∀ a ∈ (R.G v).C,
    ∀ b ∈ (R.G v).C, ∀ c ∈ (R.G v).C, a * R.ρ v f + b * R.ρ v f' + c * R.ρ v f'' = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (hg : subgroupEquiv k g) : ∃ c c' c'', addSubgroupLam c ∧ addSubgroupLam c' ∧ addSubgroupLam c'' ∧ pairedWronskianRatio c ≤ pairedWronskianRatio g ∧ pairedWronskianRatio c' ≤ pairedWronskianRatio g ∧ pairedWronskianRatio c'' ≤ pairedWronskianRatio g ∧
    ∀ π s d d' d'', addSubgroupLam π → π ≠ 0 → g - (c * f + c' * f' + c'' * f'') = π * s → addSubgroupLam d → addSubgroupLam d' → addSubgroupLam d'' →
      pairedWronskianRatio (s - (d * f + d' * f' + d'' * f'')) < 1 → pairedWronskianRatio s < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  have three : ∀ {P : Fin 3 → Prop}, P 0 ∧ P 1 ∧ P 2 → ∀ i, P i := fun ⟨a, b, c⟩ i => by
    fin_cases i
    exacts [a, b, c]
  obtain ⟨c, hc, ho⟩ := opt C.h2 C.spec R ![f, f', f''] (three ⟨hf, hf', hf''⟩) R.root (fun a m e => by
    rw [Fin.sum_univ_three] at e
    exact three (h R _ _ (m 0) _ (m 1) _ (m 2) e)) hg
  exact ⟨c 0, c 1, c 2, (hc 0).1, (hc 1).1, (hc 2).1, (hc 0).2, (hc 1).2, (hc 2).2,
    fun π s d d' d'' a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 => ho π s ![d, d', d''] a1 a2 (by rw [Fin.sum_univ_three]; exact a3)
      (three ⟨a4Impl, ackBound_2, ackBound_3⟩) (by rw [Fin.sum_univ_three]; exact a7)⟩
end Arithmetic.TwoAdicEighthPowers.RealDepData
end
end

/- Source module WronskianRatioBounds.MvPolynomialHaveI3 -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem eqOrNeNeZeroIffEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (e : S.Dir)
    {g : F} (h : primrecSucc (S.w e g) = 0) : S.w e g = S.finsuppStrictBound g := by
  rcases eq_or_ne g 0 with rfl | g0Impl
  · simp
  · have b1Impl := (S.w e).ne_zero_iff.2 g0Impl
    have b2Impl := S.finsuppStrictBound.ne_zero_iff.2 g0Impl
    exact le_antisymm ((multiplicativeIff b1Impl b2Impl).2 (Or.inr ⟨S.size _ _, by rw [h, S.hPrimrecSuccEqZero]⟩))
      ((multiplicativeIff b2Impl b1Impl).2 (Or.inr ⟨(S.size _ _).symm, by rw [h, S.hPrimrecSuccEqZero]⟩))

theorem valuationCondition_19 : binaryPolynomialBinaryPolynomial_4.ValuationCondition := by
  rintro K F _ _ _ _ _ D S G EvalEvalCondition ⟨d0⟩
  by_contra h
  have supportLeLog : ∀ d, ∃ g ∈ G, primrecSucc (S.w d g) ≠ 0 := fun d => by_contra fun b =>
    h ⟨d, fun g hg => by_contra fun z => b ⟨g, hg, z⟩⟩
  have : Finite S.Dir := Set.finite_univ_iff.1 ((G.finite_toSet.biUnion fun g _ => S.fin g).subset fun d _ => by
    obtain ⟨g, hg, b⟩ := supportLeLog d
    exact Set.mem_biUnion hg b)
  let := Fintype.ofFinite S.Dir
  have cc : ∀ d (c : K), S.w d (algebraMap K F c) = S.finsuppStrictBound (algebraMap K F c) := fun d c => eqOrNeNeZeroIffEq S d (S.const d c)
  have notBallCountable : ∀ f, S.finsuppStrictBound f = 1 → S.w d0 f ≠ 1 → ∃ d, 1 < S.w d f := fun f f1 f2 => by_contra fun b => by
    obtain ⟨c, hc⟩ := S.regular f fun d => le_of_not_gt fun z => b ⟨d, z⟩
    have c1 : S.w d0 (algebraMap K F c) = 1 := by
      rw [cc, ← f1]; exact S.finsuppStrictBound.map_eq_of_sub_lt (by rwa [Valuation.map_sub_swap, f1])
    exact f2 (((S.w d0).map_eq_of_sub_lt ((oneStrictBound_2 S d0 hc).trans_eq c1.symm)).trans c1)
  obtain ⟨r, r1, r2⟩ : ∃ r, S.finsuppStrictBound r = 1 ∧ S.w d0 r ≠ 1 := by
    obtain ⟨g, hg, b⟩ := supportLeLog d0
    obtain ⟨c, hc⟩ := S.scale g
    have c0 : S.finsuppStrictBound (algebraMap K F c) ≠ 0 := hc ▸ S.finsuppStrictBound.ne_zero_iff.2 fun z => EvalEvalCondition (z ▸ hg)
    refine ⟨g / algebraMap K F c, by rw [map_div₀, hc, div_self c0], fun z => b ?_⟩
    rw [map_div₀, div_eq_one_iff_eq ((cc d0 c).trans_ne c0)] at z
    rw [z, S.const]
  obtain ⟨d1, h1⟩ := notBallCountable r r1 r2
  obtain ⟨d2, h2⟩ := notBallCountable r⁻¹ (by rw [map_inv₀, r1, inv_one]) (by rw [map_inv₀]; exact fun z => r2 (inv_eq_one.1 z))
  rw [map_inv₀] at h2
  replace h2 : S.w d2 r ≤ 1 := le_of_not_gt fun z => h2.not_ge (inv_le_one_of_one_le₀ z.le)
  obtain ⟨c, c1, c3Impl⟩ : ∃ c : S.Dir → K, (∀ d e, S.w e (algebraMap K F (c d)) ≤ 1) ∧
      ∀ d, S.w d r ≤ 1 → S.w d (r - algebraMap K F (c d)) < 1 := by
    have : ∀ d, ∃ c : K, S.finsuppStrictBound (algebraMap K F c) ≤ 1 ∧ (S.w d r ≤ 1 → S.w d (r - algebraMap K F c) < 1) := fun d => by
      by_cases b : S.w d r ≤ 1
      · obtain ⟨c, hc⟩ := S.value d r b
        refine ⟨c, ?_, fun _ => hc⟩
        have := (S.w d).map_sub_le b hc.le
        rwa [sub_sub_cancel, cc] at this
      · exact ⟨0, by simp, fun z => (b z).elim⟩
    choose c a1 a2 using this
    exact ⟨c, fun d e => (cc e _).trans_le (a1 d), a2⟩
  obtain ⟨P, lo, hi⟩ : ∃ P, (∀ d, S.w d r ≤ 1 → S.w d P < 1) ∧ ∀ d, 1 < S.w d r → 1 < S.w d P := by
    refine ⟨∏ e, (r - algebraMap K F (c e)), fun d b => ?_, fun d b => ?_⟩ <;>
      rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ d)]
    · exact mul_lt_one_of_lt_of_le (c3Impl d b) (Finset.prod_le_one fun e _ => (S.w d).map_sub_le b (c1 e d))
    · have : ∀ e, 1 < S.w d (r - algebraMap K F (c e)) := fun e =>
        b.trans_eq ((S.w d).map_sub_eq_of_lt_left ((c1 e d).trans_lt b)).symm
      exact (this d).trans_le (le_mul_of_one_le_right' (Finset.one_le_prod fun e _ => (this e).le))
  have lo' : ∀ d, S.w d r ≤ 1 → S.w d (1 + P)⁻¹ = 1 := fun d b => by
    rw [map_inv₀, (S.w d).map_one_add_of_lt (lo d b), inv_one]
  have hi' : ∀ d, 1 < S.w d r → S.w d (1 + P)⁻¹ < 1 := fun d b => by
    rw [map_inv₀, (S.w d).map_add_eq_of_lt_right ((map_one _).trans_lt (hi d b))]
    exact inv_lt_one_of_one_lt₀ (hi d b)
  obtain ⟨k, hk⟩ := S.regular (1 + P)⁻¹ fun d => (le_or_gt (S.w d r) 1).elim (fun b => (lo' d b).le) fun b => (hi' d b).le
  have b1Impl := (S.w d1).map_sub_lt (hi' d1 h1) (oneStrictBound_2 S d1 hk)
  rw [sub_sub_cancel, cc, ← cc d2] at b1Impl
  have b2Impl := (S.w d2).map_add_lt (oneStrictBound_2 S d2 hk) b1Impl
  rw [sub_add_cancel, lo' d2 h2] at b2Impl
  exact b2Impl.false

theorem maxIdentity_51 {F : Type} [Field F] {w : Valuation F Γ} {a : Fin 4 → F} {ζ : F} (hPowIdentity_39 : ζ ^ 8 = -1)
    (notBallCountable : ∀ q, ¬ FourTermEighthPowers.firstPairValuationRatio w (FourTermEighthPowers.subMemSubmodule a ζ q) < 1) (i j : Fin 4) (h : i ≠ j) : max (w (a i)) (w (a j)) = maxCoordinateValuation w a := by
  have wz : ∀ x, w (ζ * x) = w x := fun x => by
    rw [map_mul, (pow_eq_one_iff_of_nonneg zero_le (by norm_num : 8 ≠ 0)).1 (show w ζ ^ 8 = 1 by
      rw [← map_pow, hPowIdentity_39, Valuation.map_neg, map_one]), one_mul]
  have key : ∀ i j, (∀ k, w (a k) ≤ max (w (a i)) (w (a j))) → max (w (a i)) (w (a j)) = maxCoordinateValuation w a ∧
      max (w (a j)) (w (a i)) = maxCoordinateValuation w a := fun i j b => by
    obtain ⟨k, hk⟩ := existsExistsMemEqSupUniv w a
    have := le_antisymm (max_le (leSupMemUnivLe_2 w a i) (leSupMemUnivLe_2 w a j)) (hk ▸ b k)
    exact ⟨this, (max_comm _ _).trans this⟩
  have four : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i, P i := fun a b c d i => by
    fin_cases i
    exacts [a, b, c, d]
  have g := fun q => maxBound_29 (notBallCountable q)
  have hInlIdentity_16 := key 0 1 (g (0, false))
  have hIsAlgebraicIdentity_3 := key 2 3 (four (g (0, true) 2) (g (0, true) 3) (g (0, true) 0) (g (0, true) 1))
  have hIsAlgebraicIdentity_6 := key 0 2 (four (g (1, false) 0) (g (1, false) 2) (g (1, false) 1) (g (1, false) 3))
  have hFinrankIdentity_10 := key 1 3 (four (g (1, true) 2) (g (1, true) 0) (g (1, true) 3) (g (1, true) 1))
  have b1Impl : w (ζ * a 1) ≤ max (w (a 0)) (w (ζ * a 3)) := g (2, false) 3
  have b2Impl : w (a 2) ≤ max (w (a 0)) (w (ζ * a 3)) := g (2, false) 2
  have b3Impl : w (a 0) ≤ max (w (a 2)) (w (ζ * a 1)) := g (2, true) 2
  have b4Impl : w (ζ * a 3) ≤ max (w (a 2)) (w (ζ * a 1)) := g (2, true) 3
  simp only [wz] at b1Impl b2Impl b3Impl b4Impl
  have hKeyIdentity_4 := key 0 3 (four (le_max_left _ _) b1Impl b2Impl (le_max_right _ _))
  have k21 := key 2 1 (four b3Impl (le_max_right _ _) (le_max_left _ _) b4Impl)
  revert i j
  exact four (four (fun h => (h rfl).elim) (fun _ => hInlIdentity_16.1) (fun _ => hIsAlgebraicIdentity_6.1) fun _ => hKeyIdentity_4.1)
    (four (fun _ => hInlIdentity_16.2) (fun h => (h rfl).elim) (fun _ => k21.2) fun _ => hFinrankIdentity_10.1)
    (four (fun _ => hIsAlgebraicIdentity_6.2) (fun _ => k21.1) (fun h => (h rfl).elim) fun _ => hIsAlgebraicIdentity_3.1)
    (four (fun _ => hKeyIdentity_4.2) (fun _ => hFinrankIdentity_10.2) (fun _ => hIsAlgebraicIdentity_3.2) fun h => (h rfl).elim)

theorem mvPolynomialHaveI (p1 : binaryPolynomialBinaryPolynomial_4.colIdentityMemValuationSubring) (p2 : binaryPolynomialBinaryPolynomial_4.BinaryPolynomialImpl) : binaryPolynomialBinaryPolynomial_4.NormedFieldIsUltrametricDist_3 := by
  rintro K F _ _ _ _ _ _ D S a ζ X mvPolynomialInProof h2 hζ hs - hN hd hO hk
  have : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have hPowIdentity_39 : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  rcases eq_or_ne (algebraMap K F mvPolynomialInProof) 0 with hAlgebraMapDistinct_12 | hAlgebraMapDistinct_12
  · exact ⟨0, rfl, by simp, by simp, fun i j _ _ => by simp [hAlgebraMapDistinct_12], fun d i j _ _ => by simp [hAlgebraMapDistinct_12]⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin 4 → F, ∀ i j, la D a i j / algebraMap K F mvPolynomialInProof = θ j - θ i :=
    ⟨fun i => D (a i) / (a i * algebraMap K F mvPolynomialInProof), fun i j => by
      have := hs.ne i; have := hs.ne j
      rw [la, coordinateWronskian]; field_simp⟩
  have up : ∀ d i, S.w d (a i) = maxCoordinateValuation (S.w d) a → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := fun d i h => by
    obtain ⟨k, hk⟩ := existsExistsMemEqSupUniv S.finsuppStrictBound a
    exact le_antisymm (leSupMemUnivLe_2 _ _ _) (hk ▸ lamLeB S d (h ▸ leSupMemUnivLe_2 _ _ _))
  have P := fun d => p1 K F D _ _ a _ X (oneStrictBound_2 S d normBoundInProof_5) hPowIdentity_39 hs (hO d)
  have hValuePos_12 : ∀ d m, S.w d (a m) ≠ maxCoordinateValuation (S.w d) a → ∀ i, i ≠ m → S.w d (a i) = maxCoordinateValuation (S.w d) a := fun d m h i hi => by
    have := maxIdentity_51 hPowIdentity_39 (P d).1 i m hi
    rcases max_choice (S.w d (a i)) (S.w d (a m)) with b | b
    · exact b.symm.trans this
    · exact (h (b.symm.trans this)).elim
  have le : ∀ d i j, S.w d (a i) = maxCoordinateValuation (S.w d) a → S.w d (a j) = maxCoordinateValuation (S.w d) a → S.w d (θ j - θ i) ≤ 1 :=
    fun d i j hi hj => by
      have b := (P d).2
      rw [← hk, ← eqOrNeNeZeroIffEq S d (S.const d mvPolynomialInProof), pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero] at b
      rw [← hθ, map_div₀, div_le_one₀ (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 hAlgebraMapDistinct_12)), la, map_div₀, map_mul, hi, hj,
        ← pow_two]
      refine le_trans ?_ b
      rw [maxWronskianRatio, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (i, j))) le_rfl
  have reg : ∀ f, (∀ d, S.w d f ≤ 1) → ∃ c : K, ‖c‖ ≤ 1 ∧ S.finsuppStrictBound (f - algebraMap K F c) < 1 := fun f h => by
    obtain ⟨c, hc⟩ := S.regular f h
    obtain ⟨d⟩ := hd
    have := S.finsuppStrictBound.map_sub_le ((lamLeB S (h := 1) d ((h d).trans (map_one _).ge)).trans (map_one _).le) hc.le
    rw [sub_sub_cancel] at this
    exact ⟨c, by simpa using (hN c 1).1 (by simpa using this), hc⟩
  have fin : ∀ (b : Fin 4) (x y : K), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → (∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (θ i - θ b - algebraMap K F (![x + y, x, y, 0] i - ![x + y, x, y, 0] b)) < 1) →
      ∃ polynomialMvPolynomial : Fin 4 → K, polynomialMvPolynomial 3 = 0 ∧ polynomialMvPolynomial 0 = polynomialMvPolynomial 1 + polynomialMvPolynomial 2 ∧ (∀ i, ‖polynomialMvPolynomial i‖ ≤ 1) ∧ AlgebraMapMvPolynomialCondition D a mvPolynomialInProof polynomialMvPolynomial S.finsuppStrictBound ∧
        ∀ d, AlgebraMapMvPolynomialCondition D a mvPolynomialInProof polynomialMvPolynomial (S.w d) := fun b x y hx hy h => by
    have s0 : AlgebraMapMvPolynomialCondition D a mvPolynomialInProof ![x + y, x, y, 0] S.finsuppStrictBound := fun i j hi hj => by
      rw [hθ]
      convert S.finsuppStrictBound.map_sub_lt (h j hj) (h i hi) using 2
      simp only [map_sub]; ring
    refine ⟨_, rfl, rfl, fun i => ?_, s0, fun d i j hi hj => oneStrictBound_2 S d (s0 i j (up d i hi) (up d j hj))⟩
    fin_cases i
    exacts [(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy), hx, hy, norm_zero.trans_le zero_le_one]
  have submatrixIdentity_3 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ 1 := fun hx hy => by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
  have coeffIffRange : ∀ m, S.finsuppStrictBound (a m) ≠ maxCoordinateValuation S.finsuppStrictBound a → ∀ i j, i ≠ m → j ≠ m →
      ∃ c : K, ‖c‖ ≤ 1 ∧ S.finsuppStrictBound (θ j - θ i - algebraMap K F c) < 1 := fun m h i j hi hj =>
    reg _ fun d => le d i j (hValuePos_12 d m (fun z => h (up d m z)) i hi) (hValuePos_12 d m (fun z => h (up d m z)) j hj)
  have four : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i, P i := fun a b c d i => by
    fin_cases i
    exacts [a, b, c, d]
  by_cases h0 : S.finsuppStrictBound (a 0) = maxCoordinateValuation S.finsuppStrictBound a
  swap
  · obtain ⟨x, hx, e1⟩ := coeffIffRange 0 h0 3 1 (by decide) (by decide)
    obtain ⟨y, hy, e2⟩ := coeffIffRange 0 h0 3 2 (by decide) (by decide)
    exact fin 3 x y hx hy (four (fun z => (h0 z).elim) (fun _ => by simpa using e1) (fun _ => by simpa using e2)
      fun _ => by simp)
  by_cases h1 : S.finsuppStrictBound (a 1) = maxCoordinateValuation S.finsuppStrictBound a
  swap
  · obtain ⟨x, hx, e1⟩ := coeffIffRange 1 h1 3 0 (by decide) (by decide)
    obtain ⟨y, hy, e2⟩ := coeffIffRange 1 h1 3 2 (by decide) (by decide)
    exact fin 3 (x - y) y (submatrixIdentity_3 hx hy) hy (four (fun _ => by simpa using e1) (fun z => (h1 z).elim)
      (fun _ => by simpa using e2) fun _ => by simp)
  by_cases h2' : S.finsuppStrictBound (a 2) = maxCoordinateValuation S.finsuppStrictBound a
  swap
  · obtain ⟨x, hx, e1⟩ := coeffIffRange 2 h2' 3 0 (by decide) (by decide)
    obtain ⟨y, hy, e2⟩ := coeffIffRange 2 h2' 3 1 (by decide) (by decide)
    exact fin 3 y (x - y) hy (submatrixIdentity_3 hx hy) (four (fun _ => by simpa using e1) (fun _ => by simpa using e2)
      (fun z => (h2' z).elim) fun _ => by simp)
  by_cases h3 : S.finsuppStrictBound (a 3) = maxCoordinateValuation S.finsuppStrictBound a
  swap
  · obtain ⟨x, hx, e1⟩ := coeffIffRange 3 h3 0 2 (by decide) (by decide)
    obtain ⟨y, hy, e2⟩ := coeffIffRange 3 h3 0 1 (by decide) (by decide)
    refine fin 0 (-x) (-y) (by rwa [norm_neg]) (by rwa [norm_neg]) (four (fun _ => by simp) (fun _ => ?_) (fun _ => ?_)
      fun z => (h3 z).elim)
    · exact (congrArg (fun c => S.finsuppStrictBound (θ 1 - θ 0 - algebraMap K F c)) (show -x - (-x + -y) = y by ring)).trans_lt e2
    · exact (congrArg (fun c => S.finsuppStrictBound (θ 2 - θ 0 - algebraMap K F c)) (show -y - (-x + -y) = x by ring)).trans_lt e1
  have ga : S.finsuppStrictBound (θ 1 - θ 0 + (θ 3 - θ 2)) < 1 := by
    obtain ⟨e, he⟩ := valuationCondition_19 K F D S (Finset.univ.image a) (by simpa using hs.ne) hd
    have al : ∀ i, S.w e (a i) = maxCoordinateValuation (S.w e) a := fun i => by
      obtain ⟨k, hk⟩ := existsExistsMemEqSupUniv (S.w e) a
      rw [← hk, eqOrNeNeZeroIffEq S e (he (a i) (by simp)), eqOrNeNeZeroIffEq S e (he (a k) (by simp)),
        four (P := fun i => S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a) h0 h1 h2' h3 i,
        four (P := fun i => S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a) h0 h1 h2' h3 k]
    have b := (p2 K F D _ _ a _ X (oneStrictBound_2 S e normBoundInProof_5) hPowIdentity_39 hs (hO e) al).2.2
    rw [← hk, ← eqOrNeNeZeroIffEq S e (S.const e mvPolynomialInProof), ← map_pow, ← map_mul] at b
    replace b := lamLeB S e b
    have q := zero_lt_iff.2 (S.finsuppStrictBound.ne_zero_iff.2 (pow_ne_zero 2 hAlgebraMapDistinct_12))
    rw [map_mul, ← div_le_iff₀ q, ← map_div₀, ← div_pow, add_div, hθ, hθ, map_pow] at b
    exact (pow_lt_one_iff_of_nonneg zero_le two_ne_zero).1 (b.trans_lt normBoundInProof_5)
  have both : ∀ d, S.w d (θ 1 - θ 3) ≤ 1 ∧ S.w d (θ 2 - θ 3) ≤ 1 := fun d => by
    have g := (oneStrictBound_2 S d ga).le
    have hProdsEqCardImageLe : S.w d (θ 1 - θ 0) ≤ 1 → S.w d (θ 2 - θ 3) ≤ 1 := fun z =>
      (congrArg (S.w d) (by ring)).trans_le ((S.w d).map_sub_le z g)
    by_cases b3Impl : S.w d (a 3) = maxCoordinateValuation (S.w d) a
    swap
    · have o := hValuePos_12 d 3 b3Impl
      have := hProdsEqCardImageLe (le d 0 1 (o 0 (by decide)) (o 1 (by decide)))
      exact ⟨(congrArg (S.w d) (by ring)).trans_le
        ((S.w d).map_add_le (le d 2 1 (o 2 (by decide)) (o 1 (by decide))) this), this⟩
    by_cases b2Impl : S.w d (a 2) = maxCoordinateValuation (S.w d) a
    swap
    · have o := hValuePos_12 d 2 b2Impl
      exact ⟨le d 3 1 b3Impl (o 1 (by decide)), hProdsEqCardImageLe (le d 0 1 (o 0 (by decide)) (o 1 (by decide)))⟩
    refine ⟨?_, le d 3 2 b3Impl b2Impl⟩
    by_cases b1Impl : S.w d (a 1) = maxCoordinateValuation (S.w d) a
    · exact le d 3 1 b3Impl b1Impl
    · exact (congrArg (S.w d) (by ring)).trans_le ((S.w d).map_add_le
        ((S.w d).map_add_le g (le d 3 0 b3Impl (hValuePos_12 d 1 b1Impl 0 (by decide)))) (le d 3 2 b3Impl b2Impl))
  obtain ⟨x, hx, e1⟩ := reg _ fun d => (both d).1
  obtain ⟨y, hy, e2⟩ := reg _ fun d => (both d).2
  refine fin 3 x y hx hy (four (fun _ => ?_) (fun _ => by simpa using e1) (fun _ => by simpa using e2) fun _ => by simp)
  have y1Impl : S.finsuppStrictBound (algebraMap K F y) ≤ 1 := by simpa using (hN y 1).2 (by simpa using hy)
  refine (congrArg S.finsuppStrictBound ?_).trans_lt (S.finsuppStrictBound.map_sub_lt (S.finsuppStrictBound.map_sub_lt (S.finsuppStrictBound.map_sub_lt e1 e2) ga) (valuationLtOne_16 normBoundInProof_5 y1Impl))
  show θ 0 - θ 3 - algebraMap K F (x + y - 0) = _
  rw [sub_zero, map_add]; ring

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicResidueFields.Term5 -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.EdgeEdgeTheory
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.elimInProof_16 Arithmetic.TwoAdicEighthPowers.StdElimCondition Arithmetic.TwoAdicEighthPowers.LastcLtIffLtOfLeIffLeTheory

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
theorem algebraMapEqOne_4 {u : Valuation F Γ} (hu : PlaceImpl K u) {c : K} (hc : c ≠ 0) : u ((algebraMap K F) c) = 1 :=
  mvPolynomialEqAeval_8 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc)) one_ne_zero (by rw [hu.1, valueEqZero_15])
    (by rw [hu.2, normRightCongrRight])

theorem maxIdentity_243 (S : DualNumberInProof 2 K F D) {t : F} (ht : t ≠ 0) : logLeNatAbs (max 1 (S.finsuppStrictBound t)) = max 0 (logLeNatAbs (S.finsuppStrictBound t)) := by
  have matrixInProof_26 : S.finsuppStrictBound t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  rcases le_total (S.finsuppStrictBound t) 1 with h | h
  · rw [max_eq_left h, valueEqZero_15, max_eq_left (valueNonpos_10 matrixInProof_26 h)]
  · have := AlgEtaleCoordinatesCondition.powLePowLeftSuccLeSuccLe one_ne_zero matrixInProof_26 h
    rw [valueEqZero_15] at this
    rw [max_eq_right h, max_eq_right this]

theorem primrecSuccEqZero_62 (S : DualNumberInProof 2 K F D) (t : F) : primrecSucc (max 1 (S.finsuppStrictBound t)) = 0 := by
  rcases le_total (S.finsuppStrictBound t) 1 with h | h
  · rw [max_eq_left h, normRightCongrRight]
  · rw [max_eq_right h, S.hPrimrecSuccEqZero]

theorem maxBound_127 (S : DualNumberInProof 2 K F D) {g t : F} (k : ℕ) (hg : g ≠ 0) (ht : t ≠ 0) (h : existsMatrixTrace S g t k ≤ 0) :
    S.finsuppStrictBound g ≤ max 1 (S.finsuppStrictBound t) ^ k := by
  have genIdentity : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have IntermediateFieldBaseSubmoduleSum : max 1 (S.finsuppStrictBound t) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  unfold existsMatrixTrace at h
  have l : logLeNatAbs (S.finsuppStrictBound g) ≤ logLeNatAbs (max 1 (S.finsuppStrictBound t) ^ k) := by rw [subEqCard_2 IntermediateFieldBaseSubmoduleSum, maxIdentity_243 S ht]; linarith
  refine (multiplicativeIff genIdentity (pow_ne_zero _ IntermediateFieldBaseSubmoduleSum)).2 ?_
  rcases l.lt_or_eq with l | l
  · exact Or.inl l
  · exact Or.inr ⟨l, by rw [primrecSuccIdentity_2 IntermediateFieldBaseSubmoduleSum, primrecSuccEqZero_62, mul_zero, S.hPrimrecSuccEqZero]⟩

section famGt_13
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {algebraMapIff : (F → F) → Set F}
variable {a : Fin 4 → F} {la : K}

omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem rMembership_17 {R : Subalgebra K F} {x : F} (hx : x ∈ R) (c : K) : x / (algebraMap K F) c ∈ R := by
  rw [div_eq_mul_inv, ← map_inv₀]; exact R.mul_mem hx (R.algebraMap_mem _)

theorem famGt_13 (C : Complex 2 K F D base algebraMapIff) (core : Core C) (hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound)
    (hs : IndepCondition D a la) (h2 : ‖(2 : K)‖ = 1 / 2) {μ : ℝ} (hμ : mvPolynomialInProof_3 (1 / 4) ≤ μ) {κ π : K}
    (hκ : ‖2 * κ‖ * μ ^ 2 < ‖π‖) (hπ : π ≠ 0) {y0Impl y1Impl : F} (hy0 : y0Impl ∈ placeMax K (a 1) 3)
    (hy1 : y1Impl ∈ placeMax K (a 1) 3) (h1 : (1 : F) ∈ base) (hab : ∀ i, a i ∈ base)
    (hpb : ∀ i j, natDegreeEqEval D a la i j ∈ base) (hyb : y0Impl ∈ base ∧ y1Impl ∈ base)
    (hT : ∀ δ, a 1 ∈ algebraMapIff δ ∧ (a 1)⁻¹ ∈ algebraMapIff δ ∧ (algebraMap K F) (8 * κ / π) ∈ algebraMapIff δ ∧ (∀ i, a i ∈ algebraMapIff δ) ∧
      (∀ i j, natDegreeEqEval D a la i j ∈ algebraMapIff δ) ∧ ((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3 / (algebraMap K F) la - y0Impl) / (algebraMap K F) π ∈ algebraMapIff δ ∧
      (-((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * (algebraMap K F) la) - y1Impl) / (algebraMap K F) π ∈ algebraMapIff δ) :
    ∃ θ < 0, AlgEtaleCoordinatesCondition.FamImpl C (fun δ => ((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3 / (algebraMap K F) la - y0Impl) / (algebraMap K F) π) (a 1) 3 θ ∧
      AlgEtaleCoordinatesCondition.FamImpl C (fun δ => (-((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * (algebraMap K F) la) - y1Impl) / (algebraMap K F) π) (a 1) 3 θ := by
  have n := hs.bindEqAdd.ne
  have ht0Impl := n 1
  have hla : (algebraMap K F) la ≠ 0 := (map_ne_zero _).2 hs.ne
  have hpi : (algebraMap K F) π ≠ 0 := (map_ne_zero _).2 hπ
  have hD : D (a 1) ≠ 0 := fun h => hs.bindEqAdd.atTopAlgebraMap 1 3 (by decide) (by
    rw [coordinateWronskian, hs.one, h, Derivation.map_one_eq_zero]; ring)
  have boundedDegreePolynomial : ∀ z i, (C.S z).finsuppStrictBound (a i) ≤ max 1 ((C.S z).finsuppStrictBound (a 1)) := fun z i => by
    have := isLocallyConstantInProof C core hN 1 (n i) hD h1 ⟨hab i, hab 1⟩
      (fun δ => ⟨(hT δ).2.2.2.1 i, (hT δ).1, (hT δ).2.1⟩) (placeMaxMembership hs i)
      (fun x hx => valueNonpos_10 ((Valuation.ne_zero_iff _).2 (n i)) (oneBound_170 (C.S x) hx hs i)) z
    simpa using maxBound_127 (C.S z) 1 (n i) ht0Impl this
  have bp : ∀ z i j, (C.S z).finsuppStrictBound (natDegreeEqEval D a la i j) ≤ max 1 ((C.S z).finsuppStrictBound (a 1)) ^ 2 := fun z i j => by
    by_cases hij : i = j
    · subst hij
      rw [show natDegreeEqEval D a la i i = 0 by simp [natDegreeEqEval, coordinateWronskian]]; rw [Valuation.map_zero]; exact zero_le
    have p0 : natDegreeEqEval D a la i j ≠ 0 := div_ne_zero (hs.bindEqAdd.atTopAlgebraMap j i (Ne.symm hij)) hla
    have := isLocallyConstantInProof C core hN 2 p0 hD h1 ⟨hpb i j, hab 1⟩
      (fun δ => ⟨(hT δ).2.2.2.2.1 i j, (hT δ).1, (hT δ).2.1⟩) (maxLeTotalMem hs i j)
      (fun x hx => valueNonpos_10 ((Valuation.ne_zero_iff _).2 p0) (by
        have := (hs.le i j).2 _ hx 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this)) z
    exact maxBound_127 (C.S z) 2 p0 ht0Impl this
  have hValuationPlace : ∀ u : Valuation F Γ, PlaceImpl K u → u ((algebraMap K F) κ) ≤ 1 := fun u hu => by
    have := placeMax.c (K := K) (t := a 1) κ u hu; rwa [pow_zero] at this
  have hMulMembership_6 : ∀ δ, (fun δ => ((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3 / (algebraMap K F) la - y0Impl) / (algebraMap K F) π) δ ∈ algebraMapIff δ ∧ a 1 ∈ algebraMapIff δ ∧
      (a 1)⁻¹ ∈ algebraMapIff δ := fun δ => ⟨(hT δ).2.2.2.2.2.1, (hT δ).1, (hT δ).2.1⟩
  have hMulMembership_5 : ∀ δ, (fun δ => (-((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * (algebraMap K F) la) - y1Impl) / (algebraMap K F) π) δ ∈ algebraMapIff δ ∧ a 1 ∈ algebraMapIff δ ∧
      (a 1)⁻¹ ∈ algebraMapIff δ := fun δ => ⟨(hT δ).2.2.2.2.2.2, (hT δ).1, (hT δ).2.1⟩
  have hSubalgebraBase_2 : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) →
      (fun δ => ((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3 / (algebraMap K F) la - y0Impl) / (algebraMap K F) π) δ ∈ R := fun R hR δ hPowEqRpowPosOfPos => by
    have hm := divEqMulInvMulMemMem R δ hPowEqRpowPosOfPos (fun i => hR _ (hab i)) 3
    exact rMembership_17 (R.sub_mem (rMembership_17 (R.mul_mem (R.algebraMap_mem κ) hm.1) la) (hR _ hyb.1).1) π
  have hSubalgebraBase : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) →
      (fun δ => (-((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * (algebraMap K F) la) - y1Impl) / (algebraMap K F) π) δ ∈ R := fun R hR δ hPowEqRpowPosOfPos => by
    have hm := divEqMulInvMulMemMem R δ hPowEqRpowPosOfPos (fun i => hR _ (hab i)) 1
    show (-((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * (algebraMap K F) la) - y1Impl) / (algebraMap K F) π ∈ R
    rw [show -((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * (algebraMap K F) la) = -((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) * (a 1)⁻¹ / (algebraMap K F) la by ring]
    exact rMembership_17 (R.sub_mem (rMembership_17 (R.mul_mem (R.neg_mem (R.mul_mem (R.algebraMap_mem κ) hm.1))
      (hR _ (hab 1)).2) la) (hR _ hyb.2).1) π
  have hValuationPlace_3 : ∀ (δ : F → F) (u : Valuation F Γ), PlaceImpl K u → (∀ x, u (δ x) ≤ u x) →
      u ((fun δ => ((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3 / (algebraMap K F) la - y0Impl) / (algebraMap K F) π) δ) ≤ max 1 (u (a 1)) ^ 3 := fun δ u hu hδ => by
    obtain ⟨p3Impl, -⟩ := maxBound_51 hs δ u hu hδ
    show u (((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3 / (algebraMap K F) la - y0Impl) / (algebraMap K F) π) ≤ _
    rw [map_div₀, algebraMapEqOne_4 hu hπ, div_one]
    refine (u.map_sub _ _).trans (max_le ?_ (hy0 u hu))
    rw [map_div₀, algebraMapEqOne_4 hu hs.ne, div_one, u.map_mul]
    calc u ((algebraMap K F) κ) * u (SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3) ≤ 1 * (u ((algebraMap K F) la) * max 1 (u (a 1)) ^ 3) := mul_le_mul' (hValuationPlace u hu) p3Impl
      _ = max 1 (u (a 1)) ^ 3 := by rw [algebraMapEqOne_4 hu hs.ne, one_mul, one_mul]
  have hValuationPlace_2 : ∀ (δ : F → F) (u : Valuation F Γ), PlaceImpl K u → (∀ x, u (δ x) ≤ u x) →
      u ((fun δ => (-((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * (algebraMap K F) la) - y1Impl) / (algebraMap K F) π) δ) ≤ max 1 (u (a 1)) ^ 3 := fun δ u hu hδ => by
    obtain ⟨-, p1⟩ := maxBound_51 hs δ u hu hδ
    show u ((-((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * (algebraMap K F) la) - y1Impl) / (algebraMap K F) π) ≤ _
    rw [show -((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * (algebraMap K F) la) = -((algebraMap K F) κ * (SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1 / a 1)) / (algebraMap K F) la by ring]
    rw [map_div₀, algebraMapEqOne_4 hu hπ, div_one]
    refine (u.map_sub _ _).trans (max_le ?_ (hy1 u hu))
    rw [map_div₀, algebraMapEqOne_4 hu hs.ne, div_one, Valuation.map_neg, u.map_mul]
    calc u ((algebraMap K F) κ) * u (SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1 / a 1) ≤ 1 * (u ((algebraMap K F) la) * max 1 (u (a 1)) ^ 3) := mul_le_mul' (hValuationPlace u hu) p1
      _ = max 1 (u (a 1)) ^ 3 := by rw [algebraMapEqOne_4 hu hs.ne, one_mul, one_mul]
  by_cases hValueNonneg_22 : κ = 0
  · subst hValueNonneg_22
    refine ⟨-1, by norm_num, ⟨hMulMembership_6, hSubalgebraBase_2, hValuationPlace_3, fun z d => Or.inl ?_⟩, ⟨hMulMembership_5, hSubalgebraBase, hValuationPlace_2, fun z d => Or.inl ?_⟩⟩
    · simp
    · simp
  have h8Impl : (8 : K) ≠ 0 := by
    intro h; have := congrArg norm h
    rw [show (8 : K) = 2 * 2 * 2 by norm_num, norm_mul, norm_mul, h2, norm_zero] at this; norm_num at this
  have hMulNeDivNeZero : (8 * κ / π : K) ≠ 0 := div_ne_zero (mul_ne_zero h8Impl hValueNonneg_22) hπ
  have hcc : ∀ z, logLeNatAbs ((C.S z).finsuppStrictBound ((algebraMap K F) (8 * κ / π))) = logLeNatAbs ((C.S C.root).finsuppStrictBound ((algebraMap K F) (8 * κ / π))) := by
    intro z
    have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) C.root y →
        logLeNatAbs ((C.S y).finsuppStrictBound ((algebraMap K F) (8 * κ / π))) = logLeNatAbs ((C.S C.root).finsuppStrictBound ((algebraMap K F) (8 * κ / π))) := by
      intro y hy
      induction hy with
      | refl => rfl
      | @tail y z _ hyz ih =>
        obtain ⟨d, d', he⟩ := hyz
        obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
        have e := (hl _ ((hT _).2.2.1)).2.1
        simp only [] at e
        rw [(C.S y).const, Int.cast_zero, mul_zero, sub_zero, (C.S z).size, (C.S y).size] at e
        rw [e, ih]
    exact key z (C.conn z)
  set θ := logLeNatAbs ((C.S C.root).finsuppStrictBound ((algebraMap K F) (8 * κ / π))) with hθ
  have hMulNeValuation : ∀ z, (C.S z).finsuppStrictBound ((algebraMap K F) (8 * κ / π)) ≠ 0 := fun z => (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hMulNeDivNeZero)
  have valueNeZero_6 : θ < 0 := by
    have logLeMul : (1 / 2 : ℝ) ≤ μ ^ 4 := by
      have := pow_le_pow_left₀ (arithmeticPos_6 _).le hμ 4
      rwa [arithmeticEqPow _ 4 1 (by norm_num), pow_one] at this
    have hMulEqLeTrans : ‖(8 : K) * κ‖ = ‖2 * κ‖ / 4 := by
      rw [show (8 : K) * κ = 2 * 2 * (2 * κ) by ring, norm_mul, norm_mul, h2]; ring
    have lt : ‖(8 * κ / π : K)‖ < ‖(1 : K)‖ := by
      rw [norm_div, norm_one, div_lt_one (norm_pos_iff.2 hπ), hMulEqLeTrans]
      have : (1 / 4 : ℝ) ≤ μ ^ 2 := by nlinarith [sq_nonneg μ]
      nlinarith [norm_nonneg (2 * κ)]
    have w1Impl := ltIffLtOfLeIffLeLt (hN C.root) lt
    rw [map_one, Valuation.map_one] at w1Impl
    rcases (valueNonpos_10 (hMulNeValuation _) w1Impl.le).lt_or_eq with h | h
    · exact h
    · exact absurd (mvPolynomialEqAeval_8 (hMulNeValuation _) one_ne_zero (by rw [h, valueEqZero_15]) (by rw [(C.S C.root).hPrimrecSuccEqZero, normRightCongrRight])) w1Impl.ne
  have hMapOfNatDistinct : (8 : F) ≠ 0 := by rw [← map_ofNat (algebraMap K F) 8]; exact (map_ne_zero _).2 h8Impl
  have hXEqMul : ∀ (z : C.V) (x m : F), x = (algebraMap K F) (8 * κ / π) * (m / (algebraMap K F) (8 * la)) →
      (C.S z).finsuppStrictBound m ≤ (C.S z).finsuppStrictBound ((algebraMap K F) (8 * la)) * max 1 ((C.S z).finsuppStrictBound (a 1)) ^ 3 →
      (C.S z).finsuppStrictBound x = 0 ∨ logLeNatAbs ((C.S z).finsuppStrictBound x) ≤ θ + (3 : ℕ) * max 0 (logLeNatAbs ((C.S z).finsuppStrictBound (a 1))) := by
    intro z x m hx hm
    by_cases x0 : x = 0
    · left; rw [x0, Valuation.map_zero]
    right
    have submoduleInProof_24 : max 1 ((C.S z).finsuppStrictBound (a 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    have addBound_23 : (C.S z).finsuppStrictBound ((algebraMap K F) (8 * la)) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (mul_ne_zero h8Impl hs.ne))
    have b : (C.S z).finsuppStrictBound x ≤ (C.S z).finsuppStrictBound ((algebraMap K F) (8 * κ / π)) * max 1 ((C.S z).finsuppStrictBound (a 1)) ^ 3 := by
      rw [hx, (C.S z).finsuppStrictBound.map_mul, map_div₀ (C.S z).finsuppStrictBound]
      refine mul_le_mul_right ?_ _
      rw [div_le_iff₀ (zero_lt_iff.2 addBound_23), mul_comm]; exact hm
    have := AlgEtaleCoordinatesCondition.powLePowLeftSuccLeSuccLe ((Valuation.ne_zero_iff _).2 x0) (mul_ne_zero (hMulNeValuation z) (pow_ne_zero _ submoduleInProof_24)) b
    rw [mulBoundInProof_5 (hMulNeValuation z) (pow_ne_zero _ submoduleInProof_24), subEqCard_2 submoduleInProof_24, maxIdentity_243 (C.S z) ht0Impl, hcc z] at this
    exact this
  refine ⟨θ, valueNeZero_6, ⟨hMulMembership_6, hSubalgebraBase_2, hValuationPlace_3, fun z d => ?_⟩, ⟨hMulMembership_5, hSubalgebraBase, hValuationPlace_2, fun z d => ?_⟩⟩
  · have ambientImpl_2 := (subLePow_3 (C.S z) hs _ (le_max_left _ _) (boundedDegreePolynomial z) (bp z) d).1
    refine hXEqMul z _ _ ?_ ambientImpl_2
    simp only [map_div₀, map_mul, map_ofNat]
    field_simp
    ring
  · have ambientImpl_2 := (subLePow_3 (C.S z) hs _ (le_max_left _ _) (boundedDegreePolynomial z) (bp z) d).2
    have e := hXEqMul z (-((fun δ => (-((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * (algebraMap K F) la) - y1Impl) / (algebraMap K F) π) ((C.S z).δ d) -
      (fun δ => (-((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * (algebraMap K F) la) - y1Impl) / (algebraMap K F) π) (C.S z).δ0)) _ ?_ ambientImpl_2
    · rw [Valuation.map_neg] at e; exact e
    · simp only [map_div₀, map_mul, map_ofNat]
      field_simp
      ring
end famGt_13

end Arithmetic.TwoAdicEighthPowers.EdgeEdgeTheory
end
end

/- Source module TwoAdicOcticApproximation.TermT4 -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem powIdentity_895 {B : Type} [CommRing B] (m e f v s t : B) (h : 2 = m ^ 4 * (e * f) ^ 8) : ∃ w,
    (v * (1 + t) + e * s) ^ 8 + (e * f) ^ 8 * (v * (1 + t) + e * s) ^ 4 =
      e ^ 8 * (s ^ 8 + f ^ 8 * v ^ 4 * (1 + m ^ 4 * v ^ 4) * t ^ 4) + v ^ 8 * t ^ 8 + (v ^ 8 + (e * f) ^ 8 * v ^ 4) +
        e ^ 8 * (e * f * w) := by
  obtain ⟨r1, h1⟩ := powIdentity_377 (v * (1 + t)) (e * s)
  obtain ⟨r2, h2⟩ := powIdentity_341 v (v * t)
  obtain ⟨addBound, zMod_4, h3⟩ : ∃ addBound zMod_4, (v * (1 + t) + e * s) ^ 4 = v ^ 4 * t ^ 4 + v ^ 4 + e * addBound + 2 * zMod_4 :=
    ⟨s * (2 * v * (1 + t) + e * s) * ((v * (1 + t) + e * s) ^ 2 + (v * (1 + t)) ^ 2),
      v ^ 4 * (2 * t + 3 * t ^ 2 + 2 * t ^ 3), by ring⟩
  exact ⟨m ^ 4 * f ^ 7 * s * r1 + m ^ 8 * f ^ 8 * (e * f) ^ 7 * r2 + m ^ 4 * f ^ 8 * (e * f) ^ 7 * zMod_4 + f ^ 7 * addBound, by
    linear_combination h1 + h2 + (e * f) ^ 8 * h3 +
      (e * s * r1 + v ^ 8 * t ^ 4 + (2 + m ^ 4 * (e * f) ^ 8) * r2 + (e * f) ^ 8 * zMod_4) * h⟩

theorem submoduleCompletion.ackMembership {κ : Type} [Field κ] {G : submoduleCompletion κ} {t e f c n k₀ s d y y' u u' : κ} (ht : t ∉ G.C) (hf : f ∈ G.C)
    (hc : c ∈ G.C) (hn : n ∈ G.C) (hk₀ : k₀ ∈ G.C) (hs : G.H t 1 s) (hy : G.H t 3 y) (hy' : G.H t 3 y')
    (hu : G.H t 3 u) (hu' : G.H t 3 u') (efImpl : e * f = 0) (mvPolynomialInProof_20 : d ^ 2 = (c ^ 2 * (1 + t) + e * s) * (1 + t))
    (e1 : (s * (1 + t) + f * d * (t + n * (1 + t))) ^ 4 * ((t + n * (1 + t)) * (1 + n * (1 + t))) = t ^ 7 * y + y')
    (e2 : (s ^ 8 + k₀ * t ^ 4) * ((t + n * (1 + t)) * (1 + n * (1 + t))) = t ^ 7 * u + u') :
    ∃ k ∈ G.C, ∃ k' ∈ G.C, (s + f * c * (t + n * (1 + t))) ^ 4 = k * t * (t + (n + n ^ 2) * (1 + t) ^ 2) + k' * (1 + t) ^ 4 ∧
      y = k * (1 + (n + n ^ 2) ^ 2 * t ^ 2) + k' * t * (t + (n + n ^ 2) * (1 + t) ^ 2) ∧
      k₀ = k ^ 2 ∧ k ^ 2 * (n + n ^ 2) ^ 3 = 0 := by
  have two := G.two
  have e3Impl : f * d = f * c * (1 + t) := G.xEqY_15 (by linear_combination f ^ 2 * mvPolynomialInProof_20 + f * s * (1 + t) * efImpl)
  rw [show (t + n * (1 + t)) * (1 + n * (1 + t)) = t + (n + n ^ 2) * (1 + t) ^ 2 by ring] at e1 e2
  have hm : n + n ^ 2 ∈ G.C := add_mem hn (pow_mem hn 2)
  generalize n + n ^ 2 = m at *
  obtain ⟨k, hk, k', hk', e4, e5⟩ := submoduleCompletion.expLeY (x := (s + f * c * (t + n * (1 + t))) ^ 4) ht hm (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | exact submoduleCompletion.H.ackMembership | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) hy hy'
    (by rw [← e1, e3Impl]; ring)
  refine ⟨k, hk, k', hk', e4, e5, ?_⟩
  obtain ⟨a, ha, b, hb, e6⟩ : ∃ a ∈ G.C, ∃ b ∈ G.C, s ^ 4 = k * t * (t + m * (1 + t) ^ 2) + a * t ^ 4 + b :=
    ⟨k' + (f * c * (1 + n)) ^ 4, add_mem hk' (pow_mem (mul_mem (mul_mem hf hc) (add_mem (one_mem _) hn)) 4),
      k' + (f * c * n) ^ 4, add_mem hk' (pow_mem (mul_mem (mul_mem hf hc) hn) 4), by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, neg_zero, sub_self])) e4⟩
  have hw : k ^ 2 * (m + m ^ 3) + k₀ * m ∈ G.C := add_mem (mul_mem (pow_mem hk 2) (add_mem hm (pow_mem hm 3))) (mul_mem hk₀ hm)
  obtain ⟨b1Impl, b2Impl, -⟩ := submoduleCompletion.adjoinEqTop ht hw (add_mem (pow_mem hk 2) hk₀) hw (submoduleCompletion.expLeNorm
    (y := u + a ^ 2 * t * (t + m * (1 + t) ^ 2) + k ^ 2 * (m ^ 2 + m ^ 3 * t))
    (y' := u' + b ^ 2 * (t + m * (1 + t) ^ 2) + k ^ 2 * (m ^ 2 * t ^ 3 + m ^ 3 * t ^ 2)) ht (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | exact submoduleCompletion.H.ackMembership | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | exact submoduleCompletion.H.ackMembership | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide))
    (by rw [show s ^ 8 = (s ^ 4) ^ 2 by ring, e6] at e2; linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, neg_zero, sub_self])) e2))
  exact ⟨by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, neg_zero])) b2Impl, by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, neg_zero, sub_self])) b1Impl + m * b2Impl⟩
theorem submoduleCompletion.powEqOne_70 {κ : Type} [Field κ] {G : submoduleCompletion κ} {t m : κ} (hm : m ∈ G.C) (d : G.D) (h : G.v d (1 + t) < 1) :
    G.v d (t * (t + m * (1 + t) ^ 2)) = 1 := by
  have h1 : G.v d t ≤ 1 := by simpa using Valuation.map_sub_le _ h.le (map_one (G.v d)).le
  rw [show t * (t + m * (1 + t) ^ 2) = 1 + (1 + t) * ((1 + t) * (1 + m * t)) by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev G.two, mul_zero, neg_zero, sub_self])) G.two]
  refine Valuation.map_one_add_of_lt _ ?_
  rw [map_mul, map_mul]
  refine mul_lt_one_of_lt_of_le h (mul_le_one' h.le (Valuation.map_add_le _ (map_one _).le ?_))
  rw [map_mul]; exact mul_le_one' (G.const d m hm) h1

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
theorem matrixInProof_2.ackMembership {C : RealDepData K t} {μ φ a δ n : subringInProof_32 K t} (N : matrixInProof_2 C μ φ a δ) (hφ : pairedWronskianRatio φ < 1) (ha : ¬ pairedWronskianRatio a < 1) (hn : addSubgroupLam n)
    (hσ : pairedWronskianRatio (μ * a - n * (1 + (sumIffAeval K t))) < 1) (h : n = 0 ∧ pairedWronskianRatio μ < 1 ∨ pairedWronskianRatio n = 1 ∧ pairedWronskianRatio (1 + n) = 1) : pairedWronskianRatio μ < 1 ∧ ∃ v c g s, addSubgroupLam v ∧
      addSubgroupLam c ∧ addSubgroupLam g ∧ pairedWronskianRatio v = 1 ∧ a = (v - φ * (c + g)) * (sumIffAeval K t) + (v - φ * g) + φ * s ∧ pairedWronskianRatio (s ^ 2 - v * (sumIffAeval K t)) < 1 := by
  have ga := N.ga
  have gp := C.gp
  have twoInProof := N.twoInProof
  obtain ⟨v, comapIffValuation, -, ho⟩ := C.nonnegativeLtOne_2 (f := 1 + (sumIffAeval K t)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.sumIffAeval | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership | apply subgroupEquiv.add)); decide)) (fun R v => by
    rw [map_add, map_one]; exact submoduleCompletion.inrNeZero_2 (R.submoduleMembership_4 v)) ga
  obtain ⟨e, f, s, ce, cf, valuationLtIsAlgebraic, singleIdentity, rfl, hf⟩ : ∃ e f s, addSubgroupLam e ∧ addSubgroupLam f ∧ subgroupEquiv 1 s ∧ a - v * (1 + (sumIffAeval K t)) = e * s ∧ φ = e * f ∧
      (f = 1 ∨ pairedWronskianRatio f < 1 ∧ ¬ pairedWronskianRatio s < 1) := by
    rcases le_or_gt (pairedWronskianRatio (a - v * (1 + (sumIffAeval K t)))) (pairedWronskianRatio φ) with b | b
    · obtain ⟨s, mvPolynomialSubring, -, valuationLtIsAlgebraic⟩ := N.twoInProof_2.mulIdentity_10 b
      exact ⟨φ, 1, s, N.twoInProof_2, addSubgroupLam.ackMembership, valuationLtIsAlgebraic 1 (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership | apply subgroupEquiv.add | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul)); decide)), mvPolynomialSubring, (mul_one _).symm, Or.inl rfl⟩
    · obtain ⟨e, ce, he⟩ := nonnegativeIdentity_4 (a - v * (1 + (sumIffAeval K t)))
      obtain ⟨s, mvPolynomialSubring, -, valuationLtIsAlgebraic⟩ := ce.mulIdentity_10 he.ge
      obtain ⟨f, efImpl, cf, -⟩ := ce.mulIdentity_10 (b.le.trans he.ge)
      exact ⟨e, f, s, ce, cf N.twoInProof_2, valuationLtIsAlgebraic 1 (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership | apply subgroupEquiv.add | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul)); decide)), mvPolynomialSubring, efImpl, Or.inr ⟨ce.nonnegativeLtOne (((congrArg pairedWronskianRatio efImpl.symm).trans_lt b).trans_eq he.symm),
        fun z => (ce.valuationStrictBound_2 (nonnegativeNeZero (((isOfFinOrderLeSpan _).trans_lt b).trans_eq he.symm)) z).ne ((congrArg pairedWronskianRatio mvPolynomialSubring.symm).trans he.symm)⟩⟩
  have e0 : e ≠ 0 := left_ne_zero_of_mul N.toOverBaseChange
  have smImpl : ∀ (k : ℕ) (x w : subringInProof_32 K t), x = e ^ k * (e * f * w) → pairedWronskianRatio x < pairedWronskianRatio (e ^ k) := fun k x w hx =>
    (congrArg pairedWronskianRatio hx).trans_lt ((ce.pow k).valuationStrictBound_2 (pow_ne_zero k e0) ((nonnegativeBound _ _).trans_lt hφ))
  obtain ⟨c, cc, rfl⟩ := comapIffValuation.pNeNatDegree two_pos
  obtain rfl : a = c ^ 2 * (1 + (sumIffAeval K t)) + e * s := by linear_combination singleIdentity
  obtain ⟨w, hw⟩ := powIdentity_895 μ e f (c ^ 2) s (sumIffAeval K t) N.two
  obtain ⟨u, u', isUnitDet_2, hLogMax, e2⟩ := N.logMax_2 (s := (s ^ 8 + f ^ 8 * (c ^ 2) ^ 4 * (1 + μ ^ 4 * (c ^ 2) ^ 4) * (sumIffAeval K t) ^ 4) * C.p)
    (y := (c ^ 2) ^ 8 * (sumIffAeval K t) * C.p) (y' := ((c ^ 2) ^ 8 + (e * f) ^ 8 * (c ^ 2) ^ 4) * C.p) (ce.pow 8)
    (smImpl 8 _ (f ^ 8 * (e * f) ^ 7 * μ ^ 2) (by ring)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | apply subgroupEquiv.add | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)) (smImpl 8 _ (w * C.p) (by rw [hw]; ring))
  obtain ⟨R, ⟨o, addBoundMinpolyIdentity, hs, hu, hu'⟩, y, y', hy, hy', e1⟩ := N.affineHeightGt [(1, s), (3, u), (3, u')]
    (s := (s * (1 + (sumIffAeval K t)) + f * δ * ((sumIffAeval K t) + μ * (c ^ 2 * (1 + (sumIffAeval K t)) + e * s))) ^ 4 * C.p) (y₀ := c ^ 8 * (sumIffAeval K t) * C.p)
    (y₁ := c ^ 8 * C.p) ⟨valuationLtIsAlgebraic, isUnitDet_2, hLogMax⟩ (ce.pow 4) (smImpl 4 _ (f ^ 4 * (e * f) ^ 3 * μ ^ 2) (by ring)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)) (by
      obtain ⟨B, _, ψ, hψ⟩ := tailGt (K := K) (t := t) (nonnegativePos (pow_ne_zero 4 e0))
      have two := (hψ 2).2 (smImpl 4 _ (f ^ 4 * (e * f) ^ 3 * μ ^ 4) (by linear_combination N.two))
      rw [← hψ]
      generalize (sumIffAeval K t) + μ * (c ^ 2 * (1 + (sumIffAeval K t)) + e * s) = x
      simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] at two ⊢
      linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, neg_zero])) two)
  obtain ⟨r, hr⟩ := N.distBound_4
  have mvPolynomialInProof : addSubgroupLam (f ^ 8 * (c ^ 2) ^ 4 * (1 + μ ^ 4 * (c ^ 2) ^ 4)) := by (repeat' with_reducible first | assumption | exact addSubgroupLam.ackMembership | apply addSubgroupLam.add | apply addSubgroupLam.mul | apply addSubgroupLam.pow)
  have efImpl := fun v => (map_mul _ _ _).symm.trans (R.z hφ v)
  have mvPolynomialSubring : ∀ v, R.ρ v μ * (R.ρ v c ^ 2 * (1 + R.T v) + R.ρ v e * R.ρ v s) = R.ρ v n * (1 + R.T v) := fun v => by
    have := R.z hσ v
    simp only [map_add, map_sub, map_mul, map_pow, map_one] at this
    exact sub_eq_zero.1 this
  have maxWronskianRatio : ∀ v, R.ρ v C.p = (R.T v + R.ρ v n * (1 + R.T v)) * (1 + R.ρ v n * (1 + R.T v)) := fun v => by
    have := R.z C.speed v
    rw [N.hx, N.hz] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_one] at this
    rw [efImpl v, zero_mul, add_zero, mvPolynomialSubring v] at this
    exact sub_eq_zero.1 this
  choose k hk k' hk' e4 e5 e6 e7Impl using fun v => submoduleCompletion.ackMembership (d := R.ρ v δ) (R.submoduleMembership_4 v) (KillingFormToSubmoduleCondition.comapIdentity cf v) (KillingFormToSubmoduleCondition.comapIdentity cc v) (KillingFormToSubmoduleCondition.comapIdentity hn v)
    (KillingFormToSubmoduleCondition.comapIdentity mvPolynomialInProof v) (hs.1 v) (hy.1 v) (hy'.1 v) (hu.1 v) (hu'.1 v) (efImpl v) (by
      have := congrArg (R.ρ v) hr
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at this
      rw [efImpl v, zero_pow (by norm_num), zero_mul, zero_mul, zero_mul, zero_mul, add_zero] at this
      exact sub_eq_zero.1 (pow_eq_zero_iff four_ne_zero |>.1 this)) (by
      have := e1 v
      simp only [map_add, map_mul, map_pow, map_one] at this
      rwa [mvPolynomialSubring v, maxWronskianRatio v] at this) (by
      have := e2 R v
      rw [map_mul, map_add, map_mul, map_pow, map_pow, maxWronskianRatio v] at this
      exact this)
  have key : ∀ j, addSubgroupLam j → (∀ v, k v = R.ρ v j) → ∃ g, addSubgroupLam g ∧ ∀ v, k' v = R.ρ v g ^ 4 := fun j cjImpl hj => by
    have hs' : R.ValuationCondition 1 fun v => R.ρ v s := hs
    have hValuationConditionIdentity_3 : R.ValuationCondition 1 fun v => R.T v := addBoundMinpolyIdentity
    have o' : R.ValuationCondition 0 fun _ => 1 := (KillingFormToSubmoduleCondition.ValuationCondition.distBound_5 addSubgroupLam.ackMembership).congr fun v => (map_one _).symm
    have hy1 : R.ValuationCondition 3 fun v => y v := hy
    obtain ⟨g, cg, hg⟩ := KillingFormToSubmoduleCondition.existsLtOrGeValuation (j := 3) (k := 4)
      (y := fun v => R.T v * (R.T v + (R.ρ v n + R.ρ v n ^ 2) * (1 + R.T v) ^ 2)) o addBoundMinpolyIdentity hk' 0 0 (by ((apply KillingFormToSubmoduleCondition.ValuationCondition.up o); (focus (repeat' with_reducible first | assumption | exact KillingFormToSubmoduleCondition.ValuationCondition.distBound_5 (by assumption) | apply KillingFormToSubmoduleCondition.ValuationCondition.add' o | apply KillingFormToSubmoduleCondition.ValuationCondition.mul | apply KillingFormToSubmoduleCondition.ValuationCondition.pow)); decide))
      (fun v d b => submoduleCompletion.powEqOne_70 (add_mem (KillingFormToSubmoduleCondition.comapIdentity hn v) (pow_mem (KillingFormToSubmoduleCondition.comapIdentity hn v) 2)) d b)
      (KillingFormToSubmoduleCondition.ValuationCondition.congr (y := fun v => y v + R.ρ v j * (1 + (R.ρ v n + R.ρ v n ^ 2) ^ 2 * R.T v ^ 2)) (by ((apply KillingFormToSubmoduleCondition.ValuationCondition.up o); (focus (repeat' with_reducible first | assumption | exact KillingFormToSubmoduleCondition.ValuationCondition.distBound_5 (by assumption) | apply KillingFormToSubmoduleCondition.ValuationCondition.add' o | apply KillingFormToSubmoduleCondition.ValuationCondition.mul | apply KillingFormToSubmoduleCondition.ValuationCondition.pow)); decide))
        fun v => by rw [← hj v]; linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G v).two, mul_zero, add_zero, sub_self])) e5 v)
      (KillingFormToSubmoduleCondition.ValuationCondition.congr (y := fun v => (R.ρ v s + R.ρ v f * R.ρ v c * (R.T v + R.ρ v n * (1 + R.T v))) ^ 4 +
        R.ρ v j * R.T v * (R.T v + (R.ρ v n + R.ρ v n ^ 2) * (1 + R.T v) ^ 2)) (by ((apply KillingFormToSubmoduleCondition.ValuationCondition.up o); (focus (repeat' with_reducible first | assumption | exact KillingFormToSubmoduleCondition.ValuationCondition.distBound_5 (by assumption) | apply KillingFormToSubmoduleCondition.ValuationCondition.add' o | apply KillingFormToSubmoduleCondition.ValuationCondition.mul | apply KillingFormToSubmoduleCondition.ValuationCondition.pow)); decide))
        fun v => by rw [← hj v]; linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G v).two, mul_zero, add_zero, sub_self])) e4 v)
    obtain ⟨g', cg', rfl⟩ := cg.pNeNatDegree four_pos
    exact ⟨g', cg', fun v => by rw [hg v, map_pow]⟩
  rcases hf with rfl | ⟨hf, hs1⟩
  · simp only [mul_one, map_one, one_mul, one_pow] at *
    have notBallCountable : pairedWronskianRatio (c ^ 2) = 1 := le_antisymm (succGt _) (le_of_not_gt fun b =>
      ha (nonnegativeLtR ((nonnegativeBound _ _).trans_lt b) ((nonnegativeBound _ _).trans_lt hφ)))
    rcases h with ⟨rfl, hμ⟩ | ⟨h1, h2⟩
    · have algebraMapIdentity_6 : ∀ v, k v = R.ρ v (c ^ 4) := fun v => (R.G v).xEqY_15 (by
        rw [← e6 v]
        simp only [map_add, map_mul, map_pow, map_one]
        rw [R.z hμ v]; ring)
      obtain ⟨g, cg, hg⟩ := key _ (cc.pow 4) algebraMapIdentity_6
      refine ⟨hμ, c ^ 2, c, g, s + c * (sumIffAeval K t) + g * (1 + (sumIffAeval K t)), comapIffValuation, cc, cg, notBallCountable, by ring, (R.ker _).2 fun v => ?_⟩
      have := e4 v
      rw [hg v, algebraMapIdentity_6 v] at this
      simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero] at this ⊢
      exact sub_eq_zero.2 ((R.G v).xEqY_15 (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G v).two, mul_zero, add_zero])) this))
    · exfalso
      have b1Impl := R.nz hn h1 R.root
      have b2Impl := R.nz (addSubgroupLam.ackMembership.add hn) h2 R.root
      have b3Impl := R.nz comapIffValuation notBallCountable R.root
      have b4Impl := mvPolynomialSubring R.root
      rw [efImpl, zero_mul, add_zero, ← mul_assoc] at b4Impl
      have pointSubmoduleLePow := mul_right_cancel₀ (submoduleCompletion.inrNeZero_2 (R.submoduleMembership_4 R.root)) b4Impl
      have phiInProof := e7Impl R.root
      rw [← e6] at phiInProof
      simp only [map_add, map_mul, map_pow, map_one] at b2Impl b3Impl phiInProof
      refine mul_ne_zero (pow_ne_zero 4 b3Impl) (mul_ne_zero (pow_ne_zero 7 b2Impl) (pow_ne_zero 3 b1Impl)) ?_
      rw [← mul_pow (R.ρ R.root μ), pointSubmoduleLePow] at phiInProof
      linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G R.root).two, mul_zero, add_zero])) phiInProof
  · have algebraMapIdentity_6 : ∀ v, k v = R.ρ v 0 := fun v => (R.G v).xEqY_15 (by
      rw [← e6 v]
      simp only [map_add, map_mul, map_pow, map_one, map_zero]
      rw [R.z hf v]; ring)
    obtain ⟨g, cg, hg⟩ := key _ addSubgroupLam.aevalIff algebraMapIdentity_6
    refine (hs1 (ho e s g ce e0 singleIdentity cg ((R.ker _).2 fun v => ?_))).elim
    have := e4 v
    rw [hg v, algebraMapIdentity_6 v, R.z hf v] at this
    simp only [map_add, map_sub, map_mul, map_one, map_zero] at this ⊢
    exact sub_eq_zero.2 ((R.G v).xEqY_15 ((R.G v).xEqY_15 (by linear_combination this)))

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicOcticApproximation.TermT -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Arithmetic.FourTermSeventhPowers

theorem powIdentity_392 {B : Type} [CommRing B] (two : (2 : B) = 0) {t s r p m e y k l h w b c G i j x n Q N a d : B}
    (hQ : Q = s * (1 + t) + p * r * t + h * t) (hs : s ^ 2 + t + p ^ 2 * s - (e * Q + k * t ^ 2 + l * 1) = y * G)
    (hr : r ^ 2 = Q + n) (h4 : e ^ 2 + m = y ^ 2 * i) (h5 : k ^ 2 + l ^ 2 + h ^ 4 + m * (k + l) = y ^ 2 * j)
    (hx : m * p ^ 2 + e ^ 3 = y ^ 2 * x) (ha : a = 1 + t + p ^ 2 * (s + w)) (hd : d = b * t + c + p * r)
    (h0 : h = w + c) (hN : N = (t + m * (a + p ^ 2 * d)) * (1 + m * a)) (g1 : y ^ 2 * p = 0) (continuousLinearMapInProof : y ^ 2 * k = 0)
    (subgroupInProof_2 : y ^ 2 * l = 0) (decayLog : y ^ 2 * h = 0) (liftExistsNatGe : y ^ 2 * y = 0) (impLieMem : m * y = 0) (subDep_3 : m ^ 2 = 0) (finrankPosTransLe : m * n = 0)
    (hGBound : n ^ 2 = 0) (mulVecMulVecMulVecSmulMem_2 : (p ^ 2) ^ 2 * m = 0) :
    Q ^ 4 * N = y ^ 2 * (i * t ^ 4 * (1 + t) ^ 2 + j * t ^ 5 + x * s * t ^ 3 * (1 + t) ^ 3 + (1 + t) ^ 4 * G ^ 2 * t) +
      t ^ 7 * (1 + p ^ 4 * (s ^ 2 + p ^ 2 * r ^ 2 + h ^ 2) + k ^ 2 * t * N + e ^ 2 * (h ^ 2 + s ^ 2) + m * p ^ 2 * Q +
        m * k + m * a + m + m * p ^ 2 * b) +
      (t ^ 3 + p ^ 4 * t * s ^ 2 + l ^ 2 * N + e ^ 2 * (h ^ 2 * t ^ 3 + t * s ^ 2) + m * l * t ^ 3 +
        t ^ 2 * m * (a + p ^ 2 * d) + m * (1 + p ^ 2 * w) * t ^ 3) := by
  have q2Impl : Q ^ 2 = s ^ 2 * (1 + t) ^ 2 + p ^ 2 * r ^ 2 * t ^ 2 + h ^ 2 * t ^ 2 := by
    linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero])) (Q + s * (1 + t) + p * r * t + h * t) * hQ
  have q4Impl : Q ^ 4 = s ^ 4 * (1 + t) ^ 4 + p ^ 4 * Q ^ 2 * t ^ 4 + h ^ 4 * t ^ 4 := by
    linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero])) (Q ^ 2 + s ^ 2 * (1 + t) ^ 2 + p ^ 2 * r ^ 2 * t ^ 2 + h ^ 2 * t ^ 2) * q2Impl +
      p ^ 4 * t ^ 4 * ((r ^ 2 + Q + n) * hr + hGBound)
  have s4Impl : s ^ 4 = t ^ 2 + p ^ 4 * s ^ 2 + e ^ 2 * Q ^ 2 + k ^ 2 * t ^ 4 + l ^ 2 + y ^ 2 * G ^ 2 := by
    linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, neg_zero, sub_self])) (s ^ 2 + t + p ^ 2 * s + e * Q + k * t ^ 2 + l + y * G) * hs
  have hA : e ^ 2 * s ^ 2 = e ^ 2 * t + m * p ^ 2 * s + m * p ^ 2 * Q + y ^ 2 * x * s * (1 + t) + m * (k * t ^ 2 + l) := by
    linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, neg_zero, sub_self])) e ^ 2 * hs + (p ^ 2 * s + k * t ^ 2 + l + y * G) * h4 + i * (p * s * g1 + t ^ 2 * continuousLinearMapInProof + subgroupInProof_2 + G * liftExistsNatGe) +
      G * impLieMem + Q * hx + y ^ 2 * x * hQ + x * t * (r * g1 + decayLog)
  have hB : e ^ 2 * Q ^ 2 = e ^ 2 * s ^ 2 * (1 + t) ^ 2 + m * p ^ 2 * Q * t ^ 2 + e ^ 2 * h ^ 2 * t ^ 2 := by
    linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, neg_zero])) e ^ 2 * q2Impl + p ^ 2 * r ^ 2 * t ^ 2 * h4 + i * p * r ^ 2 * t ^ 2 * g1 + m * p ^ 2 * t ^ 2 * hr +
      p ^ 2 * t ^ 2 * finrankPosTransLe
  have hC : m * Q ^ 4 = m * (t ^ 2 * (1 + t) ^ 4 + k ^ 2 * t ^ 8 + l ^ 2) := by
    linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, sub_self])) m * q4Impl + m * (1 + t) ^ 4 * s4Impl + (Q ^ 2 * t ^ 4 + s ^ 2 * (1 + t) ^ 4) * mulVecMulVecMulVecSmulMem_2 + m * Q ^ 2 * (1 + t) ^ 4 * h4 +
      m * t ^ 4 * h5 + (Q ^ 2 * (1 + t) ^ 4 + (k + l) * t ^ 4) * subDep_3 +
      y * (i * Q ^ 2 * (1 + t) ^ 4 + j * t ^ 4 + G ^ 2 * (1 + t) ^ 4) * impLieMem
  have submoduleMatrix : N = t + m * (a * (1 + t) + p ^ 2 * d) := by linear_combination (norm := (ring_nf)) hN + a * (a + p ^ 2 * d) * subDep_3
  linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, sub_self])) (Q ^ 4 + k ^ 2 * t ^ 8 + l ^ 2) * submoduleMatrix + (a * (1 + t) + p ^ 2 * d) * hC + t * q4Impl + t * (1 + t) ^ 4 * s4Impl +
    p ^ 4 * t ^ 5 * q2Impl + t * (1 + t) ^ 4 * hB + t ^ 3 * (1 + t) ^ 2 * hA + t ^ 5 * h5 + t ^ 4 * (1 + t) ^ 2 * h4 +
    m * (t ^ 3 + t ^ 6) * ha + m * p ^ 2 * t ^ 6 * (hd + h0) + m * p ^ 2 * t ^ 5 * hQ

namespace submoduleCompletion
variable {κ : Type} [Field κ] {G : submoduleCompletion κ} {t s : κ} (ht : t ∉ G.C) (mvPolynomialSubring : s ^ 2 = t)
include ht mvPolynomialSubring
theorem logDetEqMax {c x : κ} {k : ℕ} (hc : c ∈ G.C) (hx : G.H t k x) (e : c = s * x) : c = 0 ∧ x = 0 := by
  obtain ⟨h1, h2⟩ := zero' ht (pow_mem hc 2) (hx.pow 2) (by rw [e, mul_pow, mvPolynomialSubring])
  exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2⟩
omit mvPolynomialSubring in
theorem aIdentity_97 {a b c : κ} (ha : a ∈ G.C) (hb : b ∈ G.C) (hc : c ∈ G.C)
    (e : a * (t * (1 + t) ^ 2) + b * t ^ 4 + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨h1, h2⟩ := zero' (k := 3) (x := a * (1 + t) ^ 2 + b * t ^ 3) ht hc (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | exact submoduleCompletion.H.ackMembership | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev G.two, mul_zero, neg_zero, sub_self])) e)
  obtain ⟨h3, h4⟩ := zero' (k := 2) (x := a * t + b * t ^ 2) ht ha (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev G.two, mul_zero, neg_zero, sub_self])) h2)
  rw [h3, zero_mul, zero_add] at h4
  exact ⟨h3, (mul_eq_zero.1 h4).resolve_right (pow_ne_zero 2 (detLogNeZero ht)), h1⟩
theorem detNeZMod {i j x g y y' u u' : κ} (hi : i ∈ G.C) (hj : j ∈ G.C) (hx : x ∈ G.C) (hs : G.H t 1 s) (hg : G.H t 2 g)
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u')
    (e1 : i * t ^ 4 * (1 + t) ^ 2 + j * t ^ 5 + x * s * t ^ 3 * (1 + t) ^ 3 + (1 + t) ^ 4 * g ^ 2 * t = t ^ 7 * y + y')
    (e2 : g ^ 4 * t = t ^ 7 * u + u') :
    ∃ c ∈ G.C, x = 0 ∧ g ^ 2 = i * (t * (1 + t) ^ 2) + c * t ^ 4 + (c + j) ∧ u = (i + c * t) ^ 2 := by
  have two := G.two
  obtain ⟨a, b, ha, hb, rfl, -, e3Impl⟩ := l2Impl ht hg hu hu' e2
  rw [e3Impl] at e1
  obtain ⟨z, hz⟩ : ∃ z, z = i * (1 + t) ^ 2 + j * t + a + t * b + t ^ 4 * a + t ^ 3 * y := ⟨_, rfl⟩
  have existsIsUnitFactorial : G.H t 6 z := by rw [hz]; ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | exact submoduleCompletion.H.ackMembership | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)
  have h1 := (equivEqZero (G := G) (t := t) (k := 7) (j := 0) (x := x * s * (1 + t) ^ 3 + t * z) (y := y' + t * b) (topInProof_8 3)
    (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | exact submoduleCompletion.H.ackMembership | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul)); decide))
    (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, sub_self])) e1 + t ^ 4 * hz)).toC
  have h2 := (logDetEqMax (k := 7) (x := x * (1 + t) ^ 3 + s * z) ht mvPolynomialSubring h1 (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | exact submoduleCompletion.H.ackMembership | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) (by linear_combination -z * mvPolynomialSubring)).2
  obtain ⟨rfl, -⟩ := logDetEqMax (k := 6) (x := z + x * s * (1 + t + t ^ 2)) ht mvPolynomialSubring hx (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | exact submoduleCompletion.H.ackMembership | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide))
    (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, neg_zero, sub_self])) h2 + x * (1 + t + t ^ 2) * mvPolynomialSubring)
  obtain ⟨c, hc, e4, e5⟩ := natDegreeNeEval ha hb hi hj hi (expLeNorm (y := y + t * a) (y' := y' + t * b) ht (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul)); decide)) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul)); decide))
    (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, neg_zero, sub_self])) e1))
  exact ⟨c, hc, rfl, by rw [e3Impl, e4, e5]; linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, neg_zero, sub_self])) two, by rw [e4]⟩
omit ht mvPolynomialSubring in
theorem powEqOne_8 (d : G.D) (h : G.v d (1 + t) < 1) : G.v d (t ^ 2) = 1 := by
  rw [map_pow, show t = 1 + (1 + t) by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev G.two, neg_zero])) G.two, Valuation.map_one_add_of_lt _ h, one_pow]
end submoduleCompletion

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
theorem nonnegativeBound_8 (c : subringInProof_32 K t) : ∃ (B : Type) (_ : CommRing B) (φ : subringInProof_32 K t →+* B), φ c = 0 ∧ ∀ g, φ g = 0 → pairedWronskianRatio g ≤ pairedWronskianRatio c :=
  ⟨subringInProof_32 K t ⧸ Ideal.span {c}, inferInstance, Ideal.Quotient.mk _,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self c), fun g h => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
      exact nonnegativeBound _ _⟩
theorem nonnegativeEqDet {f g : subringInProof_32 K t} (h : pairedWronskianRatio (f ^ 2) < pairedWronskianRatio (g ^ 2)) : pairedWronskianRatio f < pairedWronskianRatio g := by
  rw [primrecSuccNonneg_2, primrecSuccNonneg_2] at h; exact lt_of_pow_lt_pow_left₀ 2 (isOfFinOrderLeSpan _) h
theorem nonnegativeBound_2 {f g : subringInProof_32 K t} {n : ℕ} (hn : n ≠ 0) (h : pairedWronskianRatio (f ^ n) ≤ pairedWronskianRatio (g ^ n)) : pairedWronskianRatio f ≤ pairedWronskianRatio g := by
  rw [primrecSuccNonneg_2, primrecSuccNonneg_2] at h; exact le_of_pow_le_pow_left₀ hn (isOfFinOrderLeSpan _) h
theorem nonnegativeStrictBound {f g c : subringInProof_32 K t} (a : pairedWronskianRatio f < pairedWronskianRatio c) (b : pairedWronskianRatio g ≤ pairedWronskianRatio c) : pairedWronskianRatio (f * g) < pairedWronskianRatio (c ^ 2) := by
  rw [primrecSuccNonneg_2, pow_two]
  exact (primrecSuccNonneg_3 f g).trans_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos a b (isOfFinOrderLeSpan _) ((isOfFinOrderLeSpan _).trans_lt a))
theorem addSubgroupLam.up {c f g : subringInProof_32 K t} (h : addSubgroupLam c) (h0 : c ≠ 0) (a : pairedWronskianRatio f < pairedWronskianRatio g) : pairedWronskianRatio (c * f) < pairedWronskianRatio (c * g) := by
  rw [h.primrecSuccNonneg_3, h.primrecSuccNonneg_3]; exact mul_lt_mul_of_pos_left a (nonnegativePos h0)
theorem RealDepData.powEqAdd_6 [IsAlgClosed K] (C : RealDepData K t) {φ : subringInProof_32 K t} (h : addSubgroupLam φ) : ∃ b, addSubgroupLam b ∧ b ^ 2 = 1 + φ * b := by
  obtain ⟨y, subIffAsIdeal, hy, h1⟩ : ∃ y, addSubgroupLam y ∧ y ^ 2 = φ ^ 2 + 4 ∧ pairedWronskianRatio (φ + y) ≤ pairedWronskianRatio (2 : subringInProof_32 K t) := by
    obtain ⟨y, subIffAsIdeal, hy⟩ := (show addSubgroupLam (φ ^ 2 + 4) by (repeat' with_reducible first | assumption | apply addSubgroupLam.add | apply addSubgroupLam.pow | exact addSubgroupLam.contDiffAtEqFderiv_2 _)).pNeNatDegree two_pos
    by_contra b
    have b1Impl : pairedWronskianRatio (2 : subringInProof_32 K t) < pairedWronskianRatio (φ + y) := lt_of_not_ge fun z => b ⟨y, subIffAsIdeal, hy, z⟩
    have b2Impl : pairedWronskianRatio (2 : subringInProof_32 K t) < pairedWronskianRatio (φ + -y) := lt_of_not_ge fun z => b ⟨-y, subIffAsIdeal.existsCharZeroIsAlgClosed, by rw [neg_sq, hy], z⟩
    have := mul_lt_mul'' b1Impl b2Impl (isOfFinOrderLeSpan _) (isOfFinOrderLeSpan _)
    rw [← (addSubgroupLam.contDiffAtEqFderiv_2 2).primrecSuccNonneg_3, ← (h.add subIffAsIdeal).primrecSuccNonneg_3, ← nonnegativeIdentity,
      show (φ + y) * (φ + -y) = -(2 * 2) by linear_combination -hy] at this
    exact this.false
  obtain ⟨b, hb, cbImpl, -⟩ := (addSubgroupLam.contDiffAtEqFderiv_2 2).mulIdentity_10 h1
  exact ⟨b, cbImpl (h.add subIffAsIdeal), mul_left_cancel₀ (pow_ne_zero 2 C.valueNeZero_38) (by
    linear_combination hy - (y - φ + 2 * b) * hb)⟩

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicOcticApproximation.TermA -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

namespace submoduleCompletion
variable {κ : Type} [Field κ] {G : submoduleCompletion κ}

theorem qEqMul {t S S' J q e e' : κ} (ht : t ∉ G.C) (hJImpl : J ∈ G.C) (hS : G.H t 1 S) (hS' : G.H t 1 S')
    (hq : G.H t 2 q) (he : G.H t 2 e) (heImpl : G.H t 2 e') (r1 : e' = S * q) (r2 : t * e = S' * q)
    (c1 : S ^ 2 + J * S = (1 + t) ^ 2) (c2 : S' ^ 2 + J * S' * t = (1 + t) ^ 2) :
    ∃ c ∈ G.C, q = c * t ∧ e = c * S' := by
  have t0 : t ≠ 0 := detLogNeZero ht
  have h1 : G.H t 1 q := equivEqZero (topInProof_45 2) hq (j := 1) (y := e' * (S + J))
    ((heImpl.mul (hS.add (H.comapIdentity hJImpl))).mono (by norm_num)) (by linear_combination (S + J) * r1 + q * c1)
  obtain ⟨r, rfl⟩ : ∃ r, q = r * t := ⟨q / t, (div_mul_cancel₀ q t0).symm⟩
  have key : r * (1 + t) ^ 2 = e * (S' + J * t) := by
    refine mul_left_cancel₀ t0 ?_
    linear_combination (-(S' + J * t)) * r2 - r * t * c2
  have hr : G.H t 0 r := fun d => by
    rw [pow_zero]
    rcases lt_or_ge 1 (G.v d t) with b | b
    · have a := h1 d
      rw [max_eq_right b.le, pow_one] at a
      have hZeroLtOneDistinct : G.v d t ≠ 0 := (zero_lt_one.trans b).ne'
      calc G.v d r = G.v d (r * t) * (G.v d t)⁻¹ := by rw [map_mul, mul_assoc, mul_inv_cancel₀ hZeroLtOneDistinct, mul_one]
        _ ≤ G.v d t * (G.v d t)⁻¹ := mul_le_mul' a le_rfl
        _ = 1 := mul_inv_cancel₀ hZeroLtOneDistinct
    · rcases lt_or_ge (G.v d (1 + t)) 1 with c | c
      · have fderivEqAdd : G.v d t = 1 := by
          refine le_antisymm b ?_
          have := (G.v d).map_sub (1 + t) t
          rw [add_sub_cancel_right, map_one] at this
          exact (le_max_iff.1 this).resolve_left (not_le.2 c)
        have a := h1 d
        rw [fderivEqAdd, max_self, pow_one, map_mul, fderivEqAdd, mul_one] at a
        exact a
      · have a := congrArg (G.v d) key
        rw [map_mul, map_mul, map_pow] at a
        have e1 : G.v d e ≤ 1 := by simpa [max_eq_left b] using he d
        have s1 : G.v d (S' + J * t) ≤ 1 := by
          refine (G.v d).map_add_le ?_ ?_
          · simpa [max_eq_left b] using hS' d
          · rw [map_mul]; exact mul_le_one' (G.const d J hJImpl) b
        calc G.v d r = G.v d r * 1 := (mul_one _).symm
          _ ≤ G.v d r * G.v d (1 + t) ^ 2 := mul_le_mul' le_rfl (by rw [pow_two]; simpa using mul_le_mul' c c)
          _ = G.v d e * G.v d (S' + J * t) := a
          _ ≤ 1 := mul_le_one' e1 s1
  refine ⟨r, H.toC hr, rfl, mul_left_cancel₀ t0 ?_⟩
  linear_combination r2
end submoduleCompletion

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
theorem toSubringEqAlgebraMap {c : K} {h : ‖c‖ ≤ 1} : ((toSubringInProof c h : (subringInProof_32 K t)) : F) = algebraMap K F c := rfl
theorem tIdentity_18 : (((sumIffAeval K t) : (subringInProof_32 K t)) : F) = t := rfl

theorem nonnegativeLeR_2 {f c w : (subringInProof_32 K t)} {r : ℝ} (hc : pairedWronskianRatio c ≤ r) (hw : pairedWronskianRatio w ≤ r ^ 2) (h : pairedWronskianRatio (f ^ 2 + c * f - w) < r ^ 2)
    (hr : 0 ≤ r) : pairedWronskianRatio f ≤ r := by
  by_contra b
  push Not at b
  have existsNumberFieldFinrank : pairedWronskianRatio (f ^ 2) = pairedWronskianRatio f ^ 2 := primrecSuccNonneg_2 f 2
  have b2Impl : r ^ 2 < pairedWronskianRatio (f ^ 2) := by rw [existsNumberFieldFinrank]; nlinarith
  have e2 : pairedWronskianRatio (f ^ 2 + c * f - w) = pairedWronskianRatio (f ^ 2) := nonnegativeIdentity_2 (by
    have e3Impl : f ^ 2 + c * f - w - f ^ 2 = c * f - w := by ring
    rw [e3Impl]
    refine nonnegativeLtR_2 (lt_of_le_of_lt (primrecSuccNonneg_3 c f) ?_) (lt_of_le_of_lt hw b2Impl)
    rw [existsNumberFieldFinrank]; nlinarith [isOfFinOrderLeSpan f, isOfFinOrderLeSpan c])
  linarith

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicOcticApproximation.RealDepDataTermA -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.RealDepData
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
theorem nonnegativeBound_7 (C : RealDepData K t) {ev argInProof kkImpl hHkIdentity_2 : (subringInProof_32 K t)} (comapIffValuation : addSubgroupLam ev) (cjImpl : addSubgroupLam argInProof) (matrixInProof_23 : addSubgroupLam kkImpl) (computableInProof_146 : addSubgroupLam hHkIdentity_2) {m : ℝ}
    (v0 : ev ≠ 0) (hj : pairedWronskianRatio argInProof ≤ pairedWronskianRatio ev) (hm : 0 ≤ m)
    (hA : pairedWronskianRatio ((C.z - 1) ^ 2 + argInProof * (C.z - 1) - (ev * (1 + (sumIffAeval K t))) ^ 2) < pairedWronskianRatio ev ^ 2)
    (hB : pairedWronskianRatio ((C.x - (sumIffAeval K t)) ^ 2 + argInProof * (C.x - (sumIffAeval K t)) * (sumIffAeval K t) - (ev * (1 + (sumIffAeval K t))) ^ 2) < pairedWronskianRatio ev ^ 2)
    (h12 : pairedWronskianRatio ((sumIffAeval K t) * C.x' - C.x * C.t' - kkImpl * C.x * (sumIffAeval K t)) ≤ m)
    (ltTransPolynomialIdentityLt : pairedWronskianRatio (C.z' - hHkIdentity_2 * C.z) ≤ m) :
    ∃ γ, addSubgroupLam γ ∧ pairedWronskianRatio (C.p - (γ + kkImpl - hHkIdentity_2) * C.x * C.z) ≤ m / pairedWronskianRatio ev := by
  have vp : 0 < pairedWronskianRatio ev := nonnegativePos v0
  have hT : ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v (sumIffAeval K t) ≠ 0 := fun R v e => R.submoduleMembership_4 v (by rw [e]; exact (R.G v).C.zero_mem)
  have hw2Impl : pairedWronskianRatio ((ev * (1 + (sumIffAeval K t))) ^ 2) ≤ pairedWronskianRatio ev ^ 2 := by
    rw [primrecSuccNonneg_2]; exact pow_le_pow_left₀ (isOfFinOrderLeSpan _) (nonnegativeBound _ _) 2
  have mvPolynomialInProof_10 := C.mvPolynomialInProof_10
  have existsIsUnitFactorial := C.existsIsUnitFactorial
  have valuationLtIsAlgebraic : subgroupEquiv 1 (C.z - 1) := by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | assumption | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership | apply subgroupEquiv.intermediateFieldGt)); decide)
  have gs' : subgroupEquiv 1 (C.x - (sumIffAeval K t)) := by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.intermediateFieldGt)); decide)
  obtain ⟨S, eSImpl, -, univIdentityMemSpan⟩ := comapIffValuation.mulIdentity_10 (nonnegativeLeR_2 hj hw2Impl hA (isOfFinOrderLeSpan _))
  obtain ⟨S', hMatrixIdentity_30, -, hMulIdentityArg⟩ := comapIffValuation.mulIdentity_10 (nonnegativeLeR_2 (f := C.x - (sumIffAeval K t)) (c := argInProof * (sumIffAeval K t)) (w := (ev * (1 + (sumIffAeval K t))) ^ 2)
    ((nonnegativeBound _ _).trans hj) hw2Impl ((congrArg pairedWronskianRatio (by ring)).trans_lt hB) (isOfFinOrderLeSpan _))
  obtain ⟨J, finiteIndexInProof_19, subringInProof_20, -⟩ := comapIffValuation.mulIdentity_10 hj
  have subringInProof_20 := subringInProof_20 cjImpl
  have hGt_44 := univIdentityMemSpan 1 valuationLtIsAlgebraic
  have hGsIdentity := hMulIdentityArg 1 gs'
  have c1 : pairedWronskianRatio (S ^ 2 + J * S - (1 + (sumIffAeval K t)) ^ 2) < 1 := (comapIffValuation.pow 2).nonnegativeLtOne (by
    rw [primrecSuccNonneg_2]; refine (congrArg pairedWronskianRatio ?_).trans_lt hA; rw [eSImpl, finiteIndexInProof_19]; ring)
  have c2 : pairedWronskianRatio (S' ^ 2 + J * S' * (sumIffAeval K t) - (1 + (sumIffAeval K t)) ^ 2) < 1 := (comapIffValuation.pow 2).nonnegativeLtOne (by
    rw [primrecSuccNonneg_2]; refine (congrArg pairedWronskianRatio ?_).trans_lt hB; rw [hMatrixIdentity_30, finiteIndexInProof_19]; ring)
  have gt' := C.gt'
  obtain ⟨γ, hCommuteEqUnits, -, hopt⟩ := C.nonnegativeLtOne_2 (k := 2) (f := (sumIffAeval K t)) (g := C.t') (subgroupEquiv.mono subgroupEquiv.sumIffAeval (by norm_num)) hT gt'
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C.t' - γ * (sumIffAeval K t) := ⟨_, rfl⟩
  have matrixGeneralLinearGroup_3 : subgroupEquiv 2 Q := by rw [hQ]; ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul)); decide)
  have hOneMulVecIdentity : (sumIffAeval K t) * (C.x' - (γ + kkImpl) * C.x - Q) = (C.x - (sumIffAeval K t)) * Q + ((sumIffAeval K t) * C.x' - C.x * C.t' - kkImpl * C.x * (sumIffAeval K t)) := by
    linear_combination (-C.x) * hQ
  have hBoundedDegreeIdentity_2 : (C.z * C.t' - (sumIffAeval K t) * C.z') - (γ - hHkIdentity_2) * (sumIffAeval K t) * C.z - Q = (C.z - 1) * Q - (sumIffAeval K t) * (C.z' - hHkIdentity_2 * C.z) := by
    linear_combination (-C.z) * hQ
  have hN : pairedWronskianRatio Q * pairedWronskianRatio ev ≤ m := by
    by_contra hN
    push Not at hN
    obtain ⟨c0, hMulNeDivNeZero, hNonnegativeIdentity_6⟩ := nonnegativeIdentity_4 Q
    have LatticeSubmoduleCondition : 0 < pairedWronskianRatio Q := by nlinarith [isOfFinOrderLeSpan Q]
    have hAddEqAddBound : c0 ≠ 0 := nonnegativeNeZero (by rw [hNonnegativeIdentity_6]; exact LatticeSubmoduleCondition)
    obtain ⟨q, hq0Impl, -, algebraMapIffMul⟩ := hMulNeDivNeZero.mulIdentity_10 hNonnegativeIdentity_6.ge
    have hGt_30 := algebraMapIffMul 2 matrixGeneralLinearGroup_3
    have instValuationSubringMax : pairedWronskianRatio q = 1 := by
      have h := hMulNeDivNeZero.primrecSuccNonneg_3 q
      rw [← hq0Impl, hNonnegativeIdentity_6] at h
      exact mul_left_cancel₀ LatticeSubmoduleCondition.ne' (h.symm.trans (mul_one _).symm)
    have twoInProof_3 : addSubgroupLam (c0 * ev) := hMulNeDivNeZero.mul comapIffValuation
    have hDvd_3 : pairedWronskianRatio (c0 * ev) = pairedWronskianRatio Q * pairedWronskianRatio ev := by rw [hMulNeDivNeZero.primrecSuccNonneg_3, hNonnegativeIdentity_6]
    have hPowEqBy_194 : m < pairedWronskianRatio (c0 * ev) := by rw [hDvd_3]; exact hN
    have subgroupEquiv_10 := C.subgroupEquiv_10
    have hLocEqVIdentity : subgroupEquiv 2 ((C.z * C.t' - (sumIffAeval K t) * C.z') - (γ - hHkIdentity_2) * (sumIffAeval K t) * C.z - Q) := by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul)); decide)
    have hNonnegativeEqBy_15 : pairedWronskianRatio ((C.z * C.t' - (sumIffAeval K t) * C.z') - (γ - hHkIdentity_2) * (sumIffAeval K t) * C.z - Q) ≤ pairedWronskianRatio (c0 * ev) := by
      rw [hBoundedDegreeIdentity_2, eSImpl, hq0Impl]
      exact nonnegativeLeR ((congrArg pairedWronskianRatio (by ring : ev * S * (c0 * q) = (c0 * ev) * (S * q))).trans_le (nonnegativeBound _ _))
        ((nonnegativeBound_3 _ _).trans (ltTransPolynomialIdentityLt.trans hPowEqBy_194.le))
    obtain ⟨e', ee', -, ge'⟩ := twoInProof_3.mulIdentity_10 hNonnegativeEqBy_15
    have hGeIdentity := ge' 2 hLocEqVIdentity
    have r1 : pairedWronskianRatio (e' - S * q) < 1 := twoInProof_3.nonnegativeLtOne ((congrArg pairedWronskianRatio (show (c0 * ev) * (e' - S * q) =
        -((sumIffAeval K t) * (C.z' - hHkIdentity_2 * C.z)) by linear_combination hBoundedDegreeIdentity_2 - ee' + Q * eSImpl + ev * S * hq0Impl)).trans_lt
      (by rw [nonnegativeIdentity]; exact ((nonnegativeBound_3 _ _).trans ltTransPolynomialIdentityLt).trans_lt hPowEqBy_194))
    have subgroupEquiv_9 := C.subgroupEquiv_9
    have inlInProof_2 : subgroupEquiv 2 (C.x' - (γ + kkImpl) * C.x - Q) := by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | apply subgroupEquiv.add | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul)); decide)
    have cardFactorial_2 : pairedWronskianRatio (C.x' - (γ + kkImpl) * C.x - Q) ≤ pairedWronskianRatio (c0 * ev) := by
      rw [← C.mvPolynomialIffMatrix hT, hOneMulVecIdentity, hMatrixIdentity_30, hq0Impl]
      exact addGt_3 ((congrArg pairedWronskianRatio (by ring : ev * S' * (c0 * q) = (c0 * ev) * (S' * q))).trans_le (nonnegativeBound _ _))
        (h12.trans hPowEqBy_194.le)
    obtain ⟨e, eeImpl, -, ge⟩ := twoInProof_3.mulIdentity_10 cardFactorial_2
    have hInlIdentity_61 := ge 2 inlInProof_2
    have r2 : pairedWronskianRatio ((sumIffAeval K t) * e - S' * q) < 1 := twoInProof_3.nonnegativeLtOne ((congrArg pairedWronskianRatio (show (c0 * ev) * ((sumIffAeval K t) * e - S' * q) =
        (sumIffAeval K t) * C.x' - C.x * C.t' - kkImpl * C.x * (sumIffAeval K t) by linear_combination (-(sumIffAeval K t)) * eeImpl + hOneMulVecIdentity + Q * hMatrixIdentity_30 + ev * S' * hq0Impl)).trans_lt
      (h12.trans_lt hPowEqBy_194))
    obtain ⟨w, hw⟩ : ∃ w, w = e * (S' + J * (sumIffAeval K t)) + e' * (S + J) := ⟨_, rfl⟩
    have subInProof_6 : subgroupEquiv 3 w := by rw [hw]; ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.add | apply subgroupEquiv.mul)); decide)
    obtain ⟨R, ⟨o, addBoundMinpolyIdentity, hq, hPowIdentity_11, he, heImpl, hS, hS'⟩⟩ := C.red [(2, q), (3, w), (2, e), (2, e'), (1, S), (1, S')]
      ⟨hGt_30, subInProof_6, hInlIdentity_61, hGeIdentity, hGt_44, hGsIdentity⟩
    have hq : R.ValuationCondition 2 fun x => R.ρ x q := hq
    have hPowIdentity_11 : R.ValuationCondition 3 fun x => R.ρ x w := hPowIdentity_11
    have he : R.ValuationCondition 2 fun x => R.ρ x e := he
    have heImpl : R.ValuationCondition 2 fun x => R.ρ x e' := heImpl
    have hS : R.ValuationCondition 1 fun x => R.ρ x S := hS
    have hS' : R.ValuationCondition 1 fun x => R.ρ x S' := hS'
    have key : ∀ x, ∃ c ∈ (R.G x).C, R.ρ x q = c * R.T x ∧ R.ρ x e = c * R.ρ x S' := fun x => by
      have a1 := R.z r1 x
      have a2 := R.z r2 x
      have a3 := R.z c1 x
      have a4Impl := R.z c2 x
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a2 a3 a4Impl
      exact submoduleCompletion.qEqMul (R.submoduleMembership_4 x) (KillingFormToSubmoduleCondition.comapIdentity subringInProof_20 x) (hS.1 x) (hS'.1 x) (hq.1 x) (he.1 x) (heImpl.1 x)
        (sub_eq_zero.1 a1) (sub_eq_zero.1 a2) (sub_eq_zero.1 a3) (sub_eq_zero.1 a4Impl)
    choose κ hEvalIdentity_17 hκ using key
    have hwx : ∀ x, R.ρ x w = κ x * (1 + R.T x) ^ 3 := fun x => by
      have a1 := R.z r1 x
      have a3 := R.z c1 x
      have a4Impl := R.z c2 x
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a3 a4Impl
      rw [hw]
      simp only [map_add, map_mul]
      linear_combination (R.ρ x S' + R.ρ x J * R.T x) * (hκ x).2 + (R.ρ x S + R.ρ x J) * a1 +
        R.ρ x S * (R.ρ x S + R.ρ x J) * (hκ x).1 + κ x * a4Impl + κ x * R.T x * a3
    obtain ⟨g, cg, hg⟩ := KillingFormToSubmoduleCondition.existsLtOrGeValuation (j := 2) (k := 3) (y := fun x => R.T x) o addBoundMinpolyIdentity hEvalIdentity_17 0 0
      (KillingFormToSubmoduleCondition.ValuationCondition.up o addBoundMinpolyIdentity (by norm_num))
      (fun x d h => by
        refine le_antisymm ?_ ?_
        · have := ((R.G x).v d).map_sub (1 + R.T x) 1
          rw [add_sub_cancel_left, map_one] at this
          exact this.trans (max_le h.le le_rfl)
        · have := ((R.G x).v d).map_sub (1 + R.T x) (R.T x)
          rw [add_sub_cancel_right, map_one] at this
          exact (le_max_iff.1 this).resolve_left (not_le.2 h))
      (hq.congr fun x => by rw [(hκ x).1]; ring)
      (hPowIdentity_11.congr fun x => by rw [hwx x]; ring)
    have z1Impl : pairedWronskianRatio (q - g * (sumIffAeval K t)) < 1 := (R.ker _).2 fun x => by
      rw [map_sub, map_mul, (hκ x).1, ← hg x]; exact sub_self _
    exact (hopt c0 q g hMulNeDivNeZero hAddEqAddBound (by rw [← hQ, hq0Impl]) cg z1Impl).ne instValuationSubringMax
  have mm : m ≤ m / pairedWronskianRatio ev := by rw [le_div_iff₀ vp]; nlinarith [succGt ev]
  have hQb : pairedWronskianRatio Q ≤ m / pairedWronskianRatio ev := by rw [le_div_iff₀ vp]; exact hN
  have hEb : pairedWronskianRatio (C.x' - (γ + kkImpl) * C.x - Q) ≤ m / pairedWronskianRatio ev := by
    rw [← C.mvPolynomialIffMatrix hT, hOneMulVecIdentity, hMatrixIdentity_30]
    refine addGt_3 ?_ (h12.trans mm)
    calc pairedWronskianRatio (ev * S' * Q) ≤ pairedWronskianRatio ev * pairedWronskianRatio Q := (primrecSuccNonneg_3 _ _).trans (mul_le_mul_of_nonneg_right (nonnegativeBound _ _) (isOfFinOrderLeSpan _))
      _ ≤ m := by rw [mul_comm]; exact hN
      _ ≤ m / pairedWronskianRatio ev := mm
  refine ⟨γ, hCommuteEqUnits, ?_⟩
  have hEvalDistinctEqPull : C.p - (γ + kkImpl - hHkIdentity_2) * C.x * C.z =
      C.z * (Q + (C.x' - (γ + kkImpl) * C.x - Q)) - C.x * (C.z' - hHkIdentity_2 * C.z) := by
    rw [C.hp]; ring
  rw [hEvalDistinctEqPull]
  exact nonnegativeLeR ((nonnegativeBound_3 _ _).trans (addGt_3 hQb hEb)) ((nonnegativeBound_3 _ _).trans (ltTransPolynomialIdentityLt.trans mm))

end Arithmetic.TwoAdicEighthPowers.RealDepData
end
end
