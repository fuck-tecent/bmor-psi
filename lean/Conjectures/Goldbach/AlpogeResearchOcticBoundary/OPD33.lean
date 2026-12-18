import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD32

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.Submodule -/
section
noncomputable section
namespace Arithmetic.FourTermEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField
namespace submoduleInProof_516

theorem lamIdentity_100 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hClosedBallMembership : X ≠ 0) (hPrimrecSuccEqZero_3 : primrecSucc X = 0)
    (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) (hnb : eighthPowerGapRatio S.finsuppStrictBound c = firstPairValuationRatio S.finsuppStrictBound c ^ 8)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound c ^ 2 * firstPairValuationRatio S.finsuppStrictBound c ^ 2) (hradImpl : ToMultisetCondition D S.finsuppStrictBound S.δ0 c)
    (hG : pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c < X) (d : S.Dir) (h01Impl : S.w d (c 0) = S.w d (c 1))
    (_hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d (submoduleInProof_673 D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) < X ∧
      S.w d (submoduleInProof_673 D c) = S.w d ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) := by
  have key := lamIdentity_136 D c hc
  obtain ⟨-, -, hA1, isCoprimeAlgebraMap_2, hX', hDA, -⟩ :=
    lamIdentity_135 S c X hc heq hClosedBallMembership hem hnb hX hradImpl hG d h01Impl
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  set A := c 0 / c 1 with hAEqAdd
  set h := c 1 / c 3 with isLocalInProof
  set la := lam D c with lamInProof_122
  have hw2Impl : S.finsuppStrictBound 2 < 1 := (algebraMapMapOfNatLt_2 S d).2
  have step : ∀ x : F, S.finsuppStrictBound x = 1 → S.finsuppStrictBound (x + 2) = 1 := fun x hx => by
    rw [S.finsuppStrictBound.map_add_eq_of_lt_left (hx ▸ hw2Impl)]; exact hx
  have e1 : S.finsuppStrictBound (A + 1) = 1 := by
    have := step _ isCoprimeAlgebraMap_2; rwa [show A - 1 + 2 = A + 1 by ring] at this
  have e2 : S.finsuppStrictBound (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, S.finsuppStrictBound.map_mul, isCoprimeAlgebraMap_2, e1, one_mul]
  have e3Impl : S.finsuppStrictBound (A ^ 4 - 1) = 1 := by
    have := step _ e2
    rw [show A ^ 2 - 1 + 2 = A ^ 2 + 1 by ring] at this
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, S.finsuppStrictBound.map_mul, e2, this, one_mul]
  have hM0Impl : S.finsuppStrictBound (h ^ 4 * la ^ 2 * (A ^ 4 - 1)) = X := by
    rw [S.finsuppStrictBound.map_mul, hX', e3Impl, mul_one]
  have hu : 0 < S.finsuppStrictBound la := lt_of_le_of_lt zero_le hDA
  have hH : 0 < S.finsuppStrictBound (h ^ 4) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 4 hh))
  have hA2 : S.finsuppStrictBound (2 * A ^ 2 + A + 1) ≤ 1 := by
    refine (S.finsuppStrictBound.map_add _ _).trans (max_le ((S.finsuppStrictBound.map_add _ _).trans (max_le ?_ ?_))
      S.finsuppStrictBound.map_one.le)
    · rw [S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_pow, hA1, one_pow, mul_one]; exact hw2Impl.le
    · exact hA1.le
  have hu2 : S.finsuppStrictBound 2 * S.finsuppStrictBound la ^ 2 < S.finsuppStrictBound la ^ 2 := mul_lt_of_lt_one_left (pow_pos hu 2) hw2Impl
  have hS : S.finsuppStrictBound (2 * (la ^ 2 * ((A + 1) * (2 * A ^ 2 + A + 1))) +
      2 * (la * (A + 1) ^ 3 * D A) + (A + 1) ^ 2 * D A ^ 2) < S.finsuppStrictBound la ^ 2 := by
    refine S.finsuppStrictBound.map_add_lt (S.finsuppStrictBound.map_add_lt ?_ ?_) ?_
    · rw [S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_pow, S.finsuppStrictBound.map_mul, e1, one_mul]
      exact lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_right' hA2) _) hu2
    · rw [S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_pow, e1, one_pow, mul_one]
      refine lt_of_le_of_lt (mul_le_mul_right (mul_le_mul_right hDA.le _) _) ?_
      rw [← pow_two]; exact hu2
    · rw [S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_pow, S.finsuppStrictBound.map_pow, e1, one_pow, one_mul]
      exact pow_lt_pow_left₀ hDA zero_le (by norm_num)
  have he0 : S.finsuppStrictBound (submoduleInProof_673 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) < X := by
    rw [key, ← hX', S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_mul (h ^ 4)]
    exact mul_lt_mul_of_pos_left (hS.trans_eq (S.finsuppStrictBound.map_pow la 2).symm) hH
  have hNeIdentity : h ^ 4 * la ^ 2 * (A ^ 4 - 1) ≠ 0 := fun h0 => hClosedBallMembership (by rw [← hM0Impl, h0, map_zero])
  have hSubmoduleIdentity_143 : submoduleInProof_673 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1) = 0 ∨
      logLeNatAbs (S.w d (submoduleInProof_673 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1))) < logLeNatAbs X := by
    by_cases he : submoduleInProof_673 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1) = 0
    · exact Or.inl he
    right
    rw [S.size]
    exact ltTrichotomyAbsurdLt_2 ((Valuation.ne_zero_iff _).mpr he) hClosedBallMembership (by rw [S.hPrimrecSuccEqZero, hPrimrecSuccEqZero_3]) he0
  have hlt1 : S.w d (submoduleInProof_673 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) < X := by
    apply xLtY_18 hClosedBallMembership
    rcases hSubmoduleIdentity_143 with he | he
    · left; rw [he, map_zero]
    · exact Or.inr he
  refine ⟨hlt1, ?_⟩
  have hlt2 : S.w d (submoduleInProof_673 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) <
      S.w d (h ^ 4 * la ^ 2 * (A ^ 4 - 1)) := by
    apply xLtY_18 ((Valuation.ne_zero_iff _).mpr hNeIdentity)
    rcases hSubmoduleIdentity_143 with he | he
    · left; rw [he, map_zero]
    · right; rw [S.size d (h ^ 4 * la ^ 2 * (A ^ 4 - 1)), hM0Impl]; exact he
  rw [show submoduleInProof_673 D c = h ^ 4 * la ^ 2 * (A ^ 4 - 1) + (submoduleInProof_673 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1))
    by ring]
  exact (S.w d).map_add_eq_of_lt_left hlt2

theorem valueNeg_5 {x : Γ} (hx : x ≠ 0) (ho : primrecSucc x = 0) (h1 : x < 1) :
    logLeNatAbs x < 0 := by
  have hl1Impl : logLeNatAbs (1 : Γ) = 0 := by
    have := mulEqAdd_164 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at this; linarith
  have hPrimrecSuccIdentity : primrecSucc (1 : Γ) = 0 := by
    have := primrecSuccIdentity_216 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at this; omega
  have hle := absurdNotLeLe_2 hx h1.le
  rw [hl1Impl] at hle
  rcases hle.lt_or_eq with h | h
  · exact h
  · exact absurd (xEqY_66 hx one_ne_zero (by rw [h, hl1Impl]) (by rw [ho, hPrimrecSuccIdentity]))
      h1.ne

theorem valueEqZero_1331 : logLeNatAbs (1 : Γ) = 0 := by
  have := mulEqAdd_164 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
  rw [one_mul] at this; linarith

theorem lamLtMax {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hClosedBallMembership : X ≠ 0) (hPrimrecSuccEqZero_3 : primrecSucc X = 0)
    (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) (hnb : eighthPowerGapRatio S.finsuppStrictBound c = firstPairValuationRatio S.finsuppStrictBound c ^ 8)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound c ^ 2 * firstPairValuationRatio S.finsuppStrictBound c ^ 2) (hradImpl : ToMultisetCondition D S.finsuppStrictBound S.δ0 c)
    (hG : pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c < X) (d : S.Dir) (h01Impl : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d ((c 1 / c 3) ^ 4 * lam D c ^ 2) *
        max (S.w d (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (S.w d 4) (S.w d ((c 0 / c 1) ^ 8 - 1))) <
      max X (S.w d (submoduleInProof_673 D c)) := by
  obtain ⟨-, -, -, hA1, hP, -, -⟩ :=
    lamIdentity_135 S c X hc heq hClosedBallMembership hem hnb hX hradImpl hG d h01Impl
  have hI := (lamIdentity_100 S c X hc heq hClosedBallMembership hPrimrecSuccEqZero_3 hem hnb hX hradImpl hG d h01Impl hA).2
  obtain ⟨h2InProof_3, memComplSingletonIff⟩ := algebraMapMapOfNatLt_2 S d
  set A := c 0 / c 1 with hAEqAdd
  set Q := (c 1 / c 3) ^ 4 * lam D c ^ 2 with hQ
  have hne2 : S.finsuppStrictBound (2 : F) ≠ 0 := by
    intro h; rw [h] at memComplSingletonIff
    have ofMulPow_2 : (2 : F) ≠ 0 := by
      have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
      rw [this]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
    exact ofMulPow_2 ((Valuation.zero_iff _).mp h)
  have hLogEqBy_38 : logLeNatAbs (S.finsuppStrictBound 2) < 0 := valueNeg_5 hne2 (S.hPrimrecSuccEqZero 2) memComplSingletonIff
  have hd2Impl : S.w d (2 : F) ≠ 0 := by rw [h2InProof_3]; exact hne2
  have haddImpl : ∀ g : F, S.w d g ≠ 0 → logLeNatAbs (S.w d g) = 0 → S.w d (g + 2) = S.w d g := by
    intro g hg hl
    apply Valuation.map_add_eq_of_lt_left
    exact xLtY_18 hg (Or.inr (by rw [h2InProof_3, hl]; exact hLogEqBy_38))
  have hu0 : S.w d (A - 1) ≠ 0 := by
    intro h
    have : A - 1 = 0 := (Valuation.zero_iff _).mp h
    rw [this, map_zero] at hA1; exact zero_ne_one hA1
  have hul : logLeNatAbs (S.w d (A - 1)) = 0 := by
    rw [S.size d, hA1]; exact valueEqZero_1331
  set u := S.w d (A - 1) with hu
  have hAddIdentity_134 : S.w d (A + 1) = u := by
    rw [show A + 1 = (A - 1) + 2 by ring]; exact haddImpl _ hu0 hul
  have hPowIdentity_659 : S.w d (A ^ 2 - 1) = u ^ 2 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, hAddIdentity_134, sq]
  have hLeAddSelfIdentity : u ^ 2 ≠ 0 := pow_ne_zero _ hu0
  have hPowIdentity_489 : logLeNatAbs (u ^ 2) = 0 := by
    rw [sq, mulEqAdd_164 hu0 hu0, hul]; simp
  have hPowIdentity_965 : S.w d (A ^ 2 + 1) = u ^ 2 := by
    rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring, haddImpl _ (by rw [hPowIdentity_659]; exact hLeAddSelfIdentity)
      (by rw [hPowIdentity_659]; exact hPowIdentity_489), hPowIdentity_659]
  have hPowIdentity_408 : S.w d (A ^ 4 - 1) = u ^ 2 * u ^ 2 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, hPowIdentity_659, hPowIdentity_965]
  set v := S.w d (A ^ 4 - 1) with hvImpl
  have hv0Impl : v ≠ 0 := by rw [hPowIdentity_408]; exact mul_ne_zero hLeAddSelfIdentity hLeAddSelfIdentity
  have hvl : logLeNatAbs v = 0 := by rw [hPowIdentity_408, mulEqAdd_164 hLeAddSelfIdentity hLeAddSelfIdentity, hPowIdentity_489]; simp
  have hv1 : v < 1 := by
    rw [hPowIdentity_408]
    have hu1 : u < 1 := hA
    have hPowEqPowLtOne_4 : u ^ 2 < 1 := pow_lt_one₀ zero_le hu1 two_ne_zero
    calc u ^ 2 * u ^ 2 ≤ 1 * u ^ 2 := mul_le_mul_of_nonneg_right hPowEqPowLtOne_4.le zero_le
      _ = u ^ 2 := one_mul _
      _ < 1 := hPowEqPowLtOne_4
  have hPowIdentity_752 : S.w d (A ^ 4 + 1) = v := by
    rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact haddImpl _ hv0Impl hvl
  have tailInProof_5 : S.w d (A ^ 8 - 1) = v * v := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, hPowIdentity_752]
  have hAevalGtElim : Q ≠ 0 := by
    intro h; rw [h, map_zero] at hP; exact hClosedBallMembership hP.symm
  have hNatDegreeLeN : S.w d Q ≠ 0 := (Valuation.ne_zero_iff _).mpr hAevalGtElim
  have hPl : logLeNatAbs (S.w d Q) = logLeNatAbs X := by rw [S.size d, hP]
  have hT : S.w d (submoduleInProof_673 D c) = S.w d Q * v := by rw [hI, map_mul]
  have h1 : S.w d Q * S.w d (2 * (A ^ 2 - 1)) < max X (S.w d (submoduleInProof_673 D c)) := by
    refine lt_max_of_lt_left (xLtY_18 hClosedBallMembership (Or.inr ?_))
    rw [map_mul (S.w d) 2 (A ^ 2 - 1), hPowIdentity_659, mulEqAdd_164 hNatDegreeLeN (mul_ne_zero hd2Impl hLeAddSelfIdentity),
      mulEqAdd_164 hd2Impl hLeAddSelfIdentity, hPl, hPowIdentity_489, h2InProof_3]
    linarith
  have h2 : S.w d Q * S.w d 4 < max X (S.w d (submoduleInProof_673 D c)) := by
    refine lt_max_of_lt_left (xLtY_18 hClosedBallMembership (Or.inr ?_))
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul (S.w d) 2 2,
      mulEqAdd_164 hNatDegreeLeN (mul_ne_zero hd2Impl hd2Impl), mulEqAdd_164 hd2Impl hd2Impl, hPl, h2InProof_3]
    linarith
  have h3 : S.w d Q * S.w d (A ^ 8 - 1) < max X (S.w d (submoduleInProof_673 D c)) := by
    refine lt_max_of_lt_right ?_
    rw [hT, tailInProof_5]
    have hvv : v * v < v := by
      calc v * v < 1 * v := mul_lt_mul_of_pos_right hv1 (zero_lt_iff.mpr hv0Impl)
        _ = v := one_mul _
    exact mul_lt_mul_of_pos_left hvv (zero_lt_iff.mpr hNatDegreeLeN)
  rcases max_choice (S.w d (2 * (A ^ 2 - 1))) (max (S.w d 4) (S.w d (A ^ 8 - 1))) with h | h <;>
    rw [h]
  · exact h1
  · rcases max_choice (S.w d 4) (S.w d (A ^ 8 - 1)) with h' | h' <;> rw [h']
    · exact h2
    · exact h3

theorem lamLtX_2 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ) (hClosedBallMembership : X ≠ 0)
    (hA1 : S.finsuppStrictBound (c 0 / c 1) = 1) (hX' : S.finsuppStrictBound ((c 1 / c 3) ^ 4 * lam D c ^ 2) = X)
    (hDA : S.finsuppStrictBound (D (c 0 / c 1)) < S.finsuppStrictBound (lam D c)) (d : S.Dir) :
    S.w d 8 * S.w d ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1)) < X := by
  set g := (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1) with hg
  rcases eq_or_ne g 0 with h0 | h0
  · rw [h0, (S.w d).map_zero, mul_zero]; exact zero_lt_iff.mpr hClosedBallMembership
  have h8Impl : (8 : F) ≠ 0 := by
    rw [show (8 : F) = algebraMap K F 8 from (map_ofNat (algebraMap K F) 8).symm]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr (by norm_num)
  have h2 : (2 : F) ≠ 0 := by
    rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have hPowEqU : S.w d 8 ≠ 0 := (Valuation.ne_zero_iff _).mpr h8Impl
  have hMem_25 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have hValuationDistinct_8 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have hValuationIdentity_24 : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hw01 : S.finsuppStrictBound 1 ≠ 0 := by rw [S.finsuppStrictBound.map_one]; exact one_ne_zero
  have hs := S.small
  push_cast at hs
  have hl1Impl : logLeNatAbs (S.finsuppStrictBound 1) = 0 := by
    have e := mulEqAdd_164 hw01 hw01
    rw [← S.finsuppStrictBound.map_mul, one_mul] at e
    linarith
  have hl2Impl : logLeNatAbs (S.finsuppStrictBound 2) < logLeNatAbs (S.finsuppStrictBound 1) := by
    rcases (absurdNotLeLe_2 hValuationIdentity_24 (hs.le.trans_eq S.finsuppStrictBound.map_one.symm)).lt_or_eq with h | h
    · exact h
    · exfalso
      have e := xEqY_66 hValuationIdentity_24 hw01 h (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
      rw [S.finsuppStrictBound.map_one] at e
      exact hs.ne e
  have hLogEqLogNonneg_13 : logLeNatAbs (S.finsuppStrictBound 8) = 3 * logLeNatAbs (S.finsuppStrictBound 2) := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num, S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_mul,
      mulEqAdd_164 (mul_ne_zero hValuationIdentity_24 hValuationIdentity_24) hValuationIdentity_24, mulEqAdd_164 hValuationIdentity_24 hValuationIdentity_24]
    ring
  have hSubmoduleSubfieldIdentity_2 : S.finsuppStrictBound g ≤ X := by
    rw [← hX', hg]
    simp only [map_mul, map_pow, hA1, one_pow, mul_one]
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_right hDA.le _
  have hlg : logLeNatAbs (S.finsuppStrictBound g) ≤ logLeNatAbs X := absurdNotLeLe_2 hValuationDistinct_8 hSubmoduleSubfieldIdentity_2
  refine xLtY_18 hClosedBallMembership (Or.inr ?_)
  rw [mulEqAdd_164 hPowEqU hMem_25, S.size, S.size, hLogEqLogNonneg_13]
  linarith

theorem subLtMax {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hClosedBallMembership : X ≠ 0) (hPrimrecSuccEqZero_3 : primrecSucc X = 0)
    (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) (hnb : eighthPowerGapRatio S.finsuppStrictBound c = firstPairValuationRatio S.finsuppStrictBound c ^ 8)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound c ^ 2 * firstPairValuationRatio S.finsuppStrictBound c ^ 2) (hradImpl : ToMultisetCondition D S.finsuppStrictBound S.δ0 c)
    (hG : pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c < X) (d : S.Dir) (h01Impl : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d (equivPermLam_2 D (S.δ d) (existsFrameFlat c) - equivPermLam_2 D (S.δ d) c) < max X (S.w d (submoduleInProof_673 D c)) := by
  obtain ⟨-, -, hA1, -, hX', hDA, -⟩ :=
    lamIdentity_135 S c X hc heq hClosedBallMembership hem hnb hX hradImpl hG d h01Impl
  have hJImpl := lamLtMax S c X hc heq hClosedBallMembership hPrimrecSuccEqZero_3 hem hnb hX hradImpl hG d h01Impl hA
  refine lt_of_le_of_lt (subLeMax_44 D (S.w d) (S.δ d) (S.ap d) c hc heq) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt ?_ hJImpl
    rw [(S.w d).map_mul]
    exact mul_le_mul_right ((le_max_right _ _).trans (le_max_right _ _)) _
  · exact lt_of_lt_of_le (lamLtX_2 S c X hClosedBallMembership hA1 hX' hDA d) (le_max_left _ _)

theorem powIdentityHdropLe (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = evalEqZero_3 (algebraMap K F z) i a) (hfull : FullImpl D S.finsuppStrictBound S.δ0 b X)
    (hIooIdentity : smallerPairValuationRatio S.finsuppStrictBound b ^ 8 ≤ eighthPowerGapRatio S.finsuppStrictBound b) (hG : pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b < X) (s : Bool)
    (hs : ToMultisetCondition D S.finsuppStrictBound S.δ0 (resultantIffRoots s b)) (hz2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (resultantIffRoots s b) = X ^ 2) (d : S.Dir)
    (hdrop : eighthPowerGapRatio (S.w d) b < smallerPairValuationRatio (S.w d) b ^ 8) :
    S.w d (submoduleInProof_673 D (resultantIffRoots s b)) ≤ X ∧ (S.w d (submoduleInProof_673 D (resultantIffRoots s b)) = X →
      S.w d (equivPermLam_2 D (S.δ d) b) = X ∧ S.w d (equivPermLam_2 D (S.δ d) (resultantIffRoots s b)) = X) := by
  obtain ⟨hNeInProof, hem, hnb, hX, -, -, symbolInProof_6, h01Impl, hA⟩ :=
    powIdentity_578 hC hT S a z X hz ha htop i b hb hIooIdentity hG s hs hz2 d hdrop
  have aevalElim_16 := algebraMapInProof_115 hC S a z hz ha i
  rw [← hb] at aevalElim_16
  have hAevalIdentity_110 : resultantIffRoots s b 0 ^ 8 + resultantIffRoots s b 3 ^ 8 = resultantIffRoots s b 1 ^ 8 + resultantIffRoots s b 2 ^ 8 := by
    cases s
    · simpa [resultantIffRoots] using aevalElim_16.eq
    · simp only [resultantIffRoots, ↓reduceIte, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination -aevalElim_16.eq
  have hCoeffMemSubring : pairedWronskianRatio D S.finsuppStrictBound (resultantIffRoots s b) * maxWronskianRatio D S.finsuppStrictBound (resultantIffRoots s b) < X := by
    rw [(nonnegativeIdentity_29 D S.finsuppStrictBound b aevalElim_16.eq s).1, (nonnegativeIdentity_29 D S.finsuppStrictBound b aevalElim_16.eq s).2]
    exact hG
  have hClosedBallMembership : X ≠ 0 := htop.1.1
  have hPrimrecSuccEqZero_3 : primrecSucc X = 0 := htop.1.2.1
  have hbc : b = resultantIffRoots s b ∨ b = existsFrameFlat (resultantIffRoots s b) := by
    cases s
    · left; simp [resultantIffRoots]
    · right; funext j; fin_cases j <;> rfl
  generalize resultantIffRoots s b = c at hNeInProof hem hnb hX symbolInProof_6 h01Impl hA hAevalIdentity_110 hCoeffMemSubring hs hbc ⊢
  have hbe : eighthPowerDifference c ≠ 0 := by
    intro h0
    have hpos : 0 < maxCoordinateValuation S.finsuppStrictBound c := by
      rw [univSupInsertEq]
      exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNeInProof 0))) le_sup_left
    have hEmNeZero : firstPairValuationRatio S.finsuppStrictBound c ≠ 0 := by
      rw [firstPairValuationRatio]
      refine div_ne_zero ?_ hpos.ne'
      exact (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNeInProof 0)))
        (le_max_left _ _)).ne'
    rw [eighthPowerGapRatio, h0, map_zero, zero_div] at hnb
    exact hEmNeZero (pow_eq_zero_iff (n := 8) (by norm_num) |>.mp hnb.symm)
  have two := algebraMapMapOfNatLt_2 S d
  have hw2Impl : S.w d 2 < 1 := two.1 ▸ two.2
  have powEqMul_2 := lamBound_62 hR D (S.w d) (S.δ d) hw2Impl (S.ap d) c hNeInProof hbe hA
  have traceEqMul := lamLtX S c X hNeInProof hAevalIdentity_110 hClosedBallMembership hPrimrecSuccEqZero_3 hem hnb hX hs hCoeffMemSubring d h01Impl hA
  have matrixInProof_172 := lamIdentity_100 S c X hNeInProof hAevalIdentity_110 hClosedBallMembership hPrimrecSuccEqZero_3 hem hnb hX hs hCoeffMemSubring d h01Impl hA
  have hAddEqFromBlocks := lamLtMax S c X hNeInProof hAevalIdentity_110 hClosedBallMembership hPrimrecSuccEqZero_3 hem hnb hX hs hCoeffMemSubring d h01Impl hA
  have kK := subLtMax S c X hNeInProof hAevalIdentity_110 hClosedBallMembership hPrimrecSuccEqZero_3 hem hnb hX hs hCoeffMemSubring d h01Impl hA
  have hle : X ≤ max X (S.w d (submoduleInProof_673 D c)) := le_max_left _ _
  have key : S.w d (equivPermLam_2 D (S.δ d) c - submoduleInProof_673 D c) < max X (S.w d (submoduleInProof_673 D c)) := by
    have e : equivPermLam_2 D (S.δ d) c - submoduleInProof_673 D c =
        (equivPermLam_2 D (S.δ d) c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) -
          (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
            symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) +
        ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
            symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) +
        -(submoduleInProof_673 D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) := by ring
    rw [e]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (lt_of_le_of_lt powEqMul_2 hAddEqFromBlocks)
      (lt_of_lt_of_le traceEqMul hle)) ?_
    rw [Valuation.map_neg]
    exact lt_of_lt_of_le matrixInProof_172.1 hle
  have hsplit : ∀ y : F, y = submoduleInProof_673 D c + (y - submoduleInProof_673 D c) := fun y => by ring
  have isometryInProof_8 : S.w d (submoduleInProof_673 D c) ≤ X := by
    by_contra hgt
    rw [not_le] at hgt
    rw [max_eq_right hgt.le] at key
    have : S.w d (equivPermLam_2 D (S.δ d) c) = S.w d (submoduleInProof_673 D c) := by
      rw [hsplit (equivPermLam_2 D (S.δ d) c)]
      exact Valuation.map_add_eq_of_lt_left _ key
    exact absurd (this ▸ symbolInProof_6) (not_le.mpr hgt)
  refine ⟨isometryInProof_8, fun hT => ?_⟩
  rw [hT, max_self] at key kK
  have hc : S.w d (equivPermLam_2 D (S.δ d) c) = X := by
    rw [hsplit (equivPermLam_2 D (S.δ d) c), Valuation.map_add_eq_of_lt_left _ (hT ▸ key), hT]
  refine ⟨?_, hc⟩
  rcases hbc with rfl | rfl
  · exact hc
  · have e : equivPermLam_2 D (S.δ d) (existsFrameFlat c) =
        equivPermLam_2 D (S.δ d) c + (equivPermLam_2 D (S.δ d) (existsFrameFlat c) - equivPermLam_2 D (S.δ d) c) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (hc ▸ kK), hc]

theorem maxIdentity_130 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordinateValuation
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [Finset.sup_insert, Finset.sup_singleton, max_assoc]

theorem maxIdentityMaxCommEq_4 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
  rw [maxIdentity_130, maxIdentity_130]
  simp [existsFrameFlat, max_comm]

theorem monotoneGt_4 (n : Γ) : Monotone fun x : Γ => x / n := by
  intro x y h
  simp only [div_eq_mul_inv]
  exact mul_le_mul_left h _

theorem minIdentity_17 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    smallerPairValuationRatio w c = min (firstPairValuationRatio w c) (firstPairValuationRatio w (existsFrameFlat c)) := by
  unfold smallerPairValuationRatio firstPairValuationRatio
  rw [maxIdentityMaxCommEq_4]
  exact (monotoneGt_4 (maxCoordinateValuation w c)).map_min

theorem powBoundInProof_1931 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) : eighthPowerGapRatio w c ≤ smallerPairValuationRatio w c ^ 8 := by
  have hpmImpl : ∀ x y : Γ, max (x ^ 8) (y ^ 8) = max x y ^ 8 := fun x y =>
    ((pow_left_mono 8).map_max).symm
  have h1 : w (eighthPowerDifference c) ≤ max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold eighthPowerDifference
    calc w (c 0 ^ 8 - c 1 ^ 8) ≤ max (w (c 0 ^ 8)) (w (c 1 ^ 8)) := Valuation.map_sub _ _ _
      _ = _ := by rw [map_pow, map_pow, hpmImpl]
  have h2 : w (eighthPowerDifference c) ≤ max (w (c 2)) (w (c 3)) ^ 8 := by
    have hb : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by unfold eighthPowerDifference; linear_combination heq
    rw [hb]
    calc w (c 2 ^ 8 - c 3 ^ 8) ≤ max (w (c 2 ^ 8)) (w (c 3 ^ 8)) := Valuation.map_sub _ _ _
      _ = _ := by rw [map_pow, map_pow, hpmImpl]
  have h3 : w (eighthPowerDifference c) ≤ min (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) ^ 8 := by
    rw [(pow_left_mono 8).map_min]
    exact le_min h1 h2
  unfold eighthPowerGapRatio smallerPairValuationRatio
  rw [div_pow]
  exact monotoneGt_4 _ h3

theorem equivPermLinearCombinationEq_2 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (s : Bool) :
    eighthPowerGapRatio w (resultantIffRoots s b) = eighthPowerGapRatio w b ∧ smallerPairValuationRatio w (resultantIffRoots s b) = smallerPairValuationRatio w b := by
  cases s
  · exact ⟨rfl, rfl⟩
  · have hbe : eighthPowerDifference (existsFrameFlat b) = eighthPowerDifference b := by
      simp only [eighthPowerDifference, existsFrameFlat]
      simp
      linear_combination -heq
    refine ⟨?_, ?_⟩
    · simp only [resultantIffRoots, ite_true]
      unfold eighthPowerGapRatio
      rw [hbe, maxIdentityMaxCommEq_4]
    · simp only [resultantIffRoots, ite_true]
      rw [minIdentity_17, minIdentity_17 w b, min_comm]
      unfold firstPairValuationRatio
      rw [maxIdentityMaxCommEq_4, maxIdentityMaxCommEq_4]
      simp [existsFrameFlat]

theorem oneStrictBound_47 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hr : ToMultisetCondition D w δ c) (h : smallerPairValuationRatio w c ^ 8 ≤ eighthPowerGapRatio w c) : firstPairValuationRatio w c < 1 := by
  by_contra hgeImpl
  unfold ToMultisetCondition at hr
  rw [ite_eq_right hgeImpl] at hr
  obtain ⟨hac, hnb, -⟩ := hr
  have hscImpl : smallerPairValuationRatio w c = 1 := by
    rw [minIdentity_17, hac]
    exact min_eq_right (not_lt.1 hgeImpl)
  rw [hscImpl, one_pow] at h
  exact absurd (lt_of_le_of_lt h hnb) (lt_irrefl _)

theorem unfoldMinEqLeftEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h3 : w (c 3) = maxCoordinateValuation w c) : smallerPairValuationRatio w c = firstPairValuationRatio w c := by
  unfold smallerPairValuationRatio firstPairValuationRatio
  congr 1
  apply min_eq_left
  calc max (w (c 0)) (w (c 1)) ≤ maxCoordinateValuation w c := by rw [maxIdentity_130]; exact le_max_left _ _
    _ = w (c 3) := h3.symm
    _ ≤ _ := le_max_right _ _

theorem algebraMapEqPow_4 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = evalEqZero_3 (algebraMap K F z) i a) (hfull : FullImpl D S.finsuppStrictBound S.δ0 b X)
    (hIooIdentity : smallerPairValuationRatio S.finsuppStrictBound b ^ 8 ≤ eighthPowerGapRatio S.finsuppStrictBound b) :
    ∀ d, xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧
      (eighthPowerGapRatio (S.w d) b = smallerPairValuationRatio (S.w d) b ^ 8 ∨ S.w d (equivPermLam_2 D (S.δ d) b) = X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  obtain ⟨s, hs, hz2, -⟩ := hfull.1
  have hG := nonnegativeLtX_2 hR hC hT S a z X hz ha htop i b hb hfull hIooIdentity
  have hI := xIdentity_154 hR hC hT S a z X hz ha htop i b hb hfull hIooIdentity hG s hs hz2
  have hBallIdentity_4 : SubMatrixRelEqCases D b := by
    have := (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) h2 S.subgroupEquivIdentity hζ ha (i, false)).1
    rw [hb]; exact this
  have hByIdentity_239 : SubMatrixRelEqCases D (resultantIffRoots s b) := by
    have := (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) h2 S.subgroupEquivIdentity hζ ha (i, s)).1
    rw [hb]; exact this
  have hCardBound_12 := fun w => equivPermLinearCombinationEq_2 w b hBallIdentity_4.eq s
  have hEmNeZero : firstPairValuationRatio S.finsuppStrictBound (resultantIffRoots s b) < 1 :=
    oneStrictBound_47 D S.finsuppStrictBound S.δ0 _ hs (by rw [(hCardBound_12 _).1, (hCardBound_12 _).2]; exact hIooIdentity)
  have hdir : ∀ d, S.w d 2 < 1 ∧
      xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = maxNonnegative_3 D (S.w d) (S.δ d) (resultantIffRoots s b) ∧
      S.w d (resultantIffRoots s b 3) = maxCoordinateValuation (S.w d) (resultantIffRoots s b) ∧ smallerPairValuationRatio (S.w d) b = firstPairValuationRatio (S.w d) (resultantIffRoots s b) := by
    intro d
    have hsB : ToMultisetCondition D S.finsuppStrictBound S.δ0 (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) := by rw [← hb]; exact hs
    obtain ⟨hw, s', -, hxi, -, hss⟩ := algebraMapInProof_140 hC hT S a z hz ha i s hsB d
    rw [← hb] at hxi hss
    rw [hss hEmNeZero] at hxi
    obtain ⟨h3, -⟩ := neZeroIffLtOfLtOfLeEq S (resultantIffRoots s b) hByIdentity_239.ne hByIdentity_239.eq hEmNeZero d
    refine ⟨hw, hxi, h3, ?_⟩
    rw [← (hCardBound_12 _).2]
    exact unfoldMinEqLeftEq _ _ h3
  have hbound : ∀ d, xi2 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ X ^ 2 := htop.1.2.2.2
  have hcaseImpl : ∀ d, ¬ eighthPowerGapRatio (S.w d) b < smallerPairValuationRatio (S.w d) b ^ 8 → eighthPowerGapRatio (S.w d) b = smallerPairValuationRatio (S.w d) b ^ 8 ∧
      S.w d (submoduleInProof_673 D (resultantIffRoots s b)) ^ 2 ≤ xi2 D (S.w d) (S.δ d) a (algebraMap K F z) := by
    intro d h
    have he : eighthPowerGapRatio (S.w d) b = smallerPairValuationRatio (S.w d) b ^ 8 :=
      le_antisymm (powBoundInProof_1931 _ b hBallIdentity_4.eq) (not_lt.1 h)
    obtain ⟨hw, hxi, h3, hscImpl⟩ := hdir d
    refine ⟨he, ?_⟩
    rw [hxi]
    calc S.w d (submoduleInProof_673 D (resultantIffRoots s b)) ^ 2 ≤ weightedWronskianRatio D (S.w d) (resultantIffRoots s b) :=
          powBoundInProof_1602 D (S.w d) _ hByIdentity_239.ne hw h3 (by rw [(hCardBound_12 _).1, he, hscImpl])
      _ ≤ maxNonnegative_3 D (S.w d) (S.δ d) (resultantIffRoots s b) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hA := valuationNeZeroIffEq_2 S (submoduleInProof_673 D (resultantIffRoots s b)) (fun d => by
    rw [hI]
    by_cases h : eighthPowerGapRatio (S.w d) b < smallerPairValuationRatio (S.w d) b ^ 8
    · exact (powIdentityHdropLe hR hC hT S a z X hz ha htop i b hb hfull hIooIdentity hG s hs hz2 d h).1
    · exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1
        ((hcaseImpl d h).2.trans (hbound d)))
  rw [hI] at hA
  intro d
  by_cases h : eighthPowerGapRatio (S.w d) b < smallerPairValuationRatio (S.w d) b ^ 8
  · obtain ⟨-, hK⟩ := powIdentityHdropLe hR hC hT S a z X hz ha htop i b hb hfull hIooIdentity hG s hs hz2 d h
    obtain ⟨he1, he2Impl⟩ := hK (hA d)
    refine ⟨le_antisymm (hbound d) ?_, Or.inr he1⟩
    obtain ⟨-, hxi, -, hscImpl⟩ := hdir d
    rw [hxi]
    have hlt : eighthPowerGapRatio (S.w d) (resultantIffRoots s b) < firstPairValuationRatio (S.w d) (resultantIffRoots s b) ^ 8 := by
      rw [(hCardBound_12 _).1, ← hscImpl]; exact h
    unfold maxNonnegative_3
    rw [ite_eq_left hlt, he2Impl]
    exact le_max_right _ _
  · obtain ⟨he, hle⟩ := hcaseImpl d h
    exact ⟨le_antisymm (hbound d) (by rw [← hA d]; exact hle), Or.inl he⟩

end submoduleInProof_516

theorem submoduleInProof_516 : submoduleInProof_22 ForAllDataTopCondition_2 := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz ha htop i hfull
  refine ⟨htop.1.1, htop.1.2.1, hfull, fun d => ?_⟩
  obtain ⟨s, hs, -, -⟩ := hfull.1
  obtain ⟨-, s', hs', hxi, residueEqZero_2, -⟩ := submoduleInProof_516.algebraMapInProof_140 hC hT S a z hz ha i s hs d
  have key : xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧
      (eighthPowerGapRatio (S.w d) (evalEqZero_3 (algebraMap K F z) i a) = smallerPairValuationRatio (S.w d) (evalEqZero_3 (algebraMap K F z) i a) ^ 8 ∨
        S.w d (equivPermLam_2 D (S.δ d) (evalEqZero_3 (algebraMap K F z) i a)) = X) := by
    rcases lt_or_ge (eighthPowerGapRatio S.finsuppStrictBound (evalEqZero_3 (algebraMap K F z) i a)) (smallerPairValuationRatio S.finsuppStrictBound (evalEqZero_3 (algebraMap K F z) i a) ^ 8)
      with h | h
    · have g := submoduleInProof_516.algebraMapEqPow_7 hR hC hT S a z X hz ha htop i _ rfl hfull h d
      exact ⟨g.1, Or.inr g.2⟩
    · exact submoduleInProof_516.algebraMapEqPow_4 hR hC hT S a z X hz ha htop i _ rfl hfull h d
  refine ⟨⟨s', hs', ?_, ?_⟩, key.2⟩
  · rw [← hxi]; exact key.1
  · rw [← residueEqZero_2]; exact htop.2.2.2 d

end Arithmetic.FourTermEighthPowers
end
end
