import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbcConstants2
import Conjectures.Goldbach.AlreadFieldsGeneral.DenominatorBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives3
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives4
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives5
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives6
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectBasics
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectSums
import Conjectures.Goldbach.AlreadFieldsGeneral.LiftsAndGenerators
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry3
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry4
import Conjectures.Goldbach.AlreadFieldsGeneral.PrimeResidueTransfer

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M46179 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
namespace Arithmetic.E.InlH
/-- 由arithElimInr推出该结论。 -/
theorem arithFilter_2 : HeightTransferSubmCond :=
  transferHeightTransfer_2 arithElimInr arithAux_83
    WinWt.FamA.unfoldFam_2
    WinWt.FamA.unfoldFam_3
    WinWt.FamA.unfoldFam
    WinWt.HtTransferA.transferAux_3
    WinWt.SubmPrimesCond_2.hEHu
    WinWt.EqSelfIffTrueSqrtEqZero.gramKeyUnfold
    WinWt.EqSelfIffTrueSqrtEqZero.keyUnfold_2
    WinWt.ArithInlCondCond_3.arithInlCond_5
    WinWt.SubmSizesCond_2.hCompAux_2
    WinWt.SubmSizesCond.hcardAux_2
    WinWt.DistLeMulMass.liftResDistTriangle_2
    WinWt.DistLeMulMass.liftResDistTriangle
    WinWt.SubmSubgroupEquivCond_6.submEEq
    WinWt.SubmSubgroupEquivCond_6.arithInlCond_6
    WinWt.DistLeMulMass.distTriangle_2
    WinWt.DistLeMulMass.distTriangle_4
    WinWt.DistLeMulMass.distTriangle_3
    WinWt.SubmPrimesCond_3.hBCard_2
    WinWt.SubmCond_34.arithInlCond_9
    WinWt.SubmCond_34.mHy_4
    WinWt.HCompMean.lamMean
    WinWt.HCompMean.hCompHE
    WinWt.UnitSpecIsUnitOfDvdUnit.castAbs
    WinWt.UnitSpecIsUnitOfDvdUnit.castAbs_2
    WinWt.SubmFamCond_2.hyDist
    WinWt.HCompMean.dsimpResEq
    WinWt.SubmFamCond_2.mHy_3
    WinWt.SubmFamCond_2.mAddGt
    WinWt.HCompMean.dsimpDist
    WinWt.SubmPrimesCond_4.arithInlCond_4
    WinWt.SubmMCond.mHy_2
    WinWt.SmH.arithInlCond_8
    WinWt.SmH.arithInlCond_7
/-- 由arithInlCond推出ArithInlCondCond_2。 -/
theorem arithArithFilter : ArithInlCondCond_2 :=
  arithInlCond arithElimInr arithAux_83 arithFilter_2 WinWt.PowSqLe.hclosureHcard WinWt.PowSqLe.arithInlCond_3
end Arithmetic.E.InlH
end

/- P.M17534 -/
/- 估计数域上用消失条件构造的格表达式。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.AtomDep.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF.PPM (sm6 finrankAux)
variable [CardAbs]
namespace CardPrimeCond_5
variable {ι κ : Type} {n s k : ℕ} {p : ℕ} [Fact p.Prime]
/-- 逐点验证ev恒等式。 -/
theorem subfieldValues [Fintype ι] (z : ι → WittField p) (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι)
    (i : Fin s)
    (F : psIdl (ResGeo.PFC p) fun _ : ι => n) :
    ev (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s) (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inl i)))
        (supId (κ := κ) (φ := Unit) (s := s) p n F) = ev (ResGeo.PFC p) (fun _ : ι => n) z F := by
  unfold supId ev
  rw [MvPolynomial.aeval_rename]
  congr 2
  funext v
  simp [valuesAux, Pt.valBd3, elimTraceEnd_2, elimInrSubgroup, subgroupAux_11]
/-- 化简后证明valuesAux恒等式。 -/
theorem valuesAux_3 [Fintype ι] [Fintype κ] (z : ι → WittField p)
    (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι) (i j : Fin s)
    (hij : i ≤ j) : ∀ l ∈ subgroupAux_10 κ i, valuesAux (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      valuesAux (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
  intro l hl
  have key : elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
    rcases l with m | c | castGt | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [subgroupAux_10, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [elimTraceEnd_2, hl, le_trans hl hij]
    · rfl
  simp only [valuesAux, Pt.valBd3, key]
/-- 由整数约束推出CardAbs.sz的上界。 -/
theorem sizePos (k : ℕ) : (0 : ℝ) < CardAbs.sz k := by
  exact_mod_cast (show 0 < CardAbs.sz k by have := CardAbs.exists_ne_zero_ne_one k; omega)
end CardPrimeCond_5
open CardPrimeCond_5 in
/-- 用反证法证明CardPrimeCond_5。 -/
theorem leIffValLeVal : CardPrimeCond_5 := by
  intro h1 lamAux_79 hloc h2 h9Aux h10Aux ι κ _ _ n s k hι hκ hn0Aux hnk hAddLeL p _ z ρ pl g τ γ x N dp dq hρ
      hp hN hPowBound_4
    hdpCore hMatBd hOneBound_44 elimSym_2 F hF
  by_contra hNeA
  obtain ⟨i, hi, G, hG, hG0Aux⟩ := nullNeSubfield p _ τ γ _ z s F hF hNeA
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  have hsk := hAddLeL.le
  have hθ := hAddLeL.pos
  have hCountEq := hAddLeL.count
  have hLeIffValLeVal_2 := oneStrictBound_12 k s hk hsk
  have hPowEqBy_19 : (4 * k ^ 2 + 2 * k + 1) * k ≤ CardAbs.sz k := by
    have := CardAbs.exists_ne_zero_ne_one k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have hNpos : 0 < N := lt_of_lt_of_le (sizePos k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have hiL : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  set eisensteinSeriesUpperHalfPlane := valuesAux (s := s) (k := k) n z ρ pl with hyv
  have hLeIffValLeVal := h9Aux ι κ n s k hι hκ hn0Aux hnk hAddLeL p z ρ pl g τ γ x N elimSym_2 (fun c => (hρ c).1) hp hN hPowBound_4
    i' (fun _ => G) (fun _ => hG)
  have htRank : ev (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s) (eisensteinSeriesUpperHalfPlane (.inr (.inl L)))
      (∏ _a : Fin (max6 k s (i' + 1) N), supId (κ := κ) (φ := Unit) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [hyv, subfieldValues z ρ pl L G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hG0Aux
  have hE := lamAux_79 p (subgroupAux_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (.inr (.inl L)) (intermediateFieldAux_2 k s) (sgElim κ n x i')
    (∏ _a : Fin (max6 k s (i' + 1) N), supId (κ := κ) (φ := Unit) (s := s) p n G) htRank hθ
    (fun R hR => hLeIffValLeVal R
      (rMemSubmDep p _ (subgroupAux_10 (ι := ι) (φ := Unit) κ i') hNpos.le (intermediateFieldBound_3 hθ _) hR).1
      (rMemSubmDep p _ (subgroupAux_10 (ι := ι) (φ := Unit) κ i') hNpos.le (intermediateFieldBound_2 k s _) hR).2)
  have hL : (sm6.atom (IhCases.t (.inr (.inl L)) Finset.univ (intermediateFieldAux_2 k s)) :
      sm6 (IhCases (sgA ι κ Unit s) (elim6 ι s (trEnd ι n s k)))) = submSubgroup_2 κ n L := by
    simp only [submSubgroup_2, L, univMemFilter hs]
  rw [hL] at hE
  have hAddNonneg_4 := h10Aux h1 hloc h2 ι κ n s k hι hκ hn0Aux hnk hAddLeL p z ρ pl x N dp dq hρ hp hN hPowBound_4
    hdpCore hMatBd hOneBound_44 i'
  have hMem_22 : submDep_8 p (subgroupAux_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (submSubgroup_2 κ n i') ≤
      submDep_8 p (subgroupAux_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (submSubgroup_2 κ n L) := by
    have hsub : subgroupAux_10 (ι := ι) (φ := Unit) κ i' ⊆ subgroupAux_10 (ι := ι) (φ := Unit) κ L := by
      rw [show subgroupAux_10 (ι := ι) (φ := Unit) κ L = Finset.univ from univMemFilter hs]; exact
          Finset.subset_univ _
    have hc := hloc p (subgroupAux_11 ι κ Unit n s) (eisensteinSeriesUpperHalfPlane (.inr (.inl i'))) (eisensteinSeriesUpperHalfPlane (.inr (.inl L)))
      (subgroupAux_10 (ι := ι) (φ := Unit) κ i') (subgroupAux_10 (ι := ι) (φ := Unit) κ L) (intermediateFieldAux_2 k s * N)
      (fun l hl j _ => by rw [hyv, valuesAux_3 z ρ pl i' L hiL l hl]) hsub
    exact Submodule.comap_mono hc
  have hcomapA := h1 p (subgroupAux_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (submSubgroup_2 κ n L) (submSubgroup_2 κ n i') (sgElim κ n x i')
  have hzeroA := hcomapA.2.2.2.2.1 hMem_22
  have htriAux := hcomapA.2.2.2.2.2.1
  have hcard := cardLePow_7 (ι := ι) (κ := κ) (φ := Unit) hι hκ
      (by simp only [Fintype.card_unit]; omega) hnk hsk
  have hb : (Fintype.card (inrE (subgroupAux_11 ι κ Unit n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans hPowEqBy_19)).trans hN
  have hR := cardLeFinrank_2 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (K := ResGeo.PFC p) hθ hNpos hb
  have hD := finrankPos_2 p (subgroupAux_11 ι κ Unit n s) hNpos
  have hlowAux : (intermediateFieldAux_2 k s / 2) ^ Fintype.card (inrE (subgroupAux_11 ι κ Unit n s)) ≤
      (Module.finrank (ResGeo.PFC p) (smDep6 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) 1
          (intermediateFieldAux_2 k s * N)) : ℝ) /
        Module.finrank (ResGeo.PFC p) (DualCarrier p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have bAux_3 : arithConstantTuple k s (i' : ℕ) / (CardAbs.sz k : ℝ) ≤ arithConstantTuple k s s / (CardAbs.sz k : ℝ) :=
    div_le_div_of_nonneg_right (unfoldDivLeDivOfNonnegRightLe (by simp only [i']; omega)) (sizePos k).le
  linarith
end Arithmetic.ConstTuple.AtomDep.Over
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.AtomDep.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
  DivLeDivOfNonnegLeftHQ modularCard
open APF.PPM (sm6 finrankAux)
variable [CardAbs]
namespace NumberFieldCardCond_5
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明localHeight恒等式。 -/
theorem arithEqLog (a : ℤ) : localHeight (a : 𝓞 F) = intHt a := by
  unfold localHeight intHt
  congr 2
  have h : ((a : 𝓞 F) : F) = ((a : ℤ) : F) := rfl
  rw [h, house_intCast, Int.cast_abs]
/-- 改写后证明localHeight为零。 -/
theorem valueEqZero_33 : localHeight (0 : 𝓞 F) = 0 := by
  have h := arithEqLog (F := F) 0
  rw [Int.cast_zero] at h
  rw [h, valueEqZero_128]
/-- 改写后证明localHeight的上界。 -/
theorem logBound_133 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    localHeight (a : 𝓞 F) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have e : localHeight (a : 𝓞 F) = intHt (a : ℤ) := by rw [← arithEqLog (F := F), Int.cast_natCast]
  rw [e]; exact logBound_44 k h
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulLeJ {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (hJA : 0 ≤ J)
    (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith
end NumberFieldCardCond_5
open NumberFieldCardCond_5 in
/-- 分情形证明该结论。 -/
theorem cardConstantSizeC : NumberFieldCardCond_5 := by
  intro mulNegOfNegOfPos F _ _ ι κ _ _ n s k c1 c2 c3A ofNatH hAddLeL Q J pl w g τ γ M q y e ρ x hJA hτ hw hyeCore hρ hQQ_2 hA
  have hk : 1 ≤ k := by omega
  obtain ⟨hHQQ_5, he2Core, hOneDivEq, hL⟩ := valEqZero23 hAddLeL hk
  have hIdealEqPosOfNeZero : (0:ℝ) < CardAbs.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (CardAbs.sz k : ℝ) ≤ J := by exact_mod_cast hJA
  have hAevalGtElim : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have hRLeJ : (CardAbs.sz k : ℝ) ≤ J := by nlinarith
  have hIdealEqBy : (0:ℝ) < J := by linarith
  have hJ0Aux : (0:ℝ) ≤ J := hIdealEqBy.le
  have he1 : 1 / (CardAbs.sz k : ℝ) ≤ eCCore k / k := by
    have : 1 / (CardAbs.sz k : ℝ) ≤ 2 / (CardAbs.sz k : ℝ) := by gcongr; norm_num
    linarith
  have hAddEqLeRfl : ((Q:ℝ) + 1) * (CardAbs.sz k : ℝ) ≤ (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) := by
    push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) := by nlinarith
  have hQPos : 0 < (Q + 1) * CardAbs.sz k :=
      Nat.mul_pos (Nat.succ_pos Q) (by have := CardAbs.exists_ne_zero_ne_one k; omega)
  have inl57 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have htMCore : ∀ m, 1 / (CardAbs.sz k : ℝ) ≤ (maxSubgroup x m : ℝ) := fun m => by linarith [(hA2 m).1, inl57 m]
  have htT : ∀ l, 1 / (CardAbs.sz k : ℝ) ≤ (subgroupAux_14 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (CardAbs.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one hIdealEqPosOfNeZero]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact htMCore m
    · exact h1
    · exact h1
    · exact htMCore m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (trEnd ι n s k + 1)) m, ((gp m : ℕ)) ≤ gBCore (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have htLeRk : ∀ l, (Q:ℝ) * (localHeight (y l) - e l * Real.log q) ≤ J := fun l =>
    mulLeJ hAevalGtElim hQQ' hJ0Aux (hyeCore l).2
  have hz0Aux : ∀ l : sgA ι κ Unit s, ((0:ℕ):ℝ) * Real.log q ≤
      ((subgroupAux_14 (κ := κ) x l : ℝ) - 1 / (CardAbs.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) hJ0Aux
  have hs0 : ∀ a : 𝓞 F, (Q:ℝ) * localHeight a ≤ J → (Q:ℝ) * (localHeight a - ((0:ℕ):ℝ) * Real.log q) ≤ J :=
      fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have hNormStrictBound : (Q:ℝ) * localHeight (0 : 𝓞 F) ≤ J := by rw [valueEqZero_33, mul_zero]; exact hJ0Aux
  have hnatCore : ∀ a : ℕ, a ≤ gBCore (Fintype.card ι) n k s → (Q:ℝ) * localHeight (a : 𝓞 F) ≤ J := fun a ha =>
    intermediateFieldBound hAevalGtElim (logBound_133 k ha) hL hOneDivEq hIdealEqPosOfNeZero hJ'
  have hplAux : ∀ j, (e (pl j) : ℝ) * Real.log q ≤ J / 4 := fun j => by
    have h1 := (hyeCore (pl j)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j)).2 hJ0Aux
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((subgroupAux_14 (κ := κ) x l : ℝ) - 1 / (CardAbs.sz k : ℝ)) * J ∧
      (Q : ℝ) * (localHeight (elimTraceEnd (s := s) (k := k) n y ρ pl v l) -
        ((elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hasDerivAtGtAeval hJ0Aux (hyeCore m).1 (hA2 m).1 he1, htLeRk m⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨arrEq NNReal.coe_one hJ0Aux (hplAux j) hHQQ_5, htLeRk (pl j)⟩
    · by_cases hji : j ≤ i
      · have hvAux : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          ite_eq_left hji
        have htRank : elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) =
            e m := ite_eq_left hji
        rw [hvAux, htRank]; exact ⟨hasDerivAtGtAeval hJ0Aux (hyeCore m).1 (hA2 m).1 he1, htLeRk m⟩
      · have hvAux : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          ite_eq_right hji
        have htRank : elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [hvAux, htRank]; exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ (hnatCore _ (hgp gp m))⟩
    · exact ⟨hz0Aux _, hs0 _ (valuationBound_18 hAevalGtElim (mulNegOfNegOfPos F ι k _ (gBCore (Fintype.card ι) n k s) J (ρ c)
          (fun m => (gp m : ℕ)) c1
        hQPos (hgp gp) (hρ c)) hAddEqLeRfl hHQQ_5 hL hOneDivEq hJ')⟩
    · exact ⟨hz0Aux _, hs0 _ (hnatCore _ (hgp gp _))⟩
    · by_cases hji : j ≤ i
      · have hvAux : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp)))
            (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : 𝓞 F) := ite_eq_left hji
        rw [hvAux]; exact ⟨hz0Aux _, hs0 _ (hnatCore _ (hgp gp m))⟩
      · have hvAux : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp)))
            (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [hvAux]; exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Aux _, hs0 _ hNormStrictBound⟩
  · intro v hvAux
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (hvAux i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change subgroupAux_25 κ x i l = subgroupAux_14 (κ := κ) x l ∨
      (subgroupAux_25 κ x i l = 0 ∧ elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inl i)) l = 0)
    unfold subgroupAux_25
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [subgroupAux_10]) hl
      · exact absurd (by simp [subgroupAux_10]) hl
      · exact absurd (by simp [subgroupAux_10]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [subgroupAux_10, h])
        exact ite_eq_right hji
      · exact absurd (by simp [subgroupAux_10]) hl
  · intro r hr f hf
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
    change y (pl i) ∣ M ∧ 2 * normFinrank (y (pl i)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (CardAbs.sz k : ℝ)) * J
    obtain ⟨-, hWMemM, hwJ⟩ := hw i i.2
    rw [hQQ_2 i i.2]
    exact ⟨hWMemM, mulBoundAux_16 NNReal.coe_one hJ0Aux hwJ hHQQ_5⟩
/-- 化简后证明该结论。 -/
theorem memMapLengthMap : RulesCondSubgroupElimCond := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp
end Arithmetic.ConstTuple.AtomDep.Over
end
end
end

/- P.M08174 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
namespace Arithmetic.V.SubIffFam
open Arithmetic.V.UniformlyEncardCond
/-- 用归纳法证明natDegreeMvPoly的上界。 -/
private theorem powBoundAux_357 (N c n : ℕ) : natDegreeMvPoly N c n ≤ 2 * c * (N + 2) ^ n := by
  induction n with
  | zero => simp only [natDegreeMvPoly, pow_zero]; omega
  | succ n ih =>
    rw [natDegreeMvPoly, pow_succ]
    nlinarith [Nat.mul_le_mul_left (N + 1) ih,
      Nat.le_mul_of_pos_right (2 * c) (show 0 < (N + 2) ^ n by positivity)]
/-- 由多项式不等式推出幂的上界。 -/
private theorem powBoundAux_234 {a N c n : ℕ} (hn : n ≤ a) :
    2 * c * (N + 2) ^ n ≤ arithAux a (N + c) := by
  set B := a + (N + c) + 2 with hB
  have h1 : 1 ≤ B := by omega
  have h2 : 2 * c ≤ B ^ 2 := by nlinarith
  have h3 : (N + 2) ^ n ≤ B ^ a :=
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right h1 hn)
  have h4 : 2 + a ≤ (a + 10) ^ 2 := by nlinarith
  calc 2 * c * (N + 2) ^ n ≤ B ^ 2 * B ^ a := Nat.mul_le_mul h2 h3
    _ = B ^ (2 + a) := (pow_add B 2 a).symm
    _ ≤ B ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right h1 h4
    _ = arithAux a (N + c) := rfl
/-- 由整数约束推出arithAux的上界。 -/
private theorem hmonoLeSelfPowLe {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (b : ℕ) :
    arithAux a b ≤ G' b := by
  obtain ⟨⟨hmono, hcastAux⟩, hitAux⟩ := h
  have hidAux : id ≤ G := fun x =>
    ((show x ≤ a + x + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (hcastAux x)
  have h8Aux : b ≤ G^[8] b := Function.id_le_iterate_of_id_le hidAux 8 b
  calc arithAux a b ≤ G b := hcastAux b
    _ ≤ G (G^[8] b) := hmono h8Aux
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := hitAux b
/-- 由G'推出ArithCond_26。 -/
theorem powBoundArith : ArithCond_26 := by
  intro a G G' h N c n hn
  exact ⟨natDegreeMvPoly N c n, (powBoundAux_357 N c n).trans ((powBoundAux_234 hn).trans
    (hmonoLeSelfPowLe h _)), Arithmetic.submoduleMatrix.Loc.SizedCore.huSubsingletonOrNontrivial monotoneWittVector N c n⟩
end Arithmetic.V.SubIffFam
end
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField
open Arithmetic.modularCard (localHeight)
open Arithmetic.V.AlgOfSizeQuotOfSizeCond (specialize)
open Arithmetic.V.EffectiveForm (BddDegA)
open Arithmetic.V.EffectiveForm.MatFld (MvPolyBoundedDegreeCond_2)
section Monomial
variable {γ α : Type}
/-- 化简后证明幂恒等式。 -/
private lemma specializationPowEqElim {R : Type} [CommRing R] (c : γ → R) (i : γ ⊕ α) (e : ℕ)
    (p : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (X i ^ e * p) = Sum.elim (fun j => C (c j)) X i ^ e * specialize c p := by
  simp [specialize]
/-- 由map_sum推出和式恒等式。 -/
private lemma sumEq_136 {R ι : Type} [CommRing R] (c : γ → R) (s : Finset ι)
    (p : ι → MvPolynomial (γ ⊕ α) ℤ) : specialize c (∑ i ∈ s, p i) = ∑ i ∈ s, specialize c (p i) :=
  map_sum _ _ _
/-- 按指数向量归纳，逐一特化变量不会增大单项式的总次数。 -/
private lemma specializationMonomialLeDegree {R : Type} [CommRing R] (c : γ → R)
    (s : γ ⊕ α →₀ ℕ) (k : ℤ) : (specialize c (monomial s k)).totalDegree ≤ s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [monomial_zero', specialize, aeval_C, MvPolynomial.algebraMap_apply, totalDegree_C]
    exact Nat.zero_le _
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, specializationPowEqElim, map_add, Finsupp.degree_single]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [Sum.elim_inr, X_pow_eq_monomial]
      exact (totalDegree_monomial_le _ _).trans (by simp)
variable {F : Type} [Field F] [NumberField F]
/-- 用归纳法证明共轭绝对值的上界。 -/
private lemma houseLeDegree_2 (c : γ → 𝓞 F) {H : ℝ} (hH : 1 ≤ H)
    (hc : ∀ j, house (c j : F) ≤ H) (s : γ ⊕ α →₀ ℕ) (k : ℤ) (a : α →₀ ℕ) :
    house ((specialize c (monomial s k)).coeff a : F) ≤ |(k : ℝ)| * H ^ s.degree := by
  classical
  induction s using Finsupp.induction generalizing a with
  | zero =>
    rw [monomial_zero', specialize, aeval_C, MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · simp
    · simp [house]
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, specializationPowEqElim, map_add, Finsupp.degree_single, pow_add]
    have hk : 0 ≤ |(k : ℝ)| * H ^ s.degree := by positivity
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, coeff_C_mul]
      push_cast
      calc _ ≤ house (c j : F) ^ e * house ((specialize c (monomial s k)).coeff a : F) :=
            (house_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (house_pow _ _).le (house_nonneg _))
        _ ≤ H ^ e * (|(k : ℝ)| * H ^ s.degree) :=
            mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (hc j) e) (ih a) (house_nonneg _)
              (by positivity)
        _ = _ := by ring
    · rw [Sum.elim_inr, X_pow_eq_monomial, coeff_monomial_mul']
      have hHe : 1 ≤ H ^ e := one_le_pow₀ hH
      split_ifs
      · rw [one_mul]
        nlinarith [ih (a - Finsupp.single l e)]
      · simpa [house] using by positivity
/-- 用归纳法证明共轭绝对值的上界。 -/
private lemma houseLeDegree (c : γ → 𝓞 F) (x : α → 𝓞 F) {H : ℝ}
    (hvAux : ∀ i, house ((Sum.elim c x i : 𝓞 F) : F) ≤ H) (s : γ ⊕ α →₀ ℕ) (k : ℤ) :
    house (Arithmetic.V.evalAt c x (monomial s k) : F) ≤ |(k : ℝ)| * H ^ s.degree := by
  induction s using Finsupp.induction with
  | zero => simp [Arithmetic.V.evalAt]
  | single_add i e s _ _ ih =>
    have hX : Arithmetic.V.evalAt c x (X i) = Sum.elim c x i := by simp [Arithmetic.V.evalAt]
    rw [monomial_single_add, map_mul, map_pow, hX, map_add, Finsupp.degree_single, pow_add]
    push_cast
    calc _ ≤ house ((Sum.elim c x i : 𝓞 F) : F) ^ e *
          house (Arithmetic.V.evalAt c x (monomial s k) : F) :=
          (house_mul_le _ _).trans (mul_le_mul_of_nonneg_right (house_pow _ _).le (house_nonneg _))
      _ ≤ H ^ e * (|(k : ℝ)| * H ^ s.degree) :=
          mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (hvAux i) e) ih (house_nonneg _)
            (pow_nonneg ((house_nonneg _).trans (hvAux i)) e)
      _ = _ := by ring
end Monomial
/-- 借助单调性证明属于f.support。 -/
private lemma supportLePow {σ : Type} {f : MvPolynomial σ ℤ} {g : ℕ} (hf : BddDegA g f)
    {H : ℝ} (hH : 1 ≤ H) (t : (σ →₀ ℕ) → ℝ)
    (ht : ∀ s ∈ f.support, t s ≤ |(f.coeff s : ℝ)| * H ^ s.degree) :
    ∑ s ∈ f.support, t s ≤ 2 ^ g * H ^ g := by
  calc ∑ s ∈ f.support, t s ≤ ∑ s ∈ f.support, |(f.coeff s : ℝ)| * H ^ g :=
        Finset.sum_le_sum fun s hs => (ht s hs).trans <| mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hH ((le_totalDegree hs).trans hf.1)) (abs_nonneg _)
    _ = ((∑ s ∈ f.support, (f.coeff s).natAbs : ℕ) : ℝ) * H ^ g := by
        rw [← Finset.sum_mul]
        push_cast
        simp [Nat.cast_natAbs]
    _ ≤ 2 ^ g * H ^ g := by
        gcongr
        exact_mod_cast hf.2
variable {F : Type} [Field F] [NumberField F]
/-- 逐步推得共轭绝对值的上界。 -/
private lemma houseLeExp_3 {y : 𝓞 F} {L : ℝ} (h : localHeight y ≤ L) :
    house (y : F) ≤ Real.exp L := by
  have hpos : 0 < max 1 (house (y : F)) := lt_max_of_lt_left one_pos
  calc house (y : F) ≤ max 1 (house (y : F)) := le_max_right _ _
    _ = Real.exp (localHeight y) := (Real.exp_log hpos).symm
    _ ≤ Real.exp L := Real.exp_le_exp.mpr h
/-- 用归纳法证明乘积的上界。 -/
private lemma mulBoundAux_117 {a : ℕ} {G G' : ℕ → ℕ} (hGG' : MatIsSymmCases a G G') (g : ℕ) :
    2 * g ≤ G' g := by
  have hcastAux : ∀ b, (b + 2) ^ 2 ≤ G b := fun b =>
    (Nat.pow_le_pow_left (by omega) 2).trans ((Nat.pow_le_pow_right (by omega)
      (by nlinarith [Nat.zero_le a] : 2 ≤ (a + 10) ^ 2)).trans (hGG'.1.2 b))
  have hlt : ∀ b, b ≤ G b := fun b => (by nlinarith : b ≤ (b + 2) ^ 2).trans (hcastAux b)
  have hidAux : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans (hlt _)
  calc 2 * g ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ G g := hcastAux g
    _ ≤ G (G^[8] g) := hGG'.1.1 (hidAux 8 g)
    _ = G^[9] g := (Function.iterate_succ_apply' G 8 g).symm
    _ ≤ G' g := hGG'.2 g
/-- 由多项式不等式推出localHeight的上界。 -/
private lemma logBound_21 {a : ℕ} {G G' : ℕ → ℕ} (hGG' : MatIsSymmCases a G G') {g : ℕ} {L : ℝ}
    (hL : 1 ≤ L)
    {y : 𝓞 F} (h : house (y : F) ≤ 2 ^ g * Real.exp L ^ g) : localHeight y ≤ G' g * L := by
  have hB : 1 ≤ (2 : ℝ) ^ g * Real.exp L ^ g :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
      (one_le_pow₀ (Real.one_le_exp (by linarith)))
  have diffExp : Real.log ((2 : ℝ) ^ g * Real.exp L ^ g) = g * Real.log 2 + g * L := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) two_pos
    linarith
  have hG : (2 * g : ℝ) ≤ G' g := by exact_mod_cast mulBoundAux_117 hGG' g
  calc localHeight y ≤ Real.log ((2 : ℝ) ^ g * Real.exp L ^ g) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)
    _ = g * Real.log 2 + g * L := diffExp
    _ ≤ 2 * g * L := by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    _ ≤ G' g * L := mul_le_mul_of_nonneg_right hG (by linarith)
/-- 由线性关系推出该结论。 -/
theorem HeightResidueShortCoversData.hGGAsSum : IntermediateFieldSubmMatrixData MvPolyBoundedDegreeCond_2 := by
  classical
  intro a G G' hGG' γ α f g hf
  refine ⟨fun R _ c => ?_, fun F _ _ c L hL hc => ?_⟩
  · rw [f.as_sum, sumEq_136]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    exact (specializationMonomialLeDegree c s _).trans ((le_totalDegree hs).trans hf.1)
  have hH : 1 ≤ Real.exp L := Real.one_le_exp (by linarith)
  refine ⟨fun a => logBound_21 hGG' hL ?_, fun x hx => logBound_21 hGG' hL ?_⟩
  · rw [f.as_sum, sumEq_136, coeff_sum]
    push_cast
    exact (house_sum_le_sum_house _ _).trans (supportLePow hf hH _ fun s _ =>
      houseLeDegree_2 c hH (fun j => houseLeExp_3 (hc j)) s _ a)
  · rw [f.as_sum, map_sum]
    push_cast
    have hvAux : ∀ i, house ((Sum.elim c x i : 𝓞 F) : F) ≤ Real.exp L := fun i =>
      houseLeExp_3 (by cases i <;> simp [hc, hx])
    exact (house_sum_le_sum_house _ _).trans (supportLePow hf hH _ fun s _ =>
      houseLeDegree c x hvAux s _)
end Arithmetic.V.SubIffFam
end
end
section
namespace Arithmetic.V.SubIffFam
/-- 用归纳法证明乘积的上界。 -/
private lemma mulLePow_11 (n : ℕ) : 2 * (n + 7) ≤ 2 ^ (n + 6) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 6 = n + 6 + 1 by omega, pow_succ]
    have : 1 ≤ 2 ^ (n + 6) := Nat.one_le_two_pow
    omega
/-- 由整数约束推出乘积的上界。 -/
private lemma mulLePow_38 {c E : ℕ} (hc : 2 ≤ c) (hE : 7 ≤ E) : 2 * c * E ≤ c ^ E := by
  obtain ⟨n, rfl⟩ : ∃ n, E = n + 7 := ⟨E - 7, by omega⟩
  have h1 : 2 ^ (n + 6) ≤ c ^ (n + 6) := Nat.pow_le_pow_left hc _
  have h2 := mulLePow_11 n
  calc 2 * c * (n + 7) = c * (2 * (n + 7)) := by ring
    _ ≤ c * c ^ (n + 6) := Nat.mul_le_mul_left _ (h2.trans h1)
    _ = c ^ (n + 7) := by ring
/-- 由整数约束推出幂的上界。 -/
private lemma sizeBound_6 {y c m E : ℕ} (hy : 2 ≤ y) (hc : 2 ≤ c) (hm : m ≤ c) (hE : 7 ≤ E) :
    (y ^ m * c) ^ E ≤ y ^ c ^ E := by
  have hy1 : 1 ≤ y := by omega
  have hcyAux : c ≤ y ^ c := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hy c)
  calc (y ^ m * c) ^ E = y ^ (m * E) * c ^ E := by rw [mul_pow, pow_mul]
    _ ≤ y ^ (c * E) * (y ^ c) ^ E :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hy1 (Nat.mul_le_mul_right _ hm))
          (Nat.pow_le_pow_left hcyAux E)
    _ = y ^ (2 * c * E) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ y ^ c ^ E := Nat.pow_le_pow_right hy1 (mulLePow_38 hc hE)
/-- 由整数约束推出Monotone。 -/
private lemma monotoneAux_19 (a : ℕ) : Monotone (arithAux a) := fun _ _ h =>
  Nat.pow_le_pow_left (by omega) _
/-- 由整数约束推出幂的上界。 -/
private lemma powBoundAux_438 (a : ℕ) : 7 ≤ (a + 10) ^ 2 :=
  (by norm_num : 7 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
/-- 由整数约束推出幂至少为一。 -/
private lemma oneLePow_13 (a i b : ℕ) : 1 ≤ (arithAux a)^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact Nat.one_le_pow _ _ (by omega)
/-- 由多项式不等式推出和式的上界。 -/
private lemma addLePow_45 (a b Q : ℕ) : arithAux a (b + Q) ≤ (Q + 2) ^ arithAux a b := by
  unfold arithAux
  have hle : a + (b + Q) + 2 ≤ (Q + 2) ^ 1 * (a + b + 2) := by rw [pow_one]; nlinarith
  exact (Nat.pow_le_pow_left hle _).trans
    (sizeBound_6 (by omega) (by omega) (by omega) (powBoundAux_438 a))
/-- 由多项式不等式推出arithAux的上界。 -/
private lemma powBoundAux_372 (a : ℕ) {x y M : ℕ} (hy : 2 ≤ y) (hM : 1 ≤ M) (hx : x ≤ y ^ M) :
    arithAux a x ≤ y ^ arithAux a M := by
  have toExtAux_19 : 2 ≤ y ^ M := hy.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ y) hM)
  have hle : a + y ^ M + 2 ≤ y ^ M * (a + M + 2) := by nlinarith
  calc arithAux a x ≤ arithAux a (y ^ M) := monotoneAux_19 a hx
    _ = (a + y ^ M + 2) ^ (a + 10) ^ 2 := rfl
    _ ≤ (y ^ M * (a + M + 2)) ^ (a + 10) ^ 2 := Nat.pow_le_pow_left hle _
    _ ≤ y ^ arithAux a M := sizeBound_6 hy (by omega) (by omega) (powBoundAux_438 a)
/-- 用归纳法证明ArithCond_16。 -/
theorem succIterateSuccApply : ArithCond_16 := by
  intro a i b Q
  induction i with
  | zero => simpa using addLePow_45 a b Q
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (arithAux a) (i + 1) b]
    exact powBoundAux_372 a (by omega) (oneLePow_13 a i b) ih
end Arithmetic.V.SubIffFam
end
end

/- P.M31405 -/
/- 估计本原元与范数形式所需的参数。 -/
section
open MvPolynomial
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF.PPM.WCP Arithmetic.V.TaylorExpansionCore.ToAlgHomApplyCoeToAlgHom Arithmetic.V.TaylorExpansionCore.Affine
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier pull)
open Arithmetic.submoduleMatrix.ConstSaturation (elimInr_11)
open Arithmetic.WittVan (fac5)
/-- 由多项式不等式推出乘积的上界。 -/
private theorem mulLePow_39 (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((x : ℤ) - y)]
/-- 由多项式不等式推出乘积的上界。 -/
private theorem factorialBound_18 {a s m k : ℕ} (h : s + (m + 1) ≤ a) :
    fac5 (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1) ≤ arithAux a k := by
  obtain ⟨A, hA⟩ : ∃ A, A = a + k + 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (s + 1) * m := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by omega
  have hr : s + 1 ≤ a := by omega
  have hm : m + 1 ≤ a := by omega
  have hsq : a * a + 2 ≤ A ^ 2 := by
    have : a * a + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have hak : a * k + 2 ≤ A ^ 2 := by
    have : a * k + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have h1 : (s + 1) * (m + 1) + 2 ≤ A ^ 2 :=
    (Nat.add_le_add_right (Nat.mul_le_mul hr hm) 2).trans hsq
  have hmkCore : (m + 1) * k ≤ a * k := Nat.mul_le_mul_right k hm
  have h2 : (m + 1) * k + 1 ≤ A ^ 2 := by omega
  have h4 : (m + 1) * k + 1 + 1 ≤ A ^ 2 := by omega
  have htA : t ≤ A ^ 2 := by
    have : t ≤ a * a := ht ▸ Nat.mul_le_mul hr (by omega)
    omega
  have h3 : t.factorial ≤ (A ^ 2) ^ t := (Nat.factorial_le_pow t).trans (Nat.pow_le_pow_left htA t)
  have h5 : ((m + 1) * k + 1 + 1) ^ t ≤ (A ^ 2) ^ t := Nat.pow_le_pow_left h4 t
  have hprodA : fac5 (s + 1) m ((m + 1) * k + 1) ≤ A ^ (4 + 4 * t) := by
    unfold fac5
    rw [← ht]
    calc ((s + 1) * (m + 1) + 2) * ((m + 1) * k + 1) * t.factorial * ((m + 1) * k + 1 + 1) ^ t
        ≤ A ^ 2 * A ^ 2 * (A ^ 2) ^ t * (A ^ 2) ^ t :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h5
      _ = A ^ (4 + 4 * t) := by ring
  have haddAux : 2 * (s + 1) * (m + 1) ≤ A ^ (4 + 4 * t) := by
    have h6Aux : A ^ 4 ≤ A ^ (4 + 4 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    have h7 : 2 * A ^ 2 ≤ A ^ 2 * A ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have h8Aux : 2 * (s + 1) * (m + 1) ≤ 2 * A ^ 2 := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 (by omega)
    calc 2 * (s + 1) * (m + 1) ≤ A ^ 2 * A ^ 2 := h8Aux.trans h7
      _ = A ^ 4 := by ring
      _ ≤ A ^ (4 + 4 * t) := h6Aux
  have hexpAux : 5 + 4 * t ≤ (a + 10) ^ 2 := by
    have h9Aux := mulLePow_39 (s + 1) m
    have h10Aux : (s + 1 + m) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h11Core : a ^ 2 + 5 ≤ (a + 10) ^ 2 := by nlinarith
    rw [ht]
    omega
  calc fac5 (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1)
      ≤ 2 * A ^ (4 + 4 * t) := by omega
    _ ≤ A * A ^ (4 + 4 * t) := Nat.mul_le_mul_right _ hA2
    _ = A ^ (5 + 4 * t) := by ring
    _ ≤ A ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hexpAux
    _ = arithAux a k := by rw [hA]; rfl
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_435 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : G b ≤ G^[9] b := by
  have hidAux : id ≤ G := fun x => by
    have h1 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    have h2 : arithAux a x ≤ G x := hG.2 x
    unfold arithAux at h2
    change x ≤ G x
    omega
  rw [Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le hidAux 8 (G b)
/-- 改写后证明属于smDep2。 -/
private theorem renameMemSubmDep_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {γ : ℝ} {A : MatCoeffCarrier K n σ} (hA : A ∈ smDep2 p _ K 1 γ) :
    rename (elimInr_11 n e) A ∈ smDep2 p _ K 1 γ := by
  refine depIffSupp2.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := Arithmetic.submoduleMatrix.ConstSaturation.bEqFinsupp he hb
  rw [Arithmetic.submoduleMatrix.ConstSaturation.finsuppEq_23, Pi.one_comp]
  exact depIffSupp2.1 hA a ha
/-- 改写后证明属于idealDep。 -/
private theorem pullMemIdealDep {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {c : ℝ} {A R : MatCoeffCarrier K n σ} (hR : R ∈ idealDep p c A) :
    pull p K n e R ∈ idealDep p c (pull p K n e A) := by
  have hle : idealDep p c A ≤ (idealDep p c (pull p K n e A)).comap (pull p K n e).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Arithmetic.submoduleMatrix.ConstSaturation.pullEqFinsupp p K he]
    refine Ideal.subset_span ⟨_, ?_, rfl⟩
    rw [Arithmetic.submoduleMatrix.ConstSaturation.finsuppEq_23, Pi.one_comp]
    exact hI
  exact hle hR
/-- 分情形证明TaylorExpansionCond。 -/
theorem clearElim : TaylorExpansionCond := by
  intro clear elim a G G' hstepA s n k hsn hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set κ := fac5 (s + 1) m ((m + 1) * k + 1) with hLogEq_6
  refine ⟨κ + 2 * (s + 1) * (m + 1),
    (factorialBound_18 hsn).trans
      ((hstepA.1.2 k).trans ((powBoundAux_435 hstepA.1 k).trans (hstepA.2 k))),
    fun p _ hp K _ _ _ Q hAevalGtElim realAux_53 => ?_⟩
  classical
  obtain ⟨Qs, hClear, hclAux⟩ := clear p K (Fin s) (m + 1) k Q hn realAux_53
  have algebraMapAux_167 : ev K _ (elimAevalEq p K s (m + 1)) Qs = Q := by
    have h1 := hclAux (MatCoeffCarrier K (m + 1) (Fin s)) 1 (aevalId p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, depEqQ] at h1
    exact h1
  have hQsNeMapZero : Qs ≠ 0 := fun h => hAevalGtElim (by rw [← algebraMapAux_167, h, map_zero])
  have he : Function.Injective (finSuccEquiv s).symm := (finSuccEquiv s).symm.injective
  have heAux : Function.Injective (finSuccEquiv s) := (finSuccEquiv s).injective
  have hback :
      pull p K (m + 1) (finSuccEquiv s) (pull p K (m + 1) (finSuccEquiv s).symm Qs) = Qs := by
    rw [Arithmetic.submoduleMatrix.ConstSaturation.pullEqRename, Arithmetic.submoduleMatrix.ConstSaturation.pullEqRename, rename_rename]
    convert rename_id_apply Qs
    funext v
    exact Subtype.ext (Prod.ext (by simp [elimInr_11]) rfl)
  have hPolyEq_5 : pull p K (m + 1) (finSuccEquiv s).symm Qs ≠ 0 := fun h0 =>
    hQsNeMapZero (by rw [← hback, h0, map_zero])
  have hPullEqBy_2 : pull p K (m + 1) (finSuccEquiv s).symm Qs ∈ smDep2 p _ K 1 (((m + 1) * k : ℕ) : ℝ) := by
    rw [Arithmetic.submoduleMatrix.ConstSaturation.pullEqRename]
    exact renameMemSubmDep_2 he hClear
  obtain ⟨h', δ, hAlgebraMapDistinct_2, hTwistEq, hMulBound_30, hElim_4⟩ := elim p K (s + 1) m ((m + 1) * k + 1)
    (pull p K (m + 1) (finSuccEquiv s).symm Qs) (((m + 1) * k : ℕ) : ℝ) (by omega)
    (lt_of_le_of_lt (Nat.le_add_right _ _) hp) hPolyEq_5 hPullEqBy_2 (by push_cast; linarith)
  set h := rename (finSuccEquiv s) h' with isLocalAux
  have listHeightLog : h ≠ 0 := fun h0 =>
    hAlgebraMapDistinct_2 ((rename_injective _ heAux).eq_iff.1 (h0.trans (map_zero _).symm))
  have hhom : h.IsHomogeneous δ := hTwistEq.rename_isHomogeneous
  have valRingAux_116 : grpOver p (fun _ : Option (Fin s) => m + 1) K h ∈
      idealDep p (((2 * ((s + 1) * m) + 1 + (s + 1) : ℕ) : ℝ)) Qs := by
    have h1 := pullMemIdealDep (p := p) (K := K) (n := m + 1) heAux hElim_4
    rw [hback, Arithmetic.submoduleMatrix.ConstSaturation.pullEqGrpOver] at h1
    convert h1 using 2
    push_cast
    ring
  have hspanA := rMemSm hClear (grpDep (fun _ => hn) hhom) valRingAux_116
  obtain ⟨subgroupAux_8, hG⟩ : ∃ subgroupAux_8 : Set (MatCoeffCarrier K (m + 1) (Fin s)), subgroupAux_8 = {x | ∃ J : ProjH fun _ : Fin s => m + 1,
      idlEqP p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ smDep p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        x = A * D p K J Q} :=
    ⟨_, rfl⟩
  set c := 2 * ((s + 1) * m) + 1 + (s + 1) with hc
  have hc0 : c ≤ 2 * (s + 1) * (m + 1) := by rw [hc]; nlinarith
  have key : ∀ I : ProjH fun _ : Option (Fin s) => m + 1, idlEqP p 1 I ≤ ((c : ℕ) : ℝ) →
      ∀ A ∈ smDep p (fun _ : Option (Fin s) => m + 1) K 1 (δ : ℝ),
      ev K _ (elimAevalEq p K s (m + 1)) (D p K I Qs * A) ∈ Submodule.span K subgroupAux_8 := by
    intro I hI A hA
    have hw := finsuppLePow (p := p) hn hI
    obtain ⟨t, cf, hexpAux, hcf⟩ := finsuppBound_4 (k := k) (N := c * p ^ (m + 1 - 1) + 1)
      (Nat.succ_pos _) hclAux I (by push_cast at hw ⊢; linarith)
    rw [map_mul, hexpAux, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases hcJ : cf J = 0
    · rw [hcJ, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hcf J hcJ
    have hA' : A ∈ smDep p _ K 1 (κ : ℝ) :=
      depIffSupp.2 fun a ha => (depIffSupp.1 hA a ha).trans (by exact_mod_cast hMulBound_30)
    have h1 : cf J ∈ smDep p _ K 1 ((c : ℕ) : ℝ) := fMemSubmDep hn hcF (hJI.trans hw)
    have h2 := mulDep h1 (submDepMembership_5 hn hA')
    refine Submodule.subset_span ?_
    rw [hG]
    refine ⟨J, (cBound_3 hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      cf J * ev K _ (elimAevalEq p K s (m + 1)) A,
      depIffSupp.2 fun a ha => (depIffSupp.1 h2 a ha).trans ?_, by ring⟩
    have : c + κ ≤ κ + 2 * (s + 1) * (m + 1) := by omega
    exact_mod_cast this
  have hσ : ev K _ (elimAevalEq p K s (m + 1)) (grpOver p (fun _ : Option (Fin s) => m + 1) K h) ∈
      Submodule.span K subgroupAux_8 := by
    refine (Submodule.span_le
      (p := (Submodule.span K subgroupAux_8).comap (ev K _ (elimAevalEq p K s (m + 1))).toLinearMap)).2 ?_ hspanA
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [grpOverEq_9 hn] at hσ
  subst hG
  obtain ⟨r, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : ProjH fun _ : Fin s => m + 1, idlEqP p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ smDep p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        (g i : MatCoeffCarrier K (m + 1) (Fin s)) = A * D p K J Q := fun i => (g i).2
  choose J hJA A hA hgA using hg
  refine ⟨r, J, fun i => f i • A i, pNeTotalDegree K s h, aevalNeZero_7 hhom listHeightLog,
    (totalDegreeBound_7 hhom).trans (hMulBound_30.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨hJA i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm
end Arithmetic.V.SubIffFam
end
end

/- P.M23930 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond.ExplicitInequalitiesCore
open Arithmetic.V Arithmetic.AllDegreesForm NumberField
namespace ValuationCondBaseBoundCond
/-- 由h1推出Q₁。 -/
theorem mulLeMulOfNonnegRightCastLe_2 {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ]
    {n s k Q Q₁ : ℕ}
    {J : ℝ} (h : ArithAllDegreesFormCond_6 F ι κ n s k Q J) (hQ : Q ≤ Q₁) : ArithAllDegreesFormCond_6 F ι κ n s k Q₁ J := by
  intro z ρ u g τ γ M h1 h2 h3 h4 h5
  refine h z ρ u g τ γ M h1 (fun i => ⟨⟨(h2 i).1.1, fun a => ?_⟩, (h2 i).2⟩) h3 h4 h5
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (modularCard.valueNonneg_7 _)).trans ((h2 i).1.2 a)
end ValuationCondBaseBoundCond
end Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond.ExplicitInequalitiesCore
end
end

/- P.M79999 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
noncomputable section
namespace Arithmetic.VariantsCore.BelowCond
open Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
namespace ExplicitInequalitiesCond_2
/-- 由整数约束推出乘积的上界。 -/
theorem logLePow_2 (N k a a' κ E g : ℕ) (h : N + k + a + a' + κ + E ≤ g) :
    (E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k ≤ 16 * (g + 4) ^ 4 := by
  have h1 : (E + 1) * (N + 1) * (κ + 1) * (a' + 1) ≤ (g + 4) * (g + 4) * (g + 4) * (g + 4) := by
    gcongr <;> omega
  have h2 : g + 4 ≤ (g + 4) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h3 : (g + 4) * (g + 4) * (g + 4) * (g + 4) = (g + 4) ^ 4 := by ring
  omega
/-- 由整数约束推出幂的上界。 -/
theorem degLeDeg (N k a a' κ E Γ g : ℕ) (h : N + k + a + a' + κ + E + Γ ≤ g) :
    16 * (a + a' + κ + E + k + N + Γ + 4) ^ 3 ≤ 16 * (g + 4) ^ 4 := by
  have h1 : (a + a' + κ + E + k + N + Γ + 4) ^ 3 ≤ (g + 4) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (g + 4) ^ 3 ≤ (g + 4) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega
end ExplicitInequalitiesCond_2
end Arithmetic.VariantsCore.BelowCond
end
noncomputable section
namespace Arithmetic.VariantsCore.BelowCond
open Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
namespace ExplicitInequalitiesCond
/-- 由线性关系推出cardMax的上界。 -/
theorem powBoundAux_159 (ζ φ : Type) [Fintype ζ] [Fintype φ] (A g : ℕ) (C : ℝ)
    (hcard : Fintype.card ζ + Fintype.card φ + A ≤ g) (hC : C ≤ g) :
    cardMax ζ φ A C ≤ 100 * (g + 2) ^ 4 := by
  unfold cardMax
  rw [Nat.ceil_le]
  have hs : ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ≤ (g : ℝ) + 2 := by
    have : Fintype.card ζ + Fintype.card φ + 2 ≤ g + 2 := by omega
    exact_mod_cast this
  have hA : (A : ℝ) + 2 ≤ (g : ℝ) + 2 := by
    have : A ≤ g := by omega
    exact_mod_cast Nat.add_le_add_right this 2
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hm : max C 0 + 1 ≤ (g : ℝ) + 2 := by
    have : max C 0 ≤ g := max_le hC hg
    linarith
  have hs₀ : (0 : ℝ) ≤ ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm₀ : (0 : ℝ) ≤ max C 0 + 1 := by have := le_max_right C 0; linarith
  calc 100 * ((A : ℝ) + 2) * ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ^ 2 * (max C 0 + 1)
      ≤ 100 * ((g : ℝ) + 2) * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) := by gcongr
    _ = ((100 * (g + 2) ^ 4 : ℕ) : ℝ) := by push_cast; ring
end ExplicitInequalitiesCond
end Arithmetic.VariantsCore.BelowCond
end
end

/- P.M89927 -/
/- 为消元与特化选取一致的次数界。 -/
section
section
namespace Arithmetic.V.BddDegA.ExplicitInequalitiesCore
open AbcStatement NumberField Height Module Arithmetic.V.EffectiveForm
/-- 要求LangCore.LangCond。 -/
def LangCond : Prop := LangCore.LangCond
end Arithmetic.V.BddDegA.ExplicitInequalitiesCore
end
end

/- P.M80106 -/
/- 为消元与特化选取一致的次数界。 -/
section
section
namespace Arithmetic.V.BddDegA.ExplicitInequalitiesCore
open AbcStatement NumberField Height Module Arithmetic.V.EffectiveForm
namespace LangCond
/-- 逐点验证对数高度的上界。 -/
theorem logHeightLeNatDegree {F : Type} [Field F] [NumberField F] (p : Polynomial F) (hp : p ≠ 0) :
    logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) ≤
      ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff) := by
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hsmulA : logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) =
      logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) := by
    rw [← logHeight_smul_eq_logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) (inv_ne_zero hl)]
    congr 1
    funext e
    simp [div_eq_inv_mul]
  rw [hsmulA, ← logHeight_comp_equiv Fin.revPerm]
  have honeA : ((fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) ∘ Fin.revPerm)
      0 = 1 := by
    simp [Polynomial.coeff_natDegree, hl]
  refine (Arithmetic.V.BddDegA.heightBound_6 F _ honeA).trans (le_of_eq ?_)
  exact Equiv.sum_comp Fin.revPerm (fun e : Fin (p.natDegree + 1) =>
      logHeight₁ (p.coeff e / p.leadingCoeff))
end LangCond
end Arithmetic.V.BddDegA.ExplicitInequalitiesCore
end
end

/- P.M81146 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
noncomputable section
namespace Arithmetic.LeadInlCarrier
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement V
open APF.ResGeo (PFC)
/-- 汇集θ、ε等数据。 -/
structure EtaleCoordinates (E F : Type) [Field E] [Field F] [Algebra E F] (d : ℕ) {φ ζ : Type}
    (z : φ → ζ → F) where
  θ : F
  ε : φ → F
  g : Fin d → E
  a : φ × Option ζ → Fin d → E
  root : θ ^ d + ∑ j, g j • θ ^ (j : ℕ) = 0
  adjoinEqTop_2 : IntermediateField.adjoin E {θ} = ⊤
  valueEq : ∀ f o, o.elim 1 (z f) * ε f = ∑ j, a (f, o) j • θ ^ (j : ℕ)
namespace EtaleCoordinates
variable {E F : Type} [Field E] [Field F] [Algebra E F] {d : ℕ} {φ ζ : Type} [Fintype φ]
  {z : φ → ζ → F}
  (κ : EtaleCoordinates E F d z)
/-- 以求和定义expBd。 -/
def expBd (β : φ → F) (N : ℕ) : F := ∑ f, κ.ε f ^ N / β f
/-- 以求和定义mvPolyNorm。 -/
def mvPolyNorm : F := d * κ.θ ^ (d - 1) + ∑ j, κ.g j • ((j : ℕ) * κ.θ ^ ((j : ℕ) - 1))
/-- 用幂运算定义mvP4。 -/
def mvP4 (β : φ → F) (N M : ℕ) : E := (Algebra.norm E
    (κ.expBd β N) * Algebra.norm E κ.mvPolyNorm ^ M)⁻¹
end EtaleCoordinates
/-- 要求所需的C存在。 -/
def NumberFieldFinrankCond_45 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L →
      (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤
        L + C * (1 + Real.log |(discr F : ℝ)|)
end Arithmetic.LeadInlCarrier
end
end

/- P.M11843 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.AllDegreesForm
open APF
variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]
variable (p) in
/-- 由frobeniusEquiv构造该量。 -/
private noncomputable abbrev wittVectorFrobeniusEquiv_2 : WittField p →+* WittField p :=
  (WittVector.frobeniusEquiv p (ResGeo.PFC p)).symm
variable (p) in
/-- 用幂运算定义该量。 -/
noncomputable def wittVectorFrobeniusEquiv (n : ℕ) (τ : R →+* WittField p) : R →+* WittField p :=
  (((WittVector.frobeniusEquiv p (ResGeo.PFC p)).symm : WittField p →+* WittField p) ^ (n - 1)).comp τ
/-- 由h.map推出IsUnit。 -/
theorem isUnitAux_37 {n : ℕ} {τ : R →+* WittField p} {x : R} (h : IsUnit (τ x)) :
    IsUnit (wittVectorFrobeniusEquiv p n τ x) :=
  h.map (wittVectorFrobeniusEquiv_2 p ^ (n - 1))
/-- 改写后证明幂恒等式。 -/
private theorem wittVectorEqZ (k : ℕ) (z : WittField p) :
    WittVector.frobenius^[k] ((wittVectorFrobeniusEquiv_2 p ^ k) z) = z := by
  rw [RingHom.coe_pow]
  exact Function.LeftInverse.iterate
    (WittVector.frobeniusEquiv p (ResGeo.PFC p)).apply_symm_apply k z
/-- 由整数约束推出幂恒等式。 -/
theorem wittVectorEq_57 {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (τ : R →+* WittField p) (q e : ℕ) (x : R) (y : WittField p)
    (h : (q : WittField p) ^ e * y = WittVector.frobenius^[n - d] (wittVectorFrobeniusEquiv p n τ x)) :
    (q : WittField p) ^ e * WittVector.frobenius^[d - 1] y = τ x := by
  have h' := congrArg WittVector.frobenius^[d - 1] h
  rw [← Function.iterate_add_apply, show d - 1 + (n - d) = n - 1 by omega, wittVectorFrobeniusEquiv,
    RingHom.comp_apply, wittVectorEqZ] at h'
  rw [← h', ← RingHom.coe_pow, map_mul, map_pow, map_natCast]
end Arithmetic.AllDegreesForm
end

/- P.M39754 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.AllDegreesForm
open NumberField
/-- 由div_nonneg推出秩非负。 -/
theorem logNonneg_3 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ normFinrank x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)
/-- 由线性关系推出属于Set.Icc。 -/
theorem iccMembership_7 {F : Type} [Field F] [NumberField F] {T : FinRules} {Q : ℕ} {J : ℝ}
    {q : ℕ} {M : 𝓞 F} {y : T.V → T.ι → 𝓞 F} {e : T.V → T.ι → ℕ} (hτ : ∀ l, T.τ l ≤ 1)
    (hJA : 0 < J) (hV : AdmLogSmallMachineData T Q J q M y e) :
    ∀ r ∈ T.rules, ∀ f ∈ r.pl, normFinrank (y r.z f.ϖ) / J ∈ Set.Icc 0 1 := by
  intro r hr f hf
  have hLeadingCoeffEq := (hV.mvPIffVal r hr f hf).2
  have hCardEq_10 : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hτ f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have hle : ((T.τ f.ϖ : ℝ) - 1 / (T.k : ℝ)) * J ≤ J :=
    mul_le_of_le_one_left hJA.le (by linarith)
  have h0 := logNonneg_3 (y r.z f.ϖ)
  exact ⟨div_nonneg h0 hJA.le, (div_le_one hJA).2 (by linarith)⟩
end Arithmetic.AllDegreesForm
end

/- P.M26648 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.AllDegreesForm
open APF Arithmetic.E Arithmetic.E.AtomRulesTh
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 逐点验证AbcAt3。 -/
theorem cardLeSelfPow : AbcAt3 := by
  intro D P hD hP F _ _ T J hOverEqArith hOverBd hτ hJA
  have hk : 1 ≤ T.k := hOverEqArith.card.2.2
  have hPowLeT_2 : T.k + 1 ≤ 20 * T.k ^ 4 := by
    have := Nat.le_self_pow (n := 4) (by norm_num) T.k
    omega
  set k' := 20 * T.k ^ 4
  set m := 2 * T.k * D k'
  obtain ⟨s, hsA, hPolyEq_3, hsN, hSqrtEqSqrtLeSqrt, hs⟩ := hD T.dep T.n k' hOverEqArith.ne hOverEqArith.dep
    (by have := hOverEqArith.card.1; omega) (by have := hOverEqArith.card.2.1; omega)
  obtain ⟨-, injRingHom, isCoprimeAlgebraMap_2, hmN⟩ := eqZeroOrPosLeSelfPow T.k (D k') m s.A s.N hk rfl hsA hsN hSqrtEqSqrtLeSqrt
  have hH : OrderHypotheses T s m := ⟨hOverEqArith, hτ, injRingHom, isCoprimeAlgebraMap_2, hPolyEq_3, hsN, hmN⟩
  intro M hM hMJ
  have hJ0Aux : 0 ≤ J :=
    nonneg_of_mul_nonneg_right ((logNonneg_3 M).trans hMJ) (by exact_mod_cast hk)
  have monicAux_38 : normFinrank M ≤ (m : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast injRingHom) hJ0Aux)
  obtain ⟨q, hq, hq2Aux, hy⟩ := hP F T s m J hH hOverBd hJA M hM monicAux_38
  have hIdealEqBy : 0 < J := primeCond q J hq hJ0Aux hq2Aux
  refine ⟨q, hq, hq2Aux, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, _, W, ζ, ξ, σ, l, τ, A, _, _, Z, w, hpq, inrInl_55, symplecticGroupAux_19, hU, hLinearIndependentGt, hMinpolyEq_5, hCardEqLeAddRight,
    hR⟩ := hy y e hV
  obtain ⟨hkN, hPowBound_4, hkp, hHatom⟩ := eqZeroOrPos_2 T.k (D k') m p s.N σ hk rfl hSqrtEqSqrtLeSqrt hsN hMinpolyEq_5 hCardEqLeAddRight
  refine ⟨p, hp, wittVectorFrobeniusEquiv p T.n τ, s.N * σ, hpq, isUnitAux_37 inrInl_55, hkp, hkN, hPowBound_4,
    fun y' hy' => ?_⟩
  have hYDvdQ : ∀ v l', (q : WittField p) ^ e v l' * WittVector.frobenius^[T.dep l' - 1] (y' v l') =
      τ (y v l') := fun v l' =>
    wittVectorEq_57 (hOverEqArith.dep l').1 (hOverEqArith.dep l').2 τ q (e v l') (y v l')
      (y' v l') (hy' v l')
  have hY0Aux : (fun v l' => WittVector.frobenius^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := hYDvdQ T.o l'
    rw [hV.zero, hV.small T.o hOverEqArith.zero] at h
    simpa using h
  have primeCond_24 := iccMembership_7 hτ hIdealEqBy hV
  have hRelGtEq := relGt_4 L hH primeCond_24 ξ Z w σ _ hY0Aux (hR _ hYDvdQ)
  obtain ⟨hAlgNeZero, hDepHalfPos⟩ := hs p W ζ ξ σ l Z w y' symplecticGroupAux_19 hU hLinearIndependentGt hHatom hCardEqLeAddRight
  have hRelDepEq : 0 < relDep_2 ξ Z w σ s :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hAlgNeZero) (Nat.cast_nonneg _)
  have hatom : ∀ a : IhCases T.ι T.V, saMvP2 (sm6.atom a) = 1 := fun _ => rfl
  intro r hr
  obtain ⟨hS, hK, hPowEqBy_9, hValueNonneg_24, hKBound_4, hlen, hplAux⟩ := WinWt.ruleForAllData T hOverEqArith k' (by omega) r hr
  have hPowEqBy_10 : saMvP2 r.S = 1 := rfl
  have hc : ∀ f ∈ r.pl, 0 ≤ normFinrank (y r.z f.ϖ) / J * f.g ∧
      normFinrank (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    obtain ⟨hd0Aux, hd1Core⟩ := primeCond_24 r hr f hf
    obtain ⟨hg0, hgk, -⟩ := hplAux f hf
    have hk3 : (T.k : ℝ) ≤ 3 * T.k := by linarith [(Nat.cast_nonneg T.k : (0 : ℝ) ≤ T.k)]
    exact ⟨mul_nonneg hd0Aux hg0,
      ((mul_le_mul hd1Core hgk hg0 zero_le_one).trans_eq (one_mul _)).trans hk3⟩
  obtain ⟨hC0Aux, hC⟩ := sumCond r.pl (fun f => normFinrank (y r.z f.ϖ) / J * f.g) T.k (3 * T.k)
    hlen (by positivity) hc
  have hErrBd := eqZeroOrPos T.k (D k') m _ r.γ _ hk rfl hAlgNeZero hC0Aux hC hValueNonneg_24 hKBound_4
  have ht := WinWt.sumCond_2 r.pl (fun f => normFinrank (y r.z f.ϖ) / J * f.g)
    (fun f => RLat.rel (subAux_57 ξ Z w σ s _ r.S) (subAux_57 ξ Z w σ s _ f.P))
    (fun f => RLat.rel (subAux_57 ξ Z w σ s _ r.S)
      (subAux_57 ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => evalSubmSubfield p T.dep (s.N * σ) y' r.S f.P)
    (fun f => evalSubmSubfield p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (RLat.rel (subAux_57 ξ Z w σ s _ r.S) (subAux_57 ξ Z w σ s _ (r.K T.o)))
    (evalSubmSubfield p T.dep (s.N * σ) y' r.S (r.K T.o)) (relDep_2 ξ Z w σ s)
    (1 / (k' : ℝ)) (1 / (m : ℝ)) hRelDepEq (by positivity) (fun f hf => (hc f hf).1)
    (hDepHalfPos _ _ hS hK (by rw [hPowEqBy_10]; omega))
    (fun f hf => by
      obtain ⟨-, -, hMatrixEq_10, hLeRflEq_9, hHatom_2⟩ := hplAux f hf
      exact ⟨hDepHalfPos _ _ hS hMatrixEq_10 (by rw [hPowEqBy_10]; omega),
        hDepHalfPos _ _ hS hHatom_2 (by rw [hPowEqBy_10, hatom]; omega)⟩)
    (hRelGtEq r hr)
  exact ht.trans (add_le_add le_rfl hErrBd)
end Arithmetic.AllDegreesForm
end

/- P.M97292 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace ArithAllDegreesFormCond_10
variable {p : ℕ} [Fact p.Prime]
/-- 分情形证明OrthonormalCond。 -/
theorem matrixAux_136 (σ : Type) [Fintype σ] [DecidableEq σ] : OrthonormalCond (1 : Matrix σ σ (WittField p)) := by
  have key : (fun α l => ((1 : Matrix σ σ (WittField p)) α l).coeff 0) = fun α =>
      Pi.single α (1 : ResGeo.PFC p) := by
    funext α l
    by_cases h : α = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Ne.symm h]
  unfold OrthonormalCond
  rw [key]
  convert (Pi.basisFun (ResGeo.PFC p) σ).linearIndependent using 1
  funext α
  rw [Pi.basisFun_apply]
/-- 由多项式不等式推出非正。 -/
theorem tNonpos_2 {t c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ ε > 0, ε ≤ 1 → t ≤ c * ε + d * ε * ε) :
    t ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  set ε := min 1 (e / (c + d + 1))
  have hpos : 0 < ε := lt_min one_pos (div_pos he (by linarith))
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ e / (c + d + 1) := min_le_right _ _
  have h3 : ε * (c + d + 1) ≤ e := (le_div_iff₀ (by linarith)).1 h2
  have h4 : d * ε * ε ≤ d * ε := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hd hpos.le)
    linarith
  have := h ε hpos h1
  nlinarith
/-- 由线性关系推出差的上界。 -/
theorem matrixMulLeMulOfNonnegLeft {X : Type*} [MetricSpace X] [RMA X] [CAT0 X] (x y x' y' : X)
    {ε : ℝ} (hx : dist x' x ≤ ε) (hy : dist y' y ≤ ε) :
    |cPair x y - cPair x' y'| ≤ radius x * ε + (radius y + ε) * ε := by
  have first : |cPair x y - cPair x y'| ≤ radius x * ε :=
    (matLeDist2 x y y').trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (valNN x))
  have hny : radius y' ≤ radius y + ε := by
    have := dist_triangle y' y 0
    simp only [RMA.radius] at *
    linarith
  have second : |cPair x y' - cPair x' y'| ≤ (radius y + ε) * ε := by
    rw [matE x y', matE x' y']
    exact (matLeDist2 y' x x').trans
      (mul_le_mul hny (by rwa [dist_comm]) dist_nonneg ((valNN y').trans hny))
  calc |cPair x y - cPair x' y'| = |(cPair x y - cPair x y') + (cPair x y' - cPair x' y')| := by ring_nf
    _ ≤ |cPair x y - cPair x y'| + |cPair x y' - cPair x' y'| := abs_add_le _ _
    _ ≤ radius x * ε + (radius y + ε) * ε := add_le_add first second
end ArithAllDegreesFormCond_10
open ArithAllDegreesFormCond_10 in
/-- 由多项式不等式推出该结论。 -/
theorem hruleZeta : ArithAllDegreesFormCond_10 := by
  intro hNlt p _ _ W n ζ ξ κ _ _ hex hrule htrAux A σ _ _ _ _ Z w a b hZImpl hw
  obtain ⟨κ₁, l, hZetaDistinct⟩ := hex.zeta
  obtain ⟨E, hE, valuationAlgebraMap_5⟩ := htrAux (I := Bool) (τ := fun _ => σ) Z w
      (fun _ => (1 : Matrix σ σ (WittField p)))
    (fun i => if i then a else b) hZImpl hw fun _ => matrixAux_136 σ
  have hG := hZetaDistinct.gram E a b hE
  set G := ∑ x, ∑ y, (a x : ℝ) * Ultralimits.cardEqT σ n κ x y * b y
  have key : ∀ ε > 0, ε ≤ 1 → |cPair (ξ Z w a) (ξ Z w b) - G| ≤
      (radius (ξ Z w a) + radius (ξ Z w b)) * ε + 1 * ε * ε := by
    intro ε hε _
    obtain ⟨Φ, Ψ, hΦ, hΨ, _, hN⟩ := valuationAlgebraMap_5 ε hε
    have hHomogGe : ∀ c : σ × Fin n → ℝ≥0, SuccH (isHomA hΦ (ξ E 1 c)) (ξ Z w c) ε →
        dist (isHomA hΦ (ζ E c)) (ξ Z w c) ≤ ε := fun c h => by
      rw [hrule.base E c hE] at h
      exact (hNlt p W.M fun _ => isHomA hΦ (ζ E c)).2.2 _ _ ε W.mass hε.le h
    have uniformPointsSucc := hHomogGe a (by simpa using hN true)
    have dbCore := hHomogGe b (by simpa using hN false)
    have hip : cPair (isHomA hΦ (ζ E a)) (isHomA hΦ (ζ E b)) = G := by
      rw [FMS.mat43]; exact hG
    have := matrixMulLeMulOfNonnegLeft (ξ Z w a) (ξ Z w b) _ _ uniformPointsSucc dbCore
    rw [hip] at this
    nlinarith
  have h0 := tNonpos_2 (add_nonneg (valNN _) (valNN _)) zero_le_one key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace ArithAllDegreesFormCond_2
variable {p : ℕ} [Fact p.Prime]
/-- 逐点验证两项恒等式。 -/
theorem xEqY_2 {L : Type*} [CRL L] {x y : L2F L} (h : ∀ ε > 0, SuccH x y ε) : x = y := by
  have le : ∀ {x y : L2F L}, (∀ ε > 0, SuccH x y ε) → ∀ a, x.step a ≤ y.step a := fun {x y} h a => by
    rw [y.left a]
    exact le_iInf₂ fun b hb => by simpa [sub_sub_cancel] using (h (a - b) (sub_pos.2 hb)).1 a
  exact L2F.ext (funext fun a => le_antisymm (le h a) (le (fun ε hε => (h ε hε).symm) a))
/-- 逐点验证LocU。 -/
theorem zModToFunGt_2 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {q : ℕ} [NeZero q] {E : σ → MSS → ZMod q}
    (hE : LocU fun ω α => E α ω) (i : τ ↪ σ) : LocU fun ω k => E (i k) ω := by
  classical
  let f : (σ → ZMod q) →+ (τ → ZMod q) :=
    { toFun := fun g k => g (i k), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g =>
    ⟨Function.extend i g 0, funext fun k => i.injective.extend_apply g 0 k⟩
  exact hE.comp (ResGeo.cardEqSubtype f hf)
/-- 逐点验证OrthonormalCond。 -/
theorem coeffBasisFun {σ τ : Type} [Fintype σ] [DecidableEq σ] (i : τ ↪ σ)
    (M : Matrix τ σ (WittField p))
    (h : ∀ k α, (M k α).coeff 0 = if α = i k then 1 else 0) : OrthonormalCond M := by
  have e : (fun k α => (M k α).coeff 0) = fun k => Pi.basisFun (ResGeo.PFC p) σ (i k) := by
    funext k α
    rw [h, Pi.basisFun_apply, Pi.single_apply]
  unfold OrthonormalCond
  rw [e]
  exact (Pi.basisFun _ σ).linearIndependent.comp _ i.injective
end ArithAllDegreesFormCond_2
open ArithAllDegreesFormCond_2 in
/-- 分情形证明该结论。 -/
theorem ruleZeta : ArithAllDegreesFormCond_2 := by
  intro _ p _ _ W n ζ ξ κ _ _ ex rule tr A σ τ _ _ _ _ Z w i a hZImpl hw ha
  classical
  obtain ⟨_, _, hζ⟩ := ex.zeta
  let S : Matrix τ σ ℤ := (1 : Matrix σ σ ℤ).submatrix i id
  let a' : τ × Fin n → ℝ≥0 := fun q => a (i q.1, q.2)
  let T : Bool → Type := fun b => cond b τ σ
  let submAux_51 : ∀ b, Fintype (T b) := fun b => by cases b <;> (dsimp only [T, cond]; infer_instance)
  let L : ∀ b, Matrix (T b) σ (WittField p) := fun b => match b with
    | false => (1 : Matrix σ σ (WittField p))
    | true => S.map (Int.cast : ℤ → WittField p)
  let b : ∀ b, T b × Fin n → ℝ≥0 := fun b => match b with
    | false => a
    | true => a'
  have isTranscendenceBasisElim_2 : OrthonormalCond (S.map (Int.cast : ℤ → WittField p)) := coeffBasisFun i _ fun k α => by
    by_cases h : α = i k <;> simp [S, Matrix.one_apply, h, eq_comm]
  have singleEqOne : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ], OrthonormalCond (1 : Matrix ρ ρ (WittField p)) :=
      fun {ρ} _ _ =>
    coeffBasisFun (Function.Embedding.refl ρ) _ fun k α => by
      by_cases h : α = k <;> simp [Matrix.one_apply, h, Ne.symm]
  obtain ⟨E, hE, opTgt⟩ := tr Z w L b hZImpl hw fun b => by cases b; exacts [singleEqOne, isTranscendenceBasisElim_2]
  have hEi : LocU fun ω k => E (i k) ω := zModToFunGt_2 hE i
  have evalEqZero_3 : (fun k ω => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω) = fun k => E (i k) := by
    funext k ω
    simp [S, Matrix.one_apply]
  have hU : LocU fun ω k => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω := by
    convert hEi using 3 with ω k
    exact congrFun (congrFun evalEqZero_3 k) ω
  have pulled := rule.pull E S (1 : Matrix τ τ (WittField p)) a' hE hU singleEqOne
  rw [evalEqZero_3, rule.base _ a' hEi, Matrix.one_mul] at pulled
  have base := rule.base E a hE
  have hMulEqSubmatrix : S.map (Int.cast : ℤ → WittField p) * w = w.submatrix i id := by
    ext k l
    simp [S, Matrix.mul_apply, Matrix.one_apply]
  have sub := hζ.sub E i a hE ha
  refine xEqY_2 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hn'⟩ := opTgt (ε / 2) (half_pos hε)
  have h0 : SuccH (isHomA hΦ (ζ E a)) (ξ Z w a) (ε / 2) := by
    have := hn' false
    rw [← base]
    simpa [L, b, Matrix.one_mul] using this
  have h1 : SuccH (isHomA hΦ (ζ E a)) (ξ Z (w.submatrix i id) a') (ε / 2) := by
    have e : ζ E a = ξ E (S.map (Int.cast : ℤ → WittField p)) a' := sub.trans pulled
    rw [e, ← hMulEqSubmatrix]
    simpa [L, b] using hn' true
  simpa [add_halves] using h0.symm.trans h1
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace MatrixIsUnitCond
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明OrthonormalCond。 -/
theorem isUnitWittVector {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (WittField p))
    (hM : IsUnit M.det) : OrthonormalCond M := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map _
  exact Matrix.linearIndependent_rows_of_isUnit unit
/-- 化简后证明两项恒等式。 -/
theorem xEqY_2 (hNlt : PrimeSubfieldCond_2) {M : FMS.{0} (ResGeo.PFC p)} {x y : M.F}
    (h : ∀ ε > 0, SuccH x y ε) : x = y := by
  have hx : AtTopCond_2 p (fun _ => x) x := ⟨0, Eventually.of_forall fun _ => by
    simpa using PPM.SuccH.reflA x le_rfl⟩
  have hy : AtTopCond_2 p (fun _ => x) y := ⟨1, Eventually.of_forall fun D =>
    h _ (by have : (0 : ℝ) < (p : ℝ) ^ D :=
              pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D; positivity)⟩
  exact (hNlt p M (fun _ => x)).2.1 x y hx hy
end MatrixIsUnitCond
open MatrixIsUnitCond in
/-- 改写后证明MatrixIsUnitCond。 -/
theorem hruleHbase : MatrixIsUnitCond := by
  intro hNlt p _ _ W n ζ ξ κ _ _ _ hrule hT σ _ _ M a hM hbase A _ _ Z w hZImpl hw
  obtain ⟨E, hE, valuationAlgebraMap_5⟩ := hT (I := Bool) (τ := fun _ => σ) Z w (fun b => bif b then M else 1)
      (fun _ => a) hZImpl hw
    (fun b => by cases b
                 · exact isUnitWittVector 1 (by simp)
                 · exact isUnitWittVector M hM)
  have statement_eq_proof_type : ξ E M a = ξ E 1 a := (hbase E hE).trans (hrule.base E a hE).symm
  refine xEqY_2 hNlt fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hi⟩ := valuationAlgebraMap_5 (ε / 2) (half_pos hε)
  have top := hi true
  have bot := hi false
  simp only [Bool.cond_true, Bool.cond_false, Matrix.one_mul] at top bot
  rw [statement_eq_proof_type] at top
  simpa using (top.symm.trans bot)
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SuccH sgSub MatMod)
namespace SubmZModCond_6
variable {p : ℕ} [Fact p.Prime]
/-- 按条件分段定义matrixAux_426。 -/
def matrixAux_426 {σ : Type} [DecidableEq σ] (s : Finset σ) (t : σ → (ResGeo.PFC p)ˣ) :
    Matrix σ σ (WittField p) :=
  Matrix.diagonal fun α => if α ∈ s then WittVector.teichmuller p (t α : ResGeo.PFC p) else 1
/-- 化简后证明matrixAux_426为一。 -/
theorem matrixEqOne_42 {σ : Type} [DecidableEq σ] (t : σ → (ResGeo.PFC p)ˣ) :
    matrixAux_426 ∅ t = 1 := by
  simp [matrixAux_426]
/-- 化简后证明matrixAux_426恒等式。 -/
theorem matrixEq_432 {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → (ResGeo.PFC p)ˣ) :
    matrixAux_426 Finset.univ t = Matrix.diagonal fun α =>
        WittVector.teichmuller p (t α : ResGeo.PFC p) := by
  simp [matrixAux_426]
/-- 分情形证明matrixAux_426恒等式。 -/
theorem matrixEq_444 [NeZero p] {σ : Type} [DecidableEq σ] {s : Finset σ} {β : σ}
    (hβ : β ∉ s)
    (t : σ → (ResGeo.PFC p)ˣ) : matrixAux_426 (insert β s) t =
        matrixAux_90 β (t β) (matrixAux_426 s t) := by
  ext α k
  by_cases hk : k = β
  · subst hk
    by_cases hα : α = k
    · subst hα
      simp [matrixAux_426, matrixAux_90, hβ]
    · simp [matrixAux_426, matrixAux_90, Matrix.diagonal_apply_ne _ hα]
  · simp [matrixAux_426, matrixAux_90, hk, Matrix.diagonal_apply]
    split_ifs <;> simp_all
/-- 分情形证明OrthonormalCond。 -/
theorem matrixAux_434 [NeZero p] {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (t : σ → (ResGeo.PFC p)ˣ) :
    OrthonormalCond (matrixAux_426 s t) := by
  let u : σ → (ResGeo.PFC p)ˣ := fun α => if α ∈ s then t α else 1
  have e : (fun α l => (matrixAux_426 s t α l).coeff 0) = u • fun α =>
      Pi.basisFun (ResGeo.PFC p) σ α := by
    funext α l
    by_cases hα : α = l
    · subst hα
      by_cases hs : α ∈ s <;> simp [matrixAux_426, u, hs, Units.smul_def]
    · have hl : l ≠ α := Ne.symm hα
      simp [matrixAux_426, u, Matrix.diagonal_apply_ne _ hα, hl]
  unfold OrthonormalCond
  rw [e]
  exact (Pi.basisFun (ResGeo.PFC p) σ).linearIndependent.units_smul u
/-- 逐点验证两项恒等式。 -/
theorem yEq_6 (lim : PrimeSubfieldCond_2) {M : FMS.{0} (ResGeo.PFC p)} (N : MatMod M) {y z : M.F}
    (hy : N.DifferentiableIcc y)
    (s : ℕ → (ResGeo.PFC p)ˣ) (h : AtTopCond_2 p (fun D => sgSub (N.tor p D (s D)) • y) z) :
        z = y := by
  have fix : (fun D => sgSub (N.tor p D (s D)) • y) = fun _ => y :=
    funext fun D => APF.PPM.sgEqX fun a => MatMod.stabA (hy a) _
  rw [fix] at h
  have const : AtTopCond_2 p (fun _ => y) y := ⟨0, .of_forall fun _ => SuccH.reflA y (by simp)⟩
  exact (lim p M fun _ => y).2.1 z y h const
end SubmZModCond_6
open SubmZModCond_6 in
/-- 用归纳法证明SubmZModCond_6。 -/
theorem limKey : SubmZModCond_6 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hR _ σ _ _ E a t hE
  have key : ∀ s : Finset σ, ξ E (matrixAux_426 s t) a = ζ E a := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [matrixEqOne_42]; exact hR.base E a hE
    | insert β s hβ ih =>
      obtain ⟨N, edgeAux_6, hdescAux⟩ := hR.smLeSum E β hE
      have h := hdescAux (matrixAux_426 s t) a (t β) (matrixAux_434 s t)
      beta_reduce at h edgeAux_6
      rw [ih, ← matrixEq_444 hβ] at h
      exact yEq_6 lim N (edgeAux_6 a) _ h
  simpa [matrixEq_432] using key Finset.univ
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace ArithAllDegreesFormCond_4
/-- 由Matrix构造matrixAux_266。 -/
def matrixAux_266 {R σ : Type} [CommRing R] [DecidableEq σ] (α γ : σ) (c : R) : Matrix σ σ R :=
  (1 : Matrix σ σ R).updateRow α (Pi.single α (1 : R) + c • (Pi.single γ (1 : R) : σ → R))
/-- 用外延性验证matrixAux_266为一。 -/
theorem matrixEqOne_27 {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ)
    (c : R) :
    (matrixAux_266 α γ c).det = 1 := by
  have mulLeAdd : ∀ k : σ, (Pi.single k (1 : R) : σ → R) = (1 : Matrix σ σ R) k := by
    intro k
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  unfold matrixAux_266
  rw [mulLeAdd α, mulLeAdd γ, Matrix.det_updateRow_add_smul_self _ h, Matrix.det_one]
/-- 分情形证明和式恒等式。 -/
theorem updateRowEqMatrix_2 {R σ A : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    (w : Matrix σ A R)
    (α γ : σ) (c : R) : w.updateRow α (w α + c • w γ) = matrixAux_266 α γ c * w := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixAux_266, Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply,
        Finset.sum_add_distrib,
      (add_mul)]
  · simp [matrixAux_266, Matrix.mul_apply, Matrix.updateRow_ne hk, Matrix.one_apply]
end ArithAllDegreesFormCond_4
/-- 改写后证明该结论。 -/
theorem hruleMatrix_2 : ArithAllDegreesFormCond_4 := by
  intro hN primeCond_23 hSB p _ _ W n ζ ξ κ hn hp hex hrule hT hU A σ _ _ _ _ Z w a α γ i χ hNeA hZImpl hw hlev
  rw [ArithAllDegreesFormCond_4.updateRowEqMatrix_2]
  refine primeCond_23 hN p W n ζ ξ κ hn hp hex hrule hT
      (ArithAllDegreesFormCond_4.matrixAux_266 α γ ((p : WittField p) ^ i * χ)) a ?_ ?_ Z w hZImpl hw
  · rw [ArithAllDegreesFormCond_4.matrixEqOne_27 hNeA]
    exact isUnit_one
  · intro E hE
    exact hSB hN p W n ζ ξ κ hn hp hex hrule hT hU E a α γ i χ hNeA hE hlev
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
end

/- P.M19389 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace SubfieldMatrixCond
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明IsUnit。 -/
theorem isUnitMatrix {B : Type} [Fintype B] [DecidableEq B] (l : B) (t : (ResGeo.PFC p)ˣ) :
    IsUnit (Matrix.diagonal (Function.update 1 l
        (WittVector.teichmuller p (t : ResGeo.PFC p)))).det := by
  rw [Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun k _ => ?_
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self]
    exact t.isUnit.map (WittVector.teichmuller p)
  · rw [Function.update_of_ne hk]
    exact isUnit_one
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEq_202 {A σ : Type} [Fintype A] [DecidableEq A] (l : A)
    (t : (ResGeo.PFC p)ˣ)
    (w : Matrix σ A (WittField p)) :
    w * Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : ResGeo.PFC p))) =
        matrixAux_90 l t w := by
  ext α k
  rw [Matrix.mul_diagonal, matrixAux_90, Matrix.of_apply]
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self, ite_eq_left rfl, mul_comm]
  · rw [Function.update_of_ne hk, ite_eq_right hk, Pi.one_apply, mul_one]
/-- 逐点验证所需的Φ存在。 -/
theorem isHomogeneousEq_3 {W : ResGeo.ResGG p} (u : (APF.PPM.mvMat W.M)ˣ) :
    ∃ (Φ : W.M.toSMS.Hom W.M.toSMS) (hΦ : FMS.SubAppH Φ), ∀ x, isHomA hΦ x =
        APF.PPM.sgSub u • x := by
  obtain ⟨Φ, hΦ, app⟩ := FMS.app12 u
  exact ⟨Φ, hΦ, fun x => L2F.ext (funext
      fun s => by rw [APF.PPM.isHomEqApp, APF.PPM.sgEqStep, app])⟩
/-- 由div_atTop推出幂的上界。 -/
theorem powBoundAux_241 (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop,
    c / (p : ℝ) ^ D ≤ ε :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))).eventually (ge_mem_nhds hε)
end SubfieldMatrixCond
open SubfieldMatrixCond in
/-- 改写后证明SubfieldMatrixCond。 -/
theorem ruleEventuallyAll : SubfieldMatrixCond := by
  intro p _ _ _ _ _ ξ _ _ _ _ rule _ _ _ l t
  refine ⟨isUnitMatrix l t, fun Z I τ _ _ L a hZImpl hL => ⟨Z, hZImpl, fun ε hε => ?_⟩⟩
  obtain ⟨N, -, tendstoGtEval⟩ := rule.smLeSum Z l hZImpl
  choose c hc using fun i => tendstoGtEval (L i) (a i) t (hL i)
  obtain ⟨D, hD⟩ := ((eventually_all.2 hc).and
      (eventually_all.2 fun i => powBoundAux_241 (p := p) (c i) hε)).exists
  obtain ⟨Φ, hΦ, polynomialAeval_27⟩ := isHomogeneousEq_3 (N.tor p D (adjoinRoot D t))
  obtain ⟨Ψ, hΨ, hSingleEq_3⟩ := isHomogeneousEq_3 (N.tor p D (adjoinRoot D t))⁻¹
  refine ⟨Φ, Ψ, hΦ, hΨ, fun y => ?_, fun i => ?_⟩
  · rw [hSingleEq_3, polynomialAeval_27, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rw [polynomialAeval_27, matrixEq_202]
    exact (hD.1 i).mono (hD.2 i)
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
open APF.ResGeo (LocU cardEqSubtype)
namespace MatrixDetCond_9
/-- 按条件分段定义matrixAux_505。 -/
def matrixAux_505 {σ A : Type} [DecidableEq A] (i : σ ↪ A) : Matrix σ (A ⊕ Unit) ℤ :=
  Matrix.of fun α x => if x = Sum.inl (i α) then 1 else 0
/-- 化简后证明和式恒等式。 -/
theorem matrixEqInl_6 {σ A R : Type} [Fintype A] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (x : A ⊕ Unit → R)
    (α : σ) : ∑ β, ((matrixAux_505 i α β : ℤ) : R) * x β = x (Sum.inl (i α)) := by
  simp [matrixAux_505]
/-- 改写后证明乘积恒等式。 -/
theorem inlEq_47 {τ σ A R : Type} [Fintype σ] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (M : Matrix τ σ R) (γ : τ) (β : σ) :
    (M * (matrixAux_505 i).map (Int.cast : ℤ → R)) γ (Sum.inl (i β)) = M γ β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single β]
  · simp [matrixAux_505]
  · intro b _ hb
    have : i β ≠ i b := fun h => hb (i.injective h).symm
    simp [matrixAux_505, this]
  · simp
variable {p : ℕ} [Fact p.Prime]
/-- 逐点验证OrthonormalCond。 -/
theorem matrixCast_7 {τ σ A : Type} [Fintype σ] [DecidableEq A] (i : σ ↪ A)
    {M : Matrix τ σ (WittField p)} (hM : OrthonormalCond M) :
        OrthonormalCond (M * (matrixAux_505 i).map (Int.cast : ℤ → WittField p)) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft (ResGeo.PFC p) (ResGeo.PFC p) fun β =>
      Sum.inl (i β)) ?_
  have h : (LinearMap.funLeft (ResGeo.PFC p) (ResGeo.PFC p) fun β => Sum.inl (i β)) ∘
      (fun γ l => ((M * (matrixAux_505 i).map (Int.cast : ℤ → WittField p)) γ l).coeff 0) = fun γ β =>
          (M γ β).coeff 0 := by
    funext γ β
    simp [LinearMap.funLeft_apply, inlEq_47]
  rw [h]
  exact hM
/-- 逐点验证OrthonormalCond。 -/
theorem wittVectorConstantCoeff_2 {τ σ A : Type} [Fintype σ] {L : Matrix τ σ (WittField p)} {w : Matrix σ A (WittField p)}
    (hL : OrthonormalCond L) (hw : OrthonormalCond w) : OrthonormalCond (L * w) := by
  let f : WittField p →+* ResGeo.PFC p := WittVector.constantCoeff
  have hw' : (w.map f).row = fun α l => (w α l).coeff 0 := by
    funext α l
    simp [Matrix.row, f, WittVector.constantCoeff_apply]
  have hinj : Function.Injective fun v => Matrix.vecMul v (w.map f) :=
    Matrix.vecMul_injective_iff.2 (by rw [hw']; exact hw)
  have := hL.map' (Matrix.vecMulLinear (w.map f)) (LinearMap.ker_eq_bot.2 hinj)
  have h : (Matrix.vecMulLinear (w.map f)) ∘ (fun γ α => (L γ α).coeff 0) = fun γ l =>
      ((L * w) γ l).coeff 0 := by
    funext γ l
    simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply, f,
        ← WittVector.constantCoeff_apply,
      map_sum]
  rw [h] at this
  exact this
end MatrixDetCond_9
open MatrixDetCond_9 in
/-- 逐点验证MatrixDetCond_9。 -/
theorem ruleEquiv : MatrixDetCond_9 := by
  intro traceEqZero p _ _ W n ζ ξ κ _ _ _ rule move_coordinatePartition A σ I τ _ _ _ _ _ _ Z w L a hZImpl hw hL
  classical
  obtain ⟨i, g, hdetAux, hg⟩ := traceEqZero p A σ w hw
  obtain ⟨V, hZV, -, -⟩ := rule.indepFunGt (B := Unit) Z Z hZImpl hZImpl
  let e : A ⊕ Unit ≃ Option A := (Equiv.optionEquivSumPUnit A).symm
  let g' : Matrix (A ⊕ Unit) (A ⊕ Unit) (WittField p) := g.submatrix e e
  let P : Matrix σ (A ⊕ Unit) (WittField p) := (matrixAux_505 i).map (Int.cast : ℤ → WittField p)
  let Q : Matrix A (A ⊕ Unit) (WittField p) :=
      (matrixAux_505 (Function.Embedding.refl A)).map (Int.cast : ℤ → WittField p)
  have hdet' : g'.det = 1 := by simp [g', Matrix.det_submatrix_equiv_self, hdetAux]
  have boundedDegree_141 : P * g' = w * Q := by
    refine Matrix.ext fun α y => ?_
    rcases y with l | u
    · rw [show Sum.inl l = Sum.inl ((Function.Embedding.refl A) l) from rfl, inlEq_47]
      simp [g', e, P, Matrix.mul_apply, matrixAux_505, (hg α).2 l]
    · simp [g', e, P, Q, Matrix.mul_apply, matrixAux_505, (hg α).1]
  obtain ⟨-, algMap147⟩ := move_coordinatePartition g' hdet'
  obtain ⟨E, hE, valuationAlgebraMap_5⟩ := algMap147 (Sum.elim Z V) (fun j => L j * P) a hZV fun j =>
      matrixCast_7 i (hL j)
  have hsub : LocU fun ω α => E (Sum.inl (i α)) ω := by
    have hinj : Function.Injective fun α => (Sum.inl (i α) : A ⊕ Unit) :=
      Sum.inl_injective.comp i.injective
    exact hE.comp (cardEqSubtype (AddMonoidHom.pi fun α => Pi.evalAddMonoidHom _ (Sum.inl (i α)))
      fun c => ⟨Function.extend _ c 0, funext fun α => hinj.extend_apply c 0 α⟩)
  refine ⟨fun α => E (Sum.inl (i α)), hsub, fun ε hε => ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hN⟩ := valuationAlgebraMap_5 ε hε
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun j => ?_⟩
  have hEImpl : (fun α ω => ∑ β, ((matrixAux_505 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun α =>
      E (Sum.inl (i α)) := by
    funext α ω
    exact matrixEqInl_6 i (fun β => E β ω) α
  have hE'' : (fun ω α => ∑ β, ((matrixAux_505 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun ω α =>
      E (Sum.inl (i α)) ω := by
    funext ω α
    exact matrixEqInl_6 i (fun β => E β ω) α
  have hZ' : (fun l ω => ∑ β, ((matrixAux_505 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = Z := by
    funext l ω
    exact matrixEqInl_6 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have hZCore_2 : (fun ω l => ∑ β, ((matrixAux_505 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = fun ω l => Z l ω := by
    funext ω l
    exact matrixEqInl_6 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h1 := rule.pull E (matrixAux_505 i) (L j) (a j) hE (by rw [hE'']; exact hsub) (hL j)
  have h2 := rule.pull (Sum.elim Z V) (matrixAux_505 (Function.Embedding.refl A)) (L j * w) (a j) hZV
    (by rw [hZCore_2]; exact hZImpl) (wittVectorConstantCoeff_2 (hL j) hw)
  rw [hEImpl] at h1
  rw [hZ'] at h2
  have h3 : L j * w * Q = L j * P * g' := by rw [Matrix.mul_assoc, ← boundedDegree_141, ← Matrix.mul_assoc]
  have hj := hN j
  beta_reduce at hj h1 h2 ⊢
  rw [h1, h2, h3]
  exact hj
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
/-- 要求幂恒等式。 -/
def SubmZModCond_14 : Prop := PrimeSubfieldCond_2 → MatrixIsUnitCond → SubmZModCond_6 →
    PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ _ =>
  SubmZModCond_4 ξ → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a
      (α γ : σ) (i : ℕ)
    (t : ResGeo.PFC p), α ≠ γ → LocU (fun ω α => E α ω) →
        (∀ m, subMemL (fun j => a (α, j)) (m + i) ≤ subMemL (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (WittField p)).updateRow α
      (Pi.single α (1 : WittField p) + ((p : WittField p) ^ i * WittVector.teichmuller p t) •
          (Pi.single γ (1 : WittField p) : σ → WittField p)))
      a = ζ E a
/-- 要求Matrix.diagonal恒等式。 -/
def SubmZModCond_5 : Prop := PrimeSubfieldCond_2 → ArithAllDegreesFormCond_11 → ArithAllDegreesFormCond_2 → ArithAllDegreesFormCond_10 → MatrixIsUnitCond → SubmZModCond_6 →
    SubmZModCond_14 →
  PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ _ => SubmZModCond_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a (u : σ → WittField p),
    LocU (fun ω α => E α ω) → (∀ α, (p : WittField p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open Arithmetic.AllDegreesForm
/-- 由lim推出SubmZModCond_18。 -/
theorem limGram (gramAux_6 : ArithAllDegreesFormCond_11) (gram : ArithAllDegreesFormCond_10) (sub : ArithAllDegreesFormCond_2) (gramAux_8 : MatrixIsUnitCond)
    (lamVec : SubmZModCond_6) (gramAux_9 : SubmZModCond_14) (one : SubmZModCond_5) :
        SubmZModCond_18 :=
  fun lim => one lim gramAux_6 sub gram gramAux_8 lamVec gramAux_9
/-- 由limRule推出LamCond_2。 -/
theorem gramNormal (gramAux_6 : ArithAllDegreesFormCond_11) (gram : ArithAllDegreesFormCond_10) (sub : ArithAllDegreesFormCond_2) (normal : SystemLeadCond_2)
    (gramAux_8 : MatrixIsUnitCond)
    (lamVec : SubmZModCond_6) (gramAux_9 : SubmZModCond_14) (one : SubmZModCond_5)
    (unit : ArithAllDegreesFormCond_3)
    (gramAux_7 : SubmZModCond_9) (mvPDvdEval : ArithAllDegreesFormCond_4) : LamCond_2 :=
  limRule gramAux_6 gram sub normal gramAux_8 lamVec
    (limGram gramAux_6 gram sub gramAux_8 lamVec gramAux_9 one) unit gramAux_7 mvPDvdEval
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
/-- 化简后证明两项恒等式。 -/
private theorem xEqY_2 (lim : PrimeSubfieldCond_2) {p : ℕ} [Fact p.Prime] {M : FMS.{0} (ResGeo.PFC p)}
    {x y : M.F}
    (C : ℝ) (h : ∀ ε > 0, SuccH x y (C * ε)) : x = y := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (lim p M fun _ => x).2.1 x y ⟨0, .of_forall fun D => SuccH.reflA x (by simp)⟩
      ⟨C, .of_forall fun D => ?_⟩
  have e := h (1 / (p : ℝ) ^ D) (by positivity)
  rwa [mul_one_div] at e
/-- 清分母后证明SuccH。 -/
private theorem sfGe {p : ℕ} [Fact p.Prime] {M : FMS.{0} (ResGeo.PFC p)} {x y : M.F} {c : ℝ}
    (t : ℝ≥0) (h : SuccH x y c) : SuccH (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RMA.valEqZero3, RMA.valEqZero3]
    exact SuccH.reflA _ (by simp)
  have tpos : (0 : ℝ) < t := by positivity
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [L2F.stepBd ht, L2F.stepBd ht]
  · convert h.1 (a / t) using 2
    field_simp
  · convert h.2 (a / t) using 2
    field_simp
/-- 用外延性验证OrthonormalCond。 -/
private theorem matrixAux_136 {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    OrthonormalCond (1 : Matrix σ σ (WittField p)) := by
  have e : (fun α l => ((1 : Matrix σ σ (WittField p)) α l).coeff 0) = fun α =>
      Pi.basisFun (ResGeo.PFC p) σ α := by
    ext α l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  unfold OrthonormalCond
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent
/-- 由多项式不等式推出该结论。 -/
theorem limRule_2 : ArithAllDegreesFormCond_11 := by
  intro lim p _ _ W n ζ ξ κ _ _ ex rule tr
  obtain ⟨κ₁, l, z⟩ := ex.zeta
  classical
  refine ⟨fun {A σ} _ _ _ Z w a b hZImpl hw => ?_, fun {A σ} _ _ _ Z w t a hZImpl hw => ?_⟩
  · obtain ⟨E, hE, opTgt⟩ := tr (I := Fin 3) (τ := fun _ => σ) Z w (fun _ => 1) ![a, b, a + b] hZImpl hw
      fun _ => matrixAux_136
    refine xEqY_2 lim 3 fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := opTgt ε hε
    have n0 := hN 0
    have n1 := hN 1
    have n2A := hN 2
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons,
      Matrix.tail_cons, rule.base E _ hE, z.add E a b hE] at n0 n1 n2A
    rw [isHomA, FMS.coneE] at n2A
    have := n2A.symm.trans (n0.box n1)
    exact this.mono (by linarith)
  · obtain ⟨E, hE, opTgt⟩ := tr (I := Fin 2) (τ := fun _ => σ) Z w (fun _ => 1) ![a, t • a] hZImpl hw
      fun _ => matrixAux_136
    refine xEqY_2 lim (1 + t) fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := opTgt ε hε
    have n0 := hN 0
    have n1 := hN 1
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, rule.base E _ hE,
      z.smul E t a hE] at n0 n1
    rw [isHomA, FMS.cone2] at n1
    have := n1.symm.trans (sfGe t n0)
    exact this.mono (by nlinarith)
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
end

/- P.M78178 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}
/-- 以求和定义topBot_3。 -/
def topBot_3 (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, (eNNRealLeMetric n κ (fun j => a (top β, j)) - eNNRealLeMetric n κ fun j => a (bot β, j))
/-- 要求幂的上界。 -/
def SubmZModCond_26 (ξ : SubmZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittField p),
    LocU (fun ω α => Z α ω) → OrthonormalCond w → Function.Injective (Sum.elim top bot) →
    (∀ β, SubMem (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : WittField p))) →
    k * radius (ξ Z w a) ^ 2 - topBot_3 κ top bot a ≤
      cPair (evalE7 p (fun v => oneCl (N v : ZMod p)) (fun v => ξ Z (matrixAux_83 top bot (N v : WittField p) w) a) (onePointSubfield_2 s))
        (ξ Z (matrixAux_83 top bot s w) a)
/-- 汇集fin、fib等数据。 -/
structure SubmZModMatrixBotData (ξ : SubmZModCarrier W n) (κ : ℝ) {A σ B : Type} [Fintype A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p)) (top bot : B → σ) {k : ℕ} (N : Fin k → ℤ) (s : WittField p)
    (a b : σ × Fin n → ℝ≥0) (c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M) : Prop where
  fin : c.MatEnd
  fib : c.rHBd (onePointSubfield_2 s) = ξ Z (matrixAux_83 top bot s w) b
  specIdentity : ∀ᶠ t in cofinite, c.rHBd (t : ResGeo.PFC p) = ξ Z (matrixAux_83 top bot (WittVector.teichmuller p t) w) b
  deg : ∑ v, cPair (ξ Z (matrixAux_83 top bot (N v : WittField p) w) a) (ξ Z (matrixAux_83 top bot (N v : WittField p) w) b) -
      topBot_3 κ top bot b ≤ ∑ v, c.intSubr (oneCl (N v : ZMod p)) (ξ Z (matrixAux_83 top bot (N v : WittField p) w) a) - c.rHEqSupp
/-- 要求所需的c存在。 -/
def SubmZModCond_27 (ξ : SubmZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittField p),
    LocU (fun ω α => Z α ω) → OrthonormalCond w → Function.Injective (Sum.elim top bot) →
    (∀ β, SubMem (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : WittField p))) → ∃ c, SubmZModMatrixBotData ξ κ Z w top bot N s a a c
/-- 逐点定义matrixAux_163。 -/
def matrixAux_163 {A σ : Type} [DecidableEq σ] (α γ : σ) (t : WittField p) (w : Matrix σ A (WittField p)) : Matrix σ A (WittField p) :=
  matrixAux_83 (fun _ : Unit => α) (fun _ => γ) t w
/-- 汇集fin、dg等数据。 -/
structure IsUnitRelativeInequalityAtCond (ξ : SubmZModCarrier W n) (κ : ℝ) {A σ : Type} [Fintype A] [Fintype σ] [DecidableEq σ]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p)) (α γ : σ) (e : σ × Fin n → ℝ≥0) (F : Finset (ResGeo.PFC p))
    (c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M) : Prop where
  fin : c.MatEnd
  dg : c.rHEqSupp ≤ eNNRealLeMetric n κ (fun j => e (α, j)) - eNNRealLeMetric n κ fun j => e (γ, j)
  fib : ∃ B : Finset (ResGeo.PFC p), Disjoint B F ∧ ∀ t : ResGeo.PFC p, t ∉ B → ∀ t' : WittField p, t'.coeff 0 = t →
    c.rHBd (t : ResGeo.PFC p) = ξ Z (matrixAux_163 α γ t' w) e ∧
      radius (ξ Z w e) ^ 2 ≤ c.intSubr (t : ResGeo.PFC p) (ξ Z (matrixAux_163 α γ t' w) e)
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end

/- P.M23115 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
/-- 要求SubmZModCond_15。 -/
def PrimeNeZeroCond_36 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ξ : SubmZModCarrier W n) (κ : ℝ) (ζ : BotCases W n),
  BaseSubmZModBotData ζ ξ κ → SubmZModCond_26 ξ κ → SubmZModCond_15 ξ κ
/-- 要求SubmZModCond_26。 -/
def PrimeNeZeroCond_44 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ξ : SubmZModCarrier W n) (κ : ℝ) (ζ : BotCases W n),
  BaseSubmZModBotData ζ ξ κ → SubmZModCond_27 ξ κ → SubmZModCond_26 ξ κ
/-- 要求top。 -/
def PrimeNeZeroCond_22 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ξ : SubmZModCarrier W n) (κ : ℝ) (ζ : BotCases W n),
  BaseSubmZModBotData ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittField p)
    (a b : σ × Fin n → ℝ≥0), LocU (fun ω α => Z α ω) → OrthonormalCond w → Function.Injective (Sum.elim top bot) →
    (∀ β j, b (top β, j) = b (bot β, j)) →
    SubmZModMatrixBotData ξ κ Z w top bot N s a b (BinFm.monEnd.coeffEqSupp (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) (ξ Z w b))
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end

/- P.M56422 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
/-- 要求top。 -/
def PrimeNeZeroCond_54 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ)
    (ξ : SubmZModCarrier W n) (κ : ℝ) (ζ : BotCases W n),
  BaseSubmZModBotData ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ)
    (s : WittField p)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) (c₁ c₂ : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M),
    LocU (fun ω α => Z α ω) → OrthonormalCond w → Function.Injective (Sum.elim top bot) →
    Function.Injective (fun v => (N v : ZMod p)) →
    SubmZModMatrixBotData ξ κ Z w top bot N s a b₁ c₁ → SubmZModMatrixBotData ξ κ Z w top bot N s a b₂ c₂ →
    SubmZModMatrixBotData ξ κ Z w top bot N s a (b₁ + b₂) ((APF.RMA.box (c₁) (c₂)))
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end

/- P.M82011 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace SystemLeadCond_2
/-- 用外延性验证Tendsto。 -/
private theorem tendstoGtMax (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    Tendsto (fun k : ℕ => μ.real (Ici (a - 1 / ((k : ℝ) + 1)))) atTop (𝓝 (μ.real (Ici a))) := by
  have anti : Antitone fun k : ℕ => Ici (a - 1 / ((k : ℝ) + 1)) := by
    intro k k' hk
    refine Ici_subset_Ici.2 (sub_le_sub_left ?_ a)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have inter : (⋂ k : ℕ, Ici (a - 1 / ((k : ℝ) + 1))) = Ici a := by
    ext t
    simp only [mem_iInter, mem_Ici]
    refine ⟨fun h => le_of_not_gt fun lt => ?_, fun h k => (sub_le_self a (by positivity)).trans h⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
    linarith [h k]
  have lim := tendsto_measure_iInter_atTop (μ := μ)
      (fun _ => measurableSet_Ici.nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  rw [inter] at lim
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim
/-- 改写后证明y.rankMes恒等式。 -/
private theorem gEq_14 {L : Type} [CRL L] {y : L2F L} {G : Measure ℝ} [IsFiniteMeasure G]
    (h : ∀ δ > 0, ∃ x : L2F L, x.rankMes = G ∧ SuccH x y δ) : y.rankMes = G := by
  have pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  refine L2F.mesIciEq y fun a => le_antisymm ?_ ?_
  · rw [← L2F.rankstep]
    refine ge_of_tendsto' (tendstoGtMax y.rankMes a) fun k => ?_
    obtain ⟨x, hx, opTgt⟩ := h _ (pos k)
    rw [← hx, L2F.rankstep, L2F.rankstep]
    exact L2F.strictMonotoneLe (opTgt.1 a)
  · refine ge_of_tendsto' (tendstoGtMax G a) fun k => ?_
    obtain ⟨x, hx, opTgt⟩ := h _ (pos k)
    rw [← hx, L2F.rankstep]
    exact L2F.strictMonotoneLe (opTgt.2 a)
/-- 由多项式不等式推出radius恒等式。 -/
private theorem sEq_43 {L : Type} [CRL L] {y : L2F L} {s : ℝ}
    (h : ∀ δ > 0, ∃ x : L2F L, radius x = s ∧ SuccH x y δ) : radius y = s := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have root : (0 : ℝ) < √(totalRank L) + 1 := by positivity
  obtain ⟨x, hx, opTgt⟩ := h (ε / (√(totalRank L) + 1)) (div_pos hε root)
  have close : dist x y ≤ ε / (√(totalRank L) + 1) * √(totalRank L) :=
    L2F.distLeMul4 (div_pos hε root).le (fun a => opTgt.1 a) fun a => opTgt.2 a
  have small : ε / (√(totalRank L) + 1) * √(totalRank L) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ root]
    nlinarith [Real.sqrt_nonneg (totalRank L)]
  rw [Real.dist_eq, ← hx, RMA.radius, RMA.radius]
  exact (abs_dist_sub_le y x 0).trans ((dist_comm y x ▸ close).trans small)
/-- 分情形证明OrthonormalCond。 -/
private theorem matrixAux_136 {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    OrthonormalCond (1 : Matrix σ σ (WittField p)) := by
  have mvPIffEval : (fun α l => ((1 : Matrix σ σ (WittField p)) α l).coeff 0) = fun α =>
      Pi.basisFun (ResGeo.PFC p) σ α := by
    ext α l
    by_cases e : α = l <;> simp [Matrix.one_apply, e, eq_comm]
  unfold OrthonormalCond
  rw [mvPIffEval]
  exact (Pi.basisFun (ResGeo.PFC p) σ).linearIndependent
end SystemLeadCond_2
open SystemLeadCond_2 in
/-- 改写后证明SystemLeadCond_2。 -/
theorem hruleMatrix : SystemLeadCond_2 := by
  intro _ p _ _ W n ζ ξ κ _ _ hex hrule htrAux A σ _ _ _ Z w a hZImpl hw
  classical
  obtain ⟨E, hE, valuationAlgebraMap_5⟩ := htrAux (I := Unit) (τ := fun _ => σ) Z w (fun _ => 1) (fun _ => a) hZImpl hw
    fun _ => matrixAux_136
  have base := hrule.base E a hE
  have opTgt : ∀ δ > 0, ∃ x : W.M.F, (x.rankMes = (ζ E a).rankMes ∧ radius x = radius (ζ E a)) ∧
      SuccH x (ξ Z w a) δ := by
    intro δ hδ
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, h⟩ := valuationAlgebraMap_5 δ hδ
    refine ⟨isHomA hΦ (ζ E a), ⟨FMS.cone3 _ _ _, PPM.distEqEq _ _ _⟩, ?_⟩
    simpa only [base, Matrix.one_mul] using h ()
  have hn := hex.normal E a hE
  unfold PPM.SubEqCases at hn ⊢
  rw [gEq_14 fun δ hδ => (opTgt δ hδ).imp fun _ h => ⟨h.1.1, h.2⟩,
    sEq_43 fun δ hδ => (opTgt δ hδ).imp fun _ h => ⟨h.1.2, h.2⟩]
  exact hn
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end

/- P.M07654 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace SupportMonomialBelowCond
/-- 以积分定义measureRes。 -/
def measureRes (A : SmMask) (P : A.prodMes) (y z : A.M.F) : ℝ :=
  ∫ p, |p.1 - p.2| ∂L2F.rankMeas (A.reduceFil P ((APF.RMA.box (y) (z)))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P z)))
/-- 由线性关系推出距离的上界。 -/
theorem distLeMeasureRes (A : SmMask) (P : A.prodMes) {y z : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) (hz : BinFm.IntStep z R) :
    dist (A.reduceFil P ((APF.RMA.box (y) (z)))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P z))) ^ 2 ≤ 4 * R * measureRes A P y z ∧
      cPair (A.reduceFil P y) (A.reduceFil P z) - cPair y z ≤ 2 * R * measureRes A P y z := by
  have my : StepLog y 1 R := suppMonomialIff.2 hy
  have idealMvPolynomial : StepLog z 1 R := suppMonomialIff.2 hz
  have hAddEqBy_67 : StepLog ((APF.RMA.box (y) (z))) 1 ((R + R : ℕ) : ℝ) := by
    rw [Nat.cast_add]; exact my.box one_pos idealMvPolynomial
  have m₁ : StepLog (A.reduceFil P ((APF.RMA.box (y) (z)))) 1 ((R + R : ℕ) : ℝ) :=
    suppMonomialIff.2 (A.suppRes P (suppMonomialIff.1 hAddEqBy_67))
  have m₂ : StepLog ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P z))) 1 ((R : ℝ) + R) :=
    (suppMonomialIff.2 (A.suppRes P hy)).box one_pos (suppMonomialIff.2 (A.suppRes P hz))
  rw [Nat.cast_add] at m₁
  obtain ⟨h₁, h₂⟩ := L2F.distLeMes m₁.exComputableCase m₂.exComputableCase
  rw [powEqMat, A.res3 P, A.res3 P, A.res3 P, powEqMat] at h₂
  unfold measureRes
  constructor <;> linarith
end SupportMonomialBelowCond
open SupportMonomialBelowCond in
/-- 整理多项式得该结论。 -/
theorem primesCastNonneg (l1 : PrimesSupportMonomialCond_4) : SupportMonomialBelowCond := by
  intro A y z R _ xEqZero sr8 hy hz
  have hPrimesEq_3 := fun (P : Nat.Primes) (s : Finset (A.psIdl →+* WittField P)) => l1 A y z R P s xEqZero sr8 hy hz
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  refine ⟨⟨fun P => sq_nonneg _, fun P s => ?_⟩, ⟨fun P => sub_nonneg.2 (A.matBd4 P y z), fun P s => ?_⟩⟩
  · calc ∑ τ ∈ s, dist (A.reduceFil ⟨P, τ⟩ ((APF.RMA.box (y) (z)))) ((APF.RMA.box (A.reduceFil ⟨P, τ⟩ y) (A.reduceFil ⟨P, τ⟩ z))) ^ 2
        ≤ ∑ τ ∈ s, 4 * R * measureRes A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (distLeMeasureRes A ⟨P, τ⟩ hy hz).1
      _ = 4 * R * ∑ τ ∈ s, measureRes A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * R * (A.dim * (2 * A.B.scalarIm P y z)) := mul_le_mul_of_nonneg_left (hPrimesEq_3 P s) (by positivity)
      _ = A.dim * (8 * R * A.B.scalarIm P y z) := by ring
  · calc ∑ τ ∈ s, (cPair (A.reduceFil ⟨P, τ⟩ y) (A.reduceFil ⟨P, τ⟩ z) - cPair y z)
        ≤ ∑ τ ∈ s, 2 * R * measureRes A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (distLeMeasureRes A ⟨P, τ⟩ hy hz).2
      _ = 2 * R * ∑ τ ∈ s, measureRes A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * R * (A.dim * (2 * A.B.scalarIm P y z)) := mul_le_mul_of_nonneg_left (hPrimesEq_3 P s) (by positivity)
      _ = A.dim * (4 * R * A.B.scalarIm P y z) := by ring
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

/- P.M68670 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam Arithmetic.E.ValMvP
/-- 由多项式不等式推出该结论。 -/
theorem submHN_2 (evalEqEvalDistinct : ConvIndex.PrimesIntegralEqCond_2) : PrimesSupportMonomialCond_2 := by
  intro A q w Θ R N m sm37 hMvPolyEq_24 hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.natNeEval2 q).intE ((A.natNeEval2 q).isUnitIffEval (m • w)) = 0 := ((A.natNeEval2 q).intgIdL (m • w) (m • w)).2.1
  have toSm3 : StepLog ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := suppMonomialIff.2 (by simpa using hw.smul N)
  have mΘ : StepLog Θ 1 ((N * R : ℕ) : ℝ) :=
    (suppMonomialIff.2 hΘ).lowNegLeNeg (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := evalEqEvalDistinct A one_pos (sm37.smul _) hMvPolyEq_24 toSm3 mΘ q _ hvol
  have h1 := ((A.natNeEval2 q).matEqDist ((N : ℝ≥0) • w) (m • w)).1
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, mat9, matEqPow] at h1
  have h2 := (abs_le.1 ((A.natNeEval2 q).distBd13 ((APF.RMA.box ((N : ℝ≥0) • w) (Θ))) ((A.natNeEval2 q).isUnitIffEval (m • w)))).2
  rw [(A.natNeEval2 q).dist5, L2F.eqNeSimpEq, val3] at h2
  have h3 := (A.natNeEval2 q).natAbsEqMul m 0 Θ ((A.natNeEval2 q).isUnitIffEval (m • w))
  rw [L2F.natAbsEqX] at h3
  have hsq := powEqMat ((N : ℝ≥0) • w.negShift) Θ.negShift
  rw [← L2F.eqNeSimpEq, negAddRevEq, L2F.eqNeSimpEq, val3, mat4] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have hMatrixEq_28 := mulLePow_26 (W := radius w.negShift) (B := radius ((APF.RMA.box ((N : ℝ≥0) • w) (Θ))).negShift) (I := cPair w.negShift Θ.negShift)
    (T := radius Θ.negShift) hN' hsq
  unfold NumberFieldPrimesPlaceDegData.matrixSupportMonomial
  rw [h3, L2F.eqNeSimpEq, L2F.eqNeSimpEq, mat9]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.natNeEval2 q).b Θ ((A.natNeEval2 q).isUnitIffEval (m • w)) ≤ A.B.scalarIm q ((N : ℝ≥0) • w) Θ
      + m * radius w.negShift * radius ((APF.RMA.box ((N : ℝ≥0) • w) (Θ))).negShift - N * m * radius w.negShift ^ 2 := by
    nlinarith
  have hm2Aux := mul_le_mul_of_nonneg_left hMatrixEq_28 (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * radius Θ.negShift ^ 2 / (2 * N)) = m * m * (radius Θ.negShift ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M17662 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndex
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
variable {A : SmMask}
/-- 逐点验证cutWtGt恒等式。 -/
private theorem subEqBot13 : cutWtGt (⊥ : A.M.Sub Unit) = ⊥ :=
  Prod.ext rfl (funext fun ℓ => (A.B.realize_eq_pl ℓ ⊥).trans (A.natNeEval2 ℓ).subEqBot)
/-- 由A.B.realize推出Monotone。 -/
private theorem monotoneSub2 : Monotone (cutWtGt : A.M.Sub Unit → InrInlH3 A) :=
  fun _ _ h => ⟨h, fun ℓ => (A.B.realize ℓ).mono h⟩
/-- 由A.natNeEval2推出cutWtGt为零。 -/
private theorem indexEqZero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (cutWtGt S).index ℓ = 0 :=
  (A.natNeEval2 ℓ).T.rel_eq_zero_of_le le_rfl
/-- 改写后证明AntiTopInfLeRightLe。 -/
private theorem monotoneAntitoneGt {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : NumRk10.AntiTopInfLeRightLe r Y) :
    NumRk10.AntiTopInfLeRightLe r fun j => cutWtGt (Y j) :=
  ⟨monotoneSub2.comp_antitone hY.anti, fun j => monotoneSub2 (hY.top j), fun j hj => by rw [hY.bot j hj, subEqBot13]⟩
/-- 由定义得convA恒等式。 -/
private theorem convE {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (convA r Y Z i).1 = NumRk10.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : InrInlH3 A => a.1) (fun _ _ => rfl) rfl
/-- 由线性关系推出SubPrimesCond_2。 -/
theorem goodKey (good : SubValuationCondCond) : SubPrimesCond_2 := by
  intro A r Y Z hY hZImpl q hq h0 h χ h₀ w c hw e hχ
  obtain ⟨hinAux, hcmp⟩ := good A
  have key := NumRk10.iocBd (monotoneAntitoneGt hY) (monotoneAntitoneGt hZImpl) hq (congrArg cutWtGt h0) InrInlH3.ValH
    (fun j => ⟨hinAux _ (h j).1, hinAux _ (h j).2⟩) (fun a b ha hb => (hcmp a b ha hb).1)
    (fun a b ha hb => (hcmp a b ha hb).2.1) (fun a => χ a.1 - ∑' ℓ, w ℓ * (InrInlH3.index a ℓ).toReal)
    (by rw [← subEqBot13]; simp only [indexEqZero]; simpa [cutWtGt] using h₀) e fun a b ha hb => by
      have h1 := hχ _ _ ha.word hb.word
      have h2 := (hcmp a b ha hb).2.2 w c hw
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith
  simp only [indexEqZero, ENNReal.toReal_zero, mul_zero, tsum_zero, sub_zero, Finset.sum_sub_distrib] at key
  simp only [← convE]
  exact sub_le_iff_le_add.2 (by have := sub_le_iff_le_add.1 key; simp only [convA, cutWtGt] at this ⊢; linarith)
end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndex
end
end

/- P.M81606 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndex
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace PrimesIntegralEqCond_2
/-- 改写后证明hMap_8的上界。 -/
theorem logLogPos_7 (ℓ hMap_8 : Nat.Primes) :
    |(if hMap_8 = ℓ then (-1 : ℝ) else 0)| ≤ (Real.log ℓ)⁻¹ * Real.log hMap_8 := by
  have log : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  split_ifs with e
  · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
  · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))
end PrimesIntegralEqCond_2
/-- 由线性关系推出该结论。 -/
theorem hyLeMaxLeft (merge : SubPrimesCond) (sup : SummableNeTopOfTsumNeTop.PrimesSubCond_7) : PrimesIntegralEqCond_2 := by
  classical
  intro A y z δ R hδ xEqZero sr8 hy hz ℓ n hn
  have hy' := (hy.lowNegLeNeg (le_max_left R δ)).leGtNegDiv hδ
  have hz' := (hz.lowNegLeNeg (le_max_left R δ)).leGtNegDiv hδ
  have h := merge A hδ (le_max_right R δ) xEqZero sr8 (hy.lowNegLeNeg (le_max_left R δ))
    (hz.lowNegLeNeg (le_max_left R δ)) (fun S => A.B.grpPrimes ℓ S n) (CardIocSumNonpos.subEqZero5 A ℓ n)
    (fun hMap_8 => if hMap_8 = ℓ then -1 else 0) (Real.log ℓ)⁻¹ (PrimesIntegralEqCond_2.logLogPos_7 ℓ) 0 le_rfl
    fun S S' hS hS' => by
      simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq]
      linarith [sup A ℓ S S' n hS hS']
  simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq, mul_zero, sub_zero] at h
  have top := CardIocSumNonpos.subEqZero4 A ℓ hn
  rw [CardIocSumNonpos.stepE5 A ℓ xEqZero.1 hn, CardIocSumNonpos.stepE5 A ℓ sr8.1 hn,
    CardIocSumNonpos.stepE5 A ℓ (xEqZero.box sr8).1 hn,
    hy'.stepEqIoc hδ (fun S => A.B.grpPrimes ℓ S n) (CardIocSumNonpos.subEqZero5 A ℓ n) top le_rfl,
    hz'.stepEqIoc hδ (fun S => A.B.grpPrimes ℓ S n) (CardIocSumNonpos.subEqZero5 A ℓ n) top le_rfl,
    (hy'.box hδ hz').stepEqIoc hδ (fun S => A.B.grpPrimes ℓ S n) (CardIocSumNonpos.subEqZero5 A ℓ n) top
      (r := 2 * ⌊max R δ / δ⌋₊) (by push_cast; linarith)]
  rw [Finset.sum_add_distrib, mul_add] at h
  push_cast
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndex
end
end

/- P.M40764 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace PrimesSupportMonomialCond_4
/-- 由hy.isoOfDistEq推出StepLog。 -/
theorem res11 (A : SmMask) (P : A.prodMes) {y : A.M.F} {δ R : ℝ} (hy : StepLog y δ R) : StepLog (A.reduceFil P y) δ R :=
  hy.isoOfDistEq _ _ _
/-- 整理多项式得积分恒等式。 -/
theorem measureEqIoc (A : SmMask) (P : A.prodMes) {y z : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) (hz : BinFm.IntStep z R) :
    ∫ p, |p.1 - p.2| ∂L2F.rankMeas (A.reduceFil P ((APF.RMA.box (y) (z)))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P z))) =
      2 * ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R),
        RLat.rel ((A.reduceFil P ((APF.RMA.box (y) (z)))).step (i : ℝ)) (((APF.RMA.box (A.reduceFil P y) (A.reduceFil P z))).step (i : ℝ)) := by
  have my : StepLog y 1 R := suppMonomialIff.2 hy
  have idealMvPolynomial : StepLog z 1 R := suppMonomialIff.2 hz
  have hw := res11 A P (my.box one_pos idealMvPolynomial)
  have hw' := (res11 A P my).box one_pos (res11 A P idealMvPolynomial)
  have two : ((2 * R : ℕ) : ℝ) * 1 = (R : ℝ) + R := by push_cast; ring
  rw [L2F.mesEqRel (by simp only [SmMask.resE2, L2F.addE]),
    intEqIoc one_pos (r := 2 * R) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => RLat.relEqZero (by rw [hw'.exComputableCase.low a (two ▸ ha)]; exact le_top))
      (fun a ha => RLat.relEqZero (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le)), one_mul]
  push_cast
  simp only [mul_one]
end PrimesSupportMonomialCond_4
open PrimesSupportMonomialCond_4 in
/-- 改写后证明该结论。 -/
theorem boundSumLeSum (step : PrimesSupportMonomialCond_5) (eq : PrimesSupportMonomialCond_3) : PrimesSupportMonomialCond_4 := by
  intro A y z R P s xEqZero sr8 hy hz
  have bound := Finset.sum_le_sum fun i (_ : i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R)) => step A y z R P s i xEqZero sr8 hy hz
  rw [← Finset.mul_sum] at bound
  simp only [measureEqIoc A _ hy hz]
  rw [← Finset.mul_sum, Finset.sum_comm, eq A P y z R hy hz, mul_left_comm]
  exact mul_le_mul_of_nonneg_left bound zero_le_two
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

/- P.M14238 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace SubBelowCond
/-- 由mul_nonneg推出对数非负。 -/
private theorem logNonneg_37 (A : SmMask) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    0 ≤ Real.log ℓ * A.B.locJoinDefect ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
/-- 由tsum_nonneg推出U'非负。 -/
private theorem valueNonneg_75 (A : SmMask) (U U' : A.M.Sub Unit) : 0 ≤ A.B.withZeroMultiplicative U U' :=
  tsum_nonneg fun ℓ => logNonneg_37 A ℓ U U'
end SubBelowCond
open SubBelowCond in
/-- 由线性关系推出SubBelowCond。 -/
theorem partsHU (parts : Box.SubCondCond_3) : SubBelowCond := by
  obtain ⟨hdegAux, hsum, hred⟩ := parts
  intro A U U' hU hU'
  have hsup := hdegAux A U U' hU hU'
  have hs := A.sMonNonpos (A.smsSup hU hU')
  have hi := A.sMonNonpos (A.smsInf hU hU')
  have inl59 := valueNonneg_75 A U U'
  refine ⟨⟨fun ℓ => ENNReal.toReal_nonneg, fun s => ?_⟩, by linarith, by linarith, hred A U U' hU hU'⟩
  have hle : ∑ ℓ ∈ s, Real.log ℓ * A.B.locJoinDefect ℓ U U' ≤ A.B.withZeroMultiplicative U U' :=
    (hsum A U U' hU hU').sum_le_tsum s fun ℓ _ => logNonneg_37 A ℓ U U'
  have heq : ∑ ℓ ∈ s, A.B.locJoinDefect ℓ U U' * Real.log (ℓ : ℕ) = ∑ ℓ ∈ s, Real.log ℓ * A.B.locJoinDefect ℓ U U' :=
    Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
  rw [heq]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M65868 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace PrimesSupportMonomialCond_3
variable {A : SmMask}
/-- 改写后证明乘积恒等式。 -/
theorem convEq_4 (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : StepLog y 1 R) (hz : StepLog z 1 R) (i : ℤ) :
    (ConvIndex.convA R (fun j => y.step ((j : ℝ) * 1)) (fun j => z.step ((j : ℝ) * 1)) i).index ℓ =
      relGrpOver_6 A ℓ y z R i := by
  have h := hy.stepEqIcc one_pos hz i
  simp only [div_one, Nat.floor_natCast, mul_one] at h
  simp only [mul_one]
  rw [ConvIndex.InrInlH3.index, ConvIndex.PrimesScalarColumnImageCond.convE, ConvIndex.PrimesScalarColumnImageCond.convEqIcc, relGrpOver_6, h, NumRk10.conv]
end PrimesSupportMonomialCond_3
/-- 改写后证明该结论。 -/
theorem hyHz (cellA : ConvIndex.PrimesScalarColumnImageCond) : PrimesSupportMonomialCond_3 := by
  intro A ℓ y z R hy hz
  have hy' : StepLog y 1 R := suppMonomialIff.2 hy
  have hz' : StepLog z 1 R := suppMonomialIff.2 hz
  rw [cellA A ℓ one_pos hy' hz', one_mul]
  simp only [div_one, Nat.floor_natCast]
  exact Finset.sum_congr rfl fun i _ => by rw [PrimesSupportMonomialCond_3.convEq_4 ℓ hy' hz' i]
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

/- P.M63578 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open MeasureTheory
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF Arithmetic.AllDegreesForm.BigOperatorsLam
namespace SupportMonomialStepCond
/-- 改写后证明y.step恒等式。 -/
theorem stepEq_71 {A : SmMask} {y : A.M.F} {R : ℕ} (hl : BinFm.IntStep y R) (l : ℤ) {a : ℝ}
    (ha : a ∈ Set.Ioc ((l : ℝ) - 1) l) : y.step a = y.step l := by
  rw [hl.1 a, Int.ceil_eq_iff.2 ha]
/-- 改写后证明积分恒等式。 -/
theorem iocEqStep {A : SmMask} {y : A.M.F} {R : ℕ} (hl : BinFm.IntStep y R) (l : ℤ) :
    ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.idlEqP (y.step a) = -A.idlEqP (y.step l) := by
  rw [setIntegral_congr_fun measurableSet_Ioc fun a
      ha => by rw [stepEq_71 hl l ha], setIntegral_const]
  simp
end SupportMonomialStepCond
/-- 逐步推得该结论。 -/
theorem stepNegNonneg : SupportMonomialStepCond := by
  intro A y R l hy hl
  have hnn : ∀ a, 0 ≤ -A.idlEqP (y.step a) := fun a => neg_nonneg.2 (A.sMonNonpos (hy.2 a))
  calc -A.idlEqP (y.step l) = ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.idlEqP (y.step a) :=
        (SupportMonomialStepCond.iocEqStep hl l).symm
    _ ≤ ∫ a, -A.idlEqP (y.step a) := setIntegral_le_integral (A.intgGtDeg hy).neg
        (Filter.Eventually.of_forall hnn)
    _ = A.D y := by rw [SmMask.D, integral_neg]
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M15186 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 由nonneg推出ModelCondCond_3。 -/
theorem boxSums (sumsA : LogLog) (triangleAux : SubBelowCond) (step : SupportMonomialStepCond)
    (extension : SupportMonomialDerivationCond)
    (invariant : PrimesSubgroupEquivCond_3) (lipschitz : PrimesIntegralEqCond_5) (indicator : PrimesSubCond_6)
    (triangleAux_4 : PrimesIntegralEqCond_4)
    (fromColsBound : PrimesSubCond_3) (logPos : PrimesIntegralEqCond_3) (mvPEqLam : PrimesMatrixCond_6) (cross : PrimesSupportMonomialCond_2)
    (triangleAux_3 : PrimesSubCond_4) (triangle : PrimesSubCond_12) (index : PrimesSubCond_5)
    (cardAux_4 : InjectiveSupportMonomialCond) (height : LogFinrankLogCond) (reduction : PrimesBelowCond) (mvP4 : LogCond_7)
    (triangleAux_2 : PrimesLogCond_5) (level : PrimesStepCond) : ModelCondCond_3 := fun A =>
  { nonneg := by norm_num
    box := ⟨sumsA A, triangleAux A, step A, extension A⟩
    twist := ⟨invariant A, lipschitz A, indicator A, triangleAux_4 A, fromColsBound A, logPos A, mvPEqLam A, cross A⟩
    len := ⟨triangleAux_3 A, triangle A, index A⟩
    evalEqMap := ⟨cardAux_4 A, @height A, @reduction A, @mvP4 A, @triangleAux_2 A, @level A⟩ }
end Arithmetic.AllDegreesForm.ColumnAxioms
end
