import Conjectures.Goldbach.AlreadFourTerm.Abc.TranslationWeights
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M96003 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.CoeIntIsUnitIffIsCoprimePrimeIffTheory
open APF APF.Ultralimits RMA APF.ResGeo APF.Ultralimits.PrimesMass APF.Ultralimits.IdxDiscrete Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory
theorem updateGt {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω) {α γ : σ} (hNeA : α ≠ γ) {b : ZMod (p ^ n)}
    (hb : IsUnit b) (c : ZMod (p ^ n)) :
    LocU fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  have := hE.comp (cardEqSubtype (poly8 α γ b c) (surjPoly hNeA hb c))
  convert this using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [poly8]
  · simp [poly8, hδ]
theorem dsimpZMod : NumFieldFinrankCond_14 := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn hNeA hk hE hN hs₂ hu hx
  dsimp only
  have hp : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have isUnit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => ((N v : ℤ) : ZMod (p ^ n))) ((s₂ : ℤ) : ZMod (p ^ n)) ((s₁ : ℤ) : ZMod (p ^ n))
    (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) hE (by simpa only [zMod37 hn] using hN) isUnit
    (by rw [zMod37 hn, zMod37 hn, div_mul_cancel₀ _ hp])
  simp only [zMod37 hn] at bound
  have hinj : Function.Injective fun v => oneCl (((N v : ℤ) : ZMod p)) := injGtMod.comp hN
  have hSizeNonneg : ∀ v, LocU fun ω δ =>
      Function.update E α (fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using updateGt hE hNeA isUnit_one ((N v : ℤ) : ZMod (p ^ n))
  have hUs := updateGt hE hNeA isUnit ((s₁ : ℤ) : ZMod (p ^ n))
  have hZMod_11 := sqEqNonnegEq2 hζ hUs hE a
  set z : Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) a with hz
  set s := oneCl (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) with hs
  set h := evalE7 (K := AlgebraicClosure (ZMod p)) p (fun v => oneCl (((N v : ℤ) : ZMod p))) z s with hh
  have evalBd := distBd22 p hinj u z s
  have normLeMul := distBd22 p hinj z z s
  have hAddBd20 : RMA.radius h ≤ k * RMA.radius (ζ E a) := normLeMul.2.trans_eq (by
    rw [Finset.sum_congr rfl fun v _ => sqEqNonnegEq2 hζ (hSizeNonneg v) hE a, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul])
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ := by
    refine (Finset.sum_le_sum fun v _ => hu v).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have opTgt : dist x h ≤ k * e₀ + b := by
    have t := dist_triangle x (evalE7 (K := AlgebraicClosure (ZMod p)) p (fun v => oneCl (((N v : ℤ) : ZMod p))) u s) h
    linarith [evalBd.1]
  have cPair : k * RMA.radius (ζ E a) ^ 2 -
      (eNNRealLeMetric n κ (fun j => a (α, j)) - eNNRealLeMetric n κ (fun j => a (γ, j)) + e) ≤
      RMA.cPair h (ζ (Function.update E α fun ω => ((s₂ : ℤ) : ZMod (p ^ n)) * E α ω + ((s₁ : ℤ) : ZMod (p ^ n)) * E γ ω) a) := by
    have := bound
    linarith
  have notBallCountable := powLeMat10 hk hAddBd20 hZMod_11 cPair opTgt
  refine ⟨notBallCountable.1, notBallCountable.2, ?_⟩
  have t := dist_triangle x h 0
  change dist x 0 ≤ _
  have e1 : RMA.radius h = dist h 0 := rfl
  linarith
end Arithmetic.E.PminBigOperatorsTheory.WinWt.CoeIntIsUnitIffIsCoprimePrimeIffTheory
end
end
/- P.M81860 -/
section
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.NumFieldFinrankCond_14
open Arithmetic.E.PminBigOperatorsTheory
theorem formMonic : SubmodCondCond_18 := fun _ _ _ => WinWt.CoeIntIsUnitIffIsCoprimePrimeIffTheory.dsimpZMod
end Arithmetic.E.PminBigOperatorsTheory.WinWt.NumFieldFinrankCond_14
end
/- P.M01980 -/
section
open scoped NNReal BigOperators
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.CoeSumSumFilterTheory
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory
theorem inrLeMul (n : ℕ) (a : Fin n → ℝ≥0) :
    ∑ l ∈ Finset.range n, subMemL a l = ∑ j, a j * ((j : ℕ) + 1) := by
  unfold Ultralimits.subMemL
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hj := j.isLt
  have e : (Finset.range n).filter (fun l => l ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e, Finset.card_range]
  push_cast
  ring
theorem matEqRange (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    eNNRealLeMetric n κ a = κ * ∑ l ∈ Finset.range n, (subMemL a l : ℝ) := by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (inrLeMul n a)
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h
  rw [h, Ultralimits.eNNRealLeMetric, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem mulSubSumSubDistrib : ArithCond_65 := by
  intro n κ a a' hκ ilImpl
  simp only [matEqRange]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h0 : ∀ l ∈ Finset.range n, (0 : ℝ) ≤ (subMemL a l : ℝ) - subMemL a' l := fun l _ =>
    sub_nonneg.2 (NNReal.coe_le_coe.2 (ilImpl l).1)
  have h1 : ∀ l ∈ Finset.range n, (subMemL a l : ℝ) - subMemL a' l ≤ 1 := fun l _ => by
    have := NNReal.coe_le_coe.2 (ilImpl l).2.1
    push_cast at this
    linarith
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg h0), ?_⟩
  have hs : ∑ l ∈ Finset.range n, ((subMemL a l : ℝ) - subMemL a' l) ≤ n := by
    calc _ ≤ ∑ l ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum h1
      _ = n := by simp
  have := mul_le_mul_of_nonneg_left hs hκ
  linarith
theorem offData (hoff : SubmodCond_14) : SubmodSupportMonomCond := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have off : F.E.saMvP (atTopElim s) := hoff F s hs
  have sumR : F.E.sumR = k * ρ := by
    simp only [BinFm.Data.sumR, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨AGG.imSubset F.E.toData F.E.fin (atTopElim s), ?_, ?_, ?_⟩
  · have h := IsCoprimeInt.oneInfty F.E off
    rw [sumR] at h
    exact h
  · show (F.E.rHBd (atTopElim s)).mom1 = k * y.mom1
    rw [IsCoprimeInt.sum3 F.E off]
    have e : ∀ v, (F.E.z v).mom1 = y.mom1 := fun v => by
      rw [F.lab v]
      exact GsGeo.sgMatEq A.toGsGeo (F.g v) y
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have h := S.hA.clsA F.E s hs.1 off
    have e : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.lab v]
      exact d.actAbsEq (F.g v) hy
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sumR, F.diteEqLeftConstEq] at h
    show d.D (F.E.rHBd (atTopElim s)) ≤ _
    unfold Datum.suppLeUniv
    push_cast at h ⊢
    linarith
end Arithmetic.E.PminBigOperatorsTheory.WinWt.CoeSumSumFilterTheory
end
/- P.M60837 -/
section
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.SubmodSupportMonomCond
open Arithmetic.E.PminBigOperatorsTheory Arithmetic.E.PminBigOperatorsTheory.WinWt.CoeSumSumFilterTheory
theorem arithmeticFilter_8 : SubmodCondCond_19 := fun _ _ _ => mulSubSumSubDistrib
theorem offData_3 : SubmodCondCond_24 := fun _ _ _ hoff => offData hoff
end Arithmetic.E.PminBigOperatorsTheory.WinWt.SubmodSupportMonomCond
end
/- P.M13151 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.Datum
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory
theorem castAux_19 : SubmodCond_14 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s hs
  obtain ⟨-, h2, hN⟩ := hs
  refine ⟨fun e => h2 (by simpa [atTopElim] using congrArg Prod.snd e), fun v => ?_⟩
  have hg : F.E.g v = matZ ℚ (PrimesMass.exMvIdeal (N v)) := by rw [F.E.cast v, F.exIsFac v]
  have hl := PrimesMass.mul160 F.E.toData hg s.1 s.2
  change F.E.toData.degNeEval v ((s.1 : ℚ), (s.2 : ℚ)) ≠ 0
  rw [hl]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))
theorem castAux_25 : SubmodCondCond_10 := fun _ _ _ => castAux_19
theorem smEqZ {σ : Type} [DecidableEq σ] (Z : σ → sm16) (α γ : σ) : sm42 Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h; simp [sm42]
  · simp [sm42, Function.update_of_ne h]
theorem keySubgroupEquiv (hV : SubmodCondZSubmod) : SubmodInjectiveCond := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, primesCond_5, botAux_3, hEx⟩ := hV
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle hH hfin hint
  classical
  have key : ∀ v, ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (sm42 Z α γ 1 (N v)) (2 * π + 2 * H * Real.exp (z γ - z α)) := by
    intro v
    have h1 := botAux_3 Z z π hC α γ hαγ (N v)
    have aevalAux_81 : |((N v : ℤ) : ℝ)| ≤ (H : ℝ) := by
      have := hle v
      exact_mod_cast this
    have hexpAux := Real.exp_pos (z γ - z α)
    have h2 := primesCond_5 _ z _ (π + 2 * H * Real.exp (z γ - z α)) h1
      (by nlinarith [mul_le_mul_of_nonneg_right aevalAux_81 hexpAux.le])
    obtain ⟨g, hg⟩ := hEx Z _ z π _ hC h2
    refine ⟨g, ?_⟩
    convert hg using 1
    ring
  choose g0A hg0 using key
  let g : Fin k → sgEquiv := fun v => if N v = 0 then 1 else g0A v
  have hb : ∀ v, (N v).natAbs ≤ H := fun v => by
    have := hle v
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  let E : AGG.SuppDeg A k :=
    { g := fun v => matZ ℚ (PrimesMass.exMvIdeal (N v))
      det := fun v => by simp [matZ, Matrix.det_fin_two]
      pairwise_point_ne := fun v w hvw e => hvw (hinj (by
        simp [matZ] at e
        first | exact_mod_cast e.symm | exact_mod_cast e))
      z := fun v => g v • y
      R := fun _ => ρ
      int := fun v => TransIsLtOne.mapTopBot (A := A.toGsGeo) hint (g v)
      exIsFac := fun v => PrimesMass.exMvIdeal (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => hfin.valStrictBd (g v)
      H := H
      bound := fun v => by
        unfold maxAbs
        refine Finset.sup_le fun p _ => ?_
        have h1 := hb v
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [PrimesMass.exMvIdeal, Int.natAbs_neg] <;> omega }
  refine ⟨⟨g, fun v h => if_pos h, fun v => ?_, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, hinj, hle⟩⟩
  by_cases h : N v = 0
  · have e : g v = 1 := if_pos h
    have h0 : 0 ≤ 2 * π + 2 * H * Real.exp (z γ - z α) :=
      le_trans (by simp only [eventProb]; exact MeasureTheory.measureReal_nonneg) (hg0 v)
    rw [e, h, smEqZ]
    change eventProb (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
    simpa [eventProb] using h0
  · have e : g v = g0A v := if_neg h
    rw [e]
    exact hg0 v
theorem arithmeticFilter_4 : SubmodCondCond_5 := fun hV _ _ => keySubgroupEquiv hV
end Arithmetic.E.PminBigOperatorsTheory.WinWt.Datum
end
end
/- P.M93475 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
theorem depMvPoly : DepCondCond_13 := by
  intro _ liouvilleAux liouvilleAux_4 arithmeticCond liouvilleAux_2 liouvilleAux_44 liouvilleAux_3
  intro A d n ι _ _ K dep τ a hK hS N s t y hN hst hrp
  have hSphereMem := a.mvP4 N s t y hN hst hrp
  have hmid : K.SubmodSubmodCondCond y := (arithmeticCond K hK).mid (K.Q ^ 10) y hrp.1 le_rfl
  have hLevelFrame := (liouvilleAux_2 K hK (mat2 dep)).levelAux a.F _ y _ 10 (K.Q ^ 10) hrp
  have hPowEqBy_143 : UnivFilterH.NatDegreeBddDegreeCond_2 K.S a.F y (N * K.erA 50) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    push_cast at hLevelFrame
    exact hLevelFrame
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hJA := hK.valuePos_3
  have hlam := hK.lamBound_3
  have subNeZero := hK.valPos4 10
  have hSubmodZModEq_2 := hK.valPos4 40
  have hZeroLeEq_3 := hK.valPos4 50
  have he0 : 0 ≤ (N : ℝ) * K.erA 50 := mul_nonneg (Nat.cast_nonneg N) hZeroLeEq_3.le
  have htop := a.top y (N * K.erA 50) hmid he0 hPowEqBy_143
  unfold logAux_2 at htop
  have hfam := (liouvilleAux_44 K hK a.F a.F a.wittVec4 1 a.hElimGt (fun α => (a.size α).2)
    (liouvilleAux K dep τ hK hS).card.2.2).2.1
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.powBoundAux_13 (show 10 <        59 by norm_num)
  have sqrtLog_7 := (liouvilleAux_3 K hK a.F _ _ y y _ _ 10 10 (K.Q ^ 10) (K.Q ^ 10) hfam hrp hrp le_rfl le_rfl hc).2.2.1
  have hX : radius y.negShift ≤ N * (9 / 10 * K.Q * K.lam) + N * K.erA 50 := by
    have hw := ((liouvilleAux_4 K dep τ hK hS).depAux_13 N s t hst).1
    have := (abs_le.1 sqrtLog_7).2
    linarith
  have hQe : (K.Q : ℝ) * K.erA 10 = K.erA 9 := hK.addEq_58 9
  have pointsAux_15 : (K.Q : ℝ) ^ 11 * K.erA 50 = K.erA 39 := hK.powEq_4 (by norm_num)
  have hLamEqZeroLe : K.erA 50 ≤ K.lam := by
    have := hK.powLeLeOneInvPosLe (show 0 ≤ 50 by norm_num)
    rwa [RealDep.LamLowDepData.lamEq_3] at this
  have valuePosOneNeZero := hK.mulBoundAux_6 (show 9 < 10 by norm_num)
  have hMulBoundEq_4 := hK.mulBoundAux_6 (show 9 < 39 by norm_num)
  have hMulBoundEq_3 := hK.mulBoundAux_6 (show 9 < 40 by norm_num)
  have hP0 : 0 ≤ (N : ℝ) * K.J * K.lam :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hJA.le) (zero_le_one.trans hlam)
  have hP1 : K.J ≤ (N : ℝ) * K.J * K.lam := by
    have h1 : 1 ≤ (N : ℝ) * K.lam := one_le_mul_of_one_le_of_one_le hN1 hlam
    calc K.J = K.J * 1 := (mul_one _).symm
      _ ≤ K.J * ((N : ℝ) * K.lam) := mul_le_mul_of_nonneg_left h1 hJA.le
      _ = (N : ℝ) * K.J * K.lam := by ring
  have a1 : K.erA 10 * K.J * radius y.negShift ≤ K.erA 10 * K.J * (N * (9 / 10 * K.Q * K.lam) + N * K.erA 50) :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg subNeZero.le hJA.le)
  have a2 : K.erA 10 * K.J * (N * K.erA 50) ≤ K.erA 10 * ((N : ℝ) * K.J * K.lam) :=
    calc K.erA 10 * K.J * (N * K.erA 50) = (K.erA 10 * K.J * N) * K.erA 50 := by ring
      _ ≤ (K.erA 10 * K.J * N) * K.lam :=
        mul_le_mul_of_nonneg_left hLamEqZeroLe (mul_nonneg (mul_nonneg subNeZero.le hJA.le) (Nat.cast_nonneg N))
      _ = K.erA 10 * ((N : ℝ) * K.J * K.lam) := by ring
  have a3 : K.erA 10 * K.J * (N * (9 / 10 * K.Q * K.lam)) = 9 / 10 * K.erA 9 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hQe]; ring
  have a4A : (K.Q : ℝ) ^ 11 * K.lam * K.J * (N * K.erA 50) = K.erA 39 * ((N : ℝ) * K.J * K.lam) := by
    rw [← pointsAux_15]; ring
  have ackBd2 : K.erA 40 * K.J ≤ K.erA 40 * ((N : ℝ) * K.J * K.lam) := mul_le_mul_of_nonneg_left hP1 hSubmodZModEq_2.le
  have hMulEqMulLeMul_2 := mul_le_mul_of_nonneg_right valuePosOneNeZero hP0
  have hMulLeMulOfNonnegRightEq_23 := mul_le_mul_of_nonneg_right hMulBoundEq_4 hP0
  have hMulLeMulOfNonnegRightEq_25 := mul_le_mul_of_nonneg_right hMulBoundEq_3 hP0
  have reindexFromBlocks := mul_nonneg (hK.valPos4 9).le hP0
  linarith
end Arithmetic.E.UFRep
end
end
/- P.M34192 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
theorem logLePow_20 {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have diffExp : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left diffExp hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring
set_option maxRecDepth 4800 in
theorem varArithLattice : DepCondCond_17 := by
  intro varArith lattice A d n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, hlip⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.pl q).intE (R.homCoords q m) = 0 := ((A.pl q).intgIdL _ 0).2.1
  have t1 := varArith.exact.t1
  have t2 := varArith.exact.t2
  have t3A := varArith.exact.t3A
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := (t3A A d q (R.homCoords q m) hvol).2 K.S.c₀ y z K.S.ratFuncSubmodule K.S.hA.box K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := logLePow_20 K.S.hA.nonneg K.S.one_le
    have hmgAux := hK.lamBinEnt
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, hEval4⟩ := hg
    have hZImpl : submodAux_21 g (R.Z ∘ Sum.inl) = R.Z ∘ Sum.inl :=
      funext fun x => ResGeo.Renaming.zId2 hEval4 hdisj.symm (R.dependsOnInl x)
    have edgeAux_6 : saMvP (submodAux_21 g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π := by
      rw [hZImpl]
      have h0 : saMvP (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) 0 := by simp [saMvP, ResGeo.eventProb]
      exact h0.trans hK.arithmeticOrder.1.le
    have hd := hfix g edgeAux_6
    have e1 := (t1 A d q g (g⁻¹ • R.homCoords q m)).2.2.1 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (t2 A d q (g⁻¹ • R.homCoords q m) (R.homCoords q m) ((A.intE3 q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.homCoords q m) (R.homCoords q m) = dist (g • R.homCoords q m) (R.homCoords q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have logAux_150 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ radius y.negShift := dist_nonneg
    have torsionPoints_2 : 0 ≤ K.erA 60 := (hK.valPos4 60).le
    have hMBound : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hK.powLeF (i := 0) (j := 13) (by norm_num)
      have hL := hK.powEq_14
      have hLp := hK.valuePos_8
      have hPowEqMulLeMulOfNonnegRight_6 : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.logDetEqMax.1]
    have hstepA : Real.log ((q : ℕ) : ℝ) * (radius y.negShift * dist (g⁻¹ • R.homCoords q m) (R.homCoords q m)) ≤
        K.erA 60 * K.J * radius y.negShift := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (radius y.negShift * dist (g • R.homCoords q m) (R.homCoords q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (radius y.negShift * (m * (3 * K.erA 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) logAux_150
        _ = K.erA 60 * radius y.negShift * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.erA 60 * radius y.negShift * K.J := mul_le_mul_of_nonneg_left hMBound (mul_nonneg torsionPoints_2 hn)
        _ = K.erA 60 * K.J * radius y.negShift := by ring
    have hsmImpl : g • y = A.toGsGeo.actFil g y := rfl
    rw [hsmImpl, e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y hy
    have h4 := (t2 A d q (R.homCoords q m) (R.homCoords q m) hvol hvol).2.2.2.1 y hy.1
    have hn : 0 ≤ radius y.negShift := dist_nonneg
    calc -logAux_2 d q (R.homCoords q m) y ≤ Real.log ((q : ℕ) : ℝ) * dist (R.homCoords q m) L2Pt.o * radius y.negShift := h4
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J * radius y.negShift := mul_le_mul_of_nonneg_right hlip hn
end Arithmetic.E.UFRep
end
end
/- P.M99837 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}
theorem DepPrimesMatrixDepData.DepSubMembershipFinDepData.finrankEqGeDep (hR : ArithCond_7) {a : DepPrimesMatrixDepData K dep τ} (hK : K.LamLowDepData) (V : a.DepSubMembershipFinDepData)
    {g : sgEquiv} {z : ι → ℤ} {s t : InrD dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : saMvP (submodAux_21 g a.F) (G.rkE dep z a.F) K.π) :
    K.ssrMvP (G.rkE dep z a.F) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.erA 52) 90 1 := by
  have L := hR K hK (mat2 dep)
  have h₁ := L.mv a.F _ _ _ _ _ g a.hElimGt.1 (V.rep s t hst).2.1
  have h₂ := L.off _ _ _ _ _ 99 _ hoff h₁
  have h₃ := L.mono _ _ _ _ _ _ 90 _ 1 h₂ (hK.powLeLeOneInvPosLe (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₃
theorem DepPrimesMatrixDepData.DepSubMembershipFinDepData.stepSpecialisesElim (hS : DepCond_7) {a : DepPrimesMatrixDepData K dep τ} (hK : K.LamLowDepData)
    (depAux_133 : DepTauDep K dep τ) (V : a.DepSubMembershipFinDepData) {g : sgEquiv} {z : ι → ℤ} {s t : InrD dep → ℝ≥0} (l : ℤ)
    (hw : DepCond_2 s t)
    (h : K.ssrMvP (G.rkE dep z a.F) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.erA 52) 90 1) :
    a.submodAux_47 (cardPos2 A g ((V.x s t).step l)) (a.specialisesElim z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK depAux_133 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁
theorem depSubgroupEquiv : DepCondCond_21 := by
  intro _ hR hF hS hO A d n ι _ _ K dep τ a hK depAux_133 V
  have exMatFull : ∀ (g : sgEquiv) z s t (l : ℤ), DepCond_2 s t → saMvP (submodAux_21 g a.F) (G.rkE dep z a.F) K.π →
      a.submodAux_47 (cardPos2 A g ((V.x s t).step l)) (a.specialisesElim z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.submodAux_47 (cardPos2 A g ((V.x s t).step l)) (a.specialisesElim 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := V.finrankEqGeDep hR hK hw.1 hoff
    refine ⟨V.stepSpecialisesElim hS hK depAux_133 l hw hrp, fun hle => V.stepSpecialisesElim hS hK depAux_133 l hw ?_⟩
    have h₀ := (hF K a.F z s t _ _ _ _ _ fun β => Or.inl (hle β)).1 hrp
    exact (hF K a.F 0 s t _ _ _ _ _ fun β => Or.inr rfl).2 h₀
  refine ⟨exMatFull, fun x hx => ⟨(exMatFull (a.mv x.y) x.y x.s x.t _ hx.2 (a.submodMatrixDep x.y hx.1)).1, ?_⟩⟩
  have hrp := V.finrankEqGeDep hR hK hx.2.1 (a.submodMatrixDep x.y hx.1)
  have hIcoInclusion := V.subA x.s x.t x.β
  have hb : |((V.subMemL x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sig| ≤ 2 * K.erA 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [hIcoInclusion.1, hIcoInclusion.2]
  have h₁ := hS a hK depAux_133 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2 hrp hb
  have e : 2 * (2 * K.erA 4) / K.lam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [RealDep.LamLowDepData.lamEq_4]
    field_simp [hK.lamStrictBd.ne', (hK.powBd2 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.powBd2 4) (hK.relLe (by norm_num))
  have hle : 1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.erA 4) / K.lam ≤ 5 / (K.Q : ℝ) ^ 4 := by
    rw [e]
    have : 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 := by ring
    linarith
  exact (hO a hK depAux_133 _ (V.val x) _ (V.coordPart x) _ _ _ _ h₁).1 hle le_rfl
end Arithmetic.E.UFRep
end
end
/- P.M57653 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
theorem lamSmul {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (Z : σ → sm16) (p m : ℝ) (hm : 0 ≤ m) : SmBd S Z 0 0 0 p m := by
  refine ⟨∅, by simpa using hm, fun P hP _ E hE => ?_⟩
  have hζ := (S.lam3 P hP).smul E 0 0 hE.1
  simp only [smul_zero, RMA.zero_smul'] at hζ
  have hr := AGG.resE P (0 : ℝ≥0) (0 : A.M.F)
  simp only [RMA.zero_smul'] at hr
  simp [hζ, hr]
theorem transferPoint : HeightTransferDepCondCond_3 := by
  intro varArith submodCondFilter A d n K hN σ _ _
  have hL := submodCondFilter K hN
  obtain ⟨-, -, -, -, -, -, -, -, -, zModZeta, submodCond_8, -, -, hTransfer, subAddCancel, -, -, -, -, -, -, hTransfer_2, -, -,
    hSubmodCondEq_7, hSubmodCondEq_2, -⟩ := varArith.rep
  obtain ⟨-, -, -, -, -, -, -, -, hVarArithCardBound, -⟩ := varArith.cardBd
  have hπ : 0 < K.π := hN.arithmeticOrder.1
  have hμ : 0 ≤ K.μ := hN.valueNonneg_10
  have unfoldCardLeCard : ∀ {Z : σ → sm16} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e p m e' p' m' : ℝ},
      SmBd K.S Z a y e p m → e ≤ e' → p' ≤ p → m ≤ m' → SmBd K.S Z a y e' p' m' :=
    fun h he hp hm => submodCond_8 K.S _ _ _ _ _ _ _ _ _ h he hp hm
  refine
    { mono := ?_, mv := ?_, off := ?_, box := ?_, smul := ?_, cardGt2 := ?_, zero := ?_, ext := ?_, levelAux := ?_ }
  · intro Z a y e e' i i' c c' h he hi hc
    exact ⟨hL.mono c c' y h.1 hc, unfoldCardLeCard h.2 he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ)⟩
  · intro Z a y e i c g hloc h
    exact ⟨(hL.mv g y h.1.1).2.2.1 c h.1,
      hTransfer K.S Z (fun P E => K.S.ζ P E a) y e _ _ g h.2 (zModZeta K.S a).1 hloc⟩
  · intro Z Z' a y e i c hoff h
    refine ⟨h.1, ?_⟩
    have h' := subAddCancel K.S Z (fun P E => K.S.ζ P E a) y e _ _ Z' K.π h.2 hoff
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = (i : ℝ) * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro Z a b y y' e e' i c c' h h' hcc
    have hlo : K.S.SmH y := hL.low c y h.1 (le_trans (Nat.le_add_right c c') hcc)
    have hSc5 : K.S.SmH y' := hL.low c' y' h'.1 (le_trans (Nat.le_add_left c' c) hcc)
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, ?_⟩
    exact unfoldCardLeCard (hSubmodCondEq_7 K.S Z a b y y' e e' _ _ _ h.2 h'.2 hlo hSc5) (by linarith [hN.oneBound_26]) le_rfl
      (by push_cast; linarith [hN.lamBinEntropy_2.2.1])
  · intro Z a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1) (Nat.mul_le_mul_right c (Nat.le_succ N)), ?_⟩
    have h' := hSubmodCondEq_2 K.S Z a y e _ _ (N : ℝ≥0) h.2
    rw [NNReal.coe_natCast] at h'
    have inlInr : (0 : ℝ) ≤ N * c * K.μ := mul_nonneg (by positivity) hμ
    exact unfoldCardLeCard h' le_rfl le_rfl (by push_cast; linarith)
  · intro Z a y e i hs h
    refine ⟨hL.cardGt2 y h.1.1 hs, ?_⟩
    have h' := hSubmodCondEq_2 K.S Z a y e _ _ (K.k : ℝ≥0) h.2
    rwa [NNReal.coe_natCast] at h'
  · intro Z i
    exact ⟨hL.zero, lamSmul K.S Z _ _ (by simp)⟩
  · intro τ _ _ f Z a b y e i c hf hab hoff h
    refine ⟨h.1, hTransfer_2 K.S ⟨f, hf⟩ Z a y e _ _ ?_ hoff⟩
    have hb : (fun x : τ × Fin n => a (f x.1, x.2)) = b := funext fun x => hab x.1 x.2
    show SmBd K.S (Z ∘ f) (fun x : τ × Fin n => a (f x.1, x.2)) y e _ _
    rw [hb]
    exact h.2
  · intro Z a y e i c h
    have hs := hVarArithCardBound K.S Z Z (fun P E => K.S.ζ P E a) y e _ _ 0 (fun _ => AddMonoidHom.id _) h.2
      (zModZeta K.S a).1 ⟨∅, by simp, fun P _ _ => ⟨fun x => ⟨x, rfl⟩, fun ω => rfl⟩⟩
    rwa [add_zero] at hs
end Arithmetic.E.UFRep
end
end
/- P.M04272 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
theorem rangeInclusionEqDep (hR : RangeInclusionDepDepData K dep τ) (β : InrD dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), rangeInc K τ (G.InrD.submatId β) = (i : ℕ) + 1 ∧ algMap K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.InrD.submatId β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.ringHomMembership_2 (G.InrD.submatId β)).2.1
  unfold rangeInc at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
theorem depEqInr_4 (β : InrD dep) : algMap K dep τ (β, true) = .inr (β, true) := rfl
theorem depEqInl (y : ι → ℤ) (v : toLexA K dep → ℤ) (x : DepMatrixCarrier K dep) : depAux_21 K dep y v (.inl x) = v (.inl x) := by
  simp [depAux_21, topBot]
theorem depEqInr (y : ι → ℤ) (v : toLexA K dep → ℤ) (β : InrD dep) :
    depAux_21 K dep y v (.inr (β, false)) = v (.inr (β, false)) + y (G.InrD.submatId β) * v (.inr (β, true)) := by
  simp [depAux_21, topBot]
theorem depEq_42 (hR : RangeInclusionDepDepData K dep τ) (z : ι → ℤ) (v : toLexA K dep → ℤ) :
    dep11 K dep τ z v ∘ algMap K dep τ = G.rkE dep z (v ∘ algMap K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · have hinj : ∀ b : InrD dep, algMap K dep τ (b, false) = algMap K dep τ (β, false) ↔ b = β := fun b =>
      ⟨fun h => by simpa using hR.injectiveAux_2 h, fun h => h ▸ rfl⟩
    simp only [Function.comp_apply, dep11, topBot, hinj, G.rkE, smul_eq_mul]
    simp [depEqInr_4]
  · have hNeA : ∀ b : InrD dep, algMap K dep τ (b, false) ≠ .inr (β, true) := fun b => by
      obtain ⟨i, -, hb⟩ := rangeInclusionEqDep hR b
      rw [hb]
      exact Sum.inl_ne_inr
    simp only [Function.comp_apply, dep11, topBot, G.rkE, depEqInr_4]
    simp [hNeA]
theorem depEq_31 (hR : RangeInclusionDepDepData K dep τ) (u : ℤ) (y : ι → ℤ) (v : toLexA K dep → ℤ) :
    depAux_8 K dep τ u (depAux_21 K dep y v) ∘ algMap K dep τ =
      G.rkE dep (fun l => y l * u ^ rangeInc K τ l) (depAux_8 K dep τ u v ∘ algMap K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨i, hrrAux, hb⟩ := rangeInclusionEqDep hR β
    simp only [Function.comp_apply, G.rkE, smul_eq_mul, hb, depEqInr_4, depAux_8, hrrAux, le_refl, ite_true, ↓reduceIte]
    rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl]
    simp only [Finset.sum_range_succ', zModGtSub, depEqInl, depEqInr, Nat.sub_zero]
    ring
  · simp [depEqInr_4, depAux_8, depAux_21, topBot, G.rkE]
theorem depEqInl_4 (hR : RangeInclusionDepDepData K dep τ) (u : ℤ) (β : InrD dep) :
    ∃ f : (DepMatrixCarrier K dep → ℤ) → ℤ, ∀ v, depAux_8 K dep τ u v (algMap K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ rangeInc K τ (G.InrD.submatId β) * v (.inr (β, false)) := by
  obtain ⟨i, hrrAux, hb⟩ := rangeInclusionEqDep hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1), u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k),
    fun v => ?_⟩
  simp only [hb, depAux_8, hrrAux, le_refl, ite_true, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl]
  simp only [Finset.sum_range_succ', zModGtSub, Nat.sub_zero, Function.comp_apply]
theorem depDepEq_2 : DepCondHeightTransferCond_6 := by
  intro _ hR A d n ι _ _ K dep τ hN hS
  have h : RangeInclusionDepDepData K dep τ := hR K dep τ hN hS
  exact ⟨depEq_42 h, depEqInl, depEq_31 h, depEqInl_4 h⟩
end Arithmetic.E.UFRep
end
end
/- P.M55206 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
private theorem cardPosEq_2 {A : AGG} (g : sgEquiv) (T : A.M.Sub Unit) :
    A.toGsGeo.actFil g (L2F.ofLatEl T) = L2F.ofLatEl (cardPos2 A g T) := by
  refine L2F.ext (funext fun a => ?_)
  rw [A.toGsGeo.stepEqAct]
  simp only [L2F.stepEqBot2]
  split_ifs <;> simp [cardPos2]
private theorem natAbsEq {A : AGG} (g : sgEquiv) (y : A.M.F) :
    A.toGsGeo.actFil g y.negShift = (A.toGsGeo.actFil g y).negShift := by
  show A.toGsGeo.actFil g (y.shift (-y.mom1)) =
    (A.toGsGeo.actFil g y).shift (-(A.toGsGeo.actFil g y).mom1)
  rw [A.toGsGeo.natAbs3, A.toGsGeo.sgMatEq]
private theorem sEq_38 {A : AGG} (g : sgEquiv) (S : A.M.Sub Unit) : cardPos2 A g (cardPos2 A g⁻¹ S) = S := by
  simp only [cardPos2]
  rw [← A.act.mul g g⁻¹ Unit S, mul_inv_cancel, A.act.one]
theorem hxSub : DepCondHeightTransferCond_7 := by
  intro varArith A d J c toFunFinsupp eL eg q Λ p g x x' S K hS hK hp hJA hc hx' hU hL hg
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have ext4 : cardPos2 A g (cardPos2 A g⁻¹ S) = S := sEq_38 g S
  have hArithActionEq_2 : A.StepGen (cardPos2 A g⁻¹ S) := hS.arActA g⁻¹
  have univPiFinset := (varArith.exact.univPiFinset A d q p S K hS hK).2
  have hInlEq_22 := hU (S ⊔ K) (Or.inl rfl)
  have hInrEq_27 := hU (S ⊓ K) (Or.inr rfl)
  have hXEq_3 := hL K
  have hCardPosEq := hL (cardPos2 A g⁻¹ S)
  have hEvalEqEq_3 := (varArith.exact.t1 A d q g p).2.1 _ hArithActionEq_2
  have hEvalEqEq_2 := (varArith.exact.t1 A d q g Λ).2.1 _ hArithActionEq_2
  rw [ext4] at hEvalEqEq_3 hEvalEqEq_2
  have hgp : (A.pl q).intE (g • p) = 0 := by rw [(A.intE3 q g p).1]; exact hp
  have t2 := (varArith.exact.t2 A d q (g • p) p hgp hp).1 S
  have hCLeMax := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, cPair (L2F.ofLatEl T).negShift x.negShift = cPair (L2F.ofLatEl T) x - val T * x.mom1 := fun T => by
    rw [L2F.matE23 hm, L2F.matIdEq]
  have hMatrixEq_30 : cPair (L2F.ofLatEl (cardPos2 A g⁻¹ S)).negShift x.negShift = cPair (L2F.ofLatEl S) (g • x) - val S * x.mom1 := by
    rw [← A.toGsGeo.mat34 g, natAbsEq, natAbsEq, cardPosEq_2, ext4, L2F.matE23 hm, L2F.matIdEq,
      A.toGsGeo.sgMatEq]
    rfl
  have existsDerivation_6 := L2F.matLeMul2 (le_sup_right : K ≤ S ⊔ K) hc
  have matrixMembership_6 := L2F.mulLeMat2 (inf_le_left : S ⊓ K ≤ S) hx'
  have n1 := matLeDist (L2F.ofLatEl S) x' x
  have n2A := matLeDist (L2F.ofLatEl (S ⊓ K)) x x'
  have toNNRealSubm := matLeDist (L2F.ofLatEl S) x (g • x)
  have b1A := APF.ResGeo.ExpectConst.oneBd3 hm S
  have b2A := APF.ResGeo.ExpectConst.oneBd3 hm (S ⊓ K)
  have d1 : radius (L2F.ofLatEl S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg b1A
  have d2 : radius (L2F.ofLatEl (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg b2A
  have d3 : radius (L2F.ofLatEl S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg b1A
  have hmodAux : val (S ⊔ K) * x.mom1 + val (S ⊓ K) * x.mom1 = val S * x.mom1 + val K * x.mom1 := by
    rw [← add_mul, ← add_mul, RLat.val_sup_add_val_inf]
  have hrel := RLat.relEqSub2 S K
  have hB : cPair (L2F.ofLatEl (S ⊔ K)).negShift x.negShift + cPair (L2F.ofLatEl (S ⊓ K)).negShift x.negShift - cPair (L2F.ofLatEl K).negShift x.negShift -
      cPair (L2F.ofLatEl (cardPos2 A g⁻¹ S)).negShift x.negShift ≤ c * RLat.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, hMatrixEq_30, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB hJA
  linarith
end Arithmetic.E.UFRep
end
end
/- P.M39350 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
private theorem oneBound_65 (A : AGG) (q : Nat.Primes) (T : A.M.Sub Unit) :
    radius (L2F.ofLatEl T).negShift ≤ 1 := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have h₁ := L2F.rBd2 hm (L2F.ofLatEl T)
  have h₂ : radius (L2F.ofLatEl T) ^ 2 ≤ 1 := (L2F.pow5 T).trans_le ((L2F.leTopNonnegLe T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (valNN _)).1 h₂)
theorem depBGt : DepCondCond_18 := by
  intro varArith arithmeticCond liouvilleAux_72 liouvilleAux_10
  intro A d n ι _ _ K dep τ a hK hS V z x hz hx htLeRk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, submodCond_9, -⟩ := varArith.cardBd
  have bGt := arithmeticCond K hK
  obtain ⟨injectiveWord, hdegAux, hLevelFrame⟩ := liouvilleAux_10 a hK hS V x hx htLeRk
  have hEvalEq_23 : K.SubmodSubmodCondCond (((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val)) :=
    (bGt.ind 1 _ 0 injectiveWord hdegAux hK.matrixZModEqPow (bGt.mono 0 1 0 bGt.zero zero_le_one)).1
  have algMap147 := bGt.mv (a.mv z)⁻¹ _ hEvalEq_23.1
  have hmid := algMap147.2.2.2.2 hEvalEq_23
  have hIndepEq_12 : UnivFilterH.NatDegreeBddDegreeCond_2 K.S a.F (((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    submodCond_9 K.S a.F _ _ _ _ _ _ _ (hLevelFrame 1) le_rfl (by linarith [hK.arithmeticOrder.1])
      (mul_le_mul_of_nonneg_right (hK.relLe (by norm_num)) hK.valueNonneg_10)
  have hsh := liouvilleAux_72 K.S a.F z (a.mv z) _ _ _ _ _ a.hElimGt.1 (a.submodMatrixDep z hz) hIndepEq_12
  have htop := a.top _ _ hmid (by positivity) hsh
  have hvol : (A.pl a.q).intE (a.mv z • a.Λ) = 0 := (A.intE3 a.q (a.mv z) a.Λ).1.trans a.intE
  have h₃ := (varArith.exact.t3A A d a.q (a.mv z • a.Λ) hvol).1 (x.eval V.val) ((1 : ℕ) : ℝ≥0)
  have h₁ := (varArith.exact.t1 A d a.q (a.mv z) a.Λ).2.2.1 _ hmid.1
  have hgy : A.toGsGeo.actFil (a.mv z) ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val)) =
      ((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val) := smul_inv_smul (a.mv z) _
  rw [hgy, h₃] at h₁
  have hΨ : a.matDep2 z (x.eval V.val) =
      -logAux_2 d a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val)) := by
    rw [← h₁]
    simp [DepPrimesMatrixDepData.matDep2]
  have hn : radius ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val)).negShift ≤ 1 := by
    rw [algMap147.2.1, L2F.eqNeSimpEq, val3]
    simpa using oneBound_65 A a.q (x.eval V.val)
  have hJA := hK.valuePos_3
  have e₁ : K.erA 10 * K.J * radius ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val)).negShift ≤
      K.erA 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.valPos4 10).le hJA.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.erA 4 * K.J := by
    have := hK.powBd2 15
    have := hK.powBd2 4
    simp only [RealDep.erA, RealDep.lam, Nat.cast_one]
    field_simp
  have e₃ : K.erA 10 + K.erA 4 + K.erA 40 ≤ K.erA 2 := by
    linarith [hK.powLeLeOneInvPosLe (i := 3) (j := 10) (by norm_num), hK.powLeLeOneInvPosLe (i := 3) (j := 4) (by norm_num),
      hK.powLeLeOneInvPosLe (i := 3) (j := 40) (by norm_num), hK.mulBoundAux_6 (i := 2) (j := 3) (by norm_num), hK.valPos4 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ hJA.le
  rw [hΨ]
  linarith
end Arithmetic.E.UFRep
end
end
/- P.M37402 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
theorem leOfEq {β : Type} [Fintype β] {V : β → sm16} {w : β → ℝ} {I : Finset MAI}
    (h : DependsMes V w I) : LocMes V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, valEqZero39])⟩
theorem varArithDep_6 : DepCondHeightTransferCond_2 := by
  intro varArith liouvilleAux liouvilleAux_2 A d n ι _ _ K dep τ hstdImpl hshapeImpl
  obtain ⟨unfoldMeasure, unfoldMeasure_2, -, -, -, -, -, boxMeasureEq, derivationDetLaw, -⟩ := varArith.var
  have bGt := liouvilleAux K dep τ hstdImpl.num hshapeImpl
  have residueEqZero := liouvilleAux_2 K hstdImpl.num (toLexA K dep)
  obtain ⟨hDepInl, I₁, -, hIndepEqMono⟩ := boxMeasureEq (∅ : Finset MAI) (logLeRk2 K dep ∘ Sum.inl)
  obtain ⟨hHdisjDep, I₂, hdisj, ratFunc_85⟩ := boxMeasureEq I₁ (logLeRk2 K dep ∘ Sum.inr)
  have hDepEq_8 := derivationDetLaw hDepInl (logLeRk2 K dep ∘ Sum.inl) 0 0 hHdisjDep (fun _ _ => 0) (logLeRk2 K dep ∘ Sum.inr)
    (fun _ => 0) I₁ I₂ ratFunc_85 hdisj (by intro b x y h; rfl) hIndepEqMono.1 (leOfEq hIndepEqMono)
    (fun _ => le_rfl) (by simp [eventProb])
  have elimAux_171 : LocMes (Sum.elim hDepInl hHdisjDep) (logLeRk2 K dep) 0 := by
    convert hDepEq_8 using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have hElimEq_7 : LocMes (Sum.elim hDepInl hHdisjDep ∘ Sum.inl) (logLeRk2 K dep ∘ Sum.inl) 0 :=
    unfoldMeasure _ _ _ elimAux_171 ⟨Sum.inl, Sum.inl_injective⟩
  have hElimEq_9 : LocMes (Sum.elim hDepInl hHdisjDep ∘ algMap K dep τ) (logLeRk2 K dep ∘ algMap K dep τ) 0 :=
    unfoldMeasure _ _ _ elimAux_171 ⟨algMap K dep τ, bGt.injectiveAux_2⟩
  obtain ⟨y₀, -, hy₀, -⟩ := hstdImpl.gMemPow (Sum.elim hDepInl hHdisjDep ∘ Sum.inl) (logLeRk2 K dep ∘ Sum.inl) (rangeInclusionDep K dep τ)
    (fun x => ⟨(bGt.size (.inl x)).1, unfoldMeasure_2 _ _ _ hElimEq_7 x⟩) bGt.card.2.1 bGt.sum.1
  obtain ⟨yp, hFilterGt, hyp, -⟩ := hstdImpl.gMemPow (Sum.elim hDepInl hHdisjDep) (logLeRk2 K dep) (depAux_5 K dep τ)
    (fun x => ⟨(bGt.size x).1, unfoldMeasure_2 _ _ _ elimAux_171 x⟩) bGt.card.1 bGt.sum.2.1
  choose Θ hΘ using fun ω => hstdImpl.gMemPow (Sum.elim hDepInl hHdisjDep ∘ algMap K dep τ) (logLeRk2 K dep ∘ algMap K dep τ)
    (polyMvP K dep τ ω) (fun x => ⟨(bGt.size _).1, unfoldMeasure_2 _ _ _ hElimEq_9 x⟩) bGt.card.2.2 (bGt.sum.2.2 ω)
  have ha0 : ∀ x : toLexA K dep × Fin n, x.1 ∉ Set.range Sum.inl → aevalEqCoeff K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim hDepInl hHdisjDep
    y₀ := y₀
    yp := yp
    Θ := Θ
    disjointSpan := hdisj
    dependsOnInl := fun x => hIndepEqMono.1 x
    dependsOnInr := fun x => ratFunc_85.1 x
    hElimGt := elimAux_171
    depFilter := hElimEq_9
    inlDep := hy₀
    depAux_9 := residueEqZero.ext Sum.inl _ _ _ _ _ _ _ Sum.inl_injective (fun _ _ => rfl) ha0 hy₀
    toPDet := ⟨hFilterGt, hyp⟩
    depMatrix := fun ω => (hΘ ω).2.1
    depAux_16 := fun ω => residueEqZero.ext (algMap K dep τ) _ _ _ _ _ _ _ bGt.injectiveAux_2 (bGt.hDepEq ω).1
      (bGt.hDepEq ω).2 (hΘ ω).2.1 }⟩
end Arithmetic.E.UFRep
end
end
/- P.M26604 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
set_option maxRecDepth 4800 in
theorem hyHi : ArithCondTypCond := by
  intro varArith hyAux_3 A d n K hK σ _ _ Z a b y y' e e' i i' c c' hF hy hy' hi hi' hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, symplecticGroupAux_18, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hRD, hNM, -, -, hfinComp, -, -⟩ :=
    varArith.rep
  have hL := hyAux_3 K hK
  have hπ := hK.arithmeticOrder.1
  have hμ := hK.valueNonneg_10
  have hByEq_2 := hK.lamBinEntropy_2.2.1
  have hHy := hK.lamBinEntropy_2.1
  have hPowEq_49 : 0 ≤ (c : ℝ) * K.μ := mul_nonneg (Nat.cast_nonneg c) hμ
  have hMulEqMulNonneg_56 : 0 ≤ (c' : ℝ) * K.μ := mul_nonneg (Nat.cast_nonneg c') hμ
  have hTraceIntermediateField : 0 ≤ K.S.algIndepEqZero := Real.sqrt_nonneg _
  have hTrdegEq := hK.oneBound_26
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.powLeF (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.oneLeLam 59
    push_cast at h₁
    linarith
  have hAddLeFoldl : (c : ℝ) * K.μ + c' * K.μ + 0 + K.S.lamBinEntropy_2 < K.S.W.card := by
    refine hK.xLtCard ?_
    calc (c : ℝ) * K.μ + c' * K.μ + 0 + K.S.lamBinEntropy_2 ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have hLevelEqBy_4 : (c : ℝ) * K.μ + 0 < K.S.W.card := by
    refine lt_of_le_of_lt ?_ hAddLeFoldl
    linarith
  have hLevelEqBy_3 : (c' : ℝ) * K.μ + 0 < K.S.W.card := by
    refine lt_of_le_of_lt ?_ hAddLeFoldl
    linarith
  have hQ1Aux : 1 ≤ K.Q := le_trans (by norm_num) hK.hLe_4
  have hPowEqLeTrans_18 : c ≤ K.Q ^ 60 := le_trans (Nat.le_add_right c c') (hc.trans (pow_le_pow_right₀ hQ1Aux (by norm_num)))
  have hPowEqLeTrans_105 : c' ≤ K.Q ^ 60 := le_trans (Nat.le_add_left c' c) (hc.trans (pow_le_pow_right₀ hQ1Aux (by norm_num)))
  have hlowAux := hL.low c y hy.1 hPowEqLeTrans_18
  have hLow3 := hL.low c' y' hy'.1 hPowEqLeTrans_105
  have hp : ∀ j : ℕ, 10 ≤ j → 10 * K.π ≤ (j : ℝ) * K.π := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have r : SmBd K.S Z a y e (10 * K.π) (c * K.μ) :=
    symplecticGroupAux_18 K.S Z (fun P E => K.S.ζ P E a) y e _ _ e _ _ hy.2 le_rfl (hp i hi) le_rfl
  have r' : SmBd K.S Z b y' e' (10 * K.π) (c' * K.μ) :=
    symplecticGroupAux_18 K.S Z (fun P E => K.S.ζ P E b) y' e' _ _ e' _ _ hy'.2 le_rfl (hp i' hi') le_rfl
  have hD := hRD K.S Z a b y y' e e' _ _ _ _ r r' hlowAux hLow3 hF hAddLeFoldl
  have hN := hNM K.S Z a y e _ _ _ r hF hLevelEqBy_4
  have hN' := hNM K.S Z b y' e' _ _ _ r' hF hLevelEqBy_3
  have hI := hfinComp K.S Z a b y y' e e' _ _ _ _ r r' hlowAux hLow3 hF hAddLeFoldl
  have heAux : 0 ≤ e' := (abs_nonneg _).trans hN'.2.2
  have hny : radius y ≤ valLtOne K.S a 0 + e := by linarith [(abs_le.1 hN.1).2]
  refine ⟨hD.1.trans (by linarith), ?_, hN.2.1, hN.2.2, ?_⟩
  · refine hI.trans ?_
    have h₁ : e' * radius y ≤ e' * (valLtOne K.S a 0 + e) := mul_le_mul_of_nonneg_left hny heAux
    have h₂ : K.S.algIndepEqZero ^ 2 / 2 ≤ 1 := by nlinarith
    nlinarith
  · simp [valLtOne, sections]
end Arithmetic.E.UFRep
end
end
/- P.M15699 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF
theorem oneLtOnePos : DepCondLiouvilleCond_2 := by
  intro _ A d T K a Q' y e hK hQ hV
  have hq : (1 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.one_lt
  have hq0Aux : (0 : ℝ) < ((a.q : ℕ) : ℝ) := one_pos.trans hq
  have diffExp : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos hq
  have hJA : 0 ≤ K.J := hK.valuePos_3.le
  have hQR : (K.Q : ℝ) ^ 12 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have isCoprimeIdeal_4 : K.J / (Q' : ℝ) ≤ K.J / (K.Q : ℝ) ^ 12 := div_le_div_of_nonneg_left hJA (hK.powBd2 12) hQR
  have hPolyEq_5 : (0 : ℝ) < (Q' : ℝ) := (hK.powBd2 12).trans_le hQR
  have hlpAux : ∀ x : ℤ, |(x : ℝ)| ≤ Real.exp (Arithmetic.intHt x) := by
    intro x
    unfold Arithmetic.intHt
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_max_right _ _
  have hy : ∀ v l, |(y v l : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l
    have h2 := (hV.adm v l).2
    have h3 : Arithmetic.intHt (y v l) ≤ e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12 := by
      have h4 : Arithmetic.intHt (y v l) - e v l * Real.log ((a.q : ℕ) : ℝ) ≤ K.J / (Q' : ℝ) := by
        rw [le_div_iff₀ hPolyEq_5]
        linarith
      linarith
    calc |(y v l : ℝ)| ≤ Real.exp (Arithmetic.intHt (y v l)) := hlpAux _
      _ ≤ Real.exp (e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12) := Real.exp_le_exp.2 h3
      _ = ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq0Aux]
  have he : ∀ v l, e v l ≤ a.PrimrecConstCond l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.valuationBound l).1
    have hk : 0 ≤ (1 : ℝ) / (T.k : ℝ) := by positivity
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.PrimrecConstCond l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 diffExp
  refine ⟨he, fun v l => ?_, ?_, fun v hvAux => ?_⟩
  ·
    show |((polynomialMvPoly_4 (a.q : ℕ) a.PrimrecConstCond y e v l : ℤ) : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l * Real.exp (K.J / (K.Q : ℝ) ^ 12)
    simp only [polynomialMvPoly_4]
    push_cast
    calc |(y v l : ℝ) * ((a.q : ℕ) : ℝ) ^ (a.PrimrecConstCond l - e v l)|
        = |(y v l : ℝ)| * ((a.q : ℕ) : ℝ) ^ (a.PrimrecConstCond l - e v l) := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hq0Aux.le _)]
      _ ≤ (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) * ((a.q : ℕ) : ℝ) ^ (a.PrimrecConstCond l - e v l) :=
          mul_le_mul_of_nonneg_right (hy v l) (pow_nonneg hq0Aux.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [mul_right_comm, pow_mul_pow_sub _ (he v l)]
  ·
    funext l
    simp [polynomialMvPoly_4, hV.zero]
  ·
    have hs : e v = 0 := hV.small v hvAux
    refine ⟨y v, fun l => ?_, ?_⟩
    · simpa [hs] using hy v l
    · funext l
      simp [polynomialMvPoly_4, hs]
end Arithmetic.E.UFRep
end
end
/- P.M17012 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
variable {A : AGG} {d : ArakDeg A} {n : ℕ}
private theorem famAux_41 (hM : NeZeroSubmodCond_2) (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16}
    {p p' m : ℝ} (h : FamA S Z p m) (hp : p ≤ p') : FamA S Z p' m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP logHt8 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP logHt8
  exact ⟨E, hM _ Z E p p' hE hp⟩
private theorem famSubmod (hZAux : NeZeroSubmodCond_7) (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16}
    {p m : ℝ} (h : FamA S Z p m) (hL : ∀ α, Loc (Z α)) (g : sgEquiv) : FamA S (submodAux_21 g Z) p m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP logHt8 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP logHt8
  exact ⟨_, hZAux _ Z E p hE hL g⟩
private theorem famAux_35 (hO : NeZeroSubmodCond_4) (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z Z' : σ → sm16}
    {p m π : ℝ} (h : FamA S Z p m) (hZImpl : saMvP Z Z' π) : FamA S Z' (p + π) m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP logHt8 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP logHt8
  exact ⟨E, hO _ Z Z' E p π hE hZImpl⟩
theorem varArithHcard : DepCondCond_30 := by
  intro varArith A d n K hK σ _ _ Z Z' z g hC hz hcard
  obtain ⟨hclosureImpl, -⟩ := varArith.rep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, oneInfty2, hZAux, -, -, -, -, -, -, primesCond_5, -, -, -, -⟩ := varArith.var
  have hsum : ∑ α, 2 * Real.exp (n * K.S.real18 - z α) ≤ K.π := by
    calc ∑ α, 2 * Real.exp (n * K.S.real18 - z α) ≤ ∑ _α : σ, 2 * Real.exp (n * K.S.real18 - K.realAux_2) :=
          Finset.sum_le_sum fun α _ => by
            have := hz α
            gcongr
      _ = (Fintype.card σ : ℝ) * (2 * Real.exp (n * K.S.real18 - K.realAux_2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K.Q : ℝ) ^ 15 * (2 * Real.exp (n * K.S.real18 - K.realAux_2)) := by
          have hc : (Fintype.card σ : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hcard
          have := Real.exp_pos (n * K.S.real18 - K.realAux_2)
          gcongr
      _ = 2 * (K.Q : ℝ) ^ 15 * Real.exp (n * K.S.real18 - K.realAux_2) := by ring
      _ ≤ (K.Q : ℝ) ^ 60 * Real.exp (n * K.S.real18 - K.realAux_2) := by
          have h₁ := hK.powLeF (i := 15) (j := 60) (by norm_num)
          have h₂ := hK.powBd2 15
          have h₃ := Real.exp_pos (n * K.S.real18 - K.realAux_2)
          gcongr
          linarith
      _ ≤ K.π := hK.arithmeticOrder.2.2
  have hπ := hK.arithmeticOrder.1
  have h₀ := hclosureImpl K.S Z z 0 hC
  have h₁ : FamA K.S Z K.π 0 := famAux_41 primesCond_5 K.S h₀ (by linarith)
  refine ⟨h₁, famAux_41 primesCond_5 K.S h₁ (by linarith), fun hZ' => ?_⟩
  exact famAux_41 primesCond_5 K.S (famAux_35 oneInfty2 K.S (famSubmod hZAux K.S h₁ hC.1 g) hZ') (by linarith)
end Arithmetic.E.UFRep
end
end
/- P.M74452 -/
section
namespace Arithmetic.E.UFRep
open Arithmetic.E
theorem powBoundAux_1030 (m : ℕ) : 100 * m ^ 3 ≤ 2 ^ (3 * m + 7) := by
  have hm : m ^ 3 ≤ (2 ^ m) ^ 3 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := m)).le 3
  calc 100 * m ^ 3 ≤ 2 ^ 7 * (2 ^ m) ^ 3 := Nat.mul_le_mul (by norm_num) hm
    _ = 2 ^ (3 * m + 7) := by rw [← pow_mul, ← pow_add, Nat.mul_comm m 3, Nat.add_comm]
theorem powBoundAux_1347 (m k : ℕ) : (100 * m ^ 3) ^ k ≤ 2 ^ ((3 * m + 7) * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (powBoundAux_1030 m) k
theorem powBoundAux_1176 (m : ℕ) :
    2 * (100 * m ^ 3) ^ 200 ≤ 2 ^ (100000 * m + 100000) :=
  calc 2 * (100 * m ^ 3) ^ 200 ≤ 2 * 2 ^ ((3 * m + 7) * 200) :=
        Nat.mul_le_mul_left 2 (powBoundAux_1347 m 200)
    _ = 2 ^ ((3 * m + 7) * 200 + 1) := (pow_succ' 2 _).symm
    _ ≤ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) (by omega)
theorem logEq_150 (m : ℕ) : Real.log (auxiliaryConstant m : ℝ) = (2 : ℝ) ^ (100000 * m + 100000) * Real.log 2 := by
  simp only [auxiliaryConstant, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
theorem auxiliaryConstantUnfold : AuxConstantSubmodCond := by
  intro n m J hnm hJA
  have hP : (0 : ℝ) < (auxiliaryConstant m : ℝ) := by
    have : 0 < auxiliaryConstant m := by unfold auxiliaryConstant; exact Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)
    exact_mod_cast this
  refine ⟨((Nat.cast_le (α := ℝ)).2 (Arithmetic.E.PairUpper.unfoldSubmod_2 n m hnm)).trans hJA, ?_, ?_⟩
  · have diffExp : Real.log (auxiliaryConstant m : ℝ) ≤ Real.log J := Real.log_le_log hP hJA
    rw [logEq_150] at diffExp
    have hR : (2 : ℝ) * ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ (2 : ℝ) ^ (100000 * m + 100000) := by
      exact_mod_cast powBoundAux_1176 m
    have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hA0Aux : (0 : ℝ) ≤ (2 : ℝ) ^ (100000 * m + 100000) := pow_nonneg zero_le_two _
    have hClBallMem : (0 : ℝ) ≤ ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 := pow_nonneg (Nat.cast_nonneg _) _
    generalize (2 : ℝ) ^ (100000 * m + 100000) = A at hR hA0Aux diffExp
    generalize ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 = X at hR hClBallMem ⊢
    calc X ≤ A * (1 / 2) := by linarith
      _ ≤ A * Real.log 2 := mul_le_mul_of_nonneg_left hl hA0Aux
      _ ≤ Real.log J := diffExp
  · have hE : (3 * m + 7) * 12 ≤ 2 ^ (100000 * m + 100000) := by
      have := Nat.lt_two_pow_self (n := 100000 * m + 100000)
      omega
    unfold auxiliaryConstant
    exact (powBoundAux_1347 m 12).trans (Nat.pow_le_pow_right (by norm_num) hE)
theorem arithmeticCond_120 : ArithCond_508 := fun _ => auxiliaryConstantUnfold
end Arithmetic.E.UFRep
end
/- P.M40036 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2 oneBd17)
theorem sumBound_81 {β : Type*} (f : β → ℕ) :
    ∀ l : List β, (∀ b ∈ l, 1 ≤ f b) → l.length ≤ (l.map f).sum
  | [], _ => by simp
  | b :: l, hf => by
    have h1 : 1 ≤ f b := hf b (by simp)
    have h2 := sumBound_81 f l fun c hc => hf c (by simp [hc])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega
theorem cardLtOfLtOfLe : DepCondLiouvilleCond_9 := by
  intro _ A d T K s m h hQ
  have hk := h.wf.card
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    calc m * m ≤ m * m * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ 100 * (m * m * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 100 * m ^ 3 := by ring
  have hMLeIntermediateField : m ≤ K.Q := (Nat.le_mul_of_pos_right m hm).trans hmm
  have hLog18 : T.k ≤ K.Q := h.k.trans hMLeIntermediateField
  refine ⟨⟨h.wf.dep, h.tau, ?_⟩, ?_, fun r hr => ?_⟩
  ·
    calc Fintype.card (Arithmetic.G.InrD T.dep) ≤ Fintype.card T.ι * T.n :=
          AtomRulesTh.cardBound_46 T.dep T.n fun l => (h.wf.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
      _ ≤ K.Q := hmm
  ·
    calc T.rules.length ≤ (T.rules.map fun r => saMvP2 (r.K T.o)).sum :=
          sumBound_81 _ _ fun r _ => oneBd17 _
      _ ≤ T.k := h.wf.size
      _ ≤ K.Q := hLog18
  · have hrule := h.wf.rule r hr
    have hK := hrule.2.1
    unfold Arithmetic.SmRules.K at hK
    rw [sm6.forAllD] at hK
    have hc : (Arithmetic.IhCases.c r.ω r.γ : Arithmetic.IhCases T.ι T.V).SrLam T.k := ((sm6.atomIff _ _).1 hK.1).1
    have hS : (Arithmetic.IhCases.t r.z r.T r.θ : Arithmetic.IhCases T.ι T.V).SrLam T.k := by
      have h1 := hrule.1
      unfold Arithmetic.SmRules.S at h1
      exact (sm6.atomIff _ _).1 h1
    simp only [Arithmetic.IhCases.SrLam] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have hOverBd := hrule.2.2 f hf
    have ht : (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ) : Arithmetic.IhCases T.ι T.V).SrLam T.k :=
      (AtomRulesTh.ruleUnfold T h.wf r hr).2 f hf |>.2
    simp only [Arithmetic.IhCases.SrLam] at ht
    have hN : 0 < s.N := s.valPos7
    have hg : f.g ≤ (K.Q : ℝ) := by
      have : (T.k : ℝ) ≤ K.Q := by exact_mod_cast hLog18
      linarith [hS.2.1, ht.2.2]
    refine ⟨hOverBd.1, mul_nonneg hOverBd.2 hN.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left h.N hOverBd.2
      _ ≤ K.Q := by rw [mul_one]; exact hg
end Arithmetic.E.UFRep
end
end
/- P.M21601 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
theorem isUnitZMod_12 {P q : Nat.Primes} (h : P ≠ q) (n : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ n))) := by
  refine (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right n ((Nat.coprime_primes q.2 P.2).2 ?_))
  exact fun e => h (Subtype.ext e.symm)
theorem hframeDep : DepCondCond_14 := by
  intro _ hframe A d n ι _ _ K dep τ a
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP realAux_31 E hE h hh
    have hF := (hframe ((P : ℕ) ^ n) a.q a.PrimrecConstCond z E (isUnitZMod_12 realAux_31 n)).1 hE
    obtain ⟨κ₁, l, hz⟩ := (K.S.exact P hP).zeta
    have hfix : (fun α => moveVar h (valuationEqAeval_2 a.q a.PrimrecConstCond z E α)) = valuationEqAeval_2 a.q a.PrimrecConstCond z E := by
      funext α
      rcases α with ⟨β, _ | _⟩
      · funext ω
        show moveVar h (E (β, false)) ω + ((z (G.InrD.submatId β) : ℤ) : ZMod ((P : ℕ) ^ n)) * moveVar h (E (β, true)) ω =
          E (β, false) ω + ((z (G.InrD.submatId β) : ℤ) : ZMod ((P : ℕ) ^ n)) * E (β, true) ω
        rw [hh, hh]
      · funext ω
        show ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) ^ a.PrimrecConstCond (G.InrD.submatId β) * moveVar h (E (β, true)) ω =
          ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) ^ a.PrimrecConstCond (G.InrD.submatId β) * E (β, true) ω
        rw [hh]
    show ((A.res P).act.hom h).app Unit ((K.S.ζ' P (valuationEqAeval_2 a.q a.PrimrecConstCond z E) (G.wt dep s t)).step b) =
      (K.S.ζ' P (valuationEqAeval_2 a.q a.PrimrecConstCond z E) (G.wt dep s t)).step b
    rw [← GsGeo.stepEqAct, ← GsGeo.arLeftMat, hz.zMod_5 _ _ h hF, hfix]
  · intro P hP realAux_31 E hE h hh
    induction x with
    | atom i => exact hU i P hP realAux_31 E hE h hh
    | sup x y ihx ihy =>
      show ((A.res P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [SMS.Hom.appE3, ihx, ihy]
    | inf x y ihx ihy =>
      show ((A.res P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [SMS.Hom.appE, ihx, ihy]
end Arithmetic.E.UFRep
end
end
/- P.M32173 -/
section
noncomputable section
namespace Arithmetic.E.UFRep
theorem xLePow_44 {x J : ℝ} (hx : 0 ≤ x) (h : x ^ 10 ≤ J) : x ≤ J ^ (1 / 10 : ℝ) := by
  calc x = (x ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast hx (by norm_num)).symm
    _ ≤ J ^ ((10 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = J ^ (1 / 10 : ℝ) := by norm_num
theorem hQPowLePowLeft : ArithAllDegreesFormCond_21 := by
  intro _ A d n S b C J t Q h
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast h.hLe_4
  have hQ1Aux : (1 : ℝ) ≤ Q := by linarith
  have hsq : (100 : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hQ' 2
  have h2 : (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ hQ1Aux (by norm_num)
  have hPowEqLeTrans_33 : (4000 : ℝ) ≤ t := by linarith [h.hPowBd14, hsq, h2]
  have ht1Aux : (1 : ℝ) ≤ t := by linarith
  have ht0Aux : (0 : ℝ) ≤ t := by linarith
  have hb : 20 ≤ b := h.facBd.hBBd2
  have hPowEqOneLePow_36 : (1 : ℝ) ≤ t ^ b := one_le_pow₀ ht1Aux
  have hl1Aux : t ^ b ≤ (S.lam : ℝ) := by rw [h.num.lam]; exact Nat.le_ceil _
  have hl2Aux : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by rw [h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have hm : t ^ b * 2 ≤ t ^ b * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : t ^ (b + 1) = t ^ b * t := pow_succ t b
    linarith
  have hp : (t ^ (b + 30)) ^ 10 ≤ J := by
    rw [← pow_mul, Nat.mul_comm]; exact h.facBd.hPowLeJ_3
  have hx : t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) := xLePow_44 (by positivity) hp
  have hJA : (0 : ℝ) < J := by linarith [h.facBd.hJBound]
  refine ⟨hPowEqLeTrans_33, (pow_le_pow_right₀ ht1Aux hb).trans hl1Aux, ?_, hx, ?_⟩
  · have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 := mul_le_mul_of_nonneg_right hl2Aux (by positivity)
    have e : t ^ (b + 1) * t ^ 29 = t ^ (b + 30) := by ring
    linarith
  · have hle : J ≤ Real.exp t :=
      calc J = Real.exp (Real.log J) := (Real.exp_log hJA).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 h.facBd.logBd7
    rw [Real.exp_neg]
    exact inv_anti₀ hJA hle
end Arithmetic.E.UFRep
end
end
/- P.M38696 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits Arithmetic.E.InlH Arithmetic.E.ValMvP
private theorem arithmeticAllDegreesForm_14 {σ : Type} [Fintype σ] (Z : σ → sm16) : saMvP Z Z 0 := by
  simp [saMvP, ResGeo.eventProb]
private theorem locAux_34 {σ τ : Type} [Fintype σ] (φ : (σ → ℤ) → τ → ℤ) (Z : σ → sm16)
    (hZImpl : ∀ α, ResGeo.Loc (Z α)) (β : τ) : ResGeo.Loc (eNNRealId φ Z β) :=
  (ResGeo.Loc.prodSubms hZImpl).comp fun v => φ v β
theorem varArithHComp : HeightTransferCond_6 := by
  intro varArith A q σ _ Z pt hZImpl
  obtain ⟨-, -, -, -, hzAux_2, -, -, -, -, hHComp_2, hComp, -, -, -, -, -, -, -, -, -, -, -, -, liftCond_216, dvdTrans_2,
    -, -, -, -, -⟩ := varArith.var
  refine ⟨⟨1, ?_, by simp⟩, ?_, ?_, ?_⟩
  · exact arithmeticAllDegreesForm_14 Z
  · rintro φ p δ p' δ' ⟨g, hg, hd⟩ hp hδ
    exact ⟨g, le_trans hg hp, hd.trans hδ⟩
  · rintro φ φ' p δ p' δ' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
    refine ⟨g * g', ?_, ?_⟩
    · have h1 : saMvP (submodAux_21 g (submodAux_21 g' Z)) (submodAux_21 g (eNNRealId φ' Z)) p' :=
        hHComp_2 _ _ _ g (fun α => (hZImpl α).locA g') (locAux_34 φ' Z hZImpl) hg'
      have h2 : saMvP (eNNRealId φ' (submodAux_21 g Z)) (eNNRealId φ' (eNNRealId φ Z)) p :=
        hzAux_2 (submodAux_21 g Z) (eNNRealId φ Z) p hg fun β v => φ' v β
      rw [hComp, add_comm]
      exact dvdTrans_2 _ _ _ _ _ h1 h2
    · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
            rw [mul_smul]; exact dist_triangle _ _ _
        _ = dist (g' • pt) pt + dist (g • pt) pt := by rw [dist_smul]
        _ ≤ δ + δ' := by linarith
  · rintro φ p δ pt' ⟨g, hg, hd⟩
    refine ⟨g, hg, ?_⟩
    calc dist (g • pt') pt' ≤ dist (g • pt') (g • pt) + (dist (g • pt) pt + dist pt pt') :=
          (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
      _ = dist pt' pt + (dist (g • pt) pt + dist pt pt') := by rw [dist_smul]
      _ ≤ δ + 2 * dist pt pt' := by rw [dist_comm pt' pt]; linarith
end Arithmetic.E.UFRep
end
end
/- P.M62913 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.MassSqrtSqTheory
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory
theorem powEqRange_2 {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') (t : ℤ × ℤ) (ht : F.E.saMvP (atTopElim t)) :
    radius (F.fiber t).negShift ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.E.sumR), FMS.rank (F.E.sections (e + 1)) -
        (2 * F.E.sumR + 1) * ∑ v, (F.E.z v).mom1 - F.E.sumR * (F.E.sumR + 1) * A.M.mass -
        (∑ v, (F.E.z v).mom1) ^ 2 := by
  have a := BinFm.Data.rangeEqSum F.E.toData ht.1
  have b := BinFm.Data.sum3 F.E.toData ht.1
  rw [BinFm.Data.stepVarEq F.E.toData ht] at a b
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  rw [L2F.pow3 hm, Datum.fiber]
  rw [b]
  linarith
theorem hsDistNonneg (oneInfty2 : SubmodCond_14) : SubmodCond_18 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have n1 : 0 ≤ radius (F.fiber s).negShift := dist_nonneg
  have n2A : 0 ≤ radius (F.fiber s').negShift := dist_nonneg
  rw [← Real.sqrt_sq n1, ← Real.sqrt_sq n2A, powEqRange_2 F s (oneInfty2 F s hs), powEqRange_2 F s' (oneInfty2 F s' hs')]
theorem arithmeticFilter_5 : SubmodCondCond_13 := fun _ _ _ oneInfty2 => hsDistNonneg oneInfty2
end Arithmetic.E.PminBigOperatorsTheory.WinWt.MassSqrtSqTheory
end
end
/- P.M82805 -/
section
open scoped NNReal BigOperators
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.CastNonnegBigOperatorsTheory
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory
theorem arithmeticCond_56 : ArithCond_112 := by
  intro _hV isAffineOpen_4 fibreAux_2 hF
  obtain ⟨-, -, -, -, onePtD, -, hunitAux_4, -, corollariesAux_535⟩ := hF
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ hD hs htsAux
  obtain ⟨hk0Aux, zeroLeCardDistinct⟩ := hk
  have ht0Aux : (0 : ℝ) ≤ t := by
    have h1 := hB.hPowBd14.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  exact HtsPminTheory.sEval F S b C J t t a e p m s hN hB ht0Aux le_rfl ha hk0Aux zeroLeCardDistinct hH hρ hD htsAux
    (corollariesAux_535 n S.κ _ _ S.hValueNonneg_3 hI).2
    (onePtD F S s hy hs).2.2.2
    (fun T hT hp => (hunitAux_4 F S s a e p m T hn hαγ hL hy hR hI hk0Aux hp hs hT).1)
end Arithmetic.E.PminBigOperatorsTheory.WinWt.CastNonnegBigOperatorsTheory
end
/- P.M78643 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.UFRep
open APF RMA
private theorem negAddRevEq_2 {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box (u.negShift) (v.negShift)) = ((APF.RMA.box (u) (v))).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
private theorem powBoundAux_301 {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1) (mvPA : 0 ≤ k)
    (δ0 : 0 ≤ δ) (hv2Aux : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have mul8 : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs mvPA
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have finsuppStrictBd : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg mvPA e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have castHomEq : k * e ≤ k := mul_le_of_le_one_right mvPA e1
  have he2Impl : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have hOneLeMul_7 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]
theorem hdistLog : DepCondHeightTransferCond := by
  intro varArith A d C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp hJA hδ hdist hb hX hY
  show (k : ℝ) * ValMvP.poly2 d q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * cPair (L2F.ofLatEl T).negShift x.negShift + (k : ℝ) ^ 2 / 2 + δ * (2 * radius x.negShift + k))
  have hX' : -ValMvP.logAux_2 d q Λ ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))) ≤ X := hX
  have hY' : ValMvP.logAux_2 d q Λ x ≤ Y := hY
  have hLogEqHdist : Real.log q * dist p Λ ≤ J * (radius x.negShift + δ) := hdist
  have hb' : Real.log q * (A.pl q).b x Λ + J * radius x.negShift ^ 2 - δ * J * radius x.negShift ≤ Real.log q * (A.pl q).b x p := by
    rw [← matEqPow]; exact hb
  have hI : A.IsFinGenerated ((k : ℝ≥0) • L2F.ofLatEl T) := (AGG.IsFinGenerated.adjTop hT).smul _
  have hIR : BinFm.IntStep ((k : ℝ≥0) • L2F.ofLatEl T) R :=
    ((Ultralimits.InfLeSupIsLat.ceilNonposOne T).smul k).mono (by simpa using hk)
  have t3A := varArith.exact.t3A A d q p hp
  have hind : ValMvP.logAux_2 d q p ((k : ℝ≥0) • L2F.ofLatEl T) = -((k : ℝ) * ValMvP.poly2 d q p T) := by
    rw [t3A.1 T (k : ℝ≥0), NNReal.coe_natCast]
  have prodMulDistribHprod : ValMvP.logAux_2 d q p ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))) ≤
      ValMvP.logAux_2 d q p x + ValMvP.logAux_2 d q p ((k : ℝ≥0) • L2F.ofLatEl T) + C * R * Real.log (2 * R) :=
    t3A.2 C x ((k : ℝ≥0) • L2F.ofLatEl T) R hB hR hx hI hxR hIR
  have hlip : |ValMvP.logAux_2 d q p ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))) - ValMvP.logAux_2 d q Λ ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T)))| ≤
      Real.log q * (radius ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))).negShift * dist p Λ) :=
    (varArith.exact.t2 A d q p Λ hp hΛ).2.1 _
  have hAbsLeEq := (abs_le.1 hlip).1
  have hxp : ValMvP.logAux_2 d q p x = ValMvP.logAux_2 d q Λ x + Real.log q * ((A.pl q).b x Λ - (A.pl q).b x p) := by
    unfold ValMvP.logAux_2; ring
  have e1 : radius (L2F.ofLatEl T).negShift ≤ 1 := by
    simpa using FromColsSubTh.rBd2 (Ultralimits.InfLeSupIsLat.ceilNonposOne (M := A.M) T)
  have hV : ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))).negShift = (APF.RMA.box (x.negShift) ((k : ℝ≥0) • (L2F.ofLatEl T).negShift)) := by
    rw [← negAddRevEq_2, L2F.eqNeSimpEq]
  have hv2Aux : radius ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))).negShift ^ 2 =
      radius x.negShift ^ 2 + (k : ℝ) ^ 2 * radius (L2F.ofLatEl T).negShift ^ 2 + 2 * ((k : ℝ) * cPair (L2F.ofLatEl T).negShift x.negShift) := by
    rw [hV, powEqMat, val3, matE2, matE x.negShift, NNReal.coe_natCast, mul_pow]
  have hcs : cPair (L2F.ofLatEl T).negShift x.negShift ≤ radius x.negShift * radius (L2F.ofLatEl T).negShift :=
    (le_abs_self _).trans ((matLeMul _ _).trans_eq (mul_comm _ _))
  set a := radius x.negShift
  set v := radius ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))).negShift
  set e := radius (L2F.ofLatEl T).negShift
  set s := cPair (L2F.ofLatEl T).negShift x.negShift
  have a0 : 0 ≤ a := valNN _
  have v0 : 0 ≤ v := valNN _
  have e0 : 0 ≤ e := valNN _
  have mvPA : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := powBoundAux_301 a0 v0 e0 e1 mvPA hδ hv2Aux (by rw [mul_comm]; exact hcs)
  have hMulLeMulOfNonnegLeftEq_17 := mul_le_mul_of_nonneg_left key hJA
  have hRangeNotMem := mul_le_mul_of_nonneg_left hLogEqHdist v0
  have hLamEq_2 : ValMvP.logAux_2 d q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have hVleImpl : -ValMvP.logAux_2 d q p ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))) ≤ X + v * (J * (a + δ)) := by linarith
  have argumentAux_22 : (k : ℝ) * ValMvP.poly2 d q p T ≤
      ValMvP.logAux_2 d q p x - ValMvP.logAux_2 d q p ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))) + C * R * Real.log (2 * R) := by linarith
  linarith
end Arithmetic.E.UFRep
end
end
/- P.M91134 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
theorem RangeInclusionDepDepData.depGtInr (hR : RangeInclusionDepDepData K dep τ) :
    SmLiftH (fun β : InrD dep => algMap K dep τ (β, false)) fun β => (Sum.inr (β, true) : toLexA K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.injectiveAux_2 h), fun β β' => ?_⟩
  show zModGtSub K dep β (rangeInc K τ (G.InrD.submatId β)) ≠ _
  exact hR.hDepNeInr β β' _
theorem RangeInclusionDepDepData.depEq_29 (hR : RangeInclusionDepDepData K dep τ) (ω : ι → ℝ≥0) (β : InrD dep)
    (h : ω (G.InrD.submatId β) = τ (G.InrD.submatId β)) :
    (fun j => (aevalEqCoeff K dep τ + depAux_19 K dep τ ω) (algMap K dep τ (β, false), j)) =
      fun j => (aevalEqCoeff K dep τ + depAux_19 K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : depAux_19 K dep τ ω (algMap K dep τ (β, false), j) = 0 := (hR.hDepEq ω).1 (β, false) j
  show aevalEqCoeff K dep τ (algMap K dep τ (β, false), j) + depAux_19 K dep τ ω (algMap K dep τ (β, false), j) =
    0 + polyMvP K dep τ ω ((β, true), j)
  rw [h₁, hR.hDepEqTop β j]
  simp [polyMvP, h]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem depLeTrans : DepCondCond_8 := by
  intro _ liouvilleAux liouvilleAux_2 liouvilleAux_44 liouvilleAux_3 liouvilleAux_73
  intro A d n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := liouvilleAux K dep τ hK hS
  have L := liouvilleAux_2 K hK (toLexA K dep)
  have h2 : 1 + 1 ≤ K.Q ^ 60 := le_trans (by norm_num) (le_trans hK.hLe_4 (Nat.le_self_pow (by norm_num) _))
  have h6Aux : 3 + 3 ≤ K.Q ^ 59 := le_trans (by norm_num) (le_trans hK.hLe_4 (Nat.le_self_pow (by norm_num) _))
  have subringAux_507 : K.ssrMvP R.Z (aevalEqCoeff K dep τ + depAux_19 K dep τ ω) ((APF.RMA.box (R.y₀) (R.Θ ω))) (K.erA 60 + K.erA 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ _ R.depAux_9 (R.depAux_16 ω) h2
  have coeffIffRange := L.mv _ _ _ _ _ _ g R.hElimGt.1 subringAux_507
  have sm2 := L.off _ (eNNRealId (dep11 K dep τ z) R.Z) _ _ _ 99 _ hoff coeffIffRange
  have algebraMapEqSingle : K.ssrMvP R.Z (aevalEqCoeff K dep τ + depAux_19 K dep τ ω) (g • ((APF.RMA.box (R.y₀) (R.Θ ω)))) (K.erA 60 + K.erA 60 + 1) 99 (1 + 1 + 1) := by
    refine (liouvilleAux_73 K (fun β : InrD dep => algMap K dep τ (β, false)) (fun β => (Sum.inr (β, true) : toLexA K dep))
      (fun β => z (G.InrD.submatId β)) R.Z _ _ _ 99 _ hR.depGtInr fun β => ?_).1 sm2
    by_cases h : ω (G.InrD.submatId β) = τ (G.InrD.submatId β)
    · refine Or.inr fun l => le_of_eq ?_
      exact congrArg (fun f => subMemL f l) (hR.depEq_29 ω β h)
    · exact Or.inl (hz _ h)
  have evalEqZero_3 := (liouvilleAux_44 K hK R.Z R.Z (logLeRk2 K dep) g R.hElimGt (fun α => (hR.size α).2) hR.card.1).2.1
  have hd := (liouvilleAux_3 K hK R.Z _ _ _ _ _ _ 99 100 _ _ evalEqZero_3 algebraMapEqSingle subringAux_507 (by norm_num) (by norm_num) h6Aux)
  have one_le := hK.oneBound_7 (i := 60) (by norm_num)
  have hDistBound_9 : dist (g • ((APF.RMA.box (R.y₀) (R.Θ ω)))) ((APF.RMA.box (R.y₀) (R.Θ ω))) ≤ 7 * K.erA 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.sub19 q m ω) (R.sub19 q m ω) ≤ m * (7 * K.erA 60) := by
    unfold DepSmDep.sub19
    rw [← (A.placeEq q g ((m : ℝ≥0) • ((APF.RMA.box (R.y₀) (R.Θ ω)))) 0 L2Pt.o).1]
    refine ((A.pl q).distBd26 _ _).trans ?_
    rw [GsGeo.sgAbsEq, ← GsGeo.arLeftMat, RMA.distE, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left hDistBound_9 (Nat.cast_nonneg m)
  have diffExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hLogLeL : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (sub_le_self _ hK.logDetEqMax.1)
  have hfin : K.L * (7 * K.erA 60) ≤ K.erA 10 * K.J := by
    have e₁ := hK.mulBoundAux_6 (i := 10) (j := 73) (by norm_num)
    have e₂ := hK.valPos4 73
    have e₃ := RealDep.LamLowDepData.mulEqAdd_2 (K := K) 60
    have hJA := hK.valuePos_3
    calc K.L * (7 * K.erA 60) = 7 * (K.erA 73 * K.J) := by rw [← e₃]; ring
      _ ≤ 100 * K.erA 73 * K.J := by nlinarith
      _ ≤ K.erA 10 * K.J := mul_le_mul_of_nonneg_right e₁ hJA.le
  calc Real.log (q : ℕ) * dist (g • R.sub19 q m ω) (R.sub19 q m ω)
      ≤ Real.log (q : ℕ) * (m * (7 * K.erA 60)) := mul_le_mul_of_nonneg_left hν diffExp
    _ = (m * Real.log (q : ℕ)) * (7 * K.erA 60) := by ring
    _ ≤ K.L * (7 * K.erA 60) := mul_le_mul_of_nonneg_right hLogLeL (by linarith)
    _ ≤ K.erA 10 * K.J := hfin
end Arithmetic.E.UFRep
end
end
/- P.M75932 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
private theorem addBd39 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    RLat.rkDist (a ⊔ a') (b ⊔ b') ≤ RLat.rkDist a b + RLat.rkDist a' b' := by
  have right := RLat.relLeAddLe2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [RLat.relBd4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), RLat.relLeAddLe2 a b a']
private theorem addBd31 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    RLat.rkDist (a ⊓ a') (b ⊓ b') ≤ RLat.rkDist a b + RLat.rkDist a' b' := by
  have right := RLat.relLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [RLat.relBd4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), RLat.relLeAddLe a b a']
private theorem powBoundAux_309 {A : AGG} {d : ArakDeg A} {n : ℕ} {K : RealDep d n} (hK : K.LamLowDepData) {c c' : ℕ}
    (hcc : c + c' ≤ K.Q ^ 9) : 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hMaxEqLeMaxLeft : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.valuePos_12
  have hμ := hK.valueNonneg_10
  have hq := hK.powBd2 60
  have h9Aux := hK.powLeF (i := 9) (j := 20) (by norm_num)
  have hLeIffValLeVal := (hK.powBd2 9).le
  have e1 : K.S.η * K.μ ≤ K.μ / (K.Q : ℝ) ^ 60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right hK.tr.2 hμ
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 (hK.lamBinEntropy_2.2.2.trans e1)
  have e3A : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    calc 2 * (((c : ℝ) + c') * K.D₀) = (2 * ((c : ℝ) + c')) * K.D₀ := by ring
      _ ≤ (K.Q : ℝ) ^ 20 * K.D₀ := mul_le_mul_of_nonneg_right (by linarith) hD.le
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right e3A hq.le).trans e2
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem varArithDep_9 : DepCondCond_19 := by
  intro varArith A d n ι _ _ K dep τ a hK _ T T' U U' ϱ real38 c c' hT
  obtain ⟨-, -, -, -, -, -, -, mono, both, -, -, -, hMonoBoth, -⟩ := varArith.leAddRightGood
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := varArith.steps
  obtain ⟨hTMembership_2, natDegreeLeIffCoeffEqZeroCoeffEq, addMembership⟩ := hT
  have hD := hK.valuePos_12
  have hμ := hK.valueNonneg_10
  refine ⟨fun hLamBd3 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    refine ⟨hTMembership_2, natDegreeLeIffCoeffEqZeroCoeffEq.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      mono K.S _ _ _ _ addMembership (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans hLamBd3⟩⟩
  obtain ⟨hHTAux_2, hHTAux_3, hHTAux⟩ := hT'
  obtain ⟨-, hi, hsup, hinf⟩ := hI A d T T' hTMembership_2 hHTAux_2
  have hsum : ∀ s : Finset Nat.Primes, ∑ P ∈ s, A.locJoinDefect P T T' * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * K.D₀ := by
    intro s
    have le := (APF.AddNeTopLeAdd.summGtLog3 d hTMembership_2 hHTAux_2).sum_le_tsum s
      fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold BdH.primesLog_3 at hi
    calc ∑ P ∈ s, A.locJoinDefect P T T' * Real.log (P : ℕ) = ∑ P ∈ s, Real.log (P : ℕ) * A.locJoinDefect P T T' :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ 4 - d.deg T - d.deg T' := le.trans hi
      _ ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have idealMvPowerSeries_4 := hMonoBoth K.S (fun P => A.locJoinDefect P T T') (((c : ℝ) + c') * K.D₀) (1 / (K.Q : ℝ) ^ 60)
    (fun _ => ENNReal.toReal_nonneg) (by have := hK.powBd2 60; positivity) hsum
  have hBothEq := both K.S _ _ _ _ (both K.S _ _ _ _ addMembership hHTAux) idealMvPowerSeries_4
  have hcountA := powBoundAux_309 hK hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast; linarith
  refine ⟨⟨AGG.smsSup hTMembership_2 hHTAux_2, ?_, mono K.S _ _ _ _ hBothEq count fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨AGG.smsInf hTMembership_2 hHTAux_2, ?_, mono K.S _ _ _ _ hBothEq count fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · have r := (hR A d P T T' hTMembership_2 hHTAux_2).1
    have s := addBd39 (A.red P T) (A.red P T') (U P E) (U' P E)
    linarith [RLat.relBd4 (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · have r := (hR A d P T T' hTMembership_2 hHTAux_2).2
    have s := addBd31 (A.red P T) (A.red P T') (U P E) (U' P E)
    linarith [RLat.relBd4 (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
end Arithmetic.E.UFRep
end
end
/- P.M40324 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
theorem matrixLeAffineHeight (varArith : VarRepInlCondLiouvilleData) (hR : DepCond_3) (hG : DepCond_5) (arithmeticCond_166 : ArithCond_7) (saturatedFam : SubgroupEquivCardCond_2)
    (hD : FamDistCond) {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ) (hK : K.Std) (hS : DepTauDep K dep τ)
    (s t : InrD dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.IsFinGenerated y ∧ K.SmSmH2 y ∧ K.ssrMvP a.F (G.wt dep s t) y (K.erA 60) 100 1 ∧
      d.D y ≤ K.affHt a.wittVec4 (G.wt dep s t) + K.erA 60 * K.lam * K.J ∧ radius y.negShift ≤ K.Q * K.lam ∧
      logAux_2 d a.q a.Λ y ≤ 2 * K.erA 9 * K.lam * K.J := by
  have hN := hK.num
  have injectiveAlgebraMap_25 := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).depAux_13 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.starPos]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.powLeF (by norm_num)
  obtain ⟨y, hFilterGt, hrp, affineHeightFinsupp⟩ := hK.gMemPow a.F a.wittVec4 (G.wt dep s t)
    (fun α => ⟨(a.size α).1, varArith.var.2.1 a.F a.wittVec4 0 a.hElimGt α⟩) injectiveAlgebraMap_25.card.2.2 hsum
  have hfam : FamA K.S a.F (10 * K.π) 0 :=
    (saturatedFam K hN a.F a.F a.wittVec4 1 a.hElimGt (fun α => (a.size α).2) injectiveAlgebraMap_25.card.2.2).2.1
  have sqrtLog_7 := (hD K hN a.F (G.wt dep s t) (G.wt dep s t) y y (K.erA 60) (K.erA 60) 100 100 1 1 hfam hrp hrp
    (by norm_num) (by norm_num) (le_trans (by norm_num) (hN.powBoundAux_13 (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have hrpImpl : K.ssrMvP a.F (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.erA 50) 10 (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (arithmeticCond_166 K hN (mat2 dep)).mono a.F _ y _ _ _ _ _ _ hrp (hN.powLeLeOneInvPosLe (by norm_num)) (by norm_num)
      (hN.oneLePow 10)
  have hSphereMem := a.mvP4 1 s t y one_pos hst hrpImpl
  simp only [Nat.cast_one, one_mul] at hSphereMem
  have relIndexAux_2 : K.erA 60 ≤ K.lam := (hN.powLeLeOneInvPosLe (Nat.zero_le 60)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hlam : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.leTransOnePosLe, hN.lamStrictBd]
  have hLamEq_23 : K.erA 60 * K.lam * K.J ≤ K.erA 9 * K.lam * K.J :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hN.powLeLeOneInvPosLe (by norm_num)) hN.lamStrictBd.le) hN.valuePos_3.le
  refine ⟨y, hrp.1.1, hFilterGt, hrp, affineHeightFinsupp, ?_, ?_⟩
  · have := (abs_le.1 sqrtLog_7).2
    linarith
  · unfold logAux_2
    linarith
theorem hKDep : DepCondCond_20 := by
  intro varArith hR hG arithmeticCond_166 saturatedFam hD hyAux_3 hT A d n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : InrD dep → ℝ≥0, ∃ y : A.M.F, A.IsFinGenerated y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.SmSmH2 y ∧ K.ssrMvP a.F (G.wt dep s t) y (K.erA 60) 100 1 ∧
      d.D y ≤ K.affHt a.wittVec4 (G.wt dep s t) + K.erA 60 * K.lam * K.J ∧ radius y.negShift ≤ K.Q * K.lam ∧
      logAux_2 d a.q a.Λ y ≤ 2 * K.erA 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := matrixLeAffineHeight varArith hR hG arithmeticCond_166 saturatedFam hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (hyAux_3 K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : InrD dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧ (l : ℝ) ≤ b * K.sig + 2 * K.erA 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.erA 4 * K.J) ≤ poly2 d a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.oneBound_7 (i := 4) (by norm_num)
      linarith
  choose subMemL hDep subMembership_52 subMembership_53 using hl
  exact ⟨⟨x, subMemL, hxf, hxr, fun s t b => ⟨hDep s t b, subMembership_52 s t b⟩, subMembership_53⟩⟩
end Arithmetic.E.UFRep
end
end
/- P.M32769 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem varArithDep_7 : DepCondCond_12 := by
  intro varArith submodCondFilter residueEqZero A d n ι _ _ K dep τ a hK _ w x b hx sqrtLog_7 hD
  have ExpSpanBoundCond := submodCondFilter K hK
  have matrixAux_72 := residueEqZero K hK (mat2 dep)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, primesCond_5, hComp⟩ := varArith.cardBd
  obtain ⟨hLe, hL2, hAbsPosEq, hLinearCombinationEq_3⟩ := hK.mulBoundAux_13
  set L : ℕ := ⌈K.erA 4⌉₊
  have hx1 : K.SubmodCond_8 1 x := hx.1
  obtain ⟨hfin, hlab, hDx⟩ := hx1
  obtain ⟨hrf, hrlImpl, hRangeEq_4, hrn, -, c, hc1, hc2Aux, hCutEqMin⟩ :=
    varArith.exact.ltOfLeOfNeSubAddCancel A d a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.intE hfin hlab hAbsPosEq
  set r := Ultralimits.AMAlg.sumSm2 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have hr2Aux : K.SubmodCond_8 2 r := by
    unfold RealDep.SubmodCond_8
    refine ⟨hrf, hrlImpl.mono (by omega), ?_⟩
    have h0 := hK.valuePos_12
    push_cast at hDx ⊢
    linarith
  have hMulLeQ_2 : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (hK.hLe_4.trans (Nat.le_self_pow (by norm_num) _))
  have separableAux_20 : K.SubmodSubmodCondCond r := ExpSpanBoundCond.mid 2 r hr2Aux hMulLeQ_2
  have hMatrixEq_47 := matrixAux_72.levelAux a.F w x (K.erA 60) 100 1 hx
  have computableAux_145 := hComp K.S a.F x (K.erA 60) ((100 : ℕ) * K.π) ((1 : ℕ) * K.μ) (AMAlg.maxMin9 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0))
    (AMAlg.maxMin8 _ _) (AMAlg.lipschitzMaxMin _ _) hMatrixEq_47
  have hπ := hK.arithmeticOrder.1
  have hμ := hK.valueNonneg_10
  have hAevalNeZero_4 := hK.oneLeLam 10
  have hPowEq_198 : UnivFilterH.NatDegreeBddDegreeCond_2 K.S a.F r (K.erA 60) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    primesCond_5 K.S a.F r _ _ _ _ _ _ computableAux_145 le_rfl (by push_cast; linarith) (by push_cast; nlinarith)
  have htop := a.top r (K.erA 60) separableAux_20 (hK.valPos4 60).le hPowEq_198
  have hJA := hK.valuePos_3
  have hlam := hK.lamBound_3
  have hLamEqDivEqMulInv : 0 ≤ K.lam * K.J := by positivity
  have intermediateFieldIndepConditionMap : (K.Q : ℝ) * K.erA 10 = K.erA 9 := hK.addEq_58 9
  have hPowEqPowEq_3 : (K.Q : ℝ) ^ 11 * K.erA 60 = K.erA 49 := hK.powEq_4 (a := 11) (i := 49) (j := 60) rfl
  have e8 : K.erA 4 * K.erA 4 = K.erA 8 * K.lam := RealDep.LamLowDepData.mulEqLam (K := K) 4 4
  have addLePow_15 := hK.mulBoundAux_6 (i := 9) (j := 40) (by norm_num)
  have hMulBoundEq_5 := hK.mulBoundAux_6 (i := 9) (j := 49) (by norm_num)
  have modelAux_5 := hK.mulBoundAux_6 (i := 8) (j := 9) (by norm_num)
  have primrecGtPair := hK.valPos4 4
  have hLowerE := hK.valPos4 10
  have hValuePosEq_3 := hK.valPos4 40
  have t1 : K.erA 10 * K.J * radius r.negShift ≤ K.erA 9 * (K.lam * K.J) := by
    calc K.erA 10 * K.J * radius r.negShift ≤ K.erA 10 * K.J * (K.Q * K.lam) :=
          mul_le_mul_of_nonneg_left (hrn.trans sqrtLog_7) (by positivity)
      _ = (K.Q * K.erA 10) * (K.lam * K.J) := by ring
      _ = K.erA 9 * (K.lam * K.J) := by rw [intermediateFieldIndepConditionMap]
  have t2 : (K.Q : ℝ) ^ 11 * K.lam * K.J * K.erA 60 = K.erA 49 * (K.lam * K.J) := by
    rw [← hPowEqPowEq_3]; ring
  have t3A : K.erA 40 * K.J ≤ K.erA 40 * (K.lam * K.J) := by
    have := mul_le_mul_of_nonneg_left hlam (mul_nonneg hValuePosEq_3.le hJA.le)
    nlinarith
  have univPiFinset : K.erA 49 * (K.lam * K.J) + K.erA 40 * (K.lam * K.J) ≤ K.erA 9 * (K.lam * K.J) :=
    by nlinarith
  have ltOfLeOfNeSubAddCancel : 4 * (K.erA 9 * (K.lam * K.J)) ≤ K.erA 8 * (K.lam * K.J) := by nlinarith
  have hAddLePow : -logAux_2 d a.q a.Λ r + logAux_2 d a.q a.Λ x ≤ K.erA 8 * (K.lam * K.J) := by
    have hD' : logAux_2 d a.q a.Λ x ≤ 2 * (K.erA 9 * (K.lam * K.J)) := by linarith
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 : (⌊b⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc1
    linarith [Int.lt_floor_add_one b]
  · have h1 : (c : ℝ) ≤ (⌊b⌋ : ℝ) + (L : ℝ) := by exact_mod_cast hc2Aux
    linarith [Int.floor_le b]
  · by_contra hlt
    push_neg at hlt
    have hHComp : (0 : ℝ) < L := by exact_mod_cast hAbsPosEq
    have h1 : (L : ℝ) * poly2 d a.q a.Λ (x.step c) < (L : ℝ) * (-(K.erA 4 * K.J)) := mul_lt_mul_of_pos_left hlt hHComp
    have h2 : (L : ℝ) * (-(K.erA 4 * K.J)) ≤ K.erA 4 * (-(K.erA 4 * K.J)) :=
      mul_le_mul_of_nonpos_right hLe (by nlinarith)
    have h3 : K.erA 4 * (-(K.erA 4 * K.J)) = -(K.erA 8 * (K.lam * K.J)) := by
      rw [show K.erA 4 * (-(K.erA 4 * K.J)) = -((K.erA 4 * K.erA 4) * K.J) by ring, e8]; ring
    linarith
end Arithmetic.E.UFRep
end
end
/- P.M54239 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
private theorem sumBound_106 {α : Type} (f : α → ℕ) : ∀ {l : List α} {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | [], _, h => absurd h (by simp)
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · rw [List.map_cons, List.sum_cons]
      exact (sumBound_106 f h).trans (Nat.le_add_left _ _)
private theorem sumGt_18 {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (primesCond_5 : PrimesCond) (hAnd : PrimesCond_2)
    (frobFp : PrimesLogCond_6) {α : Type} (sz : α → ℕ) (c : ℝ) (r : α → Nat.Primes → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.EvalGtNcard (sz x * c) (r x)) → S.EvalGtNcard ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P
  | [], _ => primesCond_5 S 0 _ (fun _ => True) _ (frobFp S _ fun _ _ => trivial) (by simp)
      (fun _ _ _ x hx => absurd hx (by simp))
  | x :: l, h => by
    refine primesCond_5 S _ _ _ _ (hAnd S _ _ _ _ (h x (List.mem_cons.2 (Or.inl rfl)))
      (sumGt_18 S primesCond_5 hAnd frobFp sz c r l fun y hy => h y (List.mem_cons.2 (Or.inr hy))))
      (le_of_eq (by simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring)) ?_
    intro P _ hP y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hP.1, hP.2 y hy]
theorem varHouse : DepLiouville := by
  intro varArith depCond_8 evalEqZero_3 liouvilleAux_8 liouvilleAux_7 A d n ι _ _ K dep τ a hK hS V 𝒲 M ep3 hsum hM hLamBound_6
  obtain ⟨-, -, -, -, -, -, -, primesCond_5, hAnd, -, hEx, frobFp, -, hTypeAux_11, -⟩ := varArith.leAddRightGood
  have hμ : 0 ≤ K.μ := hK.valueNonneg_10
  have injectiveWord : ∀ x ∈ 𝒲, K.S.EvalGtNcard (saMvP2 x * (4 * K.μ)) fun P => P ≠ a.q ∧
      ∀ E, ZMod2 ((P : ℕ) ^ n) a.F E (90 * K.π) →
        RLat.rkDist (A.red P (x.eval V.val)) (x.eval fun i => a.specialisesElim i.y i.s i.t (i.β * K.sig) P E) ≤
          saMvP2 x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : saMvP2 x ≤ K.Q := (sumBound_106 saMvP2 hx).trans hsum
    have h9Aux : 100 * K.Q ^ 1 ≤ K.Q ^ 9 := hK.powBoundAux_13 (by norm_num)
    have htLeRk : saMvP2 x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at h9Aux; omega
    have hTSubsetIcc := (liouvilleAux_8 a hK hS).1 V.val (fun i => a.specialisesElim i.y i.s i.t (i.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3 x
      (sm6.ForAllA.mono (fun i hi => ((liouvilleAux_7 a hK hS V).2 i hi).2) (ep3 x hx)) htLeRk
    exact primesCond_5 K.S _ _ _ _ hTSubsetIcc.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have hallAux := sumGt_18 K.S primesCond_5 hAnd frobFp saMvP2 (4 * K.μ) _ 𝒲 injectiveWord
  have hdvd := hTypeAux_11 K.S M (K.Q * K.J) hM hLamBound_6
  have hNeA : K.S.EvalGtNcard 1 fun P => P ≠ a.q :=
    ⟨{a.q}, by simp, fun P _ hP => by simpa using hP⟩
  have hfam := (evalEqZero_3 K hK a.F a.F a.wittVec4 1 a.hElimGt (fun α => (a.size α).2) (depCond_8 K dep τ hK hS).card.2.2).1
  obtain ⟨P, hPW, ⟨⟨hMemCons, hPowBound_76⟩, realAux_31⟩, E, hE⟩ :=
    hEx K.S _ _ (hAnd K.S _ _ _ _ (hAnd K.S _ _ _ _ (hAnd K.S _ _ _ _ hallAux hdvd) hNeA) hfam) (hK.xLtCard (by
      have h1 : ((𝒲.map saMvP2).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (by linarith)
      have h2 : (K.Q : ℝ) * K.J ≤ K.μ := by
        have := mul_le_mul_of_nonneg_right (hK.relLe (i := 1) (j := 20) (by norm_num)) hK.valuePos_3.le
        rw [pow_one] at this
        exact this.trans hK.powBoundAux_83
      have h3 : 1 ≤ K.μ := hK.oneBound_22
      have h4 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.powLeF (by norm_num)
      rw [pow_one] at h4
      have h5 : (4 * (K.Q : ℝ) + 3) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
        mul_le_mul_of_nonneg_right (by linarith [hK.leTransOnePosLe]) hμ
      linarith))
  refine ⟨P, hPW, realAux_31, hPowBound_76.1, E, hE.1, fun x hx => ?_⟩
  have hd := (hMemCons x hx).2 E ⟨hE.1, hE.2.trans (by linarith [hK.arithmeticOrder.1])⟩
  have hvAux : RLat.val (A.red P (x.eval V.val)) = RLat.val (x.eval V.val) := A.rank_red P _
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.powBd2 4) (hK.relLe (by norm_num))
  rw [← hvAux]
  refine (RLat.subBd _ _).trans (hd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  have : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  linarith
end Arithmetic.E.UFRep
end
end
/- P.M34396 -/
section
noncomputable section
namespace Arithmetic.E.UFRep
theorem powLeJ_4 {b : ℕ} {J t : ℝ} (hb : 20 ≤ b) (ht : 8 ≤ t)
    (hJA : t ^ (10 * (b + 30)) ≤ J) : 8 * t ^ 2 ≤ J := by
  have ht1Aux : (1 : ℝ) ≤ t := by linarith
  have h3 : t ^ 3 ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ ht1Aux (by omega)
  have h8Aux : 8 * t ^ 2 ≤ t * t ^ 2 := mul_le_mul_of_nonneg_right ht (sq_nonneg t)
  have e : t ^ 3 = t * t ^ 2 := by ring
  linarith
theorem powBoundAux_553 {Q : ℕ} {t : ℝ} (hQ : 100 ≤ Q) (ht : (Q : ℝ) ^ 200 ≤ t) :
    400 * (Q : ℝ) ^ 14 ≤ t ^ 3 := by
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ1Aux : (1 : ℝ) ≤ Q := by linarith
  have hsq : (100 : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hQ' 2
  have depCond_6 : 400 * (Q : ℝ) ^ 14 ≤ (Q : ℝ) ^ 2 * (Q : ℝ) ^ 14 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hPowEqPowAdd_2 : (Q : ℝ) ^ 2 * (Q : ℝ) ^ 14 = (Q : ℝ) ^ 16 := by ring
  have hPowEqPowLePowRight_10 : (Q : ℝ) ^ 16 ≤ (Q : ℝ) ^ 600 := pow_le_pow_right₀ hQ1Aux (by norm_num)
  have hPowEqPowMul_17 : (Q : ℝ) ^ 600 = ((Q : ℝ) ^ 200) ^ 3 := by rw [← pow_mul]
  have toIntegerAux : ((Q : ℝ) ^ 200) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by positivity) ht 3
  linarith
theorem depthSize_2 : ArithAllDegreesFormCond_19 := by
  intro _ n b C Q c₀ J t hB hQ hn ht
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ1Aux : (1 : ℝ) ≤ Q := by linarith
  have elimAux_170 : (Q : ℝ) ≤ t := by
    calc (Q : ℝ) = (Q : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ hQ1Aux (by norm_num)
      _ ≤ t := ht
  have hExpEq_15 : (8 : ℝ) ≤ t := by linarith
  have hJA : 8 * t ^ 2 ≤ J := powLeJ_4 hB.hBBd2 hExpEq_15 hB.hPowLeJ_3
  have hJ0Aux : (0 : ℝ) ≤ J := by linarith [hB.hJBound]
  have h12 : (100 : ℝ) ≤ (Q : ℝ) ^ 12 :=
    hQ'.trans (by simpa using pow_le_pow_right₀ hQ1Aux (show 1 ≤ 12 by norm_num))
  have h13 : (100 : ℝ) ≤ (Q : ℝ) ^ 13 :=
    hQ'.trans (by simpa using pow_le_pow_right₀ hQ1Aux (show 1 ≤ 13 by norm_num))
  have hValSubringEqMul : J / (Q : ℝ) ^ 12 ≤ J / 100 := div_le_div_of_nonneg_left hJ0Aux (by norm_num) h12
  have hMulEq_105 : J / (Q : ℝ) ^ 13 ≤ J / 100 := div_le_div_of_nonneg_left hJ0Aux (by norm_num) h13
  have hPowEq_959 : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
  have hPowEq_443 : 0 ≤ J / (Q : ℝ) ^ 13 := by positivity
  have hmul : (Q : ℝ) ^ 13 * (J / (Q : ℝ) ^ 13) = J := mul_div_cancel₀ _ (by positivity)
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [insertRange_5, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · have hi' : (i : ℝ) ≤ (Q : ℝ) ^ 13 + 1 := by exact_mod_cast (show i ≤ Q ^ 13 + 1 by omega)
      have hi0Aux : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hupAux : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hi' hPowEq_443
      have hlowAux : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := mul_nonneg hi0Aux hPowEq_443
      have e : ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) = J + J / (Q : ℝ) ^ 13 := by
        rw [add_mul, hmul, one_mul]
      have ht2Aux : 0 ≤ t ^ 2 := sq_nonneg t
      unfold insertRange_3
      constructor <;> linarith
  · have hc : (insertRange_5 J t Q).card ≤ Q ^ 13 + 3 := by
      unfold insertRange_5
      calc _ ≤ ((Finset.range (Q ^ 13 + 2)).image fun i : ℕ => insertRange_3 J t Q + i * (J / (Q : ℝ) ^ 13)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.range (Q ^ 13 + 2)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = Q ^ 13 + 3 := by rw [Finset.card_range]
    have hc' : ((insertRange_5 J t Q).card : ℝ) ≤ (Q : ℝ) ^ 13 + 3 := by exact_mod_cast hc
    have hn' : (n : ℝ) ≤ Q := by exact_mod_cast hn
    have hp1 : (1 : ℝ) ≤ (Q : ℝ) ^ 13 := le_trans (by norm_num) h13
    have h4 : (Q : ℝ) ^ 13 + 3 ≤ 4 * (Q : ℝ) ^ 13 := by linarith
    have hstepA : 100 * (n : ℝ) * (insertRange_5 J t Q).card ≤ 100 * (Q : ℝ) * (4 * (Q : ℝ) ^ 13) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hn' (by norm_num)) (hc'.trans h4) (Nat.cast_nonneg _)
        (by positivity)
    have e : 100 * (Q : ℝ) * (4 * (Q : ℝ) ^ 13) = 400 * (Q : ℝ) ^ 14 := by ring
    linarith [powBoundAux_553 hQ ht]
end Arithmetic.E.UFRep
end
end
/- P.M26004 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
theorem arithmeticEq_10 {F' : Type} [Field F'] (B : GsGeo F') (g : sgEquiv) {S : B.M.Sub Unit}
    (hS : (B.act.hom g).app Unit S = S) : B.actFil g (L2F.ofLatEl S) = L2F.ofLatEl S := by
  refine L2F.ext (funext fun c => ?_)
  rw [GsGeo.stepEqAct, L2F.stepEqBot2]
  split_ifs
  · simp
  · exact hS
  · simp
theorem powBoundAux_764 {A : AGG} {d : ArakDeg A} {n : ℕ} {K : RealDep d n} (hK : K.LamLowDepData) {α : Type}
    (x : sm6 α) (htLeRk : saMvP2 x ≤ K.Q) :
    (saMvP2 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
  have hsz' : (saMvP2 x : ℝ) ≤ K.Q := by exact_mod_cast htLeRk
  have e₁ : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (hK.powBd2 32) (hK.relLe (by norm_num))
  have hPowEqOneDivPos_2 : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 32 := one_div_pos.2 (hK.powBd2 32)
  have hPowEqOneDivPos : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 31 := one_div_pos.2 (hK.powBd2 31)
  have e₂ : (saMvP2 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
    calc (saMvP2 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (saMvP2 x : ℝ) * (2 / (K.Q : ℝ) ^ 32) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [show (2 : ℝ) / (K.Q : ℝ) ^ 32 = 1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 32 by ring]
          linarith
      _ ≤ (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_right hsz' (by positivity)
  have e₃ : (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) = 2 / (K.Q : ℝ) ^ 31 := hK.powEq_15 2 rfl
  have e₄ : 100 * (1 / (K.Q : ℝ) ^ 31) ≤ 1 / (K.Q : ℝ) ^ 30 := hK.powBoundAux_20 zero_le_one (by norm_num)
  have e₅ : (1 / (K.Q : ℝ) ^ 15) ^ 2 = 1 / (K.Q : ℝ) ^ 30 := by
    rw [div_pow, one_pow, ← pow_mul]
  have e₆ : (2 : ℝ) / (K.Q : ℝ) ^ 31 = 2 * (1 / (K.Q : ℝ) ^ 31) := by ring
  rw [e₅]
  linarith
theorem fixDep : DepCondCond_22 := by
  intro _ fix liouvilleAux_8 liouvilleAux_7 A d n ι _ _ K dep τ a hK hS V x hx htLeRk
  have hat : x.ForAllA fun i => a.submodAux_47 (V.val i) (V.coordPart i) (1 / (K.Q : ℝ) ^ 32) 3 :=
    sm6.ForAllA.mono (fun i hi => ((liouvilleAux_7 a hK hS V).2 i hi).1) hx
  have hc : saMvP2 x * (3 + 1) ≤ K.Q ^ 9 := by
    have h₁ := hK.powBoundAux_13 (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at h₁
    generalize K.Q ^ 9 = M at h₁ ⊢
    omega
  have hc' : ((saMvP2 x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨injectiveWord, hdegAux, B, hB, hDepGtE⟩ := (liouvilleAux_8 a hK hS).1 V.val V.coordPart _ _ x hat hc
  have hfix : a.SubgroupEquivLocCond fun P E => x.eval fun i => V.coordPart i P E :=
    (fix a).2 V.coordPart x fun i => (fix a).1 _ _ _ _
  refine ⟨injectiveWord, ?_, fun N => ⟨B, hB.trans (mul_le_mul_of_nonneg_right hc' hK.valueNonneg_10), fun P hP logHt8 E hE => ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right hc' hK.valuePos_12.le
    linarith
  obtain ⟨realAux_31, hd⟩ := hDepGtE P hP logHt8
  refine ⟨(N : ℝ≥0) • L2F.ofLatEl (x.eval fun i => V.coordPart i P E), fun h hh => ?_, ?_⟩
  · show (A.res P).actFil h _ = _
    rw [GsGeo.sgAbsEq, arithmeticEq_10 _ h (hfix P hP realAux_31 E hE.1 h hh)]
  · rw [AGG.resE, APF.RMA.distE, AGG.resEqRed2, NNReal.coe_natCast, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
    have key : dist (L2F.ofLatEl (A.red P (x.eval V.val))) (L2F.ofLatEl (x.eval fun i => V.coordPart i P E)) ^ 2 ≤
        (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
      rw [APF.L2F.InfEqLeftStep.dist19]
      exact (hd E hE).trans (powBoundAux_764 hK x htLeRk)
    have h₀ : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 15 := (one_div_pos.2 (hK.powBd2 15)).le
    have h₁ := dist_nonneg (x := L2F.ofLatEl (A.red P (x.eval V.val))) (y := L2F.ofLatEl (x.eval fun i => V.coordPart i P E))
    generalize (1 : ℝ) / (K.Q : ℝ) ^ 15 = r at key h₀ ⊢
    generalize dist (L2F.ofLatEl (A.red P (x.eval V.val))) (L2F.ofLatEl (x.eval fun i => V.coordPart i P E)) = δ at key h₁ ⊢
    nlinarith
end Arithmetic.E.UFRep
end
end
/- P.M92170 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E
open Arithmetic.G (InrD mat2)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
theorem finrankEqEqTopBot (z : ι → ℤ) (F : mat2 dep → sm16) :
    G.rkE dep z F = eNNRealId (topBot (fun β : InrD dep => (β, false)) (fun β => (β, true)) fun β => z (G.InrD.submatId β)) F := by
  funext x ω
  rcases x with ⟨β, _ | _⟩
  · simp [G.rkE, eNNRealId, topBot]
  · simp [G.rkE, eNNRealId, topBot]
theorem depGt_4 : SmLiftH (fun β : InrD dep => ((β, false) : mat2 dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
theorem subMembershipGt {n : ℕ} (s t : InrD dep → ℝ≥0) (ξ : ℝ≥0) (β : InrD dep) (hst : s β ≤ t β) (l : ℕ) :
    subMemL (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤ subMemL (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold subMemL
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt]
  split_ifs <;> (try simp_all) <;> exact mul_le_mul_of_nonneg_left hst ξ.2
theorem depMatrixDep : DepCondCond_11 := by
  intro _ coeUnitOfCoprime A d n K ι _ _ dep F z s t ξ y e i m hst
  rw [finrankEqEqTopBot]
  refine coeUnitOfCoprime K (fun β : InrD dep => ((β, false) : mat2 dep)) (fun β => (β, true)) (fun β => z (G.InrD.submatId β)) F _ y e i m
    depGt_4 fun β => ?_
  rcases hst β with h | h
  · exact Or.inr (subMembershipGt s t ξ β h)
  · exact Or.inl h
end Arithmetic.E.UFRep
end
end
