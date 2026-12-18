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

/- P.M67426 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
section
open scoped NNReal
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits APF.PPM APF.PPM.SideWindows
open Arithmetic.E.LeIffPrimes (srMem lePrimes PrimesResErr)
open APF.Ultralimits.BddDeg (cardLI)
/-- 借助单调性证明所需的ζ'存在。 -/
theorem existsLam_3 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}
    {η : ℝ} {Λ : Finset ℝ} {𝒥 : ResGeo.ExpSr W n η Λ} (h : LamCond_5 𝒥) (hη : 0 ≤ η)
    (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, ResGeo.window η l ⊆ PPM.windowRange p)
    (card : Λ.card * ResGeo.winMass η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, ResGeo.hiEnd η l ≤ lam) :
    ∃ (ζ' : BotCases W n) (ξ : SubmZModCarrier W n),
      PrNeZeroSide η Λ lam ζ' (limNe 𝒥) ∧ FibreTransport ζ' ξ (zetaA η Λ) lam := by
  obtain ⟨ζ', ξ, lam3, cont, opTgt⟩ := h ne sub lam hl
  refine ⟨ζ', ξ, ⟨lam3, cont.exact, fun E a hE =>
    le_of_sq_le_sq ((opTgt E a hE).trans ?_) (by positivity)⟩, cont⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
/-- 由subst推出FibreTransport。 -/
private theorem FibreTransport.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}
    {κ : ℝ} {lam : ℝ≥0} {ζ ζ' : BotCases W n} {ξ finIdx : SubmZModCarrier W n} (h : FibreTransport ζ ξ κ lam)
    (hζ : @ζ' = @ζ) (hξ : @finIdx = @ξ) : FibreTransport ζ' finIdx κ lam := by
  subst hζ hξ
  exact h
/-- 逐点验证所需的ζ存在。 -/
theorem primesRes_2 {A : AGG} {d : ArakDeg A} {n : ℕ} {J t : ℝ} {b C : ℕ} {θ : ℝ}
    (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t) (small : 3 * srMem t < 1 - θ)
    (range : t ^ b ≤ J) (hJA : 2 ≤ J)
    (matNeZero : Arithmetic.Reg.resLog d (fun p _ _ _ 𝒥 => LamCond_5 (p := p) 𝒥) n 10 2 b C J t) :
    ∃ (ζ ζ' : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n)
      (ξ : ∀ P : Nat.Primes, SubmZModCarrier (p := P) (A.res P) n),
      PrimesResErr d b C J t (cardLI θ (srMem t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        PrNeZeroSide (srMem t) (cardLI θ (srMem t) (t ^ b)) (lePrimes b t) (ζ' P) (ζ P) ∧
        FibreTransport (ζ' P) (ξ P) (zetaA (srMem t) (cardLI θ (srMem t) (t ^ b))) (lePrimes b t) := by
  set Λ := cardLI θ (srMem t) (t ^ b)
  obtain ⟨hη, existsCongr⟩ := Arithmetic.E.LeIffPrimes.valNonneg19 ht
  have hL : 0 < t ^ b := by positivity
  have hmem := BddDeg.memPosMem h0 h1 hη existsCongr hL
  have hpos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (hmem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := matNeZero Λ
    (fun l hl => ⟨(hmem l hl).1,
      le_trans (le_mul_of_one_le_right (hpos l hl).le (by linarith)) (hmem l hl).2⟩)
    (BddDeg.hlImMem h0 hη existsCongr hL)
  have hlowAux : 27 ≤ t ^ b :=
    le_trans (by norm_num)
      ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
  have hAddBound_17 : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  let StepH (P : Nat.Primes) : Prop := J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
  choose ζ' ξ hComapSubmEq_2 hcont using fun (P : Nat.Primes) (h : StepH P) =>
    existsLam_3 (hKN P h.1 h.2).2 hη.le (nonempIffNeEmptyEmpty h0 h1 hη existsCongr hL small)
      (lowSubset h0 h1 hη existsCongr hlowAux (hAddBound_17.trans h.1)) (cardBd21 h0 h1 hη existsCongr)
      (lam := lePrimes b t) fun l hl => (hmem l hl).2.trans Arithmetic.E.LeIffPrimes.logBd17
  refine ⟨fun P => if h : StepH P then limNe (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : StepH P then ζ' P h else fun _ _ => 0,
    fun P => if h : StepH P then ξ P h else fun _ _ _ => 0,
    ⟨ht, fun l hl => ⟨hpos l hl, (hmem l hl).2⟩,
      (BddDeg.cardBd16 h0 h1 hη existsCongr).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ⟨?_, ?_⟩⟩
  · rw [srMem, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (hComapSubmEq_2 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  · refine (hcont P ⟨h, h'⟩).congr ?_ ?_
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · funext A σ _ _
      exact dite_eq_left ⟨h, h'⟩
end Arithmetic.AllDegreesForm
end
section
open scoped NNReal
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits Arithmetic.E
open Arithmetic.E.LeIffPrimes (srMem lePrimes)
/-- 由线性关系推出W.t的上界。 -/
private theorem castNonnegLe {A : AGG} {d : ArakDeg A} {n : ℕ} (W : LeIffPrimes.PairUpper d n) :
    (20 : ℝ) ≤ W.t := by
  linarith [W.containsSpecialLinearLog.hPowBd14.2.1, Nat.cast_nonneg (α := ℝ) n]
/-- 由线性关系推出幂的上界。 -/
private theorem powBoundAux_865 {A : AGG} {d : ArakDeg A} {n : ℕ} (W : LeIffPrimes.PairUpper d n) {i : ℕ}
    (hi : i ≤ 500) : W.t ^ i ≤ W.J := by
  have hb := W.containsSpecialLinearLog.hBBd2
  exact (pow_le_pow_right₀ (by linarith [castNonnegLe W]) (by omega)).trans W.containsSpecialLinearLog.hPowLeJ_3
/-- 清分母后证明基数的上界。 -/
private theorem biUnionLePow {n : ℕ} {t J : ℝ} (ht : 0 < t) (hJA : 0 < J)
    (htJ : t ^ 3 ≤ J) {𝔖 : Finset ℝ} (hc : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3)
    (B : ℝ → Fin n → Finset Nat.Primes)
    (hB : ∀ z ∈ 𝔖, ∀ j, ((B z j).card : ℝ) ≤ 2 * t⁻¹ ^ 3 * BddDeg.idealNeZero J + 2 * J ^ 4) :
    ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤
      (BddDeg.idealNeZero J : ℝ) / 50 + J ^ 5 := by
  set bound : ℝ := 2 * t⁻¹ ^ 3 * BddDeg.idealNeZero J + 2 * J ^ 4 with hbound
  have hsum : (𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card ≤
      ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
  have hZModEq_12 : ((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ) : ℝ) ≤ 𝔖.card * n * bound := by
    push_cast
    calc ∑ z ∈ 𝔖, ∑ j : Fin n, ((B z j).card : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, bound :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => hB z hz j
      _ = 𝔖.card * n * bound := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hAlgOfSizeEq : t ^ 3 * t⁻¹ ^ 3 = 1 := by field_simp
  have hinv : (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ 1 / 100 := by
    calc (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ (t ^ 3 / 100) * t⁻¹ ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (t ^ 3 * t⁻¹ ^ 3) / 100 := by ring
      _ = 1 / 100 := by rw [hAlgOfSizeEq]
  have hprimes := mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg (α := ℝ) (BddDeg.idealNeZero J))
  have extAux_18 : (n : ℝ) * 𝔖.card * (2 * J ^ 4) ≤ J / 100 * (2 * J ^ 4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have isCM4 : 0 ≤ J ^ 5 := by positivity
  calc ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤ 𝔖.card * n * bound :=
        le_trans (by exact_mod_cast hsum) hZModEq_12
    _ = 2 * ((n : ℝ) * 𝔖.card * t⁻¹ ^ 3 * BddDeg.idealNeZero J) + (n : ℝ) * 𝔖.card * (2 * J ^ 4) := by
        rw [hbound]; ring
    _ ≤ (BddDeg.idealNeZero J : ℝ) / 50 + J ^ 5 := by linarith
/-- 由多项式不等式推出幂非负。 -/
private theorem powNonneg_12 {A : AGG} {d : ArakDeg A} {n : ℕ} (W : LeIffPrimes.PairUpper d n) :
    0 ≤ W.srCard2 ∧ W.srCard2 ≤ ((lePrimes W.b W.t : ℕ) : ℝ) ^ 2 * W.J / W.t ^ 17 := by
  have hB := W.containsSpecialLinearLog
  have hb := hB.hBBd2
  have hLog12 := castNonnegLe W
  have ht0Aux : 0 ≤ W.t := by linarith
  have ht1Aux : 1 ≤ W.t := by linarith
  have hc₀ : 0 ≤ W.c₀ := W.hA.nonneg
  have hALeL : W.srCard2 = 2 * W.t ^ 2 *
      (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
    unfold LeIffPrimes.PairUpper.srCard2
    ring
  rw [hALeL]
  refine ⟨by positivity, ?_⟩
  have hPowEqBy_210 : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
    calc 4 * W.t ^ 19 ≤ W.t * W.t ^ 19 := by nlinarith [pow_nonneg ht0Aux 19]
      _ = W.t ^ 20 := by ring
      _ ≤ W.t ^ W.b := pow_le_pow_right₀ ht1Aux (by omega)
  have hPowEqBy_185 : 8 * W.t ^ 31 ≤ W.J := by
    calc 8 * W.t ^ 31 ≤ W.t * W.t ^ 31 := by nlinarith [pow_nonneg ht0Aux 31]
      _ = W.t ^ 32 := by ring
      _ ≤ W.J := powBoundAux_865 W (by norm_num)
  exact LeIffPrimes.PairUpper.powBd206 W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ ht1Aux hPowEqBy_210
    (pow_nonneg ht0Aux _) hB.hPowLeJ_4 hPowEqBy_185 hc₀ hB.hPowBd14.2.2 LeIffPrimes.logBd17
/-- 分情形证明所需的S存在。 -/
theorem sizesEqSubringMembership (sizesAux_7 : PrimesCardCond_4) (isInt182 : LeIffPrimes.PrimesMonomial6) (sizes6 : LeIffPrimes.Primes3)
    (hZImpl : LeIffPrimes.SrMemSm) (hK : LeIffPrimes.SrMem)
    {A : AGG} {d : ArakDeg A} {n : ℕ} (W : LeIffPrimes.PairUpper d n) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) (hc : 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3) :
    ∃ S : PrimesPmin d n, PowSqLe S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ' ∧
      S.W ⊆ primeIntervalSet W.J ∧ S.κ' = PPM.zetaA (srMem W.t) W.Λ ∧ S.lam = (lePrimes W.b W.t : ℝ≥0) := by
  have hB := W.containsSpecialLinearLog
  have hb := hB.hBBd2
  have hLog12 := castNonnegLe W
  have ht0Aux : 0 ≤ W.t := by linarith
  have htposA : 0 < W.t := by linarith
  have hIdealEqBy : 0 < W.J := by linarith [hB.hJBound]
  have hJ1 : 1 ≤ W.J := by linarith [hB.hJBound]
  have hPowEqBy_246 : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) hLog12 4
    have := powBoundAux_865 W (i := 4) (by norm_num)
    norm_num at h4 ⊢
    linarith
  have hPowEqPowBound_30 : W.t ^ 2 ≤ 2 * W.J := by linarith [powBoundAux_865 W (i := 2) (by norm_num)]
  have hPowEqPowBound_22 : W.t ^ 3 ≤ W.J := powBoundAux_865 W (by norm_num)
  have hlift : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes),
      W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      A.IsFinGenerated y ∧ BinFm.IntStep y W.srMem7 ∧
        d.D y ≤ (1 + W.srMem2) * ((j : ℕ) + 1) * LeIffPrimes.zilberHeights W.t W.Λ * z + W.srCard2 ∧
        (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * BddDeg.idealNeZero W.J + 2 * W.J ^ 4 ∧
        ∀ P ∈ primeIntervalSet W.J, P ∉ B → ∃ E,
          ZModCond ((P : ℕ) ^ n) (fun _ : Unit => ResGeo.sm60 z 0) E (W.J⁻¹ ^ 4) ∧
            dist (A.reduceFil P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.srCard := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := isInt182 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := isInt182 W j (W.t ^ 2) le_rfl hPowEqPowBound_30
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B hyBAux using hlift
  set suppLeLog : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j
  have hUnivGtGood : (suppLeLog.card : ℝ) ≤ (BddDeg.idealNeZero W.J : ℝ) / 50 + W.J ^ 5 :=
    biUnionLePow htposA hIdealEqBy hPowEqPowBound_22 hc B fun z hz j => by
      obtain ⟨-, -, -, hcard, -⟩ := hyBAux z j (h𝔖 z hz)
      exact hcard
  obtain ⟨hcard, hIcoInclusion⟩ := sizesAux_7 W.J hPowEqBy_246 suppLeLog hUnivGtGood
  have hsub : primeIntervalSet W.J \ suppLeLog ⊆ primeIntervalSet W.J := Finset.sdiff_subset
  have hKW := hK W
  refine ⟨{
    c₀ := W.c₀
    hA := W.hA
    W := primeIntervalSet W.J \ suppLeLog
    pmin := ⌈W.J ^ 10⌉₊
    memOfValuationLeOne := 11 * W.t
    hP := fun P hP => by
      obtain ⟨-, -, hceil, diffExp⟩ := hIcoInclusion P (hsub hP)
      exact ⟨hceil, diffExp.trans (by linarith [hB.logBd7])⟩
    lam := (lePrimes W.b W.t : ℝ≥0)
    κ := LeIffPrimes.zilberHeights W.t W.Λ
    κ₁ := LeIffPrimes.srMem3 W.t W.Λ
    κ' := PPM.zetaA (srMem W.t) W.Λ
    hValueNonneg_3 := le_trans (by positivity) hKW.1
    eXA := W.srCard3
    ζ := W.ζ
    ζ' := W.ζ'
    lam3 := fun P hP => (hZImpl W P (hsub hP)).1
    unit := fun P hP => by
      obtain ⟨-, -, -, hunit⟩ := hZImpl W P (hsub hP)
      exact hunit
    exact := fun P hP => (hZImpl W P (hsub hP)).2.1
    opTgt := fun P hP => by
      obtain ⟨-, -, valuationAlgebraMap_5, -⟩ := hZImpl W P (hsub hP)
      exact valuationAlgebraMap_5
    hLamNonneg := W.srCard4
    cbA := fun P hP => (sizes6 W).1 P (hsub hP)
    sizes := 𝔖
    hZNonneg := fun z hz => le_trans (pow_nonneg ht0Aux 2) (h𝔖 z hz).1
    naturalAux_4 := W.srMem7
    hL := W.srMem2
    reprAux := W.srCard2
    eL := W.srCard
    realAux_14 := W.J⁻¹ ^ 4
    lift := y
    sizesLift := by
      intro z hz j
      obtain ⟨hfin, hlab, hdegAux, -, valuationAlgebraMap_5⟩ := hyBAux z j (h𝔖 z hz)
      refine ⟨hfin, hlab, hdegAux,
        fun P hP => valuationAlgebraMap_5 P (hsub hP) fun logHt8 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, logHt8⟩⟩
    ratFuncSubmodule := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    TrdegOverCondition := W.J ^ 3
    η := W.J⁻¹ ^ 2
    one_le := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    hValuePos_2 := pow_pos (inv_pos.2 hIdealEqBy) 2 }, ?_, rfl, rfl, rfl, rfl, hsub, rfl, rfl⟩
  refine
    { card := hcard
      subA := fun P hP => by
        obtain ⟨hlo, hhi, -, -⟩ := hIcoInclusion P (hsub hP)
        exact ⟨hlo, hhi⟩
      pmin := Nat.le_ceil _
      memOfValuationLeOne := rfl
      c₀ := hB.hPowBd14.2.2
      lam := NNReal.coe_natCast _
      zilberHeights := ?_
      eXA := ?_
      hLamNonneg := ?_
      naturalAux_4 := Nat.floor_le (pow_nonneg ht0Aux _)
      hL := rfl
      reprAux := ?_
      eL := ?_
      realAux_14 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      ratFuncSubmodule := rfl
      TrdegOverCondition := rfl
      η := rfl }
  all_goals simp only [NNReal.coe_natCast]
  · exact hKW
  · unfold LeIffPrimes.PairUpper.srCard3 srMem
    refine ⟨by positivity, le_of_eq ?_⟩
    ring
  · exact (sizes6 W).2
  · exact powNonneg_12 W
  · unfold LeIffPrimes.PairUpper.srCard
    have hBernoulliEqBernoulli'EqZeroOfOdd : 5 ≤ W.b := by omega
    refine LeIffPrimes.PairUpper.powBd237 W.t _ (W.b - 5) hLog12 (by omega) ?_
    rw [← pow_add, Nat.sub_add_cancel hBernoulliEqBernoulli'EqZeroOfOdd]
    exact LeIffPrimes.logBd17
end Arithmetic.AllDegreesForm
end
end

/- P.M13424 -/
/- 为消元与特化选取一致的次数界。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm Arithmetic.V.TaylorExpansionCore Arithmetic.V.MvPolyPolyRootClsData
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst CharZeroPointCond)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)
/-- 要求所需的y存在。 -/
def MvPolyCardCond_10 : Prop := ∀ (g : ℕ) (κ π μ ι : Type) [Field κ] [Fintype ι] (p : π → κ)
    (A : μ → ι → MvPolynomial π ℤ),
  card ι ≤ g → (∀ m l, BddDegA g (A m l)) →
      (∃ y : ι → κ, y ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * y l = 0) →
    ∃ y : ι → MvPolynomial π ℤ, (∀ l, BddDegA (G g) (y l)) ∧ (∃ l, aeval p (y l) ≠ 0) ∧
      ∀ m, ∑ l, aeval p (A m l) * aeval p (y l) = 0
/-- 要求所需的P存在。 -/
def CharZeroMvPolyCond_4 : Prop := ∀ (g : ℕ) (κ K π ι : Type) [Field κ] [Field K] [CharZero K]
    [Algebra κ K] [Fintype ι]
  (p : π → κ) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ)
  (x : ι → K),
  card ι ≤ 2 * a → (∀ i, BddDegA g (ρ i)) → BddDegA g h → AevalPderivCond T (fun i => subst p (ρ i)) x →
    ∃ P : MvPolynomial (π ⊕ Option T) ℤ, BddDegA (G g) P ∧ subst p P ≠ 0 ∧
      aeval (fun o : Option T => o.elim (aeval x (subst p h)) fun t => x t) (subst p P) = 0
/-- 要求系数的上界。 -/
def NumberFieldMvPolyCond_21 : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
    (P W : MvPolynomial ι F) (h : ℝ),
  card ι ≤ 2 * a + 1 → P ≠ 0 → P.totalDegree ≤ g → (∀ α, ht (P.coeff α) ≤ h) → W ∣ P →
      (∃ α, W.coeff α = 1) →
    ∀ α, ht (W.coeff α) ≤ G g * (1 + h)
/-- 要求c'恒等式。 -/
def CardCond_44 {γ γ' F : Type} [Fintype γ'] [Field F] [NumberField F] (c : γ → F) (c' : γ' → F)
    (j : γ → γ') (e : ℕ)
    (h : ℝ) : Prop := c' ∘ j = c ∧ card γ' ≤ e ∧ ∀ k, ht (c' k) ≤ h
/-- 要求所需的γ'存在。 -/
def HomogGenCond_2 : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [NumberField F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
      card γ ≤ g →
  (∀ i, BddDegA g (ρ i)) → AevalPderivCond (Finset.univ.map e) (fun i => subst c (ρ i)) x →
      AlgebraicIndependent F (x ∘ e) →
    ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (j : γ → γ') (θ : MvPolynomial (γ' ⊕ ι) ℤ)
      (W B : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ))
      (A : ι → Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ)),
      CardCond_44 c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧ BddDegA (G g) θ ∧ PolyDegreeBound (G g) W ∧
          PolyDegreeBound (G g) B ∧
      (∀ l, PolyDegreeBound (G g) (A l)) ∧ W.Monic ∧
      let c'' := algebraMap F K ∘ c'
      let ϑ := evalAt c'' x θ
      evalOver c'' (x ∘ e) ϑ W = 0 ∧ DegreeEvalDerivationCond c'' (x ∘ e) ϑ W ∧ evalOver c'' (x ∘ e) ϑ B ≠ 0 ∧
        ∀ l, evalOver c'' (x ∘ e) ϑ B * x l = evalOver c'' (x ∘ e) ϑ (A l)
/-- 要求所需的q存在。 -/
def PolyMvPolyCond_3 : Prop := ∀ (g : ℕ) (K γ ι : Type) [Field K] (c : γ → K) (t : ι → K) (ϑ : K)
  (W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic → PolyDegreeBound g W → PolyDegreeBound g b →
      evalOver c t ϑ W = 0 →
  DegreeEvalDerivationCond c t ϑ W → evalOver c t ϑ b ≠ 0 →
      ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (b' : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
    BddDegA (G g) q ∧ PolyDegreeBound (G g) b' ∧ evalAt c t q ≠ 0 ∧ evalAt c t q =
        evalOver c t ϑ b' * evalOver c t ϑ b
/-- 要求MvPolyAevalCond_2等条件至少一项成立。 -/
def NumberFieldMvPolyCond_7 : Prop := ∀ (g s : ℕ) (F γ ι Ψ : Type) [Field F] [NumberField F] [Fintype γ]
    [Fintype ι] [Fintype Ψ]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ)
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  0 < s → card ι ≤ a → card γ + card Ψ ≤ g → (∀ i, BddDegA g (ρ i)) →
  AevalPderivCond (Finset.univ.map e) (fun i => subst c (ρ i)) x → (∀ l, x l ≠ 0) →
  (∀ f, BddDegA g (num f) ∧ BddDegA g (den f) ∧ evalAt c x (num f) ≠ 0 ∧ evalAt c x (den f) ≠ 0) →
    MvPolyAevalCond_2 (G g) (G g * (1 + ∑ k, ht (c k))) (x ∘ e) ∨
    ∃ (γ' Φ : Type) (_ : Fintype γ') (_ : Fintype Φ) (𝓜 : BinGauss γ' s Φ Unit) (c' : γ' → F)
        (j : γ → γ') (ϑ : F)
      (v : Φ → F) (co : ι → Φ) (sym : Ψ → Φ), CardCond_44 c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧
      IsAdmissible (G g) 𝓜 (evalEqZero_4 c') ∧ IsPointAux 𝓜 c' (x ∘ e) ϑ v ∧ v ∘ co = x ∧
      (∀ f, ht (v f) ≤ G g * (1 + ∑ k, ht (c k) + ∑ l, ht (x l))) ∧
      ∀ (S : Type) [CommRing S] (c'' : γ' → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
          AevalCond_2 (evalEqZero_4 c') c'' →
        IsPointAux 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (evalAt (c'' ∘ j) (v' ∘ co) (den f)) ∧
            v' (sym f) * evalAt (c'' ∘ j) (v' ∘ co) (den f) = evalAt (c'' ∘ j) (v' ∘ co) (num f)) ∧
          ∀ h, BddDegA g h → evalAt c x h = 0 → evalAt (c'' ∘ j) (v' ∘ co) h = 0
/-- 要求CharZeroMvPolyCond_4。 -/
def LangCond_4 : Prop := ∀ a G G', MatIsSymmCases a G G' → MvPolyCardCond_10 G → CharZeroMvPolyCond_4 a G'
/-- 要求G'。 -/
def LangCond_5 : Prop := ∀ a G G', MatIsSymmCases a G G' → LangCore.NumberFieldPolyCond G → NumberFieldQuotOfSizeCond G →
    NumberFieldMvPolyCond_21 a G'
/-- 要求HomogGenCond_2。 -/
def ArithCond_10 : Prop := ∀ a G G', MatIsSymmCases a G G' → NumberFieldQuotOfSizeCond G → CharZeroMvPolyCond_4 a G →
    NumberFieldMvPolyCond_21 a G → HomogGenCond_2 a G'
/-- 要求G'。 -/
def ArithCond_21 : Prop := CharZeroPointCond → CharZeroIntermediateFieldCond_8 → MvPolyPolyCond → ∀ a G G',
    MatIsSymmCases a G G' → NumberFieldQuotOfSizeCond G →
  CharZeroMvPolyCond_4 a G → HomogGenCond_2 a G → PolyMvPolyCond_3 G → NumberFieldMvPolyCond_7 a G'
end Arithmetic.V.SubIffFam
end
end
end

/- P.M25510 -/
/- 估计本原元与范数形式所需的参数。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial AbcStatement Arithmetic.V.EffectiveForm Arithmetic.One
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
open Arithmetic.V.CosDist (elimPadicNorm)
open Fintype (card)
/-- 汇集γ、c等数据。 -/
structure EliminationChart (σ : Type) (r : ℕ) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  c : γ → ℚ
  s : ℕ
  e : Fin s ↪ σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
  ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ
/-- 给出Fintype的实例。 -/
instance {σ : Type} {r : ℕ} (obj : EliminationChart σ r) : Fintype obj.γ := obj.fintype
namespace EliminationChart
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : EliminationChart σ r)
/-- 要求card的上界。 -/
def CardAbs (g : ℕ) : Prop := card 𝓛.γ ≤ g ∧ (∀ i, BddDegA g (𝓛.R i)) ∧ ∀ i, BddDegA g (𝓛.ρ i)
/-- 取heightCore为1 + ∑ k, ht (𝓛.c k)。 -/
def heightCore : ℝ := 1 + ∑ k, ht (𝓛.c k)
end EliminationChart
variable (a : ℕ) (G : ℕ → ℕ)
end Arithmetic.V.SubIffFam
end
end
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm
open Arithmetic.V.CosDist (elimPadicNorm)
open Fintype (card)
/-- 汇集W、B等数据。 -/
structure DifferentialSubfield (γ : Type) (s : ℕ) (ι : Type) where
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  monic : W.Monic
namespace DifferentialSubfield
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ}
  (𝒮 : DifferentialSubfield γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)
/-- 以求和定义val5。 -/
def val5 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  let d := fun h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) =>
    ∑ k, z k * evalOver c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))
  d f - evalOver c t ϑ (Polynomial.derivative f) * d 𝒮.W / evalOver c t ϑ
      (Polynomial.derivative 𝒮.W)
/-- 由比值定义valuationEq_9。 -/
def valuationEq_9 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) : S :=
  𝒮.val5 c t ϑ z (𝒮.A l) / evalOver c t ϑ (𝒮.A l) - 𝒮.val5 c t ϑ z 𝒮.B / evalOver c t ϑ 𝒮.B
/-- 逐点定义adjugateEqPerm。 -/
def adjugateEqPerm (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) : S :=
  (Matrix.of fun j i => 𝒮.valuationEq_9 c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det
end DifferentialSubfield
variable (a : ℕ) (G : ℕ → ℕ)
end Arithmetic.V.SubIffFam
end
end
end

/- P.M53365 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.One
open MvPolynomial NumberField APF APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
open Arithmetic.V.TaylorExpansionCore (IsPointAux)
open Arithmetic.submoduleMatrix.Core (BinGauss)
section MatrixDetCarrier
variable {ι S : Type} [CommRing S] {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι)
/-- 由M.submatrix构造lead。 -/
def lead (i : Fin (n + 1)) : S := (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)).det
/-- 由lead构造adjugateEqPerm。 -/
def adjugateEqPerm (i : Fin n) (l : ι) : S := lead M (Function.update τ i l) i.succ
end MatrixDetCarrier
/-- 要求所需的τ存在。 -/
def AbsoluteValueMatrixCond : Prop := ∀ (L ι : Type) [Field L] (w : AbsoluteValue L ℝ) (n : ℕ)
    (M : Matrix ι (Fin n) L) (τ₀ : Fin n ≃ ι),
  lead M τ₀ (Fin.last n) ≠ 0 → ∃ τ : Fin n ≃ ι, (∀ i, lead M τ i ≠ 0) ∧ ∀ i : Fin n,
    (∀ l, w (adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ)) ∧ ∀ B : ℝ, (∀ l, w (M l i) ≤ B) →
      w (lead M τ i.succ) ≤ 2 ^ n * B * w (lead M τ i.castSucc) ∧
        (IsNonarchimedean w → w (lead M τ i.succ) ≤ B * w (lead M τ i.castSucc))
/-- 要求所需的c存在。 -/
def MatrixLeadCond_2 : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L) (τ : Fin n → ι)
    (i : Fin n),
  lead M τ i.castSucc ≠ 0 → ∃ c : Fin n → L, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧
    ∀ l, adjugateEqPerm M τ i l = lead M τ i.castSucc * ∑ j, M l j * c j
/-- 汇集x、V等数据。 -/
structure PrimeSubfieldCond (ι : Type) (s s' r' : ℕ) (S : Type) where
  x : ι → S
  V : ι → Fin s → S
  A : ι → Fin s' → S
  ν : ι → Fin r' → S
/-- 逐点定义map。 -/
def PrimeSubfieldCond.map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : PrimeSubfieldCond ι s s' r' S) :
    PrimeSubfieldCond ι s s' r' S' :=
  ⟨fun l => f (z.x l), fun l a => f (z.V l a), fun l a => f (z.A l a), fun l a => f (z.ν l a)⟩
/-- 汇集kind、real等数据。 -/
structure EtaleCoordinates (σ : Type) (s s' r : ℕ) where
  kind : Fin 3
  real : Bool
  e : σ ⊕ Fin r → ℤ
  i₀ : σ ⊕ Fin r
  τ : Fin (s + r) ≃ σ ⊕ Fin r
  B : Fin s' → σ ⊕ Fin r
namespace EtaleCoordinates
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : EtaleCoordinates σ s s' r) {S : Type}
  [CommRing S]
  (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' S)
/-- 要求κ.e等条件同时成立。 -/
def ShiftCond (W : ℕ) : Prop := (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧
    (κ.kind = 1 → κ.e κ.i₀ ≠ 0)
/-- 以求和定义valuationEqOne_2。 -/
def valuationEqOne_2 (D W : ℕ) : ℕ := ![0, D + 2 * ∑ l, (κ.e l).natAbs, W + ∑ l, (κ.e l).natAbs] κ.kind
/-- 按条件分段定义fmA。 -/
def fmA : Matrix (σ ⊕ Fin r) (Fin (s + r)) S := fun l c =>
  let col := fun l => Fin.append (z.V l) (fun j => if l = .inr j then (1 : S) else 0) c
  if κ.kind = 1 ∧ l ≠ κ.i₀ then κ.e κ.i₀ * col l - κ.e l * col κ.i₀ else col l
/-- 取mvPolyAux_31为lead (κ.fmA z) κ.τ i。 -/
def mvPolyAux_31 (i : Fin (s + r + 1)) : S := lead (κ.fmA z) κ.τ i
/-- 逐点定义algMap。 -/
def algMap : S := (Matrix.of fun i j => z.A (κ.B i) j).det
/-- 按条件分段定义polyAux_2。 -/
def polyAux_2 (i : ℕ) : ℤ := if κ.kind = 1 ∧ (κ.τ.symm κ.i₀ : ℕ) < i then 1 else 0
/-- 定义evalE2的取值规则。 -/
def evalE2 : LeadCarrier (σ ⊕ Fin r) r' r → S × S × ℤ × ℤ
  | .inl (.inl (.inl none)) => (1, 1, 1, 0)
  | .inl (.inl (.inl (some l))) => (z.x l, 1, -κ.e l, 0)
  | .inl (.inl (.inr l)) => (1, z.x l, κ.e l + if κ.kind = 2 then 1 else 0, 0)
  | .inl (.inr (none, .inl _)) => (0, 1, 0, 0)
  | .inl (.inr (some l, .inl a)) => ((if κ.kind = 1 then (κ.e κ.i₀ : S) else 1) *
      lead (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a))
        (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _), κ.algMap z, 0, 1)
  | .inl (.inr (none, .inr j)) => (if κ.kind =
                                    1 then adjugateEqPerm (κ.fmA z) κ.τ (j.natAdd s) κ.i₀ else 0,
      κ.mvPolyAux_31 z (j.natAdd s).succ, 1 - κ.polyAux_2 (s + j + 1), 0)
  | .inl (.inr (some l, .inr j)) => (if κ.kind = 1 ∧ l =
                                      κ.i₀ then 0 else adjugateEqPerm (κ.fmA z) κ.τ (j.natAdd s) l,
      κ.mvPolyAux_31 z (j.natAdd s).succ, κ.polyAux_2 (s + j) - κ.polyAux_2 (s + j + 1), 0)
  | .inr none => (1, 1, 0, 1)
  | .inr (some j) => (κ.mvPolyAux_31 z (j.natAdd s).succ,
                       (if κ.real then 2 ^ (s + r) else 1) * κ.mvPolyAux_31 z (j.natAdd s).castSucc,
      κ.polyAux_2 (s + j + 1) - κ.polyAux_2 (s + j), 0)
/-- 以乘积定义mvP4。 -/
def mvP4 (D W l' : ℕ) : S × S × ℤ × ℤ :=
  ((∏ l, z.x l) ^ D * κ.mvPolyAux_31 z (Fin.last _) ^ l', κ.mvPolyAux_31 z ⟨s, by omega⟩ ^ l',
    l' * (κ.polyAux_2 (s + r) - κ.polyAux_2 s) - κ.valuationEqOne_2 D W, -(card (σ ⊕ Fin r) * (D + 1) : ℕ))
/-- 要求κ.ShiftCond等条件同时成立。 -/
def RegularCore (W : ℕ) : Prop := κ.ShiftCond W ∧ IsUnit (κ.algMap z) ∧ ∀ i, IsUnit (κ.mvPolyAux_31 z i)
end EtaleCoordinates
/-- 汇集ε、name等数据。 -/
structure NameKind (σ : Type) (s s' r r' : ℕ) (Φ ψ : Type) where
  ε : Fin s ≃ σ
  name : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' (Option Φ)
  span : σ → Fin s' ⊕ Fin r'
  chartA : ψ → EtaleCoordinates σ s s' r
  classes : WittVectorData Φ (Bool × Bool) ψ (LeadCarrier (σ ⊕ Fin r) r' r)
/-- 要求乘积恒等式。 -/
def IdealSpanCond {Φ S : Type} [CommRing S] (v : Φ → S) (b : Bool) (μ : Option (Φ × (Bool × Bool → ℤ)))
    (y : S × S × ℤ × ℤ) :
    Prop := μ.elim (y.1 = 0) fun μ =>
  y.2.1 * v μ.1 = y.1 ∧ μ.2 = Pi.single (false, b) y.2.2.1 + Pi.single (true, b) y.2.2.2
/-- 要求和式恒等式。 -/
def NameKind.MatPosBits {σ Φ ψ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r r' : ℕ} (𝓛 : EliminationChart σ r)
    (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (δ D W l' : ℕ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
    (v : Φ → S) : Prop :=
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      evalAt c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  ((∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, evalAt c z.x (𝓛.ρ i) = 0 ∧ (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) ∧
    IsUnit (eval z.x (matrixDependent fun i => subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, evalAt c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else evalAt c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det) ∧
  ((∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
      (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, evalAt c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det) ∧
  ∀ f, (𝒩.chartA f).RegularCore z W ∧ IdealSpanCond v (𝒩.chartA f).real (some (𝒩.classes.β f))
      ((𝒩.chartA f).mvP4 z D W l') ∧
    ∀ i, IdealSpanCond v (𝒩.chartA f).real (𝒩.classes.z f i) ((𝒩.chartA f).evalE2 z i)
/-- 要求InjectiveAlgeCond。 -/
def ModelIdealCond_8 : Prop := ∀ (σ γ Φ ψ : Type) [Fintype σ] [DecidableEq σ] (s r r' K δ l y l' : ℕ)
    (𝓛 : EliminationChart σ r)
  (𝓜 : BinGauss γ 𝓛.s Φ Unit) (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (j : 𝓛.γ → γ)
  (I : Ideal (MvPolynomial γ ℤ)),
  let D := l + 10 * K + 10
  let W := K * 2 ^ l * D
  0 < r → s + r ≤ K → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → l' + (r - 1) * (D + 1) =
      r * (l - y - 4) →
  (∀ (S : Type) [CommRing S] (c : γ → S) T Θ (v : Φ → S), AevalCond_2 I c → IsPointAux 𝓜 c T Θ v →
    𝒩.MatPosBits 𝓛 δ D W l' (c ∘ j) T v) →
  ∀ (p : ℕ) [Fact p.Prime], W < p → ∀ c, AevalCond_2 I c →
      InjectiveAlgeCond 𝓜 𝒩.classes p (2 ^ l + 1) c (20 * K * W)
/-- 要求ModelIdealCond_8。 -/
def EtaleCoordinatesCond_6 : Prop :=
  UniformlyEncardCond.PrimeCharPCond_2 → MatrixLeadCond_2 → PrimeCharPCond_24 → PrimeCharPCond_9 → PrimeCharPCond_7 → ModelIdealCond_8
end Arithmetic.One
end
end
section
namespace Arithmetic.One
open Matrix
section
variable {L ι : Type} [Field L] {n : ℕ} (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (i : Fin n)
/-- 由定义得和式恒等式。 -/
theorem castLEEqSum {m : ℕ} (h : m ≤ n) (f : Fin n → L) (hf : ∀ j : Fin n, m ≤ j → f j = 0) :
    ∑ b : Fin m, f (b.castLE h) = ∑ j, f j :=
  Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _
    (fun j hj => hf j (not_lt.1 fun hl => hj ⟨⟨j, hl⟩, rfl⟩)) fun _ => rfl
/-- 用外延性验证adjugateEqPerm恒等式。 -/
theorem evalEq_15 {c : Fin n → L} (h₁ : c i = 1) (h₂ : ∀ j, i < j → c j = 0)
    (h₃ : ∀ a < i, ∑ j, M (τ a) j * c j = 0) (l : ι) :
    adjugateEqPerm M τ i l = lead M τ i.castSucc * ∑ j, M l j * c j := by
  let P : Matrix (Fin (i + 1)) (Fin (i + 1)) L :=
      M.submatrix (Function.update τ i l ∘ Fin.castLE i.2) (Fin.castLE i.2)
  have key := det_updateCol_sum P (Fin.last i) fun b => c (b.castLE i.2)
  have row : ∀ a : Fin i, Function.update τ i l (Fin.castLE i.2 a.castSucc) =
      τ (Fin.castLE i.2.le a) := fun a =>
    Function.update_of_ne (Fin.ne_of_val_ne a.2.ne) _ _
  have col : ∀ a, ∑ b, c (Fin.castLE i.2 b) • P a b = ∑ j,
      M (Function.update τ i l (Fin.castLE i.2 a)) j * c j := fun a => by
    rw [← castLEEqSum i.2 _ fun j hj => by rw [h₂ j hj, mul_zero]]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [show c (Fin.castLE i.2 (Fin.last i)) = 1 from h₁, one_smul, det_succ_column _ (Fin.last _),
      Fin.sum_univ_castSucc,
    Finset.sum_eq_zero fun a _ => by rw [updateCol_self, col, row, h₃ _ a.2, mul_zero, zero_mul],
                                       zero_add, updateCol_self,
    col, show Fin.castLE i.2 (Fin.last i) = i from rfl, Function.update_self,
        Even.neg_one_pow ⟨_, rfl⟩, one_mul,
    Fin.succAbove_last] at key
  refine key.symm.trans ((mul_comm _ _).trans (congrArg (· * _) (congrArg det ?_)))
  ext a b
  rw [submatrix_apply, updateCol_ne (Fin.castSucc_lt_last b).ne]
  exact congrArg (M · _) (row a)
/-- 改写后证明adjugateEqPerm恒等式。 -/
theorem leadEq_4 : adjugateEqPerm M τ i (τ i) = lead M τ i.succ := by rw [adjugateEqPerm, Function.update_eq_self]
/-- 改写后证明所需的c存在。 -/
theorem sumEq_31 (h : lead M τ i.castSucc ≠ 0) :
    ∃ c : Fin n → L, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧ ∀ a < i, ∑ j, M (τ a) j * c j = 0 := by
  let N : Matrix (Fin i) (Fin i) L := M.submatrix (τ ∘ Fin.castLE i.2.le) (Fin.castLE i.2.le)
  obtain ⟨d, hd⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 (Ne.isUnit h))
    fun a => -M (τ (a.castLE i.2.le)) i
  refine ⟨fun j => (if h : j < i then d ⟨j, h⟩ else 0) + if j = i then 1 else 0, by simp,
    fun j hj => by simp [hj.ne', hj.not_gt], fun a ha => ?_⟩
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  rw [← castLEEqSum i.2.le _ fun j hj => by
      rw [dif_neg (show ¬ j < i from not_lt.2 hj), mul_zero], add_eq_zero_iff_eq_neg]
  exact (Finset.sum_congr rfl fun b _ => by
      rw [dif_pos (show Fin.castLE i.2.le b < i from b.2)]; rfl).trans (congrFun hd ⟨a, ha⟩)
end
/-- 由h₁推出MatrixLeadCond_2。 -/
theorem sumEqEvalEq : MatrixLeadCond_2 := fun _ _ _ _ M τ i h =>
  let ⟨c, h₁, h₂, h₃⟩ := sumEq_31 M τ i h
  ⟨c, h₁, h₂, evalEq_15 M τ i h₁ h₂ h₃⟩
/-- 用归纳法证明该结论。 -/
theorem aEqEmpty : AbsoluteValueMatrixCond := by
  classical
  intro L ι _ w n M τ₀ h₀
  have := Finite.of_equiv _ τ₀
  have : Nonempty (Fin n ≃ ι) := ⟨τ₀⟩
  obtain ⟨τ, hτ⟩ := Finite.exists_max fun τ : Fin n ≃ ι => toLex fun i : Fin n =>
      w (lead M τ i.succ)
  have congr : ∀ (τ τ' : Fin n → ι) (i : Fin (n + 1)), (∀ a : Fin n, (a : ℕ) < i → τ a = τ' a) →
      lead M τ i = lead M τ' i :=
    fun τ τ' i h => congrArg (fun f => (M.submatrix f _).det) (funext fun a => h _ a.2)
  have mLeN_3 : ∀ i a : Fin n, i ≤ a → w (adjugateEqPerm M τ i (τ a)) ≤ w (lead M τ i.succ) :=
      fun i a hia => by
    have low : ∀ b < i, ((Equiv.swap i a).trans τ) b = τ b := fun b hb => by
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hb.ne (hb.trans_le hia).ne]
    refine not_lt.1 fun hlt => (hτ ((Equiv.swap i a).trans τ)).not_gt ⟨i, fun j hj => congrArg w
      (congr _ _ _ fun b hb => (low b (lt_of_le_of_lt (Nat.le_of_lt_succ hb) hj)).symm),
          hlt.trans_eq (congrArg w ?_)⟩
    refine congr _ _ _ fun b hb => ?_
    rcases (show b ≤ i from Nat.le_of_lt_succ hb).eq_or_lt with rfl | hb
    · rw [Function.update_self, Equiv.trans_apply, Equiv.swap_apply_left]
    · rw [Function.update_of_ne hb.ne, low b hb]
  have step : ∀ i : Fin n, lead M τ i.castSucc ≠ 0 → lead M τ i.succ ≠ 0 ∧ ∀ l, w (adjugateEqPerm M τ i l) ≤
      w (lead M τ i.succ) := by
    intro i h
    obtain ⟨c, h₁, h₂, h₃⟩ := sumEq_31 M τ i h
    have le : ∀ l, w (adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ) := fun l => by
      obtain ⟨a, rfl⟩ := τ.surjective l
      rcases lt_or_ge a i with ha | ha
      · rw [evalEq_15 M τ i h₁ h₂ h₃, h₃ a ha, mul_zero, map_zero]
        exact w.nonneg _
      · exact mLeN_3 i a ha
    refine ⟨fun e => one_ne_zero (h₁.symm.trans
        (congrFun (eq_zero_of_mulVec_eq_zero h₀ (v := c) (funext fun a => ?_)) i)), le⟩
    have := le (τ₀ a)
    rw [e, map_zero, evalEq_15 M τ i h₁ h₂ h₃] at this
    exact (mul_eq_zero.1 (w.eq_zero.1 (le_antisymm this (w.nonneg _)))).resolve_left h
  have ne : ∀ i, lead M τ i ≠ 0 := Fin.induction (det_fin_zero.trans_ne one_ne_zero) fun i h =>
      (step i h).1
  refine ⟨τ, ne, fun i => ⟨(step i (ne _)).2, fun B hB => ?_⟩⟩
  have red : ∀ j : ℕ, j ≤ i → ∃ c : Fin n → L, c i = 1 ∧ (∀ k, i < k → c k = 0) ∧
      (∀ a : Fin n, (a : ℕ) < j → ∑ k, M (τ a) k * c k = 0) ∧ ∀ l, w (∑ k, M l k * c k) ≤
          2 ^ j * B ∧
        (IsNonarchimedean w → w (∑ k, M l k * c k) ≤ B) := by
    intro j
    induction j with
    | zero =>
      exact fun _ => ⟨Pi.single i 1, by simp, fun k hk => by simp [hk.ne'], fun _ h =>
          absurd h (Nat.not_lt_zero _),
        fun l => by simp [Pi.single_apply, hB l]⟩
    | succ j ih =>
      intro hj
      obtain ⟨c, h₁, h₂, h₃, h₄⟩ := ih (by omega)
      let j' : Fin n := ⟨j, by omega⟩
      obtain ⟨d, d₁, d₂, d₃⟩ := sumEq_31 M τ j' (ne _)
      have hd := evalEq_15 M τ j' d₁ d₂ d₃
      have e : ∀ l, ∑ k, M l k * (c k - (∑ k, M (τ j') k * c k) *
          (lead M τ j'.castSucc / lead M τ j'.succ) * d k) =
          ∑ k, M l k * c k + -((∑ k, M (τ j') k * c k) * (adjugateEqPerm M τ j' l / lead M τ j'.succ)) :=
              fun l => by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (M l _), ← Finset.mul_sum, hd]
        ring
      have b : ∀ l, w (-((∑ k, M (τ j') k * c k) * (adjugateEqPerm M τ j' l / lead M τ j'.succ))) ≤
          w (∑ k, M (τ j') k * c k) :=
        fun l => by
          rw [w.map_neg, map_mul, map_div₀]
          exact mul_le_of_le_one_right (w.nonneg _)
              (div_le_one_of_le₀ ((step j' (ne _)).2 l) (w.nonneg _))
      refine ⟨fun k => c k - (∑ k, M (τ j') k * c k) *
          (lead M τ j'.castSucc / lead M τ j'.succ) * d k,
        by simp only [h₁, d₂ i hj, mul_zero, sub_zero],
        fun k hk => by simp only [h₂ k hk, d₂ k (lt_trans hj hk), mul_zero, sub_zero], fun a ha =>
                         ?_, fun l => ?_⟩
      · rw [e]
        rcases (show a ≤ j' from Nat.le_of_lt_succ ha).eq_or_lt with rfl | ha
        · rw [leadEq_4, div_self (ne _), mul_one, add_neg_cancel]
        · rw [h₃ a ha, hd, d₃ a ha, mul_zero, zero_div, mul_zero, neg_zero, add_zero]
      · rw [e, pow_succ]
        exact ⟨(w.add_le _ _).trans (by linarith [(h₄ l).1, (h₄ (τ j')).1, b l]),
          fun hw => (hw _ _).trans (max_le ((h₄ l).2 hw) ((b l).trans ((h₄ _).2 hw)))⟩
  obtain ⟨c, h₁, h₂, h₃, h₄⟩ := red i le_rfl
  rw [← leadEq_4, evalEq_15 M τ i h₁ h₂ h₃, map_mul, mul_comm]
  exact ⟨mul_le_mul_of_nonneg_right ((h₄ _).1.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two i.2.le)
    ((w.nonneg _).trans (hB (τ i))))) (w.nonneg _), fun hw =>
        mul_le_mul_of_nonneg_right ((h₄ _).2 hw) (w.nonneg _)⟩
end Arithmetic.One
end
end

/- P.M25236 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MatFld
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.One
/-- 要求求值为零。 -/
def MvPolyBoundedDegreeCond_3 (g : ℕ) {ι K S : Type} [CommRing K] [CommRing S] (y : ι → K) (w : ι → S) : Prop :=
  ∀ h : MvPolynomial ι ℤ, BddDegA g h → aeval y h = 0 → aeval w h = 0
/-- 由Fin构造ArHyperbolicCarrier。 -/
abbrev ArHyperbolicCarrier (ι : Type) (s s' r' : ℕ) : Type := ι ⊕ ι × Fin s ⊕ ι × Fin s' ⊕ ι × Fin r'
/-- 定义evalEqUniv的取值规则。 -/
def evalEqUniv {ι S : Type} {s s' r' : ℕ} (z : PrimeSubfieldCond ι s s' r' S) : ArHyperbolicCarrier ι s s' r' → S
  | .inl l => z.x l
  | .inr (.inl (l, a)) => z.V l a
  | .inr (.inr (.inl (l, a))) => z.A l a
  | .inr (.inr (.inr (l, a))) => z.ν l a
/-- 逐点定义mvPolyAux_83。 -/
def mvPolyAux_83 (ι : Type) (s s' r' : ℕ) : PrimeSubfieldCond ι s s' r' (MvPolynomial (ArHyperbolicCarrier ι s s' r') ℤ) :=
  ⟨fun l => X (.inl l), fun l a => X (.inr (.inl (l, a))), fun l a => X (.inr (.inr (.inl (l, a)))),
    fun l a => X (.inr (.inr (.inr (l, a))))⟩
/-- 用幂运算定义arithVariants_3。 -/
def arithVariants_3 (N s' W : ℕ) : ℕ := 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1)
/-- 由l'构造arithAbelianHeights_6。 -/
def arithAbelianHeights_6 (N W D l' : ℕ) : ℕ := (N + 2) * (W + N + 2) * (D + l' + 2)
/-- 取arithVariants_2为(N + 1) * (2 * g + N + 2)。 -/
def arithVariants_2 (N g : ℕ) : ℕ := (N + 1) * (2 * g + N + 2)
/-- 由l'构造arithVariants。 -/
def arithVariants (N g W D l' : ℕ) : ℕ := 4 * (arithAbelianHeights_6 N W D l' + arithVariants_2 N g + N * N + 4)
end Arithmetic.VariantsCore.PrAxioms.MatFld
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MatFld
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
/-- 要求QuotOfSizeCore。 -/
def MvPolyQuotOfSizeCond : Prop := PolyBounds →
    ∀ (g e : ℕ) (τ Ψ K : Type) [Fintype Ψ] [Field K] (w : τ → K)
  (q : Ψ → K) (P Q : MvPolynomial (τ ⊕ Ψ) ℤ), (∀ f, QuotOfSizeCore e w (q f)) → BddDegA g P →
      BddDegA g Q →
  aeval (Sum.elim w q) Q ≠ 0 →
    QuotOfSizeCore (2 * (g + 1) * (card Ψ * e + 1)) w (aeval (Sum.elim w q) P / aeval (Sum.elim w q) Q)
/-- 要求Sum.elim。 -/
def NumDenCond : Prop := PolyBounds →
    ∀ (g e : ℕ) (τ Ψ K S : Type) [Fintype Ψ] [Field K] [CommRing S]
  (y : τ → K) (w : τ → S) (num den : Ψ → MvPolynomial τ ℤ) (q : Ψ → K) (q' : Ψ → S),
  (∀ f, BddDegA e (num f) ∧ BddDegA e (den f)) →
      (∀ f, aeval y (den f) ≠ 0 ∧ aeval y (den f) * q f = aeval y (num f)) →
  (∀ f, IsUnit (aeval w (den f)) ∧ aeval w (den f) * q' f = aeval w (num f)) →
  MvPolyBoundedDegreeCond_3 (2 * (g + 1) * (card Ψ * e + 1)) y w → MvPolyBoundedDegreeCond_3 g (Sum.elim y q) (Sum.elim w q')
/-- 要求QuotOfSizeCore。 -/
def MatrixMvPolyCond_2 : Prop := PolyBounds → ∀ (g : ℕ) (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K]
    (w : τ → K)
  (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (y : ι → K),
      (∀ i j, BddDegA g (M i j)) →
  (∀ i, BddDegA g (b i)) → (∀ u : ι → K, (∀ i, ∑ j, aeval w (M i j) * u j = 0) → u = 0) →
  (∀ i, ∑ j, aeval w (M i j) * y j = aeval w (b i)) → ∀ j,
      QuotOfSizeCore ((card ι + 1) * (g + card ι + 1)) w (y j)
/-- 要求κ.mvPolyAux_31等条件同时成立。 -/
def EtaleCoordinatesEvalEq : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ)
    (κ : EtaleCoordinates σ s s' r)
  (S S' : Type) [CommRing S] [CommRing S'] (f : S →+* S') (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' S),
  (∀ i, κ.mvPolyAux_31 (z.map f) i = f (κ.mvPolyAux_31 z i)) ∧ κ.algMap (z.map f) = f (κ.algMap z) ∧
    (∀ i, κ.evalE2 (z.map f) i = Prod.map f (Prod.map f id) (κ.evalE2 z i)) ∧
    κ.mvP4 (z.map f) D W l' = Prod.map f (Prod.map f id) (κ.mvP4 z D W l')
/-- 要求mvPolyAux_83等条件同时成立。 -/
def EtaleCoordinatesCardCond_2 : Prop := PolyBounds → ∀ (σ : Type) [Fintype σ] [DecidableEq σ]
    (s s' r r' D W l' : ℕ)
  (κ : EtaleCoordinates σ s s' r), s' ≤ card σ → κ.ShiftCond W →
  let z := mvPolyAux_83 (σ ⊕ Fin r) s s' r'
  let b := arithAbelianHeights_6 (card σ + r) W D l'
  (∀ i, BddDegA b (κ.mvPolyAux_31 z i)) ∧ BddDegA b (κ.algMap z) ∧
    (∀ i, BddDegA b (κ.evalE2 z i).1 ∧ BddDegA b (κ.evalE2 z i).2.1) ∧
    BddDegA b (κ.mvP4 z D W l').1 ∧ BddDegA b (κ.mvP4 z D W l').2.1
/-- 要求EtaleCoordinates等条件同时成立。 -/
def EtaleCoordinatesShiftCond : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ),
  {κ : EtaleCoordinates σ s s' r | κ.ShiftCond W}.Finite ∧
    Set.ncard {κ : EtaleCoordinates σ s s' r | κ.ShiftCond W} ≤ arithVariants_3 (card σ + r) s' W
end Arithmetic.VariantsCore.PrAxioms.MatFld
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MatFld
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One Arithmetic.V.TaylorExpansionCore
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)
/-- 用幂运算定义arithVariants_5。 -/
def arithVariants_5 (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (arithVariants_3 N s' W + 1)
/-- 用幂运算定义arithVariants_4。 -/
def arithVariants_4 (N g W D l' : ℕ) : ℕ :=
  100 * (arithAbelianHeights_6 N W D l' + arithVariants_2 N g + 3) * (N + 1) ^ 2 * (arithVariants_2 N g + g + 2)
/-- 定义mvPolyAux_104的取值规则。 -/
def mvPolyAux_104 {σ : Type} {r : ℕ} (𝓛 : EliminationChart σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)
end Arithmetic.VariantsCore.PrAxioms.MatFld
end
end
section
namespace Arithmetic.VariantsCore.PrAxioms.MatFld
open Arithmetic.V.SubIffFam Arithmetic.One
/-- 取arithVariants_6为(a + g + 2) ^ (6 * a + 50)。 -/
def arithVariants_6 (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)
/-- 要求乘积的上界。 -/
def ArithVariantsCond_3 : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + arithVariants_5 N s' W ≤ arithVariants_6 a g ∧ arithVariants_4 N g W D l' ≤ arithVariants_6 a g ∧
    2 * (arithVariants N g W D l' + 1) * (arithVariants_5 N s' W * arithVariants_4 N g W D l' + 1) ≤ arithVariants_6 a g ∧
    arithVariants_3 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ arithVariants_6 a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤
        arithVariants_6 a g ∧
    arithVariants_6 a g ≤ arithAux a g
end Arithmetic.VariantsCore.PrAxioms.MatFld
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MatFld
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.One
open Fintype (card)
namespace EtaleCoordinatesCardCond_2
section Laws
variable {ι : Type} (hB : PolyBounds)
include hB
/-- 由hB推出BddDegA。 -/
theorem boundedDegree {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : BddDegA g P) (hg : g ≤ g') :
    BddDegA g' P :=
  (hB ι ι g g' P 0).1 hg h
/-- 由hB推出BddDegA。 -/
theorem boundedDegreeMvPoly_3 (g : ℕ) : BddDegA g (0 : MvPolynomial ι ℤ) := (hB ι ι g g 0 0).2.1
/-- 由hB推出BddDegA。 -/
theorem boundedDegreeMvPoly (i : ι) : BddDegA 1 (X i : MvPolynomial ι ℤ) := (hB ι ι 1 1 0 0).2.2.1 i
/-- 改写后证明BddDegA。 -/
theorem boundedDegreeMvPoly_19 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    BddDegA g (m : MvPolynomial ι ℤ) := by
  rw [← eq_intCast C m]
  exact (hB ι ι g g 0 0).2.2.2.1 m hm
/-- 化简后证明BddDegA。 -/
theorem boundedDegreeMvPoly_2 (g : ℕ) : BddDegA g (1 : MvPolynomial ι ℤ) := by
  simpa using boundedDegreeMvPoly_19 hB (g := g) 1 (by simpa using Nat.one_le_two_pow)
/-- 由hB推出BddDegA。 -/
theorem boundedDegree_5 {g : ℕ} {P : MvPolynomial ι ℤ} (h : BddDegA g P) : BddDegA g (-P) :=
  (hB ι ι g g P 0).2.2.2.2.1 h
/-- 由hB推出BddDegA。 -/
theorem boundedDegree_6 {g : ℕ} {P Q : MvPolynomial ι ℤ} (hP : BddDegA g P) (hQ : BddDegA g Q) :
    BddDegA (g + 1) (P + Q) :=
  (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ
/-- 由hB推出BddDegA。 -/
theorem boundedDegree_3 {g g' : ℕ} {P Q : MvPolynomial ι ℤ} (hP : BddDegA g P) (hQ : BddDegA g' Q) :
    BddDegA (g + g') (P * Q) :=
  (hB ι ι g g' P Q).2.2.2.2.2.2.1 hP hQ
/-- 由hB推出BddDegA。 -/
theorem boundedDegree_4 {g : ℕ} {P : MvPolynomial ι ℤ} (h : BddDegA g P) (k : ℕ) :
    BddDegA (k * g) (P ^ k) :=
  (hB ι ι g g P 0).2.2.2.2.2.2.2.1 h k
/-- 改写后证明BddDegA。 -/
theorem boundedDegreeLead_2 {κ : Type} {n g : ℕ} (M : Matrix κ (Fin n) (MvPolynomial ι ℤ))
    (hM : ∀ l j, BddDegA g (M l j))
    (τ : Fin n → κ) (i : Fin (n + 1)) : BddDegA (n * (g + n)) (lead M τ i) := by
  have h := (hB ι (Fin i) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)) fun _ _ => hM _ _
  rw [Fintype.card_fin] at h
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.is_lt
  exact boundedDegree hB h (Nat.mul_le_mul hi (Nat.add_le_add_left hi g))
end Laws
variable {σ : Type} [DecidableEq σ] {s s' r r' W : ℕ} (hB : PolyBounds)
include hB
/-- 用归纳法证明BddDegA。 -/
theorem boundedDegreeForms (κ : EtaleCoordinates σ s s' r) (hL : κ.ShiftCond W) (l : σ ⊕ Fin r) (c : Fin (s + r)) :
    BddDegA (W + 2) (κ.fmA (mvPolyAux_83 (σ ⊕ Fin r) s s' r') l c) := by
  have hcol : ∀ l, BddDegA 1 (Fin.append ((mvPolyAux_83 (σ ⊕ Fin r) s s' r').V l)
      (fun j => if l = .inr j then (1 : MvPolynomial (ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') ℤ) else 0) c) := by
    intro l
    induction c using Fin.addCases with
    | left a => rw [Fin.append_left]; exact boundedDegreeMvPoly hB _
    | right j =>
      rw [Fin.append_right]
      split_ifs
      · exact boundedDegreeMvPoly_2 hB 1
      · exact boundedDegreeMvPoly_3 hB 1
  have he : ∀ l, BddDegA W ((κ.e l : ℤ) : MvPolynomial (ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') ℤ) := fun l =>
    boundedDegreeMvPoly_19 hB _ ((hL.1 l).trans Nat.lt_two_pow_self.le)
  simp only [EtaleCoordinates.fmA]
  split_ifs
  · rw [sub_eq_add_neg]
    exact boundedDegree_6 hB (boundedDegree_3 hB (he _) (hcol _))
        (boundedDegree_5 hB (boundedDegree_3 hB (he _) (hcol _)))
  · exact boundedDegree hB (hcol l) (by omega)
/-- 由hB推出BddDegA等条件同时成立。 -/
theorem boundedDegreeMvPoly_32 (κ : EtaleCoordinates σ s s' r) (hL : κ.ShiftCond W) :
    (∀ i, BddDegA ((s + r) * (W + 2 + (s + r))) (κ.mvPolyAux_31 (mvPolyAux_83 (σ ⊕ Fin r) s s' r') i)) ∧
    ∀ i l, BddDegA ((s + r) * (W + 2 + (s + r)))
        (adjugateEqPerm (κ.fmA (mvPolyAux_83 (σ ⊕ Fin r) s s' r')) κ.τ i l) :=
  ⟨fun i => boundedDegreeLead_2 hB _ (boundedDegreeForms hB κ hL) _ i,
    fun i _ => boundedDegreeLead_2 hB _ (boundedDegreeForms hB κ hL) _ i.succ⟩
omit [DecidableEq σ] in
/-- 由hB推出BddDegA。 -/
theorem boundedDegree_48 (κ : EtaleCoordinates σ s s' r) :
    BddDegA (s' * (1 + s')) (κ.algMap (mvPolyAux_83 (σ ⊕ Fin r) s s' r')) := by
  have h := (hB (ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') (Fin s') 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i j => (mvPolyAux_83 (σ ⊕ Fin r) s s' r').A (κ.B i) j) fun _ _ =>
        boundedDegreeMvPoly hB _
  rwa [Fintype.card_fin] at h
omit [DecidableEq σ] in
/-- 用归纳法证明BddDegA。 -/
theorem boundedDegreeGtSnoc (κ : EtaleCoordinates σ s s' r) (a : Fin r') (l : σ ⊕ Fin r) :
    BddDegA ((s' + 1) * (1 + (s' + 1))) (lead
        (Matrix.of fun l' => Fin.snoc (α := fun _ => MvPolynomial
      (ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') ℤ) ((mvPolyAux_83 (σ ⊕ Fin r) s s' r').A l')
        ((mvPolyAux_83 (σ ⊕ Fin r) s s' r').ν l' a)) (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l)
            (Fin.last _)) := by
  refine boundedDegreeLead_2 hB _ (fun l' j => ?_) _ _
  induction j using Fin.lastCases with
  | last => simp only [Matrix.of_apply, Fin.snoc_last]; exact boundedDegreeMvPoly hB _
  | cast j => simp only [Matrix.of_apply, Fin.snoc_castSucc]; exact boundedDegreeMvPoly hB _
/-- 由多项式不等式推出该结论。 -/
theorem sqrtBd [Fintype σ] (κ : EtaleCoordinates σ s s' r) (D l' : ℕ) (hs : s' ≤ s + r)
    (hN : card (σ ⊕ Fin r) = s + r)
    (hL : κ.ShiftCond W) :
    let z := mvPolyAux_83 (σ ⊕ Fin r) s s' r'
    let b := arithAbelianHeights_6 (s + r) W D l'
    (∀ i, BddDegA b (κ.mvPolyAux_31 z i)) ∧ BddDegA b (κ.algMap z) ∧
      (∀ i, BddDegA b (κ.evalE2 z i).1 ∧ BddDegA b (κ.evalE2 z i).2.1) ∧
      BddDegA b (κ.mvP4 z D W l').1 ∧ BddDegA b (κ.mvP4 z D W l').2.1 := by
  intro z b
  set N := s + r with hXEq_2
  have hQ : (N + 2) * (W + N + 2) ≤ b := Nat.le_mul_of_pos_right _ (by omega)
  have hP : N * (W + 2 + N) ≤ b := le_trans (Nat.mul_le_mul (by omega) (by omega)) hQ
  have h1 : 1 ≤ b := le_trans (by nlinarith) hQ
  have hbase : s' * (1 + s') ≤ b := le_trans (Nat.mul_le_mul hs (by omega)) hP
  have hAddEqBy_10 : W + (s' + 1) * (1 + (s' + 1)) ≤ b := by
    have : (s' + 1) * (1 + (s' + 1)) ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
    exact le_trans (by nlinarith) hQ
  have hRealEqTrue : N + N * (W + 2 + N) ≤ b := le_trans (by nlinarith) hQ
  have hSphereMem : D * (N * 1) + l' * (N * (W + 2 + N)) ≤ b := by
    have h2 : N * (W + 2 + N) ≤ (N + 2) * (W + N + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : N * 1 ≤ (N + 2) * (W + N + 2) := by nlinarith
    have hb : b = (N + 2) * (W + N + 2) * (D + l' + 2) := rfl
    rw [hb]
    nlinarith [Nat.mul_le_mul_left D h3, Nat.mul_le_mul_left l' h2]
  have hden : l' * (N * (W + 2 + N)) ≤ b := le_trans (by omega) hSphereMem
  obtain ⟨sumApply, hminAux⟩ := boundedDegreeMvPoly_32 (r' := r') hB κ hL
  have honeA : BddDegA b (1 : MvPolynomial (ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') ℤ) := boundedDegreeMvPoly_2 hB b
  have hx : ∀ l, BddDegA b (z.x l) := fun l => boundedDegree hB (boundedDegreeMvPoly hB _) h1
  refine ⟨fun i => boundedDegree hB (sumApply i) hP, boundedDegree hB (boundedDegree_48 hB κ) hbase, fun i =>
      ?_, ?_, ?_⟩
  · rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | _ | j
    · exact ⟨honeA, honeA⟩
    · exact ⟨hx l, honeA⟩
    · exact ⟨honeA, hx l⟩
    · exact ⟨boundedDegreeMvPoly_3 hB b, honeA⟩
    · refine ⟨?_, boundedDegree hB (sumApply _) hP⟩
      dsimp only [EtaleCoordinates.evalE2]
      split_ifs
      · exact boundedDegree hB (hminAux _ _) hP
      · exact boundedDegreeMvPoly_3 hB b
    · refine ⟨boundedDegree hB (boundedDegree_3 hB (g := W) ?_ (boundedDegreeGtSnoc hB κ a l)) hAddEqBy_10,
        boundedDegree hB (boundedDegree_48 hB κ) hbase⟩
      split_ifs
      · exact boundedDegreeMvPoly_19 hB _ ((hL.1 _).trans Nat.lt_two_pow_self.le)
      · exact boundedDegreeMvPoly_2 hB W
    · refine ⟨?_, boundedDegree hB (sumApply _) hP⟩
      dsimp only [EtaleCoordinates.evalE2]
      split_ifs
      · exact boundedDegreeMvPoly_3 hB b
      · exact boundedDegree hB (hminAux _ _) hP
    · exact ⟨honeA, honeA⟩
    · refine ⟨boundedDegree hB (sumApply _) hP,
          boundedDegree hB (boundedDegree_3 hB (g := N) ?_ (sumApply _)) hRealEqTrue⟩
      split_ifs
      · have h := boundedDegreeMvPoly_19 hB (ι := ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') (g := N) (2 ^ N) (by simp)
        push_cast at h
        exact h
      · exact boundedDegreeMvPoly_2 hB N
  · have hprodA := ((hB (ArHyperbolicCarrier (σ ⊕ Fin r) s s' r') (σ ⊕ Fin r) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ (fun l => z.x l) fun l _ => boundedDegreeMvPoly hB _).2
    rw [Finset.card_univ, hN] at hprodA
    exact boundedDegree hB (boundedDegree_3 hB (boundedDegree_4 hB hprodA D)
        (boundedDegree_4 hB (sumApply _) l')) hSphereMem
  · exact boundedDegree hB (boundedDegree_4 hB (sumApply _) l') hden
end EtaleCoordinatesCardCond_2
/-- 由整数约束推出该结论。 -/
theorem cardCardCongr : EtaleCoordinatesCardCond_2 := by
  intro hB σ _ _ s s' r r' D W l' κ hs hL
  have hN : card (σ ⊕ Fin r) = s + r := by
    simpa using (Fintype.card_congr κ.τ).symm
  have hN' : card σ + r = s + r := by simpa using hN
  rw [hN']
  exact EtaleCoordinatesCardCond_2.sqrtBd hB κ D l' (by omega) hN hL
end Arithmetic.VariantsCore.PrAxioms.MatFld
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MatFld
open MvPolynomial Arithmetic.V.EffectiveForm Matrix
open Fintype (card)
namespace MatrixMvPolyCond_2
variable {ι τ K : Type} [Fintype ι] [DecidableEq ι] [Field K]
/-- 改写后证明求值恒等式。 -/
theorem aevalEqMatrix (w : τ → K) (M : Matrix ι ι (MvPolynomial τ ℤ)) :
    aeval w M.det = (M.map (aeval w)).det := by
  rw [AlgHom.map_det]
  rfl
omit [Fintype ι] in
/-- 改写后证明BddDegA。 -/
theorem boundedDegreeUpdateCol {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (b : ι → MvPolynomial τ ℤ) (j : ι)
    (hM : ∀ i k, BddDegA g (M i k)) (hb : ∀ i, BddDegA g (b i)) (i k : ι) :
    BddDegA g (M.updateCol j b i k) := by
  rw [updateCol_apply]
  split_ifs
  · exact hb i
  · exact hM i k
/-- 由多项式不等式推出BddDegA。 -/
theorem boundedDegreeCard (hL : PolyBounds) {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (hM : ∀ i k, BddDegA g (M i k)) :
    BddDegA ((card ι + 1) * (g + card ι + 1)) M.det := by
  have h := (hL τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM
  refine (hL τ ι _ _ M.det 0).1 ?_ h
  nlinarith
/-- 由hvAux推出A.det非零。 -/
theorem matNeZero4 (A : Matrix ι ι K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨v, hvAux, hAv⟩ := exists_mulVec_eq_zero_iff.2 h
  exact hvAux (hA v hAv)
/-- 改写后证明乘积恒等式。 -/
theorem detEqUpdateCol (A : Matrix ι ι K) (c y : ι → K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0)
    (hy : A *ᵥ y = c)
    (j : ι) : A.det * y j = (A.updateCol j c).det := by
  have h : A.det • y = A.cramer c := by
    have := hA (A.det • y - A.cramer c)
    rw [mulVec_sub, mulVec_smul, mulVec_cramer, hy, sub_self] at this
    exact sub_eq_zero.1 (this rfl)
  rw [← cramer_apply, ← h]
  rfl
end MatrixMvPolyCond_2
open MatrixMvPolyCond_2 in
/-- 用外延性验证MatrixMvPolyCond_2。 -/
theorem matrixEq_53 : MatrixMvPolyCond_2 := by
  intro hL g ι τ K _ _ _ w M b y hM hb hinj hy j
  set A := M.map (aeval w)
  have hmul : ∀ u : ι → K, A *ᵥ u = fun i => ∑ k, aeval w (M i k) * u k := fun u => by
    ext i
    simp [A, mulVec, dotProduct]
  have hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0 := fun u hu =>
    hinj u fun i => by rw [← congrFun (hmul u) i, hu]; rfl
  refine ⟨(M.updateCol j b).det, M.det, boundedDegreeCard hL _ (boundedDegreeUpdateCol M b j hM hb),
      boundedDegreeCard hL M hM, ?_, ?_⟩
  · rw [aevalEqMatrix]
    exact matNeZero4 A hA
  · rw [aevalEqMatrix, aevalEqMatrix, Matrix.map_updateCol]
    exact detEqUpdateCol A _ y hA (by rw [hmul]; ext i; exact hy i) j
end Arithmetic.VariantsCore.PrAxioms.MatFld
end
end
end

/- P.M98817 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
section
noncomputable section
namespace Arithmetic.One
open MvPolynomial APF APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.V.UniformlyEncardCond
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
open Arithmetic.V.TaylorExpansionCore (IsPointAux)
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (mvPolyWittVector)
open APF.ResGeo (PFC)
section CharZeroDerivationCond
variable {γ ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
/-- 由congr_fun推出evalAt恒等式。 -/
theorem wittVectorEqDerivation (c : γ → S) (x : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) : f (evalAt c x P) =
    evalAt (f ∘ c) (f ∘ x) P :=
  RingHom.congr_fun (derivationEq_2 f c x) P
/-- 用归纳法证明eval₂恒等式。 -/
theorem evalEqZero_26 (c : γ → S) (x : ι → S') (P : MvPolynomial (γ ⊕ ι) ℤ) : eval₂ f x (subst c P) =
    evalAt (f ∘ c) x P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [eq_intCast C a, subst, map_intCast, map_intCast, ← coe_eval₂Hom, map_intCast]
  | add P Q hP hQ => simp only [subst, map_add, eval₂_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul, eval₂_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [evalAt]
/-- 用归纳法证明subst恒等式。 -/
theorem unfoldMvPolyGt (c : γ → S) (P : MvPolynomial (γ ⊕ ι) ℤ) : (subst c P).map f =
    subst (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at *
    rw [hP]
    rcases v with v | v <;> simp
/-- 用归纳法证明pderiv恒等式。 -/
theorem pderivEqAeval_2 (c : γ → S) (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) : pderiv l (subst c P) =
    subst c (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul, map_add, Derivation.leibniz, smul_eq_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [pderiv_X, Pi.single_apply, apply_ite (aeval _)]
/-- 用外延性验证eval₂恒等式。 -/
theorem evalEqMatrix_3 {σ ν : Type} [Fintype ν] [DecidableEq ν] (c : γ → S) (x : σ ⊕ ν → S')
    (ρ : ν → MvPolynomial (γ ⊕ σ ⊕ ν) ℤ) : eval₂ f x (matrixDependent fun i => subst c (ρ i)) =
      (Matrix.of fun i j => evalAt (f ∘ c) x (pderiv (.inr (.inr j)) (ρ i))).det := by
  rw [matrixDependent, ← coe_eval₂Hom, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j =>
      (congrArg (eval₂ f x) (pderivEqAeval_2 c _ _)).trans (evalEqZero_26 f c x _))
/-- 改写后证明IsPointAux。 -/
theorem isPointGt {Φ : Type} {s : ℕ} {𝓜 : BinGauss γ s Φ Unit} {c : γ → S} {T : Fin s → S} {Θ : S}
    {v : Φ → S}
    (h : IsPointAux 𝓜 c T Θ v) : IsPointAux 𝓜 (f ∘ c) (f ∘ T) (f Θ) (f ∘ v) := by
  have root : ∀ a, f (evalOver c T Θ a) = evalOver (f ∘ c) (f ∘ T) (f Θ) a := fun a => by
    rw [evalOver, Polynomial.hom_eval₂, derivationEq_2]
    rfl
  exact ⟨wittVectorEqDerivation f c T _ ▸ h.1.map f, by rw [← root, h.2.1, map_zero],
    fun g => by rw [← root, ← h.2.2, map_mul, wittVectorEqDerivation]; rfl⟩
/-- 由hg推出AevalCond_2。 -/
theorem wittVectorGt {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (h : AevalCond_2 I c) :
    AevalCond_2 I (f ∘ c) := fun g hg => by
  have := congrArg f.toIntAlgHom (h g hg)
  rwa [map_zero, comp_aeval_apply] at this
/-- 逐点验证evalAt恒等式。 -/
theorem derivationEq_8 {σ ν : Type} (c : γ → S) (x : σ ⊕ ν → S) (R : MvPolynomial (γ ⊕ σ) ℤ) :
    evalAt c x (rename (Sum.map id .inl) R) = evalAt c (x ∘ .inl) R := by
  rw [evalAt, coe_eval₂Hom, eval₂_rename]
  exact congrArg (eval₂ _ · R) (funext fun v => by rcases v with v | v <;> rfl)
/-- 改写后证明和式恒等式。 -/
theorem derivationEq_13 {σ ν : Type} [Fintype σ] [Fintype ν] (c : γ → S) (x w : σ ⊕ ν → S)
    (R : MvPolynomial (γ ⊕ σ) ℤ) :
    ∑ l, evalAt c x (pderiv (.inr l) (rename (Sum.map id .inl) R)) * w l =
      ∑ l, evalAt c (x ∘ .inl) (pderiv (.inr l) R) * w (.inl l) := by
  classical
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (f := fun l : ν => _) fun l _ => ?_, add_zero]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [← derivationEq_8, ← pderiv_rename (Sum.map_injective.2
        ⟨Function.injective_id, Sum.inl_injective⟩)]
    rfl
  · rw [pderiv_eq_zero_of_notMem_vars fun h => ?_, map_zero, zero_mul]
    obtain ⟨_ | _, -, e⟩ := mem_vars_rename _ _ h <;> cases e
/-- 改写后证明乘积恒等式。 -/
theorem IdealSpanCond.spec {Φ : Type} {v : Φ → S} {b : Bool} {μ : Option (Φ × (Bool × Bool → ℤ))}
    {y : S × S × ℤ × ℤ}
    (h : IdealSpanCond v b μ y) (u : Bool × Bool → Sˣ) :
    y.2.1 * μ.elim 0 (wittVector_13 v u) = y.1 *
        (u (false, b) ^ y.2.2.1 * u (true, b) ^ y.2.2.2 : Sˣ) := by
  have one : ∀ i (a : ℤ), ∏ j, u j ^ (Pi.single i a : Bool × Bool → ℤ) j = u i ^ a := fun i a => by
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero]) (by simp),
        Pi.single_eq_same]
  rcases μ with _ | μ
  · rw [show y.1 = 0 from h, zero_mul]
    exact mul_zero _
  · simp only [Option.elim, wittVector_13, h.2, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, one,
        ← mul_assoc, h.1]
/-- 化简后证明μ.elim恒等式。 -/
theorem elimEq_4 {Φ η : Type} [Fintype η] (v : Φ → S) (u : η → Sˣ) (μ : Option (Φ × (η → ℤ))) :
    f (μ.elim 0 (wittVector_13 v u)) = μ.elim 0
        (wittVector_13 (f ∘ v) fun j => Units.map (f : S →* S') (u j)) := by
  rcases μ with _ | μ
  · exact map_zero f
  · simp only [Option.elim, wittVector_13, map_mul, ← map_zpow, ← map_prod, Units.coe_map,
        MonoidHom.coe_coe, Function.comp]
/-- 验证乘积恒等式。 -/
theorem telescope : ∀ {r : ℕ} (P : Fin (r + 1) → S) (π : Fin r → S),
    (∀ j, P j.castSucc * π j = P j.succ) →
    P 0 * ∏ j, π j = P (Fin.last r)
  | 0, P, _, _ => by simp
  | r + 1, P, π, h => by
    rw [Fin.prod_univ_castSucc, ← mul_assoc, show P 0 = (P ∘ Fin.castSucc) 0 from rfl,
      telescope (P ∘ Fin.castSucc) (fun j => π j.castSucc) fun j => h j.castSucc]
    exact h (Fin.last r)
end CharZeroDerivationCond
/-- 逐点验证所需的R'存在。 -/
theorem wittVectorEq_14 (hS : PrimeCharPCond_2) {p : ℕ} [Fact p.Prime] {K ζ : Type} [Field K] [CharP K p]
    {n : ℕ} {k : ℝ} (a : ζ → ℤ)
    {R : psIdl K fun _ : ζ => n} (hR : R ∈ smDep p _ K 1 k) : ∃ R' ∈ smDep p (fun _ : ζ => n) K 1 k,
      ∀ (S : Type) [CommRing S] [Algebra K S] (z : Pt p ζ S), ev K _ z R' =
          ev K _ (fun i => (a i : WittVector p S) * z i) R := by
  obtain ⟨-, -, -, gen, int, -, mul, sub⟩ := hS p K n ζ _ (aevalId p (fun _ : ζ => n) K)
  obtain ⟨R', h₁, h₂⟩ := sub ζ (fun i => (a i : WittVector p _) * aevalId p (fun _ : ζ => n) K i) 1 k
    (fun i => mul 0 1 _ _ (by simpa using int (a i)) (by simpa using gen i)) ⟨R, hR, rfl⟩
  refine ⟨R', by simpa using h₁, fun S _ _ z => ?_⟩
  rw [show R' = ev K _ (fun i => (a i : WittVector p _) * aevalId p (fun _ : ζ => n) K i) R from
      (depEqQ R').symm.trans h₂, sfE]
  refine congrArg (aeval · R) (funext fun v => ?_)
  have e : WittVector.truncate n (WittVector.map
      (ev K (fun _ : ζ => n) z : (psIdl K fun _ : ζ => n) →+* S)
      (aevalId p (fun _ : ζ => n) K v.1.1)) =
      WittVector.truncate n (z v.1.1) := TruncatedWittVector.ext fun j => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, aevalId,
        WittVector.coeff_mk, dif_pos j.2]
    exact aeval_X _ _
  refine (WittVector.coeff_truncate _ ⟨_, v.2⟩).symm.trans
      (Eq.trans ?_ (WittVector.coeff_truncate _ ⟨_, v.2⟩))
  rw [Pt.map, map_mul, map_intCast, map_mul, map_mul, e]
section SubringCond
variable {σ L : Type} [Fintype σ] [DecidableEq σ] [Field L] {s s' r r' : ℕ}
/-- 逐点验证两项为零。 -/
theorem uEqZero_2 {γ : Type} {c : γ → L} {x w : σ ⊕ Fin r → L}
    {ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ}
    (hJA : IsUnit (eval x (matrixDependent fun i => subst c (ρ i)))) (h₀ : ∀ i, w (.inl i) = 0)
    (h : ∀ i, ∑ l, evalAt c x (pderiv (.inr l) (ρ i)) * w l = 0) : w = 0 := by
  have := Matrix.eq_zero_of_mulVec_eq_zero
      ((evalEqMatrix_3 (RingHom.id L) c x ρ).symm.trans_ne hJA.ne_zero)
    (v := fun j => w (.inr j))
    (funext fun i => by simpa [Fintype.sum_sum_type, h₀, Matrix.mulVec, dotProduct] using h i)
  exact funext fun l => l.rec h₀ (congrFun this)
/-- 改写后证明所需的b存在。 -/
theorem combEq {A : σ → Fin s' → L} {ν : σ → Fin r' → L} {span : σ → Fin s' ⊕ Fin r'}
    (h : IsUnit (Matrix.of fun i j => Sum.elim (A i) (ν i) (span j)).det) (y : σ → L) :
    ∃ (b : Fin s' → L) (b' : Fin r' → L), ∀ i, y i = ∑ k, A i k * b k + ∑ a, ν i a * b' a := by
  classical
  obtain ⟨d, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h) y
  refine ⟨fun k => ∑ j with span j = .inl k, d j, fun a => ∑ j with span j = .inr a, d j,
      fun i => ?_⟩
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_fiberwise _ span, Fintype.sum_sum_type]
  simp only [Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun j hj => ?_ <;>
    rw [Matrix.of_apply, (Finset.mem_filter.1 hj).2] <;> rfl
/-- 分情形证明IsAdaptedBasis。 -/
theorem inlGtElim (κ : EtaleCoordinates σ s s' r) (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' L) {W : ℕ}
    (hκ : κ.RegularCore z W) (u lam : Lˣ)
    (E : LeadCarrier (σ ⊕ Fin r) r' r → L) {e₀ : L} (he : e₀ = if κ.kind = 1 then (κ.e κ.i₀ : L) else 1)
    (he₀ : e₀ ≠ 0)
    (hE : ∀ i, (κ.evalE2 z i).2.1 * E i =
        (κ.evalE2 z i).1 * (u ^ (κ.evalE2 z i).2.2.1 * lam ^ (κ.evalE2 z i).2.2.2 : Lˣ))
    (hV : ∀ a, ∃ (b : Fin s' → L) (b' : Fin r' → L), ∀ l, z.V l a = ∑ k, z.A l k * b k + ∑ a,
        z.ν l a * b' a) :
    IsAdaptedBasis z.A z.ν (fun l a => (E (.inl (.inr (some l, a))) + κ.e l * E
        (.inl (.inr (none, a))) / u) / e₀)
      fun o => o.elim 1 (fun _ => if κ.real then 2 ^ (s + r) else 1) * E (.inr o) := by
  have u0 := u.ne_zero
  refine ⟨fun a => ?_, fun j => ?_⟩
  · let M : Matrix (σ ⊕ Fin r) (Fin (s' + 1)) L :=
        Matrix.of fun l' => Fin.snoc (α := fun _ => L) (z.A l') (z.ν l' a)
    have base : lead M (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B κ.i₀) (Fin.last s').castSucc =
        κ.algMap z :=
      congrArg Matrix.det (Matrix.ext fun i k : Fin s' => by
        change M (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B κ.i₀ i.castSucc) k.castSucc = _
        simp [M])
    obtain ⟨c, c₁, c₂, c₃⟩ := sumEq_31 M _ _ (base ▸ hκ.2.1.ne_zero)
    refine ⟨fun k => lam * c k.castSucc, fun l => ?_⟩
    have h₁ := hE (.inl (.inr (some l, .inl a)))
    have h₂ := hE (.inl (.inr (none, .inl a)))
    have h₃ := hE (.inr none)
    have h₄ := evalEq_15 M _ _ c₁ c₂ c₃ l
    rw [adjugateEqPerm, Fin.update_snoc_last, base, Fin.sum_univ_castSucc, c₁] at h₄
    simp only [EtaleCoordinates.evalE2, ← he, zpow_zero, zpow_one, one_mul, zero_mul] at h₁ h₂ h₃
    simp only [M, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last] at h₄
    simp only [h₂, h₃, Option.elim, one_mul, mul_zero, zero_div, add_zero,
        mul_left_comm _ (lam : L), ← Finset.mul_sum]
    rw [div_eq_iff he₀]
    refine mul_left_cancel₀ hκ.2.1.ne_zero (h₁.trans ?_)
    erw [h₄]
    ring
  · obtain ⟨c, c₁, c₂, c₃⟩ := sumEq_31 (κ.fmA z) κ.τ (j.natAdd s) (hκ.2.2 _).ne_zero
    have hm := evalEq_15 (κ.fmA z) κ.τ _ c₁ c₂ c₃
    choose b b' hb using hV
    obtain ⟨C, hC⟩ : ∃ C : σ ⊕ Fin r → L, ∀ l, C l =
      ∑ k, Fin.append (z.V l) (fun j => if l = .inr j then (1 : L) else 0) k * c k :=
          ⟨_, fun _ => rfl⟩
    have hF : ∀ l, ∑ k, κ.fmA z l k * c k = if κ.kind = 1 ∧
        l ≠ κ.i₀ then κ.e κ.i₀ * C l - κ.e l * C κ.i₀ else C l := by
      intro l
      simp only [EtaleCoordinates.fmA, hC]
      split_ifs
      · simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      · rfl
    refine ⟨fun k => ∑ a, b a k * c (a.castAdd r), fun k => ∑ a, b' a k * c (a.castAdd r), fun i =>
        c (i.natAdd s), c₁,
      fun i hi => c₂ _ (by simpa using hi), fun l => Eq.trans (b := C l) ?_ ?_⟩
    · have h₁ := hE (.inl (.inr (some l, .inr j)))
      have h₂ := hE (.inl (.inr (none, .inr j)))
      have h₃ := hE (.inr (some j))
      have p₀ := (hκ.2.2 (j.natAdd s).castSucc).ne_zero
      have p₁ := (hκ.2.2 (j.natAdd s).succ).ne_zero
      have idealMem : κ.polyAux_2 (s + j) = 0 ∨ C κ.i₀ = 0 := by
        rw [EtaleCoordinates.polyAux_2]
        split_ifs with h
        · have := c₃ _ h.2
          rw [Equiv.apply_symm_apply, hF, if_neg fun h => h.2 rfl] at this
          exact .inr this
        · exact .inl rfl
      simp only [EtaleCoordinates.evalE2, hm, hF, zpow_zero, mul_one, Units.val_zpow_eq_zpow_val, zpow_sub₀ u0,
          zpow_one,
        ne_eq, not_true, and_false, if_false] at h₁ h₂ h₃
      simp only [Option.elim]
      rw [mul_right_comm] at h₃
      change lead (κ.fmA z) κ.τ _ ≠ 0 at p₀
      have a₀ := zpow_ne_zero (κ.polyAux_2 (s + j)) u0
      have a₁ := zpow_ne_zero (κ.polyAux_2 (s + j + 1)) u0
      rw [eq_div_of_mul_eq p₀ h₃, eq_div_of_mul_eq p₁ ((mul_comm _ _).trans h₁),
          eq_div_of_mul_eq p₁ ((mul_comm _ _).trans h₂)]
      by_cases hk : κ.kind = 1
      · rw [if_pos hk] at he
        subst he
        by_cases hl : l = κ.i₀ <;> rcases idealMem with h | h <;>
            simp only [hk, hl, h, true_and, if_true, if_false,
          not_false_eq_true, zpow_zero] <;> field_simp <;> ring
      · rw [if_neg hk] at he
        simp only [hk, he, false_and, if_false]
        field_simp
        ring
    · rw [hC, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, hb, add_mul, Finset.sum_add_distrib,
          Finset.sum_mul, Finset.mul_sum,
        mul_assoc]
      rw [Finset.sum_comm, Finset.sum_comm (γ := Fin s)]
      rcases l with l | l <;> simp
end SubringCond
end Arithmetic.One
end
end
section
noncomputable section
namespace Arithmetic.One
open MvPolynomial APF APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.V.UniformlyEncardCond
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
open Arithmetic.V.TaylorExpansionCore (IsPointAux)
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (mvPolyWittVector)
open APF.ResGeo (PFC)
/-- 整理多项式得幂恒等式。 -/
theorem powEq_162 {S : Type} [CommRing S] {U Λ : Sˣ} {P P' X π β : S} {a a' : ℤ} {l θ N : ℕ}
    (hP : IsUnit P)
    (h₁ : P * (U ^ a : Sˣ) * π = P' * (U ^ a' : Sˣ))
    (h₂ : P ^ l * β = X * P' ^ l * (U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) : Sˣ)) :
        β * Λ ^ θ * U ^ N = X * π ^ l := by
  refine (((hP.mul (U ^ a).isUnit).pow l).mul_right_inj).1 ?_
  have e : U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) * ((U ^ a) ^ l * U ^ N * Λ ^ θ) =
      (U ^ a') ^ l := by
    rw [zpow_neg, zpow_natCast, mul_mul_mul_comm, inv_mul_cancel, mul_one, ← zpow_natCast,
        ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
    congr 1
    ring
  generalize U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) = Z at h₂ e
  have e' := congrArg Units.val e
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at e'
  rw [mul_left_comm _ X, ← mul_pow, h₁, mul_pow, mul_pow, ← e']
  linear_combination (((U ^ a : Sˣ) : S) ^ l * U ^ N * Λ ^ θ) * h₂
/-- 分情形证明该结论。 -/
theorem cardCardSum : EtaleCoordinatesCond_6 := by
  classical
  intro hS _ naturalAux_51 toBlocksAux_2 hT σ γ Φ ψ _ _ s r r' K δ l y l' 𝓛 𝓜 𝒩 j I D W hr hK hy hl elimSym_2 p _ hp c hc
      Ω _ _ T Θ v hptAux hinj
  have hCardEqBy_13 : Fintype.card (σ ⊕ Fin r) ≤ K := by
    rwa [Fintype.card_sum, ← Fintype.card_congr 𝒩.ε, Fintype.card_fin, Fintype.card_fin]
  have two : 0 < 2 ^ l := by positivity
  have SupportMonomialCond_2 : K * D ≤ W := Nat.mul_le_mul_right D (Nat.le_mul_of_pos_right K two)
  have K1 : 1 ≤ K := by omega
  have D2 : 2 ≤ D := by omega
  have hPowEqLeMulOfPosLeft : D ≤ W := (Nat.le_mul_of_pos_left D K1).trans SupportMonomialCond_2
  have weierstrassCurve_30 : W ≤ K * W := Nat.le_mul_of_pos_left W K1
  have hCardEqMulLeMul_4 : Fintype.card (σ ⊕ Fin r) * (D + 1) ≤ 2 * W :=
      (Nat.mul_le_mul hCardEqBy_13 (by omega : D + 1 ≤ 2 * D)).trans (by linarith)
  let φ := WittVector.map (p := p) (algebraMap (PFC p) Ω)
  let cc := WittVector.constantCoeff (p := p) (R := Ω)
  have name : ∀ {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (v : Φ → S) (o : Option Φ),
      f (o.elim 0 v) = o.elim 0 (f ∘ v) := fun f v o => o.rec (map_zero f) fun _ => rfl
  obtain ⟨⟨-, a₂, a₃, -, a₅, -⟩, ⟨-, -, -, a₇, -⟩, a₈⟩ := elimSym_2 _ _ T Θ v (wittVectorGt φ hc) hptAux
  obtain ⟨⟨b₁, -, b₃, b₄, hLe_60, b₆⟩, ⟨-, -, hPowEqPowLeOne, -, b₈, hPowEqNormIff⟩, -⟩ :=
    elimSym_2 _ _ _ _ _ (wittVectorGt cc (wittVectorGt φ hc)) (isPointGt cc hptAux)
  simp only [PrimeSubfieldCond.map, ← name cc] at a₂ a₃ a₅ a₇ b₁ b₃ b₄ hLe_60 b₆ hPowEqPowLeOne b₈ hPowEqNormIff
  set x : Pt p (σ ⊕ Fin r) Ω := fun l => (𝒩.name.x l).elim 0 v
  have mvPolyAddBound : ∀ P, mvPolyWittVector p (PFC p) x (subst (c ∘ j) P) = evalAt (φ ∘ c ∘ j) x P := evalEqZero_26 φ _ x
  obtain ⟨Q, hQ⟩ := naturalAux_51 p (PFC p) σ (Fin r) (fun i => subst (c ∘ j) (𝓛.ρ i)) K δ l y
      (by simpa using hr) hCardEqBy_13
    (fun i => by
      have := (a₃ i).2
      rwa [Function.comp_assoc, ← unfoldMvPolyGt, totalDegree, support_map_of_injective _
        (WittVector.map_injective _ (algebraMap (PFC p) Ω).injective)] at this)
    ((mul_comm _ _).trans_le ((Nat.mul_le_mul (Nat.le_mul_of_pos_left _ K1) D2).trans hp.le)) hy
  rw [Fintype.card_fin, ← hl] at hQ
  let P : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
      Sum.elim (fun i => rename (Sum.map id .inl) (𝓛.R i)) 𝓛.ρ
  have mem : ∀ i, Sum.inl i ∉ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) →
      i ∉ Finset.univ.map 𝓛.e := fun i h h' => h (by simpa using h')
  have gateAux := toBlocksAux_2 p (2 ^ l) (PFC p) Ω _ _ (Finset.univ.map (𝓛.e.trans Function.Embedding.inl))
    (fun i => subst (c ∘ j) (P i)) x (fun l k => (x l).coeff 0 * cc ((𝒩.name.A l k).elim 0 v))
    (by
      rintro (i | i) hi k _ <;> rw [mvPolyAddBound] <;> refine congrArg (WittVector.coeff · k) ?_
      exacts [(derivationEq_8 _ _ _).trans (a₅ i (mem i hi)), (a₃ i).1])
    (by
      have e : ∀ P, aeval (fun l => (x l).coeff 0) (subst (WittVector.constantCoeff ∘ c ∘ j) P) =
          evalAt ((cc ∘ φ ∘ c) ∘ j) (fun l => cc (x l)) P := evalEqZero_26 _ _ _
      simp only [AevalPderivCond, unfoldMvPolyGt, pderivEqAeval_2, e]
      refine ⟨?_, fun w h₀ h => uEqZero_2 b₄
          (congrFun (Matrix.eq_zero_of_mulVec_eq_zero b₆.ne_zero
        (v := fun i => w (.inl i)) (funext fun i => ?_))) fun i => ?_⟩
      · rintro (i | i) hi
        exacts [(derivationEq_8 _ _ _).trans (hLe_60 i (mem i hi)), (b₃ i).1]
      · by_cases hi : i ∈ Finset.univ.map 𝓛.e
        · simpa [Matrix.mulVec, dotProduct, -Finset.mem_map, hi] using h₀ (.inl i)
              (by simpa using hi)
        · have := h (.inl i) (by simpa using hi)
          simp only [mul_comm (w _)] at this
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, if_neg hi]
          exact (derivationEq_13 _ _ _ _).symm.trans this
      · exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (h (.inr i) (by simp)))
    (by
      have ex : ∀ l : Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))), ∃ i,
          .inl (𝓛.e i) = l.1 :=
        fun l => let ⟨i, _, h⟩ := Finset.mem_map.1 l.2; ⟨i, h⟩
      choose g hg using ex
      let G : (inrE fun _ : Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) =>
          2 ^ l + 1) →
        inrE fun _ : Fin 𝓛.s => 2 ^ l + 1 := fun w => ⟨(g w.1.1, w.1.2), w.2⟩
      have inj : Function.Injective G := fun w w' h => Subtype.ext (Prod.ext
        (Subtype.ext ((hg _).symm.trans ((congrArg (fun t => Sum.inl (𝓛.e t.1.1)) h).trans (hg _))))
            (congrArg (·.1.2) h))
      intro A A' h
      refine rename_injective G inj (hinj ?_)
      have e : (fun w => (T w.1.1).coeff w.1.2) ∘ G = fun w => (x w.1.1).coeff w.1.2 :=
        funext fun w => congrArg (·.coeff w.1.2) ((a₂ _).symm.trans (congrArg x (hg _)))
      rw [ev, aeval_rename, aeval_rename, e]
      exact h)
    (by
      simp only [pderivEqAeval_2, mvPolyAddBound]
      rintro (i | i) hi k
      · exact (Finset.sum_congr rfl fun l _ => congrArg (· * _) (wittVectorEqDerivation cc _ _ _)).trans
          ((derivationEq_13 _ _ _ _).trans (b₈ k i (mem i hi)))
      · exact (Finset.sum_congr rfl fun l _ => congrArg (· * _) (wittVectorEqDerivation cc _ _ _)).trans
            (hPowEqPowLeOne k i))
  obtain ⟨Q', hSubfieldName_2, hSubfieldName, hR⟩ := hT p (2 ^ l) (PFC p) Ω σ _ r' r D W l' _ Q x
      (fun l k => cc ((𝒩.name.A l k).elim 0 v))
    (fun q => (𝒩.name.ν q.1 q.2).elim 0 v) hQ (fun i => (mvPolyAddBound _).trans (a₃ i).1)
    (by
      refine ne_of_eq_of_ne ?_ b₄.ne_zero
      exact (eval₂_comp_left cc φ x _).trans
          ((evalEqMatrix_3 _ _ _ _).trans (evalEqMatrix_3 (RingHom.id Ω) _ _ _).symm))
    (fun l => (b₁ l).ne_zero) gateAux
    (fun i a => by
      simp only [pderivEqAeval_2, mvPolyAddBound, mul_assoc]
      exact (map_sum cc _ _).symm.trans ((congrArg cc (a₇ a i)).trans (map_zero cc)))
    (combEq hPowEqNormIff)
  obtain ⟨-, -, -, gen, -, -, -, sub⟩ := hS p (PFC p) (2 ^ l + 1) Φ Ω v
  have ins : ∀ o : Option Φ, OfEquivEquivCond p (PFC p) (2 ^ l + 1) v (1 : ℕ) (o.elim 0 v) := fun o =>
    o.rec (fun _ _ => by simp) fun a => by simpa using gen a
  obtain ⟨Q₀, hElimName, e₁⟩ := sub _ (Sum.elim x fun q => (𝒩.name.ν q.1 q.2).elim 0 v) 1 _
    (fun i => i.rec (fun _ => ins _) fun _ => ins _) ⟨Q', hSubfieldName_2, rfl⟩
  change ev _ _ v Q₀ = ev _ _ _ Q' at e₁
  refine ⟨Q₀, depIffSupp.2 fun a ha => (depIffSupp.1 hElimName a ha).trans ?_, e₁ ▸ hSubfieldName, fun f => ?_⟩
  · rw [Nat.cast_one, one_mul]
    exact Nat.cast_le.2 (by linarith)
  obtain ⟨L₁, L₂, L₃⟩ := (a₈ f).1.1
  generalize hκ : 𝒩.chartA f = κ at L₁ L₂ L₃
  have e0 : ¬ (p : ℤ) ∣ if κ.kind = 1 then κ.e κ.i₀ else 1 := fun h => by
    split_ifs at h with hk
    · exact L₃ hk (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h ((L₁ _).trans_lt hp))
    · exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 h))
  obtain ⟨R, hHformKind, hform⟩ := hR κ.e (if κ.kind = 2 then 1 else 0) (κ.valuationEqOne_2 D W) _ (by
    rcases (by omega : κ.kind = 0 ∨ κ.kind = 1 ∨ κ.kind = 2) with h | h | h <;> rw [EtaleCoordinates.valuationEqOne_2, h]
    exacts [.inl ⟨L₂ h, rfl, rfl⟩, .inr (.inl ⟨⟨κ.i₀, by rwa [if_pos h] at e0⟩, rfl, rfl⟩),
        .inr (.inr ⟨rfl, rfl⟩)]) e0
  obtain ⟨R', hHR_3, hR'⟩ := wittVectorEq_14 hS
    (Sum.elim 1 fun o : Option (Fin r) => o.elim 1 fun _ => if κ.real then 2 ^ (s + r) else 1) hHformKind
  refine ⟨R', depIffSupp.2 fun a ha => (depIffSupp.1 hHR_3 a ha).trans (Nat.cast_le.2 ?_),
      fun Ω' _ _ _ _ u => ?_⟩
  · have := (Finset.sum_le_card_nsmul _ _ W fun l _ => L₁ l).trans (Nat.mul_le_mul_right W hCardEqBy_13)
    linarith
  clear gateAux hR hQ gen sub ins a₂ a₃ a₅ a₇ a₈ b₁ b₃ b₄ hLe_60 b₆ hPowEqPowLeOne b₈ hPowEqNormIff mem mvPolyAddBound hinj hy hl
      naturalAux_51 toBlocksAux_2 hT
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap (PFC p) Ω').injective p
  let χ := WittVector.map (p := p) (algebraMap Ω Ω')
  let cc' := WittVector.constantCoeff (p := p) (R := Ω')
  have sat := wittVectorGt χ (wittVectorGt φ hc)
  obtain ⟨⟨c₁, -⟩, -, c₂⟩ := elimSym_2 _ _ _ _ _ sat (isPointGt χ hptAux)
  obtain ⟨⟨d₁, -, -, d₂, -⟩, ⟨-, d₃, rat4, hRedEq_3, -, rationalAux_5⟩, hIntegralEq_2⟩ :=
    elimSym_2 _ _ _ _ _ (wittVectorGt cc' sat) (isPointGt cc' (isPointGt χ hptAux))
  obtain ⟨reg, hβ, hE⟩ := c₂ f
  obtain ⟨hCc_2, -, dist12⟩ := hIntegralEq_2 f
  rw [hκ] at reg hβ hE hCc_2 dist12
  replace hβ := hβ.spec u
  replace hE := fun i => (hE i).spec u
  have ad := inlGtElim κ _ hCc_2 _ _ _ (e₀ := ((if κ.kind = 1 then κ.e κ.i₀ else 1 : ℤ) : Ω'))
      (by split_ifs <;> simp)
    (fun h => e0 ((CharP.intCast_eq_zero_iff Ω' p _).1 h))
    (fun i => (dist12 i).spec fun j => Units.map (cc' : _ →* Ω') (u j)) fun a => by
      generalize (𝒩.name.map fun o => o.elim 0 (cc' ∘ χ ∘ v)) = z at d₁ d₂ d₃ rat4 hRedEq_3 rationalAux_5
      obtain ⟨b, b', h⟩ := combEq rationalAux_5 fun i => z.V (.inl i) a
      refine ⟨b, b', fun l => sub_eq_zero.1 ((mul_eq_zero.1 (congrFun (uEqZero_2 d₂
        (w := fun l => z.x l * (z.V l a - (∑ k, z.A l k * b k + ∑ a, z.ν l a * b' a)))
        (fun i => by rw [← h, sub_self, mul_zero]) fun i => ?_) l)).resolve_left (d₁ l).ne_zero)⟩
      simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← mul_assoc _ _ (b _),
        ← mul_assoc _ _ (b' _)]
      rw [Finset.sum_comm (γ := σ ⊕ Fin r), Finset.sum_comm (γ := σ ⊕ Fin r)]
      simp only [← Finset.sum_mul, d₃ _ i, rat4 _ i, hRedEq_3 _ i, zero_mul, Finset.sum_const_zero,
          (add_zero), sub_zero]
  simp only [← elimEq_4 cc', PrimeSubfieldCond.map, ← name cc', ← name χ] at ad
  have hx : Pt.map (algebraMap Ω Ω') x = (𝒩.name.map fun o => o.elim 0 (χ ∘ v)).x :=
      funext fun l => name χ v _
  generalize (𝒩.name.map fun o => o.elim 0 (χ ∘ v)) = z at c₁ reg hβ hE hx
  obtain ⟨E, hEImpl⟩ : ∃ E, E = 𝒩.classes.evalE2 (χ ∘ v) u f := ⟨_, rfl⟩
  have hE'' : ∀ i, (𝒩.classes.z f i).elim 0 (wittVector_13 (χ ∘ v) u) = E i := fun i => by rw [hEImpl]; rfl
  simp only [hE''] at hE ad
  have h₁ : E (.inl (.inl (.inl none))) = u (false, κ.real) := by
    simpa [EtaleCoordinates.evalE2] using hE (.inl (.inl (.inl none)))
  have h₂ := fun l => hE (.inl (.inl (.inl (some l))))
  have h₃ := fun l => hE (.inl (.inl (.inr l)))
  have h₄ : E (.inr none) = u (true, κ.real) := by simpa [EtaleCoordinates.evalE2] using hE (.inr none)
  have h₅ := fun j => hE (.inr (some j))
  simp only [EtaleCoordinates.evalE2, EtaleCoordinates.mvP4, one_mul, zpow_zero, mul_one] at h₂ h₃ h₅ hβ
  generalize u (false, κ.real) = U at h₁ h₂ h₃ h₅ hβ hE ad
  generalize u (true, κ.real) = Λ at h₄ hβ hE
  clear d₁ d₂ d₃ rat4 hRedEq_3 rationalAux_5 hIntegralEq_2 c₂ hCc_2 dist12 elimSym_2 hS name hE'' sat hSubfieldName_2 hElimName hHformKind hHR_3 two SupportMonomialCond_2 K1 D2
      hPowEqLeMulOfPosLeft weierstrassCurve_30 hCardEqMulLeMul_4 hCardEqBy_13 hK hr
  clear hSubfieldName e0 L₁ L₂ L₃ hptAux hc hp hκ P Q
  let π : Option (Fin r) → WittVector p Ω' :=
      fun o => o.elim 1 (fun _ => if κ.real then 2 ^ (s + r) else 1) * E (.inr o)
  have rangeEqSub : ∀ j : Fin r, κ.mvPolyAux_31 z (j.natAdd s).castSucc * (U ^ κ.polyAux_2 (s + j) : _ˣ) * π
      (some j) =
      κ.mvPolyAux_31 z (j.natAdd s).succ * (U ^ κ.polyAux_2 (s + j + 1) : _ˣ) := fun j => by
    rw [← sub_add_cancel (κ.polyAux_2 (s + j + 1)) (κ.polyAux_2 (s + j)), zpow_add, Units.val_mul,
        ← mul_assoc (κ.mvPolyAux_31 z (j.natAdd s).succ),
      ← h₅]
    simp only [π, Option.elim]
    ring
  rw [e₁, mvPolyIteratedPreimage, hR', hform Ω' (fun l => E (.inl (.inl (.inl (some l)))))
      (fun l => E (.inl (.inl (.inr l)))) U
    (𝒩.classes.mvP4 (χ ∘ v) u f) (fun q => E (.inl (.inr q))) π
        (U.isUnit.map cc').ne_zero ?_ ?_ ?_ ?_ ?_ ?_]
  · refine congrArg (_ * ev _ _ · R) (funext ?_)
    rintro ((((_ | l) | l) | q) | (_ | j)) <;> simp [← h₁, hEImpl, π, apply_ite Int.cast] <;> rfl
  · rintro (_ | j)
    · simp only [π, h₄, Option.elim, one_mul]
      exact (Λ.isUnit.map cc').ne_zero
    · have := (reg.2.2 (j.natAdd s).succ).mul (U ^ κ.polyAux_2 (s + j + 1)).isUnit
      rw [← rangeEqSub] at this
      exact ((isUnit_of_mul_isUnit_right this).map cc').ne_zero
  · intro l
    rw [h₂, ← mul_assoc, mul_comm _ (z.x l), h₃, ← Units.val_mul, ← zpow_add]
    split_ifs <;> simp
  · intro l
    rw [hx, h₂, mul_left_comm, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul, ← zpow_natCast,
      ← zpow_natCast, ← zpow_add]
    congr 3
    omega
  · intro hε a
    have hk : κ.kind ≠ 1 := fun h => hε (by rw [h]; rfl)
    rcases a with a | j
    · simpa [EtaleCoordinates.evalE2] using hE (.inl (.inr (none, .inl a)))
    · simpa [EtaleCoordinates.evalE2, hk, (reg.2.2 _).ne_zero] using hE (.inl (.inr (none, .inr j)))
  · refine (congrArg (IsAdaptedBasis _ _ _) (funext fun o =>
        (map_mul cc' _ _).trans (congrArg (· * _) ?_))).mpr ad
    rcases o with _ | j <;> simp only [Option.elim, apply_ite cc', map_pow, map_ofNat, map_one]
  · have := telescope (fun j : Fin (r + 1) =>
        κ.mvPolyAux_31 z ⟨s + j, by omega⟩ * (U ^ κ.polyAux_2 (s + j) : _ˣ)) _ rangeEqSub
    change κ.mvPolyAux_31 z ⟨s, _⟩ * (U ^ κ.polyAux_2 s : _ˣ) * _ =
        κ.mvPolyAux_31 z (Fin.last _) * (U ^ κ.polyAux_2 (s + r) : _ˣ) at this
    rw [hx, show π none = Λ from (one_mul _).trans h₄]
    exact powEq_162 (reg.2.2 _) this hβ
end Arithmetic.One
end
end
end

/- P.M04402 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MatFld
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.PolyBounds
open Fintype (card)
namespace MvPolyQuotOfSizeCond
variable {τ Ψ : Type}
/-- 由sumAlgEquiv构造split。 -/
def split (P : MvPolynomial (τ ⊕ Ψ) ℤ) : MvPolynomial Ψ (MvPolynomial τ ℤ) :=
  sumAlgEquiv ℤ Ψ τ (rename Sum.swap P)
/-- 以求和定义domainGtForm。 -/
def domainGtForm [Fintype Ψ] (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ β ∈ (split P).support, (split P).coeff β * ∏ f, num f ^ β f * den f ^ (g - β f)
/-- 化简后证明求值恒等式。 -/
theorem evalEqAeval_10 {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q (split P) = aeval (Sum.elim w q) P := by
  have key : (eval₂Hom (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q).comp
      ((sumAlgEquiv ℤ Ψ τ).toRingHom.comp (rename Sum.swap).toRingHom) =
      (aeval (Sum.elim w q) : MvPolynomial (τ ⊕ Ψ) ℤ →ₐ[ℤ] K).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) ?_
    · simp
    · rintro (t | f) <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact RingHom.congr_fun key P
/-- 改写后证明P.totalDegree的上界。 -/
theorem logBound_6 {P : MvPolynomial (τ ⊕ Ψ) ℤ} {β : Ψ →₀ ℕ} (hβ : β ∈ (split P).support) (f : Ψ) :
    β f ≤ P.totalDegree := by
  obtain ⟨γ, hγ⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hβ)
  rw [split, sumAlgEquivEqCoeff] at hγ
  have h := totalDegreeBound _ (mem_support_iff.mpr hγ) (Sum.inl f)
  simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h
  exact h.trans (totalDegree_rename_le _ _)
/-- 用外延性验证属于support。 -/
theorem supportLeSupportCoeff_2 (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    ∑ β ∈ (split P).support, supportCoeff ((split P).coeff β) ≤ supportCoeff P := by
  classical
  set R := rename Sum.swap P
  have hinj : Set.InjOn (fun x : (_ : Ψ →₀ ℕ) × (τ →₀ ℕ) => Finsupp.sumElim x.1 x.2)
      ((split P).support.sigma fun β => ((split P).coeff β).support) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    have h1 : a = a' := by ext i; simpa using DFunLike.congr_fun h (Sum.inl i)
    have h2 : b = b' := by ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
    subst h1 h2
    rfl
  refine le_trans ?_ (supportCoeffBound_9 Sum.swap P)
  unfold supportCoeff
  rw [Finset.sum_sigma']
  calc _ = ∑ x ∈ (split P).support.sigma (fun β => ((split P).coeff β).support),
        (R.coeff (Finsupp.sumElim x.1 x.2)).natAbs :=
        Finset.sum_congr rfl fun x _ => by rw [split, sumAlgEquivEqCoeff]
    _ = ∑ y ∈ ((split P).support.sigma (fun β => ((split P).coeff β).support)).image
        (fun x => Finsupp.sumElim x.1 x.2), (R.coeff y).natAbs :=
            (Finset.sum_image (f := fun y => (R.coeff y).natAbs) hinj).symm
    _ ≤ ∑ y ∈ R.support, (R.coeff y).natAbs := by
        refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun x hx => ?_)
        rw [Finset.mem_sigma] at hx
        have h := mem_support_iff.mp hx.2
        rw [split, sumAlgEquivEqCoeff] at h
        exact mem_support_iff.mpr h
/-- 逐步推得BddDegA。 -/
theorem boundedDegreeCard_5 [Fintype Ψ] {g e : ℕ} {num den : Ψ → MvPolynomial τ ℤ}
    (hnd : ∀ f, BddDegA e (num f) ∧ BddDegA e (den f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : BddDegA g P) :
    BddDegA (g + card Ψ * (g * e)) (domainGtForm g num den P) := by
  have htermA : ∀ β ∈ (split P).support,
      BddDegA (card Ψ * (g * e)) (∏ f, num f ^ β f * den f ^ (g - β f)) := by
    intro β hβ
    have h := boundedDegreeMembership_3 Finset.univ (fun f => num f ^ β f * den f ^ (g - β f))
        (g := g * e) fun f _ => by
      have hb := boundedDegree_3 (boundedDegree_4 (hnd f).1 (β f)) (boundedDegree_4 (hnd f).2 (g - β f))
      rwa [← add_mul, Nat.add_sub_cancel' ((logBound_6 hβ f).trans hP.1)] at hb
    simpa [Finset.card_univ] using h
  have hcoeff : ∀ β, BddDegA g ((split P).coeff β) := fun β =>
    boundedDegreeSumAlgEquiv (boundedDegreeRename hP Sum.swap) β
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hcoeff β).1 (htermA β hβ).1)
  · change supportCoeff _ ≤ _
    calc supportCoeff (domainGtForm g num den P)
        ≤ ∑ β ∈ (split P).support, supportCoeff ((split P).coeff β) * 2 ^ (card Ψ * (g * e)) :=
          (supportCoeffBound _ _).trans (Finset.sum_le_sum fun β hβ =>
            (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul_left _ (htermA β hβ).2))
      _ ≤ supportCoeff P * 2 ^ (card Ψ * (g * e)) := by
          rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (supportLeSupportCoeff_2 P)
      _ ≤ 2 ^ g * 2 ^ (card Ψ * (g * e)) := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + card Ψ * (g * e)) := (pow_add _ _ _).symm
/-- 整理多项式得求值恒等式。 -/
theorem aevalEq_83 [Fintype Ψ] {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) {g : ℕ}
    {num den : Ψ → MvPolynomial τ ℤ}
    (hq : ∀ f, aeval w (den f) * q f = aeval w (num f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : P.totalDegree ≤ g) :
    aeval w (domainGtForm g num den P) = (∏ f, aeval w (den f)) ^ g * aeval (Sum.elim w q) P := by
  rw [← evalEqAeval_10, eval₂_eq', domainGtForm, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [map_mul, map_prod, ← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ((logBound_6 hβ f).trans hP)
  rw [map_mul, map_pow, map_pow, ← hq f, hm, Nat.add_sub_cancel_left]
  ring
end MvPolyQuotOfSizeCond
open MvPolyQuotOfSizeCond in
/-- 清分母后证明MvPolyQuotOfSizeCond。 -/
theorem numDen_3 : MvPolyQuotOfSizeCond := by
  intro _ g e τ Ψ K _ _ w q P Q hq hP hQ hAevalGtElim
  choose num den hnum hden hNeA hrel using hq
  have hnd : ∀ f, BddDegA e (num f) ∧ BddDegA e (den f) := fun f => ⟨hnum f, hden f⟩
  have hsize : g + card Ψ * (g * e) ≤ 2 * (g + 1) * (card Ψ * e + 1) := by
    nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le g]
  have hD : (∏ f, aeval w (den f)) ^ g ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun f _ => hNeA f)
  refine ⟨domainGtForm g num den P, domainGtForm g num den Q, boundedDegree hsize (boundedDegreeCard_5 hnd hP),
    boundedDegree hsize (boundedDegreeCard_5 hnd hQ), ?_, ?_⟩
  · rw [aevalEq_83 w q hrel hQ.1]
    exact mul_ne_zero hD hAevalGtElim
  · rw [aevalEq_83 w q hrel hQ.1, aevalEq_83 w q hrel hP.1]
    field_simp
end Arithmetic.VariantsCore.PrAxioms.MatFld
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MatFld
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.PolyBounds
open Fintype (card)
namespace NumDenCond
variable {τ Ψ : Type} [Fintype Ψ]
/-- 以求和定义domainGtForm。 -/
def domainGtForm (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (h : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ a ∈ h.support, C (h.coeff a) * (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1 1 *
    ∏ f, num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f)))
/-- 改写后证明属于a.support。 -/
theorem supportEqFinsupp {R : Type} [CommRing R] (a : τ ⊕ Ψ →₀ ℕ) (x : τ ⊕ Ψ → R) :
    ∏ i ∈ a.support, x i ^ a i =
      ((Finsupp.sumFinsuppEquivProdFinsupp a).1.prod fun i k => x (Sum.inl i) ^ k) *
        ∏ f, x (Sum.inr f) ^ a (Sum.inr f) := by
  change a.prod (fun i k => x i ^ k) = _
  obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
  rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.prod_sumElim]
  simp only [Function.comp_def, Finsupp.sumElim_inr]
  rw [Finsupp.prod_fintype p.2 _ fun _ => pow_zero _]
/-- 整理多项式得求值恒等式。 -/
theorem aevalEq_83 {R : Type} [CommRing R] {g : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g) (u : τ → R) (z : Ψ → R)
    (hz : ∀ f, aeval u (den f) * z f = aeval u (num f)) :
    aeval u (domainGtForm g num den h) = (∏ f, aeval u (den f)) ^ g * aeval (Sum.elim u z) h := by
  classical
  conv_rhs => rw [h.as_sum]
  rw [domainGtForm, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : ∀ f, a (Sum.inr f) ≤ g := fun f => (totalDegreeBound h ha _).trans hg
  have hf : ∀ f, aeval u (num f) ^ a (Sum.inr f) * aeval u (den f) ^ (g - a (Sum.inr f)) =
      z f ^ a (Sum.inr f) * aeval u (den f) ^ g := fun f => by
    rw [← hz, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hle f), mul_comm]
  simp only [map_mul, map_prod, map_pow, aeval_C, aeval_monomial, map_one, one_mul, hf]
  change _ = _ * (_ * ∏ i ∈ a.support, Sum.elim u z i ^ a i)
  rw [supportEqFinsupp, Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring
omit [Fintype Ψ] in
/-- 改写后证明BddDegA。 -/
theorem boundedDegreeMonomial {g : ℕ} {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g)
    {a : τ ⊕ Ψ →₀ ℕ}
    (ha : a ∈ h.support) : BddDegA g (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1
        (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]
    refine le_trans ?_ ((le_totalDegree ha).trans hg)
    obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
    rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sum_sumElim]
    exact Nat.le_add_right _ _
  · change supportCoeff _ ≤ _
    rw [supportCoeffLeNatAbs]
    simpa using Nat.one_le_two_pow
/-- 由boundedDegree_3推出BddDegA。 -/
theorem boundedDegreeNum {g e k : ℕ} {num den : MvPolynomial τ ℤ} (hn : BddDegA e num)
    (hd : BddDegA e den)
    (hk : k ≤ g) : BddDegA (g * e) (num ^ k * den ^ (g - k)) := by
  have := boundedDegree_3 (boundedDegree_4 hn k) (boundedDegree_4 hd (g - k))
  rwa [← add_mul, Nat.add_sub_cancel' hk] at this
/-- 逐步推得BddDegA。 -/
theorem boundedDegreeMemMul {ι σ : Type} {g G : ℕ} (s : Finset ι) (c : ι → ℤ)
    (T : ι → MvPolynomial σ ℤ)
    (hc : ∑ a ∈ s, (c a).natAbs ≤ 2 ^ g) (hT : ∀ a ∈ s, BddDegA G (T a)) :
    BddDegA (g + G) (∑ a ∈ s, C (c a) * T a) := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hT a ha).1.trans (Nat.le_add_left _ _)
  · change supportCoeff _ ≤ _
    have htermA : ∀ a ∈ s, supportCoeff (C (c a) * T a) ≤ (c a).natAbs * 2 ^ G := fun a ha => by
      refine (supportCoeffBound_2 _ _).trans ?_
      rw [C_apply, supportCoeffLeNatAbs]
      exact Nat.mul_le_mul_left _ (hT a ha).2
    calc supportCoeff (∑ a ∈ s, C (c a) * T a) ≤ ∑ a ∈ s, (c a).natAbs * 2 ^ G :=
          (supportCoeffBound _ _).trans (Finset.sum_le_sum htermA)
      _ = (∑ a ∈ s, (c a).natAbs) * 2 ^ G := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ g * 2 ^ G := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (g + G) := (pow_add _ _ _).symm
/-- 由h.support推出BddDegA。 -/
theorem boundedDegreeCard_5 {g e : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    (hnd : ∀ f, BddDegA e (num f) ∧ BddDegA e (den f)) {h : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hh : BddDegA g h) :
    BddDegA (g + (g + card Ψ * (g * e))) (domainGtForm g num den h) := by
  refine boundedDegreeMemMul h.support (fun a => h.coeff a) _ hh.2 fun a ha =>
    boundedDegree_3 (boundedDegreeMonomial hh.1 ha) ?_
  have := boundedDegreeMembership_3 (Finset.univ : Finset Ψ)
    (fun f => num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f))) fun f _ =>
      boundedDegreeNum (hnd f).1 (hnd f).2 ((totalDegreeBound h ha _).trans hh.1)
  rwa [Finset.card_univ] at this
end NumDenCond
/-- 由多项式不等式推出NumDenCond。 -/
theorem numDen_2 : NumDenCond := by
  intro _ g e τ Ψ K S _ _ _ y w num den q q' hnd hy hw cardAux_136 h hh h0
  have hK := NumDenCond.aevalEq_83 num den hh.1 y q fun f => (hy f).2
  have hS := NumDenCond.aevalEq_83 num den hh.1 w q' fun f => (hw f).2
  have hB : BddDegA (2 * (g + 1) * (card Ψ * e + 1)) (NumDenCond.domainGtForm g num den h) :=
    boundedDegree (by nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le (card Ψ * g * e)])
      (NumDenCond.boundedDegreeCard_5 num den hnd hh)
  have h1 := cardAux_136 _ hB (by rw [hK, h0, mul_zero])
  rw [hS] at h1
  exact ((IsUnit.prod_iff.mpr fun f _ => (hw f).1).pow g).mul_right_eq_zero.mp h1
end Arithmetic.VariantsCore.PrAxioms.MatFld
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MatFld
open Arithmetic.One
namespace EtaleCoordinatesEvalEq
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
/-- 改写后证明lead恒等式。 -/
theorem leadEq {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl
/-- 由leadEq推出adjugateEqPerm恒等式。 -/
theorem unfoldRingHomEq {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    adjugateEqPerm (M.map f) τ i l = f (adjugateEqPerm M τ i l) :=
  leadEq f M _ _
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : EtaleCoordinates σ s s' r)
  (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' S)
omit [Fintype σ] in
/-- 用外延性验证κ.fmA恒等式。 -/
theorem hahnSeriesMemForms : κ.fmA (z.map f) = (κ.fmA z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [EtaleCoordinates.fmA, PrimeSubfieldCond.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp
omit [Fintype σ] in
/-- 改写后证明κ.mvPolyAux_31恒等式。 -/
theorem mvPolyEq_159 (i : Fin (s + r + 1)) : κ.mvPolyAux_31 (z.map f) i = f (κ.mvPolyAux_31 z i) := by
  unfold EtaleCoordinates.mvPolyAux_31
  rw [hahnSeriesMemForms, leadEq]
omit [Fintype σ] [DecidableEq σ] in
/-- 改写后证明κ.algMap恒等式。 -/
theorem intermediateFieldEqAlgebraMap_2 : κ.algMap (z.map f) = f (κ.algMap z) := by
  unfold EtaleCoordinates.algMap
  rw [RingHom.map_det]
  rfl
omit [Fintype σ] [DecidableEq σ] in
/-- 由定义得z.map恒等式。 -/
theorem mapMatrixEq_3 (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl
omit [Fintype σ] [DecidableEq σ] in
/-- 用外延性验证Matrix.of恒等式。 -/
theorem matrixGtSnoc (a : Fin r') : (Matrix.of fun l' =>
    Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
    (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [PrimeSubfieldCond.map]
end EtaleCoordinatesEvalEq
open EtaleCoordinatesEvalEq in
/-- 化简后证明该结论。 -/
theorem etaleCoordinatesEvalEq : EtaleCoordinatesEvalEq := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨mvPolyEq_159 f κ z, intermediateFieldEqAlgebraMap_2 f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [EtaleCoordinates.evalE2, mapMatrixEq_3, mvPolyEq_159, intermediateFieldEqAlgebraMap_2, hahnSeriesMemForms, unfoldRingHomEq, matrixGtSnoc, leadEq,
          apply_ite f, map_ofNat]
  · simp [EtaleCoordinates.mvP4, mapMatrixEq_3, mvPolyEq_159, map_prod]
end Arithmetic.VariantsCore.PrAxioms.MatFld
end
end
namespace Arithmetic.VariantsCore.PrAxioms.MatFld
open Arithmetic.One
open Fintype (card)
namespace EtaleCoordinatesShiftCond
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r : ℕ}
/-- 由κ.kind构造analyticAtEq_3。 -/
def analyticAtEq_3 (κ : EtaleCoordinates σ s s' r) :
    Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r) :=
  (κ.kind, κ.real, κ.e, κ.i₀, κ.τ, κ.B)
omit [Fintype σ] [DecidableEq σ] in
/-- 化简后证明Function.Injective。 -/
theorem injectiveEtaleCoordinates : Function.Injective (analyticAtEq_3 : EtaleCoordinates σ s s' r → _) := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [analyticAtEq_3, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl
/-- 逐点定义univPiFinset_3。 -/
def univPiFinset_3 (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ) :
    Finset (Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r)) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(W : ℤ)) W) ×ˢ
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ
/-- 由整数约束推出属于univPiFinset_3。 -/
theorem memProductMemUnivMem {W : ℕ} {κ : EtaleCoordinates σ s s' r} (h : κ.ShiftCond W) :
    analyticAtEq_3 κ ∈ univPiFinset_3 σ s s' r W := by
  simp only [univPiFinset_3, analyticAtEq_3, Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset,
      Finset.mem_Icc, true_and,
    and_true]
  intro l
  have := h.1 l
  omega
/-- 改写后证明和式的上界。 -/
theorem cardBound_110 : card (Fin (s + r) ≃ σ ⊕ Fin r) ≤ (card σ + r).factorial := by
  rcases isEmpty_or_nonempty (Fin (s + r) ≃ σ ⊕ Fin r) with _ | ⟨⟨τ⟩⟩
  · simp
  · rw [Fintype.card_equiv τ, Fintype.card_congr τ, Fintype.card_sum, Fintype.card_fin]
/-- 由整数约束推出基数的上界。 -/
theorem cardBound_127 (W : ℕ) : (univPiFinset_3 σ s s' r W).card ≤ arithVariants_3 (card σ + r) s' W := by
  set N := card σ + r
  have hN : card (σ ⊕ Fin r) = N := by simp [N]
  have hIccEqIco : (Finset.Icc (-(W : ℤ)) W).card = 2 * W + 1 := by
    rw [Int.card_Icc]; omega
  have hpi : (Fintype.piFinset fun _ : σ ⊕ Fin r => Finset.Icc (-(W : ℤ)) W).card =
      (2 * W + 1) ^ N := by
    rw [Fintype.card_piFinset, hIccEqIco, Finset.prod_const, Finset.card_univ, hN]
  simp only [univPiFinset_3, Finset.card_product, Finset.card_univ, hpi, Fintype.card_fin,
      Fintype.card_bool,
    Fintype.card_fun, hN]
  have hf : N.factorial ≤ (N + 1) ^ N :=
    (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
  have hs : N ^ s' ≤ (N + 1) ^ s' := Nat.pow_le_pow_left (Nat.le_succ N) s'
  have he := cardBound_110 (σ := σ) (s := s) (r := r)
  have key : N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) ^ (N + s' + 1) := by
    calc N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) * (N + 1) ^ N * (N + 1) ^ s' := by
          gcongr
          · exact Nat.le_succ N
          · exact he.trans hf
      _ = (N + 1) ^ (N + s' + 1) := by ring
  unfold arithVariants_3
  calc 3 * (2 * ((2 * W + 1) ^ N * (N * (card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s'))))
      = 6 * (2 * W + 1) ^ N * (N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s') := by ring
    _ ≤ 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) := by gcongr
end EtaleCoordinatesShiftCond
open EtaleCoordinatesShiftCond in
/-- 逐步推得该结论。 -/
theorem etaleCoordinatesInjOn : EtaleCoordinatesShiftCond := by
  intro σ _ _ s s' r W
  have hsub : analyticAtEq_3 '' {κ : EtaleCoordinates σ s s' r | κ.ShiftCond W} ⊆ ↑(univPiFinset_3 σ s s' r W) := by
    rintro _ ⟨κ, hκ, rfl⟩
    exact memProductMemUnivMem hκ
  have hinj : Set.InjOn analyticAtEq_3 {κ : EtaleCoordinates σ s s' r | κ.ShiftCond W} := injectiveEtaleCoordinates.injOn
  refine ⟨Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj, ?_⟩
  rw [← hinj.ncard_image]
  calc (analyticAtEq_3 '' {κ : EtaleCoordinates σ s s' r | κ.ShiftCond W}).ncard ≤
        (↑(univPiFinset_3 σ s s' r W) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (univPiFinset_3 σ s s' r W).card := Set.ncard_coe_finset _
    _ ≤ arithVariants_3 (card σ + r) s' W := cardBound_127 W
end Arithmetic.VariantsCore.PrAxioms.MatFld
end

/- P.M46226 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
section
noncomputable section
namespace Arithmetic.One
open Arithmetic.V.SubIffFam Matrix
variable {σ L : Type} [Fintype σ] [DecidableEq σ] [Field L] {s s' r r' : ℕ}
/-- 由det_mul_column推出乘积恒等式。 -/
theorem leadEqCastLE {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) L) (t : ι → L) (τ : Fin n → ι)
    (i : Fin (n + 1)) :
    lead (of fun l c => t l * M l c) τ i = (∏ a : Fin i, t (τ (a.castLE i.is_le))) * lead M τ i :=
        det_mul_column _ _
namespace EtaleCoordinates
variable (κ : EtaleCoordinates σ s s' r) (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' L)
/-- 按条件分段定义matrixAux_274。 -/
def matrixAux_274 (u : L) (l : σ ⊕ Fin r) : L := if κ.kind = 1 ∧ l = κ.i₀ then u else 1
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEqPoly (u : L) {i : ℕ} (h : i ≤ s + r) : ∏ a : Fin i,
    κ.matrixAux_274 u (κ.τ (a.castLE h)) = u ^ κ.polyAux_2 i := by
  rw [polyAux_2]
  split_ifs with hk
  · rw [Finset.prod_eq_single ⟨_, hk.2⟩ (fun a _ ha => ?_) (by simp), zpow_one]
    exacts [if_pos ⟨hk.1, κ.τ.apply_symm_apply _⟩,
      if_neg fun e : _ ∧ κ.τ _ = _ => ha (Fin.ext (congrArg Fin.val (κ.τ.eq_symm_apply.2 e.2) :))]
  · exact (Finset.prod_eq_one fun a _ => if_neg fun e => hk ⟨e.1, by
      rw [← e.2, Equiv.symm_apply_apply]; exact a.2⟩).trans (zpow_zero u).symm
/-- 改写后证明乘积恒等式。 -/
theorem leadEqPoly (u : L) (i : Fin (s + r + 1)) :
    lead (of fun l c => κ.matrixAux_274 u l * κ.fmA z l c) κ.τ i = u ^ κ.polyAux_2 i * κ.mvPolyAux_31 z i := by
  rw [leadEqCastLE, matrixEqPoly, mvPolyAux_31]
/-- 改写后证明乘积恒等式。 -/
theorem matrixEqPoly_2 (u : L) (i : Fin (s + r)) (l : σ ⊕ Fin r) :
    adjugateEqPerm (of fun l c => κ.matrixAux_274 u l * κ.fmA z l c) κ.τ i l =
      u ^ κ.polyAux_2 i * κ.matrixAux_274 u l * adjugateEqPerm (κ.fmA z) κ.τ i l := by
  rw [adjugateEqPerm, leadEqCastLE, ← κ.matrixEqPoly u i.2.le]
  refine congrArg (· * _) ((Fin.prod_univ_castSucc (n := i) _).trans (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun a _ => congrArg _
        (Function.update_of_ne (Fin.ne_of_val_ne a.2.ne) _ _)) ?_))
  exact congrArg _ (Function.update_self i l κ.τ)
/-- 用外延性验证乘积为一。 -/
theorem lastEqOne (w : AbsoluteValue L ℝ) (ε : Fin s ≃ σ) (he : κ.kind = 1 → w (κ.e κ.i₀) = 1)
    (hV : ∀ a b, z.x (.inl (ε b)) * z.V (.inl (ε b)) a = if a = b then 1 else 0) :
    w (κ.mvPolyAux_31 z (Fin.last _)) * w (∏ i, z.x (.inl i)) = 1 := by
  let col : Matrix (σ ⊕ Fin r) (Fin (s + r)) L :=
      of fun l => Fin.append (z.V l) fun j => if l = .inr j then 1 else 0
  let f : σ ⊕ Fin r → L := fun l => if κ.kind = 1 ∧ l ≠ κ.i₀ then κ.e κ.i₀ else 1
  let τ₀ : Fin (s + r) ≃ σ ⊕ Fin r := finSumFinEquiv.symm.trans (ε.sumCongr (Equiv.refl _))
  have h₁ : κ.mvPolyAux_31 z (Fin.last _) = (of fun i c => f (κ.τ i) * col.submatrix κ.τ id i c).det :=
    det_eq_of_forall_row_eq_smul_add_const
        (fun i => if κ.kind = 1 ∧ κ.τ i ≠ κ.i₀ then -κ.e (κ.τ i) else 0) (κ.τ.symm κ.i₀)
      (by simp) fun i c => by
        change κ.fmA z (κ.τ i) c = _
        simp only [fmA, f, col, of_apply, submatrix_apply, Equiv.apply_symm_apply, ne_eq,
            not_true, and_false, if_false, id]
        split_ifs <;> ring
  have h₂ : col.submatrix κ.τ id = (col.submatrix τ₀ id).submatrix (κ.τ.trans τ₀.symm) id := by
    ext i c
    simp
  have h₃ : (col.submatrix τ₀ id).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (of fun b a => z.V (.inl (ε b)) a) 0 (of fun j a => z.V (.inr j) a) 1 := by
    ext (i | i) (j | j) <;> simp [col, τ₀, Matrix.one_apply]
  have h₄ : (∏ b, z.x (.inl (ε b))) * (of fun b a => z.V (.inl (ε b)) a).det = 1 := by
    rw [← det_mul_column, ← det_one (n := Fin s)]
    exact congrArg det (Matrix.ext fun b a => (hV a b).trans (by simp [Matrix.one_apply, eq_comm]))
  have h₅ : w (∏ i, f (κ.τ i)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [f]
    split_ifs with h
    exacts [he h.1, map_one w]
  rw [h₁, det_mul_column, h₂, det_permute, ← det_submatrix_equiv_self finSumFinEquiv, h₃,
      det_fromBlocks_zero₁₂, det_one,
    mul_one, map_mul, map_mul, h₅, one_mul, mul_assoc, ← map_mul, ← ε.prod_comp,
        mul_comm (det _), h₄]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (κ.τ.trans τ₀.symm)) with h | h <;> simp [h]
/-- 用外延性验证所需的c存在。 -/
theorem actEqY2 (h : κ.algMap z ≠ 0) (a : Fin r') : ∃ c : Fin s' → L,
    (∀ j, z.ν (κ.B j) a + ∑ k, z.A (κ.B j) k * c k = 0) ∧ ∀ l,
      lead (of fun l' => Fin.snoc (α := fun _ => L) (z.A l') (z.ν l' a))
          (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l)
        (Fin.last _) = κ.algMap z * (z.ν l a + ∑ k, z.A l k * c k) := by
  let M : Matrix (σ ⊕ Fin r) (Fin (s' + 1)) L :=
      of fun l' => Fin.snoc (α := fun _ => L) (z.A l') (z.ν l' a)
  have base : lead M (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B κ.i₀) (Fin.last s').castSucc =
      κ.algMap z :=
    congrArg det (Matrix.ext fun i k : Fin s' => by
      change M (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B κ.i₀ i.castSucc) k.castSucc = _
      simp [M])
  obtain ⟨c, c₁, c₂, c₃⟩ := sumEq_31 M _ _ (base ▸ h)
  have sum : ∀ l, ∑ k, M l k * c k = z.ν l a + ∑ k, z.A l k * c k.castSucc := fun l => by
    simp [M, Fin.sum_univ_castSucc, c₁, add_comm]
  refine ⟨fun k => c k.castSucc, fun j => ?_, fun l => ?_⟩
  · rw [← sum, ← c₃ j.castSucc (Fin.castSucc_lt_last j), Fin.snoc_castSucc]
  · rw [← sum, ← base, ← evalEq_15 M _ _ c₁ c₂ c₃ l, adjugateEqPerm, Fin.update_snoc_last]
    rfl
end EtaleCoordinates
/-- 分情形证明所需的τ存在。 -/
theorem valuationDistinct_5 (w : AbsoluteValue L ℝ) (infPlace : EtaleCoordinates σ s s' r)
    (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' L) (ε : Fin s ≃ σ)
    {u lam : L} (u0 : u ≠ 0) (hu : w u ≤ 1) (hl : w lam ≤ 1)
    (hV : ∀ a b, z.x (.inl (ε b)) * z.V (.inl (ε b)) a = if a = b then 1 else 0)
    (hw : if infPlace.real then w 2 = 2 else IsNonarchimedean w)
    (hk : infPlace.kind = 1 → w (infPlace.e infPlace.i₀) = 1 ∧ ∀ l, w (infPlace.e l) ≤ 1)
    (hx : ∀ l, w (z.x l / 1 * u ^ (-infPlace.e l)) ≤ 1 ∧
      w (1 / z.x l * u ^ (infPlace.e l + if infPlace.kind = 2 then 1 else 0)) ≤ 1) (hB : infPlace.algMap z ≠ 0)
    (hν : ∀ a (c : Fin s' → L), (∀ j, z.ν (infPlace.B j) a + ∑ k, z.A (infPlace.B j) k * c k = 0) →
      ∀ l, w (lam * (z.ν l a + ∑ k, z.A l k * c k)) ≤ 1) :
    ∃ τ, let κ : EtaleCoordinates σ s s' r := {infPlace with τ := τ}
      (∀ i, κ.mvPolyAux_31 z i ≠ 0) ∧
      (∀ i, w ((κ.evalE2 z i).1 / (κ.evalE2 z i).2.1 * u ^ (κ.evalE2 z i).2.2.1 *
          lam ^ (κ.evalE2 z i).2.2.2) ≤ 1) ∧
      ∃ C : Matrix (Fin s) (Fin s) L, u ^ κ.polyAux_2 s * κ.mvPolyAux_31 z ⟨s, by omega⟩ * C.det = 1 ∧ ∀ a,
          ∃ ρ : L,
        w (u * ρ) ≤ 1 ∧ (infPlace.kind ≠ 1 → ρ = 0) ∧ ∀ l, w (∑ b, C a b * z.V l b - ρ * infPlace.e l) ≤ 1 := by
  classical
  obtain ⟨τ, ne, hτ⟩ := aEqEmpty L _ w _ (of fun l c => infPlace.matrixAux_274 u l * infPlace.fmA z l c) infPlace.τ (by
    rw [EtaleCoordinates.leadEqPoly]
    exact mul_ne_zero (zpow_ne_zero _ u0) (w.ne_zero_iff.1 (left_ne_zero_of_mul_eq_one
      (infPlace.lastEqOne z w ε (fun h => (hk h).1) hV))))
  refine ⟨τ, ?_⟩
  intro κ
  change ∀ i, lead (of fun l c => κ.matrixAux_274 u l * κ.fmA z l c) κ.τ i ≠ 0 at ne
  have p0 : ∀ i, κ.mvPolyAux_31 z i ≠ 0 := fun i =>
      right_ne_zero_of_mul ((κ.leadEqPoly z u i).symm.trans_ne (ne i))
  have isHomogeneousEqEval : ∀ (i : Fin (s + r)) l, w (u ^ κ.polyAux_2 i * κ.matrixAux_274 u l * adjugateEqPerm (κ.fmA z) κ.τ i l /
      (u ^ κ.polyAux_2 (i + 1) * κ.mvPolyAux_31 z i.succ)) ≤ 1 := fun i l => by
    rw [← EtaleCoordinates.matrixEqPoly_2, map_div₀]
    exact div_le_one_of_le₀ (((hτ i).1 l).trans_eq (congrArg w (κ.leadEqPoly z u i.succ)))
        (w.nonneg _)
  have z1Core : w 0 ≤ 1 := by simp
  refine ⟨p0, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j)) <;>
      simp only [EtaleCoordinates.evalE2, zpow_zero, zpow_one, mul_one, div_self (one_ne_zero' L), one_mul,
          zero_div]
    · exact hu
    · exact (hx l).1
    · exact (hx l).2
    · exact z1Core
    · split_ifs with h
      · have := isHomogeneousEqEval (j.natAdd s) κ.i₀
        by_cases h' : (κ.τ.symm κ.i₀ : ℕ) < s + j
        · obtain ⟨c, c₁, c₂, c₃⟩ := sumEq_31 (κ.fmA z) κ.τ (j.natAdd s) (p0 _)
          have := c₃ _ h'
          rw [Equiv.apply_symm_apply] at this
          rwa [evalEq_15 _ _ _ c₁ c₂ c₃, this, mul_zero, zero_div, zero_mul]
        · rw [show κ.polyAux_2 (j.natAdd s) = 0 from if_neg fun e => h' e.2, show κ.matrixAux_274 u κ.i₀ =
              u from if_pos ⟨h, rfl⟩] at this
          refine (congrArg w ?_).trans_le this
          rw [zpow_sub₀ u0, zpow_one, zpow_zero, one_mul, div_mul_div_comm, mul_comm,
              mul_comm (κ.mvPolyAux_31 _ _)]
          rfl
      · rwa [zero_div, zero_mul]
    · obtain ⟨c, c₁, c₂⟩ := κ.actEqY2 z hB a
      rw [c₂, mul_div_assoc, mul_div_cancel_left₀ _ (show κ.algMap z ≠ 0 from hB), mul_assoc, map_mul,
          mul_comm _ lam]
      refine mul_le_one₀ ?_ (w.nonneg _) (hν a c c₁ l)
      split_ifs with h
      exacts [(hk h).1.le, (map_one w).le]
    · split_ifs with h
      · rwa [zero_div, zero_mul]
      · refine (congrArg w ?_).trans_le (isHomogeneousEqEval (j.natAdd s) l)
        rw [show κ.matrixAux_274 u l = 1 from if_neg h, zpow_sub₀ u0, mul_one, div_mul_div_comm,
            mul_comm, mul_comm (κ.mvPolyAux_31 _ _)]
        rfl
    · exact hl
    · obtain ⟨h₁, h₂⟩ := (hτ (j.natAdd s)).2 1 fun l => by
        simp only [of_apply, EtaleCoordinates.matrixAux_274, EtaleCoordinates.fmA, Fin.append_right]
        by_cases h : infPlace.kind = 1
        · have h₃ := (hk h).2 l
          by_cases e : l = infPlace.i₀ <;> by_cases e₁ : l = .inr j <;> by_cases e₂ : infPlace.i₀ =
              .inr j <;> simp_all
        · by_cases e₁ : l = .inr j <;> simp [h, e₁]
      erw [κ.leadEqPoly, κ.leadEqPoly] at h₁ h₂
      rw [zpow_sub₀ u0, div_mul_div_comm, mul_comm, mul_assoc, mul_comm (κ.mvPolyAux_31 _ _), map_div₀]
      refine div_le_one_of_le₀ ?_ (w.nonneg _)
      rw [map_mul w (ite _ _ _)]
      split_ifs at hw ⊢
      · rwa [map_pow, hw, ← mul_one (2 ^ _ : ℝ)]
      · rw [map_one]
        exact h₂ hw
  · choose c c₁ c₂ c₃ using fun a : Fin s => sumEq_31 _ κ.τ (a.castAdd r) (ne _)
    obtain ⟨P, hP⟩ : ∃ P, P = lead (of fun l c => κ.matrixAux_274 u l * κ.fmA z l c) κ.τ := ⟨_, rfl⟩
    have hm := fun a => evalEq_15 _ _ _ (c₁ a) (c₂ a) (c₃ a)
    have le : ∀ i l, w (adjugateEqPerm (of fun l c => κ.matrixAux_274 u l * κ.fmA z l c) κ.τ i l / P i.succ) ≤
        1 := fun i l => by
      rw [map_div₀, hP]
      exact div_le_one_of_le₀ ((hτ i).1 l) (w.nonneg _)
    rw [← hP] at ne hm
    refine ⟨of fun a b => P (a.castAdd r).castSucc / P (a.castAdd r).succ * c a (b.castAdd r), ?_,
        fun a => ?_⟩
    · have := telescope (fun a : Fin (s + 1) => (P ⟨a, by omega⟩)⁻¹)
        (fun a => P (a.castAdd r).castSucc / P (a.castAdd r).succ) fun a => by
          rw [div_eq_mul_inv]
          exact inv_mul_cancel_left₀ (ne _) _
      rw [show P ⟨(0 : Fin (s + 1)), _⟩ = 1 from hP ▸ det_fin_zero, inv_one, one_mul] at this
      rw [det_of_lowerTriangular _ fun a b
          h => by rw [of_apply, c₂ a _ h, mul_zero], ← κ.leadEqPoly z u ⟨s, by omega⟩, ← hP]
      simp only [of_apply, c₁, mul_one, this]
      exact mul_inv_cancel₀ (ne _)
    · obtain ⟨Y, hY⟩ : ∃ Y : σ ⊕ Fin r → L, ∀ l, ∑ b,
          P (a.castAdd r).castSucc / P (a.castAdd r).succ * c a (b.castAdd r) *
        z.V l b = Y l := ⟨_, fun _ => rfl⟩
      have key : ∀ l, w (infPlace.matrixAux_274 u l * if infPlace.kind = 1 ∧
          l ≠ infPlace.i₀ then infPlace.e infPlace.i₀ * Y l - infPlace.e l * Y infPlace.i₀ else Y l) ≤ 1 := by
        refine fun l => (congrArg w ?_).trans_le (le (a.castAdd r) l)
        rw [hm, Fin.sum_univ_add, Finset.sum_eq_zero (f := fun j : Fin r => _) fun j _ => by
          rw [c₂ a _ (a.2.trans_le (Nat.le_add_right _ _)), mul_zero], add_zero]
        simp only [← hY, of_apply, EtaleCoordinates.fmA, Fin.append_left, Finset.mul_sum, Finset.sum_div, κ,
            EtaleCoordinates.matrixAux_274]
        by_cases h : infPlace.kind = 1 ∧ l ≠ infPlace.i₀ <;>
            simp only [h, if_true, if_false, ← Finset.sum_sub_distrib, Finset.mul_sum,
          ne_eq, not_false_eq_true, and_self] <;> exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [of_apply, hY]
      by_cases h : infPlace.kind = 1
      · have e0 : (infPlace.e infPlace.i₀ : L) ≠ 0 := w.ne_zero_iff.1 ((hk h).1.trans_ne one_ne_zero)
        refine ⟨Y infPlace.i₀ / infPlace.e infPlace.i₀, ?_, fun h' => absurd h h', fun l => ?_⟩
        · simpa [EtaleCoordinates.matrixAux_274, h, (hk h).1] using key infPlace.i₀
        · by_cases e : l = infPlace.i₀
          · rwa [e, div_mul_cancel₀ _ e0, sub_self]
          · have := key l
            rw [EtaleCoordinates.matrixAux_274, if_neg fun h => e h.2, if_pos ⟨h, e⟩, one_mul] at this
            rwa [show Y l - Y infPlace.i₀ / infPlace.e infPlace.i₀ * infPlace.e l =
                (infPlace.e infPlace.i₀ * Y l - infPlace.e l * Y infPlace.i₀) / infPlace.e infPlace.i₀ by field_simp,
              map_div₀, (hk h).1, div_one]
      · exact ⟨0, by simp, fun _ => rfl, fun l => by simpa [EtaleCoordinates.matrixAux_274, h] using key l⟩
end Arithmetic.One
end
end
section
noncomputable section
namespace Arithmetic.One
open MvPolynomial NumberField APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm
/-- 由线性关系推出所需的l'存在。 -/
theorem addEqPow_5 {r K k l y : ℕ} (hr : 0 < r) (hK : r ≤ K) (hk : 0 < k)
    (hl : 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l) :
    ∃ l', l' + (r - 1) * (l + 10 * K + 10 + 1) = r * (l - y - 4) ∧ l' ≤ l + 10 * K + 10 ∧
      2 * k * (K * (l + 10 * K + 10 - l') + 4 * (K + 1) ^ 2) ≤ l' ∧ 10 * K + 10 ≤ l := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨T, hT⟩ : ∃ T, T = (K + 1) * (y + K + 1) := ⟨_, rfl⟩
  have h₁ : r * (y + 10 * K + 15) + (y + 10 * K + 15) ≤ 15 * T :=
    (Nat.succ_mul _ _).ge.trans ((Nat.mul_le_mul (by omega : _ ≤ K + 1)
        (by omega : _ ≤ 15 * (y + K + 1))).trans_eq
      (by rw [hT]; ring))
  have h₂ : 100 * (k * ((K + 1) * T)) ≤ l := le_of_eq_of_le (by rw [hT]; ring) hl
  have h₃ : T ≤ k * ((K + 1) * T) := (Nat.le_mul_of_pos_left _ K.succ_pos).trans
      (Nat.le_mul_of_pos_left _ hk)
  have h₄ : (K + 1) ^ 2 ≤ (K + 1) * T := by
    rw [sq, hT]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (by omega : r * (y + 10 * K + 15) + (y + 4) ≤ l)
  refine ⟨t, ?_, by omega, ?_, by omega⟩
  · rw [show r * (y + 10 * K + 15) + (y + 4) + t - y - 4 =
        r * (y + 10 * K + 15) + t by omega, Nat.succ_sub_one,
      Nat.succ_eq_add_one]
    ring
  · have h₅ : K * (r * (y + 10 * K + 15) + (y + 4) + t + 10 * K + 10 - t) ≤ (K + 1) * (15 * T) :=
      Nat.mul_le_mul K.le_succ (by omega)
    refine (Nat.mul_le_mul_left _ (by linarith : _ ≤ 19 * ((K + 1) * T))).trans ?_
    linarith
end Arithmetic.One
end
end
end
