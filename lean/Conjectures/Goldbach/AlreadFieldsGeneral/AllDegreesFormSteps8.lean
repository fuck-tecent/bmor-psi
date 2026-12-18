import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbcConstants3
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps
import Conjectures.Goldbach.AlreadFieldsGeneral.ArtinHasseExponentials2
import Conjectures.Goldbach.AlreadFieldsGeneral.CharPElimination3
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations2Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations3
import Conjectures.Goldbach.AlreadFieldsGeneral.RelativeForm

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

/- P.M05367 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF NumberField
section Count
variable {F : Type} [Field F] [NumberField F]
/-- 逐点定义detLogIff。 -/
private def detLogIff (B : Finset (Pair F)) (P : Nat.Primes) : Finset (𝓞 F →+* WittField P) :=
  B.preimage (fun τ : 𝓞 F →+* WittField P => (⟨P, τ⟩ : Pair F)) fun _ _ _ _ h => by simpa using h
omit [NumberField F] in
/-- 由mem_preimage推出属于detLogIff。 -/
private theorem pairIff {B : Finset (Pair F)} {P : Nat.Primes} {τ : 𝓞 F →+* WittField P} :
    τ ∈ detLogIff B P ↔ (⟨P, τ⟩ : Pair F) ∈ B :=
  Finset.mem_preimage
omit [NumberField F] in
/-- 由定义得基数恒等式。 -/
private theorem cardEqFilter (B : Finset (Pair F)) (P : Nat.Primes) :
    (detLogIff B P).card = (B.filter fun x => x.1 = P).card := by
  classical
  refine (Finset.card_preimage _ _ _).trans
    (congrArg Finset.card (Finset.filter_congr fun x _ => ?_))
  constructor
  · rintro ⟨τ, rfl⟩
    rfl
  · obtain ⟨Q, τ⟩ := x
    rintro (rfl : Q = P)
    exact ⟨τ, rfl⟩
omit [NumberField F] in
/-- 由线性关系推出基数的上界。 -/
private theorem cardLeImage (B : Finset (Pair F)) (w : Nat.Primes → ℝ)
    (hw : ∀ P, ((detLogIff B P).card : ℝ) ≤ w P) :
    (B.card : ℝ) * (1 / 2) ≤ ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
  classical
  rw [Finset.card_eq_sum_card_image Sigma.fst B, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [← cardEqFilter]
  have diffExp := APF.Ultralimits.PrimesCard2.logBd26 P.2
  calc ((detLogIff B P).card : ℝ) * (1 / 2) ≤ (detLogIff B P).card * Real.log (P : ℕ) :=
        mul_le_mul_of_nonneg_left diffExp (Nat.cast_nonneg _)
    _ ≤ w P * Real.log (P : ℕ) := mul_le_mul_of_nonneg_right (hw P) (by linarith)
/-- 改写后证明Arithmetic.intHt恒等式。 -/
private theorem logEq_17 {m : ℤ} (hm : m ≠ 0) : Arithmetic.intHt m = Real.log (m.natAbs : ℝ) := by
  rw [Arithmetic.intHt, Nat.cast_natAbs, Int.cast_abs, max_eq_right]
  exact_mod_cast Int.one_le_abs hm
/-- 改写后证明幂恒等式。 -/
private theorem powEqMul_7 {m : ℤ} (hm : m ≠ 0) (G : ℕ) : Arithmetic.intHt (m ^ G) = G * Arithmetic.intHt m := by
  rw [logEq_17 (pow_ne_zero G hm), logEq_17 hm, Int.natAbs_pow, Nat.cast_pow,
    Real.log_pow]
/-- 化简后证明幂恒等式。 -/
private theorem padicInt2 (P : Nat.Primes) (m : ℤ) (G : ℕ) :
    padicValInt P (m ^ G) = G * padicValInt P m := by
  have := Fact.mk P.2
  simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]
/-- 逐点定义primesAux_16。 -/
private def primesAux_16 : Nat.Primes ↪ ℕ := ⟨fun P => (P : ℕ), Subtype.coe_injective⟩
/-- 逐步推得属于padicValInt。 -/
private theorem padicValIntLeLog {m : ℤ} (hm : m ≠ 0) (s : Finset Nat.Primes) :
    ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ) ≤ Arithmetic.intHt m := by
  classical
  set h : ℕ → ℝ := fun p => (m.natAbs.factorization p : ℝ) * Real.log p with h_def
  have hnn : ∀ p, 0 ≤ h p := fun p => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  rw [logEq_17 hm]
  calc ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ)
        = ∑ p ∈ s.map primesAux_16, h p := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun P _ => ?_
        change _ = (m.natAbs.factorization (P : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ)
        rw [Nat.factorization_def _ P.2]
        rfl
    _ = ∑ p ∈ (s.map primesAux_16).filter (· ∈ m.natAbs.primeFactors), h p := by
        refine (Finset.sum_filter_of_ne fun p _ hp => ?_).symm
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        intro h0
        exact hp (by simp [h_def, h0])
    _ ≤ ∑ p ∈ m.natAbs.primeFactors, h p :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.1 hp).2)
          fun p _ _ => hnn p
    _ = Real.log (m.natAbs : ℝ) := by
        rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
/-- 逐步推得PrimePadicValNatCond。 -/
private theorem padicValIntGt (a : 𝓞 F) (ha : a ≠ 0) :
    PrimePadicValNatCond (fun P => (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) (normFinrank a) := by
  refine ⟨fun P => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun s => ?_⟩
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  calc ∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F * Real.log (P : ℕ)
        = (∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) * Real.log (P : ℕ)) /
            Module.finrank ℚ F := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
    _ ≤ Arithmetic.intHt (Algebra.norm ℤ a) / Module.finrank ℚ F :=
        div_le_div_of_nonneg_right (padicValIntLeLog hN s) (Nat.cast_nonneg _)
    _ = normFinrank a := rfl
end Count
section Window
variable {A : SmMask} {n : ℕ} (S : SubRead A n)
/-- 由trans_le推出A.dim为正。 -/
private theorem dimPos_2 (A : SmMask) : 0 < A.dim := zero_lt_one.trans_le A.one_le_dim
/-- 由多项式不等式推出基数的上界。 -/
private theorem cardLeDim_2 (B : Finset A.prodMes) (w : Nat.Primes → ℝ) {X : ℝ} (hX : PrimePadicValNatCond w X)
    (hw : ∀ P, ((detLogIff B P).card : ℝ) ≤ A.dim * w P) : (B.card : ℝ) ≤ 2 * X * A.dim := by
  have h := cardLeImage B (fun P => A.dim * w P) hw
  have hs := hX.2 (B.image Sigma.fst)
  have e : ∑ P ∈ B.image Sigma.fst, A.dim * w P * Real.log (P : ℕ) =
      A.dim * ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  nlinarith [mul_le_mul_of_nonneg_left hs (dimPos_2 A).le]
/-- 由hB推出S.EvalGtNcard。 -/
private theorem mulLeMulOfNonnegRightDimPos {m m' : ℝ} {q q' : A.prodMes → Prop} (h : S.EvalGtNcard m q) (hm : m ≤ m')
    (hq : ∀ P ∈ S.W, q P → q' P) : S.EvalGtNcard m' q' := by
  obtain ⟨B, hB, coeffAux_55⟩ := h
  exact ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (dimPos_2 A).le),
    fun P hP logHt8 => hq P hP (coeffAux_55 P hP logHt8)⟩
/-- 整理多项式得乘积的上界。 -/
private theorem mulGt_41 {f : A.prodMes → ℝ} {g : Nat.Primes → ℝ} {X ε : ℝ} (hf : A.BelowA f g)
    (hg : PrimePadicValNatCond g X) (hε : 0 < ε) : S.EvalGtNcard (2 * X / ε) fun P => f P ≤ ε := by
  classical
  refine ⟨S.W.filter fun P => ε < f P, ?_,
    fun P hP logHt8 => not_lt.1 fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  have hX : PrimePadicValNatCond (fun P => g P / ε) (X / ε) := by
    refine ⟨fun P => div_nonneg (hg.1 P) hε.le, fun s => ?_⟩
    calc ∑ P ∈ s, g P / ε * Real.log (P : ℕ) = (∑ P ∈ s, g P * Real.log (P : ℕ)) / ε := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
      _ ≤ X / ε := div_le_div_of_nonneg_right (hg.2 s) hε.le
  have hw : ∀ P, ((detLogIff (S.W.filter fun P => ε < f P) P).card : ℝ) ≤ A.dim * (g P / ε) := by
    intro P
    rw [mul_div_assoc', le_div_iff₀ hε]
    calc _ = (detLogIff (S.W.filter fun P => ε < f P) P).card • ε := (nsmul_eq_mul _ _).symm
      _ ≤ ∑ τ ∈ detLogIff (S.W.filter fun P => ε < f P) P, f ⟨P, τ⟩ :=
          Finset.card_nsmul_le_sum _ _ _ fun τ hτ => (Finset.mem_filter.1 (pairIff.1 hτ)).2.le
      _ ≤ A.dim * g P := hf.2 P _
  exact (cardLeDim_2 _ _ hX hw).trans_eq (by ring)
/-- 改写后证明乘积的上界。 -/
private theorem mulGt_58 (pc : NumberFieldPrimesCond) {g : Nat.Primes → ℝ} {X ε : ℝ} (hg : PrimePadicValNatCond g X)
    (hε : 0 < ε) :
    S.EvalGtNcard (2 * X / ε) fun P => g P.1 ≤ ε := by
  refine mulGt_41 S (f := fun P => g P.1) ⟨fun P => hg.1 P.1, fun P s => ?_⟩ hg hε
  change ∑ sumLeSum ∈ s, g P ≤ A.dim * g P
  rw [Finset.sum_const, nsmul_eq_mul]
  have hs : (s.card : ℝ) ≤ A.dim := by
    unfold SmMask.dim
    exact_mod_cast (pc A.F).1 P s
  exact mul_le_mul_of_nonneg_right hs (hg.1 P)
end Window
/-- 清分母后证明该结论。 -/
theorem monoAnd : HeightTransferCond_16 := by
  intro pc A n S
  classical
  refine
    { mono := fun h hm hq => mulLeMulOfNonnegRightDimPos S h hm hq
      and := fun {m m' q q'} h h' => ?_
      all := fun {ι} s m r h => ?_
      cardAux_4 := fun {m q} h hm => ?_
      of_forall := fun {q} h => ⟨∅, by simp, fun P hP _ => h P hP⟩
      hMulGt := fun hf hg hε => mulGt_41 S hf hg hε
      of_prime := fun hg hε => mulGt_58 S pc hg hε
      unit := fun u X hu hX => ?_
      ne := fun q => ?_
      depth := fun M X hM hX => ?_ }
  · obtain ⟨B, hB, hq⟩ := h
    obtain ⟨B', hB', hq'⟩ := h'
    refine ⟨B ∪ B', ?_, fun P hP logHt8 => ?_⟩
    · have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
        exact_mod_cast Finset.card_union_le B B'
      linarith
    · rw [Finset.mem_union, not_or] at logHt8
      exact ⟨hq P hP logHt8.1, hq' P hP logHt8.2⟩
  · have h' : ∀ i ∈ s, ∃ B : Finset A.prodMes, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → r i P := h
    choose! B hB hr using h'
    refine ⟨s.biUnion B, ?_, fun P hP logHt8 i hi =>
      hr i hi P hP fun hPi => logHt8 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
    calc ((s.biUnion B).card : ℝ) ≤ ((∑ i ∈ s, (B i).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ i ∈ s, ((B i).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _i ∈ s, m * A.dim := Finset.sum_le_sum hB
      _ = s.card * m * A.dim := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · obtain ⟨B, hB, hq⟩ := h
    have hm' : m * A.dim < S.W.card := by
      have h1 := hm
      unfold SubRead.card at h1
      rwa [lt_div_iff₀ (dimPos_2 A)] at h1
    have hlt : B.card < S.W.card := by exact_mod_cast hB.trans_lt hm'
    obtain ⟨P, hPW, logHt8⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨P, hPW, hq P hPW logHt8⟩
  · refine ⟨S.W.filter fun P => ¬ IsUnit (P.2 u), ?_,
      fun P hP logHt8 => not_not.1 fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
    have hw : ∀ P, ((detLogIff (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤
        A.dim * ((padicValInt P (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F) := by
      intro P
      have hc : ((detLogIff (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤
          (padicValInt P (Algebra.norm ℤ u) : ℝ) := by
        exact_mod_cast (pc A.F).2.2 P u _ hu fun τ hτ => (Finset.mem_filter.1 (pairIff.1 hτ)).2
      refine hc.trans_eq ?_
      have hd : (Module.finrank ℚ A.F : ℝ) ≠ 0 := (dimPos_2 A).ne'
      unfold SmMask.dim
      field_simp
    have hL := padicValIntGt u hu
    exact cardLeDim_2 _ _ ⟨hL.1, fun s => (hL.2 s).trans hX⟩ hw
  · have hc : ((S.W.filter fun P => P.1 = q).card : ℝ) ≤ A.dim := by
      have e := cardEqFilter (S.W.filter fun P => P.1 = q) q
      rw [Finset.filter_true_of_mem fun x hx => (Finset.mem_filter.1 hx).2] at e
      rw [← e]
      unfold SmMask.dim
      exact_mod_cast (pc A.F).1 q _
    exact ⟨S.W.filter fun P => P.1 = q, by rwa [one_mul],
      fun P hP logHt8 h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  · have hL := padicValIntGt M hM
    have hNM : Algebra.norm ℤ M ≠ 0 := Algebra.norm_ne_zero_iff.2 hM
    refine mulLeMulOfNonnegRightDimPos S (mulGt_58 S pc hL one_pos) (by rw [div_one]; linarith)
      fun P hP hg u G hu => ?_
    have := Fact.mk P.1.2
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hM (zero_dvd_iff.1 hu)
    have hNu : Algebra.norm ℤ u ≠ 0 := Algebra.norm_ne_zero_iff.2 hu0
    have hpowA : normFinrank (u ^ G) = G * normFinrank u := by
      simp only [normFinrank, map_pow, powEqMul_7 hNu]
      ring
    refine ⟨hpowA, ?_⟩
    have hvAux : padicValInt P.1 (Algebra.norm ℤ u) ≤ padicValInt P.1 (Algebra.norm ℤ M) :=
      ((padicValInt_dvd_iff _ _).1
        ((padicValInt_dvd _).trans (map_dvd (Algebra.norm ℤ) hu))).resolve_left hNM
    have hd : (0 : ℝ) < Module.finrank ℚ A.F := dimPos_2 A
    have hle : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F ≤ 1 :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hvAux) hd.le).trans hg
    have diffExp : Real.log (P.1 : ℕ) ≤ S.memOfValuationLeOne := (S.hP P hP).2
    have hLogNonneg : 0 ≤ Real.log (P.1 : ℕ) := Real.log_natCast_nonneg _
    have key : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) ≤ S.memOfValuationLeOne :=
      (mul_le_of_le_one_left hLogNonneg hle).trans diffExp
    rw [normFinrankPadicValInt, hpowA, map_pow, padicInt2]
    push_cast
    have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg G
    have e : (G : ℝ) * (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) = G * ((padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
          Real.log (P.1 : ℕ)) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left key hG]
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId)
/-- 用外延性验证所需的L存在。 -/
private theorem mulEqMulVec {α β : Type} [Fintype α] [DecidableEq β]
    {φ : (α → ℤ) → β → ℤ} (h : ValFinty φ) :
    ∃ (L : Matrix β α ℤ) (R : Matrix α β ℤ), L * R = 1 ∧ ∀ v, φ v = L.mulVec v := by
  classical
  let f : (α → ℤ) →+ (β → ℤ) := AddMonoidHom.mk' φ h.1
  have hf : ∀ v, φ v = (Matrix.of fun b a => φ (Pi.single a 1) b).mulVec v := by
    intro v
    have hvAux : v = ∑ a, v a • Pi.single a (1 : ℤ) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    have hs : φ v = ∑ a, v a • φ (Pi.single a 1) := by
      conv_lhs => rw [hvAux]
      change f _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_zsmul f (v a) (Pi.single a 1)
    rw [hs]
    ext b
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  choose u hu using fun b : β => h.2 (Pi.single b 1)
  refine ⟨Matrix.of fun b a => φ (Pi.single a 1) b, Matrix.of fun a b => u b a, ?_, hf⟩
  ext b b'
  have hb := congrFun ((hf (u b')).symm.trans (hu b')) b
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]
/-- 化简后证明w'恒等式。 -/
private theorem matrixCons_3 {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → R} {w' : σ → 𝒜' → R}
    (h : TopBotCond φ w w') {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) (α : σ) (l' : 𝒜') :
    w' α l' = ∑ l, w α l * (L l l' : R) := by
  classical
  have hα := h.2 α (Pi.single l' 1)
  simp only [natDeg, hL] at hα
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hα
/-- 用外延性验证OrthonormalCond。 -/
private theorem keyCoeff {p : ℕ} [Fact p.Prime] {σ 𝒜 𝒜' : Type} [Fintype 𝒜]
    (M : Matrix σ 𝒜 (WittField p)) (N : Matrix 𝒜 𝒜' (WittField p)) (h : OrthonormalCond (M * N)) : OrthonormalCond M := by
  have key : (fun α l' => ((M * N) α l').coeff 0) =
      (Matrix.vecMulLinear (N.map WittVector.constantCoeff)) ∘ fun α l => (M α l).coeff 0 := by
    ext α l'
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, ← WittVector.constantCoeff_apply, map_sum]
  unfold OrthonormalCond at h ⊢
  rw [key] at h
  exact h.of_comp _
/-- 改写后证明乘积为一。 -/
private theorem oneEq_86 {R' : Type} [Ring R'] {α β : Type} [Fintype α] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) :
    L.map (Int.cast : ℤ → R') * R.map (Int.cast : ℤ → R') = 1 := by
  have hmapAux := Matrix.map_mul (L := L) (M := R) (f := Int.castRingHom R')
  rw [Int.coe_castRingHom] at hmapAux
  rw [← hmapAux, h]
  simp
/-- 由L.map构造isLocalFld。 -/
private def isLocalFld (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) :
    (α → ZMod q) →+ (β → ZMod q) :=
  (L.map (Int.cast : ℤ → ZMod q)).mulVecLin.toAddMonoidHom
/-- 改写后证明Function.Surjective。 -/
private theorem surjectiveAux_15 (q : ℕ) {α β : Type} [Fintype α] [Finite β] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) : Function.Surjective (isLocalFld q L) := by
  have := Fintype.ofFinite β
  intro y
  refine ⟨(R.map (Int.cast : ℤ → ZMod q)).mulVec y, ?_⟩
  change (L.map (Int.cast : ℤ → ZMod q)).mulVec ((R.map (Int.cast : ℤ → ZMod q)).mulVec y) = y
  rw [Matrix.mulVec_mulVec, oneEq_86 h, Matrix.one_mulVec]
/-- 用外延性验证isLocalFld恒等式。 -/
private theorem zModEqMulVec (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ℤ) :
    isLocalFld q L (fun a => (x a : ZMod q)) = fun b => (L.mulVec x b : ZMod q) := by
  ext b
  simp [isLocalFld, Matrix.mulVec, dotProduct]
/-- 化简后证明isLocalFld恒等式。 -/
private theorem zModEq_122 (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ZMod q)
    (b : β) : isLocalFld q L x b = ∑ a, (L b a : ZMod q) * x a := by
  simp [isLocalFld, Matrix.mulVec, dotProduct]
/-- 用外延性验证Matrix.of恒等式。 -/
private theorem matrixCast_12 {A : SmMask} (P : A.prodMes) {𝒜 𝒜' σ : Type} [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → A.psIdl} {w' : σ → 𝒜' → A.psIdl} (h : TopBotCond φ w w')
    {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) :
    (Matrix.of fun α l' => P.2 (w' α l')) =
      (Matrix.of fun α l => P.2 (w α l)) * L.map (Int.cast : ℤ → WittField P.1) := by
  ext α l'
  simp [Matrix.mul_apply, matrixCons_3 h hL α l', map_sum]
/-- 逐点验证该结论。 -/
theorem arithCont : HeightTransferCond_11 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hPAux_14, -, -, -, -, -, -, oneInfty2, hZAux, hconstAux, -, -, hPAux_6,
    liftCond_216, -, primesCond_5, -, -, -, -⟩ := Arithmetic.E.arithElimInr
  intro A n S P 𝒜 σ _ _ _ _ Z w a y e p hP hR
  obtain ⟨hF, hR⟩ := hR
  have hc := S.cont P hP
  have hred : ∀ (g : APF.Ultralimits.sgEquiv) (x : A.M.F), A.reduceFil P (g • x) = g • A.reduceFil P x :=
    fun g x => SmMask.res5 P g x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y' e' p' he hp'
    refine ⟨hF, fun E hE => ?_⟩
    have h1 := hR E (primesCond_5 _ Z E p' p hE hp')
    have h2 : dist (A.reduceFil P y') (A.reduceFil P y) ≤ dist y' y := by
      simpa using (SmMask.distBd3 P).dist_le_mul y' y
    linarith [dist_triangle (A.reduceFil P y') (A.reduceFil P y) (S.mvPEqEval w a P E)]
  · intro x
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.reduceFil P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    change dist (A.reduceFil P (x • y)) (S.ξ P.1 E _ (x • a)) ≤ x * e
    rw [SmMask.resE, hc.matNeZero.smul _ _ _ _ hE.1 hF, RMA.distE]
    exact mul_le_mul_of_nonneg_left h1 x.coe_nonneg
  · intro b y' e' t hb ht
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.reduceFil P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    have h2 : dist (A.reduceFil P y') (S.ξ P.1 E _ b) ≤ e' := hb.2 E hE
    change dist (A.reduceFil P ((APF.RMA.box (y) (y')))) (S.ξ P.1 E _ (a + b)) ≤ e + e' + t
    rw [hc.matNeZero.add _ _ _ _ hE.1 hF]
    set u := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
    set v := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) b
    have h3 := distBd (A.reduceFil P y) (A.reduceFil P y') u v
    linarith [dist_triangle (A.reduceFil P ((APF.RMA.box (y) (y')))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P y'))) ((APF.RMA.box (u) (v)))]
  · intro 𝒜' _ _ Z' φ w' g p' hZImpl hoff hpullCore
    obtain ⟨L, R, indepAux_39, hL⟩ := mulEqMulVec hpullCore.1
    have hW := matrixCast_12 P hpullCore hL
    have hF' : MatrixCond_2 P w' := by
      refine keyCoeff _ (R.map (Int.cast : ℤ → WittField P.1)) ?_
      rw [hW, Matrix.mul_assoc, oneEq_86 indepAux_39, Matrix.mul_one]
      exact hF
    refine ⟨hF', fun E' hEImpl => ?_⟩
    have hq : ∀ ω, isLocalFld _ L (fun l => (Z' l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (eNNRealId φ Z' β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [zModEqMulVec]
      ext β
      simp [eNNRealId, hL]
    have h1 := hconstAux _ Z' E' (p - p') (eNNRealId φ Z') (isLocalFld _ L) hEImpl (surjectiveAux_15 _ indepAux_39) hq
    have h2 := oneInfty2 _ _ _ _ _ _ h1 (liftCond_216 _ _ _ hoff)
    rw [sub_add_cancel] at h2
    have h3 := hZAux _ _ _ _ h2 (fun α => (hZImpl α).locA g) g⁻¹
    have hZZ : submAux_21 g⁻¹ (submAux_21 g Z) = Z := by
      rw [← hPAux_14, inv_mul_cancel]
      rfl
    rw [hZZ] at h3
    have h4 : dist (A.reduceFil P y) (S.ξ P.1 _ (Matrix.of fun α l => P.2 (w α l)) a) ≤ e := hR _ h3
    have hΦ : (fun α ω => isLocalFld _ L (fun l => E' l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      funext α ω
      exact zModEq_122 _ L _ α
    have hback : (fun α => ResGeo.moveVar g (ResGeo.moveVar g⁻¹
        (fun ω => isLocalFld ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α))) =
        fun α ω => isLocalFld _ L (fun l => E' l ω) α := by
      funext α
      exact funext fun ω => congrArg (fun ω => isLocalFld ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α)
        (g.1.apply_symm_apply ω)
    have hU : ResGeo.LocU fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      simpa only [zModEq_122] using h1.1
    change dist (A.reduceFil P (g • y)) (S.ξ P.1 E' _ a) ≤ e
    rw [hW, ← hc.matNeZero.pull E' L _ a hEImpl.1 hU hF, ← hΦ, ← hback, ← hc.matNeZero.zMod_5 _ _ a g h3.1 hF,
      hred, dist_smul]
    exact h4
  · intro 𝒜' _ _ Z' φ w' g p' p'' hZImpl ⟨E₀, dist12⟩ hoff hpullCore hs
    obtain ⟨L, R, indepAux_39, hL⟩ := mulEqMulVec hpullCore.1
    have hW := matrixCast_12 P hpullCore hL
    have hF' : MatrixCond_2 P w' := keyCoeff _ (L.map (Int.cast : ℤ → WittField P.1)) (hW ▸ hF)
    refine ⟨hF', fun E' hEImpl => ?_⟩
    have hq : ∀ ω, isLocalFld _ L (fun l => (Z l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (eNNRealId φ Z β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [zModEqMulVec]
      ext β
      simp [eNNRealId, hL]
    have h1 := hconstAux _ Z E₀ p (eNNRealId φ Z) (isLocalFld _ L) dist12 (surjectiveAux_15 _ indepAux_39) hq
    have h2 := hZAux _ _ _ _ h1 (fun β => (ResGeo.Loc.prodSubms hZImpl).comp fun v => φ v β) g
    have h3 := oneInfty2 _ _ _ _ _ _ h2 hoff
    have hΦ : (fun α ω => isLocalFld _ L (fun l => E₀ l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      funext α ω
      exact zModEq_122 _ L _ α
    have hU : ResGeo.LocU fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      simpa only [zModEq_122] using h1.1
    have hOneBound_24 : dist (A.reduceFil P (g • y))
        (S.ξ P.1 (fun α => ResGeo.moveVar g fun ω => isLocalFld _ L (fun l => E₀ l ω) α)
          (Matrix.of fun α l => P.2 (w' α l)) a) ≤ e := by
      rw [← hc.matNeZero.zMod_5 _ _ a g h1.1 hF', hΦ, hc.matNeZero.pull E₀ L _ a dist12.1 hU hF', ← hW, hred,
        dist_smul]
      exact hR E₀ dist12
    have hmodAux := hc.mod _ _ (Matrix.of fun α l => P.2 (w' α l)) a h3.1 hEImpl.1 hF'
    have hp : 0 ≤ p + p' := le_trans MeasureTheory.measureReal_nonneg h3.2
    have hp'' : 0 ≤ p'' := le_trans MeasureTheory.measureReal_nonneg hEImpl.2
    have diffExp : Real.log (((P.1 : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.memOfValuationLeOne := by
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
    have hH : ∀ α, √(ResGeo.H fun ω =>
        ResGeo.moveVar g (fun ω => isLocalFld _ L (fun l => E₀ l ω) α) ω - E' α ω) ≤
        √(Real.binEntropy (p + p' + p'') + (p + p' + p'') * (n * S.memOfValuationLeOne)) := by
      intro α
      refine Real.sqrt_le_sqrt ?_
      have h5 := hPAux_6 _ Z' _ E' (p + p') p'' h3 hEImpl hs α
      have h6Aux := mul_le_mul_of_nonneg_left diffExp (add_nonneg hp hp'')
      linarith
    have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hH α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hpos : 0 ≤ 4 * ((S.lam : ℝ) * n * ∑ x, (a x : ℝ)) := by positivity
    have hOneBound_31 := hmodAux.trans (mul_le_mul_of_nonneg_left hsum hpos)
    change dist (A.reduceFil P (g • y)) (S.ξ P.1 E' _ a) ≤ _
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add hOneBound_24 hOneBound_31
      _ = _ := by
        rw [SubRead.binBd]
        ring
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
end

/- P.M90249 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
/-- 用归纳法证明LinearIndependent。 -/
private theorem linearIndependentAux_3 {K ι : Type} [Field K] [Finite ι]
    (c : ι → ℕ) (v : ι → ι → K) (hd : ∀ i, v i i = 1)
    (ho : ∀ i i', i' ≠ i → v i' i ≠ 0 → c i' < c i) : LinearIndependent K v := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg
  suffices h : ∀ m i, c i = m → g i = 0 from fun i => h _ i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi
    have hs := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
    rw [Finset.sum_eq_single i (fun i' _ hNeA => ?_) (by simp)] at hs
    · simpa [hd] using hs
    · by_cases hvAux : v i' i = 0
      · simp [hvAux]
      · rw [ih (c i') (hi ▸ ho i i' hNeA hvAux) i' rfl, zero_mul]
/-- 用反证法证明MatrixCond_2。 -/
private theorem phaseGt {A : SmMask} {r : ℕ} (s : Fin r → A.psIdl) (T : Finset (Fin r))
    (P : A.prodMes) : MatrixCond_2 P fun I I' : {I // I ⊆ T} => phaseAux s I.1 I'.1 := by
  refine linearIndependentAux_3 (fun I => I.1.card) _ (fun I => ?_)
    (fun I I' hNeA hvAux => ?_)
  · simp [Matrix.of_apply, phaseAux]
  · have hsub : I'.1 ⊆ I.1 := by
      by_contra h
      exact hvAux (by simp only [Matrix.of_apply, phaseAux, h, ↓reduceIte, map_zero,
        WittVector.zero_coeff])
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun h => hNeA (Subtype.ext h)⟩)
/-- 组合各分量定义toFunSubset。 -/
private def toFunSubset (r : ℕ) : Unit ≃ {I : Finset (Fin r) // I ⊆ ∅} where
  toFun _ := ⟨∅, Finset.Subset.refl _⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv I := Subtype.ext (Finset.subset_empty.mp I.2).symm
/-- 定义insertAux_6的取值规则。 -/
private def insertAux_6 {r : ℕ} (a : Fin r) (T : Finset (Fin r)) :
    {I // I ⊆ T} ⊕ {I // I ⊆ T} → {I // I ⊆ insert a T}
  | .inl I => ⟨I.1, I.2.trans (Finset.subset_insert a T)⟩
  | .inr I => ⟨insert a I.1, Finset.insert_subset_insert a I.2⟩
/-- 分情形证明Function.Bijective。 -/
private theorem bijectiveInsert {r : ℕ} {a : Fin r} {T : Finset (Fin r)} (ha : a ∉ T) :
    Function.Bijective (insertAux_6 a T) := by
  have hI : ∀ I : {I // I ⊆ T}, a ∉ I.1 := fun I h => ha (I.2 h)
  constructor
  · rintro (I | I) (J | J) h <;> simp only [insertAux_6, Subtype.mk.injEq] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hI I (by rw [h]; exact Finset.mem_insert_self _ _)).elim
    · exact (hI J (by rw [← h]; exact Finset.mem_insert_self _ _)).elim
    · exact congrArg Sum.inr (Subtype.ext (by
        rw [← Finset.erase_insert (hI I), h, Finset.erase_insert (hI J)]))
  · intro K
    by_cases hK : a ∈ K.1
    · exact ⟨.inr ⟨K.1.erase a, Finset.subset_insert_iff.mp K.2⟩,
        Subtype.ext (Finset.insert_erase hK)⟩
    · exact ⟨.inl ⟨K.1, (Finset.subset_insert_iff_of_notMem hK).mp K.2⟩, rfl⟩
/-- 由Equiv.ofBijective构造zModElim。 -/
private def zModElim {r : ℕ} {a : Fin r} {T : Finset (Fin r)} (ha : a ∉ T) :
    {I // I ⊆ T} ⊕ {I // I ⊆ T} ≃ {I // I ⊆ insert a T} :=
  Equiv.ofBijective _ (bijectiveInsert ha)
/-- 分情形证明phaseAux恒等式。 -/
private theorem phaseEq_3 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hI : a ∉ I) (hJA : a ∉ J) :
    phaseAux s I (insert a J) = s a * phaseAux s I J := by
  unfold phaseAux
  by_cases h : I ⊆ J
  · have h' : I ⊆ insert a J := (Finset.subset_insert_iff_of_notMem hI).mpr h
    simp only [h, h', ↓reduceIte, Finset.insert_sdiff_of_notMem _ hI]
    exact Finset.prod_insert fun h'' => hJA (Finset.mem_sdiff.mp h'').1
  · have h' : ¬I ⊆ insert a J := mt (Finset.subset_insert_iff_of_notMem hI).mp h
    simp only [h, h', ↓reduceIte, mul_zero]
/-- 化简后证明phaseAux恒等式。 -/
private theorem phaseEq_4 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hI : a ∉ I) (hJA : a ∉ J) :
    phaseAux s (insert a I) (insert a J) = phaseAux s I J := by
  simp only [phaseAux, Finset.insert_subset_insert_iff hI, Finset.insert_sdiff_insert,
    Finset.sdiff_insert_of_notMem hJA]
/-- 化简后证明phaseAux为零。 -/
private theorem phaseEqZero_2 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hJA : a ∉ J) : phaseAux s (insert a I) J = 0 := by
  have h : ¬insert a I ⊆ J := fun h => hJA (h (Finset.mem_insert_self a I))
  simp only [phaseAux, h, ↓reduceIte]
/-- 化简后证明phaseAux恒等式。 -/
private theorem phaseEqInl {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {T : Finset (Fin r)} (ha : a ∉ T) (β l : {I // I ⊆ T} ⊕ {I // I ⊆ T}) :
    phaseAux s (zModElim ha β).1 (zModElim ha l).1 = matrixAux_31 Sum.inl Sum.inr (fun _ => s a)
      (inlInr_4 (fun I I' : {I // I ⊆ T} => phaseAux s I.1 I'.1)
        fun I I' : {I // I ⊆ T} => phaseAux s I.1 I'.1) β l := by
  have hI : ∀ I : {I // I ⊆ T}, a ∉ I.1 := fun I h => ha (I.2 h)
  simp only [zModElim, Equiv.ofBijective_apply, matrixAux_31]
  rcases β with I | I <;> rcases l with J | J <;>
    simp [insertAux_6, inlInr_4, phaseEq_3 s (hI I) (hI J),
      phaseEq_4 s (hI I) (hI J), phaseEqZero_2 s (hI J)]
/-- 逐点验证L.CosDist。 -/
private theorem unfoldInjective (hB : BaseLiftCond) {A : SmMask} {n : ℕ} {L : LiftData A n}
    (hU : L.FieldEqSubmatrixCond) {𝒜 σ 𝒜' σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] (e : 𝒜 ≃ 𝒜') (f : σ ≃ σ')
    {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.psIdl} {o : σ → ℕ} {D : ℝ} {c : ℕ} (h : L.CosDist z w o D c)
    {z' : 𝒜' → ℝ} {w' : σ' → 𝒜' → A.psIdl} {o' : σ' → ℕ} (hz : ∀ l, z' (e l) = z l)
    (hw : ∀ α l, w' (f α) (e l) = w α l) (ho : ∀ α, o' (f α) = o α) :
    L.CosDist z' w' o' D c := by
  classical
  unfold LiftData.CosDist at h ⊢
  have h1 := (((hB L hU).2 z w).2 _ _ c h).2.1 f.symm f.symm.injective
    fun q hq => (hq (f.symm.surjective q.1)).elim
  have h2 := (((hB L hU).2 z (w ∘ f.symm)).2 _ _ c h1).2.2 e z' w' e.injective (funext hz)
    fun α v => (Fintype.sum_equiv e _ _ fun l => ?_).symm
  · have ha' : cardIffValuationEq (n := n) o' = fun q => cardIffValuationEq o (f.symm q.1, q.2) :=
      funext fun q => by simp only [cardIffValuationEq, ← ho, f.apply_symm_apply]
    rw [ha']
    exact h2
  · have := hw (f.symm α) l
    rw [f.apply_symm_apply] at this
    simp [this]
/-- 由多项式不等式推出幂的上界。 -/
private theorem powBd35 (t j : ℕ) :
    (t + 1) ^ (j + 1) + (t + 1) ^ j ≤ (t + 1 + 1) ^ (j + 1) := by
  have h := Nat.pow_le_pow_left (Nat.le_succ (t + 1)) j
  rw [pow_succ, pow_succ]
  nlinarith
/-- 由多项式不等式推出幂的上界。 -/
private theorem factorialBoundPolyEqLe (c₀ t k : ℕ) :
    (c₀ + 3) * (t + 1) ^ (k + 1) - 3 + ((c₀ + 3) * (t + 1) ^ k - 3) + 2 + 1 ≤
      (c₀ + 3) * (t + 1 + 1) ^ (k + 1) - 3 := by
  have h := Nat.mul_le_mul_left (c₀ + 3) (powBd35 t k)
  have h1 := Nat.one_le_pow k (t + 1) (by omega)
  have h2 : 3 ≤ (c₀ + 3) * (t + 1) ^ k := by nlinarith
  have h3 : 3 ≤ (c₀ + 3) * (t + 1) ^ (k + 1) := by
    have := Nat.one_le_pow (k + 1) (t + 1) (by omega)
    nlinarith
  rw [mul_add] at h
  generalize (c₀ + 3) * (t + 1) ^ (k + 1) = X at h h3 ⊢
  generalize (c₀ + 3) * (t + 1) ^ k = Y at h h2 ⊢
  generalize (c₀ + 3) * (t + 1 + 1) ^ (k + 1) = Z at h ⊢
  omega
/-- 用归纳法证明和式的上界。 -/
private theorem powersetLeCard {r : ℕ} (T : Finset (Fin r)) (j : ℕ) :
    (∑ I ∈ T.powerset, if I.card ≤ j then 1 else 0 : ℕ) ≤ (T.card + 1) ^ j := by
  induction T using Finset.induction_on generalizing j with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, zero_le,
      ↓reduceIte, zero_add, one_pow, le_refl]
  | insert a T ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha]
    have hc : (∑ I ∈ T.powerset, if (insert a I).card ≤ j then 1 else 0 : ℕ) =
        ∑ I ∈ T.powerset, if I.card + 1 ≤ j then 1 else 0 :=
      Finset.sum_congr rfl fun I hI => by
        rw [Finset.card_insert_of_notMem fun h => ha (Finset.mem_powerset.mp hI h)]
    rw [hc]
    cases j with
    | zero =>
      have h0 : (∑ I ∈ T.powerset, if I.card + 1 ≤ 0 then 1 else 0 : ℕ) = 0 :=
        Finset.sum_eq_zero fun I _ => by simp
      have h1 := ih 0
      rw [pow_zero] at h1 ⊢
      omega
    | succ j =>
      have h0 : (∑ I ∈ T.powerset, if I.card + 1 ≤ j + 1 then 1 else 0 : ℕ) =
          ∑ I ∈ T.powerset, if I.card ≤ j then 1 else 0 :=
        Finset.sum_congr rfl fun I _ => by simp only [Nat.add_le_add_iff_right]
      have h1 := ih (j + 1)
      have h2 := ih j
      have h3 := powBd35 T.card j
      omega
/-- 由整数约束推出和式的上界。 -/
private theorem cardLePow_24 {r n : ℕ} (S : Finset (Fin r)) (j : ℕ) (hS : S.card ≤ r)
    (hj : j ≤ n) : ∑ I : {I // I ⊆ S}, (j - I.1.card) ≤ n * (r + 1) ^ n := by
  have h1 : ∀ I : {I // I ⊆ S}, j - I.1.card ≤ j * (if I.1.card ≤ j then 1 else 0) :=
    fun I => by split_ifs with h <;> omega
  calc ∑ I : {I // I ⊆ S}, (j - I.1.card)
      ≤ ∑ I : {I // I ⊆ S}, j * (if I.1.card ≤ j then 1 else 0) :=
        Finset.sum_le_sum fun I _ => h1 I
    _ = j * ∑ I ∈ S.powerset, (if I.card ≤ j then 1 else 0) := by
        rw [← Finset.mul_sum, Finset.sum_subtype S.powerset fun _ => Finset.mem_powerset]
    _ ≤ j * (S.card + 1) ^ j := Nat.mul_le_mul_left _ (powersetLeCard S j)
    _ ≤ n * (r + 1) ^ n := Nat.mul_le_mul hj
        ((Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_le_pow_right (by omega) hj))
/-- 改写后证明基数恒等式。 -/
private theorem cardEq_194 {r : ℕ} (S : Finset (Fin r)) :
    Fintype.card {I // I ⊆ S} = 2 ^ S.card := by
  rw [Fintype.card_of_subtype S.powerset fun _ => Finset.mem_powerset, Finset.card_powerset]
/-- 由多项式不等式推出乘积的上界。 -/
private theorem finsuppLeCard {n c₀ P U : ℕ} (hn : 0 < n) (hP : 1 ≤ P)
    (h : 100 * n ^ 2 * (c₀ + 1) * P ≤ U) : 8 * (n * P) + 12 + 2 * ((c₀ + 3) * P) ≤ U := by
  have hn2 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  have h1 : n * P ≤ n ^ 2 * (c₀ + 1) * P := by
    have : n ≤ n ^ 2 * (c₀ + 1) := hn2.trans (Nat.le_mul_of_pos_right _ (by omega))
    exact Nat.mul_le_mul_right _ this
  have h2 : (c₀ + 1) * P ≤ n ^ 2 * (c₀ + 1) * P := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h3 : 1 ≤ (c₀ + 1) * P := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h4 : (c₀ + 3) * P ≤ 3 * ((c₀ + 1) * P) := by nlinarith
  rw [mul_assoc, mul_assoc] at h
  rw [mul_assoc] at h1 h2
  omega
/-- 逐步推得和式的上界。 -/
private theorem addBound_228 {A : SmMask} {n : ℕ} {L : LiftData A n} (hU : L.FieldEqSubmatrixCond) {H T : ℝ}
    {G : NumberFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : SignVec L G c₀) : G.r + 1 ≤ L.U := by
  have h := hF.count.2
  have hn : n ≠ 0 := (hU.arithAllDegreesFormLe.2.1).ne'
  have h1 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn _
  have h2 : 1 ≤ 100 * n ^ 2 * (c₀ + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc G.r + 1 ≤ (G.r + 1) ^ n := h1
    _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ h2
    _ ≤ L.U := h
/-- 由多项式不等式推出L.x的上界。 -/
private theorem smallBound {A : SmMask} {n : ℕ} {L : LiftData A n} (hU : L.FieldEqSubmatrixCond) {H T : ℝ}
    {G : NumberFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : SignVec L G c₀) {m : ℕ} (hm : m ≤ G.r) :
    L.x ≤ L.J - (G.ℓ + 4 * L.x) * m ∧ L.J - (G.ℓ + 4 * L.x) * m ≤ L.J := by
  have hSigma : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithAllDegreesFormLe.1
  have hxU : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have hH : 1 ≤ L.H := hU.size.2.2.1
  have pointsAux_13 : (L.U : ℝ) ^ 2 ≤ (L.U : ℝ) ^ 36 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hUx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have := hU.size.1
    have : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    nlinarith
  have hxJ : 4 * L.U * L.x ≤ 3 / 4 * L.J := by
    have h1 : (L.U : ℝ) ^ 2 * L.x ≤ (L.U : ℝ) ^ 36 * L.x := mul_le_mul_of_nonneg_right pointsAux_13 hx0
    have h2 : 100 * L.U * L.x ≤ (L.U : ℝ) ^ 2 * L.x := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSigma (by linarith)) hx0
    nlinarith
  have hℓ := G.weight
  have hSizeEq := hF.size.1
  have hm' : (m : ℝ) ≤ G.r := by exact_mod_cast hm
  have hr : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast addBound_228 hU hF
  have h1 : G.ℓ * m ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hm' hℓ.1
  have h2 : L.x * m ≤ L.x * G.r := mul_le_mul_of_nonneg_left hm' hx0
  have h3 : L.x * (G.r + 1) ≤ L.x * L.U := mul_le_mul_of_nonneg_left hr hx0
  have h4 : 0 ≤ (G.ℓ + 4 * L.x) * m := mul_nonneg (by linarith) (Nat.cast_nonneg m)
  constructor <;> nlinarith
/-- 整理多项式得L.x的上界。 -/
private theorem submEqBound {A : SmMask} {n : ℕ} {L : LiftData A n} (hU : L.FieldEqSubmatrixCond) {H T : ℝ}
    {G : NumberFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : SignVec L G c₀) {i : ℕ}
    {I : Finset (Fin G.r)} (h : i + I.card ≤ G.r) :
    L.x ≤ smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I ∧
      smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I ≤ L.J := by
  have e : smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I =
      L.J - (G.ℓ + 4 * L.x) * ((i + I.card : ℕ) : ℝ) := by
    unfold smE
    push_cast
    ring
  rw [e]
  exact smallBound hU hF h
/-- 改写后证明和式非负。 -/
private theorem weightedOrderBound {ι : Type} [Fintype ι] (o : ι → ℕ) (z : ι → ℝ) (J : ℝ)
    (h0 : ∀ l, 0 ≤ z l) (hJA : ∀ l, z l ≤ J) :
    0 ≤ ∑ l, (o l : ℝ) * z l ∧ ∑ l, (o l : ℝ) * z l ≤ J * ((∑ l, o l : ℕ) : ℝ) := by
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (h0 l), ?_⟩
  rw [Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => by
    rw [mul_comm J]
    exact mul_le_mul_of_nonneg_left (hJA l) (Nat.cast_nonneg _)
/-- 由多项式不等式推出幂的上界。 -/
private theorem lamBound_60 {κ lam J U D M c : ℝ} (hκ : κ ≤ 2 / 5 * lam ^ 2) (hJA : 0 ≤ J)
    (hU : 0 < U) (hD0 : 0 ≤ D) (hD : D ≤ J * (2 * M)) (hc : c ≤ U) (hM : 8 / 5 * M + 2 ≤ U) :
    2 * (κ * D + c * (lam ^ 2 * J / U)) ≤ U * lam ^ 2 * J := by
  have hΛ : 0 ≤ lam ^ 2 * J := mul_nonneg (sq_nonneg _) hJA
  have h1 : κ * D ≤ 2 / 5 * lam ^ 2 * (J * (2 * M)) :=
    mul_le_mul hκ hD hD0 (by positivity)
  have h2 : c * (lam ^ 2 * J / U) ≤ lam ^ 2 * J := by
    rw [← mul_div_assoc, div_le_iff₀ hU]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right hM hΛ
  nlinarith
/-- 用归纳法证明该结论。 -/
theorem sizeCastNonneg : CardCondHeightTransferCond_4 := by
  intro hB hO hM hSp hSB A n L hU H T G c₀ hF S
  have hx0 : 0 ≤ L.x := by linarith [hU.size.2.2.2, (show (0 : ℝ) ≤ L.U from Nat.cast_nonneg _)]
  have hJ0Aux : 0 ≤ L.J := by
    have := (smallBound hU hF (Nat.zero_le G.r)).1
    rw [Nat.cast_zero, mul_zero, sub_zero] at this
    linarith
  induction S using Finset.induction_on with
  | empty =>
    intro i j hi hj
    have hi' : i ≤ G.r := by simpa using hi
    have h1 := hF.base.2 i hi' j hj
    have hc : (c₀ + 3) * ((∅ : Finset (Fin G.r)).card + 1) ^ j - 3 = c₀ := by simp
    have hD : ∑ I : {I // I ⊆ (∅ : Finset (Fin G.r))}, ((j - I.1.card : ℕ) : ℝ) *
        smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1 =
        j * (L.J - (G.ℓ + 4 * L.x) * i) := by
      rw [← (toFunSubset G.r).sum_comp]
      simp [toFunSubset, smE]
    rw [hc, hD]
    exact unfoldInjective hB hU (toFunSubset G.r) (toFunSubset G.r) h1
      (fun _ => by simp [toFunSubset, smE])
      (fun _ _ => by simp [toFunSubset, phaseAux]) fun _ => by simp [toFunSubset]
  | insert a S ha ih =>
    intro i j hi hj
    have hct : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
    rw [hct] at hi ⊢
    rcases j with _ | k
    · have h0 := hSB L hU
        (fun I : {I // I ⊆ insert a S} => smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
        (fun I I' : {I // I ⊆ insert a S} => phaseAux G.s I.1 I'.1) 0 0 0
      have h1 := (h0.2 (h0.1 fun P => phaseGt G.s _ P)).1 0
        ((c₀ + 3) * (S.card + 1 + 1) ^ 0 - 3) le_rfl (Nat.zero_le _)
      simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
      exact h1
    · have hX := ih i (k + 1) (by omega) hj
      have hY := ih (i + 1) k (by omega) (by omega)
      set realAux_2 := fun I : {I // I ⊆ S} =>
        smE (L.J - (G.ℓ + 4 * L.x) * (i : ℕ)) (G.ℓ + 4 * L.x) I.1 with maxNonnegative_9
      set hLeSupOfLeLeftEq := fun I : {I // I ⊆ S} =>
        smE (L.J - (G.ℓ + 4 * L.x) * ((i + 1 : ℕ) : ℝ)) (G.ℓ + 4 * L.x) I.1 with hMap_293
      set hAsIdealEq := fun I I' : {I // I ⊆ S} => phaseAux G.s I.1 I'.1 with hwS
      set hImMono := fun I : {I // I ⊆ S} => k + 1 - I.1.card with hPrimrecSuccEqZero_7
      set hRatFuncEq := fun I : {I // I ⊆ S} => k - I.1.card with hAboveEqAboveBound
      set hElimEq_18 := ∑ I : {I // I ⊆ S}, ((k + 1 - I.1.card : ℕ) : ℝ) * realAux_2 I with hDX
      set IdealBind := ∑ I : {I // I ⊆ S}, ((k - I.1.card : ℕ) : ℝ) * hLeSupOfLeLeftEq I with hPowEqLtTwoPowSelf_2
      set mvPBd4 := (c₀ + 3) * (S.card + 1) ^ (k + 1) - 3 with hcXCore
      set ratFunc_6 := (c₀ + 3) * (S.card + 1) ^ k - 3 with hcY
      have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
      have hN := finsuppLeCard hU.arithAllDegreesFormLe.2.1 hP1 hF.count.2
      have hSumMemSupport : ∑ I, hImMono I ≤ n * (G.r + 1) ^ n := cardLePow_24 S (k + 1) (by omega) hj
      have hsY : ∑ I, hRatFuncEq I ≤ n * (G.r + 1) ^ n := cardLePow_24 S k (by omega) (by omega)
      have hNLeAdd : n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ hP1
      have hpX : (S.card + 1) ^ (k + 1) ≤ (G.r + 1) ^ n :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hj)
      have hSubLeMul : (S.card + 1) ^ k ≤ (G.r + 1) ^ n :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hPowEq_734 : mvPBd4 ≤ (c₀ + 3) * (G.r + 1) ^ n :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hpX)
      have hRatFuncEq_4 : ratFunc_6 ≤ (c₀ + 3) * (G.r + 1) ^ n :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hSubLeMul)
      have hcard : Fintype.card {I // I ⊆ S} ≤ 2 ^ G.r := by
        rw [cardEq_194]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hNBound_5 := hF.count.1
      have hRealEq_12 : ∀ I, L.x ≤ realAux_2 I ∧ realAux_2 I ≤ L.J := fun I =>
        submEqBound hU hF (by have := Finset.card_le_card I.2; omega)
      have hPowerset : ∀ I, L.x ≤ hLeSupOfLeLeftEq I ∧ hLeSupOfLeLeftEq I ≤ L.J := fun I =>
        submEqBound hU hF (by have := Finset.card_le_card I.2; omega)
      have hSumEq_66 : 0 ≤ hElimEq_18 ∧ hElimEq_18 ≤ L.J * ((∑ I, hImMono I : ℕ) : ℝ) :=
        weightedOrderBound hImMono realAux_2 L.J (fun I => hx0.trans (hRealEq_12 I).1) fun I => (hRealEq_12 I).2
      have hSumEq_88 : 0 ≤ IdealBind ∧ IdealBind ≤ L.J * ((∑ I, hRatFuncEq I : ℕ) : ℝ) :=
        weightedOrderBound hRatFuncEq hLeSupOfLeLeftEq L.J (fun I => hx0.trans (hPowerset I).1) fun I => (hPowerset I).2
      have hSumEqBy_10 : ((∑ I, hImMono I : ℕ) : ℝ) + ((∑ I, hRatFuncEq I : ℕ) : ℝ) ≤ 2 * (n * (G.r + 1) ^ n : ℕ) := by
        have : ∑ I, hImMono I + ∑ I, hRatFuncEq I ≤ 2 * (n * (G.r + 1) ^ n) := by omega
        exact_mod_cast this
      have hD : hElimEq_18 + IdealBind ≤ L.J * (2 * (n * (G.r + 1) ^ n : ℕ)) := by nlinarith
      have unitAux_4 : (8 * (n * (G.r + 1) ^ n) + 12 : ℕ) ≤ (L.U : ℝ) := by
        exact_mod_cast (show 8 * (n * (G.r + 1) ^ n) + 12 ≤ L.U by omega)
      have hU0Aux : (0 : ℝ) < L.U := by exact_mod_cast (show 0 < L.U by omega)
      push_cast at unitAux_4
      have epAux_3 : L.SrLam (Sum.elim realAux_2 hLeSupOfLeLeftEq) (cardIffValuationEq (Sum.elim hImMono hRatFuncEq))
          (L.S.κ * (hElimEq_18 + IdealBind) + ((mvPBd4 + ratFunc_6 + 1 : ℕ) : ℝ) * L.logA) (mvPBd4 + ratFunc_6) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [Fintype.card_sum]
          omega
        · rintro (I | I)
          · exact (hRealEq_12 I).1
          · exact (hPowerset I).1
        · have h := (hO L.S (Sum.elim hImMono hRatFuncEq) (by rintro (I | I) <;> simp [hPrimrecSuccEqZero_7, hAboveEqAboveBound] <;> omega)).2.1
          rw [Fintype.sum_sum_type] at h
          refine h.trans ?_
          exact_mod_cast (show ∑ I, hImMono I + ∑ I, hRatFuncEq I ≤ L.U by omega)
        · unfold LiftData.logA LiftData.top
          have hc : ((mvPBd4 + ratFunc_6 + 1 : ℕ) : ℝ) ≤ L.U := by
            exact_mod_cast (show mvPBd4 + ratFunc_6 + 1 ≤ L.U by omega)
          exact lamBound_60 hU.lam.2.2 hJ0Aux hU0Aux (add_nonneg hSumEq_66.1 hSumEq_88.1) hD hc
            (by push_cast; linarith)
        · omega
      have hclosedAux := ((hSB L hU realAux_2 hAsIdealEq hImMono hElimEq_18 mvPBd4).2 hX).2.2.2.2.2 hLeSupOfLeLeftEq hAsIdealEq hRatFuncEq IdealBind ratFunc_6 epAux_3 hY
      have invLeInv : L.ParTest (Sum.elim realAux_2 hLeSupOfLeLeftEq) (Sum.elim hImMono hRatFuncEq) (hElimEq_18 + IdealBind) (mvPBd4 + ratFunc_6 + 2) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Fintype.card_sum]
          omega
        · rintro (I | I)
          · exact (hRealEq_12 I).1
          · exact (hPowerset I).1
        · rintro (I | I) <;> simp [hPrimrecSuccEqZero_7, hAboveEqAboveBound] <;> omega
        · rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr]
          omega
        · rw [abs_of_nonneg (add_nonneg hSumEq_66.1 hSumEq_88.1)]
          have := mul_le_mul_of_nonneg_right
            (show (8 * (n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U by push_cast; linarith) hJ0Aux
          push_cast at hD this
          nlinarith
        · omega
      have hPl : InjectiveElimCond (Sum.inl : {I // I ⊆ S} → _) Sum.inr (Sum.elim hImMono hRatFuncEq) :=
        ⟨by rw [Sum.elim_inl_inr]; exact Function.injective_id,
          fun β => by simp only [Sum.elim_inl, Sum.elim_inr, hPrimrecSuccEqZero_7, hAboveEqAboveBound]; omega⟩
      have hZAux : L.MatAlg (Sum.elim realAux_2 hLeSupOfLeLeftEq) (inlInr_4 hAsIdealEq hAsIdealEq) Sum.inl Sum.inr (G.ℓ + 2 * L.x) :=
        hM L hU realAux_2 hLeSupOfLeLeftEq hAsIdealEq hAsIdealEq id id (G.ℓ + 2 * L.x) (by omega) fun N hN b =>
          ⟨fun l => if l = b then N else 0, fun l => by
            by_cases hl : l = b
            · subst hl
              simp only [↓reduceIte]
              calc |(N : ℝ)| * Real.exp (hLeSupOfLeLeftEq l + 2 * L.x)
                  ≤ Real.exp (G.ℓ + 2 * L.x) * Real.exp (hLeSupOfLeLeftEq l + 2 * L.x) :=
                    mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
                _ = Real.exp (realAux_2 l) := by
                    rw [← Real.exp_add]
                    congr 1
                    simp only [maxNonnegative_9, hMap_293, smE]
                    push_cast
                    ring
            · simp [hl, (Real.exp_pos _).le], fun α => by simp [natDeg, hwS, mul_comm]⟩
      have hlh : localHeight (G.s a) ≤ G.ℓ := by
        unfold localHeight
        rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
        exact max_le (Real.one_le_exp G.weight.1) (G.normLeHeight a)
      have hOneEq_12 : G.ℓ + 2 * L.x ≤ 2 * L.J := by
        have hr1 : (1 : ℝ) ≤ G.r := by exact_mod_cast Fin.pos a
        have h1 : G.ℓ ≤ G.ℓ * G.r := le_mul_of_one_le_right G.weight.1 hr1
        have h2 := (smallBound hU hF (le_refl G.r)).1
        have h3 : G.ℓ + 4 * L.x ≤ (G.ℓ + 4 * L.x) * G.r :=
          le_mul_of_one_le_right (by linarith [G.weight.1]) hr1
        linarith [G.weight.2, hF.size.1]
      have hElimEq_46 := hSp L hU (Sum.elim realAux_2 hLeSupOfLeLeftEq) (inlInr_4 hAsIdealEq hAsIdealEq) (Sum.elim hImMono hRatFuncEq) Sum.inl Sum.inr
        (G.s a) (G.ℓ + 2 * L.x) (hElimEq_18 + IdealBind) (mvPBd4 + ratFunc_6 + 2) invLeInv hPl hZAux (by linarith) hOneEq_12
        (fun v hvAux => G.off a v (by exact_mod_cast hvAux)) hclosedAux
      have hmono := ((hSB L hU _ _ _ _ _).2 hElimEq_46).1 (hElimEq_18 + IdealBind)
        ((c₀ + 3) * (S.card + 1 + 1) ^ (k + 1) - 3) le_rfl (factorialBoundPolyEqLe c₀ S.card k)
      have hI : ∀ I : {I // I ⊆ S}, (insert a I.1).card = I.1.card + 1 := fun I =>
        Finset.card_insert_of_notMem fun h => ha (I.2 h)
      have hz : ∀ l, smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) (zModElim ha l).1 =
          Sum.elim realAux_2 hLeSupOfLeLeftEq l := by
        rintro (I | I)
        · rfl
        · simp only [zModElim, Equiv.ofBijective_apply, insertAux_6, Sum.elim_inr, hMap_293,
            smE, hI]
          push_cast
          ring
      have ho : ∀ β, k + 1 - (zModElim ha β).1.card = Sum.elim hImMono hRatFuncEq β := by
        rintro (I | I)
        · rfl
        · simp only [zModElim, Equiv.ofBijective_apply, insertAux_6, Sum.elim_inr, hAboveEqAboveBound, hI]
          omega
      have hbalanced : ∑ K : {I // I ⊆ insert a S}, ((k + 1 - K.1.card : ℕ) : ℝ) *
          smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) K.1 = hElimEq_18 + IdealBind := by
        rw [← (zModElim ha).sum_comp]
        simp_rw [ho, hz]
        rw [Fintype.sum_sum_type]
        rfl
      rw [hbalanced]
      exact unfoldInjective hB hU (zModElim ha) (zModElim ha) hmono hz
        (fun β l => phaseEqInl G.s ha β l) ho
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M49240 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId)
/-- 改写后证明radius恒等式。 -/
private theorem isoEqEq3 {K : Type} [Field K] (W : GsGeo K) (g : APF.Ultralimits.sgEquiv) (z : W.M.F) :
    radius (W.actFil g z).negShift = radius z.negShift := by
  have e : (W.actFil g z).negShift = W.actFil g z.negShift := by rw [L2F.negShift, W.sgMatEq]; rfl
  rw [e, RMA.radius, RMA.radius, ← (W.isoAux2 g).dist_eq z.negShift 0, W.exFilter]
/-- 逐步推得距离的上界。 -/
private theorem distLeMul_52 {K : Type} [Field K] (W : GsGeo K) (g : APF.Ultralimits.sgEquiv) (z : W.M.F) :
    dist z (W.actFil g z) ≤ 2 * radius z.negShift := by
  have e : dist z (W.actFil g z) = dist z.negShift (W.actFil g z.negShift) := by
    rw [← L2F.dist17 z (W.actFil g z) (-z.mom1)]
    rfl
  have e0 : dist 0 (W.actFil g z.negShift) = radius z.negShift := by
    rw [← W.exFilter g, (W.isoAux2 g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.negShift (W.actFil g z.negShift) ≤ dist z.negShift 0 + dist 0 (W.actFil g z.negShift) := dist_triangle _ _ _
    _ = 2 * radius z.negShift := by rw [e0, two_mul]; rfl
/-- 改写后证明radius恒等式。 -/
private theorem resEq_32 {A : SmMask} (P : A.prodMes) (y : A.M.F) :
    radius (A.reduceFil P y).negShift = radius y.negShift := by
  change radius ((A.reduceFil P y).shift (-(A.reduceFil P y).mom1)) = radius (y.shift (-y.mom1))
  rw [SmMask.resE2, ← SmMask.res9, SmMask.res3]
/-- 以求和定义zMod_39。 -/
private def zMod_39 {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ) (ψ : (𝒜 → ℤ) → 𝒜 → ℤ) :
    (𝒜 → ZMod q) →+ (𝒜 → ZMod q) where
  toFun u β := ∑ α, u α * (ψ (Pi.single α 1) β : ZMod q)
  map_zero' := by
    funext β
    simp
  map_add' u u' := by
    funext β
    simp [add_mul, Finset.sum_add_distrib]
/-- 分情形证明zMod_39恒等式。 -/
private theorem zModEq_169 {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : ∀ v v', ψ (v + v') = ψ v + ψ v') (v : 𝒜 → ℤ) :
    zMod_39 q ψ (fun α => (v α : ZMod q)) = fun β => (ψ v β : ZMod q) := by
  let f : (𝒜 → ℤ) →+ (𝒜 → ℤ) := AddMonoidHom.mk' ψ hψ
  have hvAux : ψ v = ∑ α, v α • ψ (Pi.single α 1) := by
    change f v = ∑ α, v α • f (Pi.single α 1)
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_zsmul]
    congr 1
    funext β
    by_cases hb : β = α <;> simp [hb]
  funext β
  rw [hvAux]
  simp [zMod_39, Finset.sum_apply]
/-- 逐点验证Function.Surjective。 -/
private theorem surjectiveZMod {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : ValFinty ψ) : Function.Surjective (zMod_39 q ψ) := by
  intro u
  choose k hk using fun α => ZMod.intCast_surjective (n := q) (u α)
  obtain ⟨v, hvAux⟩ := hψ.2 k
  refine ⟨fun α => (v α : ZMod q), ?_⟩
  rw [zModEq_169 q hψ.1, hvAux]
  exact funext hk
/-- 逐点验证该结论。 -/
theorem arithRep : HeightTransferCond_10 := by
  intro hM hT hEvalGtElim A n S 𝒜 _ _ F
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, resAux_22, hVarArithVar, hVarArithVar_2, -⟩ :=
    Arithmetic.E.arithElimInr
  refine ⟨?rep, ?mono, ?box, ?comp, ?move, ?sym⟩
  case rep =>
    intro σ _ _ w a y e p m h
    obtain ⟨B, hB, hw⟩ := h
    refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
    obtain ⟨hfr, hd⟩ := hw P hP logHt8
    exact ⟨S.mvPEqEval w a P E, fun g hg => (hEvalGtElim S P w E hP hfr hE.1).fix a g hg, hd E hE⟩
  case mono =>
    intro y e p m e' p' m' h he hp hm
    exact (hM S).mono h hm fun P _ hq E hE => by
      obtain ⟨x, hx, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
      exact ⟨x, hx, hd.trans he⟩
  case box =>
    intro y y' e e' p m m' h h' hy hy'
    obtain ⟨-, -, hC⟩ := hT S y y' hy hy'
    refine (hM S).mono ((hM S).and ((hM S).and h h') hC) le_rfl fun P _ hq E hE => ?_
    obtain ⟨⟨hq, hq'⟩, -, ht, -⟩ := hq
    obtain ⟨u, hu, d1⟩ := hq E hE
    obtain ⟨u', hu', d2⟩ := hq' E hE
    refine ⟨(APF.RMA.box (u) (u')), fun g hg => ?_, ?_⟩
    · change (A.rkBd P).actFil g ((APF.RMA.box (u) (u'))) = (APF.RMA.box (u) (u'))
      rw [GsGeo.sgAbsEq2]
      exact congrArg₂ (fun v w : (A.rkBd P).M.F => APF.RMA.box v w) (hu g hg) (hu' g hg)
    · have powInj := RMA.distBd (A.reduceFil P y) (A.reduceFil P y') u u'
      have triA := dist_triangle (A.reduceFil P ((APF.RMA.box (y) (y')))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P y'))) ((APF.RMA.box (u) (u')))
      linarith
  case comp =>
    intro y e p m φ hφ hL h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    obtain ⟨u, hu, d1⟩ := hq E hE
    refine ⟨L2F.comp φ hφ u, fun g hg => ?_, ?_⟩
    · have e0 := Arithmetic.E.UnivFilterH.WinWt.MatAlg.pushNegEq
        (⟨((A.rkBd P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
          (A.rkBd P).M.Sub Unit →o (A.rkBd P).M.Sub Unit) ((A.rkBd P).rank_act g Unit)
        (((A.rkBd P).act.hom g).app Unit).map_top' hφ hL.continuous u
      exact e0.trans (congrArg (L2F.comp φ hφ) (hu g hg))
    · have e1 : A.reduceFil P (L2F.comp φ hφ y) = L2F.comp φ hφ (A.reduceFil P y) :=
        Arithmetic.E.UnivFilterH.WinWt.MatAlg.pushNegEq (A.polyE P) (A.rank_red P) (A.redEqTop2 P) hφ
          hL.continuous y
      rw [e1]
      refine ((L2F.lipschitzWith4 hφ hL).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact d1
  case move =>
    intro φ ψ g y e p p' m hloc hoff hψ hψφ h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    have hgECore := resAux_22 _ (submAux_21 g F) (eNNRealId φ F) _ p p' (hVarArithVar _ F E p hE hloc g) hoff
    have hEImpl := hVarArithVar_2 _ (eNNRealId φ F) (fun α => moveVar g (E α)) (p + p') F (zMod_39 _ ψ) hgECore
      (surjectiveZMod _ hψ) fun ω => by
        rw [zModEq_169 _ hψ.1]
        exact funext fun β => by
          rw [show (fun α => eNNRealId φ F α ω) = φ fun α => F α ω from rfl, hψφ]
    obtain ⟨x, hx, hd⟩ := hq _ hEImpl
    refine ⟨g⁻¹ • x, fun h hh => ?_, ?_⟩
    · have hk : (g * h * g⁻¹) • x = x := by
        refine hx _ fun β => ?_
        funext ω
        change zMod_39 _ ψ (fun α => moveVar g (E α) ((g * h * g⁻¹).1.symm ω)) β =
          zMod_39 _ ψ (fun α => moveVar g (E α) ω) β
        refine congrArg (fun v => zMod_39 _ ψ v β) (funext fun α => ?_)
        exact congrFun ((Arithmetic.E.UFRep.locEq_19 g h (E α)).trans (congrArg (moveVar g) (hh α))) ω
      rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
    · rw [show A.reduceFil P (g⁻¹ • y) = g⁻¹ • A.reduceFil P y from SmMask.res5 P g⁻¹ y, dist_smul]
      exact hd
  case sym =>
    intro I g y e p m m' h hf
    refine (hM S).mono ((hM S).and h hf) le_rfl fun P _ ⟨hq, E, hE, hI⟩ => ?_
    obtain ⟨u, hu, hd⟩ := hq E hE
    have hr : A.reduceFil P (g • y) = g • A.reduceFil P y := SmMask.res5 P g y
    have hd' : dist (g • A.reduceFil P y) (g • u) ≤ e := by rwa [dist_smul]
    refine ⟨_, fun ω α => moveVar g (E α) ω, g • u, hI, fun h hh => ?_, fun g' _ => ?_, hr ▸ hd'⟩
    · have hk : ∀ α, moveVar (g⁻¹ * h * g) (E α) = E α := fun α => by
        funext ω
        have e1 := congrFun (congrFun hh (g.1 ω)) α
        have hω : (g⁻¹ * h * g).1.symm ω = g.1.symm (h.1.symm (g.1 ω)) := by
          rw [Equiv.symm_apply_eq]
          simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        change E α ((g⁻¹ * h * g).1.symm ω) = E α ω
        rw [hω]
        simpa [moveVar] using e1
      rw [← mul_smul, show h * g = g * (g⁻¹ * h * g) by group, mul_smul, hu _ hk]
    · have hz := distLeMul_52 (A.rkBd P) g' (g • A.reduceFil P y)
      rw [show (A.rkBd P).actFil g' (g • A.reduceFil P y) = g' • g • A.reduceFil P y from rfl] at hz
      have hc : radius (g • A.reduceFil P y).negShift = radius y.negShift :=
        (isoEqEq3 (A.rkBd P) g (A.reduceFil P y)).trans (resEq_32 P y)
      have h1 := dist_triangle4 (g • u) (g • A.reduceFil P y) (g' • g • A.reduceFil P y) (g' • g • u)
      have h2 : dist (g' • g • A.reduceFil P y) (g' • g • u) ≤ e := by rwa [dist_smul]
      rw [dist_comm] at hd'
      linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA CAT0
open APF.ResGeo (pairV SameLaw)
namespace SubmLocCond_4
variable {Γ : Type}
/-- 整理多项式得SameLaw。 -/
theorem allInjEq {E₁ E₂ E₃ E₄ : MSS → Γ} (h : Indep (pairV E₄ E₃) (pairV E₂ E₁))
    (indepAux_50 : Indep E₄ E₃) (h₂₁ : Indep E₂ E₁)
    (l : SameLaw E₃ E₁) : SameLaw (pairV (pairV E₄ E₃) (pairV E₂ E₁))
        (pairV (pairV E₄ E₁) (pairV E₂ E₃)) := by
  have all : ∀ a b c d : Γ, eventProb (fun ω => (E₄ ω = a ∧ E₃ ω = b) ∧ E₂ ω = c ∧ E₁ ω = d) =
      eventProb (fun ω => E₄ ω = a) * eventProb (fun ω => E₁ ω = b) *
               (eventProb (fun ω => E₂ ω = c) * eventProb fun ω => E₁ ω = d) := fun a b c d => by
    have e := h.2.2 (a, b) (c, d)
    simp only [Prod.mk.injEq] at e
    rw [e, indepAux_50.2.2, h₂₁.2.2, l b]
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [Prod.mk.injEq]
  refine (all a b c d).trans (Eq.trans ?_
      ((all a d c b).symm.trans (ResGeo.ExpDep.propextSmEq fun ω => by tauto)))
  ring
/-- 逐点验证moveVar恒等式。 -/
theorem eIdL (g : APF.Ultralimits.sgEquiv) (E : MSS → Γ) : moveVar g⁻¹ (moveVar g E) = E :=
  funext fun ω => congrArg E (g.1.symm_apply_apply ω)
end SubmLocCond_4
open SubmLocCond_4
/-- 逐点验证该结论。 -/
theorem locFix : HeightTransferCond_19 := by
  intro K _ W Γ E x δ loc fix cardBd
  have statement_eq_proof_type : ∀ a b : sgEquiv, moveVar a E = moveVar b E → a • x = b • x := fun a b e => by
    have := fix (b⁻¹ * a) ((congrArg (moveVar b⁻¹) e).trans (eIdL b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have mat15 : ∀ a b : sgEquiv, Indep (moveVar a E) (moveVar b E) → dist (b • x) (a • x) ≤ δ := fun a b h => by
    have h' := h.locA b⁻¹
    rw [eIdL] at h'
    have := cardBd (b⁻¹ * a) h'
    rwa [← dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h => ?_, fun g g' h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := ResGeo.ExpDep.exDependsOn loc (loc.locA h)
    obtain ⟨g, I', disjointSpan, elimNeZero⟩ := ResGeo.exDisjoint I ∅
    rw [Finset.union_empty] at disjointSpan
    have hg := elimNeZero.dependsOn4 (Finset.disjoint_empty_left _) (Z := E) (by rwa [Finset.empty_union])
    rw [Finset.empty_union] at hg
    have d₁ := cardBd g (ResGeo.indepA hg hE disjointSpan)
    have d₂ := mat15 g h (ResGeo.indepA hg hh disjointSpan)
    linarith [dist_triangle_right x (h • x) (g • x)]
  · have h' : Indep (pairV (moveVar (g' * g) E) (moveVar g' E)) (pairV (moveVar g E) E) := h
    have hDistEqMono : dist x (g' • x) ≤ δ :=
      cardBd g' (h'.mono (ResGeo.ExpDep.smInj2 _ _)
          (ResGeo.ExpDep.smInj2 _ _))
    have hDistEqMatrix : dist (g • x) ((g' * g) • x) ≤ δ :=
      mat15 _ g (h'.mono (ResGeo.ExpDep.smInj _ _)
          (ResGeo.ExpDep.smInj _ _))
    obtain ⟨γ, hγ⟩ := ResGeo.conj' (h'.1.evalEqZero h'.2.1)
        (((loc.locA (g' * g)).evalEqZero loc).evalEqZero ((loc.locA g).evalEqZero (loc.locA g')))
      (allInjEq h' (h₂₁.locA g') h₂₁ (ResGeo.ExpDep.locA6 loc g'))
    have e₄ : γ • (g' * g) • x = (g' * g) • x :=
      (mul_smul γ _ x).symm.trans (statement_eq_proof_type _ _ (funext fun ω => congrArg (·.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (funext fun ω => congrArg (·.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x := (mul_smul γ _ x).symm.trans
        (statement_eq_proof_type _ _ (funext fun ω => congrArg (·.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := statement_eq_proof_type _ _ (funext fun ω => congrArg (·.2.2) (congrFun hγ ω))
    have box : ∀ (a : sgEquiv) (y z : W.M.F), a • ((APF.RMA.box (y) (z))) = (APF.RMA.box (a • y) (a • z)) := W.sgAbsEq2
    have diag : dist ((APF.RMA.box (g' • x) (g • x))) ((APF.RMA.box (x) ((g' * g) • x))) =
        dist ((APF.RMA.box (x) (g • x))) ((APF.RMA.box (g' • x) ((g' * g) • x))) := by
      rw [← dist_smul γ ((APF.RMA.box (x) (g • x))), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist ((APF.RMA.box (x) (z))) ((APF.RMA.box (g' • x) (z))) ≤ δ := fun z =>
      (distBd _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist ((APF.RMA.box (y) (g • x))) ((APF.RMA.box (y) ((g' * g) • x))) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((distBd _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans hDistEqMono
    have q := distBd4 ((APF.RMA.box (x) (g • x))) ((APF.RMA.box (g' • x) (g • x))) ((APF.RMA.box (x) ((g' * g) • x))) ((APF.RMA.box (g' • x) ((g' * g) • x)))
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA
namespace RenamingInvSmulEqIff
/-- 由valStrictBd推出S.SmH。 -/
theorem transLe_2 {A : SmMask} {n : ℕ} (S : SubRead A n) {y : A.M.F} (hy : S.SmH y) (g : APF.Ultralimits.sgEquiv) :
    S.SmH (g • y) :=
  ⟨hy.1.valStrictBd g, TransIsLtOne.mapTopBot hy.2.1 g, (A.actAbsEq g hy.1).trans_le hy.2.2⟩
end RenamingInvSmulEqIff
open RenamingInvSmulEqIff in
/-- 分情形证明该结论。 -/
theorem subgroupEquivArith : HeightTransferCond_27 := by
  classical
  intro hM hT num5 A n S I y δ e m finrankLog_3 withTopAux_4
  have hK := hM S
  have algMap147 : ∀ (P : A.prodMes) (k : APF.Ultralimits.sgEquiv), A.reduceFil P (k • y) = k • A.reduceFil P y := fun P k => A.res5 P k y
  refine ⟨?_, fun hAddLeFoldl h => ?_⟩
  · obtain ⟨B1A, hB1, h1⟩ := withTopAux_4
    obtain ⟨N₀, hN₀⟩ := Arithmetic.E.UnivFilterH.WinWt.TranscendentalEval.val6 S.W (fun P J => P ∉ B1A →
        ∃ (Γ : Type) (V : MSS → Γ) (w : (A.rkBd P).M.F), DependsOn V (J : Set MAI) ∧
        Indep V (ResGeo.smSz I) ∧
        (∀ h : APF.Ultralimits.sgEquiv, moveVar h V = V → h • w = w) ∧ (∀ g : APF.Ultralimits.sgEquiv, Indep (moveVar g V) V → dist w (g • w) ≤ δ) ∧
        dist (A.reduceFil P y) w ≤ e)
      (fun P J J' hJA hq hP => by
        obtain ⟨Γ, V, w, hE, hrestA⟩ := hq hP
        exact ⟨Γ, V, w, Arithmetic.E.UnivFilterH.WinWt.TranscendentalEval.dependsOnAux_10 hE hJA, hrestA⟩)
      (fun P hP => by
        by_cases logHt8 : P ∈ B1A
        · exact ⟨∅, fun h => absurd logHt8 h⟩
        · obtain ⟨Γ, V, w, overIndep_2, hrestA⟩ := h1 P hP logHt8
          obtain ⟨J, hJA⟩ := overIndep_2.1
          exact ⟨J, fun _ => ⟨Γ, V, w, hJA, overIndep_2, hrestA⟩⟩)
    obtain ⟨g, K', hK', hEx⟩ := ResGeo.exDisjoint ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
    have hd1Core : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxI
      · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
    have hd2Core : Disjoint K' ((I ∪ N₀) \ I) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
    have hsub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have oneInfty2 : Arithmetic.E.UnivFilterH.DisjointRenamingCond I g := ⟨(I ∪ N₀) \ I ∪ K', hd1Core, (ResGeo.EquivPermH.renaming hEx).1⟩
    refine ⟨g, oneInfty2, ?_⟩
    obtain ⟨-, -, hTr⟩ := hT S y (g • y) finrankLog_3 (transLe_2 S finrankLog_3 g)
    have hSubmFinrankBound : S.EvalGtNcard m fun P => ∃ (Γ : Type) (V : MSS → Γ) (w : (A.rkBd P).M.F),
        DependsOn V (N₀ : Set MAI) ∧ Indep V (ResGeo.smSz I) ∧
        (∀ h : APF.Ultralimits.sgEquiv, moveVar h V = V → h • w = w) ∧
        (∀ g : APF.Ultralimits.sgEquiv, Indep (moveVar g V) V → dist w (g • w) ≤ δ) ∧ dist (A.reduceFil P y) w ≤ e :=
      ⟨B1A, hB1, fun P hP logHt8 => hN₀ P hP logHt8⟩
    refine hK.mono (hK.and hSubmFinrankBound hTr) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, primesAux_23, overIndep_2, hfix, homMove, hdist⟩, -, h2b, -⟩ := hQ
    rw [algMap147 Q g] at h2b
    have hDependsOnEq_6 : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset MAI) : Set MAI) :=
      Arithmetic.E.UnivFilterH.WinWt.TranscendentalEval.dependsOnAux_10 primesAux_23 (Finset.subset_union_right.trans hsub)
    have hGDivisibility := Arithmetic.E.UnivFilterH.WinWt.Indep.disjointMonoRight V I ((I ∪ N₀) \ I) K' g hd1Core hd2Core hDependsOnEq_6 hEx overIndep_2
    refine ⟨Γ × Γ, ResGeo.pairV (moveVar g V) V, (APF.RMA.box (w) (g • w)), hGDivisibility.2, fun h hh => ?_,
      fun g' => (num5 (A.rkBd Q) V w δ overIndep_2.1 hfix homMove).2 g g' hGDivisibility.1, ?_⟩
    · have hA : moveVar h (moveVar g V) = moveVar g V := congrArg (fun F : MSS → Γ × Γ => fun ω => (F ω).1) hh
      have hB : moveVar h V = V := congrArg (fun F : MSS → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have hEvalEqZero : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          change moveVar g⁻¹ (moveVar h (moveVar g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • ((APF.RMA.box (w) (g • w))) = (APF.RMA.box (h • w) (h • (g • w))) := GsGeo.sgAbsEq2 (A.rkBd Q) h w (g • w)
        _ = (APF.RMA.box (w) (g • w)) := by rw [hw, hEvalEqZero]
    · have prodMulDistribHprod := RMA.distBd (A.reduceFil Q y) (g • A.reduceFil Q y) w (g • w)
      have b1A := dist_smul g (A.reduceFil Q y) w
      have triA := dist_triangle (A.reduceFil Q ((APF.RMA.box (y) (g • y)))) ((APF.RMA.box (A.reduceFil Q y) (g • A.reduceFil Q y))) ((APF.RMA.box (w) (g • w)))
      linarith
  ·
    obtain ⟨-, -, hTr⟩ := hT S y (h • y) finrankLog_3 (transLe_2 S finrankLog_3 h)
    obtain ⟨P, hPW, ⟨Γ, V, x, overIndep_2, hfix, homMove, hdist⟩, -, -, distAux_13, -⟩ :=
      hK.cardAux_4 (hK.and withTopAux_4 hTr) hAddLeFoldl
    rw [algMap147 P h] at distAux_13
    have hx := (num5 (A.rkBd P) V x δ overIndep_2.1 hfix homMove).1 h
    have a1 := dist_triangle4 (A.reduceFil P y) x (h • x) (h • A.reduceFil P y)
    have b1A := dist_smul h x (A.reduceFil P y)
    have b2A := dist_comm x (A.reduceFil P y)
    linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA
namespace SubgroupEquivCond
/-- 改写后证明APF.RMA.box恒等式。 -/
private theorem negAddRevEq {L : Type*} [CRL L] (u v : L2F L) :
    (APF.RMA.box (u.negShift) (v.negShift)) = ((APF.RMA.box (u) (v))).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 由线性关系推出RMA.radius的上界。 -/
private theorem mulBoundAux_113 {A : SmMask} (g : APF.Ultralimits.sgEquiv) (y : A.M.F) :
    RMA.radius ((APF.RMA.box (y) (g • y))).negShift ≤ 2 * RMA.radius y.negShift := by
  have hg : dist (g • y).negShift 0 = dist y.negShift 0 := by
    change dist (A.toGsGeo.actFil g y).negShift 0 = _
    rw [L2F.negShift, L2F.negShift, A.toGsGeo.sgMatEq]
    change dist (A.toGsGeo.actFil g (y.shift (-y.mom1))) 0 = _
    calc _ = dist (A.toGsGeo.actFil g (y.shift (-y.mom1))) (A.toGsGeo.actFil g 0) := by
          rw [A.toGsGeo.exFilter]
      _ = _ := (A.toGsGeo.isoAux2 g).dist_eq _ _
  have hb := RMA.distBd y.negShift (g • y).negShift 0 0
  rw [RMA.boxEqTop] at hb
  unfold RMA.radius
  rw [← negAddRevEq]
  linarith
/-- 整理多项式得幂恒等式。 -/
private theorem powEq_200 (δ : ℝ) (j : ℕ) :
    2 * (√2 * δ) / √2 ^ j = 2 * (2 * δ / √2 ^ (j + 1)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  have hq : √2 ^ j ≠ 0 := by positivity
  have e : 2 * δ / (√2 ^ j * √2) = √2 * δ / √2 ^ j := by
    rw [div_eq_div_iff (by positivity) hq]
    linear_combination (-(δ * √2 ^ j)) * hs
  rw [pow_succ, e]
  ring
end SubgroupEquivCond
open SubgroupEquivCond in
/-- 用归纳法证明该结论。 -/
theorem haBGt : HeightTransferCond_20 := by
  intro hT num5 A n S I Φ j₀ h a₀ a₁ a' μ hΦ ha₀ ha₁ ha' hμ j
  have c0 : 0 ≤ S.c₀ := S.bGt.nonneg
  have submAux_243 : 0 ≤ S.lamBinEnt := by unfold SubRead.lamBinEnt; positivity
  have dDvdT : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
  induction j with
  | zero =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨xEqZero, ly, algebraMapEq_8⟩ := hy
    simp only [pow_zero, one_mul] at hρ hD
    push_cast at hm
    have low : S.SmH y := ⟨xEqZero, ly.mono hρ, by linarith⟩
    have homMove := (num5 S I y δ e m low hsym).2 (by linarith)
    have hε : 0 ≤ 2 * δ + 2 * e + S.algIndepEqZero := by linarith
    have hle := hΦ.le y _ low hε fun l => homMove (h l)
    have k1A : a₁ * (2 * δ + 2 * e + S.algIndepEqZero) ≤ a₁ * (2 * δ + 2 * (e + S.algIndepEqZero)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₁
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨xEqZero, ly, algebraMapEq_8⟩ := hy
    have D0Aux : 0 ≤ A.D y := A.valNonneg4 xEqZero
    have hRStrictBound : ρ ≤ S.ratFuncSubmodule := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have algebraMapAux_151 : 2 ^ j * (2 * ρ) ≤ S.ratFuncSubmodule := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hD2Core : 2 ^ j * ((2 * D + S.lamBinEnt) + S.lamBinEnt) ≤ S.TrdegOverCondition := by
      have e2 : (2 : ℝ) ^ j * ((2 * D + S.lamBinEnt) + S.lamBinEnt) = 2 ^ (j + 1) * (D + S.lamBinEnt) := by ring
      rw [e2]; exact hD
    have hMaxBound_2 : D + S.lamBinEnt ≤ S.TrdegOverCondition := by nlinarith
    have low : S.SmH y := ⟨xEqZero, ly.mono hRStrictBound, by linarith⟩
    obtain ⟨⟨g, hoff, hIsSymmEqMatrix⟩, -⟩ := num5 S I y δ e m low hsym
    have fg : A.IsFinGenerated (g • y) := xEqZero.valStrictBd g
    have logAbs : BinFm.IntStep (g • y) ρ := Ultralimits.TransIsLtOne.mapTopBot ly g
    have Dg : A.D (g • y) = A.D y := A.actAbsEq g xEqZero
    have hMonoEq_8 : S.SmH (g • y) := ⟨fg, logAbs.mono hRStrictBound, by rw [Dg]; exact low.2.2⟩
    obtain ⟨hDz, -⟩ := hT S y (g • y) low hMonoEq_8
    have hb := hΦ.box y (g • y) low hMonoEq_8
    have hi := hΦ.inv g y hoff low
    have mvPolyAux_15 : BinFm.IntStep ((APF.RMA.box (y) (g • y))) (2 * ρ) := by rw [two_mul]; exact ly.box logAbs
    have SizedSubringUnivDescPochhammerClass : A.D ((APF.RMA.box (y) (g • y))) ≤ 2 * D + S.lamBinEnt := by linarith
    have heAux : 0 ≤ 2 * e + S.algIndepEqZero := by linarith
    have hLe_2 : 0 ≤ √2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ
    push_cast at hm ⊢
    have hm' : m + S.lamBinEntropy_2 + ((j : ℝ) + 1) * S.lamBinEntropy_2 < S.card := by linarith
    have IH := ih ((APF.RMA.box (y) (g • y))) (2 * ρ) (2 * D + S.lamBinEnt) (√2 * δ) (2 * e + S.algIndepEqZero) (m + S.lamBinEntropy_2)
      ⟨xEqZero.box fg, mvPolyAux_15, SizedSubringUnivDescPochhammerClass⟩ algebraMapAux_151 hD2Core hIsSymmEqMatrix hLe_2 heAux hm'
    rw [powEq_200] at IH
    set q := 2 * δ / √2 ^ (j + 1)
    set Y := RMA.radius y.negShift
    have hY : 0 ≤ Y := RMA.valNN _
    have hc : 0 ≤ a₀ + j * a' := add_nonneg ha₀ (mul_nonneg (Nat.cast_nonneg j) ha')
    have k1A : (a₀ + j * a') * RMA.radius ((APF.RMA.box (y) (g • y))).negShift ≤ (a₀ + j * a') * (2 * Y) :=
      mul_le_mul_of_nonneg_left (mulBoundAux_113 g y) hc
    have k2A : 0 ≤ a' * Y := mul_nonneg ha' hY
    nlinarith
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
end

/- P.M38315 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.E (sm16 saMvP submAux_21)
open Arithmetic.E.UFRep (eNNRealId SmLiftH)
namespace ArithCond_7
/-- 改写后证明和式恒等式。 -/
theorem linearIndependentEqBot {K V σ B : Type} [Field K] [AddCommGroup V] [Module K V] [Finite σ]
    [DecidableEq σ] [Fintype B] {top bot : B → σ} (hsep : SmLiftH top bot) (t : B → K) {v : σ → V}
    (hvAux : LinearIndependent K v) :
    LinearIndependent K fun α => v α + ∑ β, if top β = α then t β • v (bot β) else 0 := by
  have := Fintype.ofFinite σ
  rw [Fintype.linearIndependent_iff] at hvAux ⊢
  intro g hg
  set g' : σ → K := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * t β else 0 with hg'
  have e1 : ∑ α, g α • (v α + ∑ β, if top β = α then t β • v (bot β) else 0) =
      ∑ α, g α • v α + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_ite, smul_zero]
    congr 1
    rw [Finset.sum_comm]
    simp
  have e2 : ∑ γ, g' γ • v γ = ∑ γ, g γ • v γ + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [hg', add_smul, Finset.sum_add_distrib, Finset.sum_smul, ite_smul, zero_smul]
    congr 1
    rw [Finset.sum_comm]
    simp [mul_smul]
  have h0 := hvAux g' (by rw [e2, ← e1, hg])
  have htop : ∀ β, g (top β) = 0 := by
    intro β
    have hNeA : ∀ β', ¬bot β' = top β := fun β' h => hsep.2 β β' h.symm
    simpa [hg', hNeA] using h0 (top β)
  intro γ
  simpa [hg', htop] using h0 γ
/-- 逐点验证matrixAux_31恒等式。 -/
theorem topEqW {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hsep : SmLiftH top bot) (c : B → R) (w : σ → 𝒜 → R) :
    matrixAux_31 top bot (-c) (matrixAux_31 top bot c w) = w := by
  funext α l
  have hb : ∀ β, matrixAux_31 top bot c w (bot β) l = w (bot β) l := fun β => by
    simp [matrixAux_31, hsep.2 _ β]
  simp only [matrixAux_31] at hb ⊢
  simp only [hb, Pi.neg_apply]
  rw [add_assoc, ← Finset.sum_add_distrib, add_eq_left]
  exact Finset.sum_eq_zero fun β _ => by split_ifs <;> ring
/-- 逐点验证MatrixCond_2。 -/
theorem topBot_4 {A : SmMask} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B] (P : A.prodMes)
    {top bot : B → σ} (hsep : SmLiftH top bot) (c : B → A.psIdl) {w : σ → 𝒜 → A.psIdl} (h : MatrixCond_2 P w) :
    MatrixCond_2 P (matrixAux_31 top bot c w) := by
  unfold MatrixCond_2 OrthonormalCond at h ⊢
  convert linearIndependentEqBot hsep (fun β => (P.2 (c β)).coeff 0) h using 1
  funext α l
  simp only [Matrix.of_apply, matrixAux_31, map_add, map_sum, Finset.sum_apply, Pi.add_apply]
  rw [← WittVector.constantCoeff_apply, map_add, map_sum]
  simp only [apply_ite, map_mul, map_zero, WittVector.constantCoeff_apply, ite_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]
/-- 化简后证明MatrixCond_2的等价刻画。 -/
theorem topIff_6 {A : SmMask} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B]
    (P : A.prodMes) {top bot : B → σ} (hsep : SmLiftH top bot) (c : B → A.psIdl) (w : σ → 𝒜 → A.psIdl) :
    MatrixCond_2 P (matrixAux_31 top bot c w) ↔ MatrixCond_2 P w := by
  refine ⟨fun h => ?_, topBot_4 P hsep c⟩
  simpa [topEqW hsep c w] using topBot_4 P hsep (-c) h
/-- 用反证法证明saMvP。 -/
theorem submToEquiv {𝒜 : Type} {Z : 𝒜 → sm16} {φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ} {g : APF.Ultralimits.sgEquiv} {π : ℝ}
    (hoff : saMvP (submAux_21 g Z) (eNNRealId φ Z) π) (hψ : ∀ v, ψ (φ v) = v) : saMvP (submAux_21 g⁻¹ Z) (eNNRealId ψ Z) π := by
  let e : MSS ≃ᵐ MSS :=
    { toEquiv := g.1, measurable_toFun := msSm g, measurable_invFun := msSm g⁻¹ }
  have hP : prodMes.map e = prodMes := mesEqInfPiEq g
  unfold saMvP ResGeo.eventProb at hoff ⊢
  refine le_trans (measureReal_mono (s₂ := e ⁻¹' {ω | ∃ α, submAux_21 g Z α ω ≠ eNNRealId φ Z α ω})
    fun ω hω => ?_) (le_of_eq_of_le ?_ hoff)
  · obtain ⟨β, hβ⟩ := hω
    by_contra hc
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at hc
    have hvAux : (fun α => Z α ω) = φ fun α => Z α (g.1 ω) := funext fun α => by
      simpa [submAux_21, eNNRealId, e] using hc α
    apply hβ
    change Z β (g.1 ω) = ψ (fun α => Z α ω) β
    rw [hvAux, hψ]
  · simp only [Measure.real]
    rw [← e.map_apply, hP]
/-- 由h.1推出S.MatrixCondZModCond。 -/
theorem botAux {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.prodMes} {Z : 𝒜 → sm16} {w : σ → 𝒜 → A.psIdl} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' p p' : ℝ} (h : S.MatrixCondZModCond P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.MatrixCondZModCond P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩
/-- 改写后证明S.MatrixCondZModCond。 -/
theorem contSmul {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.prodMes} (hP : P ∈ S.W) (Z : 𝒜 → sm16) {w : σ → 𝒜 → A.psIdl} (hw : MatrixCond_2 P w)
    (p : ℝ) : S.MatrixCondZModCond P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hξ := (S.cont P hP).matNeZero.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
  have hr := SmMask.resE P (0 : ℝ≥0) (0 : A.M.F)
  rw [smul_zero] at hξ
  simp only [RMA.zero_smul'] at hr hξ
  have hptAux : S.mvPEqEval w 0 P E = 0 := hξ
  rw [hr, hptAux, dist_self]
end ArithCond_7
open ArithCond_7 in
/-- 由多项式不等式推出该结论。 -/
theorem transferPoint : HeightTransferDepCondCond_3 := by
  intro algMapGt transfer point move levelAux submCondFilter A n K hN 𝒜 σ _ _ _ _ Z w
  have hL := submCondFilter K hN
  have hM := algMapGt K.S
  have hπ : 0 < K.π := hN.arithmeticOrder.1
  have hByEq_2 : K.S.lamBinEntropy_2 ≤ K.μ := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 20 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.hLe_4] : 1 ≤ K.Q))
    nlinarith [hN.lamBinEntropy_2.1, hN.lamBinEntropy_2.2.1]
  have hμ : 0 ≤ K.μ := hN.lamBinEntropy_2.1.trans hByEq_2
  have htrAux : K.S.algIndepEqZero ≤ 1 := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 60 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.hLe_4] : 1 ≤ K.Q))
    exact hN.tr.1.trans (div_le_one_of_le₀ hQ (by positivity))
  refine
    { mono := ?_, carry := ?_, back := ?_, box := ?_, smul := ?_, cardGt2 := ?_, zero := ?_,
      mvPDvdEval := ?_, levelAux := ?_ }
  · intro a y e e' i i' c c' h he hi hc
    refine ⟨hL.mono c c' y h.1 hc, hM.mono h.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ) fun P _ hq => botAux K.S hq he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)⟩
  · intro 𝒜' _ _ Z' φ w' g a y e i i' c hloc hoff hpullCore h
    refine ⟨(hL.mv g y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z' φ w' g _ hloc hoff hpullCore
    have hc : ((i + i' : ℕ) : ℝ) * K.π - i' * K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro φ ψ w' g a y e i c hloc hoff hψ hpullCore h
    refine ⟨(hL.mv g⁻¹ y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z ψ w' g⁻¹ _ hloc (submToEquiv hoff hψ) hpullCore
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro a b y y' e e' i c c' h h' hcc
    have relIndexAux_2 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hN.hLe_4]) (by norm_num)
    have hlo : K.S.SmH y := hL.low c y h.1 ((Nat.le_add_right c c').trans (hcc.trans relIndexAux_2))
    have hSc5 : K.S.SmH y' := hL.low c' y' h'.1 ((Nat.le_add_left c' c).trans (hcc.trans relIndexAux_2))
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, hM.mono (hM.and (hM.and h.2 h'.2)
      (transfer K.S y y' hlo hSc5).2.2) ?_ fun P hP hq => ?_⟩
    · push_cast
      linarith
    · exact botAux K.S ((move K.S P Z w a y e _ hP hq.1.1).box b y' e' _ hq.1.2 hq.2.2.1)
        (by linarith) le_rfl
  · intro a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1)
      (Nat.mul_le_mul_right c (Nat.le_succ N)), hM.mono h.2 ?_ fun P hP hq => ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ hμ
      exact_mod_cast Nat.le_mul_of_pos_left c (Nat.succ_pos N)
    · have h' := (move K.S P Z w a y e _ hP hq).smul (N : ℝ≥0)
      rwa [NNReal.coe_natCast] at h'
  · intro a y e i hs h
    refine ⟨hL.cardGt2 y hs, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).smul (K.k : ℝ≥0)
    rwa [NNReal.coe_natCast] at h'
  · intro i hw
    refine ⟨hL.zero, ?_⟩
    have h0 := hM.of_forall (q := fun P => K.S.MatrixCondZModCond P Z w 0 0 0 (i * K.π))
      fun P hP => contSmul K.S hP Z (hw P) _
    simpa [SubRead.SmBd] using h0
  · intro B _ top bot c a y e i m hsep hc
    refine and_congr Iff.rfl ⟨fun h => hM.mono h le_rfl fun P hP hq => ?_,
      fun h => hM.mono h le_rfl fun P hP hq => ?_⟩
    · have hw : MatrixCond_2 P w := (topIff_6 P hsep c w).1 hq.1
      refine ⟨hw, fun E hE => ?_⟩
      rw [← ((point K.S P w E hP hw hE.1).mvPDvdEval top bot c hsep).2 a hc]
      exact hq.2 E hE
    · refine ⟨topBot_4 P hsep c hq.1, fun E hE => ?_⟩
      rw [((point K.S P w E hP hq.1 hE.1).mvPDvdEval top bot c hsep).2 a hc]
      exact hq.2 E hE
  · intro a y e i c h
    exact (levelAux K.S Z).rep w a y e _ _ h.2
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 saMvP submAux_21)
open Arithmetic.E.UFRep (eNNRealId)
namespace SubmLocCond
/-- 化简后证明saMvP。 -/
private theorem submGtMul {σ τ C : Type} (f : τ → σ)
    (Z : σ × C → sm16) (p : ℝ) :
    saMvP (submAux_21 1 (Z ∘ Prod.map f id)) (eNNRealId (fun v => v ∘ Prod.map f id) Z) ((0 : ℕ) * p) := by
  have h : ∀ ω, ¬∃ x, submAux_21 1 (Z ∘ Prod.map f id) x ω ≠ eNNRealId (fun v => v ∘ Prod.map f id) Z x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [submAux_21, eNNRealId, ResGeo.setoidIff2.mpr (one_mem _)]
    rfl
  simp only [saMvP, Nat.cast_zero, zero_mul]
  exact (ResGeo.ExpDep.valEqZero26 h).le
end SubmLocCond
/-- 改写后证明DepCondCond_27。 -/
theorem hzeroHrows : DepCondCond_27 := by
  intro finishAux finishAux_4 liouvilleAux_2 liouvilleAux_6 A n K hK σ _ _ _ τ _ _ _ f Z a b y e i c hZImpl hf hint hab
    hzeroA hrep
  have hrows := (liouvilleAux_6 K).1 σ
  have hsub : K.ssrMvP Z (K.mvPIffEval σ ∘ f) b y e i c := by
    have h := (liouvilleAux_2 K hK (Z ∘ Prod.map f id) (K.mvPIffEval τ)).carry Z (fun v => v ∘ Prod.map f id)
      (K.mvPIffEval σ ∘ f) 1 b y e i 0 c (fun _ => hZImpl _) (SubmLocCond.submGtMul f Z _)
      (hrows.comp f hf hint) hrep
    rwa [one_smul] at h
  refine ⟨hsub.1, (finishAux K.S).mono hsub.2 le_rfl fun P hP hunitAux_4 => ⟨hrows.frame P, fun E hE => ?_⟩⟩
  rw [((finishAux_4 K.S P (K.mvPIffEval σ) E hP (hrows.frame P) hE.1).sub f a b hf hab hzeroA).2]
  exact hunitAux_4.2 E hE
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E.UFRep (SmLiftH)
open Arithmetic.G (InrD mat2)
/-- 化简后证明SmLiftH。 -/
private theorem depGt_4 {ι : Type} {dep : ι → ℕ} :
    SmLiftH (fun β : InrD dep => ((β, false) : mat2 dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
/-- 借助单调性证明subMemL的上界。 -/
private theorem subMembershipGt {ι : Type} {dep : ι → ℕ} {n : ℕ} (s t : InrD dep → ℝ≥0)
    (ξ : ℝ≥0) (β : InrD dep) (hst : s β ≤ t β) (l : ℕ) :
    subMemL (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤
      subMemL (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold subMemL
  have hmul : ξ * s β ≤ ξ * t β := by gcongr
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> simp [hmul]
/-- 逐点验证DepCondCond_11。 -/
theorem depMatrixDep : DepCondCond_11 := by
  intro arithCond_166 _ A n K hK ι _ _ dep F z z' s t ξ y e i m hst h
  have hfr : matrixDep_4 K dep z' = matrixAux_31 (fun β : InrD dep => ((β, false) : mat2 dep))
      (fun β => (β, true)) (fun β => K.val (z' (G.InrD.submatId β)) - K.val (z (G.InrD.submatId β)))
      (matrixDep_4 K dep z) := by
    funext α x
    rcases α with ⟨β, _ | _⟩
    · simp only [matrixDep_4, G.rkE, matrixAux_31]
      simp
      ring
    · simp [matrixDep_4, G.rkE, matrixAux_31]
  rw [hfr]
  refine ((arithCond_166 K hK F (matrixDep_4 K dep z)).mvPDvdEval (fun β : InrD dep => ((β, false) : mat2 dep))
    (fun β => (β, true)) _ _ y e i m depGt_4 fun β => ?_).2 h
  rcases hst β with hle | heq
  · exact Or.inr (subMembershipGt s t ξ β hle)
  · exact Or.inl (by rw [heq, sub_self])
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 LocMes saMvP submAux_21)
open Arithmetic.E.UFRep (eNNRealId SmLiftH)
namespace SubmCardCond_5
variable {A : SmMask} {n : ℕ}
/-- 由hP推出S.GradedFam。 -/
theorem famAux_5 {S : SubRead A n} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → sm16}
    {p p' : ℝ} (h : S.GradedFam Z p) (hp : p ≤ p') : S.GradedFam Z p' := fun P hP =>
  (h P hP).imp fun _ hE => ⟨hE.1, hE.2.trans hp⟩
/-- 化简后证明cardAux_18非负。 -/
theorem valueNonneg_230 {r : ℕ} {x : ℝ} (hx : 0 ≤ x) (I : Finset (Fin r)) : 0 ≤ cardAux_18 x I := by
  have hI : (I.card : ℝ) ≤ r := by exact_mod_cast I.card_le_univ.trans (by simp)
  unfold cardAux_18
  exact mul_nonneg (by positivity) (sub_nonneg.2 hI)
/-- 化简后证明cardAux_18恒等式。 -/
theorem cardEqMul_2 {r : ℕ} (x : ℝ) : cardAux_18 x (∅ : Finset (Fin r)) = 2 * x * r := by
  simp [cardAux_18]
/-- 化简后证明基数恒等式。 -/
theorem cardEq_58 (K : RealDep A n) (σ : Type) [Fintype σ] :
    Fintype.card (σ × K.C) = Fintype.card σ * 2 ^ K.r := by
  simp [Fintype.card_prod, Fintype.card_finset]
/-- 由线性关系推出指数的上界。 -/
theorem expBound_78 {K : RealDep A n} (h : K.LamLowDepData) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r) :
    2 * c * Real.exp (n * K.S.memOfValuationLeOne - K.realAux_2) ≤ K.π / 4 := by
  have he := (Real.exp_pos (n * K.S.memOfValuationLeOne - K.realAux_2)).le
  have hQ : 8 * (K.Q : ℝ) ^ 60 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.powLeF (i := 60) (j := 80) (by norm_num), h.powBd2 60]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc 2 * c * Real.exp (n * K.S.memOfValuationLeOne - K.realAux_2) * 4 = 8 * c * Real.exp (n * K.S.memOfValuationLeOne - K.realAux_2) := by ring
    _ ≤ 8 * ((K.Q : ℝ) ^ 60 * 2 ^ K.r) * Real.exp (n * K.S.memOfValuationLeOne - K.realAux_2) := by gcongr
    _ = 8 * (K.Q : ℝ) ^ 60 * (2 ^ K.r * Real.exp (n * K.S.memOfValuationLeOne - K.realAux_2)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.memOfValuationLeOne - K.realAux_2)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.memOfValuationLeOne - K.realAux_2) := by ring
    _ ≤ K.π := h.arithmeticOrder.2
/-- 由线性关系推出指数的上界。 -/
theorem expLePow_6 {K : RealDep A n} (h : K.LamLowDepData) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r) :
    2 * c * Real.exp (-K.realAux_2) ≤ K.π / (K.Q : ℝ) ^ 20 := by
  have hl : (0 : ℝ) ≤ n * K.S.memOfValuationLeOne := mul_nonneg (Nat.cast_nonneg n) h.logDetEqMax.2.1
  have he : Real.exp (-K.realAux_2) ≤ Real.exp (n * K.S.memOfValuationLeOne - K.realAux_2) := Real.exp_le_exp.2 (by linarith)
  have he0 := (Real.exp_pos (-K.realAux_2)).le
  have hQ : 2 * (K.Q : ℝ) ^ 35 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.powLeF (i := 35) (j := 80) (by norm_num), h.powBd2 35]
  rw [le_div_iff₀ (h.powBd2 20)]
  calc 2 * c * Real.exp (-K.realAux_2) * (K.Q : ℝ) ^ 20
        ≤ 2 * ((K.Q : ℝ) ^ 15 * 2 ^ K.r) * Real.exp (n * K.S.memOfValuationLeOne - K.realAux_2) * (K.Q : ℝ) ^ 20 := by
          have := h.powBd2 20
          gcongr
    _ = 2 * (K.Q : ℝ) ^ 35 * (2 ^ K.r * Real.exp (n * K.S.memOfValuationLeOne - K.realAux_2)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.memOfValuationLeOne - K.realAux_2)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.memOfValuationLeOne - K.realAux_2) := by ring
    _ ≤ K.π := h.arithmeticOrder.2
/-- 由线性关系推出幂的上界。 -/
theorem powBoundAux_370 {K : RealDep A n} (h : K.LamLowDepData) : K.π / (K.Q : ℝ) ^ 20 ≤ K.π / 4 :=
  div_le_div_of_nonneg_left h.arithmeticOrder.1.le (by norm_num)
    (by linarith [h.powLeF (i := 0) (j := 20) (by norm_num)])
end SubmCardCond_5
open SubmCardCond_5 in
set_option maxRecDepth 4096 in
/-- 分情形证明ArithCondTypCond_2。 -/
theorem submCard_6 : ArithCondTypCond_2 := by
  intro hB A n K hK
  have hfam : ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → sm16) (z : 𝒜 → ℝ) (i : ℕ),
      LocMes Z z 0 → (∀ α, K.realAux_2 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i →
        K.S.GradedFam Z (i * K.π) ∧ K.S.GradedFam Z (K.π / 4) := by
    intro 𝒜 _ _ Z z i hZImpl hz hc hi
    have hc' : (Fintype.card 𝒜 : ℝ) ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r := by exact_mod_cast hc
    have h4 := famAux_5 ((hB Z z K.realAux_2 hZImpl).1 K.S hz) (expBound_78 hK hc')
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨famAux_5 h4 ?_, h4⟩
    nlinarith [hK.arithmeticOrder.1]
  refine ⟨hfam, ?_⟩
  intro σ _ _ Z z hZImpl hσ
  have hx := hK.logDetEqMax.2.2.2.2.2
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [cardEq_58]
    push_cast
    gcongr
    exact_mod_cast hσ
  refine ⟨fun hz i hi => (hfam Z (K.filterAux_4 z) i hZImpl (fun l => ?_) ?_ hi).1, ?_, ?_⟩
  · exact (hz l.1).trans (le_add_of_nonneg_right (valueNonneg_230 hx l.2))
  · rw [cardEq_58]
    exact Nat.mul_le_mul_right _
      (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num)))
  · intro α γ u hαγ hu
    have hDepPos_3 : ∀ l : σ × K.C,
        DependsOn (fun v : σ × K.C → ℤ => if l.1 = α then u * v (γ, l.2) else 0)
          {l : σ × K.C | l.1 = α}ᶜ := by
      intro l v w hvw
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        rw [hvw (γ, l.2) (by simpa using fun h => hαγ h.symm)]
      · simp [hl]
    have hzeroA : ∀ (v : σ × K.C → ℤ), ∀ l ∉ {l : σ × K.C | l.1 = α},
        (if l.1 = α then u * v (γ, l.2) else 0) = 0 := fun _ _ hl => ite_eq_right hl
    have hbdAux : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.filterAux_4 z β)) → ∀ l : σ × K.C,
        |((if l.1 = α then u * v (γ, l.2) else 0 : ℤ) : ℝ)| ≤ Real.exp (K.filterAux_4 z l - K.realAux_2) := by
      intro v hvAux l
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        have hb := hvAux (γ, l.2)
        calc |((u * v (γ, l.2) : ℤ) : ℝ)| = |(u : ℝ)| * |(v (γ, l.2) : ℝ)| := by
              push_cast; exact abs_mul _ _
          _ ≤ |(u : ℝ)| * Real.exp (K.filterAux_4 z (γ, l.2)) := by gcongr
          _ = |(u : ℝ)| * Real.exp (z γ + K.realAux_2) * Real.exp (cardAux_18 K.x l.2 - K.realAux_2) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [RealDep.filterAux_4]; ring
          _ ≤ Real.exp (z α) * Real.exp (cardAux_18 K.x l.2 - K.realAux_2) := by gcongr
          _ = Real.exp (K.filterAux_4 z l - K.realAux_2) := by
              rw [← Real.exp_add]; congr 1; simp only [RealDep.filterAux_4, hl]; ring
      · simpa [hl] using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.filterAux_4 z) K.realAux_2 hZImpl).2 {l | l.1 = α}
      (fun v l => if l.1 = α then u * v (γ, l.2) else 0) hDepPos_3 hzeroA hbdAux
    refine ⟨g, ?_⟩
    have he : (fun v => v + fun l : σ × K.C => if l.1 = α then u * v (γ, l.2) else 0) =
        powNeZero (updateTop α γ u) := by
      funext v ⟨a, I⟩
      by_cases hl : a = α
      · subst hl
        simp [powNeZero, updateTop]
      · simp [powNeZero, updateTop, hl]
    rw [he] at hg
    exact hg.trans (expLePow_6 hK hcard)
  · intro B _ top bot c hs hc
    have hsum : ∀ (v : σ × K.C → ℤ) (l : σ × K.C) (β₀ : B), top β₀ = l.1 →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = c β₀ l.2 * v (bot β₀, ∅) := by
      intro v l β₀ h₀
      rw [Finset.sum_eq_single β₀ (fun β _ hβ => ite_eq_right fun h => hβ (hs.1 (h.trans h₀.symm)))
        (by simp)]
      exact ite_eq_left h₀
    have hnone : ∀ (v : σ × K.C → ℤ) (l : σ × K.C), (¬∃ β, top β = l.1) →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = 0 := fun v l h =>
      Finset.sum_eq_zero fun β _ => ite_eq_right fun hβ => h ⟨β, hβ⟩
    have hDepPos_3 : ∀ l : σ × K.C, DependsOn (fun v : σ × K.C → ℤ =>
        ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0)
          {l : σ × K.C | ∃ β, top β = l.1}ᶜ := by
      intro l v w hvw
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs
      · rw [hvw (bot β, ∅) (by simpa using fun β' => hs.2 β' β)]
      · rfl
    have hbdAux : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.filterAux_4 z β)) → ∀ l : σ × K.C,
        |((∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0 : ℤ) : ℝ)| ≤
          Real.exp (K.filterAux_4 z l - K.realAux_2) := by
      intro v hvAux l
      by_cases hl : ∃ β, top β = l.1
      · obtain ⟨β₀, h₀⟩ := hl
        rw [hsum v l β₀ h₀]
        have hb := hvAux (bot β₀, ∅)
        have hcb := hc β₀ l.2
        have hoff : cardAux_18 K.x (∅ : K.C) ≤ 2 * K.x * K.r + cardAux_18 K.x l.2 := by
          rw [cardEqMul_2]; linarith [valueNonneg_230 hx l.2]
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (K.filterAux_4 z (bot β₀, ∅)) := by gcongr
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.realAux_2 +
                (cardAux_18 K.x l.2 - K.realAux_2)) := by
              gcongr; simp only [RealDep.filterAux_4]; linarith
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.realAux_2) *
                Real.exp (cardAux_18 K.x l.2 - K.realAux_2) := by rw [Real.exp_add]; ring
          _ ≤ Real.exp (z (top β₀)) * Real.exp (cardAux_18 K.x l.2 - K.realAux_2) := by gcongr
          _ = Real.exp (K.filterAux_4 z l - K.realAux_2) := by
              rw [← Real.exp_add]; congr 1; simp only [RealDep.filterAux_4, h₀]; ring
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.filterAux_4 z) K.realAux_2 hZImpl).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) hDepPos_3
      (fun v l hl => hnone v l hl) hbdAux
    exact ⟨g, hg.trans ((expLePow_6 hK hcard).trans (powBoundAux_370 hK))⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M24598 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA
namespace SubmTopCond
variable {p : ℕ} [Fact p.Prime]
/-- 逐点验证OrthonormalCond。 -/
theorem matrixTop {𝒜 σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : WittField p) {M : Matrix σ 𝒜 (WittField p)}
    (hM : OrthonormalCond M) :
    OrthonormalCond (matrixAux_83 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold OrthonormalCond at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → ResGeo.PFC p := fun γ => g γ + ∑ β, if bot β =
      γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixAux_83, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum,
        apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this
/-- 用外延性验证Matrix.of恒等式。 -/
theorem matrixEq_595 {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (f : R →+* WittField p)
    (top bot : B → σ) (c : R) (w : σ → 𝒜 → R) :
    (Matrix.of fun α l => f (matrixAux_31 top bot (fun _ => c) w α l)) =
      matrixAux_83 top bot (f c) (Matrix.of fun α l => f (w α l)) := by
  ext α l
  simp [matrixAux_31, matrixAux_83, map_add, map_sum, apply_ite f, map_mul]
end SubmTopCond
/-- 由多项式不等式推出该结论。 -/
theorem topBot_6 : HeightTransferCond_13 := by
  intro parAux_21 typCond_2 hRed A n S 𝒜 σ _ _ _ _ B _ Z w a top bot k R H N z C s e p m X T μ hinj hint hμ
      hsN hH hX hT hrep
  refine (parAux_21 S).mono ((parAux_21 S).and hrep (hRed S C s X T hsN hH hX hT)) le_rfl ?_
  rintro P hP ⟨⟨hfr, hvAux⟩, hunitAux_12, hunit, hred⟩
  have hMatrixEq_102 : OrthonormalCond (matrixAux_83 top bot (P.2 s) (Matrix.of fun α l => P.2 (w α l))) :=
    SubmTopCond.matrixTop hinj _ hfr
  have hFrMembership : MatrixCond_2 P (matrixAux_31 top bot (fun _ => s) w) := by
    unfold MatrixCond_2
    rw [SubmTopCond.matrixEq_595]
    exact hMatrixEq_102
  refine ⟨hFrMembership, fun E hE => ?_⟩
  have hU := hE.1
  have cont := S.cont P hP
  set M : Matrix σ 𝒜 (WittField P.1) := Matrix.of fun α l => P.2 (w α l) with hM
  set y : Fin k → (A.rkBd P).M.F := fun v =>
      S.ξ P.1 E (matrixAux_83 top bot ((N v : ℤ) : WittField P.1) M) a with cardAux_146
  set Y := S.ξ P.1 E (matrixAux_83 top bot (P.2 s) M) a with hKAlgebraMap
  have hy : ∀ v, S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl)) w) a P E = y v := fun v => by
    simp only [cardAux_146, SubRead.mvPEqEval, SubmTopCond.matrixEq_595, map_intCast, hM]
  have hY : S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) a P E = Y := by
    simp only [hKAlgebraMap, SubRead.mvPEqEval, SubmTopCond.matrixEq_595, hM]
  have hValuationEqBy_4 : S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) ((k : ℝ≥0) • a) P E = (k : ℝ≥0) • Y := by
    simp only [hKAlgebraMap, SubRead.mvPEqEval, SubmTopCond.matrixEq_595, hM]
    exact cont.matNeZero.smul _ _ _ _ hU hMatrixEq_102
  set r := valLtOne S a 0 with aevalCoeff_6
  have logAux_151 : radius Y = r := hY ▸ ((typCond_2 S P _ E hP hFrMembership hU).metric a a).2.1
  have hny : ∀ v, radius (y v) = r := fun v => hy v ▸ ((typCond_2 S P _ E hP (hvAux v).1 hU).metric a a).2.1
  have hn0Aux : radius (S.ξ P.1 E M a) = r := ((typCond_2 S P w E hP hfr hU).metric a a).2.1
  have hu : ∀ v, dist (A.reduceFil P (z v)) (y v) ≤ e := fun v => hy v ▸ (hvAux v).2 E hE
  have hInjectiveEqAlgebraMap : Function.Injective fun v => oneCl (N v : ZMod P.1) :=
      CombToNNRealThry.injGtMod.comp hunitAux_12
  have evalBd := (distBd22 P.1 hInjectiveEqAlgebraMap (fun v => A.reduceFil P (z v)) y (onePointSubfield_2 (P.2 s))).1
  have normLeMul := (distBd22 P.1 hInjectiveEqAlgebraMap y y (onePointSubfield_2 (P.2 s))).2
  set h := evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) y (onePointSubfield_2 (P.2 s)) with hh
  have hPolyMembership := cont.evalEqMap E M a top bot k N y (P.2 s) hU hfr hinj hint hunitAux_12 hunit
  have hd : ∀ v, dist (y v) (S.ξ P.1 E (matrixAux_83 top bot (N v : WittField P.1) M) a) = 0 :=
      fun v => dist_self _
  simp only [hd, sub_zero, hn0Aux, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hPolyMembership
  have hip : k * r ^ 2 - μ ≤ cPair h Y := by nlinarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hAddBd20 : radius h ≤ k * r := normLeMul.trans_eq (by simp [hny])
  have hfarAux : dist h ((k : ℝ≥0) • Y) ≤ √(2 * k * μ) := by
    apply Real.le_sqrt_of_sq_le
    rw [RMA.intIoi, RMA.val3, RMA.matE2, logAux_151, NNReal.coe_natCast]
    have := pow_le_pow_left₀ (valNN h) hAddBd20 2
    nlinarith
  have hsum : ∑ v, dist (A.reduceFil P (z v)) (y v) ≤ k * e :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  rw [hValuationEqBy_4]
  calc dist (A.reduceFil P (C.fiber s)) ((k : ℝ≥0) • Y)
      ≤ dist (A.reduceFil P (C.fiber s)) (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v))
          (onePointSubfield_2 (P.2 s))) +
        dist (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v))
            (onePointSubfield_2 (P.2 s))) h +
        dist h ((k : ℝ≥0) • Y) := dist_triangle4 _ _ _ _
    _ ≤ k * e + √(4 * (k * R) * S.η) + √(2 * k * μ) := by linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.TypCond_2
open APF APF.Ultralimits RMA
open Arithmetic.E.UFRep (SmLiftH)
/-- 改写后证明y.mom1为零。 -/
theorem valEqZero158 {L : Type} [CRL L] {y : L2F L} (h : PPM.SubEqCases y) : y.mom1 = 0 := by
  rw [L2F.mom1, h]
  exact integral_id_gaussianReal
/-- 由多项式不等式推出幂的上界。 -/
theorem maxLePow_4 {A : ℝ} (hA : 0 < A) (t : ℝ) : max (|t| - A) 0 ^ 2 ≤ t ^ 4 / A ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have e : t ^ 4 = |t| ^ 2 * |t| ^ 2 := by rw [sq_abs]; ring
  rcases le_total (|t| - A) 0 with h | h
  · rw [max_eq_right h]
    have : (0 : ℝ) ≤ t ^ 4 := by positivity
    nlinarith
  · rw [max_eq_left h, e]
    have h₁ : (|t| - A) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ h (by linarith) 2
    have h₂ : A ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hA.le (by linarith) 2
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
/-- 由线性关系推出距离的上界。 -/
theorem distBound_41 {L : Type} [CRL L] {y : L2F L} (h : PPM.SubEqCases y) {A : ℝ≥0}
    (hA : 0 < A) :
    dist (y.truncate A) y ≤ 2 * radius y ^ 2 / A := by
  have hA' : (0 : ℝ) < A := hA
  have sq := L2F.distEqMax A y
  rw [show y.rankMes = _ from h, PPM.valAuxL.gsRealId2 (radius y),
    integral_map (by fun_prop) (by fun_prop)] at sq
  have bound : ∫ z, max (|radius y * z| - A) 0 ^ 2 ∂gaussianReal 0 1 ≤ ∫ z,
      radius y ^ 4 / A ^ 2 * z ^ 4 ∂gaussianReal 0 1 :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => by positivity)
      ((intgGtReal2 4).const_mul _) (Filter.Eventually.of_forall fun z => by
        have := maxLePow_4 hA' (radius y * z)
        calc _ ≤ _ := this
          _ = _ := by ring)
  have four : ∫ z, z ^ 4 ∂gaussianReal 0 1 = 3 := by
    have := gsEqFac 2
    norm_num [Nat.doubleFactorial] at this
    exact this
  rw [integral_const_mul, four] at bound
  rw [dist_comm]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [sq]
  calc _ ≤ radius y ^ 4 / A ^ 2 * 3 := bound
    _ ≤ 4 * radius y ^ 4 / A ^ 2 := by
      have : 0 ≤ radius y ^ 4 := by positivity
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (2 * radius y ^ 2 / A) ^ 2 := by ring
/-- 分情形证明LinearIndependent。 -/
theorem linearIndependentUpdate {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι]
    [DecidableEq ι] {v : ι → V} (hvAux : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at hvAux ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k,
      u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k =
        i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := hvAux _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := hvAux _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk
/-- 分情形证明OrthonormalCond。 -/
theorem updateRowAux {p : ℕ} [Fact p.Prime] {𝒜 σ : Type} [Fintype σ] [DecidableEq σ]
    {M : Matrix σ 𝒜 (WittField p)} (h : OrthonormalCond M) {α γ : σ} (hNeA : α ≠ γ) (χ : WittField p) :
    OrthonormalCond (M.updateRow α (M α + χ • M γ)) := by
  unfold OrthonormalCond at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact linearIndependentUpdate h hNeA _
/-- 逐点验证matrixAux_31恒等式。 -/
theorem topEqBot {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hs : SmLiftH top bot)
    (c : B → R) (w : σ → 𝒜 → R) (b : B) : matrixAux_31 top bot c w (bot b) = w (bot b) := by
  funext l
  simp [matrixAux_31, hs.2]
/-- 分情形证明matrixAux_31恒等式。 -/
theorem topEqUpdate {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] [DecidableEq B]
    {top bot : B → σ} (hs : SmLiftH top bot) (c : B → R) (w : σ → 𝒜 → R) {b : B} {s : Finset B}
    (hb : b ∉ s) :
    matrixAux_31 top bot (fun β => if β ∈ insert b s then c β else 0) w =
      Function.update (matrixAux_31 top bot (fun β => if β ∈ s then c β else 0) w) (top b)
        (matrixAux_31 top bot (fun β => if β ∈ s then c β else 0) w (top b) + c b • w (bot b)) := by
  funext α l
  by_cases hα : α = top b
  · subst hα
    simp [matrixAux_31, hs.1.eq_iff, hb]
  · rw [Function.update_of_ne hα]
    simp only [matrixAux_31]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have : β ≠ b := fun e => hα (e ▸ hβ.symm)
      simp [hβ, this]
    · simp [hβ]
section EqSelfIffTrueSqrtEqZero
variable {A : SmMask} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 分情形证明sections恒等式。 -/
theorem unfoldSumCommEq (S : SubRead A n) (a b : σ × Fin n → ℝ) : sections S a b = sections S b a := by
  unfold sections
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have : cardEqT σ n S.κ y x = cardEqT σ n S.κ x y := by
    unfold cardEqT
    by_cases h : y.1 = x.1
    · simp [h, min_comm]
    · simp [h, Ne.symm h]
  rw [this]
  ring
/-- 整理多项式得差恒等式。 -/
theorem subEqAdd (S : SubRead A n) (a b : σ × Fin n → ℝ) :
    sections S (fun x => a x - b x) (fun x => a x - b x) = sections S a a + sections S b b - 2 * sections S a b := by
  have h : sections S (fun x => a x - b x) (fun x => a x - b x) =
      sections S a a - sections S a b - sections S b a + sections S b b := by
    simp only [sections, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, unfoldSumCommEq S b a]
  ring
end EqSelfIffTrueSqrtEqZero
/-- 用归纳法证明HeightTransferCond_8。 -/
theorem contMatrix : HeightTransferCond_8 := by
  intro A n S P 𝒜 σ _ _ _ _ w E hP hw hU
  have C := (S.cont P hP).matNeZero
  have hip : ∀ a b, cPair (S.mvPEqEval w a P E) (S.mvPEqEval w b P E) = sections S (fun x => (a x : ℝ)) fun x =>
      (b x : ℝ) :=
    fun a b => C.gram E _ a b hU hw
  have hn : ∀ a, radius (S.mvPEqEval w a P E) = valLtOne S a 0 := by
    intro a
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x
      simp
    rw [valLtOne, h0, ← hip, matEqPow, Real.sqrt_sq (valNN _)]
  have hnormal : ∀ a, PPM.SubEqCases (S.mvPEqEval w a P E) := fun a => C.normal E _ a hU hw
  refine ⟨fun a b => ⟨?_, hn a, valEqZero158 (hnormal a), hip a b⟩, ?_, ?_, ?_, ?_⟩
  · rw [valLtOne, subEqAdd, ← hip, ← hip, ← hip, matEqPow, matEqPow, ← intIoi, Real.sqrt_sq dist_nonneg]
  · intro a h hh
    rw [SubRead.mvPEqEval, C.zMod_5 E _ a h hU hw]
    congr 1
    funext α
    exact hh α
  · intro τ _ f a b hf hab hzeroA
    refine ⟨hw.comp f hf, ?_⟩
    have e := C.sub E _ ⟨f, hf⟩ a hU hw hzeroA
    rw [SubRead.mvPEqEval, SubRead.mvPEqEval, e]
    congr 1
    funext q
    exact hab q.1 q.2
  · intro B _ top bot c hs
    classical
    have key : ∀ s : Finset B, MatrixCond_2 P (matrixAux_31 top bot (fun β => if β ∈ s then c β else 0) w) ∧
        ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, subMemL (fun j => a (top β, j)) l ≤
            subMemL (fun j => a (bot β, j)) l) →
          S.mvPEqEval (matrixAux_31 top bot (fun β => if β ∈ s then c β else 0) w) a P E = S.mvPEqEval w a P E := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have e : matrixAux_31 top bot (fun β => if β ∈ (∅ : Finset B) then c β else 0) w = w := by
          funext α l
          simp [matrixAux_31]
        rw [e]
        exact ⟨hw, fun _ _ => rfl⟩
      | insert b s hb ih =>
        obtain ⟨frame, pts⟩ := ih
        set w₀ := matrixAux_31 top bot (fun β => if β ∈ s then c β else 0) w with hw₀
        have hNeA : top b ≠ bot b := hs.2 b b
        have mat : (Matrix.of fun α l =>
            P.2 (matrixAux_31 top bot (fun β => if β ∈ insert b s then c β else 0) w α l)) =
            (Matrix.of fun α l => P.2 (w₀ α l)).updateRow (top b)
              ((Matrix.of fun α l => P.2 (w₀ α l)) (top b) +
                (((P.1 : ℕ) : WittField P.1) ^ 0 * P.2 (c b)) • (Matrix.of fun α l => P.2 (w₀ α l))
                    (bot b)) := by
          rw [topEqUpdate hs c w hb]
          ext α l
          by_cases hα : α = top b
          · subst hα
            simp [Matrix.updateRow_apply, hw₀, topEqBot hs]
          · simp [Matrix.updateRow_apply, hα, hw₀]
        refine ⟨?_, fun a cond => ?_⟩
        · unfold MatrixCond_2
          rw [mat]
          exact updateRowAux frame hNeA _
        · rw [← pts a cond, SubRead.mvPEqEval, SubRead.mvPEqEval, mat]
          rcases cond b with h0 | hl
          · simp [h0]
          · exact C.mvPDvdEval E _ a (top b) (bot b) 0 _ hNeA hU frame fun m => by simpa using hl m
    have e : matrixAux_31 top bot (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) w =
        matrixAux_31 top bot c w := by
      simp
    rw [← e]
    exact key Finset.univ
  · intro a x hx
    rw [← hn a]
    exact distBound_41 (hnormal a) hx
end Arithmetic.AllDegreesForm.BigOperatorsLam.TypCond_2
end
end
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
export Arithmetic.AllDegreesForm.BigOperatorsLam.TypCond_2 (contMatrix)
end Arithmetic.AllDegreesForm.BigOperatorsLam
end

/- P.M56778 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_36
variable {p : ℕ} [Fact p.Prime]
/-- 由v'推出Function.Injective。 -/
theorem injGtMod {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective fun v => (N v : ZMod p)) :
    Function.Injective fun v => oneCl (N v : ZMod p) := by
  intro v v' h
  refine hN ?_
  have h' : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v') := Option.some_injective _ h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective h'
/-- 改写后证明距离的上界。 -/
theorem distBound_196 {W : ResGeo.ResGG p} {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective fun v => (N v : ZMod p)) (u z : Fin k → W.M.F)
    (s : OnePoint (ResGeo.PFC p)) :
    dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u s) (evalE7 p (fun v => oneCl (N v : ZMod p)) z s) ≤
      ∑ v, dist (u v) (z v) := by
  classical
  have hi := injGtMod hN
  refine (ResGeo.distBd8 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hi.injOn]
  simp only [hi.extend_apply]
/-- 改写后证明radius恒等式。 -/
theorem amEqSupp [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
    {ξ : SubmZModCarrier W n} {κ : ℝ}
    (hR : BaseSubmZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → MSS → ZMod (p ^ n)) {w w' : Matrix σ A (WittField p)} (a : σ × Fin n → ℝ≥0)
    (hZImpl : LocU (fun ω α => Z α ω))
    (hw : OrthonormalCond w) (hw' : OrthonormalCond w') : radius (ξ Z w a) = radius (ξ Z w' a) := by
  have h := hR.gram Z w a a hZImpl hw
  have h' := hR.gram Z w' a a hZImpl hw'
  rw [ZeroSpace.matEqPow] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (ZeroSpace.valNN _) (ZeroSpace.valNN _) two_ne_zero).1 h
end PrimeNeZeroCond_36
open PrimeNeZeroCond_36 in
/-- 由线性关系推出PrimeNeZeroCond_36。 -/
theorem topBot_12 : PrimeNeZeroCond_36 := by
  intro p _ _ W n ξ κ ζ hR hE A σ B _ _ _ _ _ Z w a top bot k N u s hZImpl hw hinj hI hN hs
  set z : WittField p → W.M.F := fun t => ξ Z (matrixAux_83 top bot t w) a
  set X := radius (ξ Z w a)
  have hX : 0 ≤ X := ZeroSpace.valNN _
  have hzs : radius (z s) = X :=
    amEqSupp hR Z a hZImpl (BigOperatorsLam.SubmTopCond.matrixTop hinj s hw) hw
  have hex := hE Z w a top bot k N s hZImpl hw hinj hI hN hs
  have hd := distBound_196 hN u (fun v => z (N v : WittField p)) (onePointSubfield_2 s)
  have hip := matLeDist (z s) (evalE7 p (fun v => oneCl (N v : ZMod p)) (fun v => z (N v : WittField p))
      (onePointSubfield_2 s))
    (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s))
  rw [matE (z s), matE (z s), hzs, dist_comm] at hip
  have hsum : ∑ v, X * (X - dist (u v) (z (N v : WittField p))) = k * X ^ 2 - X * ∑ v,
      dist (u v) (z (N v : WittField p)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    ring
  change ∑ v, X * (X - dist (u v) (z (N v : WittField p))) - topBot_3 κ top bot a ≤ _
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hd hX
  unfold topBot_3 at hex ⊢
  linarith
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_44
/-- 改写后证明cPair恒等式。 -/
theorem matrixEqPow_23 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}
    {ζ : BotCases W n}
    {ξ : SubmZModCarrier W n} {κ : ℝ} (hR : BaseSubmZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A]
        [Fintype σ]
    [DecidableEq σ] {Z : A → MSS → ZMod (p ^ n)} (hZImpl : LocU (fun ω α => Z α ω))
    {w w' : Matrix σ A (WittField p)}
    (hw : OrthonormalCond w) (hw' : OrthonormalCond w') (a : σ × Fin n → ℝ≥0) :
    cPair (ξ Z w' a) (ξ Z w' a) = radius (ξ Z w a) ^ 2 := by
  rw [← matEqPow, hR.gram Z w' a a hZImpl hw', hR.gram Z w a a hZImpl hw]
/-- 由线性关系推出和式的上界。 -/
theorem sumLeMatrix_3 {p : ℕ} [Fact p.Prime] (W : ResGeo.ResGG p) {k : ℕ}
    {N : Fin k → OnePoint (ResGeo.PFC p)} (hN : Function.Injective N) (u : Fin k → W.M.F)
    (c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M) (hc : c.MatEnd)
    (s : OnePoint (ResGeo.PFC p)) :
    ∑ v, c.intSubr (N v) (u v) - c.rHEqSupp ≤ cPair (evalE7 p N u s) (c.rHBd s) := by
  classical
  have hle := (ResGeo.sm52 p (Finset.univ.image N) (Function.extend N u 0)).le c hc
  rw [BinFm.monEnd.TotalTop, Finset.sum_image hN.injOn] at hle
  simp only [hN.extend_apply] at hle
  have hSLeUniv := BinFm.monEnd.matBd5 c (ResGeo.sm34 p (Finset.univ.image N) (Function.extend N u 0)) s
  rw [ResGeo.smId2] at hSLeUniv
  unfold evalE7
  rw [matE]
  linarith
end PrimeNeZeroCond_44
open PrimeNeZeroCond_44 in
/-- 由线性关系推出PrimeNeZeroCond_44。 -/
theorem topBot_16 : PrimeNeZeroCond_44 := by
  intro p _ _ W n ξ κ ζ hR hW A σ B _ _ _ _ _ Z w a top bot k N s hZImpl hw hinj hI hN hs
  obtain ⟨c, hc⟩ := hW Z w a top bot k N s hZImpl hw hinj hI hN hs
  have hK : Function.Injective (fun v => oneCl (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  have key := sumLeMatrix_3 W hK (fun v => ξ Z (matrixAux_83 top bot (N v : WittField p) w) a) c hc.fin
      (onePointSubfield_2 s)
  rw [hc.fib] at key
  have hdegAux := hc.deg
  simp only [matrixEqPow_23 hR hZImpl hw (BigOperatorsLam.SubmTopCond.matrixTop hinj _ hw), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hdegAux
  linarith
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_51
/-- 由定义得Function.Injective。 -/
theorem injectiveGt_8 {σ : Type} {α γ : σ} (h : α ≠ γ) :
    Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl
section ValuationFilterCond
variable {p : ℕ} [Fact p.Prime] {A σ B : Type} [DecidableEq σ] [Fintype B] {top bot : B → σ}
/-- 改写后证明和式恒等式。 -/
theorem topEq_62 {R : Type} [AddCommMonoid R] (hinj : Function.Injective (Sum.elim top bot))
    (β : B) (f : B → R) :
    (∑ β', if top β' = top β then f β' else 0) = f β := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ hNeA
    have h : top β' ≠ top β := fun h => hNeA (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
    simp [h]
  · simp
/-- 逐点验证matrixAux_83恒等式。 -/
theorem matrixEqTop_2 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t : WittField p)
    (w : Matrix σ A (WittField p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrixAux_83 top bot t w α = matrixAux_163 (top β) (bot β) t w α := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrixAux_83, matrixAux_163, topEq_62 hinj β]
    simp
  · simp [matrixAux_83, matrixAux_163, hsep]
/-- 逐点验证差恒等式。 -/
theorem topEq_22 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t' u : WittField p)
    (w : Matrix σ A (WittField p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrixAux_163 (top β) (bot β) (t' - u) (matrixAux_83 top bot u w) α =
        matrixAux_163 (top β) (bot β) t' w α := by
  have hsep : ∀ β β', top β' ≠ bot β := fun β β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrixAux_83, matrixAux_163, topEq_62 hinj β]
    simp [hsep]
    ring
  · simp [matrixAux_83, matrixAux_163, hsep]
end ValuationFilterCond
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
  {ξ : SubmZModCarrier W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] {Z : A → MSS → ZMod (p ^ n)}
/-- 逐点验证M'恒等式。 -/
theorem rangeEmbeddingEq (hr : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (S : σ → Prop)
    [DecidablePred S]
    {M M' : Matrix σ A (WittField p)} (hM : OrthonormalCond M) (hM' : OrthonormalCond M') (hMM' : ∀ α, S α → M α = M' α)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ x, ¬ S x.1 → a x = 0) : ξ Z M a = ξ Z M' a := by
  have hs : ∀ q : σ × Fin n, q.1 ∉ Set.range (Function.Embedding.subtype S) → a q = 0 := fun q hq =>
    ha q fun h => hq ⟨⟨q.1, h⟩, rfl⟩
  rw [hr.sub Z M (Function.Embedding.subtype S) a hZImpl hM hs,
      hr.sub Z M' (Function.Embedding.subtype S) a hZImpl hM' hs]
  congr 1
  funext i l
  exact congrFun (hMM' i.1 i.2) l
end PrimeNeZeroCond_51
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
end
