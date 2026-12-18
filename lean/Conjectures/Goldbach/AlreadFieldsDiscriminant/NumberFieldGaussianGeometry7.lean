import Conjectures.Goldbach.AlreadFieldsDiscriminant.NumberFieldGaussianGeometry4
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ImageDefectBasics
import Conjectures.Goldbach.AlreadFieldsDiscriminant.BinaryFormAbc6
import Conjectures.Goldbach.AlreadFieldsDiscriminant.NumberFieldGaussianGeometry3
import Conjectures.Goldbach.AlreadFieldsDiscriminant.NumberFieldGaussianGeometry5
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ImageDefectSums

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M30167 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
namespace Arithmetic.AllDegreesForm
open APF
/-- 化简后证明所需的r存在。 -/
theorem existsMatrixSub_3 (A : AGG) (P : Nat.Primes) :
    ∃ r : NumRk A.toGsGeo (A.grpPrimes2 P) (AlgClosZMod P), ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι (AlgClosZMod P)) (S : A.M.Sub ι),
      FMS.rank (M := r.res.M) ((r.red S).map (t.map fun x => x ^ (P : ℕ))) =
          FMS.rank (M := r.res.M) ((r.red S).map t) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r, hr⟩ := existsMatrixSub_2 (K' := AlgClosZMod P)
      (resResMonotone (ZMod P) (resRed_3 A P))
  exact ⟨r, fun t S => by simpa only [ZMod.card] using hr t S⟩
/-- 取arithAllDegreesForm_60为(existsMatrixSub_3 A P).choose。 -/
noncomputable def arithAllDegreesForm_60 (A : AGG) (P : Nat.Primes) :
    NumRk A.toGsGeo (A.grpPrimes2 P) (AlgClosZMod P) :=
  (existsMatrixSub_3 A P).choose
end Arithmetic.AllDegreesForm
namespace APF.AGG
open Arithmetic.AllDegreesForm
/-- 逐点定义resRed_7。 -/
noncomputable def resRed_7 (A : AGG) : AGG :=
  { A with
    res := fun P => (arithAllDegreesForm_60 A P).res
    red := fun P => (arithAllDegreesForm_60 A P).red
    rank_red := fun P => (arithAllDegreesForm_60 A P).finrankBoundPolynomialIdentity
    red_step_F := fun P => (arithAllDegreesForm_60 A P).polynomialIdentityMemResidueField
    red_act := fun P => (arithAllDegreesForm_60 A P).polynomialIdentityEqFinrankBound
    red_directSum := fun P => (arithAllDegreesForm_60 A P).poly3
    map_red_le_and_rel_le := fun P => (arithAllDegreesForm_60 A P).polyIdBd }
end APF.AGG
namespace Arithmetic.AllDegreesForm
open APF
/-- 由choose_spec推出PrimesMatrixCond。 -/
theorem resRed_6 (A : AGG) : PrimesMatrixCond A.resRed_7 :=
  fun P _ _ _ _ t S => (existsMatrixSub_3 A P).choose_spec t S
end Arithmetic.AllDegreesForm
namespace APF.ArakDeg
open Arithmetic.AllDegreesForm
/-- 取resRed_7为{ d with }。 -/
def resRed_7 {A : AGG} (d : ArakDeg A) : ArakDeg A.resRed_7 :=
  { d with }
end APF.ArakDeg
namespace Arithmetic.AllDegreesForm
open APF
/-- 由A.resRed_7推出DegCond。 -/
theorem resRed_2 : DegCond :=
  fun ⟨A⟩ => ⟨A.resRed_7, resRed_6 A⟩
end Arithmetic.AllDegreesForm
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF SMS
section Closed
variable (T : CSys) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
/-- 改写后证明属于T.C。 -/
theorem ClA.comapSubmMembership_2 {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {X : T.Sub κ}
    (hX : X ∈ T.C κ) : X.comap (selA ℤ e) ∈ T.C ι := by
  classical
  rw [← Sub.comapSmE (selEqOne e) (by simpa using selEqOne e.symm)]
  exact T.map_mem_C _ X hX
/-- 由flat构造sublatticeSub_10。 -/
def sublatticeSub_10 (ι : Type) [Fintype ι] : Sublattice ((T.toSMS.exSubalgAlgIndep n).Sub ι) where
  carrier := {A | flat A ∈ T.C (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (T.C _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (T.C _).infClosed hA hB
/-- 取subAux_165为flat.symm (T.scale t (flat A))。 -/
def subAux_165 (t : ℝ) {ι : Type} [Fintype ι] (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) : (T.toSMS.exSubalgAlgIndep n).Sub ι :=
  flat.symm (T.scale t (flat A))
variable {ι κ : Type} [Fintype ι] [Fintype κ]
omit [DecidableEq n] [Nonempty n] in
/-- 由定义得属于sublatticeSub_10。 -/
theorem sublatticeSubIffFlat_2 {A : (T.toSMS.exSubalgAlgIndep n).Sub ι} : A ∈ sublatticeSub_10 T n ι ↔ flat A ∈ T.C (ι × n) := Iff.rfl
omit [DecidableEq n] [Nonempty n] in
/-- 验证flat恒等式。 -/
theorem flatEq_12 (t : ℝ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) : flat (subAux_165 T n t A) =
    T.scale t (flat A) :=
  flat.apply_symm_apply _
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明flat恒等式。 -/
theorem flatEq_16 (t : ℝ) (ι : Type) [Fintype ι] :
    flat (subAux_165 T n t ((subAux_106 n T.o).pow ι)) = T.scale t (T.o.pow (ι × n)) := by
  rw [flatEq_12, flatEq_8]
omit [DecidableEq n] [Nonempty n] in
/-- 由hA推出sublatticeSub_5的上界。 -/
theorem sublatticeSubBound_2 (ι : Type) [Fintype ι] : sublatticeSub_5 T.toLatSys n ι ≤ sublatticeSub_10 T n ι :=
  fun _ hA => T.L_le_C _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明属于sublatticeSub_10。 -/
theorem botMemSublatticeSub (ι : Type) [Fintype ι] : ⊥ ∈ sublatticeSub_10 T n ι := by
  rw [sublatticeSubIffFlat_2, OrderIso.map_bot]
  exact T.bot_mem' _
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明属于sublatticeSub_10。 -/
theorem sublatticeSubMembership_4 (t : Matrix κ ι ℤ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    A.map t ∈ sublatticeSub_10 T n κ := by
  rw [sublatticeSubIffFlat_2, flatmap]
  exact T.map_mem_C _ _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明属于sublatticeSub_10。 -/
theorem comapSubmMemSublatticeSub_2 (t : Matrix κ ι ℤ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι)
    (B : (T.toSMS.exSubalgAlgIndep n).Sub κ) (hB : B ∈ sublatticeSub_10 T n κ) : A ⊓ B.comap t ∈ sublatticeSub_10 T n ι := by
  rw [sublatticeSubIffFlat_2, OrderIso.map_inf, flat2]
  exact T.inf_comap_mem_C _ _ hA _ hB
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明属于sublatticeSub_10。 -/
theorem directSumSubmsMemSublattice (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι)
    (B : (T.toSMS.exSubalgAlgIndep n).Sub κ)
    (hB : B ∈ sublatticeSub_10 T n κ) : A.directSum B ∈ sublatticeSub_10 T n (ι ⊕ κ) := by
  rw [sublatticeSubIffFlat_2, flatEq_4]
  exact ClA.comapSubmMembership_2 T _ (T.directSum_mem_C _ hA _ hB)
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明属于sublatticeSub_10。 -/
theorem sublatticeSubMembership_10 (t : ℝ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    subAux_165 T n t A ∈ sublatticeSub_10 T n ι := by
  rw [sublatticeSubIffFlat_2, flatEq_12]
  exact T.scaleC t _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明subAux_165恒等式。 -/
theorem flatInjectiveEq (t : ℝ) (A : sublatticeSub_5 T.toLatSys n ι) :
    subAux_165 T n t A.1 = (sublatticeSub_7 T.toLatSys n (-t) ι A).1 := flat.injective <| by
  rw [flatEq_12, flatEqShift]
  exact T.scale_eq_shift_neg t ⟨flat A.1, A.2⟩
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明subAux_165的上界。 -/
theorem aBound_12 (t : ℝ) (ht : 0 ≤ t) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    subAux_165 T n t A ≤ A := by
  rw [← flat.le_iff_le, flatEq_12]
  exact T.scale_le t ht _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明并恒等式。 -/
theorem subEq_150 (t φ : ℝ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    subAux_165 T n t A ⊔ subAux_165 T n φ ((subAux_106 n T.o).pow ι) =
      subAux_165 T n t (A ⊔ subAux_165 T n (φ - t) ((subAux_106 n T.o).pow ι)) := flat.injective <| by
  rw [OrderIso.map_sup, flatEq_12, flatEq_16, flatEq_12, OrderIso.map_sup,
      flatEq_16]
  exact T.scale_sup_scale t φ _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明属于sublatticeSub_5。 -/
theorem orderIsoMapSupMem (φ : ℝ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    A ⊔ subAux_165 T n φ ((subAux_106 n T.o).pow ι) ∈ sublatticeSub_5 T.toLatSys n ι := by
  rw [sublatticeSubIffFlat, OrderIso.map_sup, flatEq_16]
  exact T.sup_scale_mem_L φ _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明relFlat恒等式。 -/
theorem orderIsoMapSupEq_2 (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι)
    (B : (T.toSMS.exSubalgAlgIndep n).Sub ι)
    (hB : B ∈ sublatticeSub_10 T n ι) : relFlat T.toCMS n A B = ⨆ φ : ℕ, relFlat T.toCMS n
      (A ⊔ B ⊔ subAux_165 T n φ ((subAux_106 n T.o).pow ι))
          (B ⊔ subAux_165 T n φ ((subAux_106 n T.o).pow ι)) := by
  simp only [relFlat, OrderIso.map_sup, flatEq_16]
  rw [← ENNReal.iSup_div, T.rel_eq_iSup_rel_sup_scale _ hA _ hB]
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明所需的B存在。 -/
theorem existsSublatticeSub (A : ℕ → (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : ∀ k, A k ∈ sublatticeSub_5 T.toLatSys n ι)
    (h : ∀ k, A k = A (k + 1) ⊔ subAux_165 T n k ((subAux_106 n T.o).pow ι)) :
    ∃ B ∈ sublatticeSub_10 T n ι, ∀ k : ℕ, B ⊔ subAux_165 T n k ((subAux_106 n T.o).pow ι) = A k := by
  obtain ⟨B, hB, hk⟩ := T.limit (fun k => flat (A k)) hA fun k => by
    rw [h k, OrderIso.map_sup, flatEq_16]
  refine ⟨flat.symm B, by rw [sublatticeSubIffFlat_2, OrderIso.apply_symm_apply]; exact hB, fun k =>
      flat.injective ?_⟩
  rw [OrderIso.map_sup, OrderIso.apply_symm_apply, flatEq_16]
  exact hk k
omit [DecidableEq n] in
/-- 化简后证明Tendsto。 -/
theorem tendstoGtAtTop_78 (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_5 T.toLatSys n ι) :
    Tendsto (fun φ : ℝ => relFlat T.toCMS n A (subAux_165 T n (-φ) ((subAux_106 n T.o).pow ι)) +
      relFlat T.toCMS n (subAux_165 T n φ ((subAux_106 n T.o).pow ι)) A) atTop (𝓝 0) := by
  simp only [relFlat, flatEq_16, ← ENNReal.add_div]
  exact (tendstoIff (n := n)).2 (T.tails _ hA)
/-- 逐点定义exSubalgAlgIndep。 -/
def CSys.exSubalgAlgIndep : CSys where
  toLatSys := LatSys.exSubalgAlgIndep T.toLatSys n
  C := sublatticeSub_10 T n
  L_le_C := sublatticeSubBound_2 T n
  bot_mem' := botMemSublatticeSub T n
  map_mem_C := fun {_ _} [_] [_] t A hA => sublatticeSubMembership_4 T n t A hA
  inf_comap_mem_C := fun {_ _} [_] [_] t A hA B hB => comapSubmMemSublatticeSub_2 T n t A hA B hB
  directSum_mem_C := fun {_ _} [_] [_] A hA B hB => directSumSubmsMemSublattice T n A hA B hB
  scale := subAux_165 T n
  scaleC := fun t {_} [_] A hA => sublatticeSubMembership_10 T n t A hA
  scale_eq_shift_neg := fun t {_} [_] A => flatInjectiveEq T n t A
  scale_le := fun t ht {_} [_] A hA => aBound_12 T n t ht A hA
  scale_sup_scale := fun t φ {_} [_] A hA => subEq_150 T n t φ A hA
  sup_scale_mem_L := fun φ {_} [_] A hA => orderIsoMapSupMem T n φ A hA
  rel_eq_iSup_rel_sup_scale := fun {_} [_] A hA B hB => orderIsoMapSupEq_2 T n A hA B hB
  limit := fun {_} [_] A hA h => existsSublatticeSub T n A hA h
  tails := fun {_} [_] A hA => tendstoGtAtTop_78 T n A hA
/-- 由flat构造closedAux_21。 -/
def CSys.closedAux_21 : ClosedSubMatrixActData T (CSys.exSubalgAlgIndep T n) n where
  e _ _ := flat
  map t S := by rw [matrixEq_281]; exact flatmap t S
  comap t S := by rw [matrixEq_281]; exact flat2 t S
  rel S S' := cardEqA_2 _
  o ι _ := flatEq_8 ι
  mem _ := Iff.rfl
  scale t _ _ S := flatEq_12 T n t S
end Closed
/-- 由closedAux_21推出ClosedCond_3。 -/
theorem closedClosed : ClosedCond_3 := fun T n _ _ _ => ⟨CSys.exSubalgAlgIndep T n, ⟨CSys.closedAux_21 T n⟩⟩
end Arithmetic.AllDegreesForm
end
end
section
open APF
open scoped ENNReal
namespace Arithmetic.AllDegreesForm
/-- 分情形证明matrixAux_109恒等式。 -/
private theorem selectorProduct {ι κ : Type} (n : Type) [DecidableEq n] (f : κ → ι) :
    matrixAux_109 n (selA ℤ f) = selA ℤ (Prod.map f id : κ × n → ι × n) := by
  classical
  ext k i
  obtain ⟨k, j⟩ := k
  obtain ⟨i, j'⟩ := i
  by_cases hj : j = j' <;> by_cases hi : i =
      f k <;> simp [matrixAux_109, selA, Prod.ext_iff, hj, hi, eq_comm]
/-- 逐点验证交恒等式。 -/
private theorem comapSubmEqDirectSum_2 {M : SMS ℤ} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) :
    X.comap (matrixAux_109 n (selA ℤ Sum.inl)) ⊓ Y.comap (matrixAux_109 n (selA ℤ Sum.inr)) =
      (X.directSum Y).map (selA ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [selectorProduct, selectorProduct]
  refine SMS.Sub.ext (fun y => ?_)
  simp only [SMS.Sub.subMatEq, Submodule.mem_inf, SMS.Sub.comapSmIff2, SMS.Sub.selIff,
      SMS.Sub.dirIffInl]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨y ∘ (Equiv.sumProdDistrib ι κ n).symm, ⟨h1, h2⟩, funext fun p => by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩
section Power
variable {T T' : CSys} {n : Type} [Fintype n] [DecidableEq n] (h : ClosedSubMatrixActData T T' n)
  (a : T.Action (renamingGroup MAI))
/-- 由h.e构造subAux_169。 -/
private def subAux_169 (g : renamingGroup MAI) {ι : Type} [Fintype ι] (S : T'.Sub ι) : T'.Sub ι :=
  (h.e ι).symm (a.app g (h.e ι S))
/-- 由h.e推出h.e恒等式。 -/
private theorem appEq_51 (g : renamingGroup MAI) {ι : Type} [Fintype ι] (S : T'.Sub ι) :
    h.e ι (subAux_169 h a g S) = a.app g (h.e ι S) :=
  (h.e ι).apply_symm_apply _
/-- 改写后证明h.e恒等式。 -/
private theorem directSumSubmsEqEquiv {ι κ : Type} [Fintype ι] [Fintype κ] (S : T'.Sub ι) (B : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.directSum B) = ((h.e ι S).directSum (h.e κ B)).map
        (selA ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [SMS.Sub.dirEqComap, OrderIso.map_inf, h.comap, h.comap, comapSubmEqDirectSum_2]
end Power
/-- 改写后证明该结论。 -/
theorem cardCardNeZero : ClosedSubgroupEquivCond := by
  intro T T' n _ _ _ h a
  have card : (Fintype.card n : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hC : ∀ {ι : Type} [Fintype ι] {S : T'.Sub ι}, S ∈ T'.C ι → h.e ι S ∈ T.C (ι × n) :=
    fun hS => (h.mem _).1 hS
  refine ⟨{
    app := subAux_169 h a
    mem := ?_, one := ?_, mul := ?_, rel := ?_, o := ?_, sup := ?_, map := ?_, inf_comap := ?_,
    directSum := ?_, scale := ?_ }, fun g ι _ S => appEq_51 h a g S⟩
  · intro g ι _ S hS
    exact (h.mem _).2 (by rw [appEq_51]; exact a.mem g _ (hC hS))
  · intro ι _ S hS
    apply (h.e ι).injective
    rw [appEq_51, a.one _ (hC hS)]
  · intro g k ι _ S hS
    apply (h.e ι).injective
    simp only [appEq_51]
    exact a.mul g k _ (hC hS)
  · intro g ι _ S hS S' hS'
    have e := h.rel (subAux_169 h a g S) (subAux_169 h a g S')
    rw [appEq_51, appEq_51, a.rel g _ (hC hS) _ (hC hS'), ← h.rel S S'] at e
    exact (ENNReal.mul_right_inj card (ENNReal.natCast_ne_top _)).1 e
  · intro g ι _
    apply (h.e ι).injective
    rw [appEq_51, h.o, a.o]
  · intro g ι _ S hS S' hS'
    apply (h.e ι).injective
    simp only [appEq_51, OrderIso.map_sup]
    exact a.sup g _ (hC hS) _ (hC hS')
  · intro g ι κ _ _ t S hS
    apply (h.e κ).injective
    simp only [appEq_51, h.map]
    exact a.map g _ _ (hC hS)
  · intro g ι κ _ _ t S hS B hB
    apply (h.e ι).injective
    simp only [appEq_51, OrderIso.map_inf, h.comap]
    exact a.inf_comap g _ _ (hC hS) _ (hC hB)
  · intro g ι κ _ _ S hS B hB
    apply (h.e (ι ⊕ κ)).injective
    simp only [appEq_51, directSumSubmsEqEquiv]
    rw [a.map g _ _ (T.directSum_mem_C _ (hC hS) _ (hC hB)), a.directSum g _ (hC hS) _ (hC hB)]
  · intro g t ι _ S hS
    apply (h.e ι).injective
    simp only [appEq_51, h.scale]
    exact a.scale g t _ (hC hS)
end Arithmetic.AllDegreesForm
end
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
section
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)
/-- 改写后证明A.localReal为零。 -/
private theorem valueEqZero_787 (p : Nat.Primes) {x : 𝓞 𝔽} {m : ℤ} (hx : x ≠ 0) (hm : m ≠ 0)
    (hpmAux : ¬ ((p : ℕ) : ℤ) ∣ m) (hxm : x ∣ (m : 𝓞 𝔽)) :
        A.localReal p (matrixAux_293 ω ι x) (E.st.e ι S) = 0 := by
  obtain ⟨y, hy⟩ := hxm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hy
    exact hm hy
  have h := mulEqAdd_20 E S p hx hy0
  rw [← hy, eNNRealEq_6 E S p hm, padicValInt.eq_zero_of_not_dvd hpmAux] at h
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at h
  exact (add_eq_zero.1 h.symm).1
/-- 用归纳法证明幂恒等式。 -/
private theorem powEqMul_36 (p : Nat.Primes) {x : 𝓞 𝔽} (hx : x ≠ 0) (k : ℕ) :
    A.localReal p (matrixAux_293 ω ι (x ^ k)) (E.st.e ι S) =
        k * A.localReal p (matrixAux_293 ω ι x) (E.st.e ι S) := by
  induction k with
  | zero =>
    have h := eNNRealEq_6 E S p (q := 1) one_ne_zero
    simpa using h
  | succ k ih =>
    rw [pow_succ, mulEqAdd_20 E S p (pow_ne_zero k hx) hx, ih]
    push_cast
    ring
end
/-- 用外延性验证该结论。 -/
theorem charPrime : ArithAllDegreesFormCond_48 := by
  intro char unifEqRoot A 𝔽 _ _ ω E ℓ ι _ _ S a hS ha
  show A.localReal ℓ (matrixAux_293 ω ι a) (E.st.e ι S) = _
  have hw : A.StepGen (E.st.e ι S) := (unifEqRoot A 𝔽 ω E).1 ι S hS
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have hd0Aux : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  have hLogEqLogPos_8 : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨h, M, α, β, m, hh, hab, hα, hm, hMem_24, hβ⟩ := powEq_101 (ℓ : ℕ) hℓ ha
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, zero_mul])
  have filter54 : β ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, mul_zero])
  have tβ := valueEqZero_787 E S ℓ filter54 hm hMem_24 hβ
  have hPowNePowNeZero_5 : ((ℓ : ℕ) : ℤ) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have hMMembership : α ∣ ((((ℓ : ℕ) : ℤ) ^ M : ℤ) : 𝓞 𝔽) := by
    push_cast
    exact hα
  have tα : ∀ p : Nat.Primes, p ≠ ℓ → A.localReal p (matrixAux_293 ω ι α) (E.st.e ι S) = 0 := by
    intro p hp
    refine valueEqZero_787 E S p hα0 hPowNePowNeZero_5 ?_ hMMembership
    intro hdvd
    have h' : (p : ℕ) ∣ (ℓ : ℕ) ^ M := by exact_mod_cast hdvd
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hℓ).1 (p.2.dvd_of_dvd_pow h')))
  have hNormEqBy_20 : Algebra.norm ℤ α ∣ ((ℓ : ℕ) : ℤ) ^ (M * finrank ℚ 𝔽) := by
    obtain ⟨γ, hγ⟩ := hMMembership
    refine ⟨Algebra.norm ℤ γ, ?_⟩
    rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
        RingOfIntegers.rank,
      pow_mul]
  have hNormEqBy_23 : (Algebra.norm ℤ α).natAbs ∣ (ℓ : ℕ) ^ (M * finrank ℚ 𝔽) := by
    have := Int.natAbs_dvd_natAbs.2 hNormEqBy_20
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 hNormEqBy_23
  have hElimEqWithZero : padicValInt (ℓ : ℕ) (Algebra.norm ℤ α) = j := by
    rw [padicValInt, hj, padicValNat.prime_pow]
  have hNormEqPow_2 : |((Algebra.norm ℤ α : ℤ) : ℝ)| = ((ℓ : ℕ) : ℝ) ^ j := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hj]
    push_cast
    rfl
  have hLogEq_40 : normFinrank α = j * Real.log (ℓ : ℕ) / finrank ℚ 𝔽 := by
    rw [normFinrank, intHt, hNormEqPow_2, max_eq_right (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)),
        Real.log_pow]
  have hτ := finrankEq_17 E S char hw hα0
  rw [AGG.globalDefect, tsum_eq_single ℓ (fun p
      hp => by rw [AGG.toRealE, tα p hp, ENNReal.toReal_zero, mul_zero]),
    AGG.toRealE, hLogEq_40] at hτ
  have hα' : (A.localReal ℓ (matrixAux_293 ω ι α) (E.st.e ι S)).toReal = j * FMS.rank S := by
    field_simp at hτ
    nlinarith [hτ]
  have hpowA := powEqMul_36 E S ℓ ha h
  rw [hab, mulEqAdd_20 E S ℓ hα0 filter54, tβ, add_zero] at hpowA
  have hRealEqTrue : (h : ℝ) * (A.localReal ℓ (matrixAux_293 ω ι a) (E.st.e ι S)).toReal = j * FMS.rank S := by
    rw [← hα', hpowA, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hMulMemO : ¬ ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ β := by
    intro hdvd
    obtain ⟨γ, hγ⟩ := hβ
    have h1 : Algebra.norm ℤ β ∣ m ^ finrank ℚ 𝔽 := by
      refine ⟨Algebra.norm ℤ γ, ?_⟩
      rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
          RingOfIntegers.rank]
    exact hMem_24 ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow (hdvd.trans h1))
  have hNormNeNormNeZeroIff : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hvAux : h * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by
    have e := congrArg (fun z => padicValInt (ℓ : ℕ) (Algebra.norm ℤ z)) hab
    simp only [map_mul, map_pow] at e
    rw [padicValInt.mul (Algebra.norm_ne_zero_iff.2 hα0) (Algebra.norm_ne_zero_iff.2 filter54), hElimEqWithZero,
      padicValInt.eq_zero_of_not_dvd hMulMemO, add_zero, padicValInt, Int.natAbs_pow,
      padicValNat.pow] at e
    rw [← e]
    rfl
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key : (A.localReal ℓ (matrixAux_293 ω ι a) (E.st.e ι S)).toReal =
      padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) * FMS.rank S := by
    have hv' : (h : ℝ) * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by exact_mod_cast hvAux
    apply mul_left_cancel₀ hh'.ne'
    rw [hRealEqTrue, ← hv']
    ring
  rw [← key, ENNReal.ofReal_toReal (topDistinct E S hw ℓ a)]
end Arithmetic.AllDegreesForm
end

/- P.M28942 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明绝对范数恒等式。 -/
theorem fractionalIdealEqDiscr :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) = |(discr F : ℚ)|⁻¹ := by
  have h := congrArg FractionalIdeal.absNorm (coeIdeal_differentIdeal ℤ ℚ F (𝓞 F))
  rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F), map_inv₀] at h
  rw [← inv_inv (FractionalIdeal.absNorm _), ← h]
  simp [Nat.cast_natAbs]
/-- 改写后证明判别式恒等式。 -/
theorem discrEq_3 :
    6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)) ^
        (finrank ℚ F : ℝ)⁻¹ *
      (6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ)) ^ (finrank ℚ F : ℝ)⁻¹) = 36 := by
  have hD0 : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero F)
  have hs : √|(discr F : ℝ)| * (√|(discr F : ℝ)| * |(discr F : ℝ)|⁻¹) = 1 := by
    rw [← mul_assoc, Real.mul_self_sqrt hD0.le, mul_inv_cancel₀ hD0.ne']
  rw [FractionalIdeal.absNorm_one, fractionalIdealEqDiscr]
  push_cast
  rw [mul_one, div_mul_div_comm, ← Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), hs, Real.one_rpow]
  norm_num
/-- 用反证法证明所需的e存在。 -/
theorem existsBasisFinrank (wide : NumberFieldFractionalIdealCond_4) (reduced : NormedAddCommGroupInnerProduct_5) (hd : 2 ≤ finrank ℚ F) :
    ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), ReprExpCond e := by
  have hI' : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  obtain ⟨x, ε, hε, h1, h2⟩ := wide F 1 _ one_ne_zero hI'
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := Module.finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  let v : Basis (Fin (finrank ℚ F + finrank ℚ F)) ℤ (𝓞 F × 𝓞 F) := (ω.prod ω).reindex finSumFinEquiv
  let ψ : 𝓞 F × 𝓞 F →+ withLpEuclidean F := (mvPDvdEval F x ε).comp
    ((algebraMap (𝓞 F) F).toAddMonoidHom.prodMap (algebraMap (𝓞 F) F).toAddMonoidHom)
  have hψ (p : 𝓞 F × 𝓞 F) : ψ p = mvPDvdEval F x ε ((p.1 : F), (p.2 : F)) := rfl
  let b : Fin (finrank ℚ F + finrank ℚ F) → withLpEuclidean F := fun i => mvPDvdEval F x ε (((v i).1 : F), ((v i).2 : F))
  have hb : LinearIndependent ℝ b := linearIndependentEqBot x hε.ne' v
  have hspanA : Submodule.span ℤ (Set.range b) =
      Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => mvPDvdEval F x ε ((p.1 : F), (p.2 : F))) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨v i, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact (submIff_33 x ε v _).2 ⟨p, rfl⟩
  set ρ := 6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)) ^
    (finrank ℚ F : ℝ)⁻¹ with hρ
  set ρ' := 6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm
    (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ)) ^ (finrank ℚ F : ℝ)⁻¹ with hLamBd4
  have hMinLeLeftEq : ρ * ρ' = 36 := discrEq_3
  have kAux : 0 ≤ ρ := by
    rw [hρ, FractionalIdeal.absNorm_one]
    positivity
  have hValuePos_38 : 0 ≤ ρ' := by
    rw [hLamBd4, fractionalIdealEqDiscr]
    push_cast
    positivity
  have hNeA (p : 𝓞 F × 𝓞 F) (hp : mvPDvdEval F x ε ((p.1 : F), (p.2 : F)) ≠ 0) : (p.1 : F) ≠ 0 ∨ (p.2 : F) ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (by rw [h.1, h.2, Prod.mk_zero_zero, map_zero])
  have smSpan52 : ∀ z ∈ Submodule.span ℤ (Set.range b), z ≠ 0 → 1 ≤ ρ * ‖z‖ := by
    intro z hz hz0Aux
    obtain ⟨p, rfl⟩ := (submIff_33 x ε v z).1 hz
    exact oneLeDiscr hε h1 (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.1, rfl⟩)
      (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.2, rfl⟩) (hNeA p hz0Aux)
  have hSpanGtWithLp : ∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → ArithAllDegreesFormCond_5 (Submodule.span ℤ (Set.range b)) y →
      1 ≤ ρ' * ‖y‖ := by
    intro y _ hy0 hy
    rw [hspanA] at hy
    obtain ⟨a, ha, c, hc, hac, hle⟩ := fractionalIdealLeNorm x hε y hy0 hy
    exact (oneLeDiscr hε h2 ha hc hac).trans (mul_le_mul_of_nonneg_left hle hValuePos_38)
  obtain ⟨b', hspan', hlen, hcoord⟩ := reduced (withLpEuclidean F) _ b ρ ρ' hb smSpan52 hSpanGtWithLp
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    have hp1 : (p.1 : F) ≠ 0 ∨ (p.2 : F) ≠ 0 := by
      by_contra h
      push Not at h
      exact hp0 (Prod.ext (by simpa using h.1) (by simpa using h.2))
    have := oneLeDiscr hε h1 (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.1, rfl⟩)
      (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.2, rfl⟩) hp1
    rw [← hψ, hp, norm_zero, mul_zero] at this
    linarith
  obtain ⟨e', heAux⟩ := existsBasis_2 ψ hinj v hb b' hspan'
  refine ⟨e'.reindex finSumFinEquiv.symm, fun a i j => ?_⟩
  simp only [Basis.reindex_apply, Basis.repr_reindex_apply, Equiv.symm_symm]
  generalize finSumFinEquiv i = i'
  generalize finSumFinEquiv j = j'
  set c : Fin (finrank ℚ F + finrank ℚ F) → ℝ := fun k => (e'.repr (a • e' j') k : ℝ) with hc
  have hsum : ∑ k, c k • b' k = ψ (a • e' j') := by
    conv_rhs => rw [← e'.sum_repr (a • e' j')]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, heAux k, hc, Int.cast_smul_eq_zsmul]
  have hmul : ψ (a • e' j') = mvPDvdEval F x ε ((a : F) * (e' j').1, (a : F) * (e' j').2) := by
    rw [hψ]
    simp
  have hj : ‖ψ (a • e' j')‖ ≤ house (a : F) * ((((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^
      (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 2) * ρ') := by
    rw [hmul]
    refine (normLeHouse_4 x ε _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (house_nonneg _))
    rw [← hψ, heAux j']
    exact hlen j'
  have hK : 0 ≤ (((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 1) *
      Real.exp (Real.log (finrank ℚ F + finrank ℚ F : ℕ) * (1 + Real.log (finrank ℚ F + finrank ℚ F : ℕ) / 2)) := by
    positivity
  change |c i'| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (a : F)
  calc |c i'| ≤ _ := hcoord c i'
    _ ≤ _ * ρ * (house (a : F) * ((((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^
        (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 2) * ρ')) := by
      rw [hsum]
      exact mul_le_mul_of_nonneg_left hj (mul_nonneg hK kAux)
    _ = 36 * (((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 1) *
        Real.exp (Real.log (finrank ℚ F + finrank ℚ F : ℕ) * (1 + Real.log (finrank ℚ F + finrank ℚ F : ℕ) / 2)) *
        (((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 2) * house (a : F) := by
      rw [← hMinLeLeftEq]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (house_nonneg _)
      have := clogLeExp_2 (finrank ℚ F) hd
      simpa only [mul_assoc] using this
end Arithmetic.AllDegreesForm
end
end

/- P.M26126 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
namespace Arithmetic.AllDegreesForm
open Module
/-- 由整数约束推出该结论。 -/
theorem wideReduced : NumberFieldBasisCond_6 := by
  intro wide reduced F _ _
  rcases Nat.lt_or_ge (finrank ℚ F) 2 with h | h
  · exact existsBasisFinrank_2 (by have := Module.finrank_pos (R := ℚ) (M := F); omega)
  · exact existsBasisFinrank wide reduced h
end Arithmetic.AllDegreesForm
end

/- P.M03921 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 改写后证明q.IsPrime等条件同时成立。 -/
private theorem isPrimeMemQ (P : Nat.Primes) {q : Ideal (𝓞 𝔽)}
    (hq : q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽)) :
    q.IsPrime ∧ q.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) ∧ ((P : ℕ) : 𝓞 𝔽) ∈ q := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hp0 : Ideal.span {((P : ℕ) : ℤ)} ≠ ⊥ := by simp [P.2.ne_zero]
  obtain ⟨hpr, hlo⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽)).mp hq
  refine ⟨hpr, hlo, ?_⟩
  have h : ((P : ℕ) : ℤ) ∈ q.under ℤ := by
    rw [← Ideal.over_def q (Ideal.span {((P : ℕ) : ℤ)})]
    exact Ideal.mem_span_singleton_self _
  simpa using h
/-- 改写后证明不属于给定集合。 -/
private theorem powNotMem_2 (P : Nat.Primes) {q : Ideal (𝓞 𝔽)}
    (hq : q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽))
    (he : q.ramificationIdx ℤ = 1) : ((P : ℕ) : 𝓞 𝔽) ∉ q ^ 2 := by
  obtain ⟨hpr, hlo, hP⟩ := isPrimeMemQ P hq
  have hS : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 𝔽)) =
      Ideal.span {((P : ℕ) : 𝓞 𝔽)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have hS0 : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 𝔽)) ≠ ⊥ := by
    rw [hS]
    simp [P.2.ne_zero]
  have hq0Aux : q ≠ ⊥ := by
    rintro rfl
    simp [P.2.ne_zero] at hP
  intro hsq
  have hdvd : q ^ 2 ∣ (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 𝔽)) := by
    rw [hS, Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
    exact hsq
  have h2 := le_emultiplicity_of_pow_dvd hdvd
  rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
      (Ideal.prime_of_isPrime hq0Aux hpr).irreducible hS0,
    normalize_eq, ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count _ q hS0,
        he] at h2
  norm_num at h2
/-- 用外延性验证所需的s存在。 -/
private theorem cardEqInertiaDeg (lift : NumberFieldPrimesCond_3) (P : Nat.Primes) {q : Ideal (𝓞 𝔽)}
    (hq : q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽))
    (he : q.ramificationIdx ℤ = 1) :
    ∃ s : Finset (𝓞 𝔽 →+* WittField P), s.card = q.inertiaDeg ℤ ∧ ∀ τ ∈ s,
        RingHom.ker (Pair.rkBd ⟨P, τ⟩) = q := by
  classical
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hsq := powNotMem_2 P hq he
  obtain ⟨hpr, hlo, hP⟩ := isPrimeMemQ P hq
  have hq0Aux : q ≠ ⊥ := by
    rintro rfl
    simp [P.2.ne_zero] at hP
  have : q.IsMaximal := hpr.isMaximal hq0Aux
  let : Field (𝓞 𝔽 ⧸ q) := Ideal.Quotient.field q
  have : CharP (𝓞 𝔽 ⧸ q) P := by
    refine (CharP.charP_iff_prime_eq_zero P.2).mpr ?_
    simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hP
  let : Algebra (ZMod P) (𝓞 𝔽 ⧸ q) := ZMod.algebra _ _
  have : Module.Finite (ZMod P) (𝓞 𝔽 ⧸ q) := Module.Finite.of_finite
  have hf : Module.finrank (ZMod P) (𝓞 𝔽 ⧸ q) = q.inertiaDeg ℤ := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod P) (V := 𝓞 𝔽 ⧸ q)
    have h2 := Ideal.pow_inertiaDeg (P : ℕ) q
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, h1, Nat.card_zmod] at h2
    exact Nat.pow_right_injective P.2.two_le h2.symm
  let ψ : (𝓞 𝔽 ⧸ q →ₐ[ZMod P] AlgClosZMod P) → (𝓞 𝔽 →+* AlgClosZMod P) := fun φ =>
    (φ : 𝓞 𝔽 ⧸ q →+* AlgClosZMod P).comp (Ideal.Quotient.mk q)
  have hkerAux : ∀ φ, RingHom.ker (ψ φ) = q := by
    intro φ
    rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot (φ : 𝓞 𝔽 ⧸ q →+* AlgClosZMod P)).mp
        (RingHom.injective _),
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hψ : Function.Injective ψ := by
    intro φ₁ φ₂ h
    refine AlgHom.coe_ringHom_injective (RingHom.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun h y
  have hlift : ∀ φ, ∃ τ : 𝓞 𝔽 →+* WittField P, Pair.rkBd ⟨P, τ⟩ = ψ φ := fun φ =>
    lift 𝔽 P (ψ φ) (by rw [hkerAux]; exact hsq)
  choose t ht using hlift
  have hInjectiveEq_9 : Function.Injective t := fun φ₁ φ₂ h => hψ (by rw [← ht, ← ht, h])
  refine ⟨Finset.univ.image t, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hInjectiveEq_9, Finset.card_univ, AlgHom.card, hf]
  · intro τ hτ
    obtain ⟨φ, -, rfl⟩ := Finset.mem_image.mp hτ
    rw [ht, hkerAux]
/-- 用外延性验证所需的s存在。 -/
theorem isDedekindDomainLeCard (lift : NumberFieldPrimesCond_3) (P : Nat.Primes) :
    ∃ s : Finset (𝓞 𝔽 →+* WittField P),
      ∑ q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽),
        (if q.ramificationIdx ℤ = 1 then q.inertiaDeg ℤ else 0) ≤ s.card := by
  classical
  let S := (IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽)).filter
    (fun q => q.ramificationIdx ℤ = 1)
  have key : ∀ q ∈ S, ∃ s : Finset (𝓞 𝔽 →+* WittField P),
      s.card = q.inertiaDeg ℤ ∧ ∀ τ ∈ s, RingHom.ker (Pair.rkBd ⟨P, τ⟩) = q := fun q hq =>
    cardEqInertiaDeg lift P (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  choose F hF using key
  refine ⟨S.attach.biUnion fun q => F q.1 q.2, ?_⟩
  rw [Finset.card_biUnion, ← Finset.sum_filter, ← Finset.sum_attach S]
  · exact le_of_eq (Finset.sum_congr rfl fun q _ => (hF q.1 q.2).1.symm)
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun τ h1 h2 => hab (Subtype.ext ?_)
    rw [← (hF a.1 a.2).2 τ h1, (hF b.1 b.2).2 τ h2]
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 逐步推得所需的s存在。 -/
theorem finrankLeCard_6 (lift : NumberFieldPrimesCond_3) (P : Nat.Primes) :
    ∃ s : Finset (𝓞 𝔽 →+* WittField P), finrank ℚ 𝔽 ≤ s.card + 2 * padicValInt P (discr 𝔽) := by
  classical
  obtain ⟨s, hs⟩ := isDedekindDomainLeCard (𝔽 := 𝔽) lift P
  refine ⟨s, ?_⟩
  have hr := isDedekindDomainLePadicValInt (𝔽 := 𝔽) P
  set p : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hp
  have hprime : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
  have hp0 : p ≠ ⊥ := by
    rw [hp, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast P.2.ne_zero
  have : p.IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).2 hprime
  have : p.IsMaximal := this.isMaximal hp0
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 𝔽)
  rw [RingOfIntegers.rank] at hsum
  rw [← hsum]
  have hsub : ∑ q : p.primesOver (𝓞 𝔽), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ =
      ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.ramificationIdx ℤ * q.inertiaDeg ℤ := by
    rw [Finset.sum_subtype (IsDedekindDomain.primesOverFinset p (𝓞 𝔽))
      (fun q => IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽))]
  rw [hsub]
  calc ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.ramificationIdx ℤ * q.inertiaDeg ℤ
      ≤ ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽),
          ((if q.ramificationIdx ℤ = 1 then q.inertiaDeg ℤ else 0) +
            (if q.ramificationIdx ℤ = 1 then 0 else q.ramificationIdx ℤ * q.inertiaDeg ℤ)) := by
        refine Finset.sum_le_sum fun q _ => ?_
        split_ifs with h
        · simp [h]
        · simp
    _ = _ := Finset.sum_add_distrib
    _ ≤ s.card + 2 * padicValInt P (discr 𝔽) := Nat.add_le_add hs hr
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
/-- 由prime推出SubCondCond_2。 -/
theorem primeLift : SubCondCond_2 := fun prime lift _ _ _ =>
  ⟨fun P s => cardLeFinrank_6 P s, fun P => finrankLeCard_6 lift P,
    fun P a s ha hs => cardLePadicValInt prime P a s ha hs⟩
end Arithmetic.AllDegreesForm
end
end

/- P.M06613 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
/-- 用外延性验证秩恒等式。 -/
private theorem keySumConstEq_2 {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (U : A.M.Sub Unit) :
    FMS.rank (E.ext Unit U) = FMS.rank U := by
  have key := E.st.logAbs (E.ext Unit U)
  rw [E.zEqW, FMS.smsEqSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm
/-- 用外延性验证NumberFieldBasisCond。 -/
theorem powerAct : NumberFieldBasisCond := by
  intro power act A 𝔽 _ _ ω E unifEqRoot scalar powerAct_4 heightAux_8 powerAct_3
  have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  choose T' hT' using fun ℓ : Nat.Primes => power (A.pl ℓ).T (Fin (finrank ℚ 𝔽))
  let h : ∀ ℓ, ClosedSubMatrixActData (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) := fun ℓ => (hT' ℓ).some
  choose a ha using fun ℓ => act (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) (h ℓ) (A.localAct ℓ)
  have hEqAux_11 : ∀ U, FMS.rank (E.ext Unit U) = FMS.rank U := keySumConstEq_2 E
  refine ⟨{ toGsGeo := E.B
            pl := fun ℓ => GeoPlace.placeAux_4 (T' ℓ) E.B.mass (E.subAux_84 ℓ (h ℓ) Unit)
              (fun S => (E.keyCardEq ℓ (h ℓ) S).1)
                  (fun S => (E.keyCardEq ℓ (h ℓ) S).2.trans (FMS.subCardEq S).symm)
            B_pl_eq_univ := fun _ => rfl
            map_smul_eq_scale_padicValInt := fun ℓ => (h ℓ).sgProd (A.sgProd ℓ)
            realize := fun ℓ ι _ => E.subAux_84 ℓ (h ℓ) ι
            realize_eq_pl := fun _ _ => rfl
            isPurerank := fun ℓ _ _ S => E.keyCardEq ℓ (h ℓ) S
            realize_directSum := fun ℓ _ _ _ _ S S' => E.directSumSubmsEq_10 ℓ (h ℓ) S S'
            realize_inf_comap := fun ℓ _ _ _ _ t S S' => E.comapSubmEq_26 ℓ (h ℓ) t S S'
            localAct := a
            localAct_realize := fun ℓ g ι _ S => E.appEqAct ℓ (h ℓ) (a ℓ) (ha ℓ) g ι S
            op := fun ℓ _ _ _ _ t X => (h ℓ).subAux_88 ω t X
            matrixAux_101 := fun ℓ _ _ _ _ t X => (h ℓ).matrixFinrankEq ω t X
            op_mul := fun ℓ _ _ _ _ _ _ t s X => (h ℓ).mulEq_248 ω t s X
            op_sup := fun ℓ _ _ _ _ t X X' => (h ℓ).mapSupSubmSystemEq ω t X X'
            op_add := fun ℓ _ _ _ _ t t' X => (h ℓ).addBound_109 ω t t' X
            matrixSub_2 := fun ℓ _ _ _ _ t S => E.grpOverLeIffLeLe ℓ (h ℓ) t S
            hADistinct := fun ℓ b S hb => E.relEqENNReal_15 ℓ (h ℓ) scalar b S hb
            red := fun π ι _ => ⟨fun S => E.polyE π S, fun _ _ hS =>
              SMS.Sub.monoE _ ((A.red π.1).monotone (OrderHomClass.mono (E.st.e ι) hS))⟩
            rank_red := fun π ι _ S => powerAct_4 π ι S
            red_act := fun π g ι _ S => (heightAux_8 π).1 g ι S
            red_directSum := fun π ι κ _ _ S S' => (heightAux_8 π).2.1 ι κ S S'
            pairMatrix := fun π ι κ _ _ t S => (heightAux_8 π).2.2.1 ι κ t S
            polyIdBd := fun P s ι κ _ _ t S =>
              (powerAct_3 P s ι κ t S).trans_eq (E.finrankEq_15 P (h P) t S).symm
            ext := E.ext Unit
            hEqAux_11 := hEqAux_11
            ext_top := CRL.aEqTop (((hEqAux_11 ⊤).trans A.mass).trans E.B.mass.symm).ge
            hMap_44 := fun U hU => unifEqRoot.2.1 Unit U hU
            hRedEq := fun π U => (heightAux_8 π).2.2.2 U },
    ⟨{ toNumberFieldBasisFinrankActData_2 := ⟨E.b, E.b_eq, E.st, E.act, unifEqRoot.1, E.zEqW Unit,
          fun ℓ _ _ _ _ t S => E.finrankEq_15 ℓ (h ℓ) t S⟩
       pow := h
       hGrpOverEq_5 := fun ℓ _ _ S => E.grpOverEq_10 ℓ (h ℓ) S
       e_op := fun ℓ _ _ _ _ t X => OrderIso.apply_symm_apply _ _ }⟩⟩
end Arithmetic.AllDegreesForm
end
end

/- P.M95654 -/
/- 比较域次数、理想与饱和格的界。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNReal
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F} {e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F)}
/-- 由多项式不等式推出乘积的上界。 -/
private theorem mulLeLog_12 (m n : ℕ) (hn : 0 < n) :
    lamBinEnt (m * (2 * n)) ≤ 2 * n * (lamBinEnt m + m * (1 + Real.log n)) := by
  unfold lamBinEnt
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have diffExp : Real.log (2 * ((m * (2 * n) : ℕ) : ℝ)) = Real.log 2 + Real.log (2 * m) + Real.log n := by
    push_cast
    rw [show (2 : ℝ) * (m * (2 * n)) = 2 * (2 * m) * n by ring, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  rw [diffExp]
  have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  have hmn : (0 : ℝ) ≤ m * n := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 hmn]
/-- 改写后证明matrixAux_198的上界。 -/
private theorem natAbsLeExp_2 (he : ReprExpCond e) {ι κ : Type}
    (t : Matrix κ ι (𝓞 F)) {c : ℝ} (ht : ∀ k i, localHeight (t k i) ≤ c) (k : κ × ComputableIrr F) (i : ι × ComputableIrr F) :
    (matrixAux_198 e t k i).natAbs ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
  have hh : house ((t k.1 i.1 : 𝓞 F) : F) ≤ Real.exp (localHeight (t k.1 i.1)) := by
    rw [localHeight, Real.exp_log (by positivity)]
    exact le_max_right _ _
  have h := (matrixExp e he t k i).trans
    (mul_le_mul_of_nonneg_left (hh.trans (Real.exp_le_exp.2 (ht k.1 i.1))) (Real.exp_pos _).le)
  rw [← Real.exp_add, add_comm (8 * _)] at h
  have h' : ((matrixAux_198 e t k i).natAbs : ℝ) ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h.trans (Nat.le_ceil _)
  exact_mod_cast h'
/-- 由线性关系推出对数的上界。 -/
private theorem logBd106 {x : ℝ} (hx : 0 ≤ x) : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ x + Real.log 2 := by
  have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (by linarith)
  have hle : (⌈Real.exp x⌉₊ : ℝ) ≤ 2 * Real.exp x := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans h1)
    linarith
  calc Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ Real.log (2 * Real.exp x) := Real.log_le_log hpos hle
    _ = x + Real.log 2 := by rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne', Real.log_exp, add_comm]
/-- 清分母后证明MatrixSubCond_2。 -/
theorem finrankFinrankPos_15 (d : ArakDeg A) (rkEqSm : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (he : ReprExpCond e) :
    MatrixSubCond_2 (degFinrank rkEqSm.toNumberFieldBasisFinrankActData_2 e d he) := by
  intro ι κ _ _ t S c s hS hc ht
  set parAux_2 := rkEqSm.toNumberFieldBasisFinrankActData_2
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD' : (finrank ℚ F : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  set Y := subAux_51 parAux_2 e S
  have hY : A.StepGen Y := wordAux_2 parAux_2 e hS
  have hsum := d.summable (matrixAux_198 e t) Y hY
  have hidx : ∀ ℓ, A.localReal ℓ (matrixAux_198 e t) Y = 2 * ((finrank ℚ F : ℝ≥0∞) * B.relGrpOver_4 ℓ t S) := fun ℓ => by
    rw [matrixEqMul_32, primesMatrix_4 rkEqSm]
  have hfin : ∀ ℓ, B.relGrpOver_4 ℓ t S ≠ ∞ := fun ℓ htop => AGG.matNe ℓ hsum (by
    rw [hidx, htop, ENNReal.mul_top hD', ENNReal.mul_top two_ne_zero])
  refine ⟨hfin, ?_⟩
  have hRealEqTrue : ∀ ℓ, A.localDefect ℓ (matrixAux_198 e t) Y = 2 * finrank ℚ F * (B.relGrpOver_4 ℓ t S).toReal := fun ℓ => by
    rw [AGG.toRealE, hidx, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
      mul_assoc]
  have hs : ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (matrixAux_198 e t) Y ≤ A.globalDefect (matrixAux_198 e t) Y :=
    (AGG.summGtLog hsum).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs' : ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (matrixAux_198 e t) Y =
      2 * finrank ℚ F * ∑ ℓ ∈ s, Real.log ℓ * (B.relGrpOver_4 ℓ t S).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [hRealEqTrue]
    ring
  set x : ℝ := c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2
  have hx : 0 ≤ x := by positivity
  have hq : ⌈Real.exp x⌉₊ ≠ 0 := (Nat.ceil_pos.2 (Real.exp_pos x)).ne'
  have hvol := MatCalculus.intLeEvalNe d hY hq (natAbsLeExp_2 he t ht)
  rw [ArakDeg.intDefect, ← submSystemEqMatrix parAux_2 e t S, ← subEqEvalDistinct parAux_2 e t S, finrankEq_10] at hvol
  have diffExp := logBd106 hx
  have hl : Real.log 2 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 := by
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
    have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_natCast_nonneg _
    nlinarith
  have logAux_150 : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ c + logFinrank_6 F := by
    unfold logFinrank_6
    linarith
  have hlg := FMS.valNonneg5 (S.map (mvPolyFractionRing t) : B.M.Sub κ)
  have hprodA := mul_le_mul_of_nonneg_left logAux_150 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ F) hlg)
  have hcard : Fintype.card (ι × ComputableIrr F) + Fintype.card (κ × ComputableIrr F) =
      (Fintype.card ι + Fintype.card κ) * (2 * finrank ℚ F) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  have hmgCore := mulLeLog_12 (Fintype.card ι + Fintype.card κ) (finrank ℚ F) Module.finrank_pos
  rw [← hcard] at hmgCore
  push_cast at hmgCore
  simp only [degFinrankEqDeg]
  set D : ℝ := (finrank ℚ F : ℝ)
  set σ := ∑ ℓ ∈ s, Real.log ℓ * (B.relGrpOver_4 ℓ t S).toReal
  set R := FMS.rank (S.map (mvPolyFractionRing t) : B.M.Sub κ) * (c + logFinrank_6 F) +
      2 * (lamBinEnt (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))
  have key : 2 * D * (d.deg Y / (2 * D) - d.deg (subAux_51 parAux_2 e (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) ⊥)) / (2 * D) -
      d.deg (subAux_51 parAux_2 e (S.map (mvPolyFractionRing t))) / (2 * D) + σ) ≤ 2 * D * R := by
    have e1 : 2 * D * (d.deg Y / (2 * D) - d.deg (subAux_51 parAux_2 e (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) ⊥)) / (2 * D) -
        d.deg (subAux_51 parAux_2 e (S.map (mvPolyFractionRing t))) / (2 * D) + σ) = d.deg Y -
        d.deg (subAux_51 parAux_2 e (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) ⊥)) -
        d.deg (subAux_51 parAux_2 e (S.map (mvPolyFractionRing t))) + 2 * D * σ := by
      field_simp
    rw [e1]
    have eRCore : 2 * D * R = 2 * D * FMS.rank (S.map (mvPolyFractionRing t) : B.M.Sub κ) * (c + logFinrank_6 F) +
        2 * (2 * D * (lamBinEnt (Fintype.card ι + Fintype.card κ) +
          (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))) := by
      ring
    rw [eRCore]
    linarith
  exact le_of_mul_le_mul_left key (by positivity)
end BasisENNReal
end Arithmetic.AllDegreesForm
end
end

/- P.M37887 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
namespace Arithmetic.AllDegreesForm
open InnerProductSpace Module Submodule
/-- 用反证法证明该结论。 -/
theorem upperLower : ClosedCondSubCondCond := by
  intro mulLeCast upper lower _ E _ _ n b ρ ρ' hb hminAux hSpanGtWithLp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨b, rfl, fun j => j.elim0, fun _ i => i.elim0⟩
  obtain ⟨b₁, hb₁, hspanA, hLogLeZ_2⟩ := mulLeCast E n b hb
  have hSpanEq_4 : span ℝ (Set.range b₁) = span ℝ (Set.range b) := by
    rw [← span_span_of_tower ℤ ℝ (Set.range b₁), hspanA, span_span_of_tower]
  have hupAux : ∀ k, ‖gramSchmidt ℝ b₁ k‖ ≤ n * ρ' :=
    upper E n b₁ ρ' hb₁ hLogLeZ_2 fun y hy hy0 hy' => hSpanGtWithLp y (hSpanEq_4 ▸ hy) hy0 (hspanA ▸ hy')
  set Λ := Real.exp (Real.log n * (1 + Real.log n / 2))
  have hLtOfLtOfLeEq_4 : 0 < Λ := Real.exp_pos _
  have h0 := gramSchmidt_def'' ℝ b₁ ⟨0, hn⟩
  rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi))
      (Nat.not_lt_zero _), add_zero] at h0
  have h1 : 1 ≤ ρ * ‖gramSchmidt ℝ b₁ ⟨0, hn⟩‖ := by
    rw [← h0]
    exact hminAux _ (hspanA ▸ subset_span ⟨⟨0, hn⟩, rfl⟩) (hb₁.ne_zero _)
  have hρ : 0 < ρ := by
    by_contra h
    nlinarith [norm_nonneg (gramSchmidt ℝ b₁ ⟨0, hn⟩)]
  have hlowAux : ∀ k, 1 / (ρ * Λ) ≤ ‖gramSchmidt ℝ b₁ k‖ := by
    intro k
    have h2 := lower E n b₁ hb₁ hLogLeZ_2 ⟨0, hn⟩ k (Fin.le_def.2 (Nat.zero_le _))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hρ.le]
  obtain ⟨U, hU, mulLeAdd, hcoord⟩ := clogBound b₁ (by positivity) hupAux hlowAux
  set L := span ℤ (Set.range b₁)
  have hZImpl : LinearIndependent ℤ b₁ := hb₁.restrict_scalars' ℤ
  obtain ⟨ω, hω⟩ := sumEq_54 L.subtype.toAddMonoidHom Subtype.val_injective
    (Basis.span hZImpl) b₁ hb₁ (by congr 2; funext i; exact (Basis.coe_span_apply hZImpl i).symm) U hU
  have hrows : (fun i => ∑ j, (U i j : ℝ) • b₁ j) = L.subtype ∘ ω := funext fun i => (hω i).symm
  refine ⟨fun i => ∑ j, (U i j : ℝ) • b₁ j, ?_, fun j => ?_, fun c i => ?_⟩
  · rw [hrows, Set.range_comp, ← map_span, ω.span_eq, map_subtype_top, hspanA]
  · calc ‖∑ k, (U j k : ℝ) • b₁ k‖ ≤ n * (n : ℝ) ^ Nat.clog 2 n * (n * ρ') := mulLeAdd j
      _ = (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ' := by ring
  · calc |c i| ≤ n * (n : ℝ) ^ Nat.clog 2 n * ‖∑ k, c k • ∑ j,
          (U k j : ℝ) • b₁ j‖ / (1 / (ρ * Λ)) := hcoord c i
      _ = (n : ℝ) ^ (Nat.clog 2 n + 1) * Λ * ρ * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ := by
        field_simp
        ring
end Arithmetic.AllDegreesForm
section
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
variable {F : Type} [Field F] [NumberField F]
/-- 用反证法证明该结论。 -/
theorem resolveLeftMapZero {J : FractionalIdeal (𝓞 F)⁰ F} {x : mixedSpace F} {ε : ℝ}
    (hε : 0 < ε)
    (hD : √|(discr F : ℝ)| ≤ (6 / ε) ^ finrank ℚ F) (hx : x ∉ mixedSpaceAux J ε) :
        InfinitePlaceDiscrCond x ε J := by
  intro a ha b hb hab
  by_cases ha0 : a = 0
  · subst ha0
    have hb0Aux : b ≠ 0 := hab.resolve_left (by simp)
    obtain ⟨w, hw⟩ := fractionalIdealLeFinrank hb hb0Aux
    refine ⟨w, ?_⟩
    simp only [map_zero, mul_zero, add_zero, normAtPlace_apply]
    calc √|(discr F : ℝ)| * ((FractionalIdeal.absNorm J : ℚ) : ℝ) ≤
          (6 / ε) ^ finrank ℚ F * w b ^ finrank ℚ F :=
          mul_le_mul hD hw (by exact_mod_cast FractionalIdeal.absNorm_nonneg J) (by positivity)
      _ = (6 * (w b / ε)) ^ finrank ℚ F := by rw [← mul_pow]; ring_nf
      _ ≤ (6 * max 0 (w b / ε)) ^ finrank ℚ F := by gcongr; exact le_max_right _ _
  · by_contra h
    push Not at h
    exact hx ⟨a, ha, ha0, b, hb, h⟩
/-- 用反证法证明该结论。 -/
theorem hIDiscr : NumberFieldFractionalIdealCond_4 := by
  intro F _ _ I I' hI hI'
  obtain ⟨ε₁, hε₁, h₁⟩ := volumeBound_3 hI
  obtain ⟨ε₂, hε₂, h₂⟩ := volumeBound_3 hI'
  set s := √|(discr F : ℝ)|
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  set ε := min ε₁ (min ε₂ (6 / (s + 1)))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (by positivity))
  have hD : s ≤ (6 / ε) ^ finrank ℚ F := by
    have h6Aux : s + 1 ≤ 6 / ε := by
      rw [le_div_iff₀ hε]
      calc (s + 1) * ε ≤ (s + 1) * (6 / (s + 1)) := by
            gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ = 6 := by field_simp
    calc s ≤ 6 / ε := by linarith
      _ ≤ (6 / ε) ^ finrank ℚ F := le_self_pow₀ (by linarith) finrank_pos.ne'
  set D := fundamentalDomain (latticeBasis F)
  have hA := h₁ ε hε (min_le_left _ _)
  have hB := h₂ ε hε ((min_le_right _ _).trans (min_le_left _ _))
  have hlt : volume ((mixedSpaceAux I ε ∪ mixedSpaceAux I' ε) ∩ D) < volume D := by
    have hle : volume ((mixedSpaceAux I ε ∪ mixedSpaceAux I' ε) ∩ D) ≤
        volume (mixedSpaceAux I ε ∩ D) + volume (mixedSpaceAux I' ε ∩ D) := by
      rw [Set.union_inter_distrib_right]; exact measure_union_le _ _
    refine hle.trans_lt ?_
    have hDt : volume D ≠ ⊤ := (fundamentalDomain_isBounded (latticeBasis F)).measure_lt_top.ne
    have hA' : volume (mixedSpaceAux I ε ∩ D) ≠ ⊤ :=
        ne_top_of_le_ne_top hDt (measure_mono Set.inter_subset_right)
    have hB' : volume (mixedSpaceAux I' ε ∩ D) ≠ ⊤ :=
        ne_top_of_le_ne_top hDt (measure_mono Set.inter_subset_right)
    rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.2 ⟨hA', hB'⟩) hDt,
        ENNReal.toReal_add hA' hB']
    rw [← ENNReal.toReal_lt_toReal (by finiteness) hDt, ENNReal.toReal_mul] at hA hB
    norm_num at hA hB
    linarith
  obtain ⟨x, hxD, hx⟩ : ∃ x ∈ D, x ∉ mixedSpaceAux I ε ∪ mixedSpaceAux I' ε := by
    by_contra h
    push Not at h
    exact (lt_irrefl _) (hlt.trans_le (measure_mono fun y hy => ⟨h y hy, hy⟩))
  rw [Set.mem_union, not_or] at hx
  exact ⟨x, ε, hε, resolveLeftMapZero hε hD hx.1,
      resolveLeftMapZero hε hD hx.2⟩
end Arithmetic.AllDegreesForm
end
namespace Arithmetic.AllDegreesForm
/-- 由h.primesMatrix推出该结论。 -/
theorem primesMatrix_5 : NumberFieldBasisCond_8 := fun _ _ _ _ _ _ h =>
  ⟨fun ℓ _ _ _ _ t X Y => h.primesMatrix ℓ t X Y, fun ℓ _ _ _ t t' S n httAux hn =>
      h.primesMatrix_3 ℓ t t' S n httAux hn,
    fun ℓ y hy => h.primesMatrixCond ℓ y hy⟩
end Arithmetic.AllDegreesForm
noncomputable section
namespace Arithmetic.AllDegreesForm
/-- 由he推出该结论。 -/
theorem degFinrank_2 : NumberFieldBasisCond_3 := fun _A d _F _ _ _ω e _B he scale =>
  ⟨BasisENNReal.degFinrank scale.toNumberFieldBasisFinrankActData_2 e d he,
      BasisENNReal.finrankFinrankPos_15 d scale he⟩
end Arithmetic.AllDegreesForm
end
end

/- P.M34501 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
namespace Arithmetic.AllDegreesForm
/-- 由wideReduced推出该结论。 -/
theorem wideReducedHIDiscr : NumberFieldBasisCond_7 :=
  wideReduced hIDiscr
    (upperLower succNormBound isLtLeDef logGramSchmidt clogLePowClog)
/-- 由frobBasis推出NumberFieldCond_23。 -/
theorem basisFinrankCharPrime : NumberFieldCond_23 :=
  frobBasis wideReducedHIDiscr closedClosed cardCardNeZero basisCond basisFinrank_3
      normNormNeZeroIff arithAllDegreesForm_13
    submSystem_10 charPrime normNatAbs hprimePrime polynomialEqAct primeMatrix powerAct
        primesMatrix_5 degFinrank_2
end Arithmetic.AllDegreesForm
end

/- P.M98521 -/
/- 比较深度参数和对数尺度，给出例外素数个数的上界。 -/
section
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo APF.PPM
open Arithmetic.Reg (srA sumEv srMem erA val5 iffIffSr xLeSr)
open Arithmetic.E.DnsEstimates (Coeff2)
namespace ArithCond_72
/-- 由线性关系推出对数的上界。 -/
theorem depthLeMin {J t : ℝ} {n k : ℕ} (hJA : 1 ≤ J) (hk : k ≤ n)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
    5 * (2 * Real.log J + 4) ^ k ≤ √t :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Real.log_nonneg hJA]) hk)
      (by norm_num)).trans h
/-- 由多项式不等式推出大小关系。 -/
theorem tBd3 {t : ℝ} (ht : 1 ≤ t) : √t ≤ t := by
  have h1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  nlinarith [Real.mul_self_sqrt (show 0 ≤ t by linarith)]
/-- 由线性关系推出乘积的上界。 -/
theorem numNonneg {t X : ℝ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) : (5 * X - 4) * ar22 t ≤ t⁻¹ ^ 5 := by
  have hs : 0 < √t := Real.sqrt_pos.2 (by linarith)
  have e : (5 * X - 4) * ar22 t = (5 * X - 4) / √t * t⁻¹ ^ 5 := by unfold ar22; ring
  rw [e]
  exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) hs.le)
/-- 由线性关系推出幂的上界。 -/
theorem exceptionalLeHt {t X l : ℝ} {b : ℕ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) (hl : 0 ≤ l) (hl' : l ≤ t ^ b)
    (hb : 1 ≤ b) : (2 * X - 1) * l ^ 256 ≤ t ^ (b * 530) := by
  have h1 : 2 * X - 1 ≤ t := by linarith [tBd3 ht]
  calc (2 * X - 1) * l ^ 256 ≤ t * (t ^ b) ^ 256 :=
        mul_le_mul h1 (pow_le_pow_left₀ hl hl' 256) (by positivity) (by linarith)
    _ = t ^ (b * 256 + 1) := by rw [← pow_mul, pow_succ]; ring
    _ ≤ t ^ (b * 530) := pow_le_pow_right₀ ht (by omega)
end ArithCond_72
open ArithCond_72 in
/-- 由多项式不等式推出Reg.resLog。 -/
theorem resPrimes (sizes : SrAr9) {A : AGG} (d : ArakDeg A) (h : d.NumMap 2000)
    (n : ℕ) (J t : ℝ)
    {Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ExpSr (p := p) (A.res p) n η Λ → Prop}
    (matNeZero : ∀ (p : Nat.Primes) (η : ℝ) (Λ : Finset ℝ), 0 < η → η < 1 / 4 →
        (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ (p : ℕ)) →
      (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l') → 7 ≤ (p : ℕ) →
      ∃ 𝒥 : ExpSr (p := p) (A.res p) n η Λ, (𝒥.SmMod2 ∧ Q p n η Λ 𝒥) ∧ ∀ l : Λ, ∃ S :
          DenseD (p := p) (A.res p) n l η,
        DnsEstimates.Coeff2 S ∧ ∀ (j : Fin n) E, LocU E →
          𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
              S.evalEqZero2 (S.T.G (j + 1) E))
    (hn : 0 < n) (hT : 10 ^ 6 * ((ExpBd 2000 n : ℝ) + 1) ^ 3 ≤ t) (hJA : t ^ (max5 n * 530) ≤ J)
    (hDepPos_3 : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
        Reg.resLog d Q n 10 2 (max5 n) (max5 n * 530) J t := by
  have hb : 1 ≤ max5 n ∧ (12 * 6 + 12) * (n + 1) + 9 ≤ max5 n - 1 ∧
      ExpBd.max18 2000 n + 4 ≤ max5 n - 1 ∧ 10 * ((n + 4) * 10 + 21) ≤ max5 n * 530 := by
    unfold max5; omega
  have m₁ : n ≤ ExpBd 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ ExpBd 2000 n := le_max_right _ _
  have m₃ : 10 ≤ ExpBd 2000 n := le_trans (le_max_right n 10) (le_max_left _ _)
  let K : srA.{0} := ⟨ExpBd 2000 n, max5 n - 1, 530, t, hb.2.2.1, le_rfl⟩
  have : Reg.Bd (n : ℝ) := ⟨Nat.cast_le.2 m₁⟩
  have : Reg.Bd ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 m₃⟩
  have : Reg.Bd (2000 : ℝ) := ⟨by exact_mod_cast m₂⟩
  have all := iffIffSr.1 ((Arithmetic.Reg.mulLePow2 n (C₀ := 10) (by omega)).and
      (Arithmetic.Reg.lamBd2.and
    (Arithmetic.Reg.lamBd 2 1 (xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)))))
  have idealLeOne : (7 : ℝ) ≤ t := (xLeSr (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have hPowLeJ_7 : (7 : ℝ) ≤ J :=
    idealLeOne.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans hJA)
  have diffExp : Real.log J ≤ t := by
    have := depthLeMin (k := 1) (by linarith) hn hDepPos_3
    linarith [tBd3 (show 1 ≤ t by linarith), Real.log_nonneg (show 1 ≤ J by linarith)]
  have ok : ∀ l : ℝ, t ^ max5 n / 2 ≤ l → l ≤ t ^ max5 n → srA.SrLam ⟨J, l⟩ :=
      fun l hl hl' => by
    have hpowA : t ^ (max5 n - 1) ≤ l :=
      calc t ^ (max5 n - 1) = t ^ (max5 n - 1) * 2 / 2 := by ring
        _ ≤ t ^ (max5 n - 1) * t / 2 := by gcongr; linarith
        _ = t ^ max5 n / 2 := by rw [← pow_succ, Nat.sub_add_cancel hb.1]
        _ ≤ l := hl
    refine ⟨hT, hpowA, ?_, diffExp⟩
    calc l ^ 530 ≤ (t ^ max5 n) ^ 530 :=
          pow_le_pow_left₀ (le_trans (by positivity) hpowA) hl' 530
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  have e_t : ∀ s : Sc, sumEv s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have existsCongr : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    matNeZero p _ Λ hη existsCongr (fun l hl => by
      obtain ⟨-, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hPowLeJ_7.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' htLeRk => ?_⟩
  have hok := ok l (hΛ l l.2).1 (hΛ l l.2).2
  obtain ⟨⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logSubIff ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (max5 n * 530 : ℕ) := by
      exact_mod_cast hb.2.2.2
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  have hj : (j : ℕ) + 1 ≤ n := j.2
  have hdj := depthLeMin (k := (j : ℕ) + 1) (by linarith) hj hDepPos_3
  have adm : DnsEstimates.NatAbsMin n 6 (⟨J, l⟩ : Sc) := ⟨hn, by norm_num, hb.2.1, hok⟩
  obtain ⟨y, hy, hl⟩ := sizes (_K := K) (d := d) (C := 2000) (s := ⟨J, l⟩)
      (fun p => S p.1 p.2.1 p.2.2 l) h adm
    (fun p => hL p.1 p.2.1 p.2.2 l) hDepPos_3 ((j : ℕ) + 1) hj z hz₀ hz' L htLeRk
  have hErrBd := numNonneg (show 1 ≤ t by linarith) hdj
  obtain ⟨suppLeLog, hUnivGtGood, hgood⟩ := hl.mono (ratMono_2 := erA ⟨J, l⟩ 5) (e' := erA ⟨J, l⟩ 5) hErrBd hErrBd
  refine ⟨y, suppLeLog, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, hUnivGtGood, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 := exceptionalLeHt (b := max5 n) (show 1 ≤ t by linarith) hdj
        (by linarith [k₁.trans k₂])
      (hΛ l l.2).2 hb.1
    simp only [Arithmetic.Reg.val5, Arithmetic.Reg.srMem, e_t]
    push_cast at h1 ⊢
    linarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDependsOnEq : DependsOn (fun ω => E ω ≠ sm2 _ L ω) (I : Set MAI) := fun ω ω' hω => by
      simp only [sm2, dependsIffInr.2 hI hω, dependsIffInr.2 hI' hω]
    have := hgood ⟨p, h₁, h₂⟩ hp E ⟨hE, (smUnivEq hDependsOnEq).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Arithmetic.Reg.erA, e_t]; linarith)
end Arithmetic.E.WidthExpThry
end
end
namespace Arithmetic.E.WidthExpThry
open Arithmetic.E.DnsEstimates
end Arithmetic.E.WidthExpThry
end

/- P.M67430 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace SupportMonomialScalarColumnImage
/-- 由integral_nonneg推出A.B.scalarIm非负。 -/
theorem scalarNonneg (A : SmMask) (ℓ : Nat.Primes) (y z : A.M.F) : 0 ≤ A.B.scalarIm ℓ y z :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg
/-- 化简后证明Summable。 -/
theorem summGtLog2 (eq : PrimesSupportMonomialCond_3) (fin : SupportMonomialSummableCond) {A : SmMask} {y z : A.M.F} {R : ℕ} (xEqZero : A.IsFinGenerated y)
    (sr8 : A.IsFinGenerated z) (hy : BinFm.IntStep y R) (hz : BinFm.IntStep z R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.scalarIm ℓ y z := by
  simp only [eq A _ y z R hy hz, Finset.mul_sum]
  exact summable_sum fun i _ => (fin A y z R i xEqZero sr8 hy hz).2
/-- 由stepEqIoc推出积分恒等式。 -/
theorem stepEqIoc_3 {A : SmMask} {y : A.M.F} {R : ℝ} (hy : StepLog y 1 R) {r : ℕ} (hr : R ≤ r) :
    ∫ a, A.idlEqP (y.step a) = 1 * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, A.idlEqP (y.step (i * 1)) :=
  StepLog.stepEqIoc one_pos hy A.idlEqP A.degEqZero A.degEqZero2 (by rwa [mul_one])
/-- 由线性关系推出对数的上界。 -/
theorem primesLeLog (merge : ConvIndex.SubPrimesCond) (sup : SummableNeTopOfTsumNeTop.SubCond_5) {A : SmMask} {y z : A.M.F} {R : ℕ}
    (hR : 1 ≤ R) (xEqZero : A.IsFinGenerated y) (sr8 : A.IsFinGenerated z) (hy : BinFm.IntStep y R) (hz : BinFm.IntStep z R) :
    ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.scalarIm ℓ y z ≤
      A.D y + A.D z - A.D ((APF.RMA.box (y) (z))) + 96 * R * Real.log (2 * R) := by
  have my : StepLog y 1 R := suppMonomialIff.2 hy
  have idealMvPolynomial : StepLog z 1 R := suppMonomialIff.2 hz
  have h := merge A one_pos (by exact_mod_cast hR) xEqZero sr8 my idealMvPolynomial A.idlEqP A.degEqZero (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => sup A S S' hS hS'
  have hfl : ⌊(R : ℝ) / 1⌋₊ = R := by rw [div_one, Nat.floor_natCast]
  rw [hfl, Finset.sum_add_distrib, div_one] at h
  have isIntegralZMod := stepEqIoc_3 my (r := R) le_rfl
  have isIntegralAux := stepEqIoc_3 idealMvPolynomial (r := R) le_rfl
  have hBoxEq_4 := stepEqIoc_3 (my.box one_pos idealMvPolynomial) (r := 2 * R) (by push_cast; linarith)
  push_cast at hBoxEq_4
  simp only [SmMask.D, isIntegralZMod, isIntegralAux, hBoxEq_4]
  linarith
end SupportMonomialScalarColumnImage
open SupportMonomialScalarColumnImage in
/-- 由多项式不等式推出该结论。 -/
theorem finSumLeTsum (merge : ConvIndex.SubPrimesCond) (sup : SummableNeTopOfTsumNeTop.SubCond_5) (eq : PrimesSupportMonomialCond_3)
    (fin : SupportMonomialSummableCond) : SupportMonomialScalarColumnImage := by
  intro A y z R hR xEqZero sr8 hy hz
  refine ⟨fun ℓ => scalarNonneg A ℓ y z, fun s => ?_⟩
  have hs := (summGtLog2 eq fin xEqZero sr8 hy hz).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (scalarNonneg A ℓ y z)
  have ht := primesLeLog merge sup hR xEqZero sr8 hy hz
  have diffExp : 0 ≤ (R : ℝ) * Real.log (2 * R) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by have : (1 : ℝ) ≤ R := (by exact_mod_cast hR); linarith))
  simp only [mul_comm (A.B.scalarIm _ y z)]
  nlinarith
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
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

/- P.M92178 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace SupportMonomialDerivationCond
variable (A : SmMask)
/-- 由定义得A.B.derivationAux_8恒等式。 -/
theorem derivationEqStep (y : A.A₀.M.F) (a : ℝ) : (A.B.derivationAux_8 y).step a = A.B.ext (y.step a) := rfl
/-- 用外延性验证A.IsFinGenerated。 -/
theorem derivationAux_23 {y : A.A₀.M.F} (hy : A.A₀.IsFinGenerated y) : A.IsFinGenerated (A.B.derivationAux_8 y) := by
  refine ⟨(hy.1.image A.B.ext).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨y.step a, ⟨a, rfl⟩, rfl⟩
  · rw [derivationEqStep]
    exact A.B.hMap_44 _ (hy.2 a)
/-- 用外延性验证BinFm.IntStep。 -/
theorem derivationAux_60 {y : A.A₀.M.F} {R : ℕ} (h : BinFm.IntStep y R) : BinFm.IntStep (A.B.derivationAux_8 y) R :=
  ⟨fun a => congrArg A.B.ext (h.1 a), (congrArg A.B.ext h.2.1).trans A.B.ext_top,
    (congrArg A.B.ext h.2.2).trans (L2F.bot2 A.B.ext A.B.hEqAux_11)⟩
/-- 化简后证明A.D恒等式。 -/
theorem derivationEq_59 {y : A.A₀.M.F} (hy : A.A₀.IsFinGenerated y) : A.D (A.B.derivationAux_8 y) = A.d₀.D y := by
  simp only [SmMask.D, ArakDeg.D, SmMask.idlEqP, derivationEqStep]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a =>
      A.dg.hDegEq _ (hy.2 a))
end SupportMonomialDerivationCond
/-- 由hy推出该结论。 -/
theorem derivationDerivationEq : SupportMonomialDerivationCond := fun A _ _ hy h =>
  ⟨SupportMonomialDerivationCond.derivationAux_23 A hy, SupportMonomialDerivationCond.derivationAux_60 A h, (SupportMonomialDerivationCond.derivationEq_59 A hy).le⟩
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M25794 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 由多项式不等式推出该结论。 -/
theorem logLogNatCastNonneg (box : LogLog) (evalEqEvalDistinct : ConvIndex.PrimesIntegralEqCond_2) : PrimesIntegralEqCond_4 := by
  intro A q n y z R hn hR xEqZero sr8 hy hz
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hy' : StepLog y 1 R := suppMonomialIff.2 hy
  have hz' : StepLog z 1 R := suppMonomialIff.2 hz
  have col := mul_le_mul_of_nonneg_left (evalEqEvalDistinct A one_pos xEqZero sr8 hy' hz' q n hn) diffExp
  have part := (box A y z R hR xEqZero sr8 hy hz).1.2 {q}
  rw [Finset.sum_singleton] at part
  simp only [mul_add, mul_sub] at col
  simp only [SmMask.logAux_2]
  nlinarith [part, col]
end Arithmetic.AllDegreesForm.ColumnAxioms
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

/- P.M89426 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndex
namespace SupportMonomialSummableCond
variable {A : SmMask}
/-- 改写后证明relGrpOver_6恒等式。 -/
theorem convEq_3 (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) (hz : BinFm.IntStep z R)
    (i : ℤ) : relGrpOver_6 A ℓ y z R i =
      (convA R (fun j : ℤ => y.step (j : ℝ)) (fun j : ℤ => z.step (j : ℝ)) i).index ℓ := by
  have h := (suppMonomialIff.2 hy).stepEqIcc one_pos (suppMonomialIff.2 hz) i
  simp only [mul_one, div_one, Nat.floor_natCast] at h
  rw [relGrpOver_6, InrInlH3.index, PrimesScalarColumnImageCond.convE, PrimesScalarColumnImageCond.convEqIcc, h, NumRk10.conv]
end SupportMonomialSummableCond
open SupportMonomialSummableCond in
/-- 化简后证明该结论。 -/
theorem goodStep (good : ConvIndex.SubValuationCondCond) : SupportMonomialSummableCond := by
  intro A y z R i xEqZero sr8 hy hz
  have hg := SubPrimesCond.convVal good (r := R) (Y := fun j : ℤ => y.step (j : ℝ))
    (Z := fun j : ℤ => z.step (j : ℝ)) (fun _ => ⟨xEqZero.2 _, sr8.2 _⟩) i
  simp only [convEq_3 _ hy hz]
  exact ⟨hg.fin.comapTop, hg.fin.summGtLog4⟩
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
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

/- P.M63459 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
/-- 由matrixBound_52推出PrimesMatrixCond_6。 -/
theorem arithAux_122 : PrimesMatrixCond_6 := fun A q x Θ T => Arithmetic.E.ValMvP.matrixBound_52 (A.natNeEval2 q) x Θ T
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end
