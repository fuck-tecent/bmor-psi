import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ResidueModules2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ResidueModules3
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ResidueModules4
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ResidueModules5

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 在维特向量和模素数幂的模上实现剩余几何，核对纤维与作用的相容性。 逐层提升数域上的相依关系，以坐标和系数的大小控制高度转移的误差。 用矩阵编码坐标间的相依关系，考察代换和偏导数对层级的影响。 -/

/- P.M01397 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)

namespace PrimeSubgroupZModCond_2
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem finsuppEq_41 (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) :
    sumMvPoly g v = Finsupp.linearCombination (WittVectorSubfieldCarrier p) (fun l => mvPolyAux_30 (g.1 (bVec l))) v :=
  (Finsupp.linearCombination_apply _ _).symm

theorem valueEqZero_385 (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) (i : ℕ)
    (h : ∀ l, v l ≠ 0 → g.1 (bVec l) i = 0) : sumMvPoly g v i = 0 := by
  unfold sumMvPoly
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp [mvPolyAux_30, h l (Finsupp.mem_support_iff.1 hl)]

omit [Fact p.Prime] in
theorem valueEqZero_338 {a : VecPow p m} (ha : a ∈ PPM.hyp (1 : stabPow p m) 0) : a 0 = 0 := by
  have hle : PPM.hyp (1 : stabPow p m) 0 ≤ LinearMap.ker (Finsupp.lapply 0) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change (Finsupp.single k (1 : ZMod (p ^ (m + 1)))) 0 = 0
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd h (Set.mem_compl_singleton_iff.1 hk)
  simpa using hle ha

def zModSubfield (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* PFC p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (PFC p)

def existsPresheafStalk : IsUnitRealZMODCondCarrier p →+ (ℕ →₀ PFC p) :=
  Finsupp.mapRange.addMonoidHom (WittVector.constantCoeff (p := p) (R := PFC p)).toAddMonoidHom

def reduce (g : stabPow p m) : (ℕ →₀ PFC p) →ₗ[PFC p] (ℕ →₀ PFC p) :=
  Finsupp.linearCombination (PFC p) fun l => (g.1 (bVec l)).mapRange (zModSubfield p m) (map_zero _)

theorem wittVectorEq_73 (x : ZMod (p ^ (m + 1))) :
    WittVector.constantCoeff ((x.val : WittVectorSubfieldCarrier p)) = zModSubfield p m x := by
  rw [map_natCast, zModSubfield, ZMod.castHom_apply, ZMod.natCast_val]

theorem mvPolyEqWittVector_3 (x : WittVectorSubfieldCarrier p) (a : VecPow p m) :
    existsPresheafStalk (x • mvPolyAux_30 a) = WittVector.constantCoeff x • a.mapRange (zModSubfield p m)
        (map_zero _) := by
  ext i
  show WittVector.constantCoeff (x * ((a i).val : WittVectorSubfieldCarrier p)) =
      WittVector.constantCoeff x * zModSubfield p m (a i)
  rw [map_mul, wittVectorEq_73]

theorem reduceEq_2 (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) : existsPresheafStalk (sumMvPoly g v) =
    reduce g (existsPresheafStalk v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [finsuppEq_41]
  | add v w hvAux hw =>
    rw [finsuppEq_41, map_add, ← finsuppEq_41,
      ← finsuppEq_41, map_add, hvAux, hw, map_add, map_add]
  | single l x =>
    rw [sumMvPoly, Finsupp.sum_single_index (by rw [zero_smul]), mvPolyEqWittVector_3]
    simp [existsPresheafStalk, reduce, Finsupp.linearCombination_single]

theorem reduceEqMapRange (g : stabPow p m) (a : VecPow p m) :
    reduce g (a.mapRange (zModSubfield p m) (map_zero _)) =
        (g.1 a).mapRange (zModSubfield p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapRange_add (map_add _), map_add, ha, hb]
  | single l r =>
    have hsingle : (Finsupp.single l r : VecPow p m) = r • bVec l := by simp
    rw [Finsupp.mapRange_single, reduce, Finsupp.linearCombination_single, hsingle, map_smul]
    ext i
    simp

theorem injectiveReduce (g : stabPow p m) : Function.Injective (reduce g) := by
  have hinv : (reduce g⁻¹).comp (reduce g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l b => ?_
    have hback : (g⁻¹).1 (g.1 (bVec l)) = bVec l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    have hsingle : reduce g (Finsupp.single l b) =
        b • (g.1 (bVec l)).mapRange (zModSubfield p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, hsingle, map_smul, reduceEqMapRange, hback, Finsupp.mapRange_single,
        map_one, Finsupp.smul_single_one, LinearMap.id_apply]
  exact Function.LeftInverse.injective (g := reduce g⁻¹) fun w => LinearMap.congr_fun hinv w

theorem isUnitIffWittVector (x : WittVectorSubfieldCarrier p) : IsUnit x ↔ WittVector.constantCoeff x ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, fun h => WittVector.isUnit_of_coeff_zero_ne_zero x
      (by simpa using h)⟩

theorem dFunLikeCongrFun (g : stabPow p m) {v : IsUnitRealZMODCondCarrier p} (hvAux : v.IsUnitRealZMODCondCond) :
    (sumMvPoly g v).IsUnitRealZMODCondCond := by
  obtain ⟨l, hl⟩ := hvAux
  have hNeA : existsPresheafStalk v ≠ 0 := fun h =>
    (isUnitIffWittVector _).1 hl (by simpa [existsPresheafStalk] using DFunLike.congr_fun h l)
  have hne' : existsPresheafStalk (sumMvPoly g v) ≠ 0 := by
    rw [reduceEq_2]
    exact fun h => hNeA (injectiveReduce g (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne'
  exact ⟨i, (isUnitIffWittVector _).2 (by simpa [existsPresheafStalk] using hi)⟩

end PrimeSubgroupZModCond_2

open PrimeSubgroupZModCond_2 in
/-- 改写后证明条件 PrimeSubgroupZModCond_2。 -/
theorem submodSubfieldSubgroupZMod : PrimeSubgroupZModCond_2 := by
  intro p _ m g v i hv0Aux _ algMap147 hvAux
  refine ⟨valueEqZero_385 g v 0 fun l hl => ?_, dFunLikeCongrFun g hvAux,
    valueEqZero_385 g v i, fun c => ?_⟩
  · have hAlgNeZero : l ≠ 0 := by
      rintro rfl
      exact hl hv0Aux
    have hmem : bVec l ∈ PPM.hyp (1 : stabPow p m) 0 := Submodule.subset_span ⟨l, hAlgNeZero, rfl⟩
    refine valueEqZero_338 ?_
    rw [← algMap147]
    exact Submodule.mem_map_of_mem hmem
  · simp only [finsuppEq_41, map_smul]

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

namespace PrimeNeZeroCond_17
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} [W.IsDense] {D : DigMod W} (S : PrSys D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem gamEq_27 (ok : SrLam p (gam U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.wittLow (gam U) lam ι (isHomMap (bVec i : VecPow p m) k) = S.G (gam U) (m + 1) k (isHomE ι (bVec i : VecPow p m)) := by
  rw [S.lamEqVec (smSingleton _ k), S.wittEqAdd ok.pf smSF7 hk]

theorem elimBindGam (ok : SrLam p (gam U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    ResGeo.RenamingDisjoint {elimBind p m ι i} (S.wittLow (gam U) lam ι (isHomMap (bVec i : VecPow p m) k)) := by
  rw [gamEq_27 S ok ι i hk]
  exact ((S.eqvReflMat ok.pf hk).eqv.evalEqU smSF).renamingZ (dependsSF (Finset.mem_singleton_self _))

end PrimeNeZeroCond_17

theorem lamAevalEq : PrimeNeZeroCond_17 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨PrimeNeZeroCond_17.elimBindGam S ok ι i hk, ?_⟩
  rw [eval2, ← addEqSpan]
  exact PrimeNeZeroCond_17.elimBindGam S ok ι i le_rfl

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.PPM Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.ModuleRealization
open APF.ResGeo (PFC VecPow bVec)

namespace ArithAllDegreesFormCond_44

theorem finsuppEq_51 {p m : ℕ} (k : ℕ) (a : ZMod (p ^ (m + 1))) :
    (Finsupp.single k a : VecPow p m) = a • bVec k := by
  simp [bVec, Finsupp.smul_single]

end ArithAllDegreesFormCond_44

open ArithAllDegreesFormCond_16 ArithAllDegreesFormCond_44 in
/-- 分情况证明条件 ArithAllDegreesFormCond_44。 -/
theorem supportToList : ArithAllDegreesFormCond_44 := by
  intro hD p _ m w
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => submodSubfieldSubfield_3 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, submodSubfieldSubfield_3,
        List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    exact ⟨l, hl, c, finsuppEq_51 l _⟩
  · intro l
    rw [flatMapEqSum, Finset.sum_map_toList w.support fun i =>
        wittVectorTeichmuller (submodSubfieldSubfield_3 (m := m) i (t i) (m + 1))]
    simp only [finsuppSingle_11 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

section

open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

namespace PrimeNeZeroCond_21

open ArithAllDegreesFormCond_15

theorem sfGe {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} (h : sgEquiv) {x y : W.M.F} {c : ℝ}
    (hn : SuccH x y c) : SuccH (h • x) (h • y) c :=
  (isHomIff (W.rank_act h)).2 hn

/-- 逐点验证 let a : VecPow p m。 -/
theorem submodSubfield_27 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : ℕ ↪ ℕ} {h : sgEquiv} {g : stabPow p m} {i k c : ℕ}
    {w : IsUnitRealZMODCondCarrier p}
    (hw0 : w 0 = 0) (hwi : w i = 0) (hk : w k ≠ 0) (hH : valStrictBd g (hyp 1 0) = hyp 1 0)
    (hgi : g.1 (bVec k) i = 0)
    (zMod_270 : moveVar h (isHomE ι (bVec k : VecPow p m)) = isHomE ι (g.1 (bVec k))) :
    let a : VecPow p m := (p : ZMod (p ^ (m + 1))) ^ c • bVec k
    a 0 = 0 ∧ a i = 0 ∧ g.1 a 0 = 0 ∧ g.1 a i = 0 ∧ moveVar h (isHomE ι a) = isHomE ι (g.1 a) := by
  intro a
  have hk0Aux : k ≠ 0 := fun e => hk (e ▸ hw0)
  have hki : k ≠ i := fun e => hk (e ▸ hwi)
  have off : ∀ j, j ≠ k → a j = 0 := fun j hj => by
    simp [a, Ne.symm hj]
  refine ⟨off 0 (Ne.symm hk0Aux), off i (Ne.symm hki), ?_, ?_, ?_⟩
  · exact valueEqZero_152 hH (off 0 (Ne.symm hk0Aux))
  · simp only [a, map_smul, Finsupp.smul_apply, hgi, smul_zero]
  · simp only [a, map_smul, isHomE, ResGeo.mulEqMvP]
    funext ω
    have e := congrFun zMod_270 ω
    simp only [moveVar, Function.comp_apply, isHomE] at e ⊢
    rw [e]

end PrimeNeZeroCond_21

open PrimeNeZeroCond_21 ArithAllDegreesFormCond_15 in
/-- 改写后证明条件 PrimeNeZeroCond_21。 -/
theorem limLam_2 : PrimeNeZeroCond_21 := by
  intro lim unifEqRoot linkAux_5 hz linkAux_6 p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ link O h g s i w hs hi0Aux
      hw0 hwi hg0 hH
    algMap147 hvar hfix
  obtain ⟨u, hu, huw⟩ := unifEqRoot p m w
  have encodeBd : ∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧
      moveVar h (isHomE ι l.1) = isHomE ι (g.1 l.1) := fun l hl => by
    obtain ⟨k, hk, c, hc⟩ := hu l hl
    rw [hc]
    exact submodSubfield_27 hw0 hwi hk hH (algMap147 k hk).1 (algMap147 k hk).2
  set u' := u.map fun l => (g.1 l.1, l.2)
  have hCoeffEqHu : ∀ l ∈ u', l.1 0 = 0 := fun l hl => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact (encodeBd y hy).2.2.1
  have hc' : (wittVectorTeichmuller u').RealZMODCond (m + 1) (sumMvPoly g w) :=
    realZMODCondV (realZMODCond (realZMODCondGt g u)) (realZMODCond_2 g huw)
  have step : ∀ E, h • isHomA hφ (X.a s • X.rkEqSm E (submodSubfieldSubfield E u)) =
      isHomA hφ (X.a s • X.rkEqSm E (submodSubfieldSubfield E u')) :=
    fun E => by
      have e := linkAux_5 hz linkAux_6 p W D S U lam m hU hI ok ι Ω κ X φ hφ link h g s i E
          (submodSubfieldSubfield E u) hs hi0Aux
        (fun l hl => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
          exact encodeBd y hy) hvar hfix
      rw [e]
      simp [u', submodSubfieldSubfield, List.map_map, Function.comp_def]
  obtain ⟨c₁, h₁⟩ := O.word u w (fun l hl => (encodeBd l hl).1) huw
  obtain ⟨c₂, h₂⟩ := O.word u' (sumMvPoly g w) hCoeffEqHu hc'
  have t₁ : AtTopCond_2 p (fun E => isHomA hφ (X.a s • X.rkEqSm E (submodSubfieldSubfield E u')))
      (h • isHomA hφ (X.a s • O.pt w)) :=
    ⟨c₁, h₁.mono fun E hE => by
      dsimp only at hE ⊢
      rw [← step E]
      exact sfGe h ((isHomIff hφ).2 (hE.smul _))⟩
  have t₂ : AtTopCond_2 p (fun E => isHomA hφ (X.a s • X.rkEqSm E (submodSubfieldSubfield E u')))
      (isHomA hφ (X.a s • O.pt (sumMvPoly g w))) :=
    ⟨c₂, h₂.mono fun E hE => (isHomIff hφ).2 (hE.smul _)⟩
  exact (lim p W.M _).2.1 _ _ t₁ t₂

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

namespace PrimeNeZeroCond_18
open ResGeo
variable {K : Type} [Field K] {W : GsGeo K} [W.IsDense]

private theorem prodEqStep {I : Finset MAI} {x x' : W.M.F} (h : L2F.IsOpp x x') (hx : RenamingDisjoint I x)
    (hx' : RenamingDisjoint I x') {U : W.M.Sub Unit} (hU : U ∈ sub66 W I) : L2F.PairingsAt x x' U := by
  obtain ⟨I', hd, hU⟩ := hU
  have indep : ∀ {y : W.M.F}, RenamingDisjoint I y → ∀ a, FMS.rank (U ⊓ y.step a) =
      FMS.rank U * FMS.rank (y.step a) := fun hy a => by
    have := stepWord hU (hy.exMvPEval hd.symm a)
    rwa [SMS.Sub.nId, inf_comm, mul_comm] at this
  rw [L2F.PairingsAt, matEqMul18 (indep hx), matEqMul18 (indep hx'), h.eNNRealLeBall]
  ring

private theorem smSz5 {I : Finset MAI} {x x' : W.M.F} (h : L2F.IsOpp x x') (hx : RenamingDisjoint I x)
    (hx' : RenamingDisjoint I x') {S : W.M.Sub Unit} (hS : StepIntg2 W I S) : L2F.PairingsAt x x' S := by
  have shift : ∀ {U : W.M.Sub Unit},
      L2F.PairingsAt x x' U ↔ L2F.PairingsAt (x.shift (-x.mom1)) (x'.shift (-(-x.mom1))) U :=
          fun {U} => by
    rw [L2F.PairingsAt, L2F.PairingsAt, L2F.matE26, L2F.matE26]
    constructor <;> intro e <;> linarith
  have mass : totalRank (W.M.Sub Unit) = 1 := W.mass
  refine shift.2 (FMS.subIffSubset (h.natAbsA _) ?_
      (fun U hU => shift.1 (prodEqStep h hx hx' hU)) hS)
  rw [L2F.natAbsEqAdd, mass]
  ring

end PrimeNeZeroCond_18

theorem lamInlInr : PrimeNeZeroCond_18 := by
  intro p _ _ W _ D S U lam m _ _ ok ι Ω κ X φ hφ hζ i y n hy up degEv
  refine hy W.M φ hφ n fun N hN => ?_
  rw [hζ N hN.inlInr11]
  obtain ⟨d, on⟩ := S.exElimInrLam ok hN
  exact fun t => PrimeNeZeroCond_18.smSz5 n.topA up degEv (on.exMvPEval disjointBind t)

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (ResGG)

theorem topAux_14 : PrimeNeZeroCond_29 := by
  intro p _ _ W h
  refine ⟨fun x y => GsGeo.sgAbsEq2 _ h x y, fun n x hu hd hx => ?_⟩
  have comapBd := FMS.cone4 _ (W.rank_act h Unit) n.topA hx
  change L2F.stepCan (h • n.up) (h • n.degEv) (h • x) at comapBd
  rwa [hu, hd] at comapBd

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod)

namespace PrimeNeZeroCond_27

theorem xEqY_2 {L : Type} [CRL L] {x y : L2F L} (h : SuccH x y 0) : x = y := by
  apply L2F.ext; funext a
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end PrimeNeZeroCond_27

/-- 逐步推得条件 PrimeNeZeroCond_27。 -/
theorem lamComapBound : PrimeNeZeroCond_27 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk comapBdL h
  obtain ⟨o₁, hValueEqZero_2, -, hBoxE, hLeRefl⟩ := S.submSubfldBd (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, stepA3, -, hLam9, -⟩ := S.submSubfldBd (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.wittLow (gam U) lam ι (isHomMap (bVec i : VecPow p m) j) =
      S.G (gam U) (m + 1) j (isHomE ι (bVec i : VecPow p m)) :=
    fun j hj => (S.lamEqVec (smSingleton _ _)).trans (S.wittEqAdd ok.pf smSF7 hj)
  have hEqvRefl : ∀ j ≤ m + 1, ResGeo.RenamingDisjoint {elimBind p m ι i}
      (S.G (gam U) (m + 1) j (isHomE ι (bVec i : VecPow p m))) := by
    intro j hj
    have := ((S.eqvReflMat ok.pf hj).eqv.evalEqU (smSF (ι := ι) (l := i))).on elimSF.ge
    simpa [ResGeo.InrD.sr3, ResGeo.InrD.cardLeMul] using this
  have top : S.wittLow (gam U) lam ι (eval2 (bVec i : VecPow p m)) =
      S.G (gam U) (m + 1) (m + 1) (isHomE ι (bVec i : VecPow p m)) :=
    (congrArg _ (addEqSpan _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : MatMod W.M := ⟨_, o₁, hValueEqZero_2⟩
  let n₂ : MatMod W.M := ⟨_, o₂, stepA3⟩
  obtain ⟨x₁, y₁⟩ := comapBdL n₁ (hEqvRefl _ le_rfl) hBoxE
  obtain ⟨x₂, y₂⟩ := comapBdL n₂ (hEqvRefl _ hk) hLam9
  have base : SuccH (APF.RMA.box (APF.RMA.box x (S.G (gam U) (m + 1) k (isHomE ι (bVec i : VecPow p m)))) (S.G (gam U) (m + 1) (m + 1)
      (isHomE ι (bVec i))))
      (APF.RMA.box (APF.RMA.box y (S.G (gam U) (m + 1) k (isHomE ι (bVec i : VecPow p m)))) (S.G (gam U) (m + 1) (m + 1)
          (isHomE ι (bVec i)))) 0 := by
    rw [h]
    exact SuccH.reflA _ le_rfl
  have liftBd := SuccH.equivEqZero hValueEqZero_2 (hValueEqZero_2.stepA x₁ (hLeRefl k hk))
      (hValueEqZero_2.stepA y₁ (hLeRefl k hk)) base
  exact PrimeNeZeroCond_27.xEqY_2 (liftBd.equivEqZero stepA3 x₂ y₂)

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end
end

/- P.M54571 -/
section
namespace Arithmetic.AllDegreesForm
open ModuleRealization ModuleRealization.IsAlgZero

theorem limOutWord : ArithAllDegreesFormCond_17 :=
  limUniq succWittVector subZeroLeAntisymm aevalEqTop limOut supportToList_2 wordAux_3 zModSubmodSubfield overLineLaw
      limCancel
    inlAux_23 subtypeLinearEquiv commSubgroupSub hclosureHcong

end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm
open ModuleRealization ModuleRealization.IsAlgZero

theorem fixLineLamHa : LamSubfieldCond :=
  limLam fixLine equivEq_8 submodSubfieldSubgroupZMod disjointElimBind_2 lamAevalEq lamHa
      (supportToList succWittVector)
    lamAct limLam_2 lamSubmodSubfield lamInlInr topAux_14 lamComapBound

end Arithmetic.AllDegreesForm

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm

theorem lamHZ : LamCond_4 :=
  linesLam lamGamEq namesEmbedding lamKey lamUnfold lamLine lamHZ_2 zModCEq
      specMove lamSpan
    moveLam zModIdeal lamMeasurableSet moveComapBound lamSubmodSubfield comapBoundTor

end Arithmetic.AllDegreesForm.ModuleRealization

end

namespace Arithmetic.AllDegreesForm

theorem lamCond_2 : LamCond_3 :=
  ModuleRealization.Frames.frameRule ModuleRealization.Frames.matrixCond_21 ModuleRealization.Frames.wittVectorIsUnitOfCoeffZeroNeZero
    ModuleRealization.Frames.matrixDetTransvectionOfNe ModuleRealization.Frames.ruleEventuallyAll
        ModuleRealization.Frames.ruleEquiv

end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm
open ModuleRealization.Frames

theorem gramNormalLimRule : LamCond_2 :=
  gramNormal limRule_2 hruleZeta ruleZeta hruleMatrix hruleHbase limKey limMatrix
      keyAux subfieldMatrix
    limAux hruleMatrix_2

end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm
open ModuleRealization ModuleRealization.Frames

theorem limRule_3 : LamCond_9 :=
  limRule_5 succWittVector absurdMatrix ruleHY hZBetaReduce ruleHZ

end Arithmetic.AllDegreesForm

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

namespace RuleZeroHomTheory
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {n : ℕ}

theorem zModGt_12 {A : Type} [Fintype A] [DecidableEq A] {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) :
    LocU fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp [ha]⟩
  exact hZImpl.comp (ResGeo.cardEqSubtype f hf)

theorem matrixAux_136 : IsFrame (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

section Rule
variable [NeZero p] {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ}

theorem matrixEqZMod (F : BaseSubmodZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : WittVectorSubfieldCarrier p)) d =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d hZImpl (zModGt_12 hZImpl L ha) matrixAux_136
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (zModGt_12 hZImpl L ha)] at h
  rw [h]
  rfl

end Rule

theorem yEq_6 (lim : PrimeSubfieldCond_2) {M : FMS.{0} (PFC p)} {x x' : ℕ → M.F} {y y' : M.F}
    (hx : AtTopCond_2 p x y) (hx' : AtTopCond_2 p x' y')
    (opTgt : ∃ C : ℝ, ∀ᶠ D in atTop, SuccH (x D) (x' D) (C / (p : ℝ) ^ D)) : y = y' := by
  obtain ⟨C, hC⟩ := opTgt
  obtain ⟨c', hc'⟩ := hx'
  have hy' : AtTopCond_2 p x y' := ⟨C + c', (hC.and hc').mono fun D h => by
    rw [add_div]
    exact h.1.trans h.2⟩
  exact (lim p M x).2.1 y y' hx hy'

end RuleZeroHomTheory

end Arithmetic.AllDegreesForm

end

end
end

/- P.M60068 -/
section
section

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

namespace LamGamCond_3
open ResGeo

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {D : DigMod W} (S : PrSys D)
  {U : Set ℝ}
  {lam : ℝ≥0}

omit [NeZero p] in
theorem matrixCondGam_2 (ok : SrLam p (gam U) lam) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) :
    IsPolar (S.wittLow (gam U) lam ι (eval2 (bVec l : VecPow p m))) ∧
      RenamingDisjoint {elimBind p m ι l} (S.wittLow (gam U) lam ι (eval2 (bVec l : VecPow p m))) := by
  have e : eval2 (bVec l : VecPow p m) = PPM.isHomMap (bVec l) (m + 1) := by simp [eval2, PPM.isHomMap]
  have eqvRefl := S.eqvReflMat ok.pf (le_refl (m + 1))
  rw [e, S.lamEqVec (smSingleton _ _), S.wittEqAdd ok.pf smSF7 le_rfl]
  exact ⟨eqvRefl.isCentered _ smSF,
    (eqvRefl.eqv.evalEqU (smSF (ι := ι) (l := l))).renamingZ
        (dependsSF (Finset.mem_singleton_self _))⟩

theorem matrixCondGam (hU : IsOpen U) (hI : U ⊆ windowRange p) (ok : SrLam p (gam U) lam) (m : ℕ) (ι : ℕ ↪ ℕ)
    (l : ℕ) : IsPolar (S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) l)) ∧
      RenamingDisjoint {elimBind p m ι l} (S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) l)) :=
  ⟨(S.lamIm ok (.inr (filterNeTop 1 l))).1, (lamSubmodSubfield p W D S U lam m ι l hU hI ok).2⟩

omit [NeZero p] in
theorem topHd {I I' : Finset MAI} (hd : Disjoint I I') (N : MatMod W.M)
    (hu : RenamingDisjoint I N.up)
    (hd' : RenamingDisjoint I N.degEv) {z : W.M.F} (hz : IsPolar z) (on : RenamingDisjoint I' z) :
        L2F.stepCan N.up N.degEv z := by
  rw [N.topA.sEqStep, matEqZero6 hd.symm hz on hu, matEqZero6 hd.symm hz on hd', add_zero]

end LamGamCond_3

open ResGeo LamGamCond_3 in
/-- 改写后证明条件 LamGamCond_3。 -/
theorem lamHu : LamGamCond_3 := by
  intro p _ _ W _ D S U lam m hU hI ok o _ ι N N' hu hd hu' hd'
  have ne : Disjoint ({elimBind p m ι 1} : Finset MAI) {elimBind p o ι 0} := by
    refine Finset.disjoint_singleton.2 fun e => ?_
    have := ι.injective (congrArg Prod.snd e)
    exact one_ne_zero this
  have bu := matrixCondGam_2 S ok m ι 1
  have valLePow := matrixCondGam S hU hI ok m ι 1
  have hTransLeEq_3 := matrixCondGam_2 S ok o ι 0
  have sumGtNorm := matrixCondGam S hU hI ok o ι 0
  rw [← hu, ← hd] at *
  rw [← hu', ← hd'] at *
  refine ⟨fun b => ?_, fun i j => ?_⟩
  · cases b
    exacts [N'.topA, N.topA]
  · cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨N'.topA.constSmul, N'.topA.constConst⟩
    · exact ⟨topHd ne.symm N' hTransLeEq_3.2 sumGtNorm.2 bu.1 bu.2,
          topHd ne.symm N' hTransLeEq_3.2 sumGtNorm.2 valLePow.1 valLePow.2⟩
    · exact ⟨topHd ne N bu.2 valLePow.2 hTransLeEq_3.1 hTransLeEq_3.2,
          topHd ne N bu.2 valLePow.2 sumGtNorm.1 sumGtNorm.2⟩
    · exact ⟨N.topA.constSmul, N.topA.constConst⟩

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

open ResGeo IioEqUniv SuppIsDns in
/-- 逐点验证条件 LamSubmodCond_12。 -/
theorem lamHunif_2 : LamSubmodCond_12 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c Za N N' _ hred hunif hNu hNdImpl hMulEqDivMulLeSelf lamHunif_5
  have hγ := ok.pf
  have hγ' : WinWt p (lam • indicatorPr p - gam U) := (filterPr.smul lam).midFldGt hγ.1.1
  have hj : o + 1 ≤ m + 1 := ho
  set V := isHomE ι (bVec 0 : VecPow p o)
  set E := isHomE ι (bVec 1 : VecPow p m)
  set I₀ := imInj (p ^ (o + 1)) ι {0}
  set I₁ := imInj (p ^ (m + 1)) ι {1}
  have hd : Disjoint I₀ I₁ := by
    rw [Finset.disjoint_left]
    intro a h₁ h₂
    simp only [I₀, I₁, Finset.image_singleton, Finset.mem_singleton] at h₁ h₂
    rw [h₁, coordIdx, coordIdx] at h₂
    exact absurd (ι.injective (Prod.ext_iff.1 h₂).2) (by decide)
  have mvPolyAux_44 : DependsOn V (I₀ : Set MAI) := dependsInj ι Finsupp.support_single_subset
  have contDiffAtA : DependsOn E (I₁ : Set MAI) := dependsInj ι Finsupp.support_single_subset
  have hV : LocU V := smSF 0
  have hE : LocU E := smSF 1
  have hIndepEqMvPoly_2 : Indep V E := indepA mvPolyAux_44 contDiffAtA hd
  have zMod14 : N'.up = S.G (gam U) (o + 1) (o + 1) V := by
    rw [hMulEqDivMulLeSelf, S.lamEqVec (Submodule.fg_span_singleton _), ← addEqSpan,
      S.wittEqAdd hγ (show SgRk (bVec 0 : VecPow p o) from rk4 1 0) le_rfl]
  have depAux_51 : N.up = S.G (gam U) (m + 1) (m + 1) E := by
    rw [hNu, S.lamEqVec (Submodule.fg_span_singleton _), ← addEqSpan,
      S.wittEqAdd hγ (show SgRk (bVec 1 : VecPow p m) from rk4 1 1) le_rfl]
  have hGamEq_8 : N'.degEv = (APF.RMA.box (S.co (gam U) lam (o + 1) V) (lam • negFil W I₀)) :=
    lamHunif_5.trans (lamSubmodSubfield p W Dg S U lam o ι 0 hU hI ok).1
  have hGamEq_10 : N.degEv = (APF.RMA.box (S.co (gam U) lam (m + 1) E) (lam • negFil W I₁)) :=
    hNdImpl.trans (lamSubmodSubfield p W Dg S U lam m ι 1 hU hI ok).1
  have cVImpl := coneLam S hγ hV lam
  have subalgebraMatrixOfReal := coneLam S hγ hE lam
  have gVImpl := cone11 S hγ hV
  have inlA2 := cone11 S hγ hE
  have degEv : (APF.RMA.box N'.degEv N.degEv) =
      (APF.RMA.box (APF.RMA.box (S.co (gam U) lam (o + 1) V) (S.co (gam U) lam (m + 1) E)) (lam • negFil W (I₀ ∪ I₁))) := by
    rw [hGamEq_8, hGamEq_10, UnionSdiff.lamSm2 hd (cVImpl.2.renamingZ mvPolyAux_44) (subalgebraMatrixOfReal.2.renamingZ contDiffAtA)]
  have top : (APF.RMA.box (APF.RMA.box (S.G (gam U) (o + 1) (o + 1) V) (S.G (gam U) (m + 1) (m + 1) E))
      (APF.RMA.box (S.co (gam U) lam (o + 1) V) (S.co (gam U) lam (m + 1) E))) = lam • entF W (smSz (I₀ ∪ I₁)) := by
    have hLamEq_35 := lam25 S hγ ok.le hV
    rw [(dist2 hIndepEqMvPoly_2 gVImpl.1 cVImpl.1 hLamEq_35.box gVImpl.2 cVImpl.2 inlA2.2 subalgebraMatrixOfReal.2).2.2, S.lam10 hγ ok.le hV,
      S.lam10 hγ ok.le hE, ← boxE, smEqSz, smEqSz, ← smSzId2 hd]
  have hZE : LocU (pairV Za E) := by
    have e : submodZMod_20 Za E 0 false = Za := funext fun ω => by simp [submodZMod_20]
    have := SuppIsDns.coordGt2 hunif (a := false) (b := true) (by decide)
    rwa [e] at this
  set κ : ZMod (p ^ (m + 1)) := (p : ZMod (p ^ (m + 1))) ^ c
  set Y : MSS → ZMod (p ^ (m + 1)) := fun ω => Za ω + κ * E ω
  set submodZMod_147 : MSS → ZMod (p ^ (o + 1)) := fun ω => lowDigits p (o + 1) (Y ω)
  have hYE : LocU (pairV Y E) := IsDnsHj.addGt4 hZE κ
  have hY : LocU Y := (indepIff.1 hYE).1
  have hYAct : LocU submodZMod_147 := PrP3.poly4 hj hY
  have split : ∀ ω, submodZMod_147 ω = V ω + lowDigits p (o + 1) κ * lowDigits p (o + 1) (E ω) := fun ω => by
    simp only [submodZMod_147, Y]
    rw [polyId2L hj, polyIdL hj, ← congrFun hred ω]
  have hIndepEq_62 : Indep submodZMod_147 E :=
    (indepIff.1 hYE).2.2.mono (fun ω ω' e => congrArg (lowDigits p (o + 1)) e) fun _ _ e => e
  have hGamEq_3 : S.G (gam U) (o + 1) (o + 1) submodZMod_147 = S.G (gam U) (m + 1) (o + 1) Y := by
    rw [S.addFilterEq2]
    rfl
  have low : ∀ γ, S.G γ (m + 1) (o + 1) Za = S.G γ (o + 1) (o + 1) V := fun γ => by
    rw [← S.addFilterEq le_rfl hj]
    exact congrArg _ hred
  have mvPDvdEval : ∀ γ, WinWt p γ → (APF.RMA.box (S.G γ (o + 1) (o + 1) V) (S.G γ (m + 1) (m + 1) E)) =
      (APF.RMA.box (S.G γ (m + 1) (o + 1) Y) (S.G γ (m + 1) (m + 1) E)) := fun γ linkA2 => by
    have sh := S.smZMod25 linkA2 hj le_rfl (by omega : o + 1 ≤ m + 1 + c) 1 Za E hZE
    simp only [mul_one] at sh
    rw [← low γ]
    exact sh.symm
  have hSubmodZMod_4 : ∀ n (Z : MSS → ZMod (p ^ n)),
      S.co (gam U) lam n Z = (APF.RMA.box (S.G (lam • indicatorPr p - gam U) n n Z) (lam • sumSm2 Dg n Z)) := fun n Z => by
    rw [S.addFilterEq2]
    rfl
  have hValBoundEq : IsPolar (lam • sumSm2 Dg (o + 1) V) ∧ StabFix V (lam • sumSm2 Dg (o + 1) V) :=
    ⟨((PrSys.spanRange18 (D := Dg) _).isCentered _ hV).smul lam,
        (smMatCl _).1.smul lam _ ((PrSys.spanRange18 (D := Dg) _).eqv.evalEqU hV)⟩
  have matrixZModEqEval : IsPolar (lam • sumSm2 Dg (m + 1) E) ∧ StabFix E (lam • sumSm2 Dg (m + 1) E) :=
    ⟨((PrSys.spanRange18 (D := Dg) _).isCentered _ hE).smul lam,
        (smMatCl _).1.smul lam _ ((PrSys.spanRange18 (D := Dg) _).eqv.evalEqU hE)⟩
  have hConeEq_6 := cone11 S hγ' hV
  have hConeEq_7 := cone11 S hγ' hE
  have zMod8 : (APF.RMA.box (S.co (gam U) lam (o + 1) V) (S.co (gam U) lam (m + 1) E)) =
      (APF.RMA.box (APF.RMA.box (S.G (lam • indicatorPr p - gam U) (o + 1) (o + 1) V) (S.G (lam • indicatorPr p - gam U) (m + 1)
          (m + 1) E))
        (APF.RMA.box (lam • sumSm2 Dg (o + 1) V) (lam • sumSm2 Dg (m + 1) E))) := by
    rw [hSubmodZMod_4, hSubmodZMod_4, (dist2 hIndepEqMvPoly_2 hConeEq_6.1 hValBoundEq.1 (hSubmodZMod_4 _ V ▸ cVImpl.1) hConeEq_6.2 hValBoundEq.2 hConeEq_7.2 matrixZModEqEval.2).2.2]
  have hUnionEqCoeSubset : (I₀ : Set MAI) ⊆ (I₀ ∪ I₁ : Finset MAI) :=
      Finset.coe_subset.2 Finset.subset_union_left
  have hUnionEqCoeSubset_2 : (I₁ : Set MAI) ⊆ (I₀ ∪ I₁ : Finset MAI) :=
      Finset.coe_subset.2 Finset.subset_union_right
  have hx : RenamingDisjoint (I₀ ∪ I₁) (APF.RMA.box (S.G (gam U) (o + 1) (o + 1) V) (S.G (gam U) (m + 1) (m + 1) E)) :=
    (clA _).1.box _ (gVImpl.2.renamingZ (mvPolyAux_44.mono hUnionEqCoeSubset)) _ (inlA2.2.renamingZ (contDiffAtA.mono hUnionEqCoeSubset_2))
  have hxc : IsPolar (APF.RMA.box (S.co (gam U) lam (o + 1) V) (S.co (gam U) lam (m + 1) E)) ∧
      RenamingDisjoint (I₀ ∪ I₁) (APF.RMA.box (S.co (gam U) lam (o + 1) V) (S.co (gam U) lam (m + 1) E)) :=
    ⟨AddEquivEquiv.topEqv (S.lam15 hγ lam (o + 1)) (S.lam15 hγ lam (m + 1))
        (indepIff.2 ⟨hV, hE, hIndepEqMvPoly_2⟩),
      (clA _).1.box _ (cVImpl.2.renamingZ (mvPolyAux_44.mono hUnionEqCoeSubset)) _ (subalgebraMatrixOfReal.2.renamingZ (contDiffAtA.mono hUnionEqCoeSubset_2))⟩
  obtain ⟨-, -, -, comapBdL⟩ := ptMat (B := InrD.cardLeMul (I₀ ∪ I₁)) ⟨hxc.1, srIff3.2 hxc.2⟩
      (srIff3.2 hx)
    (by rw [topEqSz2]; exact top)
  rw [zMod14, depAux_51, degEv, ← oneSrEq]
  have hConeEq_10 := (cone11 S hγ hYAct).2
  refine comapBdL _ (srIff3.2 (hConeEq_10.renamingZ fun ω ω' h => ?_)) ?_
  · rw [split, split, mvPolyAux_44 fun n hn => h n (hUnionEqCoeSubset hn), contDiffAtA fun n hn => h n (hUnionEqCoeSubset_2 hn)]
  have mass : RMA.cPair (S.G (gam U) (o + 1) (o + 1) submodZMod_147) (entF W (smSz (I₀ ∪ I₁))) =
      ((o + 1 : ℕ) : ℝ) * wtMass p (gam U) := by
    have eVA : entF W V = entF W (smSz I₀) := smEqSz 0
    have card2 : entF W E = entF W (smSz I₁) := smEqSz 1
    have e : entF W (smSz (I₀ ∪ I₁)) = entF W (pairV submodZMod_147 E) := by
      rw [smSzId2 hd, ← eVA, ← card2, ← (entropyindep hIndepEqMvPoly_2).1]
      refine leBdEq (fun ω ω' e => ?_) (fun ω ω' e => ?_)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        have h₁ := split ω
        have h₂ := split ω'
        rw [show submodZMod_147 ω = submodZMod_147 ω' from e₁, show E ω = E ω' from e₂] at h₁
        exact add_right_cancel (h₁.symm.trans h₂)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        show submodZMod_147 ω = submodZMod_147 ω'
        rw [split, split, show V ω = V ω' from e₁, show E ω = E ω' from e₂]
    rw [e, (matE19 hIndepEq_62 hConeEq_10).1, matE, S.matEqMul2 hγ le_rfl hYAct]
  rw [topEqSz2, mass, hGamEq_3, mvPDvdEval _ hγ, zMod8, mvPDvdEval _ hγ']
  have pos : ∀ u, SmSz u → 0 ≤ RMA.cPair (S.G (gam U) (m + 1) (o + 1) Y) u := fun u hu =>
    matNonneg (S.eqvReflMat hγ hj) (S.diffHj hγ hγ le_rfl le_rfl hj) hY hu
  have n₁ := pos _ ⟨I₁, inlA2.2.mono (smSz2 contDiffAtA)⟩
  have n₂ := pos _ ⟨I₁, hConeEq_7.2.mono (smSz2 contDiffAtA)⟩
  have n₃ := pos _ ⟨I₀ ∪ I₁, (smMatCl _).1.box _ (hValBoundEq.2.mono (smSz2 (mvPolyAux_44.mono hUnionEqCoeSubset))) _
    (matrixZModEqEval.2.mono (smSz2 (contDiffAtA.mono hUnionEqCoeSubset_2)))⟩
  have b₁ := matBd (S.G (gam U) (m + 1) (o + 1) Y) (S.G (gam U) (m + 1) (o + 1) Y)
    (S.G (gam U) (m + 1) (m + 1) E)
  have b₂ := matBd (S.G (gam U) (m + 1) (o + 1) Y)
    (APF.RMA.box (S.G (lam • indicatorPr p - gam U) (m + 1) (o + 1) Y) (S.G (lam • indicatorPr p - gam U) (m + 1) (m + 1) E))
    (APF.RMA.box (lam • sumSm2 Dg (o + 1) V) (lam • sumSm2 Dg (m + 1) E))
  have b₃ := matBd (S.G (gam U) (m + 1) (o + 1) Y) (S.G (lam • indicatorPr p - gam U) (m + 1) (o + 1) Y)
    (S.G (lam • indicatorPr p - gam U) (m + 1) (m + 1) E)
  have g₁ := S.gram (gam U) (gam U) (m + 1) (o + 1) (o + 1) Y hγ hγ hj hj hY
  have g₂ := S.gram (gam U) (lam • indicatorPr p - gam U) (m + 1) (o + 1) (o + 1) Y hγ hγ' hj hj hY
  rw [min_self] at g₁ g₂
  have key : (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * wtMass p (gam U)) =
      ((o + 1 : ℕ) : ℝ) * wtInner p (gam U) (gam U) + ((o + 1 : ℕ) : ℝ) * wtInner p (gam U)
          (lam • indicatorPr p - gam U) := by
    rw [← mul_add, mesEqLam hγ ok.le]
    ring
  change (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * wtMass p (gam U)) ≤ _
  linarith

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

namespace LamSubmodCond_11
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} [W.IsDense] {D : DigMod W} (S : PrSys D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem gam5 (ok : SrLam p (gam U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (g : ResGeo.MixRen) {a : VecPow p m}
    (ha : SgRk a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.wittLow (gam U) lam ι (isHomMap a i) = S.G (gam U) (m + 1) i (ResGeo.moveVar g (isHomE ι a)) := by
  rw [S.lamEqVec (smSingleton a i), S.wittEqAdd ok.pf ha hi, (S.eqvReflMat ok.pf hi).eqv g _ (lowDepends ha)]

theorem existsAtTopGam (hU : IsOpen U) (hI : U ⊆ windowRange p) (ok : SrLam p (gam U) lam) {o : ℕ} (ι : ℕ ↪ ℕ)
    {a : VecPow p o}
    (ha : a 0 = 1) (N' : MatMod W.M) (hu : N'.up = S.wittLow (gam U) lam ι (eval2 (bVec 0 : VecPow p o)))
    (hd : N'.degEv = S.wittLow (gam U) lam ι (hyp (1 : stabPow p o) 0)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, N'.TorH p D c (S.wittLow (gam U) lam ι (eval2 a)) := by
  obtain ⟨Ω, X, φ, hφ, e⟩ := S.gam4 hU hI ok o ι
  have hN : N' = (X.nlA 0).map hφ := MatMod.ext
    (by rw [hu, ← e _ (.inl (Submodule.fg_span_singleton _)), ← X.aevalId2L]; rfl)
    (by rw [hd, ← e _ (.inr (filterNeTop _ _)), ← X.smBdEq]; rfl)
  obtain ⟨c, hc⟩ := X.srFinsupp ha
  refine ⟨c, hc.mono fun D hD => ?_⟩
  rw [hN, ← e _ (.inl (Submodule.fg_span_singleton _))]
  exact (MatMod.TorH.isHomIff2 hφ).2 (hD ())

end LamSubmodCond_11

open LamSubmodCond_11 in
/-- 逐点验证条件 LamSubmodCond_11。 -/
theorem lamElimBind : LamSubmodCond_11 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c Za N' _ hred _ hMulEqDivMulLeSelf lamHunif_5
  have hle : o + 1 ≤ m + 1 := ho
  set I := ({elimBind p o ι 1, elimBind p m ι 1} : Finset _)
  have hPolyEqEqBy_2 : ResGeo.LocU fun ω => ResGeo.lowDigits p (o + 1) (isHomE ι (bVec 1 : VecPow p m) ω) := by
    have := (smSF (ι := ι) (l := 1) (m := m)).comp
      (ResGeo.cardEqSubtype (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (o + 1)))).toAddMonoidHom
        (ZMod.castHom_surjective (pow_dvd_pow p hle)))
    simp only [ResGeo.polyEqMod hle]
    exact this
  obtain ⟨g, hg, hgvImpl⟩ := ResGeo.conj (Z := isHomE ι (bVec 1 : VecPow p o))
    (Z' := fun ω => ResGeo.lowDigits p (o + 1) (isHomE ι (bVec 1 : VecPow p m) ω)) (I := I)
    (dependsSF (by simp [I]))
    (fun _ _ h => congrArg (ResGeo.lowDigits p (o + 1)) (dependsSF (by simp [I]) h))
    (ResGeo.ExpDep.bothA smSF hPolyEqEqBy_2)
  have hd : Disjoint {elimBind p o ι 0} I := Finset.disjoint_singleton_left.2 (by
    simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => zero_ne_one (ι.injective (congrArg Prod.snd e)),
      fun e => zero_ne_one (ι.injective (congrArg Prod.snd e))⟩)
  have hLocEq_12 : ResGeo.moveVar g (isHomE ι (bVec 0 : VecPow p o)) = isHomE ι (bVec 0) :=
    IsAlgZero.PrimeNeZeroCond_16.locEqZ_3 hg hd (dependsSF (Finset.mem_singleton_self _))
  set a : VecPow p o := bVec 0 + (p : ZMod (p ^ (o + 1))) ^ c • bVec 1
  have ha : a 0 = 1 := by simp [a]
  have hy : S.G (gam U) (o + 1) (o + 1) (fun ω =>
      ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
      isHomE ι (bVec 1 : VecPow p m) ω)) = g • S.wittLow (gam U) lam ι (eval2 a) := by
    rw [show eval2 a = isHomMap a (o + 1) from (addEqSpan a).symm,
        gam5 S ok ι g (isUnitOneLike ha) le_rfl]
    congr 1
    funext ω
    have e0 := congrFun hLocEq_12 ω
    have e1 := congrFun hgvImpl ω
    have ez := congrFun hred ω
    simp only [ResGeo.moveVar, Function.comp_apply] at e0 e1 ez ⊢
    simp only [a, isHomE, ResGeo.fmEqSym, ResGeo.mulEqMvP] at e0 e1 ⊢
    have hp : ResGeo.lowDigits p (o + 1) ((p : ZMod (p ^ (m + 1))) ^ c) =
        (p : ZMod (p ^ (o + 1))) ^ c := by
      rw [ResGeo.polyEqMod hle, map_pow, map_natCast]
    rw [ResGeo.polyId2L hle, ResGeo.polyIdL hle, ez, e0, e1, hp]
  have up := (IsAlgZero.lamAevalEq p W Dg S U lam o hU hI ok ι 0 (o + 1) le_rfl).2 g I hg hd
  have degEv := (lamSubmodSubfield p W Dg S U lam o ι 0 hU hI ok).2 g I hg hd
  have hfix : N'.map (W.rank_act g) = N' := MatMod.ext (by show g • N'.up = N'.up; rw [hMulEqDivMulLeSelf]; exact up)
    (by show g • N'.degEv = N'.degEv; rw [lamHunif_5]; exact degEv)
  obtain ⟨c', hc'⟩ := existsAtTopGam S hU hI ok ι ha N' hMulEqDivMulLeSelf lamHunif_5
  refine ⟨c', hc'.mono fun D hD => ?_⟩
  have key := (MatMod.TorH.isHomIff2 (W.rank_act g)).2 hD
  rw [hfix] at key
  rw [hy]
  exact key

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

namespace ArithAllDegreesFormCond_56
variable {p : ℕ} [Fact p.Prime]

theorem matrixFinrank_2 [NeZero p] (y : WittVectorSubfieldCarrier p) : IsFrame (matrixFinrank y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [matrixFinrank] at this

end ArithAllDegreesFormCond_56

end Arithmetic.AllDegreesForm.ModuleRealization

end

end
end

/- P.M62413 -/
section
section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

open ArithAllDegreesFormCond_56 in
/-- 分情况证明条件 ArithAllDegreesFormCond_58。 -/
theorem limLevels : ArithAllDegreesFormCond_58 := by
  intro lim mvPIffEval levels faceAux p _ _ W _ D S U lam m hU hI ok o ho ξ finIdx ι Za c t hξ hAevalIffEval hred
      hoff hunif
  -- 按条件 hc 是否成立分支。
  by_cases hc : o + 1 ≤ c ∨ t = 0
  · refine mvPIffEval p W D S U lam m hU hI ok o ho ξ finIdx hξ hAevalIffEval _ _ hunif (matrixFinrank_2 _) fun k => ?_
    cases k
    · exact ⟨1, by simp [matrixFinrank]⟩
    · refine ⟨0, ?_⟩
      simp only [matrixFinrank, Matrix.of_apply, ite_true, Int.cast_zero, sub_zero]
      rcases hc with hc | hc
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hc) _
      · simp [hc]
  push Not at hc
  obtain ⟨hc, ht⟩ := hc
  have hcoAux : c ≤ o := Nat.lt_succ_iff.1 hc
  set u : (PFC p)ˣ := Units.mk0 t ht
  set X := isHomE ι (bVec 1 : VecPow p m)
  set V := submodZMod_20 Za X 0 with hV
  set V' : Bool → MSS → ZMod (p ^ (o + 1)) := fun b ω => ResGeo.lowDigits p (o + 1) (V b ω) with hV'
  set e : Unit × Fin (m + 1) → ℝ≥0 := Pi.single ((), ⟨o, ho⟩) 1
  set e' : Unit × Fin (o + 1) → ℝ≥0 := Pi.single ((), Fin.last o) 1 with heAux
  set finsuppStrictBd : Matrix Unit Bool (WittVectorSubfieldCarrier p) := matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c) with hw0
  have hHunifEq : LocU fun ω b => V' b ω := polyIdGt hunif (k := fun _ => o + 1) fun _ => by omega
  obtain ⟨⟨N, hN, hNu, hNdImpl⟩, N', hN', hMulEqDivMulLeSelf, lamHunif_5⟩ :=
    levels p W D S U lam m hU hI ok o ho ξ finIdx ι Za hξ hAevalIffEval hred hoff hunif
  obtain ⟨C, hC⟩ := faceAux p W D S U lam m hU hI ok o ho ι c u Za N N' hcoAux hred hunif hNu hNdImpl
      hMulEqDivMulLeSelf lamHunif_5
  have hint : finIdx V' finsuppStrictBd e' = ξ V finsuppStrictBd e :=
    mvPIffEval p W D S U lam m hU hI ok o ho ξ finIdx hξ hAevalIffEval V finsuppStrictBd hunif (matrixFinrank_2 _) fun k => by
      cases k
      · exact ⟨1, by simp [hw0, matrixFinrank]⟩
      · exact ⟨(p : ℤ) ^ c, by simp [hw0, matrixFinrank]⟩
  have hy : finIdx V' finsuppStrictBd e' = S.G (gam U) (o + 1) (o + 1)
      (fun ω => ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)) := by
    set L : Bool → ℤ := fun b => if b then (p : ℤ) ^ c else 1 with hL
    have hL1Aux : L false = 1 := rfl
    have mulLeAdd : (Matrix.of fun (_ : Unit) β => ((L β : ℤ) : WittVectorSubfieldCarrier p)) = finsuppStrictBd := by
      ext _ b
      cases b <;> simp [hL, hw0, matrixFinrank]
    have hY := RuleZeroHomTheory.zModGt_12 hHunifEq L hL1Aux
    rw [← mulLeAdd, RuleZeroHomTheory.matrixEqZMod hAevalIffEval.2 hHunifEq L hL1Aux, heAux, S.finsupp3 ok.pf hY,
        Fin.val_last]
    congr 1
    funext ω
    have hle : o + 1 ≤ m + 1 := by omega
    simp only [Fintype.sum_bool, hL, hV', hV, submodZMod_20, ite_true, Bool.false_eq_true, ite_false,
        zero_mul, add_zero,
      Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [ResGeo.polyId2L hle, ResGeo.polyIdL hle, ResGeo.polyEqMod hle (_ ^ c), map_pow,
        map_natCast]
    ring
  have htu : ((u : (PFC p)ˣ) : PFC p) = t := rfl
  have hx : AtTopCond_2 p (fun D => sgSub (N.tor p D (adjoinRoot D u)) • S.G (gam U) (o + 1) (o + 1)
      (fun ω => ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ V (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)) e) := by
    have h : AtTopCond_2 p (fun D => sgSub (N.tor p D (adjoinRoot D u)) • ξ V finsuppStrictBd e)
        (ξ V (matrixAux_90 true u finsuppStrictBd) e) :=
      hN.2 finsuppStrictBd e u (matrixFinrank_2 _)
    have hscAux : matrixAux_90 true u finsuppStrictBd = matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b <;> simp [matrixAux_90, hw0, matrixFinrank, htu, mul_comm]
    rw [hscAux, ← hint, hy] at h
    exact h
  have hx' : AtTopCond_2 p (fun D => sgSub (N'.tor p D (adjoinRoot D u⁻¹)) • S.G (gam U)
      (o + 1) (o + 1)
      (fun ω => ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (finIdx V' (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)) e') := by
    have h : AtTopCond_2 p (fun D => sgSub (N'.tor p D (adjoinRoot D u⁻¹)) • finIdx V' finsuppStrictBd e')
        (finIdx V' (matrixAux_90 false u⁻¹ finsuppStrictBd) e') :=
      hN'.2 finsuppStrictBd e' u⁻¹ (matrixFinrank_2 _)
    have hfr : IsFrame (matrixAux_90 false u⁻¹ finsuppStrictBd) := by
      refine linearIndependent_unique_iff.2 fun h0 => ?_
      have := congrFun h0 false
      simp [matrixAux_90, hw0, matrixFinrank, htu, ht] at this
    have hunit : finIdx V' (Matrix.of fun α l =>
        WittVector.teichmuller p t * matrixAux_90 false u⁻¹ finsuppStrictBd α l) e' =
        finIdx V' (matrixAux_90 false u⁻¹ finsuppStrictBd) e' := hAevalIffEval.2.unit V' (matrixAux_90 false u⁻¹ finsuppStrictBd) e'
            (fun _ => WittVector.teichmuller p t) hHunifEq hfr
      fun _ => (Ne.isUnit ht).map (WittVector.teichmuller p)
    have mulLeAdd : (Matrix.of fun α l => WittVector.teichmuller p t * matrixAux_90 false u⁻¹ finsuppStrictBd α l) =
        matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b
      · simp [matrixAux_90, hw0, matrixFinrank, htu, ← map_mul, mul_inv_cancel₀ ht]
      · simp [matrixAux_90, hw0, matrixFinrank, mul_comm]
    rw [← hunit, mulLeAdd, hy] at h
    exact h
  exact RuleZeroHomTheory.yEq_6 lim hx' hx ⟨C, hC⟩

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

def PrimeNeZeroCond_66 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n)
      (ξ : SubmodZModCarrier W n) (κ : ℝ)
    (Z X : MSS → ZMod (p ^ n)) (L : ZMod (p ^ n) → MatMod W.M), BaseSubmodZModBotData ζ ξ κ → BaseSubmodZModRuleData ζ ξ →
    LocU (fun ω b => submodZMod_20 Z X 0 b ω) → (∀ z, MatrixSubfieldCond ζ ξ (submodZMod_20 Z X z) false (L z)) →
    ZModTorCond ξ (submodZMod_20 Z X 0) L

def PrimeNeZeroCond_64 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n)
    (V : Bool → MSS → ZMod (p ^ n)) (L : ZMod (p ^ n) → MatMod W.M), p ≠ 2 → BaseSubmodZModRuleData ζ ξ →
    LocU (fun ω b => V b ω) → ZModTorCond ξ V L → ZModMatrixFinrankCond ξ V L

def PrimeNeZeroCond_60 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (m : ℕ) (ζ : BotCases W (m + 1))
      (ξ : SubmodZModCarrier W (m + 1))
    (V : Bool → MSS → ZMod (p ^ (m + 1))) (L : ZMod (p ^ (m + 1)) → MatMod W.M), BaseSubmodZModRuleData ζ ξ →
    LocU (fun ω b => V b ω) → ZModMatrixFinrankCond ξ V L → ∀ (z y : WittVectorSubfieldCarrier p) (a : Unit × Fin (m + 1) → ℝ≥0),
      ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : WittVectorSubfieldCarrier p, (WittVector.frobenius)^[D + m] x = z →
        SuccH (sgSub (ofFnUnits L D x) • ξ V (matrixFinrank y) a) (ξ V (matrixFinrank (y + z)) a) (c / (p : ℝ) ^ D)

def LamSubfieldCond_2 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : SubmodZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p))
      (X : SFModules o Ω (wtInner p (gam U) (gam U)))
    (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ), LamGamCond S U lam o ξ →
    (∀ N, ModulesH N → FMS.mapF φ (hφ Unit) (X.ζ N) = S.wittLow (gam U) lam ι N) →
    LocU (fun ω b => submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0 b ω) ∧
    ∀ z, MatrixSubfieldCond (S.gramEqDet (gam U) (o + 1)) ξ
        (submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) z) false
      ((X.finsuppEqAdd z).map hφ)

def LamSubfieldCond_3 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : SubmodZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p))
      (X : SFModules o Ω (wtInner p (gam U) (gam U)))
    (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ), LamGamCond S U lam o ξ →
    (∀ N, ModulesH N → FMS.mapF φ (hφ Unit) (X.ζ N) = S.wittLow (gam U) lam ι N) →
    ((X.finsuppEqAdd 0).map hφ).up =
      ξ (submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0) (matrixFinrank 0)
          (Pi.single ((), Fin.last o) 1)

def LamGamCond_5 : Prop := PrimeNeZeroCond_3 fun {p} _ _ _ _ S U lam m =>
  (∀ o, ∃ finIdx, LamGamCond S U lam o finIdx) → (LamSubmodCond_2 S U lam m fun _ => True) →
      GamLamCond S U lam →
    ∀ ξ, LamGamCond S U lam m ξ → SubmodZModCond_8 (S.gramEqDet (gam U) (m + 1)) ξ (wtInner p (gam U) (gam U))

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

theorem lamGt_19 (faceAux : PrimeNeZeroCond_66) (zMod_57 : PrimeNeZeroCond_64)
    (product : PrimeNeZeroCond_60) (levels : LamSubfieldCond_2) (base : LamSubfieldCond_3) :
    PrimeNeZeroCond_3 fun S U lam _ => GamLamCond S U lam := by
  intro p _ _ W _ Dg S U lam _ hU hI ok o ξ ι Ω X φ hφ hξ e z
  have odd : p ≠ 2 := by have := S.seven_le; omega
  obtain ⟨valE2, subMemL⟩ := levels p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e
  have T := faceAux p W (o + 1) _ ξ _ (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o))
      (fun y => (X.finsuppEqAdd y).map hφ)
    hξ.2 hξ.1.1 valE2 subMemL
  have subfieldAux_2 := zMod_57 p W (o + 1) _ ξ _ _ odd hξ.1.1 valE2 T
  obtain ⟨c, hc⟩ := product p W o _ ξ _ _ hξ.1.1 valE2 subfieldAux_2 z 0 (Pi.single ((), Fin.last o) 1)
  refine ⟨c, hc.mono fun M hM x hx => ?_⟩
  rw [base p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e]
  simpa using hM x hx

/-- 由 p 推出 LamGamCond_2。 -/
theorem lamFull_3 (faceAux : PrimeNeZeroCond_66) (zMod_57 : PrimeNeZeroCond_64)
    (product : PrimeNeZeroCond_60) (levels : LamSubfieldCond_2) (base : LamSubfieldCond_3)
    (ackGt_2 : LamGamCond_5) :
    LamGamCond_2 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ξ hξ
  exact ackGt_2 p W Dg S U lam m hU hI ok full agree
    (lamGt_19 faceAux zMod_57 product levels base p W Dg S U lam m hU hI ok) ξ hξ

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

namespace PrimeNeZeroCond_66

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def matrixAux_259 (r : ℤ) : Matrix Bool Bool ℤ :=
  Matrix.of fun α β => if α then (if β then 1 else 0) else (if β then r else 1)

omit [Fact p.Prime] in
theorem submodZModEqMatrix_2 (Z X : MSS → ZMod (p ^ n)) (z : ZMod (p ^ n)) :
    submodZMod_20 Z X z = fun α ω => ∑ β, ((matrixAux_259 (z.val : ℤ) α β : ℤ) : ZMod (p ^ n)) * submodZMod_20 Z
        X 0 β ω := by
  funext α ω
  cases α <;> simp [submodZMod_20, matrixAux_259]
  ring

omit [Fact p.Prime] in
theorem submodZModGt_6 {Z X : MSS → ZMod (p ^ n)} (h : LocU fun ω b => submodZMod_20 Z X 0 b ω)
    (z : ZMod (p ^ n)) :
    LocU fun ω b => submodZMod_20 Z X z b ω :=
  h.surjRightInverse fun ω ω' => by
    simp only [funext_iff, Bool.forall_bool, submodZMod_20, zero_mul, add_zero, Bool.false_eq_true,
        ite_false, ite_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2] at h1; exact add_right_cancel h1, h2⟩

omit [NeZero p] in
theorem coeffBasisFun {w : Matrix Unit Bool (WittVectorSubfieldCarrier p)} (h : (w () false).coeff 0 ≠ 0) :
    IsFrame w := by
  refine linearIndependent_unique_iff.2 fun h0 => h ?_
  simpa using congrFun h0 false

omit [NeZero p] in
theorem matrixFinrank_2 (y : WittVectorSubfieldCarrier p) : IsFrame (matrixFinrank y) :=
  coeffBasisFun (by simp [matrixFinrank])

omit [NeZero p] in
theorem matrixFinrankEq_3 (r : ℤ) (s : WittVectorSubfieldCarrier p) :
    matrixFinrank s * (matrixAux_259 r).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixFinrank ((r : WittVectorSubfieldCarrier p) + s) := by
  refine Matrix.ext fun α β => ?_
  cases β <;> simp [Matrix.mul_apply, matrixFinrank, matrixAux_259]
  ring

end PrimeNeZeroCond_66

open PrimeNeZeroCond_66 in
/-- 利用外延性证明条件 PrimeNeZeroCond_66。 -/
theorem pullSubmodZMod : PrimeNeZeroCond_66 := by
  intro p _ _ W n ζ ξ κ Z X L hF _ hU hL z t y a
  have mvPolyEval_44 := submodZModGt_6 hU z
  have pull : ∀ s, ξ (submodZMod_20 Z X z) (matrixFinrank s) a =
      ξ (submodZMod_20 Z X 0) (matrixFinrank ((z.val : WittVectorSubfieldCarrier p) + s)) a := by
    intro s
    have e := hF.pull (submodZMod_20 Z X 0) (matrixAux_259 (z.val : ℤ)) (matrixFinrank s) a hU
      (by rw [submodZModEqMatrix_2 Z X z] at mvPolyEval_44; exact mvPolyEval_44) (matrixFinrank_2 s)
    rw [← submodZModEqMatrix_2, matrixFinrankEq_3] at e
    simpa using e
  have hframe : IsFrame (matrixAux_90 false t (matrixFinrank (y - (z.val : WittVectorSubfieldCarrier p)))) :=
    coeffBasisFun (by simp [matrixAux_90, matrixFinrank])
  have e1 : ξ (submodZMod_20 Z X 0) (matrixFinrank y) a =
      ξ (submodZMod_20 Z X z) (matrixFinrank (y - (z.val : WittVectorSubfieldCarrier p))) a := by
    rw [pull, add_sub_cancel]
  have e2 : ξ (submodZMod_20 Z X 0) (matrixFinrank ((z.val : WittVectorSubfieldCarrier p) + WittVector.teichmuller p
      ((t⁻¹ : (PFC p)ˣ) : PFC p) *
      (y - (z.val : WittVectorSubfieldCarrier p)))) a = ξ (submodZMod_20 Z X z)
          (matrixAux_90 false t (matrixFinrank (y - (z.val : WittVectorSubfieldCarrier p)))) a := by
    rw [← pull, ← hF.unit (submodZMod_20 Z X z) _ a
        (fun _ => WittVector.teichmuller p ((t⁻¹ : (PFC p)ˣ) : PFC p)) mvPolyEval_44 hframe
      fun _ => (Units.isUnit _).map (WittVector.teichmuller p)]
    congr 1
    ext α β
    cases β
    · simp [matrixAux_90, matrixFinrank, ← mul_assoc, ← map_mul]
    · simp [matrixAux_90, matrixFinrank]
  have h := (hL z).2 _ a t (matrixFinrank_2 (y - (z.val : WittVectorSubfieldCarrier p)))
  beta_reduce at h ⊢
  rw [← e1, ← e2] at h
  exact h

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC ResGG)

namespace PrimeNeZeroCond_64

theorem hcFilterUpwardsGt {p : ℕ} {L : Type} [CRL L] {e f : ℕ → sg17 L} {x : ℕ → L2F L}
    {y z : L2F L}
    (h : AtTopCond_2 p (fun D => e D • x D) y) (h' : AtTopCond_2 p (fun D => f D • y) z) :
    AtTopCond_2 p (fun D => f D • e D • x D) z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD'
  exact add_div c c' _ ▸ (hD.smul (f D)).trans hD'

variable {p : ℕ} [Fact p.Prime]

theorem wittVec42 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : PFC p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : PFC p) * WittVector.teichmuller p (-1 : PFC p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  refine (mul_self_eq_one_iff.1 sq).resolve_left fun h => ?_
  have h0 := congrArg (fun x : WittVectorSubfieldCarrier p => x.coeff 0) h
  simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have two : ((2 : ℕ) : PFC p) = 0 := by push_cast; linear_combination -h0
  have dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (PFC p) p 2).1 two
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 dvd)

theorem adjoinRootEq_3 (D : ℕ) : adjoinRoot D (-1 : (PFC p)ˣ) = -1 :=
  Units.ext (by simp [adjoinRoot])

variable {W : ResGG p} {n : ℕ}

theorem torEqTor (L : ZMod (p ^ n) → MatMod W.M) (D : ℕ) (w : ZMod (p ^ n)) (u : (PFC p)ˣ) :
    sgSub (torUnits L D w (subfieldAux_7 D (u : PFC p))) =
      sgSub ((L 0).tor p D (adjoinRoot D u⁻¹)) * sgSub ((L (w * 2⁻¹)).tor p D (adjoinRoot D (-1))) *
        sgSub ((L 0).tor p D (adjoinRoot D (-1))) * sgSub ((L 0).tor p D (adjoinRoot D u)) := by
  have h : subfieldAux_7 D (u : PFC p) ≠ 0 := (adjoinRoot D u).ne_zero
  have hu : Units.mk0 (subfieldAux_7 D (u : PFC p)) h = adjoinRoot D u := Units.ext rfl
  have hi : adjoinRoot D u⁻¹ = (adjoinRoot D u)⁻¹ := map_inv (Units.map _) u
  unfold torUnits
  simp only [h, ↓reduceDIte]
  rw [hu, torZMod, hi, adjoinRootEq_3]
  simp only [map_mul, map_inv, mul_assoc]

end PrimeNeZeroCond_64

open PrimeNeZeroCond_64 in
/-- 分情况证明条件 PrimeNeZeroCond_64。 -/
theorem hruleOfForall : PrimeNeZeroCond_64 := by
  intro p _ _ W n ζ ξ V L hp hrule hU hT w t y a
  -- 按条件 ht 是否成立分支。
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, .of_forall fun D => ?_⟩
    have root : subfieldAux_7 D (0 : PFC p) = 0 := map_zero _
    beta_reduce
    simp only [root, torEqOne, map_one, one_smul, zero_div, WittVector.teichmuller_zero, zero_mul,
        (add_zero)]
    exact SuccH.reflA _ le_rfl
  · set u := Units.mk0 t ht
    have step := hcFilterUpwardsGt (hcFilterUpwardsGt
        (hcFilterUpwardsGt (hT 0 u y a) (hT 0 (-1) _ a))
      (hT (w * 2⁻¹) (-1) _ a)) (hT 0 u⁻¹ _ a)
    convert step using 1
    · funext D
      rw [show t = (u : PFC p) from rfl, torEqTor, mul_smul, mul_smul, mul_smul]
    · have hframe : IsFrame (matrixFinrank (y + WittVector.teichmuller p t * (w.val : WittVectorSubfieldCarrier p))) := by
        refine linearIndependent_unique_iff.2 fun h => ?_
        have h1 := congrFun h false
        simp [matrixFinrank] at h1
      refine hrule.congr V _ _ a hU hframe fun _ l => ?_
      cases l
      · simp [matrixFinrank]
      · simp only [matrixFinrank, Matrix.of_apply, ite_true, ZMod.val_zero, Nat.cast_zero, sub_zero,
            zero_add, inv_inv,
          Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, inv_neg, inv_one,
              wittVec42 hp]
        rw [show (u : PFC p) = t from rfl]
        have hTT : WittVector.teichmuller p t * WittVector.teichmuller p t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one]
        have hw : (p : WittVectorSubfieldCarrier p) ^ n ∣ (w.val : WittVectorSubfieldCarrier p) - 2 * ((w * 2⁻¹).val : WittVectorSubfieldCarrier p) := by
          have hcop : Nat.Coprime 2 (p ^ n) :=
            ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp)).pow_right n
          have h2 : (2 : ZMod (p ^ n)) * 2⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hcop
          have hz : (((w.val : ℤ) - 2 * ((w * 2⁻¹).val : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by
            push_cast
            simp only [ZMod.natCast_val, ZMod.cast_id', id]
            rw [mul_left_comm, h2, mul_one, sub_self]
          have hd := map_dvd (Int.castRingHom (WittVectorSubfieldCarrier p))
              ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
          rw [Int.coe_castRingHom] at hd
          push_cast at hd
          exact hd
        convert hw.mul_left (WittVector.teichmuller p t) using 1
        linear_combination (-y) * hTT

end Arithmetic.AllDegreesForm.ModuleRealization

end

end
end

/- P.M81718 -/
section
section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)

namespace PrimeNeZeroCond_60

variable {p : ℕ} [Fact p.Prime]

theorem frobeniusEquivEqS (j : ℕ) (s : PFC p) :
    (frobeniusEquiv (PFC p) p).symm^[j] (s ^ p ^ j) = s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, ih, ← frobenius_def,
        frobeniusEquiv_symm_apply_frobenius]

theorem wittEqCoeff13 (k j : ℕ) (x : WittVectorSubfieldCarrier p) :
    ((WittVector.frobenius : WittVectorSubfieldCarrier p →+* WittVectorSubfieldCarrier p)^[k] x).coeff j = x.coeff j ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   ← pow_succ]

theorem frobeniusEquivEqCoeff {m D j : ℕ} (hj : j ≤ m) {x z : WittVectorSubfieldCarrier p}
    (hx : (WittVector.frobenius : WittVectorSubfieldCarrier p →+* WittVectorSubfieldCarrier p)^[D + m] x = z) :
    subfieldAux_7 D ((frobeniusEquiv (PFC p) p).symm^[j] (z.coeff j)) = x.coeff j ^ p ^ (m - j) := by
  rw [subfieldAux_7, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hx,
    wittEqCoeff13, ← pow_mul, ← pow_add,
    show D + m = m - j + D + j by omega, pow_add, pow_mul, frobeniusEquivEqS]

theorem zModEqPow_10 {n j : ℕ} (hj : j < n) : (((p : ZMod (p ^ n)) ^ j).val : WittVectorSubfieldCarrier p) =
    (p : WittVectorSubfieldCarrier p) ^ j := by
  rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt
      (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj),
    Nat.cast_pow]

theorem matrixFinrank_2 [NeZero p] (y : WittVectorSubfieldCarrier p) : IsFrame (matrixFinrank y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h0 := congrFun h false
  simp [matrixFinrank] at h0

variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ξ : SubmodZModCarrier W n}
  {V : Bool → MSS → ZMod (p ^ n)}
  {L : ZMod (p ^ n) → MatMod W.M}

/-- 构造满足维特向量条件的 c。 -/
theorem atTopGtProd (hU : ZModMatrixFinrankCond ξ V L) (a : Unit × Fin n → ℝ≥0)
    (l : List (ZMod (p ^ n) × PFC p)) (y : WittVectorSubfieldCarrier p) :
    ∃ c : ℝ, ∀ᶠ D in atTop, SuccH (sgSub (l.map fun q => torUnits L D q.1 (subfieldAux_7 D q.2)).prod • ξ V
        (matrixFinrank y) a)
      (ξ V (matrixFinrank (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : WittVectorSubfieldCarrier p)).sum)) a)
          (c / (p : ℝ) ^ D) := by
  induction l generalizing y with
  | nil => exact ⟨0, .of_forall fun D => by simpa using SuccH.reflA _ le_rfl⟩
  | cons q l ih =>
    obtain ⟨c₁, h₁⟩ := ih y
    obtain ⟨c₂, h₂⟩ := hU q.1 q.2 (y + (l.map fun q =>
        WittVector.teichmuller p q.2 * (q.1.val : WittVectorSubfieldCarrier p)).sum) a
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with D hPowBd73 hPowBd75
    rw [List.map_cons, List.prod_cons, map_mul, mul_smul, List.map_cons, List.sum_cons, add_div,
      show ∀ u v : WittVectorSubfieldCarrier p, y + (u + v) = y + v + u from fun u v => by ring]
    exact (hPowBd73.smul _).trans hPowBd75

end PrimeNeZeroCond_60

open PrimeNeZeroCond_60 in
/-- 逐点验证条件 PrimeNeZeroCond_60。 -/
theorem subfieldFrobeniusEquiv : PrimeNeZeroCond_60 := by
  intro p _ _ W m ζ ξ V L hT hV hU z y a
  set t : ℕ → PFC p := fun j => (frobeniusEquiv (PFC p) p).symm^[j] (z.coeff j) with ht
  obtain ⟨c, hc⟩ := atTopGtProd hU a (List.ofFn fun j : Fin (m + 1) =>
      ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)) y
  have sum_eq : ((List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)).map
      fun q => WittVector.teichmuller p q.2 * (q.1.val : WittVectorSubfieldCarrier p)).sum =
      ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : WittVectorSubfieldCarrier p) ^ i := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun (j : Fin (m + 1)) _ => by rw [zModEqPow_10 j.2],
      Fin.sum_univ_eq_sum_range (fun i => WittVector.teichmuller p (t i) * (p : WittVectorSubfieldCarrier p) ^ i)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have sumEqMatrix_2 : ξ V (matrixFinrank (y + z)) a =
      ξ V (matrixFinrank (y + ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : WittVectorSubfieldCarrier p) ^ i)) a := by
    refine hT.congr V _ _ a hV (matrixFinrank_2 _) fun _ b => ?_
    cases b
    · simp [matrixFinrank]
    · simpa [matrixFinrank, ht] using WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff z m
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  rw [sumEqMatrix_2, ← sum_eq]
  convert hD using 3
  rw [ofFnUnits, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, ht, frobeniusEquivEqCoeff (Nat.lt_succ_iff.1 j.2) hx,
      Nat.add_sub_cancel]

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

variable {p o : ℕ}

private theorem submodZModGt_6 [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    LocU (fun ω b => submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0 b ω) := by
  have h := (matModGt (ι := ι) (1 : stabPow p o) 2).comp
    (ResGeo.uniqueSymmApply (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [submodZMod_20, ResGeo.column, Equiv.arrowCongr, finTwoEquiv]

private theorem updateEqSubmodZMod (ι : ℕ ↪ ℕ) (z : ZMod (p ^ (o + 1))) :
    Function.update (fun k : Bool => isHomE ι (bVec k.toNat : VecPow p o)) false
      (isHomE ι (∑ k : Bool, (if k then z else 1) • bVec k.toNat : VecPow p o)) =
      submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) z := by
  funext b ω
  simp only [Fintype.sum_bool, isHomE, ResGeo.fmEqSym, ResGeo.mulEqMvP]
  cases b <;> simp [submodZMod_20, add_comm]

private theorem smEqEval (z : ZMod (p ^ (o + 1))) :
    isHomMap (bVec 0 + z • bVec 1 : VecPow p o) (o + 1) =
             eval2 (∑ k : Bool, (if k then z else 1) • bVec k.toNat : VecPow p o) := by
  simp [isHomMap, eval2, add_comm]

/-- 利用外延性证明条件 LamSubfieldCond_2。 -/
theorem lamToNat : LamSubfieldCond_2 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ val
  refine ⟨submodZModGt_6 ι, fun z => ?_⟩
  let i : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
  obtain ⟨N, hN, up, degEv⟩ := hξ.1.2 ι i false (fun k => if k then z else 1) rfl
  have hNX : N = (X.finsuppEqAdd z).map hφ := by
    refine MatMod.ext ?_ ?_
    · rw [up]
      change _ = isHomA hφ (X.finsuppEqAdd z).up
      rw [SFModules.algEqRk, isHomA, val _ (.inl (smSingleton _ _)), smEqEval]
      rfl
    · rw [degEv]
      change _ = isHomA hφ (X.finsuppEqAdd z).degEv
      rw [SFModules.stabEq2, isHomA, val _ (.inr (filterNeTop _ _))]
      rfl
  rw [← hNX, ← updateEqSubmodZMod ι z]
  exact hN

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

private theorem submodZModGt_12 {p o : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    LocU (fun ω b => submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0 b ω) := by
  have h := ResGeo.LocU.comp (matModGt (ι := ι) (1 : stabPow p o) 2)
    (ResGeo.uniqueSymmApply (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [submodZMod_20, Equiv.arrowCongr, ResGeo.column] <;> rfl

/-- 逐点验证条件 LamSubfieldCond_3。 -/
theorem lamGam : LamSubfieldCond_3 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ hX
  have hupAux : ((X.finsuppEqAdd 0).map hφ).up = S.G (gam U) (o + 1) (o + 1) (isHomE ι (bVec 0 : VecPow p o)) := by
    show isHomA hφ (X.finsuppEqAdd 0).up = _
    rw [X.algEqRk, zero_smul, add_zero]
    refine (hX _ (.inl (smSingleton _ _))).trans ?_
    rw [S.lamEqVec (smSingleton _ _), S.wittEqAdd ok.pf smSF7 le_rfl]
  rw [hupAux]
  have hE : LocU fun ω (_ : Unit) => isHomE ι (bVec 0 : VecPow p o) ω :=
    ResGeo.LocU.comp (lowDepends smSF7) (ResGeo.uniqueSymmApply (Equiv.funUnique Unit _).symm)
  have hvar : (fun (α : Unit) ω => ∑ β, (((Matrix.of fun (_ : Unit) (b : Bool) =>
      if b then (0 : ℤ) else 1) α β :
      ℤ) : ZMod (p ^ (o + 1))) * submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0 β ω) =
      fun _ => isHomE ι (bVec 0 : VecPow p o) := by
    funext α ω
    simp [submodZMod_20]
  have hframe : IsFrame (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    simpa using congrFun h ()
  have hpullImpl := hξ.2.pull (A := Unit) (σ := Unit)
    (submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0)
    (Matrix.of fun _ b => if b then 0 else 1) 1 (Pi.single ((), Fin.last o) 1)
        (submodZModGt_12 ι)
    (by rw [funext fun ω => funext fun α => congrFun (congrFun hvar α) ω]; exact hE) hframe
  have mulLeAdd : (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) *
      (Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1).map
      (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixFinrank 0 := by
    ext _ b
    cases b <;> simp [matrixFinrank]
  have hbase : ξ (fun _ : Unit => isHomE ι (bVec 0 : VecPow p o)) (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p))
      (Pi.single ((), Fin.last o) 1) =
      S.G (gam U) (o + 1) (o + 1) (isHomE ι (bVec 0 : VecPow p o)) := by
    refine (hξ.2.base _ _ hE).trans ?_
    rw [S.finsupp3 ok.pf hE, Fin.val_last]
  refine hbase.symm.trans ((congrArg (fun Z : Unit → MSS → ZMod (p ^ (o + 1)) =>
    ξ Z (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) (Pi.single ((), Fin.last o) 1)) hvar.symm).trans
        (hpullImpl.trans ?_))
  exact congrArg (fun w : Matrix Unit Bool (WittVectorSubfieldCarrier p) =>
    ξ (submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0) w
        (Pi.single ((), Fin.last o) 1)) mulLeAdd

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

section Blocks
open APF.ResGeo
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {Dg : DigMod W} [W.IsDense] (S : PrSys Dg) {U : Set ℝ}
  {lam : ℝ≥0}
  (ok : SrLam p (gam U) lam)
include ok

private theorem gam5 {m : ℕ} (ι : ℕ ↪ ℕ) (g : ResGeo.MixRen) {a : VecPow p m}
    (ha : SgRk a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.wittLow (gam U) lam ι (isHomMap a i) =
        S.G (gam U) (m + 1) i (moveVar g (isHomE ι a)) := by
  rw [S.lamEqVec (smSingleton a i), S.wittEqAdd ok.pf ha hi, (S.eqvReflMat ok.pf hi).eqv g _ (lowDepends ha)]

private theorem matEqZero51 {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : sr5 p m}
    {N' : sr5 p m'}
    (hN : ModulesH N) (hN' : ModulesH N') : cPair (S.wittLow (gam U) lam ι N) (S.wittLow (gam U) lam ι' N') = 0 :=
  let ⟨_, _, on⟩ := S.lamIm ok hN
  let ⟨_, _, hcovA⟩ := S.lamIm ok hN'
  ResGeo.matEqZero6 (disjointA h _ _ _ _) (S.lamIm ok hN).1 on hcovA

variable [NeZero p]

private theorem gam16 {m n : ℕ} (hm : m < n) {L : MSS → ZMod (p ^ n)}
    (hL : LocU fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (gam U) (m + 1) (i + 1) (ResGeo.lowDigits p (m + 1) ∘ L) =
      S.gramEqDet (gam U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.finsupp3 ok.pf hL, ← S.addFilterEq (Nat.succ_le_succ hi) hm]

/-- 给出 gam_10 的逐点定义。 -/
private def gam_10 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
    {E : σ × Bool → MSS → ZMod (p ^ n)}
    (hj : ∀ β, j β < n) (hE : LocU fun ω α => E α ω) (ι : σ → ℕ ↪ ℕ) (g : ResGeo.MixRen)
    (sep : ∀ β β' l l', ι β l = ι β' l' → β = β')
    (hg : ∀ β b, moveVar g (ResGeo.coordVar (p ^ (j β + 1)) (ι β (Bool.toNat b))) =
        ResGeo.lowDigits p (j β + 1) ∘ E (β, b))
    (Ω : σ → FMS.{0} (PFC p)) (X : ∀ β, SFModules (j β) (Ω β) (wtInner p (gam U) (gam U)))
    (φ : ∀ β, (Ω β).toSMS.Hom W.M.toSMS) (hφ : ∀ β, FMS.SubAppH (φ β))
    (e : ∀ β N, ModulesH N → FMS.mapF (φ β) (hφ β Unit) ((X β).ζ N) = S.wittLow (gam U) lam (ι β) N) :
    SmModules (S.gramEqDet (gam U) n) (wtInner p (gam U) (gam U)) j E :=
  have val : ∀ β N, ModulesH N → FMS.mapF ((W.act.hom g).comp (φ β)) (((hφ β).comp (W.rank_act g)) Unit)
      ((X β).ζ N) =
      g • S.wittLow (gam U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  { Ω := Ω, X := X, φ := fun β => (W.act.hom g).comp (φ β), logAbs := fun β => (hφ β).comp (W.rank_act g)
    suppE := fun β β' N N' ne hN hN' => by
      rw [val β N hN, val β' N' hN', mat11]
      exact matEqZero51 S ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
    zMod_27 := fun β y i hi => by
      rw [val β _ (.inl (smSingleton _ _)), gam5 S ok _ g (smSF16 _) (Nat.succ_le_succ hi),
        ← gam16 S ok (hj β) (addGt26 hE β y) hi]
      congr 1
      funext ω
      have Z := congrFun (hg β false) ω
      have X := congrFun (hg β true) ω
      simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
      simp only [isHomE, fmEqSym, mulEqMvP, finsuppEqCoord, Function.comp_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul,
        ResGeo.polyId2L (hj β), ResGeo.polyIdL (hj β), Z, X]
    pairA := fun β i hi => by
      rw [val β _ (.inl (smSingleton _ _)), gam5 S ok _ g smSF19 (Nat.succ_le_succ hi),
        ← gam16 S ok (hj β) (amHomGt hE β) hi, isHomE, finsuppEqCoord, ← hg β true, Bool.toNat_true] }

end Blocks

section Action
variable {p : ℕ} [Fact p.Prime]

private theorem matrixFinrank_2 (z : WittVectorSubfieldCarrier p) : IsFrame (matrixFinrank z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [matrixFinrank] at this

private theorem linearIndependentUniqueIff {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : WittVectorSubfieldCarrier p) :
    IsFrame (matrixAux_177 β z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h (β, false)
  simp [matrixAux_177] at this

private def comapEqVal {σ : Type} [DecidableEq σ] (β : σ) : Matrix Bool (σ × Bool) ℤ :=
  fun b α => if α = (β, b) then 1 else 0

private theorem matrixFinrankCast {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : WittVectorSubfieldCarrier p) :
    matrixFinrank z * (comapEqVal β).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixAux_177 β z := by
  refine Matrix.ext fun u ⟨γ, b⟩ => ?_
  by_cases h : γ = β <;> cases b <;> simp [Matrix.mul_apply, matrixFinrank, matrixAux_177, comapEqVal, h]

private theorem zMod52 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} (β : σ)
    (Z : σ × Bool → MSS → ZMod q)
    (b : Bool) (ω : MSS) : ∑ α, ((comapEqVal β b α : ℤ) : ZMod q) * Z α ω = Z (β, b) ω := by
  simp [comapEqVal]

end Action

/-- 逐点验证条件 LamGamCond_5。 -/
theorem lamFull : LamGamCond_5 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ackGt_2 ξ hξ σ _ _ j hj E hE
  obtain ⟨ι, g, sep, hg⟩ := pairwiseGtDisjoint hj hE
  choose Ω X φ hφ e using fun β => S.gam4 hU hI ok (j β) (ι β)
  refine ⟨gam_10 S ok hj hE ι g sep hg Ω X φ hφ e, fun β z => ?_⟩
  obtain ⟨finIdx, hAevalIffEval⟩ := full (j β)
  obtain ⟨c, hc⟩ := ackGt_2 (j β) finIdx (ι β) (Ω β) (X β) (φ β) (hφ β) hAevalIffEval (e β) z
  have hZImpl : LocU fun ω α => ResGeo.lowDigits p (j β + 1) (E α ω) := polyIdGt hE fun _ => hj β
  have pair27 : LocU fun ω b => ResGeo.lowDigits p (j β + 1) (E (β, b) ω) :=
    hZImpl.comp (ResGeo.cardEqSubtype (AddMonoidHom.pi fun b : Bool =>
      Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ (j β + 1))) (β, b)) fun c =>
        ⟨fun α => if α.1 = β then c α.2 else 0, funext fun b => by simp⟩)
  have hnAux : ∀ b ω, submodZMod_20 (isHomE (ι β) (bVec 0 : VecPow p (j β))) (isHomE (ι β) (bVec 1 : VecPow p (j β))) 0 b
      (g.1.symm ω) =
      ResGeo.lowDigits p (j β + 1) (E (β, b) ω) := fun b ω => by
    have := congrFun (hg β b) ω
    cases b <;> simpa [submodZMod_20, isHomE, ResGeo.finsuppEqCoord] using this
  have hV0 : LocU fun ω b => submodZMod_20 (isHomE (ι β) (bVec 0 : VecPow p (j β)))
      (isHomE (ι β) (bVec 1 : VecPow p (j β))) 0 b ω := by
    convert pair27.locA g⁻¹ using 1
    funext ω b
    simp [← hnAux, Equiv.Perm.inv_def]
  have rhs : ξ E (matrixAux_177 β z) (Pi.single ((), ⟨j β, hj β⟩) 1) =
      g • finIdx (submodZMod_20 (isHomE (ι β) (bVec 0 : VecPow p (j β))) (isHomE (ι β) (bVec 1 : VecPow p (j β))) 0) (matrixFinrank z)
        (Pi.single ((), Fin.last (j β)) 1) := by
    calc ξ E (matrixAux_177 β z) (Pi.single ((), ⟨j β, hj β⟩) 1)
        = finIdx (fun α ω => ResGeo.lowDigits p (j β + 1) (E α ω)) (matrixAux_177 β z)
            (Pi.single ((), Fin.last (j β)) 1) :=
          (agree (j β) (hj β) ξ finIdx hξ hAevalIffEval E (matrixAux_177 β z) hE (linearIndependentUniqueIff β z) trivial).symm
      _ = finIdx (fun α ω => ResGeo.lowDigits p (j β + 1) (E α ω))
          (matrixFinrank z * (comapEqVal β).map (Int.cast : ℤ → WittVectorSubfieldCarrier p))
          (Pi.single ((), Fin.last (j β)) 1) := by rw [matrixFinrankCast]
      _ = finIdx (fun b ω => ∑ α, ((comapEqVal β b α : ℤ) : ZMod (p ^ (j β + 1))) * ResGeo.lowDigits p (j β + 1)
          (E α ω))
          (matrixFinrank z) (Pi.single ((), Fin.last (j β)) 1) :=
          (hAevalIffEval.2.pull _ _ _ _ hZImpl
              (by convert pair27 using 1; funext ω b; exact zMod52 β
                    (fun α ω => ResGeo.lowDigits p (j β + 1) (E α ω)) b ω) (matrixFinrank_2 z)).symm
      _ = finIdx (fun b => moveVar g (submodZMod_20 (isHomE (ι β) (bVec 0 : VecPow p (j β)))
          (isHomE (ι β) (bVec 1 : VecPow p (j β))) 0 b))
          (matrixFinrank z) (Pi.single ((), Fin.last (j β)) 1) := by
          congr 1
          funext b ω
          exact (zMod52 β (fun α ω => ResGeo.lowDigits p (j β + 1) (E α ω)) b ω).trans
              (hnAux b ω).symm
      _ = _ := (hAevalIffEval.2.zMod_5 _ _ _ g hV0 (matrixFinrank_2 z)).symm
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  have opTgt := (isHomIff (W.rank_act g)).2 (hD x hx)
  rw [isHomEqSgSub (W.rank_act g), unitsE _ _ (W.rank_act g)] at opTgt
  beta_reduce
  rw [rhs]
  exact opTgt

end Arithmetic.AllDegreesForm.ModuleRealization

end

end
end

/- P.M91103 -/
section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm

theorem lamCond_4 : LamCond_8 :=
  limStandard lamCoeff lamHunif lamHu lamHunif_2 lamElimBind
      limLevels
    lamCond_3 comapBoundTor lamSubmodSubfield

end Arithmetic.AllDegreesForm.ModuleRealization
end

/- P.M93689 -/
section
section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

namespace PrimeNeZeroCond_65

variable {p : ℕ} [Fact p.Prime]

def matrixAux_559 {A : Type} (a b c d : WittVectorSubfieldCarrier p) (w : Matrix Bool A (WittVectorSubfieldCarrier p)) : Matrix Bool A (WittVectorSubfieldCarrier p) :=
  fun α l => if α then c * w false l + d * w true l else a * w false l + b * w true l

theorem matrixEq_767 {A : Type} (t : WittVectorSubfieldCarrier p) (w : Matrix Bool A (WittVectorSubfieldCarrier p)) :
    matrixAux_190 t w = matrixAux_559 1 t 0 1 w := by
  funext α l
  cases α <;> simp [matrixAux_190, matrixAux_83, matrixAux_559]

/-- 逐点验证 IsFrame (matrixAux_559 a b c d w)。 -/
theorem matrixAux_550 {A : Type} {w : Matrix Bool A (WittVectorSubfieldCarrier p)} (hw : IsFrame w) {a b c d : WittVectorSubfieldCarrier p}
    (h : IsUnit (a * d - b * c)) : IsFrame (matrixAux_559 a b c d w) := by
  have h0 : a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0 ≠ 0 := by
    have := (h.map (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p))).ne_zero
    simpa [map_sub, map_mul] using this
  unfold IsFrame at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have key := hw (fun α => if α then g true * d.coeff 0 + g false * b.coeff 0
      else g true * c.coeff 0 + g false * a.coeff 0) (by
    funext l
    have := congr_fun hg l
    simp only [Fintype.sum_bool, matrixAux_559, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ite_true, Bool.false_eq_true, ite_false] at this ⊢
    linear_combination this)
  have k1A := key true
  have k2A := key false
  simp only [ite_true, Bool.false_eq_true, ite_false] at k1A k2A
  intro α
  cases α
  · have e : g false * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination d.coeff 0 * k2A - c.coeff 0 * k1A
    exact (mul_eq_zero.mp e).resolve_right h0
  · have e : g true * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination a.coeff 0 * k1A - b.coeff 0 * k2A
    exact (mul_eq_zero.mp e).resolve_right h0

variable {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ}
  {A : Type} [Fintype A] [DecidableEq A] {Z : A → MSS → ZMod (p ^ n)}

theorem hMPowZeroEq (hξ : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω))
    {M M' : Matrix Bool A (WittVectorSubfieldCarrier p)}
    (hM : IsFrame M) (a : Bool × Fin n → ℝ≥0) (α γ : Bool) (χ : WittVectorSubfieldCarrier p) (hαγ : α ≠ γ)
    (hlev : ∀ m, subMemL (fun i => a (α, i)) m ≤ subMemL (fun i => a (γ, i)) m)
    (hM' : M' = M.updateRow α (M α + χ • M γ)) : ξ Z M a = ξ Z M' a := by
  subst hM'
  have := hξ.mvPDvdEval Z M a α γ 0 χ hαγ hZImpl hM (fun m => by simpa using hlev m)
  simpa only [pow_zero, one_mul] using this.symm

theorem hMUnitEq (hξ : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω))
    {M M' : Matrix Bool A (WittVectorSubfieldCarrier p)}
    (hM : IsFrame M) (a : Bool × Fin n → ℝ≥0) (u : Bool → WittVectorSubfieldCarrier p) (hu : ∀ α, IsUnit (u α))
    (hM' : M' = Matrix.of fun α l => u α * M α l) : ξ Z M' a = ξ Z M a := by
  subst hM'
  exact hξ.unit Z M a u hZImpl hM hu

theorem subMembershipBound_6 (j : Fin n) (m : ℕ) :
    subMemL (fun i => arithmeticAllDegreesForm_4 j (true, i)) m ≤ subMemL (fun i => arithmeticAllDegreesForm_4 j (false, i)) m := by
  have hr : subMemL (fun i => arithmeticAllDegreesForm_4 j (false, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
    unfold subMemL arithmeticAllDegreesForm_4
    rw [Fintype.sum_eq_single j (fun i hi => by simp [hi])]
    simp
  rw [hr]
  unfold subMemL arithmeticAllDegreesForm_4
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero (fun i _ => by simp; omega)]
    exact zero_le
  · rw [Fintype.sum_eq_single (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin n) (fun i hi => ?_)]
    · simp only
      split_ifs <;> first | rfl | exact zero_le | omega
    · have : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp; omega))
      simp [this]

/-- 逐点验证ξ的等式。 -/
theorem matrixEq_803 (hξ : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω))
    {w : Matrix Bool A (WittVectorSubfieldCarrier p)}
    (hw : IsFrame w) (j : Fin n) {N N' : WittVectorSubfieldCarrier p} (h : IsUnit (N' - N)) :
    ξ Z (matrixAux_190 N w) (arithmeticAllDegreesForm_4 j) = ξ Z (matrixAux_559 1 N 1 N' w) (arithmeticAllDegreesForm_4 j) := by
  set χ : WittVectorSubfieldCarrier p := ↑h.unit⁻¹
  have hχ : χ * (N' - N) = 1 := h.val_inv_mul
  have hIsUnitEqUnit : IsUnit χ := h.unit⁻¹.isUnit
  rw [matrixEq_767]
  calc ξ Z (matrixAux_559 1 N 0 1 w) (arithmeticAllDegreesForm_4 j) = ξ Z (matrixAux_559 1 N χ (χ * N') w) (arithmeticAllDegreesForm_4 j) :=
        hMPowZeroEq (M := matrixAux_559 1 N 0 1 w) hξ hZImpl (matrixAux_550 hw (by simp)) _ true false χ
            (by decide)
          (subMembershipBound_6 j) (by
            funext α l
            cases α
            · simp [matrixAux_559, Matrix.updateRow_apply]
            · simp [matrixAux_559, Matrix.updateRow_apply]
              linear_combination (w true l) * hχ)
    _ = ξ Z (matrixAux_559 1 N 1 N' w) (arithmeticAllDegreesForm_4 j) :=
        hMUnitEq (M := matrixAux_559 1 N 1 N' w) hξ hZImpl
            (matrixAux_550 hw (by convert h using 1; ring)) _ (fun α => if α then χ else 1)
          (fun α => by cases α <;> simp [hIsUnitEqUnit])
          (by
            funext α l
            cases α
            · simp [matrixAux_559]
            · simp [matrixAux_559]
              ring)

theorem matrixEq_536 (hξ : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω))
    {w : Matrix Bool A (WittVectorSubfieldCarrier p)}
    {N N' : WittVectorSubfieldCarrier p} (hM : IsFrame (matrixAux_559 1 N 1 N' w)) (a : Bool × Fin n → ℝ≥0) :
    ξ Z (matrixAux_559 1 N' 1 N w) a = ξ Z (matrixAux_559 1 N 1 N' w) fun q => a (!q.1, q.2) := by
  have e := hξ.sub Z (matrixAux_559 1 N 1 N' w) ⟨(! ·), Bool.not_injective⟩
      (fun q => a (!q.1, q.2)) hZImpl hM
    (fun q hq => absurd ⟨!q.1, by simp⟩ hq)
  rw [e]
  have hsub : (matrixAux_559 1 N 1 N' w).submatrix (⟨(! ·), Bool.not_injective⟩ : Bool ↪ Bool) id =
      matrixAux_559 1 N' 1 N w := by
    funext α l
    cases α <;> simp [matrixAux_559]
  rw [hsub]
  congr 1
  funext q
  simp

theorem addEq_396 (j : Fin n) :
    (arithmeticAllDegreesForm_4 j + fun q => arithmeticAllDegreesForm_4 j (!q.1, q.2)) = arithmeticAllDegreesForm_10 j := by
  funext q
  rcases q with ⟨α, i⟩
  cases α <;> simp [arithmeticAllDegreesForm_4, arithmeticAllDegreesForm_10, add_comm]

/-- 逐点验证ξ的等式。 -/
theorem matrixEq_679 (hξ : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω))
    {w : Matrix Bool A (WittVectorSubfieldCarrier p)}
    (hw : IsFrame w) (j : Fin n) {N N' : WittVectorSubfieldCarrier p} (h : IsUnit (N' - N)) (s : WittVectorSubfieldCarrier p) :
    ξ Z (matrixAux_559 1 N 1 N' w) (arithmeticAllDegreesForm_10 j) = ξ Z (matrixAux_190 s w) (arithmeticAllDegreesForm_10 j) := by
  rw [matrixEq_767]
  calc ξ Z (matrixAux_559 1 N 1 N' w) (arithmeticAllDegreesForm_10 j) = ξ Z (matrixAux_559 1 N 0 (N' - N) w) (arithmeticAllDegreesForm_10 j) :=
        hMPowZeroEq (M := matrixAux_559 1 N 1 N' w) hξ hZImpl
            (matrixAux_550 hw (by convert h using 1; ring)) _ true
          false (-1) (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [matrixAux_559, Matrix.updateRow_apply]
            · simp [matrixAux_559, Matrix.updateRow_apply]
              ring)
    _ = ξ Z (matrixAux_559 1 N 0 1 w) (arithmeticAllDegreesForm_10 j) :=
        hMUnitEq (M := matrixAux_559 1 N 0 1 w) hξ hZImpl (matrixAux_550 hw (by simp)) _
          (fun α => if α then N' - N else 1) (fun α => by cases α <;> simp [h]) (by
            funext α l
            cases α
            · simp [matrixAux_559]
            · simp [matrixAux_559])
    _ = ξ Z (matrixAux_559 1 s 0 1 w) (arithmeticAllDegreesForm_10 j) :=
        hMPowZeroEq (M := matrixAux_559 1 N 0 1 w) hξ hZImpl
            (matrixAux_550 hw (by simp)) _ false true (s - N)
          (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [matrixAux_559, Matrix.updateRow_apply]
              ring
            · simp [matrixAux_559, Matrix.updateRow_apply])

end PrimeNeZeroCond_65

open PrimeNeZeroCond_65 in
/-- 改写后证明条件 PrimeNeZeroCond_65。 -/
theorem isUnitNeg : PrimeNeZeroCond_65 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j N N' s hZImpl hw h
  have h' : IsUnit (N' - N) := by simpa using h.neg
  have hM : IsFrame (matrixAux_559 1 N 1 N' w) := matrixAux_550 hw (by convert h' using 1; ring)
  rw [matrixEq_803 hξ hZImpl hw j h', matrixEq_803 hξ hZImpl hw j h, matrixEq_536 hξ hZImpl hM,
      ← hξ.add Z _ _ _ hZImpl hM,
    addEq_396, matrixEq_679 hξ hZImpl hw j h' s]

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

/-- 逐步推得左端表达式等于 (APF.RMA.box a b)。 -/
private theorem evalEqCons {p : ℕ} [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) {k : ℕ}
    {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N)
    (a b : W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    evalE7 p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = (APF.RMA.box a b) := by
  classical
  have h01Aux : N 0 ≠ N 1 := hN.ne (by simp)
  unfold evalE7
  refine (ResGeo.offRangeEq p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro w hw hw'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hw'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (ResGeo.injInjEq p _ s h01Aux).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

private theorem distBound_164 {p : ℕ} [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) {k : ℕ}
    {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N)
    (z z' : Fin k → W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (evalE7 p N z s) (evalE7 p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold evalE7
  refine (ResGeo.distBd8 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

/-- 逐步推得条件 PrimeNeZeroCond_70。 -/
theorem injectiveZMod_4 : PrimeNeZeroCond_70 := by
  intro p _ _ W k N u s hN
  have hK : Function.Injective (fun v => oneCl (N v : ZMod p)) := fun v w h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have pair27 := evalEqCons W hK (u 0) (u 1) (onePointSubfield_2 s)
  calc dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s)) (APF.RMA.box (u 0) (u 1))
      = dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s))
          (evalE7 p (fun v => oneCl (N v : ZMod p)) u' (onePointSubfield_2 s)) := by rw [pair27]
    _ ≤ ∑ v, dist (u v) (u' v) := distBound_164 W hK u u' _
    _ = ∑ v : Fin k, RMA.radius (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', RMA.radius]

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

namespace ArithAllDegreesFormCond_69

variable {p : ℕ} [Fact p.Prime] {A : Type}

theorem matrixEqCoeff_8 (t : WittVectorSubfieldCarrier p) (w : Matrix Bool A (WittVectorSubfieldCarrier p)) (α : Bool) (l : A) :
    (matrixAux_190 t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
  cases α <;> simp [matrixAux_190, matrixAux_83, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

theorem matrixAux_297 (t : WittVectorSubfieldCarrier p) {w : Matrix Bool A (WittVectorSubfieldCarrier p)} (hw : IsFrame w) :
    IsFrame (matrixAux_190 t w) := by
  unfold IsFrame at *
  rw [Fintype.linearIndependent_iff] at *
  intro g hg
  have key := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have e := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        matrixEqCoeff_8] at e ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at e ⊢
    linear_combination e)
  have h0 : g false = 0 := by simpa using key false
  have h1 : g true = 0 := by simpa [h0] using key true
  intro i
  cases i <;> assumption

theorem isUnitAux_20 {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : WittVectorSubfieldCarrier p) - (b : WittVectorSubfieldCarrier p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (ResGeo.PFC p) (a : ZMod p) =
      algebraMap (ZMod p) (ResGeo.PFC p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (ResGeo.PFC p)).injective e'

end ArithAllDegreesFormCond_69

open ArithAllDegreesFormCond_69

/-- 逐步推得条件 ArithAllDegreesFormCond_69。 -/
theorem hunitDist : ArithAllDegreesFormCond_69 := by
  intro sigma5 fderivAux_19 hclosedAux_3 argumentAux_14 hunitAux_11 p _ _ W n ζ ξ κ _ _ _ _ hSubMemIdeal extAux_5 A _ _ Z w j k N c s hZImpl hw
      hinj hunit
    hc0 hc1 hcle
  show dist (evalE7 p (fun v => oneCl (N v : ZMod p))
      (fun v => c v • ξ Z (matrixAux_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j))
      (onePointSubfield_2 s)) ((∑ v, c v) • ξ Z (matrixAux_190 s w) (arithmeticAllDegreesForm_4 j)) ≤ √(2 * κ)
  have hframe : ∀ t : WittVectorSubfieldCarrier p, IsFrame (matrixAux_190 t w) := fun t => matrixAux_297 t hw
  have sqrtLog_7 : ∀ v, radius (ξ Z (matrixAux_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j)) =
      radius (ξ Z (matrixAux_190 s w) (arithmeticAllDegreesForm_4 j)) := by
    intro v
    have h1 := (fderivAux_19 p W n ζ ξ κ hSubMemIdeal Z (matrixAux_190 (N v : WittVectorSubfieldCarrier p) w) j hZImpl (hframe _)).1
    have h2 := (fderivAux_19 p W n ζ ξ κ hSubMemIdeal Z (matrixAux_190 s w) j hZImpl (hframe s)).1
    exact (pow_left_inj₀ (RMA.valNN _) (RMA.valNN _) two_ne_zero).1 (h1.trans h2.symm)
  obtain ⟨-, g2, contMap⟩ := fderivAux_19 p W n ζ ξ κ hSubMemIdeal Z (matrixAux_190 s w) j hZImpl (hframe s)
  have hNeA : (N 0 : ZMod p) ≠ (N 1 : ZMod p) := fun e => by
    have := congrArg Fin.val (hinj e)
    simp at this
  have pair27 := sigma5 p W n ζ ξ κ hSubMemIdeal Z w j (N 0) (N 1) s hZImpl hw (isUnitAux_20 hNeA)
  have hspecHineq := hunitAux_11 p W k N (fun v =>
      c v • ξ Z (matrixAux_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j)) s hinj
  simp only [hc0, hc1, one_smul, pair27, RMA.val3, sqrtLog_7] at hspecHineq
  rw [← Finset.sum_mul] at hspecHineq
  have hPolyMembership := argumentAux_14 p W n ζ ξ κ hSubMemIdeal extAux_5 Z w j (k + 2) N c s hZImpl hw hinj hunit hcle
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, hc0, hc1]
    ring
  have hMinEqCard : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  rw [hMinEqCard] at hPolyMembership
  rw [hsum]
  exact hclosedAux_3 p W _ _ _ _ κ hPolyMembership (by exact_mod_cast hspecHineq) g2 contMap

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil

end

end
end

/- P.M04245 -/
section
open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open APF APF.Ultralimits RMA APF.PPM APF.ResGeo

open APF APF.Ultralimits RMA APF.PPM APF.ResGeo

namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil.AndCongrRightIffToNatFalseTheory

section truncSum
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
  {ξ : SubmodZModCarrier W n}
  {κ : ℝ} {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (α γ : A) (j : Fin n)

def submodZMod_81 : Unit × Bool → MSS → ZMod (p ^ n) := fun x => if x.2 then Z γ else Z α

variable {Z α γ j}

omit [Fact p.Prime] in
theorem submodZModGt_10 (hZImpl : LocU (fun ω α => Z α ω)) (h : α ≠ γ) :
    LocU (fun ω x => submodZMod_81 Z α γ x ω) := by
  let f : (A → ZMod (p ^ n)) →+ (Unit × Bool → ZMod (p ^ n)) :=
    AddMonoidHom.pi fun x => Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (if x.2 then γ else α)
  have hf : Function.Surjective f := fun c =>
    ⟨fun a => if a = α then c ((), false) else c ((), true), by
      funext x
      rcases x with ⟨⟨⟩, b⟩
      cases b <;> simp [f, Ne.symm h]⟩
  convert hZImpl.comp (cardEqSubtype f hf) using 1
  funext ω x
  rcases x with ⟨⟨⟩, b⟩
  cases b <;> simp [f, submodZMod_81]

omit [NeZero p] in
theorem matrixAux_409 (h : α ≠ γ) (z : WittVectorSubfieldCarrier p) :
    IsFrame (matrixAux_163 α γ z (1 : Matrix A A (WittVectorSubfieldCarrier p))) := by
  have e : (fun a l => ((matrixAux_163 α γ z (1 : Matrix A A (WittVectorSubfieldCarrier p))) a l).coeff 0) =
      Matrix.transvection α γ (z.coeff 0) := by
    funext a l
    simp only [matrixAux_163, matrixAux_83, Matrix.transvection, Finset.univ_unique, Finset.sum_singleton]
    rw [← WittVector.constantCoeff_apply]
    simp only [Matrix.one_apply, Matrix.single_apply, Matrix.add_apply]
    rw [map_add]
    split_ifs <;> simp_all [WittVector.constantCoeff_apply]
  unfold IsFrame
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero
      (by
        change (Matrix.transvection α γ (z.coeff 0)).det ≠ 0
        rw [Matrix.det_transvection_of_ne _ _ h]
        exact one_ne_zero)

def arithmeticAllDegreesForm_47 (γ : A) (j : Fin n) : A × Fin n → ℝ≥0 :=
  fun x => if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0

omit [NeZero p] in
theorem matrixAux_136 : IsFrame (1 : Matrix A A (WittVectorSubfieldCarrier p)) := by
  have e : (fun a l => ((1 : Matrix A A (WittVectorSubfieldCarrier p)) a l).coeff 0) = (1 : Matrix A A (PFC p)) := by
    funext a l
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  unfold IsFrame
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero (by rw [Matrix.det_one]; exact one_ne_zero)

omit [NeZero p] in
theorem linearIndependentUniqueIff (z : WittVectorSubfieldCarrier p) : IsFrame (matrixAux_177 () z) := by
  unfold IsFrame
  rw [linearIndependent_unique_iff]
  intro e
  have := congrFun e ((), false)
  simp [matrixAux_177] at this

omit [Fintype A] in
theorem singleEq_80 : arithmeticAllDegreesForm_8 α γ j = Pi.single (α, j) 1 + arithmeticAllDegreesForm_47 γ j := by
  funext x
  rcases x with ⟨a, i⟩
  simp only [arithmeticAllDegreesForm_8, arithmeticAllDegreesForm_47, Pi.add_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : a = α ∧ i = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp
  · simp only [h1, ↓reduceIte, zero_add]

/-- 分情况证明ξ的等式。 -/
theorem submodZModEq_13 (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : WittVectorSubfieldCarrier p) :
    ξ Z (matrixAux_163 α γ z 1) (arithmeticAllDegreesForm_8 α γ j) =
      (APF.RMA.box (ξ (submodZMod_81 Z α γ) (matrixAux_177 () z) (Pi.single ((), j) 1)) (ξ Z 1 (arithmeticAllDegreesForm_47 γ j))) := by
  have hw := matrixAux_409 h z
  rw [singleEq_80, fr.add _ _ _ _ hZImpl hw]
  let hInjectiveEq_3 : Unit ↪ A := ⟨fun _ => α, fun _ _ _ => rfl⟩
  let rootChainTop : Unit ↪ A := ⟨fun _ => γ, fun _ _ _ => rfl⟩
  have hConstantCoeffApply_2 : ∀ u, hInjectiveEq_3 u = α := fun _ => rfl
  have hMemFilterEq_8 : ∀ u, rootChainTop u = γ := fun _ => rfl
  have s1 := fr.sub Z (matrixAux_163 α γ z 1) hInjectiveEq_3 (Pi.single (α, j) 1) hZImpl hw fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have s2 := fr.sub Z (matrixAux_163 α γ z 1) rootChainTop (arithmeticAllDegreesForm_47 γ j) hZImpl hw fun q hq => by
    simp only [arithmeticAllDegreesForm_47]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  have s3A := fr.sub Z 1 rootChainTop (arithmeticAllDegreesForm_47 γ j) hZImpl matrixAux_136 fun q hq => by
    simp only [arithmeticAllDegreesForm_47]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  let L : Matrix (Unit × Bool) A ℤ := fun x a => if a = (if x.2 then γ else α) then 1 else 0
  have hL : submodZMod_81 Z α γ = fun x ω => ∑ β, (L x β : ZMod (p ^ n)) * Z β ω := by
    funext x ω
    rcases x with ⟨_, b⟩
    cases b <;> simp [L, submodZMod_81]
  have pl := fr.pull Z L (matrixAux_177 () z) (Pi.single ((), j) 1) hZImpl (by
    convert submodZModGt_10 hZImpl h using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) (linearIndependentUniqueIff z)
  rw [← hL] at pl
  rw [s1, s2, s3A, pl]
  congr 1
  · congr 1
    · funext u l
      simp [hConstantCoeffApply_2, matrixAux_163, matrixAux_83, matrixAux_177, Matrix.mul_apply, L, Fintype.sum_prod_type,
          Matrix.one_apply,
        Matrix.map]
      by_cases hl : l = α
      · simp [hl, h, Ne.symm h]
      · by_cases hg : l = γ
        · simp [hg, h, Ne.symm h]
        · simp [hl, hg, Ne.symm hl, Ne.symm hg]
    · funext q
      rcases q with ⟨⟨⟩, i⟩
      simp [hConstantCoeffApply_2, Pi.single_apply]
  · congr 1
    funext u l
    simp [hMemFilterEq_8, matrixAux_163, matrixAux_83, Matrix.one_apply, h]

omit [Fintype A] in
/-- 分情况证明和的比较关系。 -/
theorem subMembershipBound_10 (h : α ≠ γ) (m : ℕ) :
    Ultralimits.subMemL (fun i => arithmeticAllDegreesForm_8 α γ j (α, i)) (m + 1) ≤
        Ultralimits.subMemL (fun i => arithmeticAllDegreesForm_8 α γ j (γ, i)) m := by
  have hα : ∀ i, arithmeticAllDegreesForm_8 α γ j (α, i) = if i = j then 1 else 0 := fun i => by
    simp [arithmeticAllDegreesForm_8, h]
  have hγ : ∀ i, arithmeticAllDegreesForm_8 α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [arithmeticAllDegreesForm_8, Ne.symm h]
  unfold Ultralimits.subMemL
  simp only [hα, hγ]
  by_cases hm : m + 1 ≤ (j : ℕ)
  · rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp only [hm, ↓reduceIte]
    have hj : (j : ℕ) - 1 < n := by omega
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin n => if m ≤ (i : ℕ) then
      (if (i : ℕ) + 1 = j then (1 : ℝ≥0) else 0) else 0) (fun _ _ => zero_le)
          (Finset.mem_univ ⟨(j : ℕ) - 1, hj⟩))
    simp only
    simp only [show m ≤ (j : ℕ) - 1 by omega, show (j : ℕ) - 1 + 1 = j by omega, ↓reduceIte,
                                                                            le_refl]
  · rw [Finset.sum_eq_zero fun i _ => ?_]
    · exact zero_le
    by_cases hi : i = j
    · subst hi
      simp [hm]
    · simp [hi]

/-- 分情况证明维特向量的等式。 -/
theorem wittVectorEq_47 (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : WittVectorSubfieldCarrier p) :
    ξ Z (matrixAux_163 α γ z 1) (arithmeticAllDegreesForm_8 α γ j) =
      ξ Z (matrixAux_163 α γ (WittVector.teichmuller p (z.coeff 0)) 1) (arithmeticAllDegreesForm_8 α γ j) := by
  set t := WittVector.teichmuller p (z.coeff 0)
  have hkerAux : z - t ∈ RingHom.ker (WittVector.constantCoeff (p := p) (R := PFC p)) := by
    rw [RingHom.mem_ker, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply]
    simp [t]
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton'] at hkerAux
  obtain ⟨χ, hχ⟩ := hkerAux
  have e : matrixAux_163 α γ z (1 : Matrix A A (WittVectorSubfieldCarrier p)) =
      (matrixAux_163 α γ t (1 : Matrix A A (WittVectorSubfieldCarrier p))).updateRow α
      (matrixAux_163 α γ t (1 : Matrix A A (WittVectorSubfieldCarrier p)) α +
          ((p : WittVectorSubfieldCarrier p) ^ 1 * χ) • matrixAux_163 α γ t 1 γ) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [matrixAux_163, matrixAux_83, Matrix.updateRow_self, Matrix.one_apply, h]
      have hz : z = t + (p : WittVectorSubfieldCarrier p) * χ := by linear_combination (-1 : WittVectorSubfieldCarrier p) * hχ
      rw [hz]
      split_ifs <;> ring
    · simp [matrixAux_163, matrixAux_83, Matrix.updateRow_ne ha, Ne.symm ha]
  rw [e, fr.mvPDvdEval Z _ _ α γ 1 χ h hZImpl (matrixAux_409 h t) (subMembershipBound_10 h)]

/-- 逐点验证左端表达式等于 ξ Z 1 (Pi.single (a, i) 1)。 -/
theorem single23 (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (a : A) (i : Fin n) :
    ζ (fun _ : Unit => Z a) (Pi.single ((), i) 1) = ξ Z 1 (Pi.single (a, i) 1) := by
  have hu : LocU (fun ω (_ : Unit) => Z a ω) :=
    hZImpl.comp (cardEqSubtype (AddMonoidHom.pi fun _ : Unit =>
        Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) a)
      fun c => ⟨fun _ => c (), rfl⟩)
  let L : Matrix Unit A ℤ := fun _ l => if l = a then 1 else 0
  have hL : (fun (_ : Unit) ω => Z a ω) = fun u ω => ∑ β, (L u β : ZMod (p ^ n)) * Z β ω := by
    funext u ω
    simp [L]
  let ia : Unit ↪ A := ⟨fun _ => a, fun _ _ _ => rfl⟩
  have hia : ∀ u, ia u = a := fun _ => rfl
  have constantCoeffEqAdd := fr.sub Z 1 ia (Pi.single (a, i) 1) hZImpl matrixAux_136 fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have pl := fr.pull Z L 1 (Pi.single ((), i) 1) hZImpl (by
    convert hu using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) matrixAux_136
  rw [← hL] at pl
  rw [← fr.base _ _ hu, pl, constantCoeffEqAdd]
  congr 1
  · funext u l
    simp [hia, Matrix.one_apply, L, Matrix.map, eq_comm]
  · funext q
    rcases q with ⟨⟨⟩, k⟩
    simp [hia, Pi.single_apply]

def arithmeticAllDegreesForm_57 (α γ : A) (j : Fin n) : A × Fin n → ℝ≥0 := arithmeticAllDegreesForm_8 γ α j

omit [Fintype A] in
theorem valueEqZero_788 (a : A) (hj : (j : ℕ) = 0) : arithmeticAllDegreesForm_47 a j = 0 := by
  funext x
  simp [arithmeticAllDegreesForm_47, hj]

omit [Fintype A] in
theorem singleEq_74 (a : A) {k : ℕ} (hk : (j : ℕ) = k + 1) :
    arithmeticAllDegreesForm_47 a j = Pi.single (a, ⟨k, by omega⟩) 1 := by
  funext x
  rcases x with ⟨l, i⟩
  simp only [arithmeticAllDegreesForm_47, Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, hk]
  congr 1
  simp only [eq_iff_iff, and_congr_right_iff]
  intro
  omega

theorem valueEqZero_726 (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) :
    ξ Z 1 (0 : A × Fin n → ℝ≥0) = 0 := by
  have := fr.smul Z 1 0 (0 : A × Fin n → ℝ≥0) hZImpl matrixAux_136
  rwa [zero_smul, RMA.valEqZero3] at this

def arithmeticAllDegreesForm_53 (κ : ℝ) (a b : A × Fin n → ℝ≥0) : ℝ := ∑ x, ∑ y, (a x : ℝ) * cardEqT A n κ x y * b y

theorem addEq_510 (a a' c : A × Fin n → ℝ≥0) : arithmeticAllDegreesForm_53 κ (a + a') c =
    arithmeticAllDegreesForm_53 κ a c + arithmeticAllDegreesForm_53 κ a' c := by
  simp only [arithmeticAllDegreesForm_53, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem addEq_478 (a c c' : A × Fin n → ℝ≥0) : arithmeticAllDegreesForm_53 κ a (c + c') =
    arithmeticAllDegreesForm_53 κ a c + arithmeticAllDegreesForm_53 κ a c' := by
  simp only [arithmeticAllDegreesForm_53, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem valueEqZero_717 (c : A × Fin n → ℝ≥0) : arithmeticAllDegreesForm_53 κ 0 c = 0 := by simp [arithmeticAllDegreesForm_53]

theorem valueEqZero_531 (a : A × Fin n → ℝ≥0) : arithmeticAllDegreesForm_53 κ a 0 = 0 := by simp [arithmeticAllDegreesForm_53]

theorem singleEq_100 (x y : A × Fin n) : arithmeticAllDegreesForm_53 κ (Pi.single x 1) (Pi.single y 1) =
    cardEqT A n κ x y := by
  simp only [arithmeticAllDegreesForm_53, Pi.single_apply, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem matrixEq_266 (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (h : α ≠ γ) :
    cPair (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (arithmeticAllDegreesForm_8 α γ j)) = ((j : ℕ) + 1) * κ ∧
    cPair (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (arithmeticAllDegreesForm_57 α γ j)) = (j : ℕ) * κ ∧
    radius (ξ Z 1 (arithmeticAllDegreesForm_8 α γ j)) ^ 2 = (2 * (j : ℕ) + 1) * κ := by
  rw [← matEqPow, fr.gram _ _ _ _ hZImpl matrixAux_136, fr.gram _ _ _ _ hZImpl matrixAux_136,
      fr.gram _ _ _ _ hZImpl matrixAux_136]
  change arithmeticAllDegreesForm_53 κ _ _ = _ ∧ arithmeticAllDegreesForm_53 κ _ _ = _ ∧ arithmeticAllDegreesForm_53 κ _ _ = _
  rw [arithmeticAllDegreesForm_57, singleEq_80, singleEq_80]
  simp only [addEq_510, addEq_478, singleEq_100]
  by_cases hj : (j : ℕ) = 0
  · simp only [valueEqZero_788 _ hj, valueEqZero_717, valueEqZero_531, cardEqT, hj]
    simp [h]
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    simp only [singleEq_74 _ hk, singleEq_100, cardEqT, hk]
    simp [h, Ne.symm h]
    ring

def matrixAux_560 (α γ : A) : Matrix Bool A (WittVectorSubfieldCarrier p) :=
  fun b l => (1 : Matrix A A (WittVectorSubfieldCarrier p)) (if b then γ else α) l

def simpAllAux (h : α ≠ γ) : Bool ↪ A :=
  ⟨fun b => if b then γ else α, fun b b' e => by cases b <;> cases b' <;> simp_all [Ne.symm h]⟩

omit [Fintype A] [DecidableEq A] in
theorem simpAllEq (h : α ≠ γ) (b : Bool) : simpAllAux h b = if b then γ else α := rfl

omit [NeZero p] [Fintype A] in
theorem matrixEq_737 (h : α ≠ γ) (z : WittVectorSubfieldCarrier p) :
    matrixAux_190 z (matrixAux_560 α γ) = (matrixAux_163 α γ z (1 : Matrix A A (WittVectorSubfieldCarrier p))).submatrix
        (simpAllAux h) id := by
  funext b l
  cases b <;> simp [matrixAux_190, matrixAux_163, matrixAux_83, matrixAux_560, simpAllEq, Matrix.one_apply, h]

omit [NeZero p] in
theorem matrixAux_297 (h : α ≠ γ) (z : WittVectorSubfieldCarrier p) : IsFrame (matrixAux_190 z (matrixAux_560 α γ)) := by
  rw [matrixEq_737 h]
  exact (matrixAux_409 h z).comp _ (simpAllAux h).injective

theorem matrixEq_616 (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : WittVectorSubfieldCarrier p) :
    ξ Z (matrixAux_163 α γ z 1) (arithmeticAllDegreesForm_8 α γ j) =
        ξ Z (matrixAux_190 z (matrixAux_560 α γ)) (arithmeticAllDegreesForm_4 j) := by
  rw [fr.sub Z _ (simpAllAux h) _ hZImpl (matrixAux_409 h z) fun q hq => ?_, matrixEq_737 h]
  · congr 1
    funext q
    rcases q with ⟨b, i⟩
    cases b <;> simp [arithmeticAllDegreesForm_8, arithmeticAllDegreesForm_4, simpAllEq, h, Ne.symm h]
  · have hα : q.1 ≠ α := fun e => hq ⟨false, by simp [simpAllEq, e]⟩
    have hγ : q.1 ≠ γ := fun e => hq ⟨true, by simp [simpAllEq, e]⟩
    simp [arithmeticAllDegreesForm_8, hα, hγ]

/-- 用线性估计证明左端表达式等于 2 * (j : ℕ) * κ。 -/
theorem matrixEqMul_33 (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (h : α ≠ γ) {a b : PFC p}
    (hab : a ≠ b) :
    cPair (ξ Z (matrixAux_163 α γ (WittVector.teichmuller p a) 1) (arithmeticAllDegreesForm_8 α γ j))
      (ξ Z (matrixAux_163 α γ (WittVector.teichmuller p b) 1) (arithmeticAllDegreesForm_8 α γ j)) =
          2 * (j : ℕ) * κ := by
  rw [matrixEq_616 fr hZImpl h, matrixEq_616 fr hZImpl h]
  set ta := WittVector.teichmuller p a
  set tb := WittVector.teichmuller p b
  have hu : IsUnit (ta - tb) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
        WittVector.constantCoeff_apply]
    simpa [ta, tb, sub_eq_zero] using hab
  have hw : IsFrame (matrixAux_560 α γ : Matrix Bool A (WittVectorSubfieldCarrier p)) :=
      matrixAux_136.comp _ (simpAllAux h).injective
  have P := isUnitNeg p W n ζ ξ κ fr Z (matrixAux_560 α γ) j ta tb ta hZImpl hw hu
  obtain ⟨G₁, G₂, -⟩ := keyMatrix p W n ζ ξ κ fr Z (matrixAux_190 ta (matrixAux_560 α γ)) j hZImpl
      (matrixAux_297 h ta)
  have box := ZeroSpace.mat31 (ξ Z (matrixAux_190 ta (matrixAux_560 α γ)) (arithmeticAllDegreesForm_4 j))
    (ξ Z (matrixAux_190 tb (matrixAux_560 α γ)) (arithmeticAllDegreesForm_4 j))
  rw [P, G₂, G₁] at box
  linarith

omit [Fintype A] in
/-- 分情况证明差的等式。 -/
theorem subEq_57 (h : α ≠ γ) :
    eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_8 α γ j (α, i)) - eNNRealLeMetric n κ
        (fun i => arithmeticAllDegreesForm_8 α γ j (γ, i)) = κ := by
  have hα : ∀ i, arithmeticAllDegreesForm_8 α γ j (α, i) = if i = j then 1 else 0 := fun i => by
    simp [arithmeticAllDegreesForm_8, h]
  have hγ : ∀ i, arithmeticAllDegreesForm_8 α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [arithmeticAllDegreesForm_8, Ne.symm h]
  simp only [Ultralimits.eNNRealLeMetric, hα, hγ]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero fun i _ => by simp; omega]
    simp [hj]
  · have hj' : (j : ℕ) - 1 < n := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, hj'⟩ (fun i _ hi => by
      have hNeA : ¬((i : ℕ) + 1 = j) := fun e => hi (Fin.ext (by simp; omega))
      simp [hNeA]) (by simp)]
    have e1 : (((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) + 1 = (j : ℕ)) := by simp only; omega
    simp only [e1, ↓reduceIte]
    have e2 : ((((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) : ℝ) + 1) = (j : ℕ) := by exact_mod_cast e1
    rw [e2]
    simp
    ring

variable (b : SmModules ζ κ (fun _ : Unit => (j : ℕ)) (submodZMod_81 Z α γ))

/-- 分情况证明模整数环的等式。 -/
theorem isHomogEqSide (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (side : Bool) :
    isHomA (b.logAbs ()) ((b.X ()).ζ (eval2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • bVec side.toNat))) =
      ξ Z 1 (arithmeticAllDegreesForm_47 (if side then γ else α) j) := by
  by_cases hj : (j : ℕ) = 0
  · have hp0 : (p : ZMod (p ^ ((j : ℕ) + 1))) = 0 := by
      rw [hj, zero_add, pow_one]
      exact ZMod.natCast_self p
    rw [hp0, zero_smul, show eval2 (0 : VecPow p _) = ⊥ from Submodule.span_singleton_eq_bot.2 rfl,
      (b.X ()).bGt.bot, valueEqZero_788 _ hj,
      valueEqZero_726 fr hZImpl]
    exact FMS.coneEqZero _ _
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    have hknAux : k < n := by omega
    have hln : ∀ a : VecPow p (j : ℕ), eval2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • a) =
        isHomMap a ((⟨k, hknAux⟩ : Fin n) + 1) := by
      intro a
      simp only [PPM.isHomMap, eval2]
      congr 2
      rw [show (j : ℕ) + 1 - ((k : ℕ) + 1) = 1 by omega, pow_one]
    rw [hln, singleEq_74 _ hk]
    cases side
    · have e := b.zMod_27 () 0 ⟨k, hknAux⟩ (by simp; omega)
      simp only [lowDigits, ZMod.val_zero, Nat.cast_zero, zero_smul, add_zero] at e
      refine e.trans ?_
      exact single23 fr hZImpl α _
    · have e := b.pairA () ⟨k, hknAux⟩ (by simp; omega)
      refine e.trans ?_
      exact single23 fr hZImpl γ _

theorem isHomogEq_5 (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) :
    isHomA (b.logAbs ()) ((b.X ()).ζ (eval2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • bVec 1))) =
        ξ Z 1 (arithmeticAllDegreesForm_47 γ j) :=
  isHomogEqSide b fr hZImpl true

theorem isHomogEqSingle (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) :
    isHomA (b.logAbs ()) ((b.X ()).ζ (eval2 (bVec 0))) = ξ Z 1 (Pi.single (α, j) 1) := by
  have e := b.zMod_27 () 0 j le_rfl
  simp only [lowDigits, ZMod.val_zero, Nat.cast_zero, zero_smul, add_zero] at e
  have hln : eval2 (bVec 0 : VecPow p (j : ℕ)) = PPM.isHomMap (bVec 0) ((j : ℕ) + 1) := by
    simp [PPM.isHomMap, eval2]
  rw [hln]
  exact e.trans (single23 fr hZImpl α j)

theorem isHomogEq_6 (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) :
    isHomA (b.logAbs ()) (APF.RMA.box ((b.X ()).ζ (eval2 (bVec 1))) ((b.X ()).ζ
        (eval2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • bVec 0)))) =
      ξ Z 1 (arithmeticAllDegreesForm_57 α γ j) := by
  rw [isHomA, FMS.coneE]
  have e := b.pairA () j le_rfl
  have hln : eval2 (bVec 1 : VecPow p (j : ℕ)) = PPM.isHomMap (bVec 1) ((j : ℕ) + 1) := by
    simp [PPM.isHomMap, eval2]
  rw [hln, e, show ζ (fun _ : Unit => submodZMod_81 Z α γ ((), true)) (Pi.single ((), j) 1) =
      ξ Z 1 (Pi.single (γ, j) 1)
    from single23 fr hZImpl γ j]
  have low := isHomogEqSide b fr hZImpl false
  simp only [Bool.toNat_false, Bool.false_eq_true, ite_false] at low
  rw [isHomA] at low
  rw [low, arithmeticAllDegreesForm_57, singleEq_80, fr.add _ _ _ _ hZImpl matrixAux_136]
end truncSum
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil.AndCongrRightIffToNatFalseTheory
end
end

/- P.M18086 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId)
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)

private theorem relNonneg_3 (A : SmMask) (S T : A.M.Sub Unit) :
    0 ≤ RLat.rel S T ∧ RLat.rel S T ≤ 1 := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  refine ⟨sub_nonneg.2 (RLat.strict.monotone inf_le_left), ?_⟩
  exact (sub_le_self _ (L2F.padicNonneg _)).trans ((L2F.leTopNonnegLe _).trans_eq hm)

private theorem oneBound_65 (A : SmMask) (T : A.M.Sub Unit) : radius (L2F.ofLatEl T).negShift ≤ 1 := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have h₁ := L2F.rBd2 hm (L2F.ofLatEl T)
  have h₂ : radius (L2F.ofLatEl T) ^ 2 ≤ 1 :=
    (L2F.pow5 T).trans_le ((L2F.leTopNonnegLe T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (valNN _)).1 h₂)

set_option maxRecDepth 5000 in
private theorem addLeMul_13 {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) :
    4 + 2 * (K.erA 3 * K.J) + 2 * (K.erA 10 * K.J) + K.erA 10 * K.J +
      K.J * (2 * K.erA 60 + 1 + 2 * K.erA 10) + 2 * K.erA 4 * K.J ≤ K.erA 2 * K.J := by
  have hJA := hK.oneBound_6
  have relIndexAux_2 := hK.oneBound_7 (i := 60) (by norm_num)
  have a₁ := hK.mulBoundAux_6 (i := 2) (j := 3) (by norm_num)
  have a₂ := hK.mulBoundAux_6 (i := 3) (j := 4) (by norm_num)
  have a₃ := hK.mulBoundAux_6 (i := 4) (j := 10) (by norm_num)
  have a₄ := hK.mulBoundAux_6 (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.erA 3 + 2 * K.erA 4 + 5 * K.erA 10 + 7 * K.erA 60 ≤ K.erA 2 := by
    linarith [hK.valPos4 60]
  have hJ' := mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hJA)
  have hprodA := mul_nonneg (sub_nonneg.2 relIndexAux_2) (zero_le_one.trans hJA)
  nlinarith

private theorem mulLeMulOfNonnegRight_3 {A : SmMask} {n : ℕ} {ι : Type} {K : RealDep A n} {q : Nat.Primes} {PrimrecConstCond : ι → ℕ}
    {z : ι → K.C → ℤ} (hz : ExpLogCond K q PrimrecConstCond 1 z) : ExpLogCond K q PrimrecConstCond 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

set_option maxRecDepth 5000 in
/-- 用多项式估计证明条件 DepCondLiouvilleCond_4。 -/
theorem cornerDep : DepCondLiouvilleCond_4 := by
  intro liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_9 liouvilleAux_5 liouvilleAux_3 linearIndependentFintypeCardLe liouvilleAux_10 liouvilleAux_21 corner
    A n ι _ _ K dep τ a hK hS V z ω γ x x' hz rulesAux_11 hω hValueEqZero_44 hx hx' htLeRk hEvalLeSingle hCutEqMin
  obtain ⟨p, hTwist, hTwist_2, hTwist_3⟩ := rulesAux_11
  have hJ0Aux : 0 ≤ K.J := hK.valuePos_3.le
  set ω' : InrD dep → ℝ≥0 := fun β => ω (G.InrD.submatId β)
  obtain ⟨y', hLogEqHdist, hsub⟩ := corner a hK hS V ω' (fun β => hω _)
  have hLeTransEq_102 : saMvP2 x ≤ K.Q := le_trans (Nat.le_add_right _ _) htLeRk
  have hLeTransEq_112 : saMvP2 x' ≤ K.Q := le_trans (Nat.le_add_left _ _) htLeRk
  have hBallMembership_2 := (liouvilleAux_10 a hK hS V x hx hLeTransEq_102).1
  have hAlgebraMapNeNeEq := (liouvilleAux_10 a hK hS V x' hx' hLeTransEq_112).1
  have hrep := (V.rep 0 ω' (fun β => ⟨by simp, hω _⟩)).2.1
  have hMatrixEq_68 := liouvilleAux_2 K hK a.F (K.mvPIffEval (mat2 dep))
  have hMonoEq_38 := hMatrixEq_68.mono _ _ _ (K.erA 50) _ 10 _ (K.Q ^ 10) hrep (hK.powLeLeOneInvPosLe (by norm_num))
    (by norm_num) (hK.oneLePow 10)
  have logAux_154 := hTwist_2 _ hMonoEq_38
  have hELeL : ∀ T, A.poly2 a.q a.Λ T + K.J * cPair (L2F.ofLatEl T).negShift (V.x 0 ω').negShift - K.erA 10 * K.J ≤
      A.poly2 a.q p T := by
    intro T
    have hΛ := K.S.bGt.twist.ind a.q a.Λ T 1 a.intE
    have hp := K.S.bGt.twist.ind a.q p T 1 hTwist
    simp only [SmMask.logAux_2, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hb := logAux_154.2 (L2F.ofLatEl T)
    have hn := mul_le_mul_of_nonneg_left (oneBound_65 A T)
      (mul_nonneg (hK.valPos4 10).le hJ0Aux)
    linarith
  have heU : ∀ T, T = x.eval V.val ⊔ x'.eval V.val ∨ T = x.eval V.val ⊓ x'.eval V.val →
      A.poly2 a.q p T ≤ K.J * cPair (L2F.ofLatEl T).negShift (V.x 0 ω').negShift + K.erA 3 * K.J := by
    rintro T (rfl | rfl)
    · exact liouvilleAux_21 a hK hS V ω p (x ⊔ x') hω hTwist hTwist_2 ⟨hx, hx'⟩ htLeRk
    · exact liouvilleAux_21 a hK hS V ω p (x ⊓ x') hω hTwist hTwist_2 ⟨hx, hx'⟩ htLeRk
  have equivFin5 := hTwist_3 z hz hValueEqZero_44
  have hgx : dist (a.mv z • V.x 0 ω') (V.x 0 ω') ≤ 2 * K.erA 60 + 1 := by
    obtain ⟨hPolyGtMap, -, -, hpullImpl, -⟩ := (liouvilleAux_6 K).2 dep z 0
    rw [zero_add, hPolyGtMap] at hpullImpl
    have hoff : saMvP (submodAux_21 (a.mv z) a.F) (eNNRealId (matrixDep_3 K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact a.submodMatrixDep z (mulLeMulOfNonnegRight_3 hz)
    have h₁ := hMatrixEq_68.carry a.F (matrixDep_3 K dep z) (matrixDep_4 K dep z) (a.mv z) _ _ _ 99 1 1 a.hElimGt.1 hoff
      hpullImpl hrep
    have h₃ : K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep 0 ω') (a.mv z • V.x 0 ω') (K.erA 60) 99 1 := by
      have := liouvilleAux_9 K hK a.F z 0 0 ω' 1 _ _ 99 1 (fun β => Or.inl (by simp))
        (by rwa [one_smul])
      rwa [one_smul, hPolyGtMap] at this
    have hfam := ((liouvilleAux_5 K hK).2 a.F a.wittVec4 a.hElimGt
      (liouvilleAux K dep τ hK hS).card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hc : 1 + 1 ≤ K.Q ^ 59 := by
      have hmarkedImpl := hK.powBoundAux_13 (i := 0) (j := 59) (by norm_num)
      rw [pow_zero, mul_one] at hmarkedImpl
      omega
    have hd := liouvilleAux_3 K hK a.F _ _ _ _ _ _ _ 99 100 1 1 hfam h₃ hrep (by norm_num) (by norm_num) hc
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have hlev := (V.subA 0 ω' γ).2
  have hEval_5 : (x.eval V.val ⊔ x'.eval V.val) ⊓
      (V.x 0 ω').step ((V.subMemL 0 ω' γ : ℤ) : ℝ) ≤ x'.eval V.val := by
    have e : V.val ⟨0, 0, ω', γ⟩ = (V.x 0 ω').step ((V.subMemL 0 ω' γ : ℤ) : ℝ) := by
      simp only [DepPrimesMatrixDepData.DepSubMembershipFinDepData.val, a.exFilter]
      exact A.arActA.one Unit _
    rw [← e]
    exact hCutEqMin
  have hIB := linearIndependentFintypeCardLe K.S.c₀ K.J ((V.subMemL 0 ω' γ : ℤ) : ℝ) (K.erA 3 * K.J) (K.erA 10 * K.J)
    (K.erA 10 * K.J) a.q a.Λ p (a.mv z) (V.x 0 ω') y' (x.eval V.val) (x'.eval V.val)
    K.S.bGt.twist hBallMembership_2 hAlgebraMapNeNeEq hTwist hJ0Aux hEval_5 (hsub _ hEvalLeSingle) heU hELeL equivFin5
  obtain ⟨hr0, hr1⟩ := relNonneg_3 A (x.eval V.val) (x'.eval V.val)
  have hXEq_4 : a.matDep2 0 (x'.eval V.val) = A.poly2 a.q a.Λ (x'.eval V.val) := by
    simp [DepPrimesMatrixDepData.matDep2, a.exFilter]
  have hEvalEqPoly : a.matDep2 z (x.eval V.val) = A.poly2 a.q (a.mv z • a.Λ) (x.eval V.val) := rfl
  have hA : K.J * ((V.subMemL 0 ω' γ : ℤ) : ℝ) * RLat.rel (x.eval V.val) (x'.eval V.val) ≤
      γ * K.sig * K.J * RLat.rel (x.eval V.val) (x'.eval V.val) + 2 * K.erA 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev hJ0Aux) hr0
    have h₂ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (hK.valPos4 4).le) hJ0Aux) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgx (mul_le_mul_of_nonneg_left hLogEqHdist (by norm_num : (0 : ℝ) ≤ 2))) hJ0Aux
  have hE := addLeMul_13 hK
  rw [hXEq_4, hEvalEqPoly]
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M20422 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)

theorem locEq_19 {Γ : Type} (g h : sgEquiv) (X : MSS → Γ) : moveVar (g * h * g⁻¹) (moveVar g X) =
    moveVar g (moveVar h X) := by
  funext ω
  show X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

end Arithmetic.E.UFRep
end
end
