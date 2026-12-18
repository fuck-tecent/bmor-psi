import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ResidueModules
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.BinaryForms3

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

/-! 在维特向量和模素数幂的模上实现剩余几何，核对纤维与作用的相容性。 对整系数剪切变换取平均，控制互素条件与阿拉凯洛夫次数的变化。 -/

/- P.M62620 -/
section
section

open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)

namespace PrimeSubfieldCond_10

variable {p m : ℕ}

theorem submodSubfieldEq_4 {s : stabPow p m} {i a : ℕ} (hs : EquivSwapCond s i) (ha0 : a ≠ 0) (hai : a ≠ i) : s.1 (bVec a) =
    bVec a := by
  rw [hs, Equiv.swap_apply_of_ne_of_ne ha0 hai]

variable [Fact p.Prime]

theorem mulEqMulOneEq {s : stabPow p m} {i a : ℕ} (hs : EquivSwapCond s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    valStrictBd s (hyp 1 a) = hyp 1 a := by
  have hsa : Equiv.swap 0 i a = a := Equiv.swap_apply_of_ne_of_ne ha0 hai
  have ne : ∀ l, l ≠ a → Equiv.swap 0 i l ≠ a := fun l hl h =>
    hl ((Equiv.swap 0 i).injective (h.trans hsa.symm))
  rw [mul72, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Equiv.swap 0 i l, ne l hl, (hs l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, ne l hl, ?_⟩
    change s.1 (bVec _) = bVec l
    rw [hs, Equiv.swap_apply_self]

variable {Ω : FMS.{0} (PFC p)} {κ : ℝ}

theorem subfieldEq_13 (X : SFModules m Ω κ) {s : stabPow p m} {i a : ℕ} (hs : EquivSwapCond s i) (ha0 : a ≠ 0)
    (hai : a ≠ i) :
    X.sf8 s (X.nlA a) = X.nlA a := by
  refine MatMod.ext ?_ ?_
  · change X.act.lmIff s (X.nlA a).up = (X.nlA a).up
    rw [X.aevalId2L, X.zMod_5 s _ (.inl (Submodule.fg_span_singleton _)), eval2, span21,
        Set.image_singleton,
      submodSubfieldEq_4 hs ha0 hai]
  · change X.act.lmIff s (X.nlA a).degEv = (X.nlA a).degEv
    rw [X.smBdEq, X.zMod_5 s _ (.inr (SupportedFrange.sgZMod11 a)), mulEqMulOneEq hs ha0 hai]

end PrimeSubfieldCond_10

open PrimeSubfieldCond_10 in
/-- 改写后证明条件 PrimeSubfieldCond_10。 -/
theorem commSubgroupSub : PrimeSubfieldCond_10 := by
  intro hNlt p _ m Ω κ X s i a t y y' hs ha0 hai hy hT
  have comm : ∀ D, X.a s • sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y =
      sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y := fun D => by
    rw [smul_smul, X.torEqSF, subfieldEq_13 X hs ha0 hai, mul_smul, hy]
  have hT' : AtTopCond_2 p (fun D => sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y) (X.a s • y') := by
    obtain ⟨c, hc⟩ := hT
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have h := hD.smul (X.a s)
    rwa [comm D] at h
  exact ((hNlt p Ω _).2.1 _ _ hT hT').symm

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

def PrimeSubfieldCond_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ)
    (X : SFModules m Ω κ) (Λ : LineRealZMODCondIntRuleData X) (s : stabPow p m) (i : ℕ)
  (v : IsUnitRealZMODCondCarrier p) (j : ℕ), EquivSwapCond s i → v 0 = 0 → v i = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 →
  X.Over {N | RkH 1 i N} (Λ.line v j) ∧
    (APF.RMA.box (APF.RMA.box (Λ.line v j) (X.ζ (isHomMap (bVec i) (m + 1 - j)))) (X.ζ (eval2 (bVec i)))) =
      (APF.RMA.box (X.a s • Λ.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v)) (X.ζ (eval2 (bVec i))))

def PrimeSubgroupZModCond_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m i : ℕ), ∃ s : stabPow p m, EquivSwapCond s i

def PrimeSubgroupZModCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) (i : ℕ),
    v 0 = 0 →
  g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 → v.IsUnitRealZMODCondCond →
  (sumMvPoly g v) 0 = 0 ∧ (sumMvPoly g v).IsUnitRealZMODCondCond ∧
      ((∀ l, v l ≠ 0 → g.1 (bVec l) i = 0) → (sumMvPoly g v) i = 0) ∧
    ∀ c : WittVectorSubfieldCarrier p, sumMvPoly g (c • v) = c • sumMvPoly g v

def PrimeNeZeroCond_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (m : ℕ) (ι : ℕ ↪ ℕ)
    (h : sgEquiv) (L : Finset ℕ),
  ∃ i ∉ L, moveVar h (isHomE ι (bVec i : VecPow p m)) = isHomE ι (bVec i) ∧ ∀ x : W.M.F,
      ResGeo.RenamingDisjoint {elimBind p m ι i} x → h • x = x

def PrimeNeZeroCond_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) [W.IsDense]
    (D : DigMod W) (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ), k ≤ m + 1 →
    ResGeo.RenamingDisjoint {elimBind p m ι i} (S.wittLow (gam U) lam ι (isHomMap (bVec i : VecPow p m) k)) ∧
      ResGeo.RenamingDisjoint {elimBind p m ι i} (S.wittLow (gam U) lam ι (eval2 (bVec i : VecPow p m)))

def PrimeNeZeroCond_45 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) [W.IsDense]
    (D : DigMod W) (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (h : sgEquiv) (a a' : VecPow p m) (j : ℕ), SgRk a → SgRk a' → j ≤ m + 1 → moveVar h (isHomE ι a) =
      isHomE ι a' →
    h • S.wittLow (gam U) lam ι (isHomMap a j) = S.wittLow (gam U) lam ι (isHomMap a' j)

def PrimeSubmodSubfieldCond_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : IsUnitRealZMODCondCarrier p),
  ∃ u : List (VecPow p m × PFC p), (∀ l ∈ u, ∃ k, w k ≠ 0 ∧ ∃ c : ℕ, l.1 =
      (p : ZMod (p ^ (m + 1))) ^ c • bVec k) ∧
    (wittVectorTeichmuller u).RealZMODCond (m + 1) w

def ArithAllDegreesFormCond_44 : Prop := PrimeSubfieldCond_4 → PrimeSubmodSubfieldCond_3

def PrimeNeZeroCond_30 : Prop := PrimeNeZeroCond_4 → PrimeNeZeroCond_45 → ∀ (p : ℕ) [Fact p.Prime] [NeZero p]
    (W : ResGG p) [W.IsDense] (D : DigMod W) (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ)
  (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ),
      (∀ N, ModulesH N → isHomA hφ (X.ζ N) = S.wittLow (gam U) lam ι N) →
  ∀ (h : sgEquiv) (g s : stabPow p m) (i E : ℕ) (u : List (VecPow p m × PFC p)), EquivSwapCond s i → i ≠ 0 →
    (∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧ moveVar h (isHomE ι l.1) =
        isHomE ι (g.1 l.1)) →
    moveVar h (isHomE ι (bVec i : VecPow p m)) = isHomE ι (bVec i) →
            (∀ x : W.M.F, ResGeo.RenamingDisjoint {elimBind p m ι i} x → h • x = x) →
    h • isHomA hφ (X.a s • X.rkEqSm E u) = isHomA hφ (X.a s • X.rkEqSm E (u.map fun l => (g.1 l.1, l.2)))

def PrimeNeZeroCond_21 : Prop :=
  PrimeSubfieldCond_2 → PrimeSubmodSubfieldCond_3 → PrimeNeZeroCond_30 → PrimeNeZeroCond_4 → PrimeNeZeroCond_45 → ∀ (p : ℕ) [Fact p.Prime]
      [NeZero p] (W : ResGG p) [W.IsDense] (D : DigMod W) (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ)
  (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ),
      (∀ N, ModulesH N → isHomA hφ (X.ζ N) = S.wittLow (gam U) lam ι N) →
  ∀ (O : WordSubmodSubfieldSubfieldRule X) (h : sgEquiv) (g s : stabPow p m) (i : ℕ) (w : IsUnitRealZMODCondCarrier p), EquivSwapCond s i → i ≠ 0 → w 0 =
      0 → w i = 0 →
    g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 →
    (∀ l, w l ≠ 0 → g.1 (bVec l) i = 0 ∧ moveVar h (isHomE ι (bVec l : VecPow p m)) = isHomE ι (g.1 (bVec l))) →
    moveVar h (isHomE ι (bVec i : VecPow p m)) = isHomE ι (bVec i) →
            (∀ x : W.M.F, ResGeo.RenamingDisjoint {elimBind p m ι i} x → h • x = x) →
    h • isHomA hφ (X.a s • O.pt w) = isHomA hφ (X.a s • O.pt (sumMvPoly g w))

def PrimeNeZeroCond_18 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) [W.IsDense]
    (D : DigMod W) (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ)
  (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ),
      (∀ N, ModulesH N → isHomA hφ (X.ζ N) = S.wittLow (gam U) lam ι N) →
  ∀ (i : ℕ) (y : Ω.F) (n : MatMod W.M), X.Over {N | RkH 1 i N} y →
      ResGeo.RenamingDisjoint {elimBind p m ι i} n.up →
    ResGeo.RenamingDisjoint {elimBind p m ι i} n.degEv → n.DifferentiableIcc (isHomA hφ y)

def PrimeNeZeroCond_29 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (h : sgEquiv),
  (∀ x y : W.M.F, h • (APF.RMA.box x y) = (APF.RMA.box (h • x) (h • y))) ∧
    ∀ (n : MatMod W.M) (x : W.M.F), h • n.up = n.up → h • n.degEv = n.degEv → n.DifferentiableIcc x → n.DifferentiableIcc (h • x)

/-- 要求 x = y。 -/
def PrimeNeZeroCond_27 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) [W.IsDense]
    (D : DigMod W) (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ) (x y : W.M.F), k ≤ m + 1 →
    (∀ n : MatMod W.M, ResGeo.RenamingDisjoint {elimBind p m ι i} n.up → ResGeo.RenamingDisjoint {elimBind p m ι i} n.degEv →
      n.DifferentiableIcc x ∧ n.DifferentiableIcc y) →
    (APF.RMA.box (APF.RMA.box x (S.wittLow (gam U) lam ι (isHomMap (bVec i : VecPow p m) k))) (S.wittLow (gam U) lam ι (eval2 (bVec i : VecPow p m)))) =
      (APF.RMA.box (APF.RMA.box y (S.wittLow (gam U) lam ι (isHomMap (bVec i : VecPow p m) k))) (S.wittLow (gam U) lam ι
          (eval2 (bVec i : VecPow p m)))) → x = y

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

private theorem valueEqZero_428 {p : ℕ} [Fact p.Prime] {v : IsUnitRealZMODCondCarrier p} {l : ℕ} (c : WittVectorSubfieldCarrier p)
    (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, smul_zero]

private theorem valueNeZero_173 {p : ℕ} [Fact p.Prime] {v : IsUnitRealZMODCondCarrier p} {l : ℕ} {c : WittVectorSubfieldCarrier p}
    (h : (c • v) l ≠ 0) :
    v l ≠ 0 := fun e => h (valueEqZero_428 c e)

/-- 用反证法证明条件 LamSubfieldCond。 -/
theorem limLam (signE : PrimeSubfieldCond_16) (linkAux_10 : PrimeSubgroupZModCond_3) (linkAux_8 : PrimeSubgroupZModCond_2) (fname : PrimeNeZeroCond_16)
    (linkAux_9 : PrimeNeZeroCond_17) (linkAux_6 : PrimeNeZeroCond_45) (unifEqRoot : PrimeSubmodSubfieldCond_3) (linkAux_5 : PrimeNeZeroCond_30)
    (linkAux_11 : PrimeNeZeroCond_21)
    (hz : PrimeNeZeroCond_4) (linkAux_7 : PrimeNeZeroCond_18) (linkAux_13 : PrimeNeZeroCond_29) (linkAux_12 : PrimeNeZeroCond_27) :
        LamSubfieldCond := by
  intro lim p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ Λ h g v j link h0 hu hj hg0 hgh algMap147
  obtain ⟨i, hiL, hvar, hfix⟩ := fname p W m ι h
    (insert 0 (v.support ∪ v.support.biUnion fun l => (g.1 (bVec l)).support))
  have hi0Aux : i ≠ 0 := fun e => hiL (e ▸ Finset.mem_insert_self _ _)
  have hviImpl : v i = 0 := by
    by_contra hNeA
    exact hiL (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hNeA)))
  have hgi : ∀ l, v l ≠ 0 → g.1 (bVec l) i = 0 := fun l hl => by
    by_contra hNeA
    exact hiL (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨l, Finsupp.mem_support_iff.2 hl, Finsupp.mem_support_iff.2 hNeA⟩)))
  obtain ⟨s, hs⟩ := linkAux_10 p m i
  obtain ⟨h0Aux, hu', hi', hsmulA⟩ := linkAux_8 p m g v i h0 hg0 hgh hu
  obtain ⟨pMemIdeal, e1⟩ := signE p m Ω κ X Λ s i v j hs h0 hviImpl hu hj
  obtain ⟨hOverEq, e2⟩ := signE p m Ω κ X Λ s i (sumMvPoly g v) j hs h0Aux (hi' hgi) hu' hj
  have fixedFieldMemIcc := linkAux_11 lim unifEqRoot linkAux_5 hz linkAux_6 p W D S U lam m hU hI ok ι Ω κ X φ hφ link
      Λ.toWordSubmodSubfieldSubfieldRule h g s i
    ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) hs hi0Aux (valueEqZero_428 _ h0) (valueEqZero_428 _ hviImpl) hg0 hgh
    (fun l hl => ⟨hgi l (valueNeZero_173 hl), algMap147 l (valueNeZero_173 hl)⟩) hvar hfix
  rw [hsmulA] at fixedFieldMemIcc
  have hSubmodSubfieldEqInl : ModulesH (isHomMap (bVec i : VecPow p m) (m + 1 - j)) := .inl (smSingleton _ _)
  have hAevalEqEqInl : ModulesH (eval2 (bVec i : VecPow p m)) := .inl (Submodule.fg_span_singleton _)
  have on := linkAux_9 p W D S U lam m hU hI ok ι i (m + 1 - j) (Nat.sub_le _ _)
  replace e1 := congrArg (isHomA hφ) e1
  replace e2 := congrArg (isHomA hφ) e2
  simp only [isHomA, FMS.coneE] at e1 e2
  rw [← isHomA, ← isHomA, ← isHomA, ← isHomA, link _ hSubmodSubfieldEqInl, link _ hAevalEqEqInl] at e1 e2
  replace e1 := congrArg (h • ·) e1
  simp only [(linkAux_13 p W h).1, hfix _ on.1, hfix _ on.2] at e1
  rw [fixedFieldMemIcc] at e1
  refine linkAux_12 p W D S U lam m hU hI ok ι i (m + 1 - j) _ _ (Nat.sub_le _ _)
      (fun n hupAux hdn => ⟨?_, ?_⟩)
    (e1.trans e2.symm)
  · exact (linkAux_13 p W h).2 n _ (hfix _ hupAux) (hfix _ hdn)
      (linkAux_7 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n pMemIdeal hupAux hdn)
  · exact linkAux_7 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n hOverEq hupAux hdn

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)

namespace PrimeSubfieldCond_16

variable {p : ℕ} {m : ℕ} {s : stabPow p m} {i : ℕ}

theorem equivEq_20 (hs : EquivSwapCond s i) (l : ℕ) : ResGeo.column s l =
    ResGeo.column 1 (Equiv.swap 0 i l) := by
  simp only [ResGeo.column, hs l]
  rfl

theorem equivSwapApplyLeftEq (hs : EquivSwapCond s i) : s.1 (bVec 0) = bVec i := by
  rw [hs 0, Equiv.swap_apply_left]

theorem unfoldEquivEq_2 (hs : EquivSwapCond s i) : hyp s 0 = hyp 1 i := by
  unfold hyp
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, (equivEq_20 hs l).symm⟩
    rw [Set.mem_singleton_iff] at h ⊢
    exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at h ⊢
      exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm)
    · rw [equivEq_20 hs, Equiv.swap_apply_self]

theorem mulOneUnfold [Fact p.Prime] (hs : EquivSwapCond s i) {N : sr5 p m} (h : RkH 1 0 N) :
    RkH 1 i (valStrictBd s N) := by
  have exMatFull := h.valStrictBd s
  rw [mul_one] at exMatFull
  unfold RkH at exMatFull ⊢
  rw [unfoldEquivEq_2 hs, equivEq_20 hs, Equiv.swap_apply_left] at exMatFull
  exact exMatFull

variable [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}

theorem actEq_4 (g : stabPow p m) {M : FMS.{0} (PFC p)} {Φ : Ω.toSMS.Hom M.toSMS} (h : FMS.SubAppH Φ)
    (x : Ω.F) :
    isHomA h (X.a g • x) = isHomA ((X.act.coneStep g).comp h) x :=
  L2F.ext (funext fun _ => rfl)

theorem overAux_12 (hs : EquivSwapCond s i) {y : Ω.F} (hy : X.Over {N | RkH 1 0 N} y) :
    X.Over {N | RkH 1 i N} (X.a s • y) := fun M Φ h n hn => by
  rw [actEq_4]
  refine hy M _ _ n fun N hN => ?_
  rw [← actEq_4, X.zModSubfldEq s (RkH.inlInr11 hN)]
  exact hn _ (mulOneUnfold hs hN)

end PrimeSubfieldCond_16

open PrimeSubfieldCond_16 in
/-- 改写后证明条件 PrimeSubfieldCond_16。 -/
theorem fixLine : PrimeSubfieldCond_16 := by
  intro p _ m Ω κ X Λ s i v j hs hv0Aux hviImpl hvAux hj
  have fix : X.a s • Λ.line v j = Λ.line v j := Λ.swap s i v j hv0Aux hviImpl hvAux hj hs
  refine ⟨fix ▸ overAux_12 hs (Λ.overLine v j hv0Aux hvAux hj), ?_⟩
  have law := congrArg (X.a s • ·) (Λ.cNePow v j hv0Aux hvAux hj)
  simp only [sg17.boxE] at law
  rwa [fix, X.zModSubfldEq s (.inl (smSingleton (bVec 0) (m + 1 - j))),
    X.zModSubfldEq s (.inl (Submodule.fg_span_singleton (bVec 0 : VecPow p m))), spanSingletonEq, span21,
        Set.image_singleton,
    equivSwapApplyLeftEq hs] at law

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

end

section

open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.ResGeo

namespace PrimeSubgroupZModCond_3

def submodSubfieldZMod_5 (p m i : ℕ) : VecPow p m ≃ₗ[ZMod (p ^ (m + 1))] VecPow p m :=
  Finsupp.domLCongr (Equiv.swap 0 i)

theorem equivEq_19 (p m i l : ℕ) : submodSubfieldZMod_5 p m i (bVec l) = bVec (Equiv.swap 0 i l) := by
  simp [submodSubfieldZMod_5, bVec]

theorem subgroupZModMembership_2 (p m i : ℕ) : submodSubfieldZMod_5 p m i ∈ stabPow p m := by
  show ∀ᶠ n in atTop, submodSubfieldZMod_5 p m i (Finsupp.single n 1) = Finsupp.single n 1
  filter_upwards [eventually_gt_atTop (max 0 i)] with n hn
  have h0 : n ≠ 0 := by omega
  have hi : n ≠ i := by omega
  have := equivEq_19 p m i n
  simpa [bVec, Equiv.swap_apply_of_ne_of_ne h0 hi] using this

end PrimeSubgroupZModCond_3

open PrimeSubgroupZModCond_3 in
theorem equivEq_8 : PrimeSubgroupZModCond_3 := fun p _ m i =>
  ⟨⟨submodSubfieldZMod_5 p m i, subgroupZModMembership_2 p m i⟩, fun l => equivEq_19 p m i l⟩

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.PPM APF.ResGeo

namespace PrimeNeZeroCond_16

theorem atTopE (p m : ℕ) (ι : ℕ ↪ ℕ) (L : Finset ℕ) (I : Finset MAI) :
    ∃ i ∉ L, elimBind p m ι i ∉ I := by
  have fin : ((L : Set ℕ) ∪ (fun l => elimBind p m ι l) ⁻¹' (I : Set MAI)).Finite :=
    L.finite_toSet.union (I.finite_toSet.preimage fun a _ b _ e =>
        ι.injective (RenamingSubset.iffBoth.1 e))
  obtain ⟨i, hi⟩ := fin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Set.mem_preimage, not_or] at hi
  exact ⟨i, hi.1, hi.2⟩

theorem locEqZ_3 {Γ : Type} {h : MixRen} {I J : Finset MAI} (hI : Renaming h.1 I)
    (hd : Disjoint J I)
    {Z : MSS → Γ} (hZImpl : DependsOn Z (J : Set MAI)) : moveVar h Z = Z := by
  have symm := (ILeSqLe.iffRenaming.1 (RenamingMemIm.renaming2 hI)).1
  refine funext fun ω => hZImpl fun n hn => symm ω n ?_
  exact Finset.disjoint_left.1 hd hn

end PrimeNeZeroCond_16

open PrimeNeZeroCond_16 in
/-- 由 p 推出 PrimeNeZeroCond_16。 -/
theorem disjointElimBind_2 : PrimeNeZeroCond_16 := by
  intro p _ _ W m ι h L
  obtain ⟨I, hI⟩ := h.2
  obtain ⟨i, hiL, hRangeEqMemInsertOfMem⟩ := atTopE p m ι L I
  have hd : Disjoint {elimBind p m ι i} I := Finset.disjoint_singleton_left.2 hRangeEqMemInsertOfMem
  refine ⟨i, hiL, locEqZ_3 hI hd (dependsSF (Finset.mem_singleton_self _)),
      fun x hx => ?_⟩
  exact hx h I hI hd

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

private theorem gamEq_26 {p : ℕ} [Fact p.Prime] {W : ResGG p} [W.IsDense] {D : DigMod W}
    (S : PrSys D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : SrLam p (gam U) lam) (ι : ℕ ↪ ℕ) (h : sgEquiv) {a : VecPow p m}
    (ha : SgRk a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.wittLow (gam U) lam ι (isHomMap a j) = S.G (gam U) (m + 1) j (moveVar h (isHomE ι a)) := by
  rw [S.lamEqVec (smSingleton a j), S.wittEqAdd ok.pf ha hj, (S.eqvReflMat ok.pf hj).eqv h _ (lowDepends ha)]

theorem lamHa : PrimeNeZeroCond_45 := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj hvAux
  rw [gamEq_26 S ok ι h ha hj, hvAux]
  exact ((one_smul _ _).symm.trans (gamEq_26 S ok ι 1 ha' hj)).symm

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

end
end

/- P.M00731 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
open Matrix

namespace PrimeSubmodSubfieldCond

variable {p : ℕ} [Fact p.Prime]

def cardBd {B : Type} [Fintype B] (ν : B → ℕ) (x : B → WittVectorSubfieldCarrier p) : IsUnitRealZMODCondCarrier p :=
  Finsupp.mapDomain ν (Finsupp.equivFunOnFinite.symm x)

def DifferentiableIcc {B : Type} [Fintype B] (ν : B → ℕ) (C : Set (IsUnitRealZMODCondCarrier p))
    (M : Matrix B B (WittVectorSubfieldCarrier p)) : Prop :=
  ∀ x : B → WittVectorSubfieldCarrier p, cardBd ν x ∈ C → cardBd ν (M *ᵥ x) ∈ C

variable {B : Type} [Fintype B] {ν : B → ℕ}

theorem cardBdE (hν : ν.Injective) (x : B → WittVectorSubfieldCarrier p) (b : B) : cardBd ν x (ν b) = x b := by
  rw [cardBd, Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hν.injOn (Set.mem_univ b)]
  simp

theorem cardBoundEqZero (x : B → WittVectorSubfieldCarrier p) {l : ℕ} (hl : l ∉ Set.range ν) : cardBd ν x l = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ hl

theorem cardBoundEqZero_2 (x : B → WittVectorSubfieldCarrier p) {l : ℕ} (hl : ∀ b, ν b ≠ l) : cardBd ν x l = 0 :=
  cardBoundEqZero x (by rintro ⟨b, rfl⟩; exact hl b rfl)

theorem cardBdE4 (hν : ν.Injective) {w : IsUnitRealZMODCondCarrier p} {x : B → WittVectorSubfieldCarrier p} (h : ∀ b, w (ν b) = x b)
    (h' : ∀ l ∉ Set.range ν, w l = 0) : w = cardBd ν x := by
  ext l
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨b, rfl⟩ := hl
    rw [h, cardBdE hν]
  · rw [h' l hl, cardBoundEqZero x hl]

theorem mvPolyEq_54 {m : ℕ} (a : VecPow p m) (l : ℕ) : mvPolyAux_30 a l = ((a l).val : WittVectorSubfieldCarrier p) := by
  simp [mvPolyAux_30]

theorem finsuppEq_52 {m : ℕ} (l : ℕ) (c : ZMod (p ^ (m + 1))) :
    mvPolyAux_30 (Finsupp.single l c) = Finsupp.single l (c.val : WittVectorSubfieldCarrier p) := by
  ext k
  rw [mvPolyEq_54]
  by_cases h : l = k <;> simp [h]

theorem finsuppEq_55 {m : ℕ} (l : ℕ) : mvPolyAux_30 (bVec l : VecPow p m) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  rw [finsuppEq_52, ZMod.val_one, Nat.cast_one]

/-- 求出 sumMvPoly (sm42 j u) w 的等价表达式。 -/
theorem submodEqErase_3 {m : ℕ} (j : ℕ) (u : VecPow p m) (w : IsUnitRealZMODCondCarrier p) :
    sumMvPoly (sm42 j u) w = w + w j • mvPolyAux_30 (u.erase j) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  have key : ∀ l, mvPolyAux_30 ((sm42 j u).1 (bVec l)) =
      Finsupp.single l 1 + if l = j then mvPolyAux_30 (u.erase j) else 0 := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simp only [smEqErase2, ↓reduceIte]
      ext k
      rw [mvPolyEq_54, Finsupp.add_apply, Finsupp.add_apply, mvPolyEq_54]
      rcases eq_or_ne k l with rfl | hk
      · simp [ZMod.val_one]
      · simp [Ne.symm hk]
    · simp only [smId25 u hl, hl, ↓reduceIte, add_zero, finsuppEq_55]
  unfold sumMvPoly
  simp_rw [key, smul_add, smul_ite, smul_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finsupp.sum_add, Finsupp.sum_single, Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_smul]

theorem powDvdZMod {m : ℕ} (c : ℤ) :
    (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣ (((c : ZMod (p ^ (m + 1))).val : ℕ) : WittVectorSubfieldCarrier p) - (c : WittVectorSubfieldCarrier p) := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((c : ZMod (p ^ (m + 1))).val : ℤ) - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  simpa using (Int.castRingHom (WittVectorSubfieldCarrier p)).map_dvd h

omit [Fact p.Prime] in
theorem sm31 {m j f : ℕ} {u : VecPow p m} (hu : u f = 0) : valStrictBd (sm42 j u) (hyp 1 f) = hyp 1 f :=
  smEquivEq fun v => by
    rw [sgModIff, sgModIff, smEqErase, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_apply]
    split_ifs <;> simp [hu]

theorem transvectionEqAdd [DecidableEq B] (a b : B) (c : WittVectorSubfieldCarrier p) (x : B → WittVectorSubfieldCarrier p) (k : B) :
    (transvection a b c *ᵥ x) k = x k + if k = a then c * x b else 0 := by
  rw [transvection, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec, Function.update_apply,
      Pi.zero_apply]

variable {m : ℕ} {F : Finset ℕ} {C : Set (IsUnitRealZMODCondCarrier p)}

theorem hcongRange (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : IsUnitRealZMODCondCarrier p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) →
        v.RealZMODCond (m + 1) v' → v' ∈ C)
    {g h : Matrix B B (WittVectorSubfieldCarrier p)} (hgh : ∀ a b, (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣ g a b - h a b)
    (hg : DifferentiableIcc ν C g) :
    DifferentiableIcc ν C h := by
  intro x hx
  refine hcong _ _ (hg x hx) (fun f hf => cardBoundEqZero_2 _ (hF f hf))
    (fun f hf => cardBoundEqZero_2 _ (hF f hf)) fun l => ?_
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨k, rfl⟩ := hl
    rw [cardBdE hν, cardBdE hν]
    simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
    exact Finset.dvd_sum fun c _ => (hgh k c).mul_right _
  · rw [cardBoundEqZero _ hl, cardBoundEqZero _ hl, sub_zero]
    exact dvd_zero _

/-- 分情况证明关于维特向量的断言。 -/
theorem matrixTransvection [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : IsUnitRealZMODCondCarrier p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) →
        v.RealZMODCond (m + 1) v' → v' ∈ C)
    (homMove : ∀ (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p), v ∈ C → (∀ f ∈ F, v f = 0) →
      (∀ f ∈ F, g.1 (bVec f) = bVec f ∧ valStrictBd g (hyp 1 f) = hyp 1 f) → sumMvPoly g v ∈ C)
    {a b : B} (hab : a ≠ b) (c : ℤ) : DifferentiableIcc ν C (transvection a b (c : WittVectorSubfieldCarrier p)) := by
  intro x hx
  have hNeA : ν a ≠ ν b := hν.ne hab
  have hvan : ∀ f ∈ F, cardBd ν x f = 0 := fun f hf => cardBoundEqZero_2 _ (hF f hf)
  have hm := homMove (sm42 (ν b) (Finsupp.single (ν a) (c : ZMod (p ^ (m + 1))))) _ hx hvan fun f hf =>
    ⟨smId25 _ (hF f hf b).symm, sm31 (Finsupp.single_eq_of_ne (hF f hf a).symm)⟩
  rw [submodEqErase_3, Finsupp.erase_single_ne hNeA.symm, finsuppEq_52, cardBdE hν] at hm
  refine hcong _ _ hm (fun f hf => ?_) (fun f hf => cardBoundEqZero_2 _ (hF f hf))
      fun l => ?_
  · simp [hvan f hf, Finsupp.single_eq_of_ne (hF f hf a).symm]
  · by_cases hl : l ∈ Set.range ν
    · obtain ⟨k, rfl⟩ := hl
      rw [cardBdE hν, transvectionEqAdd, Finsupp.add_apply, cardBdE hν,
          Finsupp.smul_apply]
      by_cases hk : k = a
      · subst hk
        rw [Finsupp.single_eq_same]
        simp only [↓reduceIte]
        rw [smul_eq_mul, add_sub_add_left_eq_sub, mul_comm (c : WittVectorSubfieldCarrier p),
          ← mul_sub]
        exact (powDvdZMod c).mul_left _
      · simp [Finsupp.single_eq_of_ne (hν.ne hk), hk]
    · have hla : l ≠ ν a := fun h => hl ⟨a, h.symm⟩
      rw [Finsupp.add_apply, cardBoundEqZero _ hl, cardBoundEqZero _ hl,
          Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hla]
      simp

/-- 分情况证明关于维特向量的断言。 -/
theorem diagonalUpdate [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (evalEqNatDegree : ∀ (a : ℕ) (t : (PFC p)ˣ) (v : IsUnitRealZMODCondCarrier p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
      v.update a (WittVector.teichmuller p (t : PFC p) * v a) ∈ C) (a : B) (t : (PFC p)ˣ) :
    DifferentiableIcc ν C (diagonal (Function.update 1 a (WittVector.teichmuller p (t : PFC p)))) := by
  intro x hx
  have hs := evalEqNatDegree (ν a) t _ hx (fun f hf => cardBoundEqZero_2 _ (hF f hf)) fun h =>
      hF _ h a rfl
  convert hs using 1
  symm
  refine cardBdE4 hν (fun k => ?_) fun l hl => ?_
  · rw [Finsupp.update_apply, mulVec_diagonal, cardBdE hν, cardBdE hν]
    by_cases hk : k = a
    · subst hk
      simp
    · simp [hν.ne hk, Function.update_of_ne hk]
  · have hla : l ≠ ν a := by rintro rfl; exact hl ⟨a, rfl⟩
    simp [Finsupp.update_apply, hla, cardBoundEqZero _ hl]

end PrimeSubmodSubfieldCond

open PrimeSubmodSubfieldCond in
/-- 用反证法证明条件 PrimeSubmodSubfieldCond。 -/
theorem hclosureHcong : PrimeSubmodSubfieldCond := by
  intro hIndepGt_3 hclosureImpl p _ m F C hint hcong homMove evalEqNatDegree v hvAux hFAux_2
  classical
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (F ∪ v.support)
  have heF : e ∉ F := fun h => he (Finset.mem_union_left _ h)
  have htRank : v e = 0 := Finsupp.notMem_support_iff.1 fun h => he (Finset.mem_union_right _ h)
  let ν : Option v.support → ℕ := fun o => o.elim e Subtype.val
  have hν : ν.Injective := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h
    · rfl
    · exact (Finsupp.mem_support_iff.1 hb ((show b = e from h.symm) ▸ htRank)).elim
    · exact (Finsupp.mem_support_iff.1 ha ((show a = e from h) ▸ htRank)).elim
    · exact congrArg some (Subtype.ext h)
  have hF : ∀ f ∈ F, ∀ b, ν b ≠ f := by
    rintro f hf (_ | ⟨a, ha⟩) rfl
    · exact heF hf
    · exact Finsupp.mem_support_iff.1 ha (hFAux_2 _ hf)
  let w : Matrix Unit v.support (WittVectorSubfieldCarrier p) := fun _ l => v l
  have hw : IsFrame w := by
    obtain ⟨analyticAtA, hAlgNeZero⟩ := hvAux
    rw [IsFrame, linearIndependent_unique_iff]
    intro h
    have h0 := congrFun h ⟨analyticAtA, Finsupp.mem_support_iff.2 hAlgNeZero.ne_zero⟩
    exact (hAlgNeZero.map WittVector.constantCoeff).ne_zero
        (by simpa [WittVector.constantCoeff_apply, w] using h0)
  obtain ⟨i, g, hg, mulLeAdd⟩ := hclosureImpl p v.support Unit w hw
  have hQ := (hIndepGt_3 p (m + 1) (Option v.support) (DifferentiableIcc ν C)
    (fun a b c hab => matrixTransvection hν hF hcong homMove hab c)
        (fun a t => diagonalUpdate hν hF evalEqNatDegree a t)
    (fun x hx => by rwa [one_mulVec]) (fun g h hg hh x
        hx => by rw [← mulVec_mulVec]; exact hg _ (hh x hx))
    (fun g h hgh hg => hcongRange hν hF hcong hgh hg)).2 gᵀ (by rw [det_transpose, hg])
  set r : Option v.support := some (i ())
  have hbasis : cardBd ν (Pi.single r 1) ∈ C := by
    have hmem := hint (bVec (ν r)) ⟨finsuppCongr p m 0 (ν r), by simp [ResGeo.column, equivE]⟩
      fun f hf => Finsupp.single_eq_of_ne (hF f hf r).symm
    rw [finsuppEq_55] at hmem
    convert hmem using 1
    symm
    refine cardBdE4 hν (fun k => ?_) fun l hl => ?_
    · by_cases hk : k = r
      · subst hk
        simp
      · rw [Finsupp.single_eq_of_ne (hν.ne hk), Pi.single_eq_of_ne hk]
    · exact Finsupp.single_eq_of_ne fun h => hl ⟨r, h.symm⟩
  convert hQ _ hbasis using 1
  rw [mulVec_single_one]
  refine cardBdE4 hν (fun k => ?_) fun l hl => ?_
  · rcases k with _ | l
    · simp [ν, htRank, r, (mulLeAdd ()).1]
    · simp [ν, r, (mulLeAdd ()).2, w]
  · by_contra h
    exact hl ⟨some ⟨l, Finsupp.mem_support_iff.2 h⟩, rfl⟩

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

namespace PrimeNeZeroCond_30

variable {p m : ℕ} [Fact p.Prime]

open Classical in
def rootSharpMordellConjecture_3 {M : FMS.{0} (PFC p)} (L : VecPow p m → MatMod M) (D : ℕ) : VecPow p m → List (VecPow p m × PFC p) →
    (mvMat M)ˣ
  | _, [] => 1
  | v, l :: u => if h : l.2 = 0 then rootSharpMordellConjecture_3 L D v u else
      ((L v).tor p D (Units.mk0 _ h))⁻¹ * (L (v + l.1)).tor p D (Units.mk0 _ h) * rootSharpMordellConjecture_3 L D
          (v + l.1) u

variable {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)

theorem indicatorEq_9 (D : ℕ) (v : VecPow p m) (u : List (VecPow p m × PFC p)) : X.maxLeRange D v u =
    rootSharpMordellConjecture_3 X.mvP3 D v u := by
  induction u generalizing v with
  | nil => rfl
  | cons l u ih => simp only [SFModules.maxLeRange, rootSharpMordellConjecture_3, ih]

theorem unitsEq_7 {M M' : FMS.{0} (PFC p)} {Φ : M.toSMS.Hom M'.toSMS} (hΦ : FMS.SubAppH Φ)
    (L : VecPow p m → MatMod M)
    (D : ℕ) (v : VecPow p m) (u : List (VecPow p m × PFC p)) :
    Units.map (appIdSub Φ).toMonoidHom (rootSharpMordellConjecture_3 L D v u) = rootSharpMordellConjecture_3 (fun w => MatMod.map hΦ (L w)) D v u := by
  induction u generalizing v with
  | nil => exact map_one _
  | cons l u ih =>
    simp only [rootSharpMordellConjecture_3]
    split_ifs
    · exact ih v
    · rw [map_mul, map_mul, map_inv, MatMod.unitsEqTor, MatMod.unitsEqTor, ih]

theorem nilConsMem {M : FMS.{0} (PFC p)} (L L' : VecPow p m → MatMod M) (g : stabPow p m)
    (P : AddSubmonoid (VecPow p m))
    (hL : ∀ w ∈ P, L w = L' (g.1 w)) (D : ℕ) (u : List (VecPow p m × PFC p)) (hu : ∀ l ∈ u, l.1 ∈ P) :
    ∀ v ∈ P, rootSharpMordellConjecture_3 L D v u = rootSharpMordellConjecture_3 L' D (g.1 v) (u.map fun l => (g.1 l.1, l.2)) := by
  induction u with
  | nil => intro v _; rfl
  | cons l u ih =>
    intro v hvAux
    have ih := ih fun l hl => hu l (List.mem_cons_of_mem _ hl)
    have hl := add_mem hvAux (hu l List.mem_cons_self)
    simp only [List.map_cons, rootSharpMordellConjecture_3]
    split_ifs
    · exact ih v hvAux
    · rw [hL v hvAux, hL _ hl, ih _ hl, map_add]

theorem mapListSumMapMapGt (g : stabPow p m) (u : List (VecPow p m × PFC p)) : suppLeUniv (u.map fun l => (g.1 l.1, l.2)) =
    g.1 (suppLeUniv u) := by
  rw [suppLeUniv, suppLeUniv, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

theorem pMem4 {P : AddSubmonoid (VecPow p m)} {u : List (VecPow p m × PFC p)} (h : ∀ l ∈ u, l.1 ∈ P) :
    suppLeUniv u ∈ P := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

theorem mvP48 (D : ℕ) (u : List (VecPow p m × PFC p)) : X.rkEqSm D u =
    sgSub (X.maxLeRange D 0 u) • (X.mvP3 (suppLeUniv u)).up := by
  have h := X.smEqSgSub D 0 u
  rwa [smEqZ, map_one, one_smul, zero_add] at h

theorem isHomogEqMvPoly {M : FMS.{0} (PFC p)} {Φ : Ω.toSMS.Hom M.toSMS} (hΦ : FMS.SubAppH Φ) (D : ℕ)
    (u : List (VecPow p m × PFC p)) :
    isHomA hΦ (X.rkEqSm D u) = sgSub (rootSharpMordellConjecture_3 (fun w => MatMod.map hΦ (X.mvP3 w)) D 0 u) •
        (MatMod.map hΦ (X.mvP3 (suppLeUniv u))).up := by
  rw [mvP48, isHomEqSgSub, indicatorEq_9, unitsEq_7]
  rfl

theorem actEq_4 {M : FMS.{0} (PFC p)} {Φ : Ω.toSMS.Hom M.toSMS} (hΦ : FMS.SubAppH Φ) (g : stabPow p m)
    (x : Ω.F) :
    isHomA hΦ (X.a g • x) = isHomA ((X.act.coneStep g).comp hΦ) x :=
  L2F.ext (funext fun _ => rfl)

theorem isHomogEq_2 {M M' M'' : FMS.{0} (PFC p)} {Φ : M.toSMS.Hom M'.toSMS} {Ψ : M'.toSMS.Hom M''.toSMS}
    (hΦ : FMS.SubAppH Φ) (hΨ : FMS.SubAppH Ψ) (x : M.F) : isHomA (hΦ.comp hΨ) x =
        isHomA hΨ (isHomA hΦ x) :=
  L2F.ext (funext fun _ => rfl)

omit [Fact p.Prime] in
theorem wEq_18 {s : stabPow p m} {i : ℕ} (hs : EquivSwapCond s i) {w : VecPow p m} (h0 : w 0 = 0) (hi : w i = 0) :
    s.1 w = w := by
  conv_lhs => rw [← Finsupp.sum_single w]
  conv_rhs => rw [← Finsupp.sum_single w]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hw := Finsupp.mem_support_iff.1 hl
  have hAlgNeZero : l ≠ 0 := by rintro rfl; exact hw h0
  have hli : l ≠ i := by rintro rfl; exact hw hi
  have e := hs l
  rw [Equiv.swap_apply_of_ne_of_ne hAlgNeZero hli] at e
  rw [← Finsupp.smul_single_one, map_smul]
  exact congrArg _ e

theorem mulEqMulOneEq {s : stabPow p m} {i : ℕ} (hs : EquivSwapCond s i) : valStrictBd s (hyp 1 0) = hyp 1 i := by
  rw [mul72, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, (hs l).symm⟩
    exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_right 0 i)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, ?_⟩
    · exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_left 0 i)
    · change s.1 (bVec _) = bVec l
      rw [hs, Equiv.swap_apply_self]

theorem isHomogEqAevalEq {M : FMS.{0} (PFC p)} {φ : Ω.toSMS.Hom M.toSMS} (hφ : FMS.SubAppH φ)
    (z : sr5 p m → M.F)
    (hz : ∀ N, ModulesH N → isHomA hφ (X.ζ N) = z N) {s : stabPow p m} {i : ℕ} (hs : EquivSwapCond s i) {w : VecPow p m}
    (h0 : w 0 = 0) (hi : w i = 0) :
    isHomA ((X.act.coneStep s).comp hφ) (X.mvP3 w).up = z (eval2 (bVec i + w)) ∧
      isHomA ((X.act.coneStep s).comp hφ) (X.mvP3 w).degEv = z (hyp 1 i) := by
  constructor
  · change isHomA _ (X.ζ (eval2 (bVec 0 + w.erase 0))) = _
    rw [← actEq_4, X.zModSubfldEq s (.inl (Submodule.fg_span_singleton _)), span21, Set.image_singleton,
        map_add,
      Finsupp.erase_of_notMem_support (by simpa using h0), wEq_18 hs h0 hi, hs,
          Equiv.swap_apply_left]
    exact hz _ (.inl (Submodule.fg_span_singleton _))
  · change isHomA _ (X.ζ (hyp 1 0)) = _
    rw [← actEq_4, X.zModSubfldEq s (.inr (SupportedFrange.sgZMod11 0)), mulEqMulOneEq hs]
    exact hz _ (.inr (SupportedFrange.sgZMod11 i))

omit [Fact p.Prime] in
theorem addEq_300 (ι : ℕ ↪ ℕ) (a b : VecPow p m) : isHomE ι (a + b) = isHomE ι a + isHomE ι b := by
  funext ω
  simp [isHomE, ResGeo.linearForm, Finsupp.sum_add_index', add_mul]

def addSubmonoidSubmodSubfield (h : sgEquiv) (g : stabPow p m) (ι : ℕ ↪ ℕ) (i : ℕ) : AddSubmonoid (VecPow p m) :=
  { carrier := {w | w 0 = 0 ∧ w i = 0 ∧ g.1 w 0 = 0 ∧ g.1 w i = 0 ∧ moveVar h (isHomE ι w) = isHomE ι (g.1 w)}
  , add_mem' := by
      rintro a b ⟨a0, algebraicIndependentElim, swapApplyEqIff_4, swapApplyEqIff_3, ha⟩ ⟨b0A, bi, swapApplyEqIff_2, swapApplyEqIff_5, hb⟩
      refine ⟨by simp [a0, b0A], by simp [algebraicIndependentElim, bi], by simp [swapApplyEqIff_4, swapApplyEqIff_2], by simp [swapApplyEqIff_3, swapApplyEqIff_5], ?_⟩
      rw [map_add, addEq_300, addEq_300, ← ha, ← hb]
      rfl
    zero_mem' := by
      refine ⟨rfl, rfl, by simp, by simp, ?_⟩
      simp only [map_zero]
      funext ω
      simp [isHomE, ResGeo.linearForm] }

end PrimeNeZeroCond_30

open PrimeNeZeroCond_30 in
/-- 逐点验证条件 PrimeNeZeroCond_30。 -/
theorem lamAct : PrimeNeZeroCond_30 := by
  intro hHZ lamAux_118 p _ _ W _ D S U lam m hU hUI ep3 ι Ω κ X φ hφ zetaAux_5 h g s i E u hs hi0Aux hu heiImpl hfix
  let K := (X.act.coneStep s).comp hφ
  have hu' : ∀ l ∈ u, l.1 ∈ addSubmonoidSubmodSubfield h g ι i := hu
  have hL : ∀ w ∈ addSubmonoidSubmodSubfield h g ι i, MatMod.map (K.comp (W.rank_act h)) (X.mvP3 w) =
      MatMod.map K (X.mvP3 (g.1 w)) := by
    rintro w ⟨h0, hi, hg0, hgi, hvAux⟩
    obtain ⟨up, degEv⟩ := isHomogEqAevalEq X hφ _ zetaAux_5 hs h0 hi
    obtain ⟨up', hAddEqCastLe⟩ := isHomogEqAevalEq X hφ _ zetaAux_5 hs hg0 hgi
    refine MatMod.ext ?_ ?_
    · change isHomA (K.comp (W.rank_act h)) (X.mvP3 w).up = isHomA K (X.mvP3 (g.1 w)).up
      rw [isHomogEq_2 K (W.rank_act h), up, up']
      have e := lamAux_118 p W D S U lam m hU hUI ep3 ι h (bVec i + w) (bVec i + g.1 w) (m + 1)
        (isUnitOneLike (l := i) (by simp [hi])) (isUnitOneLike (l := i) (by simp [hgi])) le_rfl
        (by rw [addEq_300, addEq_300, ← hvAux]; exact congrArg (· + moveVar h (isHomE ι w)) heiImpl)
      rwa [addEqSpan, addEqSpan] at e
    · change isHomA (K.comp (W.rank_act h)) (X.mvP3 w).degEv = isHomA K (X.mvP3 (g.1 w)).degEv
      rw [isHomogEq_2 K (W.rank_act h), degEv, hAddEqCastLe]
      exact hfix _ (hHZ p W D S U lam m ι i hU hUI ep3).2
  rw [actEq_4, actEq_4, show h • isHomA K (X.rkEqSm E u) = isHomA (K.comp (W.rank_act h)) (X.rkEqSm E u) from
    L2F.ext (funext fun _ => rfl), isHomogEqMvPoly, isHomogEqMvPoly,
        nilConsMem _ (fun w => MatMod.map K (X.mvP3 w)) g _ hL E u hu' 0
    (zero_mem _), map_zero,
    mapListSumMapMapGt, hL _ (pMem4 hu')]

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

end
end

/- P.M48404 -/
section
section

open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)

namespace PrimeSubfieldCond_12

theorem realZMODCondV {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : IsUnitRealZMODCondCarrier p} (huv : u.RealZMODCond n v)
    (hvw : v.RealZMODCond n w) : u.RealZMODCond n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h

end PrimeSubfieldCond_12

/-- 由 subfieldAux_129 推出 PrimeSubfieldCond_12。 -/
theorem wordAux_3 : PrimeSubfieldCond_12 := by
  intro subfieldAux_129 hcardAux_6 p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := hcardAux_6 p m w hw
  exact (subfieldAux_129 p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (PrimeSubfieldCond_12.realZMODCondV huw hc))

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)

namespace PrimeSubfieldCond_7
variable {p m : ℕ}

theorem cEqZero_9 {a : VecPow p m} (ha : SgRk a) {c : ZMod (p ^ (m + 1))} (h : c • a = 0) :
    c = 0 := by
  obtain ⟨g, rfl⟩ := ha
  have e : g.1 (c • bVec 0) = g.1 0 := by rw [map_smul, map_zero]; exact h
  simpa using DFunLike.congr_fun (g.1.injective e) 0

theorem aevalEqEqBot {a : VecPow p m} (h0 : a 0 = 0) (j : ℕ) : eval2 (bVec 0) ⊓ isHomMap a j = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx₂
  have e := DFunLike.congr_fun hd 0
  simp [h0] at e
  simp [← e]

variable [Fact p.Prime]

/-- 由双向不等式得到左端表达式等于 isHomMap (bVec 0) (m + 1 - j)。 -/
theorem aevalEqEqAdd_2 {a : VecPow p m} (h0 : a 0 = 0) (ha : SgRk a) {j : ℕ} (hj : j ≤ m + 1) :
    eval2 (bVec 0 + (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a) ⊓ eval2 (bVec 0) = isHomMap (bVec 0) (m + 1 - j) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hb
  have kill : (p : ZMod (p ^ (m + 1))) ^ j • b = 0 := by
    rw [hb, smul_smul, ← pow_add, Nat.add_sub_cancel' hj, AddIsComplIff.zEqZero le_rfl, zero_smul]
  rw [isHomMap, Nat.sub_sub_self hj]
  refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
    have hcb : c • b ∈ eval2 (bVec 0) ⊓ isHomMap a j := by
      refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩
      have := Submodule.sub_mem _ hx₂ (Submodule.smul_mem _ c
          (Submodule.mem_span_singleton_self (bVec 0 : VecPow p m)))
      rwa [smul_add, add_sub_cancel_left] at this
    rw [aevalEqEqBot h0, Submodule.mem_bot, hb, smul_smul] at hcb
    have hc := cEqZero_9 ha hcb
    rw [mul_comm, ← AddIsComplIff.zModIff3, AddIsComplIff.zModIff2 le_rfl, Nat.sub_sub_self hj] at hc
    obtain ⟨d, rfl⟩ := hc
    rw [smul_add, mul_comm _ d, mul_smul, mul_smul, kill, smul_zero, add_zero]
    exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
  · refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
    have := Submodule.smul_mem (eval2 (bVec 0 + b)) ((p : ZMod (p ^ (m + 1))) ^ j)
        (Submodule.mem_span_singleton_self _)
    rwa [smul_add, kill, add_zero] at this

theorem mvPolyZMod_3 (a : VecPow p m) (k : ℕ) :
    (mvPolyAux_30 ((p : ZMod (p ^ (m + 1))) ^ k • a)).RealZMODCond (m + 1) ((p : WittVectorSubfieldCarrier p) ^ k • mvPolyAux_30 a) := by
  intro l
  set n := p ^ k * (a l).val with hn
  have cast : ((p : ZMod (p ^ (m + 1))) ^ k • a) l = (n : ZMod (p ^ (m + 1))) := by
    simp [hn]
  have e : (n : WittVectorSubfieldCarrier p) = ((p ^ (m + 1) : ℕ) : WittVectorSubfieldCarrier p) * (n / p ^ (m + 1) : ℕ) +
      (n % p ^ (m + 1) : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have e' : (p : WittVectorSubfieldCarrier p) ^ k * ((a l).val : WittVectorSubfieldCarrier p) = n := by simp [hn]
  refine ⟨-((n / p ^ (m + 1) : ℕ) : WittVectorSubfieldCarrier p), ?_⟩
  simp only [mvPolyAux_30, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, cast,
      ZMod.val_natCast, e', e]
  push_cast
  ring

variable {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}

theorem subfieldEqTor {b : VecPow p m} (hb : b 0 = 0) (D : ℕ) :
    X.rkEqSm D (submodSubfieldSubfield D [(b, 1)]) = X.ζ (eval2 (bVec 0 + b)) := by
  have h1 : Units.mk0 (1 : PFC p) one_ne_zero = 1 := Units.ext rfl
  have hr : subfieldAux_7 (p := p) D 1 = 1 := map_one (iterateFrobeniusEquiv (PFC p) p D).symm
  simp only [submodSubfieldSubfield, List.map_cons, List.map_nil, hr, SFModules.rkEqSm, SFModules.subA6, List.prod_cons,
      List.prod_nil, mul_one]
  rw [SFModules.gam, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.zModSubfldEq _ (Or.inl (Submodule.fg_span_singleton _)), aevalId3L, smEqErase, Finsupp.single_eq_same,
        one_smul,
    Finsupp.erase_of_notMem_support (by simpa using hb)]

theorem wittVectorEq (hL : PrimeSubfieldCond_2) (O : WordSubmodSubfieldSubfieldRule X) {a : VecPow p m} (h0 : a 0 = 0) (k : ℕ) :
    O.pt ((p : WittVectorSubfieldCarrier p) ^ k • mvPolyAux_30 a) = X.ζ (eval2 (bVec 0 + (p : ZMod (p ^ (m + 1))) ^ k • a)) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ k • a with hbdAux
  have hb : b 0 = 0 := by simp [hbdAux, h0]
  have hw : (wittVectorTeichmuller [(b, (1 : PFC p))]).RealZMODCond (m + 1) ((p : WittVectorSubfieldCarrier p) ^ k • mvPolyAux_30 a) := by
    simpa [wittVectorTeichmuller] using mvPolyZMod_3 a k
  have lim := O.word [(b, 1)] _ (by simpa using hb) hw
  have const : AtTopCond_2 p (fun D => X.rkEqSm D (submodSubfieldSubfield D [(b, 1)])) (X.ζ (eval2 (bVec 0 + b))) :=
    ⟨0, .of_forall fun D => by dsimp only; rw [subfieldEqTor hb]; exact SuccH.reflA _ (zero_div _).ge⟩
  exact (hL p Ω _).2.1 _ _ lim const

end PrimeSubfieldCond_7

open PrimeSubfieldCond_7 in
/-- 由双向不等式得到条件 PrimeSubfieldCond_7。 -/
theorem zModSubmodSubfield : PrimeSubfieldCond_7 := by
  intro hL p _ m Ω κ X O a j h0 ha hj
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hbdAux
  have fg : ∀ v : VecPow p m, ModulesH (eval2 v) := fun v => Or.inl (Submodule.fg_span_singleton v)
  have hE : isHomMap (bVec 0 : VecPow p m) (m + 1 - j) ≤ eval2 (bVec 0) :=
    (Submodule.span_singleton_le_iff_mem _ _).2
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have disjointSpan := aevalEqEqBot h0 j
  refine ⟨SFModules.Over.zeta (X := X) (show RkH 1 0 (isHomMap a j) from Or.inl
      ⟨Submodule.fg_span_singleton _, ?_⟩), ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (sgModIff.2 (by simp [h0]))
  have hLE : isHomMap a j ⊓ isHomMap (bVec 0 : VecPow p m) (m + 1 - j) = ⊥ :=
    eq_bot_iff.2 (disjointSpan ▸ le_inf (inf_le_right.trans hE) inf_le_left)
  have hsup : isHomMap a j ⊔ isHomMap (bVec 0 : VecPow p m) (m + 1 - j) ⊔ eval2 (bVec 0) = eval2 (bVec 0 + b) ⊔ eval2 (bVec 0) := by
    rw [sup_assoc, sup_eq_right.2 hE]
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
    · have := Submodule.sub_mem _ (Submodule.mem_sup_left
          (Submodule.mem_span_singleton_self (bVec 0 + b)))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (bVec 0 : VecPow p m)) :
          (bVec 0 : VecPow p m) ∈ eval2 (bVec 0 + b) ⊔ eval2 (bVec 0))
      rwa [add_sub_cancel_left] at this
    · exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hinf : (isHomMap a j ⊔ isHomMap (bVec 0 : VecPow p m) (m + 1 - j)) ⊓ eval2 (bVec 0) =
      isHomMap (bVec 0 : VecPow p m) (m + 1 - j) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hE, inf_comm, disjointSpan, sup_bot_eq]
  rw [X.bGt.mod (isHomMap a j) (isHomMap (bVec 0 : VecPow p m) (m + 1 - j)) (fg _) (fg _), hLE, X.bGt.bot, boxEqTop,
    X.bGt.mod (isHomMap a j ⊔ isHomMap (bVec 0 : VecPow p m) (m + 1 - j)) (eval2 (bVec 0 : VecPow p m))
        (.inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))) (fg _),
    wittVectorEq hL O h0, X.bGt.mod (eval2 (bVec 0 + b)) (eval2 (bVec 0 : VecPow p m)) (fg _) (fg _), hsup, hinf,
        aevalEqEqAdd_2 h0 ha hj]

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)

namespace PrimeSubfieldCond_11

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem finsuppSumSmulIndexEq (g : stabPow p m) (c : WittVectorSubfieldCarrier p) (v : IsUnitRealZMODCondCarrier p) : sumMvPoly g (c • v) =
    c • sumMvPoly g v := by
  unfold sumMvPoly
  rw [Finsupp.sum_smul_index (h := fun l x => x • mvPolyAux_30 (g.1 (bVec l))) fun _ => zero_smul _ _,
      Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _

theorem submodSubfieldEq_5 (g : stabPow p m) (hg : g.1 (bVec 0) = bVec 0) (k : ℕ) : valStrictBd g (isHomMap (bVec 0) k) =
    isHomMap (bVec 0) k := by
  rw [spanSingletonEq, hg]

theorem aevalEqEq_50 (g : stabPow p m) (hg : g.1 (bVec 0) = bVec 0) : valStrictBd g (eval2 (bVec 0 : VecPow p m)) = eval2 (bVec 0) := by
  rw [eval2, span21, Set.image_singleton, hg]

theorem hypEqMulEq {g : stabPow p m} (hg : g.1 (bVec 0) = bVec 0) (hh : valStrictBd g (hyp 1 0) = hyp 1 0) {N : sr5 p m}
    (h : RkH 1 0 N) : RkH 1 0 (valStrictBd g N) := by
  have exMatFull := h.valStrictBd g
  have hyp_eq : hyp (g * 1) 0 = hyp 1 0 := by rw [← mul72, hh]
  unfold RkH at exMatFull ⊢
  rw [hyp_eq] at exMatFull
  simp only [ResGeo.column, mul_one, hg] at exMatFull
  exact exMatFull

variable {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}

theorem actEq_4 (g : stabPow p m) {M : FMS.{0} (PFC p)} {Φ : Ω.toSMS.Hom M.toSMS} (h : FMS.SubAppH Φ)
    (x : Ω.F) :
    isHomA h (X.a g • x) = isHomA ((X.act.coneStep g).comp h) x :=
  L2F.ext (funext fun _ => rfl)

theorem overAux_13 {g : stabPow p m} (hg : g.1 (bVec 0) = bVec 0) (hh : valStrictBd g (hyp 1 0) = hyp 1 0) {y : Ω.F}
    (hy : X.Over {N | RkH 1 0 N} y) : X.Over {N | RkH 1 0 N} (X.a g • y) := fun M Φ h n hn => by
  rw [actEq_4]
  refine hy M _ _ n fun N hN => ?_
  rw [← actEq_4, X.zModSubfldEq g (RkH.inlInr11 hN)]
  exact hn _ (hypEqMulEq hg hh hN)

end PrimeSubfieldCond_11

open PrimeSubfieldCond_11 in
/-- 改写后证明条件 PrimeSubfieldCond_11。 -/
theorem overLineLaw : PrimeSubfieldCond_11 := by
  intro p _ m Ω κ X O g v j y hvAux hg hh hy
  obtain ⟨overLine, law⟩ := hy
  refine ⟨overAux_13 hg hh overLine, ?_⟩
  have off : ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) 0 = 0 := by
    rw [Finsupp.smul_apply, hvAux, smul_zero]
  have isHomogDvdCastRingHom := X.zModSubfldEq g (.inl (smSingleton (bVec 0) (m + 1 - j)))
  have logDetEqMax := X.zModSubfldEq g (.inl (Submodule.fg_span_singleton (bVec 0 : VecPow p m)))
  rw [submodSubfieldEq_5 g hg] at isHomogDvdCastRingHom
  rw [aevalEqEq_50 g hg] at logDetEqMax
  rw [← finsuppSumSmulIndexEq, ← O.move g _ off hg hh, ← isHomogDvdCastRingHom, ← logDetEqMax, ← sg17.boxE, ← sg17.boxE,
      ← sg17.boxE, law]

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

end

section

open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}

private theorem updateEq_15 (c s : WittVectorSubfieldCarrier p) (v : IsUnitRealZMODCondCarrier p) (a : ℕ) :
    (c • v).update a (s * (c • v) a) = c • v.update a (s * v a) := by
  ext l
  rcases eq_or_ne l a with rfl | h
  · simp [mul_left_comm]
  · simp [Finsupp.update_apply, h]

private theorem evalDistinctBotLe {a : ℕ} (ha : a ≠ 0) {N : sr5 p m} (hN : N.FG) (h : N ≤ eval2 (bVec 0)) :
    (X.nlA a).DifferentiableIcc (X.ζ N) := by
  have evalNe2 := SpanEqEqSelf.finsuppSingle8 (N := N) (N' := ⊥) (a := a)
    (h.trans (SpanEqEqSelf.evalIdBd 1 (Ne.symm ha))) bot_le 1
  rw [sup_bot_eq] at evalNe2
  exact X.powBd24 (.inl hN) evalNe2

private theorem overTor {a : ℕ} (ha : a ≠ 0) (D : ℕ) (r : (PFC p)ˣ) {y : Ω.F}
    (hy : X.Over {N | RkH 1 0 N} y) :
    X.Over {N | RkH 1 0 N} (sgSub ((X.nlA a).tor p D r) • y) := by
  refine SFModules.Over.mvPE ?_ hy
  rw [MatMod.torEqPow]
  refine SFModules.SFIsHom.instMulIdCard ?_ ?_ _
  · rw [X.aevalId2L]
    exact SFModules.Over.zeta (SpanEqEqSelf.evalSF ha).1
  · rw [X.smBdEq]
    exact SFModules.Over.zeta (SpanEqEqSelf.evalSF ha).2

/-- 逐步推得条件 PrimeSubfieldCond_13。 -/
theorem limCancel : PrimeSubfieldCond_13 := by
  intro lim cancel limCancel_2 p _ m Ω κ X O a t v j y ha hv0Aux hj ⟨hy, hmodAux⟩
  have hk : m + 1 - j ≤ m + 1 := Nat.sub_le _ _
  have hMono7 : ∀ D, sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • X.ζ (isHomMap (bVec 0) (m + 1 - j)) =
      X.ζ (isHomMap (bVec 0) (m + 1 - j)) := fun D =>
    DisjointApply.torEqY (evalDistinctBotLe ha (smSingleton _ _) (SpanEqEqSelf.evalIdBd2 _ _)) D _
  have starStarMulEq : ∀ D, sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • X.ζ (eval2 (bVec 0)) = X.ζ (eval2 (bVec 0)) :=
      fun D =>
    DisjointApply.torEqY (evalDistinctBotLe ha (Submodule.fg_span_singleton _) le_rfl) D _
  have exMatFull : ∀ D, (APF.RMA.box (APF.RMA.box (sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y) (X.ζ (isHomMap (bVec 0) (m + 1 - j))))
      (X.ζ (eval2 (bVec 0)))) =
      (APF.RMA.box (sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • O.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v)) (X.ζ
          (eval2 (bVec 0)))) := by
    intro D
    calc _ = sgSub ((X.nlA a).tor p D (adjoinRoot D t)) •
          (APF.RMA.box (APF.RMA.box y (X.ζ (isHomMap (bVec 0) (m + 1 - j)))) (X.ζ (eval2 (bVec 0)))) := by
          rw [sg17.boxE, sg17.boxE, hMono7, starStarMulEq]
      _ = _ := by rw [hmodAux, sg17.boxE, starStarMulEq]
  have h0 : ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) 0 = 0 := by simp [hv0Aux]
  obtain ⟨c, hc⟩ := O.smLeSum a t _ ha h0
  rw [updateEq_15] at hc
  have tendstoGtEval : ∀ᶠ D in atTop, SuccH (APF.RMA.box (APF.RMA.box (sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y) (X.ζ
      (isHomMap (bVec 0) (m + 1 - j))))
      (X.ζ (eval2 (bVec 0)))) (APF.RMA.box (O.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v.update a
          (WittVector.teichmuller p (t : PFC p) * v a)))
      (X.ζ (eval2 (bVec 0)))) (|c| / (p : ℝ) ^ D) := hc.mono fun D hD => by
    rw [exMatFull]
    refine (hD.box (SuccH.reflA _ le_rfl)).mono ?_
    rw [add_zero]
    exact div_le_div_of_nonneg_right (le_abs_self c) (pow_nonneg (Nat.cast_nonneg p) D)
  obtain ⟨D₀, hFacE⟩ := eventually_atTop.1 tendstoGtEval
  have rangeBd2 : ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
      SuccH (sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y)
      (sgSub ((X.nlA a).tor p D' (adjoinRoot D' t)) • y) (c / (p : ℝ) ^ D) := by
    refine ⟨2 * |c|, eventually_atTop.2 ⟨D₀, fun D hD D' hD' => ?_⟩⟩
    refine cancel p m Ω κ X _ _ (m + 1 - j) _ hk (overTor ha D _ hy) (overTor ha D' _ hy) ?_
    refine ((hFacE D hD).trans (hFacE D' (hD.trans hD')).symm).mono ?_
    have one : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have le : |c| / (p : ℝ) ^ D' ≤ |c| / (p : ℝ) ^ D :=
      div_le_div_of_nonneg_left (abs_nonneg c) (pow_pos (by linarith) D) (pow_le_pow_right₀ one hD')
    rw [mul_div_assoc]
    linarith
  obtain ⟨y', hy'⟩ := (lim p Ω _).1 rangeBd2
  refine ⟨y', ⟨limCancel_2 p m Ω κ X _ _ y' (fun D => overTor ha D _ hy) hy', ?_⟩, hy'⟩
  obtain ⟨c', hc'⟩ := hy'
  refine (lim p Ω _).2.1 _ _ ⟨c', hc'.mono fun D hD => ?_⟩ ⟨|c|, tendstoGtEval⟩
  simpa using (hD.box (SuccH.reflA (X.ζ (isHomMap (bVec 0) (m + 1 - j))) le_rfl)).box
      (SuccH.reflA (X.ζ (eval2 (bVec 0))) le_rfl)

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)

namespace PrimeSubfieldCond_14

variable {p m : ℕ}

theorem aEq_56 {g : stabPow p m} {i : ℕ} {a : VecPow p m} (h0 : a 0 = 0) (hi : a i = 0)
    (hg : EquivSwapCond g i) :
    g.1 a = a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a]
  refine Finsupp.sum_congr fun l hl => ?_
  have hAlgNeZero : l ≠ 0 := fun e => Finsupp.mem_support_iff.1 hl (e ▸ h0)
  have hli : l ≠ i := fun e => Finsupp.mem_support_iff.1 hl (e ▸ hi)
  have hs : Finsupp.single l (a l) = a l • bVec (p := p) (j := m) l := by simp [bVec]
  rw [hs, map_smul, hg l, Equiv.swap_apply_of_ne_of_ne hAlgNeZero hli]

theorem spanSingletonEq {g : stabPow p m} {i : ℕ} {a : VecPow p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : EquivSwapCond g i)
    (j : ℕ) :
    valStrictBd g (isHomMap a j) = isHomMap a j := by
  rw [valStrictBd, isHomMap, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul,
      aEq_56 h0 hi hg]

end PrimeSubfieldCond_14

theorem inlAux_23 : PrimeSubfieldCond_14 := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.zModSubfldEq g (Or.inl (smSingleton a j)), PrimeSubfieldCond_14.spanSingletonEq h0 hi hg]

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.PPM
open APF.ResGeo (VecPow stabPow bVec)

variable {p m : ℕ}

private lemma submodSubsetSpanMem_3 {k l : ℕ} (existsDenCast : k ≠ l) : (bVec k : VecPow p m) ∈ hyp (1 : stabPow p m) l :=
  Submodule.subset_span ⟨k, Set.mem_compl_singleton_iff.2 existsDenCast, rfl⟩

private lemma valueEqZero_405 {l : ℕ} {x : VecPow p m} (hx : x ∈ hyp (1 : stabPow p m) l) :
    x l = 0 := by
  have hle : hyp (1 : stabPow p m) l ≤ LinearMap.ker (Finsupp.lapply l) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    have existsDenCast : k ≠ l := Set.mem_compl_singleton_iff.1 hk
    simp [APF.ResGeo.column, bVec, existsDenCast]
  simpa using hle hx

private lemma finsuppEq_47 {s : stabPow p m} {i : ℕ} (hs : EquivSwapCond s i) (k : ℕ)
    (c : ZMod (p ^ (m + 1))) :
    s.1 (Finsupp.single k c) = Finsupp.single (Equiv.swap 0 i k) c := by
  have hk : (Finsupp.single k c : VecPow p m) = c • bVec k := by simp [bVec]
  rw [hk, map_smul, hs k]
  simp [bVec]

private lemma xEq_79 {s : stabPow p m} {i : ℕ} (hs : EquivSwapCond s i) {x : VecPow p m}
    (h0 : x 0 = 0)
    (hi : x i = 0) : s.1 x = x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0Aux : k ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) h0
  have hki : k ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) hi
  rw [finsuppEq_47 hs, Equiv.swap_apply_of_ne_of_ne hk0Aux hki]

private lemma equivSwapApplyLeftEq_2 {g s : stabPow p m} {i : ℕ} (hs : EquivSwapCond s i) (hg0 : g.1 (bVec 0) = bVec 0)
    (hgi : g.1 (bVec i) = bVec i) (listHeightLog : valStrictBd g (hyp 1 0) = hyp 1 0) (hhi : valStrictBd g (hyp 1 i) = hyp 1 i)
    (k : ℕ) :
    s.1 (g.1 (bVec k)) = g.1 (s.1 (bVec k)) := by
  by_cases hk0Aux : k = 0
  · subst hk0Aux
    rw [hg0, hs 0, Equiv.swap_apply_left, hgi]
  by_cases hki : k = i
  · subst hki
    rw [hgi, hs k, Equiv.swap_apply_right, hg0]
  have hmem0 : g.1 (bVec k) ∈ hyp (1 : stabPow p m) 0 := by
    rw [← listHeightLog]; exact Submodule.mem_map_of_mem (submodSubsetSpanMem_3 hk0Aux)
  have hSubmodSubfieldEqBy : g.1 (bVec k) ∈ hyp (1 : stabPow p m) i := by
    rw [← hhi]; exact Submodule.mem_map_of_mem (submodSubsetSpanMem_3 hki)
  rw [xEq_79 hs (valueEqZero_405 hmem0)
      (valueEqZero_405 hSubmodSubfieldEqBy), hs k,
    Equiv.swap_apply_of_ne_of_ne hk0Aux hki]

theorem subtypeLinearEquiv : PrimeSubgroupZModCond := by
  intro p _ m g s i hs hg0 hgi listHeightLog hhi
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun k c => ?_))
  have hk : (Finsupp.single k c : VecPow p m) = c • bVec k := by simp [bVec]
  simp only [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.mul_apply, hk, map_smul]
  rw [equivSwapApplyLeftEq_2 hs hg0 hgi listHeightLog hhi k]

end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero

end
end

/- P.M97404 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC)

variable {p : ℕ} [Fact p.Prime]

/-- 分情况证明 IsFrame w。 -/
private theorem unfoldLinearIndependentIff {A σ : Type} [Fintype σ] [DecidableEq σ]
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) (f : σ → A)
    (α₀ : σ) (hd : ∀ α, (w α (f α)).coeff 0 ≠ 0)
    (ho : ∀ α, α ≠ α₀ → ∀ β, β ≠ α → (w α (f β)).coeff 0 = 0) : IsFrame w := by
  unfold IsFrame
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ β, ∑ α, g α * (w α (f β)).coeff 0 = 0 := fun β => by
    simpa [Finset.sum_apply] using congrFun hg (f β)
  have h0 : g α₀ = 0 := by
    have := ev α₀
    rw [Finset.sum_eq_single α₀ (fun α _ hα => by rw [ho α hα α₀ (Ne.symm hα), mul_zero])
        (by simp)] at this
    exact (mul_eq_zero.1 this).resolve_right (hd α₀)
  intro β
  by_cases hβ : β = α₀
  · exact hβ ▸ h0
  have := ev β
  rw [Finset.sum_eq_single β (fun α _ hα => by
      by_cases h : α = α₀
      · rw [h, h0, zero_mul]
      · rw [ho α h β (Ne.symm hα), mul_zero]) (by simp)] at this
  exact (mul_eq_zero.1 this).resolve_right (hd β)

private theorem matrixGt_28 {A : Type} (v : A → WittVectorSubfieldCarrier p) (a : A) (ha : (v a).coeff 0 ≠ 0) :
    IsFrame (Matrix.of fun (_ : Unit) => v) :=
  unfoldLinearIndependentIff _ (fun _ => a) () (fun _ => ha) (fun _ h => absurd rfl h)

private theorem zDivisibility (x : WittVectorSubfieldCarrier p) (h : x.coeff 0 = 0) : (p : WittVectorSubfieldCarrier p) ∣ x := by
  by_cases hx : x = 0
  · exact hx ▸ dvd_zero _
  obtain ⟨k, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
  cases k with
  | zero => simp at h; exact absurd h hb
  | succ k => exact ⟨(p : WittVectorSubfieldCarrier p) ^ k * b, by ring⟩

/-- 用归纳法证明与维特向量有关的存在性结论。 -/
private theorem expBd5 (n : ℕ) (x : WittVectorSubfieldCarrier p) : ∃ t : ℕ → PFC p,
    (p : WittVectorSubfieldCarrier p) ^ n ∣ x - ∑ c ∈ Finset.range n,
        (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t c) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t, y, hy⟩ := ih
    obtain ⟨z, hz⟩ := zDivisibility (y - WittVector.teichmuller p (y.coeff 0)) (by
      have := (WittVector.constantCoeff (p := p) (R := PFC p)).map_sub y
          (WittVector.teichmuller p (y.coeff 0))
      simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
          sub_self] at this
      exact this)
    refine ⟨fun c => if c < n then t c else y.coeff 0, z, ?_⟩
    have e : ∑ c ∈ Finset.range n, (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p
        (if c < n then t c else y.coeff 0) =
        ∑ c ∈ Finset.range n, (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t c) :=
      Finset.sum_congr rfl fun c hc => by rw [ite_eq_left (Finset.mem_range.1 hc)]
    simp only [Finset.sum_range_succ, e, lt_irrefl, ite_false]
    calc x - (∑ c ∈ Finset.range n, (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t c) +
          (p : WittVectorSubfieldCarrier p) ^ n * WittVector.teichmuller p (y.coeff 0))
        = (p : WittVectorSubfieldCarrier p) ^ n * (y - WittVector.teichmuller p (y.coeff 0)) := by
          rw [← sub_sub, hy]; ring
      _ = (p : WittVectorSubfieldCarrier p) ^ (n + 1) * z := by rw [hz]; ring

section TruncCarrier
variable {A J : Type} [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ}

private def arithmeticAllDegreesForm_48 (a : A) (k : J → A) (s : J → WittVectorSubfieldCarrier p) (l : A) : WittVectorSubfieldCarrier p :=
  (if l = a then 1 else 0) + ∑ j, if k j = l then s j else 0

private def matrixAux_184 (k : J → A) (s : J → WittVectorSubfieldCarrier p) (b : Fin N × J) : A ⊕ (Fin N × J) → WittVectorSubfieldCarrier p :=
  Sum.elim (fun l => if k b.2 = l then s b.2 else 0) fun b' => if b' = b then 1 else 0

private def matrixAux_393 (a : A) (k : J → A) (s : J → WittVectorSubfieldCarrier p) :
    Matrix (Option (Fin N × J)) (A ⊕ (Fin N × J)) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun α => α.elim (Sum.elim (arithmeticAllDegreesForm_48 a k s) 0) (matrixAux_184 k s)

private def matrixAux_677 (a : A) (k : J → A) (s : J → WittVectorSubfieldCarrier p) (i : Fin N) (t : Finset J) :
    Matrix (Option J) (A ⊕ (Fin N × J)) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun α => α.elim (Sum.elim (arithmeticAllDegreesForm_48 a k s) 0 - ∑ j ∈ t, matrixAux_184 k s (i, j)) fun j =>
      matrixAux_184 k s (i, j)

private def matrixAux_420 (a : A) (i : Fin N) : A ⊕ (Fin N × J) → ℤ :=
  Sum.elim (fun l => if l = a then 1 else 0) fun b => if b.1 = i then -1 else 0

variable {a : A} {k : J → A} {s : J → WittVectorSubfieldCarrier p}

omit [Fintype J] in
private theorem matrixEqZero_79 (hka : ∀ j, k j = a → s j = 0) (b : Fin N × J) :
    (matrixAux_184 k s b (.inl a)).coeff 0 = 0 := by
  by_cases h : k b.2 = a
  · simp [matrixAux_184, h, hka _ h]
  · simp [matrixAux_184, h]

omit [DecidableEq J] in
private theorem oneEq_161 (hka : ∀ j, k j = a → s j = 0) : arithmeticAllDegreesForm_48 a k s a = 1 := by
  simp only [arithmeticAllDegreesForm_48, ite_true]
  rw [Finset.sum_eq_zero fun j _ => by by_cases h : k j = a <;> simp [h, hka], add_zero]

private theorem matrixAux_352 (hka : ∀ j, k j = a → s j = 0) :
    IsFrame (matrixAux_393 (N := N) a k s) := by
  refine unfoldLinearIndependentIff _ (fun α => α.elim (.inl a) .inr) none
      (fun α => ?_) fun α hα β hβ => ?_
  · cases α with
    | none => simp [matrixAux_393, oneEq_161 hka]
    | some b => simp [matrixAux_393, matrixAux_184]
  · cases α with
    | none => exact absurd rfl hα
    | some b =>
      cases β with
      | none => simpa [matrixAux_393] using matrixEqZero_79 hka b
      | some b' =>
        have hb : b' ≠ b := fun h => hβ (congrArg some h)
        simp [matrixAux_393, matrixAux_184, hb]

/-- 分情况证明 IsFrame (matrixAux_677 a k s i t)。 -/
private theorem matrixAux_561 (hka : ∀ j, k j = a → s j = 0) (i : Fin N) (t : Finset J) :
    IsFrame (matrixAux_677 a k s i t) := by
  refine unfoldLinearIndependentIff _ (fun α => α.elim (.inl a) fun j => .inr (i, j)) none (fun α => ?_)
    fun α hα β hβ => ?_
  · cases α with
    | none =>
      have : ∑ j ∈ t, matrixAux_184 k s (i, j) (.inl a) = 0 := Finset.sum_eq_zero fun j _ => by
        by_cases h : k j = a
        · simp [matrixAux_184, h, hka _ h]
        · simp [matrixAux_184, h]
      simp [matrixAux_677, oneEq_161 hka, Finset.sum_apply, this]
    | some j => simp [matrixAux_677, matrixAux_184]
  · cases α with
    | none => exact absurd rfl hα
    | some j =>
      cases β with
      | none => simpa [matrixAux_677] using matrixEqZero_79 hka (i, j)
      | some j' =>
        have hj : j' ≠ j := fun h => hβ (congrArg some h)
        simp [matrixAux_677, matrixAux_184, hj]

private theorem matrixEq_841 (i : Fin N) {t : Finset J} {j : J} (hj : j ∉ t) :
    (matrixAux_677 a k s i t).updateRow none
        (matrixAux_677 a k s i t none + ((p : WittVectorSubfieldCarrier p) ^ 0 * -1) • matrixAux_677 a k s i t (some j)) =
      matrixAux_677 a k s i (insert j t) := by
  refine Matrix.ext fun α β => ?_
  cases α with
  | none =>
    simp only [Matrix.updateRow_self, matrixAux_677, Matrix.of_apply, Option.elim, Finset.sum_insert hj,
        Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, pow_zero, one_mul, smul_eq_mul]
    ring
  | some j' => simp [matrixAux_677, Matrix.updateRow_ne]

/-- 分情况证明维特向量的等式。 -/
private theorem matrixEq_786 (i : Fin N) :
    matrixAux_677 a k s i Finset.univ none = fun β => ((matrixAux_420 (J := J) a i β : ℤ) : WittVectorSubfieldCarrier p) := by
  funext β
  cases β with
  | inl l =>
    simp only [matrixAux_677, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inl,
        Finset.sum_apply, matrixAux_184,
      arithmeticAllDegreesForm_48, matrixAux_420]
    split_ifs <;> simp
  | inr b =>
    simp only [matrixAux_677, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inr,
        Finset.sum_apply, matrixAux_184,
      matrixAux_420, Pi.zero_apply, zero_sub]
    by_cases h : b.1 = i
    · rw [ite_eq_left h, Finset.sum_eq_single b.2
          (fun j _ hj => ite_eq_right fun e => hj (by rw [e])) (by simp)]
      simp [Prod.ext_iff, h]
    · rw [ite_eq_right h, Finset.sum_eq_zero fun j _ => ite_eq_right fun e => h (by rw [e])]
      simp
end TruncCarrier

section Rule
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ρ : SubmodZModCarrier W n} {κ : ℝ}

private def arithmeticAllDegreesForm_59 {σ : Type} (j₀ : Fin n) (e : σ → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  fun q => if q.2 = j₀ then e q.1 else 0

private theorem sumEq_277 {σ ι : Type} (j₀ : Fin n) (e : ι → σ → ℝ≥0) (t : Finset ι) :
    arithmeticAllDegreesForm_59 j₀ (∑ i ∈ t, e i) = ∑ i ∈ t, arithmeticAllDegreesForm_59 j₀ (e i) := by
  funext q
  simp only [arithmeticAllDegreesForm_59, Finset.sum_apply]
  split_ifs <;> simp

private theorem smulApplyEq {σ : Type} (j₀ : Fin n) (c : ℝ≥0) (e : σ → ℝ≥0) :
    arithmeticAllDegreesForm_59 j₀ (c • e) = c • arithmeticAllDegreesForm_59 j₀ e := by
  funext q
  simp only [arithmeticAllDegreesForm_59, Pi.smul_apply]
  split_ifs <;> simp

private theorem singleEq_81 {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n) :
    arithmeticAllDegreesForm_59 j₀ (fun _ : σ => (1 : ℝ≥0)) = ∑ α, arithmeticAllDegreesForm_59 j₀ (Pi.single α 1) := by
  rw [← sumEq_277]
  congr 1
  funext β
  simp [Finset.sum_apply, Pi.single_apply]

private theorem sumEq_247 {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n)
    (e e' : σ → ℝ≥0) :
    ∑ x, ∑ y, (arithmeticAllDegreesForm_59 j₀ e x : ℝ) * Ultralimits.cardEqT σ n κ x y * (arithmeticAllDegreesForm_59 j₀ e' y : ℝ) =
      ((j₀ : ℕ) + 1) * κ * ∑ α, (e α : ℝ) * e' α := by
  simp only [arithmeticAllDegreesForm_59, Ultralimits.cardEqT, Fintype.sum_prod_type]
  simp [apply_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

private theorem valueEqZero_708 (hρ : BaseSubmodZModBotData ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ]
    (E : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hE : LocU fun ω α => E α ω)
    (hw : IsFrame w) :
    ρ E w 0 = 0 := by
  simpa [RMA.zero_smul'] using hρ.smul E w 0 0 hE hw

omit [NeZero p] in
private theorem sumEq_404 {X X' ι : Type} (Φ : (X → ℝ≥0) → W.M.F) (Φ' : (X' → ℝ≥0) → W.M.F)
    (add : ∀ a b, Φ (a + b) = (APF.RMA.box (Φ a) (Φ b))) (add' : ∀ a b, Φ' (a + b) = (APF.RMA.box (Φ' a) (Φ' b)))
    (zero : Φ 0 = Φ' 0)
    (c : ι → X → ℝ≥0) (c' : ι → X' → ℝ≥0) (hc : ∀ i, Φ (c i) = Φ' (c' i)) (t : Finset ι) :
    Φ (∑ i ∈ t, c i) = Φ' (∑ i ∈ t, c' i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add, add', hc, ih]

private theorem singleEqMatrix_3 (hρ : BaseSubmodZModBotData ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ] [DecidableEq σ]
    (E : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hE : LocU fun ω α => E α ω)
    (hw : IsFrame w) (α : σ)
    (j₀ : Fin n) :
    ρ E w (arithmeticAllDegreesForm_59 j₀ (Pi.single α 1)) =
        ρ E (Matrix.of fun _ : Unit => w α) (Pi.single ((), j₀) 1) := by
  let i : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
  have hi : ∀ u, i u = α := fun _ => rfl
  rw [hρ.sub E w i _ hE hw fun q hq => ?_]
  · congr 1
    funext q
    simp [arithmeticAllDegreesForm_59, Pi.single_apply, Prod.ext_iff, hi]
  · have : q.1 ≠ α := fun h => hq ⟨(), h.symm⟩
    simp [arithmeticAllDegreesForm_59, this]

private theorem distEqSum_3 (hρ : BaseSubmodZModBotData ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ]
    [DecidableEq σ] (E : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p))
        (hE : LocU fun ω α => E α ω)
    (hw : IsFrame w) (j₀ : Fin n) (e e' : σ → ℝ≥0) :
    dist (ρ E w (arithmeticAllDegreesForm_59 j₀ e)) (ρ E w (arithmeticAllDegreesForm_59 j₀ e')) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * ∑ α, ((e α : ℝ) - e' α) ^ 2 := by
  rw [distEqMatrix, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw,
      sumEq_247,
    sumEq_247, sumEq_247]
  have e : ∑ α, ((e α : ℝ) - e' α) ^ 2 = ∑ α, (e α : ℝ) * e α + ∑ α, (e' α : ℝ) * e' α -
      2 * ∑ α, (e α : ℝ) * e' α := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  ring

private theorem matrixEq_546 (hρ : BaseSubmodZModBotData ζ ρ κ) {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B]
    [DecidableEq B] (Z : A → MSS → ZMod (p ^ n)) (E : A ⊕ B → MSS → ZMod (p ^ n))
        (hEZ : ∀ l, E (.inl l) = Z l)
    (hZImpl : LocU fun ω α => Z α ω) (hE : LocU fun ω α => E α ω) (v : A → WittVectorSubfieldCarrier p)
    (hvAux : IsFrame (Matrix.of fun _ : Unit => v)) (q : Unit × Fin n → ℝ≥0) :
    ρ Z (Matrix.of fun _ : Unit => v) q = ρ E (Matrix.of fun _ : Unit => Sum.elim v 0) q := by
  let L : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = .inl α then 1 else 0
  have evalEqZero_3 : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * E β ω = Z α ω := fun α ω => by
    simp [L, hEZ]
  have hZ' : LocU fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * E β ω := by simpa only [evalEqZero_3] using hZImpl
  have h := hρ.pull E L (Matrix.of fun _ : Unit => v) q hE hZ' hvAux
  simp only [evalEqZero_3] at h
  rw [h]
  congr 1
  funext u β
  cases β with
  | inl l => simp [L, Matrix.mul_apply]
  | inr b => simp [L, Matrix.mul_apply]

/-- 逐点验证维特向量的等式。 -/
private theorem zModEq_147 (hρ : BaseSubmodZModBotData ζ ρ κ) {A : Type} [Fintype A] [DecidableEq A]
    (E : A → MSS → ZMod (p ^ n)) (hE : LocU fun ω α => E α ω) (L : A → ℤ) (a : A) (ha : L a = 1)
    (q : Unit × Fin n → ℝ≥0) :
    (LocU fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω) ∧
      ρ E (Matrix.of fun _ : Unit => fun β => ((L β : ℤ) : WittVectorSubfieldCarrier p)) q =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * E β ω) q := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    AddMonoidHom.mk' (fun v _ => ∑ β, (L β : ZMod (p ^ n)) * v β) fun v v' => by
      funext _
      simp [mul_add, Finset.sum_add_distrib]
  have hu : LocU fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω :=
    hE.comp (ResGeo.cardEqSubtype f fun c => ⟨Pi.single a (c ()), funext fun _ => by
      simp [f, Pi.single_apply, ha]⟩)
  refine ⟨hu, ?_⟩
  have one : IsFrame (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) :=
    unfoldLinearIndependentIff _ id () (fun _ => by simp) fun _ h => absurd rfl h
  have h := hρ.pull E (Matrix.of fun (_ : Unit) β => L β)
      (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) q hE hu one
  simp only [Matrix.one_mul, Matrix.of_apply] at h
  rw [← hρ.base _ q hu, h]
  rfl
end Rule

section CastMatrixCond
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ρ : SubmodZModCarrier W n} {κ : ℝ}
  {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ} {a : A} {k : J → A}
  {s : J → WittVectorSubfieldCarrier p}

private def elimAux_52 (i : Fin N) : Option (Fin N × J) → ℝ≥0 :=
  fun α => α.elim 1 fun b => if b.1 = i then 1 else 0

private def elimAux_120 (N : ℕ) : Option (Fin N × J) → ℝ≥0 := fun α => α.elim 1 fun _ => (N : ℝ≥0)⁻¹

private theorem matrixEq_776 (hρ : BaseSubmodZModBotData ζ ρ κ) (E : A ⊕ (Fin N × J) → MSS → ZMod (p ^ n))
    (hE : LocU fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N)
    (t : Finset J) :
    ρ E (matrixAux_677 a k s i t) (arithmeticAllDegreesForm_59 j₀ fun _ => 1) =
        ρ E (matrixAux_677 a k s i ∅) (arithmeticAllDegreesForm_59 j₀ fun _ => 1) := by
  induction t using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih =>
    rw [← ih, ← matrixEq_841 i hj]
    exact hρ.mvPDvdEval E _ _ none (some j) 0 (-1) (by simp) hE
        (matrixAux_561 hka i t) fun _ => le_rfl

/-- 逐点验证ρ的等式。 -/
private theorem matrixEq_592 (hρ : BaseSubmodZModBotData ζ ρ κ) (E : A ⊕ (Fin N × J) → MSS → ZMod (p ^ n))
    (hE : LocU fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N) :
    ρ E (matrixAux_393 a k s) (arithmeticAllDegreesForm_59 j₀ (elimAux_52 i)) =
      ρ E (matrixAux_677 a k s i Finset.univ) (arithmeticAllDegreesForm_59 j₀ fun _ => 1) := by
  rw [matrixEq_776 hρ E hE hka j₀ i]
  let e : Option J ↪ Option (Fin N × J) :=
    ⟨Option.map fun j => (i, j), Option.map_injective fun _ _ h => (Prod.ext_iff.1 h).2⟩
  have he : ∀ α, e α = Option.map (fun j => (i, j)) α := fun _ => rfl
  rw [hρ.sub E _ e _ hE (matrixAux_352 hka) fun q hq => ?_]
  · congr 1
    · funext α β
      cases α <;> simp [he, matrixAux_393, matrixAux_677]
    · funext q
      rcases q with ⟨α, j⟩
      cases α <;> simp [he, arithmeticAllDegreesForm_59, elimAux_52]
  · rcases q with ⟨α, j⟩
    cases α with
    | none => exact absurd ⟨none, rfl⟩ hq
    | some b =>
      have : b.1 ≠ i := fun h => hq ⟨some b.2, by simp [he, ← h]⟩
      simp [arithmeticAllDegreesForm_59, elimAux_52, this]

private theorem mul2 (hρ : BaseSubmodZModBotData ζ ρ κ) (E : A ⊕ (Fin (N + 1) × J) → MSS → ZMod (p ^ n))
    (hE : LocU fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    ρ E (matrixAux_393 a k s) (arithmeticAllDegreesForm_59 j₀ (elimAux_120 (N + 1))) =
      ((N : ℝ≥0) + 1)⁻¹ • ρ E (matrixAux_393 a k s) (∑ i, arithmeticAllDegreesForm_59 j₀ (elimAux_52 i)) := by
  rw [← hρ.smul _ _ _ _ hE (matrixAux_352 hka), ← sumEq_277, ← smulApplyEq]
  congr 2
  funext α
  cases α with
  | none =>
    simp only [elimAux_120, elimAux_52, Option.elim, Pi.smul_apply, Finset.sum_apply,
        Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [inv_mul_cancel₀ (by positivity)]
  | some b =>
    simp [elimAux_120, elimAux_52, Finset.sum_apply]

private theorem distEqCard_2 (hρ : BaseSubmodZModBotData ζ ρ κ) (Z : A → MSS → ZMod (p ^ n))
    (E : A ⊕ (Fin (N + 1) × J) → MSS → ZMod (p ^ n)) (hEZ : ∀ l, E (.inl l) = Z l)
    (hZImpl : LocU fun ω α => Z α ω)
    (hE : LocU fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    dist (ρ Z (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s) (Pi.single ((), j₀) 1))
        (ρ E (matrixAux_393 a k s) (arithmeticAllDegreesForm_59 j₀ (elimAux_120 (N + 1)))) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * (Fintype.card J / (N + 1)) := by
  have hvAux : IsFrame (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s) :=
      matrixGt_28 _ a (by simp [oneEq_161 hka])
  rw [matrixEq_546 hρ Z E hEZ hZImpl hE _ hvAux,
    show (Matrix.of fun _ : Unit => Sum.elim (arithmeticAllDegreesForm_48 a k s) (0 : Fin (N + 1) × J → WittVectorSubfieldCarrier p)) =
      Matrix.of fun _ : Unit => matrixAux_393 a k s none from rfl,
    ← singleEqMatrix_3 hρ E _ hE (matrixAux_352 hka) none j₀,
        distEqSum_3 hρ E _ hE (matrixAux_352 hka)]
  congr 1
  rw [Fintype.sum_option]
  simp [elimAux_120]
  field_simp
end CastMatrixCond

/-- 用反证法证明条件 LamGamCond_4。 -/
theorem lamHZ_3 : LamGamCond_4 := by
  intro p _ _ W _ D S U lam m hU hI ok coreAux_95 o ho ξ finIdx hξ hAevalIffEval A _ _ Z w hZImpl hw _
  have hZ' : LocU fun ω α => ResGeo.lowDigits p (o + 1) (Z α ω) := polyIdGt hZImpl fun _ => by omega
  obtain ⟨a, ha⟩ : ∃ a, (w () a).coeff 0 ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact (show LinearIndependent _ _ from hw).ne_zero () (funext h)
  obtain ⟨u, hu⟩ := WittVector.isUnit_of_coeff_zero_ne_zero _ ha
  let w₀ : A → WittVectorSubfieldCarrier p := fun l => ((u⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p) * w () l
  have hw₀ : w₀ a = 1 := by simp [w₀, ← hu]
  have hMatrixEq_94 : IsFrame (Matrix.of fun (α : Unit) l => ((u⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p) * w α l) :=
    matrixGt_28 w₀ a (by rw [hw₀]; simp)
  choose t ht using fun l => expBd5 (m + 1) (w₀ l)
  let t' : A → ℕ → PFC p := fun l c => if l = a then 0 else t l c
  let k : A × Fin (m + 1) → A := Prod.fst
  let s : A × Fin (m + 1) → WittVectorSubfieldCarrier p := fun j =>
      (p : WittVectorSubfieldCarrier p) ^ (j.2 : ℕ) * WittVector.teichmuller p (t' j.1 j.2)
  have hka : ∀ j, k j = a → s j = 0 := fun j h => by simp [k, s, t', h]
  have idealEq_2 : ∀ l, (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣ w₀ l - arithmeticAllDegreesForm_48 a k s l := fun l => by
    by_cases hl : l = a
    · rw [hl, hw₀, oneEq_161 hka, sub_self]
      exact dvd_zero _
    · have e : arithmeticAllDegreesForm_48 a k s l = ∑ c ∈ Finset.range (m + 1),
          (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t l c) := by
        rw [← Fin.sum_univ_eq_sum_range (fun c =>
            (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t l c))]
        simp [arithmeticAllDegreesForm_48, hl, k, s, t', Fintype.sum_prod_type]
      rw [e]
      exact ht l
  have hZModEq_2 : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) =
      ξ Z (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s) (Pi.single ((), ⟨o, ho⟩) 1) := by
    exact (hξ.2.unit Z w _ (fun _ => ((u⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p)) hZImpl hw fun _ =>
        Units.isUnit _).symm.trans
      (hξ.1.1.congr Z _ _ _ hZImpl hMatrixEq_94 fun _ l => idealEq_2 l)
  have hZModE : finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
        (Pi.single ((), Fin.last o) 1) := by
    exact (hAevalIffEval.2.unit _ w _ (fun _ => ((u⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p)) hZ' hw fun _ =>
        Units.isUnit _).symm.trans
      (hAevalIffEval.1.1.congr _ _ _ _ hZ' hMatrixEq_94 fun _ l => (pow_dvd_pow _ (by omega)).trans (idealEq_2 l))
  rw [hZModEq_2, hZModE]

  have key : ∀ N : ℕ, dist (finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω))
      (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
          (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 ≤
      4 * (((o : ℝ) + 1) * wtInner p (gam U) (gam U) * (Fintype.card (A × Fin (m + 1)) / (N + 1))) :=
          fun N => by
    obtain ⟨V, hY, -, -⟩ := hξ.1.1.indepFunGt (B := Fin (N + 1) × (A × Fin (m + 1))) Z Z hZImpl hZImpl
    have hY' : LocU fun ω α => ResGeo.lowDigits p (o + 1) (Sum.elim Z V α ω) :=
        polyIdGt hY fun _ => by omega
    have facBd := matrixAux_352 (N := N + 1) hka
    have d₁ := distEqCard_2 hξ.2 Z (Sum.elim Z V) (fun _ => rfl) hZImpl hY hka ⟨o, ho⟩
    have d₂ := distEqCard_2 hAevalIffEval.2 (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω))
      (fun α ω => ResGeo.lowDigits p (o + 1) (Sum.elim Z V α ω)) (fun _ => rfl) hZ' hY' hka
          (Fin.last o)
    beta_reduce at d₁ d₂
    simp only [Fin.val_last] at d₁ d₂
    have m₁ := mul2 hξ.2 _ hY hka ⟨o, ho⟩
    have m₂ := mul2 hAevalIffEval.2 _ hY' hka (Fin.last o)
    beta_reduce at m₁ m₂
    have statement_eq_proof_type : ξ (Sum.elim Z V) (matrixAux_393 a k s) (arithmeticAllDegreesForm_59 ⟨o, ho⟩ (elimAux_120 (N + 1))) =
        finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Sum.elim Z V α ω)) (matrixAux_393 a k s)
          (arithmeticAllDegreesForm_59 (Fin.last o) (elimAux_120 (N + 1))) := by
      rw [m₁, m₂]
      congr 1
      have z₁ := valueEqZero_708 hξ.2 _ _ hY facBd
      have z₂ := valueEqZero_708 hAevalIffEval.2 _ _ hY' facBd
      beta_reduce at z₁ z₂
      refine sumEq_404 (fun b => ξ (Sum.elim Z V) (matrixAux_393 a k s) b)
        (fun b => finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Sum.elim Z V α ω)) (matrixAux_393 a k s) b)
        (fun b b' => hξ.2.add _ _ b b' hY facBd) (fun b b' => hAevalIffEval.2.add _ _ b b' hY' facBd)
            (z₁.trans z₂.symm) _ _
        (fun i => ?_) Finset.univ
      have c₁ := matrixEq_592 hξ.2 _ hY hka ⟨o, ho⟩ i
      have c₂ := matrixEq_592 hAevalIffEval.2 _ hY' hka (Fin.last o) i
      beta_reduce at c₁ c₂
      rw [c₁, c₂, singleEq_81, singleEq_81]
      have cf := matrixAux_561 hka i (Finset.univ : Finset (A × Fin (m + 1)))
      have y₁ := valueEqZero_708 hξ.2 _ _ hY cf
      have y₂ := valueEqZero_708 hAevalIffEval.2 _ _ hY' cf
      beta_reduce at y₁ y₂
      refine sumEq_404 (fun b => ξ (Sum.elim Z V) (matrixAux_677 a k s i Finset.univ) b)
        (fun b => finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Sum.elim Z V α ω))
            (matrixAux_677 a k s i Finset.univ) b)
        (fun b b' => hξ.2.add _ _ b b' hY cf) (fun b b' => hAevalIffEval.2.add _ _ b b' hY' cf)
            (y₁.trans y₂.symm) _ _
        (fun α => ?_) Finset.univ
      have r₁ := singleEqMatrix_3 hξ.2 _ _ hY cf α ⟨o, ho⟩
      have r₂ := singleEqMatrix_3 hAevalIffEval.2 _ _ hY' cf α (Fin.last o)
      beta_reduce at r₁ r₂
      rw [r₁, r₂]
      cases α with
      | none =>
        rw [matrixEq_786]
        have i₁ := zModEq_147 hξ.2 (Sum.elim Z V) hY (matrixAux_420 a i) (.inl a) (by simp [matrixAux_420])
          (Pi.single ((), ⟨o, ho⟩) 1)
        have i₂ := zModEq_147 hAevalIffEval.2 _ hY' (matrixAux_420 a i) (.inl a) (by simp [matrixAux_420])
            (Pi.single ((), Fin.last o) 1)
        beta_reduce at i₁ i₂
        rw [i₁.2, i₂.2, S.finsupp3 ok.pf i₁.1 () ⟨o, ho⟩,
            S.finsupp3 ok.pf i₂.1 () (Fin.last o),
          Fin.val_last, ← S.addFilterEq (le_refl (o + 1)) (by omega : o + 1 ≤ m + 1)]
        exact congrArg (S.G (gam U) (o + 1) (o + 1)) (funext fun ω => by
          simp only [Function.comp_apply, ResGeo.polyEqMod (by omega : o + 1 ≤ m + 1), map_sum,
              map_mul,
            map_intCast])
      | some j =>
        have leaf : DerivationMatrixPosValData (matrixAux_184 k s (i, j)) := by
          refine ⟨.inr (i, j), .inl j.1, j.2, t' j.1 j.2,
              Sum.inr_ne_inl, by simp [matrixAux_184], by simp [matrixAux_184, k, s],
            fun β h₁ h₂ => ?_⟩
          cases β with
          | inl l =>
            have : j.1 ≠ l := fun e => h₂ (by rw [e])
            simp [matrixAux_184, k, this]
          | inr b =>
            have : b ≠ (i, j) := fun e => h₁ (by rw [e])
            simp [matrixAux_184, this]
        exact (coreAux_95 o ho ξ finIdx hξ hAevalIffEval (Sum.elim Z V)
            (Matrix.of fun _ : Unit => matrixAux_184 k s (i, j)) hY
          (matrixGt_28 _ (.inr (i, j)) (by simp [matrixAux_184])) leaf).symm
    rw [statement_eq_proof_type] at d₁
    set x := ξ Z (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s) (Pi.single ((), ⟨o, ho⟩) 1)
    set x' := finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω))
        (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
      (Pi.single ((), Fin.last o) 1)
    set M := finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Sum.elim Z V α ω)) (matrixAux_393 a k s)
      (arithmeticAllDegreesForm_59 (Fin.last o) (elimAux_120 (N + 1)))
    have triA : dist x' x ≤ dist x' M + dist x M :=
        (dist_triangle x' M x).trans_eq (by rw [dist_comm M x])
    have two : ∀ d d₁ d₂ C : ℝ, 0 ≤ d → 0 ≤ d₁ → 0 ≤ d₂ → d ≤ d₁ + d₂ → d₁ ^ 2 = C → d₂ ^ 2 = C →
        d ^ 2 ≤ 4 * C :=
      fun d d₁ d₂ C h h₁ h₂ h₃ e₁ e₂ => by nlinarith [sq_nonneg (d₁ - d₂)]
    exact two _ _ _ _ dist_nonneg dist_nonneg dist_nonneg triA d₂ d₁
  -- 假设相反的条件 hNeA，以下推出矛盾。
  by_contra hNeA
  have hd : 0 < dist (finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω))
      (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
          (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 :=
    pow_pos (dist_pos.2 hNeA) 2
  obtain ⟨N, hN⟩ := exists_nat_gt
    (4 * (((o : ℝ) + 1) * wtInner p (gam U) (gam U) * Fintype.card (A × Fin (m + 1))) /
      dist (finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω))
          (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
        (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
            (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2)
  rw [div_lt_iff₀ hd] at hN
  have e := key N
  rw [show ∀ c : ℝ, 4 * (((o : ℝ) + 1) * wtInner p (gam U) (gam U) * (c / (N + 1))) =
      4 * (((o : ℝ) + 1) * wtInner p (gam U) (gam U) * c) / (N + 1) from fun c => by ring,
    le_div_iff₀ (by positivity)] at e
  nlinarith

end Arithmetic.AllDegreesForm
end
end

/- P.M64616 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.HtsPminTheory
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory

theorem powEq_259 {J : ℝ} (hJA : 0 ≤ J) (m : ℕ) : J ^ ((m : ℝ) / 20) =
    (J ^ (1 / 20 : ℝ)) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hJA]; congr 1; ring

theorem unfoldMulLeMulOfNonnegRight {A : AGG} {d : ArakDeg A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (S : PrimesPmin d n)
    {Z : σ → sm16} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p m m' : ℝ}
    (h : SmBd S Z a y e p m) (he : e ≤ e') (hm : m ≤ m') : SmBd S Z a y e' p m' := by
  obtain ⟨B, hB, hq⟩ := h
  exact ⟨B, hB.trans hm, fun P hP logHt8 E hE => (hq P hP logHt8 E hE).trans he⟩

/-- 利用单调性证明 F.suppLeUniv S ≤ J ^ (3 / 2 : ℝ) 等条件。 -/
theorem sEval {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
    (b C : ℕ)
    (J t X : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ)
    (hN : PowSqLe S b J t) (hB : LogScale n b C S.c₀ J t) (hClBallMem : 0 ≤ X) (algebraicClosureAux_18 : X ≤ t)
    (ha : ∑ x, (a x : ℝ) ≤ X ^ 3) (hk0Aux : 0 < k) (real48 : (k : ℝ) ≤ X ^ 9) (hH : (H : ℝ) ≤ X ^ 10)
    (hρ : (ρ : ℝ) ≤ X ^ (b + 16)) (hD : d.D y ≤ J ^ (5 / 4 : ℝ)) (htsAux : ht s ≤ J ^ (3 / 2 : ℝ))
    (hENNRealGt : eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) ≤ n * S.κ)
    (hfin : d.D (F.rHBd s) ≤ F.suppLeUniv S + (k * ρ : ℝ) ^ 2 * ht s)
    (hrep : ∀ T : ℝ, ht s + Real.log (H + 1) ≤ T → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin →
      SmBd S (sm42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.rHBd s)
        ((k * e + √(4 * (k * ρ) * S.η)) / k +
            √(2 * (eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j))
          + S.srScale2 k (∑ x, (a x : ℝ))) / k)) (p - π')
              (m + 4 * (k * ρ) * F.suppLeUniv S / S.η + 2 * (k + 1) * T)) :
    F.suppLeUniv S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.rHBd s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      SmBd S (sm42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.rHBd s) (e + 1 + S.lam * √(n / k)) (p - π')
          (m + J ^ 5) := by
  have hByEq_5 : (20 : ℝ) ≤ J := hB.hJBound
  have hJ0Aux : (0 : ℝ) ≤ J := by linarith
  have hLog12 : (20 : ℝ) ≤ t := by
    have h1 := hB.hPowBd14.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have ht1Aux : (1 : ℝ) ≤ t := by linarith
  have ht0Aux : (0 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ) with starProjectionAux
  have hu0 : 0 ≤ u := Real.rpow_nonneg hJ0Aux _
  have hpowA : ∀ j : ℕ, J ^ ((j : ℝ) / 20) = u ^ j := fun j => powEq_259 hJ0Aux j
  have formallyUnramifiedAux_5 : J = u ^ 20 := by rw [← hpowA 20]; norm_num
  have hLogEqLogLeSubOneOfPos : J ^ (5 / 4 : ℝ) = u ^ 25 := by rw [← hpowA 25]; norm_num
  have h32 : J ^ (3 / 2 : ℝ) = u ^ 30 := by rw [← hpowA 30]; norm_num
  have hPowEq_382 : J ^ (1 / 10 : ℝ) = u ^ 2 := by rw [← hpowA 2]; norm_num
  have hJ2 : J ^ 2 = u ^ 40 := by rw [formallyUnramifiedAux_5]; ring
  have isCM4 : J ^ 5 = u ^ 100 := by rw [formallyUnramifiedAux_5]; ring
  have hValueNeZero_34 : J ^ 10 = u ^ 200 := by rw [formallyUnramifiedAux_5]; ring
  have hbig : t ^ (10 * (b + 30)) ≤ u ^ 20 := by rw [← formallyUnramifiedAux_5]; exact hB.hPowLeJ_3
  have htbAux : t ^ (b + 30) ≤ u ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (u ^ 2) ^ 10 := by
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ u ^ 20 := hbig
        _ = (u ^ 2) ^ 10 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  have htu : t ^ 25 ≤ u := by
    have hb20 : 20 ≤ b := hB.hBBd2
    have h1 : (t ^ 25) ^ 20 ≤ u ^ 20 := by
      calc (t ^ 25) ^ 20 = t ^ 500 := by ring
        _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ ht1Aux (by omega)
        _ ≤ u ^ 20 := hbig
    exact (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num)).mp h1
  have httAux : ∀ j : ℕ, j ≤ 25 → t ^ j ≤ u := fun j hj => (pow_le_pow_right₀ ht1Aux hj).trans htu
  have hLeAddSelfEq : (20 : ℝ) ≤ u := by
    have := httAux 1 (by norm_num); rw [pow_one] at this; linarith
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hIdealGtElim : ∀ i j : ℕ, i ≤ j → u ^ i ≤ u ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  have hUnderEq : ∀ j : ℕ, X ^ j ≤ t ^ j := fun j => pow_le_pow_left₀ hClBallMem algebraicClosureAux_18 j
  have hMatrixEq_3 : (0 : ℝ) ≤ k := k.cast_nonneg
  have kAux : (0 : ℝ) ≤ ρ := ρ.cast_nonneg
  have hH0 : (0 : ℝ) ≤ H := H.cast_nonneg
  have hku : (k : ℝ) ≤ u := real48.trans ((hUnderEq 9).trans (httAux 9 (by norm_num)))
  have valuationAeval : (H : ℝ) ≤ u := hH.trans ((hUnderEq 10).trans (httAux 10 (by norm_num)))
  have hau : ∑ x, (a x : ℝ) ≤ u := ha.trans ((hUnderEq 3).trans (httAux 3 (by norm_num)))
  have sqrt22 : (k : ℝ) * ρ ≤ u ^ 2 := by
    calc (k : ℝ) * ρ ≤ t ^ 9 * t ^ (b + 16) :=
          mul_le_mul (real48.trans (hUnderEq 9)) (hρ.trans (hUnderEq (b + 16))) kAux (by positivity)
      _ = t ^ (b + 25) := by ring
      _ ≤ t ^ (b + 30) := pow_le_pow_right₀ ht1Aux (by omega)
      _ ≤ u ^ 2 := htbAux
  have hP0 : (0 : ℝ) ≤ (k : ℝ) * ρ := by positivity
  have hValueNonneg_53 : 0 ≤ Real.log (2 * H * (k * ρ)) := by
    have := Real.log_natCast_nonneg (2 * H * (k * ρ)); push_cast at this; exact this
  have hlg : Real.log (2 * H * (k * ρ)) ≤ 2 * u * u ^ 2 := by
    calc Real.log (2 * H * (k * ρ)) ≤ 2 * H * (k * ρ) := Real.log_le_self (by positivity)
      _ ≤ 2 * u * u ^ 2 := by gcongr
  have hc₀ : S.c₀ * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ)) ≤ 2 * u ^ 8 := by
    have h1 := mul_le_mul_of_nonneg_right hN.c₀ (mul_nonneg (sq_nonneg ((k : ℝ) * ρ)) hValueNonneg_53)
    have h2 : t ^ 2 * (((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ))) ≤
        u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) := by
      gcongr
      exact httAux 2 (by norm_num)
    have h3 : u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) = 2 * u ^ 8 := by ring
    linarith
  have hAddBound_22 : (k : ℝ) * d.D y ≤ u ^ 26 := by
    calc (k : ℝ) * d.D y ≤ k * u ^ 25 := mul_le_mul_of_nonneg_left (hD.trans hLogEqLogLeSubOneOfPos.le) hMatrixEq_3
      _ ≤ u * u ^ 25 := mul_le_mul_of_nonneg_right hku (by positivity)
      _ = u ^ 26 := by ring
  have hCardEq_17 : F.suppLeUniv S ≤ u ^ 30 := by
    unfold Datum.suppLeUniv
    have a1 := hIdealGtElim 26 29 (by norm_num)
    have a2 := hIdealGtElim 8 29 (by norm_num)
    have a3 : 3 * u ^ 29 ≤ u ^ 30 := by
      have : u ^ 30 = u * u ^ 29 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have coeff52 : F.suppLeUniv S ≤ J ^ (3 / 2 : ℝ) := h32 ▸ hCardEq_17
  have hts' : ht s ≤ u ^ 30 := h32 ▸ htsAux
  have hSLeUniv : d.D (F.rHBd s) ≤ J ^ 2 := by
    rw [hJ2]
    have h1 : ((k : ℝ) * ρ) ^ 2 * ht s ≤ (u ^ 2) ^ 2 * u ^ 30 := by
      calc ((k : ℝ) * ρ) ^ 2 * ht s ≤ ((k : ℝ) * ρ) ^ 2 * u ^ 30 :=
            mul_le_mul_of_nonneg_left hts' (sq_nonneg _)
        _ ≤ (u ^ 2) ^ 2 * u ^ 30 := by gcongr
    have h2 : (u ^ 2) ^ 2 * u ^ 30 = u ^ 34 := by ring
    have a1 := hIdealGtElim 30 39 (by norm_num)
    have a2 := hIdealGtElim 34 39 (by norm_num)
    have a3 : 2 * u ^ 39 ≤ u ^ 40 := by
      have : u ^ 40 = u * u ^ 39 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hMulEq_55 : ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by rw [hPowEq_382]; push_cast; exact sqrt22
  have hu2 : 20 * u ≤ u ^ 200 := by
    have : 20 * u ≤ u * u := mul_le_mul_of_nonneg_right hLeAddSelfEq hu0
    have h2 := hIdealGtElim 2 200 (by norm_num)
    calc 20 * u ≤ u * u := this
      _ = u ^ 2 := by ring
      _ ≤ u ^ 200 := h2
  have hpmAux : (u ^ 200 : ℝ) ≤ S.pmin := by rw [← hValueNeZero_34]; exact hN.pmin
  have hp1 : 2 * k + 8 ≤ S.pmin := by
    have : ((2 * k + 8 : ℕ) : ℝ) ≤ S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hp2 : 2 * H < S.pmin := by
    have : ((2 * H : ℕ) : ℝ) < S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hR := hrep _ le_rfl ⟨hp1, hp2⟩
  refine ⟨coeff52, hSLeUniv, hMulEq_55, unfoldMulLeMulOfNonnegRight S hR ?_ ?_⟩
  ·
    have hkAux : (0 : ℝ) < k := Nat.cast_pos.mpr hk0Aux
    have hk1Aux : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk0Aux
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, formallyUnramifiedAux_5, inv_pow, ← pow_mul]
    have hr : √(4 * (k * ρ) * S.η) ≤ 1 := by
      rw [Real.sqrt_le_one, hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have := hIdealGtElim 3 40 (by norm_num)
      have : 4 * u ^ 2 ≤ u ^ 3 := by
        have : u ^ 3 = u * u ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hδ : ((k : ℝ) * e + √(4 * (k * ρ) * S.η)) / k ≤ e + 1 := by
      rw [div_le_iff₀ hkAux]
      have h1 : (e + 1) * (k : ℝ) = k * e + k := by ring
      rw [h1]
      linarith only [hr, hk1Aux]
    obtain ⟨-, hκκ', -, hκ'⟩ := hN.zilberHeights
    obtain ⟨-, hcb⟩ := hN.srScale2 k (∑ x, (a x : ℝ))
        (hku.trans (by rw [formallyUnramifiedAux_5]; simpa using hIdealGtElim 1 20 (by norm_num)))
      (Finset.sum_nonneg fun x _ => (a x).coe_nonneg)
          (hau.trans (by rw [formallyUnramifiedAux_5]; simpa using hIdealGtElim 1 20 (by norm_num)))
    have hL2 : (0 : ℝ) ≤ (S.lam : ℝ) ^ 2 := sq_nonneg _
    have hn0Aux : (0 : ℝ) ≤ n := n.cast_nonneg
    have hltA : 0 ≤ (n : ℝ) * (S.lam : ℝ) ^ 2 := mul_nonneg hn0Aux hL2
    have hc1 : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
      gcongr; nlinarith only [hLog12]
    have hc2Aux : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hκκ'.trans hκ') hn0Aux
    have hμ : 2 * (eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) + S.srScale2 k
        (∑ x, (a x : ℝ)))
        ≤ (S.lam : ℝ) ^ 2 * n := by
      linarith only [hENNRealGt, hcb, hc1, hc2Aux, hltA]
    have hsq : √(2 * (eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j))
          + S.srScale2 k (∑ x, (a x : ℝ))) / k) ≤ S.lam * √(n / k) := by
      calc _ ≤ √((S.lam : ℝ) ^ 2 * n / k) := Real.sqrt_le_sqrt (by gcongr)
        _ = √((S.lam : ℝ) ^ 2 * (n / k)) := by rw [mul_div_assoc]
        _ = S.lam * √(n / k) := by rw [Real.sqrt_mul (by positivity),
                                     Real.sqrt_sq (S.lam.coe_nonneg)]
    linarith only [hδ, hsq]
  ·
    rw [isCM4]
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, formallyUnramifiedAux_5, inv_pow, ← pow_mul]
    have h1 : 4 * ((k : ℝ) * ρ) * F.suppLeUniv S / S.η ≤ 4 * u ^ 72 := by
      rw [hη, div_inv_eq_mul]
      calc 4 * ((k : ℝ) * ρ) * F.suppLeUniv S * u ^ 40 ≤ 4 * ((k : ℝ) * ρ) * u ^ 30 * u ^ 40 := by gcongr
        _ ≤ 4 * u ^ 2 * u ^ 30 * u ^ 40 := by gcongr
        _ = 4 * u ^ 72 := by ring
    have diffExp : Real.log ((H : ℝ) + 1) ≤ H := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity); linarith only [this]
    have hT : ht s + Real.log ((H : ℝ) + 1) ≤ 2 * u ^ 30 := by
      have := hIdealGtElim 1 30 (by norm_num); rw [pow_one] at this; linarith only [this, hts', diffExp, valuationAeval]
    have h2 : 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤ 8 * u ^ 31 := by
      calc 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤
            2 * ((k : ℝ) + 1) * (2 * u ^ 30) := by gcongr
        _ ≤ 2 * (u + u) * (2 * u ^ 30) := by gcongr
        _ = 8 * u ^ 31 := by ring
    have a1 := hIdealGtElim 72 99 (by norm_num)
    have a2 := hIdealGtElim 31 99 (by norm_num)
    have a3 : 12 * u ^ 99 ≤ u ^ 100 := by
      have : u ^ 100 = u * u ^ 99 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith only [hLeAddSelfEq]) (by positivity)
    linarith only [h1, h2, a1, a2, a3]

end Arithmetic.E.PminBigOperatorsTheory.WinWt.HtsPminTheory
end
end

/- P.M60458 -/
section
section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

namespace PrimeNeZeroCond_22

variable {p : ℕ} [Fact p.Prime]

/-- 逐点验证 IsFrame (matrixAux_83 top bot s M)。 -/
theorem matrixTop {A σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : WittVectorSubfieldCarrier p) {M : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hM : IsFrame M) :
    IsFrame (matrixAux_83 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold IsFrame at hM ⊢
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

def matrixAux_539 {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : WittVectorSubfieldCarrier p)
    (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (S : Finset B) : Matrix σ A (WittVectorSubfieldCarrier p) :=
  fun α l => w α l + ∑ β ∈ S, if top β = α then t * w (bot β) l else 0

theorem matrixEq_530 {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : WittVectorSubfieldCarrier p)
    (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (S : Finset B) : matrixAux_539 top bot t w S =
        matrixAux_83 (fun β : S => top β) (fun β : S => bot β) t w := by
  ext α l
  simp only [matrixAux_539, matrixAux_83]
  rw [Finset.sum_coe_sort S (fun β => if top β = α then t * w (bot β) l else 0)]

theorem matrixTop_2 {A σ B : Type} [Fintype σ] [DecidableEq σ] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : WittVectorSubfieldCarrier p) {w : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hw : IsFrame w)
    (S : Finset B) : IsFrame (matrixAux_539 top bot t w S) := by
  rw [matrixEq_530]
  refine matrixTop ?_ t hw
  have h : (Sum.elim (fun β : S => top β) fun β : S => bot β) =
      Sum.elim top bot ∘ Sum.map Subtype.val Subtype.val := by
    funext x
    rcases x with x | x <;> rfl
  rw [h]
  exact hinj.comp (Function.Injective.sumMap Subtype.val_injective Subtype.val_injective)

theorem matrixEq_618 {A σ B : Type} [DecidableEq σ] [DecidableEq B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : WittVectorSubfieldCarrier p) (w : Matrix σ A (WittVectorSubfieldCarrier p))
    {S : Finset B} {β : B}
    (hβ : β ∉ S) : matrixAux_539 top bot t w (insert β S) =
      (matrixAux_539 top bot t w S).updateRow (top β)
        (matrixAux_539 top bot t w S (top β) + ((p : WittVectorSubfieldCarrier p) ^ 0 * t) • matrixAux_539 top bot t w S
            (bot β)) := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (hinj h)
  funext α l
  simp only [matrixAux_539, Matrix.updateRow_apply, Finset.sum_insert hβ, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul,
    pow_zero, one_mul]
  by_cases hα : α = top β
  · subst hα
    simp only [↓reduceIte, hsep, Finset.sum_const_zero, add_zero]
    ring
  · simp only [hα, (Ne.symm hα : top β ≠ α), ↓reduceIte, zero_add]

/-- 用归纳法证明 ξ Z (matrixAux_83 top bot t w) b = ξ Z w b。 -/
theorem matrixEq_535 [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ξ : SubmodZModCarrier W n}
    {κ : ℝ} {ζ : BotCases W n} (hR : BaseSubmodZModBotData ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A]
        [Fintype σ]
    [DecidableEq σ] [Fintype B] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p))
        (top bot : B → σ) (t : WittVectorSubfieldCarrier p)
    (b : σ × Fin n → ℝ≥0) (hZImpl : LocU (fun ω α => Z α ω)) (hw : IsFrame w)
    (hinj : Function.Injective (Sum.elim top bot)) (hb : ∀ β j, b (top β, j) = b (bot β, j)) :
    ξ Z (matrixAux_83 top bot t w) b = ξ Z w b := by
  classical
  have key : ∀ S : Finset B, ξ Z (matrixAux_539 top bot t w S) b = ξ Z w b := by
    intro S
    induction S using Finset.induction_on with
    | empty => congr 1; ext α l; simp [matrixAux_539]
    | insert β S hβ ih =>
      have hNeA : top β ≠ bot β := fun h => Sum.inl_ne_inr (hinj h)
      rw [matrixEq_618 hinj t w hβ, hR.mvPDvdEval Z _ b (top β) (bot β) 0 t hNeA hZImpl
          (matrixTop_2 hinj t hw S)
        (fun m => by simp only [add_zero, hb]; exact le_rfl), ih]
  have hu : matrixAux_83 top bot t w = matrixAux_539 top bot t w Finset.univ := by
    ext α l
    simp only [matrixAux_83, matrixAux_539]
  rw [hu]
  exact key _

end PrimeNeZeroCond_22

/-- 改写后证明条件 PrimeNeZeroCond_22。 -/
theorem topBot_13 : PrimeNeZeroCond_22 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b hZImpl hw hinj hb
  have hsh : ∀ t, ξ Z (matrixAux_83 top bot t w) b = ξ Z w b := fun t =>
    PrimeNeZeroCond_22.matrixEq_535 hR Z w top bot t b hZImpl hw hinj hb
  have hm : topBot_3 κ top bot b = 0 := by
    unfold topBot_3
    refine Finset.sum_eq_zero fun β _ => ?_
    simp only [hb, sub_self]
  refine ⟨ResGeo.CosDist.sMonEndBd _, ?_, ?_, ?_⟩
  · rw [BinFm.monEnd.zId3, hsh]
  · exact Eventually.of_forall fun t => by rw [BinFm.monEnd.zId3, hsh]
  · simp only [hsh, hm, BinFm.monEnd.mat50, BinFm.monEnd.rHEqSupp, BinFm.monEnd.matEqZero9, ENNReal.toReal_zero, sub_zero,
        le_refl]

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

namespace PrimeNeZeroCond_54

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem topEq_47 {n : ℕ} (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ)
    (a b : σ × Fin n → ℝ≥0) :
    topBot_3 κ top bot (a + b) = topBot_3 κ top bot a + topBot_3 κ top bot b := by
  unfold topBot_3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Ultralimits.eNNRealLeMetric, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
  ring

theorem mat173 {W : ResGeo.ResGG p} {n : ℕ} {ξ : SubmodZModCarrier W n} {κ : ℝ} {ζ : BotCases W n}
    (hR : BaseSubmodZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    {Z : A → MSS → ZMod (p ^ n)} {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hZImpl : LocU (fun ω α => Z α ω))
    (hw : IsFrame w)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) :
    cPair (ξ Z w a) (ξ Z w (b₁ + b₂)) = cPair (ξ Z w a) (ξ Z w b₁) + cPair (ξ Z w a) (ξ Z w b₂) := by
  rw [hR.gram Z w a _ hZImpl hw, hR.gram Z w a _ hZImpl hw, hR.gram Z w a _ hZImpl hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem lowE {W : ResGeo.ResGG p} {n : ℕ} {ξ : SubmodZModCarrier W n} {κ : ℝ} {ζ : BotCases W n}
    (hR : BaseSubmodZModBotData ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
        [Fintype B]
    {Z : A → MSS → ZMod (p ^ n)} {w : Matrix σ A (WittVectorSubfieldCarrier p)} {top bot : B → σ} {k : ℕ} {N : Fin k → ℤ}
    {s : WittVectorSubfieldCarrier p}
    {a b₁ b₂ : σ × Fin n → ℝ≥0} {c₁ c₂ : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M}
    (hZImpl : LocU (fun ω α => Z α ω)) (hw : IsFrame w) (hinj : Function.Injective (Sum.elim top bot))
    (h₁ : SubmodZModMatrixBotData ξ κ Z w top bot N s a b₁ c₁) (h₂ : SubmodZModMatrixBotData ξ κ Z w top bot N s a b₂ c₂) :
    cPair c₁ c₂ = ∑ x, ∑ y, (b₁ x : ℝ) * Ultralimits.cardEqT σ n κ x y * b₂ y := by
  have hlim := (BinFm.monEnd.tendstoGtMat c₁ c₂).comp
    (OnePoint.coe_injective (X := ResGeo.PFC p)).tendsto_cofinite
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [h₁.specIdentity, h₂.specIdentity] with t e₁ e₂
  simp only [Function.comp_apply, e₁, e₂]
  exact (hR.gram _ _ _ _ hZImpl (PrimeNeZeroCond_22.matrixTop hinj _ hw)).symm

end PrimeNeZeroCond_54

/-- 用线性估计证明条件 PrimeNeZeroCond_54。 -/
theorem topBot_14 : PrimeNeZeroCond_54 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b₁ b₂ c₁ c₂ hZImpl hw hinj hN h₁ h₂
  have hfr : ∀ x, IsFrame (matrixAux_83 top bot x w) :=
      fun x => PrimeNeZeroCond_22.matrixTop hinj x hw
  have hip := PrimeNeZeroCond_54.lowE hR hZImpl hw hinj h₁ h₂
  have prodMulDistribHprod : ∀ t x, c₁.rHBd t = ξ Z (matrixAux_83 top bot x w) b₁ → c₂.rHBd t =
      ξ Z (matrixAux_83 top bot x w) b₂ →
      (APF.RMA.box c₁ c₂).rHBd t = ξ Z (matrixAux_83 top bot x w) (b₁ + b₂) := by
    intro t x e₁ e₂
    rw [BinFm.monEnd.antisymmBdEq2 c₁ c₂ t (le_of_eq (by rw [e₁, e₂, hip, hR.gram _ _ _ _ hZImpl (hfr x)])), e₁, e₂,
      hR.add _ _ _ _ hZImpl (hfr x)]
  refine ⟨h₁.fin.box h₂.fin, prodMulDistribHprod _ _ h₁.fib h₂.fib, ?_, ?_⟩
  · filter_upwards [h₁.specIdentity, h₂.specIdentity] with t e₁ e₂ using prodMulDistribHprod _ _ e₁ e₂
  · have hptAux : Function.Injective fun v => oneCl (N v : ZMod p) := fun u v h =>
      hN (RingHom.injective _ (OnePoint.coe_injective h))
    have hD : ∀ c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M,
        BinFm.monEnd.TotalTop (Finset.univ.map ⟨_, hptAux⟩)
          (Function.extend (fun v => oneCl (N v : ZMod p))
            (fun v => ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) fun _ => 0) c =
        ∑ v, c.intSubr (oneCl (N v : ZMod p)) (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) - c.rHEqSupp := by
      intro c
      rw [BinFm.monEnd.TotalTop, Finset.sum_map]
      refine congrArg (· - c.rHEqSupp) (Finset.sum_congr rfl fun v _ => ?_)
      exact congrArg (fun y => BinFm.monEnd.intSubr _ y c) (hptAux.extend_apply _ (fun _ => 0) v)
    have hsup := BinFm.monEnd.addBd18 (Finset.univ.map ⟨_, hptAux⟩)
      (Function.extend (fun v => oneCl (N v : ZMod p))
        (fun v => ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) fun _ => 0) h₁.fin h₂.fin
    rw [hD, hD, hD] at hsup
    have e₁ := h₁.deg
    have e₂ := h₂.deg
    rw [PrimeNeZeroCond_54.topEq_47, Finset.sum_congr rfl fun v _ =>
        PrimeNeZeroCond_54.mat173 hR hZImpl (hfr _) a b₁ b₂,
      Finset.sum_add_distrib]
    linarith

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def arithmeticAllDegreesForm_10 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  (if x.2 = j then 1 else 0) + if (x.2 : ℕ) + 1 = j then 1 else 0

def matrixAux_190 {A : Type} (t : WittVectorSubfieldCarrier p) (w : Matrix Bool A (WittVectorSubfieldCarrier p)) : Matrix Bool A (WittVectorSubfieldCarrier p) :=
  matrixAux_83 (fun _ : Unit => false) (fun _ => true) t w

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

def PrimeNeZeroCond_65 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n)
      (ξ : SubmodZModCarrier W n) (κ : ℝ),
    BaseSubmodZModBotData ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix Bool A (WittVectorSubfieldCarrier p)) (j : Fin n) (N N' s : WittVectorSubfieldCarrier p), LocU (fun ω α => Z α ω) →
          IsFrame w →
      IsUnit (N - N') →
      (APF.RMA.box (ξ Z (matrixAux_190 N w) (arithmeticAllDegreesForm_4 j)) (ξ Z (matrixAux_190 N' w) (arithmeticAllDegreesForm_4 j))) =
          ξ Z (matrixAux_190 s w) (arithmeticAllDegreesForm_10 j)

def PrimeNeZeroCond_76 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n)
      (ξ : SubmodZModCarrier W n) (κ : ℝ),
    BaseSubmodZModBotData ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix Bool A (WittVectorSubfieldCarrier p)) (j : Fin n), LocU (fun ω α => Z α ω) → IsFrame w →
      radius (ξ Z w (arithmeticAllDegreesForm_4 j)) ^ 2 = (2 * (j : ℕ) + 1) * κ ∧
      cPair (ξ Z w (arithmeticAllDegreesForm_4 j)) (ξ Z w (arithmeticAllDegreesForm_10 j)) = 2 * radius (ξ Z w (arithmeticAllDegreesForm_4 j)) ^ 2 - κ ∧
      cPair (ξ Z w (arithmeticAllDegreesForm_10 j)) (ξ Z w (arithmeticAllDegreesForm_10 j)) + 4 * radius (ξ Z w (arithmeticAllDegreesForm_4 j)) ^ 2 -
        4 * cPair (ξ Z w (arithmeticAllDegreesForm_4 j)) (ξ Z w (arithmeticAllDegreesForm_10 j)) = 2 * κ

def PrimeNeZeroCond_74 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (h z V : W.M.F) (c : ℝ≥0) (κ : ℝ),
    (c + 2) * radius z ^ 2 - κ ≤ cPair h z → dist h V ≤ c * radius z → cPair z V = 2 * radius z ^ 2 - κ →
    cPair V V + 4 * radius z ^ 2 - 4 * cPair z V = 2 * κ → dist h ((c + 2) • z) ≤ √(2 * κ)

def PrimeNeZeroCond_62 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n)
      (ξ : SubmodZModCarrier W n) (κ : ℝ),
    BaseSubmodZModBotData ζ ξ κ → SubmodZModCond_15 ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix Bool A (WittVectorSubfieldCarrier p)) (j : Fin n) (k : ℕ) (N : Fin k → ℤ) (c : Fin k → ℝ≥0)
      (s : WittVectorSubfieldCarrier p),
      LocU (fun ω α => Z α ω) → IsFrame w → Function.Injective (fun v => (N v : ZMod p)) →
      (∀ v, IsUnit (s - (N v : WittVectorSubfieldCarrier p))) → (∀ v, c v ≤ 1) →
      (∑ v, (c v : ℝ)) * radius (ξ Z (matrixAux_190 s w) (arithmeticAllDegreesForm_4 j)) ^ 2 - κ ≤
        cPair (evalE7 p (fun v => oneCl (N v : ZMod p))
                 (fun v => c v • ξ Z (matrixAux_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j))
          (onePointSubfield_2 s)) (ξ Z (matrixAux_190 s w) (arithmeticAllDegreesForm_4 j))

def PrimeNeZeroCond_70 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (k : ℕ) (N : Fin (k + 2) → ℤ)
      (u : Fin (k + 2) → W.M.F)
    (s : WittVectorSubfieldCarrier p), Function.Injective (fun v => (N v : ZMod p)) →
    dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s)) (APF.RMA.box (u 0) (u 1)) ≤ ∑ v : Fin k,
        radius (u v.succ.succ)

def ArithAllDegreesFormCond_69 : Prop := PrimeNeZeroCond_65 → PrimeNeZeroCond_76 → PrimeNeZeroCond_74 → PrimeNeZeroCond_62 → PrimeNeZeroCond_70 →
    PrimeNeZeroCond_50

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

namespace PrimeNeZeroCond_76

variable {n : ℕ}

def extIffAux_2 (κ : ℝ) (a b : Bool × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * cardEqT Bool n κ x y * b y

def extIffAux_3 (q : Bool × Fin n) : Bool × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

theorem addEq_592 (κ : ℝ) (a a' b : Bool × Fin n → ℝ≥0) :
    extIffAux_2 κ (a + a') b = extIffAux_2 κ a b + extIffAux_2 κ a' b := by
  simp only [extIffAux_2, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem addEq_223 (κ : ℝ) (a b b' : Bool × Fin n → ℝ≥0) :
    extIffAux_2 κ a (b + b') = extIffAux_2 κ a b + extIffAux_2 κ a b' := by
  simp only [extIffAux_2, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem applyIteNNRealEq (κ : ℝ) (q r : Bool × Fin n) :
    extIffAux_2 κ (extIffAux_3 q) (extIffAux_3 r) = cardEqT Bool n κ q r := by
  simp only [extIffAux_2, extIffAux_3, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem extIffEq (h : 0 < n) : arithmeticAllDegreesForm_4 (⟨0, h⟩ : Fin n) =
    extIffAux_3 (false, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [arithmeticAllDegreesForm_4, extIffAux_3, Fin.ext_iff]

theorem addEq_575 {k : ℕ} (h : k + 1 < n) :
    arithmeticAllDegreesForm_4 (⟨k + 1, h⟩ : Fin n) = extIffAux_3 (false, ⟨k + 1, h⟩) + extIffAux_3
        (true, ⟨k, by omega⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [arithmeticAllDegreesForm_4, extIffAux_3, Fin.ext_iff]

theorem addEq_395 (h : 0 < n) :
    arithmeticAllDegreesForm_10 (⟨0, h⟩ : Fin n) = extIffAux_3 (false, ⟨0, h⟩) + extIffAux_3 (true, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [arithmeticAllDegreesForm_10, extIffAux_3, Fin.ext_iff]

theorem addEq_569 {k : ℕ} (h : k + 1 < n) :
    arithmeticAllDegreesForm_10 (⟨k + 1, h⟩ : Fin n) = (extIffAux_3 (false, ⟨k + 1, h⟩) + extIffAux_3
        (true, ⟨k + 1, h⟩)) +
      (extIffAux_3 (false, ⟨k, by omega⟩) + extIffAux_3 (true, ⟨k, by omega⟩)) := by
  funext ⟨b, i⟩
  cases b <;> simp [arithmeticAllDegreesForm_10, extIffAux_3, Fin.ext_iff]

end PrimeNeZeroCond_76

open PrimeNeZeroCond_76 in
/-- 改写后证明条件 PrimeNeZeroCond_76。 -/
theorem keyMatrix : PrimeNeZeroCond_76 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j hZImpl hw
  have key : ∀ a b, cPair (ξ Z w a) (ξ Z w b) = extIffAux_2 κ a b := fun a b => hξ.gram Z w a b hZImpl hw
  rw [← matEqPow, key, key, key]
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [extIffEq hj, addEq_395 hj]
    simp only [addEq_592, addEq_223, applyIteNNRealEq]
    simp [cardEqT]
    exact ⟨by ring, by ring⟩
  | succ k =>
    rw [addEq_575 hj, addEq_569 hj]
    simp only [addEq_592, addEq_223, applyIteNNRealEq]
    simp [cardEqT]
    exact ⟨by ring, by ring, by ring⟩

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF RMA

namespace PrimeNeZeroCond_74

variable {X : Type*} [MetricSpace X] [RMA X] [CAT0 X]

theorem distNonpos_2 {h z V : X} {c : ℝ≥0} {κ : ℝ} (botAux_2 : (c + 2) * radius z ^ 2 - κ ≤ cPair h z)
    (hDistLeMul : dist h V ≤ c * radius z) (hzV : cPair z V = 2 * radius z ^ 2 - κ) : dist h (APF.RMA.box (c • z) V) ≤ 0 := by
  have hy := matBd h (c • z) V
  rw [matE2] at hy
  have hn := powEqMat (c • z) V
  rw [val3, mat4] at hn
  have hsq : dist h V ^ 2 ≤ (c * radius z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hDistLeMul 2
  rw [intIoi] at hsq
  have hd := intIoi h (APF.RMA.box (c • z) V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (APF.RMA.box (c • z) V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := (APF.RMA.box (c • z) V))]

theorem distEqMul_6 {z V : X} {κ : ℝ} (hVV : cPair V V + 4 * radius z ^ 2 - 4 * cPair z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := intIoi V ((2 : ℝ≥0) • z)
  rw [val3, matE2, ← matEqPow, matE V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← hVV]
  ring_nf

theorem distBound_163 (z V : X) (c : ℝ≥0) : dist (APF.RMA.box (c • z) V) ((c + 2) • z) ≤
    dist V ((2 : ℝ≥0) • z) := by
  rw [← add5 c 2 z]
  simpa using distBd (c • z) V (c • z) ((2 : ℝ≥0) • z)

end PrimeNeZeroCond_74

theorem distDistTriangle : PrimeNeZeroCond_74 := by
  intro p _ _ W h z V c κ botAux_2 hDistLeMul hzV hVV
  calc dist h ((c + 2) • z) ≤ dist h (APF.RMA.box (c • z) V) + dist (APF.RMA.box (c • z) V) ((c + 2) • z) :=
        dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        (add_le_add) (PrimeNeZeroCond_74.distNonpos_2 botAux_2 hDistLeMul hzV) (PrimeNeZeroCond_74.distBound_163 z V c)
    _ = √(2 * κ) := by rw [zero_add, PrimeNeZeroCond_74.distEqMul_6 hVV]

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil

end

end
end
