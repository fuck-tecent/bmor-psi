import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.HeightTransfer
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ResidueModules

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

/-! 在维特向量和模素数幂的模上实现剩余几何，核对纤维与作用的相容性。 从素数处子模的相对秩定义局部次数，比较直和与矩阵像的贡献。 -/

/- P.M78471 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

namespace PrimeNeZeroCond_4
open ResGeo IioEqUniv SuppIsDns

variable {p m : ℕ}

theorem subgroupZModEqLow (l : ℕ) : (hyp (1 : stabPow p m) l ⊓ APF.PPM.low p m (l + 1) : sr5 p m) = APF.PPM.low p m l := by
  ext v
  simp only [Submodule.mem_inf, SupportedFrange.sgModIff2, APF.PPM.low, Finsupp.mem_supported',
      Set.mem_Iio, not_lt]
  constructor
  · rintro ⟨h₁, h₂⟩ x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact h₁
    · exact h₂ x hx
  · intro h
    exact ⟨h l le_rfl, fun x hx => h x (Nat.le_of_succ_le hx)⟩

theorem smSr2 {l k : ℕ} (hk : l + 1 ≤ k) : (bVec k : VecPow p m) ∈ hyp (1 : stabPow p m) l := by
  rw [SupportedFrange.sgModIff2]
  simp [Finsupp.single_apply]
  omega

end PrimeNeZeroCond_4

open ResGeo IioEqUniv SuppIsDns PrimeNeZeroCond_4 in
/-- 改写后证明条件 PrimeNeZeroCond_4。 -/
theorem lamSubmodSubfield : PrimeNeZeroCond_4 := by
  intro p _ _ W _ D S U lam m ι l _ _ ok
  set E := isHomE ι (bVec l : VecPow p m)
  set I₀ := coordIndices (p ^ (m + 1)) ι l
  set B := boxSum (Finset.range l) fun k => S.co (gam U) lam (m + 1) (isHomE ι (bVec k : VecPow p m))
  have hConeLamEq := coneLam S ok.pf (smSF (ι := ι) (m := m) l) lam
  have hSmEqSmul : DependsOn E ({elimBind p m ι l} : Finset MAI) :=
      dependsSF (Finset.mem_singleton_self _)
  have addBound_13 := matSpan2 (fun k => coneLam S ok.pf (smSF (ι := ι) (m := m) k) lam) l
  have hValSubringEqRangeStep := smMatSz (ι := ι) S ok.pf (le_refl (APF.PPM.low p m l))
  have union : coordIndices (p ^ (m + 1)) ι (l + 1) = {elimBind p m ι l} ∪ I₀ := by
    rw [rangeImE, Finset.union_comm]
    simp [imInj]
    rfl
  have disjointSpan : Disjoint ({elimBind p m ι l} : Finset MAI) I₀ := by
    simpa [imInj] using (disjointIm (ι := ι) (p ^ (m + 1)) l).symm
  have hUnionEqCoeSubset : I₀ ⊆ coordIndices (p ^ (m + 1)) ι (l + 1) := union ▸ Finset.subset_union_right
  have hInfLeRight := (hValSubringEqRangeStep.renamingZ (dependsSz _)).mono hUnionEqCoeSubset
  have hAddBoundEq_2 := (addBound_13.2.renamingZ (dependsSz _)).mono hUnionEqCoeSubset
  have hLtSuccSelfEq := (smMatSz2 (Nat.lt_succ_self l) hConeLamEq.2).renamingZ (dependsSz _)
  have hSubmodMatrixEq_8 := (smMat3 (W := W) ⟨_, dependsSz I₀⟩).renamingZ (dependsSz I₀) |>.mono hUnionEqCoeSubset
  have swap := (dist2 (indepSF (ι := ι) (m := m) l) matH3 hConeLamEq.1
      (by rw [xIdL]; exact hConeLamEq.1)
    ((smMatCl _).1.zero) hConeLamEq.2 hValSubringEqRangeStep addBound_13.2).2.2
  rw [xIdL, xIdL] at swap
  have range : (Finset.range (l + 1)).erase l = Finset.range l := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  have eq : S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) l) =
      (APF.RMA.box (S.co (gam U) lam (m + 1) E) (lam • negFil W {elimBind p m ι l})) := by
    rw [S.lamEqVec2 ok (d := l + 1) fun k hk => smSr2 hk, subgroupZModEqLow, PrSys.spanRange6,
      S.spanEqLam ok (Nat.lt_succ_self l), range,
      elimStepEq hInfLeRight ((clA _).1.box _ hLtSuccSelfEq _ hAddBoundEq_2), swap, wittEqLam S ok.pf ok.le l,
      ← elimStepEq hLtSuccSelfEq ((clA _).1.smul lam _ hSubmodMatrixEq_8), ← boxE, unionE disjointSpan, ← union]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact (clA _).1.box _ (hConeLamEq.2.renamingZ hSmEqSmul) _
      ((clA _).1.smul lam _ (UnionSdiff.leTopMat _))

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {D : DigMod W}

structure LamSubfieldGamLamData (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) where
  Ω : FMS.{0} (PFC p)
  X : SFModules m Ω (wtInner p (gam U) (gam U))
  φ : Ω.toSMS.Hom W.M.toSMS
  hφ : FMS.SubAppH φ
  val : ∀ N, ModulesH N → isHomA hφ (X.ζ N) = S.wittLow (gam U) lam (Function.Embedding.refl ℕ) N
  Λ : LineRealZMODCondIntRuleData X

def matA57 (A : Type) [Fintype A] : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans
      ⟨fun k => k.val + 1, fun _ _ h => Fin.ext (Nat.succ_injective h)⟩

def finsuppSingle_7 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) : IsUnitRealZMODCondCarrier p :=
  ∑ k, Finsupp.single (matA57 A k) (r k)

open Classical in
def act4 {A : Type} [Fintype A] (m : ℕ) (Z : A → MSS → ZMod (p ^ (m + 1))) : sgEquiv :=
  if h : ∃ g : sgEquiv, ∀ k, moveVar g (isHomE (Function.Embedding.refl ℕ) (bVec (matA57 A k) : VecPow p m)) =
      Z k then h.choose else 1

def actSpan {S : PrSys D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) :
    SubmodZModCarrier W (m + 1) :=
  fun {_ _} _ _ Z w a => act4 m Z • ResGeo.boxSum Finset.univ fun α =>
      ResGeo.boxSum Finset.univ fun j : Fin (m + 1) =>
    a (α, j) • isHomA R.hφ (R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1))

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

def LamCond_7 : Prop := (PrimeSubfieldCond_6 fun X => Nonempty (LineRealZMODCondIntRuleData X)) →
  PrimeNeZeroCond_3 fun S U lam m => Nonempty (LamSubfieldGamLamData S U lam m)

def PrimeNeZeroCond_11 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (m : ℕ) {A : Type} [Fintype A]
    [DecidableEq A]
  (Z : A → MSS → ZMod (p ^ (m + 1))), LocU (fun ω α => Z α ω) →
    ∀ k, moveVar (act4 m Z) (isHomE (Function.Embedding.refl ℕ) (bVec (matA57 A k) : VecPow p m)) = Z k

def LamSubgroupEquivCond : Prop := PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m =>
  ∀ (R : LamSubfieldGamLamData S U lam m) (h h' : sgEquiv) (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) (j : ℕ), v 0 = 0 →
      v.IsUnitRealZMODCondCond → j ≤ m + 1 →
    g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 →
    (∀ l, v l ≠ 0 → moveVar h' (isHomE (Function.Embedding.refl ℕ) (bVec l : VecPow p m)) =
      moveVar h (isHomE (Function.Embedding.refl ℕ) (g.1 (bVec l)))) →
    h' • isHomA R.hφ (R.Λ.line v j) = h • isHomA R.hφ (R.Λ.line (sumMvPoly g v) j)

def ArithAllDegreesFormCond_34 : Prop := LamSubfieldCond → LamSubgroupEquivCond

def PrimeSubmodCond_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) {A A' : Type} [Fintype A] [DecidableEq A]
    [Fintype A']
  [DecidableEq A'] (Z : A' → MSS → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ), LocU (fun ω α => Z α ω) →
    LocU (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) →
    ∃ g : stabPow p m, g.1 (bVec 0) = bVec 0 ∧ valStrictBd g (hyp 1 0) = hyp 1 0 ∧
      ∀ k, g.1 (bVec (matA57 A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (bVec (matA57 A' β) : VecPow p m)

/-- 要求左端表达式等于 S.gramEqDet (gam U) (m + 1) E a。 -/
def SubmodZModCond_16 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U _ m =>
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ (m + 1))) a (α γ : σ) (i : ℕ)
    (χ : ZMod (p ^ (m + 1))), α ≠ γ → LocU (fun ω α => E α ω) →
    (∀ k, subMemL (fun j => a (α, j)) (k + i) ≤ subMemL (fun j => a (γ, j)) k) →
    S.gramEqDet (gam U) (m + 1) (Function.update E α fun ω =>
        E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) a =
      S.gramEqDet (gam U) (m + 1) E a

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

def LamSubmodCond_10 : Prop := PrimeNeZeroCond_11 → PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R :
    LamSubfieldGamLamData S U lam m,
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ (m + 1))) a,
      LocU (fun ω α => E α ω) →
    actSpan R E 1 a = S.gramEqDet (gam U) (m + 1) E a

def LamSubmodCond_7 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ (m + 1)))
    (w w' : Matrix σ A (WittVectorSubfieldCarrier p)) a, LocU (fun ω α => Z α ω) → IsFrame w →
    (∀ α l, (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣ w α l - w' α l) → actSpan R Z w a = actSpan R Z w' a

def LamSubmodCond_3 : Prop := PrimeNeZeroCond_11 → LamSubgroupEquivCond → PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R :
    LamSubfieldGamLamData S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ (m + 1)))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) a
    (g : sgEquiv), LocU (fun ω α => Z α ω) → IsFrame w → g • actSpan R Z w a =
        actSpan R (fun α => moveVar g (Z α)) w a

/-- 规定维特向量所需满足的全称条件。 -/
def LamSubmodCond_8 : Prop := PrimeNeZeroCond_11 → LamSubgroupEquivCond → PrimeSubmodCond_3 →
    PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m =>
  ∀ R : LamSubfieldGamLamData S U lam m, ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A']
      [DecidableEq A'] [Fintype σ]
    (Z : A' → MSS → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a,
        LocU (fun ω α => Z α ω) →
    LocU (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) → IsFrame w →
    actSpan R (fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) w a =
      actSpan R Z (w * L.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) a

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {D : DigMod W}

def factorialMatrixMatrix {S : PrSys D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) (h : sgEquiv)
    (g : stabPow p m) (a : ℕ) :
    MatMod W.M :=
  MatMod.map (R.hφ.comp (W.rank_act h)) (MatMod.map (R.X.act.coneStep g) (R.X.nlA a))

def LamSubmodCond_6 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ (m + 1))) (h : sgEquiv) (g : stabPow p m)
      (l : A),
    LocU (fun ω α => Z α ω) → g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 →
    (∀ k, moveVar h (isHomE (Function.Embedding.refl ℕ) (g.1 (bVec (matA57 A k)))) = Z k) →
    ∀ a, (factorialMatrixMatrix R h g (matA57 A l)).DifferentiableIcc (S.gramEqDet (gam U) (m + 1) Z a)

def LamSubmodCond_4 : Prop := PrimeNeZeroCond_11 → LamSubgroupEquivCond → PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R :
    LamSubfieldGamLamData S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ (m + 1))) (h : sgEquiv) (g : stabPow p m)
      (l : A),
    LocU (fun ω α => Z α ω) → g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 →
    (∀ k, moveVar h (isHomE (Function.Embedding.refl ℕ) (g.1 (bVec (matA57 A k)))) = Z k) →
    ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (t : (PFC p)ˣ), IsFrame w →
      AtTopCond_2 p (fun D => sgSub ((factorialMatrixMatrix R h g (matA57 A l)).tor p D (adjoinRoot D t)) • actSpan
          R Z w a)
        (actSpan R Z (matrixAux_90 l t w) a)

def LamSubmodCond_5 : Prop := PrimeNeZeroCond_11 → LamSubgroupEquivCond → LamSubmodCond_6 → LamSubmodCond_4 → PrimeNeZeroCond_4 → PrimeNeZeroCond_7 →
  PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (Z Z' : A → MSS → ZMod (p ^ (m + 1))),
    LocU (fun ω α => Z α ω) → LocU (fun ω α => Z' α ω) → ∃ V : B → MSS → ZMod (p ^ (m + 1)),
      LocU (fun ω α => Sum.elim Z V α ω) ∧ LocU (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, MatrixSubfieldCond (S.gramEqDet (gam U) (m + 1)) (actSpan R) (Sum.elim Z V) (.inr b) N ∧
        MatrixSubfieldCond (S.gramEqDet (gam U) (m + 1)) (actSpan R) (Sum.elim Z' V) (.inr b) N

/-- 要求存在满足矩阵条件的 N。 -/
def LamZModCond : Prop := PrimeNeZeroCond_11 → LamSubgroupEquivCond → LamSubmodCond_6 → LamSubmodCond_4 → PrimeNeZeroCond_4 →
    PrimeNeZeroCond_7 →
  PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
      (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, MatrixSubfieldCond (S.gramEqDet (gam U) (m + 1)) (actSpan R)
        (Function.update (fun k => isHomE ι (bVec (i k) : VecPow p m)) l
            (isHomE ι (∑ k, c k • bVec (i k) : VecPow p m))) l N ∧
      N.up = S.wittLow (gam U) lam ι (eval2 (∑ k, c k • bVec (i k) : VecPow p m)) ∧
      N.degEv = S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) (i l))

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

/-- 由 suppAlg 推出 LamCond_4。 -/
theorem linesLam (data : LamCond_7) (dataAux_12 : PrimeNeZeroCond_11) (move : ArithAllDegreesFormCond_34)
    (base : LamSubmodCond_10)
    (congr : LamSubmodCond_7) (zMod_5 : LamSubmodCond_3) (names : PrimeSubmodCond_3) (pull : LamSubmodCond_8) (comapBdL : LamSubmodCond_6)
    (dataAux_13 : LamSubmodCond_4) (indepFunGt : LamSubmodCond_5) (mvPDvdEval : SubmodZModCond_16) (second : LamZModCond)
    (dataAux_14 : PrimeNeZeroCond_4)
    (maxE : PrimeNeZeroCond_7) : LamCond_4 := by
  intro _ suppAlg lines p _ _ W _ D S U lam m hU hI ok
  have hCardEqBy_5 : LamSubgroupEquivCond := move suppAlg
  obtain ⟨R⟩ := data lines p W D S U lam m hU hI ok
  refine ⟨actSpan R, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ _ E a hE
    exact base dataAux_12 p W D S U lam m hU hI ok R E a hE
  · intro A A' σ _ _ _ _ _ Z L w a hZImpl hLogDerivIdealSheafIterateLePow hw
    exact pull dataAux_12 hCardEqBy_5 names p W D S U lam m hU hI ok R Z L w a hZImpl hLogDerivIdealSheafIterateLePow hw
  · intro A σ _ _ _ Z w a g hZImpl hw
    exact zMod_5 dataAux_12 hCardEqBy_5 p W D S U lam m hU hI ok R Z w a g hZImpl hw
  · intro A σ _ _ _ Z w w' a hZImpl hw hc
    exact congr p W D S U lam m hU hI ok R Z w w' a hZImpl hw hc
  · intro A _ _ Z l hZImpl
    have e0 : (1 : stabPow p m).1 (bVec 0) = bVec 0 := rfl
    have e1 : valStrictBd (1 : stabPow p m) (hyp 1 0) = hyp 1 0 := Submodule.map_id _
    have spec : ∀ k, moveVar (act4 m Z) (isHomE (Function.Embedding.refl ℕ)
        ((1 : stabPow p m).1 (bVec (matA57 A k)))) = Z k :=
      dataAux_12 p m Z hZImpl
    exact ⟨_, comapBdL p W D S U lam m hU hI ok R Z _ 1 l hZImpl e0 e1 spec,
      dataAux_13 dataAux_12 hCardEqBy_5 p W D S U lam m hU hI ok R Z _ 1 l hZImpl e0 e1 spec⟩
  · intro A B _ _ _ _ Z Z' hZImpl hZ'
    exact indepFunGt dataAux_12 hCardEqBy_5 comapBdL dataAux_13 dataAux_14 maxE p W D S U lam m hU hI ok R Z Z' hZImpl hZ'
  · intro σ _ _ E a α γ i χ ne hE hl
    exact mvPDvdEval p W D S U lam m hU hI ok E a α γ i χ ne hE hl
  · intro ι A _ _ i l c hc
    exact second dataAux_12 hCardEqBy_5 comapBdL dataAux_13 dataAux_14 maxE p W D S U lam m hU hI ok R ι i l c hc

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.PPM

/-- 借助整数运算证明条件 LamCond_7。 -/
theorem lamGamEq : LamCond_7 := by
  intro hL p _ _ W _ D S U lam m hU hI ok
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.gam4 hU hI ok m (Function.Embedding.refl ℕ)
  have hp : p ≠ 2 := by have := S.seven_le; omega
  obtain ⟨Λ⟩ := hL p m Ω _ X hp
  exact ⟨{ Ω := Ω, X := X, φ := φ, hφ := hφ, val := hX, Λ := Λ }⟩

end Arithmetic.AllDegreesForm.ModuleRealization

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

namespace ArithAllDegreesFormCond_34

theorem loc4 {Γ : Type} (a b : sgEquiv) (Z : MSS → Γ) : moveVar (a * b) Z = moveVar a (moveVar b Z) := by
  rfl

theorem eIdL {Γ : Type} (a : sgEquiv) (Z : MSS → Γ) : moveVar a⁻¹ (moveVar a Z) = Z := by
  rw [← loc4, inv_mul_cancel]
  rfl

end ArithAllDegreesFormCond_34

open ArithAllDegreesFormCond_34 in
/-- 改写后证明条件 ArithAllDegreesFormCond_34。 -/
theorem lamKey : ArithAllDegreesFormCond_34 := by
  intro indepAux_39 p _ _ W _ D S U lam m hU hUI hok R h h' g v j hv0Aux hvu hj hg0 hgh hEval4
  have key := indepAux_39 hyPos p W D S U lam m hU hUI hok
      (Function.Embedding.refl ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val hv0Aux hvu hj hg0 hgh (fun l hl => by rw [loc4, hEval4 l hl, eIdL])
  rw [← key, smul_smul, mul_inv_cancel_left]

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

private theorem finsuppSingleEqMvPoly_2 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ]
    (α : σ) :
    finsuppSingle_7 ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)) α) = mvPolyAux_30 (bVec (matA57 σ α) : VecPow p m) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  unfold finsuppSingle_7 mvPolyAux_30
  rw [Finset.sum_eq_single α (fun k _ hk => by simp [Matrix.one_apply_ne' hk]) (by simp)]
  simp only [Matrix.one_apply_eq, bVec, Finsupp.mapRange_single, ZMod.val_one, Nat.cast_one]

private theorem submodSubfieldEqZero_4 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    (bVec (matA57 σ α) : VecPow p m) 0 = 0 := by
  simp [matA57]

private theorem submodSubfieldMatrix {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    SgRk (bVec (matA57 σ α) : VecPow p m) :=
  isUnitOneLike (l := matA57 σ α) (by simp)

private theorem gam5 {p : ℕ} [Fact p.Prime] {W : ResGG p} {D : DigMod W} [W.IsDense]
    (S : PrSys D)
    {U : Set ℝ} {lam : ℝ≥0} (ok : SrLam p (gam U) lam) {m : ℕ} (g : sgEquiv) {a : VecPow p m}
    (ha : SgRk a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.wittLow (gam U) lam (Function.Embedding.refl ℕ) (isHomMap a i) =
      S.G (gam U) (m + 1) i (moveVar g (isHomE (Function.Embedding.refl ℕ) a)) := by
  rw [S.lamEqVec (smSingleton a i), S.wittEqAdd ok.pf ha hi, (S.eqvReflMat ok.pf hi).eqv g _ (lowDepends ha)]

theorem lamUnfold : LamSubmodCond_10 := by
  intro hC p _ _ W _ D S U lam m _ _ ok R σ _ _ E a hE
  unfold actSpan PrSys.gramEqDet
  rw [ResGeo.span2]
  refine ResGeo.spanE fun α _ => ?_
  rw [ResGeo.span2]
  refine ResGeo.spanE fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  rw [smul_comm, finsuppSingleEqMvPoly_2 m, R.Λ.int _ _ (submodSubfieldEqZero_4 m α) (submodSubfieldMatrix m α) hj,
    R.val _ (.inl (smSingleton _ _)), gam5 S ok _ (submodSubfieldMatrix m α) hj, hC p m E hE α]

end Arithmetic.AllDegreesForm.ModuleRealization

end

end
end

/- P.M12490 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (VecPow stabPow bVec)

/-- 逐点验证条件 PrimeNeZeroCond_11。 -/
theorem namesEmbedding : PrimeNeZeroCond_11 := by
  intro p _ _ m A _ _ Z hZImpl
  have names : ResGeo.LocU fun ω k =>
      isHomE (Function.Embedding.refl ℕ) (bVec (matA57 A k) : VecPow p m) ω :=
    ResGeo.RenamingSubset.coordGtLocGt (Function.Embedding.refl ℕ) (1 : stabPow p m) (matA57 A)
  obtain ⟨g, hg⟩ := ResGeo.conj' names.1 hZImpl.1
      (ResGeo.ExpDep.bothA names hZImpl)
  have ex : ∃ g : sgEquiv, ∀ k, moveVar g (isHomE (Function.Embedding.refl ℕ)
      (bVec (matA57 A k) : VecPow p m)) = Z k :=
    ⟨g, fun k => funext fun ω => congrFun (congrFun hg ω) k⟩
  intro k
  unfold act4
  simp only [ex, ↓reduceDIte]
  exact ex.choose_spec k

end Arithmetic.AllDegreesForm.ModuleRealization

end

section

open scoped BigOperators
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF.ResGeo (stabGL LocU MSS stabPow bVec VecPow)

namespace PrimeSubmodCond_3

variable {R : Type} [CommRing R] {A : Type} [Fintype A]

def isoLin (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  LinearMap.id + ∑ k, (f k).smulRight (a k)

theorem isoLinEqSum (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) :
    isoLin a f x = x + ∑ k, f k x • a k := by
  simp [isoLin]

theorem isoLinEq {a b : A → (ℕ →₀ R)} {f : A → Module.Dual R (ℕ →₀ R)}
    (h : ∀ j k, f j (b k) = 0)
    (x : ℕ →₀ R) : isoLin a f (isoLin b f x) = isoLin (a + b) f x := by
  simp only [isoLinEqSum, map_add, map_sum, map_smul, h, zero_smul, Finset.sum_const_zero,
      (add_zero), Pi.add_apply,
    smul_add, Finset.sum_add_distrib]
  abel

theorem isoLinEqX (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) : isoLin 0 f x = x := by
  simp [isoLinEqSum]

def mvPDvdEval (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0) :
    (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) :=
  LinearEquiv.ofLinearMap (isoLin a f) (isoLin (-a) f)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, isoLinEq (fun j k => by simp [h]), add_neg_cancel,
          isoLinEqX]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, isoLinEq h, neg_add_cancel, isoLinEqX]; rfl)

def subgroupAux_66 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) : stabGL R :=
  ⟨mvPDvdEval a f h, hf.mono fun n hn => by simp [mvPDvdEval, isoLinEqSum, hn]⟩

theorem subgroupEqSum (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (x : ℕ →₀ R) :
    (subgroupAux_66 a f h hf).1 x = x + ∑ k, f k x • a k :=
  isoLinEqSum a f x

theorem subgroupEq_4 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (ha : ∀ k, a k 0 = 0) (x : ℕ →₀ R) :
    (subgroupAux_66 a f h hf).1 x 0 = x 0 := by
  rw [subgroupEqSum]
  simp [ha]

/-- 选取 g 使 (∀ x, g.1 x 0 = x 0)。 -/
theorem finsuppE [DecidableEq A] (v : A → (ℕ →₀ R)) (ψ : A → Module.Dual R (ℕ →₀ R)) (c : A → ℕ)
    (hc : Function.Injective c) (hc0 : ∀ k, c k ≠ 0) (hv0Aux : ∀ k, v k 0 = 0)
    (finsuppSingle_54 : ∀ j, ψ j (Finsupp.single 0 1) = 0) (hvc : ∀ j k, v j (c k) = 0)
    (finsuppSingle_55 : ∀ j k, ψ j (Finsupp.single (c k) 1) = 0) (hd : ∀ j k, ψ j (v k) = if j = k then 1 else 0)
    (hfin : ∀ᶠ n in atTop, ∀ k, ψ k (Finsupp.single n 1) = 0) :
    ∃ g : stabGL R, (∀ x, g.1 x 0 = x 0) ∧ g.1 (Finsupp.single 0 1) = Finsupp.single 0 1 ∧
      ∀ k, g.1 (Finsupp.single (c k) 1) = v k := by
  let f : A → Module.Dual R (ℕ →₀ R) := fun k => Finsupp.lapply (c k)
  have h1 : ∀ j k, f j (v k) = 0 := fun j k => by simp [f, hvc]
  have hf1 : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0 :=
    eventually_all.2 fun k => (eventually_ne_atTop (c k)).mono fun n hn => by
      simp [f, Ne.symm hn]
  have h2 : ∀ j k, ψ j ((fun k => -Finsupp.single (c k) (1 : R)) k) = 0 := fun j k => by simp [finsuppSingle_55]
  let E₁ := subgroupAux_66 v f h1 hf1
  let E₂ := subgroupAux_66 (fun k => -Finsupp.single (c k) (1 : R)) ψ h2 hfin
  have hmul : ∀ x, (E₂ * E₁).1 x = E₂.1 (E₁.1 x) := fun x => rfl
  refine ⟨E₂ * E₁, fun x => ?_, ?_, fun k => ?_⟩
  · rw [hmul, subgroupEq_4 _ _ _ _ (fun k => by simp [hc0 k]),
      subgroupEq_4 _ _ _ _ hv0Aux]
  · rw [hmul, subgroupEqSum, subgroupEqSum]
    simp [f, finsuppSingle_54, hc0]
  · rw [hmul, subgroupEqSum, subgroupEqSum]
    simp [f, Finsupp.single_apply, hc.eq_iff, finsuppSingle_55, hd]

theorem cEq_10 {Γ : Type} [Fintype Γ] {E : MSS → Γ} (h : LocU E) (c : Γ) : ∃ ω,
    E ω = c := by
  by_contra hNeA
  push Not at hNeA
  have hs : {ω | E ω = c} = ∅ := Set.eq_empty_of_forall_notMem fun ω => hNeA ω
  have hpos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩)
  have h2 := h.2 c
  simp only [APF.ResGeo.eventProb, hs, MeasureTheory.measureReal_empty] at h2
  exact one_div_ne_zero hpos.ne' h2.symm

theorem matrixPos_7 (A : Type) [Fintype A] (k : A) : 0 < matA57 A k ∧ matA57 A k ≤
    Fintype.card A := by
  have := (Fintype.equivFin A k).isLt
  change 0 < (Fintype.equivFin A k : ℕ) + 1 ∧ (Fintype.equivFin A k : ℕ) + 1 ≤ Fintype.card A
  omega

theorem subgroupZModIff_3 {p m : ℕ} (x : VecPow p m) : x ∈ APF.PPM.hyp (1 : stabPow p m) 0 ↔ x 0 = 0 := by
  have : APF.PPM.hyp (1 : stabPow p m) 0 = Finsupp.supported _ _ ({0}ᶜ : Set ℕ) := by
    rw [Finsupp.supported_eq_span_single]
    rfl
  rw [this, Finsupp.mem_supported]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff,
      Set.mem_singleton_iff]
  exact ⟨fun h => by_contra fun h0 => h 0 h0 rfl, fun h0 l hl hAlgNeZero => hl (hAlgNeZero ▸ h0)⟩

end PrimeSubmodCond_3

/-- 分情况证明条件 PrimeSubmodCond_3。 -/
theorem zModCEq : PrimeSubmodCond_3 := by
  intro p _ m A A' _ _ _ _ Z L _ hLogDerivIdealSheafIterateLePow
  classical
  have hy : ∀ j : A, ∃ y : A' → ZMod (p ^ (m + 1)),
      ∀ k, ∑ β, (L k β : ZMod (p ^ (m + 1))) * y β = if k = j then 1 else 0 := fun j => by
    obtain ⟨ω, hω⟩ := PrimeSubmodCond_3.cEq_10 hLogDerivIdealSheafIterateLePow (fun k => if k = j then 1 else 0)
    exact ⟨fun β => Z β ω, fun k => congrFun hω k⟩
  choose y hy using hy
  let c : A → ℕ := fun k => matA57 A k + (Fintype.card A + Fintype.card A')
  have hc : Function.Injective c := fun a b h => (matA57 A).injective (by simpa [c] using h)
  have hA := PrimeSubmodCond_3.matrixPos_7 A
  have hA' := PrimeSubmodCond_3.matrixPos_7 A'
  have hCNotMemAdjoin : ∀ j k, matA57 A j ≠ c k := fun j k => by
    obtain ⟨-, h⟩ := hA j; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  have hMatrixNeHA : ∀ β k, matA57 A' β ≠ c k := fun β k => by
    obtain ⟨-, h⟩ := hA' β; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  obtain ⟨S, hS0, hSe, hS⟩ := PrimeSubmodCond_3.finsuppE (R := ZMod (p ^ (m + 1)))
    (fun k => Finsupp.single (matA57 A k) 1) (fun j => Finsupp.lapply (matA57 A j)) c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => by simp [(hA k).1.ne'])
    (fun j => by simp [(hA j).1.ne]) (fun j k => by simp [hCNotMemAdjoin j k])
        (fun j k => by simp [Ne.symm (hCNotMemAdjoin j k)])
    (fun j k => by simp [Finsupp.single_apply, (matA57 A).injective.eq_iff, eq_comm])
    ((eventually_gt_atTop (Fintype.card A)).mono fun n hn k => by
      obtain ⟨-, h⟩ := hA k; simp [Finsupp.single_apply]; omega)
  let v : A → (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun k => ∑ β, (L k β : ZMod (p ^ (m + 1))) • Finsupp.single (matA57 A' β) 1
  let ψ : A → Module.Dual (ZMod (p ^ (m + 1))) (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun j => ∑ β, y j β • Finsupp.lapply (matA57 A' β)
  have hvAux : ∀ k l, (∀ β, matA57 A' β ≠ l) → v k l = 0 := fun k l hl => by
    simp [v, hl]
  have hψ : ∀ j x, ψ j x = ∑ β, y j β * x (matA57 A' β) := fun j x => by simp [ψ]
  have submodZMod_125 : ∀ k β, v k (matA57 A' β) = L k β := fun k β => by
    simp [v, Finsupp.single_apply, (matA57 A').injective.eq_iff]
  have hMatrixNeHA_2 : ∀ β, matA57 A' β ≠ 0 := fun β => (hA' β).1.ne'
  obtain ⟨T, hT0Aux, hTe, hT⟩ := PrimeSubmodCond_3.finsuppE v ψ c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => hvAux k 0 hMatrixNeHA_2)
    (fun j => by simp [hψ, hMatrixNeHA_2])
    (fun j k => hvAux j _ fun β => hMatrixNeHA β k)
    (fun j k => by simp [hψ, fun β => Ne.symm (hMatrixNeHA β k)])
    (fun j k => by
      rw [hψ]
      simp only [submodZMod_125, mul_comm (y j _)]
      rw [hy j k]
      by_cases h : j = k
      · subst h; simp
      · simp [h, Ne.symm h])
    ((eventually_gt_atTop (Fintype.card A')).mono fun n hn k => by
      have : ∀ β, n ≠ matA57 A' β := fun β => by obtain ⟨-, h⟩ := hA' β; omega
      simp [hψ, this])
  have isInt185 : ∀ k, S.1.symm (Finsupp.single (matA57 A k) 1) = Finsupp.single (c k) 1 := fun k =>
    (LinearEquiv.symm_apply_eq _).2 (hS k).symm
  have hInvNonnegEq : ∀ x, S.1.symm x 0 = x 0 := fun x => by
    conv_rhs => rw [← LinearEquiv.apply_symm_apply S.1 x]
    exact (hS0 _).symm
  have hg : ∀ x, (T * S⁻¹).1 x = T.1 (S.1.symm x) := fun x => rfl
  have hg0 : ∀ x, (T * S⁻¹).1 x 0 = x 0 := fun x => by rw [hg, hT0Aux, hInvNonnegEq]
  refine ⟨T * S⁻¹, ?_, ?_, fun k => ?_⟩
  · refine (hg _).trans ?_
    rw [(LinearEquiv.symm_apply_eq _).2 hSe.symm, hTe]
  · ext x
    simp only [APF.PPM.valStrictBd, Submodule.mem_map, PrimeSubmodCond_3.subgroupZModIff_3]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hg0 z).trans hz
    · intro hx
      refine ⟨(T * S⁻¹).1.symm x, ?_, LinearEquiv.apply_symm_apply (T * S⁻¹).1 x⟩
      rw [← hg0, LinearEquiv.apply_symm_apply]
      exact hx
  · refine (hg _).trans ?_
    rw [isInt185, hT]

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM APF.ResGeo

namespace SubmodZModCond_16

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {D : DigMod W} (S : PrSys D)
  {γ : ℝ → ℝ≥0} {n : ℕ}

theorem shiftElimEq {E E' : MSS → ZMod (p ^ n)} (hE : LocU (pairV E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.rangeEqTop n E) x) (hx' : Cone (S.rangeEqTop n E) x') (hy : Cone (S.rangeEqTop n E') y)
    (hy' : Cone (S.rangeEqTop n E') y') : (APF.RMA.box (APF.RMA.box x x') (APF.RMA.box y y')) = (APF.RMA.box (APF.RMA.box x y) (APF.RMA.box x' y')) := by
  obtain ⟨h₁, h₂, ind⟩ := indepIff.1 hE
  have sub := (S.coneMat h₁).2
  have sub' := (S.coneMat h₂).2
  exact (dist2 ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

theorem addBd27 (hγ : WinWt p γ) {κ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : IsDnsHj.LeShift κ (S.evNIdl γ n a) (S.evNIdl γ n b))
    (s' : IsDnsHj.LeShift κ (S.evNIdl γ n a') (S.evNIdl γ n b')) :
    IsDnsHj.LeShift κ (S.evNIdl γ n (a + a')) (S.evNIdl γ n (b + b')) := fun E E' hE => by
  have hEImpl := IsDnsHj.addGt4 hE κ
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hE
  have h₃ := (indepIff.1 hEImpl).1
  have m := fun {E : MSS → ZMod (p ^ n)} (hE : LocU E) => S.cone12 hγ hE
  rw [S.add119 hγ h₃, S.add119 hγ h₁, S.add119 hγ h₂,
      shiftElimEq S hEImpl (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    shiftElimEq S hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem submodZMod_87 (hγ : WinWt p γ) (i : ℕ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ k, subMemL a (k + i) ≤ subMemL b k) :
    IsDnsHj.LeShift ((p : ZMod (p ^ n)) ^ i * χ) (S.evNIdl γ n a) (S.evNIdl γ n b) := by
  have single : ∀ (j : Fin n) t E, LocU E →
      S.evNIdl γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E =
          t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.add106 hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine IsDnsHj.szInd (ι := Unit) i
    (P := fun A B => IsDnsHj.LeShift ((p : ZMod (p ^ n)) ^ i * χ) (S.evNIdl γ n fun k => A ((), k))
      (S.evNIdl γ n fun k => B ((), k)))
    (fun A B A' B' s s' => addBd27 S hγ s s') (fun B E E' _ => ?_) (fun _ j t hj => ?_)
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ k => hab k
  · exact congrArg (APF.RMA.box · _) ((S.valEqZero95 γ _).trans (S.valEqZero95 γ _).symm)
  · have gen := (S.smZMod25 hγ j.2 (Nat.zero_le n) (by omega : (j : ℕ) + 1 ≤ 0 + i) χ).smul t
    refine gen.congr (single j t) fun E hE => ?_
    rw [S.valEqZero21 hγ hE]
    exact (S.valEqZero95 γ E).trans (RMA.valEqZero10 t).symm
  · exact ((S.smZMod25 hγ j.2 j'.2 (by omega) χ).smul t).congr (single j t) (single j' t)

theorem span52 (hγ : WinWt p γ) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MSS → ZMod (p ^ n)}
    (hE : LocU fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.gramEqDet γ n E a = (APF.RMA.box (APF.RMA.box (S.evNIdl γ n (fun j => a (α, j)) (E α)) (S.evNIdl γ n (fun j => a (β, j))
        (E β)))
      (boxSum ((Finset.univ.erase α).erase β) fun δ => S.evNIdl γ n (fun j => a (δ, j)) (E δ))) :=
  let ⟨_, flat, mem, _⟩ := S.matEqZero5 hE
  flat.span6 (u := fun δ => S.evNIdl γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.cone12 hγ ((iffIndep.1 hE).1 δ) _)

end SubmodZModCond_16

/-- 改写后证明条件 SubmodZModCond_16。 -/
theorem lamMeasurableSet : SubmodZModCond_16 := by
  intro p _ _ W _ D S U lam m hU hI _ σ _ _ E a α γ i χ e hE hl
  have hγ := filterGam (p := p) hU.measurableSet hI
  have valuationEqOne_6 : LocU fun ω δ => Function.update E α
      (fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) δ ω := by
    simpa using IsDnsHj.updateGt2 hE e 1 ((p : ZMod (p ^ (m + 1))) ^ i * χ)
  rw [SubmodZModCond_16.span52 S hγ valuationEqOne_6 e, SubmodZModCond_16.span52 S hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, SubmodZModCond_16.submodZMod_87 S hγ i χ hl _ _ (IsDnsHj.coordGt2 hE e)]
  refine congrArg _ (spanE fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM

namespace LamSubmodCond_7

variable {p : ℕ} [Fact p.Prime]

theorem sumEq_66 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) (l : ℕ) :
    finsuppSingle_7 r l = ∑ k, if matA57 A k = l then r k else 0 := by
  unfold finsuppSingle_7
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]

theorem valueEqZero_184 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) : finsuppSingle_7 r 0 = 0 := by
  rw [sumEq_66]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : matA57 A k ≠ 0 := by simp [matA57]
  simp [this]

theorem finsuppFinsetSumApplyEq {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) (k : A) : finsuppSingle_7 r (matA57 A k) =
    r k := by
  rw [sumEq_66, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [(matA57 A).injective.ne hb]
  · simp

theorem realZMODCond_7 {A : Type} [Fintype A] (n : ℕ) (r r' : A → WittVectorSubfieldCarrier p)
    (h : ∀ k, (p : WittVectorSubfieldCarrier p) ^ n ∣ r k - r' k) : (finsuppSingle_7 r).RealZMODCond n (finsuppSingle_7 r') := by
  intro l
  rw [sumEq_66, sumEq_66, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact h k
  · simp

theorem coeffNeZero_3 {A σ : Type} [Fintype A] {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : IsFrame w)
    (α : σ) :
    (finsuppSingle_7 (w α)).IsUnitRealZMODCondCond := by
  have hNeA : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hNeA
  exact ⟨matA57 A l, by rw [finsuppFinsetSumApplyEq]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end LamSubmodCond_7

open LamSubmodCond_7 in
/-- 借助整数运算证明条件 LamSubmodCond_7。 -/
theorem lamLine : LamSubmodCond_7 := by
  intro p _ _ _ _ _ S U lam m _ _ _ R A σ _ _ _ Z w w' a _ hw hc
  have hLogBd36 : ∀ α (j : Fin (m + 1)), R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1) =
      R.Λ.line (finsuppSingle_7 (w' α)) ((j : ℕ) + 1) := fun α j =>
    R.Λ.congr _ _ _ (valueEqZero_184 _) (valueEqZero_184 _) (coeffNeZero_3 hw α) (by omega)
      (realZMODCond_7 _ _ _ (hc α))
  unfold actSpan
  simp only [hLogBd36]

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

namespace LamSubmodCond_3

variable {p : ℕ} [Fact p.Prime]

theorem loc4 {Γ : Type} (a b : sgEquiv) (Z : MSS → Γ) : moveVar (a * b) Z = moveVar a (moveVar b Z) :=
  rfl

theorem vEq_24 {m : ℕ} (v : IsUnitRealZMODCondCarrier p) : sumMvPoly (1 : stabPow p m) v = v := by
  have one : (((1 : ZMod (p ^ (m + 1))).val : ℕ) : WittVectorSubfieldCarrier p) = 1 := by
    have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, Nat.cast_one]
  unfold sumMvPoly
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun l _ => ?_
  ext k
  simp [mvPolyAux_30, bVec, Finsupp.single_apply, -ZMod.natCast_val, one]

theorem valueEqZero_184 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) : finsuppSingle_7 r 0 = 0 := by
  simp [finsuppSingle_7, Finsupp.finsetSum_apply, matA57]

theorem finsuppFinsetSumApplyEq {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) (k : A) : finsuppSingle_7 r (matA57 A k) =
    r k := by
  simp only [finsuppSingle_7, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right ((matA57 A).injective.ne hb)) (by simp),
      ite_eq_left rfl]

theorem lEq_9 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) (l : ℕ)
    (h : finsuppSingle_7 r l ≠ 0) :
    ∃ k, matA57 A k = l := by
  by_contra hl
  push Not at hl
  apply h
  simp [finsuppSingle_7, Finsupp.finsetSum_apply, hl]

theorem coeffNeZero_3 {A σ : Type} [Fintype A] {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : IsFrame w)
    (α : σ) :
    (finsuppSingle_7 (w α)).IsUnitRealZMODCondCond := by
  have hNeA : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ : ∃ l, (w α l).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hNeA (funext h)
  exact ⟨matA57 A l, by rw [finsuppFinsetSumApplyEq]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end LamSubmodCond_3

open LamSubmodCond_3 in
/-- 逐点验证条件 LamSubmodCond_3。 -/
theorem lamHZ_2 : LamSubmodCond_3 := by
  intro hC hM p _ _ W _ D S U lam m hU hUI hok R A σ _ _ _ Z w a g hZImpl hw
  have hZ' : LocU (fun ω α => moveVar g (fun ω α => Z α ω) ω α) := hZImpl.locA g
  have line : ∀ α (j : Fin (m + 1)), (g * act4 m Z) • isHomA R.hφ
      (R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1)) =
      act4 m (fun α => moveVar g (Z α)) • isHomA R.hφ (R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1)) := by
    intro α j
    have key := hM p W D S U lam m hU hUI hok R (act4 m fun α => moveVar g (Z α)) (g * act4 m Z) 1
        (finsuppSingle_7 (w α))
      ((j : ℕ) + 1) (valueEqZero_184 _) (coeffNeZero_3 hw α) (by omega) rfl (nId2 _) (by
        intro l hl
        obtain ⟨k, rfl⟩ := lEq_9 _ l hl
        rw [loc4, hC p m Z hZImpl k]
        exact (hC p m (fun α => moveVar g (Z α)) hZ' k).symm)
    rwa [vEq_24] at key
  unfold actSpan
  rw [smul_smul, ResGeo.span2, ResGeo.span2]
  congr 1
  funext α
  rw [ResGeo.span2, ResGeo.span2]
  congr 1
  funext j
  rw [smul_comm (g * act4 m Z), smul_comm (act4 m _), line α j]

end Arithmetic.AllDegreesForm.ModuleRealization

end

end
end

/- P.M34024 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

namespace LamSubmodCond_6

theorem spanAux_4 {K : Type} [Field K] {M : FMS.{0} K} (N : MatMod M) {σ : Type} (s : Finset σ)
    (u : σ → M.F)
    (hu : ∀ α ∈ s, N.DifferentiableIcc (u α)) : N.DifferentiableIcc (ResGeo.boxSum s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.DifferentiableIcc (u α)) → N.DifferentiableIcc ((l.map u).foldr (APF.RMA.box · ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.topA.smulStep N.topA.constSmul 0
    | cons a l ih =>
      intro hl
      exact N.topA.stepA (hl a (List.mem_cons_self ..))
          (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

theorem finsuppSingle_23 {p m : ℕ} (a c : ℕ) (i : ℕ) :
    ConstStmt (Finsupp.single a 1) (isHomMap (bVec c : VecPow p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_)
      (le_iSup (fun d => isHomMap (bVec c : VecPow p m) i ⊓ sr44 p m _ d)
    ((Finsupp.single a 1 : ℕ →₀ ℤ) c))) (iSup_le fun _ => inf_le_left)
  refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ ?_))
  exact Finsupp.single_mem_supported _ _ rfl

variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {Dg : DigMod W} [W.IsDense] (S : PrSys Dg) {U : Set ℝ}
  {lam : ℝ≥0}
  (ok : SrLam p (gam U) lam)
include ok

private theorem gam5 {m : ℕ} (ι : ℕ ↪ ℕ) (g : ResGeo.MixRen) {a : VecPow p m}
    (ha : SgRk a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.wittLow (gam U) lam ι (isHomMap a i) =
        S.G (gam U) (m + 1) i (moveVar g (isHomE ι a)) := by
  rw [S.lamEqVec (smSingleton a i), S.wittEqAdd ok.pf ha hi, (S.eqvReflMat ok.pf hi).eqv g _ (lowDepends ha)]

end LamSubmodCond_6

open LamSubmodCond_6 in
/-- 改写后证明条件 LamSubmodCond_6。 -/
theorem lamSpan : LamSubmodCond_6 := by
  intro p _ _ W _ D S U lam m _ _ ok R A _ _ Z h g l _ _ _ hEval4 a
  refine spanAux_4 _ _ _ fun k _ => spanAux_4 _ _ _ fun j _ =>
      (factorialMatrixMatrix R h g (matA57 A l)).topA.smulStep ?_ _
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  have e : S.G (gam U) (m + 1) ((j : ℕ) + 1) (Z k) = FMS.mapF _ ((R.hφ.comp (W.rank_act h)) Unit)
      (R.X.act.lmIff g (R.X.ζ (isHomMap (bVec (matA57 A k)) ((j : ℕ) + 1)))) := by
    rw [← hEval4 k, ← LamSubmodCond_6.gam5 S ok _ h (rk4 g _) hj, ← R.val _ (.inl (smSingleton _ _)),
      R.X.zMod_5 g _ (.inl (smSingleton _ _)), spanSingletonEq]
    rfl
  rw [e]
  refine (ResGeo.cone4 _ _).2 ((ResGeo.cone4 _ _).2 ?_)
  exact R.X.powBd24 (.inl (smSingleton _ _)) (finsuppSingle_23 _ _ _)

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

namespace LamSubmodCond_5

variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {D : DigMod W}

theorem gamEq_24 {S : PrSys D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) (h : sgEquiv)
    (a : ℕ) :
    (factorialMatrixMatrix R h 1 a).up = h • S.wittLow (gam U) lam (Function.Embedding.refl ℕ)
        (eval2 (bVec a : VecPow p m)) := by
  have one : isHomA (R.X.act.coneStep 1) (R.X.nlA a).up = (R.X.nlA a).up :=
      L2F.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inl (Submodule.fg_span_singleton _)), ← SFModules.aevalId2L, ← one]
  exact L2F.ext (funext fun _ => rfl)

theorem gamEq_20 {S : PrSys D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) (h : sgEquiv)
    (a : ℕ) :
    (factorialMatrixMatrix R h 1 a).degEv = h • S.wittLow (gam U) lam (Function.Embedding.refl ℕ)
        (hyp (1 : stabPow p m) a) := by
  have one : isHomA (R.X.act.coneStep 1) (R.X.nlA a).degEv = (R.X.nlA a).degEv :=
      L2F.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inr (filterNeTop 1 a)), ← SFModules.smBdEq, ← one]
  exact L2F.ext (funext fun _ => rfl)

theorem elimBindLam [W.IsDense] (S : PrSys D) {γ : ℝ → ℝ≥0} (hγ : WinWt p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ)
    (m a : ℕ) :
    ResGeo.RenamingDisjoint {elimBind p m ι a} (S.wittLow γ lam ι (eval2 (bVec a : VecPow p m))) := by
  rw [S.lamEqVec (Submodule.fg_span_singleton _)]
  refine (S.matCondEqBot hγ (Submodule.fg_span_singleton _)).2.1.renamingZ fun ω ω' e =>
      funext fun v => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
  show isHomE ι v.1 ω = isHomE ι v.1 ω'
  rw [← hc, isHomE, ResGeo.mulEqMvP]
  exact congrArg (c * ·) (dependsSF (Finset.mem_singleton_self _) e)

/-- 改写后证明 ResGeo.RenamingDisjoint {σ n} (g • y)。 -/
theorem subringInvSmulSmul {X : Type} [MulAction ResGeo.MixRen X] {y : X} {n : MAI}
    (hy : ResGeo.RenamingDisjoint {n} y)
    (σ : Equiv.Perm MAI) (g : ResGeo.MixRen)
    (hg : ∀ I : Finset MAI, SampPart.move g.1 (coordPart I) = coordPart (I.image σ) ∧
      SampPart.move g.1 (outsidePartL I) = outsidePartL (I.image σ)) :
    ResGeo.RenamingDisjoint {σ n} (g • y) := by
  have hB : (ResGeo.InrD.mk g {n}).sr3 (g • y) := by
    show ResGeo.RenamingDisjoint {n} (g⁻¹ • g • y)
    rwa [inv_smul_smul]
  have := (ResGeo.InrD.srIff2 (B := ⟨g, {n}⟩) (B' := ResGeo.InrD.cardLeMul {σ n}) ?_ ?_
      (g • y)).1 hB
  · simpa [ResGeo.InrD.sr3, ResGeo.InrD.cardLeMul] using this
  · show SampPart.move g.1 (coordPart {n}) = SampPart.move (1 : ResGeo.MixRen).1 (coordPart {σ n})
    rw [(hg _).1, Finset.image_singleton]
    rfl
  · show SampPart.move g.1 (outsidePartL {n}) = SampPart.move (1 : ResGeo.MixRen).1 (outsidePartL {σ n})
    rw [(hg _).2, Finset.image_singleton]
    rfl

end LamSubmodCond_5

open LamSubmodCond_5 in
/-- 逐点验证条件 LamSubmodCond_5。 -/
theorem zModIdeal : LamSubmodCond_5 := by
  intro cs zMod_10 idealA2 tm hz _ p _ _ W _ D S U lam m hU hUI ok R A B _ _ _ _ Z Z' hZImpl hZ'
  let ι := Function.Embedding.refl ℕ
  let E : ℕ → ResGeo.MSS → ZMod (p ^ (m + 1)) := fun l => isHomE ι (bVec l : VecPow p m)
  obtain ⟨I, hI⟩ := (act4 m Z).2
  obtain ⟨I', hI'⟩ := (act4 m Z').2
  set M := (I ∪ I').sup (fun n : MAI => n.2) + Fintype.card A + 1 with hM
  let F : B → ℕ := fun b => M + Fintype.equivFin B b
  have signE : ∀ b, ResGeo.coordIdx (p ^ (m + 1)) (F b) ∉ I ∪ I' := fun b hb => by
    have := Finset.le_sup (f := fun n : MAI => n.2) hb
    simp only [ResGeo.coordIdx, F] at this
    omega
  let t : A ⊕ B → ℕ := Sum.elim (matA57 A) F
  have fEqZero_4 : Function.Injective t := by
    have low : ∀ x, matA57 A x ≤ Fintype.card A := fun x => (Fintype.equivFin A x).isLt
    rintro (x | x) (y | y) e
    · exact congrArg Sum.inl ((matA57 A).injective e)
    · have := low x
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · have := low y
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · simp only [t, Sum.elim_inr, F] at e
      exact congrArg Sum.inr ((Fintype.equivFin B).injective (Fin.ext (by omega)))
  set c := matA57 (A ⊕ B)
  let τ : ℕ → ℕ := fun l => if h : ∃ k, c k = l then t h.choose else l
  have hτ : ∀ k, τ (c k) = t k := fun k => by
    have ex : ∃ k', c k' = c k := ⟨k, rfl⟩
    simp only [τ, ex, ↓reduceDIte]
    exact congrArg t (c.injective ex.choose_spec)
  let f : MAI → MAI := fun n => (n.1, τ n.2)
  let I₀ : Finset MAI := Finset.univ.image fun k => ResGeo.coordIdx (p ^ (m + 1)) (c k)
  have inj : Set.InjOn f I₀ := by
    intro n₁ h₁ n₂ h₂ e
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.1 h₂
    have : t k₁ = t k₂ := by
      rw [← hτ, ← hτ]
      exact congrArg Prod.snd e
    rw [fEqZero_4 this]
  obtain ⟨σ, S₀, keep, hSetoidEqMove, fix⟩ := RenamingMemIm.nId7 I₀ f inj fun _ _ => rfl
  have hσ : ∀ k, σ (ResGeo.coordIdx (p ^ (m + 1)) (c k)) = ResGeo.coordIdx (p ^ (m + 1)) (t k) :=
      fun k => by
    rw [hSetoidEqMove _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    show (_, τ (c k)) = _
    rw [hτ]
    rfl
  obtain ⟨g₀, hg₀, act, atTopAlgebraMap⟩ := renamingEqBd σ
    (fun n => by show (σ n).1 + 2 = n.1 + 2; rw [keep]) S₀ fix
  let π : ResGeo.MixRen := ⟨g₀, S₀, hg₀⟩
  have hπ : ∀ k, ResGeo.moveVar π (E (c k)) = E (t k) := fun k => by
    funext ω
    show isHomE ι (bVec (c k)) (g₀.symm ω) = isHomE ι (bVec (t k)) ω
    simp only [isHomE, bVec, ResGeo.finsuppEqCoord]
    show (((g₀.symm ω (ResGeo.coordIdx (p ^ (m + 1)) (c k))) : ℕ) : ZMod (p ^ (m + 1))) =
        ((ω (ResGeo.coordIdx (p ^ (m + 1)) (t k)) : ℕ) : ZMod (p ^ (m + 1)))
    have := act (g₀.symm ω) (ResGeo.coordIdx (p ^ (m + 1)) (c k))
    rw [Equiv.apply_symm_apply, hσ] at this
    rw [this]
  let V : B → ResGeo.MSS → ZMod (p ^ (m + 1)) := fun b => E (F b)
  have hJSubsetUnion : ∀ {J : Finset MAI} {g : ResGeo.MixRen}, Renaming g.1 J → J ⊆ I ∪ I' →
      ∀ b, ResGeo.moveVar g (V b) = V b := fun hJA sub b =>
    ResGeo.Renaming.zId2 hJA (Finset.disjoint_singleton_right.2 fun h => signE b (sub h))
      (dependsSF (Finset.mem_singleton_self _))
  have carry : ∀ (Y : A → ResGeo.MSS → ZMod (p ^ (m + 1))), ResGeo.LocU (fun ω α => Y α ω) →
      (∀ b, ResGeo.moveVar (act4 m Y) (V b) = V b) →
      ∀ k, ResGeo.moveVar (act4 m Y * π) (E (c k)) = Sum.elim Y V k := by
    intro Y hY hc k
    show ResGeo.moveVar (act4 m Y) (ResGeo.moveVar π (E (c k))) = _
    rw [hπ]
    cases k with
    | inl x => exact cs p m Y hY x
    | inr b => exact hc b
  have valE2 : ∀ (Y : A → ResGeo.MSS → ZMod (p ^ (m + 1))), ResGeo.LocU (fun ω α => Y α ω) →
      (∀ b, ResGeo.moveVar (act4 m Y) (V b) = V b) →
          ResGeo.LocU (fun ω α => Sum.elim Y V α ω) := by
    intro Y hY hc
    have := (ResGeo.RenamingSubset.coordGtLocGt ι (1 : stabPow p m) c).locA (act4 m Y * π)
    convert this using 1
    funext ω α
    exact (congrFun (carry Y hY hc α) ω).symm
  have level : ∀ (Y : A → ResGeo.MSS → ZMod (p ^ (m + 1)))
      (hY : ResGeo.LocU (fun ω α => Y α ω))
      (hc : ∀ b, ResGeo.moveVar (act4 m Y) (V b) = V b) (b : B),
      MatrixSubfieldCond (S.gramEqDet (gam U) (m + 1)) (actSpan R) (Sum.elim Y V) (.inr b)
        (factorialMatrixMatrix R (act4 m Y * π) 1 (c (.inr b))) := fun Y hY hc b =>
    ⟨idealA2 p W D S U lam m hU hUI ok R (Sum.elim Y V) (act4 m Y * π) 1 (.inr b) (valE2 Y hY hc) rfl
             (nId2 _)
             (carry Y hY hc),
      tm cs zMod_10 p W D S U lam m hU hUI ok R (Sum.elim Y V) (act4 m Y * π) 1 (.inr b)
          (valE2 Y hY hc) rfl (nId2 _)
        (carry Y hY hc)⟩
  have hV := hJSubsetUnion hI Finset.subset_union_left
  have hV' := hJSubsetUnion hI' Finset.subset_union_right
  refine ⟨V, valE2 Z hZImpl hV, valE2 Z' hZ' hV', fun b => ⟨_, level Z hZImpl hV b, ?_⟩⟩
  convert level Z' hZ' hV' b using 1
  have move : ∀ {J : Finset MAI} {g : ResGeo.MixRen}, Renaming g.1 J → J ⊆ I ∪ I' → ∀ {y : W.M.F},
      ResGeo.RenamingDisjoint {ResGeo.coordIdx (p ^ (m + 1)) (c (.inr b))} y → (g * π) • y = π • y := by
    intro J g hJA sub y hy
    rw [mul_smul]
    refine subringInvSmulSmul hy σ π atTopAlgebraMap g J hJA
        (Finset.disjoint_singleton_left.2 fun h => signE b (sub ?_))
    rw [hσ] at h
    exact h
  have up := elimBindLam S ok.pf lam ι m (c (.inr b))
  have degEv := (hz p W D S U lam m ι (c (.inr b)) hU hUI ok).2
  refine MatMod.ext ?_ ?_
  · rw [gamEq_24, gamEq_24, move hI Finset.subset_union_left up,
        move hI' Finset.subset_union_right up]
  · rw [gamEq_20, gamEq_20, move hI Finset.subset_union_left degEv,
        move hI' Finset.subset_union_right degEv]

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

namespace LamZModCond

variable {p m : ℕ}

theorem sumEq_231 (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1)))
    (u : A → VecPow p m) :
    isHomE ι (∑ k, c k • u k) = fun ω => ∑ k, c k * isHomE ι (u k) ω := by
  funext ω
  let L : VecPow p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
    { toFun := fun a => isHomE ι a ω
      map_add' := fun a b => congrFun (ResGeo.fmEqSym ι a b) ω
      map_smul' := fun r a => congrFun (ResGeo.mulEqMvP ι r a) ω }
  change L (∑ k, c k • u k) = ∑ k, c k * L (u k)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

theorem matrixNeZero_5 {A : Type} [Fintype A] (k : A) : matA57 A k ≠ 0 := by
  simp [matA57]

theorem sumEq_190 {A : Type} [Fintype A] (j : A ↪ ℕ) (c : A → ZMod (p ^ (m + 1))) (k : A) :
    (∑ k', c k' • bVec (j k') : VecPow p m) (j k) = c k := by
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, bVec, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right fun e => hb (j.injective e))
    (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left rfl]

theorem sumEqZero_3 {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) :
    (∑ k, c k • bVec (matA57 A k) : VecPow p m) 0 = 0 := by
  simp [Finsupp.finsetSum_apply, fun k => (matrixNeZero_5 k).symm]

theorem submodEqSubmodSubfield {a b : ℕ} (u : VecPow p m) (h : b ≠ a) : (sm42 a u).1 (bVec b) = bVec b := by
  rw [smEqErase]
  simp [h]

theorem uEq_15 {a : ℕ} {u : VecPow p m} (h : u a = 1) : (sm42 a u).1 (bVec a) = u := by
  rw [smEqErase]
  conv_rhs => rw [← Finsupp.single_add_erase a u, h]
  simp

theorem submodMemMapEq_2 (a : ℕ) (u : VecPow p m) : valStrictBd (sm42 a u) (hyp 1 a) = hyp 1 a := by
  ext w
  simp only [valStrictBd, Submodule.mem_map, sgModIff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((sm42 a u).1 x) a = 0
    rw [smEqErase]
    simp [hx]
  · intro hw
    exact ⟨w, hw, by change (sm42 a u).1 w = w; rw [smEqErase, hw, zero_smul, add_zero]⟩

theorem submodMemMapEq {a : ℕ} {u : VecPow p m} (ha : a ≠ 0) (hu : u 0 = 0) :
    valStrictBd (sm42 a u) (hyp 1 0) = hyp 1 0 := by
  ext w
  simp only [valStrictBd, Submodule.mem_map, sgModIff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((sm42 a u).1 x) 0 = 0
    rw [smEqErase]
    simp [hx, hu, Finsupp.erase_ne (Ne.symm ha)]
  · intro hw
    refine ⟨(sm42 a (-u)).1 w, ?_, ?_⟩
    · rw [smEqErase]
      simp [hw, hu, Finsupp.erase_ne (Ne.symm ha)]
    · change (sm42 a u).1 ((sm42 a (-u)).1 w) = w
      rw [smEqErase, smEqErase]
      simp

variable [Fact p.Prime] {W : ResGG p} [W.IsDense] {D : DigMod W}

theorem lamEqAdd (S : PrSys D) {γ : ℝ → ℝ≥0} (hγ : WinWt p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {u : VecPow p m}
    (hu : SgRk u) :
    S.wittLow γ lam ι (eval2 u) = S.G γ (m + 1) (m + 1) (isHomE ι u) := by
  rw [show eval2 u = isHomMap u (m + 1) from (addEqSpan u).symm, S.lamEqVec (smSingleton _ _), S.wittEqAdd hγ hu le_rfl]

end LamZModCond

open LamZModCond in
/-- 分情况证明条件 LamZModCond。 -/
theorem moveComapBound : LamZModCond := by
  intro namesEmbedding move comapBdL dataAux_13 hz _ p _ _ W _ D S U lam m hU hI ok R ι A _ _ i l c hc
  set v : VecPow p m := ∑ k, c k • bVec (i k) with hValPoly
  set v' : VecPow p m := ∑ k, c k • bVec (matA57 A k) with submodSubfieldMatrix_2
  have hvAux : v (i l) = 1 := by rw [hValPoly, sumEq_190, hc]
  have hv' : v' (matA57 A l) = 1 := by rw [submodSubfieldMatrix_2, sumEq_190, hc]
  have extend_apply : ∀ k, Function.extend (matA57 A) (fun k => ι (i k)) id (matA57 A k) =
      ι (i k) :=
    fun k => (matA57 A).injective.extend_apply _ _ k
  have inj : Set.InjOn (fun n : MAI => (n.1, Function.extend (matA57 A) (fun k => ι (i k)) id n.2))
      ↑(Finset.univ.image fun k => ResGeo.coordIdx (p ^ (m + 1)) (matA57 A k)) := by
    intro n hn n' hn' e
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hn hn'
    obtain ⟨k, rfl⟩ := hn
    obtain ⟨k', rfl⟩ := hn'
    have e2 := congrArg Prod.snd e
    simp only [ResGeo.coordIdx, extend_apply] at e2
    rw [i.injective (ι.injective e2)]
  obtain ⟨σ, T, hσ1, hyyAux, cardAux_130⟩ := RenamingMemIm.nId7 _ _ inj fun _ _ => rfl
  have hMatrixEqPow : ∀ k, σ (ResGeo.coordIdx (p ^ (m + 1)) (matA57 A k)) =
      ResGeo.coordIdx (p ^ (m + 1)) (ι (i k)) := fun k => by
    rw [hyyAux _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    exact Prod.ext rfl (extend_apply k)
  obtain ⟨h₀, hEval4, happ, homMove⟩ := renamingEqBd σ
    (fun n => show (σ n).1 + 2 = n.1 + 2 by rw [hσ1]) T cardAux_130
  let h : ResGeo.MixRen := ⟨h₀, ⟨T, hEval4⟩⟩
  have hvar : ∀ k, ResGeo.moveVar h (isHomE (Function.Embedding.refl ℕ) (bVec (matA57 A k) : VecPow p m)) =
      isHomE ι (bVec (i k)) := by
    intro k
    funext ω
    simp only [isHomE, bVec, ResGeo.finsuppEqCoord, ResGeo.moveVar, Function.comp_apply, ResGeo.coordVar,
      Function.Embedding.refl_apply]
    rw [← hMatrixEqPow k, ← happ (h₀.symm ω)]
    simp
  have hform : ResGeo.moveVar h (isHomE (Function.Embedding.refl ℕ) v') = isHomE ι v := by
    rw [submodSubfieldMatrix_2, hValPoly, sumEq_231, sumEq_231]
    funext ω
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hvar k]
    rfl
  set g : stabPow p m := sm42 (matA57 A l) v'
  have hg0 : g.1 (bVec 0) = bVec 0 := submodEqSubmodSubfield v' (matrixNeZero_5 l).symm
  have hg1 : valStrictBd g (hyp 1 0) = hyp 1 0 :=
      submodMemMapEq (matrixNeZero_5 l) (by rw [submodSubfieldMatrix_2]; exact sumEqZero_3 c)
  have hZImpl : ∀ k, ResGeo.moveVar h (isHomE (Function.Embedding.refl ℕ) (g.1 (bVec (matA57 A k)))) =
      Function.update (fun k => isHomE ι (bVec (i k) : VecPow p m)) l (isHomE ι v) k := by
    intro k
    by_cases hk : k = l
    · subst hk
      rw [uEq_15 hv', Function.update_self, hform]
    · rw [submodEqSubmodSubfield v' ((matA57 A).injective.ne hk), Function.update_of_ne hk, hvar k]
  have hZu : ResGeo.LocU (fun ω α => Function.update (fun k => isHomE ι (bVec (i k) : VecPow p m)) l
      (isHomE ι v) α ω) := by
    have := (ResGeo.RenamingSubset.coordGtLocGt (Function.Embedding.refl ℕ) g (matA57 A)).locA h
    convert this using 1
    funext ω α
    rw [← hZImpl α]
    rfl
  refine ⟨factorialMatrixMatrix R h g (matA57 A l), ⟨comapBdL p W D S U lam m hU hI ok R _ h g l hZu hg0 hg1 hZImpl,
    dataAux_13 namesEmbedding move p W D S U lam m hU hI ok R _ h g l hZu hg0 hg1 hZImpl⟩, ?_, ?_⟩
  · change h • isHomA R.hφ (R.X.a g • (R.X.nlA (matA57 A l)).up) = _
    rw [SFModules.aevalId2L, R.X.zModSubfldEq g (.inl (Submodule.fg_span_singleton _)), eval2, span21,
        Set.image_singleton,
      uEq_15 hv', R.val _ (.inl (Submodule.fg_span_singleton _)),
          lamEqAdd S ok.pf lam _ (isUnitOneLike hv'),
      lamEqAdd S ok.pf lam _ (isUnitOneLike hvAux),
          (S.eqvReflMat ok.pf le_rfl).eqv h _ (lowDepends (isUnitOneLike hv')), hform]
  · change h • isHomA R.hφ (R.X.a g • (R.X.nlA (matA57 A l)).degEv) = _
    have hneg : h • ResGeo.negFil W {elimBind p m (Function.Embedding.refl ℕ) (matA57 A l)} =
        ResGeo.negFil W {elimBind p m ι (i l)} := by
      have e := ResGeo.InrD.subBackEq (W := W)
          (B := ⟨h, {elimBind p m (Function.Embedding.refl ℕ) (matA57 A l)}⟩)
        (B' := ResGeo.InrD.cardLeMul {elimBind p m ι (i l)}) (by
          show SampPart.move h₀ (outsidePartL _) = SampPart.move (1 : Equiv.Perm MSS) (outsidePartL _)
          rw [(homMove _).2, Finset.image_singleton, SampPart.tag3]
          exact congrArg (fun n => outsidePartL ({n} : Finset MAI)) (hMatrixEqPow l))
      simpa [ResGeo.InrD.exAlgClos, ResGeo.InrD.cardLeMul] using e
    rw [SFModules.smBdEq, R.X.zModSubfldEq g (.inr (filterNeTop 1 _)), submodMemMapEq_2,
        R.val _ (.inr (filterNeTop 1 _)),
      (hz p W D S U lam m (Function.Embedding.refl ℕ) (matA57 A l) hU hI ok).1,
      (hz p W D S U lam m ι (i l) hU hI ok).1, ResGeo.isoWithEq, smul_comm h lam,
      (S.lam15 ok.pf lam (m + 1)).eqv h _ (lowDepends smSF7), hvar l, hneg]

end Arithmetic.AllDegreesForm.ModuleRealization

end

end
end

/- P.M78430 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def existsPresheafStalk (v : IsUnitRealZMODCondCarrier p) : ℕ →₀ PFC p := v.mapRange WittVector.constantCoeff (map_zero _)

private def mvPolyVal (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* PFC p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (PFC p)

private def subfieldAux_79 (g : stabPow p m) : (ℕ →₀ PFC p) →ₗ[PFC p] (ℕ →₀ PFC p) :=
  Finsupp.linearCombination (PFC p) fun l => (g.1 (bVec l)).mapRange (mvPolyVal p m) (map_zero _)

private theorem subfieldEq_9 (x : ZMod (p ^ (m + 1))) : mvPolyVal p m x = (x.val : PFC p) := by
  rw [mvPolyVal, ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem subfieldEqMapRange (g : stabPow p m) (a : VecPow p m) :
    subfieldAux_79 g (a.mapRange (mvPolyVal p m) (map_zero _)) =
        (g.1 a).mapRange (mvPolyVal p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.mapRange_add (map_add _), map_add, hx, hy, map_add,
        Finsupp.mapRange_add (map_add _)]
  | single l c =>
    rw [Finsupp.mapRange_single, subfieldAux_79, Finsupp.linearCombination_single]
    have : (Finsupp.single l c : VecPow p m) = c • bVec l := by simp
    rw [this, map_smul]
    ext k
    simp [map_mul]

private theorem subfieldEqX (g : stabPow p m) (x : ℕ →₀ PFC p) :
    subfieldAux_79 g⁻¹ (subfieldAux_79 g x) = x := by
  have : (subfieldAux_79 g⁻¹).comp (subfieldAux_79 g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l c => ?_
    have e : subfieldAux_79 g (Finsupp.single l c) =
        c • (g.1 (bVec l)).mapRange (mvPolyVal p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, LinearMap.id_apply, e, map_smul, subfieldEqMapRange]
    have : (g⁻¹).1 (g.1 (bVec l)) = bVec l := by
      rw [← mul_apply_eq_comp, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    rw [this]
    ext k
    simp [Finsupp.single_apply]
  exact congrArg (fun f : (ℕ →₀ PFC p) →ₗ[PFC p] (ℕ →₀ PFC p) => f x) this

private theorem reduceEq_2 (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) : existsPresheafStalk (sumMvPoly g v) =
    subfieldAux_79 g (existsPresheafStalk v) := by
  unfold existsPresheafStalk
  rw [subfieldAux_79, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intros; simp),
    sumMvPoly]
  ext k
  simp only [Finsupp.mapRange_apply, Finsupp.sum_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun l _ => ?_
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mvPolyAux_30,
      Finsupp.mapRange_apply,
    Finsupp.mapRange_apply, map_mul, map_natCast, subfieldEq_9]

private theorem iffWittVectorConstantCoeff (v : IsUnitRealZMODCondCarrier p) : v.IsUnitRealZMODCondCond ↔ existsPresheafStalk v ≠ 0 := by
  constructor
  · rintro ⟨l, hl⟩ h
    have := (hl.map (WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* PFC p)).ne_zero
    exact this (by simpa [existsPresheafStalk] using DFunLike.congr_fun h l)
  · intro h
    obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 h
    exact ⟨l, WittVector.isUnit_of_coeff_zero_ne_zero _ (by simpa [existsPresheafStalk] using hl)⟩

private theorem dFunLikeCongrFun (g : stabPow p m) {v : IsUnitRealZMODCondCarrier p} (hvAux : v.IsUnitRealZMODCondCond) :
    (sumMvPoly g v).IsUnitRealZMODCondCond := by
  rw [iffWittVectorConstantCoeff] at hvAux ⊢
  intro h
  rw [reduceEq_2] at h
  exact hvAux (by rw [← subfieldEqX g (existsPresheafStalk v), h, map_zero])

private theorem matrixNeZero_5 {A : Type} [Fintype A] (k : A) : matA57 A k ≠ 0 := Nat.succ_ne_zero _

private theorem finsuppFinsetSumApplyEq {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) (k : A) :
    finsuppSingle_7 r (matA57 A k) = r k := by
  classical
  simp [finsuppSingle_7, Finsupp.finsetSum_apply, Finsupp.single_apply, (matA57 A).injective.eq_iff]

private theorem valueEqZero_178 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) {l : ℕ}
    (hl : ∀ k, matA57 A k ≠ l) :
    finsuppSingle_7 r l = 0 := by
  classical
  simp [finsuppSingle_7, Finsupp.finsetSum_apply, hl]

private theorem coeffNeZero_3 {A σ : Type} [Fintype A] {w : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hw : IsFrame w) (α : σ) :
    (finsuppSingle_7 (w α)).IsUnitRealZMODCondCond := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (hw.ne_zero α)
  exact ⟨matA57 A k, by rw [finsuppFinsetSumApplyEq]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hk⟩

private theorem powDvdZMod_2 (n : ℤ) :
    (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣ (((n : ZMod (p ^ (m + 1))).val : ℕ) : WittVectorSubfieldCarrier p) - (n : WittVectorSubfieldCarrier p) := by
  have e : (((n : ZMod (p ^ (m + 1))).val : ℕ) : WittVectorSubfieldCarrier p) =
      (((n : ZMod (p ^ (m + 1))).val : ℤ) : WittVectorSubfieldCarrier p) := by
    norm_cast
  refine ⟨-((n / ((p ^ (m + 1) : ℕ) : ℤ) : ℤ) : WittVectorSubfieldCarrier p), ?_⟩
  rw [e, ZMod.val_intCast, Int.emod_def]
  push_cast
  ring

omit [Fact p.Prime] in
private theorem submodSubfieldEq_7 {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (β : A) :
    (∑ γ, c γ • (bVec (matA57 A γ) : VecPow p m)) (matA57 A β) = c β := by
  classical
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, (matA57 A).injective.eq_iff]

omit [Fact p.Prime] in
private theorem submodSubfieldEqZero_3 {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) {l : ℕ}
    (hl : ∀ β, matA57 A β ≠ l) :
    (∑ γ, c γ • (bVec (matA57 A γ) : VecPow p m)) l = 0 := by
  classical
  simp [Finsupp.finsetSum_apply, hl]

private theorem finsuppSingleEqMvPoly (g : stabPow p m) {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) :
    sumMvPoly g (finsuppSingle_7 r) = ∑ k, r k • mvPolyAux_30 (g.1 (bVec (matA57 A k))) := by
  rw [sumMvPoly, finsuppSingle_7, ← Finsupp.sum_finsetSum_index (h := fun l x => x • mvPolyAux_30 (g.1 (bVec l)))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  exact Finset.sum_congr rfl fun k _ => Finsupp.sum_single_index (zero_smul _ _)

section PhaseMapZeroEvenPhaseData
variable {A A' σ : Type} [Fintype A] [Fintype A'] (g : stabPow p m) (L : Matrix A A' ℤ)
  (hg : ∀ k, g.1 (bVec (matA57 A k)) = ∑ β,
      (L k β : ZMod (p ^ (m + 1))) • (bVec (matA57 A' β) : VecPow p m))
include hg

private theorem finsuppSingleEqZero (r : A → WittVectorSubfieldCarrier p) {l : ℕ} (hl : ∀ β, matA57 A' β ≠ l) :
    sumMvPoly g (finsuppSingle_7 r) l = 0 := by
  rw [finsuppSingleEqMvPoly, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finsupp.smul_apply, mvPolyAux_30, Finsupp.mapRange_apply, hg, submodSubfieldEqZero_3 _ hl]
  simp

private theorem finsuppSingleRealZMODCond (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α : σ) :
    (sumMvPoly g (finsuppSingle_7 (w α))).RealZMODCond (m + 1) (finsuppSingle_7 ((w * L.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) α)) := by
  intro l
  by_cases hl : ∃ β, matA57 A' β = l
  · obtain ⟨β, rfl⟩ := hl
    rw [finsuppFinsetSumApplyEq, Matrix.mul_apply, finsuppSingleEqMvPoly, Finsupp.finsetSum_apply,
        ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, mvPolyAux_30, Finsupp.mapRange_apply, hg, submodSubfieldEq_7,
        Matrix.map_apply, ← mul_sub]
    exact Dvd.dvd.mul_left (powDvdZMod_2 _) _
  · simp only [not_exists] at hl
    rw [finsuppSingleEqZero g L hg _ hl, valueEqZero_178 _ hl, sub_zero]
    exact dvd_zero _
end PhaseMapZeroEvenPhaseData

/-- 用反证法证明条件 LamSubmodCond_8。 -/
theorem specMove : LamSubmodCond_8 := by
  intro spec move names p _ _ W _ D S U lam m hU hI ok R A A' σ _ _ _ _ _ Z L w a hZImpl hLogDerivIdealSheafIterateLePow hw
  obtain ⟨g, g0A, smAux71, hg⟩ := names p m Z L hZImpl hLogDerivIdealSheafIterateLePow
  have image : ∀ k, moveVar (act4 m Z) (isHomE (Function.Embedding.refl ℕ) (g.1 (bVec (matA57 A k)))) =
      fun ω => ∑ β, (L k β : ZMod (p ^ (m + 1))) * Z β ω := by
    intro k
    rw [hg k, isHomE, ResGeo.SuppIsDns.fromBlocks3]
    funext ω
    simp only [moveVar, Function.comp_apply, ResGeo.degNeEval]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← spec p m Z hZImpl β]
    rfl
  unfold actSpan
  rw [ResGeo.span2, ResGeo.span2]
  refine congrArg _ (funext fun α => ?_)
  rw [ResGeo.span2, ResGeo.span2]
  refine congrArg _ (funext fun j => ?_)
  rw [smul_comm _ (a (α, j)), smul_comm _ (a (α, j))]
  congr 1
  have hv0Aux : finsuppSingle_7 (w α) 0 = 0 := valueEqZero_178 _ matrixNeZero_5
  have hvU := coeffNeZero_3 hw α
  have hj : (j : ℕ) + 1 ≤ m + 1 := by omega
  have compat : ∀ l, finsuppSingle_7 (w α) l ≠ 0 →
      moveVar (act4 m fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω)
              (isHomE (Function.Embedding.refl ℕ) (bVec l : VecPow p m)) =
        moveVar (act4 m Z) (isHomE (Function.Embedding.refl ℕ) (g.1 (bVec l))) := by
    intro l hl
    obtain ⟨k, rfl⟩ : ∃ k, matA57 A k = l := by
      by_contra hn
      exact hl (valueEqZero_178 _ fun k hk => hn ⟨k, hk⟩)
    rw [spec p m _ hLogDerivIdealSheafIterateLePow k, image k]
  rw [move p W D S U lam m hU hI ok R (act4 m Z) _ g (finsuppSingle_7 (w α)) _ hv0Aux hvU hj g0A smAux71 compat,
    R.Λ.congr _ _ _ (finsuppSingleEqZero g L hg _ matrixNeZero_5) (valueEqZero_178 _ matrixNeZero_5)
      (dFunLikeCongrFun g hvU) hj (finsuppSingleRealZMODCond g L hg w α)]

end Arithmetic.AllDegreesForm.ModuleRealization
end
end

/- P.M11907 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

namespace LamSubmodCond_4

section Lattice
variable {L : Type} [CRL L]

theorem lineEqAux (e : sg17 L) (t : ℝ≥0) (x : L2F L) : e • (t • x) = t • (e • x) :=
  L2F.lipschitzOneEq _ _ _ t x

theorem valueEqZero_396 (e : sg17 L) : e • (0 : L2F L) = 0 :=
  L2F.valEqZero47 _ _ _

theorem spanEq_96 (e : sg17 L) {σ : Type} (s : Finset σ) (x : σ → L2F L) :
    e • ResGeo.boxSum s x = ResGeo.boxSum s fun α => e • x α := by
  simp only [ResGeo.boxSum]
  induction s.toList with
  | nil => exact valueEqZero_396 e
  | cons b l ih => simp only [List.map_cons, List.foldr_cons]; rw [sg17.boxE, ih]

theorem eqOrNeNNReal {x y : L2F L} {c : ℝ} (h : SuccH x y c) (t : ℝ≥0) :
    SuccH (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [L2F.arLeftMat, L2F.arLeftMat, L2F.evalIffEqConst, L2F.evalIffEqConst, NNReal.coe_zero, zero_mul]
    exact SuccH.reflA _ le_rfl
  · have key : ∀ a : ℝ, (a - t * c) / t = a / t - c := fun a => by
      have : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht
      field_simp
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rw [L2F.stepBd ht, L2F.stepBd ht, key]
      exact h.1 _
    · rw [L2F.stepBd ht, L2F.stepBd ht, key]
      exact h.2 _

theorem spanUniv16 {σ : Type} (s : Finset σ) {x y : σ → L2F L} {c : ℝ}
    (h : ∀ α, SuccH (x α) (y α) c) :
    SuccH (ResGeo.boxSum s x) (ResGeo.boxSum s y) (s.card * c) := by
  have lists : ∀ l : List σ, SuccH ((l.map x).foldr (APF.RMA.box · ·) 0) ((l.map y).foldr (APF.RMA.box · ·) 0)
      (l.length * c) := by
    intro l
    induction l with
    | nil => simpa using SuccH.reflA (0 : L2F L) le_rfl
    | cons b l ih =>
      simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
      exact ((h b).box ih).mono (le_of_eq (by ring))
  simpa [ResGeo.boxSum, Finset.length_toList] using lists s.toList
end Lattice

section NameKind
variable {p : ℕ} [Fact p.Prime] {A : Type} [Fintype A]

theorem sumEq_66 (r : A → WittVectorSubfieldCarrier p) (n : ℕ) : finsuppSingle_7 r n = ∑ k, if matA57 A k =
    n then r k else 0 := by
  unfold finsuppSingle_7
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]

theorem finsuppFinsetSumApplyEq (r : A → WittVectorSubfieldCarrier p) (k : A) : finsuppSingle_7 r (matA57 A k) = r k := by
  rw [sumEq_66, Finset.sum_eq_single k (fun k' _ hk' => by simp [(matA57 A).injective.ne hk'])
    (fun hk => absurd (Finset.mem_univ k) hk)]
  simp

theorem valueEqZero_178 (r : A → WittVectorSubfieldCarrier p) {n : ℕ} (hn : ∀ k, matA57 A k ≠ n) : finsuppSingle_7 r n = 0 := by
  rw [sumEq_66]
  simp [hn]

theorem matrixNeZero_5 (k : A) : matA57 A k ≠ 0 := by
  simp [matA57]

theorem updateEq_13 [DecidableEq A] {σ : Type} (l : A) (t : (PFC p)ˣ)
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α : σ) :
    finsuppSingle_7 (matrixAux_90 l t w α) = (finsuppSingle_7 (w α)).update (matA57 A l)
      (WittVector.teichmuller p (t : PFC p) * finsuppSingle_7 (w α) (matA57 A l)) := by
  ext n
  rw [Finsupp.update_apply]
  by_cases hn : ∃ k, matA57 A k = n
  · obtain ⟨k, rfl⟩ := hn
    simp only [finsuppFinsetSumApplyEq, (matA57 A).injective.eq_iff]
    by_cases hk : k = l
    · subst hk
      simp [matrixAux_90]
    · simp [matrixAux_90, hk]
  · push Not at hn
    rw [valueEqZero_178 _ hn, valueEqZero_178 _ hn, ite_eq_right_iff.2 fun e => absurd e.symm (hn l)]

theorem coeffLinearIndependent {σ : Type} {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : IsFrame w) (α : σ) :
    (finsuppSingle_7 (w α)).IsUnitRealZMODCondCond := by
  have ne : (fun l => (w α l).coeff 0) ≠ 0 := LinearIndependent.ne_zero α hw
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ne
  exact ⟨matA57 A l, by rw [finsuppFinsetSumApplyEq]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

omit [Fintype A] in
/-- 分情况证明 IsFrame (matrixAux_90 l t w)。 -/
theorem subfieldToFun [NeZero p] {σ : Type} [DecidableEq A] (l : A) (t : (PFC p)ˣ)
    {w : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hw : IsFrame w) : IsFrame (matrixAux_90 l t w) := by
  let f : (A → PFC p) →ₗ[PFC p] (A → PFC p) :=
    { toFun := fun v k => if k = l then (t : PFC p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have algMap6 := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using algMap6
    · simpa [f, hk] using algMap6
  have mvPIffEval : (fun α k => (matrixAux_90 l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, matrixAux_90, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, matrixAux_90, hk]
  unfold IsFrame
  rw [mvPIffEval]
  exact hw.map' f ker
end NameKind

end LamSubmodCond_4

open LamSubmodCond_4 in
/-- 分情况证明条件 LamSubmodCond_4。 -/
theorem moveLam : LamSubmodCond_4 := by
  intro dataAux_12 move p _ _ W _ D S U lam m hU hI ok R A _ _ Z h g l hZImpl hg0 hgh hCenterEqTop σ _ w a t hw
  set H := act4 m Z with hP3
  have hH := dataAux_12 p m Z hZImpl
  let B : Matrix σ A (WittVectorSubfieldCarrier p) → R.Ω.F := fun u => ResGeo.boxSum Finset.univ fun α =>
    ResGeo.boxSum Finset.univ fun j : Fin (m + 1) =>
        a (α, j) • R.Λ.line (finsuppSingle_7 (u α)) ((j : ℕ) + 1)
  have hj : ∀ j : Fin (m + 1), (j : ℕ) + 1 ≤ m + 1 := fun j => by omega
  have hv0Aux : ∀ r : A → WittVectorSubfieldCarrier p, finsuppSingle_7 r 0 = 0 := fun r => valueEqZero_178 r fun k => matrixNeZero_5 k
  have term : ∀ u : Matrix σ A (WittVectorSubfieldCarrier p), IsFrame u → ∀ α (j : Fin (m + 1)),
      H • isHomA R.hφ (R.Λ.line (finsuppSingle_7 (u α)) ((j : ℕ) + 1)) =
        h • isHomA R.hφ (R.X.a g • R.Λ.line (finsuppSingle_7 (u α)) ((j : ℕ) + 1)) := by
    intro u hu α j
    rw [R.Λ.hSubmodSubfieldEq g _ _ (hv0Aux _) (coeffLinearIndependent hu α) (hj j) hg0 hgh]
    refine move p W D S U lam m hU hI ok R h H g _ _ (hv0Aux _) (coeffLinearIndependent hu α)
        (hj j) hg0 hgh ?_
    intro n hn
    by_cases hk : ∃ k, matA57 A k = n
    · obtain ⟨k, rfl⟩ := hk
      rw [hH k, hCenterEqTop k]
    · push Not at hk
      exact absurd (valueEqZero_178 _ hk) hn
  have expand : ∀ u : Matrix σ A (WittVectorSubfieldCarrier p), IsFrame u →
      actSpan R Z u a = isHomA (R.hφ.comp (W.rank_act h)) (R.X.a g • B u) := by
    intro u hu
    show H • _ = h • isHomA R.hφ (R.X.a g • B u)
    simp only [B, spanEq_96, lineEqAux]
    show isHomA (W.rank_act H) _ = isHomA (W.rank_act h) (isHomA R.hφ _)
    simp only [ResGeo.span16, FMS.cone2]
    refine congrArg _ (funext fun α => congrArg _ (funext fun j => congrArg _ ?_))
    exact term u hu α j
  have pull : ∀ (TrdegOverCondition : ℕ) (s : (PFC p)ˣ) (Y : R.Ω.F),
      sgSub ((factorialMatrixMatrix R h g (matA57 A l)).tor p TrdegOverCondition s) • isHomA (R.hφ.comp (W.rank_act h))
          (R.X.a g • Y) =
        isHomA (R.hφ.comp (W.rank_act h)) (R.X.a g •
            (sgSub ((R.X.nlA (matA57 A l)).tor p TrdegOverCondition s) • Y)) := by
    intro TrdegOverCondition s Y
    have maxE : factorialMatrixMatrix R h g (matA57 A l) =
        MatMod.map (R.hφ.comp (W.rank_act h)) (R.X.sf8 g (R.X.nlA (matA57 A l))) := rfl
    rw [maxE, ← MatMod.unitsEqTor _ (R.hφ.comp (W.rank_act h)), ← isHomEqSgSub, smul_smul, ← R.X.torEqSF,
        mul_smul]
  have line : ∀ i : σ × Fin (m + 1), AtTopCond_2 p
      (fun TrdegOverCondition => sgSub ((R.X.nlA (matA57 A l)).tor p TrdegOverCondition (adjoinRoot TrdegOverCondition t)) •
        R.Λ.line (finsuppSingle_7 (w i.1)) ((i.2 : ℕ) + 1))
      (R.Λ.line (finsuppSingle_7 (matrixAux_90 l t w i.1)) ((i.2 : ℕ) + 1)) := by
    intro i
    rw [updateEq_13]
    exact R.Λ.hJLeAdd _ t _ _ (matrixNeZero_5 l) (hv0Aux _) (coeffLinearIndependent hw i.1) (hj i.2)
  choose c hc using line
  set C : ℝ := ∑ i, |c i| with hC
  set mat19 : ℝ := ∑ i, (a i : ℝ) with isCoprimeAlgebraMap_2
  have hC0Aux : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hci : ∀ i, c i ≤ C := fun i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i))
  have hai : ∀ i, (a i : ℝ) ≤ mat19 := fun i =>
    Finset.single_le_sum (f := fun i => (a i : ℝ)) (fun i _ => (a i).2) (Finset.mem_univ i)
  refine ⟨(Finset.univ : Finset σ).card *
      ((Finset.univ : Finset (Fin (m + 1))).card * (mat19 * C)), ?_⟩
  filter_upwards [eventually_all.2 hc] with TrdegOverCondition hD
  have hpD : (0 : ℝ) < (p : ℝ) ^ TrdegOverCondition := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have hCD : 0 ≤ C / (p : ℝ) ^ TrdegOverCondition := div_nonneg hC0Aux hpD.le
  rw [expand w hw, expand _ (subfieldToFun l t hw), pull]
  refine (isHomIff _).2 (SuccH.smul _ ?_)
  simp only [B, spanEq_96, lineEqAux]
  have inner : ∀ α, SuccH
      (ResGeo.boxSum Finset.univ fun j : Fin (m + 1) => a (α, j) •
        (sgSub ((R.X.nlA (matA57 A l)).tor p TrdegOverCondition (adjoinRoot TrdegOverCondition t)) • R.Λ.line (finsuppSingle_7 (w α))
            ((j : ℕ) + 1)))
      (ResGeo.boxSum Finset.univ fun j : Fin (m + 1) => a (α, j) •
        R.Λ.line (finsuppSingle_7 (matrixAux_90 l t w α)) ((j : ℕ) + 1))
      ((Finset.univ : Finset (Fin (m + 1))).card * (mat19 * (C / (p : ℝ) ^ TrdegOverCondition))) := by
    intro α
    refine spanUniv16 _ fun j => ?_
    refine (eqOrNeNNReal ((hD (α, j)).mono (div_le_div_of_nonneg_right (hci _) hpD.le)) _).mono ?_
    exact mul_le_mul_of_nonneg_right (hai _) hCD
  refine (spanUniv16 _ inner).mono (le_of_eq ?_)
  ring

end Arithmetic.AllDegreesForm.ModuleRealization
end
end

/- P.M33169 -/
section
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec)

namespace ArithAllDegreesFormCond_15
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem powDvdSub_2 {N : ℕ} {x : ZMod (p ^ (m + 1))} (h : (N : ZMod (p ^ (m + 1))) = x) :
    (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣ (x.val : WittVectorSubfieldCarrier p) - N := by
  have e : x.val ≡ N [MOD p ^ (m + 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, h]
  have d := map_dvd (Int.castRingHom (WittVectorSubfieldCarrier p)) e.symm.dvd
  simpa using d

theorem zDivisibility (z : WittVectorSubfieldCarrier p) (h : z.coeff 0 = 0) : (p : WittVectorSubfieldCarrier p) ∣ z := by
  by_cases hz : z = 0
  · exact hz ▸ dvd_zero _
  obtain ⟨n, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
  cases n with
  | zero => exact absurd (by simpa using h) hb
  | succ n => exact ⟨(p : WittVectorSubfieldCarrier p) ^ n * b, by ring⟩

theorem expBd5 (x : WittVectorSubfieldCarrier p) (n : ℕ) : ∃ L : List (ℕ × PFC p),
    (p : WittVectorSubfieldCarrier p) ^ n ∣ x - (L.map fun d =>
        (p : WittVectorSubfieldCarrier p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨L, z, hz⟩ := ih
    obtain ⟨y, hy⟩ := zDivisibility (z - WittVector.teichmuller p (z.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
          WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    refine ⟨L ++ [(n, z.coeff 0)], y, ?_⟩
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    linear_combination hz + (p : WittVectorSubfieldCarrier p) ^ n * hy

theorem realZMODCond_4 (v : IsUnitRealZMODCondCarrier p) : v.RealZMODCond (m + 1) v := fun l => by simp

theorem realZMODCond {v v' : IsUnitRealZMODCondCarrier p} (h : v.RealZMODCond (m + 1) v') : v'.RealZMODCond (m + 1) v := fun l => by
  rw [← neg_sub]
  exact dvd_neg.2 (h l)

theorem realZMODCondV {v v' v'' : IsUnitRealZMODCondCarrier p} (h : v.RealZMODCond (m + 1) v') (h' : v'.RealZMODCond (m + 1) v'') :
    v.RealZMODCond (m + 1) v'' := fun l => by
  rw [← sub_add_sub_cancel _ (v' l)]
  exact dvd_add (h l) (h' l)

theorem realZMODCond_6 {v v' w w' : IsUnitRealZMODCondCarrier p} (h : v.RealZMODCond (m + 1) v') (h' : w.RealZMODCond (m + 1) w') :
    (v + w).RealZMODCond (m + 1) (v' + w') := fun l => by
  rw [Finsupp.add_apply, Finsupp.add_apply, add_sub_add_comm]
  exact dvd_add (h l) (h' l)

theorem realZMODCond_3 (c : WittVectorSubfieldCarrier p) {v v' : IsUnitRealZMODCondCarrier p} (h : v.RealZMODCond (m + 1) v') :
    (c • v).RealZMODCond (m + 1) (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (h l) c

theorem mvPolyEq_54 (a : VecPow p m) (l : ℕ) : mvPolyAux_30 a l = ((a l).val : WittVectorSubfieldCarrier p) := rfl

theorem submodSubfieldEqZero : wittVectorTeichmuller ([] : List (VecPow p m × PFC p)) = 0 := rfl

theorem wittVectorEq_50 (x : VecPow p m × PFC p) (u : List (VecPow p m × PFC p)) :
    wittVectorTeichmuller (x :: u) = WittVector.teichmuller p x.2 • mvPolyAux_30 x.1 + wittVectorTeichmuller u := by
  simp [wittVectorTeichmuller]

theorem addEq_118 (u u' : List (VecPow p m × PFC p)) : wittVectorTeichmuller (u ++ u') =
    wittVectorTeichmuller u + wittVectorTeichmuller u' := by
  simp [wittVectorTeichmuller]

def submodSubfieldSubfield_3 (l : ℕ) (L : List (ℕ × PFC p)) : List (VecPow p m × PFC p) :=
  L.map fun d => ((p : ZMod (p ^ (m + 1))) ^ d.1 • bVec l, d.2)

theorem finsuppSingle_11 (l : ℕ) (L : List (ℕ × PFC p)) : wittVectorTeichmuller (submodSubfieldSubfield_3 (m := m) l L) =
    Finsupp.single l (L.map fun d =>
      WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittVectorSubfieldCarrier p)).sum := by
  induction L with
  | nil => simp [submodSubfieldSubfield_3, submodSubfieldEqZero]
  | cons d L ih =>
    rw [submodSubfieldSubfield_3, List.map_cons, wittVectorEq_50, ← submodSubfieldSubfield_3, ih, List.map_cons, List.sum_cons,
        Finsupp.single_add]
    congr 1
    simp only [mvPolyAux_30, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem memMapMem {l : ℕ} (hl : l ≠ 0) (L : List (ℕ × PFC p)) : ∀ y ∈ submodSubfieldSubfield_3 (m := m) l L,
    y.1 0 = 0 := by
  intro y hy
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
  simp [hl]

/-- 用归纳法证明维特向量的等式。 -/
theorem powDvdWittVector (L : List (ℕ × PFC p)) : (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣
    (L.map fun d => WittVector.teichmuller p d.2 *
        (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittVectorSubfieldCarrier p)).sum -
      (L.map fun d => (p : WittVectorSubfieldCarrier p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := powDvdSub_2 (m := m) (N := p ^ d.1) (x := (p : ZMod (p ^ (m + 1))) ^ d.1)
        (by push_cast; rfl)
    push_cast at h
    have e : ∀ a b c e : WittVectorSubfieldCarrier p, a + b - (c + e) = (a - c) + (b - e) := fun _ _ _ _ => by ring
    rw [e]
    refine dvd_add ?_ ih
    have e' : WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittVectorSubfieldCarrier p) -
        (p : WittVectorSubfieldCarrier p) ^ d.1 * WittVector.teichmuller p d.2 =
        WittVector.teichmuller p d.2 * ((((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittVectorSubfieldCarrier p) - (p :
            WittVectorSubfieldCarrier p) ^ d.1) := by
      ring
    rw [e']
    exact dvd_mul_of_dvd_right h _

theorem existsSubfield_3 (l : ℕ) (x : WittVectorSubfieldCarrier p) : ∃ L : List (ℕ × PFC p),
    (wittVectorTeichmuller (submodSubfieldSubfield_3 (m := m) l L)).RealZMODCond (m + 1) (Finsupp.single l x) := by
  obtain ⟨L, hL⟩ := expBd5 x (m + 1)
  refine ⟨L, fun l' => ?_⟩
  rw [finsuppSingle_11]
  by_cases e : l' = l
  · subst e
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    have h := dvd_sub (powDvdWittVector (m := m) L) hL
    rwa [sub_sub_sub_cancel_right] at h
  · simp [Ne.symm e]

/-- 选取 u 使 (∀ y ∈ u, y.1 0 = 0)。 -/
theorem pow17 (w : IsUnitRealZMODCondCarrier p) (hw : w 0 = 0) : ∃ u : List (VecPow p m × PFC p),
    (∀ y ∈ u, y.1 0 = 0) ∧
    (wittVectorTeichmuller u).RealZMODCond (m + 1) w := by
  revert hw
  refine Finsupp.induction w (fun _ => ⟨[], by simp, by rw [submodSubfieldEqZero]; exact realZMODCond_4 _⟩) ?_
  intro l x f hl hx ih hw
  have rEqZero : f 0 = 0 ∨ l = 0 := by
    by_cases h : l = 0
    · exact .inr h
    · left
      simpa [Finsupp.single_apply, Ne.symm h] using hw
  have hAlgNeZero : l ≠ 0 := by
    rintro rfl
    apply hx
    simpa [Finsupp.notMem_support_iff.1 hl] using hw
  obtain ⟨u, hu, hc⟩ := ih (rEqZero.resolve_right hAlgNeZero)
  obtain ⟨L, hL⟩ := existsSubfield_3 (m := m) l x
  refine ⟨submodSubfieldSubfield_3 l L ++ u, fun y hy => ?_, ?_⟩
  · rcases List.mem_append.1 hy with h | h
    · exact memMapMem hAlgNeZero L y h
    · exact hu y h
  · rw [addEq_118]
    exact realZMODCond_6 hL hc

theorem addEq_318 (g : stabPow p m) (v v' : IsUnitRealZMODCondCarrier p) : sumMvPoly g (v + v') =
    sumMvPoly g v + sumMvPoly g v' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem finsuppSumSmulIndexEq (g : stabPow p m) (c : WittVectorSubfieldCarrier p) (v : IsUnitRealZMODCondCarrier p) : sumMvPoly g (c • v) =
    c • sumMvPoly g v := by
  rw [sumMvPoly, Finsupp.sum_smul_index' fun k => zero_smul (WittVectorSubfieldCarrier p) (mvPolyAux_30 (g.1 (bVec k))), sumMvPoly,
      Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]

theorem subEq_112 (g : stabPow p m) (v v' : IsUnitRealZMODCondCarrier p) : sumMvPoly g (v - v') =
    sumMvPoly g v - sumMvPoly g v' :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _

theorem sumEq_209 (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) (l : ℕ) :
    sumMvPoly g v l = v.sum fun k x => x * mvPolyAux_30 (g.1 (bVec k)) l := by
  rw [sumMvPoly, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]

theorem realZMODCond_2 (g : stabPow p m) {v v' : IsUnitRealZMODCondCarrier p} (h : v.RealZMODCond (m + 1) v') :
    (sumMvPoly g v).RealZMODCond (m + 1) (sumMvPoly g v') := fun l => by
  rw [← Finsupp.sub_apply, ← subEq_112, sumEq_209, Finsupp.sum]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (by rw [Finsupp.sub_apply]; exact h k) _

theorem mvPolyRealZMODCond (g : stabPow p m) (a : VecPow p m) :
    (sumMvPoly g (mvPolyAux_30 a)).RealZMODCond (m + 1) (mvPolyAux_30 (g.1 a)) :=
  fun l => by
    have hs : (mvPolyAux_30 a).support ⊆ a.support := Finsupp.support_mapRange
    rw [sumEq_209, Finsupp.sum_of_support_subset _ hs _ fun k _ =>
        zero_mul (mvPolyAux_30 (g.1 (bVec k)) l), mvPolyEq_54]
    simp only [mvPolyEq_54]
    have key : ((∑ k ∈ a.support, (a k).val * (g.1 (bVec k) l).val : ℕ) : ZMod (p ^ (m + 1))) =
        g.1 a l := by
      conv_rhs => rw [← Finsupp.sum_single a]
      rw [map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
      push_cast [ZMod.natCast_zmod_val]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have h := powDvdSub_2 key
    push_cast at h
    rw [← dvd_neg, neg_sub]
    exact h

theorem realZMODCondGt (g : stabPow p m) (u : List (VecPow p m × PFC p)) :
    (sumMvPoly g (wittVectorTeichmuller u)).RealZMODCond (m + 1) (wittVectorTeichmuller (u.map fun x => (g.1 x.1, x.2))) := by
  induction u with
  | nil =>
    rw [submodSubfieldEqZero, List.map_nil, submodSubfieldEqZero, sumMvPoly, Finsupp.sum_zero_index]
    exact realZMODCond_4 _
  | cons x u ih =>
    rw [wittVectorEq_50, addEq_318, finsuppSumSmulIndexEq, List.map_cons, wittVectorEq_50]
    exact realZMODCond_6 (realZMODCond_3 _ (mvPolyRealZMODCond g x.1)) ih

omit [Fact p.Prime] in
theorem valueEqZero_152 {g : stabPow p m} (hH : valStrictBd g (hyp 1 0) = hyp 1 0) {v : VecPow p m}
    (hvAux : v 0 = 0) : g.1 v 0 = 0 :=
  sgModIff.1 (hH.le (Submodule.mem_map_of_mem (sgModIff.2 hvAux)))

omit [Fact p.Prime] in
theorem withZeroMulIntEq {g : stabPow p m} (hg : g.1 (bVec 0) = bVec 0) (v : VecPow p m) : g.1 v =
    v 0 • bVec 0 + g.1 (v.erase 0) := by
  conv_lhs => rw [← Finsupp.single_add_erase 0 v]
  rw [map_add, ← Finsupp.smul_single_one, map_smul, hg]

omit [Fact p.Prime] in
theorem submodEq_93 {g : stabPow p m} (hg : g.1 (bVec 0) = bVec 0) (hH : valStrictBd g (hyp 1 0) = hyp 1 0) (u : VecPow p m) :
    g * sm42 0 u = sm42 0 (g.1 u) * g := by
  have off : ∀ v : VecPow p m, g.1 (v.erase 0) 0 = 0 :=
      fun v => valueEqZero_152 hH Finsupp.erase_same
  have zero : ∀ v : VecPow p m, g.1 v 0 = v 0 := fun v => by
    rw [withZeroMulIntEq hg v, Finsupp.add_apply, off, add_zero, Finsupp.smul_apply, smul_eq_mul]
    simp
  have erase : (g.1 u).erase 0 = g.1 (u.erase 0) := by
    rw [withZeroMulIntEq hg u, Finsupp.erase_add,
        Finsupp.erase_of_notMem_support (f := g.1 (u.erase 0)) (by simpa using off u)]
    simp
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change g.1 ((sm42 0 u).1 v) = (sm42 0 (g.1 u)).1 (g.1 v)
  rw [smEqErase, smEqErase, map_add, map_smul, zero, erase]

section Action
variable {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ) {g : stabPow p m}

theorem gamEq_23 (hg : g.1 (bVec 0) = bVec 0) (hH : valStrictBd g (hyp 1 0) = hyp 1 0) (u : VecPow p m) (D : ℕ)
    (t : PFC p) :
    X.a g * X.gam 0 u D t = X.gam 0 (g.1 u) D t * X.a g := by
  have fix : X.sf8 g (X.nlA 0) = X.nlA 0 := by
    rw [← X.mvP33, X.sfEqMvP2 hH (u := 0) (by simpa using hg) 0]
    simp
  have comm : ∀ s : (PFC p)ˣ, X.a g * sgSub ((X.nlA 0).tor p D s) =
      sgSub ((X.nlA 0).tor p D s) * X.a g :=
    fun s => by rw [X.torEqSF, fix]
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨s, rfl⟩
  · rw [X.gamEqOne, X.gamEqOne, mul_one, one_mul]
  · simp only [SFModules.gam, s.ne_zero, dite_false, Units.mk0_val]
    rw [← map_inv]
    simp only [mul_assoc]
    rw [← mul_assoc (X.a g), comm, mul_assoc, ← mul_assoc (X.a g) (X.a (sm42 0 u)), ← map_mul,
        submodEq_93 hg hH,
      map_mul, mul_assoc, comm]

theorem mulEq_372 (hg : g.1 (bVec 0) = bVec 0) (hH : valStrictBd g (hyp 1 0) = hyp 1 0) (u : List (VecPow p m × PFC p))
    (D : ℕ) :
    X.a g * X.subA6 D u = X.subA6 D (u.map fun x => (g.1 x.1, x.2)) * X.a g := by
  induction u with
  | nil => simp [SFModules.subA6]
  | cons x u ih =>
    simp only [SFModules.subA6, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, gamEq_23 X hg hH, mul_assoc, ih, mul_assoc]

theorem mulSmulMulEqGt (hg : g.1 (bVec 0) = bVec 0) (hH : valStrictBd g (hyp 1 0) = hyp 1 0) (u : List (VecPow p m × PFC p))
    (D : ℕ) :
    X.a g • X.rkEqSm D u = X.rkEqSm D (u.map fun x => (g.1 x.1, x.2)) := by
  rw [SFModules.rkEqSm, SFModules.rkEqSm, ← mul_smul, mulEq_372 X hg hH, mul_smul,
      X.zModSubfldEq g (.inl (Submodule.fg_span_singleton _))]
  congr 2
  rw [valStrictBd, Submodule.map_span, Set.image_singleton]
  simp [hg]

end Action

def submodSubfieldSubfield_5 (a : ℕ) (t : PFC p) (u : List (VecPow p m × PFC p)) : List (VecPow p m × PFC p) :=
  u.flatMap fun x => [(x.1 - x.1 a • bVec a, x.2), (x.1 a • bVec a, t * x.2)]

theorem valueEqZero_391 {a : ℕ} (ha : a ≠ 0) (t : PFC p) {u : List (VecPow p m × PFC p)}
    (hu : ∀ x ∈ u, x.1 0 = 0) :
    ∀ x ∈ submodSubfieldSubfield_5 a t u, x.1 0 = 0 := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [hu y hy, Ne.symm ha]

theorem wittVectorEq_65 (a : ℕ) (t : PFC p) (u : List (VecPow p m × PFC p)) (l : ℕ) :
    wittVectorTeichmuller (submodSubfieldSubfield_5 a t u) l = if l =
        a then WittVector.teichmuller p t * wittVectorTeichmuller u l else wittVectorTeichmuller u l := by
  induction u with
  | nil => simp [submodSubfieldSubfield_5, submodSubfieldEqZero]
  | cons x u ih =>
    rw [submodSubfieldSubfield_5, List.flatMap_cons, ← submodSubfieldSubfield_5, addEq_118, wittVectorEq_50, wittVectorEq_50,
        submodSubfieldEqZero,
      wittVectorEq_50]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, mvPolyEq_54, ih, map_mul,
        (add_zero)]
    by_cases e : l = a
    · subst e
      simp only [↓reduceIte, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      simp
      ring
    · simp [e]

theorem realZMODCondUpdate {a : ℕ} (t : PFC p) {u : List (VecPow p m × PFC p)} {w : IsUnitRealZMODCondCarrier p}
    (h : (wittVectorTeichmuller u).RealZMODCond (m + 1) w) :
    (wittVectorTeichmuller (submodSubfieldSubfield_5 a t u)).RealZMODCond (m + 1) (w.update a (WittVector.teichmuller p t * w a)) :=
        fun l => by
  rw [wittVectorEq_65, Finsupp.update_apply]
  split_ifs with e
  · subst e
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (h l) _
  · exact h l

def subfieldAux_42 (u : List (VecPow p m × PFC p)) : submSubfldSubfld2 p m ℕ :=
  u.map fun x => (x.1, fun i => subfieldAux_7 i x.2)

def subfieldAux_74 (a : ℕ) (u : List (VecPow p m × PFC p)) : monCol (ℕ → PFC p) :=
  (u.map fun x => ((x.1 a).val : ℤ) • colId fun i => subfieldAux_7 i x.2).sum

def submodSubfieldSubfield_4 (a : ℕ) (u : List (VecPow p m × PFC p)) : toAffPt9 p m ℕ :=
  finAdj (u.map fun x => (x.1 - x.1 a • bVec a, fun i => subfieldAux_7 i x.2))

theorem castSmulEqZsmulZModEq (c : ZMod (p ^ (m + 1))) (v : VecPow p m) : ((c.val : ℤ)) • v = c • v := by
  rw [← Int.cast_smul_eq_zsmul (ZMod (p ^ (m + 1))), Int.cast_natCast, ZMod.natCast_zmod_val]

theorem subfieldEq_16 (a : ℕ) (u : List (VecPow p m × PFC p)) :
    finAdj (subfieldAux_42 u) = smA (subfieldAux_74 a u) (bVec a) + submodSubfieldSubfield_4 a u := by
  induction u with
  | nil => simp [subfieldAux_42, subfieldAux_74, submodSubfieldSubfield_4, finAdj, srMvPS3]
  | cons x u ih =>
    simp only [subfieldAux_42, subfieldAux_74, submodSubfieldSubfield_4, List.map_cons, List.sum_cons, finsupp17] at ih ⊢
    rw [ih, add37, colEqFinsupp, castSmulEqZsmulZModEq]
    have e : (Finsupp.single (fun i => subfieldAux_7 i x.2) x.1 : toAffPt9 p m ℕ) =
        Finsupp.single (fun i => subfieldAux_7 i x.2) (x.1 a • bVec a) +
          Finsupp.single (fun i => subfieldAux_7 i x.2) (x.1 - x.1 a • bVec a) := by
      rw [← Finsupp.single_add, add_sub_cancel]
    rw [e]
    abel

theorem valueEqZero_393 (a : ℕ) (u : List (VecPow p m × PFC p)) (s : ℕ → PFC p) :
    submodSubfieldSubfield_4 a u s a = 0 := by
  classical
  induction u with
  | nil => simp [submodSubfieldSubfield_4, finAdj]
  | cons x u ih =>
    simp only [submodSubfieldSubfield_4, List.map_cons, finsupp17] at ih ⊢
    rw [Finsupp.add_apply, Finsupp.add_apply, ih, Finsupp.single_apply]
    split_ifs <;> simp

theorem mulEq_428 (D : ℕ) (t s : PFC p) : subfieldAux_7 D (t * s) =
    subfieldAux_7 D t * subfieldAux_7 D s :=
  map_mul _ t s

theorem colEqEq_4 (r s : ℕ → PFC p) (z : ℤ) : colId r * (z • colId s) = z • colId (r * s) := by
  rw [mul_smul_comm, colId, colId, colId, MonoidAlgebra.single_mul_single, one_mul]

theorem subfieldEqColEq (a : ℕ) (t : (PFC p)ˣ) (u : List (VecPow p m × PFC p)) :
    finAdj (subfieldAux_42 (submodSubfieldSubfield_5 a (t : PFC p) u)) =
      smA ((colId fun i => ((adjoinRoot i t : (PFC p)ˣ) : PFC p)) * subfieldAux_74 a u)
               (bVec a) + submodSubfieldSubfield_4 a u := by
  induction u with
  | nil => simp [subfieldAux_42, submodSubfieldSubfield_5, subfieldAux_74, submodSubfieldSubfield_4, finAdj, srMvPS3]
  | cons x u ih =>
    have e : (fun i => subfieldAux_7 i ((t : PFC p) * x.2)) =
        (fun i => ((adjoinRoot i t : (PFC p)ˣ) : PFC p)) * fun i => subfieldAux_7 i x.2 :=
      funext fun i => mulEq_428 i _ _
    simp only [subfieldAux_42, submodSubfieldSubfield_5, subfieldAux_74, submodSubfieldSubfield_4, List.flatMap_cons, List.map_append,
        List.map_cons,
      List.map_nil, List.sum_cons, add112, finsupp17] at ih ⊢
    rw [ih, mul_add, add37, colEqEq_4, colEqFinsupp, castSmulEqZsmulZModEq, ← e, show finAdj ([] : submSubfldSubfld2 p m ℕ) =
        0 from rfl]
    abel

section Points
variable {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)

def atomSup_2 (u : List (VecPow p m × PFC p)) (D : ℕ) : Ω.F := X.rkEqSm D (submodSubfieldSubfield D u)

def SubmodSubfieldSubfieldCond_4 (w : IsUnitRealZMODCondCarrier p) (y : Ω.F) : Prop :=
  ∃ u : List (VecPow p m × PFC p), (∀ x ∈ u, x.1 0 = 0) ∧
  (wittVectorTeichmuller u).RealZMODCond (m + 1) w ∧ AtTopCond_2 p (atomSup_2 X u) y

def epsilonAux_2 (w : IsUnitRealZMODCondCarrier p) : Ω.F := @Classical.epsilon _ ⟨X.ζ ⊥⟩ (SubmodSubfieldSubfieldCond_4 X w)

omit [Fact p.Prime] in
theorem hcAnd_2 {L : Type} [CRL L] {x x' : ℕ → L2F L} {y : L2F L}
    (h : ∃ c : ℝ, ∀ᶠ D in atTop, SuccH (x D) (x' D) (c / (p : ℝ) ^ D)) (h' : AtTopCond_2 p x' y) :
        AtTopCond_2 p x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD => add_div c c' ((p : ℝ) ^ D) ▸ hD.1.trans hD.2⟩

theorem atomSupEpsilon (lim : PrimeSubfieldCond_2) (hcg : SubmodSubfieldSubfieldCond_2 X) (hca : SubmodSubfieldSubfieldCond_3 X)
    (u : List (VecPow p m × PFC p)) (w : IsUnitRealZMODCondCarrier p) (hu : ∀ x ∈ u, x.1 0 = 0)
    (hw : (wittVectorTeichmuller u).RealZMODCond (m + 1) w) :
    AtTopCond_2 p (atomSup_2 X u) (epsilonAux_2 X w) := by
  obtain ⟨y, hy⟩ := (lim p Ω (atomSup_2 X u)).1 (hca u)
  obtain ⟨u', hu', hw', hl⟩ := Classical.epsilon_spec (p := SubmodSubfieldSubfieldCond_4 X w) ⟨y, u, hu, hw, hy⟩
  exact hcAnd_2 (hcg u u' hu hu' (realZMODCondV hw (realZMODCond hw'))) hl

/-- 求出 X.a g • epsilonAux_2 X w 的等价表达式。 -/
theorem epsilonEq (lim : PrimeSubfieldCond_2) (hcg : SubmodSubfieldSubfieldCond_2 X) (hca : SubmodSubfieldSubfieldCond_3 X) (g : stabPow p m)
    (w : IsUnitRealZMODCondCarrier p)
    (hw : w 0 = 0) (hg : g.1 (bVec 0) = bVec 0) (hH : valStrictBd g (hyp 1 0) = hyp 1 0) :
    X.a g • epsilonAux_2 X w = epsilonAux_2 X (sumMvPoly g w) := by
  obtain ⟨u, hu, hc⟩ := pow17 (m := m) w hw
  have hu' : ∀ x ∈ u.map (fun x => (g.1 x.1, x.2)), x.1 0 = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact valueEqZero_152 hH (hu y hy)
  have exMatFull : AtTopCond_2 p (atomSup_2 X (u.map fun x => (g.1 x.1, x.2)))
      (X.a g • epsilonAux_2 X w) := by
    obtain ⟨c, hc'⟩ := atomSupEpsilon X lim hcg hca u w hu hc
    refine ⟨c, hc'.mono fun D hD => ?_⟩
    have e : atomSup_2 X (u.map fun x => (g.1 x.1, x.2)) D = X.a g • atomSup_2 X u D := by
      rw [atomSup_2, atomSup_2, mulSmulMulEqGt X hg hH]
      simp [submodSubfieldSubfield, List.map_map, Function.comp_def]
    rw [e]
    exact hD.smul _
  exact (lim p Ω _).2.1 _ _ exMatFull (atomSupEpsilon X lim hcg hca _ _ hu'
    (realZMODCondV (realZMODCond (realZMODCondGt g u)) (realZMODCond_2 g hc)))

theorem existsAtTopTor {a : ℕ} (ha : a ≠ 0) (t : (PFC p)ˣ) (u : List (VecPow p m × PFC p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, SuccH (sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • atomSup_2 X u D)
      (atomSup_2 X (submodSubfieldSubfield_5 a (t : PFC p) u) D) (c / (p : ℝ) ^ D) := by
  have s₁ := (X.valBd35 (subfieldAux_42 u)).smul fun D i => sgSub ((X.nlA a).tor p D (adjoinRoot i t))
  rw [subfieldEq_16 a u] at s₁
  have s₂ := X.torGt ha (subfieldAux_74 a u) (valueEqZero_393 a u) fun i => adjoinRoot i t
  have s₃ := X.valBd35 (subfieldAux_42 (submodSubfieldSubfield_5 a (t : PFC p) u))
  rw [subfieldEqColEq a t u] at s₃
  obtain ⟨c, hc⟩ := s₁.trans (s₂.trans s₃.symm)
  have e : ∀ v : List (VecPow p m × PFC p), ∀ D, X.valBd13 (subfieldAux_42 v) D D = atomSup_2 X v D :=
      fun v D => by
    simp [SFModules.valBd13, submSubfldSubfld2.at, subfieldAux_42, atomSup_2, submodSubfieldSubfield, List.map_map, Function.comp_def]
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have h := hD D
  simp only at h
  rwa [e, e] at h

theorem torGt_2 (lim : PrimeSubfieldCond_2) (hcg : SubmodSubfieldSubfieldCond_2 X) (hca : SubmodSubfieldSubfieldCond_3 X) {a : ℕ}
    (t : (PFC p)ˣ)
    (w : IsUnitRealZMODCondCarrier p) (ha : a ≠ 0) (hw : w 0 = 0) :
    AtTopCond_2 p (fun D => sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • epsilonAux_2 X w)
      (epsilonAux_2 X (w.update a (WittVector.teichmuller p (t : PFC p) * w a))) := by
  obtain ⟨u, hu, hc⟩ := pow17 (m := m) w hw
  obtain ⟨c₁, h₁⟩ := atomSupEpsilon X lim hcg hca u w hu hc
  obtain ⟨c₂, h₂⟩ := existsAtTopTor X ha t u
  obtain ⟨c₃, h₃⟩ := atomSupEpsilon X lim hcg hca _ _ (valueEqZero_391 ha _ hu)
      (realZMODCondUpdate (t : PFC p) hc)
  refine ⟨c₁ + c₂ + c₃, (h₁.and (h₂.and h₃)).mono fun D hD => ?_⟩
  have h := ((hD.1.smul (sgSub ((X.nlA a).tor p D (adjoinRoot D t)))).symm.trans hD.2.1).trans hD.2.2
  rwa [← add_div, ← add_div] at h

end Points

end ArithAllDegreesFormCond_15

open ArithAllDegreesFormCond_15 in
theorem limEpsilon : ArithAllDegreesFormCond_15 := by
  intro lim p _ m Ω κ X _ hcg hca
  exact ⟨{ pt := epsilonAux_2 X
           word := fun u w hu hw => atomSupEpsilon X lim hcg hca u w hu hw
           move := fun g w hw hg hH => epsilonEq X lim hcg hca g w hw hg hH
           smLeSum := fun a t w ha hw => torGt_2 X lim hcg hca t w ha hw }⟩

end Arithmetic.AllDegreesForm
end
end

/- P.M82011 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)

namespace SystemLeadCond_2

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

private theorem matrixAux_136 {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    IsFrame (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) := by
  have mvPIffEval : (fun α l => ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)) α l).coeff 0) = fun α =>
      Pi.basisFun (ResGeo.PFC p) σ α := by
    ext α l
    by_cases e : α = l <;> simp [Matrix.one_apply, e, eq_comm]
  unfold IsFrame
  rw [mvPIffEval]
  exact (Pi.basisFun (ResGeo.PFC p) σ).linearIndependent

end SystemLeadCond_2

open SystemLeadCond_2 in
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
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

/- P.M54815 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)

namespace PrimeMatrixCond_8

section WittVan

variable {A : Type} [Fintype A] [DecidableEq A] {R : Type*} [CommRing R]

def MatrixCond_33 (s : Finset A) (g : Matrix A A R) : Prop := ∀ i ∉ s, ∀ j, g i j = (1 : Matrix A A R) i j

private lemma matrixMulAssoc {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {a b : A} (hab : a ≠ b) (c : R) {g : Matrix A A R} (h : Q (Matrix.transvection a b c * g)) :
        Q g := by
  have := hmul _ _ (hT a b (-c) hab) h
  rwa [← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, neg_add_cancel,
    Matrix.transvection_zero, Matrix.one_mul] at this

private lemma matrixMulAssoc_3 {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {a b : A} (hab : a ≠ b) (c : R) {g : Matrix A A R} (h : Q (g * Matrix.transvection a b c)) :
        Q g := by
  have := hmul _ _ h (hT a b (-c) hab)
  rwa [Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, add_neg_cancel,
    Matrix.transvection_zero, Matrix.mul_one] at this

private lemma matrixCondMatrix_3 {s : Finset A} {g : Matrix A A R} (hg : MatrixCond_33 s g) {a : A}
    (ha : a ∈ s)
    (b : A) (c : R) : MatrixCond_33 s (Matrix.transvection a b c * g) := by
  intro i hi j
  rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (by rintro rfl; exact hi ha)]
  exact hg i hi j

private lemma matrixEqDet_2 {a b : A} (hab : a ≠ b) (c : R) (g : Matrix A A R) :
    (Matrix.transvection a b c * g).det = g.det := by
  simp [Matrix.det_mul, hab]

private lemma matrixEqDet {a b : A} (hab : a ≠ b) (c : R) (g : Matrix A A R) :
    (g * Matrix.transvection a b c).det = g.det := by
  simp [Matrix.det_mul, hab]

private lemma matrixEq_380 {a b : A} (hab : a ≠ b) {d e : R}
    (hde : d * e = 1) (y : R) :
    Matrix.diagonal (Function.update 1 a d) * Matrix.transvection a b y * Matrix.diagonal
        (Function.update 1 a e) =
      Matrix.transvection a b (d * y) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
      Function.update_apply,
    Pi.one_apply]
  split_ifs <;> grind

/-- 在给定条件下推出 Q g。 -/
private lemma matrixIsUnit_2 {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {k : A} {s : Finset A} {u : R} (hu : IsUnit u)
    (H : ∀ g : Matrix A A R, MatrixCond_33 (insert k s) g → g.det = 1 → g k k = u →
        (∀ i, i ≠ k → g i k = 0) → Q g)
    (t : Finset A) : ∀ g : Matrix A A R, MatrixCond_33 (insert k s) g → g.det = 1 → g k k = u →
      (∀ i, i ≠ k → i ∉ t → g i k = 0) → Q g := by
  -- 对 t 作归纳，分别处理初始情形与归纳步骤。
  induction t using Finset.induction_on with
  | empty => exact fun g hg hd hk h0 => H g hg hd hk fun i hi => h0 i hi (Finset.notMem_empty i)
  | insert i t hitAux ih =>
    intro g hg hd hk h0
    by_cases hz : i = k ∨ g i k = 0
    · refine ih g hg hd hk fun j hj hjtAux => ?_
      by_cases hji : j = i
      · subst hji; exact hz.resolve_left hj
      · exact h0 j hj (by simp [hji, hjtAux])
    push Not at hz
    have hmem : i ∈ insert k s := by
      by_contra hi
      exact hz.2 (by rw [hg i hi k, Matrix.one_apply_ne hz.1])
    apply matrixMulAssoc hT hmul hz.1 (-(g i k * Ring.inverse u))
    refine ih _ (matrixCondMatrix_3 hg hmem _ _) (by rw [matrixEqDet_2 hz.1, hd]) ?_ ?_
    · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (Ne.symm hz.1), hk]
    · intro j hj hjtAux
      by_cases hji : j = i
      · subst hji
        rw [Matrix.transvection_mul_apply_same, hk, neg_mul, mul_assoc,
            Ring.inverse_mul_cancel _ hu, mul_one,
          (add_neg_cancel)]
      · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hji]
        exact h0 j hj (by simp [hji, hjtAux])

/-- 在给定条件下推出 Q g。 -/
private lemma matrixMatrixCond {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {k : A} {s : Finset A} {u : R} (hu : IsUnit u)
    (H : ∀ g : Matrix A A R, MatrixCond_33 (insert k s) g → g.det = 1 → g k k = u →
        (∀ i, i ≠ k → g i k = 0) →
      (∀ j, j ≠ k → g k j = 0) → Q g)
    (t : Finset A) : ∀ g : Matrix A A R, MatrixCond_33 (insert k s) g → g.det = 1 → g k k = u →
      (∀ i, i ≠ k → g i k = 0) → (∀ j, j ≠ k → j ∉ t → g k j = 0) → Q g := by
  -- 对 t 作归纳，分别处理初始情形与归纳步骤。
  induction t using Finset.induction_on with
  | empty => exact fun g hg hd hk hc h0 => H g hg hd hk hc fun j hj =>
               h0 j hj (Finset.notMem_empty j)
  | insert j t hjtAux ih =>
    intro g hg hd hk hc h0
    by_cases hz : j = k
    · refine ih g hg hd hk hc fun l hl hlt => h0 l hl (by simp [hlt, hz ▸ hl])
    apply matrixMulAssoc_3 hT hmul (Ne.symm hz) (-(Ring.inverse u * g k j))
    have hcol : ∀ i b, b ≠ j → (g * Matrix.transvection k j (-(Ring.inverse u * g k j))) i b =
        g i b :=
      fun i b hb => Matrix.mul_transvection_apply_of_ne _ _ _ _ hb _ _
    have mulLeAdd : ∀ i, i ≠ k → (g * Matrix.transvection k j (-(Ring.inverse u * g k j))) i j =
        g i j := by
      intro i hi
      rw [Matrix.mul_transvection_apply_same, hc i hi, mul_zero, add_zero]
    refine ih _ ?_ (by rw [matrixEqDet (Ne.symm hz), hd])
        (by rw [hcol _ _ (Ne.symm hz), hk])
      (fun i hi => by rw [hcol _ _ (Ne.symm hz), hc i hi]) ?_
    · intro i hi b
      have hik : i ≠ k := fun h => hi (h ▸ Finset.mem_insert_self k s)
      by_cases hb : b = j
      · subst hb; rw [mulLeAdd i hik]; exact hg i hi _
      · rw [hcol _ _ hb]; exact hg i hi b
    · intro l hl hlt
      by_cases hlj : l = j
      · subst hlj
        rw [Matrix.mul_transvection_apply_same, hk, neg_mul, mul_right_comm,
            Ring.inverse_mul_cancel _ hu,
          one_mul, add_neg_cancel]
      · rw [hcol _ _ hlj]; exact h0 l hl (by simp [hlj, hlt])

/-- 分情况证明 MatrixCond_33 s g。 -/
private lemma matrixCond_35 {k : A} {s : Finset A} {u : R} (hs : s.Nonempty → u = 1)
    (g : Matrix A A R)
    (hg : MatrixCond_33 (insert k s) g) (hd : g.det = 1) (hk : g k k = u) (hr : ∀ j, j ≠ k → g k j = 0) :
    MatrixCond_33 s g := by
  have hu : u = 1 := by
    rcases s.eq_empty_or_nonempty with rfl | hNeA
    · have hdiag : g = Matrix.diagonal (Function.update 1 k u) := by
        ext i j
        by_cases hi : i = k
        · subst hi
          by_cases hj : j = i
          · subst hj; simp [hk]
          · simp [hr j hj, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
        · rw [hg i (by simpa using hi) j]
          by_cases hj : i = j
          · subst hj; simp [hi]
          · simp [Matrix.one_apply_ne hj, Matrix.diagonal_apply_ne _ hj]
      rw [hdiag, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ k)] at hd
      simpa using hd
    · exact hs hNeA
  intro i hi j
  by_cases hik : i = k
  · subst hik
    by_cases hj : j = i
    · subst hj; rw [hk, hu, Matrix.one_apply_eq]
    · rw [hr j hj, Matrix.one_apply_ne (Ne.symm hj)]
  · exact hg i (by simp [hik, hi]) j

/-- 改写后证明 Q g。 -/
private lemma eqEmptyOrNonemptyAbsurd {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {k : A} {s : Finset A} (mul8 : k ∉ s)
    (H : ∀ g : Matrix A A R, MatrixCond_33 (insert k s) g → g.det = 1 → IsUnit (g k k) →
        (s.Nonempty → g k k = 1) → Q g)
    (g : Matrix A A R) (hg : MatrixCond_33 (insert k s) g) (hd : g.det = 1) (hu : IsUnit (g k k)) :
        Q g := by
  rcases s.eq_empty_or_nonempty with hs | ⟨j, hj⟩
  · exact H g hg hd hu fun h => absurd hs h.ne_empty
  have hjk : j ≠ k := fun h => mul8 (h ▸ hj)
  have hjm : j ∈ insert k s := Finset.mem_insert_of_mem hj
  apply matrixMulAssoc hT hmul hjk ((1 - g j k) * Ring.inverse (g k k))
  set g₁ := Matrix.transvection j k ((1 - g j k) * Ring.inverse (g k k)) * g with hg₁
  have hMatrixEq_62 : g₁ k k = g k k := Matrix.transvection_mul_apply_of_ne _ _ _ _ (Ne.symm hjk) _ _
  have hTransvection : g₁ j k = 1 := by
    rw [hg₁, Matrix.transvection_mul_apply_same, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one,
      (add_sub_cancel)]
  apply matrixMulAssoc hT hmul (Ne.symm hjk) (1 - g₁ k k)
  have h₂ : (Matrix.transvection k j (1 - g₁ k k) * g₁) k k = 1 := by
    rw [Matrix.transvection_mul_apply_same, hTransvection, mul_one, add_sub_cancel]
  refine H _ (matrixCondMatrix_3 (matrixCondMatrix_3 hg hjm _ _)
      (Finset.mem_insert_self k s) _ _)
    (by rw [matrixEqDet_2 (Ne.symm hjk), matrixEqDet_2 hjk, hd])
        (by rw [h₂]; exact isUnit_one)
    fun _ => h₂

variable {K : Type*} [Field K]

/-- 用反证法证明 Q g。 -/
private lemma pushNotAux_4 {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x) {k : A} {s : Finset A}
    (H : ∀ g : Matrix A A R, MatrixCond_33 (insert k s) g → g.det = 1 → IsUnit (g k k) → Q g)
    (g : Matrix A A R) (hg : MatrixCond_33 (insert k s) g) (hd : g.det = 1) : Q g := by
  obtain ⟨i, hi⟩ : ∃ i, φ (g i k) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := RingHom.map_det φ g
    rw [hd, map_one, Matrix.det_eq_zero_of_column_eq_zero k (fun i => by simpa using h i)] at h1
    exact one_ne_zero h1
  by_cases hkkImpl : φ (g k k) = 0
  · have hik : i ≠ k := fun h => hi (h ▸ hkkImpl)
    have hmem : i ∈ insert k s := by
      by_contra hn
      exact hi (by rw [hg i hn k, Matrix.one_apply_ne hik, map_zero])
    apply matrixMulAssoc hT hmul (Ne.symm hik) 1
    refine H _ (matrixCondMatrix_3 hg (Finset.mem_insert_self k s) _ _)
      (by rw [matrixEqDet_2 (Ne.symm hik), hd]) (hφ _ ?_)
    rw [Matrix.transvection_mul_apply_same, map_add, hkkImpl, one_mul, zero_add]
    exact hi
  · exact H g hg hd (hφ _ hkkImpl)

/-- 用归纳法证明 Q g。 -/
theorem matrixMatrixCond_2 {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x)) (h1 : Q 1)
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x) (g : Matrix A A R) (hd : g.det = 1) : Q g := by
  suffices ∀ s : Finset A, ∀ g : Matrix A A R, MatrixCond_33 s g → g.det = 1 → Q g from
    this Finset.univ g (fun i hi => absurd (Finset.mem_univ i) hi) hd
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg _
    have : g = 1 := Matrix.ext fun i j => hg i (Finset.notMem_empty i) j
    exact this ▸ h1
  | insert k s mul8 ih =>
    refine pushNotAux_4 hT hmul φ hφ (eqEmptyOrNonemptyAbsurd hT hmul mul8 fun g hg hd hu hs => ?_)
    refine matrixIsUnit_2 hT hmul hu (fun g hg hd hk hc => ?_) Finset.univ g hg hd rfl
        (fun _ _ h => absurd
      (Finset.mem_univ _) h)
    refine matrixMatrixCond hT hmul hu (fun g hg hd hk hc hr => ?_) Finset.univ g hg hd hk hc
        (fun _ _ h => absurd
      (Finset.mem_univ _) h)
    exact ih g (matrixCond_35 (fun h => hk ▸ hs h) g hg hd hk hr) hd

end WittVan

section Witt

variable {p : ℕ} [Fact p.Prime]

private lemma xEqWittVector_2 (x : WittVectorSubfieldCarrier p) :
    ∃ z : WittVectorSubfieldCarrier p, x = WittVector.teichmuller p (x.coeff 0) + (p : WittVectorSubfieldCarrier p) * z := by
  by_cases h0 : x - WittVector.teichmuller p (x.coeff 0) = 0
  · exact ⟨0, by rw [mul_zero, add_zero]; exact sub_eq_zero.mp h0⟩
  obtain ⟨m, b, hb, hdb⟩ := WittVector.exists_eq_pow_p_mul _ h0
  have hc : (x - WittVector.teichmuller p (x.coeff 0)).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero (x - WittVector.teichmuller p (x.coeff 0))
        (WittVector.teichmuller p (x.coeff 0))
    rw [sub_add_cancel, WittVector.teichmuller_coeff_zero] at h
    exact add_right_cancel (h.symm.trans (zero_add _).symm)
  rcases m with _ | m
  · rw [hdb, pow_zero, one_mul] at hc
    exact absurd hc hb
  · refine ⟨(p : WittVectorSubfieldCarrier p) ^ m * b, ?_⟩
    rw [← mul_assoc, ← pow_succ', ← hdb, add_sub_cancel]

variable {n : ℕ} {A : Type} [Fintype A] [DecidableEq A] {Q : Matrix A A (WittVectorSubfieldCarrier p) → Prop}

/-- 用归纳法证明 Q (Matrix.transvection a b x)。 -/
theorem matrixTransvection_4 (hZImpl : ∀ a b (c : ℤ), a ≠ b → Q (Matrix.transvection a b (c : WittVectorSubfieldCarrier p)))
    (hD : ∀ a (t : (PFC p)ˣ), Q (Matrix.diagonal
        (Function.update 1 a (WittVector.teichmuller p (t : PFC p)))))
    (h1 : Q 1) (hmul : ∀ g h, Q g → Q h → Q (g * h))
    (hcong : ∀ g h, (∀ a b, (p : WittVectorSubfieldCarrier p) ^ n ∣ g a b - h a b) → Q g → Q h) {a b : A} (hab : a ≠ b)
    (x : WittVectorSubfieldCarrier p) :
    Q (Matrix.transvection a b x) := by
  have hzeroA : Q (Matrix.transvection a b 0) := by rw [Matrix.transvection_zero]; exact h1
  have haddAux : ∀ x y, Q (Matrix.transvection a b x) → Q (Matrix.transvection a b y) →
      Q (Matrix.transvection a b (x + y)) := fun x y hx hy => by
    rw [← Matrix.transvection_mul_transvection_same _ _ hab]; exact hmul _ _ hx hy
  have hnatImpl : ∀ (k : ℕ) y, Q (Matrix.transvection a b y) → Q (Matrix.transvection a b (k * y)) := by
    intro k y hy
    induction k with
    | zero => rw [Nat.cast_zero, zero_mul]; exact hzeroA
    | succ k ih => rw [Nat.cast_succ, add_one_mul]; exact haddAux _ _ ih hy
  have hWittVectorEq_3 : ∀ (t : PFC p) y, Q (Matrix.transvection a b y) →
      Q (Matrix.transvection a b (WittVector.teichmuller p t * y)) := by
    intro t y hy
    by_cases ht : t = 0
    · rw [ht, WittVector.teichmuller_zero, zero_mul]; exact hzeroA
    have hinv : WittVector.teichmuller p ((Units.mk0 t ht : (PFC p)ˣ) : PFC p) *
        WittVector.teichmuller p (((Units.mk0 t ht)⁻¹ : (PFC p)ˣ) : PFC p) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have key := matrixEq_380 hab hinv y
    simp only [Units.val_mk0] at key
    rw [← key]
    exact hmul _ _ (hmul _ _ (hD a (Units.mk0 t ht)) hy) (hD a _)
  have honeA : Q (Matrix.transvection a b 1) := by simpa using hZImpl a b 1 hab
  have orderTopAux_2 : ∀ (k : ℕ) (x : WittVectorSubfieldCarrier p), ∃ y, Q (Matrix.transvection a b y) ∧
      (p : WittVectorSubfieldCarrier p) ^ k ∣ x - y := by
    intro k
    induction k with
    | zero => exact fun x => ⟨0, hzeroA, by rw [pow_zero]; exact one_dvd _⟩
    | succ k ih =>
      intro x
      obtain ⟨z, hz⟩ := xEqWittVector_2 x
      obtain ⟨y, hy, hzy⟩ := ih z
      refine ⟨WittVector.teichmuller p (x.coeff 0) * 1 + (p : WittVectorSubfieldCarrier p) * y,
          haddAux _ _ (hWittVectorEq_3 _ _ honeA) (hnatImpl p y hy), ?_⟩
      have hxy : x - (WittVector.teichmuller p (x.coeff 0) * 1 + (p : WittVectorSubfieldCarrier p) * y) =
          (p : WittVectorSubfieldCarrier p) * (z - y) := by
        rw [mul_one]; nth_rewrite 1 [hz]; ring
      rw [hxy, pow_succ']
      exact mul_dvd_mul_left _ hzy
  obtain ⟨y, hy, hxy⟩ := orderTopAux_2 n x
  refine hcong _ _ (fun i j => ?_) hy
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
  split_ifs
  · rw [add_sub_add_left_eq_sub]; exact dvd_sub_comm.mp hxy
  · rw [sub_self]; exact dvd_zero _

end Witt

end PrimeMatrixCond_8

open PrimeMatrixCond_8 in
theorem hcongMatrix : PrimeMatrixCond_8 := by
  intro p _ n A _ _ Q hZImpl hD h1 hmul hcong
  have hT : ∀ a b (x : WittVectorSubfieldCarrier p), a ≠ b → Q (Matrix.transvection a b x) :=
    fun a b x hab => matrixTransvection_4 hZImpl hD h1 hmul hcong hab x
  exact ⟨hT, fun g hg => matrixMatrixCond_2 hT h1 hmul WittVector.constantCoeff
    (fun x hx => WittVector.isUnit_of_coeff_zero_ne_zero x hx) g hg⟩

end Arithmetic.AllDegreesForm
end
end

/- P.M13222 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm

def SupportMonomCond_3 : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z) (s : A.psIdl),
      (∀ v, s ≠ N v) →
    A.IsFinGenerated (C.rHBd s) ∧ BinFm.IntStep (C.rHBd s) (k * R)

def RangeMatrixCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (p : A.F × A.F), E.saMvP p →
    A.D (E.rHBd p) = -∑ j ∈ Finset.range (2 * E.sumR), A.idlEqP ((E.sections (j + 1)).map (monomialRow p (j + 1)))

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end
