import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ConvexGeometry
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.WittPolynomials
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldGeometry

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

/-! 以矩阵记录子模系的复合运算，考察秩的序关系与极限。 通过整基的坐标矩阵，把基础算术高斯几何的作用转移到扩域。 度量矩阵映射对次数的影响，分离素位贡献与行支撑的代价。 -/

/- P.M88228 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.DepCondL
open SMS SMS.Sub
universe u
variable {R : Type} [CommRing R] {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

section PP
variable {M : SMS.{u} R}

theorem matEqInl (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    isUnitGtElim (Matrix.fromCols v v') U = isUnitGtElim v (fun i => U (.inl i)) ⊔ isUnitGtElim v' fun i => U (.inr i) := by
  classical
  simp only [isUnitGtElim, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

end PP

variable {N : LatSys.{u} R}

end APF.DepCondL
end
end

/- P.M17746 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u

namespace CSys
variable {C : CSys} {ι : Type} [Fintype ι] {S S' : C.Sub ι}

private theorem app8 (φ : ℝ) : C.scale φ (C.o.pow ι) = C.toLatSys.sub45 φ ι := C.scale_eq_shift_neg φ ⟨_, C.pow_mem ι⟩

private theorem sE16 (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.subA φ S = C.subA φ S') : S = S' :=
  le_antisymm (sBd hS hS' fun φ => h φ ▸ le_sup_left) (sBd hS' hS fun φ => h φ ▸ le_sup_left)

private theorem sub22 (t φ : ℝ) (hS : S ∈ C.C ι) : C.subA φ (C.scale t S) = C.scale t (C.subA (φ - t) S) :=
  C.scale_sup_scale t φ S hS

private theorem appEqSupEqLeftEq {φ : ℝ} (h : 0 ≤ φ) : C.subA φ C.o = C.o := by
  rw [subA, app8, sup_eq_left]
  simpa only [DepCondL.negZeroEq, SMS.Sub.nId] using DepCondL.antitoneGt (N := C.toLatSys) (ι := Unit) h
end CSys

namespace PreShift
variable {T : Type} [Preorder T] (τ : PreShift T)

namespace Real
variable {τ} (R : τ.Real)

private theorem leAntisymmMonoEq_2 {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)

private theorem submodSystemEq_29 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.scale (φ i) R.C.o) :
    (SMS.Sub.isUnitGtElim v fun i => R.C.subA (φ i) (R.U (l i))) = SMS.Sub.isUnitGtElim (Matrix.fromCols v v) fun i => R.U (l' i) := by
  simp only [DepCondL.matEqInl, h₁, h₂, CSys.subA, DepCondL.unfoldUniv, SMS.Sub.nId]

private theorem int7 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l l' : κ → T}
    (hl : (SMS.Sub.isUnitGtElim v fun i => R.U (l i)) ∈ R.C.L ρ) (hl' : (SMS.Sub.isUnitGtElim v fun i => R.U (l' i)) ∈ R.C.L ρ)
    (h : ∀ φ, τ.r φ v l = τ.r φ v l') :
    R.C.toLatSys.logIdx (SMS.Sub.isUnitGtElim v fun i => R.U (l i)) = R.C.toLatSys.logIdx (SMS.Sub.isUnitGtElim v fun i => R.U (l' i)) :=
  tendsto_nhds_unique (CSys.tendstoGtInt hl)
    ((CSys.tendstoGtInt hl').congr fun φ => by rw [R.value, R.value, h])
end Real

/-- 选取 a 使 a.app g (R.U l) = R.U (ψ g l)。 -/
theorem Real.subEqApp {τ : PreShift T} (R : τ.Real) {Γ : Type} [Group Γ] (ψ : Γ → T → T)
    (one : ∀ l, AntisymmRel (· ≤ ·) (ψ 1 l) l)
    (mul : ∀ g h l, AntisymmRel (· ≤ ·) (ψ (g * h) l) (ψ g (ψ h l)))
    (base : ∀ g, AntisymmRel (· ≤ ·) (ψ g τ.o) τ.o)
    (shift : ∀ g ϑ l, AntisymmRel (· ≤ ·) (ψ g (τ.sh ϑ l)) (τ.sh ϑ (ψ g l)))
    (val : ∀ g φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
      τ.r φ v (fun i => ψ g (l i)) = τ.r φ v l) :
    ∃ a : R.C.Action Γ, ∀ g l, a.app g (R.U l) = R.U (ψ g l) := by
  have hsh : ∀ g t l, R.U (ψ g (τ.sh (-t) l)) = R.C.scale t (R.U (ψ g l)) := fun g t l => by
    rw [R.leAntisymmMonoEq_2 (shift g _ l), R.hEq6, neg_neg]
  have hIcoInclusion : ∀ t φ l, R.C.subA (φ + t) (R.C.scale t (R.U l)) = R.C.scale t (R.C.subA φ (R.U l)) := fun t φ l => by
    rw [CSys.sub22 _ _ (R.mem l), add_sub_cancel_right]
  obtain ⟨a, ha⟩ := R.C.subEqApp (fun p : T × ℝ => R.C.subA p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.leAntisymmMonoEq_2 (one p.1)]) (fun g h p => by simp only [R.leAntisymmMonoEq_2 (mul g h p.1)])
    (fun g ρ κ _ _ v α hvAux => by
      let l : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.submodSystemEq_29 v (fun i => (α i).1) (fun i => (α i).2) l (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, R.hEq6, neg_neg, R.unitA]
      have e₂ := R.submodSystemEq_29 v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun i => ψ g (l i)) (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, hsh, R.leAntisymmMonoEq_2 (base g), R.unitA]
      rw [e₁, e₂]
      exact R.int7 _ (e₂ ▸ R.C.toLatSys.smsMem hvAux fun i => R.gen.1 (_, _))
        (e₁ ▸ R.C.toLatSys.smsMem hvAux fun i => R.gen.1 (_, _)) fun φ => val g φ _ l)
    ⟨(τ.o, 0), by rw [R.unitA, CSys.appEqSupEqLeftEq le_rfl], fun g => by
      simp only [R.leAntisymmMonoEq_2 (base g), R.unitA, CSys.appEqSupEqLeftEq le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by simp only [R.hEq6, neg_neg, hIcoInclusion], fun g => by simp only [hsh, hIcoInclusion]⟩
  refine ⟨a, fun g l => CSys.sE16 (a.mem g _ (R.mem l)) (R.mem _) fun φ => ?_⟩
  rw [← ha g (l, φ), CSys.subA, CSys.subA, a.sup g _ (R.mem l) _ (R.C.scaleC _ _ CSys.hSSIdMem),
    a.scale g _ _ CSys.hSSIdMem, a.o]
end PreShift

end APF
end
end

/- P.M18843 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u

namespace GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)
def placeAux_4 (T : CSys) (hm : totalRank 𝔏 = 1) (grpOver : 𝔏 →o T.toSMS.Sub Unit)
    (pure : ∀ S, T.IsPure (grpOver S)) (hGrpOver4 : ∀ S, T.locRank (grpOver S) = val S) : GeoPlace 𝔏 where
  T := T
  totalRank_eq_one := hm
  realize := grpOver
  pure := pure
  rank_realize := hGrpOver4
  B := Set.univ
  closedConvex := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨L2Pt.o, trivial⟩⟩
  realizeFiltration := (T.contGtOver hm grpOver pure hGrpOver4).choose
  realizeFiltration_mem _ := trivial
  continuous_realizeFiltration := (T.contGtOver hm grpOver pure hGrpOver4).choose_spec.1
  isLUB_realizeFilt := (T.contGtOver hm grpOver pure hGrpOver4).choose_spec.2

open CSys.ClCmp
private def pre : v.T.ClCmp 𝔏 := ⟨v.totalRank_eq_one, v.realize, v.pure, v.rank_realize⟩
theorem subEqBot : v.realize ⊥ = ⊥ := v.pre.subEqBot
theorem intMem (y : L2F 𝔏) : v.isUnitIffEval y ∈ v.B := v.realizeFiltration_mem _
theorem integralEqEq_5 : ClNonemp {n ∈ v.B | v.intE n = 0} :=
  v.closedConvex.eval24 (L2Pt.integralEqEq_5 ⟨L2Pt.o, v.intEqZero⟩) ⟨v.isUnitIffEval 0, v.intMem 0, v.intEq ▸ v.intEqZero⟩
end GeoPlace

end APF
end
end

/- P.M09174 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0

theorem RLat.subStrictBound_5 {L : Type*} [Lattice L] [RLat L] {D : Set L} {x : L}
    (dir : DirectedOn (· ≤ ·) D) (ne : D.Nonempty) (h : IsLUB D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ D, val x - val n < ε := by
  obtain ⟨b, hb, hvAux⟩ := RLat.exIsLUB dir ne
    ⟨val x, Set.forall_mem_image.2 fun a ha => RLat.strictMonotoneLe (h.1 ha)⟩
  obtain rfl : b = x := hb.unique h
  obtain ⟨_, ⟨n, hn, rfl⟩, lt, -⟩ := hvAux.exists_between (sub_lt_self _ hε)
  exact ⟨n, hn, sub_lt_comm.1 lt⟩

namespace CSys
variable {T : CSys}

structure DerMid (T : CSys) (P : Set (T.Sub Unit)) : Prop where
  mem : ∀ n ∈ P, n ∈ T.L Unit
  bdd : ∀ n ∈ P, ∃ φ, T.BddDegA n φ
  sup : ∀ n ∈ P, ∀ n' ∈ P, n ⊔ n' ∈ P
  inf : ∀ n ∈ P, ∀ n' ∈ P, n ⊓ n' ∈ P
  rkEqSm : ∀ n ∈ P, ∀ ϑ, T.scale ϑ n ∈ P
  ne : P.Nonempty

theorem nMem : T.o ∈ T.L Unit := nId T.o ▸ T.pow_mem Unit
theorem lubMem : T.o ∈ T.C Unit := T.L_le_C Unit nMem

theorem BddDegA.mono {n : T.Sub Unit} {φ φ' : ℝ} (h : T.BddDegA n φ) (le : φ ≤ φ') : T.BddDegA n φ' :=
  ⟨(subNonnegLe le lubMem).trans h.1, h.2.trans (subNonnegLe (neg_le_neg le) lubMem)⟩

theorem relEqIntegralEq {ι : Type} [Fintype ι] {S S' : T.Sub ι} (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι)
    (h : S' ≤ S) : (T.rel S S').toReal = T.toLatSys.logIdx S - T.toLatSys.logIdx S' := by
  rw [← comapNeEqInt hS hS', comapNe, T.rel_eq_zero_of_le h, ENNReal.toReal_zero, sub_zero]

theorem shiftE2 (s : ℝ) (x : T.X) : (x.shift s).pt.1 = T.scale (-s) x.pt.1 := by
  rw [T.scale_eq_shift_neg, neg_neg]
  rfl

namespace DerMid
variable {P : Set (T.Sub Unit)} (h : T.DerMid P)
include h

/-- 逐步推得 x ∈ closure {x : T.X | x.pt.1 ∈ P}。 -/
theorem xIndep {x : T.X} {φ : ℝ} (hφ : x.pt.1 ≤ T.scale (-φ) T.o) (ne : ∃ n ∈ P, n ≤ x.pt.1)
    (lub : ∀ b : T.L Unit, (∀ n ∈ P, n ≤ x.pt.1 → n ≤ b.1) → x.pt ≤ b) :
    x ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨n₀, h₀, hLe_70⟩ := ne
  obtain ⟨φ₀, hφ₀⟩ := h.bdd n₀ h₀
  obtain ⟨ψ, hLub, hψ, hEvalEqZero_2⟩ : ∃ ψ, 0 < ψ ∧ φ ≤ ψ ∧ φ₀ ≤ ψ :=
    ⟨max (max φ φ₀) 1, lt_max_of_lt_right one_pos, by simp, by simp⟩
  have bdd : ∀ n, n₀ ≤ n → n ≤ x.pt.1 → T.BddDegA n ψ := fun n h₁ h₂ =>
    ⟨(subNonnegLe hEvalEqZero_2 lubMem).trans (hφ₀.1.trans h₁), (h₂.trans hφ).trans (subNonnegLe (neg_le_neg hψ) lubMem)⟩
  let D : Set (T.L Unit) := {n | n.1 ∈ P ∧ n₀ ≤ n.1 ∧ n.1 ≤ x.pt.1}
  have dir : DirectedOn (· ≤ ·) D := fun a ha b hb =>
    ⟨a ⊔ b, ⟨h.sup _ ha.1 _ hb.1, ha.2.1.trans (le_sup_left : a.1 ≤ a.1 ⊔ b.1), sup_le ha.2.2 hb.2.2⟩,
      le_sup_left, le_sup_right⟩
  have isLUB : IsLUB D x.pt := by
    refine ⟨fun a ha => ha.2.2, fun b hb => lub b fun n hn le => ?_⟩
    have mem : (⟨n ⊔ n₀, h.mem _ (h.sup _ hn _ h₀)⟩ : T.L Unit) ∈ D := ⟨h.sup _ hn _ h₀, le_sup_right, sup_le le hLe_70⟩
    exact (le_sup_left : n ≤ n ⊔ n₀).trans (hb mem)
  have neZeroAux_7 : D.Nonempty := ⟨⟨n₀, h.mem _ h₀⟩, h₀, le_rfl, hLe_70⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, ⟨hn, low, up⟩, lt⟩ :=
    RLat.subStrictBound_5 dir neZeroAux_7 isLUB (by positivity : 0 < ε ^ 2 / (4 * ψ))
  obtain ⟨x', hx'⟩ := mvPId10 n.2 (bdd _ low up)
  rw [← hx'] at hn low up
  refine ⟨x', hn, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  refine (distLeRel x x' (bdd _ hLe_70 le_rfl) (bdd _ low up)).trans_lt ?_
  rw [T.rel_eq_zero_of_le up, relEqIntegralEq x.pt.2 x'.pt.2 up, ENNReal.toReal_zero, add_zero,
    ← lt_div_iff₀' (by positivity), hx']
  exact lt

theorem closureMembership_4 {x x' : T.X} (hx : x.pt.1 ∈ P) (hx' : x'.pt.1 ∈ P) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    geodesicPt x x' τ ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨φ, hφ⟩ := h.bdd _ hx
  obtain ⟨φ', hφ'⟩ := h.bdd _ hx'
  have lub := L2Pt.isLUBGtShift x x' hτ
  have mem : ∀ s : ℝ, (ShiftLat.shift (τ * s) x.pt ⊓ ShiftLat.shift (-(1 - τ) * s) x'.pt).1 ∈ P := fun s =>
    h.inf _ (shiftE2 (τ * s) x ▸ h.rkEqSm _ hx _) _ (shiftE2 (-(1 - τ) * s) x' ▸ h.rkEqSm _ hx' _)
  refine h.xIndep (φ := max φ φ') ?_ ⟨_, mem 0, lub.1 ⟨0, rfl⟩⟩ fun b hb => lub.2 ?_
  · refine @lub.2 ⟨_, hSTendstoMem _ nMem⟩ ?_
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with hs | hs
    · have := x.monotoneGtShift (mul_nonpos_of_nonneg_of_nonpos hτ.1 hs)
      simp only [ShiftLat.shiftEqA] at this
      exact (inf_le_left.trans this).trans (hφ.mono (le_max_left _ _)).2
    · have := x'.monotoneGtShift (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) hs)
      simp only [ShiftLat.shiftEqA] at this
      exact (inf_le_right.trans this).trans (hφ'.mono (le_max_right _ _)).2
  · rintro _ ⟨s, rfl⟩
    exact hb _ (mem s) (lub.1 ⟨s, rfl⟩)

theorem closureMembership_2 : ClNonemp (closure {x : T.X | x.pt.1 ∈ P}) := by
  refine ⟨isClosed_closure, ?_, ?_⟩
  · intro x hx x' hx' τ hτ
    obtain ⟨a, ha, hMemClosureIffSeqLimit_3⟩ := mem_closure_iff_seq_limit.1 hx
    obtain ⟨a', ha', hHaMemClosureIffSeqLimit⟩ := mem_closure_iff_seq_limit.1 hx'
    exact isClosed_closure.mem_of_tendsto (tendstoGt7 hMemClosureIffSeqLimit_3 hHaMemClosureIffSeqLimit tendsto_const_nhds (fun _ => hτ) hτ)
      (.of_forall fun i => h.closureMembership_4 (ha i) (ha' i) hτ)
  · obtain ⟨n, hn⟩ := h.ne
    obtain ⟨φ, hφ⟩ := h.bdd n hn
    obtain ⟨x, hx⟩ := mvPId10 (h.mem n hn) hφ
    exact ⟨x, subset_closure (hx ▸ hn :)⟩

theorem xMemClosure {x : T.X} (hx : x ∈ closure {x : T.X | x.pt.1 ∈ P}) (h0 : T.toLatSys.logIdx x.pt.1 = 0) :
    x ∈ closure {x' ∈ {x : T.X | x.pt.1 ∈ P} | T.toLatSys.logIdx x'.pt.1 = 0} := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 hx
  have rank : ShiftLat.rank (T.L Unit) = 1 := Nat.cast_one
  have intE : Tendsto (fun i => (a i).intE) atTop (𝓝 0) := h0 ▸ (L2Pt.contInt.tendsto x).comp lim
  refine mem_closure_of_tendsto (f := fun i => (a i).shift (-(a i).intE)) (b := atTop) ?_ (.of_forall fun i => ⟨?_, ?_⟩)
  · refine lim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (by simpa using intE.abs))
    refine (sq_le_sq₀ dist_nonneg (abs_nonneg _)).1 ?_
    rw [dist_comm, L2Pt.dist43, rank]
    simp
  · exact (shiftE2 _ _ ▸ h.rkEqSm _ (ha i) _ :)
  · change ((a i).shift (-(a i).intE)).intE = 0
    rw [L2Pt.int9, rank, mul_one, add_neg_cancel]
end DerMid

end CSys
end APF
end
end

/- P.M46329 -/
section
open Set
open scoped NNReal

noncomputable section

namespace APF.GeoPlace.InfSupAssocOfLeSupMemTheory
open CSys CSys.ClCmp
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏) {z z' : L2F 𝔏}

theorem mvPNeIsHom (S : 𝔏) : v.realize S ∈ v.T.C Unit := (v.pure S).1

theorem subMonoLe (S : 𝔏) : v.realize S ≤ v.T.o := nId v.T.o ▸ (v.pure S).2.1

theorem realizeFiltration_mem (z : L2F 𝔏) : (v.realizeFiltration z).pt.1 ∈ v.T.C Unit := v.T.L_le_C _ (v.realizeFiltration z).pt.2

theorem grpOverBound_10 (hz : (range z.step).Finite) (c : ℝ) : v.realize (z.step c) ≤ v.T.scale c (v.realizeFiltration z).pt.1 := by
  have le := (monotoneA c (v.T.scaleC _ _ (mvPNeIsHom v _)) (realizeFiltration_mem v z)).2 ((v.isLUB_realizeFilt z hz).1 (mem_range_self c))
  rwa [← CSys.singleEqMul _ _ (mvPNeIsHom v _), add_neg_cancel, sId (mvPNeIsHom v _)] at le

theorem grpOverBound_3 (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.realizeFiltration z).pt.1 ≤ v.T.scale (-M) (v.realize (z.step c)) ⊔ v.T.scale (-c) v.T.o := by
  have hs := L2F.stepA2 hz
  obtain ⟨R, -, -, top⟩ := hs.filterLePow
  refine ⟨max M₀ R, le_max_left _ _, (v.isLUB_realizeFilt z hz).2 (forall_mem_range.2 fun β => ?_)⟩
  rcases le_total β c with h₁ | h₁
  · exact (((monotoneA _ (mvPNeIsHom v _) CSys.lubMem).2 (subMonoLe v _)).trans
      (subNonnegLe (neg_le_neg h₁) CSys.lubMem)).trans le_sup_right
  rcases le_total β R with h₂ | h₂
  · exact (((monotoneA _ (mvPNeIsHom v _) (mvPNeIsHom v _)).2 (v.realize.monotone (hs.anti h₁))).trans
      (subNonnegLe (neg_le_neg (h₂.trans (le_max_right _ _))) (mvPNeIsHom v _))).trans le_sup_left
  · rw [top β h₂, v.subEqBot, subEqBot4]
    exact bot_le

theorem grpOverBound_11 (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.scale c (v.realizeFiltration z).pt.1 ≤ v.T.subA φ (v.realize (z.step (c - φ))) := by
  obtain ⟨M, hM, le⟩ := grpOverBound_3 v hz (c - φ) c
  set S := v.realize (z.step (c - φ))
  have hS : S ∈ v.T.C Unit := mvPNeIsHom v _
  have ho : v.T.o ∈ v.T.C Unit := CSys.lubMem
  have exMatFull := (monotoneA c (realizeFiltration_mem v z) ((v.T.C Unit).sup_mem (v.T.scaleC _ _ hS) (v.T.scaleC _ _ ho))).2 le
  rw [supMemHSEq _ (v.T.scaleC _ _ hS) (v.T.scaleC _ _ ho), ← CSys.singleEqMul _ _ hS, ← CSys.singleEqMul _ _ ho,
    show c + -M = -(M - c) by ring, show c + -(c - φ) = φ by ring] at exMatFull
  have pure := pureNonnegEq (v.pure (z.step (c - φ))) (sub_nonneg.2 hM)
  rw [neg_zero, sId ho, sId hS] at pure
  refine (inf_le_inf_left _ exMatFull).trans_eq ?_
  rw [← inf_sup_assoc_of_le _ (v.T.scale_le φ hφ _ ho), inf_comm, pure, subA, nId]

theorem relLeDist_4 (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    (v.T.rel (v.realize (z.step c)) (v.T.subA φ (v.realize (z'.step (c - φ))))).toReal ≤ dist (v.realizeFiltration z) (v.realizeFiltration z') := by
  refine le_trans (ENNReal.toReal_mono (v.T.toLatSys.relNe (v.realizeFiltration z).pt (v.realizeFiltration z').pt) ?_) (relLeDist2 _ _)
  calc v.T.rel (v.realize (z.step c)) (v.T.subA φ (v.realize (z'.step (c - φ))))
      ≤ v.T.rel (v.realize (z.step c)) (v.realize (z.step c) ⊓ v.T.scale c (v.realizeFiltration z').pt.1) :=
        v.T.relBd _ ((inf_le_inf_right _ (subMonoLe v _)).trans (grpOverBound_11 v hz' c hφ))
    _ = v.T.rel (v.realize (z.step c)) (v.T.scale c (v.realizeFiltration z').pt.1) := v.T.rel_inf _ _
    _ ≤ v.T.rel (v.T.scale c (v.realizeFiltration z).pt.1) (v.T.scale c (v.realizeFiltration z').pt.1) := v.T.relBd3 (grpOverBound_10 v hz c) _
    _ = v.T.rel (v.realizeFiltration z).pt.1 (v.realizeFiltration z').pt.1 := relEqReal c (realizeFiltration_mem v z) (realizeFiltration_mem v z')

end APF.GeoPlace.InfSupAssocOfLeSupMemTheory
end
end

/- P.M38995 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0

namespace CSys
variable {T : CSys} {A B n : T.Sub Unit}

theorem relDistinct_21 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : T.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin A hA).1, (T.fin B hB).2⟩) (T.relBd2 A _ B)

theorem aEqB_25 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) (h : A ≤ B)
    (hvAux : T.toLatSys.logIdx B ≤ T.toLatSys.logIdx A) : A = B := by
  have le : (⟨A, hA⟩ : T.L Unit) ≤ ⟨B, hB⟩ := h
  exact congrArg Subtype.val (le.eq_or_lt.resolve_right fun lt => (T.strictGtInt Unit lt).not_ge hvAux)

theorem aLeB3 (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) : A ≤ B := by
  refine T.strict ((ENNReal.toReal_eq_zero_iff _).1 ?_ |>.resolve_right hfin)
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using h ε hε) ENNReal.toReal_nonneg

theorem relEq_78 (hn : n ∈ T.L Unit) {ε : ℝ} (hε : 0 ≤ ε) : (T.rel (T.scale (-ε) n) n).toReal = ε := by
  have hC := T.L_le_C _ hn
  have le : n ≤ T.scale (-ε) n := (sId hC).ge.trans (subNonnegLe (by linarith) hC)
  have := comapNeEqInt (hSTendstoMem (-ε) hn) hn
  rw [comapNe, T.rel_eq_zero_of_le le, intE6 _ hn] at this
  simpa using this

theorem aLeN (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.scale (-ε) n) : A ≤ n := by
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.scale (-ε) n) n := fun ε hε =>
    (T.relBd2 A _ n).trans (by rw [T.rel_eq_zero_of_le (h ε hε), zero_add])
  have fin := fun ε => relDistinct_21 (hSTendstoMem (-ε) hn) hn
  exact aLeB3 (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε =>
    (ENNReal.toReal_mono (fin ε) (key ε hε)).trans (relEq_78 hn hε.le).le

theorem BddDegA.rkEqSm {φ : ℝ} (h : T.BddDegA n φ) (hn : n ∈ T.C Unit) (t : ℝ) : T.BddDegA (T.scale t n) (φ + |t|) := by
  have ho := fun s => T.scaleC s _ (lubMem (T := T))
  constructor
  · refine (subNonnegLe (show t + φ ≤ _ by linarith [le_abs_self t]) lubMem).trans ?_
    rw [singleEqMul _ _ lubMem]
    exact (monotoneA t (ho _) hn).2 h.1
  · refine le_trans ?_ (subNonnegLe (show _ ≤ t + -φ by linarith [neg_abs_le t]) lubMem)
    rw [singleEqMul _ _ lubMem]
    exact (monotoneA t hn (ho _)).2 h.2
end CSys

namespace GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏) {y : L2F 𝔏} {R φ δ : ℝ}

theorem grpOverBound_3 (hy : y.LowS R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.scale (-β) (v.realize (y.step β)) ≤ n) : (v.realizeFiltration y).pt.1 ≤ n := by
  refine CSys.aLeB3 (CSys.relDistinct_21 (v.realizeFiltration y).pt.2 hn) fun δ hδ => ?_
  have le : (v.realizeFiltration (y.discretize δ 0 hδ)).pt.1 ≤ n := by
    refine (v.isLUB_realizeFilt _ (hy.rangeInlBound_2 hδ)).2 ?_
    rintro _ ⟨β, rfl⟩
    exact ((CSys.monotoneA _ (v.pure _).1 (v.pure _).1).2 (v.realize.mono (L2F.stepBoundAux_7 y hδ β))).trans (h β)
  have h₁ : v.T.rel (v.realizeFiltration y).pt.1 n ≤ v.T.rel (v.realizeFiltration y).pt.1 (v.realizeFiltration (y.discretize δ 0 hδ)).pt.1 :=
    (v.T.relBd2 _ _ n).trans (by rw [v.T.rel_eq_zero_of_le le, add_zero])
  have h₂ := v.lipschitzWith5.dist_le_mul y (y.discretize δ 0 hδ)
  have h₃ := L2F.distLeMul (θ := 0) hδ y
  rw [v.totalRank_eq_one, Real.sqrt_one, mul_one] at h₃
  rw [NNReal.coe_one, one_mul] at h₂
  exact (ENNReal.toReal_mono (CSys.relDistinct_21 (v.realizeFiltration y).pt.2 (v.realizeFiltration _).pt.2) h₁).trans
    ((CSys.relLeDist2 _ _).trans (h₂.trans h₃))

theorem distSubSelf (y y' : L2F 𝔏) {n} (h0 : v.intE n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n L2Pt.o := by
  have h := (v.intgIdL y y').2.2.2.2 n L2Pt.o h0 v.intEqZero
  rw [v.valEqZero16, v.valEqZero16, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (L2F.distBound_103 v.totalRank_eq_one y y') dist_nonneg)

theorem distH0 (y : L2F 𝔏) {n n'} (h0 : v.intE n = 0) (h0Aux : v.intE n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * radius y * dist n n' := by
  have zero : ∀ n, v.b 0 n = 0 := fun n => by simpa using v.natAbsEqMul 0 0 0 n
  have h := (v.intgIdL y 0).2.2.2.2 n n' h0 h0Aux
  rw [zero, zero, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (L2F.distBound_103 v.totalRank_eq_one y 0) dist_nonneg)

theorem grpOverEqZero_3 (n : v.T.toLatSys.X) : v.T.limTop2 (v.realize ⊥) n.pt.1 = 0 := by
  rw [v.subEqBot, CSys.subEqZero2 n.pt.2]

theorem grpOverEqZero_4 {n : v.T.toLatSys.X} (h0 : v.intE n = 0) : v.T.limTop2 (v.realize ⊤) n.pt.1 = 0 := by
  have := CSys.card6 (ι := Unit) n.pt.2
  rw [CSys.nId] at this
  have htop : v.realize ⊤ = v.T.o :=
    CSys.ClCmp.subE2 (T := v.T) (𝔏 := 𝔏) ⟨v.totalRank_eq_one, v.realize, v.pure, v.rank_realize⟩
  rw [htop, this]
  exact mul_eq_zero_of_right _ h0

theorem grpOverClosed {n : v.T.toLatSys.X} (hb : v.T.BddDegA n.pt.1 φ) {S S' : 𝔏} (h : S ≤ S') :
    |v.T.limTop2 (v.realize S') n.pt.1 - v.T.limTop2 (v.realize S) n.pt.1| ≤ φ * (val S' - val S) := by
  rw [← v.rank_realize, ← v.rank_realize]
  exact CSys.subLeMul_2 (v.pure S) (v.pure S') (v.realize.mono h) n.pt.2 hb

/-- 以 δ * (2 * dist n L2Pt.o + φ) 为上界。 -/
theorem iocGrpOver (hy : y.LowS R) (hδ : 0 < δ) (hφ : 0 ≤ φ) {n : v.T.toLatSys.X} (h0 : v.intE n = 0)
    (hb : v.T.BddDegA n.pt.1 φ) {C : ℤ → 𝔏} (low : ∀ i : ℤ, y.step ((i + 1 : ℤ) * δ) ≤ C i)
    (high : ∀ i : ℤ, C i ≤ y.step (i * δ)) {K : ℕ} (hK : R + δ ≤ K * δ) :
    |v.b y n - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limTop2 (v.realize (C i)) n.pt.1| ≤
      δ * (2 * dist n L2Pt.o + φ) := by
  have h₁ := v.distSubSelf y (y.discretize δ 0 hδ) h0
  have h₂ := L2F.distLeMul (θ := 0) hδ y
  rw [v.totalRank_eq_one, Real.sqrt_one, mul_one] at h₂
  rw [v.grpOver2 _ (hy.rangeInlBound_2 hδ) n h0, hy.inlBoundEqIoc hδ (fun S => v.T.limTop2 (v.realize S) n.pt.1)
    (v.grpOverEqZero_3 n) (v.grpOverEqZero_4 h0) hK] at h₁
  have h₃ : |∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limTop2 (v.realize (y.step (i * δ))) n.pt.1 -
      ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limTop2 (v.realize (C i)) n.pt.1| ≤ φ := by
    have rangeEqSub := iocEqAdd (fun i => val (y.step (i * δ))) (-K) (2 * K)
    rw [show -(K : ℤ) + (2 * K : ℕ) = K by push_cast; ring] at rangeEqSub
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, φ * (val (y.step (i * δ)) - val (y.step ((i + 1 : ℤ) * δ))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ =>
            (v.grpOverClosed hb (high i)).trans <|
              mul_le_mul_of_nonneg_left (sub_le_sub_left (RLat.strictMonotoneLe (low i)) _) hφ
      _ ≤ φ := by
          rw [← Finset.mul_sum, rangeEqSub]
          refine mul_le_of_le_one_right hφ ?_
          linarith [CRL.leTopNonnegLe (y.step ((-K + 1 : ℤ) * δ)), CRL.padicNonneg (y.step ((K + 1 : ℤ) * δ)),
            v.totalRank_eq_one]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hδ.le
  rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, mul_sub] at h₄
  have h₅ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := n) (y := L2Pt.o))
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₄).trans ?_)
  linarith
end GeoPlace

end APF
end
end

/- P.M50673 -/
section
open scoped ENNReal
noncomputable section
namespace APF.EvalNeZero
open SMS SMS.Sub
variable (A : AGG) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem comapSubmodEqBot_9 [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.toSMS.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) :
    X ⊓ comap (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have hK := (A.pl ℓ).T.inf_comap_mem_C (q • (1 : Matrix ι ι ℤ)) X hX ⊥ ((A.pl ℓ).T.bot_mem' ι)
  refine le_bot_iff.1 ((iffStrictSub (padicValInt ℓ q) hK ((A.pl ℓ).T.bot_mem' ι)).1 ?_)
  rw [← A.map_smul_eq_scale_padicValInt ℓ _ hK q hq, subEqBot4]
  exact comapSmIff3.2 inf_le_right
theorem comapSubmodEqBot_6 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X : (A.pl ℓ).T.toSMS.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ comap t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, e⟩ := mulEqFactorial_2 ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (comapSubmodEqBot_9 A ℓ hq hX).le)
  rw [← e, ← comapEqV]
  exact monotoneSetoid t bot_le
theorem relEq_60 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X Y : (A.pl ℓ).T.toSMS.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.rel31 t (comapSubmodEqBot_6 A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))

variable [DecidableEq ι]
theorem injectiveMulVec_5 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := fun v w h =>
  sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hp (by rw [Matrix.mulVec_sub, h, sub_self]))
theorem relEq_35 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.toSMS.Sub ι} (hY : Y ∈ (A.pl ℓ).T.C ι)
    (h : Y ≤ (A.pl ℓ).T.o.pow ι) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) + (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (monoE p h) (arMemLe p _),
    relEq_60 A ℓ (injectiveMulVec_5 hp) (hSSIdMem _) hY]
theorem relEqPadicValInt_2 {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.map_smul_eq_scale_padicValInt ℓ _ (hSSIdMem _) q hq, relEqReal22 _ (Nat.cast_nonneg _)]
  simp
theorem matrixEq_650 {R : Type} [CommRing R] {M : SMS.{0} R} (U : M.Sub Unit) (i : ι) (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).comap (mat76 R fun _ => i) := by
  have hact : ∀ x : ι → M.W,
      arAct M.W (Matrix.diagonal (Function.update 1 i q)) x = Function.update x i (q • x i) := fun x => by
    funext k
    by_cases hk : k = i <;> simp [arEqSum, Matrix.diagonal_apply, hk]
  refine le_antisymm (le_inf (arMemLe _ _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun _ => x i, evalSm3.2 fun _ => evalSm3.1 hx i, ?_⟩
    funext u
    simp [actE, arAct19, hact]
  · rintro y ⟨hy, z, hz, e⟩
    refine ⟨Function.update y i (z ()), evalSm3.2 fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · simpa [hk] using evalSm3.1 hz ()
      · simpa [hk] using evalSm3.1 hy k
    · have := congrFun e ()
      simp only [actE, arEqEval, arAct19, Pi.smul_apply] at this
      simp [hact, this]
/-- 改写后证明左端表达式等于 (padicValInt ℓ p.det : ℕ)。 -/
theorem relEqPadicValInt {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) = (padicValInt ℓ p.det : ℕ) := by
  have := Fact.mk ℓ.2
  have hmul : ∀ a b : Matrix ι ι ℤ, a.det ≠ 0 →
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map (a * b)) =
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a) +
          (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map b) := fun a b ha => by
    rw [← hIdL, relEq_35 A ℓ ha ((A.pl ℓ).T.map_mem_C b _ (hSSIdMem _)) (arMemLe b _)]
  refine hdiagDiagonal (fun p => (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
    (padicValInt ℓ p.det : ℕ)) ?_ (fun i q hq => ?_) (fun i j c hij => ?_) (fun a b ha hb h h' => ?_)
    (fun c a hc ha h h' => ?_) hp
  · simp [Sub.matEqS, MSys.relEqZero2]
  · have hsplit : mat76 ℤ (fun _ : Unit => i) * (mat76 ℤ fun _ : Unit => i).transpose = 1 :=
      matEqOne21 (Function.injective_of_subsingleton _)
    rw [matrixEq_650, MSys.rel_inf, ← MSys.rel6, powEqObj hsplit, relEqPadicValInt_2 A ℓ hq]
    simp [Finset.prod_update_of_mem]
  · have hinv : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
    simp [powEqObj hinv, MSys.relEqZero2, Matrix.det_transvection_of_ne i j hij]
  · rw [hmul a b ha, h, h', Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have hc' : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hc
    rw [← one_mul a, ← smul_mul_assoc, hmul _ a hc', h, Matrix.det_mul, padicValInt.mul hc' ha, Nat.cast_add] at h'
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 h'

end APF.EvalNeZero
end
end

/- P.M39454 -/
section
section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF

section Tower
variable {K K' W : Type} [Field K] [Field K'] [Algebra K K'] [AddCommGroup W] [Module K' W]
  [Module K W]
  [IsScalarTower K K' W] {ι κ : Type}

theorem arithmeticActionEqAlgebraMap [Fintype ι] (t : Matrix κ ι K) (x : ι → W) :
    arAct W (t.map (algebraMap K K')) x = arAct W t x := by
  funext k
  simp only [arEqSum, Matrix.map_apply, algebraMap_smul]

theorem arithmeticActionEqRestrictScalars [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (ι → W)) :
    (B.map (arAct W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).map (arAct W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, arithmeticActionEqAlgebraMap]

theorem comapEqRestrictScalars_2 [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (κ → W)) :
    (B.comap (arAct W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).comap (arAct W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, arithmeticActionEqAlgebraMap]

theorem comapEqRestrictScalars (f : κ → ι) (B : Submodule K' (κ → W)) :
    (B.comap (LinearMap.funLeft K' W f)).restrictScalars K =
      (B.restrictScalars K).comap (LinearMap.funLeft K W f) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap]
  exact Iff.rfl
end Tower

theorem algebraMapEq_161 {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}
    (t : Matrix κ ι ℤ) :
    (matZ K t).map (algebraMap K K') = matZ K' t := by
  ext k i
  simp

section Restrict
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] (M : FMS.{0} K')

abbrev compHomAlgebraMap : Module K M.W := Module.compHom M.W (algebraMap K K')

private abbrev fieldProjectionType39454 {T : Sort*} (_ : T) := T
local instance fieldProjection39454Aux1Part0 : fieldProjectionType39454 @compHomAlgebraMap := @compHomAlgebraMap

theorem ofAlgebraMapSmul : IsScalarTower K K' M.W := IsScalarTower.of_algebraMap_smul fun _ _ => rfl

local instance fieldProjection39454Aux2Part0 : fieldProjectionType39454 @ofAlgebraMapSmul := @ofAlgebraMapSmul

def submodAux_465 (ι : Type) : Set (Submodule K (ι → M.W)) := {A | ∃ B ∈ M.D ι, B.restrictScalars K = A}

theorem submodAux_491 : SmBotInfBotMem K M.W (submodAux_465 K M) where
  bot_mem ι _ := ⟨⊥, M.bot_mem ι, by simp⟩
  inf_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊓ B, M.inf_mem hA hB, Submodule.restrictScalars_inf K A B⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊔ B, M.sup_mem hA hB, Submodule.restrictScalars_sup K A B⟩
  map_mem t := by
    rintro A ⟨B, hB, rfl⟩
    exact ⟨_, M.map_mem (t.map (algebraMap K K')) hB, arithmeticActionEqRestrictScalars t B⟩
  aMemComap t := by
    rintro B ⟨C, hC, rfl⟩
    exact ⟨_, M.comap_mem (t.map (algebraMap K K')) hC, comapEqRestrictScalars_2 t C⟩

def submodSystem_22 : SMS.{0} K := SMS.srMap M.W (submodAux_465 K M) (submodAux_491 K M)

theorem restrictScalarsEqA {ι : Type} {A : Submodule K (ι → M.W)} (h : A ∈ (submodSystem_22 K M).D ι) :
    ∃ B ∈ M.D ι, B.restrictScalars K = A := h

def subSubmodSystem_3 (ι : Type) [Fintype ι] : M.Sub ι ≃o (submodSystem_22 K M).Sub ι where
  toFun B := ⟨B.1.restrictScalars K, B.1, B.2, rfl⟩
  invFun A := ⟨(restrictScalarsEqA K M A.2).choose, (restrictScalarsEqA K M A.2).choose_spec.1⟩
  left_inv B := Subtype.ext <| Submodule.restrictScalars_injective K _ _
    (show ∃ C ∈ M.D ι, C.restrictScalars K =
        B.1.restrictScalars K from ⟨B.1, B.2, rfl⟩).choose_spec.2
  right_inv A := Subtype.ext (restrictScalarsEqA K M A.2).choose_spec.2
  map_rel_iff' := Iff.rfl

variable {K M} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem algebraMapEq_220 (t : Matrix κ ι K) (B : M.Sub ι) :
    subSubmodSystem_3 K M κ (B.map (t.map (algebraMap K K'))) = (subSubmodSystem_3 K M ι B).map t :=
  Subtype.ext (arithmeticActionEqRestrictScalars t B.1)

theorem comapSubmodEq_68 (t : Matrix κ ι K) (B : M.Sub κ) :
    subSubmodSystem_3 K M ι (B.comap (t.map (algebraMap K K'))) = (subSubmodSystem_3 K M κ B).comap t :=
  Subtype.ext (comapEqRestrictScalars_2 t B.1)

theorem algebraMapEq_236 (t : Matrix κ ι K) (A : (submodSystem_22 K M).Sub ι) :
    (subSubmodSystem_3 K M κ).symm (A.map t) =
        ((subSubmodSystem_3 K M ι).symm A).map (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, algebraMapEq_220, OrderIso.apply_symm_apply]

theorem comapSubmodEq_76 (t : Matrix κ ι K) (A : (submodSystem_22 K M).Sub κ) :
    (subSubmodSystem_3 K M ι).symm (A.comap t) =
        ((subSubmodSystem_3 K M κ).symm A).comap (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, comapSubmodEq_68, OrderIso.apply_symm_apply]

theorem directSumSubmodsEq_13 (B : M.Sub ι) (C : M.Sub κ) :
    subSubmodSystem_3 K M (ι ⊕ κ) (B.directSum C) = (subSubmodSystem_3 K M ι B).directSum (subSubmodSystem_3 K M κ C) :=
  Subtype.ext <| by
    show (APF.directSum B.1 C.1).restrictScalars K =
        APF.directSum (B.1.restrictScalars K) (C.1.restrictScalars K)
    simp only [APF.directSum, Submodule.restrictScalars_inf, comapEqRestrictScalars]

theorem submodSystemEq_39 {J : Type} [Fintype J] (B : J → M.Sub ι) :
    subSubmodSystem_3 K M (ι × J) (SMS.Sub.pi B) = SMS.Sub.pi fun j => subSubmodSystem_3 K M ι (B j) :=
  Subtype.ext <| by
    show (⨅ j, (B j).1.comap (LinearMap.funLeft K' M.W fun i => (i, j))).restrictScalars K =
      ⨅ j, ((B j).1.restrictScalars K).comap (LinearMap.funLeft K M.W fun i => (i, j))
    simp only [Submodule.restrictScalars_iInf, comapEqRestrictScalars]

variable (K M) in
abbrev relAux_12 {ι : Type} [Fintype ι] (A B : (submodSystem_22 K M).Sub ι) : ℝ≥0∞ :=
  M.rel ((subSubmodSystem_3 K M ι).symm A) ((subSubmodSystem_3 K M ι).symm B)

variable (K M) in
theorem submodSystemRel_5 : SMSMap2 (submodSystem_22 K M) (relAux_12 K M) where
  relEqZero h := M.rel_eq_zero_of_le ((subSubmodSystem_3 K M _).symm.monotone h)
  hRelE A B := by simp only [relAux_12, map_inf, M.rel_inf]
  rel_add h h' := M.rel_add ((subSubmodSystem_3 K M _).symm.monotone h)
      ((subSubmodSystem_3 K M _).symm.monotone h')
  rel_map t A B := by
    simp only [relAux_12, map_sup, algebraMapEq_236, comapSubmodEq_76]
    exact M.rel_map _ _ _

variable (K M) in
theorem submodSystemRel_3 : StrictMap2 (MSys.srMap (submodSystem_22 K M) (relAux_12 K M)
    (submodSystemRel_5 K M)) where
  strict h := (subSubmodSystem_3 K M _).symm.le_iff_le.1 (M.strict h)
  complete :=
    ⟨fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.up (fun n => (subSubmodSystem_3 K M _).symm (A n))
        ((subSubmodSystem_3 K M _).symm.monotone.comp hA) h
      exact ⟨subSubmodSystem_3 K M _ B, fun n => by simpa [relAux_12] using le n, by
          simpa [relAux_12] using lim⟩,
    fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.down (fun n => (subSubmodSystem_3 K M _).symm (A n))
        ((subSubmodSystem_3 K M _).symm.monotone.comp_antitone hA) h
      exact ⟨subSubmodSystem_3 K M _ B, fun n => by simpa [relAux_12] using le n, by
          simpa [relAux_12] using lim⟩⟩
  fin := by simpa [relAux_12] using M.fin

variable (K M) in
def submodSystemRel_2 : FMS.{0} K :=
  FMS.srMap (MSys.srMap (submodSystem_22 K M) (relAux_12 K M) (submodSystemRel_5 K M))
      (submodSystemRel_3 K M)

variable (K M) in
def subAux_143 (ι : Type) [Fintype ι] : M.Sub ι ≃o (submodSystemRel_2 K M).Sub ι := subSubmodSystem_3 K M ι

theorem algebraMapEq_288 (t : Matrix κ ι K) (B : M.Sub ι) :
    subAux_143 K M κ (B.map (t.map (algebraMap K K'))) = (subAux_143 K M ι B).map t :=
  algebraMapEq_220 t B

theorem comapSubmodEq_56 (t : Matrix κ ι K) (B : M.Sub κ) :
    subAux_143 K M ι (B.comap (t.map (algebraMap K K'))) = (subAux_143 K M κ B).comap t :=
  comapSubmodEq_68 t B

theorem algebraMapEq_223 (t : Matrix κ ι K) (A : (submodSystemRel_2 K M).Sub ι) :
    (subAux_143 K M κ).symm (A.map t) =
        ((subAux_143 K M ι).symm A).map (t.map (algebraMap K K')) :=
  algebraMapEq_236 t A

theorem comapSubmodEq_77 (t : Matrix κ ι K) (A : (submodSystemRel_2 K M).Sub κ) :
    (subAux_143 K M ι).symm (A.comap t) =
        ((subAux_143 K M κ).symm A).comap (t.map (algebraMap K K')) :=
  comapSubmodEq_76 t A

theorem directSumSubmodsEq_15 (B : M.Sub ι) (C : M.Sub κ) :
    subAux_143 K M (ι ⊕ κ) (B.directSum C) = (subAux_143 K M ι B).directSum (subAux_143 K M κ C) :=
  directSumSubmodsEq_13 B C

theorem submodSystemEq_49 {J : Type} [Fintype J] (B : J → M.Sub ι) :
    subAux_143 K M (ι × J) (SMS.Sub.pi B) = SMS.Sub.pi fun j => subAux_143 K M ι (B j) :=
  submodSystemEq_39 B

theorem relToReal_3 (A : (submodSystemRel_2 K M).Sub ι) :
    FMS.rank (M := submodSystemRel_2 K M) A = FMS.rank ((subAux_143 K M ι).symm A) := by
  show (M.rel ((subSubmodSystem_3 K M ι).symm A) ((subSubmodSystem_3 K M ι).symm ⊥)).toReal = _
  rw [map_bot]
  rfl

theorem orderIsoSymmApplyApply (B : M.Sub ι) : FMS.rank (M := submodSystemRel_2 K M) (subAux_143 K M ι B) =
    FMS.rank B := by
  rw [relToReal_3, OrderIso.symm_apply_apply]

theorem submodSystemEq_46 {ρ : Type} [Fintype ρ] (v : Matrix ρ κ K) (U : κ → M.Sub Unit) :
    (⨆ i, SMS.Sub.colImage (fun r => v r i) (subAux_143 K M Unit (U i)) : (submodSystemRel_2 K M).Sub ρ) =
      subAux_143 K M ρ (⨆ i, SMS.Sub.colImage (fun r => v.map (algebraMap K K') r i) (U i)) := by
  rw [FMS.sms2 (M := submodSystemRel_2 K M) v fun i => subAux_143 K M Unit (U i),
    FMS.sms2 (M := M) (v.map (algebraMap K K')) U, ← submodSystemEq_49, ← algebraMapEq_288]
  rfl

/-- 用秩定义 appToFun_2。 -/
def appToFun_2 {G : Type} [Group G] (a : FMS.AppD G M) : FMS.AppD G (submodSystemRel_2 K M) where
  hom g :=
    { app ι _ :=
        { toFun A := subAux_143 K M ι ((a.hom g).app ι ((subAux_143 K M ι).symm A))
          map_sup' A B := by simp only [map_sup]
          map_inf' A B := by simp only [map_inf]
          map_top' := by simp only [map_top]
          map_bot' := by simp only [map_bot] }
      app_map t A := by
        show subAux_143 K M _ ((a.hom g).app _ ((subAux_143 K M _).symm (A.map t))) =
          (subAux_143 K M _ ((a.hom g).app _ ((subAux_143 K M _).symm A))).map t
        rw [algebraMapEq_223, (a.hom g).app_map, algebraMapEq_288]
      app_comap t A := by
        show subAux_143 K M _ ((a.hom g).app _ ((subAux_143 K M _).symm (A.comap t))) =
          (subAux_143 K M _ ((a.hom g).app _ ((subAux_143 K M _).symm A))).comap t
        rw [comapSubmodEq_77, (a.hom g).app_comap, comapSubmodEq_56] }
  one ι _ A := by
    show subAux_143 K M ι ((a.hom 1).app ι ((subAux_143 K M ι).symm A)) = A
    rw [a.one, OrderIso.apply_symm_apply]
  mul g h ι _ A := by
    show subAux_143 K M ι ((a.hom (g * h)).app ι ((subAux_143 K M ι).symm A)) =
      subAux_143 K M ι ((a.hom g).app ι ((subAux_143 K M ι).symm
        (subAux_143 K M ι ((a.hom h).app ι ((subAux_143 K M ι).symm A)))))
    rw [a.mul, OrderIso.symm_apply_apply]
  logAbs g ι _ A := by
    show FMS.rank (M := submodSystemRel_2 K M)
        (subAux_143 K M ι ((a.hom g).app ι ((subAux_143 K M ι).symm A))) = _
    rw [orderIsoSymmApplyApply, a.logAbs, relToReal_3]

end Restrict

section Reduction
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] {A : GsGeo ℚ} {T : CSys}
  {b : ClPure A.M T}

/-- 改写后证明关于r.res.SubTopPair的断言。 -/
theorem resMonotone (r : NumRk A b K') :
    r.res.SubTopPair (submodSystemRel_2 K r.res.M)
        ⟨subAux_143 K r.res.M Unit, (subAux_143 K r.res.M Unit).monotone⟩
      (appToFun_2 (⟨r.res.act, r.res.rank_act⟩ : FMS.AppD (renamingGroup MAI) r.res.M)) where
  logAbs := orderIsoSymmApplyApply
  top := (subAux_143 K r.res.M Unit).map_top
  act g S := by
    show subAux_143 K _ Unit ((r.res.act.hom g).app Unit
        ((subAux_143 K _ Unit).symm (subAux_143 K _ Unit S))) = _
    rw [OrderIso.symm_apply_apply]
    rfl
  pair _ _ _ _ a a' := by
    show FMS.rank (subAux_143 K _ Unit _ ⊓ subAux_143 K _ Unit _) = FMS.rank _
    rw [← map_inf, orderIsoSymmApplyApply]
  power c _ _ _ _ v x a hx := by
    show FMS.rank (M := submodSystemRel_2 K r.res.M)
        (⨆ i, SMS.Sub.colImage (fun k => v k i) (subAux_143 K _ Unit _)) =
      FMS.rank (M := submodSystemRel_2 K r.res.M)
          (⨆ i, SMS.Sub.colImage (fun k => v k i) (subAux_143 K _ Unit _))
    rw [submodSystemEq_46, submodSystemEq_46, orderIsoSymmApplyApply, orderIsoSymmApplyApply]
    exact r.res.power c (v.map (algebraMap K K')) x a hx

/-- 给出 resResMonotone 的逐点定义。 -/
def resResMonotone (r : NumRk A b K') : NumRk A b K where
  res := (resMonotone K r).cardE
  red {ι} _ := ⟨fun S => subAux_143 K r.res.M ι (r.red S), fun _ _ h =>
      (subAux_143 K r.res.M ι).monotone (r.red.monotone h)⟩
  finrankBoundPolynomialIdentity S := (orderIsoSymmApplyApply _).trans (r.finrankBoundPolynomialIdentity S)
  polynomialIdentityMemResidueField x a hx := congrArg (subAux_143 K r.res.M Unit) (r.polynomialIdentityMemResidueField x a hx)
  polynomialIdentityEqFinrankBound g ι _ S := by
    show subAux_143 K _ ι (r.red _) = subAux_143 K _ ι ((r.res.act.hom g).app ι
      ((subAux_143 K _ ι).symm (subAux_143 K _ ι (r.red S))))
    rw [OrderIso.symm_apply_apply, r.polynomialIdentityEqFinrankBound]
  poly3 S S' := by
    show subAux_143 K _ _ (r.red (S.directSum S')) =
        (subAux_143 K _ _ (r.red S)).directSum (subAux_143 K _ _ (r.red S'))
    rw [r.poly3, directSumSubmodsEq_15]
  polyIdBd t S := by
    obtain ⟨le, rel⟩ := r.polyIdBd t S
    have e : (subAux_143 K r.res.M _ (r.red S)).map (matZ K t) =
        subAux_143 K r.res.M _ ((r.red S).map (matZ K' t)) := by
      rw [← algebraMapEq_288, algebraMapEq_161]
    refine ⟨?_, ?_⟩
    · show (subAux_143 K r.res.M _ (r.red S)).map (matZ K t) ≤
          subAux_143 K r.res.M _ (r.red _)
      rw [e]
      exact (subAux_143 K r.res.M _).monotone le
    · show (submodSystemRel_2 K r.res.M).rel (subAux_143 K r.res.M _ (r.red _))
        ((subAux_143 K r.res.M _ (r.red S)).map (matZ K t)) ≤ _
      rw [e]
      show r.res.M.rel ((subAux_143 K r.res.M _).symm (subAux_143 K r.res.M _ _))
        ((subAux_143 K r.res.M _).symm (subAux_143 K r.res.M _ _)) ≤ _
      rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
      exact rel

end Reduction

/-- 用维数定义 resRed_3。 -/
def resRed_3 (A : AGG) (P : Nat.Primes) : NumRk A.toGsGeo (A.grpPrimes2 P) (AlgClosZMod P) where
  res := A.res P
  red := A.red P
  finrankBoundPolynomialIdentity := A.rank_red P
  polynomialIdentityMemResidueField := A.red_step_F P
  polynomialIdentityEqFinrankBound := A.red_act P
  poly3 := A.red_directSum P
  polyIdBd := A.map_red_le_and_rel_le P

end Arithmetic.AllDegreesForm

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF

theorem leftMulMatrixEq_3 {K F n : Type} [Field K] [Field F] [Algebra K F] [Fintype n]
    [DecidableEq n]
    (b : Module.Basis n K F) (φ : F ≃ₐ[K] F) (x : F) :
    Algebra.leftMulMatrix (b.map φ.toLinearEquiv) (φ x) = Algebra.leftMulMatrix b x := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, ← map_mul]

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

def baseChangeHomImpl {M : FMS.{0} K} {N : FMS.{0} K'} (B : FMS.BaseChange M N) (ι : Type)
    [Fintype ι] :
    M.Sub ι →o N.Sub ι :=
  ⟨B.app ι, OrderHomClass.mono _⟩

theorem relEq_63 {M : FMS.{0} K} {N : FMS.{0} K'} (B : FMS.BaseChange M N) {ι : Type}
    [Fintype ι]
    (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [FMS.relEqReal2, RLat.rel, FMS.subCardEq, ← InfHomClass.map_inf, B.hSubGt]

variable [Algebra.IsAlgebraic K K']

theorem val51 (A : GsGeo K) {N : FMS.{0} K'} (B : FMS.BaseChange A.M N)
    {b : FMS.AppD (renamingGroup MAI) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.SubTopPair N (baseChangeHomImpl B Unit) b where
  logAbs := B.hSubGt Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.hSubGt Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (PathP.listSum (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem appCard [Fintype K] {M : FMS.{0} K} {N : FMS.{0} K'}
    (B : FMS.BaseChange M N)
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : M.Sub ι) :
    FMS.rank (M := N) ((B.app ι S).map (t.map fun x => x ^ Fintype.card K)) =
        FMS.rank (M := N) ((B.app ι S).map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := BasisProd.algEqZero2 t (⊥ : IntermediateField K K')
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K F
  let b := Module.finBasis K F
  have hs : (s.map F.val).map (fun x => x ^ Fintype.card K) = (s.map φ).map F.val := by
    ext k i
    simp [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [hs]
  refine mul_left_cancel₀ (BasisProd.cardPos b).ne' ?_
  rw [B.reg F (b.map φ.toLinearEquiv) (s.map φ) S, B.reg F b s S]
  congr 2
  ext k i
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [leftMulMatrixEq_3]

/-- 逐步推得与秩有关的存在性结论。 -/
theorem existsMatrixSub_2 [Fintype K] {A : GsGeo ℚ} {T : CSys} {b : ClPure A.M T}
    (r : NumRk A b K) :
    ∃ r' : NumRk A b K', ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K')
        (S : A.M.Sub ι),
      FMS.rank (M := r'.res.M) ((r'.red S).map (t.map fun x => x ^ Fintype.card K)) =
        FMS.rank (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.exBaseChange (K' := K')
  obtain ⟨a, ha⟩ := B.subEqApp ⟨r.res.act, r.res.rank_act⟩
  refine ⟨{ res := (val51 r.res B fun g => ha g Unit).cardE
            red := (baseChangeHomImpl B _).comp r.red
            finrankBoundPolynomialIdentity := fun S => (B.hSubGt _ _).trans (r.finrankBoundPolynomialIdentity S)
            polynomialIdentityMemResidueField := fun x c hx => congrArg (B.app Unit) (r.polynomialIdentityMemResidueField x c hx)
            polynomialIdentityEqFinrankBound := fun g ι _ S => (congrArg (B.app ι) (r.polynomialIdentityEqFinrankBound g ι S)).trans (ha g ι _).symm
            poly3 := fun S S' => (congrArg (B.app _) (r.poly3 S S')).trans (B.app9 _ _)
            polyIdBd := fun t S => ?_ }, fun t S => appCard B t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.polyIdBd t S
  have e := B.kroneckerMapApplyOneApplyEq (matZ K t) (r.red S)
  rw [algebraMapEq_161] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((relEq_63 B _ _).trans_le rel)⟩

end Arithmetic.AllDegreesForm

end

end
end

/- P.M78089 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable {A : AGG} {ι κ : Type} [Fintype ι] [Fintype κ]

variable {y z : A.M.F}
theorem atTopSubmodSystem {S : A.M.Sub ι} (h : A.StepGen S) :
    ∀ᶠ I : Finset MAI in atTop, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) ι S := by
  induction h with
  | gen h =>
    obtain ⟨x, a, ⟨I, hx⟩, rfl⟩ := h
    filter_upwards [eventually_ge_atTop I] with I' hI' using .gen ⟨x, a, ⟨I, hx⟩, hx.elimFin hI', rfl⟩
  | bot ι => exact .of_forall fun _ => .bot ι
  | inf _ _ h h' => filter_upwards [h, h'] with I h h' using h.inf h'
  | sup _ _ h h' => filter_upwards [h, h'] with I h h' using h.sup h'
  | map t _ h => filter_upwards [h] with I h using h.map t
  | comap t _ h => filter_upwards [h] with I h using h.comap t
theorem IsFinGenerated.exElimInrSr (h : A.IsFinGenerated y) :
    ∃ I : Finset MAI, ∀ I' ⊇ I, ∀ a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I') Unit (y.step a) := by
  have all : ∀ᶠ I : Finset MAI in atTop, ∀ S ∈ Set.range y.step, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) Unit S :=
    (eventually_all_finite h.1).2 (Set.forall_mem_range.2 fun a => atTopSubmodSystem (h.2 a))
  obtain ⟨I, hI⟩ := eventually_atTop.1 all
  exact ⟨I, fun I' hI' a => hI I' hI' _ ⟨a, rfl⟩⟩

variable (P : Nat.Primes)
theorem resEq_24 (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.reduceFil P (y.discretize δ θ hδ) = (A.reduceFil P y).discretize δ θ hδ := rfl
theorem resEq_18 {x : PathP MAI} (h : x.FSF) : A.reduceFil P (A.F x) = (A.res P).F x :=
  L2F.ext (funext fun a => A.red_step_F P x a h)
theorem resEq_20 (y : A.M.F) : (A.reduceFil P y).rankMes = y.rankMes := L2F.stepIdEq _ _ _ y
end AGG
end APF
end
end

/- P.M69642 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0

namespace AGG
variable (A : AGG)
variable {A}
end AGG

def AGG.SmSmH2 (A : AGG) (lam : ℕ → ℕ) (c : ℕ) (y : ℕ → A.M.F) : Prop :=
  ∀ J, A.IsFinGenerated (y J) ∧ BinFm.IntStep (y J) (c * lam J)

namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) {ι κ : Type} [Fintype ι] [Fintype κ]
variable (C : ℝ)

/-- 将 𝔏、v 等组织成一组数据。 -/
structure UltrafilterLamPlaceClsData (𝒰 : Ultrafilter ℕ) (u lam : ℕ → ℕ) where
  𝔏 : Type
  [rk : CRL 𝔏]
  v : GeoPlace 𝔏
  cls : (ℕ → A.M.F) → L2F 𝔏
  mv : (ℕ → renamingGroup MAI) →* (v.T.toLatSys.X ≃ᵢ v.T.toLatSys.X)
  subsemiringDepMemOfEqOfMemMem : ∀ g, ∀ n ∈ v.B, mv g n ∈ v.B
  hIntegralEqEq : ∀ g n, v.intE (mv g n) = v.intE n
  oEq : ∀ g, mv g L2Pt.o = L2Pt.o
  tendstoGtMatrix_4 : ∀ c y z, A.SmSmH2 lam c y → A.SmSmH2 lam c z →
    Tendsto (fun J => cPair (y J) (z J) / (lam J : ℝ) ^ 2) 𝒰 (𝓝 (cPair (cls y) (cls z)))
  tendstoGtLam_10 : ∀ c y, A.SmSmH2 lam c y → Tendsto (fun J => (y J).mom1 / lam J) 𝒰 (𝓝 (cls y).mom1)
  idealInclusionEq_7 : ∀ c y z, A.SmSmH2 lam c y → A.SmSmH2 lam c z → cls (fun J => (APF.RMA.box (y J) (z J))) = (APF.RMA.box (cls y) (cls z))
  tendstoGtDist_4 : ∀ c y z (ξ : ℝ≥0), A.SmSmH2 lam c y → A.SmSmH2 lam c z →
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) 𝒰 (𝓝 (dist (ξ • cls y) (cls z)))
  artinLSeriesEq : ∀ c y (g : ℕ → renamingGroup MAI), A.SmSmH2 lam c y →
    v.isUnitIffEval (cls fun J => A.toGsGeo.actFil (g J) (y J)) = mv g (v.isUnitIffEval (cls y))
  sumCongrEq : ∀ c y (g : ℕ → renamingGroup MAI) n, A.SmSmH2 lam c y →
    v.b (cls fun J => A.toGsGeo.actFil (g J) (y J)) (mv g n) = v.b (cls y) n
  naturalAux_18 : ∀ (c : ℕ) (y z : ℕ → A.M.F) (R' R : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ≥0),
    (∀ J, A.IsFinGenerated (y J) ∧ A.IsFinGenerated (z J) ∧ BinFm.IntStep (y J) (R' J) ∧ BinFm.IntStep (z J) (R J) ∧
      R' J ≤ c * lam J ∧ R J ≤ c * lam J ∧ 1 ≤ |x J|) →
    Tendsto (fun J => Real.log |(x J : ℝ)| / Real.log (u J)) 𝒰 (𝓝 ξ) →
    Tendsto (fun J => d.logBd16 (y J) (z J) (R' J) (R J) (x J) / ((lam J : ℝ) ^ 2 * Real.log (u J))) 𝒰
      (𝓝 (v.b (cls y) (v.isUnitIffEval (ξ • cls z))))
  lamAux_30 : ∀ c y z (κ : ℝ), A.SmSmH2 lam c y → A.SmSmH2 lam c z →
    (∀ᶠ J in (𝒰 : Filter ℕ), d.primesLog (y J) (z J) ≤ κ * ((lam J : ℝ) ^ 2 * Real.log (u J))) →
    ∀ n ∈ v.B, v.intE n = 0 → v.b (cls y) n + v.b (cls z) n - κ ≤ v.b (APF.RMA.box (cls y) (cls z)) n

private abbrev fieldProjectionType69642 {T : Sort*} (_ : T) := T
instance fieldProjection69642Aux1Part0 : fieldProjectionType69642 @UltrafilterLamPlaceClsData.rk := @UltrafilterLamPlaceClsData.rk

end ArakDeg
end APF
end
end

/- P.M50779 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable {A : AGG} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)

open SMS SMS.Sub

section Cast
variable (R : Type) [CommRing R]
omit [Fintype ι] [Fintype μ] in
private theorem cast3 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matZ R (s * t) = matZ R s * matZ R t :=
  Matrix.map_mul (f := Int.castRingHom R)
end Cast
private theorem evalNeE (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ratIm (s * t) S = ratIm s (ratIm t S) := by
  rw [ratIm, cast3, ← Sub.hIdL]
private theorem appE4 (S : A.M.Sub ι) : (A.pl ℓ).T.IsPure (A.realize ℓ S) := (A.isPurerank ℓ S).1
private theorem mvPNeIsHom (S : A.M.Sub ι) : A.realize ℓ S ∈ (A.pl ℓ).T.C ι := (appE4 ℓ S).1
private theorem stepLeN (S : A.M.Sub ι) : A.realize ℓ S ≤ (A.pl ℓ).T.o.pow ι := (appE4 ℓ S).2.1
theorem mulEqPadicValInt [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : ratIm t S = ⊤) :
    A.localReal ℓ (p * t) S = A.localReal ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hq : IsUnit (matZ ℚ p).det := by
    rw [matZ, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have hS' : ratIm (p * t) S = ⊤ := by
    rw [evalNeE, hS]
    exact Sub.subEqTop5 (Matrix.mul_nonsing_inv _ hq)
  have hle : (A.realize ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι := (A.map_realize_le ℓ t S).trans (stepLeN ℓ _)
  unfold ratIm at hS hS'
  rw [localReal, localReal, hS, hS', subE2, ← Sub.hIdL,
    EvalNeZero.relEq_35 A ℓ hp ((A.pl ℓ).T.map_mem_C t _ (mvPNeIsHom ℓ S)) hle, EvalNeZero.relEqPadicValInt A ℓ hp, add_comm]

variable (P : Nat.Primes)
end AGG
end APF
end
end

/- P.M66627 -/
section
open scoped BigOperators ENNReal
noncomputable section
namespace APF
namespace MatCalculus
open AGG SMS.Sub Matrix
variable {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  {A : AGG} {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem logSumEqENNReal (q : ℤ) : logSumA (fun ℓ => (padicValInt ℓ q : ℕ)) = ENNReal.ofReal (Real.log |(q : ℝ)|) := by
  have hsum := hasInt q
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) hsum.summable]
  exact tsum_congr fun ℓ => by rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ENNReal.ofReal_natCast]

variable (d : ArakDeg A)
include d

theorem mulEqLog_3 [DecidableEq κ] (hS : A.StepGen S) {t : Matrix κ ι ℤ} (ht : ratIm t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : A.globalDefect (p * t) S = A.globalDefect t S + Real.log |(p.det : ℝ)| := by
  rw [primesReal (d.summable _ S hS), primesReal (d.summable t S hS), primesEqSum, funext fun ℓ => mulEqPadicValInt ℓ hp ht,
    logSumE, logSumEqENNReal, ← primesEqSum, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (logNonneg39 _)]

theorem integralEqEq_20 (g : renamingGroup MAI) (hS : A.StepGen S) (t : Matrix κ ι ℤ) :
    d.intDefect ((A.act.hom g).app ι S) t = d.intDefect S t := by
  have hkerAux : restrictedKernel t ((A.act.hom g).app ι S) = (A.act.hom g).app ι (restrictedKernel t S) := by
    rw [SMS.Hom.appE, (A.act.hom g).app_comap, SMS.Hom.appEqBot]
  rw [ArakDeg.intDefect, summEq fun ℓ => act5 ℓ g t S, hkerAux, ratIm, ← (A.act.hom g).app_map, d.act g _ hS,
    d.act g _ (subSubmSys t hS), d.act g _ (sub16 _ hS), ArakDeg.intDefect]

theorem integralEqEq_19 [DecidableEq κ] (hS : A.StepGen S) {t : Matrix κ ι ℤ} (ht : ratIm t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : d.intDefect S (p * t) = d.intDefect S t + Real.log |(p.det : ℝ)| := by
  have hu : IsUnit (matZ ℚ p).det := by
    rw [matZ, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have himgAux : ratIm (p * t) S = ratIm t S := by
    rw [evalNeE, ht]
    exact SMS.Sub.subEqTop5 (Matrix.mul_nonsing_inv _ hu)
  have hkerAux : restrictedKernel (p * t) S = restrictedKernel t S := by
    rw [restrictedKernel, cast3, ← comapEqV, comapSmEqBot (Matrix.nonsing_inv_mul _ hu)]
  rw [ArakDeg.intDefect, himgAux, hkerAux, mulEqLog_3 d hS ht hp, ArakDeg.intDefect, add_assoc]

end MatCalculus
end APF
end
end

/- P.M44989 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0

namespace ArakDeg
open AGG MatCalculus
variable {A : AGG} (d : ArakDeg A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {S S' : A.M.Sub ι}

theorem actEq_9 (g : renamingGroup MAI) (hS : A.StepGen S) (t : Matrix κ ι ℚ) :
    d.ratDefect ((A.act.hom g).app ι S) t = d.ratDefect S t := by
  rw [ratDefect, ratDefect, integralEqEq_20 d g hS, ← (A.act.hom g).app_map, A.rank_act]
/-- 求出 d.ratDefect S (p * t) 的等价表达式。 -/
theorem mulEqLog [DecidableEq κ] (hS : A.StepGen S) {t : Matrix κ ι ℚ} (ht : (S.map t : A.M.Sub κ) = ⊤)
    {p : Matrix κ κ ℚ} (hp : p.det ≠ 0) : d.ratDefect S (p * t) = d.ratDefect S t + Real.log |(p.det : ℝ)| := by
  obtain ⟨q, u, v, hq, hu, hvAux⟩ := qNeMat t p
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : matZ ℚ (v * u) = ((q * q : ℤ) : ℚ) • (p * t) := by
    rw [MatCalculus.cast3, hu, hvAux, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have hdetAux : (v.det : ℚ) = q ^ Fintype.card κ * p.det := by rw [Int.cast_det, ← matZ, hvAux, Matrix.det_smul]
  have hv₀ : v.det ≠ 0 := Int.cast_ne_zero.1 (hdetAux ▸ mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 hq)) hp)
  have hdet' : (v.det : ℝ) = q ^ Fintype.card κ * p.det := by
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow] using congrArg (Rat.cast : ℚ → ℝ) hdetAux
  have htop : (S.map (p * t) : A.M.Sub κ) = ⊤ := by
    rw [← SMS.Sub.hIdL, ht]
    exact SMS.Sub.subEqTop5 (Matrix.mul_nonsing_inv _ hp.isUnit)
  rw [d.int26 hS (mul_ne_zero hq hq) h, d.int26 hS hq hu,
    integralEqEq_19 d hS ((suppEqStep (Int.cast_ne_zero.2 hq) hu S).trans ht) hv₀, htop, ht, FMS.rankmass, A.mass, hdet',
    Int.cast_mul]
  simp only [Real.log_abs]
  rw [Real.log_mul hq' hq', Real.log_mul (pow_ne_zero _ hq') (Rat.cast_ne_zero.2 hp), Real.log_pow]
  ring
end ArakDeg
end APF
end
end

/- P.M65319 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0

structure UltrafilterFilterAtTopExpNonnegData where
  𝒰 : Ultrafilter ℕ
  le : (𝒰 : Filter ℕ) ≤ atTop
  u : ℕ → ℝ
  tendstoGtHyperfilter : Tendsto u 𝒰 atTop

def expAux_19 (u ϑ : ℝ) : ℚ := if 0 ≤ ϑ then ⌈Real.exp (ϑ * u)⌉ else (⌈Real.exp (-ϑ * u)⌉ : ℚ)⁻¹

namespace WordFromColsTheory

theorem expStrictBound_14 (x : ℝ) : (0 : ℚ) < ⌈Real.exp x⌉ := by exact_mod_cast Int.ceil_pos.2 (Real.exp_pos x)

theorem expPos_2 (u ϑ : ℝ) : 0 < expAux_19 u ϑ := by
  unfold expAux_19
  split_ifs
  exacts [expStrictBound_14 _, inv_pos.2 (expStrictBound_14 _)]

theorem logBound_392 {x : ℝ} (hx : 0 ≤ x) : |Real.log (⌈Real.exp x⌉ : ℤ) - x| ≤ Real.log 2 := by
  have h₁ : Real.exp x ≤ (⌈Real.exp x⌉ : ℤ) := Int.le_ceil _
  have h₂ : ((⌈Real.exp x⌉ : ℤ) : ℝ) ≤ 2 * Real.exp x := by
    linarith [Int.ceil_lt_add_one (Real.exp x), Real.one_le_exp hx]
  have h₃ := Real.log_le_log (Real.exp_pos x) h₁
  have h₄ := Real.log_le_log ((Real.exp_pos x).trans_le h₁) h₂
  rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne'] at h₄
  rw [Real.log_exp] at h₃ h₄
  rw [abs_of_nonneg (sub_nonneg.2 h₃)]
  linarith

theorem logBound_138 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (expAux_19 u ϑ) - ϑ * u| ≤ Real.log 2 := by
  unfold expAux_19
  split_ifs with h
  · simpa using logBound_392 (mul_nonneg h hu)
  · have := logBound_392 (mul_nonneg (neg_nonneg.2 (not_le.1 h).le) hu)
    rw [Rat.cast_inv, Real.log_inv, Rat.cast_intCast, ← abs_neg]
    convert this using 2
    ring

variable {σ : UltrafilterFilterAtTopExpNonnegData}

theorem lamBd2 (σ : UltrafilterFilterAtTopExpNonnegData) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J := σ.tendstoGtHyperfilter.eventually_gt_atTop 0

theorem cLeMul (σ : UltrafilterFilterAtTopExpNonnegData) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ ε * σ.u J :=
  (σ.tendstoGtHyperfilter.const_mul_atTop hε).eventually_ge_atTop C

def FilterCond_4 (σ : UltrafilterFilterAtTopExpNonnegData) (f g : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + ε * σ.u J

section FilterCond_4
variable {f g h : ℕ → ℝ} {a b : ℝ}

theorem FilterCond_4.aAux {K : ℝ} (hK : 0 < K) (H : ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + K * (ε * σ.u J)) :
    FilterCond_4 σ f g := fun ε hε => (H (ε / K) (div_pos hε hK)).mono fun J hJA => by
  rwa [← mul_assoc, mul_div_cancel₀ _ hK.ne'] at hJA

theorem FilterCond_4.trans (h₁ : FilterCond_4 σ f g) (h₂ : FilterCond_4 σ g h) : FilterCond_4 σ f h :=
  .aAux two_pos fun ε hε => by
    filter_upwards [h₁ ε hε, h₂ ε hε] with J h₁ h₂
    linarith

theorem FilterCond_4.addBd22 (H : FilterCond_4 σ f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J / σ.u J ≤ g J / σ.u J + ε := by
  filter_upwards [H ε hε, lamBd2 σ] with J hJA pos
  rwa [div_add' _ _ _ pos.ne', div_le_div_iff_of_pos_right pos]

theorem FilterCond_4.limBd (H : FilterCond_4 σ f g) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hf (hg.add_const ε) (H.addBd22 hε)

theorem tendstoGt_20 (h₁ : FilterCond_4 σ f g) (h₂ : FilterCond_4 σ g h) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hh : Tendsto (fun J => h J / σ.u J) σ.𝒰 (𝓝 b)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 (ultralimit σ.𝒰 fun J => g J / σ.u J)) := by
  refine tendstoTendstoGt σ.𝒰 (C := |a| + |b| + 2) ?_
  filter_upwards [h₁.addBd22 one_pos, h₂.addBd22 one_pos, hf.eventually (lt_mem_nhds (sub_one_lt a)),
    hh.eventually (gt_mem_nhds (lt_add_one b))] with J h₁ h₂ h₃ h₄
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

theorem tendstoGt_13 (h₁ : FilterCond_4 σ f g) (h₂ : FilterCond_4 σ g f) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) := by
  have hg := tendstoGt_20 h₁ h₂ hf hf
  rwa [le_antisymm (h₁.limBd hf hg) (h₂.limBd hg hf)]

theorem tendstoGtMul_2 (σ : UltrafilterFilterAtTopExpNonnegData) (a : ℝ) : Tendsto (fun J => a * σ.u J / σ.u J) σ.𝒰 (𝓝 a) :=
  tendsto_const_nhds.congr' ((lamBd2 σ).mono fun _ hJA => (mul_div_cancel_right₀ _ hJA.ne').symm)

theorem tendstoGtLog_9 (σ : UltrafilterFilterAtTopExpNonnegData) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (expAux_19 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine tendstoGt_13 (fun ε hε => ?_) (fun ε hε => ?_) (tendstoGtMul_2 σ ϑ) <;>
  filter_upwards [lamBd2 σ, cLeMul σ (Real.log 2) hε] with J pos hJA <;>
  linarith [abs_le.1 (logBound_138 pos.le ϑ)]
end FilterCond_4

def SmSmH2 (σ : UltrafilterFilterAtTopExpNonnegData) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

section SmSmH2
variable {m m' : ℕ → ℕ}

theorem kGt (σ : UltrafilterFilterAtTopExpNonnegData) (k : ℕ) : SmSmH2 σ fun _ => k :=
  ⟨1, cLeMul σ _ one_pos⟩

theorem SmSmH2.add (h : SmSmH2 σ m) (h' : SmSmH2 σ m') : SmSmH2 σ fun J => m J + m' J := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [h, h'] with J h h'
  have : ((m J : ℝ) + m' J) ^ 3 ≤ 4 * ((m J : ℝ) ^ 3 + (m' J : ℝ) ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)))
      (sq_nonneg ((m J : ℝ) - m' J))]
  push_cast
  linarith

theorem SmSmH2.mprA {κ : Type} (s : Finset κ) {m : κ → ℕ → ℕ} (h : ∀ i, SmSmH2 σ (m i)) :
    SmSmH2 σ fun J => ∑ i ∈ s, m i J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using kGt σ 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

/-- 选取 C 使 m * lamBinEnt m ≤ δ * (m : ℝ) ^ 3 + C。 -/
theorem mulLePow_70 {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ m : ℕ, m * lamBinEnt m ≤ δ * (m : ℝ) ^ 3 + C := by
  have lim : Tendsto (fun m : ℕ => Real.log (2 * m) / m) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    simp only [Function.comp, id]
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((lim.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 0))
  refine ⟨k * lamBinEnt k, fun m => ?_⟩
  rcases le_total k m with h | h
  · have pos : (0 : ℝ) < m := by exact_mod_cast (hk m h).2
    have := mul_le_mul_of_nonneg_left ((div_lt_iff₀ pos).1 (hk m h).1).le (mul_pos pos pos).le
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (valNonneg22 k)
    rw [lamBinEnt]
    nlinarith
  · have : (m : ℝ) * lamBinEnt m ≤ k * lamBinEnt k :=
      mul_le_mul (by exact_mod_cast h) (monotone4 h) (valNonneg22 m) (Nat.cast_nonneg k)
    have : 0 ≤ δ * (m : ℝ) ^ 3 := by positivity
    linarith

theorem SmSmH2.filterCondGtZero (h : SmSmH2 σ m) : FilterCond_4 σ (fun J => m J * lamBinEnt (m J)) fun _ => 0 := by
  obtain ⟨c, h⟩ := h
  refine .aAux (K := |c| + 1) (by positivity) fun ε hε => ?_
  obtain ⟨C, hC⟩ := mulLePow_70 hε
  filter_upwards [h, lamBd2 σ, cLeMul σ C hε] with J hJA pos hMulEqMulLeMulOfNonnegRight
  have := mul_le_mul_of_nonneg_left (hJA.trans (mul_le_mul_of_nonneg_right (le_abs_self c) pos.le)) hε.le
  linarith [hC (m J)]

theorem SmSmH2.logBd25 (h : SmSmH2 σ m) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lamBinEnt (m J) ≤ ε * σ.u J := by
  filter_upwards [h.filterCondGtZero ε hε] with J hJA
  refine le_trans ?_ (hJA.trans_eq (zero_add _))
  rcases (m J).eq_zero_or_pos with e | pos
  · simp [e, lamBinEnt]
  · exact le_mul_of_one_le_left (valNonneg22 _) (by exact_mod_cast pos)

theorem SmSmH2.expBd9 (h : SmSmH2 σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ≤ Real.exp (ε * σ.u J) := by
  filter_upwards [h.logBd25 hε, lamBd2 σ] with J hJA pos
  rcases (m J).eq_zero_or_pos with e | hm
  · rw [e, Nat.cast_zero]
    positivity
  · have hm : (1 : ℝ) ≤ m J := by exact_mod_cast hm
    rw [← Real.log_le_iff_le_exp (by linarith)]
    refine le_trans ((Real.log_le_log (y := 2 * m J) (by linarith) (by linarith)).trans ?_) hJA
    exact le_mul_of_one_le_left (Real.log_nonneg (by linarith)) hm
end SmSmH2

def FilterExpCond_4 (σ : UltrafilterFilterAtTopExpNonnegData) (a : ℝ) (c : ℕ → ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), |(c J : ℝ)| ≤ Real.exp ((a + ε) * σ.u J)
def FilterExpCond (σ : UltrafilterFilterAtTopExpNonnegData) (a : ℝ) {ι κ : ℕ → Type} (g : ∀ J, Matrix (κ J) (ι J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (g J) (Real.exp ((a + ε) * σ.u J))

section FilterExpCond
variable {ι ι' κ κ' μ : ℕ → Type} {a b : ℝ} {c c' : ℕ → ℚ} {g g' : ∀ J, Matrix (κ J) (ι J) ℚ}

theorem cLeExp (σ : UltrafilterFilterAtTopExpNonnegData) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ Real.exp (ε * σ.u J) :=
  (cLeMul σ C hε).mono fun J hJA => by linarith [Real.add_one_le_exp (ε * σ.u J)]

theorem expEq_92 (a b ε u : ℝ) :
    Real.exp ((a + ε / 2) * u) * Real.exp ((b + ε / 2) * u) = Real.exp ((a + b + ε) * u) := by
  rw [← Real.exp_add]
  ring_nf

theorem xGt (σ : UltrafilterFilterAtTopExpNonnegData) (x : ℚ) : FilterExpCond_4 σ 0 fun _ => x := fun ε hε => by
  simpa using cLeExp σ _ hε

theorem FilterExpCond_4.mul (h : FilterExpCond_4 σ a c) (h' : FilterExpCond_4 σ b c') : FilterExpCond_4 σ (a + b) fun J => c J * c' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with J h h'
  rw [Rat.cast_mul, abs_mul, ← expEq_92]
  gcongr

theorem filterUpwardsLog_2 (pos : ∀ J, 0 < c J) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), Real.log (c J) ≤ a * σ.u J + Real.log 2) :
    FilterExpCond_4 σ a c := fun ε hε => by
  filter_upwards [h, cLeMul σ (Real.log 2) hε] with J h hJA
  have : (0 : ℝ) < c J := by exact_mod_cast pos J
  rw [abs_of_pos this, ← Real.log_le_iff_le_exp this]
  linarith

theorem expGt_9 (σ : UltrafilterFilterAtTopExpNonnegData) (ϑ : ℝ) : FilterExpCond_4 σ ϑ fun J => expAux_19 (σ.u J) ϑ :=
  filterUpwardsLog_2 (fun _ => expPos_2 _ _) <| (lamBd2 σ).mono fun J hJA => by
    linarith [(abs_le.1 (logBound_138 hJA.le ϑ)).2]

theorem expGt_7 (σ : UltrafilterFilterAtTopExpNonnegData) (ϑ : ℝ) : FilterExpCond_4 σ (-ϑ) fun J => (expAux_19 (σ.u J) ϑ)⁻¹ :=
  filterUpwardsLog_2 (fun _ => inv_pos.2 (expPos_2 _ _)) <| (lamBd2 σ).mono fun J hJA => by
    rw [Rat.cast_inv, Real.log_inv]
    linarith [(abs_le.1 (logBound_138 hJA.le ϑ)).1]

theorem FilterExpCond.mono (h : FilterExpCond σ a g) (le : a ≤ b) : FilterExpCond σ b g := fun ε hε => by
  filter_upwards [h ε hε, lamBd2 σ] with J h pos k i
  exact (h k i).trans (by gcongr)

theorem filterUpwardsLamBound (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (g J) (Real.exp (a * σ.u J))) : FilterExpCond σ a g :=
  fun ε hε => by
    filter_upwards [h, lamBd2 σ] with J h pos k i
    exact (h k i).trans (by gcongr; linarith)

theorem filterUpwardsZeroAdd {C : ℝ} (h : ∀ J k i, |(g J k i : ℝ)| ≤ C) : FilterExpCond σ 0 g := fun ε hε => by
  filter_upwards [cLeExp σ C hε] with J hJA k i
  rw [zero_add]
  exact (h J k i).trans hJA

theorem matrixGt_19 : FilterExpCond σ a fun J => (0 : Matrix (κ J) (ι J) ℚ) :=
  fun _ _ => .of_forall fun _ _ _ => by simp [Real.exp_nonneg]

theorem selGt_2 (f : ∀ J, κ J → ι J) : FilterExpCond σ 0 fun J => selA ℚ (f J) :=
  filterUpwardsZeroAdd (C := 1) fun J k i => by unfold selA; split_ifs <;> simp

theorem pGt {ρ ρ' : Type} [Finite ρ] [Finite ρ'] (p : Matrix ρ' ρ ℚ) : FilterExpCond σ 0 fun _ => p := by
  obtain ⟨C, hC⟩ := Finite.bddAbove_range fun q : ρ' × ρ => |(p q.1 q.2 : ℝ)|
  exact filterUpwardsZeroAdd fun _ k i => hC ⟨(k, i), rfl⟩

theorem FilterExpCond.transposeGt (h : FilterExpCond σ a g) : FilterExpCond σ a fun J => (g J).transpose :=
  fun ε hε => (h ε hε).mono fun _ hJA k i => hJA i k

theorem FilterExpCond.smul (hc : FilterExpCond_4 σ a c) (h : FilterExpCond σ b g) : FilterExpCond σ (a + b) fun J => c J • g J := fun ε hε => by
  filter_upwards [hc _ (half_pos hε), h _ (half_pos hε)] with J hc h k i
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, ← expEq_92]
  exact mul_le_mul hc (h k i) (abs_nonneg _) (Real.exp_nonneg _)

theorem FilterExpCond.add (h : FilterExpCond σ a g) (h' : FilterExpCond σ a g') : FilterExpCond σ a fun J => g J + g' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε), cLeExp σ 2 (half_pos hε)] with J h h' two k i
  have e := expEq_92 a 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.add_apply, Rat.cast_add, ← e]
  have := mul_le_mul_of_nonneg_left two (Real.exp_nonneg ((a + ε / 2) * σ.u J))
  linarith [abs_add_le (g J k i : ℝ) (g' J k i), h k i, h' k i]

theorem FilterExpCond.mul [∀ J, Fintype (κ J)] (cardGt2 : SmSmH2 σ fun J => Fintype.card (κ J)) {s : ∀ J, Matrix (μ J) (κ J) ℚ}
    (hs : FilterExpCond σ a s) (h : FilterExpCond σ b g) : FilterExpCond σ (a + b) fun J => s J * g J := fun ε hε => by
  have hε' := half_pos (half_pos hε)
  filter_upwards [hs _ hε', h _ hε', cardGt2.expBd9 (half_pos hε)] with J hs h hm k i
  have e := expEq_92 (a + b) 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.mul_apply, Rat.cast_sum, ← e, mul_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp ((a + b + ε / 2) * σ.u J)) fun j _ => ?_).trans ?_
  · rw [Rat.cast_mul, abs_mul, ← expEq_92]
    exact mul_le_mul (hs k j) (h j i) (abs_nonneg _) (Real.exp_nonneg _)
  · rw [nsmul_eq_mul, Finset.card_univ]
    gcongr

theorem FilterExpCond.matrixGt_21 {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : FilterExpCond σ a g) (h' : FilterExpCond σ a g') :
    FilterExpCond σ a fun J => Matrix.fromCols (g J) (g' J) := fun ε hε => by
  filter_upwards [h ε hε, h' ε hε] with J h h' k i
  cases i
  exacts [h _ _, h' _ _]

theorem FilterExpCond.matGt2 {I : Type} [Finite I] {ι : I → ℕ → Type} {g : ∀ i J, Matrix (κ J) (ι i J) ℚ}
    (h : ∀ i, FilterExpCond σ a (g i)) : FilterExpCond σ a fun J => Matrix.of fun k (p : Σ i, ι i J) => g p.1 J k p.2 :=
  fun ε hε => (eventually_all.2 fun i => h i ε hε).mono fun _ hJA k p => hJA p.1 k p.2
end FilterExpCond

end WordFromColsTheory
end APF
end
end

/- P.M43336 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace WordFromColsTheory
open AGG SMS.Sub Matrix

structure smSMon (A : AGG) (σ : UltrafilterFilterAtTopExpNonnegData) where
  ι : ℕ → Type
  [fin : ∀ J, Fintype (ι J)]
  S : ∀ J, A.M.Sub (ι J)
  word : ∀ J, A.StepGen (S J)
  cardGt2 : SmSmH2 σ fun J => Fintype.card (ι J)
private abbrev fieldProjectionType43336 {T : Sort*} (_ : T) := T
instance fieldProjection43336Aux1Part0 : fieldProjectionType43336 @smSMon.fin := @smSMon.fin

variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]

namespace smSMon
abbrev matrixSymplecticGroup (X : smSMon A σ) (ρ : Type) : Type := ∀ J, Matrix ρ (X.ι J) ℚ

theorem cardGt_14 (X Y : smSMon A σ) : SmSmH2 σ fun J => Fintype.card (X.ι J ⊕ Y.ι J) := by
  simpa only [Fintype.card_sum] using X.cardGt2.add Y.cardGt2
theorem cardGt_17 (X : κ → smSMon A σ) : SmSmH2 σ fun J => Fintype.card (Σ i, (X i).ι J) := by
  simpa only [Fintype.card_sigma] using SmSmH2.mprA Finset.univ fun i => (X i).cardGt2

abbrev top (A : AGG) (σ : UltrafilterFilterAtTopExpNonnegData) (ρ : Type) [Fintype ρ] : smSMon A σ :=
  ⟨fun _ => ρ, fun _ => ⊤, fun _ => sub24, kGt σ _⟩
abbrev xGtCols (X Y : smSMon A σ) : smSMon A σ :=
  ⟨fun J => X.ι J ⊕ Y.ι J, fun J => dirSp (X.S J) (Y.S J), fun J => smsSubmodules (X.word J) (Y.word J), cardGt_14 X Y⟩
abbrev matGt2 (X : κ → smSMon A σ) : smSMon A σ :=
  ⟨fun J => Σ i, (X i).ι J, fun J => ⨅ i, ((X i).S J).comap (selA ℚ (Sigma.mk i)),
    fun J => smsSub fun i => comapSmSub _ ((X i).word J), cardGt_17 X⟩

theorem matrixGtIff {X : κ → smSMon A σ} {J : ℕ} {x} :
    x ∈ ((matGt2 X).S J).1 ↔ ∀ i, (fun a => x ⟨i, a⟩) ∈ ((X i).S J).1 := by
  dsimp only
  rw [← Finset.inf_univ_eq_iInf]
  refine (infIff (M := A.M.toSMS)).trans (forall_congr' fun i => ?_)
  rw [imp_iff_right (Finset.mem_univ i)]
  exact comapSmIff2
end smSMon

def detNeZero2 {X : κ → smSMon A σ} (t : ∀ i, (X i).matrixSymplecticGroup ρ) : (smSMon.matGt2 X).matrixSymplecticGroup ρ := fun J => of fun j p => t p.1 J j p.2

omit [Fintype ρ] in
theorem arithmeticActionEq_91 {ι : κ → Type} [∀ i, Fintype (ι i)] (t : ∀ i, Matrix ρ (ι i) ℚ) (x : (Σ i, ι i) → A.M.W) :
    arAct A.M.W (of fun j (p : Σ i, ι i) => t p.1 j p.2) x = ∑ i, arAct A.M.W (t i) fun a => x ⟨i, a⟩ := by
  funext j
  simp only [arEqSum, Finset.sum_apply, Fintype.sum_sigma, of_apply]

omit [Fintype ρ] in
theorem arithmeticActionEq_127 {X : κ → smSMon A σ} (t : ∀ i, (X i).matrixSymplecticGroup ρ) (J : ℕ) (x : (Σ i, (X i).ι J) → A.M.W) :
    arAct A.M.W (detNeZero2 t J) x = ∑ i, arAct A.M.W (t i J) fun a => x ⟨i, a⟩ := arithmeticActionEq_91 (fun i => t i J) x

open Classical in
def matrixAux_241 (σ : UltrafilterFilterAtTopExpNonnegData) (ρ : Type) (φ : ℝ) (J : ℕ) : Matrix ρ ρ ℚ := expAux_19 (σ.u J) (-φ) • 1

open Classical in
omit [Fintype ρ] in
theorem matrixEq_384 (φ : ℝ) (J : ℕ) (k j : ρ) : matrixAux_241 σ ρ φ J k j = if k = j then expAux_19 (σ.u J) (-φ) else 0 := by
  simp [matrixAux_241, Matrix.one_apply]

theorem arithmeticActionEq_34 (φ : ℝ) (J : ℕ) (x : ρ → A.M.W) : arAct A.M.W (matrixAux_241 σ ρ φ J) x = expAux_19 (σ.u J) (-φ) • x := by
  classical
  rw [matrixAux_241, actE, arEqEval]

def MatrixFilterCond (a : ℝ) (X' : smSMon A σ) (t' : X'.matrixSymplecticGroup ρ) (X : smSMon A σ) (t : X.matrixSymplecticGroup ρ) : Prop :=
  ∃ g : ∀ J, Matrix (X.ι J) (X'.ι J) ℚ, FilterExpCond σ a g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ x ∈ (X'.S J).1,
    arAct A.M.W (g J) x ∈ (X.S J).1 ∧ arAct A.M.W (t' J) x = arAct A.M.W (t J) (arAct A.M.W (g J) x)

section Calculus
omit [Fintype ρ] [Fintype ρ']
variable {a b : ℝ} {X X' X'' Y : smSMon A σ} {t : X.matrixSymplecticGroup ρ} {t' : X'.matrixSymplecticGroup ρ} {t'' : X''.matrixSymplecticGroup ρ} {s : Y.matrixSymplecticGroup ρ}

theorem MatrixFilterCond.ofForall (f : ∀ J, X.ι J → X'.ι J) (h : ∀ J, ∀ x ∈ (X'.S J).1,
    x ∘ f J ∈ (X.S J).1 ∧ arAct A.M.W (t' J) x = arAct A.M.W (t J) (x ∘ f J)) : MatrixFilterCond 0 X' t' X t :=
  ⟨_, selGt_2 f, .of_forall fun J x hx => by simpa only [arAct7] using h J x hx⟩

theorem MatrixFilterCond.ofeqA {t t' : X.matrixSymplecticGroup ρ} (h : ∀ J, t' J = t J) : MatrixFilterCond 0 X t' X t :=
  .ofForall (fun _ => id) fun J _ hx => ⟨hx, by rw [h]; rfl⟩

theorem MatrixFilterCond.reflA (X : smSMon A σ) (t : X.matrixSymplecticGroup ρ) : MatrixFilterCond 0 X t X t := .ofeqA fun _ => rfl

theorem MatrixFilterCond.mono (h : MatrixFilterCond a X' t' X t) (le : a ≤ b) : MatrixFilterCond b X' t' X t :=
  h.imp fun _ hg => ⟨hg.1.mono le, hg.2⟩

theorem MatrixFilterCond.trans' (h' : MatrixFilterCond a X'' t'' X' t') (h : MatrixFilterCond b X' t' X t) : MatrixFilterCond (a + b) X'' t'' X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g, n, h⟩ := h
  refine ⟨fun J => g J * g' J, add_comm b a ▸ n.mul X'.cardGt2 n', ?_⟩
  filter_upwards [h', h] with J h' h x hx
  obtain ⟨m', e'⟩ := h' x hx
  rw [arActE, e']
  exact h _ m'

theorem MatrixFilterCond.trans (h' : MatrixFilterCond a X'' t'' X' t') (h : MatrixFilterCond 0 X' t' X t) : MatrixFilterCond a X'' t'' X t :=
  (add_zero) a ▸ h'.trans' h

theorem MatrixFilterCond.aevalIff : MatrixFilterCond a X' (fun _ => 0) X t :=
  ⟨fun _ => 0, matrixGt_19, .of_forall fun J x _ => by simp⟩

theorem MatrixFilterCond.add {t₁ t₂ : X'.matrixSymplecticGroup ρ} (h₁ : MatrixFilterCond a X' t₁ X t) (h₂ : MatrixFilterCond a X' t₂ X t) :
    MatrixFilterCond a X' (fun J => t₁ J + t₂ J) X t := by
  obtain ⟨g₁, n₁, h₁⟩ := h₁
  obtain ⟨g₂, n₂, h₂⟩ := h₂
  refine ⟨_, n₁.add n₂, ?_⟩
  filter_upwards [h₁, h₂] with J h₁ h₂ x hx
  rw [arAct5, arAct5, map_add, (h₁ x hx).2, (h₂ x hx).2]
  exact ⟨add_mem (h₁ x hx).1 (h₂ x hx).1, rfl⟩

theorem MatrixFilterCond.mprA {I : Type} (s : Finset I) {t' : I → X'.matrixSymplecticGroup ρ} (h : ∀ i, MatrixFilterCond a X' (t' i) X t) :
    MatrixFilterCond a X' (fun J => ∑ i ∈ s, t' i J) X t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using MatrixFilterCond.aevalIff
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem MatrixFilterCond.squareAlt {t t' : X.matrixSymplecticGroup ρ} {c : ℕ → ℚ} (hc : FilterExpCond_4 σ a c) (h : ∀ J, t' J = c J • t J) :
    MatrixFilterCond a X t' X t := by
  refine ⟨_, add_zero a ▸ (selGt_2 fun _ => id).smul hc, .of_forall fun J x hx => ?_⟩
  rw [h, actE, actE, arAct7, map_smul]
  exact ⟨(X.S J).1.smul_mem _ hx, rfl⟩

theorem MatrixFilterCond.mul [Fintype ρ] (h : MatrixFilterCond a X' t' X t) (p : ℕ → Matrix ρ' ρ ℚ) :
    MatrixFilterCond a X' (fun J => p J * t' J) X fun J => p J * t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J hJA x hx => ⟨(hJA x hx).1, by rw [arActE, arActE, (hJA x hx).2]⟩⟩

theorem MatrixFilterCond.smul (h : MatrixFilterCond a X' t' X t) (c : ℕ → ℚ) : MatrixFilterCond a X' (fun J => c J • t' J) X fun J => c J • t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J hJA x hx => ⟨(hJA x hx).1, by rw [actE, actE, (hJA x hx).2]⟩⟩

theorem MatrixFilterCond.xGtCols (h' : MatrixFilterCond a X' t' X t) (h'' : MatrixFilterCond a X'' t'' X t) :
    MatrixFilterCond a (X'.xGtCols X'') (fun J => fromCols (t' J) (t'' J)) X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g'', n'', h''⟩ := h''
  refine ⟨_, n'.matrixGt_21 n'', ?_⟩
  filter_upwards [h', h''] with J h' h'' x hx
  obtain ⟨hx', hx''⟩ := dirIffInl.1 hx
  rw [arAct6, arAct6, map_add, (h' _ hx').2, (h'' _ hx'').2]
  exact ⟨add_mem (h' _ hx').1 (h'' _ hx'').1, rfl⟩

theorem MatrixFilterCond.matGt2 {X' : κ → smSMon A σ} {t' : ∀ i, (X' i).matrixSymplecticGroup ρ} (h : ∀ i, MatrixFilterCond a (X' i) (t' i) X t) :
    MatrixFilterCond a (smSMon.matGt2 X') (detNeZero2 t') X t := by
  choose g n h using h
  refine ⟨_, FilterExpCond.matGt2 n, ?_⟩
  filter_upwards [eventually_all.2 h] with J h x hx
  rw [arithmeticActionEq_127, arithmeticActionEq_91 fun i => g i J, map_sum]
  exact ⟨sum_mem fun i _ => (h i _ (smSMon.matrixGtIff.1 hx i)).1,
    Finset.sum_congr rfl fun i _ => (h i _ (smSMon.matrixGtIff.1 hx i)).2⟩

theorem MatrixFilterCond.fromColsGt (X Y : smSMon A σ) (t : X.matrixSymplecticGroup ρ) (s : Y.matrixSymplecticGroup ρ) :
    MatrixFilterCond 0 X t (X.xGtCols Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (selGt_2 fun J => (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J)).transposeGt, .of_forall fun J x hx => ?_⟩
  have e : arAct A.M.W (selA ℚ (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim x 0 := by
    ext (i | i) <;> simp [arEqSum, selA]
  rw [e, arAct6]
  exact ⟨⟨hx, (Y.S J).1.zero_mem⟩, ((congrArg _ (map_zero _)).trans (add_zero _)).symm⟩

theorem MatrixFilterCond.fromColsGt_2 (X Y : smSMon A σ) (t : X.matrixSymplecticGroup ρ) (s : Y.matrixSymplecticGroup ρ) :
    MatrixFilterCond 0 Y s (X.xGtCols Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (selGt_2 fun J => (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J)).transposeGt, .of_forall fun J x hx => ?_⟩
  have e : arAct A.M.W (selA ℚ (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim (0 : X.ι J → A.M.W) x := by
    ext (i | i) <;> simp [arEqSum, selA]
  rw [e, arAct6]
  exact ⟨⟨(X.S J).1.zero_mem, hx⟩, ((congrArg (· + _) (map_zero _)).trans (zero_add _)).symm⟩

/-- 分情况证明关于矩阵的断言。 -/
theorem MatrixFilterCond.mvPId12 (X : κ → smSMon A σ) (t : ∀ i, (X i).matrixSymplecticGroup ρ) (i : κ) : MatrixFilterCond 0 (X i) (t i) (smSMon.matGt2 X) (detNeZero2 t) := by
  classical
  refine ⟨_, (selGt_2 fun J => Sigma.mk (β := fun i => (X i).ι J) i).transposeGt, .of_forall fun J x hx => ?_⟩
  have e : ∀ i', (fun a => arAct A.M.W (selA ℚ (Sigma.mk (β := fun i => (X i).ι J) i))ᵀ x ⟨i', a⟩) =
      Pi.single (M := fun i => (X i).ι J → A.M.W) i x i' := fun i' => by
    funext a
    by_cases h : i' = i
    · subst h
      simp [arEqSum, selA]
    · simp [arEqSum, selA, h]
  rw [arithmeticActionEq_127, smSMon.matrixGtIff]
  simp only [e]
  refine ⟨fun i' => ?_, ?_⟩
  · by_cases h : i' = i
    · subst h
      rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact zero_mem _
  · rw [Finset.sum_eq_single i (fun i' _ h => by rw [Pi.single_eq_of_ne h, map_zero]) (by simp), Pi.single_eq_same]
end Calculus

end WordFromColsTheory
end APF
end
end

/- P.M07929 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0

theorem supEq_10 {α β L C : Type*} [SemilatticeSup L] [OrderBot L] [CompleteLattice C] (Φ : L → C)
    (f : β → L) {e : α → β} (he : Function.Surjective e) :
    ⨅ s : Finset α, Φ (s.sup fun a => f (e a)) = ⨅ s : Finset β, Φ (s.sup f) := by
  classical
  obtain ⟨e', heAux⟩ := he.hasRightInverse
  refine le_antisymm (le_iInf fun s => iInf_le_of_le (s.image e') (le_of_eq ?_))
    (le_iInf fun s => iInf_le_of_le (s.image e) (le_of_eq ?_))
  · simp only [Finset.sup_image, Function.comp_def, heAux _]
  · simp only [Finset.sup_image, Function.comp_def]

variable {L : Type} [CRL L] {y z : L2F L} {δ R R' : ℝ}

theorem L2F.stepEq_34 {y' z' : L2F L} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : (APF.RMA.box y' z').step c = (APF.RMA.box y z).step (θ c) := by
  rw [L2F.stepEqIcc, L2F.stepEqIcc]
  refine θ.surjective.iInf_congr θ fun c' => ?_
  simp only [Set.mem_Iio, θ.lt_iff_lt, hy, hz, h]
  exact iInf_congr fun _ => (hφ.iSup_comp fun a => y.step a ⊓ z.step (θ c' - a)).symm

namespace StepLog

theorem aevalIff : StepLog (0 : L2F L) 1 0 := by
  refine ⟨fun a => ?_, by simp [L2F.stepEqBot], fun a ha => by simp [L2F.stepEqBot, ha]⟩
  have : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [Int.cast_nonpos, Int.ceil_nonpos]
  simp [L2F.stepEqBot, this]
end StepLog

end APF
end
end

/- P.M53674 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace FromSum
open AGG SMS.Sub Matrix
variable {A : AGG} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

variable (d : ArakDeg A) {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem fromColsLeCard [DecidableEq ι'] {X : A.M.Sub (ι ⊕ ι')} (hX : A.StepGen X) :
    d.ratDefect X (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) ≤ lamBinEnt (Fintype.card ι + Fintype.card ι') := by
  rw [← swapEqCols d hX, add_comm]
  exact matLeCard d (sub16 _ hX)

theorem fromColsEqZero_2 [DecidableEq ι] (hS : A.StepGen S) (hS' : A.StepGen S') :
    d.ratDefect (dirSp S S') (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) = 0 := by
  rw [← swapEqCols d (smsSubmodules hS hS'), swap2, fromEqZero d hS' hS]

theorem fromColsEq (hS : A.StepGen S) (hS' : A.StepGen S') (t' : Matrix κ ι' ℚ) :
    d.ratDefect (dirSp S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.ratDefect S' t' := by
  classical
  have := d.smsEqSub2 (smsSubmodules hS hS') t' (fromCols (0 : Matrix ι' ι ℚ) 1)
  have hkerAux : dirSp S S' ⊓ SMS.Sub.comap (fromCols (0 : Matrix κ ι ℚ) t') ⊥ = dirSp S (S' ⊓ SMS.Sub.comap t' ⊥) :=
    aEqB fun x => by
      simp only [iffIff, sysActIff, dirIffInl, arAct6, arEqZero, zero_add, and_assoc]
  have hmapAux : (dirSp S S').map (fromCols (0 : Matrix ι' ι ℚ) 1) = S' := by
    rw [directSumSubmsId, SMS.Sub.matEqS, sup_eq_right]
    exact comapSmIff3.2 (by rw [comapEqTop]; exact le_top)
  rwa [mul_fromCols, Matrix.mul_zero, Matrix.mul_one, hkerAux, hmapAux, fromEqZero d hS hS',
    fromEqZero d hS (smsSub6 hS' _), add_zero, zero_add] at this

/-- 用线性估计证明左端表达式等于 d.ratDefect S t。 -/
theorem fromRowsEq_3 (hS : A.StepGen S) (t : Matrix κ ι ℚ) :
    d.ratDefect S (fromRows t (0 : Matrix κ' ι ℚ)) = d.ratDefect S t := by
  classical
  have := d.smsEqSub2 hS (fromCols (1 : Matrix κ κ ℚ) (0 : Matrix κ κ' ℚ)) (fromRows t 0)
  have hmapAux : S.map (fromRows t (0 : Matrix κ' ι ℚ)) = dirSp (S.map t) ⊥ := aEqB fun y => by
    simp only [specIffTop, dirIffInl, subIff3, arEqElim, arEqZero]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨⟨x, hx, e⟩, e'⟩
      exact ⟨x, hx, by rw [e, ← e', elimEqX]⟩
  have hzeroA : d.ratDefect (S ⊓ SMS.Sub.comap t ⊥) (fromRows t (0 : Matrix κ' ι ℚ)) = 0 :=
    d.valEqZero62 (smsSub6 hS t) <| le_bot_iff.1 <| comapSmIff3.2 fun x hx => by
      rw [sysActIff, subIff3, arEqElim, arEqZero, subIff3.1 (sysActIff.1 hx.2), Sum.elim_zero_zero]
  rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_zero, add_zero, hzeroA, hmapAux,
    fromColsEqZero_2 d (sub16 t hS) sub21] at this
  linarith

end FromSum
end APF
end
end

/- P.M44771 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace FromSum
open AGG SMS.Sub Matrix
variable {A : AGG} (d : ArakDeg A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

/-- 由双向不等式得到有限类型的基数的比较关系。 -/
theorem triA (hS : A.StepGen S) (hS' : A.StepGen S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.ratDefect S t₁ + d.ratDefect S' t₂ - lamBinEnt (Fintype.card ι + Fintype.card ι') ≤
      d.ratDefect (dirSp S S') (fromBlocks t₁ t₃ 0 t₂) := by
  classical
  have hK := smsSub6 hS' t₂
  have gEqInl : (dirSp S S').map (fromBlocks t₁ t₃ 0 t₂) = dirSp ⊤ ⊤ := by
    refine le_antisymm (fun _ _ => ⟨xMemSub _, xMemSub _⟩) fun y _ => ?_
    obtain ⟨b, hb, e₂⟩ : (fun k => y (.inr k)) ∈ (S'.map t₂).1 := h₂ ▸ xMemSub _
    obtain ⟨a, ha, e₁⟩ : (fun k => y (.inl k)) - arAct A.M.W t₃ b ∈ (S.map t₁).1 := h₁ ▸ xMemSub _
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    rw [arEqElim2, arEqZero, zero_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [e₁, e₂, sub_add_cancel, elimEqX]
  have hkerAux : dirSp S S' ⊓ SMS.Sub.comap (fromCols (0 : Matrix κ' ι ℚ) t₂) ⊥ = dirSp S (S' ⊓ SMS.Sub.comap t₂ ⊥) :=
    aEqB fun x => by
      simp only [iffIff, sysActIff, dirIffInl, arAct6, arEqZero, zero_add, and_assoc]
  have top : d.ratDefect (dirSp S (S' ⊓ SMS.Sub.comap t₂ ⊥)) (fromBlocks t₁ t₃ 0 t₂) =
      d.ratDefect (dirSp S (S' ⊓ SMS.Sub.comap t₂ ⊥)) (fromCols t₁ t₃) := by
    rw [← fromRowsEq_3 d (κ' := κ') (smsSubmodules hS hK) (fromCols t₁ t₃)]
    refine d.huSubmSysEq (smsSubmodules hS hK) fun x hx => ?_
    rw [sysActIff, subIff3, arAct8, arEqElim2, arEqElim, arAct6, arEqZero, arEqZero,
      subIff3.1 (sysActIff.1 (dirIffInl.1 hx).2.2), add_zero, sub_self]
  have mul := d.smsEqSub2 (smsSubmodules hS hS') (fromCols (0 : Matrix κ' κ ℚ) 1) (fromBlocks t₁ t₃ 0 t₂)
  have plus := d.matEqSubmSys hS hK t₁ t₃ (h₁ ▸ le_top)
  have cut := fromColsLeCard d (smsSub6 (smsSubmodules hS hK) (fromCols t₁ t₃))
  simp only [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, zero_add] at mul
  rw [hkerAux, top, gEqInl, fromEqZero d sub24 sub24, fromColsEq d hS hS'] at mul
  linarith

end FromSum
end APF
end
end

/- P.M06565 -/
section
open scoped BigOperators ENNReal
noncomputable section
namespace APF
namespace FromSum
open AGG SMS.Sub Matrix
variable {A : AGG} (d : ArakDeg A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S₀ : A.M.Sub ι} {S' : A.M.Sub ι'} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}

theorem matEqRel [DecidableEq ι] (ℓ : Nat.Primes) (X X' : A.M.Sub ι) :
    A.localReal ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (dirSp X X') =
      (A.pl ℓ).T.rel (A.realize ℓ (X ⊔ X')) (A.realize ℓ X ⊔ A.realize ℓ X') := by
  have cast : matZ ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = fromCols 1 1 := by
    ext k (i | i) <;> simp [Matrix.one_apply]
  rw [localReal, cast, A.realize_directSum, directSumSubmsId, directSumSubmsId, SMS.Sub.matEqS, SMS.Sub.matEqS, SMS.Sub.matEqS,
    SMS.Sub.matEqS]

/-- 逐步推得矩阵的比较关系。 -/
theorem fromColsBound_3 [DecidableEq ι] [DecidableEq κ] (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι}
    (h : ratIm s (X ⊓ X') = ratIm s X ⊓ ratIm s X') :
    A.localReal ℓ s X + A.localReal ℓ s X' + A.localReal ℓ (fromCols (1 : Matrix κ κ ℤ) 1) (dirSp (ratIm s X) (ratIm s X')) ≤
      A.localReal ℓ s (X ⊔ X') + A.localReal ℓ s (X ⊓ X') + A.localReal ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (dirSp X X') := by
  set T := (A.pl ℓ).T.toMSys
  have cNePow := T.rel5 (A.map_realize_le ℓ s X) (A.map_realize_le ℓ s X')
  have meet : T.rel (A.realize ℓ (ratIm s X) ⊓ A.realize ℓ (ratIm s X')) ((A.realize ℓ X).map s ⊓ (A.realize ℓ X').map s) ≤
      A.localReal ℓ s (X ⊓ X') := by
    rw [← comapMatEq, ← h, localReal, comapMatEq ℓ X X']
    exact T.relBd _ (leInfInfLeLeftLe _ _ _)
  have join : T.rel (A.realize ℓ (ratIm s X ⊔ ratIm s X')) (A.realize ℓ (ratIm s X) ⊔ A.realize ℓ (ratIm s X')) +
      T.rel (A.realize ℓ (ratIm s X) ⊔ A.realize ℓ (ratIm s X')) ((A.realize ℓ X).map s ⊔ (A.realize ℓ X').map s) ≤
      A.localReal ℓ s (X ⊔ X') + T.rel (A.realize ℓ (X ⊔ X')) (A.realize ℓ X ⊔ A.realize ℓ X') := by
    rw [← T.rel_add (sup_le_sup (A.map_realize_le ℓ s X) (A.map_realize_le ℓ s X'))
      (sup_le ((A.realize ℓ).mono le_sup_left) ((A.realize ℓ).mono le_sup_right)), ← SMS.Sub.subSubmodules, ← SMS.Sub.subSubmodules]
    exact (T.relBd2 _ ((A.realize ℓ (X ⊔ X')).map s) _).trans (add_le_add_right (T.relBd5 _ _ _) _)
  rw [matEqRel, matEqRel, show A.localReal ℓ s X + A.localReal ℓ s X' = _ from cNePow, add_right_comm,
    (add_right_comm) (A.localReal _ _ _)]
  exact add_le_add ((add_comm _ _).trans_le join) meet

include d in
theorem primesBound_2 [DecidableEq ι] [DecidableEq κ] (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι} (hX : A.StepGen X)
    (hX' : A.StepGen X') (h : ratIm s (X ⊓ X') = ratIm s X ⊓ ratIm s X') :
    A.globalDefect s X + A.globalDefect s X' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ (ratIm s X) (ratIm s X') ≤
      A.globalDefect s (X ⊔ X') + A.globalDefect s (X ⊓ X') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ X X' := by
  have sum : A.globalReal s X + A.globalReal s X' + A.globalReal (fromCols (1 : Matrix κ κ ℤ) 1) (dirSp (ratIm s X) (ratIm s X')) ≤
      A.globalReal s (X ⊔ X') + A.globalReal s (X ⊓ X') + A.globalReal (fromCols (1 : Matrix ι ι ℤ) 1) (dirSp X X') := by
    simp only [globalReal, ← tsum_add, ← mul_add]
    exact tsum_le_tsum fun ℓ => mul_le_mul_right (fromColsBound_3 ℓ s h) _
  have f₁ := d.summable s X hX
  have f₂ := d.summable s X' hX'
  have f₃ := d.summable (fromCols (1 : Matrix κ κ ℤ) 1) _
    (smsSubmodules (sub16 (matZ ℚ s) hX) (sub16 (matZ ℚ s) hX'))
  have f₄ := d.summable s _ (smsSup hX hX')
  have f₅ := d.summable s _ (smsInf hX hX')
  have f₆ := d.summable (fromCols (1 : Matrix ι ι ℤ) 1) _ (smsSubmodules hX hX')
  have := ENNReal.toReal_mono (by finiteness) sum
  rw [ENNReal.toReal_add (by finiteness) f₃, ENNReal.toReal_add f₁ f₂, ENNReal.toReal_add (by finiteness) f₆,
    ENNReal.toReal_add f₄ f₅, ← primesReal f₁, ← primesReal f₂, ← primesReal f₃, ← primesReal f₄, ← primesReal f₅, ← primesReal f₆] at this
  simpa only [mat86, globalDefect] using this

theorem isUnitNeEq (t : Matrix κ ι ℚ) (X : A.M.Sub ι) : ratIm (mat195 t) X = X.map t := by
  rw [ratIm, matEqMat, smulSmulEq (IsUnit.mk0 _ (by exact_mod_cast (valPos34 t).ne'))]

theorem degEq_11 (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    d.suppGtLog S₀ t U + d.deg U = d.deg (S₀ ⊓ U.comap t) - d.deg (S₀ ⊓ SMS.Sub.comap t ⊥) +
      A.globalDefect (mat195 t) (S₀ ⊓ U.comap t) - FMS.rank U * Real.log (denMat t) := by
  have hkerAux : restrictedKernel (mat195 t) (S₀ ⊓ U.comap t) = S₀ ⊓ SMS.Sub.comap t ⊥ := by
    rw [restrictedKernel, matEqMat, comapSm6 (IsUnit.mk0 _ (by exact_mod_cast (valPos34 t).ne')), inf_assoc,
      ← SMS.Sub.comapSmId3, inf_bot_eq]
  rw [ArakDeg.suppGtLog, ArakDeg.ratDefect, ArakDeg.intDefect, hkerAux, isUnitNeEq, comapEqU ht]
  ring

/-- 用线性估计证明对数的比较关系。 -/
theorem degBoundAux_3 (h₀ : A.StepGen S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.StepGen U) (hU' : A.StepGen U') :
    (d.suppGtLog S₀ t U + d.deg U) + (d.suppGtLog S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U' -
      4 * Fintype.card ι ≤ (d.suppGtLog S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.suppGtLog S₀ t (U ⊓ U') + d.deg (U ⊓ U')) := by
  classical
  have meet : S₀ ⊓ (U ⊓ U').comap t = (S₀ ⊓ U.comap t) ⊓ (S₀ ⊓ U'.comap t) := by
    rw [SMS.Sub.comapSmId3, inf_inf_distrib_left]
  have join : S₀ ⊓ (U ⊔ U').comap t = (S₀ ⊓ U.comap t) ⊔ (S₀ ⊓ U'.comap t) := by
    have hle : (S₀ ⊓ U.comap t) ⊔ (S₀ ⊓ U'.comap t) ≤ S₀ := sup_le inf_le_left inf_le_left
    have hK : SMS.Sub.comap t ⊥ ⊓ S₀ ≤ (S₀ ⊓ U.comap t) ⊔ (S₀ ⊓ U'.comap t) :=
      le_sup_of_le_left (le_inf inf_le_right (inf_le_of_left_le (monotoneSetoid t bot_le)))
    conv_lhs => rw [← comapEqU ht U, ← comapEqU ht U', ← SMS.Sub.subSubmodules, SMS.Sub.algEqI, inf_comm,
      sup_inf_assoc_of_le _ hle, sup_eq_left.2 hK]
  have cNePow := primesBound_2 d (mat195 t) (comapSubm10 (t := t) h₀ hU) (comapSubm10 (t := t) h₀ hU')
    (by rw [← meet, isUnitNeEq, isUnitNeEq, isUnitNeEq, comapEqU ht, comapEqU ht, comapEqU ht])
  have sup := d.degBd (comapSubm10 (t := t) h₀ hU) (comapSubm10 (t := t) h₀ hU')
  have logAbs := congrArg (· * Real.log (denMat t)) (FMS.rankinf U U')
  rw [isUnitNeEq, isUnitNeEq, comapEqU ht, comapEqU ht] at cNePow
  simp only [degEq_11 d ht, meet, join]
  linarith

end FromSum
end APF
end
end

/- P.M22145 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem triA (hS : A.StepGen S) (hS' : A.StepGen S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.ratDefect S t₁ + d.ratDefect S' t₂ - lamBinEnt (Fintype.card ι + Fintype.card ι') ≤
      d.ratDefect (dirSp S S') (Matrix.fromBlocks t₁ t₃ 0 t₂) :=
  FromSum.triA d hS hS' t₃ h₁ h₂

variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}
theorem suppGtLog_bot (h₀ : A.StepGen S₀) : d.suppGtLog S₀ t ⊥ = 0 :=
  d.valEqZero62 (FromSum.smsSub6 h₀ t) (le_bot_iff.1 (SMS.Sub.comapSmIff3.2 inf_le_right))
theorem topEq_25 : d.suppGtLog S₀ t ⊤ = d.ratDefect S₀ t := by
  rw [suppGtLog, SMS.Sub.subEqTop2, inf_top_eq]
theorem degBoundAux_3 (h₀ : A.StepGen S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.StepGen U) (hU' : A.StepGen U') :
    (d.suppGtLog S₀ t U + d.deg U) + (d.suppGtLog S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U' -
      4 * Fintype.card ι ≤ (d.suppGtLog S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.suppGtLog S₀ t (U ⊓ U') + d.deg (U ⊓ U')) :=
  FromSum.degBoundAux_3 d h₀ ht hU hU'
theorem oneLeLog4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.IsFinGenerated z → BinFm.IntStep z R → 1 ≤ |x| →
    d.ratDefect (sub37 z R) (mat110 x R) ≤ z.mom1 * Real.log |(x : ℝ)| + C * R ^ 2 * Real.log (2 * R) :=
  ⟨160, by norm_num, fun _ _ _ hfin hz hx => FromSum.oneLeLog4 d hfin hz hx⟩

end ArakDeg
end APF
end
end

/- P.M52287 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace WordFromColsTheory
open AGG SMS.Sub Matrix
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] (d : ArakDeg A)
  {a : ℝ} {X X' : smSMon A σ} {t : X.matrixSymplecticGroup ρ} {t' : X'.matrixSymplecticGroup ρ}

def intE (X : smSMon A σ) (t : X.matrixSymplecticGroup ρ) (J : ℕ) : ℝ := d.ratDefect (X.S J) (t J)

def PowModel (X : smSMon A σ) (t : X.matrixSymplecticGroup ρ) : Prop :=
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((X.S J).map (t J) : A.M.Sub ρ) = ⊤

theorem MatrixFilterCond.smMem2 (h : MatrixFilterCond a X' t' X t) (full : PowModel X' t') : PowModel X t := by
  obtain ⟨g, -, h⟩ := h
  filter_upwards [h, full] with J h full
  refine top_le_iff.1 (full ▸ ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (h x hx).1, (h x hx).2.symm⟩

theorem subEqCard (A : AGG) (ρ : Type) [Fintype ρ] : FMS.rank (⊤ : A.M.Sub ρ) = Fintype.card ρ := by
  rw [FMS.rankmass, A.mass, mul_one]

theorem MatrixFilterCond.integralEqGt_2 (h : MatrixFilterCond a X' t' X t) (full : PowModel X' t') :
    FilterCond_4 σ (intE d X' t') fun J => intE d X t J + Fintype.card ρ * a * σ.u J := by
  have algebraicNumbersIffAdjoin := h.smMem2 full
  obtain ⟨g, n, h⟩ := h
  refine .aAux (K := Fintype.card ρ + 3) (by positivity) fun ε hε => ?_
  filter_upwards [h, full, algebraicNumbersIffAdjoin, n ε hε, (X.cardGt2.add X'.cardGt2).logBd25 hε] with J h full algebraicNumbersIffAdjoin n lamBinEnt
  have := d.optionLeftEqZero (X.word J) (X'.word J) (Real.exp_pos _) n (t := t J) (t' := t' J)
    (comapSmIff3.2 fun x hx => (h x hx).1)
    (fun x hx => by rw [SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct8, arActE, (h x hx).2, sub_self])
    (full.trans algebraicNumbersIffAdjoin.symm)
  rw [algebraicNumbersIffAdjoin, subEqCard, Real.log_exp] at this
  unfold intE
  linarith

theorem MatrixFilterCond.limBd (h : MatrixFilterCond a X' t' X t) (full : PowModel X' t') {x' x : ℝ}
    (h' : Tendsto (fun J => intE d X' t' J / σ.u J) σ.𝒰 (𝓝 x'))
    (h'' : Tendsto (fun J => intE d X t J / σ.u J) σ.𝒰 (𝓝 x)) : x' ≤ x + Fintype.card ρ * a :=
  (h.integralEqGt_2 d full).limBd h' (by simpa only [add_div] using h''.add (tendstoGtMul_2 σ _))

theorem MatrixFilterCond.integralEq_7 (h : MatrixFilterCond 0 X' t' X t) (full : PowModel X' t') : FilterCond_4 σ (intE d X' t') (intE d X t) := by
  simpa only [mul_zero, zero_mul, add_zero] using h.integralEqGt_2 d full

theorem integralEqGt {s : X'.matrixSymplecticGroup ρ'} (w : X'.matrixSymplecticGroup ρ) (full : PowModel X t) (algebraicNumbersIffAdjoin : PowModel X' s) :
    FilterCond_4 σ (fun J => intE d X t J + intE d X' s J) (intE d (X.xGtCols X') fun J => fromBlocks (t J) (w J) 0 (s J)) := by
  intro ε hε
  filter_upwards [full, algebraicNumbersIffAdjoin, (X.cardGt2.add X'.cardGt2).logBd25 hε] with J full algebraicNumbersIffAdjoin lamBinEnt
  have := d.triA (X.word J) (X'.word J) (w J) full algebraicNumbersIffAdjoin
  unfold intE
  linarith

theorem submodSystemSubEq {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.StepGen S) {t : Matrix ρ ι ℚ} {t' : Matrix ρ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) : d.ratDefect S' t' = d.ratDefect S t := by
  have key : ∀ z : ι → A.M.W, arAct A.M.W (reindexMat ℚ e) z = fun k => z (e.symm k) :=
    arAct10 e.symm _ (fun k => by simp [reindexMat]) fun k i h => by simp [reindexMat, ← Equiv.eq_symm_apply, h]
  have h₁ : S' = reindexSp e S := aEqB fun x => (hm x).trans
    ⟨fun h => ⟨_, h, by simp [key]⟩, by rintro ⟨z, hz, rfl⟩; simpa [key, Function.comp_def] using hz⟩
  have h₂ : t' = t.submatrix (Equiv.refl ρ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.submatId6 e (Equiv.refl ρ) hS]

theorem fullTop (φ : ℝ) : PowModel (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) := .of_forall fun J => by
  classical
  rw [matrixAux_241, smulSmulEq (expPos_2 _ _).ne'.isUnit, SMS.Sub.matEqS]

theorem tendstoGtIntegralEq_2 (φ : ℝ) :
    Tendsto (fun J => intE d (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) J / σ.u J) σ.𝒰 (𝓝 (Fintype.card ρ * -φ)) := by
  classical
  refine ((tendstoGtLog_9 σ (-φ)).const_mul _).congr fun J => ?_
  have pos := expPos_2 (σ.u J) (-φ)
  rw [intE, matrixAux_241, d.add31 sub24 _ pos.ne', d.matEqZero11 sub24, SMS.Sub.matEqS, subEqCard, zero_add,
    ← Rat.cast_abs, abs_of_pos pos, mul_div_assoc]

omit [Fintype ρ] in
theorem MatrixFilterCond.belowMax (t : X.matrixSymplecticGroup ρ) (ϑ sumSubtypeAddSumSubtype : ℝ) :
    MatrixFilterCond (sumSubtypeAddSumSubtype - ϑ) X (fun J => expAux_19 (σ.u J) sumSubtypeAddSumSubtype • t J) X fun J => expAux_19 (σ.u J) ϑ • t J :=
  .squareAlt ((expGt_9 σ sumSubtypeAddSumSubtype).mul (expGt_7 σ ϑ)) fun J => by
    rw [smul_smul, inv_mul_cancel_right₀ (expPos_2 _ _).ne']

theorem topMatrix_2 (φ φ' : ℝ) : MatrixFilterCond (φ - φ') (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ') (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) := by
  classical
  exact (MatrixFilterCond.belowMax (X := smSMon.top A σ ρ) (fun _ => 1) (-φ) (-φ')).mono (by linarith)

theorem FilterExpCond.topMatrix {c : ℝ} (h : FilterExpCond σ c t) : MatrixFilterCond 0 X t (smSMon.top A σ ρ) (matrixAux_241 σ ρ (-c)) := by
  refine ⟨_, (h.smul (expGt_7 σ (- -c))).mono (by linarith), .of_forall fun J x _ => ⟨xMemSub _, ?_⟩⟩
  rw [arithmeticActionEq_34, actE, smul_smul, mul_inv_cancel₀ (expPos_2 _ _).ne', one_smul]

theorem tendstoGtIntegralEq_3 {φ φ' : ℝ} (h : MatrixFilterCond 0 (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) X t)
    (h' : MatrixFilterCond 0 X t (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ')) :
    Tendsto (fun J => intE d X t J / σ.u J) σ.𝒰 (𝓝 (ultralimit σ.𝒰 fun J => intE d X t J / σ.u J)) :=
  tendstoGt_20 (h.integralEq_7 d (fullTop φ)) (h'.integralEq_7 d (h.smMem2 (fullTop φ)))
    (tendstoGtIntegralEq_2 d φ) (tendstoGtIntegralEq_2 d φ')

end WordFromColsTheory
end APF
end
end

/- P.M74341 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace WordFromColsTheory
open AGG SMS.Sub Matrix
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] [Fintype κ'] {a : ℝ}

section monotoneL
variable {X X' : smSMon A σ} {t : X.matrixSymplecticGroup Unit} {t' : X'.matrixSymplecticGroup Unit}

def single2 (v : ρ → ℤ) (t : X.matrixSymplecticGroup Unit) : X.matrixSymplecticGroup ρ := fun J => of fun j i => v j * t J () i

omit [Fintype ρ] in
theorem singleEqEqMul (v : ρ → ℤ) (t : X.matrixSymplecticGroup Unit) : single2 v t = fun J => (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  ext J j i
  simp [single2, Matrix.mul_apply]

omit [Fintype ρ] in
theorem MatrixFilterCond.single2 (h : MatrixFilterCond a X' t' X t) (v : ρ → ℤ) : MatrixFilterCond a X' (single2 v t') X (single2 v t) := by
  simpa only [singleEqEqMul] using h.mul fun _ => of fun j (_ : Unit) => (v j : ℚ)

theorem FilterExpCond.single2 (h : FilterExpCond σ a t) (v : ρ → ℤ) : FilterExpCond σ a (single2 v t) := by
  simpa only [singleEqEqMul, zero_add] using (pGt (of fun j (_ : Unit) => (v j : ℚ))).mul (kGt σ _) h

theorem topSingleEq (v : ρ → ℤ) (φ : ℝ) :
    MatrixFilterCond 0 (smSMon.top A σ Unit) (single2 (X := smSMon.top A σ Unit) v (matrixAux_241 σ Unit φ)) (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) := by
  refine ⟨_, pGt (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ => ⟨xMemSub _, ?_⟩⟩
  rw [singleEqEqMul, arActE, arithmeticActionEq_34, arithmeticActionEq_34, map_smul]

theorem topMatrix_5 [DecidableEq ρ] {φ : ℝ} {s : X.matrixSymplecticGroup ρ} (h : ∀ j, MatrixFilterCond a (smSMon.top A σ Unit)
    (single2 (X := smSMon.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (matrixAux_241 σ Unit φ)) X s) :
    MatrixFilterCond a (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) X s := by
  let col (j : ρ) := single2 (X := smSMon.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (matrixAux_241 σ Unit φ)
  have one : ∀ j, MatrixFilterCond 0 (smSMon.top A σ ρ) (fun J => col j J * selA ℚ fun _ : Unit => j) (smSMon.top A σ Unit) (col j) :=
    fun j => .ofForall (fun _ _ => j) fun J x _ => ⟨xMemSub _, by rw [arActE, arAct7]⟩
  have sum := MatrixFilterCond.mprA Finset.univ fun j => (one j).trans' (h j)
  rw [zero_add] at sum
  convert sum using 2 with J
  ext k i
  simp [col, single2, matrixAux_241, selA, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, eq_comm]
end monotoneL

variable {X : κ → smSMon A σ} {X' : κ' → smSMon A σ} {t : ∀ i, (X i).matrixSymplecticGroup Unit} {t' : ∀ i, (X' i).matrixSymplecticGroup Unit}

def evalEqZero_3 (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).matrixSymplecticGroup Unit) : (smSMon.matGt2 X).matrixSymplecticGroup ρ := detNeZero2 fun i => single2 (v · i) (t i)
abbrev matrixGtTop (ρ : Type) [Fintype ρ] (X : κ → smSMon A σ) : smSMon A σ := (smSMon.matGt2 X).xGtCols (smSMon.top A σ ρ)
def subA (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).matrixSymplecticGroup Unit) : (matrixGtTop ρ X).matrixSymplecticGroup ρ :=
  fun J => fromCols (evalEqZero_3 v t J) (matrixAux_241 σ ρ φ J)

theorem inlIff_6 {J : ℕ} {x} :
    x ∈ ((matrixGtTop ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 :=
  (and_iff_left (xMemSub _)).trans smSMon.matrixGtIff

theorem matrixGt_43 (φ : ℝ) (v : Matrix ρ κ ℤ) : MatrixFilterCond 0 (smSMon.matGt2 X) (evalEqZero_3 v t) (matrixGtTop ρ X) (subA φ v t) :=
  .fromColsGt _ (smSMon.top A σ ρ) _ _
theorem topMatrix_4 (φ : ℝ) (v : Matrix ρ κ ℤ) : MatrixFilterCond 0 (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) (matrixGtTop ρ X) (subA φ v t) :=
  .fromColsGt_2 _ (smSMon.top A σ ρ) _ _
theorem singleEq_46 (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    MatrixFilterCond 0 (X i) (single2 (v · i) (t i)) (matrixGtTop ρ X) (subA φ v t) :=
  (MatrixFilterCond.mvPId12 X (fun i => single2 (v · i) (t i)) i).trans (matrixGt_43 φ v)
theorem fullAux_3 (φ : ℝ) (v : Matrix ρ κ ℤ) : PowModel (matrixGtTop ρ X) (subA φ v t) := (topMatrix_4 φ v).smMem2 (fullTop φ)

theorem matGt10 {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : smSMon A σ} {s : Y.matrixSymplecticGroup ρ}
    (h : ∀ i, MatrixFilterCond a (X i) (single2 (v · i) (t i)) Y s) (h' : MatrixFilterCond a (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) Y s) :
    MatrixFilterCond a (matrixGtTop ρ X) (subA φ v t) Y s :=
  (MatrixFilterCond.matGt2 h).xGtCols h'

theorem topMatrix_3 {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, FilterExpCond σ c (t i)) (hc : -c ≤ φ) :
    MatrixFilterCond 0 (matrixGtTop ρ X) (subA φ v t) (smSMon.top A σ ρ) (matrixAux_241 σ ρ (-c)) :=
  matGt10 (fun i => ((h i).single2 _).topMatrix) ((topMatrix_2 _ _).mono (by linarith))

theorem matrixGtTopMatrix {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → MatrixFilterCond a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    MatrixFilterCond a (matrixGtTop ρ X') (subA φ' (v * q) t') (matrixGtTop ρ X) (subA φ v t) := by
  refine matGt10 (fun i' => ?_) (((topMatrix_2 φ φ').mono hφ).trans (topMatrix_4 φ v))
  have term : ∀ i, MatrixFilterCond a (X' i') (fun J => (q i i' : ℚ) • single2 (v · i) (t' i') J) (matrixGtTop ρ X) (subA φ v t) := by
    intro i
    by_cases hq : q i i' = 0
    · simpa only [hq, Int.cast_zero, zero_smul] using MatrixFilterCond.aevalIff
    · have := (MatrixFilterCond.squareAlt (xGt σ (q i i')) fun _ => rfl).trans' ((h i i' hq).single2 (v · i))
      rw [zero_add] at this
      exact this.trans (singleEq_46 φ v i)
  convert MatrixFilterCond.mprA Finset.univ term using 2 with J
  ext j k
  simp [single2, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, mul_left_comm, mul_assoc]

theorem fromColsGtInl [DecidableEq ρ] {X : κ ⊕ ρ → smSMon A σ} {t : ∀ i, (X i).matrixSymplecticGroup Unit} {φ φ' : ℝ} (hφ : φ ≤ φ')
    (v : Matrix ρ κ ℤ) (h : ∀ j, MatrixFilterCond 0 (X (.inr j)) (t (.inr j)) (smSMon.top A σ Unit) (matrixAux_241 σ Unit φ))
    (h' : ∀ j, MatrixFilterCond 0 (smSMon.top A σ Unit) (matrixAux_241 σ Unit φ) (X (.inr j)) (t (.inr j))) :
    MatrixFilterCond 0 (matrixGtTop ρ X) (subA φ' (fromCols v 1) t) (matrixGtTop ρ fun i => X (.inl i)) (subA φ v fun i => t (.inl i)) ∧
    MatrixFilterCond 0 (matrixGtTop ρ fun i => X (.inl i)) (subA φ v fun i => t (.inl i)) (matrixGtTop ρ X) (subA φ' (fromCols v 1) t) := by
  refine ⟨matGt10 ?_ (((topMatrix_2 φ φ').mono (by linarith)).trans (topMatrix_4 φ v)),
    matGt10 (fun i => singleEq_46 φ' (fromCols v 1) (.inl i))
      (topMatrix_5 fun j => ((h' j).single2 _).trans (singleEq_46 φ' (fromCols v 1) (.inr j)))⟩
  rintro (i | j)
  · exact singleEq_46 (X := fun i => X (.inl i)) (t := fun i => t (.inl i)) φ v i
  · exact (((h j).single2 _).trans (topSingleEq _ φ)).trans (topMatrix_4 φ v)

theorem filterCondIntegralEq (d : ArakDeg A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) :
    FilterCond_4 σ (intE d (matrixGtTop ρ X) (subA φ (p * v) t)) (intE d (matrixGtTop ρ X) (subA φ v t)) := by
  have le : MatrixFilterCond 0 (matrixGtTop ρ X) (subA φ (p * v) t) (matrixGtTop ρ X) fun J => matZ ℚ p * subA φ v t J := by
    refine matGt10 (fun i => .trans (.ofeqA fun J => ?_) ((singleEq_46 φ v i).mul fun _ => matZ ℚ p))
      (.trans ⟨_, pGt (matZ ℚ p'), .of_forall fun J x _ => ⟨xMemSub _, ?_⟩⟩
        ((topMatrix_4 φ v).mul fun _ => matZ ℚ p))
    · ext j k
      simp [single2, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    · have : matZ ℚ p * matZ ℚ p' = 1 := by
        rw [matZ, matZ, ← Matrix.map_mul_intCast, hp, Matrix.map_one _ Int.cast_zero Int.cast_one]
      rw [arActE, arithmeticActionEq_34, arithmeticActionEq_34, map_smul, arAct4, this, arEqEval]
  have isUnitSubring : (matZ ℚ p).det = 1 := by rw [← Int.cast_det, det, Int.cast_one]
  refine (le.integralEq_7 d (fullAux_3 φ _)).trans fun ε hε => ?_
  filter_upwards [fullAux_3 (t := t) φ v, cLeMul σ 0 hε] with J full hJA
  rw [intE, d.mulEqLog ((matrixGtTop ρ X).word J) full (isUnitSubring ▸ one_ne_zero), isUnitSubring]
  simpa [intE] using hJA

theorem integralEqEq_16 (d : ArakDeg A) {X : κ ⊕ κ' → smSMon A σ} (t : ∀ i, (X i).matrixSymplecticGroup Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) :
    intE d (matrixGtTop (ρ ⊕ ρ') X) (subA φ (fromBlocks v w 0 v') t) J =
      intE d ((matrixGtTop ρ fun i => X (.inl i)).xGtCols (matrixGtTop ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (subA φ v (fun i => t (.inl i)) J) (fromCols (evalEqZero_3 w (fun i => t (.inr i)) J) 0) 0
          (subA φ v' (fun i => t (.inr i)) J)) J := by
  classical
  refine submodSystemSubEq d ((Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumSigmaDistrib fun i => (X i).ι J).symm.sumCongr (Equiv.refl _))) (smSMon.word _ J) (fun x => ?_) ?_
  · refine inlIff_6.trans (Sum.forall.trans (dirIffInl.trans ?_).symm)
    exact and_congr (inlIff_6 (X := fun i => X (.inl i))) (inlIff_6 (X := fun i => X (.inr i)))
  · rintro (k | k) ((⟨i, b⟩ | j) | (⟨i, b⟩ | j)) <;>
      simp [subA, evalEqZero_3, detNeZero2, single2, matrixEq_384]

end WordFromColsTheory
end APF
end
end

/- P.M28359 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0

theorem AGG.eEqMass (A : AGG) {k} (E E' E'' : BinFm.Data A.M k) (I I' : Finset MAI) (hI : Disjoint I I')
    (h : ∀ v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) Unit ((E.z v).step a))
    (h' : ∀ v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I') Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = (APF.RMA.box (E.z v) (E'.z v))) (p : ℚ × ℚ) (hp : p ≠ 0) :
    (E''.h A.mass).fiber p = (APF.RMA.box ((E.h A.mass).fiber p) ((E'.h A.mass).fiber p)) :=
  BinFm.add (fun S T hS hT => A.prod I I' hI S T hS hT) E E' E'' h h' hg hz p hp

end APF
end
end

/- P.M73340 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0

namespace AGG
variable {A : AGG} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
private def relOver9 (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.realize ℓ ((APF.RMA.box y z).step c)) (s.sup fun a => A.realize ℓ (y.step a ⊓ z.step (c - a)))

private theorem scalarEqReal (y z : A.M.F) : A.scalarIm ℓ y z = ∫ c, (relOver9 ℓ y z c).toReal := rfl

private theorem stepEqSupEqEq {y' z' : A.M.F} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : relOver9 ℓ y' z' c = relOver9 ℓ y z (θ c) := by
  simp only [relOver9, L2F.stepEq_34 θ hφ hy hz h, hy, hz, h]
  exact supEq_10 _ (fun a => A.realize ℓ (y.step a ⊓ z.step (θ c - a))) hφ

private theorem conv2 (hδ : 0 < δ) (hy : StepLog y δ R) (hz : StepLog z δ R) (c : ℝ) : relOver9 ℓ y z c =
    (convA ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).adjTop ℓ := by
  classical
  rw [relOver9, InrInlH3.adjTop, convE, ← hy.stepEqConv hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.pl ℓ).T.relBd _ (Finset.sup_le fun a _ => ?_))
  · simp only [convEqIcc, Finset.sup_image, Function.comp_def, hz.step27 hδ, le_refl]
  · refine ((A.realize ℓ).mono (hy.stepBd11 hδ c a)).trans ?_
    rw [hz.step27 hδ, comapMatEq]
    exact (NumRk10.subLeConv (monotoneAntitoneGt (hy.stepEqTop3 hδ le_rfl).1) (monotoneAntitoneGt (hz.stepEqTop3 hδ le_rfl).1).anti _ _).2 ℓ

private theorem scalarEqIoc2 (hδ : 0 < δ) (hy : StepLog y δ R) (hz : StepLog z δ R) :
    A.scalarIm ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((convA ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).adjTop ℓ).toReal := by
  obtain ⟨hY, hy'⟩ := hy.stepEqTop3 hδ le_rfl
  obtain ⟨hZImpl, hz'⟩ := hz.stepEqTop3 hδ le_rfl
  simp only [scalarEqReal, conv2 ℓ hδ hy hz]
  refine intEqSum2 hδ (fun i => ((convA _ _ _ i).adjTop ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.pl ℓ).T.rel_eq_zero_of_le ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((NumRk10.subLeConv (monotoneAntitoneGt hY) (monotoneAntitoneGt hZImpl).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.realize ℓ).mono (le_top.trans hy'.ge))
      ((A.realize ℓ).mono (le_top.trans (hz'.ge.trans (hZImpl.anti (by omega)))))
  · rw [convE, NumRk10.convEqBot hZImpl (not_le.1 h), subEqBot]
    exact bot_le

theorem scalarColumnImageEq_6 (y z : A.M.F) (c c' : ℝ) : A.scalarIm ℓ (y.shift c) (z.shift c') = A.scalarIm ℓ y z := by
  have h := stepEqSupEqEq ℓ (y := y) (z := z) (OrderIso.subRight (c + c')) (Equiv.subRight c).surjective
    (y.natAbsEqStep c) (z.natAbsEqStep c') fun a b => by simp; ring
  simp only [scalarEqReal, h]
  exact integral_sub_right_eq_self (fun a => (relOver9 ℓ y z a).toReal) (c + c')

theorem scalarColumnImageEq_5 (ξ : ℝ≥0) (y z : A.M.F) : A.scalarIm ℓ (ξ • y) (ξ • z) = ξ * A.scalarIm ℓ y z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RMA.zero_smul', RMA.zero_smul', scalarEqIoc2 ℓ one_pos StepLog.aevalIff StepLog.aevalIff]
    simp
  have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 hξ.pos
  have h := stepEqSupEqEq ℓ (y := y) (z := z) (OrderIso.divRight₀ (ξ : ℝ) hpos)
    (OrderIso.divRight₀ (ξ : ℝ) hpos).surjective (L2F.stepBd hξ y) (L2F.stepBd hξ z) fun a b => sub_div a b _
  simp only [scalarEqReal, h]
  exact (Measure.integral_comp_div (fun a => (relOver9 ℓ y z a).toReal) ξ).trans (by rw [abs_of_pos hpos, smul_eq_mul])

end AGG

namespace ArakDeg
variable {A : AGG} (d : ArakDeg A) {y z : A.M.F} {δ R : ℝ}
include d
open AGG

end ArakDeg
end APF
end
end

/- P.M45441 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) {y z : A.M.F} {δ R : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- 在给定条件下推出 d.InlBd C。 -/
theorem atTopAux_17 : ∀ᶠ C in atTop, d.InlBd C := by
  filter_upwards [eventually_ge_atTop ((3 + 4 * √gsRealA) * Real.pi)] with C hC x δ θ hδ a hx
  have fin : A.IsFinGenerated (((A.F x).discretize δ θ hδ).truncate a) := by
    refine ⟨L2F.rangeInlBd _ θ hδ a, fun b => ?_⟩
    rw [L2F.stepE]
    split_ifs
    exacts [sub24, smsGen ⟨x, _, hx, rfl⟩, sub21]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.normNonneg hδ
  have bound : ∀ b, -d.deg ((((A.F x).discretize δ θ hδ).truncate a).step b) ≤
      (3 + 4 * √gsRealA) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [L2F.stepE]
    split_ifs
    · rw [d.degEqZero2, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toGsGeo.stepEqNorm hx]
      refine binLeReal x.normNonneg hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.degEqZero, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.intgGtDeg fin).neg ((intgGtPow hs).const_mul _) bound
  rw [integral_const_mul, intEqMul hs] at le
  rw [D, ← integral_neg, (A.toGsGeo.normE hx).2]
  exact le.trans (by nlinarith)
theorem mes4 : ∀ᶠ C in atTop, d.LogLog C := by
  filter_upwards [eventually_ge_atTop 96] with C hC y z δ R hδ hR xEqZero sr8 hy hz
  have h := d.stepBd10 hδ hR xEqZero sr8 hy hz d.deg d.degEqZero d.degEqZero2 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.degBd hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [primesLog, D]
  linarith

variable (ν : CharZeroInj A) {S : A.M.Sub ι}
end ArakDeg
end APF
end
end

/- P.M34102 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0

namespace BinFm.IntStep
variable {K : Type} [Field K] {M : FMS.{0} K} {z : M.F} {r r' : ℕ}

end BinFm.IntStep

namespace AGG.SmSmH2
variable {A : AGG} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}

theorem lam2 (h : A.SmSmH2 lam c y) (le : c ≤ c') : A.SmSmH2 lam c' y :=
  fun J => ⟨(h J).1, (h J).2.lam2 (Nat.mul_le_mul_right _ le)⟩

theorem box (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c' z) : A.SmSmH2 lam (c + c') fun J => (APF.RMA.box (y J) (z J)) :=
  fun J => ⟨(hy J).1.box (hz J).1, add_mul c c' (lam J) ▸ (hy J).2.castBox (hz J).2⟩

theorem valStrictBd (hy : A.SmSmH2 lam c y) (g : ℕ → renamingGroup MAI) : A.SmSmH2 lam c fun J => A.toGsGeo.actFil (g J) (y J) :=
  fun J => ⟨(hy J).1.valStrictBd _, fun a => congrArg ((A.act.hom (g J)).app Unit) ((hy J).2.1 a),
    (congrArg _ (hy J).2.2.1).trans (SMS.Hom.appEqTop _), (congrArg _ (hy J).2.2.2).trans (SMS.Hom.appEqBot _)⟩

theorem const (A : AGG) (lam : ℕ → ℕ) : A.SmSmH2 lam 1 fun J => L2F.const (lam J) := fun J => by
  refine ⟨by simpa only [L2F.natAbsEqConst] using IsFinGenerated.aevalIff.natAbsA (lam J), .lowLeRfl (fun a => ?_) ⟨?_, ?_⟩⟩
  · have : a ≤ lam J ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ lam J := by
      rw [← Int.cast_natCast, Int.cast_le, Int.ceil_le]
    simp only [L2F.constEqBot, this]
  · exact fun a ha => L2F.constEqTop2 (ha.trans ((neg_nonpos.2 (by positivity)).trans (by positivity)))
  · exact fun a ha => L2F.constEqBot3 (by simpa using ha)

theorem exComputableCase (h : A.SmSmH2 lam c y) (J : ℕ) : ((lam J : ℝ≥0)⁻¹ • y J).LowS c := by
  refine ((h J).2.exComputableCase.smul _).mono ?_
  push_cast
  rw [mul_comm, mul_assoc]
  exact mul_le_of_le_one_right c.cast_nonneg mul_inv_le_one
end AGG.SmSmH2

theorem L2F.stepEq_33 {L : Type*} [CRL L] {n : ℕ} (hn : n ≠ 0) (y : L2F L) (b : ℝ) :
    ((n : ℝ≥0)⁻¹ • y).step b = y.step (b * n) := by
  rw [L2F.stepBd (by simpa using hn)]
  simp

end APF
end
end

/- P.M15542 -/
section
noncomputable section
namespace APF.FlatR.TagTranspose

variable {C R A B : Type}

theorem tagEq_3 (e : mvMat A) (c : ℝ) : (e.up c).matGroup = e.matGroup.up c := rfl

end APF.FlatR.TagTranspose
end
end
