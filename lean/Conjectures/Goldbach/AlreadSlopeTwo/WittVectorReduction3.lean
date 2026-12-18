import Conjectures.Goldbach.AlreadSlopeTwo.WittVectorReduction

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 逐层约化维特向量，比较模素数幂的线性作用与剩余域上的作用。 -/

section -- P.M46638
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace ArithAllDegreesFormCond_15
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 改写后证明关于维特向量的断言。 -/ theorem powDvdSub_2 {N : ℕ} {x : ZMod (p ^ (m + 1))} (h : (N : ZMod (p ^ (m + 1))) = x) :
    (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣ (x.val : WittVectorSubfieldCarrier p) - N := by
  have e : x.val ≡ N [MOD p ^ (m + 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, h]
  have d := map_dvd (Int.castRingHom (WittVectorSubfieldCarrier p)) e.symm.dvd
  simpa using d
/-- 分情况证明 (p : WittVectorSubfieldCarrier p) ∣ z。 -/
theorem zDivisibility (z : WittVectorSubfieldCarrier p) (h : z.coeff 0 = 0) : (p : WittVectorSubfieldCarrier p) ∣ z := by
  by_cases hz : z = 0
  · exact hz ▸ dvd_zero _
  obtain ⟨n, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
  cases n with
  | zero => exact absurd (by simpa using h) hb
  | succ n => exact ⟨(p : WittVectorSubfieldCarrier p) ^ n * b, by ring⟩
/-- 构造满足维特向量条件的 L。 -/ theorem expBd5 (x : WittVectorSubfieldCarrier p) (n : ℕ) : ∃ L : List (ℕ × PFC p),
    (p : WittVectorSubfieldCarrier p) ^ n ∣ x - (L.map fun d => (p : WittVectorSubfieldCarrier p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨L, z, hz⟩ := ih
    obtain ⟨y, hy⟩ := zDivisibility (z - WittVector.teichmuller p (z.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self])
    refine ⟨L ++ [(n, z.coeff 0)], y, ?_⟩
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    linear_combination hz + (p : WittVectorSubfieldCarrier p) ^ n * hy
/-- 化简后得到 v.RealZMODCond (m + 1) v。 -/ theorem realZMODCond_4 (v : IsUnitRealZMODCondCarrier p) : v.RealZMODCond (m + 1) v := fun l => by simp
/-- 改写后证明 v'.RealZMODCond (m + 1) v。 -/
theorem realZMODCond {v v' : IsUnitRealZMODCondCarrier p} (h : v.RealZMODCond (m + 1) v') : v'.RealZMODCond (m + 1) v := fun l => by
  rw [← neg_sub]
  exact dvd_neg.2 (h l)
/-- 改写后证明 v.RealZMODCond (m + 1) v''。 -/
theorem realZMODCondV {v v' v'' : IsUnitRealZMODCondCarrier p} (h : v.RealZMODCond (m + 1) v') (h' : v'.RealZMODCond (m + 1) v'') :
    v.RealZMODCond (m + 1) v'' := fun l => by
  rw [← sub_add_sub_cancel _ (v' l)]
  exact dvd_add (h l) (h' l)
/-- 改写后证明 (v + w).RealZMODCond (m + 1) (v' + w')。 -/
theorem realZMODCond_6 {v v' w w' : IsUnitRealZMODCondCarrier p} (h : v.RealZMODCond (m + 1) v') (h' : w.RealZMODCond (m + 1) w') :
    (v + w).RealZMODCond (m + 1) (v' + w') := fun l => by
  rw [Finsupp.add_apply, Finsupp.add_apply, add_sub_add_comm]
  exact dvd_add (h l) (h' l)
/-- 改写后证明 (c • v).RealZMODCond (m + 1) (c • v')。 -/
theorem realZMODCond_3 (c : WittVectorSubfieldCarrier p) {v v' : IsUnitRealZMODCondCarrier p} (h : v.RealZMODCond (m + 1) v') : (c • v).RealZMODCond (m + 1) (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (h l) c
/-- 求出 mvPolyAux_30 a l 的等价表达式。 -/ theorem mvPolyEq_54 (a : VecPow p m) (l : ℕ) : mvPolyAux_30 a l = ((a l).val : WittVectorSubfieldCarrier p) := rfl
/-- 由定义直接得到wittVectorTeichmuller的等式。 -/ theorem submodSubfieldEqZero : wittVectorTeichmuller ([] : List (VecPow p m × PFC p)) = 0 := rfl
/-- 求出 wittVectorTeichmuller (x :: u) 的等价表达式。 -/ theorem wittVectorEq_50 (x : VecPow p m × PFC p) (u : List (VecPow p m × PFC p)) :
    wittVectorTeichmuller (x :: u) = WittVector.teichmuller p x.2 • mvPolyAux_30 x.1 + wittVectorTeichmuller u := by
  simp [wittVectorTeichmuller]
/-- 求出 wittVectorTeichmuller (u ++ u') 的等价表达式。 -/
theorem addEq_118 (u u' : List (VecPow p m × PFC p)) : wittVectorTeichmuller (u ++ u') = wittVectorTeichmuller u + wittVectorTeichmuller u' := by
  simp [wittVectorTeichmuller]
/-- 给出 submodSubfieldSubfield_3 的逐点定义。 -/ def submodSubfieldSubfield_3 (l : ℕ) (L : List (ℕ × PFC p)) : List (VecPow p m × PFC p) :=
  L.map fun d => ((p : ZMod (p ^ (m + 1))) ^ d.1 • bVec l, d.2)
/-- 用归纳法证明维特向量的等式。 -/ theorem finsuppSingle_11 (l : ℕ) (L : List (ℕ × PFC p)) : wittVectorTeichmuller (submodSubfieldSubfield_3 (m := m) l L) =
    Finsupp.single l (L.map fun d =>
      WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittVectorSubfieldCarrier p)).sum := by
  induction L with
  | nil => simp [submodSubfieldSubfield_3, submodSubfieldEqZero]
  | cons d L ih =>
    rw [submodSubfieldSubfield_3, List.map_cons, wittVectorEq_50, ← submodSubfieldSubfield_3, ih, List.map_cons, List.sum_cons, Finsupp.single_add]
    congr 1
    simp only [mvPolyAux_30, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, mul_one]
/-- 化简后得到 y.1 0 = 0。 -/ theorem memMapMem {l : ℕ} (hl : l ≠ 0) (L : List (ℕ × PFC p)) : ∀ y ∈ submodSubfieldSubfield_3 (m := m) l L, y.1 0 = 0 := by
  intro y hy
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
  simp [hl]
/-- 用归纳法证明维特向量的等式。 -/ theorem powDvdWittVector (L : List (ℕ × PFC p)) : (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣
    (L.map fun d => WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittVectorSubfieldCarrier p)).sum -
      (L.map fun d => (p : WittVectorSubfieldCarrier p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := powDvdSub_2 (m := m) (N := p ^ d.1) (x := (p : ZMod (p ^ (m + 1))) ^ d.1) (by push_cast; rfl)
    push_cast at h
    have e : ∀ a b c e : WittVectorSubfieldCarrier p, a + b - (c + e) = (a - c) + (b - e) := fun _ _ _ _ => by ring
    rw [e]
    refine dvd_add ?_ ih
    have e' : WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittVectorSubfieldCarrier p) -
        (p : WittVectorSubfieldCarrier p) ^ d.1 * WittVector.teichmuller p d.2 =
        WittVector.teichmuller p d.2 * ((((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittVectorSubfieldCarrier p) - (p : WittVectorSubfieldCarrier p) ^ d.1) := by
      ring
    rw [e']
    exact dvd_mul_of_dvd_right h _
/-- 分情况证明与子域有关的存在性结论。 -/ theorem existsSubfield_3 (l : ℕ) (x : WittVectorSubfieldCarrier p) : ∃ L : List (ℕ × PFC p),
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
/-- 选取 u 使 (∀ y ∈ u, y.1 0 = 0)。 -/ theorem pow17 (w : IsUnitRealZMODCondCarrier p) (hw : w 0 = 0) : ∃ u : List (VecPow p m × PFC p), (∀ y ∈ u, y.1 0 = 0) ∧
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
/-- 求出 sumMvPoly g (v + v') 的等价表达式。 -/ theorem addEq_318 (g : stabPow p m) (v v' : IsUnitRealZMODCondCarrier p) : sumMvPoly g (v + v') = sumMvPoly g v + sumMvPoly g v' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _
/-- 改写后证明 sumMvPoly g (c • v) = c • sumMvPoly g v。 -/
theorem finsuppSumSmulIndexEq (g : stabPow p m) (c : WittVectorSubfieldCarrier p) (v : IsUnitRealZMODCondCarrier p) : sumMvPoly g (c • v) = c • sumMvPoly g v := by
  rw [sumMvPoly, Finsupp.sum_smul_index' fun k => zero_smul (WittVectorSubfieldCarrier p) (mvPolyAux_30 (g.1 (bVec k))), sumMvPoly, Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]
/-- 求出 sumMvPoly g (v - v') 的等价表达式。 -/ theorem subEq_112 (g : stabPow p m) (v v' : IsUnitRealZMODCondCarrier p) : sumMvPoly g (v - v') = sumMvPoly g v - sumMvPoly g v' :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _
/-- 改写后证明积的等式。 -/ theorem sumEq_209 (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) (l : ℕ) :
    sumMvPoly g v l = v.sum fun k x => x * mvPolyAux_30 (g.1 (bVec k)) l := by
  rw [sumMvPoly, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]
/-- 改写后证明关于和的断言。 -/ theorem realZMODCond_2 (g : stabPow p m) {v v' : IsUnitRealZMODCondCarrier p} (h : v.RealZMODCond (m + 1) v') :
    (sumMvPoly g v).RealZMODCond (m + 1) (sumMvPoly g v') := fun l => by
  rw [← Finsupp.sub_apply, ← subEq_112, sumEq_209, Finsupp.sum]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (by rw [Finsupp.sub_apply]; exact h k) _
/-- 改写后证明关于和的断言。 -/ theorem mvPolyRealZMODCond (g : stabPow p m) (a : VecPow p m) : (sumMvPoly g (mvPolyAux_30 a)).RealZMODCond (m + 1) (mvPolyAux_30 (g.1 a)) :=
  fun l => by
    have hs : (mvPolyAux_30 a).support ⊆ a.support := Finsupp.support_mapRange
    rw [sumEq_209, Finsupp.sum_of_support_subset _ hs _ fun k _ => zero_mul (mvPolyAux_30 (g.1 (bVec k)) l), mvPolyEq_54]
    simp only [mvPolyEq_54]
    have key : ((∑ k ∈ a.support, (a k).val * (g.1 (bVec k) l).val : ℕ) : ZMod (p ^ (m + 1))) = g.1 a l := by
      conv_rhs => rw [← Finsupp.sum_single a]
      rw [map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
      push_cast [ZMod.natCast_zmod_val]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have h := powDvdSub_2 key
    push_cast at h
    rw [← dvd_neg, neg_sub]
    exact h
/-- 用归纳法证明和的等式。 -/ theorem realZMODCondGt (g : stabPow p m) (u : List (VecPow p m × PFC p)) :
    (sumMvPoly g (wittVectorTeichmuller u)).RealZMODCond (m + 1) (wittVectorTeichmuller (u.map fun x => (g.1 x.1, x.2))) := by
  induction u with
  | nil =>
    rw [submodSubfieldEqZero, List.map_nil, submodSubfieldEqZero, sumMvPoly, Finsupp.sum_zero_index]
    exact realZMODCond_4 _
  | cons x u ih =>
    rw [wittVectorEq_50, addEq_318, finsuppSumSmulIndexEq, List.map_cons, wittVectorEq_50]
    exact realZMODCond_6 (realZMODCond_3 _ (mvPolyRealZMODCond g x.1)) ih
omit [Fact p.Prime] in
/-- 证明 g.1 v 0 = 0。 -/ theorem valueEqZero_152 {g : stabPow p m} (hH : valStrictBd g (hyp 1 0) = hyp 1 0) {v : VecPow p m} (hvAux : v 0 = 0) : g.1 v 0 = 0 :=
  sgModIff.1 (hH.le (Submodule.mem_map_of_mem (sgModIff.2 hvAux)))
omit [Fact p.Prime] in
/-- 改写后证明 g.1 v = v 0 • bVec 0 + g.1 (v.erase 0)。 -/
theorem withZeroMulIntEq {g : stabPow p m} (hg : g.1 (bVec 0) = bVec 0) (v : VecPow p m) : g.1 v = v 0 • bVec 0 + g.1 (v.erase 0) := by
  conv_lhs => rw [← Finsupp.single_add_erase 0 v]
  rw [map_add, ← Finsupp.smul_single_one, map_smul, hg]
omit [Fact p.Prime] in
/-- 利用外延性证明 g * sm42 0 u = sm42 0 (g.1 u) * g。 -/
theorem submodEq_93 {g : stabPow p m} (hg : g.1 (bVec 0) = bVec 0) (hH : valStrictBd g (hyp 1 0) = hyp 1 0) (u : VecPow p m) : g * sm42 0 u = sm42 0 (g.1 u) * g := by
  have off : ∀ v : VecPow p m, g.1 (v.erase 0) 0 = 0 := fun v => valueEqZero_152 hH Finsupp.erase_same
  have zero : ∀ v : VecPow p m, g.1 v 0 = v 0 := fun v => by
    rw [withZeroMulIntEq hg v, Finsupp.add_apply, off, add_zero, Finsupp.smul_apply, smul_eq_mul]
    simp
  have erase : (g.1 u).erase 0 = g.1 (u.erase 0) := by
    rw [withZeroMulIntEq hg u, Finsupp.erase_add, Finsupp.erase_of_notMem_support (f := g.1 (u.erase 0)) (by simpa using off u)]
    simp
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change g.1 ((sm42 0 u).1 v) = (sm42 0 (g.1 u)).1 (g.1 v)
  rw [smEqErase, smEqErase, map_add, map_smul, zero, erase]
section Action
variable {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ) {g : stabPow p m}
/-- 求出 X.a g * X.gam 0 u D t 的等价表达式。 -/ theorem gamEq_23 (hg : g.1 (bVec 0) = bVec 0) (hH : valStrictBd g (hyp 1 0) = hyp 1 0) (u : VecPow p m) (D : ℕ) (t : PFC p) :
    X.a g * X.gam 0 u D t = X.gam 0 (g.1 u) D t * X.a g := by
  have fix : X.sf8 g (X.nlA 0) = X.nlA 0 := by
    rw [← X.mvP33, X.sfEqMvP2 hH (u := 0) (by simpa using hg) 0]
    simp
  have comm : ∀ s : (PFC p)ˣ, X.a g * sgSub ((X.nlA 0).tor p D s) = sgSub ((X.nlA 0).tor p D s) * X.a g := fun s => by rw [X.torEqSF, fix]
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨s, rfl⟩
  · rw [X.gamEqOne, X.gamEqOne, mul_one, one_mul]
  · simp only [SFModules.gam, s.ne_zero, dite_false, Units.mk0_val]
    rw [← map_inv]
    simp only [mul_assoc]
    rw [← mul_assoc (X.a g), comm, mul_assoc, ← mul_assoc (X.a g) (X.a (sm42 0 u)), ← map_mul, submodEq_93 hg hH, map_mul, mul_assoc, comm]
/-- 求出 X.a g * X.subA6 D u 的等价表达式。 -/ theorem mulEq_372 (hg : g.1 (bVec 0) = bVec 0) (hH : valStrictBd g (hyp 1 0) = hyp 1 0) (u : List (VecPow p m × PFC p)) (D : ℕ) :
    X.a g * X.subA6 D u = X.subA6 D (u.map fun x => (g.1 x.1, x.2)) * X.a g := by
  induction u with
  | nil => simp [SFModules.subA6]
  | cons x u ih =>
    simp only [SFModules.subA6, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, gamEq_23 X hg hH, mul_assoc, ih, mul_assoc]
/-- 求出 X.a g • X.rkEqSm D u 的等价表达式。 -/
theorem mulSmulMulEqGt (hg : g.1 (bVec 0) = bVec 0) (hH : valStrictBd g (hyp 1 0) = hyp 1 0) (u : List (VecPow p m × PFC p)) (D : ℕ) :
    X.a g • X.rkEqSm D u = X.rkEqSm D (u.map fun x => (g.1 x.1, x.2)) := by
  rw [SFModules.rkEqSm, SFModules.rkEqSm, ← mul_smul, mulEq_372 X hg hH, mul_smul, X.zModSubfldEq g (.inl (Submodule.fg_span_singleton _))]
  congr 2
  rw [valStrictBd, Submodule.map_span, Set.image_singleton]
  simp [hg]
end Action
/-- 给出 submodSubfieldSubfield_5 的逐点定义。 -/ def submodSubfieldSubfield_5 (a : ℕ) (t : PFC p) (u : List (VecPow p m × PFC p)) : List (VecPow p m × PFC p) :=
  u.flatMap fun x => [(x.1 - x.1 a • bVec a, x.2), (x.1 a • bVec a, t * x.2)]
/-- 化简后得到 x.1 0 = 0。 -/ theorem valueEqZero_391 {a : ℕ} (ha : a ≠ 0) (t : PFC p) {u : List (VecPow p m × PFC p)} (hu : ∀ x ∈ u, x.1 0 = 0) :
    ∀ x ∈ submodSubfieldSubfield_5 a t u, x.1 0 = 0 := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [hu y hy, Ne.symm ha]
/-- 用归纳法证明维特向量的等式。 -/ theorem wittVectorEq_65 (a : ℕ) (t : PFC p) (u : List (VecPow p m × PFC p)) (l : ℕ) :
    wittVectorTeichmuller (submodSubfieldSubfield_5 a t u) l = if l = a then WittVector.teichmuller p t * wittVectorTeichmuller u l else wittVectorTeichmuller u l := by
  induction u with
  | nil => simp [submodSubfieldSubfield_5, submodSubfieldEqZero]
  | cons x u ih =>
    rw [submodSubfieldSubfield_5, List.flatMap_cons, ← submodSubfieldSubfield_5, addEq_118, wittVectorEq_50, wittVectorEq_50, submodSubfieldEqZero, wittVectorEq_50]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, mvPolyEq_54, ih, map_mul, add_zero]
    by_cases e : l = a
    · subst e
      simp only [↓reduceIte, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      simp
      ring
    · simp [e]
/-- 分情况证明关于维特向量的断言。 -/ theorem realZMODCondUpdate {a : ℕ} (t : PFC p) {u : List (VecPow p m × PFC p)} {w : IsUnitRealZMODCondCarrier p}
    (h : (wittVectorTeichmuller u).RealZMODCond (m + 1) w) :
    (wittVectorTeichmuller (submodSubfieldSubfield_5 a t u)).RealZMODCond (m + 1) (w.update a (WittVector.teichmuller p t * w a)) := fun l => by
  rw [wittVectorEq_65, Finsupp.update_apply]
  split_ifs with e
  · subst e
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (h l) _
  · exact h l
/-- 给出 subfieldAux_42 的逐点定义。 -/ def subfieldAux_42 (u : List (VecPow p m × PFC p)) : submSubfldSubfld2 p m ℕ := u.map fun x => (x.1, fun i => subfieldAux_7 i x.2)
/-- 给出 subfieldAux_74 的逐点定义。 -/ def subfieldAux_74 (a : ℕ) (u : List (VecPow p m × PFC p)) : monCol (ℕ → PFC p) :=
  (u.map fun x => ((x.1 a).val : ℤ) • colId fun i => subfieldAux_7 i x.2).sum
/-- 给出 submodSubfieldSubfield_4 的逐点定义。 -/ def submodSubfieldSubfield_4 (a : ℕ) (u : List (VecPow p m × PFC p)) : toAffPt9 p m ℕ :=
  finAdj (u.map fun x => (x.1 - x.1 a • bVec a, fun i => subfieldAux_7 i x.2))
/-- 改写后证明 ((c.val : ℤ)) • v = c • v。 -/ theorem castSmulEqZsmulZModEq (c : ZMod (p ^ (m + 1))) (v : VecPow p m) : ((c.val : ℤ)) • v = c • v := by
  rw [← Int.cast_smul_eq_zsmul (ZMod (p ^ (m + 1))), Int.cast_natCast, ZMod.natCast_zmod_val]
/-- 求出 finAdj (subfieldAux_42 u) 的等价表达式。 -/ theorem subfieldEq_16 (a : ℕ) (u : List (VecPow p m × PFC p)) :
    finAdj (subfieldAux_42 u) = smA (subfieldAux_74 a u) (bVec a) + submodSubfieldSubfield_4 a u := by
  induction u with
  | nil => simp [subfieldAux_42, subfieldAux_74, submodSubfieldSubfield_4, finAdj, srMvPS3]
  | cons x u ih =>
    simp only [subfieldAux_42, subfieldAux_74, submodSubfieldSubfield_4, List.map_cons, List.sum_cons, finsupp17] at ih ⊢
    rw [ih, add37, colEqFinsupp, castSmulEqZsmulZModEq]
    have e : (Finsupp.single (fun i => subfieldAux_7 i x.2) x.1 : toAffPt9 p m ℕ) = Finsupp.single (fun i => subfieldAux_7 i x.2) (x.1 a • bVec a) +
          Finsupp.single (fun i => subfieldAux_7 i x.2) (x.1 - x.1 a • bVec a) := by
      rw [← Finsupp.single_add, add_sub_cancel]
    rw [e]
    abel
/-- 用归纳法证明 submodSubfieldSubfield_4 a u s a = 0。 -/
theorem valueEqZero_393 (a : ℕ) (u : List (VecPow p m × PFC p)) (s : ℕ → PFC p) : submodSubfieldSubfield_4 a u s a = 0 := by
  classical
  induction u with
  | nil => simp [submodSubfieldSubfield_4, finAdj]
  | cons x u ih =>
    simp only [submodSubfieldSubfield_4, List.map_cons, finsupp17] at ih ⊢
    rw [Finsupp.add_apply, Finsupp.add_apply, ih, Finsupp.single_apply]
    split_ifs <;> simp
/-- 求出 subfieldAux_7 D (t * s) 的等价表达式。 -/ theorem mulEq_428 (D : ℕ) (t s : PFC p) : subfieldAux_7 D (t * s) = subfieldAux_7 D t * subfieldAux_7 D s :=
  map_mul _ t s
/-- 求出 colId r * (z • colId s) 的等价表达式。 -/ theorem colEqEq_4 (r s : ℕ → PFC p) (z : ℤ) : colId r * (z • colId s) = z • colId (r * s) := by
  rw [mul_smul_comm, colId, colId, colId, MonoidAlgebra.single_mul_single, one_mul]
/-- 用归纳法证明子域的等式。 -/ theorem subfieldEqColEq (a : ℕ) (t : (PFC p)ˣ) (u : List (VecPow p m × PFC p)) :
    finAdj (subfieldAux_42 (submodSubfieldSubfield_5 a (t : PFC p) u)) =
      smA ((colId fun i => ((adjoinRoot i t : (PFC p)ˣ) : PFC p)) * subfieldAux_74 a u) (bVec a) + submodSubfieldSubfield_4 a u := by
  induction u with
  | nil => simp [subfieldAux_42, submodSubfieldSubfield_5, subfieldAux_74, submodSubfieldSubfield_4, finAdj, srMvPS3]
  | cons x u ih =>
    have e : (fun i => subfieldAux_7 i ((t : PFC p) * x.2)) = (fun i => ((adjoinRoot i t : (PFC p)ˣ) : PFC p)) * fun i => subfieldAux_7 i x.2 :=
      funext fun i => mulEq_428 i _ _
    simp only [subfieldAux_42, submodSubfieldSubfield_5, subfieldAux_74, submodSubfieldSubfield_4, List.flatMap_cons, List.map_append, List.map_cons,
      List.map_nil, List.sum_cons, add112, finsupp17] at ih ⊢
    rw [ih, mul_add, add37, colEqEq_4, colEqFinsupp, castSmulEqZsmulZModEq, ← e, show finAdj ([] : submSubfldSubfld2 p m ℕ) = 0 from rfl]
    abel
section Points
variable {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)
/-- 用子域定义 atomSup_2。 -/ def atomSup_2 (u : List (VecPow p m × PFC p)) (D : ℕ) : Ω.F := X.rkEqSm D (submodSubfieldSubfield D u)
/-- 要求存在 u 使 (∀ x ∈ u, x.1 0 = 0)。 -/
def SubmodSubfieldSubfieldCond_4 (w : IsUnitRealZMODCondCarrier p) (y : Ω.F) : Prop := ∃ u : List (VecPow p m × PFC p), (∀ x ∈ u, x.1 0 = 0) ∧
  (wittVectorTeichmuller u).RealZMODCond (m + 1) w ∧ AtTopCond_2 p (atomSup_2 X u) y
/-- 用子域定义 epsilonAux_2。 -/ def epsilonAux_2 (w : IsUnitRealZMODCondCarrier p) : Ω.F := @Classical.epsilon _ ⟨X.ζ ⊥⟩ (SubmodSubfieldSubfieldCond_4 X w)
omit [Fact p.Prime] in
/-- 逐步推得 AtTopCond_2 p x y。 -/ theorem hcAnd_2 {L : Type} [CRL L] {x x' : ℕ → L2F L} {y : L2F L}
    (h : ∃ c : ℝ, ∀ᶠ D in atTop, SuccH (x D) (x' D) (c / (p : ℝ) ^ D)) (h' : AtTopCond_2 p x' y) : AtTopCond_2 p x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD => add_div c c' ((p : ℝ) ^ D) ▸ hD.1.trans hD.2⟩
/-- 证明关于AtTopCond_2的断言。 -/ theorem atomSupEpsilon (lim : PrimeSubfieldCond_2) (hcg : SubmodSubfieldSubfieldCond_2 X) (hca : SubmodSubfieldSubfieldCond_3 X)
    (u : List (VecPow p m × PFC p)) (w : IsUnitRealZMODCondCarrier p) (hu : ∀ x ∈ u, x.1 0 = 0) (hw : (wittVectorTeichmuller u).RealZMODCond (m + 1) w) :
    AtTopCond_2 p (atomSup_2 X u) (epsilonAux_2 X w) := by
  obtain ⟨y, hy⟩ := (lim p Ω (atomSup_2 X u)).1 (hca u)
  obtain ⟨u', hu', hw', hl⟩ := Classical.epsilon_spec (p := SubmodSubfieldSubfieldCond_4 X w) ⟨y, u, hu, hw, hy⟩
  exact hcAnd_2 (hcg u u' hu hu' (realZMODCondV hw (realZMODCond hw'))) hl
/-- 求出 X.a g • epsilonAux_2 X w 的等价表达式。 -/
theorem epsilonEq (lim : PrimeSubfieldCond_2) (hcg : SubmodSubfieldSubfieldCond_2 X) (hca : SubmodSubfieldSubfieldCond_3 X) (g : stabPow p m) (w : IsUnitRealZMODCondCarrier p)
    (hw : w 0 = 0) (hg : g.1 (bVec 0) = bVec 0) (hH : valStrictBd g (hyp 1 0) = hyp 1 0) : X.a g • epsilonAux_2 X w = epsilonAux_2 X (sumMvPoly g w) := by
  obtain ⟨u, hu, hc⟩ := pow17 (m := m) w hw
  have hu' : ∀ x ∈ u.map (fun x => (g.1 x.1, x.2)), x.1 0 = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact valueEqZero_152 hH (hu y hy)
  have exMatFull : AtTopCond_2 p (atomSup_2 X (u.map fun x => (g.1 x.1, x.2))) (X.a g • epsilonAux_2 X w) := by
    obtain ⟨c, hc'⟩ := atomSupEpsilon X lim hcg hca u w hu hc
    refine ⟨c, hc'.mono fun D hD => ?_⟩
    have e : atomSup_2 X (u.map fun x => (g.1 x.1, x.2)) D = X.a g • atomSup_2 X u D := by
      rw [atomSup_2, atomSup_2, mulSmulMulEqGt X hg hH]
      simp [submodSubfieldSubfield, List.map_map, Function.comp_def]
    rw [e]
    exact hD.smul _
  exact (lim p Ω _).2.1 _ _ exMatFull (atomSupEpsilon X lim hcg hca _ _ hu'
    (realZMODCondV (realZMODCond (realZMODCondGt g u)) (realZMODCond_2 g hc)))
/-- 构造满足子域条件的 c。 -/ theorem existsAtTopTor {a : ℕ} (ha : a ≠ 0) (t : (PFC p)ˣ) (u : List (VecPow p m × PFC p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, SuccH (sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • atomSup_2 X u D)
      (atomSup_2 X (submodSubfieldSubfield_5 a (t : PFC p) u) D) (c / (p : ℝ) ^ D) := by
  have s₁ := (X.valBd35 (subfieldAux_42 u)).smul fun D i => sgSub ((X.nlA a).tor p D (adjoinRoot i t))
  rw [subfieldEq_16 a u] at s₁
  have s₂ := X.torGt ha (subfieldAux_74 a u) (valueEqZero_393 a u) fun i => adjoinRoot i t
  have s₃ := X.valBd35 (subfieldAux_42 (submodSubfieldSubfield_5 a (t : PFC p) u))
  rw [subfieldEqColEq a t u] at s₃
  obtain ⟨c, hc⟩ := s₁.trans (s₂.trans s₃.symm)
  have e : ∀ v : List (VecPow p m × PFC p), ∀ D, X.valBd13 (subfieldAux_42 v) D D = atomSup_2 X v D := fun v D => by
    simp [SFModules.valBd13, submSubfldSubfld2.at, subfieldAux_42, atomSup_2, submodSubfieldSubfield, List.map_map, Function.comp_def]
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have h := hD D
  simp only at h
  rwa [e, e] at h
/-- 逐步推得维特向量的等式。 -/ theorem torGt_2 (lim : PrimeSubfieldCond_2) (hcg : SubmodSubfieldSubfieldCond_2 X) (hca : SubmodSubfieldSubfieldCond_3 X) {a : ℕ} (t : (PFC p)ˣ)
    (w : IsUnitRealZMODCondCarrier p) (ha : a ≠ 0) (hw : w 0 = 0) : AtTopCond_2 p (fun D => sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • epsilonAux_2 X w)
      (epsilonAux_2 X (w.update a (WittVector.teichmuller p (t : PFC p) * w a))) := by
  obtain ⟨u, hu, hc⟩ := pow17 (m := m) w hw
  obtain ⟨c₁, h₁⟩ := atomSupEpsilon X lim hcg hca u w hu hc
  obtain ⟨c₂, h₂⟩ := existsAtTopTor X ha t u
  obtain ⟨c₃, h₃⟩ := atomSupEpsilon X lim hcg hca _ _ (valueEqZero_391 ha _ hu) (realZMODCondUpdate (t : PFC p) hc)
  refine ⟨c₁ + c₂ + c₃, (h₁.and (h₂.and h₃)).mono fun D hD => ?_⟩
  have h := ((hD.1.smul (sgSub ((X.nlA a).tor p D (adjoinRoot D t)))).symm.trans hD.2.1).trans hD.2.2
  rwa [← add_div, ← add_div] at h
end Points
end ArithAllDegreesFormCond_15
open ArithAllDegreesFormCond_15 in
/-- 由 lim 推出 ArithAllDegreesFormCond_15。 -/ theorem limEpsilon : ArithAllDegreesFormCond_15 := by
  intro lim p _ m Ω κ X _ hcg hca
  exact ⟨{ pt := epsilonAux_2 X
           word := fun u w hu hw => atomSupEpsilon X lim hcg hca u w hu hw
           move := fun g w hw hg hH => epsilonEq X lim hcg hca g w hw hg hH
           smLeSum := fun a t w ha hw => torGt_2 X lim hcg hca t w ha hw }⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M44710
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace PrimeSubfieldCond_7
variable {p m : ℕ}
/-- 改写后证明 c = 0。 -/ theorem cEqZero_9 {a : VecPow p m} (ha : SgRk a) {c : ZMod (p ^ (m + 1))} (h : c • a = 0) : c = 0 := by
  obtain ⟨g, rfl⟩ := ha
  have e : g.1 (c • bVec 0) = g.1 0 := by rw [map_smul, map_zero]; exact h
  simpa using DFunLike.congr_fun (g.1.injective e) 0
/-- 化简后得到 eval2 (bVec 0) ⊓ isHomMap a j = ⊥。 -/ theorem aevalEqEqBot {a : VecPow p m} (h0 : a 0 = 0) (j : ℕ) : eval2 (bVec 0) ⊓ isHomMap a j = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx₂
  have e := DFunLike.congr_fun hd 0
  simp [h0] at e
  simp [← e]
variable [Fact p.Prime]
/-- 由双向不等式得到左端表达式等于 isHomMap (bVec 0) (m + 1 - j)。 -/ theorem aevalEqEqAdd_2 {a : VecPow p m} (h0 : a 0 = 0) (ha : SgRk a) {j : ℕ} (hj : j ≤ m + 1) :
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
      have := Submodule.sub_mem _ hx₂ (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self (bVec 0 : VecPow p m)))
      rwa [smul_add, add_sub_cancel_left] at this
    rw [aevalEqEqBot h0, Submodule.mem_bot, hb, smul_smul] at hcb
    have hc := cEqZero_9 ha hcb
    rw [mul_comm, ← AddIsComplIff.zModIff3, AddIsComplIff.zModIff2 le_rfl, Nat.sub_sub_self hj] at hc
    obtain ⟨d, rfl⟩ := hc
    rw [smul_add, mul_comm _ d, mul_smul, mul_smul, kill, smul_zero, add_zero]
    exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
  · refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
    have := Submodule.smul_mem (eval2 (bVec 0 + b)) ((p : ZMod (p ^ (m + 1))) ^ j) (Submodule.mem_span_singleton_self _)
    rwa [smul_add, kill, add_zero] at this
/-- 改写后证明关于维特向量的断言。 -/ theorem mvPolyZMod_3 (a : VecPow p m) (k : ℕ) :
    (mvPolyAux_30 ((p : ZMod (p ^ (m + 1))) ^ k • a)).RealZMODCond (m + 1) ((p : WittVectorSubfieldCarrier p) ^ k • mvPolyAux_30 a) := by
  intro l
  set n := p ^ k * (a l).val with hn
  have cast : ((p : ZMod (p ^ (m + 1))) ^ k • a) l = (n : ZMod (p ^ (m + 1))) := by
    simp [hn]
  have e : (n : WittVectorSubfieldCarrier p) = ((p ^ (m + 1) : ℕ) : WittVectorSubfieldCarrier p) * (n / p ^ (m + 1) : ℕ) + (n % p ^ (m + 1) : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have e' : (p : WittVectorSubfieldCarrier p) ^ k * ((a l).val : WittVectorSubfieldCarrier p) = n := by simp [hn]
  refine ⟨-((n / p ^ (m + 1) : ℕ) : WittVectorSubfieldCarrier p), ?_⟩
  simp only [mvPolyAux_30, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, cast, ZMod.val_natCast, e', e]
  push_cast
  ring
variable {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}
/-- 利用外延性证明左端表达式等于 X.ζ (eval2 (bVec 0 + b))。 -/ theorem subfieldEqTor {b : VecPow p m} (hb : b 0 = 0) (D : ℕ) :
    X.rkEqSm D (submodSubfieldSubfield D [(b, 1)]) = X.ζ (eval2 (bVec 0 + b)) := by
  have h1 : Units.mk0 (1 : PFC p) one_ne_zero = 1 := Units.ext rfl
  have hr : subfieldAux_7 (p := p) D 1 = 1 := map_one (iterateFrobeniusEquiv (PFC p) p D).symm
  simp only [submodSubfieldSubfield, List.map_cons, List.map_nil, hr, SFModules.rkEqSm, SFModules.subA6, List.prod_cons, List.prod_nil, mul_one]
  rw [SFModules.gam, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.zModSubfldEq _ (Or.inl (Submodule.fg_span_singleton _)), aevalId3L, smEqErase, Finsupp.single_eq_same, one_smul,
    Finsupp.erase_of_notMem_support (by simpa using hb)]
/-- 改写后证明维特向量的等式。 -/ theorem wittVectorEq (hL : PrimeSubfieldCond_2) (O : WordSubmodSubfieldSubfieldRule X) {a : VecPow p m} (h0 : a 0 = 0) (k : ℕ) :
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
/-- 由双向不等式得到条件 PrimeSubfieldCond_7。 -/ theorem zModSubmodSubfield : PrimeSubfieldCond_7 := by
  intro hL p _ m Ω κ X O a j h0 ha hj
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hbdAux
  have fg : ∀ v : VecPow p m, ModulesH (eval2 v) := fun v => Or.inl (Submodule.fg_span_singleton v)
  have hE : isHomMap (bVec 0 : VecPow p m) (m + 1 - j) ≤ eval2 (bVec 0) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have disjointSpan := aevalEqEqBot h0 j
  refine ⟨SFModules.Over.zeta (X := X) (show RkH 1 0 (isHomMap a j) from Or.inl ⟨Submodule.fg_span_singleton _, ?_⟩), ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (sgModIff.2 (by simp [h0]))
  have hLE : isHomMap a j ⊓ isHomMap (bVec 0 : VecPow p m) (m + 1 - j) = ⊥ := eq_bot_iff.2 (disjointSpan ▸ le_inf (inf_le_right.trans hE) inf_le_left)
  have hsup : isHomMap a j ⊔ isHomMap (bVec 0 : VecPow p m) (m + 1 - j) ⊔ eval2 (bVec 0) = eval2 (bVec 0 + b) ⊔ eval2 (bVec 0) := by
    rw [sup_assoc, sup_eq_right.2 hE]
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
    · have := Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self (bVec 0 + b)))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (bVec 0 : VecPow p m)) : (bVec 0 : VecPow p m) ∈ eval2 (bVec 0 + b) ⊔ eval2 (bVec 0))
      rwa [add_sub_cancel_left] at this
    · exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hinf : (isHomMap a j ⊔ isHomMap (bVec 0 : VecPow p m) (m + 1 - j)) ⊓ eval2 (bVec 0) = isHomMap (bVec 0 : VecPow p m) (m + 1 - j) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hE, inf_comm, disjointSpan, sup_bot_eq]
  rw [X.bGt.mod (isHomMap a j) (isHomMap (bVec 0 : VecPow p m) (m + 1 - j)) (fg _) (fg _), hLE, X.bGt.bot, boxEqTop,
    X.bGt.mod (isHomMap a j ⊔ isHomMap (bVec 0 : VecPow p m) (m + 1 - j)) (eval2 (bVec 0 : VecPow p m)) (.inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))) (fg _),
    wittVectorEq hL O h0, X.bGt.mod (eval2 (bVec 0 + b)) (eval2 (bVec 0 : VecPow p m)) (fg _) (fg _), hsup, hinf, aevalEqEqAdd_2 h0 ha hj]
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M94242
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC)
variable {p : ℕ} [Fact p.Prime]
/-- 分情况证明 IsFrame w。 -/ private theorem unfoldLinearIndependentIff {A σ : Type} [Fintype σ] [DecidableEq σ] (w : Matrix σ A (WittVectorSubfieldCarrier p)) (f : σ → A)
    (α₀ : σ) (hd : ∀ α, (w α (f α)).coeff 0 ≠ 0)
    (ho : ∀ α, α ≠ α₀ → ∀ β, β ≠ α → (w α (f β)).coeff 0 = 0) : IsFrame w := by
  unfold IsFrame
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ β, ∑ α, g α * (w α (f β)).coeff 0 = 0 := fun β => by
    simpa [Finset.sum_apply] using congrFun hg (f β)
  have h0 : g α₀ = 0 := by
    have := ev α₀
    rw [Finset.sum_eq_single α₀ (fun α _ hα => by rw [ho α hα α₀ (Ne.symm hα), mul_zero]) (by simp)] at this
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
/-- 证明 IsFrame (Matrix.of fun (_ : Unit) => v)。 -/ private theorem matrixGt_28 {A : Type} (v : A → WittVectorSubfieldCarrier p) (a : A) (ha : (v a).coeff 0 ≠ 0) :
    IsFrame (Matrix.of fun (_ : Unit) => v) := unfoldLinearIndependentIff _ (fun _ => a) () (fun _ => ha) (fun _ h => absurd rfl h)
/-- 分情况证明 (p : WittVectorSubfieldCarrier p) ∣ x。 -/
private theorem zDivisibility (x : WittVectorSubfieldCarrier p) (h : x.coeff 0 = 0) : (p : WittVectorSubfieldCarrier p) ∣ x := by
  by_cases hx : x = 0
  · exact hx ▸ dvd_zero _
  obtain ⟨k, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
  cases k with
  | zero => simp at h; exact absurd h hb
  | succ k => exact ⟨(p : WittVectorSubfieldCarrier p) ^ k * b, by ring⟩
/-- 用归纳法证明与维特向量有关的存在性结论。 -/ private theorem expBd5 (n : ℕ) (x : WittVectorSubfieldCarrier p) : ∃ t : ℕ → PFC p,
    (p : WittVectorSubfieldCarrier p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t c) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t, y, hy⟩ := ih
    obtain ⟨z, hz⟩ := zDivisibility (y - WittVector.teichmuller p (y.coeff 0)) (by
      have := (WittVector.constantCoeff (p := p) (R := PFC p)).map_sub y (WittVector.teichmuller p (y.coeff 0))
      simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self] at this
      exact this)
    refine ⟨fun c => if c < n then t c else y.coeff 0, z, ?_⟩
    have e : ∑ c ∈ Finset.range n, (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (if c < n then t c else y.coeff 0) =
        ∑ c ∈ Finset.range n, (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t c) :=
      Finset.sum_congr rfl fun c hc => by rw [ite_eq_left (Finset.mem_range.1 hc)]
    simp only [Finset.sum_range_succ, e, lt_irrefl, ite_false]
    calc x - (∑ c ∈ Finset.range n, (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t c) +
          (p : WittVectorSubfieldCarrier p) ^ n * WittVector.teichmuller p (y.coeff 0))
        = (p : WittVectorSubfieldCarrier p) ^ n * (y - WittVector.teichmuller p (y.coeff 0)) := by rw [← sub_sub, hy]; ring
      _ = (p : WittVectorSubfieldCarrier p) ^ (n + 1) * z := by rw [hz]; ring
section TruncCarrier
variable {A J : Type} [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ}
/-- 根据条件分段定义 arithmeticAllDegreesForm_48。 -/
private def arithmeticAllDegreesForm_48 (a : A) (k : J → A) (s : J → WittVectorSubfieldCarrier p) (l : A) : WittVectorSubfieldCarrier p :=
  (if l = a then 1 else 0) + ∑ j, if k j = l then s j else 0
/-- 根据条件分段定义 matrixAux_184。 -/
private def matrixAux_184 (k : J → A) (s : J → WittVectorSubfieldCarrier p) (b : Fin N × J) : A ⊕ (Fin N × J) → WittVectorSubfieldCarrier p :=
  Sum.elim (fun l => if k b.2 = l then s b.2 else 0) fun b' => if b' = b then 1 else 0
/-- 给出 matrixAux_393 的逐点定义。 -/ private def matrixAux_393 (a : A) (k : J → A) (s : J → WittVectorSubfieldCarrier p) :
    Matrix (Option (Fin N × J)) (A ⊕ (Fin N × J)) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun α => α.elim (Sum.elim (arithmeticAllDegreesForm_48 a k s) 0) (matrixAux_184 k s)
/-- 给出 matrixAux_677 的逐点定义。 -/ private def matrixAux_677 (a : A) (k : J → A) (s : J → WittVectorSubfieldCarrier p) (i : Fin N) (t : Finset J) :
    Matrix (Option J) (A ⊕ (Fin N × J)) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun α => α.elim (Sum.elim (arithmeticAllDegreesForm_48 a k s) 0 - ∑ j ∈ t, matrixAux_184 k s (i, j)) fun j => matrixAux_184 k s (i, j)
/-- 根据条件分段定义 matrixAux_420。 -/ private def matrixAux_420 (a : A) (i : Fin N) : A ⊕ (Fin N × J) → ℤ :=
  Sum.elim (fun l => if l = a then 1 else 0) fun b => if b.1 = i then -1 else 0
variable {a : A} {k : J → A} {s : J → WittVectorSubfieldCarrier p}
omit [Fintype J] in
/-- 分情况证明 (matrixAux_184 k s b (.inl a)).coeff 0 = 0。 -/ private theorem matrixEqZero_79 (hka : ∀ j, k j = a → s j = 0) (b : Fin N × J) :
    (matrixAux_184 k s b (.inl a)).coeff 0 = 0 := by
  by_cases h : k b.2 = a
  · simp [matrixAux_184, h, hka _ h]
  · simp [matrixAux_184, h]
omit [DecidableEq J] in
/-- 分情况证明 arithmeticAllDegreesForm_48 a k s a = 1。 -/ private theorem oneEq_161 (hka : ∀ j, k j = a → s j = 0) : arithmeticAllDegreesForm_48 a k s a = 1 := by
  simp only [arithmeticAllDegreesForm_48, ite_true]
  rw [Finset.sum_eq_zero fun j _ => by by_cases h : k j = a <;> simp [h, hka], add_zero]
/-- 化简后得到 IsFrame (matrixAux_393 (N := N) a k s)。 -/ private theorem matrixAux_352 (hka : ∀ j, k j = a → s j = 0) : IsFrame (matrixAux_393 (N := N) a k s) := by
  refine unfoldLinearIndependentIff _ (fun α => α.elim (.inl a) .inr) none (fun α => ?_) fun α hα β hβ => ?_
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
/-- 分情况证明 IsFrame (matrixAux_677 a k s i t)。 -/ private theorem matrixAux_561 (hka : ∀ j, k j = a → s j = 0) (i : Fin N) (t : Finset J) :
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
/-- 利用外延性证明左端表达式等于 matrixAux_677 a k s i (insert j t)。 -/ private theorem matrixEq_841 (i : Fin N) {t : Finset J} {j : J} (hj : j ∉ t) :
    (matrixAux_677 a k s i t).updateRow none (matrixAux_677 a k s i t none + ((p : WittVectorSubfieldCarrier p) ^ 0 * -1) • matrixAux_677 a k s i t (some j)) =
      matrixAux_677 a k s i (insert j t) := by
  refine Matrix.ext fun α β => ?_
  cases α with
  | none =>
    simp only [Matrix.updateRow_self, matrixAux_677, Matrix.of_apply, Option.elim, Finset.sum_insert hj, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, pow_zero, one_mul, smul_eq_mul]
    ring
  | some j' => simp [matrixAux_677, Matrix.updateRow_ne]
/-- 分情况证明维特向量的等式。 -/ private theorem matrixEq_786 (i : Fin N) :
    matrixAux_677 a k s i Finset.univ none = fun β => ((matrixAux_420 (J := J) a i β : ℤ) : WittVectorSubfieldCarrier p) := by
  funext β
  cases β with
  | inl l =>
    simp only [matrixAux_677, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inl, Finset.sum_apply, matrixAux_184, arithmeticAllDegreesForm_48, matrixAux_420]
    split_ifs <;> simp
  | inr b =>
    simp only [matrixAux_677, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inr, Finset.sum_apply, matrixAux_184, matrixAux_420, Pi.zero_apply, zero_sub]
    by_cases h : b.1 = i
    · rw [ite_eq_left h, Finset.sum_eq_single b.2 (fun j _ hj => ite_eq_right fun e => hj (by rw [e])) (by simp)]
      simp [Prod.ext_iff, h]
    · rw [ite_eq_right h, Finset.sum_eq_zero fun j _ => ite_eq_right fun e => h (by rw [e])]
      simp
end TruncCarrier
section Rule
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ρ : SubmodZModCarrier W n} {κ : ℝ}
/-- 根据条件分段定义 arithmeticAllDegreesForm_59。 -/ private def arithmeticAllDegreesForm_59 {σ : Type} (j₀ : Fin n) (e : σ → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  fun q => if q.2 = j₀ then e q.1 else 0
/-- 分情况证明和式的归属条件。 -/ private theorem sumEq_277 {σ ι : Type} (j₀ : Fin n) (e : ι → σ → ℝ≥0) (t : Finset ι) :
    arithmeticAllDegreesForm_59 j₀ (∑ i ∈ t, e i) = ∑ i ∈ t, arithmeticAllDegreesForm_59 j₀ (e i) := by
  funext q
  simp only [arithmeticAllDegreesForm_59, Finset.sum_apply]
  split_ifs <;> simp
/-- 求出 arithmeticAllDegreesForm_59 j₀ (c • e) 的等价表达式。 -/ private theorem smulApplyEq {σ : Type} (j₀ : Fin n) (c : ℝ≥0) (e : σ → ℝ≥0) :
    arithmeticAllDegreesForm_59 j₀ (c • e) = c • arithmeticAllDegreesForm_59 j₀ e := by
  funext q
  simp only [arithmeticAllDegreesForm_59, Pi.smul_apply]
  split_ifs <;> simp
/-- 逐点验证和式的比较关系。 -/ private theorem singleEq_81 {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n) :
    arithmeticAllDegreesForm_59 j₀ (fun _ : σ => (1 : ℝ≥0)) = ∑ α, arithmeticAllDegreesForm_59 j₀ (Pi.single α 1) := by
  rw [← sumEq_277]
  congr 1
  funext β
  simp [Finset.sum_apply, Pi.single_apply]
/-- 化简后得到和式的等式。 -/ private theorem sumEq_247 {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n) (e e' : σ → ℝ≥0) :
    ∑ x, ∑ y, (arithmeticAllDegreesForm_59 j₀ e x : ℝ) * Ultralimits.cardEqT σ n κ x y * (arithmeticAllDegreesForm_59 j₀ e' y : ℝ) =
      ((j₀ : ℕ) + 1) * κ * ∑ α, (e α : ℝ) * e' α := by
  simp only [arithmeticAllDegreesForm_59, Ultralimits.cardEqT, Fintype.sum_prod_type]
  simp [apply_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring
/-- 化简后得到 ρ E w 0 = 0。 -/ private theorem valueEqZero_708 (hρ : BaseSubmodZModBotData ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (E : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hE : LocU fun ω α => E α ω) (hw : IsFrame w) : ρ E w 0 = 0 := by
  simpa [RMA.zero_smul'] using hρ.smul E w 0 0 hE hw
omit [NeZero p] in
/-- 求出 Φ (∑ i ∈ t, c i) 的等价表达式。 -/ private theorem sumEq_404 {X X' ι : Type} (Φ : (X → ℝ≥0) → W.M.F) (Φ' : (X' → ℝ≥0) → W.M.F)
    (add : ∀ a b, Φ (a + b) = (APF.RMA.box (Φ a) (Φ b))) (add' : ∀ a b, Φ' (a + b) = (APF.RMA.box (Φ' a) (Φ' b))) (zero : Φ 0 = Φ' 0)
    (c : ι → X → ℝ≥0) (c' : ι → X' → ℝ≥0) (hc : ∀ i, Φ (c i) = Φ' (c' i)) (t : Finset ι) : Φ (∑ i ∈ t, c i) = Φ' (∑ i ∈ t, c' i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add, add', hc, ih]
/-- 逐点验证矩阵的等式。 -/ private theorem singleEqMatrix_3 (hρ : BaseSubmodZModBotData ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (E : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hE : LocU fun ω α => E α ω) (hw : IsFrame w) (α : σ)
    (j₀ : Fin n) : ρ E w (arithmeticAllDegreesForm_59 j₀ (Pi.single α 1)) = ρ E (Matrix.of fun _ : Unit => w α) (Pi.single ((), j₀) 1) := by
  let i : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
  have hi : ∀ u, i u = α := fun _ => rfl
  rw [hρ.sub E w i _ hE hw fun q hq => ?_]
  · congr 1
    funext q
    simp [arithmeticAllDegreesForm_59, Pi.single_apply, Prod.ext_iff, hi]
  · have : q.1 ≠ α := fun h => hq ⟨(), h.symm⟩
    simp [arithmeticAllDegreesForm_59, this]
/-- 改写后证明距离的等式。 -/ private theorem distEqSum_3 (hρ : BaseSubmodZModBotData ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ] (E : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hE : LocU fun ω α => E α ω)
    (hw : IsFrame w) (j₀ : Fin n) (e e' : σ → ℝ≥0) : dist (ρ E w (arithmeticAllDegreesForm_59 j₀ e)) (ρ E w (arithmeticAllDegreesForm_59 j₀ e')) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * ∑ α, ((e α : ℝ) - e' α) ^ 2 := by
  rw [distEqMatrix, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw, sumEq_247, sumEq_247, sumEq_247]
  have e : ∑ α, ((e α : ℝ) - e' α) ^ 2 = ∑ α, (e α : ℝ) * e α + ∑ α, (e' α : ℝ) * e' α - 2 * ∑ α, (e α : ℝ) * e' α := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  ring
/-- 求出 ρ Z (Matrix.of fun _ : Unit => v) q 的等价表达式。 -/ private theorem matrixEq_546 (hρ : BaseSubmodZModBotData ζ ρ κ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (Z : A → MSS → ZMod (p ^ n)) (E : A ⊕ B → MSS → ZMod (p ^ n)) (hEZ : ∀ l, E (.inl l) = Z l)
    (hZImpl : LocU fun ω α => Z α ω) (hE : LocU fun ω α => E α ω) (v : A → WittVectorSubfieldCarrier p)
    (hvAux : IsFrame (Matrix.of fun _ : Unit => v)) (q : Unit × Fin n → ℝ≥0) : ρ Z (Matrix.of fun _ : Unit => v) q = ρ E (Matrix.of fun _ : Unit => Sum.elim v 0) q := by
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
/-- 逐点验证维特向量的等式。 -/ private theorem zModEq_147 (hρ : BaseSubmodZModBotData ζ ρ κ) {A : Type} [Fintype A] [DecidableEq A]
    (E : A → MSS → ZMod (p ^ n)) (hE : LocU fun ω α => E α ω) (L : A → ℤ) (a : A) (ha : L a = 1)
    (q : Unit × Fin n → ℝ≥0) : (LocU fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω) ∧
      ρ E (Matrix.of fun _ : Unit => fun β => ((L β : ℤ) : WittVectorSubfieldCarrier p)) q = ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * E β ω) q := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) := AddMonoidHom.mk' (fun v _ => ∑ β, (L β : ZMod (p ^ n)) * v β) fun v v' => by
      funext _
      simp [mul_add, Finset.sum_add_distrib]
  have hu : LocU fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω := hE.comp (ResGeo.cardEqSubtype f fun c => ⟨Pi.single a (c ()), funext fun _ => by
      simp [f, Pi.single_apply, ha]⟩)
  refine ⟨hu, ?_⟩
  have one : IsFrame (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) := unfoldLinearIndependentIff _ id () (fun _ => by simp) fun _ h => absurd rfl h
  have h := hρ.pull E (Matrix.of fun (_ : Unit) β => L β) (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) q hE hu one
  simp only [Matrix.one_mul, Matrix.of_apply] at h
  rw [← hρ.base _ q hu, h]
  rfl
end Rule
section CastMatrixCond
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ρ : SubmodZModCarrier W n} {κ : ℝ}
  {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ} {a : A} {k : J → A} {s : J → WittVectorSubfieldCarrier p}
/-- 根据条件分段定义 elimAux_52。 -/ private def elimAux_52 (i : Fin N) : Option (Fin N × J) → ℝ≥0 :=
  fun α => α.elim 1 fun b => if b.1 = i then 1 else 0
/-- 给出 elimAux_120 的逐点定义。 -/ private def elimAux_120 (N : ℕ) : Option (Fin N × J) → ℝ≥0 := fun α => α.elim 1 fun _ => (N : ℝ≥0)⁻¹
/-- 用归纳法证明ρ的等式。 -/ private theorem matrixEq_776 (hρ : BaseSubmodZModBotData ζ ρ κ) (E : A ⊕ (Fin N × J) → MSS → ZMod (p ^ n))
    (hE : LocU fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N) (t : Finset J) :
    ρ E (matrixAux_677 a k s i t) (arithmeticAllDegreesForm_59 j₀ fun _ => 1) = ρ E (matrixAux_677 a k s i ∅) (arithmeticAllDegreesForm_59 j₀ fun _ => 1) := by
  induction t using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih =>
    rw [← ih, ← matrixEq_841 i hj]
    exact hρ.mvPDvdEval E _ _ none (some j) 0 (-1) (by simp) hE (matrixAux_561 hka i t) fun _ => le_rfl
/-- 逐点验证ρ的等式。 -/ private theorem matrixEq_592 (hρ : BaseSubmodZModBotData ζ ρ κ) (E : A ⊕ (Fin N × J) → MSS → ZMod (p ^ n))
    (hE : LocU fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N) : ρ E (matrixAux_393 a k s) (arithmeticAllDegreesForm_59 j₀ (elimAux_52 i)) =
      ρ E (matrixAux_677 a k s i Finset.univ) (arithmeticAllDegreesForm_59 j₀ fun _ => 1) := by
  rw [matrixEq_776 hρ E hE hka j₀ i]
  let e : Option J ↪ Option (Fin N × J) := ⟨Option.map fun j => (i, j), Option.map_injective fun _ _ h => (Prod.ext_iff.1 h).2⟩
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
/-- 逐点验证和式的比较关系。 -/ private theorem mul2 (hρ : BaseSubmodZModBotData ζ ρ κ) (E : A ⊕ (Fin (N + 1) × J) → MSS → ZMod (p ^ n))
    (hE : LocU fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) : ρ E (matrixAux_393 a k s) (arithmeticAllDegreesForm_59 j₀ (elimAux_120 (N + 1))) =
      ((N : ℝ≥0) + 1)⁻¹ • ρ E (matrixAux_393 a k s) (∑ i, arithmeticAllDegreesForm_59 j₀ (elimAux_52 i)) := by
  rw [← hρ.smul _ _ _ _ hE (matrixAux_352 hka), ← sumEq_277, ← smulApplyEq]
  congr 2
  funext α
  cases α with
  | none =>
    simp only [elimAux_120, elimAux_52, Option.elim, Pi.smul_apply, Finset.sum_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [inv_mul_cancel₀ (by positivity)]
  | some b =>
    simp [elimAux_120, elimAux_52, Finset.sum_apply]
/-- 清除分母后证明有限类型的基数的等式。 -/ private theorem distEqCard_2 (hρ : BaseSubmodZModBotData ζ ρ κ) (Z : A → MSS → ZMod (p ^ n))
    (E : A ⊕ (Fin (N + 1) × J) → MSS → ZMod (p ^ n)) (hEZ : ∀ l, E (.inl l) = Z l) (hZImpl : LocU fun ω α => Z α ω)
    (hE : LocU fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    dist (ρ Z (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s) (Pi.single ((), j₀) 1))
        (ρ E (matrixAux_393 a k s) (arithmeticAllDegreesForm_59 j₀ (elimAux_120 (N + 1)))) ^ 2 = ((j₀ : ℕ) + 1) * κ * (Fintype.card J / (N + 1)) := by
  have hvAux : IsFrame (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s) := matrixGt_28 _ a (by simp [oneEq_161 hka])
  rw [matrixEq_546 hρ Z E hEZ hZImpl hE _ hvAux,
    show (Matrix.of fun _ : Unit => Sum.elim (arithmeticAllDegreesForm_48 a k s) (0 : Fin (N + 1) × J → WittVectorSubfieldCarrier p)) =
      Matrix.of fun _ : Unit => matrixAux_393 a k s none from rfl, ← singleEqMatrix_3 hρ E _ hE (matrixAux_352 hka) none j₀, distEqSum_3 hρ E _ hE (matrixAux_352 hka)]
  congr 1
  rw [Fintype.sum_option]
  simp [elimAux_120]
  field_simp
end CastMatrixCond
/-- 用反证法证明条件 LamGamCond_4。 -/ theorem lamHZ_3 : LamGamCond_4 := by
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
  let s : A × Fin (m + 1) → WittVectorSubfieldCarrier p := fun j => (p : WittVectorSubfieldCarrier p) ^ (j.2 : ℕ) * WittVector.teichmuller p (t' j.1 j.2)
  have hka : ∀ j, k j = a → s j = 0 := fun j h => by simp [k, s, t', h]
  have idealEq_2 : ∀ l, (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣ w₀ l - arithmeticAllDegreesForm_48 a k s l := fun l => by
    by_cases hl : l = a
    · rw [hl, hw₀, oneEq_161 hka, sub_self]
      exact dvd_zero _
    · have e : arithmeticAllDegreesForm_48 a k s l = ∑ c ∈ Finset.range (m + 1), (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t l c) := by
        rw [← Fin.sum_univ_eq_sum_range (fun c => (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t l c))]
        simp [arithmeticAllDegreesForm_48, hl, k, s, t', Fintype.sum_prod_type]
      rw [e]
      exact ht l
  have hZMod2 : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) = ξ Z (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s) (Pi.single ((), ⟨o, ho⟩) 1) := by
    exact (hξ.2.unit Z w _ (fun _ => ((u⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p)) hZImpl hw fun _ => Units.isUnit _).symm.trans
      (hξ.1.1.congr Z _ _ _ hZImpl hMatrixEq_94 fun _ l => idealEq_2 l)
  have hZModE : finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
        (Pi.single ((), Fin.last o) 1) := by
    exact (hAevalIffEval.2.unit _ w _ (fun _ => ((u⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p)) hZ' hw fun _ => Units.isUnit _).symm.trans
      (hAevalIffEval.1.1.congr _ _ _ _ hZ' hMatrixEq_94 fun _ l => (pow_dvd_pow _ (by omega)).trans (idealEq_2 l))
  rw [hZMod2, hZModE]
  have key : ∀ N : ℕ, dist (finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s) (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 ≤
      4 * (((o : ℝ) + 1) * wtInner p (gam U) (gam U) * (Fintype.card (A × Fin (m + 1)) / (N + 1))) := fun N => by
    obtain ⟨V, hY, -, -⟩ := hξ.1.1.indepFunGt (B := Fin (N + 1) × (A × Fin (m + 1))) Z Z hZImpl hZImpl
    have hY' : LocU fun ω α => ResGeo.lowDigits p (o + 1) (Sum.elim Z V α ω) := polyIdGt hY fun _ => by omega
    have facBd := matrixAux_352 (N := N + 1) hka
    have d₁ := distEqCard_2 hξ.2 Z (Sum.elim Z V) (fun _ => rfl) hZImpl hY hka ⟨o, ho⟩
    have d₂ := distEqCard_2 hAevalIffEval.2 (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω))
      (fun α ω => ResGeo.lowDigits p (o + 1) (Sum.elim Z V α ω)) (fun _ => rfl) hZ' hY' hka (Fin.last o)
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
        (fun b b' => hξ.2.add _ _ b b' hY facBd) (fun b b' => hAevalIffEval.2.add _ _ b b' hY' facBd) (z₁.trans z₂.symm) _ _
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
        (fun b => finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Sum.elim Z V α ω)) (matrixAux_677 a k s i Finset.univ) b)
        (fun b b' => hξ.2.add _ _ b b' hY cf) (fun b b' => hAevalIffEval.2.add _ _ b b' hY' cf) (y₁.trans y₂.symm) _ _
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
        have i₂ := zModEq_147 hAevalIffEval.2 _ hY' (matrixAux_420 a i) (.inl a) (by simp [matrixAux_420]) (Pi.single ((), Fin.last o) 1)
        beta_reduce at i₁ i₂
        rw [i₁.2, i₂.2, S.finsupp3 ok.pf i₁.1 () ⟨o, ho⟩, S.finsupp3 ok.pf i₂.1 () (Fin.last o),
          Fin.val_last, ← S.addFilterEq (le_refl (o + 1)) (by omega : o + 1 ≤ m + 1)]
        exact congrArg (S.G (gam U) (o + 1) (o + 1)) (funext fun ω => by
          simp only [Function.comp_apply, ResGeo.polyEqMod (by omega : o + 1 ≤ m + 1), map_sum, map_mul, map_intCast])
      | some j =>
        have leaf : DerivationMatrixPosValData (matrixAux_184 k s (i, j)) := by
          refine ⟨.inr (i, j), .inl j.1, j.2, t' j.1 j.2, Sum.inr_ne_inl, by simp [matrixAux_184], by simp [matrixAux_184, k, s], fun β h₁ h₂ => ?_⟩
          cases β with
          | inl l =>
            have : j.1 ≠ l := fun e => h₂ (by rw [e])
            simp [matrixAux_184, k, this]
          | inr b =>
            have : b ≠ (i, j) := fun e => h₁ (by rw [e])
            simp [matrixAux_184, this]
        exact (coreAux_95 o ho ξ finIdx hξ hAevalIffEval (Sum.elim Z V) (Matrix.of fun _ : Unit => matrixAux_184 k s (i, j)) hY
          (matrixGt_28 _ (.inr (i, j)) (by simp [matrixAux_184])) leaf).symm
    rw [statement_eq_proof_type] at d₁
    set x := ξ Z (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s) (Pi.single ((), ⟨o, ho⟩) 1)
    set x' := finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
      (Pi.single ((), Fin.last o) 1)
    set M := finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Sum.elim Z V α ω)) (matrixAux_393 a k s)
      (arithmeticAllDegreesForm_59 (Fin.last o) (elimAux_120 (N + 1)))
    have triA : dist x' x ≤ dist x' M + dist x M := (dist_triangle x' M x).trans_eq (by rw [dist_comm M x])
    have two : ∀ d d₁ d₂ C : ℝ, 0 ≤ d → 0 ≤ d₁ → 0 ≤ d₂ → d ≤ d₁ + d₂ → d₁ ^ 2 = C → d₂ ^ 2 = C → d ^ 2 ≤ 4 * C :=
      fun d d₁ d₂ C h h₁ h₂ h₃ e₁ e₂ => by nlinarith [sq_nonneg (d₁ - d₂)]
    exact two _ _ _ _ dist_nonneg dist_nonneg dist_nonneg triA d₂ d₁
  -- 假设相反的条件 hNeA，以下推出矛盾。
  by_contra hNeA
  have hd : 0 < dist (finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s) (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 := pow_pos (dist_pos.2 hNeA) 2
  obtain ⟨N, hN⟩ := exists_nat_gt
    (4 * (((o : ℝ) + 1) * wtInner p (gam U) (gam U) * Fintype.card (A × Fin (m + 1))) /
      dist (finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
        (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s) (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2)
  rw [div_lt_iff₀ hd] at hN
  have e := key N
  rw [show ∀ c : ℝ, 4 * (((o : ℝ) + 1) * wtInner p (gam U) (gam U) * (c / (N + 1))) = 4 * (((o : ℝ) + 1) * wtInner p (gam U) (gam U) * c) / (N + 1) from fun c => by ring,
    le_div_iff₀ (by positivity)] at e
  nlinarith
end Arithmetic.AllDegreesForm
end
end

section -- P.M17938
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.PPM APF.ResGeo Arithmetic.AllDegreesForm
namespace ArithAllDegreesFormCond_9
section Witt
variable {A : Type} [CommRing A]
/-- 用MonoidAlgebra.lift定义 matrixAux_320。 -/ private def matrixAux_320 (A : Type) [CommRing A] : monCol A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)
/-- 化简后得到 matrixAux_320 A (colId t) = t。 -/ private theorem matrixEqT_2 (t : A) : matrixAux_320 A (colId t) = t := by simp [matrixAux_320, colId]
/-- 用归纳法证明 f χ = g χ。 -/ private theorem monoidAlgebraInductionOnEq {B : Type} [AddCommGroup B] (f g : monCol A →+ B) (h : ∀ t, f (colId t) = g (colId t))
    (χ : monCol A) : f χ = g χ := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul z _ hx => rw [map_zsmul, map_zsmul, hx]
/-- 给出 addMonoidHomMk_3 的逐点定义。 -/ private def addMonoidHomMk_3 (A : Type) [CommRing A] : A →+ monCol A ⧸ colLeSpan A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (colId t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact matMem8 s t
/-- 改写后证明 χ ∈ colLeSpan A。 -/ private theorem keyIdealMem {χ : monCol A} (h : matrixAux_320 A χ = 0) : χ ∈ colLeSpan A := by
  have key : Ideal.Quotient.mk (colLeSpan A) χ = addMonoidHomMk_3 A (matrixAux_320 A χ) :=
    monoidAlgebraInductionOnEq (Ideal.Quotient.mk (colLeSpan A) : monCol A →+ monCol A ⧸ colLeSpan A)
      ((addMonoidHomMk_3 A).comp (matrixAux_320 A : monCol A →+ A)) (fun t => by
        change Ideal.Quotient.mk (colLeSpan A) (colId t) = addMonoidHomMk_3 A (matrixAux_320 A (colId t))
        rw [matrixEqT_2]
        rfl) χ
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]
variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]
omit [Fact p.Prime] [PerfectRing A p] in
/-- 改写后证明 (p : monCol A) ∈ colLeSpan A。 -/ private theorem mapPMem : (p : monCol A) ∈ colLeSpan A :=
  keyIdealMem (by rw [map_natCast, CharP.cast_eq_zero])
/-- 给出 colLeSpan A 的上界。 -/ private theorem idealBd12 : colLeSpan A ≤ colLeSpan A * colLeSpan A ⊔ Ideal.span {(p : monCol A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (colId a) (colId b)
  obtain ⟨v, hvAux⟩ := exists_add_pow_prime_eq hp (mat73 a b) (colId (a + b))
  have hsum : mat73 a b + colId (a + b) = colId a + colId b := by rw [mat73, sub_add_cancel]
  have key : mat73 (frobenius A p a) (frobenius A p b) = mat73 a b ^ p + p * (mat73 a b * colId (a + b) * v - colId a * colId b * u) := by
    rw [mat73, ← map_add]
    simp only [frobenius_def, col2]
    rw [hsum] at hvAux
    linear_combination hvAux - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (matMem8 a b) p)
/-- 给出 colLeSpan A 的上界。 -/ private theorem idealBd11 (n : ℕ) : colLeSpan A ≤ colLeSpan A ^ n ⊔ Ideal.span {(p : monCol A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (idealBd12 p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _
omit [CharP A p] [PerfectRing A p] in
/-- 改写后证明 (eval4 p A χ).coeff 0 = matrixAux_320 A χ。 -/ private theorem evalEqMat (χ : monCol A) : (eval4 p A χ).coeff 0 = matrixAux_320 A χ :=
  monoidAlgebraInductionOnEq ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp
    (eval4 p A : monCol A →+ WittVector p A)) (matrixAux_320 A : monCol A →+ A) (fun t => by
      change (eval4 p A (colId t)).coeff 0 = matrixAux_320 A (colId t)
      rw [evalEqVec, matrixEqT_2, WittVector.teichmuller_coeff_zero]) χ
/-- 改写后证明 (p : WittVector p A) ^ n ∣ eval4 p A χ。 -/ private theorem wittDvdEval {n : ℕ} {χ : monCol A} (h : χ ∈ colLeSpan A ^ n) :
    (p : WittVector p A) ^ n ∣ eval4 p A χ := by
  have h₁ : (colLeSpan A).map (eval4 p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero, evalEqMat]
    simp [mat73, matrixEqT_2]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h
/-- 用归纳法证明 χ ∈ colLeSpan A ^ n。 -/ theorem powMem8 {n : ℕ} {χ : monCol A} (h : (p : WittVector p A) ^ n ∣ eval4 p A χ) :
    χ ∈ colLeSpan A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ colLeSpan A := by
      refine keyIdealMem ?_
      rw [← evalEqMat p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (idealBd11 p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (wittDvdEval p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : eval4 p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (mapPMem p)
end Witt
section Swap
variable {p m : ℕ}
/-- 给出 finsuppDomLCongr_2 的逐点定义。 -/ def finsuppDomLCongr_2 (a b : ℕ) : stabPow p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun l hl => by
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]⟩
/-- 求出 (finsuppDomLCongr_2 a b : stabPow p m).1 v l 的等价表达式。 -/
theorem equivEq_18 (a b : ℕ) (v : VecPow p m) (l : ℕ) : (finsuppDomLCongr_2 a b : stabPow p m).1 v l = v (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ v l = _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap]
/-- 改写后证明左端表达式等于 bVec (Equiv.swap a b l)。 -/ theorem equivEq_16 (a b l : ℕ) : (finsuppDomLCongr_2 a b : stabPow p m).1 (bVec l) = bVec (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ _ = _
  rw [Finsupp.equivMapDomain_single]
variable {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb
/-- 用反证法证明 Equiv.swap a b l = 0 ↔ l = 0。 -/ theorem equivIff (l : ℕ) : Equiv.swap a b l = 0 ↔ l = 0 := by
  constructor
  · intro h
    by_contra hl
    rcases eq_or_ne l a with rfl | h₁
    · rw [Equiv.swap_apply_left] at h; exact hb h
    rcases eq_or_ne l b with rfl | h₂
    · rw [Equiv.swap_apply_right] at h; exact ha h
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at h; exact hl h
  · rintro rfl
    exact Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm
/-- 求出 (finsuppDomLCongr_2 a b : stabPow p m).1 v 0 的等价表达式。 -/ theorem equivEqEquivEq_2 (v : VecPow p m) : (finsuppDomLCongr_2 a b : stabPow p m).1 v 0 = v 0 := by
  rw [equivEq_18, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
/-- 改写后证明左端表达式等于 bVec 0。 -/ theorem equivEqEquivEq : (finsuppDomLCongr_2 a b : stabPow p m).1 (bVec 0) = bVec 0 := by
  rw [equivEq_16, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
/-- 求出 finsuppDomLCongr_2 a b * sm42 0 u 的等价表达式。 -/ theorem submodEq_84 (u : VecPow p m) :
    finsuppDomLCongr_2 a b * sm42 0 u = sm42 0 ((finsuppDomLCongr_2 a b : stabPow p m).1 u) * finsuppDomLCongr_2 a b := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
  have e : (finsuppDomLCongr_2 a b : stabPow p m).1 (u.erase 0) = ((finsuppDomLCongr_2 a b : stabPow p m).1 u).erase 0 := by
    ext l
    rw [equivEq_18, Finsupp.erase_apply, Finsupp.erase_apply, equivEq_18]
    by_cases hl : l = 0
    · rw [ite_eq_left hl, ite_eq_left ((equivIff ha hb l).2 hl)]
    · rw [ite_eq_right hl, ite_eq_right (mt (equivIff ha hb l).1 hl)]
  rw [smEqErase, smEqErase, map_add, map_smul, e, equivEqEquivEq_2 ha hb]
/-- 分情况证明关于SrSF的断言。 -/ theorem finsuppSingle_21 : SrSF (finsuppDomLCongr_2 a b : stabPow p m) (Finsupp.single 0 1) (Finsupp.single 0 1) := fun c => by
  have e : (finsuppDomLCongr_2 a b : stabPow p m).1.toLinearMap = Finsupp.lmapDomain (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) (Equiv.swap a b) := by
    refine Finsupp.lhom_ext fun l r => ?_
    change Finsupp.equivMapDomain _ _ = _
    rw [Finsupp.equivMapDomain_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [valStrictBd, sr44, e, Finsupp.lmapDomain_supported]
  congr 1
  ext l
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [← hk]
    by_cases h : k = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (mt (equivIff ha hb k).1 h)]
  · intro hl
    refine ⟨Equiv.swap a b l, ?_, Equiv.swap_apply_self _ _ _⟩
    rw [← hl]
    by_cases h : l = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne (mt (equivIff ha hb l).1 h), Finsupp.single_eq_of_ne h]
end Swap
section PhaseMapZeroEvenPhaseData
variable {p m : ℕ} [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ) {ι : Type} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb
/-- 求出 X.a (finsuppDomLCongr_2 a b) * X.gam 0 u D t 的等价表达式。 -/ theorem gamEq_21 (u : VecPow p m) (D : ℕ) (t : PFC p) :
    X.a (finsuppDomLCongr_2 a b) * X.gam 0 u D t = X.gam 0 ((finsuppDomLCongr_2 a b : stabPow p m).1 u) D t * X.a (finsuppDomLCongr_2 a b) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [SFModules.gamEqOne, SFModules.gamEqOne, mul_one, one_mul]
  · have c := UnitsIffRight.commuteBd X (finsuppSingle_21 (p := p) (m := m) ha hb) D t
    have hS : X.a (finsuppDomLCongr_2 a b) * X.a (sm42 0 u) = X.a (sm42 0 ((finsuppDomLCongr_2 a b : stabPow p m).1 u)) * X.a (finsuppDomLCongr_2 a b) := by
      rw [← map_mul, ← map_mul, submodEq_84 ha hb]
    rw [SFModules.gam, SFModules.gam, dite_eq_right t.ne_zero, dite_eq_right t.ne_zero, Units.mk0_val, map_inv]
    set A := X.a (finsuppDomLCongr_2 a b)
    set T := sgSub ((X.nlA 0).tor p D t)
    have gam_2 : A * T = T * A := c.eq
    have hEncardEqTranscendental : A * T⁻¹ = T⁻¹ * A := c.inv_right.eq
    calc A * (T⁻¹ * X.a (sm42 0 u) * T) = (A * T⁻¹) * X.a (sm42 0 u) * T := by simp only [mul_assoc]
      _ = T⁻¹ * (A * X.a (sm42 0 u)) * T := by rw [hEncardEqTranscendental]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (sm42 0 ((finsuppDomLCongr_2 a b : stabPow p m).1 u)) * (A * T) := by rw  [hS]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (sm42 0 ((finsuppDomLCongr_2 a b : stabPow p m).1 u)) * T * A := by rw [gam_2]; simp only [mul_assoc]
/-- 求出 X.a (finsuppDomLCongr_2 a b) * X.subA6 D w 的等价表达式。 -/ theorem mulEq_488 (D : ℕ) (w : List (VecPow p m × PFC p)) :
    X.a (finsuppDomLCongr_2 a b) * X.subA6 D w = X.subA6 D (w.map fun l => ((finsuppDomLCongr_2 a b : stabPow p m).1 l.1, l.2)) * X.a (finsuppDomLCongr_2 a b) := by
  induction w with
  | nil => simp [SFModules.subA6]
  | cons l w ih =>
    simp only [SFModules.subA6, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, gamEq_21 X ha hb, mul_assoc, ih, mul_assoc]
/-- 改写后证明左端表达式等于 X.ζ (eval2 (bVec 0))。 -/ theorem aevalEqEq_54 : X.a (finsuppDomLCongr_2 a b) • X.ζ (eval2 (bVec 0)) = X.ζ (eval2 (bVec 0)) := by
  rw [X.zModSubfldEq _ (eval59 _), aevalId3L, equivEqEquivEq ha hb]
/-- 改写后证明X.a的等式。 -/ theorem valuationBoundEq_32 (w : submSubfldSubfld2 p m ι) (D : ℕ) (i : ι) :
    X.a (finsuppDomLCongr_2 a b) • X.valBd13 w D i = X.valBd13 (w.map fun l => ((finsuppDomLCongr_2 a b : stabPow p m).1 l.1, l.2)) D i := by
  rw [SFModules.valBd13, SFModules.valBd13, SFModules.rkEqSm, SFModules.rkEqSm, ← mul_smul, mulEq_488 X ha hb, mul_smul, aevalEqEq_54 X ha hb]
  simp [submSubfldSubfld2.at, List.map_map, Function.comp_def]
omit ha hb in
/-- 用归纳法证明线性映射的等式。 -/ theorem finsuppEq_49 (w : submSubfldSubfld2 p m ι) :
    finAdj (w.map fun l => ((finsuppDomLCongr_2 a b : stabPow p m).1 l.1, l.2)) =
      Finsupp.mapRange.addMonoidHom (finsuppDomLCongr_2 a b : stabPow p m).1.toLinearMap.toAddMonoidHom (finAdj w) := by
  induction w with
  | nil => simp [finAdj]
  | cons l w ih =>
    rw [List.map_cons, finsupp17, finsupp17, ih, map_add, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    rfl
/-- 逐步推得线性映射的等式。 -/ theorem finsuppGt (x : toAffPt9 p m ι) :
    AtTopH p (fun D i => X.a (finsuppDomLCongr_2 a b) • X.pxA x D i)
      (X.pxA (Finsupp.mapRange.addMonoidHom (finsuppDomLCongr_2 a b : stabPow p m).1.toLinearMap.toAddMonoidHom x)) :=
  (AtTopH.ofeqA fun D i => by rw [SFModules.pxA, valuationBoundEq_32 X ha hb]).trans
    ((X.valBd35 _).trans (AtTopH.ofeqA fun D i => by rw [finsuppEq_49, xE44]))
end PhaseMapZeroEvenPhaseData
/-- 逐步推得关于AtTopH的断言。 -/ theorem finsuppMapRange {p m : ℕ} [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ) {ι : Type} {a : ℕ}
    (ha : a ≠ 0) {δ : monCol (ι → PFC p)} (hδ : δ ∈ colLeSpan (ι → PFC p) ^ (m + 1)) : AtTopH p (X.pxA (smA δ (bVec a))) (X.pxA (0 : toAffPt9 p m ι)) := by
  have hm : Finsupp.mapRange.addMonoidHom (finsuppDomLCongr_2 1 a : stabPow p m).1.toLinearMap.toAddMonoidHom (smA δ (bVec 1)) = smA δ (bVec a) := by
    ext1 t
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, coeff20, coeff20]
    change (finsuppDomLCongr_2 1 a : stabPow p m).1 (δ.coeff t • bVec 1) = _
    rw [map_zsmul, equivEq_16, Equiv.swap_apply_left]
  have h₁ := (X.smSF15 (χ := δ) (χ' := 0) (by rwa [sub_zero])).smul fun _ _ => X.a (finsuppDomLCongr_2 1 a)
  rw [srMvPS3] at h₁
  have h₂ := finsuppGt X one_ne_zero ha (smA δ (bVec 1))
  rw [hm] at h₂
  refine h₂.symm.trans (h₁.trans (AtTopH.ofeqA fun D i => ?_))
  rw [SFModules.evalE18, aevalEqEq_54 X one_ne_zero ha]
section CMProps
variable {p m : ℕ} [Fact p.Prime]
/-- 给出 subfieldAux_42 的逐点定义。 -/ def subfieldAux_42 (p : ℕ) [Fact p.Prime] : PFC p →+* (ℕ → PFC p) :=
  RingHom.pi fun i => ((iterateFrobeniusEquiv (PFC p) p i).symm : PFC p ≃+* PFC p).toRingHom
/-- 给出 subfieldAux_78 的逐点定义。 -/ def subfieldAux_78 (u : List (VecPow p m × PFC p)) : submSubfldSubfld2 p m ℕ := u.map fun l => (l.1, subfieldAux_42 p l.2)
/-- 求出 X.rkEqSm D (submodSubfieldSubfield D u) 的等价表达式。 -/
theorem valuationBoundEq_28 {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ) (D : ℕ) (u : List (VecPow p m × PFC p)) :
    X.rkEqSm D (submodSubfieldSubfield D u) = X.valBd13 (subfieldAux_78 u) D D := by
  simp only [SFModules.valBd13, submSubfldSubfld2.at, subfieldAux_78, submodSubfieldSubfield, List.map_map, Function.comp_def]
  rfl
/-- 给出 subfieldAux_75 的逐点定义。 -/ def subfieldAux_75 (a : ℕ) (u : List (VecPow p m × PFC p)) : monCol (ℕ → PFC p) :=
  (u.map fun l => (((l.1 a).val : ℕ) : ℤ) • colId (subfieldAux_42 p l.2)).sum
/-- 用反证法证明和式的归属条件。 -/ theorem submodSubfieldEqW (S : Finset ℕ) (w : VecPow p m) (hS : ∀ a, w a ≠ 0 → a ∈ S) :
    ∑ a ∈ S, (((w a).val : ℕ) : ℤ) • (bVec a : VecPow p m) = w := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single k (fun a _ hak => by rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hak),
      smul_zero]) (fun h => absurd hk h), Finsupp.smul_apply, Finsupp.single_eq_same]
    simp
  · rw [Finset.sum_eq_zero fun a ha => by
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun e => hk (by rw [e]; exact ha)), smul_zero]]
    by_contra h
    exact hk (hS k (Ne.symm h))
/-- 求出 finAdj (subfieldAux_78 u) 的等价表达式。 -/ theorem subfieldEq_10 (S : Finset ℕ) (u : List (VecPow p m × PFC p)) (hS : ∀ l ∈ u, ∀ a, l.1 a ≠ 0 → a ∈ S) :
    finAdj (subfieldAux_78 u) = ∑ a ∈ S, smA (subfieldAux_75 a u) (bVec a) := by
  induction u with
  | nil => simp [subfieldAux_78, finAdj, subfieldAux_75, srMvPS3]
  | cons l u ih =>
    have e : subfieldAux_78 (l :: u) = (l.1, subfieldAux_42 p l.2) :: subfieldAux_78 u := rfl
    rw [e, finsupp17, ih fun l' hl' => hS l' (List.mem_cons_of_mem _ hl')]
    simp only [subfieldAux_75, List.map_cons, List.sum_cons, add37, Finset.sum_add_distrib, colEqFinsupp]
    rw [← Finsupp.single_finsetSum, submodSubfieldEqW S l.1 (hS l List.mem_cons_self)]
/-- 求出 eval4 p (ℕ → PFC p) (subfieldAux_75 a u) 的等价表达式。 -/ theorem subfieldEqWittVector (a : ℕ) (u : List (VecPow p m × PFC p)) :
    eval4 p (ℕ → PFC p) (subfieldAux_75 a u) = WittVector.map (subfieldAux_42 p) (wittVectorTeichmuller u a) := by
  induction u with
  | nil => simp [subfieldAux_75, wittVectorTeichmuller]
  | cons l u ih =>
    have e : wittVectorTeichmuller (l :: u) = WittVector.teichmuller p l.2 • mvPolyAux_30 l.1 + wittVectorTeichmuller u := by
      simp [wittVectorTeichmuller]
    simp only [subfieldAux_75, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih, e, Finsupp.add_apply, map_add, map_zsmul, evalEqVec, Finsupp.smul_apply, mvPolyAux_30, Finsupp.mapRange_apply,
      smul_eq_mul, map_mul, WittVector.map_teichmuller, map_natCast, zsmul_eq_mul, Int.cast_natCast, mul_comm]
end CMProps
/-- 证明 PerfectRing (ℕ → PFC p) p。 -/ private theorem perfectRingSubfield (p : ℕ) [Fact p.Prime] : PerfectRing (ℕ → PFC p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := PFC p) (p := p)).comp_left⟩
/-- 改写后证明左端元素属于 colLeSpan (ℕ → PFC p) ^ (m + 1)。 -/ theorem subfieldAux_80 {p m : ℕ} [Fact p.Prime] {u u' : List (VecPow p m × PFC p)}
    (h : (wittVectorTeichmuller u).RealZMODCond (m + 1) (wittVectorTeichmuller u')) (a : ℕ) :
    subfieldAux_75 a u - subfieldAux_75 a u' ∈ colLeSpan (ℕ → PFC p) ^ (m + 1) := by
  have := perfectRingSubfield p
  refine powMem8 p ?_
  obtain ⟨c, hc⟩ := h a
  refine ⟨WittVector.map (subfieldAux_42 p) c, ?_⟩
  rw [map_sub, subfieldEqWittVector, subfieldEqWittVector, ← map_sub, hc, map_mul, map_pow, map_natCast]
section TopologicalSpaceIccCond
variable {p m : ℕ} [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ) {ι : Type}
/-- 逐步推得关于和的断言。 -/ theorem smulMvPoly (z : toAffPt9 p m ι) {a : ℕ} (ha : a ≠ 0) {δ : monCol (ι → PFC p)}
    (hδ : δ ∈ colLeSpan (ι → PFC p) ^ (m + 1)) : AtTopH p (X.pxA (z + smA δ (bVec a))) (X.pxA z) :=
  (X.mvPGt5 z _).symm.trans (((finsuppMapRange X ha hδ).smul fun D i => X.mvP10 z D i).trans
    ((X.mvPGt5 z 0).trans (AtTopH.ofeqA fun D i => by rw [add_zero])))
/-- 用归纳法证明和式的归属条件。 -/ theorem sumMembership_27 (z : toAffPt9 p m ι) (S : Finset ℕ) (δ : ℕ → monCol (ι → PFC p))
    (h : ∀ a ∈ S, a ≠ 0 ∧ δ a ∈ colLeSpan (ι → PFC p) ^ (m + 1)) : AtTopH p (X.pxA (z + ∑ a ∈ S, smA (δ a) (bVec a))) (X.pxA z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using AtTopH.reflA _
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, add_comm (smA _ _), ← add_assoc]
    obtain ⟨h₀, h₁⟩ := h b (Finset.mem_insert_self _ _)
    exact (smulMvPoly X _ h₀ h₁).trans (ih fun a ha => h a (Finset.mem_insert_of_mem ha))
end TopologicalSpaceIccCond
end ArithAllDegreesFormCond_9
open ArithAllDegreesFormCond_9 in
/-- 逐步推得条件 ArithAllDegreesFormCond_9。 -/ theorem huToFinset : ArithAllDegreesFormCond_9 := by
  classical
  intro p _ m Ω κ X _ u u' hu hu' hc
  set S := ((u ++ u').toFinset.biUnion fun l => l.1.support).erase 0
  have hS : ∀ v : List (VecPow p m × PFC p), (∀ l ∈ v, l.1 0 = 0) → (∀ l ∈ v, l ∈ u ++ u') → ∀ l ∈ v, ∀ a, l.1 a ≠ 0 → a ∈ S := fun v h0 hvAux l hl a ha =>
    Finset.mem_erase.2 ⟨fun e => ha (e ▸ h0 l hl), Finset.mem_biUnion.2 ⟨l, List.mem_toFinset.2 (hvAux l hl), Finsupp.mem_support_iff.2 ha⟩⟩
  have e : finAdj (subfieldAux_78 u) = finAdj (subfieldAux_78 u') + ∑ a ∈ S, smA (subfieldAux_75 a u - subfieldAux_75 a u') (bVec a) := by
    rw [subfieldEq_10 S u (hS u hu fun l hl => List.mem_append_left _ hl),
      subfieldEq_10 S u' (hS u' hu' fun l hl => List.mem_append_right _ hl), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sub_eq_add_neg, add37, submSubfldSubfldEq]
    abel
  have opTgt := sumMembership_27 X (finAdj (subfieldAux_78 u')) S _ fun a ha =>
    ⟨Finset.ne_of_mem_erase ha, subfieldAux_80 hc a⟩
  rw [← e] at opTgt
  obtain ⟨c, hc⟩ := ((X.valBd35 _).trans opTgt).trans (X.valBd35 _).symm
  exact ⟨c, hc.mono fun D hD => by rw [valuationBoundEq_28, valuationBoundEq_28]; exact hD D⟩
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M09570
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
open Matrix
namespace PrimeSubmodSubfieldCond
variable {p : ℕ} [Fact p.Prime]
/-- 用Finsupp.mapDomain定义 cardBd。 -/ def cardBd {B : Type} [Fintype B] (ν : B → ℕ) (x : B → WittVectorSubfieldCarrier p) : IsUnitRealZMODCondCarrier p :=
  Finsupp.mapDomain ν (Finsupp.equivFunOnFinite.symm x)
/-- 要求 cardBd ν (M *ᵥ x) ∈ C。 -/
def DifferentiableIcc {B : Type} [Fintype B] (ν : B → ℕ) (C : Set (IsUnitRealZMODCondCarrier p)) (M : Matrix B B (WittVectorSubfieldCarrier p)) : Prop :=
  ∀ x : B → WittVectorSubfieldCarrier p, cardBd ν x ∈ C → cardBd ν (M *ᵥ x) ∈ C
variable {B : Type} [Fintype B] {ν : B → ℕ}
/-- 改写后证明 cardBd ν x (ν b) = x b。 -/ theorem cardBdE (hν : ν.Injective) (x : B → WittVectorSubfieldCarrier p) (b : B) : cardBd ν x (ν b) = x b := by
  rw [cardBd, Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hν.injOn (Set.mem_univ b)]
  simp
/-- 证明 cardBd ν x l = 0。 -/ theorem cardBoundEqZero (x : B → WittVectorSubfieldCarrier p) {l : ℕ} (hl : l ∉ Set.range ν) : cardBd ν x l = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ hl
/-- 证明 cardBd ν x l = 0。 -/ theorem cardBoundEqZero_2 (x : B → WittVectorSubfieldCarrier p) {l : ℕ} (hl : ∀ b, ν b ≠ l) : cardBd ν x l = 0 :=
  cardBoundEqZero x (by rintro ⟨b, rfl⟩; exact hl b rfl)
/-- 分情况证明 w = cardBd ν x。 -/ theorem cardBdE4 (hν : ν.Injective) {w : IsUnitRealZMODCondCarrier p} {x : B → WittVectorSubfieldCarrier p} (h : ∀ b, w (ν b) = x b)
    (h' : ∀ l ∉ Set.range ν, w l = 0) : w = cardBd ν x := by
  ext l
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨b, rfl⟩ := hl
    rw [h, cardBdE hν]
  · rw [h' l hl, cardBoundEqZero x hl]
/-- 求出 mvPolyAux_30 a l 的等价表达式。 -/ theorem mvPolyEq_54 {m : ℕ} (a : VecPow p m) (l : ℕ) : mvPolyAux_30 a l = ((a l).val : WittVectorSubfieldCarrier p) := by
  simp [mvPolyAux_30]
/-- 求出 mvPolyAux_30 (Finsupp.single l c) 的等价表达式。 -/ theorem finsuppEq_52 {m : ℕ} (l : ℕ) (c : ZMod (p ^ (m + 1))) :
    mvPolyAux_30 (Finsupp.single l c) = Finsupp.single l (c.val : WittVectorSubfieldCarrier p) := by
  ext k
  rw [mvPolyEq_54]
  by_cases h : l = k <;> simp [h]
/-- 求出 mvPolyAux_30 (bVec l : VecPow p m) 的等价表达式。 -/ theorem finsuppEq_55 {m : ℕ} (l : ℕ) : mvPolyAux_30 (bVec l : VecPow p m) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  rw [finsuppEq_52, ZMod.val_one, Nat.cast_one]
/-- 求出 sumMvPoly (sm42 j u) w 的等价表达式。 -/ theorem submodEqErase_3 {m : ℕ} (j : ℕ) (u : VecPow p m) (w : IsUnitRealZMODCondCarrier p) :
    sumMvPoly (sm42 j u) w = w + w j • mvPolyAux_30 (u.erase j) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  have key : ∀ l, mvPolyAux_30 ((sm42 j u).1 (bVec l)) = Finsupp.single l 1 + if l = j then mvPolyAux_30 (u.erase j) else 0 := by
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
/-- 改写后证明关于维特向量的断言。 -/ theorem powDvdZMod {m : ℕ} (c : ℤ) :
    (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣ (((c : ZMod (p ^ (m + 1))).val : ℕ) : WittVectorSubfieldCarrier p) - (c : WittVectorSubfieldCarrier p) := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((c : ZMod (p ^ (m + 1))).val : ℤ) - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  simpa using (Int.castRingHom (WittVectorSubfieldCarrier p)).map_dvd h
omit [Fact p.Prime] in
/-- 分情况证明 valStrictBd (sm42 j u) (hyp 1 f) = hyp 1 f。 -/ theorem sm31 {m j f : ℕ} {u : VecPow p m} (hu : u f = 0) : valStrictBd (sm42 j u) (hyp 1 f) = hyp 1 f :=
  smEquivEq fun v => by
    rw [sgModIff, sgModIff, smEqErase, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_apply]
    split_ifs <;> simp [hu]
/-- 改写后证明和的等式。 -/ theorem transvectionEqAdd [DecidableEq B] (a b : B) (c : WittVectorSubfieldCarrier p) (x : B → WittVectorSubfieldCarrier p) (k : B) :
    (transvection a b c *ᵥ x) k = x k + if k = a then c * x b else 0 := by
  rw [transvection, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec, Function.update_apply, Pi.zero_apply]
variable {m : ℕ} {F : Finset ℕ} {C : Set (IsUnitRealZMODCondCarrier p)}
/-- 分情况证明 DifferentiableIcc ν C h。 -/ theorem hcongRange (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : IsUnitRealZMODCondCarrier p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.RealZMODCond (m + 1) v' → v' ∈ C)
    {g h : Matrix B B (WittVectorSubfieldCarrier p)} (hgh : ∀ a b, (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣ g a b - h a b) (hg : DifferentiableIcc ν C g) :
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
/-- 分情况证明关于维特向量的断言。 -/ theorem matrixTransvection [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : IsUnitRealZMODCondCarrier p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.RealZMODCond (m + 1) v' → v' ∈ C)
    (homMove : ∀ (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p), v ∈ C → (∀ f ∈ F, v f = 0) →
      (∀ f ∈ F, g.1 (bVec f) = bVec f ∧ valStrictBd g (hyp 1 f) = hyp 1 f) → sumMvPoly g v ∈ C)
    {a b : B} (hab : a ≠ b) (c : ℤ) : DifferentiableIcc ν C (transvection a b (c : WittVectorSubfieldCarrier p)) := by
  intro x hx
  have hNeA : ν a ≠ ν b := hν.ne hab
  have hvan : ∀ f ∈ F, cardBd ν x f = 0 := fun f hf => cardBoundEqZero_2 _ (hF f hf)
  have hm := homMove (sm42 (ν b) (Finsupp.single (ν a) (c : ZMod (p ^ (m + 1))))) _ hx hvan fun f hf =>
    ⟨smId25 _ (hF f hf b).symm, sm31 (Finsupp.single_eq_of_ne (hF f hf a).symm)⟩
  rw [submodEqErase_3, Finsupp.erase_single_ne hNeA.symm, finsuppEq_52, cardBdE hν] at hm
  refine hcong _ _ hm (fun f hf => ?_) (fun f hf => cardBoundEqZero_2 _ (hF f hf)) fun l => ?_
  · simp [hvan f hf, Finsupp.single_eq_of_ne (hF f hf a).symm]
  · by_cases hl : l ∈ Set.range ν
    · obtain ⟨k, rfl⟩ := hl
      rw [cardBdE hν, transvectionEqAdd, Finsupp.add_apply, cardBdE hν, Finsupp.smul_apply]
      by_cases hk : k = a
      · subst hk
        rw [Finsupp.single_eq_same]
        simp only [↓reduceIte]
        rw [smul_eq_mul, add_sub_add_left_eq_sub, mul_comm (c : WittVectorSubfieldCarrier p), ← mul_sub]
        exact (powDvdZMod c).mul_left _
      · simp [Finsupp.single_eq_of_ne (hν.ne hk), hk]
    · have hla : l ≠ ν a := fun h => hl ⟨a, h.symm⟩
      rw [Finsupp.add_apply, cardBoundEqZero _ hl, cardBoundEqZero _ hl, Finsupp.smul_apply, Finsupp.single_eq_of_ne hla]
      simp
/-- 分情况证明关于维特向量的断言。 -/ theorem diagonalUpdate [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (evalEqNatDegree : ∀ (a : ℕ) (t : (PFC p)ˣ) (v : IsUnitRealZMODCondCarrier p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
      v.update a (WittVector.teichmuller p (t : PFC p) * v a) ∈ C) (a : B) (t : (PFC p)ˣ) :
    DifferentiableIcc ν C (diagonal (Function.update 1 a (WittVector.teichmuller p (t : PFC p)))) := by
  intro x hx
  have hs := evalEqNatDegree (ν a) t _ hx (fun f hf => cardBoundEqZero_2 _ (hF f hf)) fun h => hF _ h a rfl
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
/-- 用反证法证明条件 PrimeSubmodSubfieldCond。 -/ theorem hclosureHcong : PrimeSubmodSubfieldCond := by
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
    exact (hAlgNeZero.map WittVector.constantCoeff).ne_zero (by simpa [WittVector.constantCoeff_apply, w] using h0)
  obtain ⟨i, g, hg, mulLeAdd⟩ := hclosureImpl p v.support Unit w hw
  have hQ := (hIndepGt_3 p (m + 1) (Option v.support) (DifferentiableIcc ν C)
    (fun a b c hab => matrixTransvection hν hF hcong homMove hab c) (fun a t => diagonalUpdate hν hF evalEqNatDegree a t)
    (fun x hx => by rwa [one_mulVec]) (fun g h hg hh x hx => by rw [← mulVec_mulVec]; exact hg _ (hh x hx))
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

section -- P.M97950
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.RMA APF.PPM APF.PPM.SFModules
open APF.ResGeo (PFC VecPow)
variable {p : ℕ} [Fact p.Prime]
/-- 求出 subfieldAux_7 (D + e) t ^ p ^ e 的等价表达式。 -/ private theorem subfieldEq_11 (D e : ℕ) (t : PFC p) : subfieldAux_7 (D + e) t ^ p ^ e = subfieldAux_7 D t := by
  apply (iterateFrobeniusEquiv (PFC p) p D).injective
  conv_rhs => rw [subfieldAux_7, RingEquiv.apply_symm_apply, ← (iterateFrobeniusEquiv (PFC p) p (D + e)).apply_symm_apply t]
  simp only [subfieldAux_7, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← pow_mul, ← pow_add, add_comm e D]
/-- 求出 coeffMs p (D + e) (a + 1 / (p : ℝ) ^ D) 的等价表达式。 -/ private theorem powEq_206 (D e : ℕ) (a : ℝ) :
    coeffMs p (D + e) (a + 1 / (p : ℝ) ^ D) = coeffMs p (D + e) a + ((p ^ e : ℕ) : ℤ) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  unfold coeffMs
  rw [← Int.floor_add_natCast]
  congr 1
  rw [pow_add]
  push_cast
  field_simp
/-- 要求 Kˣ, MsCell φ 等条件。 -/ private def ArithAllDegreesFormCond_85 {K : Type} [Field K] {M : FMS.{0} K} (N : MatMod M) (p D : ℕ) (u : (mvMat M)ˣ) : Prop :=
  ∃ φ : ℝ → Kˣ, MsCell φ ∧ PderivGt p D φ ∧ u.1 = N.instMulIdCard fun a => (φ a : K)
section Periodic
variable {K : Type} [Field K] {M : FMS.{0} K} {N : MatMod M} {D : ℕ}
omit [Fact p.Prime] in
/-- 逐点验证 ArithAllDegreesFormCond_85 N p D u⁻¹。 -/
private theorem ArithAllDegreesFormCond_85.fderivE {u : (mvMat M)ˣ} (h : ArithAllDegreesFormCond_85 N p D u) : ArithAllDegreesFormCond_85 N p D u⁻¹ := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  refine ⟨fun a => (φ a)⁻¹, hs.map _, fun a => by simp only [hper a], Units.inv_eq_of_mul_eq_one_right ?_⟩
  beta_reduce
  rw [hu, MatMod.instMulIdCard, MatMod.instMulIdCard, ← addIdL (hs.map Units.val) (hs.map fun x : Kˣ => ((x⁻¹ : Kˣ) : K)), ← addEqOne (C := N.framePre)]
  congr 1
  funext a
  simp
omit [Fact p.Prime] in
/-- 改写后证明 SuccH (sgSub u • y) y (c / (p : ℝ) ^ D)。 -/
private theorem ArithAllDegreesFormCond_85.opTgt {u : (mvMat M)ˣ} (h : ArithAllDegreesFormCond_85 N p D u) {c : ℝ} {y : M.F} (hy : N.TorH p D c y) :
    SuccH (sgSub u • y) y (c / (p : ℝ) ^ D) := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  obtain ⟨ψ, hs', hLogEmbeddingEq, hu'⟩ := ArithAllDegreesFormCond_85.fderivE ⟨φ, hs, hper, hu⟩
  refine sgSubIff.2 ⟨?_, ?_⟩
  · rw [hu]
    exact hy _ (hs.map _) fun a => by simp only [hper a]
  · rw [hu']
    exact hy _ (hs'.map _) fun a => by simp only [hLogEmbeddingEq a]
end Periodic
section CMProps
variable {m : ℕ} {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)
/-- 逐点验证关于乘方的断言。 -/ private theorem torAux_6 (D e : ℕ) (s : (PFC p)ˣ) :
    ArithAllDegreesFormCond_85 (X.nlA 0) p D (((X.nlA 0).tor p D (s ^ p ^ e))⁻¹ * (X.nlA 0).tor p (D + e) s) := by
  refine ⟨fun a => s ^ (coeffMs p (D + e) a - ((p ^ e : ℕ) : ℤ) * coeffMs p D a),
    ((MsCell.coeffFinsupp (measurable_id.mul_const _).floor).map₂ (MsCell.coeffFinsupp (measurable_id.mul_const _).floor)
      fun k k' : ℤ => s ^ (k - ((p ^ e : ℕ) : ℤ) * k')), fun a => ?_, ?_⟩
  · have h0 := powEq_206 (p := p) D 0 a
    rw [add_zero, pow_zero, Nat.cast_one] at h0
    simp only
    rw [powEq_206, h0]
    congr 1
    ring
  · rw [Units.val_mul, ← map_inv, MatMod.torEqPow, MatMod.torEqPow, MatMod.instMulIdCard, MatMod.instMulIdCard, ← addIdL]
    · congr 1
      funext a
      simp only [Pi.mul_apply]
      rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
      congr 1
      rw [inv_zpow', ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    · exact (MsCell.coeffFinsupp (measurable_id.mul_const _).floor).map _
    · exact (MsCell.coeffFinsupp (measurable_id.mul_const _).floor).map _
/-- 选取 u 使 ArithAllDegreesFormCond_85 (X.nlA 0) p D u。 -/
private theorem gamEqSubgroupSub (D e : ℕ) (w : VecPow p m) (t : PFC p) : ∃ u : (mvMat Ω)ˣ, ArithAllDegreesFormCond_85 (X.nlA 0) p D u ∧
    X.gam 0 w (D + e) (subfieldAux_7 (D + e) t) = sgSub u⁻¹ * X.gam 0 w D (subfieldAux_7 D t) * sgSub u := by
  by_cases ht : subfieldAux_7 (D + e) t = 0
  · have ht' : subfieldAux_7 D t = 0 := by rw [← subfieldEq_11 D e, ht, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    refine ⟨1, ⟨fun _ => 1, MsCell.const _, fun _ => rfl, ?_⟩, ?_⟩
    · simp only [Units.val_one]
      exact (addEqOne (C := (X.nlA 0).framePre)).symm
    · rw [ht, ht', gamEqOne, gamEqOne, inv_one, map_one, one_mul, one_mul]
  · set s := Units.mk0 _ ht
    have hr : subfieldAux_7 D t ≠ 0 := by
      rw [← subfieldEq_11 D e]
      exact pow_ne_zero _ ht
    have hrs : Units.mk0 _ hr = s ^ p ^ e := Units.ext (by simp [s, subfieldEq_11])
    refine ⟨_, torAux_6 X D e s, ?_⟩
    simp only [SFModules.gam, ht, hr, ↓reduceDIte, hrs, map_mul, map_inv]
    group
    rfl
/-- 化简后得到子域的等式。 -/ private theorem gamEq_30 (D : ℕ) (l : VecPow p m × PFC p) (u : List (VecPow p m × PFC p)) :
    X.rkEqSm D (submodSubfieldSubfield D (l :: u)) = X.gam 0 l.1 D (subfieldAux_7 D l.2) • X.rkEqSm D (submodSubfieldSubfield D u) := by
  simp only [rkEqSm, subA6, submodSubfieldSubfield, List.map_cons, List.prod_cons, mul_smul]
/-- 构造满足子域条件的 c。 -/ private theorem existsAtTop_3 (u : List (VecPow p m × PFC p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, (X.nlA 0).TorH p D c (X.rkEqSm D (submodSubfieldSubfield D u)) := by
  obtain ⟨c, hc⟩ := X.valBd38 (u.map fun l => (l.1, fun k : ℕ => subfieldAux_7 k l.2))
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have e : X.valBd13 (u.map fun l => (l.1, fun k : ℕ => subfieldAux_7 k l.2)) D D = X.rkEqSm D (submodSubfieldSubfield D u) := by
    simp only [valBd13, submSubfldSubfld2.at, submodSubfieldSubfield, List.map_map]
    rfl
  exact e ▸ hD D
/-- 用归纳法证明 SubmodSubfieldSubfieldCond_3 X。 -/ private theorem nilEventually_2 : SubmodSubfieldSubfieldCond_3 X := by
  intro u
  induction u with
  | nil =>
    refine ⟨0, Eventually.of_forall fun D D' _ => ?_⟩
    rw [zero_div]
    exact SuccH.reflA _ le_rfl
  | cons l u ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨c₁, h₁⟩ := existsAtTop_3 X u
    obtain ⟨c₂, h₂⟩ := existsAtTop_3 X (l :: u)
    refine ⟨c₂ + 3 * (c₁ + 3 * C), ?_⟩
    filter_upwards [hC, h₁, h₂] with D hC h₁ h₂ D' hD'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hD'
    obtain ⟨v, hvAux, hg⟩ := gamEqSubgroupSub X D e l.1 l.2
    rw [gamEq_30] at h₂ ⊢
    rw [gamEq_30, hg, mul_smul, mul_smul]
    have hxy := hC (D + e) hD'
    have n₁ := (hvAux.opTgt (h₁.opTgt hxy)).trans hxy.symm
    have n₃ : SuccH (X.gam 0 l.1 D (subfieldAux_7 D l.2) • sgSub v • X.rkEqSm (D + e) (submodSubfieldSubfield (D + e) u))
        (X.gam 0 l.1 D (subfieldAux_7 D l.2) • X.rkEqSm D (submodSubfieldSubfield D u)) ((c₁ + 3 * C) / (p : ℝ) ^ D) := (n₁.smul _).mono (le_of_eq (by ring))
    have n₄ := hvAux.fderivE.opTgt (h₂.opTgt n₃.symm)
    exact (n₃.symm.trans n₄.symm).mono (le_of_eq (by ring))
end CMProps
/-- 由 X 推出 ArithAllDegreesFormCond_41。 -/ theorem nilEventually : ArithAllDegreesFormCond_41 := fun _ _ _ _ _ X _ => nilEventually_2 X
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M54074
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM RMA ResGeo
/-- 给出 towerA 的逐点定义。 -/ private def towerA {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {D : DigMod W} {n : ℕ} {η l : ℝ}
    (T : SubRead D n η l) (h : ResGeo.WinOK p η l) : TowerConstsAux W n l η where
  G := T.G
  q := T.q
  f := T.f
  valEqZero21 E _ := T.valEqZero21 E
  eqvReflMat := T.eqvReflMat
  hLe_15 j hj := T.diffHj j j le_rfl hj
  hLe_22 j hj E hE := by simpa using T.mul30 j hj (-1) E hE
  zMod_24 j hj E E' _ _ := T.zMod_24 j hj E E'
  diffHj := T.lamGt2
  hPowEqMul j hj E hE := ⟨(T.matEqMul2 j hj E hE).2, SrcSrc.hELeRfl T (by linarith [h.seven_le]) hj hE⟩
  zModGt2 j hj α hα := by
    simpa only [SrcSrc.toNNRealId4 _ _ hα.1] using (T.zModGt2 j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  zModGt_5 j hj α hα := by
    simpa only [SrcSrc.toNNRealId4 _ _ hα.1] using (T.zModGt2 j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  toNNRealEqPow _ hj _ hα _ hE := SrcSrc.toNNRealEqPow T hj h hα hE
  hLt2 := T.hLt2
  diagonalLePow := T.diagonalLePow
  hLamBd := T.hLamBd
  eqvInd := T.eqvInd
  valuationLeOne_2 := T.eqvEqv
  hPowEqLog := T.hPowEqLog
  lam12 j hj E₁ E₂ hE := (T.spanGtIndicator j hj 1 le_rfl E₁ E₂ hE).2.2.2
  hSubDvd j hj _ _ _ _ hE hs := SrcSrc.OnePt.stepModEq (y := PPF.mul (hiEndNNReal η l) (T.G j)) (T.hLt3 j hj) hE hs
  toNNRealSubm4 _ hj _ hr _ _ hE := SrcSrc.toNNRealSubm4 T hj hE h.seven_le hr
  hLamGt j hj ρ hρ E hE := ⟨(T.toNNRealLePow j hj ρ hρ).1.isCentered E hE, (T.toNNRealLePow j hj ρ hρ).2 E hE⟩
  lam13 j hj ϱ hLamBd3 E E' hE := by
    have line : ResGeo.isHomMap E E' p = fun ω => E ω + p * E' ω := funext fun ω => by rw [ResGeo.isHomMap, Int.cast_natCast]
    exact line ▸ T.submoduleZMod_38 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 hLamBd3) E E' hE
  toNNRealDist _ hj _ _ s _ _ _ hk hc hα hα₁ hE := SrcSrc.toNNRealDist T hj hE hk hc h hα hα₁ s
  distLeMul6 _ hj _ _ s _ _ hk hc hE := SrcSrc.distLeMul6 T hj hE hk hc s
section Windows
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
/-- 以 ⋃ l ∈ Λ, window η l 定义此量。 -/ private def sm132 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, window η l
/-- 证明 (sm132 η Λ) 的开性。 -/ private theorem isOpenSm : IsOpen (sm132 η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo
omit [Fact p.Prime] [NeZero p] in
/-- 证明 sm132 η Λ ⊆ windowRange p。 -/ private theorem submInclusion (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) : sm132 η Λ ⊆ windowRange p := Set.iUnion₂_subset hI
omit [Fact p.Prime] [NeZero p] in
/-- 用多项式估计证明 zetaA η Λ 为正。 -/ private theorem valPos55 (h : IsDnsHj.ParSpan p η Λ) (hNeA : Λ.Nonempty) : 0 < zetaA η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) hNeA
  obtain ⟨-, hValuePos_3, hLtA, l2A, -⟩ := h.par l hl
  have valPos9 : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have hLoLtHi : lo η l < hiEnd η l := by rw [lo, hiEnd]; nlinarith
  nlinarith
omit [NeZero p] in
/-- 逐步推得 SrLam p (gam (sm132 η Λ)) lam。 -/ private theorem gamSm (h : IsDnsHj.ParSpan p η Λ) (hNeA : Λ.Nonempty) (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam) : SrLam p (gam (sm132 η Λ)) lam where
  pf := filterGam isOpenSm.measurableSet (submInclusion hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, hSm14, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l hSm14))
  pos := (mesPr4 h hl).1 ▸ valPos55 h hNeA
omit [NeZero p] in
/-- 证明wtInner的等式。 -/ private theorem gamEq_33 (h : IsDnsHj.ParSpan p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam) :
    wtInner p (gam (sm132 η Λ)) (gam (sm132 η Λ)) = zetaA η Λ ∧ wtMass p (gam (sm132 η Λ)) = zeta2 η Λ := ⟨(mesPr4 h hl).1, (mesPr4 h hl).2.1⟩
open Classical in
/-- 逐步推得距离的比较关系。 -/ private theorem distLeLam_9 [W.IsDense] {D : DigMod W} (S : PrSys D) (h : IsDnsHj.ParSpan p η Λ)
    (L : ∀ l : Λ, GoodTower D η l) (𝒥 : ExpSr W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, LocU E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E)
    (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) {lam : ℝ≥0} (ok : SrLam p (gam (sm132 η Λ)) lam) (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : LocU (fun ω α => E α ω)) : dist (S.gramEqDet (gam (sm132 η Λ)) n E a) (Ultralimits.limNe 𝒥 E a) ^ 2 ≤
      n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * winMass η)) := by
  obtain ⟨-, -, opTgt⟩ := mesPr4 h hl
  have link : ∀ (l : Λ) (j : Fin n) E, LocU E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (winInd η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (PrP3.poly4 j.2 hE)).symm
  have steps : WinWt p (∑ l ∈ Λ, (lo η l).toNNReal • winInd η l) := WinWt.mprA fun l hl => (filterBase (hI l hl)).smul _
  rw [S.toNNRealId5 hI 𝒥 link hE a]
  exact (S.distLeSum ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left opTgt (by positivity))
end Windows
open Classical in
/-- 逐步推得条件 ArithAllDegreesFormCond_71。 -/ theorem coreExpBound : ArithAllDegreesFormCond_71 := by
  intro sc p _ _ W n η Λ hn h0 h4 hl hd hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c⟩ := core6 (exAlgClosZMod p) W
  obtain ⟨D⟩ := nonempModel (W := c.W')
  obtain ⟨S⟩ := nonemple D hp
  have h : ∀ l ∈ Λ, ResGeo.WinOK p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, GoodTower D η l := fun l => (strictEqUniv (h l l.2)).some
  choose T hT using fun l : Λ => exZeta (h l l.2) (L l) (m + 1)
  obtain ⟨𝒥, hK, e⟩ := combEqAdd h hd T hp ⟨h0, h4⟩
  obtain ⟨zeta4, hK', e'⟩ := c.zEqComb 𝒥 hK
  have hw : IsDnsHj.ParSpan p η Λ := ⟨h, hd⟩
  refine ⟨zeta4, ⟨hK', fun hNeA hI lam hlam => ?_⟩, fun l => ⟨⟨c.W', c.φ, c.logAbs Unit, c.g, c.F, towerA (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.evalEqZero2 (e l j E hE))⟩⟩
  have ok := gamSm hw hNeA hI hlam
  obtain ⟨ξ, hξ⟩ := sc p W c D S (sm132 η Λ) lam m isOpenSm (submInclusion hI) ok
  obtain ⟨zilberHeights, srMem3⟩ := gamEq_33 hw hlam
  have zeta := S.lam3 (n := m + 1) ok.pf ok.le
  rw [zilberHeights, srMem3] at zeta
  rw [zilberHeights] at hξ
  refine ⟨backA c (S.gramEqDet (gam (sm132 η Λ)) (m + 1)), ξ, smulGram c zeta, hξ, fun E a hE => ?_⟩
  have limNe : Ultralimits.limNe zeta4 E a = c.evalEqZero2 (Ultralimits.limNe 𝒥 E a) := e' _ _
  rw [limNe]
  exact (congrArg (· ^ 2) (c.isoA.dist_eq _ _)).trans_le
    (distLeLam_9 S hw L 𝒥 (fun l j E hE => by rw [e l j E hE, hT]) hI ok hlam E a hE)
end Arithmetic.AllDegreesForm
end
end

section -- P.M69296
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 改写后证明 (c • v) l = 0。 -/
private theorem valueEqZero_360 {v : IsUnitRealZMODCondCarrier p} {l : ℕ} (c : WittVectorSubfieldCarrier p) (h : v l = 0) : (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, smul_zero]
/-- 改写后证明 (c • v).RealZMODCond n (c • v')。 -/
private theorem realZMODCond_3 {v v' : IsUnitRealZMODCondCarrier p} {n : ℕ} (c : WittVectorSubfieldCarrier p) (h : v.RealZMODCond n v') : (c • v).RealZMODCond n (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact Dvd.dvd.mul_left (h l) c
/-- 用反证法证明 v (v.support.sup id + 1) = 0。 -/ private theorem supportEqZero (v : IsUnitRealZMODCondCarrier p) : v (v.support.sup id + 1) = 0 := by
  by_contra h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h))
/-- 改写后证明条件 ArithAllDegreesFormCond_17。 -/
theorem limUniq (digits : PrimeSubfieldCond_4) (zero : ArithAllDegreesFormCond_33) (cancel : PrimeSubfieldCond_17) (cancelAux_2 : PrimeSubfieldCond_15)
    (unifEqRoot : ArithAllDegreesFormCond_16) (existsIsAlgFieldIntermediate : PrimeSubfieldCond_12) (base : PrimeSubfieldCond_7) (move : PrimeSubfieldCond_11) (smLeSum : PrimeSubfieldCond_13)
    (spanBoundGt : PrimeSubfieldCond_14) (cancelAux : PrimeSubgroupZModCond) (rangeIoc : PrimeSubfieldCond_10) (relationGt : PrimeSubmodSubfieldCond) : ArithAllDegreesFormCond_17 := by
  intro lim vAddRingChar traceEqZero p _ m Ω κ X _ ⟨O⟩
  have uniq : ∀ v j y y', OverAevalEqCond O v j y → OverAevalEqCond O v j y' → y = y' := fun v j y y' hy hy' =>
    zero _ y y' (cancel p m Ω κ X y y' (m + 1 - j) 0 (Nat.sub_le _ _) hy.1 hy'.1
      (by rw [hy.2, hy'.2]; exact SuccH.reflA _ le_rfl))
  let line : IsUnitRealZMODCondCarrier p → ℕ → Ω.F := fun v j => @Classical.epsilon Ω.F ⟨0⟩ (OverAevalEqCond O v j)
  have update5 : ∀ {v j y}, OverAevalEqCond O v j y → line v j = y := fun {v j y} hy =>
    uniq v j _ y (@Classical.epsilon_spec Ω.F (OverAevalEqCond O v j) ⟨y, hy⟩) hy
  have hRealZMODCond : ∀ v v' j, v 0 = 0 → v' 0 = 0 → v.RealZMODCond (m + 1) v' →
      O.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) = O.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v') := fun v v' j h0 h0Aux hc =>
    existsIsAlgFieldIntermediate lim (unifEqRoot digits) p m Ω κ X O _ _ (valueEqZero_360 _ h0) (valueEqZero_360 _ h0Aux) (realZMODCond_3 _ hc)
  let C : ℕ → Set (IsUnitRealZMODCondCarrier p) := fun i => {v | v 0 = 0 → v i = 0 → ∀ j ≤ m + 1, ∃ y, OverAevalEqCond O v j y ∧
    ∀ s : stabPow p m, EquivSwapCond s i → X.a s • y = y}
  have hGrpOverEq_9 : ∀ i (v : IsUnitRealZMODCondCarrier p), v.IsUnitRealZMODCondCond → v 0 = 0 → v i = 0 → v ∈ C i := by
    intro i v hu h0 hi
    have sf4 : (0 : ℕ) ∈ ({0, i} : Finset ℕ) := by simp
    have AddSubgroupEncardCond : i ∈ ({0, i} : Finset ℕ) := by simp
    refine relationGt vAddRingChar traceEqZero p m {0, i} (C i) ?_ ?_ ?_ ?_ v hu ?_
    · intro a ha hF _ _ j hj
      exact ⟨X.ζ (isHomMap a j), base lim p m Ω κ X O a j (hF 0 sf4) ha hj, fun s hs => spanBoundGt p m Ω κ X s i a j (hF 0 sf4) (hF i AddSubgroupEncardCond) hs⟩
    · intro v v' hvAux hFAux_2 hHBEq_2 hc _ _ j hj
      obtain ⟨y, hy, hs⟩ := hvAux (hFAux_2 0 sf4) (hFAux_2 i AddSubgroupEncardCond) j hj
      exact ⟨y, ⟨hy.1, by rw [hy.2, hRealZMODCond v v' j (hFAux_2 0 sf4) (hHBEq_2 0 sf4) hc]⟩, hs⟩
    · intro g v hvAux hFAux_2 hg _ _ j hj
      obtain ⟨y, hy, hs⟩ := hvAux (hFAux_2 0 sf4) (hFAux_2 i AddSubgroupEncardCond) j hj
      refine ⟨X.a g • y, move p m Ω κ X O g v j y (hFAux_2 0 sf4) (hg 0 sf4).1 (hg 0 sf4).2 hy, fun s hs' => ?_⟩
      rw [← mul_smul, ← map_mul, cancelAux p m g s i hs' (hg 0 sf4).1 (hg i AddSubgroupEncardCond).1 (hg 0 sf4).2 (hg i AddSubgroupEncardCond).2, map_mul,
        mul_smul, hs s hs']
    · intro a t v hvAux hFAux_2 ha _ _ j hj
      obtain ⟨y, hy, hs⟩ := hvAux (hFAux_2 0 sf4) (hFAux_2 i AddSubgroupEncardCond) j hj
      have ha0 : a ≠ 0 := fun e => ha (e ▸ sf4)
      have hai : a ≠ i := fun e => ha (e ▸ AddSubgroupEncardCond)
      obtain ⟨y', hy', ht⟩ := smLeSum lim cancel cancelAux_2 p m Ω κ X O a t v j y ha0 (hFAux_2 0 sf4) hj hy
      exact ⟨y', hy', fun s hs' => rangeIoc lim p m Ω κ X s i a t y y' hs' ha0 hai (hs s hs') ht⟩
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact h0
      · rw [Finset.mem_singleton.1 hf]; exact hi
  have good : ∀ v j, v 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 → OverAevalEqCond O v j (line v j) := by
    intro v j h0 hu hj
    obtain ⟨y, hy, -⟩ := hGrpOverEq_9 _ v hu h0 (supportEqZero v) h0 (supportEqZero v) j hj
    rw [update5 hy]
    exact hy
  refine ⟨{
    toWordSubmodSubfieldSubfieldRule := O
    line := line
    congr := ?_
    int := ?_
    hSubmodSubfieldEq := ?_
    hJLeAdd := ?_
    swap := ?_
    overLine := ?_
    cNePow := ?_ }⟩
  · intro v v' j h0 h0Aux hu hj hc
    have hg := good v j h0 hu hj
    exact (update5 (y := line v j) ⟨hg.1, by rw [hg.2, hRealZMODCond v v' j h0 h0Aux hc]⟩).symm
  · intro a j h0 ha hj
    exact update5 (base lim p m Ω κ X O a j h0 ha hj)
  · intro g v j h0 hu hj hg0 hgh
    exact (update5 (move p m Ω κ X O g v j _ h0 hg0 hgh (good v j h0 hu hj))).symm
  · intro a t v j ha h0 hu hj
    obtain ⟨y', hy', ht⟩ := smLeSum lim cancel cancelAux_2 p m Ω κ X O a t v j _ ha h0 hj (good v j h0 hu hj)
    rw [update5 hy']
    exact ht
  · intro g i v j h0 hi hu hj hg
    obtain ⟨y, hy, hs⟩ := hGrpOverEq_9 i v hu h0 hi h0 hi j hj
    rw [update5 hy]
    exact hs g hg
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).1
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).2
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M13324
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace PrimeSubfieldCond_17
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}
/-- 改写后证明 ConstStmt (Finsupp.single 0 1) N。 -/ theorem finsuppSingle_24 {N : sr5 p m} (h : RkH 1 0 N) : ConstStmt (Finsupp.single 0 1) N := by
  rcases h with ⟨-, le⟩ | ⟨-, mem⟩
  · simpa using SpanEqEqSelf.finsuppSingle8 (N' := ⊥) le bot_le 1
  · have line : eval2 (bVec 0) ≤ N := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    have split : N = hyp 1 0 ⊓ N ⊔ eval2 (bVec 0) := by
      rw [sup_comm, ← sup_inf_assoc_of_le _ line, (SpanEqEqSelf.isComplEval (p := p) (m := m) 0).sup_eq_top, top_inf_eq]
    rw [split]
    exact SpanEqEqSelf.finsuppSingle8 inf_le_left le_rfl 1
/-- 利用外延性证明 (X.nlA 0).DifferentiableIcc x。 -/ theorem comapBoundSubmodSystem {x : Ω.F} (hx : X.Over {N | RkH 1 0 N} x) : (X.nlA 0).DifferentiableIcc x := by
  have comapBdL := hx Ω (SMS.Hom.idA Ω.toSMS) (FMS.SubAppH.idA Ω) (X.nlA 0) fun N hN =>
    X.powBd24 hN.inlInr11 (finsuppSingle_24 hN)
  have statement_eq_proof_type : isHomA (FMS.SubAppH.idA Ω) x = x := L2F.ext rfl
  rwa [statement_eq_proof_type] at comapBdL
/-- 改写后证明关于X.nlA的断言。 -/ theorem evalDistinctBotLe_2 (k : ℕ) : (X.nlA 0).DifferentiableIcc (X.ζ (isHomMap (bVec 0) k)) := by
  have evalNe2 := SpanEqEqSelf.finsuppSingle8 (p := p) (m := m) (N := ⊥) bot_le (SpanEqEqSelf.evalIdBd2 (bVec 0) k) 1
  rw [bot_sup_eq] at evalNe2
  exact X.powBd24 (.inl (smSingleton _ _)) evalNe2
end PrimeSubfieldCond_17
open PrimeSubfieldCond_17 in
/-- 改写后证明条件 PrimeSubfieldCond_17。 -/ theorem aevalEqTop : PrimeSubfieldCond_17 := by
  intro p _ m Ω κ X x y k c hk hx hy h
  have hz : L2F.IsOpp (X.ζ (eval2 (bVec 0))) (X.nlA 0).degEv := X.aevalId2L 0 ▸ (X.nlA 0).topA
  have topAux_12 := (X.nlA 0).topA.stepA (comapBoundSubmodSystem hx) (evalDistinctBotLe_2 k)
  have topAux_13 := (X.nlA 0).topA.stepA (comapBoundSubmodSystem hy) (evalDistinctBotLe_2 k)
  rw [X.aevalId2L 0] at topAux_12 topAux_13
  have opTgt := h.equivEqZero hz topAux_12 topAux_13
  have sup : (⊥ : sr5 p m) ⊔ isHomMap (ResGeo.column 1 0) k = isHomMap (bVec 0) k := bot_sup_eq _
  rw [← sup] at opTgt
  have hSm29 := SFModules.hNTop (g := 1) (l := 0) hk Submodule.fg_bot bot_le hx hy opTgt
  simpa [X.bGt.bot, boxEqTop] using hSm29
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end
