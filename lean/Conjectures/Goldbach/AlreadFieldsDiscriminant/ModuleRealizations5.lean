import Conjectures.Goldbach.AlreadFieldsDiscriminant.ModuleRealizations
import Conjectures.Goldbach.AlreadFieldsDiscriminant.PrimeResidueTransfer
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ShearFamilies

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

/- P.M48404 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace PrimeSubfieldCond_12
/-- 由dvd_add推出u.RealZMODCond。 -/
theorem realZMODCondV {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : IsUnitRealZMODCondCarrier p} (huv : u.RealZMODCond n v)
    (hvw : v.RealZMODCond n w) : u.RealZMODCond n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h
end PrimeSubfieldCond_12
/-- 由subfieldAux_129推出PrimeSubfieldCond_12。 -/
theorem wordAux_3 : PrimeSubfieldCond_12 := by
  intro subfieldAux_129 hcardAux_6 p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := hcardAux_6 p m w hw
  exact (subfieldAux_129 p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (PrimeSubfieldCond_12.realZMODCondV huw hc))
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace PrimeSubfieldCond_7
variable {p m : ℕ}
/-- 改写后证明两项为零。 -/
theorem cEqZero_9 {a : VecPow p m} (ha : SgRk a) {c : ZMod (p ^ (m + 1))} (h : c • a = 0) :
    c = 0 := by
  obtain ⟨g, rfl⟩ := ha
  have e : g.1 (c • bVec 0) = g.1 0 := by rw [map_smul, map_zero]; exact h
  simpa using DFunLike.congr_fun (g.1.injective e) 0
/-- 化简后证明交恒等式。 -/
theorem aevalEqEqBot {a : VecPow p m} (h0 : a 0 = 0) (j : ℕ) : eval2 (bVec 0) ⊓ isHomMap a j = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx₂
  have e := DFunLike.congr_fun hd 0
  simp [h0] at e
  simp [← e]
variable [Fact p.Prime]
/-- 改写后证明交恒等式。 -/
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
/-- 整理多项式得mvPolyAux_30。 -/
theorem mvPolyZMod_3 (a : VecPow p m) (k : ℕ) :
    (mvPolyAux_30 ((p : ZMod (p ^ (m + 1))) ^ k • a)).RealZMODCond (m + 1) ((p : WittField p) ^ k • mvPolyAux_30 a) := by
  intro l
  set n := p ^ k * (a l).val with hn
  have cast : ((p : ZMod (p ^ (m + 1))) ^ k • a) l = (n : ZMod (p ^ (m + 1))) := by
    simp [hn]
  have e : (n : WittField p) = ((p ^ (m + 1) : ℕ) : WittField p) * (n / p ^ (m + 1) : ℕ) +
      (n % p ^ (m + 1) : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have e' : (p : WittField p) ^ k * ((a l).val : WittField p) = n := by simp [hn]
  refine ⟨-((n / p ^ (m + 1) : ℕ) : WittField p), ?_⟩
  simp only [mvPolyAux_30, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, cast,
      ZMod.val_natCast, e', e]
  push_cast
  ring
variable {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}
/-- 用外延性验证X.rkEqSm恒等式。 -/
theorem subfieldEqTor {b : VecPow p m} (hb : b 0 = 0) (D : ℕ) :
    X.rkEqSm D (submSubfieldSubfield D [(b, 1)]) = X.ζ (eval2 (bVec 0 + b)) := by
  have h1 : Units.mk0 (1 : PFC p) one_ne_zero = 1 := Units.ext rfl
  have hr : subfieldAux_7 (p := p) D 1 = 1 := map_one (iterateFrobeniusEquiv (PFC p) p D).symm
  simp only [submSubfieldSubfield, List.map_cons, List.map_nil, hr, SFModules.rkEqSm, SFModules.subA6, List.prod_cons,
      List.prod_nil, mul_one]
  rw [SFModules.gam, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.zModSubfldEq _ (Or.inl (Submodule.fg_span_singleton _)), aevalId3L, smEqErase, Finsupp.single_eq_same,
        one_smul,
    Finsupp.erase_of_notMem_support (by simpa using hb)]
/-- 改写后证明幂恒等式。 -/
theorem wittVectorEq (hL : PrimeSubfieldCond_2) (O : WordSubmSubfieldSubfieldRule X) {a : VecPow p m} (h0 : a 0 = 0) (k : ℕ) :
    O.pt ((p : WittField p) ^ k • mvPolyAux_30 a) = X.ζ (eval2 (bVec 0 + (p : ZMod (p ^ (m + 1))) ^ k • a)) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ k • a with hbdAux
  have hb : b 0 = 0 := by simp [hbdAux, h0]
  have hw : (wittVectorTeichmuller [(b, (1 : PFC p))]).RealZMODCond (m + 1) ((p : WittField p) ^ k • mvPolyAux_30 a) := by
    simpa [wittVectorTeichmuller] using mvPolyZMod_3 a k
  have lim := O.word [(b, 1)] _ (by simpa using hb) hw
  have const : AtTopCond_2 p (fun D => X.rkEqSm D (submSubfieldSubfield D [(b, 1)])) (X.ζ (eval2 (bVec 0 + b))) :=
    ⟨0, .of_forall fun D => by dsimp only; rw [subfieldEqTor hb]; exact SuccH.reflA _ (zero_div _).ge⟩
  exact (hL p Ω _).2.1 _ _ lim const
end PrimeSubfieldCond_7
open PrimeSubfieldCond_7 in
/-- 改写后证明PrimeSubfieldCond_7。 -/
theorem zModSubmSubfield : PrimeSubfieldCond_7 := by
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
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace PrimeSubfieldCond_11
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 改写后证明sumMvPoly恒等式。 -/
theorem finsuppSumSmulIndexEq (g : stabPow p m) (c : WittField p) (v : IsUnitRealZMODCondCarrier p) : sumMvPoly g (c • v) =
    c • sumMvPoly g v := by
  unfold sumMvPoly
  rw [Finsupp.sum_smul_index (h := fun l x => x • mvPolyAux_30 (g.1 (bVec l))) fun _ => zero_smul _ _,
      Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _
/-- 改写后证明valStrictBd恒等式。 -/
theorem submSubfieldEq_5 (g : stabPow p m) (hg : g.1 (bVec 0) = bVec 0) (k : ℕ) : valStrictBd g (isHomMap (bVec 0) k) =
    isHomMap (bVec 0) k := by
  rw [spanSingletonEq, hg]
/-- 改写后证明valStrictBd恒等式。 -/
theorem aevalEqEq_50 (g : stabPow p m) (hg : g.1 (bVec 0) = bVec 0) : valStrictBd g (eval2 (bVec 0 : VecPow p m)) = eval2 (bVec 0) := by
  rw [eval2, span21, Set.image_singleton, hg]
/-- 改写后证明RkH。 -/
theorem hypEqMulEq {g : stabPow p m} (hg : g.1 (bVec 0) = bVec 0) (hh : valStrictBd g (hyp 1 0) = hyp 1 0) {N : sr5 p m}
    (h : RkH 1 0 N) : RkH 1 0 (valStrictBd g N) := by
  have exMatFull := h.valStrictBd g
  have hyp_eq : hyp (g * 1) 0 = hyp 1 0 := by rw [← mul72, hh]
  unfold RkH at exMatFull ⊢
  rw [hyp_eq] at exMatFull
  simp only [ResGeo.column, mul_one, hg] at exMatFull
  exact exMatFull
variable {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}
/-- 逐点验证isHomA恒等式。 -/
theorem actEq_4 (g : stabPow p m) {M : FMS.{0} (PFC p)} {Φ : Ω.toSMS.Hom M.toSMS} (h : FMS.SubAppH Φ)
    (x : Ω.F) :
    isHomA h (X.a g • x) = isHomA ((X.act.coneStep g).comp h) x :=
  L2F.ext (funext fun _ => rfl)
/-- 改写后证明X.Over。 -/
theorem overAux_13 {g : stabPow p m} (hg : g.1 (bVec 0) = bVec 0) (hh : valStrictBd g (hyp 1 0) = hyp 1 0) {y : Ω.F}
    (hy : X.Over {N | RkH 1 0 N} y) : X.Over {N | RkH 1 0 N} (X.a g • y) := fun M Φ h n hn => by
  rw [actEq_4]
  refine hy M _ _ n fun N hN => ?_
  rw [← actEq_4, X.zModSubfldEq g (RkH.inlInr11 hN)]
  exact hn _ (hypEqMulEq hg hh hN)
end PrimeSubfieldCond_11
open PrimeSubfieldCond_11 in
/-- 改写后证明PrimeSubfieldCond_11。 -/
theorem overLineLaw : PrimeSubfieldCond_11 := by
  intro p _ m Ω κ X O g v j y hvAux hg hh hy
  obtain ⟨overLine, law⟩ := hy
  refine ⟨overAux_13 hg hh overLine, ?_⟩
  have off : ((p : WittField p) ^ (m + 1 - j) • v) 0 = 0 := by
    rw [Finsupp.smul_apply, hvAux, smul_zero]
  have isHomogeneousDvdCastRingHom := X.zModSubfldEq g (.inl (smSingleton (bVec 0) (m + 1 - j)))
  have logDetEqMax := X.zModSubfldEq g (.inl (Submodule.fg_span_singleton (bVec 0 : VecPow p m)))
  rw [submSubfieldEq_5 g hg] at isHomogeneousDvdCastRingHom
  rw [aevalEqEq_50 g hg] at logDetEqMax
  rw [← finsuppSumSmulIndexEq, ← O.move g _ off hg hh, ← isHomogeneousDvdCastRingHom, ← logDetEqMax, ← sg17.boxE, ← sg17.boxE,
      ← sg17.boxE, law]
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
section
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}
/-- 用外延性验证乘积恒等式。 -/
private theorem updateEq_15 (c s : WittField p) (v : IsUnitRealZMODCondCarrier p) (a : ℕ) :
    (c • v).update a (s * (c • v) a) = c • v.update a (s * v a) := by
  ext l
  rcases eq_or_ne l a with rfl | h
  · simp [mul_left_comm]
  · simp [Finsupp.update_apply, h]
/-- 改写后证明X.nlA。 -/
private theorem evalDistinctBotLe {a : ℕ} (ha : a ≠ 0) {N : sr5 p m} (hN : N.FG) (h : N ≤ eval2 (bVec 0)) :
    (X.nlA a).DifferentiableIcc (X.ζ N) := by
  have evalNe2 := SpanEqEqSelf.finsuppSingle8 (N := N) (N' := ⊥) (a := a)
    (h.trans (SpanEqEqSelf.evalIdBd 1 (Ne.symm ha))) bot_le 1
  rw [sup_bot_eq] at evalNe2
  exact X.powBd24 (.inl hN) evalNe2
/-- 改写后证明X.Over。 -/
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
/-- 由线性关系推出PrimeSubfieldCond_13。 -/
theorem limCancel : PrimeSubfieldCond_13 := by
  intro lim cancel limCancel_2 p _ m Ω κ X O a t v j y ha hv0Aux hj ⟨hy, hmodAux⟩
  have hk : m + 1 - j ≤ m + 1 := Nat.sub_le _ _
  have hMono7 : ∀ D, sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • X.ζ (isHomMap (bVec 0) (m + 1 - j)) =
      X.ζ (isHomMap (bVec 0) (m + 1 - j)) := fun D =>
    DisjointApply.torEqY (evalDistinctBotLe ha (smSingleton _ _) (SpanEqEqSelf.evalIdBd2 _ _)) D _
  have starStarMulEq : ∀ D, sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • X.ζ (eval2 (bVec 0)) = X.ζ (eval2 (bVec 0)) :=
      fun D =>
    DisjointApply.torEqY (evalDistinctBotLe ha (Submodule.fg_span_singleton _) le_rfl) D _
  have exMatFull : ∀ D, (APF.RMA.box (((APF.RMA.box (sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y) (X.ζ (isHomMap (bVec 0) (m + 1 - j)))))) (X.ζ (eval2 (bVec 0)))) =
      (APF.RMA.box (sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • O.pt ((p : WittField p) ^ (m + 1 - j) • v)) (X.ζ
          (eval2 (bVec 0)))) := by
    intro D
    calc _ = sgSub ((X.nlA a).tor p D (adjoinRoot D t)) •
          ((APF.RMA.box (((APF.RMA.box (y) (X.ζ (isHomMap (bVec 0) (m + 1 - j)))))) (X.ζ (eval2 (bVec 0))))) := by
          rw [sg17.boxE, sg17.boxE, hMono7, starStarMulEq]
      _ = _ := by rw [hmodAux, sg17.boxE, starStarMulEq]
  have h0 : ((p : WittField p) ^ (m + 1 - j) • v) 0 = 0 := by simp [hv0Aux]
  obtain ⟨c, hc⟩ := O.smLeSum a t _ ha h0
  rw [updateEq_15] at hc
  have tendstoGtEval : ∀ᶠ D in atTop, SuccH ((APF.RMA.box (((APF.RMA.box (sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y) (X.ζ
      (isHomMap (bVec 0) (m + 1 - j)))))) (X.ζ (eval2 (bVec 0))))) ((APF.RMA.box (O.pt ((p : WittField p) ^ (m + 1 - j) • v.update a
          (WittVector.teichmuller p (t : PFC p) * v a))) (X.ζ (eval2 (bVec 0))))) (|c| / (p : ℝ) ^ D) := hc.mono fun D hD => by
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
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace PrimeSubfieldCond_14
variable {p m : ℕ}
/-- 改写后证明g.1恒等式。 -/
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
/-- 改写后证明valStrictBd恒等式。 -/
theorem spanSingletonEq {g : stabPow p m} {i : ℕ} {a : VecPow p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : EquivSwapCond g i)
    (j : ℕ) :
    valStrictBd g (isHomMap a j) = isHomMap a j := by
  rw [valStrictBd, isHomMap, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul,
      aEq_56 h0 hi hg]
end PrimeSubfieldCond_14
/-- 改写后证明PrimeSubfieldCond_14。 -/
theorem inlAux_23 : PrimeSubfieldCond_14 := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.zModSubfldEq g (Or.inl (smSingleton a j)), PrimeSubfieldCond_14.spanSingletonEq h0 hi hg]
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.PPM
open APF.ResGeo (VecPow stabPow bVec)
variable {p m : ℕ}
/-- 由定义得属于hyp。 -/
private lemma submSubsetSpanMem_3 {k l : ℕ} (existsDenCast : k ≠ l) : (bVec k : VecPow p m) ∈ hyp (1 : stabPow p m) l :=
  Submodule.subset_span ⟨k, Set.mem_compl_singleton_iff.2 existsDenCast, rfl⟩
/-- 化简后证明两项为零。 -/
private lemma valueEqZero_405 {l : ℕ} {x : VecPow p m} (hx : x ∈ hyp (1 : stabPow p m) l) :
    x l = 0 := by
  have hle : hyp (1 : stabPow p m) l ≤ LinearMap.ker (Finsupp.lapply l) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    have existsDenCast : k ≠ l := Set.mem_compl_singleton_iff.1 hk
    simp [APF.ResGeo.column, bVec, existsDenCast]
  simpa using hle hx
/-- 改写后证明s.1恒等式。 -/
private lemma finsuppEq_47 {s : stabPow p m} {i : ℕ} (hs : EquivSwapCond s i) (k : ℕ)
    (c : ZMod (p ^ (m + 1))) :
    s.1 (Finsupp.single k c) = Finsupp.single (Equiv.swap 0 i k) c := by
  have hk : (Finsupp.single k c : VecPow p m) = c • bVec k := by simp [bVec]
  rw [hk, map_smul, hs k]
  simp [bVec]
/-- 改写后证明s.1恒等式。 -/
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
/-- 分情形证明s.1恒等式。 -/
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
    rw [← listHeightLog]; exact Submodule.mem_map_of_mem (submSubsetSpanMem_3 hk0Aux)
  have hSubmSubfieldEqBy : g.1 (bVec k) ∈ hyp (1 : stabPow p m) i := by
    rw [← hhi]; exact Submodule.mem_map_of_mem (submSubsetSpanMem_3 hki)
  rw [xEq_79 hs (valueEqZero_405 hmem0)
      (valueEqZero_405 hSubmSubfieldEqBy), hs k,
    Equiv.swap_apply_of_ne_of_ne hk0Aux hki]
/-- 用外延性验证该结论。 -/
theorem subtypeLinearEquiv : PrimeSubgroupZModCond := by
  intro p _ m g s i hs hg0 hgi listHeightLog hhi
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun k c => ?_))
  have hk : (Finsupp.single k c : VecPow p m) = c • bVec k := by simp [bVec]
  simp only [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.mul_apply, hk, map_smul]
  rw [equivSwapApplyLeftEq_2 hs hg0 hgi listHeightLog hhi k]
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end

/- P.M97404 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC)
variable {p : ℕ} [Fact p.Prime]
/-- 分情形证明OrthonormalCond。 -/
private theorem unfoldLinearIndependentIff {A σ : Type} [Fintype σ] [DecidableEq σ]
    (w : Matrix σ A (WittField p)) (f : σ → A)
    (α₀ : σ) (hd : ∀ α, (w α (f α)).coeff 0 ≠ 0)
    (ho : ∀ α, α ≠ α₀ → ∀ β, β ≠ α → (w α (f β)).coeff 0 = 0) : OrthonormalCond w := by
  unfold OrthonormalCond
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
/-- 由定义得OrthonormalCond。 -/
private theorem matrixGt_28 {A : Type} (v : A → WittField p) (a : A) (ha : (v a).coeff 0 ≠ 0) :
    OrthonormalCond (Matrix.of fun (_ : Unit) => v) :=
  unfoldLinearIndependentIff _ (fun _ => a) () (fun _ => ha) (fun _ h => absurd rfl h)
/-- 分情形证明WittField。 -/
private theorem zDivisibility (x : WittField p) (h : x.coeff 0 = 0) : (p : WittField p) ∣ x := by
  by_cases hx : x = 0
  · exact hx ▸ dvd_zero _
  obtain ⟨k, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
  cases k with
  | zero => simp at h; exact absurd h hb
  | succ k => exact ⟨(p : WittField p) ^ k * b, by ring⟩
/-- 用归纳法证明所需的t存在。 -/
private theorem expBd5 (n : ℕ) (x : WittField p) : ∃ t : ℕ → PFC p,
    (p : WittField p) ^ n ∣ x - ∑ c ∈ Finset.range n,
        (p : WittField p) ^ c * WittVector.teichmuller p (t c) := by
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
    have e : ∑ c ∈ Finset.range n, (p : WittField p) ^ c * WittVector.teichmuller p
        (if c < n then t c else y.coeff 0) =
        ∑ c ∈ Finset.range n, (p : WittField p) ^ c * WittVector.teichmuller p (t c) :=
      Finset.sum_congr rfl fun c hc => by rw [ite_eq_left (Finset.mem_range.1 hc)]
    simp only [Finset.sum_range_succ, e, lt_irrefl, ite_false]
    calc x - (∑ c ∈ Finset.range n, (p : WittField p) ^ c * WittVector.teichmuller p (t c) +
          (p : WittField p) ^ n * WittVector.teichmuller p (y.coeff 0))
        = (p : WittField p) ^ n * (y - WittVector.teichmuller p (y.coeff 0)) := by
          rw [← sub_sub, hy]; ring
      _ = (p : WittField p) ^ (n + 1) * z := by rw [hz]; ring
section TruncCarrier
variable {A J : Type} [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ}
/-- 按条件分段定义arithAllDegreesForm_48。 -/
private def arithAllDegreesForm_48 (a : A) (k : J → A) (s : J → WittField p) (l : A) : WittField p :=
  (if l = a then 1 else 0) + ∑ j, if k j = l then s j else 0
/-- 按条件分段定义matrixAux_184。 -/
private def matrixAux_184 (k : J → A) (s : J → WittField p) (b : Fin N × J) : A ⊕ (Fin N × J) → WittField p :=
  Sum.elim (fun l => if k b.2 = l then s b.2 else 0) fun b' => if b' = b then 1 else 0
/-- 逐点定义matrixAux_393。 -/
private def matrixAux_393 (a : A) (k : J → A) (s : J → WittField p) :
    Matrix (Option (Fin N × J)) (A ⊕ (Fin N × J)) (WittField p) :=
  Matrix.of fun α => α.elim (Sum.elim (arithAllDegreesForm_48 a k s) 0) (matrixAux_184 k s)
/-- 以求和定义matrixAux_677。 -/
private def matrixAux_677 (a : A) (k : J → A) (s : J → WittField p) (i : Fin N) (t : Finset J) :
    Matrix (Option J) (A ⊕ (Fin N × J)) (WittField p) :=
  Matrix.of fun α => α.elim (Sum.elim (arithAllDegreesForm_48 a k s) 0 - ∑ j ∈ t, matrixAux_184 k s (i, j)) fun j =>
      matrixAux_184 k s (i, j)
/-- 按条件分段定义matrixAux_420。 -/
private def matrixAux_420 (a : A) (i : Fin N) : A ⊕ (Fin N × J) → ℤ :=
  Sum.elim (fun l => if l = a then 1 else 0) fun b => if b.1 = i then -1 else 0
variable {a : A} {k : J → A} {s : J → WittField p}
omit [Fintype J] in
/-- 分情形证明系数为零。 -/
private theorem matrixEqZero_79 (hka : ∀ j, k j = a → s j = 0) (b : Fin N × J) :
    (matrixAux_184 k s b (.inl a)).coeff 0 = 0 := by
  by_cases h : k b.2 = a
  · simp [matrixAux_184, h, hka _ h]
  · simp [matrixAux_184, h]
omit [DecidableEq J] in
/-- 分情形证明两项为一。 -/
private theorem oneEq_161 (hka : ∀ j, k j = a → s j = 0) : arithAllDegreesForm_48 a k s a = 1 := by
  simp only [arithAllDegreesForm_48, ite_true]
  rw [Finset.sum_eq_zero fun j _ => by by_cases h : k j = a <;> simp [h, hka], add_zero]
/-- 化简后证明OrthonormalCond。 -/
private theorem matrixAux_352 (hka : ∀ j, k j = a → s j = 0) :
    OrthonormalCond (matrixAux_393 (N := N) a k s) := by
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
/-- 分情形证明OrthonormalCond。 -/
private theorem matrixAux_561 (hka : ∀ j, k j = a → s j = 0) (i : Fin N) (t : Finset J) :
    OrthonormalCond (matrixAux_677 a k s i t) := by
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
/-- 用外延性验证幂恒等式。 -/
private theorem matrixEq_841 (i : Fin N) {t : Finset J} {j : J} (hj : j ∉ t) :
    (matrixAux_677 a k s i t).updateRow none
        (matrixAux_677 a k s i t none + ((p : WittField p) ^ 0 * -1) • matrixAux_677 a k s i t (some j)) =
      matrixAux_677 a k s i (insert j t) := by
  refine Matrix.ext fun α β => ?_
  cases α with
  | none =>
    simp only [Matrix.updateRow_self, matrixAux_677, Matrix.of_apply, Option.elim, Finset.sum_insert hj,
        Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, pow_zero, one_mul, smul_eq_mul]
    ring
  | some j' => simp [matrixAux_677, Matrix.updateRow_ne]
/-- 分情形证明matrixAux_677恒等式。 -/
private theorem matrixEq_786 (i : Fin N) :
    matrixAux_677 a k s i Finset.univ none = fun β => ((matrixAux_420 (J := J) a i β : ℤ) : WittField p) := by
  funext β
  cases β with
  | inl l =>
    simp only [matrixAux_677, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inl,
        Finset.sum_apply, matrixAux_184,
      arithAllDegreesForm_48, matrixAux_420]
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
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ρ : SubmZModCarrier W n} {κ : ℝ}
/-- 按条件分段定义arithAllDegreesForm_59。 -/
private def arithAllDegreesForm_59 {σ : Type} (j₀ : Fin n) (e : σ → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  fun q => if q.2 = j₀ then e q.1 else 0
/-- 逐点验证和式恒等式。 -/
private theorem sumEq_277 {σ ι : Type} (j₀ : Fin n) (e : ι → σ → ℝ≥0) (t : Finset ι) :
    arithAllDegreesForm_59 j₀ (∑ i ∈ t, e i) = ∑ i ∈ t, arithAllDegreesForm_59 j₀ (e i) := by
  funext q
  simp only [arithAllDegreesForm_59, Finset.sum_apply]
  split_ifs <;> simp
/-- 逐点验证j₀恒等式。 -/
private theorem smulApplyEq {σ : Type} (j₀ : Fin n) (c : ℝ≥0) (e : σ → ℝ≥0) :
    arithAllDegreesForm_59 j₀ (c • e) = c • arithAllDegreesForm_59 j₀ e := by
  funext q
  simp only [arithAllDegreesForm_59, Pi.smul_apply]
  split_ifs <;> simp
/-- 逐点验证j₀恒等式。 -/
private theorem singleEq_81 {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n) :
    arithAllDegreesForm_59 j₀ (fun _ : σ => (1 : ℝ≥0)) = ∑ α, arithAllDegreesForm_59 j₀ (Pi.single α 1) := by
  rw [← sumEq_277]
  congr 1
  funext β
  simp [Finset.sum_apply, Pi.single_apply]
/-- 整理多项式得和式恒等式。 -/
private theorem sumEq_247 {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n)
    (e e' : σ → ℝ≥0) :
    ∑ x, ∑ y, (arithAllDegreesForm_59 j₀ e x : ℝ) * Ultralimits.cardEqT σ n κ x y * (arithAllDegreesForm_59 j₀ e' y : ℝ) =
      ((j₀ : ℕ) + 1) * κ * ∑ α, (e α : ℝ) * e' α := by
  simp only [arithAllDegreesForm_59, Ultralimits.cardEqT, Fintype.sum_prod_type]
  simp [apply_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring
/-- 化简后证明两项为零。 -/
private theorem valueEqZero_708 (hρ : BaseSubmZModBotData ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ]
    (E : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p)) (hE : LocU fun ω α => E α ω)
    (hw : OrthonormalCond w) :
    ρ E w 0 = 0 := by
  simpa [RMA.zero_smul'] using hρ.smul E w 0 0 hE hw
omit [NeZero p] in
/-- 用归纳法证明和式恒等式。 -/
private theorem sumEq_404 {X X' ι : Type} (Φ : (X → ℝ≥0) → W.M.F) (Φ' : (X' → ℝ≥0) → W.M.F)
    (add : ∀ a b, Φ (a + b) = (APF.RMA.box (Φ a) (Φ b))) (add' : ∀ a b, Φ' (a + b) = (APF.RMA.box (Φ' a) (Φ' b)))
    (zero : Φ 0 = Φ' 0)
    (c : ι → X → ℝ≥0) (c' : ι → X' → ℝ≥0) (hc : ∀ i, Φ (c i) = Φ' (c' i)) (t : Finset ι) :
    Φ (∑ i ∈ t, c i) = Φ' (∑ i ∈ t, c' i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add, add', hc, ih]
/-- 逐点验证j₀恒等式。 -/
private theorem singleEqMatrix_3 (hρ : BaseSubmZModBotData ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ] [DecidableEq σ]
    (E : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p)) (hE : LocU fun ω α => E α ω)
    (hw : OrthonormalCond w) (α : σ)
    (j₀ : Fin n) :
    ρ E w (arithAllDegreesForm_59 j₀ (Pi.single α 1)) =
        ρ E (Matrix.of fun _ : Unit => w α) (Pi.single ((), j₀) 1) := by
  let i : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
  have hi : ∀ u, i u = α := fun _ => rfl
  rw [hρ.sub E w i _ hE hw fun q hq => ?_]
  · congr 1
    funext q
    simp [arithAllDegreesForm_59, Pi.single_apply, Prod.ext_iff, hi]
  · have : q.1 ≠ α := fun h => hq ⟨(), h.symm⟩
    simp [arithAllDegreesForm_59, this]
/-- 整理多项式得距离恒等式。 -/
private theorem distEqSum_3 (hρ : BaseSubmZModBotData ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ]
    [DecidableEq σ] (E : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p))
        (hE : LocU fun ω α => E α ω)
    (hw : OrthonormalCond w) (j₀ : Fin n) (e e' : σ → ℝ≥0) :
    dist (ρ E w (arithAllDegreesForm_59 j₀ e)) (ρ E w (arithAllDegreesForm_59 j₀ e')) ^ 2 =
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
/-- 逐点验证Matrix.of恒等式。 -/
private theorem matrixEq_546 (hρ : BaseSubmZModBotData ζ ρ κ) {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B]
    [DecidableEq B] (Z : A → MSS → ZMod (p ^ n)) (E : A ⊕ B → MSS → ZMod (p ^ n))
        (hEZ : ∀ l, E (.inl l) = Z l)
    (hZImpl : LocU fun ω α => Z α ω) (hE : LocU fun ω α => E α ω) (v : A → WittField p)
    (hvAux : OrthonormalCond (Matrix.of fun _ : Unit => v)) (q : Unit × Fin n → ℝ≥0) :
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
/-- 逐点验证LocU等条件同时成立。 -/
private theorem zModEq_147 (hρ : BaseSubmZModBotData ζ ρ κ) {A : Type} [Fintype A] [DecidableEq A]
    (E : A → MSS → ZMod (p ^ n)) (hE : LocU fun ω α => E α ω) (L : A → ℤ) (a : A) (ha : L a = 1)
    (q : Unit × Fin n → ℝ≥0) :
    (LocU fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω) ∧
      ρ E (Matrix.of fun _ : Unit => fun β => ((L β : ℤ) : WittField p)) q =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * E β ω) q := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    AddMonoidHom.mk' (fun v _ => ∑ β, (L β : ZMod (p ^ n)) * v β) fun v v' => by
      funext _
      simp [mul_add, Finset.sum_add_distrib]
  have hu : LocU fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω :=
    hE.comp (ResGeo.cardEqSubtype f fun c => ⟨Pi.single a (c ()), funext fun _ => by
      simp [f, Pi.single_apply, ha]⟩)
  refine ⟨hu, ?_⟩
  have one : OrthonormalCond (1 : Matrix Unit Unit (WittField p)) :=
    unfoldLinearIndependentIff _ id () (fun _ => by simp) fun _ h => absurd rfl h
  have h := hρ.pull E (Matrix.of fun (_ : Unit) β => L β)
      (1 : Matrix Unit Unit (WittField p)) q hE hu one
  simp only [Matrix.one_mul, Matrix.of_apply] at h
  rw [← hρ.base _ q hu, h]
  rfl
end Rule
section CastMatrixCond
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ρ : SubmZModCarrier W n} {κ : ℝ}
  {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ} {a : A} {k : J → A}
  {s : J → WittField p}
/-- 按条件分段定义elimAux_52。 -/
private def elimAux_52 (i : Fin N) : Option (Fin N × J) → ℝ≥0 :=
  fun α => α.elim 1 fun b => if b.1 = i then 1 else 0
/-- 逐点定义elimAux_120。 -/
private def elimAux_120 (N : ℕ) : Option (Fin N × J) → ℝ≥0 := fun α => α.elim 1 fun _ => (N : ℝ≥0)⁻¹
/-- 用归纳法证明matrixAux_677恒等式。 -/
private theorem matrixEq_776 (hρ : BaseSubmZModBotData ζ ρ κ) (E : A ⊕ (Fin N × J) → MSS → ZMod (p ^ n))
    (hE : LocU fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N)
    (t : Finset J) :
    ρ E (matrixAux_677 a k s i t) (arithAllDegreesForm_59 j₀ fun _ => 1) =
        ρ E (matrixAux_677 a k s i ∅) (arithAllDegreesForm_59 j₀ fun _ => 1) := by
  induction t using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih =>
    rw [← ih, ← matrixEq_841 i hj]
    exact hρ.mvPDvdEval E _ _ none (some j) 0 (-1) (by simp) hE
        (matrixAux_561 hka i t) fun _ => le_rfl
/-- 逐点验证matrixAux_393恒等式。 -/
private theorem matrixEq_592 (hρ : BaseSubmZModBotData ζ ρ κ) (E : A ⊕ (Fin N × J) → MSS → ZMod (p ^ n))
    (hE : LocU fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N) :
    ρ E (matrixAux_393 a k s) (arithAllDegreesForm_59 j₀ (elimAux_52 i)) =
      ρ E (matrixAux_677 a k s i Finset.univ) (arithAllDegreesForm_59 j₀ fun _ => 1) := by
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
      cases α <;> simp [he, arithAllDegreesForm_59, elimAux_52]
  · rcases q with ⟨α, j⟩
    cases α with
    | none => exact absurd ⟨none, rfl⟩ hq
    | some b =>
      have : b.1 ≠ i := fun h => hq ⟨some b.2, by simp [he, ← h]⟩
      simp [arithAllDegreesForm_59, elimAux_52, this]
/-- 逐点验证和式恒等式。 -/
private theorem mul2 (hρ : BaseSubmZModBotData ζ ρ κ) (E : A ⊕ (Fin (N + 1) × J) → MSS → ZMod (p ^ n))
    (hE : LocU fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    ρ E (matrixAux_393 a k s) (arithAllDegreesForm_59 j₀ (elimAux_120 (N + 1))) =
      ((N : ℝ≥0) + 1)⁻¹ • ρ E (matrixAux_393 a k s) (∑ i, arithAllDegreesForm_59 j₀ (elimAux_52 i)) := by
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
/-- 清分母后证明距离恒等式。 -/
private theorem distEqCard_2 (hρ : BaseSubmZModBotData ζ ρ κ) (Z : A → MSS → ZMod (p ^ n))
    (E : A ⊕ (Fin (N + 1) × J) → MSS → ZMod (p ^ n)) (hEZ : ∀ l, E (.inl l) = Z l)
    (hZImpl : LocU fun ω α => Z α ω)
    (hE : LocU fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    dist (ρ Z (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s) (Pi.single ((), j₀) 1))
        (ρ E (matrixAux_393 a k s) (arithAllDegreesForm_59 j₀ (elimAux_120 (N + 1)))) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * (Fintype.card J / (N + 1)) := by
  have hvAux : OrthonormalCond (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s) :=
      matrixGt_28 _ a (by simp [oneEq_161 hka])
  rw [matrixEq_546 hρ Z E hEZ hZImpl hE _ hvAux,
    show (Matrix.of fun _ : Unit => Sum.elim (arithAllDegreesForm_48 a k s) (0 : Fin (N + 1) × J → WittField p)) =
      Matrix.of fun _ : Unit => matrixAux_393 a k s none from rfl,
    ← singleEqMatrix_3 hρ E _ hE (matrixAux_352 hka) none j₀,
        distEqSum_3 hρ E _ hE (matrixAux_352 hka)]
  congr 1
  rw [Fintype.sum_option]
  simp [elimAux_120]
  field_simp
end CastMatrixCond
/-- 用反证法证明LamGamCond_4。 -/
theorem lamHZ_3 : LamGamCond_4 := by
  intro p _ _ W _ D S U lam m hU hI ok coreAux_95 o ho ξ finIdx hξ hAevalIffEval A _ _ Z w hZImpl hw _
  have hZ' : LocU fun ω α => ResGeo.lowDigits p (o + 1) (Z α ω) := polyIdGt hZImpl fun _ => by omega
  obtain ⟨a, ha⟩ : ∃ a, (w () a).coeff 0 ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact (show LinearIndependent _ _ from hw).ne_zero () (funext h)
  obtain ⟨u, hu⟩ := WittVector.isUnit_of_coeff_zero_ne_zero _ ha
  let w₀ : A → WittField p := fun l => ((u⁻¹ : (WittField p)ˣ) : WittField p) * w () l
  have hw₀ : w₀ a = 1 := by simp [w₀, ← hu]
  have hMatrixEq_94 : OrthonormalCond (Matrix.of fun (α : Unit) l => ((u⁻¹ : (WittField p)ˣ) : WittField p) * w α l) :=
    matrixGt_28 w₀ a (by rw [hw₀]; simp)
  choose t ht using fun l => expBd5 (m + 1) (w₀ l)
  let t' : A → ℕ → PFC p := fun l c => if l = a then 0 else t l c
  let k : A × Fin (m + 1) → A := Prod.fst
  let s : A × Fin (m + 1) → WittField p := fun j =>
      (p : WittField p) ^ (j.2 : ℕ) * WittVector.teichmuller p (t' j.1 j.2)
  have hka : ∀ j, k j = a → s j = 0 := fun j h => by simp [k, s, t', h]
  have idealEq_2 : ∀ l, (p : WittField p) ^ (m + 1) ∣ w₀ l - arithAllDegreesForm_48 a k s l := fun l => by
    by_cases hl : l = a
    · rw [hl, hw₀, oneEq_161 hka, sub_self]
      exact dvd_zero _
    · have e : arithAllDegreesForm_48 a k s l = ∑ c ∈ Finset.range (m + 1),
          (p : WittField p) ^ c * WittVector.teichmuller p (t l c) := by
        rw [← Fin.sum_univ_eq_sum_range (fun c =>
            (p : WittField p) ^ c * WittVector.teichmuller p (t l c))]
        simp [arithAllDegreesForm_48, hl, k, s, t', Fintype.sum_prod_type]
      rw [e]
      exact ht l
  have hZModEq_2 : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) =
      ξ Z (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s) (Pi.single ((), ⟨o, ho⟩) 1) := by
    exact (hξ.2.unit Z w _ (fun _ => ((u⁻¹ : (WittField p)ˣ) : WittField p)) hZImpl hw fun _ =>
        Units.isUnit _).symm.trans
      (hξ.1.1.congr Z _ _ _ hZImpl hMatrixEq_94 fun _ l => idealEq_2 l)
  have hZModEq : finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s)
        (Pi.single ((), Fin.last o) 1) := by
    exact (hAevalIffEval.2.unit _ w _ (fun _ => ((u⁻¹ : (WittField p)ˣ) : WittField p)) hZ' hw fun _ =>
        Units.isUnit _).symm.trans
      (hAevalIffEval.1.1.congr _ _ _ _ hZ' hMatrixEq_94 fun _ l => (pow_dvd_pow _ (by omega)).trans (idealEq_2 l))
  rw [hZModEq_2, hZModEq]
  have key : ∀ N : ℕ, dist (finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω))
      (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s)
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
    have statement_eq_proof_type : ξ (Sum.elim Z V) (matrixAux_393 a k s) (arithAllDegreesForm_59 ⟨o, ho⟩ (elimAux_120 (N + 1))) =
        finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Sum.elim Z V α ω)) (matrixAux_393 a k s)
          (arithAllDegreesForm_59 (Fin.last o) (elimAux_120 (N + 1))) := by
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
        have leaf : DerivationMatrixPosValuationData (matrixAux_184 k s (i, j)) := by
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
    set x := ξ Z (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s) (Pi.single ((), ⟨o, ho⟩) 1)
    set x' := finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω))
        (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s)
      (Pi.single ((), Fin.last o) 1)
    set M := finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Sum.elim Z V α ω)) (matrixAux_393 a k s)
      (arithAllDegreesForm_59 (Fin.last o) (elimAux_120 (N + 1)))
    have triA : dist x' x ≤ dist x' M + dist x M :=
        (dist_triangle x' M x).trans_eq (by rw [dist_comm M x])
    have two : ∀ d d₁ d₂ C : ℝ, 0 ≤ d → 0 ≤ d₁ → 0 ≤ d₂ → d ≤ d₁ + d₂ → d₁ ^ 2 = C → d₂ ^ 2 = C →
        d ^ 2 ≤ 4 * C :=
      fun d d₁ d₂ C h h₁ h₂ h₃ e₁ e₂ => by nlinarith [sq_nonneg (d₁ - d₂)]
    exact two _ _ _ _ dist_nonneg dist_nonneg dist_nonneg triA d₂ d₁
  by_contra hNeA
  have hd : 0 < dist (finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω))
      (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s)
          (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 :=
    pow_pos (dist_pos.2 hNeA) 2
  obtain ⟨N, hN⟩ := exists_nat_gt
    (4 * (((o : ℝ) + 1) * wtInner p (gam U) (gam U) * Fintype.card (A × Fin (m + 1))) /
      dist (finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω))
          (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s)
        (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s)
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

/- P.M71241 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.PPM APF.ResGeo Arithmetic.AllDegreesForm
namespace ArithAllDegreesFormCond_9
section Witt
variable {A : Type} [CommRing A]
/-- 由MonoidAlgebra.lift构造matrixAux_320。 -/
private def matrixAux_320 (A : Type) [CommRing A] : monCol A →ₐ[ℤ] A :=
  MonoidAlgebra.lift ℤ A A (MonoidHom.id A)
/-- 化简后证明matrixAux_320恒等式。 -/
private theorem matrixEqT_2 (t : A) : matrixAux_320 A (colId t) = t := by simp [matrixAux_320, colId]
/-- 用归纳法证明两项恒等式。 -/
private theorem monoidAlgebraInductionOnEq {B : Type} [AddCommGroup B] (f g : monCol A →+ B)
    (h : ∀ t, f (colId t) = g (colId t))
    (χ : monCol A) : f χ = g χ := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul z _ hx => rw [map_zsmul, map_zsmul, hx]
/-- 逐点定义addMonoidHomMk_3。 -/
private def addMonoidHomMk_3 (A : Type) [CommRing A] : A →+ monCol A ⧸ colLeSpan A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (colId t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact matMem8 s t
/-- 改写后证明属于colLeSpan。 -/
private theorem keyIdealMem {χ : monCol A} (h : matrixAux_320 A χ = 0) : χ ∈ colLeSpan A := by
  have key : Ideal.Quotient.mk (colLeSpan A) χ = addMonoidHomMk_3 A (matrixAux_320 A χ) :=
    monoidAlgebraInductionOnEq (Ideal.Quotient.mk (colLeSpan A) : monCol A →+ monCol A ⧸ colLeSpan A)
      ((addMonoidHomMk_3 A).comp (matrixAux_320 A : monCol A →+ A)) (fun t => by
        change Ideal.Quotient.mk (colLeSpan A) (colId t) = addMonoidHomMk_3 A (matrixAux_320 A (colId t))
        rw [matrixEqT_2]
        rfl) χ
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]
variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]
omit [Fact p.Prime] [PerfectRing A p] in
/-- 改写后证明属于colLeSpan。 -/
private theorem mapPMem : (p : monCol A) ∈ colLeSpan A :=
  keyIdealMem (by rw [map_natCast, CharP.cast_eq_zero])
/-- 改写后证明colLeSpan的上界。 -/
private theorem idealBd12 : colLeSpan A ≤ colLeSpan A * colLeSpan A ⊔ Ideal.span {(p : monCol A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (colId a) (colId b)
  obtain ⟨v, hvAux⟩ := exists_add_pow_prime_eq hp (mat73 a b) (colId (a + b))
  have hsum : mat73 a b + colId (a + b) = colId a + colId b := by rw [mat73, sub_add_cancel]
  have key : mat73 (frobenius A p a) (frobenius A p b) =
      mat73 a b ^ p + p * (mat73 a b * colId (a + b) * v - colId a * colId b * u) := by
    rw [mat73, ← map_add]
    simp only [frobenius_def, col2]
    rw [hsum] at hvAux
    linear_combination hvAux - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (matMem8 a b) p)
/-- 用归纳法证明colLeSpan的上界。 -/
private theorem idealBd11 (n : ℕ) : colLeSpan A ≤ colLeSpan A ^ n ⊔ Ideal.span {(p : monCol A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (idealBd12 p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _
omit [CharP A p] [PerfectRing A p] in
/-- 改写后证明系数恒等式。 -/
private theorem evalEqMat (χ : monCol A) : (eval4 p A χ).coeff 0 = matrixAux_320 A χ :=
  monoidAlgebraInductionOnEq ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp
    (eval4 p A : monCol A →+ WittVector p A)) (matrixAux_320 A : monCol A →+ A) (fun t => by
      change (eval4 p A (colId t)).coeff 0 = matrixAux_320 A (colId t)
      rw [evalEqVec, matrixEqT_2, WittVector.teichmuller_coeff_zero]) χ
/-- 改写后证明WittVector。 -/
private theorem wittDvdEval {n : ℕ} {χ : monCol A} (h : χ ∈ colLeSpan A ^ n) :
    (p : WittVector p A) ^ n ∣ eval4 p A χ := by
  have h₁ : (colLeSpan A).map (eval4 p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        evalEqMat]
    simp [mat73, matrixEqT_2]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h
/-- 用归纳法证明属于colLeSpan。 -/
theorem powMem8 {n : ℕ} {χ : monCol A} (h : (p : WittVector p A) ^ n ∣ eval4 p A χ) :
    χ ∈ colLeSpan A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ colLeSpan A := by
      refine keyIdealMem ?_
      rw [← evalEqMat p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero,
          Ideal.mem_span_singleton]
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
/-- 逐点定义finsuppDomLCongr_2。 -/
def finsuppDomLCongr_2 (a b : ℕ) : stabPow p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun l hl => by
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]⟩
/-- 改写后证明finsuppDomLCongr_2恒等式。 -/
theorem equivEq_18 (a b : ℕ) (v : VecPow p m) (l : ℕ) : (finsuppDomLCongr_2 a b : stabPow p m).1 v l =
    v (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ v l = _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap]
/-- 改写后证明finsuppDomLCongr_2恒等式。 -/
theorem equivEq_16 (a b l : ℕ) : (finsuppDomLCongr_2 a b : stabPow p m).1 (bVec l) = bVec (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ _ = _
  rw [Finsupp.equivMapDomain_single]
variable {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb
/-- 用反证法证明Equiv.swap恒等式。 -/
theorem equivIff (l : ℕ) : Equiv.swap a b l = 0 ↔ l = 0 := by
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
/-- 改写后证明finsuppDomLCongr_2恒等式。 -/
theorem equivEqEquivEq_2 (v : VecPow p m) : (finsuppDomLCongr_2 a b : stabPow p m).1 v 0 = v 0 := by
  rw [equivEq_18, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
/-- 改写后证明finsuppDomLCongr_2恒等式。 -/
theorem equivEqEquivEq : (finsuppDomLCongr_2 a b : stabPow p m).1 (bVec 0) = bVec 0 := by
  rw [equivEq_16, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
/-- 分情形证明乘积恒等式。 -/
theorem submEq_84 (u : VecPow p m) :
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
/-- 分情形证明SrSF。 -/
theorem finsuppSingle_21 : SrSF (finsuppDomLCongr_2 a b : stabPow p m) (Finsupp.single 0 1)
    (Finsupp.single 0 1) := fun c => by
  have e : (finsuppDomLCongr_2 a b : stabPow p m).1.toLinearMap =
      Finsupp.lmapDomain (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) (Equiv.swap a b) := by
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
variable {p m : ℕ} [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ) {ι : Type}
  {a b : ℕ}
  (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb
/-- 逐步推得乘积恒等式。 -/
theorem gamEq_21 (u : VecPow p m) (D : ℕ) (t : PFC p) :
    X.a (finsuppDomLCongr_2 a b) * X.gam 0 u D t =
        X.gam 0 ((finsuppDomLCongr_2 a b : stabPow p m).1 u) D t * X.a (finsuppDomLCongr_2 a b) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [SFModules.gamEqOne, SFModules.gamEqOne, mul_one, one_mul]
  · have c := UnitsIffRight.commuteBd X (finsuppSingle_21 (p := p) (m := m) ha hb) D t
    have hS : X.a (finsuppDomLCongr_2 a b) * X.a (sm42 0 u) =
        X.a (sm42 0 ((finsuppDomLCongr_2 a b : stabPow p m).1 u)) * X.a (finsuppDomLCongr_2 a b) := by
      rw [← map_mul, ← map_mul, submEq_84 ha hb]
    rw [SFModules.gam, SFModules.gam, dite_eq_right t.ne_zero, dite_eq_right t.ne_zero, Units.mk0_val,
        map_inv]
    set A := X.a (finsuppDomLCongr_2 a b)
    set T := sgSub ((X.nlA 0).tor p D t)
    have gam_2 : A * T = T * A := c.eq
    have hEncardEqTranscendental : A * T⁻¹ = T⁻¹ * A := c.inv_right.eq
    calc A * (T⁻¹ * X.a (sm42 0 u) * T) = (A * T⁻¹) * X.a (sm42 0 u) * T := by simp only [mul_assoc]
      _ = T⁻¹ * (A * X.a (sm42 0 u)) * T := by rw [hEncardEqTranscendental]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (sm42 0 ((finsuppDomLCongr_2 a b : stabPow p m).1 u)) * (A * T) := by
        rw [hS]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (sm42 0 ((finsuppDomLCongr_2 a b : stabPow p m).1 u)) * T * A := by
        rw [gam_2]; simp only [mul_assoc]
/-- 用归纳法证明乘积恒等式。 -/
theorem mulEq_488 (D : ℕ) (w : List (VecPow p m × PFC p)) :
    X.a (finsuppDomLCongr_2 a b) * X.subA6 D w =
      X.subA6 D (w.map fun l => ((finsuppDomLCongr_2 a b : stabPow p m).1 l.1, l.2)) * X.a (finsuppDomLCongr_2 a b) := by
  induction w with
  | nil => simp [SFModules.subA6]
  | cons l w ih =>
    simp only [SFModules.subA6, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, gamEq_21 X ha hb, mul_assoc, ih, mul_assoc]
/-- 改写后证明X.a恒等式。 -/
theorem aevalEqEq_54 : X.a (finsuppDomLCongr_2 a b) • X.ζ (eval2 (bVec 0)) = X.ζ (eval2 (bVec 0)) := by
  rw [X.zModSubfldEq _ (eval59 _), aevalId3L, equivEqEquivEq ha hb]
/-- 改写后证明X.a恒等式。 -/
theorem valuationBoundEq_32 (w : submSubfldSubfld2 p m ι) (D : ℕ) (i : ι) :
    X.a (finsuppDomLCongr_2 a b) • X.valBd13 w D i = X.valBd13
        (w.map fun l => ((finsuppDomLCongr_2 a b : stabPow p m).1 l.1, l.2)) D i := by
  rw [SFModules.valBd13, SFModules.valBd13, SFModules.rkEqSm, SFModules.rkEqSm, ← mul_smul, mulEq_488 X ha hb, mul_smul,
      aevalEqEq_54 X ha hb]
  simp [submSubfldSubfld2.at, List.map_map, Function.comp_def]
omit ha hb in
/-- 用归纳法证明finAdj恒等式。 -/
theorem finsuppEq_49 (w : submSubfldSubfld2 p m ι) :
    finAdj (w.map fun l => ((finsuppDomLCongr_2 a b : stabPow p m).1 l.1, l.2)) =
      Finsupp.mapRange.addMonoidHom (finsuppDomLCongr_2 a b : stabPow p m).1.toLinearMap.toAddMonoidHom
          (finAdj w) := by
  induction w with
  | nil => simp [finAdj]
  | cons l w ih =>
    rw [List.map_cons, finsupp17, finsupp17, ih, map_add, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    rfl
/-- 改写后证明AtTopH。 -/
theorem finsuppGt (x : toAffPt9 p m ι) :
    AtTopH p (fun D i => X.a (finsuppDomLCongr_2 a b) • X.pxA x D i)
      (X.pxA (Finsupp.mapRange.addMonoidHom
          (finsuppDomLCongr_2 a b : stabPow p m).1.toLinearMap.toAddMonoidHom x)) :=
  (AtTopH.ofeqA fun D i => by rw [SFModules.pxA, valuationBoundEq_32 X ha hb]).trans
    ((X.valBd35 _).trans (AtTopH.ofeqA fun D i => by rw [finsuppEq_49, xE44]))
end PhaseMapZeroEvenPhaseData
/-- 改写后证明AtTopH。 -/
theorem finsuppMapRange {p m : ℕ} [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)
    {ι : Type} {a : ℕ}
    (ha : a ≠ 0) {δ : monCol (ι → PFC p)} (hδ : δ ∈ colLeSpan (ι → PFC p) ^ (m + 1)) :
    AtTopH p (X.pxA (smA δ (bVec a))) (X.pxA (0 : toAffPt9 p m ι)) := by
  have hm : Finsupp.mapRange.addMonoidHom (finsuppDomLCongr_2 1 a : stabPow p m).1.toLinearMap.toAddMonoidHom
      (smA δ (bVec 1)) =
      smA δ (bVec a) := by
    ext1 t
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, coeff20, coeff20]
    change (finsuppDomLCongr_2 1 a : stabPow p m).1 (δ.coeff t • bVec 1) = _
    rw [map_zsmul, equivEq_16, Equiv.swap_apply_left]
  have h₁ := (X.smSF15 (χ := δ) (χ' := 0) (by rwa [sub_zero])).smul fun _ _ =>
      X.a (finsuppDomLCongr_2 1 a)
  rw [srMvPS3] at h₁
  have h₂ := finsuppGt X one_ne_zero ha (smA δ (bVec 1))
  rw [hm] at h₂
  refine h₂.symm.trans (h₁.trans (AtTopH.ofeqA fun D i => ?_))
  rw [SFModules.evalE18, aevalEqEq_54 X one_ne_zero ha]
section DyadSample
variable {p m : ℕ} [Fact p.Prime]
/-- 逐点定义subfieldAux_42。 -/
def subfieldAux_42 (p : ℕ) [Fact p.Prime] : PFC p →+* (ℕ → PFC p) :=
  RingHom.pi fun i => ((iterateFrobeniusEquiv (PFC p) p i).symm : PFC p ≃+* PFC p).toRingHom
/-- 逐点定义subfieldAux_78。 -/
def subfieldAux_78 (u : List (VecPow p m × PFC p)) : submSubfldSubfld2 p m ℕ := u.map fun l => (l.1, subfieldAux_42 p l.2)
/-- 化简后证明X.rkEqSm恒等式。 -/
theorem valuationBoundEq_28 {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ) (D : ℕ)
    (u : List (VecPow p m × PFC p)) :
    X.rkEqSm D (submSubfieldSubfield D u) = X.valBd13 (subfieldAux_78 u) D D := by
  simp only [SFModules.valBd13, submSubfldSubfld2.at, subfieldAux_78, submSubfieldSubfield, List.map_map, Function.comp_def]
  rfl
/-- 逐点定义subfieldAux_75。 -/
def subfieldAux_75 (a : ℕ) (u : List (VecPow p m × PFC p)) : monCol (ℕ → PFC p) :=
  (u.map fun l => (((l.1 a).val : ℕ) : ℤ) • colId (subfieldAux_42 p l.2)).sum
/-- 用反证法证明属于val。 -/
theorem submSubfieldEqW (S : Finset ℕ) (w : VecPow p m) (hS : ∀ a, w a ≠ 0 → a ∈ S) :
    ∑ a ∈ S, (((w a).val : ℕ) : ℤ) • (bVec a : VecPow p m) = w := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single k (fun a _ hak => by
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hak),
      smul_zero]) (fun h => absurd hk h), Finsupp.smul_apply, Finsupp.single_eq_same]
    simp
  · rw [Finset.sum_eq_zero fun a ha => by
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun e => hk (by rw [e]; exact ha)),
          smul_zero]]
    by_contra h
    exact hk (hS k (Ne.symm h))
/-- 用归纳法证明finAdj恒等式。 -/
theorem subfieldEq_10 (S : Finset ℕ) (u : List (VecPow p m × PFC p))
    (hS : ∀ l ∈ u, ∀ a, l.1 a ≠ 0 → a ∈ S) :
    finAdj (subfieldAux_78 u) = ∑ a ∈ S, smA (subfieldAux_75 a u) (bVec a) := by
  induction u with
  | nil => simp [subfieldAux_78, finAdj, subfieldAux_75, srMvPS3]
  | cons l u ih =>
    have e : subfieldAux_78 (l :: u) = (l.1, subfieldAux_42 p l.2) :: subfieldAux_78 u := rfl
    rw [e, finsupp17, ih fun l' hl' => hS l' (List.mem_cons_of_mem _ hl')]
    simp only [subfieldAux_75, List.map_cons, List.sum_cons, add37, Finset.sum_add_distrib, colEqFinsupp]
    rw [← Finsupp.single_finsetSum, submSubfieldEqW S l.1 (hS l List.mem_cons_self)]
/-- 用归纳法证明eval4恒等式。 -/
theorem subfieldEqWittVector (a : ℕ) (u : List (VecPow p m × PFC p)) :
    eval4 p (ℕ → PFC p) (subfieldAux_75 a u) = WittVector.map (subfieldAux_42 p) (wittVectorTeichmuller u a) := by
  induction u with
  | nil => simp [subfieldAux_75, wittVectorTeichmuller]
  | cons l u ih =>
    have e : wittVectorTeichmuller (l :: u) = WittVector.teichmuller p l.2 • mvPolyAux_30 l.1 + wittVectorTeichmuller u := by
      simp [wittVectorTeichmuller]
    simp only [subfieldAux_75, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih, e, Finsupp.add_apply, map_add, map_zsmul, evalEqVec, Finsupp.smul_apply, mvPolyAux_30,
        Finsupp.mapRange_apply,
      smul_eq_mul, map_mul, WittVector.map_teichmuller, map_natCast, zsmul_eq_mul, Int.cast_natCast,
          mul_comm]
end DyadSample
/-- 由PFC推出PerfectRing。 -/
private theorem perfectRingSubfield (p : ℕ) [Fact p.Prime] : PerfectRing (ℕ → PFC p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := PFC p) (p := p)).comp_left⟩
/-- 改写后证明属于colLeSpan。 -/
theorem subfieldAux_80 {p m : ℕ} [Fact p.Prime] {u u' : List (VecPow p m × PFC p)}
    (h : (wittVectorTeichmuller u).RealZMODCond (m + 1) (wittVectorTeichmuller u')) (a : ℕ) :
    subfieldAux_75 a u - subfieldAux_75 a u' ∈ colLeSpan (ℕ → PFC p) ^ (m + 1) := by
  have := perfectRingSubfield p
  refine powMem8 p ?_
  obtain ⟨c, hc⟩ := h a
  refine ⟨WittVector.map (subfieldAux_42 p) c, ?_⟩
  rw [map_sub, subfieldEqWittVector, subfieldEqWittVector, ← map_sub, hc, map_mul, map_pow, map_natCast]
section TopologicalSpaceIccCond
variable {p m : ℕ} [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ) {ι : Type}
/-- 改写后证明AtTopH。 -/
theorem smulMvPoly (z : toAffPt9 p m ι) {a : ℕ} (ha : a ≠ 0) {δ : monCol (ι → PFC p)}
    (hδ : δ ∈ colLeSpan (ι → PFC p) ^ (m + 1)) : AtTopH p (X.pxA (z + smA δ (bVec a))) (X.pxA z) :=
  (X.mvPGt5 z _).symm.trans (((finsuppMapRange X ha hδ).smul fun D i => X.mvP10 z D i).trans
    ((X.mvPGt5 z 0).trans (AtTopH.ofeqA fun D i => by rw [add_zero])))
/-- 用归纳法证明AtTopH。 -/
theorem sumMembership_27 (z : toAffPt9 p m ι) (S : Finset ℕ) (δ : ℕ → monCol (ι → PFC p))
    (h : ∀ a ∈ S, a ≠ 0 ∧ δ a ∈ colLeSpan (ι → PFC p) ^ (m + 1)) :
    AtTopH p (X.pxA (z + ∑ a ∈ S, smA (δ a) (bVec a))) (X.pxA z) := by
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
/-- 改写后证明该结论。 -/
theorem huToFinset : ArithAllDegreesFormCond_9 := by
  classical
  intro p _ m Ω κ X _ u u' hu hu' hc
  set S := ((u ++ u').toFinset.biUnion fun l => l.1.support).erase 0
  have hS : ∀ v : List (VecPow p m × PFC p), (∀ l ∈ v, l.1 0 = 0) → (∀ l ∈ v, l ∈ u ++ u') →
      ∀ l ∈ v, ∀ a, l.1 a ≠ 0 → a ∈ S := fun v h0 hvAux l hl a ha =>
    Finset.mem_erase.2 ⟨fun e => ha (e ▸ h0 l hl),
      Finset.mem_biUnion.2 ⟨l, List.mem_toFinset.2 (hvAux l hl), Finsupp.mem_support_iff.2 ha⟩⟩
  have e : finAdj (subfieldAux_78 u) = finAdj (subfieldAux_78 u') + ∑ a ∈ S,
      smA (subfieldAux_75 a u - subfieldAux_75 a u') (bVec a) := by
    rw [subfieldEq_10 S u (hS u hu fun l hl => List.mem_append_left _ hl),
      subfieldEq_10 S u' (hS u' hu' fun l hl => List.mem_append_right _ hl),
          ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sub_eq_add_neg, add37, submSubfldSubfldEq]
    abel
  have opTgt := sumMembership_27 X (finAdj (subfieldAux_78 u')) S _ fun a ha =>
    ⟨Finset.ne_of_mem_erase ha, subfieldAux_80 hc a⟩
  rw [← e] at opTgt
  obtain ⟨c, hc⟩ := ((X.valBd35 _).trans opTgt).trans (X.valBd35 _).symm
  exact ⟨c, hc.mono fun D hD => by rw [valuationBoundEq_28, valuationBoundEq_28]; exact hD D⟩
end Arithmetic.AllDegreesForm.FibreTransport
end
end

/- P.M39488 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
namespace Arithmetic.E.PminBigOperators
open Arithmetic.E.InlH
/-- 要求SubmInjectiveCond。 -/
def SubmCondCond_5 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmInjectiveCond
/-- 要求SubmCond_14。 -/
def SubmCondCond_10 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmCond_14
/-- 要求ArithCond_65。 -/
def SubmCondCond_19 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → ArithCond_65
/-- 要求该结论。 -/
def SubmCondCond_24 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmCond_14 → SubmSupportMonomialCond
/-- 要求SubmCond_18。 -/
def SubmCondCond_13 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmCond_14 → SubmCond_18
/-- 要求SubmPrimesCond。 -/
def SubmCondCond_4 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmCond_14 → SubmSupportMonomialCond → SubmCond_18 → SubmPrimesCond
/-- 要求该结论。 -/
def SubmCondCond_18 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → NumberFieldFinrankCond_14
/-- 要求SubmPminCond。 -/
def SubmCondCond_3 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmCond_14 → SubmSupportMonomialCond → SubmPminCond
/-- 要求SubmLocCond_3。 -/
def SubmCondCond_6 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmCond_14 → SubmSupportMonomialCond → SubmCond_18 → ArithCond_65 →
    NumberFieldFinrankCond_14 → SubmPminCond → SubmLocCond_3
/-- 要求该结论。 -/
def ArithCond_112 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmCondCond → SubmContainsSpecialLinear
end Arithmetic.E.PminBigOperators
end

/- P.M55892 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperators.WinWt.SubmPrimesCond
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperators
/-- 由多项式不等式推出距离的上界。 -/
theorem geodesicPt {L : Type} [CRL L] (v : GeoPlace L) (x0 x1 z : L2F L) (m : ℝ≥0) (X c : ℝ)
    (hClosedBallMembership : radius x0.negShift = X) (hX1 : radius x1.negShift = X) (hz : dist z x0 ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x1 (v.isUnitIffEval (m • z))) :
    dist (v.isUnitIffEval (m • x0)) (v.isUnitIffEval (m • x1)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ X := hClosedBallMembership ▸ valNN _
  have m0 : (0 : ℝ) ≤ m := m.2
  have opTgt : dist (v.isUnitIffEval (m • x0)) (v.isUnitIffEval (m • z)) ≤ 2 * m := by
    refine (v.intgIdL _ _).1.trans ?_
    rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, RMA.distE]
    have h : dist x0.negShift z.negShift ≤ 2 := (L2F.distBd2 v.totalRank_eq_one x0 z).trans
        ((dist_comm x0 z).le.trans hz)
    nlinarith
  have e0 : dist (v.isUnitIffEval (m • x0)) L2Pt.o = m * X := by
    rw [v.dist5, L2F.eqNeSimpEq, RMA.val3, hClosedBallMembership]
  have ho : dist (v.isUnitIffEval (m • z)) L2Pt.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x0)) L2Pt.o,
        dist_comm (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x0))]
  have hvol := (v.intgIdL (m • z) (m • z)).2.1
  have limTop := (v.matEqDist (m • x1) (m • z)).2 _ hvol
  have bs : v.b (m • x1) (v.isUnitIffEval (m • z)) = m * v.b x1 (v.isUnitIffEval (m • z)) := by
    have h := v.natAbsEqMul m 0 x1 (v.isUnitIffEval (m • z))
    rwa [L2F.natAbsEqX] at h
  rw [bs, L2F.eqNeSimpEq, RMA.val3, hX1] at limTop
  have d0 := dist_nonneg (x := v.isUnitIffEval (m • z)) (y := L2Pt.o)
  have sq : dist (v.isUnitIffEval (m • z)) L2Pt.o ^ 2 ≤ (m * (X + 2)) ^ 2 := pow_le_pow_left₀ d0 ho 2
  have key : dist (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x1)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb m0]
  linarith [dist_triangle (v.isUnitIffEval (m • x0)) (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x1))]
/-- 清分母后证明SubmPrimesCond。 -/
theorem kposIsCoprimeZeroLeft (oneInfty2 : SubmCond_14) (onePtD : SubmSupportMonomialCond) (submCond_69 : SubmCond_18) : SubmPrimesCond := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have valuationBound_17 : F.SrLam (0, 1) := ⟨isCoprime_zero_left.2 isUnit_one, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have hAlgebraicClosureEq_2 := oneInfty2 F (0, 1) valuationBound_17
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.hA.stepBd2 F.E (by simpa [atTopElim] using hAlgebraicClosureEq_2)
  have hCardLeR : F.E.sumR = k * ρ := by simp [BinFm.Data.sumR, F.range]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.E.z v) = d.D y := fun v => by rw [F.lab]; exact d.actAbsEq _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCardLeR, F.diteEqLeftConstEq,
        SeparatedFamily.suppLeUniv]
    push_cast
    ring
  dsimp only
  have hIsCoprimeOneRightEq : F.SrLam ((u : ℤ), 1) := ⟨isCoprime_one_right, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have hKposAux := oneInfty2 F ((u : ℤ), 1) hIsCoprimeOneRightEq
  obtain ⟨powMemSubm_2, isIntegralAux_15, -, -⟩ := onePtD F S (0, 1) hy valuationBound_17
  obtain ⟨z, sr8, -, totalDegreeEqElim, isIntegralAux⟩ := TransIsLtOne.exAlgRange d powMemSubm_2 ((k : ℝ≥0)⁻¹)
  have hSupportMonomialEqBy : BinFm.IntStep z (ρ + 1) := by
    have h := isIntegralAux _ isIntegralAux_15
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne') (by simpa [atTopElim] using hKposAux) sr8 hSupportMonomialEqBy
  have addBd2 := BinFm.addBd2 A.mass F.E.toData hk 1 (by simp) (by simpa [atTopElim] using hAlgebraicClosureEq_2) k (by simp)
      (by positivity) z (ρ + 1) hSupportMonomialEqBy
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      neg_zero,
    NNReal.coe_natCast] at addBd2
  have short := L2F.distBd2 (A.pl ℓ).totalRank_eq_one z ((k : ℝ≥0)⁻¹ • F.E.rHBd (0, 1))
  rw [L2F.eqNeSimpEq] at short
  have e0 : F.fiber (0, 1) = F.E.rHBd (0, 1) := by
    simp only [SeparatedFamily.fiber, atTopElim, Int.cast_zero, Int.cast_one]
  have e1 : F.fiber ((u : ℤ), 1) = F.E.rHBd (((u : ℤ) : ℚ), 1) := by
    simp only [SeparatedFamily.fiber, atTopElim, Int.cast_one]
  have hDistEq_12 : dist z ((k : ℝ≥0)⁻¹ • F.E.rHBd (0, 1)) ≤ 2 := by rw [← e0]; exact totalDegreeEqElim
  have ContainsSpecialLinearPtsCond : 0 ≤ radius (F.E.rHBd (0, 1)).negShift := valNN _
  have hQ : radius (F.E.rHBd (0, 1)).negShift ^ 2 / k - 2 * radius (F.E.rHBd (0, 1)).negShift ≤
      (F.E.h A.mass).matUnder 1 z (ρ + 1) - z.mom1 * ∑ v, (F.E.z v).mom1 := by
    nlinarith [addBd2, mul_le_mul_of_nonneg_right (short.trans hDistEq_12) ContainsSpecialLinearPtsCond]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by
    rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((radius (F.fiber (0, 1)).negShift / k) ^ 2 - 2 * (radius (F.fiber (0, 1)).negShift / k)) -
      2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤ (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.fiber ((u : ℤ), 1))
          ((A.pl ℓ).isUnitIffEval (m • z)) := by
    have h := (A.pl ℓ).natAbsEqMul (k : ℝ≥0)⁻¹ 0 (F.fiber ((u : ℤ), 1)) ((A.pl ℓ).isUnitIffEval (m • z))
    rw [L2F.natAbsEqX, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e0, e1]
    have hm1 := mul_le_mul_of_nonneg_left hQ m.2
    rw [← mm] at G
    have hG : (m : ℝ) * (radius (F.E.rHBd (0, 1)).negShift ^ 2 / k - 2 * radius (F.E.rHBd (0, 1)).negShift) - 2 *
        ((ρ : ℝ) + 1) * τ₀ ℓ ≤
        (A.pl ℓ).b (F.E.rHBd (((u : ℤ) : ℚ), 1)) ((A.pl ℓ).isUnitIffEval (m • z)) :=
      (sub_le_sub_right hm1 (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hClosedBallMembership : radius ((k : ℝ≥0)⁻¹ • F.fiber (0, 1)).negShift = radius (F.fiber (0, 1)).negShift / k := by
    rw [L2F.eqNeSimpEq, RMA.val3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : radius ((k : ℝ≥0)⁻¹ • F.fiber ((u : ℤ), 1)).negShift = radius (F.fiber (0, 1)).negShift / k := by
    rw [L2F.eqNeSimpEq, RMA.val3, submCond_69 F _ _ hIsCoprimeOneRightEq valuationBound_17, NNReal.coe_inv, NNReal.coe_natCast,
        inv_mul_eq_div]
  refine (geodesicPt (A.pl ℓ) _ _ z m _ _ hClosedBallMembership hX1 totalDegreeEqElim hb).trans (le_of_eq ?_)
  congr 2
  ring
/-- 由oneInfty2推出SubmCondCond_4。 -/
theorem arithFilter_7 : SubmCondCond_4 := fun _ _ _ oneInfty2 onePtD submCond_69 => kposIsCoprimeZeroLeft oneInfty2 onePtD submCond_69
end Arithmetic.E.PminBigOperators.WinWt.SubmPrimesCond
end
end

/- P.M07680 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperators.WinWt.SubmPminCond
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperators
/-- 改写后证明和式恒等式。 -/
theorem sumEqMul_6 {A : AGG} (d : ArakDeg A) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16}
    {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') :
    ∑ v, d.D (F.E.z v) = k * d.D y := by
  have h : ∀ v, d.D (F.E.z v) = d.D y := by
    intro v
    have e := d.actAbsEq (F.g v)⁻¹ (F.E.fin v)
    rw [F.lab v] at e ⊢
    have back : A.toGsGeo.actFil (F.g v)⁻¹ (F.g v • y) = y := inv_smul_smul (F.g v) y
    rw [back] at e
    exact e.symm
  simp [h]
/-- 化简后证明F.E.sumR恒等式。 -/
theorem mulEq_120 {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') :
    (F.E.sumR : ℝ) = k * ρ := by
  show ((∑ v, F.E.R v : ℕ) : ℝ) = _
  simp [F.range]
/-- 由线性关系推出SubmCondCond_3。 -/
theorem completionEqGoodReduction : SubmCondCond_3 := by
  intro _hV hW fibreAux_2 backAux_2 hPresheafEq_2
  obtain ⟨-, -, -, -, -, -, -, -, -, primesCard, -, -, filterLeDivIff, filterPrimes_3, -⟩ := hW
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s T hok hH hT
  obtain ⟨-, hs2Core, elimNode⟩ := hok
  obtain ⟨evalA2, hEvalCompletionEq_2, hEvalCompletionEq, completionE⟩ := S.hA.goodReduction F.E
  have hCardLeR : (F.E.sumR : ℝ) = k * ρ := mulEq_120 F
  have hsum : ∀ t : Finset Nat.Primes, ∑ P ∈ t, evalA2 P * Real.log (P : ℕ) ≤
      2 * ((k : ℝ) * ρ) * F.suppLeUniv S := by
    intro t
    refine (hEvalCompletionEq t).trans (le_of_eq ?_)
    rw [hCardLeR, sumEqMul_6 d F, F.diteEqLeftConstEq]
    unfold SeparatedFamily.suppLeUniv
    ring
  have m1 := filterLeDivIff S evalA2 (2 * ((k : ℝ) * ρ) * F.suppLeUniv S) S.η hEvalCompletionEq_2 S.hValuePos_2 hsum
  have hM : ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) = Real.exp (ht s) := by
    unfold ht
    rw [Real.exp_log]
    exact Nat.cast_pos.2 (lt_of_lt_of_le (Int.natAbs_pos.2 hs2Core) (le_max_right _ _))
  have habs : ∀ x : ℤ, x.natAbs ≤ max s.1.natAbs s.2.natAbs → |(x : ℝ)| ≤ Real.exp (ht s) := by
    intro x hx
    have c : ((x.natAbs : ℕ) : ℝ) ≤ ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) := Nat.cast_le.2 hx
    rw [Nat.cast_natAbs] at c
    rw [← hM, ← Int.cast_abs]
    exact c
  have diffExp : 0 ≤ Real.log ((H : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)])
  have e1 := habs s.1 (le_max_left _ _)
  have e2 := habs s.2 (le_max_right _ _)
  have hb2 : |(s.2 : ℝ)| ≤ Real.exp T := e2.trans (Real.exp_le_exp.2 (by linarith))
  have hbv : ∀ v, |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    intro v
    have aevalAux_81 : |((N v : ℤ) : ℝ)| ≤ H := by
      rw [← Int.cast_abs]
      exact_mod_cast F.le v
    have hm : |((N v : ℤ) : ℝ) * s.2| ≤ H * Real.exp (ht s) := by
      rw [abs_mul]
      exact mul_le_mul aevalAux_81 e2 (abs_nonneg _) (Nat.cast_nonneg _)
    have hsub : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := by
      push_cast
      have a1 := le_abs_self (s.1 : ℝ)
      have a2 := neg_abs_le (s.1 : ℝ)
      have a3 := le_abs_self (((N v : ℤ) : ℝ) * s.2)
      have a4A := neg_abs_le (((N v : ℤ) : ℝ) * s.2)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    calc |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := hsub
      _ = Real.exp (Real.log ((H : ℝ) + 1) + ht s) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        ring
      _ ≤ Real.exp T := Real.exp_le_exp.2 (by linarith)
  have prodEqMul := filterPrimes_3 S s.2 T hs2Core (by push_cast; exact hb2)
  have maxLeMaxRightMap := primesCard S (Finset.univ : Finset (Fin k)) (2 * T)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ (s.1 - N v * s.2) ∧
        IsUnit ((s.1 - N v * s.2 : ℤ) : ZMod ((P : ℕ) ^ n)))
    (fun v _ => filterPrimes_3 S (s.1 - N v * s.2) T (sub_ne_zero.2 (elimNode v))
        (by push_cast at hbv ⊢; exact hbv v))
  obtain ⟨B1A, c1, h1⟩ := m1
  obtain ⟨B2Core, c2, h2⟩ := prodEqMul
  obtain ⟨MatrixDetCond, c3A, h3⟩ := maxLeMaxRightMap
  refine ⟨B1A ∪ B2Core ∪ MatrixDetCond, ?_, ?_⟩
  · have u1 := Finset.card_union_le (B1A ∪ B2Core) MatrixDetCond
    have primrecGtUnpair := Finset.card_union_le B1A B2Core
    have hc : ((B1A ∪ B2Core ∪ MatrixDetCond).card : ℝ) ≤ B1A.card + B2Core.card + MatrixDetCond.card := by
      have : (B1A ∪ B2Core ∪ MatrixDetCond).card ≤ B1A.card + B2Core.card + MatrixDetCond.card := by omega
      exact_mod_cast this
    simp only [Finset.card_univ, Fintype.card_fin] at c3A
    calc ((B1A ∪ B2Core ∪ MatrixDetCond).card : ℝ) ≤ B1A.card + B2Core.card + MatrixDetCond.card := hc
      _ ≤ 2 * (2 * ((k : ℝ) * ρ) * F.suppLeUniv S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  · intro P hP hB
    simp only [Finset.mem_union, not_or] at hB
    obtain ⟨⟨hB1, hB2⟩, frameAux_3⟩ := hB
    have q1A : evalA2 P ≤ S.η := h1 P hP hB1
    obtain ⟨q2A, -⟩ := h2 P hP hB2
    have q3A := h3 P hP frameAux_3
    have hP2 : ((s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 :=
        fun e => q2A ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hP1 : ∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 := fun v e =>
      (q3A v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hp : 2 * (H : ℤ) < ((P : ℕ) : ℤ) := by
      have := (S.hP P hP).1
      omega
    have hinj : Function.Injective (fun v => (N v : ZMod (P : ℕ))) := by
      intro v w e
      have e' : ((N v : ℤ) : ZMod (P : ℕ)) = ((N w : ℤ) : ZMod (P : ℕ)) := e
      have hd : ((P : ℕ) : ℤ) ∣ N w - N v := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e'
      obtain ⟨a1, a2⟩ := abs_le.1 (F.le v)
      obtain ⟨b1A, b2A⟩ := abs_le.1 (F.le w)
      have hlt : |N w - N v| < ((P : ℕ) : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
      exact F.inj (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm
    have opTgt := PrimesMass.distRes F.E F.exIsFac P (b := 4 * ((k : ℝ) * ρ) * S.η)
      (fun E' red off => ((completionE P E' red).2 s off).trans (by
        rw [hCardLeR]
        exact mul_le_mul_of_nonneg_left q1A (by positivity))) hinj hP2 hP1
    exact ⟨q2A, hinj, hP1, Real.le_sqrt_of_sq_le opTgt⟩
end Arithmetic.E.PminBigOperators.WinWt.SubmPminCond
end
end

/- P.M11380 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperators.WinWt.SubmLocCond_3
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperators
/-- 改写后证明EsCore。 -/
theorem sEval (resAux_25 : NeZeroSubmCond_5) (resAux_22 : NeZeroSubmCond_4) (submCond_68 : SubmCond_29) (hCA : NumberFieldFinrankCond_14)
    {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
    (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) (P : Nat.Primes) (hP : P ∈ S.W)
    (hn : 0 < n) (hαγ : α ≠ γ) (hk : 0 < k) (hAddLePmin : 2 * k + 8 ≤ S.pmin)
    (hint : SubMem (fun j => a (α, j)) (fun j => a (γ, j)))
    (subgroupEquiv_26 : ∀ (g : APF.Ultralimits.sgEquiv) E, ZModCond ((P : ℕ) ^ n) (submAux_21 g Z) E p →
        dist (A.reduceFil P (g • y)) (S.ζ P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective (fun v => (N v : ZMod P)))
    (hred : dist (A.reduceFil P (F.fiber s)) (evalE7 (K := AlgebraicClosure (ZMod P)) P
        (fun v => oneCl (N v : ZMod P))
        (fun v => A.reduceFil P (F.E.z v)) (oneCl ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → MSS → ZMod ((P : ℕ) ^ n)) (hE : ZModCond ((P : ℕ) ^ n) Z E (p - π')) :
    let EsCore := Function.update E α fun ω =>
        (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := radius (S.ζ P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) + S.hLamNonneg k
        (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ cPair (A.reduceFil P (F.fiber s)) (S.ζ P EsCore a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.reduceFil P (F.fiber s)) (S.ζ P EsCore a) ≤ δ / k + √(2 * μ / k) ∧
      radius (A.reduceFil P (F.fiber s)) ≤ k * r + δ := by
  have hu : ∀ v, dist (A.reduceFil P (F.E.z v))
      (S.ζ P (Function.update E α fun ω => E α ω + (N v : ZMod ((P : ℕ) ^ n)) * E γ ω) a) ≤ e := by
    intro v
    have h1 := resAux_25 ((P : ℕ) ^ n) Z E (p - π') α γ 1 (N v) hE hαγ
        (by rw [Int.cast_one]; exact isUnit_one)
    have h2 := resAux_22 ((P : ℕ) ^ n) _ (submAux_21 (F.g v) Z) _ (p - π') π' h1 (submCond_68 _ _ _ (F.off v))
    rw [sub_add_cancel] at h2
    have h3 := subgroupEquiv_26 (F.g v) _ h2
    simp only [Int.cast_one, one_mul] at h3
    rw [F.lab v]
    exact h3
  exact hCA (P : ℕ) (A.res P) n (S.ζ P) S.κ S.κ₁ S.lam α γ a k (S.hLamNonneg k (∑ x, (a x : ℝ))) e
    (√(4 * (k * ρ) * S.η)) E N s.1 s.2 (fun v => A.reduceFil P (F.E.z v)) (A.reduceFil P (F.fiber s))
    (S.lam3 P hP) (S.cbA P hP α γ a k hαγ hint hAddLePmin) hn hαγ hk hE.1 hinj hnd hu hred
/-- 改写后证明IsUnit。 -/
theorem isUnitZMod_2 (P : Nat.Primes) (n : ℕ) (b : ℤ) (h : ¬ ((P : ℕ) : ℤ) ∣ b) :
    IsUnit ((b : ℤ) : ZMod ((P : ℕ) ^ n)) := by
  have hp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
  have hc : IsCoprime (((P : ℕ) : ℤ) ^ n) b := (hp.coprime_iff_not_dvd.2 h).pow_left
  obtain ⟨u, v, huv⟩ := hc
  have h' := congrArg (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) huv
  push_cast at h'
  have h0 : ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [h0, mul_zero, zero_add] at h'
  exact ⟨⟨_, _, (mul_comm _ _).trans h', h'⟩, rfl⟩
/-- 改写后证明SubmCondCond_6。 -/
theorem arithFilter_6 : SubmCondCond_6 := by
  intro hV hW hR _ _ _ _ hCA injectiveAlgebraMap_26
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, resAux_22, -, -, resAux_25, hRes_10, -,
      submCond_68, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, -, hRes_9, -, hRes_7, -⟩ := hW
  obtain ⟨-, -, -, -, -, transferAux_6, -, -, -, transferAux_5, -, -, transferAux_7, -⟩ := hR
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ hLoc _ hrep hint hk hpmAux epAux_3 hT
  obtain ⟨hAddLePmin, hLogEqLogLeLog_2⟩ := hpmAux
  intro δ μ m'
  have h1 := transferAux_7 S Z (fun P E => S.ζ P E a) y e p m hrep (transferAux_5 S a).1 hLoc
  have h2 := injectiveAlgebraMap_26 F S s T epAux_3 hLogEqLogLeLog_2 hT
  obtain ⟨B, hB, hgood⟩ := hRes_9 S _ _ _ _ h1 h2
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP logHt8 E' hEImpl => ?_⟩, fun m'' hF hcard => ?_⟩
  · obtain ⟨subgroupEquiv_26, hnd, hinj, -, hred⟩ := hgood P hP logHt8
    obtain ⟨E, hE, rfl⟩ := hRes_10 _ Z E' (p - π') α γ s.2 s.1 hαγ
        (isUnitZMod_2 P n s.2 hnd) hEImpl
    have hc := sEval resAux_25 resAux_22 submCond_68 hCA F S s a e p P hP hn hαγ hk hAddLePmin hint subgroupEquiv_26 hnd hinj
        hred E hE
    dsimp only at hc
    show dist (A.reduceFil P ((k : ℝ≥0)⁻¹ • F.fiber s)) _ ≤ _
    rw [AGG.resE]
    exact hc.2.1
  · obtain ⟨P, hP, ⟨subgroupEquiv_26, hnd, hinj, -, hred⟩, E, hE⟩ :=
      hRes_7 S _ _ (hRes_9 S _ _ _ _ ⟨B, hB', hgood⟩ hF) hcard
    have hc := sEval resAux_25 resAux_22 submCond_68 hCA F S s a e p P hP hn hαγ hk hAddLePmin hint subgroupEquiv_26 hnd hinj
        hred E hE
    dsimp only at hc
    obtain ⟨c1, -, c3A⟩ := hc
    have submSpanAux_53 := (resAux_25 _ Z E (p - π') α γ s.2 s.1 hE hαγ (isUnitZMod_2 P n s.2 hnd)).1
    obtain ⟨EsCore, hUpdate_14⟩ : ∃ EsCore, EsCore = Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω := ⟨_, rfl⟩
    rw [← hUpdate_14] at submSpanAux_53 c1
    have hr : radius (S.ζ P E a) = valLtOne S a 0 := (transferAux_6 S P E a a hP hE.1).2.1
    have hrs := (transferAux_6 S P _ a a hP submSpanAux_53).2.1
    have spanUniv_33 := (S.lam3 P hP).mean _ a submSpanAux_53
    have hip := L2F.matE23 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.reduceFil P (F.fiber s))
        (S.ζ P EsCore a)
    rw [spanUniv_33, mul_zero, sub_zero] at hip
    have e2 : radius (A.reduceFil P (F.fiber s)).negShift = radius (F.fiber s).negShift := by
      rw [← ResGeo.Lift.res6, AGG.res3]
    rw [hr] at c1 c3A
    refine ⟨c1.trans ?_, (L2F.rBd2 (L := A.M.Sub Unit) A.mass _).trans ?_⟩
    · rw [← hip, ← e2, ← hrs]
      refine (le_abs_self _).trans ((matLeMul _ _).trans ?_)
      exact mul_le_mul_of_nonneg_left (L2F.rBd2 (L := (A.res P).M.Sub Unit) (A.res P).mass _)
          (valNN _)
    · rw [← AGG.res3 P (F.fiber s)]
      exact c3A
end Arithmetic.E.PminBigOperators.WinWt.SubmLocCond_3
end
end
