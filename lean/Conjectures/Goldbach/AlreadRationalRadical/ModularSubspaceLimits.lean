import Conjectures.Goldbach.AlreadRationalRadical.ModularFiltrationPairings
import Conjectures.Goldbach.AlreadRationalRadical.TensorPowerGrowth

/-! 用有限域子空间上的滤过构造近似，通过有限平均控制距离误差。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M66744 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
variable {p:ℕ} [Fact p.Prime] {j d:ℕ} {g g':stabPow p j} {s s':Finset ℕ} {BsA finrankZModSubmodule:Submodule (ZMod p) (FpSpace p)}
namespace SuppIsDns
/-- 素幂滤过中有2≤p^(j+1) -/
theorem logLeLog (p j:ℕ) [hp:Fact p.Prime]:2 ≤ p^(j+1) :=
  hp.out.two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
/-- 选取满足条件的idlInc -/
def idlInc:stabPow p j →* stabGL (ZMod p) := (sgE (p := p) (n := j)).choose
/-- 核对idlInc与reduceP相等 -/
theorem idealEqMod (g:stabPow p j) (a:VecPow p j):(idlInc g).1 (reduceP a) = reduceP (g.1 a) :=
  (sgE (p := p) (n := j)).choose_spec.2.1 g a
/-- 选取g满足stabGL.ActsBelow -/
theorem exliftA {h:stabGL (ZMod p)} (hh:stabGL.ActsBelow h d): ∃ g:stabPow p j, idlInc g = h ∧ stabGL.ActsBelow g d :=
  (sgE (p := p) (n := j)).choose_spec.2.2 h d hh
/-- 将digitAt值化为n -/
theorem zMod26 (n:ℕ):digitAt p 0 (n:ZMod (p^(j+1))) = n := by
  rw [digitAt, pow_zero, Nat.div_one, ZMod.val_natCast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 ((Nat.mod_modEq _ _).of_dvd (dvd_pow_self p j.succ_ne_zero))
/-- 将digitAt值化为x -/
theorem zModEqX4 (x:ZMod p):digitAt p 0 (x.val:ZMod (p^(j+1))) = x := by
  rw [zMod26, ZMod.natCast_zmod_val]
/-- 推出reduceP a l=digitAt p 0 (a l) -/
theorem zMod104 (a:VecPow p j) (l:ℕ):reduceP a l = digitAt p 0 (a l) := rfl
/-- 改写求reduceP的值 -/
theorem zEqFinsupp (l:ℕ):reduceP (bVec l:VecPow p j) = Finsupp.single l 1 := by
  rw [reduceP, Finsupp.mapRange_single, ← Nat.cast_one (R := ZMod (p^(j+1))), zMod26, Nat.cast_one]
/-- 逐点证reduceP保持加法 -/
theorem zMod4 (a b:VecPow p j):reduceP (a+b) = reduceP a+reduceP b := Finsupp.ext fun _ => zMod5 _ _
/-- 证明reduceP与数乘相容 -/
theorem zMod11 (c:ZMod (p^(j+1))) (a:VecPow p j):reduceP (c • a) = digitAt p 0 c • reduceP a :=
  Finsupp.ext fun _ => zMod6 _ _
/-- 逐点证reduceP为满射 -/
theorem surjMod3:Function.Surjective (reduceP:VecPow p j → FpSpace p) := fun v =>
  ⟨v.mapRange (fun x => (x.val:ZMod (p^(j+1)))) (by simp), Finsupp.ext fun l => zModEqX4 (v l)⟩
/-- 推出reduceP a∈eval2 (ZMod p) s -/
theorem zModEval {a:VecPow p j} (h:a.support ⊆ s):reduceP a ∈ eval2 (ZMod p) s :=
  evalIffValBd.2 (Finsupp.support_mapRange.trans h)
/-- 改写证核对idlInc与reduceP相等 -/
theorem idealEqMod2 (g:stabPow p j) (l:ℕ):(idlInc g).1 (Finsupp.single l 1) = reduceP (column g l) := by
  rw [← idealEqMod, zEqFinsupp]
/-- 化简得reduceP (column g l)≠0 -/
theorem zNeZero (g:stabPow p j) (l:ℕ):reduceP (column g l) ≠ 0 := by
  rw [← idealEqMod2]
  simp
/-- 推出stabGL.ActsBelow (idlInc g) d -/
theorem sgSA11 (hg:stabGL.ActsBelow g d):stabGL.ActsBelow (idlInc g) d :=
  ⟨fun l hl => by rw [idealEqMod2, column, hg.1 l hl, zEqFinsupp],
    fun l hl => by rw [idealEqMod2]; exact evalIffValBd.1 (zModEval (hg.2 l hl))⟩
/-- 比较coordSp在d和d'处 -/
theorem finsuppMonoLe {d d':ℕ} (h:d ≤ d'):coordSp p d ≤ coordSp p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))
/-- 用ActsBelow刻画IsAdaptedBasis -/
theorem sgIff3:IsAdaptedBasis g s d BsA ↔
    stabGL.ActsBelow g d ∧ s ⊆ Finset.range d ∧ BsA = (eval2 (ZMod p) s).map (idlInc g).1.toLinearMap := by
  simp only [IsAdaptedBasis, evalEqSpan, Submodule.map_span, Set.image_image, LinearEquiv.coe_coe, idealEqMod2]
/-- 构造IsAdaptedBasis所需见证 -/
theorem range15 (hg:stabGL.ActsBelow g d):IsAdaptedBasis g (Finset.range d) d (coordSp p d) :=
  sgIff3.2 ⟨hg, subset_rfl, (eval31 (sgSA11 hg)).symm⟩
/-- 化简得IsAdaptedBasis g ∅ d⊥ -/
theorem emptySg (hg:stabGL.ActsBelow g d):IsAdaptedBasis g ∅ d ⊥ := ⟨hg, Finset.empty_subset _, by simp⟩
/-- 构造IsAdaptedBasis所需见证 -/
theorem smSpan3 (hg:stabGL.ActsBelow g d) {i:ℕ} (hi:i < d) :
    IsAdaptedBasis g {i} d (Submodule.span (ZMod p) {reduceP (column g i)}) := ⟨hg, by simpa using hi, by simp⟩
end SuppIsDns
open SuppIsDns
namespace IsAdaptedBasis
/-- 将finrank值化为s.card -/
theorem rkEqCard2 (h:IsAdaptedBasis g s d BsA):Module.finrank (ZMod p) BsA = s.card := by
  rw [(sgIff3.1 h).2.2, LinearEquiv.finrank_map_eq, rkEqCard]
/-- 推出IsAdaptedBasis g s d' BsA -/
theorem mono (h:IsAdaptedBasis g s d BsA) {d':ℕ} (hd:d ≤ d'):IsAdaptedBasis g s d' BsA :=
  ⟨sa33 h.1 hd, h.2.1.trans (Finset.range_mono hd), h.2.2⟩
/-- 改写传递IsAdaptedBasis条件 -/
theorem smEqTop (h:IsAdaptedBasis g s d BsA) (h':IsAdaptedBasis g s' d finrankZModSubmodule):IsAdaptedBasis g (s ∪ s') d (BsA ⊔ finrankZModSubmodule) := by
  refine sgIff3.2 ⟨h.1, Finset.union_subset h.2.1 h'.2.1, ?_⟩
  rw [(sgIff3.1 h).2.2, (sgIff3.1 h').2.2, ← Submodule.map_sup, ← Finsupp.supported_union,
    ← Finset.coe_union]
/-- 改写传递IsAdaptedBasis条件 -/
theorem degLeN (h:IsAdaptedBasis g s d BsA) (h':IsAdaptedBasis g s' d finrankZModSubmodule):IsAdaptedBasis g (s ∩ s') d (BsA ⊓ finrankZModSubmodule) := by
  refine sgIff3.2 ⟨h.1, Finset.inter_subset_left.trans h.2.1, ?_⟩
  rw [(sgIff3.1 h).2.2, (sgIff3.1 h').2.2, ← Submodule.map_inf _ (SuppIsDns.idlInc g).1.injective,
    ← Finsupp.supported_inter, ← Finset.coe_inter]
/-- 用exists_congr推出IsAdaptedBasis -/
theorem move (h:IsAdaptedBasis g s d BsA) (hg:stabGL.ActsBelow g' d) (e: ∀ a, reduceP a ∈ BsA ↔ reduceP (g'.1 a) ∈ finrankZModSubmodule) :
    IsAdaptedBasis (g'*g) s d finrankZModSubmodule := by
  refine sgIff3.2 ⟨sa30 hg h.1, h.2.1, Submodule.ext fun v => ?_⟩
  obtain ⟨a, rfl⟩ := surjMod3 (j := j) v
  obtain ⟨a, rfl⟩ := g'.1.surjective a
  rw [← e, (sgIff3.1 h).2.2, ← idealEqMod, map_mul]
  exact exists_congr fun x => and_congr_right fun _ => (SuppIsDns.idlInc g').1.injective.eq_iff.symm
end IsAdaptedBasis
/-- 选取g满足IsAdaptedBasis -/
theorem exSgMod {BsA finrankZModSubmodule:Submodule (ZMod p) (FpSpace p)} {d:ℕ} (h:BsA ≤ coordSp p d) (h':finrankZModSubmodule ≤ coordSp p d) :
    ∃ (g:stabPow p j) (s s':Finset ℕ), IsAdaptedBasis g s d BsA ∧ IsAdaptedBasis g s' d finrankZModSubmodule ∧ IsAdaptedBasis g (s ∪ s') d (BsA ⊔ finrankZModSubmodule) ∧
      IsAdaptedBasis g (s ∩ s') d (BsA ⊓ finrankZModSubmodule) := by
  obtain ⟨k, s, s', hk, hs, hs', e, e'⟩ := saEqEval h h'
  obtain ⟨g, rfl, hg⟩ := exliftA (j := j) hk
  have a := sgIff3.2 ⟨hg, hs, e⟩
  have a' := sgIff3.2 ⟨hg, hs', e'⟩
  exact ⟨g, s, s', a, a', a.smEqTop a', a.degLeN a'⟩
/-- 选取g满足IsAdaptedBasis -/
theorem span27 {BsA:Submodule (ZMod p) (FpSpace p)} {d:ℕ} (h:BsA ≤ coordSp p d) :
    ∃ (g:stabPow p j) (s:Finset ℕ), IsAdaptedBasis g s d BsA :=
  let ⟨g, s, _, a, _⟩ := exSgMod (j := j) h h
  ⟨g, s, a⟩
namespace SuppIsDns
/-- 选取g满足IsAdaptedBasis -/
theorem rkEqA2 (h:BsA ≤ coordSp p d) {a:VecPow p j} (ha:reduceP a ≠ 0) (sumBound:a.support ⊆ Finset.range d) :
    ∃ (g:stabPow p j) (s:Finset ℕ) (i:ℕ), IsAdaptedBasis g s d BsA ∧ i < d ∧ column g i = a := by
  obtain ⟨g, s, s', hs, hs', -⟩ := exSgMod (j := j) (finrankZModSubmodule := Submodule.span (ZMod p) {reduceP a}) h
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 (zModEval sumBound)))
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (hs'.rkEqCard2.symm.trans (finrank_span_singleton ha))
  have hi:i < d := by simpa using hs'.2.1
  have line:Submodule.span (ZMod p) {reduceP a} = Submodule.span (ZMod p) {reduceP (column g i)} := by simpa using hs'.2.2
  obtain ⟨v, rfl⟩ := g.1.surjective a
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (line.le (Submodule.mem_span_singleton_self _))
  have hvAux:reduceP v = c • Finsupp.single i 1 := (idlInc g).1.injective (by rw [idealEqMod, map_smul, idealEqMod2, hc])
  have unit:IsUnit (1+Finsupp.lapply (R := ZMod (p^(j+1))) i (v-bVec i)) := by
    have:digitAt p 0 (v i) = c := by simpa [zMod104] using congrArg (· i) hvAux
    rw [isUnitIffMod]
    simpa [this] using fun e => ha (by rw [← hc, e, zero_smul])
  have fin: ∀ l, d ≤ l → Finsupp.lapply (R := ZMod (p^(j+1))) i (bVec l:VecPow p j) = 0 := fun l hl =>
    Finsupp.single_eq_of_ne (by omega)
  let k := linDilatransvection _ _ unit (eventually_atTop.2 ⟨d, fin⟩)
  have hk:stabGL.ActsBelow k d := sa42 _ _ fin
    (sub_mem (aMemEval2 hs.1 (evalIffValBd.2 sumBound)) (singleEval (Finset.mem_range.2 hi)))
  have self:column (g*k) i = g.1 v := congrArg g.1 (by simp [k, add81])
  have other: ∀ l ≠ i, column (g*k) l = column g l := fun l hl => congrArg g.1 (by
    simp [k, add81, Finsupp.single_eq_of_ne hl.symm])
  refine ⟨g*k, s, i, ⟨sa30 hs.1 hk, hs.2.1, ?_⟩, hi, self⟩
  rw [hs.2.2, Submodule.span_eq_iSup_of_singleton_spans, Submodule.span_eq_iSup_of_singleton_spans,
    iSup_image, iSup_image]
  refine iSup_congr fun l => iSup_congr fun _ => ?_
  rcases eq_or_ne l i with rfl | hl
  · rw [self, line]
  · rw [other l hl]
/-- 选取置换满足IsUnit -/
theorem isUnitEqFinsupp (h:IsAdaptedBasis g s d BsA) (h':IsAdaptedBasis g' s' d BsA) :
    ∃ (π:Equiv.Perm (Fin d)) (M:Matrix (Fin d) (Fin d) (ZMod (p^(j+1)))), IsUnit M ∧
      (∀ α:Fin d, (π α:ℕ) ∈ s' ↔ (α:ℕ) ∈ s) ∧ (∀ α β:Fin d, (α:ℕ) ∈ s → (β:ℕ) ∉ s → digitAt p 0 (M α β) = 0) ∧
      ∀ α, column g' (π α) = ∑ β, M α β • column g β := by
  have card: ∀ t ⊆ Finset.range d, Fintype.card {α:Fin d // (α:ℕ) ∈ t} = t.card := fun t ht => by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun α => ⟨α.1, α.2⟩, fun l => ⟨⟨l, Finset.mem_range.1 (ht l.2)⟩, l.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let e:{α:Fin d // (α:ℕ) ∈ s} ≃ {α:Fin d // (α:ℕ) ∈ s'} := Fintype.equivOfCardEq (by
    rw [card s h.2.1, card s' h'.2.1, ← h.rkEqCard2, ← h'.rkEqCard2])
  have hk := sa30 (sa39 h.1) h'.1
  have back: ∀ a, g.1 ((g⁻¹*g').1 a) = g'.1 a := fun a => g.1.apply_symm_apply _
  refine ⟨e.extendSubtype, _, isUnitGtSingle hk e.extendSubtype,
    fun α => ⟨not_imp_not.1 (e.extendSubtype_not_mem α), e.extendSubtype_mem α⟩, fun α β hα hβ => ?_, fun α => ?_⟩
  · have mem:reduceP (column g' (e.extendSubtype α)) ∈ BsA :=
      h'.2.2.ge (Submodule.subset_span ⟨_, e.extendSubtype_mem α hα, rfl⟩)
    obtain ⟨x, hx, ex⟩ := (sgIff3.1 h).2.2.le mem
    rw [column, ← back, ← idealEqMod] at ex
    rw [(idlInc g).1.injective ex] at hx
    exact Finsupp.notMem_support_iff.1 fun hm => hβ (evalIffValBd.1 hx hm)
  · rw [column, ← back, aEqSingle (aevalIdMem hk (singleEval (Finset.mem_range.2 (e.extendSubtype α).2))), map_sum]
    simp only [map_smul, Matrix.of_apply]
/-- 选取g满足IsAdaptedBasis -/
theorem exSgFinsupp {φ:FpDual p} (hφ:NZFS p φ): ∃ (g:stabPow p j) (i:ℕ) (t:Finset ℕ), i ∈ t ∧
    (∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0) ∧ (∀ l ∉ t, column g l = bVec l) ∧ column g i = bVec i ∧
    (∀ l, (column g l).support ⊆ {l, i}) ∧
    ∀ d, t ⊆ Finset.range d → IsAdaptedBasis g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ coordSp p d) := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  obtain ⟨t, ht⟩: ∃ t:Finset ℕ, ∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0 :=
    ⟨(Finset.range d₀).filter fun l => φ (Finsupp.single l 1) ≠ 0, fun l => by
      simpa using fun h => lt_of_not_ge fun hl => h (hd₀ l hl)⟩
  obtain ⟨i, hi⟩: ∃ i, φ (Finsupp.single i 1) ≠ 0 := by
    by_contra! h
    exact hφ.1 (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h l))
  let c:ℕ → ZMod p := fun l => if l = i then 0 else -(φ (Finsupp.single l 1)/φ (Finsupp.single i 1))
  let ψ := Finsupp.linearCombination (ZMod (p^(j+1))) fun l => ((c l).val:ZMod (p^(j+1)))
  have hψ: ∀ l, ψ (bVec l) = (c l).val := fun l => by simp [ψ]
  have zero: ∀ l ∉ t, ψ (bVec l) = 0 := fun l hl => by simp [hψ, c, not_not.1 (mt (ht l).2 hl)]
  have self:ψ (bVec i) = 0 := by simp [hψ, c]
  have signE: ∀ d, t ⊆ Finset.range d → ∀ l, d ≤ l → ψ (bVec l) = 0 := fun d hd l hl =>
    zero l fun h => (Finset.mem_range.1 (hd h)).not_ge hl
  let g := linDilatransvection ψ (bVec i) (by simp [self]) (eventually_atTop.2 ⟨_, signE _ t.subset_range_sup_succ⟩)
  have hg: ∀ l, column g l = bVec l+ψ (bVec l) • bVec i := fun l => add81 _ _ _
  have gi:column g i = bVec i := by rw [hg, self, zero_smul, add_zero]
  refine ⟨g, i, t, (ht i).2 hi, ht, fun l hl => by rw [hg, zero l hl, zero_smul, add_zero], gi, fun l => ?_,
    fun d hd => ?_⟩
  · rw [hg]
    exact evalIffValBd.1 (add_mem (singleEval (by simp)) (Submodule.smul_mem _ _ (singleEval (by simp))))
  have hinAux:stabGL.ActsBelow g d := sa42 _ _ (signE d hd) (singleEval (hd ((ht i).2 hi)))
  have val: ∀ x, φ ((idlInc g).1 x) = x i*φ (Finsupp.single i 1) := fun x => by
    refine LinearMap.congr_fun (f := φ ∘ₗ (idlInc g).1.toLinearMap)
      (g := (Finsupp.lapply i).smulRight (φ (Finsupp.single i 1))) (Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_) x
    change φ ((idlInc g).1 (Finsupp.single l 1)) = Finsupp.single l (1:ZMod p) i • φ (Finsupp.single i 1)
    rw [idealEqMod2, hg, zMod4, zMod11, zEqFinsupp, zEqFinsupp, hψ, zModEqX4, map_add, map_smul]
    rcases eq_or_ne l i with rfl | hl
    · simp [c]
    · simp [c, hl, hi, Finsupp.single_eq_of_ne hl.symm]
  refine sgIff3.2 ⟨hinAux, Finset.erase_subset _ _, Submodule.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := (idlInc g).1.surjective y
  rw [Submodule.mem_inf, LinearMap.mem_ker, val, mul_eq_zero_iff_right hi]
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨x, evalIffValBd.2 (Finset.subset_erase.2 ⟨evalIffValBd.1 (aMemEval2 (sgSA11 hinAux) h₂), ?_⟩), rfl⟩,
    fun ⟨x', hx', e⟩ => ?_⟩
  · exact Finsupp.notMem_support_iff.2 h₁
  · obtain rfl:x' = x := (idlInc g).1.injective e
    have := Finset.subset_erase.1 (evalIffValBd.1 hx')
    exact ⟨Finsupp.notMem_support_iff.1 this.2, aevalIdMem (sgSA11 hinAux) (evalIffValBd.2 this.1)⟩
end SuppIsDns
end APF.ResGeo
end
end

/- P.M50433 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
namespace SuppIsDns
/-- 按条件分段定义mvPEqEval -/
def mvPEqEval (G:PPF W j) (c:Prop) [Decidable c]:PPF W (j+1) := fun L => if c then lowExt G L else G.up (j+1) L
/-- 按定义，把adaptedSum化为boxSum -/
theorem span24 (G:PPF W j) (g:stabPow p j) (s:Finset ℕ) (d:ℕ) :
    adaptedSum G g s d = boxSum (Finset.range d) fun l => mvPEqEval G (l ∈ s) (evenFm (column g l)) := rfl
/-- 逐点得mvPEqEval G c=lowExt G -/
theorem iteEqLeftEqRightEq (G:PPF W j) {c:Prop} [Decidable c] (hc:c):mvPEqEval G c = lowExt G := funext fun _ => ite_eq_left hc
/-- 逐点得mvPEqEval G c=G.up (j+1) -/
theorem add53 (G:PPF W j) {c:Prop} [Decidable c] (hc: ¬c):mvPEqEval G c = G.up (j+1) :=
  funext fun _ => ite_eq_right hc
/-- 推出LocU (evenFm (column g l)) -/
theorem smRk3 (g:stabPow p j) (l:ℕ):LocU (evenFm (column g l)) := smZMod15 (zNeZero g l)
/-- 验证素幂滤过的MutuallyIndep -/
theorem liZMod (g:stabPow p j) (s:Finset ℕ):MutuallyIndep fun i:s => evenFm (column g i) :=
  (iffIndep.1 (smModGt g (Function.Embedding.subtype (· ∈ s)))).2
/-- 验证素幂滤过的MutuallyIndep -/
theorem univGt3 {σ Γ:Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E:σ → MSS → Γ}
    (hE:LocU fun ω α => E α ω):MutuallyIndep fun i:(Finset.univ:Finset σ) => E i :=
  (iffIndep.1 (hE.comp (uniqueSymmApply (Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
    (Equiv.refl Γ))))).2
/-- 化简得LocU (pairV (E a) (E b)) -/
theorem coordGt2 {σ Γ:Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] [AddCommGroup Γ] {E:σ → MSS → Γ}
    (hE:LocU fun ω α => E α ω) {a b:σ} (hab:a ≠ b):LocU (pairV (E a) (E b)) :=
  hE.comp (cardEqSubtype ((Pi.evalAddMonoidHom (fun _ => Γ) a).prod (Pi.evalAddMonoidHom (fun _ => Γ) b))
    fun x => ⟨Function.update (fun _ => x.2) a x.1, by simp [hab.symm]⟩)
/-- 逐点传递LocU条件 -/
theorem updateGt2 {σ Γ:Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E:σ → MSS → Γ}
    (hE:LocU fun ω α => E α ω) (a:σ) (φ:(σ → Γ) → Γ)
    (hφ: ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    LocU fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  have inj:Function.Injective fun v:σ → Γ => Function.update v a (φ v) := fun v w e => by
    have off: ∀ i ≠ a, v i = w i := fun i hi => by simpa [hi] using congrFun e i
    funext i
    rcases eq_or_ne i a with rfl | hi
    exacts [hφ v w off (by simpa using congrFun e i), off i hi]
  convert hE.comp (uniqueSymmApply (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj))) using 3 with ω α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]
/-- 逐点，把和式化为degNeEval -/
theorem fromBlocks3 {q:ℕ} (ι:ℕ ↪ ℕ) {σ:Type} [Fintype σ] (c:σ → ZMod q) (a:σ → ℕ →₀ ZMod q) :
    linearForm q ι (∑ β, c β • a β) = degNeEval c fun β => linearForm q ι (a β) := by
  classical
  funext ω
  rw [degNeEval]
  induction (Finset.univ:Finset σ) using Finset.induction_on with
  | empty => simp [linearForm]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, fmEqSym, mulEqMvP, ← ih]
/-- 核对degNeEval与update相等 -/
theorem updateEqUpdate {R σ:Type} [CommRing R] [Fintype σ] [DecidableEq σ] (M:Matrix σ σ R) (E:σ → MSS → R)
    (a:σ) (r:σ → R) :
    (fun α => degNeEval (M.updateRow a r α) E) = Function.update (fun α => degNeEval (M α) E) a (degNeEval r E) := by
  funext α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]
variable [W.IsDense] {D:DigMod W} {η l:ℝ} (h:WinOK p η l) {G:PPF W j} (hG:IsGoodRule D η l j G)
  {c c':Prop} [Decidable c] [Decidable c'] {L L':MSS → ZMod (p^(j+1))}
include h hG
/-- 分类得CtrEqv (mvPEqEval G c) -/
theorem exactsAdd:CtrEqv (mvPEqEval G c) := by
  by_cases hc:c
  exacts [iteEqLeftEqRightEq G hc ▸ hG.eqvInd, add53 G hc ▸ (hG.matGtBase h j.le_succ).1]
/-- 分类，比较mvPEqEval第3个输入 -/
theorem valEqOne23 (β:(ZMod (p^(j+1)))ˣ) (hL:LocU L):mvPEqEval G c (fun ω => β*L ω) = mvPEqEval G c L := by
  by_cases hc:c
  exacts [iteEqLeftEqRightEq G hc ▸ hG.valEqOne28 h β hL, add53 G hc ▸ (hG.matGtBase h j.le_succ).2.2.2.1 β L hL]
/-- 用eqvEqv2推出Le -/
theorem iioLePow (hc:c → c'):Le (mvPEqEval G c) (mvPEqEval G c') := by
  by_cases h₁:c
  · rw [iteEqLeftEqRightEq G h₁, iteEqLeftEqRightEq G (hc h₁)]
    exact hG.eqvEqv2 h
  by_cases h₂:c'
  · rw [add53 G h₁, iteEqLeftEqRightEq G h₂]
    exact hG.le_lowDigitExtension
  · rw [add53 G h₁, add53 G h₂]
    exact (hG.matGtBase h j.le_succ).2.1
/-- 分类得Le (mvPEqEval G c) (entF W) -/
theorem exactsAdd2:Le (mvPEqEval G c) (entF W) := by
  by_cases hc:c
  exacts [iteEqLeftEqRightEq G hc ▸ hG.eqvEqv h, add53 G hc ▸ (hG.matGtBase h j.le_succ).2.2.1]
/-- 核对mvPEqEval对box的影响 -/
theorem add287 (hL:LocU (pairV L L')) :
    (APF.RMA.box (mvPEqEval G c (fun ω => L ω+p*L' ω)) (mvPEqEval G c' L')) = (APF.RMA.box (mvPEqEval G c L) (mvPEqEval G c' L')) := by
  by_cases hc:c → c'
  · simpa only [nsmul_eq_mul] using (iioLePow h hG hc).valLeSz (exactsAdd h hG).eqv (exactsAdd h hG).eqv p hL
  · rw [iteEqLeftEqRightEq G (Classical.not_imp.1 hc).1, add53 G (Classical.not_imp.1 hc).2]
    exact hG.add44 hL
/-- 构造IsPolar所需见证 -/
theorem elimRange (hL:LocU L):IsPolar (mvPEqEval G c L) ∧ StabFix L (mvPEqEval G c L) := ⟨(exactsAdd h hG).isCentered L hL, (exactsAdd h hG).eqv.evalEqU hL⟩
/-- 由同余性传递LocU条件 -/
theorem span85 {σ:Type} [Fintype σ] [DecidableEq σ] (s:Finset σ) {E:σ → MSS → ZMod (p^(j+1))}
    (hE:LocU fun ω α => E α ω) {a b:σ} (hab:a ≠ b) (m:ZMod (p^(j+1)))
    (e:(APF.RMA.box (mvPEqEval G (a ∈ s) (fun ω => E a ω+m*E b ω)) (mvPEqEval G (b ∈ s) (E b))) = (APF.RMA.box (mvPEqEval G (a ∈ s) (E a)) (mvPEqEval G (b ∈ s) (E b))))
    {E':σ → MSS → ZMod (p^(j+1))} (hEImpl:E' = Function.update E a fun ω => E a ω+m*E b ω) :
    LocU (fun ω α => E' α ω) ∧
      boxSum Finset.univ (fun α => mvPEqEval G (α ∈ s) (E' α)) = boxSum Finset.univ fun α => mvPEqEval G (α ∈ s) (E α) := by
  have u:LocU fun ω α => E' α ω :=
    hEImpl ▸ updateGt2 hE a (fun v => v a+m*v b) fun v w off e => by simpa [off b hab.symm] using e
  have flat: ∀ {E:σ → MSS → ZMod (p^(j+1))}, LocU (fun ω α => E α ω) →
      FixH Finset.univ fun α => mvPEqEval G (α ∈ s) (E α) := fun hE =>
    flatMem (univGt3 hE) fun α _ => elimRange h hG ((iffIndep.1 hE).1 α)
  refine ⟨u, ?_⟩
  rw [(flat u).span39 (Finset.mem_univ a) (Finset.mem_univ b) hab,
    (flat hE).span39 (Finset.mem_univ a) (Finset.mem_univ b) hab, hEImpl, Function.update_self,
    Function.update_of_ne hab.symm, e]
  refine congrArg _ (spanE fun α hα => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hα))]
/-- 逐点核对boxSum的等式 -/
theorem span98 {σ:Type} [Fintype σ] [DecidableEq σ] (s:Finset σ) {E:σ → MSS → ZMod (p^(j+1))}
    (hE:LocU fun ω α => E α ω) {M:Matrix σ σ (ZMod (p^(j+1)))} (hM:IsUnit M)
    (hs: ∀ a ∈ s, ∀ b ∉ s, digitAt p 0 (M a b) = 0) :
    boxSum Finset.univ (fun α => mvPEqEval G (α ∈ s) (degNeEval (M α) E)) = boxSum Finset.univ fun α => mvPEqEval G (α ∈ s) (E α) := by
  refine (zIsUnit s (fun M => LocU (fun ω α => degNeEval (M α) E ω) ∧
    boxSum Finset.univ (fun α => mvPEqEval G (α ∈ s) (degNeEval (M α) E)) = boxSum Finset.univ fun α => mvPEqEval G (α ∈ s) (E α))
    ?_ ?_ ?_ ?_ M hM hs).2
  · have one: ∀ α, degNeEval ((1:Matrix σ σ (ZMod (p^(j+1)))) α) E = E α := fun α => by
      funext ω
      simp [degNeEval, Matrix.one_apply]
    simpa only [one] using ⟨hE, trivial⟩
  · rintro M a β ⟨u, e⟩
    have row:degNeEval ((β:ZMod (p^(j+1))) • M a) E = fun ω => β*degNeEval (M a) E ω := by
      funext ω
      simp [degNeEval, Finset.mul_sum, mul_assoc]
    have valuationEqOne_6 := updateEqUpdate M E a ((β:ZMod (p^(j+1))) • M a)
    rw [row] at valuationEqOne_6
    refine ⟨?_, Eq.trans (spanE fun α _ => ?_) e⟩
    · simpa only [← valuationEqOne_6] using updateGt2 u a (fun v => β*v a) fun v w _ e => by simpa using e
    · rw [congrFun valuationEqOne_6 α]
      rcases eq_or_ne α a with rfl | hα
      · rw [Function.update_self, valEqOne23 h hG β ((iffIndep.1 u).1 α)]
      · rw [Function.update_of_ne hα]
  · rintro M a b hab hs ⟨u, e⟩
    have := span85 h hG s u hab 1 (by simpa only [one_mul] using iioLePow h hG (by tauto) _ _ (coordGt2 u hab))
      ((updateEqUpdate M E a (M a+M b)).trans (congrArg _ (by
        funext ω
        simp [degNeEval, add_mul, Finset.sum_add_distrib])))
    exact ⟨this.1, this.2.trans e⟩
  · rintro M a b hab ⟨u, e⟩
    have := span85 h hG s u hab p (add287 h hG (coordGt2 u hab))
      ((updateEqUpdate M E a (M a+(p:ZMod (p^(j+1))) • M b)).trans (congrArg _ (by
        funext ω
        simp [degNeEval, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])))
    exact ⟨this.1, this.2.trans e⟩
/-- 验证素幂滤过的FixH -/
theorem smModGt2 (g:stabPow p j) (s:Finset ℕ) (c:ℕ → Prop) [DecidablePred c] :
    FixH s fun l => mvPEqEval G (c l) (evenFm (column g l)) :=
  flatMem (Z := fun l => evenFm (column g l)) (liZMod g s) fun l _ => elimRange h hG (smRk3 g l)
/-- 把adaptedSum化为boxSum -/
theorem span84 (g:stabPow p j) (s:Finset ℕ) {d:ℕ} (π:Equiv.Perm (Fin d)) :
    adaptedSum G g s d = boxSum Finset.univ fun α:Fin d => mvPEqEval G ((π α:ℕ) ∈ s) (evenFm (column g (π α))) := by
  have e:Finset.univ.map (π.toEmbedding.trans Fin.valEmbedding) = Finset.range d := by
    rw [← Finset.map_map, Finset.map_univ_equiv, Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
  rw [span24, ← e]
  exact FixH.map _ (smModGt2 h hG g _ _)
/-- 化简核对adaptedSum的等式 -/
theorem rowHaEq {g g':stabPow p j} {s s':Finset ℕ} {d:ℕ} {BsA:Submodule (ZMod p) (FpSpace p)}
    (ha:IsAdaptedBasis g s d BsA) (ha':IsAdaptedBasis g' s' d BsA):adaptedSum G g' s' d = adaptedSum G g s d := by
  obtain ⟨π, M, hM, hπ, hs, row⟩ := isUnitEqFinsupp ha ha'
  have := span98 h hG (Finset.univ.filter fun α:Fin d => (α:ℕ) ∈ s) (smModGt g Fin.valEmbedding) hM
    fun a ha b hb => hs a b (by simpa using ha) (by simpa using hb)
  rw [span84 h hG g' s' π, span84 h hG g s 1]
  refine (spanE fun α _ => ?_).trans (this.trans (spanE fun α _ => ?_))
  · simp only [mvPEqEval, hπ, row, evenFm, fromBlocks3, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  · exact if_congr (by simp) rfl rfl
end SuppIsDns
open SuppIsDns
variable [W.IsDense] {D:DigMod W} {η l:ℝ} (h:WinOK p η l) {G:PPF W j} (hG:IsGoodRule D η l j G)
  {BsA finrankZModSubmodule:Submodule (ZMod p) (FpSpace p)} {d:ℕ}
include h hG
/-- 把spFil化为adaptedSum -/
theorem onePtE3 {g:stabPow p j} {s} (ha:IsAdaptedBasis g s d BsA):spFil G BsA d = adaptedSum G g s d := by
  have ex: ∃ valLtIsAlg:stabPow p j × Finset ℕ, IsAdaptedBasis valLtIsAlg.1 valLtIsAlg.2 d BsA := ⟨(g, s), ha⟩
  rw [spFil, dite_eq_left ex]
  exact rowHaEq h hG ha ex.choose_spec
end APF.ResGeo
end
end

/- P.M36749 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
namespace SuppIsDns
/-- 将coordIdx q (ι l)代入s.image -/
abbrev imInj (q:ℕ) (ι:ℕ ↪ ℕ) (s:Finset ℕ):Finset MAI := s.image fun l => coordIdx q (ι l)
/-- 由同余性证函数为单射 -/
theorem injGt2 (q:ℕ) (ι:ℕ ↪ ℕ):Function.Injective fun l => coordIdx q (ι l) :=
  fun _ _ e => ι.injective (congrArg Prod.snd e)
/-- 验证disjointInj -/
theorem disjointInj {q:ℕ} {ι:ℕ ↪ ℕ} {s t:Finset ℕ} (h:Disjoint s t):Disjoint (imInj q ι s) (imInj q ι t) :=
  (Finset.disjoint_image (injGt2 q ι)).2 h
/-- 逐项验证DependsOn -/
theorem dependsInj {q:ℕ} (ι:ℕ ↪ ℕ) {a:ℕ →₀ ZMod q} {s:Finset ℕ} (h:a.support ⊆ s) :
    DependsOn (linearForm q ι a) (imInj q ι s:Set MAI) := fun ω ω' e =>
  Finsupp.sum_congr fun l hl => by
    rw [coordVar, coordVar, e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl)))]
/-- 推出DetBy Z (smSz I) -/
theorem smSz2 {Γ:Type} {Z:MSS → Γ} {I:Finset MAI} (h:DependsOn Z (I:Set MAI)):DetBy Z (smSz I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩
/-- 逐点验证DependsOn -/
theorem dependsSz (I:Finset MAI):DependsOn (smSz I) (I:Set MAI) := fun _ _ e => funext fun n => e n n.2
/-- 按定义，把top化为entF -/
theorem topEqSz2 (I:Finset MAI):(InrD.cardLeMul I).top W = entF W (smSz I) := rfl
/-- 把exAlgClos化为negFil W I -/
theorem oneSrEq (I:Finset MAI):(InrD.cardLeMul I).exAlgClos W = negFil W I := one_smul _ _
/-- 用RenamingDisjoint刻画sr3 -/
theorem srIff3 {I:Finset MAI} {y:W.M.F}:(InrD.cardLeMul I).sr3 y ↔ RenamingDisjoint I y := by
  rw [InrD.sr3, InrD.cardLeMul, inv_one, one_smul]
/-- 改写证γ对数乘的封闭性 -/
theorem smSz7 {γ:MixRen} {I:Finset MAI} (h:Renaming γ.1 I) :
    γ • entF W (smSz I) = entF W (smSz I) ∧ γ • negFil W I = negFil W I := by
  refine ⟨?_, (InrD.subBackEq (B := ⟨γ, I⟩) (B' := .cardLeMul I) h.valBdE.2).trans (oneSrEq I)⟩
  rw [← InrD.topEqSz ⟨γ, I⟩, InrD.top, InrD.exHt, h.valBdE.1]
  rfl
/-- 将数乘写作x值 -/
theorem matMod21 {x:PPF W (j+1)} (hx:Eqv x) (ι:ℕ ↪ ℕ) (g:stabPow p j) {a:VecPow p j} (ha:LocU (linearForm _ ι a)) :
    stabRenaming _ ι g • x (linearForm _ ι a) = x (linearForm _ ι (g.1 a)) := by rw [hx _ _ ha, matZModE2 ι (logLeLog p j)]
/-- 构造LocU所需见证 -/
theorem rkId8 (ι:ℕ ↪ ℕ) (g:stabPow p j) (l:ℕ):LocU (linearForm _ ι (column g l)) := by
  rw [← matZModE2 ι (logLeLog p j), finsuppEqCoord]
  exact ((iffIndep.1 (coordGt (logLeLog p j) ⟨fun _:Unit => ι l, fun _ _ _ => rfl⟩)).1 ()).locA _
/-- 把top化为entF -/
theorem topEqRk2 (ι:ℕ ↪ ℕ) (g:stabPow p j) (l:ℕ):(matMod ι g l).top W = entF W (linearForm _ ι (column g l)) := by
  rw [← matMod21 eqvSm ι g (a := bVec l) (rkId8 ι 1 l), finsuppEqCoord, ← (coordAuxL (logLeLog p j) (ι l)).top,
    ← (InrD.moveEqTop _ _).1, InrD.move, InrD.cardLeMul, mul_one, matMod]
/-- 对t归纳，把entF化为boxSum -/
theorem smEqSpan2 (q:ℕ) (ι:ℕ ↪ ℕ) (s:Finset ℕ) :
    entF W (smSz (imInj q ι s)) = boxSum s fun l => entF W (smSz {coordIdx q (ι l)}) := by
  have list: ∀ t:List ℕ, t.Nodup →
      entF W (smSz (imInj q ι t.toFinset)) = (t.map fun l => entF W (smSz {coordIdx q (ι l)})).foldr APF.RMA.box 0 := fun t ht => by
    induction t with
    | nil => exact (leBdEq (fun _ _ _ => funext fun n => absurd n.2 (by simp)) fun _ _ _ => rfl).trans (valEqZero20 ())
    | cons a t ih =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.1 ht
      rw [List.toFinset_cons, Finset.insert_eq, imInj, Finset.image_union, smSzId2 (disjointInj (by simpa using ha)),
        ih ht, imInj, Finset.image_singleton]
      rfl
  have := list _ s.nodup_toList
  rwa [Finset.toList_toFinset] at this
/-- 将数乘写作boxSum值 -/
theorem matEqSpan (ι:ℕ ↪ ℕ) (g:stabPow p j) (s:Finset ℕ) :
    stabRenaming _ ι g • entF W (smSz (imInj (p^(j+1)) ι s)) = boxSum s fun l => entF W (linearForm _ ι (column g l)) := by
  rw [smEqSpan2, span2]
  exact spanE fun l _ => ((matMod ι g l).topEqSz.symm).trans (topEqRk2 ι g l)
/-- 按定义，把entF化为boxSum -/
theorem smEqSpan (ι:ℕ ↪ ℕ) {g:stabPow p j} {d:ℕ} (hg:stabGL.ActsBelow g d) :
    entF W (smSz (coordIndices (p^(j+1)) ι d)) = boxSum (Finset.range d) fun l => entF W (linearForm _ ι (column g l)) := by
  rw [← matEqSpan, ← (smSz7 (renamingMod ι (logLeLog p j) hg)).1]
  rfl
/-- 用外延性，把AddIsFm化为boxSum -/
theorem span50 (ι:ℕ ↪ ℕ) (g:stabPow p j) {s:Finset ℕ} {β:ℕ →₀ ℝ} (hβ: ∀ i, β i = if i ∈ s then 1 else 0) :
    AddIsFm W ι g β = boxSum s fun l => entF W (linearForm _ ι (column g l)) := by
  have supp:β.support = s := by
    ext i
    simp [hβ]
  rw [AddIsFm, supp]
  exact spanE fun l hl => by simp [subMemL, hβ, hl, topEqRk2, Real.toNNReal_of_nonpos]
variable [W.IsDense]
/-- 化简得SmTopFix E x (entF W E) -/
theorem indRange {Γ:Type} [Fintype Γ] {E:MSS → Γ} (hE:LocU E) {x:W.M.F} (hx:IsPolar x ∧ StabFix E x) :
    SmTopFix E x (entF W E) := by
  obtain ⟨E', -, ind⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeE ind.symm
  refine ⟨hx.1, matH hE.1, ?_, hx.2, smMat3 hE.1⟩
  simpa [hB.top] using (mat5 B.topA ⟨B.top2.1, B.srTop.1.monoLeft⟩ ⟨B.top2.2, B.srTop.2.monoLeft⟩ hx.1
    (InrD.topA3 (hx.2.on hB.ge)) 1).1
variable {D:DigMod W} {η l:ℝ} (h:WinOK p η l) {G:PPF W j} (hG:IsGoodRule D η l j G)
  {c c':Prop} [Decidable c] [Decidable c'] {L:MSS → ZMod (p^(j+1))}
include h hG
/-- 构造SmTopFix所需见证 -/
theorem matCongr (hL:LocU L):SmTopFix L (mvPEqEval G c L) (mvPEqEval G c' L) := by
  have detEqUniv:IsPolar (APF.RMA.box (lowExt G L) (G.up (j+1) L)) := by simpa using (hG.mat57 h hL).2.2 1 1
  refine ⟨(elimRange h hG hL).1, (elimRange h hG hL).1, ?_, (elimRange h hG hL).2, (elimRange h hG hL).2⟩
  by_cases e:c ↔ c'
  · rw [show mvPEqEval G c' L = mvPEqEval G c L from if_congr e.symm rfl rfl]
    exact (addSmul (elimRange h hG hL).1 (elimRange h hG hL).2).box
  · by_cases hc:c
    · rwa [iteEqLeftEqRightEq G hc, add53 G (by tauto)]
    · rwa [add53 G hc, iteEqLeftEqRightEq G (by tauto), boxMidEqL]
/-- 验证和满足cPair -/
theorem logE10 (hL:LocU L):cPair (mvPEqEval G c L) (mvPEqEval G c' L) = j*winMass η+if c ∧ c' then Real.log p else 0 := by
  have detEqUniv := (hG.mat57 h hL).1
  by_cases hc:c <;> by_cases hc':c' <;> simp only [mvPEqEval, hc, hc', ite_true, ite_false, and_true, and_false]
  · rw [matEqPow, (hG.matEqLog h hL).2, add_comm]
  · rw [detEqUniv, add_zero]
  · rw [matE, detEqUniv, add_zero]
  · rw [matEqPow, hG.powEqRk h (hL.comp (polyMod j.le_succ)), add_zero]
/-- 分类，将cPair化为和 -/
theorem matEqLog2 (hL:LocU L):cPair (mvPEqEval G c L) (entF W L) = j*winMass η+if c then Real.log p else 0 := by
  by_cases hc:c <;> simp only [mvPEqEval, hc, ite_true, ite_false]
  · rw [matE, (hG.matEqLog h hL).1, add_comm]
  · rw [matE, (hG.matGtBase h j.le_succ).2.2.2.2.1 L hL, add_zero]
omit h hG [W.IsDense] in
/-- 将有限和化为d*a+s.card*b -/
theorem rangeEqCard3 {d:ℕ} {s:Finset ℕ} (hs:s ⊆ Finset.range d) (a b:ℝ) :
    ∑ i ∈ Finset.range d, (a+if i ∈ s then b else 0) = d*a+s.card*b := by
  simp [Finset.sum_add_distrib, Finset.inter_eq_right.2 hs]
/-- 构造IsPolar所需见证 -/
theorem matGtMod (g:stabPow p j) (s:Finset ℕ) (c:ℕ → Prop) [DecidablePred c] {t:Finset ℕ}
    (ht: ∀ i ∈ s, (column g i).support ⊆ t):IsPolar (boxSum s fun i => mvPEqEval G (c i) (evenFm (column g i))) ∧
      StabFix (smSz (imInj (p^(j+1)) evenEmb t)) (boxSum s fun i => mvPEqEval G (c i) (evenFm (column g i))) :=
  ⟨(matEqMat2 (Z := fun i => evenFm (column g i)) (liZMod g s) fun i _ => matCongr (c' := True) h hG (smRk3 g i)).1,
    (smMatCl _).1.spanA fun i hi =>
      (elimRange h hG (smRk3 g i)).2.mono (smSz2 (dependsInj evenEmb (ht i hi)))⟩
end SuppIsDns
open SuppIsDns
variable [W.IsDense] {D:DigMod W} {η l:ℝ} (h:WinOK p η l) {G:PPF W j} (hG:IsGoodRule D η l j G)
  {BsA finrankZModSubmodule:Submodule (ZMod p) (FpSpace p)} {d:ℕ}
include h hG
/-- 把coordSum化为adaptedSum -/
theorem SuppIsDns.rangeEqEmpty {g:stabPow p j} (hg:stabGL.ActsBelow g d):coordSum G d = adaptedSum G g ∅ d :=
  rowHaEq h hG (emptySg hg) (emptySg (smEqElim d))
/-- 按定义得spFil G⊥d=coordSum G d -/
theorem oneEqRenaming:spFil G ⊥ d = coordSum G d := (onePtE3 h hG (emptySg (smEqElim d))).trans rfl
/-- 把spFil化为APF.RMA.box -/
theorem onePtE6 (hB:BsA ≤ coordSp p d):spFil G BsA (d+1) = (APF.RMA.box (spFil G BsA d) (G.up (j+1) (evenFm (bVec d)))) := by
  obtain ⟨g, s, ha⟩ := span27 (j := j) hB
  rw [onePtE3 h hG ha, onePtE3 h hG (ha.mono d.le_succ), span24, Finset.range_add_one,
    (smModGt2 h hG g _ _).insertUpdate Finset.notMem_range_self, boxMidEqL,
    add53 G fun hd => Finset.notMem_range_self (ha.2.1 hd), column, ha.1.1 d le_rfl, span24]
/-- 改写得0≤cPair (spFil G BsA d) u -/
theorem matNonneg2 (hB:BsA ≤ coordSp p d) :
    IsPolar (spFil G BsA d) ∧ StabFix (smSz (coordIndices (p^(j+1)) evenEmb d)) (spFil G BsA d) ∧ ∀ u, SmSz u → 0 ≤ cPair (spFil G BsA d) u := by
  obtain ⟨g, s, ha⟩ := span27 (j := j) hB
  have basic := matGtMod h hG g (Finset.range d) (· ∈ s) fun i hi => ha.1.2 i (Finset.mem_range.1 hi)
  rw [onePtE3 h hG ha]
  refine ⟨basic.1, basic.2, fun u hu => ?_⟩
  rw [matE]
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) (matBd2 u _ _)
  rw [matE]
  exact matNonneg (exactsAdd (c := i ∈ s) h hG) (iioLePow h hG id) (smRk3 g i) hu
/-- 将数乘写作spFil值 -/
theorem matZEqOnePt (hB:BsA ≤ coordSp p d) {g:stabPow p j} (hg:stabGL.ActsBelow g d) (hB': ∀ a, reduceP a ∈ BsA ↔ reduceP (g.1 a) ∈ finrankZModSubmodule) :
    stabRenaming _ evenEmb g • spFil G BsA d = spFil G finrankZModSubmodule d := by
  obtain ⟨k, s, ha⟩ := span27 (j := j) hB
  rw [onePtE3 h hG ha, onePtE3 h hG (ha.move hg hB'), span24, span2]
  exact spanE fun i _ => matMod21 (exactsAdd h hG).eqv evenEmb g (smRk3 k i)
/-- 验证和满足cPair -/
theorem matEqRk (hB:BsA ≤ coordSp p d) (hB':finrankZModSubmodule ≤ coordSp p d):cPair (spFil G BsA d) (spFil G finrankZModSubmodule d) =
    d*(j*winMass η)+Module.finrank (ZMod p) (BsA ⊓ finrankZModSubmodule:Submodule (ZMod p) (FpSpace p))*Real.log p ∧
    (APF.RMA.box (spFil G BsA d) (spFil G finrankZModSubmodule d)) = (APF.RMA.box (spFil G (BsA ⊔ finrankZModSubmodule) d) (spFil G (BsA ⊓ finrankZModSubmodule) d)) := by
  obtain ⟨g, s, s', a, a', sup, inf⟩ := exSgMod (j := j) hB hB'
  have prod := fun t t':Finset ℕ => matEqMat2 (Z := fun i => evenFm (column g i)) (liZMod g (Finset.range d))
    fun i _ => matCongr (c := i ∈ t) (c' := i ∈ t') h hG (smRk3 g i)
  rw [onePtE3 h hG a, onePtE3 h hG a', onePtE3 h hG sup, onePtE3 h hG inf, span24, span24, span24, span24, (prod s s').2.1,
    (prod s s').2.2, (prod _ _).2.2, inf.rkEqCard2, ← rangeEqCard3 inf.2.1]
  refine ⟨Finset.sum_congr rfl fun i _ => ?_, spanE fun i _ => ?_⟩
  · simp only [logE10 h hG (smRk3 g i), Finset.mem_inter]
  · by_cases hi:i ∈ s <;> by_cases hi':i ∈ s' <;> simp [mvPEqEval, hi, hi', boxMidEqL]
/-- 逐项证核对entF对cPair的影响 -/
theorem SuppIsDns.mat212 (hB:BsA ≤ coordSp p d):cPair (spFil G BsA d) (entF W (smSz (coordIndices (p^(j+1)) evenEmb d))) =
    cPair (spFil G BsA d) (Vf G d) := by
  rw [Vf, (matEqRk h hG hB le_rfl).1, inf_eq_left.2 hB]
  obtain ⟨g, s, a⟩ := span27 (j := j) hB
  rw [onePtE3 h hG a, smEqSpan evenEmb a.1, span24, a.rkEqCard2, ← rangeEqCard3 a.2.1,
    (matEqMat2 (Z := fun i => evenFm (column g i)) (liZMod g (Finset.range d))
      fun i _ => indRange (smRk3 g i) (elimRange h hG (smRk3 g i))).2.1]
  exact Finset.sum_congr rfl fun i _ => matEqLog2 h hG (smRk3 g i)
/-- 将cPair值化为j*winMass η -/
theorem matEqMul3 (hB:BsA ≤ coordSp p d) {a:VecPow p j} (ha:reduceP a ≠ 0) (sumBound:a.support ⊆ Finset.range d) :
    cPair (spFil G BsA d) (G.up (j+1) (evenFm a)) = j*winMass η := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := rkEqA2 hB ha sumBound
  rw [onePtE3 h hG ad, span24, ← add53 G not_false, (mat102 (Z := fun i => evenFm (column g i)) (liZMod g _)
    (fun i _ => elimRange h hG (smRk3 g i)) (Finset.mem_range.2 hi) (matCongr h hG (smRk3 g i))).1,
    logE10 h hG (smRk3 g i)]
  simp
/-- 将cPair值化为j*winMass η -/
theorem SuppIsDns.matEqMul36 {a:VecPow p j} (ha:reduceP a ≠ 0) (sumBound:a.support ⊆ Finset.range d) :
    cPair (entF W (smSz (coordIndices (p^(j+1)) evenEmb d))) (G.up (j+1) (evenFm a)) = j*winMass η := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := rkEqA2 (BsA := ⊥) bot_le ha sumBound
  have u := smRk3 g
  rw [smEqSpan evenEmb ad.1, ← add53 G not_false, (mat102 (Z := fun i => evenFm (column g i)) (liZMod g _)
    (fun i _ => ⟨matH (u i).1, smMat3 (u i).1⟩) (Finset.mem_range.2 hi) (indRange (u i) (elimRange h hG (u i))).symm).1,
    matE, matEqLog2 h hG (u i)]
  simp
/-- 分类证核对smEqOnePt的box变换 -/
theorem smEqOnePt {a:VecPow p j} (ha:reduceP a ≠ 0) (sumBound:a.support ⊆ Finset.range d) :
    (APF.RMA.box (lowExt G (evenFm a)) (coordSum G d)) = (APF.RMA.box (spFil G (Submodule.span (ZMod p) {reduceP a}) d) (G.up (j+1) (evenFm a))) := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := rkEqA2 (BsA := ⊥) bot_le ha sumBound
  have prod := fun (t:Finset ℕ) (c:Prop) [Decidable c] => (mat102 (Z := fun i => evenFm (column g i)) (liZMod g _)
    (fun i _ => elimRange (c := i ∈ t) h hG (smRk3 g i)) (Finset.mem_range.2 hi)
    (matCongr (c' := c) h hG (smRk3 g i))).2
  rw [onePtE3 h hG (smSpan3 ad.1 hi), rangeEqEmpty h hG ad.1, boxMidEqL, ← iteEqLeftEqRightEq G trivial, ← add53 G not_false,
    span24, span24, prod, prod]
  refine spanE fun i' _ => ?_
  by_cases e:i' = i <;> simp [mvPEqEval, e, boxMidEqL]
end APF.ResGeo
end
end

/- P.M11052 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.IsDnsEqv2
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {n:ℕ}
/-- 用双射给出等价 -/
def zMod71 (p n:ℕ) [Fact p.Prime]:ZMod (p^n) ≃ (Fin n → ZMod p) := Equiv.ofBijective _ (bijGtMod n)
/-- 核对digitAt与v相等 -/
theorem zModE33 {i:ℕ} (hi:i < n) (v:Fin n → ZMod p):digitAt p i ((zMod71 p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((zMod71 p n).apply_symm_apply v) ⟨i, hi⟩
/-- 由digitFil构造zMod59 -/
def zMod59 (D:DigMod W) (γ:ℕ → ℝ → ℝ≥0) (E:MSS → Fin n → ZMod p):W.M.F := digitFil D n γ ((zMod71 p n).symm ∘ E)
variable [W.IsDense] (D:DigMod W) {γ γ':ℕ → ℝ → ℝ≥0} (hγ: ∀ i, IsBddWt p (γ i)) (hγ': ∀ i, IsBddWt p (γ' i))
  {E E':MSS → Fin n → ZMod p}
omit [W.IsDense] in
/-- 逐点，把zMod59化为boxSum -/
theorem zEqSpan {E:MSS → Fin n → ZMod p} {u:ℕ → W.M.F}
    (h: ∀ i:Fin n, D.wtFilt (γ i) (fun ω => E ω i) = u i):zMod59 D γ E = boxSum (Finset.range n) u :=
  spanE fun i hi => (congrArg _ (funext fun ω => zModE33 (Finset.mem_range.1 hi) (E ω))).trans
    (h ⟨i, Finset.mem_range.1 hi⟩)
/-- 将zMod59值化为entF W E -/
theorem zMod106 (hE:LocU E):zMod59 D (fun _ => 1) E = entF W E :=
  (spanRange2 (smIndep hE _)).trans
    (leBdEq (fun _ _ e => congrArg (zMod71 p n).symm e) fun _ _ e => (zMod71 p n).symm.injective e)
/-- 选取𝒦满足SmulInfixl -/
theorem zModMem5 (hE:LocU E): ∃ 𝒦:Set W.M.F, SmulInfixl 𝒦 ∧
    ∀ γ:ℕ → ℝ → ℝ≥0, (∀ i, IsBddWt p (γ i)) → zMod59 D γ E ∈ 𝒦 := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun α ω => E ω α) hE
  refine ⟨𝒦, flat, fun γ hγ => (smulBox flat).spanA fun i hi => ?_⟩
  exact (congrArg (D.wtFilt (γ i)) (funext fun ω => zModE33 (Finset.mem_range.1 hi) (E ω))).symm ▸
    mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
include hγ
/-- 构造CtrEqv所需见证 -/
theorem zMod66:CtrEqv (zMod59 (n := n) D γ) :=
  ⟨(spanRange5 hγ).eqv.comp (uniqueSymmApply _), fun _ hE => (spanRange5 hγ).isCentered _ (smIndep hE _)⟩
omit [GsGeo.IsDense W] in
/-- 将zMod59值化为zMod59 D γ E -/
theorem zMod92 (hE:LocU E):zMod59 D γ (fun ω => -E ω) = zMod59 D γ E := by
  refine zEqSpan D fun i => ?_
  have := D.mvPE (hγ i) ((iffIndep (E := fun α ω => E ω α)).1 hE |>.1 i) (c := -1) (by simp)
  simp only [neg_mul, one_mul] at this
  exact this.trans (congrArg _ (funext fun ω => (zModE33 i.2 (E ω)).symm))
include hγ'
/-- 把zMod59化为APF.RMA.box -/
theorem zMod89 (hE:LocU E):zMod59 D (γ+γ') E = (APF.RMA.box (zMod59 D γ E) (zMod59 D γ' E)) :=
  (spanRange hγ hγ' 1 (smIndep hE _)).1
/-- 逐点，把APF.RMA.box化为boxSum -/
theorem zEqSpan4 (hE:LocU (pairV E E')):(APF.RMA.box (zMod59 D γ E) (zMod59 D γ' E')) = boxSum (Finset.range n) fun i =>
    (APF.RMA.box (D.wtFilt (γ i) (digitAt p i ∘ (zMod71 p n).symm ∘ E)) (D.wtFilt (γ' i) (digitAt p i ∘ (zMod71 p n).symm ∘ E'))) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun (α:Fin n ⊕ Fin n) ω => Sum.elim (E ω) (E' ω) α)
    (smIndep hE (Equiv.sumArrowEquivProdArrow _ _ _).symm)
  refine span5 flat (fun i hi => ?_) fun i hi => ?_
  · exact (congrArg (D.wtFilt (γ i)) (funext fun ω => zModE33 (Finset.mem_range.1 hi) (E ω))).symm ▸
      mem (γ i) (.inl ⟨i, Finset.mem_range.1 hi⟩) (hγ i)
  · exact (congrArg (D.wtFilt (γ' i)) (funext fun ω => zModE33 (Finset.mem_range.1 hi) (E' ω))).symm ▸
      mem (γ' i) (.inr ⟨i, Finset.mem_range.1 hi⟩) (hγ' i)
/-- 构造Le所需见证 -/
theorem zMod138 (h: ∀ i μ, γ i μ ≤ γ' i μ):Le (zMod59 (n := n) D γ) (zMod59 D γ') := fun E E' hE => by
  rw [zEqSpan4 D hγ hγ' hE, zEqSpan4 D hγ hγ' (smHA (addGt12 hE))]
  refine spanE fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  simp only [Function.comp_def, zModE33 hi, Pi.add_apply]
  refine D.le (hγ i) (hγ' i) (fun μ _ => h i μ) _ _ (indepIff.2 ⟨?_, ?_, ?_⟩)
  · exact ((iffIndep (E := fun α ω => E ω α)).1 (smSmHA hE)).1 _
  · exact ((iffIndep (E := fun α ω => E' ω α)).1 (submHASubm hE)).1 _
  · exact (indep6 hE).mono (fun _ _ e => congrFun e _) fun _ _ e => congrFun e _
/-- 逐点，把stabProj化为zMod59 -/
theorem zMod44 {ϱ:ℝ≥0} (h0:ϱ ≠ 0) (hLamBd3: ∀ i μ, γ i μ ≤ ϱ) (hE:LocU (pairV E E')) :
    stabProj E (APF.RMA.box (zMod59 D γ E') (zMod59 D γ' fun ω => E ω+E' ω)) = zMod59 D (γ' ⊓ γ) E := by
  have pxA: ∀ i, IsBddWt p ((γ' ⊓ γ) i) := fun i => (hγ' i).min (hγ i).1
  have pa: ∀ i, IsBddWt p ((ϱ⁻¹ • (γ-γ')) i) := fun i => ((hγ i).midFldGt (hγ' i).1).smul ϱ⁻¹
  have pb: ∀ i, IsBddWt p ((γ'-γ) i) := fun i => (hγ' i).midFldGt (hγ i).1
  have pc: ∀ i, IsBddWt p ((1-ϱ⁻¹ • (γ-γ')) i) := fun i => (IsBddWt.const 1).midFldGt (pa i).1
  have ac:ϱ⁻¹ • (γ-γ')+(1-ϱ⁻¹ • (γ-γ')) = fun _ => 1 := by
    funext i μ
    refine add_tsub_cancel_of_le ?_
    change ϱ⁻¹*(γ i μ-γ' i μ) ≤ 1
    rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 h0), mul_one]
    exact tsub_le_self.trans (hLamBd3 i μ)
  have xa:γ' ⊓ γ+ϱ • ϱ⁻¹ • (γ-γ') = γ := by
    rw [smul_inv_smul₀ h0]
    funext i μ
    exact (add_comm _ _).trans ((congrArg _ (min_comm _ _)).trans tsub_add_min)
  have sm41:γ' ⊓ γ+(γ'-γ) = γ' := funext₂ fun i μ => (add_comm _ _).trans tsub_add_min
  have compl: ∀ E:MSS → Fin n → ZMod p, LocU E →
      (APF.RMA.box (zMod59 D (ϱ⁻¹ • (γ-γ')) E) (zMod59 D (1-ϱ⁻¹ • (γ-γ')) E)) = entF W E := fun E hE => by
    rw [← zMod89 D pa pc hE, ac, zMod106 D hE]
  have add: ∀ δ:ℕ → ℝ → ℝ≥0, (∀ i, IsBddWt p (δ i)) → ∀ E:MSS → Fin n → ZMod p, LocU E →
      cPair (zMod59 D δ E) (entF W E) = cPair (zMod59 D δ E) (zMod59 D (ϱ⁻¹ • (γ-γ')) E) +
        cPair (zMod59 D δ E) (zMod59 D (1-ϱ⁻¹ • (γ-γ')) E) := fun δ hδ E hE => by
    obtain ⟨𝒦, flat, mem⟩ := zModMem5 D hE
    rw [← compl E hE, flat.add _ (mem _ pa) _ (mem _ pc) _ (mem _ hδ)]
  have sum: ∀ E:MSS → Fin n → ZMod p, LocU E → (APF.RMA.box (zMod59 D (γ' ⊓ γ) E) (zMod59 D (γ'-γ) E)) = zMod59 D γ' E := fun E hE => by
    rw [← zMod89 D pxA pb hE, sm41]
  have := add56 (zMod66 D pa) (zMod66 D pc) (zMod66 D pxA) (zMod66 D pb)
    ⟨fun g E hE => by rw [sum E hE, sum _ (hE.locA g), (zMod66 D hγ').eqv g E hE],
      fun E hE => by rw [sum E hE]; exact (zMod66 D hγ').isCentered E hE⟩
    (zMod138 D pc pc fun _ _ => le_rfl) (zMod138 D pxA pxA fun _ _ => le_rfl)
    (fun E E' hE => by
      beta_reduce
      rw [sum E' (submHASubm hE)]
      exact zMod138 D pxA hγ' (fun _ _ => min_le_left _ _) E E' hE)
    (fun E hE => zMod92 D pxA hE) compl (fun E hE => (add _ pxA E hE).le) (fun E hE => ?_) ϱ hE
  · rwa [sum _ (submHASubm (addGt2 hE)), zMod59, zMod59, ← (spanRange pa pa ϱ (smIndep (submHASubm hE) _)).2.1,
      ← (spanRange (γ' := ϱ • ϱ⁻¹ • (γ-γ')) pxA (fun i => (pa i).smul ϱ) 1 (smIndep (submHASubm hE) _)).1,
      xa] at this
  · rw [add _ pb E hE, zMod59, zMod59, (spanRange pb pa 1 (smIndep hE _)).2.2, Finset.sum_eq_zero, zero_add]
    refine fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    rcases le_total (γ i μ) (γ' i μ) with h | h <;> simp [tsub_eq_zero_of_le h]
end APF.ResGeo.IsDnsEqv2
end
end

/- P.M42762 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.LevelLift
open RMA CAT0
section Prod
variable {K:Type} [Field K] {W:GsGeo K} {Γ Δ:Type} [Fintype Γ] [Fintype Δ]
/-- 由APF.RMA.box构造single2 -/
def single2 (x:(MSS → Γ) → W.M.F) (y:(MSS → Δ) → W.M.F) (e:MSS → Γ × Δ):W.M.F :=
  (APF.RMA.box (x (Prod.fst ∘ e)) (y (Prod.snd ∘ e)))
/-- 验证Prod.fst满足LocU -/
theorem indepGt5 {e:MSS → Γ × Δ} (he:LocU e) :
    LocU (Prod.fst ∘ e) ∧ LocU (Prod.snd ∘ e) ∧ Indep (Prod.fst ∘ e) (Prod.snd ∘ e) := indepIff.1 he
variable [W.IsDense]
/-- 构造IsPolar所需见证 -/
theorem matH12 {x:(MSS → Γ) → W.M.F} {y:(MSS → Δ) → W.M.F} (hx:CtrEqv x) (hy:CtrEqv y) {e:MSS → Γ}
    {e':MSS → Δ} (he:LocU (pairV e e')):IsPolar (APF.RMA.box (x e) (y e')) :=
  let ⟨u, u', i⟩ := indepIff.1 he
  (polyIffMat i (hx.isCentered e u) (hx.eqv.evalEqU u) (hy.eqv.evalEqU u')).2 (hy.isCentered e' u')
omit [W.IsDense] in
/-- 构造StabFix所需见证 -/
theorem smMat18 {x:(MSS → Γ) → W.M.F} {y:(MSS → Δ) → W.M.F} (hx:Eqv x) (hy:Eqv y) {e:MSS → Γ}
    {e':MSS → Δ} (he:LocU (pairV e e')):StabFix (pairV e e') (APF.RMA.box (x e) (y e')) :=
  let ⟨u, u', _⟩ := indepIff.1 he
  (smMatCl _).1.box _ ((hx.evalEqU u).mono (smInj e e')) _ ((hy.evalEqU u').mono (smInj2 e e'))
/-- 改写得CtrEqv (single2 x y) -/
theorem single57 {x:(MSS → Γ) → W.M.F} {y:(MSS → Δ) → W.M.F} (hx:CtrEqv x) (hy:CtrEqv y):CtrEqv (single2 x y) where
  eqv g e he := by
    rw [single2, isoWithEq, hx.eqv g _ (indepGt5 he).1, hy.eqv g _ (indepGt5 he).2.1]; rfl
  isCentered e he := matH12 hx hy he
omit [W.IsDense] in
/-- 改写传递CtrEqv条件 -/
theorem eqvSmulGt {x:(MSS → Γ) → W.M.F} (hx:CtrEqv x) (c:ℝ≥0):CtrEqv fun e => c • x e where
  eqv g e he := by rw [smul_comm, hx.eqv g e he]
  isCentered e he := (hx.isCentered e he).smul c
variable [AddCommGroup Γ] [AddCommGroup Δ]
/-- 由单调性传递Le条件 -/
theorem single21 {x x':(MSS → Γ) → W.M.F} {y y':(MSS → Δ) → W.M.F} (hx:CtrEqv x) (hx':CtrEqv x') (hy:Eqv y)
    (hy':Eqv y') (h:Le x x') (h':Le y y'):Le (single2 x y) (single2 x' y') := by
  have elimBoxEq: ∀ e e', LocU (pairV e e') → (APF.RMA.box (single2 x y e) (single2 x' y' e')) =
      (APF.RMA.box (APF.RMA.box (x (Prod.fst ∘ e)) (x' (Prod.fst ∘ e'))) (APF.RMA.box (y (Prod.snd ∘ e)) (y' (Prod.snd ∘ e')))) ∧
      LocU (pairV (Prod.fst ∘ e) (Prod.fst ∘ e')) ∧ LocU (pairV (Prod.snd ∘ e) (Prod.snd ∘ e')) := fun e e' he => by
    obtain ⟨u, u', i⟩ := indepGt5 (he.comp (uniqueSymmApply (Equiv.prodProdProdComm Γ Δ Γ Δ)))
    change LocU (pairV (Prod.fst ∘ e) (Prod.fst ∘ e')) at u
    change LocU (pairV (Prod.snd ∘ e) (Prod.snd ∘ e')) at u'
    exact ⟨(dist2 i (hx.isCentered _ (indepGt5 u).1) (hx'.isCentered _ (indepGt5 u).2.1) (matH12 hx hx' u)
      ((hx.eqv.evalEqU (indepGt5 u).1).mono (dependsGt _ _)) ((hx'.eqv.evalEqU (indepGt5 u).2.1).mono (dependsGt _ _))
      ((hy.evalEqU (indepGt5 u').1).mono (dependsGt _ _))
      ((hy'.evalEqU (indepGt5 u').2.1).mono (dependsGt _ _))).2.2, u, u'⟩
  intro e e' he
  obtain ⟨u, u', i⟩ := indepIff.1 he
  have sh := Indep.mvPDvdEval u i fun z => Equiv.addRight z
  obtain ⟨e₂, u₁, lamSm⟩ := elimBoxEq e e' he
  rw [e₂, (elimBoxEq (fun ω => e ω+e' ω) e' (indepIff.2 ⟨sh.1, u', sh.2⟩)).1, ← h _ _ u₁, ← h' _ _ lamSm]
  rfl
/-- 用single21推出SmNegDisjoint -/
theorem SmNegDisjoint.single2 {θ:ℝ≥0} {M P:(MSS → Γ) → W.M.F} {M' P':(MSS → Δ) → W.M.F} (h:SmNegDisjoint θ M P)
    (h':SmNegDisjoint θ M' P'):SmNegDisjoint θ (single2 M M') (single2 P P') := by
  have top: ∀ e:MSS → Γ × Δ, LocU e → LevelLift.single2 (fun e => θ • entF W e) (fun e => θ • entF W e) e = θ • entF W e :=
    fun e he => by rw [LevelLift.single2, ← boxE, ← (entropyindep (indepGt5 he).2.2).1]; rfl
  refine ⟨single57 h.powBd57 h'.powBd57, single57 h.instProperSpaceMat h'.instProperSpaceMat, fun e he => ?_, fun e e' he => ?_, fun e he => ?_⟩
  · obtain ⟨u, u', i⟩ := indepGt5 he
    rw [← top e he, LevelLift.single2, LevelLift.single2, LevelLift.single2, ← h.sum _ u, ← h'.sum _ u']
    exact (dist2 i (h.instProperSpaceMat.isCentered _ u) (h.powBd57.isCentered _ u) (h.sum _ u ▸ (matH u.1).smul θ) (h.instProperSpaceMat.eqv.evalEqU u)
      (h.powBd57.eqv.evalEqU u) (h'.instProperSpaceMat.eqv.evalEqU u') (h'.powBd57.eqv.evalEqU u')).2.2
  · beta_reduce
    rw [← top e' (indepGt5 he).2.1]
    exact single21 h.powBd57 (eqvSmulGt sm64 θ) h'.powBd57.eqv (eqvSmulGt sm64 θ).eqv h.le h'.le e e' he
  · rw [LevelLift.single2, LevelLift.single2, ← h.neg _ (indepGt5 he).1, ← h'.neg _ (indepGt5 he).2.1]; rfl
end Prod
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {n:ℕ}
/-- 用双射给出等价 -/
def zMod30 (p:ℕ) [Fact p.Prime] (n:ℕ):ZMod (p^n) ≃ (Fin n → ZMod p) := Equiv.ofBijective _ (bijGtMod n)
/-- 给出natNeEval2的取值规则 -/
def natNeEval2 (c c':ZMod p) (L L':MSS → ZMod (p^n)):MSS → ZMod (p^n) := fun ω =>
  (zMod30 p n).symm (c • zMod30 p n (L ω)+c' • zMod30 p n (L' ω))
/-- 核对digitAt与v相等 -/
theorem zModE33 (v:Fin n → ZMod p) {i:ℕ} (hi:i < n):digitAt p i ((zMod30 p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((zMod30 p n).apply_symm_apply v) ⟨i, hi⟩
/-- 逐点证核对复合与digitAt相等 -/
theorem zModE14 (c c':ZMod p) (L L':MSS → ZMod (p^n)) {i:ℕ} (hi:i < n) :
    digitAt p i ∘ natNeEval2 c c' L L' = fun ω => c*digitAt p i (L ω)+c'*digitAt p i (L' ω) :=
  funext fun _ => zModE33 _ hi
/-- 用外延性传递LocU条件 -/
theorem zIffBij {c:ZMod p} (hc:c ≠ 0) (c':ZMod p) {L L':MSS → ZMod (p^n)} (h:LocU (pairV L L')) :
    LocU (pairV (natNeEval2 c c' L L') L') :=
  equivOfBijective h (f := fun x => ((zMod30 p n).symm (c • zMod30 p n x.1+c' • zMod30 p n x.2), x.2))
    (Finite.injective_iff_bijective.1 fun x y e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      replace e₂:x.2 = y.2 := e₂
      have e₃ := (zMod30 p n).symm.injective e₁
      rw [e₂, add_left_inj] at e₃
      exact Prod.ext ((zMod30 p n).injective (smul_right_injective _ hc e₃)) e₂)
/-- 推出LocU (pairV e' e) -/
theorem smHA {Γ Δ:Type} [Fintype Γ] [Fintype Δ] {e:MSS → Γ} {e':MSS → Δ} (h:LocU (pairV e e')) :
    LocU (pairV e' e) := equivOfBijective h Prod.swap_bijective
/-- 由单调性传递LocU条件 -/
theorem zMod17 {L L':MSS → ZMod (p^n)} (h:LocU (pairV L L')) {i:ℕ} (hi:i < n) :
    LocU (pairV (digitAt p i ∘ L) (digitAt p i ∘ L')) :=
  let ⟨u, u', ind⟩ := indepIff.1 h
  indepIff.2 ⟨u.comp (zZMod hi), u'.comp (zZMod hi), ind.mono (dependsGt _ _) (dependsGt _ _)⟩
/-- 逐点传递LocU条件 -/
theorem finCasesGt2 {Γ:Type} [Fintype Γ] {e e':MSS → Γ} (h:LocU (pairV e e')) :
    LocU fun ω (α:Fin 2) => ![e, e'] α ω := by
  convert h.comp (uniqueSymmApply (finTwoArrowEquiv Γ).symm) using 2 with ω
  funext α
  fin_cases α <;> rfl
variable [W.IsDense] (D:DigMod W) {γ γ' δ δ':ℕ → ℝ → ℝ≥0} {L L':MSS → ZMod (p^n)}
/-- 化简证核对wtFilt对box的影响 -/
theorem indicator9 {γ γ':ℝ → ℝ≥0} (hγ:IsBddWt p γ) (hγ':IsBddWt p γ')
    (h: ∀ μ ∈ Set.Ico (1:ℝ) p, γ μ ≤ γ' μ) {e e':MSS → ZMod p} (he:LocU (pairV e e')) {c:ZMod p} (hc:c ≠ 0)
    (c':ZMod p):(APF.RMA.box (D.wtFilt γ (fun ω => c*e ω+c'*e' ω)) (D.wtFilt γ' e')) = (APF.RMA.box (D.wtFilt γ e) (D.wtFilt γ' e')) := by
  obtain ⟨u, u', i⟩ := indepIff.1 he
  have sh := Indep.mvPDvdEval u i fun _ => Equiv.mulLeft₀ c hc
  have := (D.le hγ hγ' h).valLeSz (D.eqv γ hγ) (D.eqv γ' hγ') c'.val (indepIff.2 ⟨sh.1, u', sh.2⟩)
  simpa [D.mvPE hγ u hc] using this
/-- 逐点，把APF.RMA.box化为boxSum -/
theorem span92 (hγ: ∀ i, IsBddWt p (γ i)) (hγ': ∀ i, IsBddWt p (γ' i)) (h:LocU (pairV L L')) :
    (APF.RMA.box (digitFil D n γ L) (digitFil D n γ' L')) =
      boxSum (Finset.range n) fun i => (APF.RMA.box (D.wtFilt (γ i) (digitAt p i ∘ L)) (D.wtFilt (γ' i) (digitAt p i ∘ L'))) := by
  have u := h.comp (uniqueSymmApply (((zMod30 p n).prodCongr (zMod30 p n)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm))
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (σ := Fin n ⊕ Fin n)
    (E := Sum.elim (fun i => digitAt p i ∘ L) fun i => digitAt p i ∘ L') (by
      convert u using 2 with ω
      funext α
      cases α <;> rfl)
  exact span5 flat (fun i hi => mem _ (.inl ⟨i, Finset.mem_range.1 hi⟩) (hγ i))
    fun i hi => mem _ (.inr ⟨i, Finset.mem_range.1 hi⟩) (hγ' i)
/-- 核对digitFil对box的影响 -/
theorem spanRangeEq2 (hγ: ∀ i, IsBddWt p (γ i)) (hγ': ∀ i, IsBddWt p (γ' i))
    (hle: ∀ i, ∀ μ ∈ Set.Ico (1:ℝ) p, γ i μ ≤ γ' i μ) (h:LocU (pairV L L')) {c:ZMod p} (hc:c ≠ 0)
    (c':ZMod p):(APF.RMA.box (digitFil D n γ (natNeEval2 c c' L L')) (digitFil D n γ' L')) = (APF.RMA.box (digitFil D n γ L) (digitFil D n γ' L')) := by
  rw [span92 D hγ hγ' h, span92 D hγ hγ' (zIffBij hc c' h)]
  refine spanE fun i hi => ?_
  rw [zModE14 c c' L L' (Finset.mem_range.1 hi)]
  exact indicator9 D (hγ i) (hγ' i) (hle i) (zMod17 h (Finset.mem_range.1 hi)) hc c'
omit [GsGeo.IsDense W] in
/-- γ换成γ'不改变digitFil -/
theorem spanRangeEq (hγ: ∀ i, IsBddWt p (γ i)) (hγ': ∀ i, IsBddWt p (γ' i))
    (h: ∀ i < n, ∀ μ ∈ Set.Ico (1:ℝ) p, γ i μ = γ' i μ) (hL:LocU L):digitFil D n γ L = digitFil D n γ' L := by
  refine spanE fun i hi => D.congr (hγ i) (hγ' i) (hL.comp (zZMod (Finset.mem_range.1 hi))) ?_
  filter_upwards [show Set.Ico (1:ℝ) p ∈ ae D.m from D.isFinEqReal.2.1] with μ hμ using h i (Finset.mem_range.1 hi) μ hμ
omit [GsGeo.IsDense W] in
/-- 按定义，把digitFil化为D.wtFilt -/
theorem indicatorE2 {m:ℕ} (hm:m < n) (a:ℝ → ℝ≥0) (hL:LocU L) :
    digitFil D n (fun i => if i = m then a else 0) L = D.wtFilt a (digitAt p m ∘ L) := by
  rw [digitFil, span9 (Finset.mem_range.2 hm) fun i hi hNeA => by
    rw [ite_eq_right hNeA, D.aevalIff (hL.comp (zZMod (Finset.mem_range.1 hi)))], ite_eq_left rfl]
omit [GsGeo.IsDense W] in
/-- 推出digitFil D n 0 L=0 -/
theorem valEqZero78 (hL:LocU L):digitFil D n 0 L = 0 :=
  spanEqZero4 fun _ hi => D.aevalIff (hL.comp (zZMod (Finset.mem_range.1 hi)))
/-- 将digitFil值化为θ•entF W L -/
theorem constGt2 (θ:ℝ≥0) (hL:LocU L):digitFil D n (fun _ _ => θ) L = θ • entF W L := by
  have one: ∀ _:ℕ, IsBddWt p 1 := fun _ => IsBddWt.const 1
  rw [← spanRange2 (D := D) hL, ← (spanRange one one θ hL).2.1]
  congr 1
  funext i μ
  simp
/-- 改写证明addEqMat -/
theorem addEqMat (hγ: ∀ i, IsBddWt p (γ i)) (hγ': ∀ i, IsBddWt p (γ' i)) (hδ: ∀ i, IsBddWt p (δ i))
    (hLe_2: ∀ i, IsBddWt p (δ' i)) (h:LocU (pairV L L')) :
    (APF.RMA.box (digitFil D n (γ+δ) L) (digitFil D n (γ'+δ') L')) =
      (APF.RMA.box (APF.RMA.box (digitFil D n γ L) (digitFil D n γ' L')) (APF.RMA.box (digitFil D n δ L) (digitFil D n δ' L'))) ∧
    cPair (APF.RMA.box (digitFil D n γ L) (digitFil D n γ' L')) (APF.RMA.box (digitFil D n δ L) (digitFil D n δ' L')) =
      cPair (digitFil D n γ L) (digitFil D n δ L)+cPair (digitFil D n γ' L') (digitFil D n δ' L') := by
  obtain ⟨u, u', i⟩ := indepIff.1 h
  have e := (spanRange (D := D) hγ hδ 1 u).1
  have := dist2 i ((spanRange5 hγ).isCentered L u) ((spanRange5 hδ).isCentered L u)
    (e ▸ (spanRange5 (γ := γ+δ) fun i => (hγ i).add (hδ i)).isCentered L u) ((spanRange5 (D := D) hγ).eqv.evalEqU u)
    ((spanRange5 (D := D) hδ).eqv.evalEqU u) ((spanRange5 (D := D) hγ').eqv.evalEqU u') ((spanRange5 (D := D) hLe_2).eqv.evalEqU u')
  exact ⟨by rw [this.2.2, e, (spanRange hγ' hLe_2 1 u').1], this.2.1⟩
/-- 由digitFil构造zMod_16 -/
def zMod_16 (D:DigMod W) (γ:ℕ → ℝ → ℝ≥0) (e:MSS → Fin n → ZMod p):W.M.F := digitFil D n γ ((zMod30 p n).symm ∘ e)
/-- 构造CtrEqv所需见证 -/
theorem zMod77 (hγ: ∀ i, IsBddWt p (γ i)):CtrEqv (zMod_16 (n := n) D γ) :=
  ⟨(spanRange5 hγ).eqv.comp (uniqueSymmApply _), fun _ he => (spanRange5 hγ).isCentered _ (he.comp (uniqueSymmApply _))⟩
/-- 构造SmNegDisjoint所需见证 -/
theorem zMod64 (hγ: ∀ i, IsBddWt p (γ i)) (θ:ℝ≥0) :
    SmNegDisjoint θ (zMod_16 (n := n) D (γ ⊓ fun _ _ => θ)) (zMod_16 D ((fun _ _ => θ)-γ)) := by
  have hM: ∀ i, IsBddWt p ((γ ⊓ fun _ _ => θ) i) := fun i => (hγ i).min measurable_const
  have hP: ∀ i, IsBddWt p (((fun _ _ => θ)-γ:ℕ → ℝ → ℝ≥0) i) := fun i => (IsBddWt.const θ).midFldGt (hγ i).1
  have top: ∀ e:MSS → Fin n → ZMod p, LocU e → digitFil D n (fun _ _ => θ) ((zMod30 p n).symm ∘ e) = θ • entF W e :=
    fun e he => by
      rw [constGt2 D θ (he.comp (uniqueSymmApply _)),
        leBdEq (dependsGt e _) fun _ _ h => (zMod30 p n).symm.injective h]
  refine ⟨zMod77 D hM, zMod77 D hP, fun e he => ?_, fun e e' he => ?_, fun e he => ?_⟩
  · rw [zMod_16, zMod_16, ← (spanRange hP hM 1 (he.comp (uniqueSymmApply _))).1, ← top e he]
    congr 1
    funext i μ
    simp [min_comm (γ i μ), tsub_add_min]
  · have := spanRangeEq2 D (L := (zMod30 p n).symm ∘ e) (L' := (zMod30 p n).symm ∘ e') hM (fun _ => IsBddWt.const θ)
      (fun _ _ _ => inf_le_right)
      (he.comp (uniqueSymmApply ((zMod30 p n).symm.prodCongr (zMod30 p n).symm))) one_ne_zero 1
    rwa [top e' (indepGt5 he).2.1, show natNeEval2 1 1 ((zMod30 p n).symm ∘ e) ((zMod30 p n).symm ∘ e') =
      (zMod30 p n).symm ∘ fun ω => e ω+e' ω from funext fun ω => by simp [natNeEval2]] at this
  · refine spanE fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [← D.mvPE (hM i) ((he.comp (uniqueSymmApply (zMod30 p n).symm)).comp (zZMod hi))
      (neg_ne_zero.2 one_ne_zero)]
    congr 1
    funext ω
    simp [zModE33 _ hi]
end APF.ResGeo.LevelLift
end
end

/- P.M99996 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.LevelLift
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
/-- 素幂滤过中有2≤p^(j+1) -/
theorem powBd21 (p j:ℕ) [Fact p.Prime]:2 ≤ p^(j+1) :=
  (Fact.out:p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)
/-- 验证degNeEval满足LocU -/
theorem zModGt6 {R:Type} [CommRing R] [Fintype R] {E₁ E₂:MSS → R} (h:LocU (pairV E₁ E₂))
    {g:Matrix (Fin 2) (Fin 2) R} (hg:IsUnit g):LocU (pairV (degNeEval (g 0) ![E₁, E₂]) (degNeEval (g 1) ![E₁, E₂])) := by
  have bij:Function.Bijective g.mulVec :=
    Finite.injective_iff_bijective.1 (Matrix.mulVec_injective_of_isUnit hg)
  exact (equivOfBijective (finCasesGt2 h) bij).comp (uniqueSymmApply (finTwoArrowEquiv R))
section EtaleCoord
variable [W.IsDense] (D:DigMod W) {E₁ E₂:MSS → ZMod (p^(j+1))}
/-- 构造IsAsymptotic所需见证 -/
theorem isUnitEqDom (hp:3 ≤ p) (h:LocU (pairV E₁ E₂)) {g:Matrix (Fin 2) (Fin 2) (ZMod (p^(j+1)))}
    (hg:IsUnit g) {γ γ':ℕ → ℝ → ℝ≥0} (hγ: ∀ i, IsBddWt p (γ i)) (hγ': ∀ i, IsBddWt p (γ' i)) :
    IsAsymptotic (APF.RMA.box (truncSum W (j+1) E₁) (truncSum W (j+1) E₂))
      (APF.RMA.box (digitFil D (j+1) γ (degNeEval (g 0) ![E₁, E₂])) (digitFil D (j+1) γ' (degNeEval (g 1) ![E₁, E₂])))
      (APF.RMA.box (digitFil D (j+1) γ (natNeEval2 (digitAt p 0 (g 0 0)) (digitAt p 0 (g 0 1)) E₁ E₂)) (digitFil D (j+1) γ' (natNeEval2 (digitAt p 0 (g 1 0)) (digitAt p 0 (g 1 1)) E₁ E₂))) := by
  obtain ⟨u, u', -⟩ := indepIff.1 (zModGt6 h hg)
  have coneMemNe: ∀ α i, IsBddWt p (![γ, γ'] α i) := Fin.forall_fin_two.2 ⟨hγ, hγ'⟩
  have := chartA (D := D) (finCasesGt2 h) g hg ![γ, γ'] coneMemNe
    (fun α => digitFil D (j+1) (![γ, γ'] α) (degNeEval (g α) ![E₁, E₂]))
    (fun α => (spanRange5 (coneMemNe α)).eqv.evalEqU ((Fin.forall_fin_two (p := fun α => LocU (degNeEval (g α) ![E₁, E₂]))).2
      ⟨u, u'⟩ α)) (fun _ => leTransEq _ _) hp
  rw [spanUniv4, span6, span6, span6] at this
  have e: ∀ α (γ:ℕ → ℝ → ℝ≥0), (boxSum (Finset.range (j+1)) fun i => D.wtFilt (γ i) (smZMod14 i (g α) ![E₁, E₂])) =
      digitFil D (j+1) γ (natNeEval2 (digitAt p 0 (g α 0)) (digitAt p 0 (g α 1)) E₁ E₂) := fun α γ => spanE fun i hi => by
    rw [zModE14 _ _ _ _ (Finset.mem_range.1 hi)]
    congr 1
    funext ω
    simp [smZMod14, degNeEval]
  rwa [e, e] at this
/-- 构造IsAsymptotic所需见证 -/
theorem matGtAdd2 (hp:3 ≤ p) (h:LocU (pairV E₁ E₂)):IsAsymptotic (APF.RMA.box (truncSum W (j+1) E₁) (truncSum W (j+1) E₂))
    (entF W fun ω => E₁ ω+E₂ ω) (entF W (natNeEval2 1 1 E₁ E₂)) := by
  obtain ⟨D⟩ := nonempModel (W := W)
  have hg:IsUnit (!![1, 1; 0, 1]:Matrix (Fin 2) (Fin 2) (ZMod (p^(j+1)))) := by
    rw [Matrix.isUnit_iff_isUnit_det]; simp
  have one:digitAt p 0 (1:ZMod (p^(j+1))) = 1 := by
    have:Fact (1 < p^(j+1)) := ⟨powBd21 p j⟩
    simp [digitAt, ZMod.val_one]
  have zero:digitAt p 0 (0:ZMod (p^(j+1))) = 0 := by simp [digitAt]
  obtain ⟨u, u', -⟩ := indepIff.1 (zModGt6 h hg)
  have := isUnitEqDom D hp h hg (γ := fun _ => 1) (γ' := 0) (fun _ => IsBddWt.const 1) fun _ => IsBddWt.const 0
  have e:natNeEval2 0 1 E₁ E₂ = E₂ := funext fun ω => by simp [natNeEval2]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one, zero, e] at this
  rw [valEqZero78 D u', valEqZero78 D (indepIff.1 h).2.1, boxEqTop, boxEqTop, spanRange2 u,
    spanRange2 (indepIff.1 (zIffBij one_ne_zero 1 h)).1] at this
  convert this using 2
  funext ω
  simp [degNeEval]
end EtaleCoord
/-- 给出素幂滤过条件 -/
abbrev oneLeOneLeOneLe2 (p j l:ℕ):MAI := coordIdx (p^(j+1)) (evenEmb l)
/-- 由evenFm构造smZMod6 -/
abbrev smZMod6 (p j l:ℕ):MSS → ZMod (p^(j+1)) := evenFm (bVec l:VecPow p j)
/-- 用并定义flatA -/
def flatA (p j a b:ℕ):Finset MAI := {oneLeOneLeOneLe2 p j a} ∪ {oneLeOneLeOneLe2 p j b}
omit [Fact p.Prime] in
/-- 用a=b刻画oneLeOneLeOneLe2 -/
theorem iffPr {a b:ℕ}:oneLeOneLeOneLe2 p j a = oneLeOneLeOneLe2 p j b ↔ a = b :=
  ⟨fun h => evenEmb.injective (congrArg Prod.snd h), fun h => h ▸ rfl⟩
omit [Fact p.Prime] in
/-- 把smZMod6化为coordVar -/
theorem smEqCoord (l:ℕ):smZMod6 p j l = coordVar _ (evenEmb l) := finsuppEqCoord _ l
/-- 化简求reduceP的值 -/
theorem zEqFinsupp (l:ℕ):reduceP (bVec l:VecPow p j) = Finsupp.single l 1 := by
  have:Fact (1 < p^(j+1)) := ⟨powBd21 p j⟩
  simp [reduceP, digitAt, ZMod.val_one]
/-- 化简证reduceP非零 -/
theorem zNeZero2 (l:ℕ):reduceP (bVec l:VecPow p j) ≠ 0 := by simp [zEqFinsupp]
/-- 构造GeneralPositionA所需见证 -/
theorem generalMod2 (l:ℕ):GeneralPositionA {oneLeOneLeOneLe2 p j l} (smZMod6 p j l) :=
  ⟨smZMod15 (zNeZero2 l), smEqCoord (p := p) (j := j) l ▸ coordAuxL (powBd21 p j) _⟩
/-- 化简验证GeneralPositionA -/
theorem generalMod {a b:ℕ} (h:a ≠ b):GeneralPositionA (flatA p j a b) (pairV (smZMod6 p j a) (smZMod6 p j b)) :=
  (generalMod2 a).evalEqZero (generalMod2 b) (by simpa [iffPr] using h)
omit [Fact p.Prime] in
/-- 由flatA推得disjoint3 -/
theorem disjoint3 {a b c d:ℕ} (h:a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d):Disjoint (flatA p j a b) (flatA p j c d) := by
  simp only [flatA, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_singleton, ne_eq, iffPr]
  tauto
/-- 要求SmMat3含topA及inv -/
structure SmMat3 (W:ResGG p) (j d:ℕ) (Ξ hyA2:W.M.F):Prop where
  topA:L2F.IsOpp Ξ hyA2
  inv: ∀ x:W.M.F, IsRenamingInv x → L2F.stepCan Ξ hyA2 x ∧ cPair Ξ x = 0
  two: ∀ a < d, ∀ b < d, a ≠ b → ∀ x y:W.M.F, RenamingDisjoint (flatA p j a b) x → RenamingDisjoint (flatA p j a b) y →
    asymptoticDist Ξ x y = asymptoticDist (APF.RMA.box (truncSum W (j+1) (smZMod6 p j a)) (truncSum W (j+1) (smZMod6 p j b))) x y
  zMod3: ∀ (D:DigMod W) (γ:ℕ → ℝ → ℝ≥0), (∀ i, IsBddWt p (γ i)) → ∀ L, LocU L →
    (∀ i < j+1, DetBy (digitAt p i ∘ L) fun ω (α:Fin d) => digitAt p i (smZMod6 p j α ω)) →
    L2F.stepCan Ξ hyA2 (digitFil D (j+1) γ L)
  neg: ∀ I ⊆ coordIndices (p^(j+1)) evenEmb d, L2F.stepCan Ξ hyA2 (negFil W I)
variable [W.IsDense]
/-- 构造IsPolar所需见证 -/
theorem matCondMat {n:ℕ} {E:MSS → ZMod (p^n)} (hE:LocU E):IsPolar (truncSum W n E) ∧ StabFix E (truncSum W n E) := by
  obtain ⟨D⟩ := nonempModel (W := W)
  obtain ⟨E', -, i⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeE i.symm
  exact (matRange (D := D) hE hB).2.1
/-- 推出∃Ξ hyA2,SmMat3 W j d Ξ hyA2 -/
theorem exSmMod (W:ResGG p) [W.IsDense] (j d:ℕ): ∃ Ξ hyA2, SmMat3 W j d Ξ hyA2 := by
  have hE:LocU fun ω (α:Fin d) => smZMod6 p j α ω := smModGt (1:stabPow p j) Fin.valEmbedding
  have hB:(InrD.cardLeMul (coordIndices (p^(j+1)) evenEmb d)).Is fun ω (α:Fin d) => smZMod6 p j α ω := by
    simpa only [smEqCoord] using rangeGtCoord evenEmb (powBd21 p j) d
  obtain ⟨hyA2, topA, powerSeriesCoeff_13, submoduleMatrix_218, -, zMod3⟩ := exSpanMat2 (W := W) hE hB
  have xiA: ∀ l, IsPolar (truncSum W (j+1) (smZMod6 p j l)) ∧ StabFix (smZMod6 p j l) (truncSum W (j+1) (smZMod6 p j l)) := fun l =>
    matCondMat (generalMod2 l).valE2
  have hFlat: ∀ (D:DigMod W) (γ:ℕ → ℝ → ℝ≥0), (∀ i, IsBddWt p (γ i)) → ∀ L, LocU L →
      (∀ i < j+1, DetBy (ResGeo.digitAt p i ∘ L) fun ω (α:Fin d) => ResGeo.digitAt p i (smZMod6 p j α ω)) →
      L2F.stepCan (spanUniv4 W (j+1) fun α:Fin d => smZMod6 p j α) hyA2 (digitFil D (j+1) γ L) := fun D γ hγ L hL h =>
    (evalIffSmul topA).spanA fun i hi => zMod3 i (Finset.mem_range.1 hi) _
      (((D.eqv _ (hγ i)).evalEqU (hL.comp (zZMod (Finset.mem_range.1 hi)))).mono (h i (Finset.mem_range.1 hi)))
  refine ⟨_, hyA2, topA, fun x hx => ?_, fun a ha b hb hab x y hx hy => ?_, hFlat, fun I hI => ?_⟩
  · have := mat97 topA ⟨powerSeriesCoeff_13.1, powerSeriesCoeff_13.2.monoLeft⟩ ⟨submoduleMatrix_218.1, submoduleMatrix_218.2.monoLeft⟩ hx
    exact ⟨this.1, this.2.1⟩
  · obtain ⟨𝒦, flat, mem, top2⟩ := matCondMem (iffIndep.1 hE).2 fun α:Fin d => xiA α
    let s:Finset (Fin d) := (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩
    have cone:BoxSum 𝒦 := ⟨flat.zero, flat.smul, flat.box⟩
    have hNeA:(⟨b, hb⟩:Fin d) ≠ ⟨a, ha⟩ := by simpa using hab.symm
    have e:Finset.univ = insert ⟨a, ha⟩ (insert ⟨b, hb⟩ s) := by
      rw [Finset.insert_erase (by simpa using hNeA), Finset.insert_erase (Finset.mem_univ _)]
    rw [spanUniv4, e, span4 flat (by simp [s, hNeA.symm]) fun i _ => mem i,
      span4 flat (by simp [s]) fun i _ => mem i,
      ← flat.elimA (mem _) (mem _) (cone.spanA fun i _ => mem i)]
    refine distMes3 (J := s.image fun α:Fin d => oneLeOneLeOneLe2 p j α) ?_ (top2 _ (cone.spanA fun i _ => mem i))
      ((clA _).1.spanA fun α hα => ((generalMod2 α).renamingZ (xiA α).2).mono
        (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hα)))
      ((clA _).1.box _ (((generalMod2 a).renamingZ (xiA a).2).mono Finset.subset_union_left) _
        (((generalMod2 b).renamingZ (xiA b).2).mono Finset.subset_union_right)) hx hy
    simp +contextual [iffPr, s, Fin.ext_iff]
  · obtain ⟨D⟩ := nonempModel (W := W)
    have all:L2F.stepCan _ hyA2 (negFil W (coordIndices (p^(j+1)) evenEmb d)) := (topA.sEqStep _).2 (by
      rw [← oneDisjointEq, ← RMA.BindD.matE15 (topEqZero _) (top4 powerSeriesCoeff_13.2).symm (top4 submoduleMatrix_218.2).symm, topA,
        matEqZero])
    have step: ∀ J ⊆ coordIndices (p^(j+1)) evenEmb d, Disjoint I J →
        L2F.stepCan (spanUniv4 W (j+1) fun α:Fin d => smZMod6 p j α) hyA2 (negFil W (I ∪ J)) →
        L2F.stepCan (spanUniv4 W (j+1) fun α:Fin d => smZMod6 p j α) hyA2 (negFil W I) := fun J => by
      induction J using Finset.induction_on with
      | empty => simp
      | insert n J hn ih =>
        intro sub hd h
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (sub (Finset.mem_insert_self _ _))
        rw [Finset.disjoint_insert_right] at hd
        refine ih ((Finset.subset_insert _ _).trans sub) hd.2 ?_
        rw [(generalMod2 (p := p) (j := j) l).unionE (by simp [hn, hd.1]), ← spanRange2 (D := D) (generalMod2 l).valE2]
        refine (evalIffSmul topA).box _ (hFlat D _ (fun _ => IsBddWt.const 1) _ (generalMod2 l).valE2
          fun i _ _ _ e => congrFun e ⟨l, Finset.mem_range.1 hl⟩) _ ?_
        rwa [Finset.union_assoc, Finset.union_comm J, ← Finset.insert_eq]
    exact step (_ \ I) Finset.sdiff_subset Finset.disjoint_sdiff (by rwa [Finset.union_sdiff_of_subset hI])
end APF.ResGeo.LevelLift
end
end

/- P.M24654 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.LevelLift
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
/-- 由pairV构造smZMod9 -/
abbrev smZMod9 (p j a b:ℕ):MSS → ZMod (p^(j+1)) × ZMod (p^(j+1)) := pairV (smZMod6 p j a) (smZMod6 p j b)
/-- 用复合定义smZMod60 -/
def smZMod60 (p j a b:ℕ) [Fact p.Prime]:MSS → (Fin (j+1) → ZMod p) × (Fin (j+1) → ZMod p) :=
  Prod.map (zMod30 p (j+1)) (zMod30 p (j+1)) ∘ smZMod9 p j a b
/-- 定义smZMod24 -/
def smZMod24 (W:ResGG p) (j m m':ℕ):W.M.F :=
  generalPosition2 W (flatA p j 0 1 ∪ flatA p j m m') (smZMod9 p j 0 1) (smZMod9 p j m m')
/-- 定义smMat2 -/
def smMat2 (W:ResGG p) (j m m':ℕ):W.M.F :=
  generalPosition2 W (flatA p j 0 1 ∪ flatA p j m m') (smZMod60 p j 0 1) (smZMod60 p j m m')
/-- 由APF.RMA.box构造smMat -/
def smMat (j:ℕ) (θ:ℝ≥0) (u:W.M.F) (i:ℕ):W.M.F := (APF.RMA.box u (θ • smZMod24 W j (2*i+2) (2*i+3)))
/-- 由APF.RMA.box构造matMod2 -/
def matMod2 (W:ResGG p) (j:ℕ):W.M.F := (APF.RMA.box (truncSum W (j+1) (smZMod6 p j 0)) (truncSum W (j+1) (smZMod6 p j 1)))
/-- 验证素幂滤过的GeneralPositionA -/
theorem generalMod3 {a b:ℕ} (h:a ≠ b):GeneralPositionA (flatA p j a b) (smZMod60 p j a b) :=
  (generalMod h).bijGtCurve ((zMod30 p (j+1)).prodCongr (zMod30 p (j+1))).bijective
/-- 逐点，把single2化为APF.RMA.box -/
theorem singleEqMod (D:DigMod W) (γ γ':ℕ → ℝ → ℝ≥0) (a b:ℕ):single2 (zMod_16 D γ) (zMod_16 D γ') (smZMod60 p j a b) =
    (APF.RMA.box (digitFil D (j+1) γ (smZMod6 p j a)) (digitFil D (j+1) γ' (smZMod6 p j b))) := by
  rw [single2, zMod_16, zMod_16]
  congr 2 <;> exact funext fun ω => (zMod30 p (j+1)).symm_apply_apply _
omit [Fact p.Prime] in
/-- flatA包含于coordIndices -/
theorem rangeImInc {a b d:ℕ} (ha:a < d) (hb:b < d):flatA p j a b ⊆ coordIndices (p^(j+1)) evenEmb d :=
  Finset.union_subset (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 ha)))
    (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 hb)))
/-- 构造LocU所需见证 -/
theorem addGt2 {Γ:Type} [Fintype Γ] [AddCommGroup Γ] {e e':MSS → Γ} (h:LocU (pairV e e')) :
    LocU (pairV (fun ω => e ω+e' ω) e') :=
  let ⟨u, u', i⟩ := indepIff.1 h
  have sh := Indep.mvPDvdEval u i fun z => Equiv.addRight z
  indepIff.2 ⟨sh.1, u', sh.2⟩
variable [W.IsDense] {d:ℕ} {Ξ hyA2:W.M.F}
/-- 用congrArg₂推出L2F.stepCan -/
theorem SmMat3.smZMod91 (R:SmMat3 W j d Ξ hyA2) {a b:ℕ} (ha:a < d) (hb:b < d) (hab:a ≠ b) :
    L2F.stepCan Ξ hyA2 (entF W (natNeEval2 1 1 (smZMod6 p j a) (smZMod6 p j b))) := by
  obtain ⟨D⟩ := nonempModel (W := W)
  have u := (indepIff.1 (zIffBij one_ne_zero 1 (generalMod (p := p) (j := j) hab).valE2)).1
  rw [← spanRange2 (D := D) u]
  refine R.zMod3 D _ (fun _ => IsBddWt.const 1) _ u fun i hi ω ω' e => ?_
  rw [zModE14 _ _ _ _ hi]
  exact congrArg₂ (fun x y => 1*x+1*y) (congrFun e ⟨a, ha⟩) (congrFun e ⟨b, hb⟩)
omit [W.IsDense] in
/-- 构造L2F.stepCan所需见证 -/
theorem SmMat3.smZMod35 (R:SmMat3 W j d Ξ hyA2) (D:DigMod W) {γ:ℕ → ℝ → ℝ≥0} (hγ: ∀ i, IsBddWt p (γ i)) {a:ℕ}
    (ha:a < d):L2F.stepCan Ξ hyA2 (digitFil D (j+1) γ (smZMod6 p j a)) :=
  R.zMod3 D γ hγ _ (generalMod2 a).valE2 fun _ _ _ _ e => congrFun e ⟨a, ha⟩
/-- 由单调性验证IsAsymptotic -/
theorem SmMat3.smModGt11 (R:SmMat3 W j d Ξ hyA2) (hp:3 ≤ p) {a b:ℕ} (ha:a < d) (hb:b < d) (hab:a ≠ b) :
    IsAsymptotic Ξ (entF W fun ω => smZMod6 p j a ω+smZMod6 p j b ω) (entF W (natNeEval2 1 1 (smZMod6 p j a) (smZMod6 p j b))) := by
  have g := generalMod (p := p) (j := j) hab
  have on: ∀ {Z:MSS → ZMod (p^(j+1))}, DetBy Z (smZMod9 p j a b) → RenamingDisjoint (flatA p j a b) (entF W Z) := fun f =>
    g.renamingZ ((smMat3 (g.valE2.1.rootConjecture f)).mono f)
  exact (R.two a ha b hb hab _ _ (on (dependsGt (smZMod9 p j a b) fun x => x.1+x.2))
    (on (dependsGt (smZMod9 p j a b) fun x => (zMod30 p _).symm (1 • zMod30 p _ x.1+1 • zMod30 p _ x.2)))).trans
    (matGtAdd2 hp g.valE2)
/-- 用opTgt推出IsAsymptotic -/
theorem SmMat3.smZMod89 (R:SmMat3 W j d Ξ hyA2) (hp:3 ≤ p) {m m':ℕ} (hm:2 ≤ m ∧ 2 ≤ m' ∧ m ≠ m') (hd:m < d ∧ m' < d)
    {u b:W.M.F} (hu:StabFix (smZMod9 p j 0 1) u) (hb:StabFix (smZMod9 p j 0 1) b) (cardFac:L2F.stepCan Ξ hyA2 b)
    (opTgt:IsAsymptotic (matMod2 W j) u b) (θ:ℝ≥0) :
    IsAsymptotic Ξ (APF.RMA.box u (θ • smZMod24 W j m m')) (APF.RMA.box b (θ • smMat2 W j m m')) ∧ L2F.stepCan Ξ hyA2 (APF.RMA.box b (θ • smMat2 W j m m')) := by
  have g₀ := generalMod (p := p) (j := j) zero_ne_one
  have g₁ := generalMod (p := p) (j := j) hm.2.2
  have disjointSpan:Disjoint (flatA p j 0 1) (flatA p j m m') := disjoint3 (by omega)
  have g := g₀.evalEqZero g₁ disjointSpan
  have cone := evalIffSmul R.topA
  let A:MSS → _ := fun ω => smZMod9 p j 0 1 ω+smZMod9 p j m m' ω
  let A':MSS → _ := fun ω => smZMod60 p j 0 1 ω+smZMod60 p j m m' ω
  obtain ⟨powMemMem, -, iA⟩ := indepIff.1 (addGt2 (smHA g.valE2))
  obtain ⟨hNegNeZero, -, hIndep7⟩ := indepIff.1 (addGt2 (smHA ((generalMod3 zero_ne_one).evalEqZero (generalMod3 hm.2.2) disjointSpan).valE2))
  simp only [add_comm (smZMod9 p j m m' _)] at powMemMem iA
  simp only [add_comm (smZMod60 p j m m' _)] at hNegNeZero hIndep7
  replace hIndep7:Indep A' (smZMod9 p j 0 1) := hIndep7.mono (fun _ _ e => e) fun _ _ e =>
    ((zMod30 p (j+1)).prodCongr (zMod30 p (j+1))).injective e
  have eA := entropyindep (W := W) (indepGt5 powMemMem).2.2
  have hComapEqHB:LocU (pairV (natNeEval2 1 1 (smZMod6 p j 0) (smZMod6 p j m)) (natNeEval2 1 1 (smZMod6 p j 1) (smZMod6 p j m'))) := by
    convert hNegNeZero.comp (uniqueSymmApply ((zMod30 p (j+1)).symm.prodCongr (zMod30 p (j+1)).symm)) using 1
    funext ω
    simp [natNeEval2, smZMod60]
  have eB := entropyindep (W := W) (indepIff.1 hComapEqHB).2.2
  have factorialBoundTransEq:entF W A' = (APF.RMA.box (entF W (natNeEval2 1 1 (smZMod6 p j 0) (smZMod6 p j m))) (entF W (natNeEval2 1 1 (smZMod6 p j 1) (smZMod6 p j m')))) := by
    rw [← eB.1]
    refine leBdEq (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simpa [A', natNeEval2, smZMod60] using e
  have k₀ := R.smZMod91 (a := 0) (by omega) hd.1 (by omega)
  have k₁ := R.smZMod91 (a := 1) (by omega) hd.2 (by omega)
  have powEqMul:L2F.stepCan Ξ hyA2 (θ • entF W A') := cone.smul θ _ (factorialBoundTransEq ▸ cone.box _ k₀ _ k₁)
  have hTransformedPair:IsAsymptotic Ξ (entF W A) (entF W A') := by
    rw [factorialBoundTransEq, show entF W A = _ from eA.1]
    exact (mat107 R.topA k₀ k₁ (R.smModGt11 hp (by omega) hd.1 (by omega)) (R.smModGt11 hp (by omega) hd.2 (by omega))).2
      (eB.2.trans eA.2.symm).le
  have nu:IsAsymptotic Ξ u b := by
    rw [IsAsymptotic, R.two 0 (by omega) 1 (by omega) zero_ne_one _ _ (g₀.renamingZ hu) (g₀.renamingZ hb)]
    exact opTgt
  have n₁:IsAsymptotic Ξ (APF.RMA.box u (θ • entF W A)) (APF.RMA.box b (θ • entF W A')) := (mat107 R.topA cardFac powEqMul nu (sfGe hTransformedPair θ)).2 (by
    rw [matE2, matE2, matE, matE u, matEqZero3 iA (matH powMemMem.1) (smMat3 powMemMem.1) hu,
      matEqZero3 hIndep7 (matH hNegNeZero.1) (smMat3 hNegNeZero.1) hb])
  set B := InrD.cardLeMul (flatA p j 0 1 ∪ flatA p j m m')
  have specA:DetBy A (pairV (smZMod9 p j 0 1) (smZMod9 p j m m')) := dependsGt (pairV _ _) fun x => x.1+x.2
  have hFixE:DetBy A' (pairV (smZMod9 p j 0 1) (smZMod9 p j m m')) :=
    dependsGt (pairV _ _) fun x => Prod.map (zMod30 p _) (zMod30 p _) x.1+Prod.map (zMod30 p _) (zMod30 p _) x.2
  have ou:B.sr3 u := sr29 g.is (hu.mono (smInj _ _))
  have rangeLeStar:B.sr3 b := sr29 g.is (hb.mono (smInj _ _))
  have smulVecMul:B.sr3 (entF W A) := sr29 g.is ((smMat3 powMemMem.1).mono specA)
  have hSrEqMono:B.sr3 (entF W A') := sr29 g.is ((smMat3 hNegNeZero.1).mono hFixE)
  have topEquivFin:L2F.stepCan Ξ hyA2 (B.exAlgClos W) := by
    rw [oneDisjointEq]
    exact R.neg _ (Finset.union_subset (rangeImInc (by omega) (by omega)) (rangeImInc hd.1 hd.2))
  have kt:L2F.stepCan Ξ hyA2 (B.top W) := by
    obtain ⟨D⟩ := nonempModel (W := W)
    have instFintypeAux: ∀ a < d, L2F.stepCan Ξ hyA2 (entF W (smZMod6 p j a)) := fun a ha =>
      spanRange2 (D := D) (generalMod2 (p := p) (j := j) a).valE2 ▸ R.smZMod35 D (fun _ => IsBddWt.const 1) ha
    rw [g.is.top, (entropyindep (g₀.pEqZero g₁ disjointSpan)).1, (entropyindep (indepIff.1 g₀.valE2).2.2).1,
      (entropyindep (indepIff.1 g₁.valE2).2.2).1]
    exact cone.box _ (cone.box _ (instFintypeAux 0 (by omega)) _ (instFintypeAux 1 (by omega))) _ (cone.box _ (instFintypeAux m hd.1) _ (instFintypeAux m' hd.2))
  have k₂ := cone.box _ cardFac _ powEqMul
  rw [smZMod24, smMat2, generalPosition2, generalPosition2, ← oneDisjointEq, boxElimEq ou smulVecMul, boxElimEq rangeLeStar hSrEqMono]
  refine ⟨(mat107 R.topA k₂ (cone.smul θ _ topEquivFin) n₁ (leTransEq _ _)).2 ?_, cone.box _ k₂ _ (cone.smul θ _ topEquivFin)⟩
  have h₁ := matBd28 (x := (APF.RMA.box u (θ • entF W A))) R.topA k₂ kt
  have h₂:_+_ = _ := top4 ((subrIsCl B).1.box _ ou _ ((subrIsCl B).1.smul θ _ smulVecMul))
  have h₃:_+_ = _ := top4 ((subrIsCl B).1.box _ rangeLeStar _ ((subrIsCl B).1.smul θ _ hSrEqMono))
  rw [n₁, zero_mul, add_zero] at h₁
  rw [matE2, matE2]
  exact mul_le_mul_of_nonneg_left (by linarith) θ.2
omit [W.IsDense] in
/-- 由单调性验证RenamingDisjoint -/
theorem boxZeroNeOne {u:W.M.F} (hu:StabFix (smZMod9 p j 0 1) u) (θ:ℝ≥0) (i:ℕ) :
    RenamingDisjoint (flatA p j 0 1 ∪ flatA p j (2*i+2) (2*i+3)) (smMat j θ u i) :=
  (clA _).1.box _ (((generalMod zero_ne_one).renamingZ hu).mono Finset.subset_union_left) _
    ((clA _).1.smul θ _
      (clBox (generalMod zero_ne_one) (generalMod (by omega)) (disjoint3 (by omega))))
/-- 选取C控制0 -/
theorem logLeRk3 (D:DigMod W) (hp:3 ≤ p) {γ γ':ℕ → ℝ → ℝ≥0} (hγ: ∀ i, IsBddWt p (γ i)) (hγ': ∀ i, IsBddWt p (γ' i))
    (θ:ℝ≥0) {u ξ:W.M.F} (hu:StabFix (smZMod9 p j 0 1) u)
    (opTgt:IsAsymptotic (matMod2 W j) u (APF.RMA.box (digitFil D (j+1) γ (smZMod6 p j 0)) (digitFil D (j+1) γ' (smZMod6 p j 1))))
    (hξ:ξ = (APF.RMA.box (digitFil D (j+1) (γ-fun _ _ => θ) (smZMod6 p j 0)) (digitFil D (j+1) (γ'-fun _ _ => θ) (smZMod6 p j 1)))) :
    ∃ C:ℝ, ∀ m N:ℕ, ∃ r, 0 ≤ r ∧ radius (grpOver (fun i => smMat j θ u (m+i)) N)^2+r^2 ≤ radius ξ^2+C/(N+1) ∧
      ∀ x, RenamingDisjoint (flatA p j 0 1) x →
        asymptoticDist (matMod2 W j) x ξ ≤ dist x (grpOver (fun i => smMat j θ u (m+i)) N)+r + √(C/(N+1)) := by
  have g₀ := generalMod (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, -⟩ := indepIff.1 g₀.valE2
  have data := (zMod64 (n := j+1) D hγ θ).single2 (zMod64 (n := j+1) D hγ' θ)
  have pos: ∀ {γ:ℕ → ℝ → ℝ≥0}, (∀ i, IsBddWt p (γ i)) → ∀ i, IsBddWt p ((γ-fun _ _ => θ:ℕ → ℝ → ℝ≥0) i) :=
    fun hγ i => (hγ i).midFldGt measurable_const
  have low: ∀ {γ:ℕ → ℝ → ℝ≥0}, (∀ i, IsBddWt p (γ i)) → ∀ i, IsBddWt p ((γ ⊓ fun _ _ => θ) i) :=
    fun hγ i => (hγ i).min measurable_const
  have split: ∀ γ:ℕ → ℝ → ℝ≥0, (γ-fun _ _ => θ)+(γ ⊓ fun _ _ => θ) = γ := fun γ => by
    funext i μ
    exact tsub_add_min
  have hSmEqPos:StabFix (smZMod9 p j 0 1) ξ := hξ ▸ smMat18 (spanRange5 (pos hγ)).eqv (spanRange5 (pos hγ')).eqv g₀.valE2
  have evalIdentity := (addEqMat D (pos hγ) (pos hγ') (low hγ) (low hγ') g₀.valE2).1
  rw [split, split, ← hξ, ← singleEqMod D (γ ⊓ _)] at evalIdentity
  have hip:θ*cPair ξ (entF W (smZMod60 p j 0 1)) ≤
      cPair ξ (single2 (zMod_16 D (γ ⊓ fun _ _ => θ)) (zMod_16 D (γ' ⊓ fun _ _ => θ)) (smZMod60 p j 0 1)) := by
    have one: ∀ {γ:ℕ → ℝ → ℝ≥0}, (∀ i, IsBddWt p (γ i)) → ∀ {L:MSS → ZMod (p^(j+1))}, LocU L →
        cPair (digitFil D _ (γ-fun _ _ => θ) L) (digitFil D _ (fun _ _ => θ) L) =
          cPair (digitFil D _ (γ-fun _ _ => θ) L) (digitFil D _ (γ ⊓ fun _ _ => θ) L) := fun {γ} hγ L hL => by
      rw [(spanRange (pos hγ) (fun _ => IsBddWt.const θ) 1 hL).2.2, (spanRange (pos hγ) (low hγ) 1 hL).2.2]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun μ => ?_)
      rcases le_total (γ i μ) θ with h | h <;> simp [h, tsub_eq_zero_of_le]
    rw [← matE2, leBdEq (Z := smZMod60 p j 0 1) (Z' := smZMod9 p j 0 1) (dependsGt _ _) fun _ _ e =>
        ((zMod30 p (j+1)).prodCongr (zMod30 p (j+1))).injective e,
      (entropyindep (indepIff.1 g₀.valE2).2.2).1, boxE, ← constGt2 D θ u₀, ← constGt2 D θ u₁, singleEqMod, hξ,
      (addEqMat D (pos hγ) (pos hγ') (low hγ) (low hγ') g₀.valE2).2,
      (addEqMat D (pos hγ) (pos hγ') (fun _ => IsBddWt.const θ) (fun _ => IsBddWt.const θ) g₀.valE2).2,
      one hγ u₀, one hγ' u₁]
  refine ⟨radius (single2 (zMod_16 D ((fun _ _ => θ)-γ)) (zMod_16 D ((fun _ _ => θ)-γ')) (smZMod60 p j 0 1))^2, fun m N => ?_⟩
  obtain ⟨Ξ, hyA2, R⟩ := exSmMod W j (2*(m+N)+4)
  obtain ⟨b₁, b₂⟩ := data.grpOver (generalMod3 zero_ne_one) (J := fun i => flatA p j (2*(m+i)+2) (2*(m+i)+3))
    (fun i => generalMod3 (by omega)) (fun i => disjoint3 (by omega)) (fun i i' h => disjoint3 (by omega))
    (hSmEqPos.mono fun _ _ e => ((zMod30 p (j+1)).prodCongr (zMod30 p (j+1))).injective e) hip N
  rw [← evalIdentity] at b₁ b₂
  have cone := evalIffSmul R.topA
  have step := fun i => R.smZMod89 hp (m := 2*(m+min i N)+2) (m' := 2*(m+min i N)+3) (by omega)
    (by omega) hu (smMat18 (spanRange5 hγ).eqv (spanRange5 hγ').eqv g₀.valE2)
    (cone.box _ (R.smZMod35 D hγ (by omega)) _ (R.smZMod35 D hγ' (by omega))) opTgt θ
  have d3 := grpBd2 R.topA (fun i => (step i).2) (fun i => (step i).1) N
  rw [unfoldEqEq (v := fun i => smMat j θ u (m+i)) fun i hi => by rw [min_eq_left hi, smMat],
    unfoldEqEq (u := fun i => (APF.RMA.box _ (θ • smMat2 W j _ _))) fun i hi => by rw [min_eq_left hi]] at d3
  refine ⟨_, distMesNonneg _ _ _, d3.trans b₁, fun x hx => ?_⟩
  rw [matMod2, ← R.two 0 (by omega) 1 (by omega) zero_ne_one _ _ hx (g₀.renamingZ hSmEqPos), add_assoc]
  exact (distMesBd _ _ _ _).trans (add_le_add (distLeDist _ _ _) ((distMesBd _ _ _ _).trans
    (add_le_add le_rfl ((distLeDist _ _ _).trans (Real.le_sqrt_of_sq_le b₂)))))
end APF.ResGeo.LevelLift
end
end

/- P.M67855 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.LevelLift
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
section Frames
omit [Fact p.Prime]
/-- 用互逆线性映射给出同构 -/
def mvPDvdEval (p j:ℕ) {a b c d:ℕ} (h:a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d):stabPow p j :=
  let t:VecPow p j →ₗ[ZMod (p^(j+1))] VecPow p j :=
    (Finsupp.lapply a).smulRight (bVec b)+(Finsupp.lapply c).smulRight (bVec d)
  have tt: ∀ x, t (t x) = 0 := fun x => by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1+t) (1-t) (LinearMap.ext fun x => by simp [tt]) (LinearMap.ext fun x => by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn => by
      simp [t, (max_lt_iff.1 hn).1.ne, (max_lt_iff.1 hn).2.ne]⟩
/-- 展开证核对mvPDvdEval与和相等 -/
theorem submSubfldId {a b c d:ℕ} (h:a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) (x:VecPow p j) :
    (mvPDvdEval p j h).1 x = x+(x a • bVec b+x c • bVec d) := rfl
/-- 组合stabPow数据得到finsuppCongr -/
def finsuppCongr (p j a b:ℕ):stabPow p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn => by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩
/-- 核对finsuppCongr与bVec相等 -/
theorem equivE (a b l:ℕ):(finsuppCongr p j a b).1 (bVec l) = bVec (Equiv.swap a b l) := by simp [finsuppCongr]
/-- 由mvPDvdEval构造sgZMod7 -/
def sgZMod7 (p j i:ℕ):stabPow p j := mvPDvdEval p j (a := 2*i+2) (b := 0) (c := 2*i+3) (d := 1) (by omega)
/-- 由mvPDvdEval构造sgZMod12 -/
def sgZMod12 (p j i:ℕ):stabPow p j := mvPDvdEval p j (a := 0) (b := 2*i+2) (c := 1) (d := 2*i+3) (by omega)
/-- 用积定义sgZMod13 -/
def sgZMod13 (p j i:ℕ):stabPow p j := finsuppCongr p j 0 (2*i+2)*finsuppCongr p j 1 (2*i+3)
/-- 推出column (g*h) l=g.1 (column h l) -/
theorem rkIdId (g h:stabPow p j) (l:ℕ):column (g*h) l = g.1 (column h l) := rfl
/-- 推出column (sgZMod7 p j i) l=bVec l -/
theorem rkEqSF (i:ℕ):column (sgZMod7 p j i) (2*i+2) = bVec 0+bVec (2*i+2) ∧
    column (sgZMod7 p j i) (2*i+3) = bVec 1+bVec (2*i+3) ∧
    ∀ l, l ≠ 2*i+2 → l ≠ 2*i+3 → column (sgZMod7 p j i) l = bVec l :=
  ⟨by rw [add_comm (bVec 0)]; simp [sgZMod7, submSubfldId], by rw [add_comm (bVec 1)]; simp [sgZMod7, submSubfldId], fun l h h' => by
    simp [sgZMod7, submSubfldId, h.symm, h'.symm]⟩
/-- 将column值化为bVec l -/
theorem rkEqSF3 (i:ℕ):column (sgZMod12 p j i) 0 = bVec 0+bVec (2*i+2) ∧ column (sgZMod12 p j i) 1 = bVec 1+bVec (2*i+3) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → column (sgZMod12 p j i) l = bVec l :=
  ⟨by simp [sgZMod12, submSubfldId], by simp [sgZMod12, submSubfldId], fun l h h' => by
    simp [sgZMod12, submSubfldId, h.symm, h'.symm]⟩
/-- 将column值化为bVec l -/
theorem rkEqSF2 (i:ℕ):column (sgZMod13 p j i) 0 = bVec (2*i+2) ∧ column (sgZMod13 p j i) 1 = bVec (2*i+3) ∧
    column (sgZMod13 p j i) (2*i+2) = bVec 0 ∧ column (sgZMod13 p j i) (2*i+3) = bVec 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2*i+2 → l ≠ 2*i+3 → column (sgZMod13 p j i) l = bVec l := by
  simp +contextual [sgZMod13, rkIdId, equivE, Equiv.swap_apply_def]
end Frames
/-- 将moveVar值化为evenFm (g.1 a) -/
theorem locEqMod (g:stabPow p j) (a:VecPow p j):moveVar (stabRenaming _ evenEmb g) (evenFm a) = evenFm (g.1 a) := matZModE2 evenEmb (powBd21 p j) g a
/-- 组合InrD数据得到matZMod2 -/
def matZMod2 (g:stabPow p j) (a b:ℕ):InrD := ⟨stabRenaming _ evenEmb g, flatA p j a b⟩
/-- 由Is推得smRk5 -/
theorem smRk5 (g:stabPow p j) {a b:ℕ} (h:a ≠ b):(matZMod2 g a b).Is (pairV (evenFm (column g a)) (evenFm (column g b))) := by
  rw [InrD.Is, ← locEqMod, ← locEqMod]
  exact (setoidEqInr (stabRenaming _ evenEmb g) (smZMod9 p j a b)).trans (congrArg _ (generalMod h).is)
/-- 把exAlgClos化为APF.RMA.box -/
theorem matTopEq (g:stabPow p j) {a b:ℕ} (h:a ≠ b) :
    (matZMod2 g a b).exAlgClos W = (APF.RMA.box ((matMod evenEmb g a).exAlgClos W) ((matMod evenEmb g b).exAlgClos W)) :=
  (ar8 (stabRenaming _ evenEmb g) (by simpa [iffPr] using h)).topE.2.1
/-- 改写验证LocU -/
theorem smRk (g:stabPow p j) {a b:ℕ} (h:a ≠ b):LocU (pairV (evenFm (column g a)) (evenFm (column g b))) := by
  rw [← locEqMod, ← locEqMod]
  exact (generalMod h).valE2.locA _
/-- 把exAlgClos化为smZMod24 -/
theorem sgZEqMod (i:ℕ):(matZMod2 (sgZMod7 p j i) 0 1).exAlgClos W = smZMod24 W j (2*i+2) (2*i+3) := by
  have suppAlg:Renaming (stabRenaming _ evenEmb (sgZMod7 p j i)).1 (flatA p j 0 1 ∪ flatA p j (2*i+2) (2*i+3)) := by
    refine (renamingGt evenEmb (powBd21 p j) (s := {2*i+2, 2*i+3}) fun l hl =>
      (rkEqSF i).2.2 l (fun e => hl (by simp [e])) fun e => hl (by simp [e])).mono ?_
    have s₁ := Finsupp.support_add (g₁ := (bVec 0:VecPow p j)) (g₂ := bVec (2*i+2))
    have s₂ := Finsupp.support_add (g₁ := (bVec 1:VecPow p j)) (g₂ := bVec (2*i+3))
    have s₃ := fun l:ℕ => Finsupp.support_single_subset (a := l) (b := (1:ZMod (p^(j+1))))
    rw [← (rkEqSF i).1] at s₁
    rw [← (rkEqSF i).2.1] at s₂
    intro n hn
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hn
    obtain ⟨l, rfl | rfl, rfl⟩ | ⟨l, ⟨_, rfl | rfl, hl⟩, rfl⟩ := hn
    · simp [flatA]
    · simp [flatA]
    · rcases Finset.mem_union.1 (s₁ hl) with h | h <;> simp [flatA, Finset.mem_singleton.1 (s₃ _ h)]
    · rcases Finset.mem_union.1 (s₂ hl) with h | h <;> simp [flatA, Finset.mem_singleton.1 (s₃ _ h)]
  have s := (ar8 (stabRenaming _ evenEmb (sgZMod7 p j i))
    (disjoint3 (p := p) (j := j) (a := 0) (b := 1) (c := 2*i+2) (d := 2*i+3) (by omega))).topE (W := W)
  rw [matZMod2, s.2.2, ← matZMod2, (smRk5 _ (by omega)).top,
    InrD.subBackEq (B := ⟨_, _⟩) (B' := InrD.cardLeMul _) suppAlg.valBdE.2,
    oneDisjointEq, (rkEqSF i).1, (rkEqSF i).2.1, evenFm, evenFm, fmEqSym, fmEqSym]
  rfl
/-- 改写证整数运算证明sgMod -/
theorem sgMod (i:ℕ):(matZMod2 (sgZMod7 p j i) 0 1).Is (smZMod9 p j 0 1) := by
  have := smRk5 (sgZMod7 p j i) zero_ne_one
  rwa [(rkEqSF i).2.2 0 (by omega) (by omega), (rkEqSF i).2.2 1 (by omega) (by omega)] at this
/-- 逐点证coordVar的等价判据 -/
theorem coordIff {q:ℕ} (hq:2 ≤ q) (l:ℕ) (x y:MSS):coordVar q l x = coordVar q l y ↔ x (coordIdx q l) = y (coordIdx q l) := by
  have:Setoid.ker (coordVar q l) x y ↔ coordPart {coordIdx q l} x y := by rw [coordAuxL hq l]; rfl
  exact this.trans ⟨fun e => congrFun e ⟨_, Finset.mem_singleton_self _⟩,
    fun e => funext fun ⟨n, hn⟩ => by obtain rfl := Finset.mem_singleton.1 hn; exact e⟩
/-- 把evalEqFderiv化为outsidePartL -/
theorem sgBdEq {g:stabPow p j} {m m':ℕ} (hm:2 ≤ m ∧ 2 ≤ m') (h₀:column g m = bVec 0) (h₁:column g m' = bVec 1)
    (h: ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → column g l = bVec l):(matZMod2 g 0 1).evalEqFderiv = outsidePartL (flatA p j m m') := by
  obtain ⟨d, hd⟩ := (stabGL.atTopSg g).exists
  have suppAlg := (renamingMod evenEmb (powBd21 p j) hd).fderivE
  ext x y
  have named: ∀ l l', column g l = bVec l' → ((stabRenaming _ evenEmb g).1.symm x (oneLeOneLeOneLe2 p j l) = (stabRenaming _ evenEmb g).1.symm y (oneLeOneLeOneLe2 p j l) ↔
      x (oneLeOneLeOneLe2 p j l') = y (oneLeOneLeOneLe2 p j l')) := fun l l' e => by
    rw [← coordIff (powBd21 p j), ← coordIff (powBd21 p j), ← smEqCoord, ← smEqCoord]
    have := locEqMod g (bVec l)
    rw [show g.1 (bVec l) = bVec l' from e] at this
    rw [smZMod6, smZMod6, ← this]
    rfl
  have other: ∀ n, (∀ l, oneLeOneLeOneLe2 p j l ≠ n) → ∀ z, (stabRenaming _ evenEmb g).1.symm z n = z n := fun n hn z =>
    congrFun (suppAlg.1 z) ⟨n, fun h => let ⟨l, _, e⟩ := Finset.mem_image.1 h; hn l e⟩
  have signE: ∀ a b n, (∀ l, oneLeOneLeOneLe2 p j l ≠ n) → n ∉ flatA p j a b := fun a b n hn h =>
    (Finset.mem_union.1 h).elim (fun e => hn a (Finset.mem_singleton.1 e).symm) fun e =>
      hn b (Finset.mem_singleton.1 e).symm
  have mem: ∀ a b l, oneLeOneLeOneLe2 p j l ∉ flatA p j a b ↔ l ≠ a ∧ l ≠ b := fun a b l => by simp [flatA, iffPr]
  refine ⟨fun e => funext fun n => ?_, fun e => funext fun n => ?_⟩ <;> obtain ⟨n, hn⟩ := n <;>
    by_cases hl: ∀ l, oneLeOneLeOneLe2 p j l ≠ n
  · exact (other n hl x).symm.trans ((congrFun e ⟨n, signE 0 1 n hl⟩).trans (other n hl y))
  · obtain ⟨l, rfl⟩: ∃ l, oneLeOneLeOneLe2 p j l = n := by simpa using hl
    have hn := (mem _ _ _).1 hn
    rcases eq_or_ne l 0 with rfl | l₀
    · exact (named m 0 h₀).1 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    rcases eq_or_ne l 1 with rfl | l₁
    · exact (named m' 1 h₁).1 (congrFun e ⟨_, (mem  _ _ _).2 (by omega)⟩)
    · exact (named l l (h l l₀ l₁ hn.1 hn.2)).1     (congrFun e ⟨_, (mem _ _ _).2 ⟨l₀, l₁⟩⟩)
  · exact (other n hl x).trans ((congrFun e ⟨n, signE m m' n hl⟩).trans (other n hl y).symm)
  · obtain ⟨l, rfl⟩: ∃ l, oneLeOneLeOneLe2 p j l = n := by simpa using hl
    have hn := (mem _ _ _).1 hn
    rcases eq_or_ne l m with rfl | l₀
    · exact (named l 0 h₀).2 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    rcases eq_or_ne l m' with rfl | l₁
    · exact (named l 1 h₁).2 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    · exact (named l l (h l hn.1 hn.2 l₀ l₁)).2     (congrFun e ⟨_, (mem _ _ _).2 ⟨l₀, l₁⟩⟩)
omit [Fact p.Prime] in
/-- 选取m满足Disjoint -/
theorem atTopE (I:Finset MAI): ∃ m, ∀ i ≥ m, Disjoint (flatA p j (2*i+2) (2*i+3)) I := by
  refine ⟨I.sup Prod.snd, fun i hi => ?_⟩
  have: ∀ l, i < l → oneLeOneLeOneLe2 p j l ∉ I := fun l hl h => by
    have:2*l ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) h
    omega
  simp [flatA, this (2*i+2) (by omega), this (2*i+3) (by omega)]
/-- 分情形，将AddIsFm化为数乘 -/
theorem finsupp8 (g:stabPow p j) (a:ℕ) (θ:ℝ≥0) :
    AddIsFm W evenEmb g (Finsupp.single a (-(θ:ℝ))) = θ • (matMod evenEmb g a).exAlgClos W := by
  rcases eq_or_ne θ 0 with rfl | h
  · simp [AddIsFm, boxSum]
  · rw [AddIsFm, Finsupp.support_single _ (by simpa using h), span9 (Finset.mem_singleton_self a) (by simp)]
    simp [subMemL, Real.toNNReal_of_nonpos]
/-- 用有限和定义finsuppSingle6 -/
def finsuppSingle6 (s:Finset ℕ) (ϱ:ℝ≥0):ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ:ℝ)
/-- 化简求finsuppSingle6的值 -/
theorem finsuppSingleE2 (s:Finset ℕ) (ϱ:ℝ≥0) (i:ℕ):finsuppSingle6 s ϱ i = if i ∈ s then (ϱ:ℝ) else 0 := by
  simp [finsuppSingle6, Finsupp.finsetSum_apply, Finsupp.single_apply]
/-- 将finsuppSingle6化为和 -/
theorem finsuppEqFinsupp {a b:ℕ} (h:a ≠ b) (ϱ:ℝ≥0):finsuppSingle6 {a, b} ϱ = Finsupp.single a (ϱ:ℝ)+Finsupp.single b (ϱ:ℝ) :=
  Finset.sum_pair h
/-- 取所给向量张成的子模 -/
abbrev smSMon (g:stabPow p j) (s:Finset ℕ) := Submodule.span (ZMod (p^(j+1))) (column g '' s)
omit [Fact p.Prime] in
/-- 化简核对smSMon的等式 -/
theorem coePairEq {g g':stabPow p j} {a b a' b':ℕ} (h:column g a = column g' a') (h':column g b = column g' b') :
    smSMon g {a, b} = smSMon g' {a', b'} := by simp only [smSMon, Finset.coe_pair, Set.image_pair, h, h']
omit [Fact p.Prime] in
/-- 按定义得column g l∈smSMon g s -/
theorem evalIffValBd (g:stabPow p j) {s:Finset ℕ} {l:ℕ} (h:l ∈ s):column g l ∈ smSMon g s := Submodule.subset_span ⟨l, h, rfl⟩
omit [Fact p.Prime] in
/-- 按定义得smSMon g s=smSMon g' s' -/
theorem rangeEqEval {g g':stabPow p j} {s s':Finset ℕ} (h: ∀ l ∈ s, column g l ∈ smSMon g' s') (h': ∀ l ∈ s', column g' l ∈ smSMon g s) :
    smSMon g s = smSMon g' s' :=
  le_antisymm (Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl))
    (Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h' l hl))
/-- 用闭包定义prodMapA -/
def prodMapA (G:PPF W j) (g:stabPow p j) (s:Finset ℕ) (ϱ:ℝ≥0):Set W.M.F := closure {x | AtTopMat G g (finsuppSingle6 s ϱ) x}
/-- 素幂滤过中有x∈sub15 G g -/
theorem prodMapA.uMem {G:PPF W j} {g:stabPow p j} {s:Finset ℕ} {ϱ:ℝ≥0} {x:W.M.F} (h:x ∈ prodMapA G g s ϱ):x ∈ sub15 G g :=
  closure_mono (fun _ hx => by exact ⟨_, hx⟩) h
/-- 素幂滤过中有x∈sub15 G g -/
theorem xMem3 {G:PPF W j} {g:stabPow p j} {β:ℕ →₀ ℝ} {x:W.M.F} (h:AtTopMat G g β x):x ∈ sub15 G g :=
  subset_closure ⟨_, h⟩
variable [W.IsDense] {D:DigMod W} {η l:ℝ} (h:WinOK p η l) {G:PPF W j} (hG:IsGoodRule D η l j G)
  {g g':stabPow p j} {s s':Finset ℕ} {ϱ:ℝ≥0} {x y:W.M.F}
include h hG
omit h hG in
/-- 由同余性传递AtTopMat条件 -/
theorem finsuppSingle5 (e:smSMon g s = smSMon g' s') (hx:AtTopMat G g (finsuppSingle6 s ϱ) x):AtTopMat G g' (finsuppSingle6 s' ϱ) x :=
  hx.congr (onesFinsuppEq (W := W) g g' s s' e ϱ _ _ (finsuppSingleE2 s ϱ) (finsuppSingleE2 s' ϱ))
omit h hG in
/-- 推出x∈prodMapA G g' s' ϱ -/
theorem prodMapA.eval2 (e:smSMon g s = smSMon g' s') (hx:x ∈ prodMapA G g s ϱ):x ∈ prodMapA G g' s' ϱ :=
  closure_mono (fun _ hx => finsuppSingle5 e hx) hx
/-- 数乘属于prodMapA -/
theorem prodMapA.move (hx:x ∈ prodMapA G g s ϱ) (g':stabPow p j):stabRenaming _ evenEmb g' • x ∈ prodMapA G (g'*g) s ϱ :=
  map_mem_closure (isometry_smul _ (stabRenaming _ evenEmb g')).continuous hx fun _ hx => hx.move h hG g'
/-- 改写证APF.RMA.box属于prodMapA -/
theorem prodMapA.box (hd:Disjoint s s') (hx:x ∈ prodMapA G g s ϱ) (hy:y ∈ prodMapA G g s' ϱ):(APF.RMA.box x y) ∈ prodMapA G g (s ∪ s') ϱ :=
  map_mem_closure₂ (f := APF.RMA.box) contGt hx hy fun _ hx _ hy => by
    rw [Set.mem_ofPred_eq, finsuppSingle6, Finset.sum_union hd]
    exact hx.box h hG hy
end APF.ResGeo.LevelLift
end
end

/- P.M26109 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j d:ℕ}
namespace SuppIsDns
/-- 整数运算证明rangeImNe -/
theorem rangeImNe (q l l':ℕ):coordIdx q (evenEmb l) ≠ coordIdx q (smMod4 l') := fun e => by
  have:2*l = 2*l'+1 := congrArg Prod.snd e
  omega
/-- coordIdx不属于coordIndices -/
theorem rangeNotMem {q:ℕ} (l:ℕ):coordIdx q (smMod4 l) ∉ coordIndices q evenEmb d := fun h =>
  let ⟨l', _, e⟩ := Finset.mem_image.1 h
  rangeImNe q l' l e
omit [Fact p.Prime] in
/-- 用sum_congr推出moveVar -/
theorem shiftE8 {σ:MixRen} (hσ:RenamingIm p j d σ) {a:VecPow p j} (ha:a.support ⊆ Finset.range d) :
    moveVar σ (evenFm a) = (fun ω => evenFm a ω+linearForm _ smMod4 a ω) ∧ moveVar σ (linearForm _ smMod4 a) = linearForm _ smMod4 a := by
  have coords := fun l hl => hσ.2 l (Finset.mem_range.1 (ha hl))
  refine ⟨funext fun ω => Eq.trans ?_ Finset.sum_add_distrib, funext fun ω => ?_⟩
  · exact Finset.sum_congr rfl fun l hl => (congrArg (a l * ·) (congrFun (coords l hl).1 ω)).trans (mul_add _ _ _)
  · exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (coords l hl).2 ω)
omit [Fact p.Prime] in
/-- 化简验证Indep -/
theorem indepIm {a:ℕ} {t:Finset ℕ} (ha:a ∉ t):Indep (evenFm (bVec a:VecPow p j)) (smSz (imInj (p^(j+1)) evenEmb t)) :=
  indepA (dependsInj evenEmb (s := {a}) Finsupp.support_single_subset) (dependsSz _)
    (disjointInj (by simpa using ha))
/-- 选取β满足各项条件 -/
theorem supp15 (s:Finset ℕ): ∃ β:ℕ →₀ ℝ, β.support ⊆ s ∧ ∀ i, β i = if i ∈ s then 1 else 0 :=
  ⟨Finsupp.onFinset s (fun i => if i ∈ s then 1 else 0) fun i => by simp, Finsupp.support_onFinset_subset,
    fun _ => rfl⟩
variable [W.IsDense] {D:DigMod W} {η l:ℝ} (h:WinOK p η l) {G:PPF W j} (hG:IsGoodRule D η l j G) {g:stabPow p j}
omit h hG in
/-- 推出RangeTop d g β u -/
theorem comapSg {β:ℕ →₀ ℝ} {u:W.M.F} (hu:RenamingDisjoint (coordIndices (p^(j+1)) evenEmb d) u)
    (hσ: ∀ σ, RenamingIm p j d σ → σ • (APF.RMA.box u (AddIsFm W smMod4 g β)) = (APF.RMA.box u (AddIsFm W smMod4 g β))):RangeTop d g β u :=
  ⟨⟨_, hu, rangeNotMem⟩, hu.comapBdL, hσ⟩
include h hG
/-- 用rangeNotMem推出RangeTop -/
theorem finsuppEqMat (hg:stabGL.ActsBelow g d) {i:ℕ} (hi:i < d) (c:Prop) [Decidable c] :
    RangeTop d g (Finsupp.single i 1) (mvPEqEval G c (evenFm (column g i))) ∧
      cPair (coordSum G d) (mvPEqEval G c (evenFm (column g i))) = cPair (coordSum G d) (AddIsFm W evenEmb g (Finsupp.single i 1)) := by
  have theta: ∀ ι, AddIsFm W ι g (Finsupp.single i 1) = entF W (linearForm _ ι (column g i)) := fun ι => by
    rw [span50 ι g (s := {i}) fun i' => by simp [Finsupp.single_apply, eq_comm], span8]
  have u := smRk3 g i
  have u' := rkId8 smMod4 g i
  have dep := fun ι => dependsIm ι (hg.2 i hi)
  refine ⟨comapSg ((elimRange h hG u).2.renamingZ (dep evenEmb)) fun σ hσ => ?_, ?_⟩
  · have ind:Indep (evenFm (column g i)) (linearForm _ smMod4 (column g i)) := indepA (dep evenEmb) (dep smMod4)
      (Finset.disjoint_right.2 fun n hn => by
        obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hn
        exact rangeNotMem l')
    rw [theta, isoWithEq, (exactsAdd h hG).eqv σ _ u, locE σ u'.1, (shiftE8 hσ (hg.2 i hi)).1,
      (shiftE8 hσ (hg.2 i hi)).2]
    exact exactsAdd2 h hG _ _ (indepIff.2 ⟨u, u', ind⟩)
  · have prod := fun y => mat102 (Z := fun i => evenFm (column g i)) (liZMod g (Finset.range d))
      (fun i _ => elimRange (c := i ∈ (∅ : Finset ℕ)) h hG (smRk3 g i)) (Finset.mem_range.2 hi) (y := y)
    rw [theta, rangeEqEmpty h hG hg, span24, (prod _ (matCongr h hG u)).1, (prod _ (indRange u (elimRange h hG u))).1,
      logE10 h hG u, matEqLog2 h hG u]
    simp
/-- 构造RangeTop所需见证 -/
theorem spanEqMat (hg:stabGL.ActsBelow g d) (c:ℕ → Prop) [DecidablePred c] {s:Finset ℕ} (hs:s ⊆ Finset.range d)
    {β:ℕ →₀ ℝ} (hβ: ∀ i, β i = if i ∈ s then 1 else 0):RangeTop d g β (boxSum s fun i => mvPEqEval G (c i) (evenFm (column g i))) ∧
      cPair (coordSum G d) (boxSum s fun i => mvPEqEval G (c i) (evenFm (column g i))) = cPair (coordSum G d) (AddIsFm W evenEmb g β) := by
  induction s using Finset.induction_on generalizing β with
  | empty =>
    rw [span50 evenEmb g hβ, spanEqZero, spanEqZero]
    refine ⟨comapSg (clA _).1.zero fun σ _ => ?_, rfl⟩
    rw [span50 smMod4 g hβ, spanEqZero, boxEqTop, valEqZero4]
  | insert a s ha ih =>
    obtain ⟨β', supp, hβ'⟩ := supp15 s
    have hs' := (Finset.subset_insert a s).trans hs
    have sumBound := hs (Finset.mem_insert_self a s)
    have e:β = Finsupp.single a 1+β' := Finsupp.ext fun i => by
      rcases eq_or_ne i a with rfl | hi
      · simp [hβ, hβ', ha]
      · simp [hβ, hβ', hi]
    obtain ⟨p₁, i₁⟩ := finsuppEqMat h hG hg (Finset.mem_range.1 sumBound) (c a)
    obtain ⟨p₂, i₂⟩ := ih hs' hβ'
    have := offPar h hG hg (Finsupp.support_single_subset.trans (by simpa using sumBound)) (supp.trans hs') p₁ p₂ i₁ i₂
    rw [(smModGt2 h hG g _ c).insertUpdate ha, e]
    exact ⟨this.1, this.2.1⟩
/-- 用spanEqMat推出RangeTop -/
theorem oneEqMat {BsA:Submodule (ZMod p) (FpSpace p)} (hB:BsA ≤ coordSp p d) (hg:stabGL.ActsBelow g d) {β:ℕ →₀ ℝ}
    (hβ: ∀ i, β i = if i < d then 1 else 0) {d':ℕ} (hd:d ≤ d') :
    RangeTop d' g β (spFil G BsA d) ∧ cPair (coordSum G d') (spFil G BsA d) = cPair (coordSum G d') (AddIsFm W evenEmb g β) := by
  obtain ⟨k, s, ha⟩ := span27 (j := j) hB
  have hβ': ∀ i, β i = if i ∈ Finset.range d then 1 else 0 := by simpa using hβ
  have theta: ∀ ι, AddIsFm W ι g β = AddIsFm W ι k β := fun ι => by
    rw [span50 ι g hβ', span50 ι k hβ', ← smEqSpan ι hg, ← smEqSpan ι ha.1]
  rw [onePtE3 h hG ha, RangeTop, theta, theta]
  exact spanEqMat h hG (sa33 ha.1 hd) (· ∈ s) (Finset.range_mono hd) hβ'
end SuppIsDns
open SuppIsDns
variable [W.IsDense] {D:DigMod W} {η l:ℝ} (h:WinOK p η l) {G:PPF W j} (hG:IsGoodRule D η l j G)
  {BsA finrankZModSubmodule:Submodule (ZMod p) (FpSpace p)}
include h hG
/-- 验证素幂滤过的RangeTop -/
theorem oneEqMat2 (hB:BsA ≤ coordSp p d) {g:stabPow p j} (hg:stabGL.ActsBelow g d) (β:ℕ →₀ ℝ)
    (hβ: ∀ i, β i = if i < d then 1 else 0) :
    RangeTop d g β (spFil G BsA d) ∧ cPair (coordSum G d) (spFil G BsA d) = cPair (coordSum G d) (AddIsFm W evenEmb g β) :=
  oneEqMat h hG hB hg hβ le_rfl
/-- 化简证配对将box分解为和 -/
theorem mat129 (hB:BsA ≤ coordSp p d) (hB':finrankZModSubmodule ≤ coordSp p d) :
    cPair (coordSum G d) (APF.RMA.box (spFil G BsA d) (spFil G finrankZModSubmodule d)) = cPair (coordSum G d) (spFil G BsA d)+cPair (coordSum G d) (spFil G finrankZModSubmodule d) := by
  obtain ⟨β, supp, hβ⟩ := supp15 (Finset.range d)
  obtain ⟨p₁, i₁⟩ := oneEqMat2 h hG hB (smEqElim d) β (by simpa using hβ)
  obtain ⟨p₂, i₂⟩ := oneEqMat2 h hG hB' (smEqElim d) β (by simpa using hβ)
  exact (offPar h hG (smEqElim d) supp supp p₁ p₂ i₁ i₂).2.2
/-- 构造UnifDiff所需见证 -/
theorem rangeOnePt {d₀:ℕ} (hB:BsA ≤ coordSp p d₀):UnifDiff (coordSum G) (spFil G BsA) := by
  refine evLeMono (y := spFil G BsA d₀) (y' := coordSum G d₀) (eventually_atTop.2 ⟨d₀, fun d hd => ?_⟩)
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hd' := hB.trans (finsuppMonoLe hd)
    have mem := elimRange (c := False) h hG (smRk3 1 d)
    rw [add53 G not_false] at mem
    have zero: ∀ y:W.M.F, StabFix (smSz (coordIndices (p^(j+1)) evenEmb d)) y → cPair (G.up (j+1) (evenFm (bVec d))) y = 0 :=
      fun y => matEqZero3 (indepIm Finset.notMem_range_self) mem.1 mem.2
    have f₁ := (matNonneg2 h hG hd').2.1
    have f₂ := (matNonneg2 h hG (bot_le (a := coordSp p d))).2.1
    rw [← ih, ← oneEqRenaming h hG, ← oneEqRenaming h hG, onePtE6 h hG hd', onePtE6 h hG bot_le]
    refine mes17 _ _ _ ?_
    rw [zero _ f₁, zero _ f₂, zero _ ((smMatCl _).1.box _ f₁ _ f₂), add_zero]
/-- 按定义验证UnifDiff -/
theorem rangeGtRange (g:stabPow p j) (i:ℕ):UnifDiff (coordSum G) fun d => colBoxSum G g ((Finset.range d).erase i) := by
  refine evLeMono (y := 0) (y' := G.up (j+1) (evenFm (column g i))) ?_
  filter_upwards [stabGL.atTopSg g, eventually_gt_atTop i] with d hg hi
  rw [rangeEqEmpty h hG hg, span24, (smModGt2 h hG g _ _).erase (Finset.mem_range.2 hi),
    ← mes17 (colBoxSum G g ((Finset.range d).erase i)) 0 _ (by simp), xIdL]
  rfl
end APF.ResGeo
end
end

/- P.M95674 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j d:ℕ}
namespace SuppIsDns
/-- 验证素幂滤过的RMA.BindD -/
theorem smSz6 [W.IsDense] {I:Finset MAI} {y:W.M.F} (hy:RenamingDisjoint I y) :
    RMA.BindD (negFil W I) (entF W (smSz I)) y := RMA.BindD.symm (((smSz3 I).sEqStep y).1 hy.comapBdL)
/-- 素幂滤过中APF.RMA.box为零 -/
theorem spanRangeEqZero (I:Finset MAI):(APF.RMA.box (negFil W I) (entF W (smSz I))) = 0 := (boxMidEqL _ _).trans (smSz3 I)
/-- 把box嵌套改为左结合 -/
theorem elimSzEq [W.IsDense] {I:Finset MAI} {x y:W.M.F} (hx:RenamingDisjoint I x) (hy:RenamingDisjoint I y) :
    (APF.RMA.box x (APF.RMA.box y (negFil W I))) = (APF.RMA.box (APF.RMA.box x y) (negFil W I)) := (RMA.BindD.elimA (spanRangeEqZero I) (smSz6 hx) (smSz6 hy)).symm
/-- 把exAlgClos化为APF.RMA.box -/
theorem span99 {g:stabPow p j} (hg:stabGL.ActsBelow g d) {i:ℕ} (hi:i < d):(matMod evenEmb g i).exAlgClos W =
    (APF.RMA.box (boxSum ((Finset.range d).erase i) (fun i' => entF W (evenFm (column g i')))) (negFil W (coordIndices (p^(j+1)) evenEmb d))) := by
  have names:imInj (p^(j+1)) evenEmb {i} ∪ imInj (p^(j+1)) evenEmb ((Finset.range d).erase i) =
      coordIndices (p^(j+1)) evenEmb d := by
    rw [← Finset.image_union, ← Finset.insert_eq, Finset.insert_erase (Finset.mem_range.2 hi), coordIndices]
  rw [← matEqSpan, ← (smSz7 (renamingMod evenEmb (logLeLog p j) hg)).2, ← isoWithEq, ← names,
    ← unionE (disjointInj (by simp)), imInj, Finset.image_singleton, InrD.exAlgClos, matMod]
variable [W.IsDense] {D:DigMod W} {η l:ℝ} (h:WinOK p η l) {G:PPF W j} (hG:IsGoodRule D η l j G) {g:stabPow p j}
include h hG
omit h hG in
/-- 构造IsPolar所需见证 -/
theorem detMemS {L:MSS → ZMod (p^(j+1))} (hL:LocU L):IsPolar (offDigits D η l j L) ∧ StabFix L (offDigits D η l j L) :=
  ⟨(IsGoodRule.saMatMat (D := D) (η := η) (l := l) (j := j)).isCentered L hL, (IsGoodRule.saMatMat (D := D) (η := η) (l := l) (j := j)).eqv.evalEqU hL⟩
/-- 构造SmTopFix所需见证 -/
theorem topMatH {L:MSS → ZMod (p^(j+1))} (hL:LocU L):SmTopFix L (lowExt G L) (offDigits D η l j L) :=
  ⟨hG.eqvInd.isCentered L hL, (detMemS (D := D) (η := η) (l := l) hL).1, hG.indIndepEq h hL ▸ matH hL.1, hG.eqvInd.eqv.evalEqU hL,
    (detMemS (D := D) (η := η) (l := l) hL).2⟩
/-- 构造IsPolar所需见证 -/
theorem matGtMod2 (g:stabPow p j) (s:Finset ℕ) {t:Finset ℕ} (ht: ∀ i ∈ s, (column g i).support ⊆ t) :
    IsPolar (boxSum s fun i => offDigits D η l j (evenFm (column g i))) ∧
      StabFix (smSz (imInj (p^(j+1)) evenEmb t)) (boxSum s fun i => offDigits D η l j (evenFm (column g i))) :=
  ⟨(matEqMat2 (Z := fun i => evenFm (column g i)) (liZMod g s) fun i _ => (topMatH h hG (smRk3 g i)).symm).1,
    (smMatCl _).1.spanA fun i hi =>
      (detMemS (D := D) (η := η) (l := l) (smRk3 g i)).2.mono (smSz2 (dependsInj evenEmb (ht i hi)))⟩
/-- 把Vf G d化为boxSum -/
theorem span93 (hg:stabGL.ActsBelow g d):Vf G d = boxSum (Finset.range d) fun i => lowExt G (evenFm (column g i)) :=
  (onePtE3 h hG (range15 hg)).trans (spanE fun _ hi => ite_eq_left hi)
/-- 把APF.RMA.box化为entF -/
theorem spanEqSz (hg:stabGL.ActsBelow g d):(APF.RMA.box (Vf G d) (boxSum (Finset.range d) (fun i => offDigits D η l j (evenFm (column g i))))) =
    entF W (smSz (coordIndices (p^(j+1)) evenEmb d)) := by
  rw [span93 h hG hg, smEqSpan evenEmb hg, (matEqMat2 (Z := fun i => evenFm (column g i)) (liZMod g _)
    fun i _ => topMatH h hG (smRk3 g i)).2.2]
  exact spanE fun i _ => hG.indIndepEq h (smRk3 g i)
/-- 验证素幂滤过的RenamingDisjoint -/
theorem rangeImOnePt {BsA:Submodule (ZMod p) (FpSpace p)} (hB:BsA ≤ coordSp p d) :
    RenamingDisjoint (coordIndices (p^(j+1)) evenEmb d) (spFil G BsA d) := (matNonneg2 h hG hB).2.1.renamingZ (dependsSz _)
end SuppIsDns
open SuppIsDns
variable [W.IsDense] {D:DigMod W} {η l:ℝ} (h:WinOK p η l) {G:PPF W j} (hG:IsGoodRule D η l j G)
include h hG
/-- 对d'归纳传递L2F.stepCan条件 -/
theorem suppRange {g:stabPow p j} (hg:stabGL.ActsBelow g d):L2F.IsOpp (Vf G d) (hypCorrection D η l g d) ∧ IsPolar (hypCorrection D η l g d) ∧
    RenamingDisjoint (coordIndices (p^(j+1)) evenEmb d) (hypCorrection D η l g d) ∧
    (∀ BsA d', BsA ≤ coordSp p d → d ≤ d' → L2F.stepCan (Vf G d) (hypCorrection D η l g d) (spFil G BsA d')) ∧
    ∀ a:VecPow p j, reduceP a ≠ 0 → a.support ⊆ Finset.range d →
      L2F.stepCan (Vf G d) (hypCorrection D η l g d) (G.up (j+1) (evenFm a)) := by
  obtain ⟨cN, cF⟩ := matGtMod2 h hG g (Finset.range d) fun i hi => hg.2 i (Finset.mem_range.1 hi)
  have hV:IsPolar (Vf G d) ∧ (InrD.cardLeMul (coordIndices (p^(j+1)) evenEmb d)).sr3 (Vf G d) :=
    ⟨(matNonneg2 h hG le_rfl).1, srIff3.2 (rangeImOnePt h hG le_rfl)⟩
  obtain ⟨topA, top2, on, comapBdL⟩ := evalE5 hV ⟨cN, srIff3.2 (cF.renamingZ (dependsSz _))⟩ (spanEqSz h hG hg)
  rw [oneSrEq] at topA top2 on comapBdL
  have read := hG.matGtBase h j.le_succ
  refine ⟨topA, top2, srIff3.1 on, fun BsA d' hB hd => ?_, fun a ha sumBound => ?_⟩
  · induction d', hd using Nat.le_induction with
    | base =>
      refine (comapBdL _ (srIff3.2 (rangeImOnePt h hG hB))).2 ?_
      rw [topEqSz2, mat212 h hG hB]
      exact le_add_of_nonneg_right ((matNonneg2 h hG hB).2.2 _ ⟨_, cF⟩)
    | succ d' hd ih =>
      have signE:RenamingDisjoint (imInj (p^(j+1)) evenEmb {d'}) (G.up (j+1) (evenFm (bVec d'))) :=
        (read.1.eqv.evalEqU (smRk3 1 d')).renamingZ (dependsInj evenEmb Finsupp.support_single_subset)
      have off:(InrD.cardLeMul (coordIndices (p^(j+1)) evenEmb d)).saMvP W (G.up (j+1) (evenFm (bVec d'))) := by
        rw [InrD.saMvP, InrD.cardLeMul, inv_one, one_smul]
        exact signE.exMvPEval (disjointInj (by simpa using hd))
      rw [onePtE6 h hG (hB.trans (finsuppMonoLe hd))]
      exact (topA.sEqStep _).2 (RMA.BindD.box topA ((topA.sEqStep _).1 ih)
        ((topA.sEqStep _).1 (mat58 topA hV ⟨top2, on⟩ off).1))
  · refine (comapBdL _ (srIff3.2 ((read.1.eqv.evalEqU (smZMod15 ha)).renamingZ (dependsIm evenEmb sumBound)))).2 ?_
    rw [topEqSz2, matE, matEqMul36 h hG ha sumBound, matE, Vf, matEqMul3 h hG le_rfl ha sumBound]
    exact le_add_of_nonneg_right (matNonneg read.1 read.2.1 (smZMod15 ha) ⟨_, cF⟩)
/-- 选取c满足StabFix -/
theorem SuppIsDns.smEqIm {g:stabPow p j} (hg:stabGL.ActsBelow g d) {i:ℕ} (hi:i < d): ∃ c:W.M.F,
    StabFix (smSz (coordIndices (p^(j+1)) evenEmb d)) c ∧
      (APF.RMA.box (lowExt G (evenFm (column g i))) ((matMod evenEmb g i).exAlgClos W)) = (APF.RMA.box (APF.RMA.box (Vf G d) c) (negFil W (coordIndices (p^(j+1)) evenEmb d))) := by
  have u := smRk3 g
  have mem := Finset.mem_range.2 hi
  have fixed: ∀ i' ∈ Finset.range d, ∀ y:W.M.F, StabFix (evenFm (column g i')) y → StabFix (smSz (coordIndices (p^(j+1)) evenEmb d)) y :=
    fun i' hi' y hy => hy.mono (smSz2 (dependsIm evenEmb (hg.2 i' (Finset.mem_range.1 hi'))))
  have hRange9: ∀ i', SmTopFix (evenFm (column g i')) (lowExt G (evenFm (column g i'))) (if i' = i then 0 else offDigits D η l j (evenFm (column g i'))) := by
    intro i'
    split_ifs
    exacts [matCondSm (topMatH h hG (u i')).top2 (topMatH h hG (u i')).fix, topMatH h hG (u i')]
  have prod := (matEqMat2 (Z := fun i => evenFm (column g i)) (liZMod g (Finset.range d)) fun i' _ => hRange9 i').2.2
  have flat := flatMem (Z := fun i => evenFm (column g i)) (liZMod g (Finset.range d)) fun i' _ =>
    ⟨(hRange9 i').box, (smMatCl _).1.box _ (hRange9 i').fix _ (hRange9 i').fix'⟩
  have sumSm2:StabFix (smSz (coordIndices (p^(j+1)) evenEmb d)) (boxSum ((Finset.range d).erase i) fun i' => entF W (evenFm (column g i'))) :=
    (smMatCl _).1.spanA fun i' hi' => fixed i' (Finset.mem_of_mem_erase hi') _ (smMat3 (u i').1)
  refine ⟨boxSum (Finset.range d) fun i' => if i' = i then 0 else offDigits D η l j (evenFm (column g i')),
    (smMatCl _).1.spanA fun i' hi' => fixed i' hi' _ (hRange9 i').fix', ?_⟩
  rw [span99 hg hi, elimSzEq ((fixed i mem _ (hRange9 i).fix).renamingZ (dependsSz _))
    (sumSm2.renamingZ (dependsSz _)), span93 h hG hg, prod, flat.erase mem, ite_eq_left rfl, boxEqTop]
  refine congrArg (fun y => (APF.RMA.box (APF.RMA.box (lowExt G (evenFm (column g i))) y) (negFil W (coordIndices (p^(j+1)) evenEmb d)))) (spanE fun i' hi' => ?_)
  rw [ite_eq_right (Finset.ne_of_mem_erase hi'), hG.indIndepEq h (u i')]
/-- 构造L2F.IsOpp所需见证 -/
theorem smEqMat (g:stabPow p j) (i:ℕ) :
    L2F.IsOpp (offDigits D η l j (evenFm (column g i))) (APF.RMA.box (lowExt G (evenFm (column g i))) ((matMod evenEmb g i).exAlgClos W)) ∧
    ∀ᶠ d in atTop, ∀ BsA ≤ coordSp p d, cPair (spFil G BsA d) (offDigits D η l j (evenFm (column g i))) = 0 ∧
      cPair (spFil G BsA d) (APF.RMA.box (lowExt G (evenFm (column g i))) ((matMod evenEmb g i).exAlgClos W)) = 0 := by
  have u := smRk3 g i
  have hRange9 := topMatH h hG u
  have is := smRk2 g i
  have topA := (evalE5 ⟨hRange9.mat13, hRange9.fix'.on is.ge⟩ ⟨hRange9.top2, hRange9.fix.on is.ge⟩
    (by rw [boxMidEqL, hG.indIndepEq h u, is.top])).1
  refine ⟨topA, ?_⟩
  filter_upwards [stabGL.atTopSg g, eventually_gt_atTop i] with d hg hi BsA hB
  obtain ⟨c, hc, e⟩ := smEqIm h hG hg hi
  have pos := (matNonneg2 h hG hB).2.2
  have par := smSz6 (rangeImOnePt h hG hB)
  have h₁ := pos _ (hRange9.fix'.impMono u.1)
  have h₂ := topA.matNonpos (spFil G BsA d)
  have h₃ := matBd (spFil G BsA d) (Vf G d) c
  have h₄ := pos c ⟨_, hc⟩
  have h₅ := RMA.BindD.matBd (spanRangeEqZero _) (smSz6 ((clA _).1.box _ (rangeImOnePt h hG le_rfl) _
    (hc.renamingZ (dependsSz _)))) par
  rw [RMA.BindD, mat212 h hG hB] at par
  rw [← Vf, ← e] at h₅
  constructor <;> linarith
end APF.ResGeo
end
end

/- P.M56929 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
namespace SuppIsDns
/-- 由APF.RMA.box构造spanMod2 -/
private def spanMod2 (D:DigMod W) (η l:ℝ) (G:PPF W j) (g:stabPow p j) (i:ℕ) (t:Finset ℕ):W.M.F :=
  (APF.RMA.box (APF.RMA.box (boxSum t (fun a => mvPEqEval G (a ≠ i) (evenFm (column g a)))) (boxSum t fun a => offDigits D η l j (evenFm (column 1 a)))) (negFil W (imInj (p^(j+1)) evenEmb t)))
variable [W.IsDense] {D:DigMod W} {η l:ℝ} (h:WinOK p η l) {G:PPF W j} (hG:IsGoodRule D η l j G) {g:stabPow p j}
  {i:ℕ} {t:Finset ℕ}
include h hG
/-- 构造StabFix所需见证 -/
private theorem smGtMod (hg: ∀ a, (column g a).support ⊆ {a, i}) (hi:i ∈ t) :
    StabFix (smSz (imInj (p^(j+1)) evenEmb t)) (boxSum t fun a => mvPEqEval G (a ≠ i) (evenFm (column g a))) ∧
      StabFix (smSz (imInj (p^(j+1)) evenEmb t)) (boxSum t fun a => offDigits D η l j (evenFm (column 1 a))) :=
  ⟨(matGtMod h hG g t _ fun a ha => (hg a).trans (Finset.insert_subset ha (by simpa using hi))).2,
    (matGtMod2 h hG 1 t fun _ ha => Finsupp.support_single_subset.trans (by simpa using ha)).2⟩
/-- 验证素幂滤过的RenamingDisjoint -/
private theorem imInj2 (hg: ∀ a, (column g a).support ⊆ {a, i}) (hi:i ∈ t) :
    RenamingDisjoint (imInj (p^(j+1)) evenEmb t) (spanMod2 D η l G g i t) :=
  have cone := (clA (X := W.M.F) (imInj (p^(j+1)) evenEmb t)).1
  cone.box _ (cone.box _ ((smGtMod h hG hg hi).1.renamingZ (dependsSz _)) _
    ((smGtMod h hG hg hi).2.renamingZ (dependsSz _))) _ (oneSrEq (W := W) _ ▸ srIff3.1 (InrD.srTop _).2)
/-- 核对insert对spanMod2的影响 -/
private theorem insert5 (hg: ∀ a, (column g a).support ⊆ {a, i}) (hi:i ∈ t) {a:ℕ} (ha:a ∉ t)
    (e:column g a = bVec a):spanMod2 D η l G g i (insert a t) = spanMod2 D η l G g i t := by
  obtain ⟨f₁, f₂⟩ := smGtMod h hG hg hi
  have u:LocU (evenFm (bVec a:VecPow p j)) := smRk3 1 a
  have hRange9 := topMatH h hG u
  have flat:FixH (insert a t) fun a => offDigits D η l j (evenFm (column 1 a)) :=
    flatMem (Z := fun a => evenFm (column 1 a)) (liZMod 1 _) fun a _ => detMemS (D := D) (η := η) (l := l) (smRk3 1 a)
  have top:entF W (evenFm (bVec a:VecPow p j)) = entF W (smSz (imInj (p^(j+1)) evenEmb {a})) := by
    rw [smEqSpan2, span8, evenFm, finsuppEqCoord, ← (coordAuxL (logLeLog p j) _).top, topEqSz2]
  have names:imInj (p^(j+1)) evenEmb (insert a t) = imInj (p^(j+1)) evenEmb t ∪ imInj (p^(j+1)) evenEmb {a} := by
    rw [← Finset.image_union, Finset.union_comm, ← Finset.insert_eq]
  have hBoxE := (((smMatCl _).1.box _ f₁ _ f₂).renamingZ (dependsSz _)).mono (names.ge.trans' Finset.subset_union_left)
  have hLam9 := ((smMat3 (W := W) ⟨_, dependsSz _⟩).renamingZ (dependsSz _)).mono
    (names.ge.trans' Finset.subset_union_right)
  rw [spanMod2, spanMod2, (smModGt2 h hG g _ (· ≠ i)).insertUpdate ha, flat.insertUpdate ha,
    iteEqLeftEqRightEq G (c := a ≠ i) fun e => ha (e ▸ hi), e,
    show column (1:stabPow p j) a = bVec a from rfl,
    (dist2 (indepIm ha) hRange9.top2 hRange9.mat13 hRange9.box hRange9.fix hRange9.fix' f₁ f₂).2.2, hG.indIndepEq h u, top,
    boxMidEqL (entF W _), ← elimSzEq hBoxE hLam9, names, ← unionE (disjointInj (by simpa using ha))]
/-- t'换成t不改变spanMod2 -/
private theorem unionEqRightClearEq (hg: ∀ a, (column g a).support ⊆ {a, i}) (hi:i ∈ t) (e: ∀ a ∉ t, column g a = bVec a)
    {t':Finset ℕ} (ht:t ⊆ t'):spanMod2 D η l G g i t' = spanMod2 D η l G g i t := by
  rw [← Finset.union_eq_right.2 ht]
  clear ht
  induction t' using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert a r _ ih =>
    rw [Finset.union_insert]
    by_cases ha:a ∈ t ∪ r
    · rw [Finset.insert_eq_of_mem ha, ih]
    · rw [insert5 h hG hg (Finset.mem_union_left r hi) ha (e a fun ha' => ha (Finset.mem_union_left r ha')), ih]
/-- 使hypFiltAt与spanMod2相等 -/
private theorem exSgFinsupp2 {φ:FpDual p} (hφ:NZFS p φ): ∃ (g:stabPow p j) (i:ℕ) (t:Finset ℕ), i ∈ t ∧
    (∀ a, a ∈ t ↔ φ (Finsupp.single a 1) ≠ 0) ∧ column g i = bVec i ∧ (∀ a, (column g a).support ⊆ {a, i}) ∧
    ∀ d, (∀ a, d ≤ a → φ (Finsupp.single a 1) = 0) → hypFiltAt D η l G 1 φ d = spanMod2 D η l G g i t := by
  obtain ⟨g, i, t, hi, ht, off, self, supp, ad⟩ := exSgFinsupp (j := j) hφ
  refine ⟨g, i, t, hi, ht, self, supp, fun d hd => ?_⟩
  have sub:t ⊆ Finset.range d := fun a ha => Finset.mem_range.2 (lt_of_not_ge fun hda => (ht a).1 ha (hd a hda))
  have z:spFil G (LinearMap.ker φ ⊓ coordSp p d) d = boxSum (Finset.range d) fun a => mvPEqEval G (a ≠ i) (evenFm (column g a)) :=
    (onePtE3 h hG (ad d sub)).trans (spanE fun a ha => if_congr (by simp [ha]) rfl rfl)
  obtain ⟨f₁, f₂⟩ := smGtMod h hG supp (sub hi)
  rw [← unionEqRightClearEq h hG supp hi off sub, hypFiltAt, z, hypCorrection, spanMod2]
  exact elimSzEq (f₁.renamingZ (dependsSz _)) (f₂.renamingZ (dependsSz _))
end SuppIsDns
open SuppIsDns
variable [W.IsDense] {D:DigMod W} {η l:ℝ} (h:WinOK p η l) {G:PPF W j} (hG:IsGoodRule D η l j G) {d:ℕ}
include h hG
variable {φ:FpDual p} (hφ:NZFS p φ)
include hφ
/-- 把hypFilt化为hypFiltAt -/
theorem finsuppSingle (hd: ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0):hypFilt D η l G φ = hypFiltAt D η l G 1 φ d := by
  obtain ⟨g, i, t, -, -, -, -, e⟩ := exSgFinsupp2 h hG hφ
  have ex: ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 := ⟨d, hd⟩
  rw [hypFilt, dite_eq_left ex, e _ ex.choose_spec, e d hd]
/-- 构造RenamingDisjoint所需见证 -/
theorem matEqIm:IsPolar (hypFilt D η l G φ) ∧ ∀ s:Finset ℕ, (∀ i ∉ s, φ (Finsupp.single i 1) = 0) →
    RenamingDisjoint (s.image fun i => coordIdx (p^(j+1)) (evenEmb i)) (hypFilt D η l G φ) := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 hφ.2
  rw [finsuppSingle h hG hφ hd]
  refine ⟨?_, fun s hs => ?_⟩
  · obtain ⟨topA, top2, on, comapBdL, -⟩ := suppRange h hG (smEqElim d)
    simpa [hypFiltAt] using (mat5 topA ⟨(matNonneg2 h hG le_rfl).1, _, rangeImOnePt h hG le_rfl⟩ ⟨top2, _, on⟩
      (matNonneg2 h hG inf_le_right).1 (comapBdL (LinearMap.ker φ ⊓ coordSp p d) d inf_le_right le_rfl) 1).2
  · obtain ⟨g, i, t, hi, ht, -, supp, e⟩ := exSgFinsupp2 h hG hφ
    rw [e d hd]
    exact (imInj2 h hG supp hi).mono (Finset.image_subset_image fun a ha => not_not.1 (mt (hs a) ((ht a).1 ha)))
/-- 线性组合证明matEqZero35 -/
theorem matEqZero35: ∀ᶠ d in atTop, cPair (coordSum G d) (hypFilt D η l G φ) = 0 := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  obtain ⟨topA, -, -, comapBdL, -⟩ := suppRange h hG (smEqElim d)
  have par: ∀ BsA ≤ coordSp p d, RMA.BindD (hypCorrection D η l 1 d) (Vf G d) (spFil G BsA d) := fun BsA hB =>
    RMA.BindD.symm ((topA.sEqStep _).1 (comapBdL BsA d hB le_rfl))
  have bot := par ⊥ bot_le
  rw [finsuppSingle h hG hφ fun i hi => hd₀ i (hd.trans hi), hypFiltAt, ← oneEqRenaming h hG,
    RMA.BindD.matBd ((boxMidEqL _ _).trans topA) (par _ inf_le_right) bot, (matEqRk h hG bot_le inf_le_right).1]
  rw [RMA.BindD, Vf, (matEqRk h hG bot_le le_rfl).1] at bot
  rw [bot_inf_eq] at bot ⊢
  linarith
omit hφ in
/-- 把hypFilt化为APF.RMA.box -/
theorem finsuppSingleEqMod (i:ℕ):hypFilt D η l G (Finsupp.lapply i) =
    (APF.RMA.box (G.up (j+1) (evenFm (bVec i))) (APF.RMA.box (offDigits D η l j (evenFm (bVec i))) ((matMod evenEmb (1:stabPow p j) i).exAlgClos W))) := by
  have val: ∀ a, (Finsupp.lapply i:FpDual p) (Finsupp.single a 1) ≠ 0 ↔ a = i := fun a => by
    simp [Finsupp.single_apply]
  have signE: ∀ a, i+1 ≤ a → (Finsupp.lapply i:FpDual p) (Finsupp.single a 1) = 0 := fun a ha =>
    not_not.1 (mt (val a).1 (by omega))
  have hφ:NZFS p (Finsupp.lapply i) :=
    ⟨fun e => (val i).2 rfl (by rw [e, LinearMap.zero_apply]), eventually_atTop.2 ⟨i+1, signE⟩⟩
  obtain ⟨g, i', t, hi, ht, self, supp, e⟩ := exSgFinsupp2 h hG hφ
  obtain rfl:i' = i := (val i').1 ((ht i').1 hi)
  obtain rfl:t = {i'} := Finset.ext fun a => by rw [ht, val, Finset.mem_singleton]
  obtain ⟨f₁, f₂⟩ := smGtMod h hG supp hi
  rw [finsuppSingle h hG hφ signE, e _ signE, spanMod2, ← elimSzEq (f₁.renamingZ (dependsSz _)) (f₂.renamingZ (dependsSz _)),
    span8, span8, add53 G (by simp), self, imInj, Finset.image_singleton, InrD.exAlgClos, matMod, map_one,
    one_smul]
  rfl
end APF.ResGeo
end
end

/- P.M52157 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
/-- LiftingModel含T及Z -/
structure LiftingModel (D:DigMod W) (η l:ℝ) (G:PPF W j) where
  T:DirectionalUL (stabAct W j) (coordSum G)
  Z:WtModel p T.N
  F_one_eq_low: ∀ d:FpSpace p, d ≠ 0 → Z.F 1 d = T.low (spFil G (Submodule.span (ZMod p) {d}))
  H_one_eq_embed: ∀ φ, NZFS p φ → Z.H 1 φ = T.embed.mapF (hypFilt D η l G φ)
variable [W.IsDense] {D:DigMod W} {η l:ℝ} {G:PPF W j}
namespace LiftingModel
variable (O:LiftingModel D η l G)
/-- 取embed为O.T.embed.mapF u -/
abbrev embed (u:W.M.F):O.T.N.F := O.T.embed.mapF u
/-- 由O.embed构造G' -/
abbrev G' (a:VecPow p j):O.T.N.F := O.embed (G.up (j+1) (evenFm a))
/-- 由O.T.low构造lowRange -/
def lowRange (g:stabPow p j) (i:ℕ):O.T.N.F := O.T.low fun d => colBoxSum G g ((Finset.range d).erase i)
end LiftingModel
end APF.ResGeo
end
end

/- P.M15542 -/
section
noncomputable section
namespace APF.FlatR.TagTranspose
variable {C R A B:Type}
/-- 化简得a.exAlgClos.exAlgClos=a -/
theorem aE100 (a:Tag C):a.exAlgClos.exAlgClos = a := by simp [Tag.exAlgClos]
/-- 逐点，将N值化为r.N b a m -/
theorem matTransposeEq (r:CardMono C R) {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag R) (a:ι → Tag C)
    (m:Matrix κ ι ℚ):r.matGroup.matGroup.N b a m = r.N b a m := by
  rw [PreTag.tagE, PreTag.tagE, Matrix.transpose_transpose]
  congr 1 <;> funext _ <;> exact aE100 _
/-- 逐点得r.matGroup.TagMat τ t₀ -/
theorem tagTranspose2 {r:CardMono C R} {τ t₀:R} (h:r.TagMat2 τ t₀):r.matGroup.TagMat τ t₀ := by
  intro ι κ _ _ b a m c
  rw [PreTag.tagE, PreTag.tagE]
  convert h (Tag.exAlgClos ∘ a) (Tag.exAlgClos ∘ b) m.transpose (-c) using 2 <;> funext o <;> cases o <;> rfl
/-- 按定义，把evalIff化为up -/
theorem evalIffE5 (e:mvMat A) (c t:ℝ):(e.up c).evalIff t = (e.evalIff t).up (t*c) := by
  simp only [mvMat.up, mvMat.evalIff, mul_add]
  rfl
/-- 将evalIff写作e.evalIff值 -/
theorem evalIffE (e:mvMat A) (s t:ℝ):(e.evalIff s).evalIff t = e.evalIff (t*s) := by
  simp only [mvMat.evalIff, smul_smul, mul_assoc]
/-- 逐点，把evalIff化为乘积 -/
theorem evalIffE2 (e:mvMat A) (f:mvMat B) (t:ℝ):(e.mul f).evalIff t = (e.evalIff t).mul (f.evalIff t) := by
  simp only [mvMat.evalIff, mvMat.mul, mul_add]
  congr 1 <;> funext l <;> cases l <;> rfl
/-- 环化简，把乘积化为up -/
theorem add230 (e:mvMat A) (f:mvMat B) (c d:ℝ):(e.up c).mul (f.up d) = (e.mul f).up (c+d) := by
  simp only [mvMat.up, mvMat.mul]
  congr 1
  ring
end APF.FlatR.TagTranspose
end
end
