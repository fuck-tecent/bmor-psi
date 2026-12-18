import Conjectures.Goldbach.AlreadRationalRadical.SpectralPairings
import Conjectures.Goldbach.AlreadRationalRadical.WittSaturation
import Conjectures.Goldbach.AlreadRationalRadical.InvariantPolarBounds

/-! 对带权模型的取值进行配对，逐坐标比较满足消失条件的线性形式。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M54445 -/
section
open Filter Topology MeasureTheory
open scoped NNReal NNRat BigOperators
noncomputable section
namespace APF.ResGeo.CosDist
open RMA CAT0 BinFm PHM
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M:FMS.{0} K} {a:Action (evGL p) M} {G P Q R Y:PHM a}
/-- 选取r控制x -/
theorem xStrictBd {x y:ℝ≥0} (h:x < y): ∃ r:ℚ≥0, x < r ∧ (r:ℝ≥0) < y := by
  obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have h₀:0 ≤ r := by exact_mod_cast x.2.trans h₁.le
  lift r to ℚ≥0 using h₀
  exact ⟨r, by exact_mod_cast h₁, by exact_mod_cast h₂⟩
/-- 要求θ*pairing P G≤σ*pairing R G -/
def SatH (P R:PHM a) (θ σ:ℝ≥0):Prop :=
  ∀ (G:PHM a) (c:ℝ≥0), PHM.Le G (c • R) → Compatible P G → θ*pairing P G ≤ σ*pairing R G
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 推出SatH P R θ' σ' -/
theorem SatH.mono {θ σ θ' σ':ℝ≥0} (h:SatH P R θ σ) (hθ:θ' ≤ θ) (hσ:σ ≤ σ'):SatH P R θ' σ' :=
  fun G c hG hP => calc
    (θ':ℝ)*pairing P G ≤ θ*pairing P G := mul_le_mul_of_nonneg_right hθ hP.valNonneg57
    _ ≤ σ*pairing R G := h G c hG hP
    _ ≤ σ'*pairing R G := mul_le_mul_of_nonneg_right hσ (mulEqZeroIff hG).symm.valNonneg57
/-- 要求存在Y满足各项条件 -/
def IsSaturatedA (P R:PHM a):Prop :=
  ∀ s t:ℚ≥0, ∃ Y Q:PHM a, IsBoxSum ((s:ℝ≥0) • P) ((t:ℝ≥0) • R) Y ∧ ExpSym Y Q ∧ Compatible P Q ∧ Compatible R Q
variable [IsAlgClosed K] (hM:M.mass = 1)
include hM
omit [IsAlgClosed K] in
/-- 线性组合得SatH P R θ σ -/
theorem smulMul (hR:R.IsStarExtremal) (hP:P.IsStarExtremal) (h:Compatible P R) {θ σ:ℝ≥0}
    (hle:PHM.Le (θ • P) R) (h₁:θ ≤ σ) (h₂:2 ≤ σ+p*θ):SatH P R θ σ := fun G c hG hPG => by
  have isOfOrder5 := (mulEqZeroIff hG).symm
  have hr := isOfOrder5.valNonneg57
  have hLocEqPos := mulLeSMon hM hR hP h hG
  have htriAux := submonBd2 (h.smul (θ*2) 2) (R.topSmul.smul 2 (θ*((p:ℝ≥0)+1)))
    (h.smul (θ*2) (θ*((p:ℝ≥0)+1))) G
  rw [sMonEqMul2 isOfOrder5, ← PHM.mul29, ← PHM.mul29, sMon4, PHM.mul29, mul_comm θ 2,
    ← PHM.mul29, sMon4, sMonE (θ • P), sMonEqSub hle (xSmul hPG _) isOfOrder5,
    mul49] at htriAux
  push_cast at htriAux
  have habs: |(2:ℝ)-θ*(p+1)| ≤ 2*σ-2+θ*(p-1) := by
    have h₁':(θ:ℝ) ≤ σ := h₁
    have h₂':(2:ℝ) ≤ σ+p*θ := by exact_mod_cast h₂
    rw [abs_le]
    constructor <;> linarith
  have h₃ := mul_le_mul_of_nonneg_right habs hr
  have h₄ := mul_le_mul_of_nonneg_left hLocEqPos θ.2
  change (θ:ℝ)*_ ≤ (θ:ℝ)*_ at h₄
  linarith
omit [IsAlgClosed K] in
/-- 以乘σ的积约束乘θ的积 -/
theorem mulBd227 {ε θ σ t:ℝ≥0} (h:Compatible P R) (hle:PHM.Le (θ • P) R) (hd:SatH P R θ σ)
    (hY:IsBoxSum ((ε*θ) • P) (t • R) Y) (hQ:ExpSym Y Q) (hPQ:Compatible P Q) (ext16:Compatible R Q) :
    θ*(pairing Q P-pairing Y P) ≤ σ*(pairing Q R-pairing Y R) := by
  have hYBound:Compatible Y P := hY.topBoxH (xSmul P.topSmul _) (xSmul h.symm _)
  have hIndepE:Compatible Y R := hY.topBoxH (xSmul h _) (xSmul R.topSmul _)
  obtain ⟨⟨G, hG⟩, hMul19⟩ := hQ.le hM
  have err16:Compatible G P := hG.topBox2 hYBound hPQ.symm
  have empty10:Compatible G R := hG.topBox2 hIndepE ext16.symm
  have h₁:PHM.Le Y ((ε+t) • R) := eNNRealBd hY (box3 R ε t) (by simpa only [PHM.mul29] using hle.smul ε)
  have h₂:PHM.Le G ((p:ℝ≥0) • Y) := (hCA2 hG.symm).trans hMul19 (boxCond hG.1.symm _)
  have h₃:PHM.Le G (((p:ℝ≥0)*(ε+t)) • R) :=
    h₂.trans (by simpa only [PHM.mul29] using h₁.smul p) (boxCond empty10 _)
  have h₄ := hd G _ h₃ err16.symm
  rw [hG.tendstoGtTop4 hYBound err16, hG.tendstoGtTop4 hIndepE empty10, matIdEq4 G, matIdEq4 G]
  simpa only [add_sub_cancel_left] using h₄
omit [IsAlgClosed K] in
/-- 用和控制乘2的积 -/
theorem submonLePow {ε θ σ t:ℝ≥0} (hR:R.IsStarExtremal) (h:Compatible P R) (hle:PHM.Le (θ • P) R) (hd:SatH P R θ σ)
    (hε:0 < ε) (ht:ε*σ+t = 1) (hY:IsBoxSum ((ε*θ) • P) (t • R) Y) (hQ:ExpSym Y Q) (hPQ:Compatible P Q)
    (ext16:Compatible R Q):2*(p-1)*sMon7 (θ • P) (σ • R) R ≤ (p-1)*(σ*pairing R R-θ*pairing P R) +
      ε*((2+(p+1)/2)*(σ^2*pairing R R-2*σ*θ*pairing P R+θ^2*pairing P P)) := by
  have hYBound:Compatible Y P := hY.topBoxH (xSmul P.topSmul _) (xSmul h.symm _)
  have hIndepE:Compatible Y R := hY.topBoxH (xSmul h _) (xSmul R.topSmul _)
  have ht':(t:ℝ) = 1-ε*σ := by
    have:(ε:ℝ)*σ+t = 1 := by exact_mod_cast ht
    linarith
  have e: ∀ Z, Compatible P Z → Compatible R Z → pairing Y Z = ε*θ*pairing P Z+(1-ε*σ)*pairing R Z := fun Z hP hR => by
    rw [hY.tendstoGtTop4 (xSmul hP _) (xSmul hR _), mul49, mul49, ht', NNReal.coe_mul]
  have hN:sMon7 Y R R = ε*sMon7 (θ • P) (σ • R) R := by
    have hsum := box3 R (ε*σ) t
    rw [ht, PHM.xId5] at hsum
    rw [sMon3 hY hsum (h.smul _ _), ← PHM.mul29, ← PHM.mul29, sMon4]
  have h₁ := mulBd227 hM h hle hd hY hQ hPQ ext16
  have h₂ := powLeSMon hR hIndepE
  have h₃:R.S^2 ≤ completionE R Q^2 := pow_le_pow_left₀ (valNN _) (completionBd hM R hQ.placeA) 2
  rw [hQ.eq, completionEqPow hQ.compat, mul_pow, dist57 hIndepE, hN, ← tendstoGtTop9] at h₂
  rw [completionEqPow ext16, ← tendstoGtTop9] at h₃
  rw [e Y hYBound.symm hIndepE.symm, matIdEq4 P Y, matIdEq4 R Y, e Q hPQ ext16] at h₂
  rw [matIdEq4 Q, matIdEq4 Q] at h₁
  rw [e P P.topSmul h.symm, e R h R.topSmul, matIdEq4 R P] at h₁ h₂
  have hk:(0:ℝ) < (p+1)*ε := by positivity
  refine le_of_mul_le_mul_left ?_ hk
  have h₄ := mul_le_mul_of_nonneg_left h₁ hk.le
  linarith
omit [IsAlgClosed K] in
/-- 线性组合传递PHM.Le条件 -/
theorem linarSmulGe {θ σ:ℚ≥0} (hR:R.IsStarExtremal) (h:Compatible P R) (sat:IsSaturatedA P R) (hle:PHM.Le ((θ:ℝ≥0) • P) R)
    (hd:SatH P R θ σ):PHM.Le ((θ:ℝ≥0) • P) ((σ:ℝ≥0) • R) := by
  refine linar hle (h.smul _ _) (xSmul R.topSmul _) ?_
  have hp:(0:ℝ) < p-1 := by linarith [pBound (p := p)]
  rw [sMonE, mul49, mul49, le_div_iff₀ two_pos]
  refine le_of_mul_le_mul_left ?_ hp
  set D:ℝ := (2+(p+1)/2)*(((σ:ℝ≥0):ℝ)^2*pairing R R-2*(σ:ℝ≥0)*(θ:ℝ≥0)*pairing P R +
    ((θ:ℝ≥0):ℝ)^2*pairing P P) with hD
  have hlim:Tendsto (fun n:ℕ => (p-1)*((σ:ℝ≥0)*pairing R R-(θ:ℝ≥0)*pairing P R)+1/((n:ℝ)+1)*D)
      atTop (𝓝 ((p-1)*((σ:ℝ≥0)*pairing R R-(θ:ℝ≥0)*pairing P R))) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const D).const_add _
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop ⌈σ⌉₊] with n hn
  have hε:1/((n:ℚ≥0)+1)*σ ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (Nat.ceil_le.1 hn).trans le_self_add
  obtain ⟨Y, Q, hY, hQ, hPQ, ext16⟩ := sat (1/((n:ℚ≥0)+1)*θ) (1-1/((n:ℚ≥0)+1)*σ)
  rw [NNRat.cast_mul] at hY
  have h₁ := submonLePow hM hR h hle hd (by positivity) (by exact_mod_cast add_tsub_cancel_of_le hε) hY hQ hPQ ext16
  rw [← hD] at h₁
  have h₂:(((1/((n:ℚ≥0)+1):ℚ≥0):ℝ≥0):ℝ) = 1/((n:ℝ)+1) := by simp
  rw [h₂] at h₁
  linarith
omit [IsAlgClosed K] in
/-- 选取θ使PHM.Le (θ'•P) R -/
theorem exTopBd (hR:R.IsStarExtremal) (hP:P.IsStarExtremal) (h:Compatible P R) (sat:IsSaturatedA P R) {θ:ℝ≥0}
    (hθ:1 < p*θ) (hIcoMem:θ < 1) (hle:PHM.Le (θ • P) R): ∃ θ' > θ, PHM.Le (θ' • P) R := by
  have h0:θ ≠ 0 := by rintro rfl; simp at hθ
  have h2:2-p*θ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub_def, max_lt_iff]
    have:(1:ℝ) < p*θ := by exact_mod_cast hθ
    exact ⟨by push_cast; linarith, by simp⟩
  obtain ⟨σ, hσ, hσ'⟩ := xStrictBd (max_lt hIcoMem h2)
  rw [max_lt_iff] at hσ
  have algMap146:(σ:ℝ≥0) ≠ 0 := (pos_of_gt hσ.1).ne'
  obtain ⟨τ, hτ, hτ'⟩ := xStrictBd (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hσ')
  have hd:SatH P R τ σ :=
    (smulMul hM hR hP h hle hσ.1.le (tsub_le_iff_right.1 hσ.2.le)).mono hτ'.le le_rfl
  have h₁ := (linarSmulGe hM hR h sat ((actSmul P hτ'.le).trans hle (xSmul h _)) hd).smul (σ:ℝ≥0)⁻¹
  rw [aE27 algMap146, PHM.mul29] at h₁
  exact ⟨_, (lt_inv_mul_iff₀ (pos_iff_ne_zero.2 algMap146)).2 hτ, h₁⟩
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM in
/-- 推出PHM.Le (θ•P) R -/
theorem tendstoTop16 (h:Compatible P R) {u:ℕ → ℝ≥0} {θ:ℝ≥0} (hu:Tendsto u atTop (𝓝 θ))
    (hle: ∀ n, PHM.Le (u n • P) R):PHM.Le (θ • P) R := by
  have hc: ∀ z:M.F, Tendsto (fun n => u n • z) atTop (𝓝 (θ • z)) := fun z =>
    (RMA.contGe.tendsto (θ, z)).comp (hu.prodMk_nhds tendsto_const_nhds)
  exact PHM.Le.ecA (Y := fun _ => R) hle (fun _ _ => P.topSmul.smul _ _) (fun _ _ => xSmul h _)
    (fun _ _ => R.topSmul) ⟨hc _, hc _⟩ ⟨tendsto_const_nhds, tendsto_const_nhds⟩
omit [IsAlgClosed K] in
/-- 反证得PHM.Le P R -/
theorem downSmul (hR:R.IsStarExtremal) (hP:P.IsStarExtremal) (h:Compatible P R) (sat:IsSaturatedA P R) {θ:ℝ≥0}
    (hθ:1 < p*θ) (hle:PHM.Le (θ • P) R):PHM.Le P R := by
  have down: ∀ {s t:ℝ≥0}, s ≤ t → PHM.Le (t • P) R → PHM.Le (s • P) R := fun hst ht =>
    (actSmul P hst).trans ht (xSmul h _)
  set A:Set ℝ≥0 := {t | t ≤ 1 ∧ PHM.Le (t • P) R}
  have hbdAux:BddAbove A := ⟨1, fun t ht => ht.1⟩
  have hmem: ∀ {t:ℝ≥0}, PHM.Le (t • P) R → min t 1 ∈ A := fun ht => ⟨min_le_right _ _, down (min_le_left _ _) ht⟩
  obtain ⟨u, -, hu, hMem_23⟩ := exists_seq_tendsto_sSup ⟨_, hmem hle⟩ hbdAux
  have hsup:PHM.Le (sSup A • P) R := tendstoTop16 h hu fun n => (hMem_23 n).2
  by_cases h1:1 ≤ sSup A
  · simpa only [PHM.xId5] using down h1 hsup
  rw [not_le] at h1
  have hLamMem3:θ ≤ sSup A := (min_le_iff.1 (le_csSup hbdAux (hmem hle))).resolve_right h1.not_ge
  obtain ⟨θ', hIcoMem, hle'⟩ := exTopBd hM hR hP h sat (hθ.trans_le (by gcongr)) h1 hsup
  exact absurd (le_csSup hbdAux (hmem hle')) (lt_min hIcoMem h1).not_ge
end APF.ResGeo.CosDist
end
end

/- P.M60011 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N}
namespace PHM
variable [IsAlgClosed K] (hM:M.mass = 1) {X G L P R T T' W:PHM a}
include hM
omit [IsAlgClosed K] in
/-- 把G.star化为APF.RMA.box -/
theorem starEqSetoid (hL:L.IsStarExtremal) (h₁:PHM.Le G L) (h₂:PHM.Le L ((p:ℝ≥0) • G)) {C:ℝ≥0} (hT:PHM.Le T (C • L))
    (hT':PHM.Le T' (C • L)) (hc:Compatible T T') (h0:pairing T T' = 0) (hW:IsBoxSum (((p:ℝ≥0)+1) • G) T' W)
    (hW':IsBoxSum ((2:ℝ≥0) • L) T W) (s):G.star 1 (ptEmb p s) = (APF.RMA.box (T.ptFil s) (T'.ptFil s)) :=
  CosDist.starEqSetoid hM hL h₁ h₂ hT hT' hc h0 hW hW' s
omit [IsAlgClosed K] in
/-- 点与超平面中有PHM.Le P R -/
theorem downSmul (hR:R.IsStarExtremal) (hP:P.IsStarExtremal) (h:Compatible P R)
    (sat: ∀ s t:ℚ≥0, ∃ Y Q:PHM a, IsBoxSum ((s:ℝ≥0) • P) ((t:ℝ≥0) • R) Y ∧ ExpSym Y Q ∧
      Compatible P Q ∧ Compatible R Q)
    {θ:ℝ≥0} (hθ:1 < p*θ) (hle:PHM.Le (θ • P) R):PHM.Le P R :=
  CosDist.downSmul hM hR hP h sat hθ hle
end PHM
end APF.ResGeo
end
end

/- P.M11194 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N}
namespace SpectralRep
open PHM CompatRing
variable [IsAlgClosed K] (hM:M.mass = 1) {X:PHM a} (B:SpectralRep X)
include hM
omit [IsAlgClosed K] in
/-- 由coe_injective推得indicatorEqv -/
private theorem indicatorEqv (γ:BddWt) {A:Set ℝ} (hA:MeasurableSet A) {n:ℤ} (h:A ⊆ γ.idlInc n) :
    (B.ofWt (γ.on hA)).IsStarExtremal := by
  have indicatorE := (B.isStarExtremal_indicator A (BddWt.idA.on hA) fun _ => rfl).powGe2 hM n
  refine indicatorE.congr hM (eqvA (B.eqv26 fun μ hμ => ?_))
  change A.indicator γ.1 μ = _*A.indicator Real.toNNReal μ
  by_cases hμA:μ ∈ A
  · rw [Set.indicator_of_mem hμA, Set.indicator_of_mem hμA]
    apply NNReal.coe_injective
    rw [h hμA, NNReal.coe_mul, Real.coe_toNNReal _ (zero_le_one.trans hμ.1), mul_comm]
    simp
  · rw [Set.indicator_of_notMem hμA, Set.indicator_of_notMem hμA, mul_zero]
omit [IsAlgClosed K] in
/-- 由mprA推得unionHA -/
private theorem unionHA (γ:BddWt) {A A':Set ℝ} (hA:MeasurableSet A) (hA':MeasurableSet A')
    (h:Disjoint A A') (h₁:(B.ofWt (γ.on hA)).IsStarExtremal) (h₂:(B.ofWt (γ.on hA')).IsStarExtremal) :
    (B.ofWt (γ.on (hA.union hA'))).IsStarExtremal := by
  refine IsStarExtremal.mprA hM (B.add (γ.on hA) (γ.on hA') _ (congrFun (Set.indicator_union_of_disjoint h γ.1))) ?_ h₁ h₂
  rw [B.pairing_ofWeight_eq_integral]
  refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  change ((A.indicator γ.1 μ:ℝ≥0)*(A'.indicator γ.1 μ:ℝ≥0):ℝ) = 0
  by_cases hμ:μ ∈ A
  · simp [Set.indicator_of_notMem (Set.disjoint_left.1 h hμ)]
  · simp [Set.indicator_of_notMem hμ]
omit [IsAlgClosed K] in
/-- 由induction_on推得msUnionGt -/
private theorem msUnionGt (γ:BddWt) (s:Finset ℤ) :
    (B.ofWt (γ.on (s.measurableSet_biUnion fun n _ => γ.msInc n))).IsStarExtremal := by
  induction s using Finset.induction_on with
  | empty => exact B.indicatorEqv hM γ _ (n := 0) (by simp)
  | insert n s _ ih =>
    have hs := s.measurableSet_biUnion fun n _ => γ.msInc n
    have h := B.unionHA hM γ hs ((γ.msInc n).diff hs) Set.disjoint_sdiff_right ih
      (B.indicatorEqv hM γ _ Set.sdiff_subset)
    simpa only [Finset.set_biUnion_insert, Set.union_sdiff_self, Set.union_comm] using h
omit [IsAlgClosed K] hM in
/-- 用of_forall推出sf3 -/
private theorem limTendstoGt (γ:BddWt) {A:ℕ → Set ℝ} (hA: ∀ n, MeasurableSet (A n))
    (h: ∀ μ ∈ Set.Ico (1:ℝ) p, γ.1 μ = 0 ∨ ∀ᶠ n in atTop, μ ∈ A n) :
    sf3 (fun n => B.ofWt (γ.on (hA n))) (B.ofWt γ) := by
  have lim:Tendsto (fun n => ∫ μ, ((γ.on (hA n)).1 μ-γ.1 μ:ℝ)^2 ∂B.m) atTop (𝓝 (∫ _, 0 ∂B.m)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) (B.intgGtReal γ γ)
      (fun n => .of_forall fun μ => ?_) (B.evalAdj2.mono fun μ hμ => tendsto_const_nhds.congr' ?_)
    · exact (((γ.on (hA n)).2.1.coe_nnreal_real.sub γ.2.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
    · by_cases hμ:μ ∈ A n
      · simp [BddWt.on, hμ, mul_self_nonneg]
      · simp [BddWt.on, hμ, sq]
    · rcases h μ hμ with h | h
      · exact .of_forall fun n => by by_cases hn:μ ∈ A n <;> simp [BddWt.on, hn, h]
      · exact h.mono fun n hn => by simp [BddWt.on, hn]
  have root := lim.sqrt
  rw [integral_zero, Real.sqrt_zero] at root
  constructor <;> refine tendsto_iff_dist_tendsto_zero.2 (root.congr fun n => ?_)
  · rw [← (B.distEqSm _ _).1, Real.sqrt_sq dist_nonneg]
  · rw [← (B.distEqSm _ _).2, Real.sqrt_sq dist_nonneg]
omit [IsAlgClosed K] in
/-- 推出(B.ofWt γ).IsStarExtremal -/
theorem limIcc (γ:BddWt) (h: ∀ μ ∈ Set.Ico (1:ℝ) p, γ.1 μ = 0 ∨ ∃ n:ℤ, γ.1 μ = μ*(p:ℝ)^n) :
    (B.ofWt γ).IsStarExtremal := by
  have lim := B.limTendstoGt γ (fun N:ℕ => (Finset.Icc (-N:ℤ) N).measurableSet_biUnion fun n _ => γ.msInc n)
    fun μ hμ => (h μ hμ).imp_right fun ⟨n, hn⟩ => (eventually_ge_atTop n.natAbs).mono fun N hN =>
      Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) hn
  exact IsStarExtremal.ecA hM (fun N => B.msUnionGt hM γ _) lim.1 lim.2
omit [IsAlgClosed K] in
/-- 推出(B.ofWt γ.prPr).IsStarExtremal -/
theorem limStar (γ:BddWt):(B.ofWt γ.prPr).IsStarExtremal := B.limIcc hM _ fun _ => γ.pow121
omit [IsAlgClosed K] in
/-- 把star化为数乘 -/
theorem starEqSmul (γ:BddWt) (s) :
    (B.ofWt γ).star 1 (ptEmb p s) = (B.ofWt ((γ.logbSmul.add γ.smulPr).smul 2)).ptFil s := by
  have smul := fun c (δ:BddWt (p := p)) => B.smul c δ (δ.smul c) fun _ => rfl
  have le: ∀ {c} {δ δ':BddWt (p := p)}, (∀ μ ∈ Set.Ico (1:ℝ) p, δ.1 μ ≤ c*δ'.1 μ) →
      PHM.Le (B.ofWt δ) (c • B.ofWt δ') := fun h => (B.logbBox (γ' := .smul _ _) h).congr (eqvA2 _) (smul _ _)
  have hW := B.add (γ.smul (p+1)) (γ.logbSmul.smul 2) (.add _ _) fun _ => rfl
  have hW':IsBoxSum (B.ofWt (γ.prPr.smul 2)) (B.ofWt (γ.smulPr.smul 2)) _ :=
    B.box5 (bs2 := (γ.smul (p+1)).add (γ.logbSmul.smul 2)) fun _ => γ.evalEqUniv2
  have suppE:pairing (B.ofWt (γ.smulPr.smul 2)) (B.ofWt (γ.logbSmul.smul 2)) = 0 := by
    rw [B.pairing_ofWeight_eq_integral]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((2*γ.smulPr.1 μ:ℝ≥0)*(2*γ.logbSmul.1 μ:ℝ≥0):ℝ) = 0
    rw [← NNReal.coe_mul, mul_mul_mul_comm, γ.mulEqZero15, mul_zero, NNReal.coe_zero]
  rw [starEqSetoid hM (B.limStar hM γ) (B.logbBox fun _ => γ.nLeCoeLe) (le fun _ => γ.lamBd12)
    (le fun _ => γ.mulLeAdd12) (le fun μ _ => γ.mulLeAdd20 μ) (B.topBoxH _ _) suppE
    (box2 hW (smul _ _) (eqvA2 _) (eqvA2 _)) (box2 hW' (smul _ _) (eqvA2 _) (eqvA2 _))]
  exact ((B.add _ _ _ fun μ => (mul_add _ _ _).trans (add_comm _ _)).setoidA s).symm
omit [IsAlgClosed K] in
/-- 改写得(B.ofWt γ).S^2=γ.mesPr B.m -/
theorem pow49 (γ:BddWt):(B.ofWt γ).S^2 = γ.mesPr B.m := by
  rw [← PHM.xId5 (B.ofWt γ), ← star11 hM _ 1 (ptEmb p OnePoint.infty), B.starEqSmul hM, setoidEqPow,
    ← tendstoGtTop9, B.pairing_ofWeight_eq_integral, ← integral_div]
  refine B.intId9 fun μ hμ => ?_
  rw [← γ.powEqPr2 hμ]
  change ((2*(γ.logbSmul.1 μ+γ.smulPr.1 μ):ℝ≥0)*(2*(γ.logbSmul.1 μ+γ.smulPr.1 μ):ℝ≥0):ℝ)/2 = _
  push_cast
  ring
omit [IsAlgClosed K] in
/-- 推出ExpSym (B.ofWt γ) (B.ofWt δ) -/
private theorem sqEqNonneg2 {γ δ:BddWt} (hδ:(B.ofWt δ).IsStarExtremal) (h: ∀ μ ∈ Set.Ico (1:ℝ) p,
    ((p+1)*γ.1 μ/2-δ.1 μ:ℝ)^2 = ((p+1)*γ.1 μ/2-BddWt.logbPr2 p (γ.1 μ) μ)^2) :
    ExpSym (B.ofWt γ) (B.ofWt δ) := by
  refine ⟨B.topBoxH γ δ, hδ, (sq_eq_sq₀ (valNN _) dist_nonneg).1 ?_⟩
  change (B.ofWt γ).S^2 = completionE _ _^2
  have e:γ.mesPr B.m = (∫ μ, ((p+1)*γ.1 μ-2*δ.1 μ:ℝ)^2 ∂B.m)/2 := by
    rw [← integral_div]
    exact B.intId9 fun μ hμ => by rw [← h μ hμ]; ring
  rw [B.pow49 hM, completionEqPow (B.topBoxH γ δ), e, constMul, tendstoGtTop9, tendstoGtTop9]
  ring
omit [IsAlgClosed K] in
/-- 改写验证ExpSym -/
theorem unusedSubMem (γ:BddWt):ExpSym (B.ofWt γ) (B.ofWt γ.prPr) :=
  B.sqEqNonneg2 hM (B.limStar hM γ) fun _ hμ => by rw [γ.logbPr3 hμ]
omit [IsAlgClosed K] hM in
/-- 环化简，把幂化为商 -/
theorem subMemE10 (γ:BddWt) (i):radius (B.subMemL γ.logbSmul γ.smulPr i)^2 = γ.mesPr B.m/2 := by
  rw [subEqInt, BddWt.mesPr, ← integral_div]
  exact B.intId9 fun μ hμ => by rw [← γ.subEqPr hμ]; ring
omit [IsAlgClosed K] in
/-- 化简证环化简验证ExpSym -/
theorem constA7 {l l':ℝ≥0} (h0:0 < l) (h:l < l') (h':l' < p*l) :
    ExpSym (B.ofWt (BddWt.const l).prPr) (B.ofWt (BddWt.const l').prPr) := by
  refine B.sqEqNonneg2 hM (B.limStar hM _) fun μ hμ => ?_
  have hμ0 := one_pos.trans_le hμ.1
  rw [BddWt.logbPr3 _ hμ, BddWt.logbPr3 _ hμ]
  simp only [BddWt.const]
  rw [BddWt.logbPr4 (t := l) h0 hμ0]
  rcases BddWt.logbPr5 (p := p) (t := l) (t' := l') h0 hμ0 h h' with e | e
  · rw [e]
  · rw [e]
    ring
omit [IsAlgClosed K] in
/-- 以积分表示半径平方 -/
theorem starEqLogb (l:ℝ≥0) (hl:0 < l):radius (X.star l OnePoint.infty)^2 =
    ∫ μ, 2*((p+1)*l/2-μ*(p:ℝ) ^ ⌈Real.logb p (l/μ)⌉)^2 ∂B.m := by
  rw [star11 hM, ← (B.constEqv l).S hM, B.pow49 hM]
  simp only [BddWt.mesPr, BddWt.const, BddWt.logbPr2, NNReal.coe_eq_zero, hl.ne', ↓reduceIte]
end SpectralRep
end APF.ResGeo
end
end

/- P.M07993 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectOnePt
open RMA CAT0 PHM
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M:FMS.{0} K} {a:Action (evGL p) M} {X:PHM a} (B:SpectralRep X)
/-- 用条件集定义setoid18 -/
def setoid18:Set (M.F × M.F) :=
  {g | ∃ δ:BddWt (p := p), (∃ s t, s ≠ t ∧ g = ((B.ofWt δ).ptFil s, (B.ofWt δ).ptFil t)) ∨
    (∃ s, g = ((B.ofWt δ).F (evalEqZero13 s), (B.ofWt δ).H (ptCovec s))) ∨ g = ((B.ofWt δ).V, (B.ofWt δ).V')}
/-- 按定义证ptFil属于setoid18 B -/
theorem setoidMem4 (δ) {s t} (h:s ≠ t):((B.ofWt δ).ptFil s, (B.ofWt δ).ptFil t) ∈ setoid18 B := ⟨δ, .inl ⟨s, t, h, rfl⟩⟩
/-- 按定义证F属于setoid18 B -/
theorem setoidMem5 (δ s):((B.ofWt δ).F (evalEqZero13 s), (B.ofWt δ).H (ptCovec s)) ∈ setoid18 B :=
  ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩
/-- 按定义证V属于setoid18 B -/
theorem topInlMem (δ):((B.ofWt δ).V, (B.ofWt δ).V') ∈ setoid18 B := ⟨δ, .inr (.inr rfl)⟩
/-- 按定义得L2F.IsOpp g.1 g.2 -/
theorem setoid15: ∀ g ∈ setoid18 B, L2F.IsOpp g.1 g.2 := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  exacts [setoid4 _ h, valEqZero32 _ (linZeroApply s) (valNeZero113 s), zeroNeOneSub _]
/-- 验证点与超平面的L2F.stepCan -/
theorem inlSetoid (δ ψ s) :
    L2F.stepCan ((B.ofWt δ).F (evalEqZero13 s)) ((B.ofWt δ).H (ptCovec s)) ((B.ofWt ψ).F (ptVec s)) :=
  (B.topBoxH ψ δ).impTopSmulEq (linZeroApply s) (valNeZero113 s) (valNeZero5 s) (.inl (valEqZero139 s))
/-- 用stepA推出L2F.stepCan -/
theorem setoidA16 (ψ): ∀ g ∈ setoid18 B, L2F.stepCan g.1 g.2 (B.ofWt ψ).V := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (matNonposMat (setoid4 _ h) (zeroNeOneSub _) ((B.topBoxH δ ψ).setoid5 s).1 ((B.topBoxH δ ψ).setoid5 t).1).1
  · rw [smEqvEq _ s]
    exact stepA (valEqZero32 _ (linZeroApply s) (valNeZero113 s)) (inlSetoid B δ ψ s)
      ((B.topBoxH ψ δ).impTopSmulEq (linZeroApply s) (valNeZero113 s) (valNeZero135 s) (.inr ⟨1, by simp⟩))
  · have h₀ := ((B.topBoxH ψ δ).setoid5 ((0:ZMod p):OnePoint (ZMod p))).2.1
    rw [zMod16] at h₀
    exact stepA (zeroNeOneSub _) h₀ ((B.topBoxH ψ δ).setoid5 OnePoint.infty).2.1
/-- 验证点与超平面的cPair -/
def OneMod (z:OnePoint (ZMod p) → M.F):Prop :=
  ∀ δ s, cPair (z s) ((B.ofWt δ).F (evalEqZero13 s)) = 0 ∧ cPair (z s) ((B.ofWt δ).H (ptCovec s)) = 0
variable {B} {z:OnePoint (ZMod p) → M.F}
/-- 改写验证L2F.stepCan -/
theorem OneMod.comapBdL (hz:OneMod B z) (δ s) :
    L2F.stepCan ((B.ofWt δ).F (evalEqZero13 s)) ((B.ofWt δ).H (ptCovec s)) (z s) :=
  ((setoid15 B _ (setoidMem5 B δ s)).sEqStep _).2 (by rw [(hz δ s).1, (hz δ s).2, add_zero])
/-- 改写证核对mapF对cPair的影响 -/
theorem OneMod.topMemEq (hz:OneMod B z) (σ:MvPIsLeft (setoid18 B)) (ψ s) :
    cPair (σ.d.mapF (z s)) (σ.d.mapF (B.ofWt ψ).V) = cPair (σ.d.mapF (z s)) (σ.d.mapF ((B.ofWt ψ).F (ptVec s))) := by
  have topA := σ.topA _ (setoidMem5 B ψ s)
  have h₁ := mat36 σ.d topA (hz.comapBdL ψ s)
  have h₂ := mat36 σ.d topA (inlSetoid B ψ ψ s)
  rw [smEqvEq _ s, (σ.contContEq (setoidMem5 B ψ s) (inlSetoid B ψ ψ s)).1,
    BindD.matBd topA ((topA.sEqStep _).1 h₂.1) ((topA.sEqStep _).1 h₁.1), h₁.2.1, (hz ψ s).1, add_zero]
/-- 用cPair控制商 -/
theorem OneMod.setoidBd6 (hz:OneMod B z) (σ:MvPIsLeft (setoid18 B)) (ψ s) :
    cPair (σ.d.mapF (z s)) (σ.d.mapF (B.ofWt ψ).V)/2 ≤ cPair (σ.d.mapF (z s)) (σ.d.mapF ((B.ofWt ψ).ptFil s)) := by
  have h₁ := matBd (σ.d.mapF (z s)) (σ.d.mapF ((B.ofWt ψ).F (ptVec s))) (σ.d.mapF ((B.ofWt ψ).H (ptCovec s)))
  have h₂ := matBd10 σ.d (z s) ((B.ofWt ψ).H (ptCovec s))
  rw [hz.topMemEq, ptFil, matEq, (σ.contContEq (setoidMem5 B ψ s) (inlSetoid B ψ ψ s)).2, matE2]
  rw [(hz ψ s).2] at h₂
  push_cast
  linarith
/-- 用求和定义cardOnePt -/
def cardOnePt (z:OnePoint (ZMod p) → M.F) (σ:MvPIsLeft (setoid18 B)) (ψ:BddWt (p := p)):ℝ :=
  ∑ s, cPair (σ.d.mapF (z s)) (σ.d.mapF (B.ofWt ψ).V)
/-- 将card值化为p+1 -/
theorem onePtE:(Fintype.card (OnePoint (ZMod p)):ℝ) = p+1 := by
  have h:Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [h, Fintype.card_option, ZMod.card, Nat.cast_succ]
/-- 化简证mat54为零 -/
theorem setoidEqZero2 [IsAlgClosed K] (hM:M.mass = 1) (σ:MvPIsLeft (setoid18 B)) {u} (hu:(B.ofWt u).IsStarExtremal) :
    mat54 (fun s => (2/((p:ℝ≥0)+1)) • σ.d.mapF ((B.ofWt u).ptFil s)) = 0 := by
  have hn: ∀ s, radius ((B.ofWt u).ptFil s) = radius ((B.ofWt u).ptFil OnePoint.infty) := fun s => by
    rw [← sq_eq_sq₀ (valNN _) (valNN _), setoidEqPow, setoidEqPow]
  have h₁:(p-1)*radius ((B.ofWt u).ptFil OnePoint.infty) = mat54 (B.ofWt u).ptFil := by
    rw [← show radius _ = _ from hu, PHM.star, mat54]
    simp only [one_smul]
  exact matEqZero60 ((subAppEq2 σ.d).trans hM) (fun s => σ.d.mapF ((B.ofWt u).ptFil s))
    (fun s t h => σ.topA ((B.ofWt u).ptFil s, (B.ofWt u).ptFil t) (setoidMem4 B u h))
    (fun s => (matWithEq σ.d _).trans (hn s)) (h₁.trans_le (matBd16 hM σ.d (B.ofWt u).ptFil))
/-- 清分母时用和式控制mat54 z^2 -/
theorem OneMod.powLeSum [IsAlgClosed K] (hM:M.mass = 1) (hz:OneMod B z) (σ:MvPIsLeft (setoid18 B)) {u}
    (hu:(B.ofWt u).IsStarExtremal) :
    mat54 z^2 ≤ (p+1) * ∑ s, radius (z s)^2-2*cardOnePt z σ u+2*radius ((B.ofWt u).f 0)^2 := by
  have hk:(0:ℝ) < p+1 := by positivity
  set L:OnePoint (ZMod p) → σ.N.F := fun s => (2/((p:ℝ≥0)+1)) • σ.d.mapF ((B.ofWt u).ptFil s) with hL
  have h₁:mat54 z ≤ ∑ s, dist (σ.d.mapF (z s)) (L s) := by
    have h := matBd82 ((subAppEq2 σ.d).trans hM) (fun s => σ.d.mapF (z s)) L
    rw [hL, setoidEqZero2 hM σ hu, zero_add] at h
    exact (matBd16 hM σ.d z).trans h
  have h₂: ∀ s, (p+1)*dist (σ.d.mapF (z s)) (L s)^2 ≤ (p+1)*radius (z s)^2 -
      2*cPair (σ.d.mapF (z s)) (σ.d.mapF (B.ofWt u).V)+2*radius ((B.ofWt u).f 0)^2/(p+1) := fun s => by
    have h := hz.setoidBd6 σ u s
    rw [intIoi, hL, val3, matE2, matWithEq, matWithEq, mul_pow, setoidEqPow]
    push_cast
    have e: ∀ n f i:ℝ, (p+1:ℝ)*(n+(2/(p+1))^2*(f/2)-2*(2/(p+1)*i)) =
        (p+1)*n-4*i+2*f/(p+1) := fun n f i => by field_simp; ring
    rw [e]
    linarith
  have h₃ := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s => dist (σ.d.mapF (z s)) (L s))
  rw [Finset.card_univ, onePtE, Finset.mul_sum] at h₃
  have h₄ := Finset.sum_le_sum fun s (_:s ∈ Finset.univ) => h₂ s
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (2:ℝ), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, onePtE, mul_div_cancel₀ _ hk.ne', ← Finset.mul_sum _ (fun s => radius (z s)^2)] at h₄
  exact ((pow_le_pow_left₀ (valNN _) h₁ 2).trans h₃).trans h₄
/-- 用差定义setoidSmul -/
def setoidSmul (z:OnePoint (ZMod p) → M.F) (c:BddWt (p := p)) (σ:MvPIsLeft (setoid18 B)) (ψ:BddWt (p := p)):ℝ :=
  cardOnePt z σ ψ-(p+1)*pairing (B.ofWt ψ) (B.ofWt c)
variable {c:BddWt (p := p)}
/-- 环化简，将setoidSmul化为积 -/
theorem setoidSmulE (σ:MvPIsLeft (setoid18 B)) (t:ℝ≥0) (ψ):setoidSmul z c σ (ψ.smul t) = t*setoidSmul z c σ ψ := by
  have h := B.smul t ψ (ψ.smul t) fun _ => rfl
  simp only [setoidSmul, cardOnePt, pairing, boxBoxEq h, flatMemEq, matEq, matE2, h.1]
  rw [← Finset.mul_sum, f, nullEq, mat4]
  ring
/-- 用和定义evalBd -/
def evalBd (B:SpectralRep X) (z:OnePoint (ZMod p) → M.F) (c:BddWt (p := p)):ℝ :=
  2 * ∑ s, radius (z s)+(p+1)*radius ((B.ofWt c).f 0)
/-- 推出0≤evalBd B z c -/
theorem evalBdNonneg:0 ≤ evalBd B z c :=
  (add_nonneg) (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => valNN _))
    (mul_nonneg (by positivity) (valNN _))
/-- 用和控制setoidSmul -/
theorem setoidSmulBd (σ:MvPIsLeft (setoid18 B)) (ψ ψ') :
    setoidSmul z c σ ψ ≤ setoidSmul z c σ ψ'+evalBd B z c*dist ((B.ofWt ψ).f 0) ((B.ofWt ψ').f 0) := by
  set ρ := dist ((B.ofWt ψ).f 0) ((B.ofWt ψ').f 0) with hρ
  have h₁: ∀ s, cPair (σ.d.mapF (z s)) (σ.d.mapF (B.ofWt ψ).V) ≤
      cPair (σ.d.mapF (z s)) (σ.d.mapF (B.ofWt ψ').V)+radius (z s)*(2*ρ) := fun s => by
    have h := matLeDist (σ.d.mapF (z s)) (σ.d.mapF (B.ofWt ψ).V) (σ.d.mapF (B.ofWt ψ').V)
    have h' := (lipschitzWith3 σ.d).dist_le_mul (B.ofWt ψ).V (B.ofWt ψ').V
    rw [NNReal.coe_one, one_mul] at h'
    rw [matWithEq] at h
    linarith [mul_le_mul_of_nonneg_left (h'.trans (distLeReal2 (B.topBoxH ψ ψ'))) (valNN (z s))]
  have h₂ := Finset.sum_le_sum fun s (_:s ∈ Finset.univ) => h₁ s
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h₂
  have h₃ := matLeDist ((B.ofWt c).f 0) ((B.ofWt ψ').f 0) ((B.ofWt ψ).f 0)
  rw [dist_comm, ← hρ, matE, matE ((B.ofWt c).f 0)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show (0:ℝ) ≤ p+1 by positivity)
  simp only [setoidSmul, cardOnePt, evalBd, pairing]
  linarith
/-- 要求setoidSmul z c σ ψ≤C -/
def NumRk5 (B:SpectralRep X) (z:OnePoint (ZMod p) → M.F) (c ψ:BddWt (p := p)) (C:ℝ):Prop :=
  ∀ σ:MvPIsLeft (setoid18 B), setoidSmul z c σ ψ ≤ C
/-- 逐项时用和控制setoidSmul -/
theorem NumRk5.eNNRealBd {mat953 ψ₁ ψ C} (h:NumRk5 B z c mat953 C) (hs:IsBoxSum (B.ofWt mat953) (B.ofWt ψ₁) (B.ofWt ψ))
    (σ:MvPIsLeft (setoid18 B)):setoidSmul z c σ ψ ≤ C+setoidSmul z c σ ψ₁ := by
  obtain ⟨τ, hle, heq, haddAux⟩ := σ.mat320 (setoidA16 B ψ₁)
  have h₁:cardOnePt z σ ψ ≤ cardOnePt z τ ψ := Finset.sum_le_sum fun s _ => hle (z s) (B.ofWt ψ).V
  have h₂:cardOnePt z τ ψ₁ = cardOnePt z σ ψ₁ := Finset.sum_congr rfl fun s _ => heq (z s)
  have h₃:cardOnePt z τ ψ = cardOnePt z τ mat953+cardOnePt z τ ψ₁ := by
    have hk := setoidA16 B mat953 _ (topInlMem B ψ₁)
    dsimp only at hk
    rw [cardOnePt, cardOnePt, cardOnePt, ← Finset.sum_add_distrib, topParEq hs, (τ.contContEq (topInlMem B ψ₁) hk).1]
    exact Finset.sum_congr rfl fun s _ => haddAux (z s) (B.ofWt mat953).V
  have h₄ := h τ
  rw [setoidSmul] at h₄
  rw [setoidSmul, setoidSmul, hs.tendstoGtTop4 (B.topBoxH mat953 c) (B.topBoxH ψ₁ c)]
  linarith
/-- 推出NumRk5 B z c ψ (C₀+C₁) -/
theorem NumRk5.add {mat953 ψ₁ ψ C₀ C₁} (h₀:NumRk5 B z c mat953 C₀) (h₁:NumRk5 B z c ψ₁ C₁)
    (hs:IsBoxSum (B.ofWt mat953) (B.ofWt ψ₁) (B.ofWt ψ)):NumRk5 B z c ψ (C₀+C₁) :=
  fun σ => (h₀.eNNRealBd hs σ).trans (by linarith [h₁ σ])
/-- 点与超平面中传递NumRk5条件 -/
theorem NumRk5.evalBd4 {ψ ψ' C ρ} (h:NumRk5 B z c ψ' C) (hρ:dist ((B.ofWt ψ).f 0) ((B.ofWt ψ').f 0) ≤ ρ) :
    NumRk5 B z c ψ (C+evalBd B z c*ρ) :=
  fun σ => (setoidSmulBd σ ψ ψ').trans (add_le_add (h σ) (mul_le_mul_of_nonneg_left hρ evalBdNonneg))
end APF.ResGeo.PerfectOnePt
end
end

/- P.M31248 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectOnePt
open RMA CAT0 PHM
section hG12
variable {p:ℕ}
open Classical in
/-- 分类证A.piecewise可测 -/
theorem msPiecewise {A:Set ℝ} (hA:MeasurableSet A) (γ δ:BddWt (p := p)) :
    Measurable (A.piecewise γ.1 δ.1) ∧ BddAbove (A.piecewise γ.1 δ.1 '' Ico 1 p) := by
  refine ⟨γ.2.1.piecewise hA δ.2.1, (γ.2.2.union δ.2.2).mono ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h:μ ∈ A
  · exact .inl ⟨μ, hμ, (piecewise_eq_of_mem _ _ _ h).symm⟩
  · exact .inr ⟨μ, hμ, (piecewise_eq_of_notMem _ _ _ h).symm⟩
/-- 组合BddWt数据得到normLeFn -/
def normLeFn {A:Set ℝ} (hA:MeasurableSet A) (γ δ:BddWt (p := p)):BddWt (p := p) := ⟨_, msPiecewise hA γ δ⟩
/-- 核对normLeFn与γ.1 μ相等 -/
theorem mulIcc {A:Set ℝ} (hA:MeasurableSet A) (γ δ:BddWt (p := p)) {μ} (h:μ ∈ A) :
    (normLeFn hA γ δ).1 μ = γ.1 μ := by classical exact piecewise_eq_of_mem _ _ _ h
/-- 核对normLeFn与δ.1 μ相等 -/
theorem piecewiseEqNotSmul {A:Set ℝ} (hA:MeasurableSet A) (γ δ:BddWt (p := p)) {μ} (h:μ ∉ A) :
    (normLeFn hA γ δ).1 μ = δ.1 μ := by classical exact piecewise_eq_of_notMem _ _ _ h
/-- 展开得(γ.smul t).1 μ=t*γ.1 μ -/
theorem mul129 (t:ℝ≥0) (γ:BddWt (p := p)) (μ):(γ.smul t).1 μ = t*γ.1 μ := rfl
/-- 展开证核对γ.logbPr与差相等 -/
theorem icoMs (γ δ:BddWt (p := p)) (μ):(γ.logbPr δ).1 μ = γ.1 μ-δ.1 μ := rfl
/-- 选取R使γ.1 μ≤R -/
theorem ptsLeEval (γ:BddWt (p := p)): ∃ R:ℝ≥0, ∀ μ ∈ Ico (1:ℝ) p, γ.1 μ ≤ R :=
  let ⟨R, hR⟩ := γ.2.2; ⟨R, fun μ hμ => hR ⟨μ, hμ, rfl⟩⟩
/-- 证明γ.1 μ:ℝ可测 -/
theorem measGt (γ:BddWt (p := p)):Measurable fun μ => (γ.1 μ:ℝ) := γ.2.1.coe_nnreal_real
end hG12
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M:FMS.{0} K} {a:Action (evGL p) M} {X:PHM a} (B:SpectralRep X)
/-- μ属于Ico -/
theorem icoMem: ∀ᵐ μ ∂B.m, μ ∈ Ico (1:ℝ) p := B.supp
/-- 改写证转换数域证γ.1可积 -/
theorem intgGtReal (γ δ:BddWt (p := p)):Integrable (fun μ => (γ.1 μ*δ.1 μ:ℝ)) B.m := by
  have := B.fin
  obtain ⟨R, hR⟩ := ptsLeEval γ
  obtain ⟨R', hR'⟩ := ptsLeEval δ
  refine Integrable.of_bound ((measGt γ).mul (measGt δ)).aestronglyMeasurable (R*R') ?_
  filter_upwards [icoMem B] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' (hR μ hμ) (hR' μ hμ)
/-- 构造IsBoxSum所需见证 -/
theorem icoBox {mat953 ψ₁ ψ:BddWt (p := p)} (h: ∀ μ ∈ Ico (1:ℝ) p, ψ.1 μ = mat953.1 μ+ψ₁.1 μ) :
    IsBoxSum (B.ofWt mat953) (B.ofWt ψ₁) (B.ofWt ψ) := by
  have h₁ := B.add mat953 ψ₁ (mat953.add ψ₁) fun _ => rfl
  have h₂:PHM.Eqv (B.ofWt ψ) (B.ofWt (mat953.add ψ₁)) := B.eqv24 ((icoMem B).mono h)
  exact ⟨h₁.1, h₂.1.trans h₁.2.1, h₂.2.trans h₁.2.2⟩
/-- 以平方根项估计距离 -/
theorem distBd35 {ψ ψ':BddWt (p := p)} {A:Set ℝ} (hA:MeasurableSet A) {ε:ℝ} (hε:0 ≤ ε)
    (h: ∀ μ ∈ Ico (1:ℝ) p, |(ψ.1 μ:ℝ)-ψ'.1 μ| ≤ ε) (h': ∀ μ ∈ Ico (1:ℝ) p, μ ∉ A → ψ.1 μ = ψ'.1 μ) :
    dist ((B.ofWt ψ).f 0) ((B.ofWt ψ').f 0) ≤ ε * √(B.m.real A) := by
  have := B.fin
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [(B.distEqSm ψ ψ').1, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ hA]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((integrable_const _).indicator hA) ?_
  filter_upwards [icoMem B] with μ hμ
  by_cases hμA:μ ∈ A
  · rw [indicator_of_mem hμA]
    exact sq_le_sq' (abs_le.1 (h μ hμ)).1 (abs_le.1 (h μ hμ)).2
  · simp [indicator_of_notMem hμA, h' μ hμ hμA]
/-- 用配对展开半径平方 -/
theorem smulLow {A:Set ℝ} (hA:MeasurableSet A) (c:BddWt (p := p)) :
    radius ((B.ofWt (normLeFn hA (c.smul p) c)).f 0)^2+p*radius ((B.ofWt c).f 0)^2 =
      (p+1)*pairing (B.ofWt (normLeFn hA (c.smul p) c)) (B.ofWt c) := by
  rw [← matEqPow, ← matEqPow]
  change pairing _ _+p*pairing _ _ = _
  rw [B.pairing_ofWeight_eq_integral, B.pairing_ofWeight_eq_integral, B.pairing_ofWeight_eq_integral, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (intgGtReal B _ _) ((intgGtReal B _ _).const_mul _)]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  by_cases h:μ ∈ A
  · simp only [mulIcc hA _ _ h, mul129]; push_cast; ring
  · simp only [piecewiseEqNotSmul hA _ _ h]; ring
/-- 用差定义liA -/
def liA (z:OnePoint (ZMod p) → M.F) (c:BddWt (p := p)):ℝ :=
  ((p+1) * ∑ s, radius (z s)^2-mat54 z^2)/2-p*radius ((B.ofWt c).f 0)^2
/-- 验证积满足c.1 -/
def icoIsCl (c:BddWt (p := p)):Prop := ∀ μ ∈ Ico (1:ℝ) p, c.1 μ = 0 ∨ ∃ n:ℤ, c.1 μ = μ*(p:ℝ)^n
variable {B} [IsAlgClosed K] (hM:M.mass = 1) {z:OnePoint (ZMod p) → M.F} (hz:OneMod B z) {c:BddWt (p := p)}
  (hc:icoIsCl c)
include hM hz hc
/-- 用inl推出NumRk5 -/
theorem smulLI {A:Set ℝ} (hA:MeasurableSet A):NumRk5 B z c (normLeFn hA (c.smul p) c) (liA B z c) := fun σ => by
  have hp:(p:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero
  have hu:(B.ofWt (normLeFn hA (c.smul p) c)).IsStarExtremal := B.limIcc hM _ fun μ hμ => by
    by_cases h:μ ∈ A
    · rw [mulIcc hA _ _ h, mul129]
      rcases hc μ hμ with h0 | ⟨n, hn⟩
      · exact .inl (by rw [h0, mul_zero])
      · exact .inr ⟨n+1, by rw [NNReal.coe_mul, hn, zpow_add_one₀ hp, NNReal.coe_natCast]; ring⟩
    · rw [piecewiseEqNotSmul hA _ _ h]; exact hc μ hμ
  have h₁ := hz.powLeSum hM σ hu
  have h₂ := smulLow B hA c
  rw [setoidSmul, liA]
  linarith
/-- 选取D满足NumRk5 -/
theorem exIcoLI: ∃ D:ℝ, ∀ (n:ℕ) (ψ:BddWt (p := p)),
    (∀ μ ∈ Ico (1:ℝ) p, (n+1)*c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ (n+1)*(p*c.1 μ)) →
      NumRk5 B z c ψ ((n+1)*liA B z c+D) := by
  obtain ⟨R, hR⟩ := ptsLeEval c
  have hp:(1:ℝ≥0) ≤ p := Nat.one_le_cast.2 (Fact.out:p.Prime).one_le
  refine ⟨evalBd B z c*(p*R * √(B.m.real univ)), fun n => ?_⟩
  induction n with
  | zero =>
    intro ψ hψ
    have h := (smulLI hM hz hc MeasurableSet.empty).evalBd4 (ψ := ψ)
      (distBd35 B MeasurableSet.univ (ε := p*R) (by positivity) (fun μ hμ => ?_) fun _ _ h => (h trivial).elim)
    · simpa using h
    · have h₁:(c.1 μ:ℝ) ≤ ψ.1 μ := by simpa using (hψ μ hμ).1
      have h₂:ψ.1 μ ≤ p*R := le_trans (by simpa using (hψ μ hμ).2) (mul_le_mul_right (hR μ hμ) _)
      have h₃:(ψ.1 μ:ℝ) ≤ p*R := by exact_mod_cast h₂
      rw [piecewiseEqNotSmul _ _ _ (notMem_empty μ),  abs_of_nonneg (by linarith)]
      linarith [(c.1 μ).2]
  | succ n ih =>
    intro ψ hψ
    have hA:MeasurableSet {μ | (n+1)*c.1 μ+p*c.1 μ ≤ ψ.1 μ} :=
      measurableSet_le ((c.2.1.const_mul _).add (c.2.1.const_mul _)) ψ.2.1
    have key: ∀ μ ∈ Ico (1:ℝ) p, (n+1)*c.1 μ+(normLeFn hA (c.smul p) c).1 μ ≤ ψ.1 μ ∧
        ψ.1 μ ≤ (n+1)*(p*c.1 μ)+(normLeFn hA (c.smul p) c).1 μ := fun μ hμ => by
      obtain ⟨h₁, h₂⟩ := hψ μ hμ
      push_cast at h₁ h₂
      by_cases h:μ ∈ {μ | (n+1)*c.1 μ+p*c.1 μ ≤ ψ.1 μ}
      · rw [mulIcc hA _ _ h, mul129]
        exact ⟨h, h₂.trans_eq (by ring)⟩
      · rw [piecewiseEqNotSmul hA _ _ h]
        refine ⟨le_trans (le_of_eq (by ring)) h₁, (not_le.1 h).le.trans ?_⟩
        calc (n+1)*c.1 μ+p*c.1 μ = n*(1*c.1 μ)+(p*c.1 μ+c.1 μ) := by ring
          _ ≤ n*(p*c.1 μ)+(p*c.1 μ+c.1 μ) := by gcongr
          _ = _ := by ring
    have h := (ih (ψ.logbPr (normLeFn hA (c.smul p) c)) fun μ hμ =>
      ⟨le_tsub_of_add_le_right (key μ hμ).1, tsub_le_iff_right.2 (key μ hμ).2⟩).add (smulLI hM hz hc hA)
      (icoBox B (ψ := ψ) fun μ hμ => (tsub_add_cancel_of_le (le_add_self.trans (key μ hμ).1)).symm)
    convert h using 1
    push_cast
    ring
/-- 推出NumRk5 B z c ψ (liA B z c) -/
theorem icoLI2 {ψ:BddWt (p := p)} (hψ: ∀ μ ∈ Ico (1:ℝ) p, c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ p*c.1 μ) :
    NumRk5 B z c ψ (liA B z c) := fun σ => by
  obtain ⟨D, hD⟩ := exIcoLI hM hz hc
  have h: ∀ n:ℕ, setoidSmul z c σ ψ ≤ liA B z c+D*(1/(n+1)) := fun n => by
    have h₁ := hD n (ψ.smul (n+1)) (fun μ hμ => ⟨by rw [mul129]; gcongr; exact (hψ μ hμ).1,
      by rw [mul129]; gcongr; exact (hψ μ hμ).2⟩) σ
    rw [setoidSmulE] at h₁
    push_cast at h₁
    have hn:(0:ℝ) < n+1 := by positivity
    rw [← sub_le_iff_le_add', mul_one_div, le_div_iff₀ hn]
    linarith
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_mul D).const_add (liA B z c)
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto' lim h
omit [IsAlgClosed K] hM hz hc in
/-- 线性组合证极限为零 -/
theorem tendstoReal {mat953:BddWt (p := p)} (h: ∀ᵐ μ ∂B.m, c.1 μ < mat953.1 μ ∧ mat953.1 μ < p*c.1 μ) :
    Tendsto (fun ε:ℝ => √(B.m.real {μ | (mat953.1 μ:ℝ) ≤ c.1 μ+ε ∨ (p*c.1 μ:ℝ) ≤ mat953.1 μ+ε}))
      (𝓝[>] 0) (𝓝 0) := by
  have := B.fin
  have lim := tendsto_measure_biInter_gt (μ := B.m) (a := (0:ℝ))
    (s := fun ε => {μ | (mat953.1 μ:ℝ) ≤ c.1 μ+ε ∨ (p*c.1 μ:ℝ) ≤ mat953.1 μ+ε})
    (fun ε _ => ((measurableSet_le (measGt mat953) ((measGt c).add_const _)).union
      (measurableSet_le ((measGt c).const_mul _) ((measGt mat953).add_const _))).nullMeasurableSet)
    (fun i j _ hij μ hμ => hμ.imp (fun h => by linarith) fun h => by linarith) ⟨1, one_pos, measure_ne_top _ _⟩
  have null:B.m (⋂ ε > (0:ℝ), {μ | (mat953.1 μ:ℝ) ≤ c.1 μ+ε ∨ (p*c.1 μ:ℝ) ≤ mat953.1 μ+ε}) = 0 := by
    refine measure_mono_null (fun μ hμ => ?_) (ae_iff.1 h)
    intro hμ'
    have h₁:(c.1 μ:ℝ) < mat953.1 μ := hμ'.1
    have h₂:(mat953.1 μ:ℝ) < p*c.1 μ := by exact_mod_cast hμ'.2
    have h₃ := mem_iInter₂.1 hμ (min ((mat953.1 μ:ℝ)-c.1 μ) (p*c.1 μ-mat953.1 μ)/2)
      (half_pos (lt_min (by linarith) (by linarith)))
    rcases h₃ with h₃ | h₃
    · linarith [min_le_left ((mat953.1 μ:ℝ)-c.1 μ) (p*c.1 μ-mat953.1 μ)]
    · linarith [min_le_right ((mat953.1 μ:ℝ)-c.1 μ) (p*c.1 μ-mat953.1 μ)]
  rw [null] at lim
  simpa [Measure.real] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).sqrt
/-- 分类证线性组合证明icoLI -/
theorem icoLI {mat953:BddWt (p := p)} (h₀: ∀ μ ∈ Ico (1:ℝ) p, c.1 μ ≤ mat953.1 μ ∧ mat953.1 μ ≤ p*c.1 μ)
    (h: ∀ᵐ μ ∂B.m, c.1 μ < mat953.1 μ ∧ mat953.1 μ < p*c.1 μ) {η:ℝ} (hη:0 < η): ∀ᶠ ε:ℝ in 𝓝[>] 0,
      ∀ ψ:BddWt (p := p), (∀ μ ∈ Ico (1:ℝ) p, |(ψ.1 μ:ℝ)-mat953.1 μ| ≤ ε) → NumRk5 B z c ψ (liA B z c+η*ε) := by
  have lim := (tendstoReal h).const_mul (evalBd B z c)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_le_const hη, self_mem_nhdsWithin] with ε hε hε₀ ψ hψ σ
  have hlo:MeasurableSet {μ | ψ.1 μ ≤ c.1 μ} := measurableSet_le ψ.2.1 c.2.1
  have hhi:MeasurableSet {μ | p*c.1 μ ≤ ψ.1 μ} := measurableSet_le (c.2.1.const_mul _) ψ.2.1
  have hA:MeasurableSet {μ | (mat953.1 μ:ℝ) ≤ c.1 μ+ε ∨ (p*c.1 μ:ℝ) ≤ mat953.1 μ+ε} :=
    (measurableSet_le (measGt mat953) ((measGt c).add_const _)).union
      (measurableSet_le ((measGt c).const_mul _) ((measGt mat953).add_const _))
  set χ := normLeFn hhi (c.smul p) (normLeFn hlo c ψ) with hχ
  have key: ∀ μ ∈ Ico (1:ℝ) p, (c.1 μ ≤ χ.1 μ ∧ χ.1 μ ≤ p*c.1 μ) ∧ |(ψ.1 μ:ℝ)-χ.1 μ| ≤ ε ∧
      (μ ∉ {μ | (mat953.1 μ:ℝ) ≤ c.1 μ+ε ∨ (p*c.1 μ:ℝ) ≤ mat953.1 μ+ε} → ψ.1 μ = χ.1 μ) := fun μ hμ => by
    obtain ⟨h₁, h₂⟩ := h₀ μ hμ
    obtain ⟨h₃, h₄⟩ := abs_le.1 (hψ μ hμ)
    have h₁':(c.1 μ:ℝ) ≤ mat953.1 μ := h₁
    have h₂':(mat953.1 μ:ℝ) ≤ p*c.1 μ := by exact_mod_cast h₂
    by_cases hh:μ ∈ {μ | p*c.1 μ ≤ ψ.1 μ}
    · have hh':(p*c.1 μ:ℝ) ≤ ψ.1 μ := by exact_mod_cast hh
      rw [hχ, mulIcc hhi _ _ hh, mul129]
      refine ⟨⟨h₁.trans h₂, le_rfl⟩, ?_, fun hn => (hn (.inr (by linarith))).elim⟩
      push_cast
      exact abs_le.2 ⟨by linarith [mem_Ioi.1 hε₀], by linarith⟩
    · rw [hχ, piecewiseEqNotSmul hhi _ _ hh]
      by_cases hl:μ ∈ {μ | ψ.1 μ ≤ c.1 μ}
      · have hl':(ψ.1 μ:ℝ) ≤ c.1 μ := hl
        rw [mulIcc hlo _ _ hl]
        exact ⟨⟨le_rfl, h₁.trans h₂⟩, abs_le.2 ⟨by linarith, by linarith [mem_Ioi.1 hε₀]⟩,
          fun hn => (hn (.inl (by linarith))).elim⟩
      · rw [piecewiseEqNotSmul hlo _ _ hl]
        exact ⟨⟨(not_le.1 hl).le, (not_le.1 hh).le⟩, by simpa using (mem_Ioi.1 hε₀).le, fun _ => rfl⟩
  have h₁ := (icoLI2 hM hz hc fun μ hμ => (key μ hμ).1).evalBd4
    (distBd35 B hA (mem_Ioi.1 hε₀).le (fun μ hμ => (key μ hμ).2.1) fun μ hμ => (key μ hμ).2.2) σ
  linarith [mul_le_mul_of_nonneg_right hε (mem_Ioi.1 hε₀).le]
end APF.ResGeo.PerfectOnePt
end
end

/- P.M05537 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectOnePt
open RMA CAT0 PHM
section init6
variable {p:ℕ} [Fact p.Prime]
/-- 改写得t≤BddWt.logbPr2 p t μ<p*t -/
theorem tLeMul {t μ:ℝ} (ht:0 < t) (hμ:0 < μ):t ≤ BddWt.logbPr2 p t μ ∧ BddWt.logbPr2 p t μ < p*t := by
  have hp:(1:ℝ) < p := Nat.one_lt_cast.2 (Fact.out:p.Prime).one_lt
  have hx:0 < t/μ := div_pos ht hμ
  have e:(p:ℝ)^Real.logb p (t/μ) = t/μ := Real.rpow_logb (by linarith) hp.ne' hx
  have h₁ := Real.rpow_le_rpow_of_exponent_le hp.le (Int.le_ceil (Real.logb p (t/μ)))
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hp (Int.ceil_lt_add_one (Real.logb p (t/μ)))
  rw [Real.rpow_add_one (by linarith), e, Real.rpow_intCast, div_mul_eq_mul_div, lt_div_iff₀ hμ] at h₂
  rw [e, Real.rpow_intCast, div_le_iff₀ hμ] at h₁
  rw [BddWt.logbPr2, ite_eq_right ht.ne']
  constructor <;> linarith
/-- 把γ.prPr.1化为BddWt.logbPr2 -/
theorem icoCoeToNNReal (γ:BddWt (p := p)) {μ:ℝ} (hμ:μ ∈ Ico (1:ℝ) p) :
    (γ.prPr.1 μ:ℝ) = BddWt.logbPr2 p (γ.1 μ) μ := by
  refine Real.coe_toNNReal _ ?_
  have:0 ≤ μ := zero_le_one.trans hμ.1
  rw [BddWt.logbPr2]
  split_ifs <;> positivity
/-- 分类得icoIsCl γ.prPr -/
theorem exactsInl (γ:BddWt (p := p)):icoIsCl γ.prPr := fun μ hμ => by
  have h := icoCoeToNNReal γ hμ
  rw [BddWt.logbPr2] at h
  split_ifs at h
  exacts [.inl (NNReal.coe_eq_zero.1 h), .inr ⟨_, h⟩]
/-- 化简证(γ.smul p).1 μ的上下界 -/
theorem icoSmul (γ:BddWt (p := p)) (μ:ℝ) (hμ:μ ∈ Ico (1:ℝ) p) :
    γ.prPr.1 μ ≤ (γ.smul p).1 μ ∧ (γ.smul p).1 μ ≤ p*γ.prPr.1 μ := by
  rw [mul129]
  rcases eq_or_ne (γ.1 μ) 0 with h | h
  · have h₀:γ.prPr.1 μ = 0 := NNReal.coe_eq_zero.1 (by rw [icoCoeToNNReal γ hμ, h, BddWt.logbPr2]; simp)
    simp [h, h₀]
  · have h₁ := tLeMul (p := p) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)) (one_pos.trans_le hμ.1)
    rw [← icoCoeToNNReal γ hμ] at h₁
    exact ⟨by exact_mod_cast h₁.2.le, mul_le_mul_right (NNReal.coe_le_coe.1 h₁.1) _⟩
end init6
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M:FMS.{0} K} {a:Action (evGL p) M} {X:PHM a} {B:SpectralRep X}
/-- 改写证BddWt.const的上下界 -/
theorem constA11 {l:ℝ≥0} (hl:LogbPr p B.m l): ∀ᵐ μ ∂B.m,
    (BddWt.const (p := p) l).prPr.1 μ < ((BddWt.const (p := p) l).smul p).1 μ ∧
      ((BddWt.const (p := p) l).smul p).1 μ < p*(BddWt.const (p := p) l).prPr.1 μ := by
  have hp:(0:ℝ≥0) < p := Nat.cast_pos.2 (Fact.out:p.Prime).pos
  filter_upwards [icoMem B, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ hNeA
  have h₁ := tLeMul (p := p) (NNReal.coe_pos.2 hl.1) (one_pos.trans_le hμ.1)
  have h₂ := icoCoeToNNReal (BddWt.const (p := p) l) hμ
  change _ = BddWt.logbPr2 p l μ at h₂
  have h₃:(l:ℝ) < (BddWt.const (p := p) l).prPr.1 μ := h₂ ▸ lt_of_le_of_ne h₁.1 (Ne.symm hNeA)
  rw [← h₂] at h₁
  change _ < p*l ∧ p*l < _
  exact ⟨by exact_mod_cast h₁.2, mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.1 h₃) hp⟩
/-- 由a.smul构造exSmAt -/
def exSmAt (a:Action (evGL p) M) (z₀:M.F) (s:OnePoint (ZMod p)):M.F := a.smul (oneMod29 s) z₀
variable {z₀:M.F}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 构造cPair所需见证 -/
theorem mat836 (W:PHM a) (s):cPair (exSmAt a z₀ s) (W.F (ptVec s)) = cPair z₀ (W.f 0) ∧
    cPair (exSmAt a z₀ s) (W.F (evalEqZero13 s)) = cPair z₀ (W.f 1) ∧ cPair (exSmAt a z₀ s) (W.H (ptCovec s)) = cPair z₀ (W.h 1) := by
  rw [← oneModEq, ← oneModEq2, ← finsuppLapply8, ← W.smul_F _ _ (valNeZero3 0), ← W.smul_F _ _ (valNeZero3 1),
    ← W.smul_H _ _ (evMono 1)]
  exact ⟨mat20 _ _ _ _, mat20 _ _ _ _, mat20 _ _ _ _⟩
/-- 验证点与超平面的cPair -/
def InitH (B:SpectralRep X) (z₀:M.F):Prop := ∀ δ, cPair z₀ ((B.ofWt δ).f 1) = 0 ∧ cPair z₀ ((B.ofWt δ).h 1) = 0
/-- 推出OneMod B (exSmAt a z₀) -/
theorem InitH.oneInf (h:InitH B z₀):OneMod B (exSmAt a z₀) := fun δ s =>
  ⟨(mat836 _ s).2.1.trans (h δ).1, (mat836 _ s).2.2.trans (h δ).2⟩
/-- 逐项，将setoidSmul化为积 -/
theorem InitH.initEqAdd (h:InitH B z₀) (c ψ):setoidSmul (exSmAt a z₀) c (MvPIsLeft.init (setoid15 B)) ψ =
    (p+1)*(cPair z₀ ((B.ofWt ψ).f 0)-pairing (B.ofWt ψ) (B.ofWt c)) := by
  have h₁ := fun s => h.oneInf.topMemEq (MvPIsLeft.init (setoid15 B)) ψ s
  have h₂: ∀ s, cPair ((MvPIsLeft.init (setoid15 B)).d.mapF (exSmAt a z₀ s))
      ((MvPIsLeft.init (setoid15 B)).d.mapF ((B.ofWt ψ).F (ptVec s))) = cPair z₀ ((B.ofWt ψ).f 0) := fun s => by
    rw [MvPIsLeft.initEqX, MvPIsLeft.initEqX]
    exact (mat836 (B.ofWt ψ) s).1
  rw [setoidSmul, cardOnePt, Finset.sum_congr rfl fun s _ => (h₁ s).trans (h₂ s), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, onePtE, mul_sub]
/-- 环化简，将liA化为差 -/
theorem pow98 (c):liA B (exSmAt a z₀) c =
    ((p+1)^2*radius z₀^2-mat54 (exSmAt a z₀)^2)/2-p*radius ((B.ofWt c).f 0)^2 := by
  have h: ∀ s, radius (exSmAt a z₀ s) = radius z₀ := fun s => coneE4 _ (a.rank_hom_app _ Unit) _
  simp only [liA, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, onePtE]
  ring
variable [IsAlgClosed K] (hM:M.mass = 1) (h:InitH B z₀)
include hM h
/-- 用liA控制乘p的积 -/
theorem InitH.exactsInlSmul (γ:BddWt (p := p)) :
    p*((p+1)*(cPair z₀ ((B.ofWt γ).f 0)-pairing (B.ofWt γ) (B.ofWt γ.prPr))) ≤ liA B (exSmAt a z₀) γ.prPr := by
  have h₁ := icoLI2 hM h.oneInf (exactsInl γ) (icoSmul γ) (MvPIsLeft.init (setoid15 B))
  rwa [setoidSmulE, h.initEqAdd, NNReal.coe_natCast] at h₁
variable {l:ℝ≥0} (hl:LogbPr p B.m l) {E:ℝ}
  (hE:E ≤ cPair z₀ ((B.ofWt (.const l)).f 0)-pairing (B.ofWt (.const l)) (B.ofWt (BddWt.const l).prPr))
  (hcap:liA B (exSmAt a z₀) (BddWt.const l).prPr ≤ p*((p+1)*E))
include hl hE hcap
/-- 反证得E≤0 -/
theorem InitH.eNonpos:E ≤ 0 := by
  have hl₀:(0:ℝ) < l := hl.1
  have hk:(0:ℝ) < p+1 := by positivity
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hε₀⟩ := ((icoLI hM h.oneInf (exactsInl _) (icoSmul (.const l)) (constA11 hl)
    (div_pos hη hl₀)).and self_mem_nhdsWithin).exists
  obtain ⟨t, ht⟩: ∃ t:ℝ≥0, (t:ℝ) = ε/l := ⟨⟨_, (div_pos hε₀ hl₀).le⟩, rfl⟩
  have ht₀:(0:ℝ) < t := ht ▸ div_pos hε₀ hl₀
  have htlAux:ε = t*l := by rw [ht]; field_simp
  have h₁ := hε ((BddWt.const l).smul (p+t)) (fun μ _ => by
    change |(((p+t)*l:ℝ≥0):ℝ)-((p*l:ℝ≥0):ℝ)| ≤ ε
    push_cast
    rw [show ((p:ℝ)+t)*l-p*l = ε by rw [htlAux]; ring, abs_of_pos hε₀]) (MvPIsLeft.init (setoid15 B))
  rw [setoidSmulE, h.initEqAdd, show η/l*ε = t*η by rw [htlAux]; field_simp] at h₁
  push_cast at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hk.le) (show (0:ℝ) ≤ p+t by positivity)
  have h₃:(p+1)*E ≤ η := le_of_mul_le_mul_left (by linarith) ht₀
  by_contra hc
  nlinarith [Nat.cast_nonneg (α := ℝ) p]
/-- 线性组合证setoidSmul非负 -/
theorem InitH.constNonneg :
    0 ≤ setoidSmul (exSmAt a z₀) (BddWt.const l).prPr (MvPIsLeft.init (setoid15 B)) (BddWt.const l).prPr := by
  have hR:(0:ℝ) < p*l := mul_pos (Nat.cast_pos.2 (Fact.out:p.Prime).pos) hl.1
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hε₀, hε₁⟩ := ((icoLI hM h.oneInf (exactsInl _) (icoSmul (.const l)) (constA11 hl)
    (div_pos hη hR)).and (Ioc_mem_nhdsGT hR)).exists
  obtain ⟨t, ht⟩: ∃ t:ℝ≥0, (t:ℝ) = ε/(p*l) := ⟨⟨_, (div_pos hε₀ hR).le⟩, rfl⟩
  have ht₀:(0:ℝ) < t := ht ▸ div_pos hε₀ hR
  have ht₁:t ≤ 1 := NNReal.coe_le_coe.1 (ht ▸ (div_le_one hR).2 hε₁)
  have htlAux:ε = t*(p*l) := by rw [ht, div_mul_cancel₀ _ hR.ne']
  set c := (BddWt.const (p := p) l).prPr with hc
  set mat953 := (BddWt.const (p := p) l).smul p with hEvalEqZero_2
  have hle: ∀ μ ∈ Ico (1:ℝ) p, (c.smul t).1 μ ≤ mat953.1 μ := fun μ hμ =>
    (mul_le_of_le_one_left zero_le ht₁).trans (icoSmul _ μ hμ).1
  have h₁ := (hε (mat953.logbPr (c.smul t)) fun μ hμ => by
    have h₂:(c.1 μ:ℝ) ≤ p*l := by exact_mod_cast (icoSmul _ μ hμ).1
    rw [icoMs, NNReal.coe_sub (hle μ hμ), sub_sub_cancel_left, abs_neg, mul129, NNReal.coe_mul,
      abs_of_nonneg (by positivity), htlAux]
    exact mul_le_mul_of_nonneg_left h₂ ht₀.le).eNNRealBd
    (icoBox B (ψ := mat953) fun μ hμ => (tsub_add_cancel_of_le (hle μ hμ)).symm) (MvPIsLeft.init (setoid15 B))
  rw [hEvalEqZero_2, setoidSmulE, setoidSmulE, h.initEqAdd _ (.const l), NNReal.coe_natCast,
    show η/(p*l)*ε = t*η by rw [htlAux, mul_left_comm, div_mul_cancel₀ _ hR.ne']] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (show (0:ℝ) ≤ p+1 by positivity))
    (Nat.cast_nonneg (α := ℝ) p)
  exact nonneg_of_mul_nonneg_right (by linarith) ht₀
/-- 验证幂满足radius -/
theorem InitH.constEqZero5 :
    radius ((B.ofWt (BddWt.const l).prPr).f 0)^2 ≤ cPair z₀ ((B.ofWt (BddWt.const l).prPr).f 0) ∧ E = 0 := by
  have hp:(1:ℝ≥0) ≤ p := Nat.one_le_cast.2 (Fact.out:p.Prime).one_le
  have hk:(0:ℝ) < p+1 := by positivity
  have h₁ := h.constNonneg hM hl hE hcap
  have h₂ := icoLI2 hM h.oneInf (exactsInl (.const l)) (ψ := (BddWt.const l).prPr)
    (fun μ _ => ⟨le_rfl, le_mul_of_one_le_left zero_le hp⟩) (MvPIsLeft.init (setoid15 B))
  have h₃:0 ≤ E := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right (h₁.trans (h₂.trans hcap))
    (Nat.cast_pos.2 (Fact.out:p.Prime).pos)) hk
  rw [h.initEqAdd, pairing, matEqPow] at h₁
  exact ⟨sub_nonneg.1 (nonneg_of_mul_nonneg_right h₁ hk), le_antisymm (h.eNonpos hM hl hE hcap) h₃⟩
end APF.ResGeo.PerfectOnePt
end
end

/- P.M52225 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 ZeroNeOneOnePt DescentRange
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N}
namespace SpectralRep
open PHM
variable [IsAlgClosed K] (hM:M.mass = 1) {X:PHM a} (B:SpectralRep X)
include hM
omit [IsAlgClosed K] in
/-- 将X.star化为数乘 -/
private theorem starEqConst (l:ℝ≥0) (s):X.star l (ptEmb p s) =
    (2:ℝ≥0) • (B.ofWt ((BddWt.const l).logbSmul.add (BddWt.const l).smulPr)).ptFil s := by
  rw [star9 hM, ← (B.constEqv l).star hM, B.starEqSmul hM, B.smulEqSetoid]
omit [Infinite K] in
omit [IsAlgClosed K] in
/-- 化简证ptFil属于𝒦 -/
theorem toLinMapMem {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {a:Action (evGL p) M}
    {b:Action (evGL p) N} (hN:N.mass = 1) {X:PHM a} {X':PHM b} (B:SpectralRep X) (B':SpectralRep X')
    (𝒦:Set (M.F × N.F)) (hc:IsClosed 𝒦) (hs: ∀ (c:ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦)
    (hb: ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, ((APF.RMA.box x.1 y.1), (APF.RMA.box x.2 y.2)) ∈ 𝒦) (hl: ∀ s, (X.ptFil s, X'.ptFil s) ∈ 𝒦)
    (hf: ∀ l s, (X.star l (ptEmb p s), X'.star l (ptEmb p s)) ∈ 𝒦) (γ s) :
    ((B.ofWt γ).ptFil s, (B'.ofWt γ).ptFil s) ∈ 𝒦 := by
  have := B.fin
  have := B'.fin
  replace hs: ∀ (c:ℝ≥0) {x:M.F} {y:N.F}, (x, y) ∈ 𝒦 → (c • x, c • y) ∈ 𝒦 := fun c _ _ h => hs c _ h
  replace hb: ∀ {x x':M.F} {y y':N.F}, (x, y) ∈ 𝒦 → (x', y') ∈ 𝒦 → ((APF.RMA.box x x'), (APF.RMA.box y y')) ∈ 𝒦 :=
    fun h h' => by simpa only using hb _ h _ h'
  have mulReal: ∀ {x:M.F} {y:N.F}, ((2:ℝ≥0) • x, (2:ℝ≥0) • y) ∈ 𝒦 → (x, y) ∈ 𝒦 := fun h => by
    simpa [← mul_smul] using hs 2⁻¹ h
  have mem: ∀ {x x':M.F} {y y':N.F}, x = x' → y = y' → (x', y') ∈ 𝒦 → (x, y) ∈ 𝒦 := fun e e' h => e ▸ e' ▸ h
  have supp:(B.m+B'.m) (Set.Ico 1 (p:ℝ))ᶜ = 0 :=
    (add_apply ..).trans (add_eq_zero.2 ⟨B.supp, B'.supp⟩)
  have all := smulNeg (B.m+B'.m) supp
    (fun γ γ' => ∀ s t, s ≠ t → (B.oneMod31 γ γ' s t, B'.oneMod31 γ γ' s t) ∈ 𝒦)
    (fun γ γ' δ δ' e h s t hst => mem (B.powEqZeroIffNeZeroEq hst e).symm (B'.powEqZeroIffNeZeroEq hst e).symm (h s t hst))
    (fun γ γ' δ δ' h h' s t hst =>
      mem (B.setoidIdSetoidEq hst ..) (B'.setoidIdSetoidEq hst ..) (hb (h s t hst) (h' s t hst)))
    (fun c γ γ' h s t hst => mem (B.smul4 ..) (B'.smul4 ..) (hs c (h s t hst)))
    (fun γ γ' h s t hst => mem (B.smulBoxEq ..) (B'.smulBoxEq ..) (h t s hst.symm))
    (fun γ γ' h s _ _ => mem (B.constEqSetoid ..) (B'.constEqSetoid ..) (mulReal ?_)) (fun γ γ' h s t hst => ?_)
    (fun s t _ => mem ((B.constEqSetoid ..).trans (B.one.setoidA s)) ((B'.constEqSetoid ..).trans (B'.one.setoidA s)) (hl s))
    (fun l _ s t _ => mem (B.constEqSetoid ..) (B'.constEqSetoid ..)
      (mulReal (mem (B.starEqConst hM l s).symm (B'.starEqConst hN l s).symm (hf l s)))) γ (.const 0)
  · obtain ⟨t, -, hst, -⟩ := sNe2 s
    exact mem (B.constEqSetoid ..).symm (B'.constEqSetoid ..).symm (all s t hst)
  · obtain ⟨t, u, h₁, h₂, h₃⟩ := sNe2 s
    exact mem (B.logbPr6 h₁ h₂ h₃ ..).symm (B'.logbPr6 h₁ h₂ h₃ ..).symm
      (hb (h s t h₁) (h s u h₂))
  · refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨δ, δ', hδ, opTgt⟩ := h (ε^2) (by positivity)
    exact ⟨_, hδ s t hst, max_lt_iff.2 ⟨B.distStrictBd2 hst supp (Measure.le_add_right le_rfl) hε opTgt,
      B'.distStrictBd2 hst supp (Measure.le_add_left le_rfl) hε opTgt⟩⟩
omit [IsAlgClosed K] in
/-- 推出(B.ofWt γ).ptFil s∈𝒦 -/
theorem coneA (𝒦:Set M.F) (hc:IsClosed 𝒦) (hs: ∀ (c:ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb: ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (APF.RMA.box x y) ∈ 𝒦) (hl: ∀ s, X.ptFil s ∈ 𝒦) (hf: ∀ l s, X.star l (ptEmb p s) ∈ 𝒦) (γ s) :
    (B.ofWt γ).ptFil s ∈ 𝒦 :=
  B.toLinMapMem hM hM B {x | x.1 ∈ 𝒦} (hc.preimage continuous_fst) (fun c x => hs c x.1)
    (fun x hx y hy => hb x.1 hx y.1 hy) hl hf γ s
omit [IsAlgClosed K] in
/-- 点与超平面中cPair非负 -/
private theorem matNonneg45 {u:M.F} (h: ∀ s, 0 ≤ cPair (X.ptFil s) u) (γ s):0 ≤ cPair ((B.ofWt γ).ptFil s) u := by
  refine B.coneA hM {z | 0 ≤ cPair z u} (matBd55 u).1 (matMem16 u) (matMem19 u) h (fun l s => ?_) γ s
  refine le_trans (Finset.sum_nonneg fun v _ => ?_) (matBd6 p _ _ _ u)
  exact matMem16 u l _ (h _)
omit [IsAlgClosed K] in
/-- 构造cPair所需见证 -/
theorem mat400 (n:ℕ) (S:M.Sub Unit)
    (h: ∀ d φ, NZFS p φ → (∀ i < n, φ (e p i) = 0) → φ d ≠ 0 → L2F.PairingsAt (X.F d) (X.H φ) S) (γ d φ)
    (hφ:NZFS p φ) (hn: ∀ i < n, φ (e p i) = 0) (hd:φ d ≠ 0) :
    cPair (L2F.ofLatEl S) ((B.ofWt γ).F d) = 0 ∧ cPair (L2F.ofLatEl S) ((B.ofWt γ).H φ) = 0 := by
  obtain ⟨g, hg, hg'⟩ := finsuppLapply10 hφ hd
  obtain ⟨N, hN⟩ := atTopE g (hg' ▸ hn)
  have move: ∀ g z, cPair z (a.smul g⁻¹ (L2F.ofLatEl S)) = cPair (L2F.ofLatEl S) (a.smul g z) := fun g z => by
    rw [← mat145 (a := a) g, ← Action.mul47, mul_inv_cancel, Action.xId9, matE]
  have setoidMem: ∀ l > N, ∀ s, 0 ≤ cPair (a.smul (sgZMod5 p 1 l) ((B.ofWt γ).ptFil s)) (a.smul g⁻¹ (L2F.ofLatEl S)) := by
    intro l hl s
    rw [move, ← Action.mul47, ← move]
    refine B.matNonneg45 hM (fun s => ?_) γ s
    rw [move, matEqZero12 X _ fun s t hst => h _ _ ((linZeroApply t).toLinOnePt _) (hN l hl t) ?_]
    rw [toLinOnePt, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact iffTop.not.2 hst.symm
  obtain ⟨h₁, h₂⟩ := limTendstoMem (B.ofWt γ) (matBd55 _).1 (matMem16 _) (matMem19 _) N setoidMem
  rw [Set.mem_ofPred_eq, move, (B.ofWt γ).smul_F _ _ (valNeZero3 0), hg, (B.ofWt γ).F_smul _ _ (inv_ne_zero hd)] at h₁
  rw [Set.mem_ofPred_eq, move, (B.ofWt γ).smul_H _ _ (evMono 0), show _ ∘ₗ _ = φ from hg'] at h₂
  have := ((B.ofWt γ).valEqZero32 hφ hd).matNonpos (L2F.ofLatEl S)
  constructor <;> linarith
omit [IsAlgClosed K] in
/-- 化简验证cPair -/
theorem comapBdL (S:M.Sub Unit) (h: ∀ d φ, NZFS p φ → φ d ≠ 0 → L2F.PairingsAt (X.F d) (X.H φ) S) (γ d φ)
    (hφ:NZFS p φ) (hd:φ d ≠ 0) :
    cPair (L2F.ofLatEl S) ((B.ofWt γ).F d) = 0 ∧ cPair (L2F.ofLatEl S) ((B.ofWt γ).H φ) = 0 :=
  B.mat400 hM 0 S (fun d φ h₁ _ h₂ => h d φ h₁ h₂) γ d φ hφ (by simp) hd
end SpectralRep
/-- 由同余性证SpectralRep非空 -/
theorem SpectralRep.szBd [IsAlgClosed K] (hM:M.mass = 1) (i:ZApp a b) (X:PHM a)
    (B:SpectralRep (X.topNull i)):Nonempty (SpectralRep X) := by
  have setoidMem := B.coneA ((subAppEq2 i.valPolyLe.toLaxHom).trans hM) _ (clRange i) (rangeMem5 i)
    (rangeMem7 i) (fun s => ⟨_, (PHM.setoidE5 i X s).symm⟩) fun l s => ⟨_, (PHM.star17 hM i X l _).symm⟩
  choose Z hZImpl using fun γ => exEqv i (setoidMem γ)
  have hf: ∀ γ, i.lmIff ((Z γ).f 0) = (B.ofWt γ).f 0 := fun γ => (hZImpl γ).1
  have hh: ∀ γ, i.lmIff ((Z γ).h 0) = (B.ofWt γ).h 0 := fun γ => (hZImpl γ).2
  have back: ∀ γ, (B.ofWt γ).Eqv ((Z γ).topNull i) := fun γ => ⟨(hf γ).symm, (hh γ).symm⟩
  have box: ∀ x y, i.lmIff (APF.RMA.box x y) = (APF.RMA.box (i.lmIff x) (i.lmIff y)) := coneE _ _
  have smul: ∀ (c:ℝ≥0) x, i.lmIff (c • x) = c • i.lmIff x := cone2 _ _
  have inj := inj59 i
  refine ⟨⟨B.m, B.fin, B.supp, Z, fun γ γ' bs2 e => ?_, fun c γ γ' e => ?_, fun γ γ' => ?_,
    ⟨inj ((hf _).trans B.one.1), inj ((hh _).trans B.one.2)⟩, fun I γ e => ?_⟩⟩
  · obtain ⟨h₀, h₁, h₂⟩ := B.add γ γ' bs2 e
    exact ⟨(PHM.iffMat i).1 (h₀.congr (back γ) (back γ')), inj (by rw [box, hf, hf, hf, h₁]),
      inj (by rw [box, hh, hh, hh, h₂])⟩
  · obtain ⟨h₁, h₂⟩ := B.smul c γ γ' e
    exact ⟨inj ((hf _).trans (h₁.trans (by rw [PHM.f, PHM.nullEq, PHM.f, PHM.nullEq, smul, hf]))),
      inj ((hh _).trans (h₂.trans (by rw [PHM.h, PHM.smulEqEq, PHM.h, PHM.smulEqEq, smul, hh])))⟩
  · rw [← B.pairing_ofWeight_eq_integral, PHM.pairing, PHM.pairing, ← hf, ← hf]
    exact (mat20 _ _ _ _).symm
  · exact (PHM.iffIffSetoid hM i).1
      ((B.isStarExtremal_indicator I γ e).congr ((subAppEq2 i.valPolyLe.toLaxHom).trans hM) (back γ))
end APF.ResGeo
end
end

/- P.M43580 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N M' N':FMS.{0} K}
variable (p) in
/-- 要求ClPair含closed及smul -/
structure ClPair (𝒦:Set (M.F × N.F)):Prop where
  closed:IsClosed 𝒦
  smul: ∀ (c:ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦
  box: ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, ((APF.RMA.box x.1 y.1), (APF.RMA.box x.2 y.2)) ∈ 𝒦
  fib: ∀ (z:OnePoint (ZMod p) → M.F) (z':OnePoint (ZMod p) → N.F) s, (∀ v, (z v, z' v) ∈ 𝒦) →
    (frobFp z (ptEmb p s), frobFp z' (ptEmb p s)) ∈ 𝒦
/-- frobFp与mapF换序 -/
theorem appOnePt3 (φ:M.toSMS.Hom N.toSMS) (h: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A)
    (z:OnePoint (ZMod p) → M.F) (t:OnePoint K) :
    frobFp (fun v => FMS.mapF φ h (z v)) t = FMS.mapF φ h (frobFp z t) :=
  appRange p _ (fun v => z (Function.invFun (ptEmb p) v)) t φ h
namespace ClPair
variable {𝒦:Set (M.F × N.F)} (span19:ClPair p 𝒦)
include span19
/-- 化简验证ClPair -/
theorem comapSm (φ:M'.toSMS.Hom M.toSMS) (h: ∀ A:M'.Sub Unit, FMS.rank (M := M) (φ.app Unit A) = FMS.rank A)
    (ψ:N'.toSMS.Hom N.toSMS) (k: ∀ A:N'.Sub Unit, FMS.rank (M := N) (ψ.app Unit A) = FMS.rank A) :
    ClPair p {x:M'.F × N'.F | (FMS.mapF φ h x.1, FMS.mapF ψ k x.2) ∈ 𝒦} where
  closed := span19.closed.preimage ((isoCone2 φ h).continuous.prodMap (isoCone2 ψ k).continuous)
  smul c x hx := by simpa only [Set.mem_ofPred_eq, cone2] using span19.smul c _ hx
  box x hx y hy := by simpa only [Set.mem_ofPred_eq, coneE] using span19.box _ hx _ hy
  fib z z' s hz := by simpa only [Set.mem_ofPred_eq, appOnePt3] using span19.fib _ _ s hz
/-- 对n归纳证distUnder属于𝒦 -/
theorem kMem4 {x:ℕ → M.F} {y:ℕ → N.F} (h: ∀ i, (x i, y i) ∈ 𝒦) (n:ℕ) :
    (distUnder x n, distUnder y n) ∈ 𝒦 := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    have ht:(1/(n+2):ℝ) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    rw [distUnder, distUnder, toNNRealId2 _ _ ht, toNNRealId2 _ _ ht]
    exact span19.box (_, _) (span19.smul _ (distUnder x n, distUnder y n) ih) (_, _) (span19.smul _ (x _, y _) (h (n+1)))
/-- 化简得(u,v)∈𝒦 -/
theorem clTendstoMem {x:ℕ → M.F} {y:ℕ → N.F} (h: ∀ i, (x i, y i) ∈ 𝒦) {u:M.F} {v:N.F}
    (hx:Tendsto (distUnder x) atTop (𝓝 ((1/2:ℝ≥0) • u)))
    (hy:Tendsto (distUnder y) atTop (𝓝 ((1/2:ℝ≥0) • v))):(u, v) ∈ 𝒦 := by
  have mulReal := span19.closed.mem_of_tendsto (hx.prodMk_nhds hy) (Eventually.of_forall (span19.kMem4 h))
  simpa [← mul_smul] using span19.smul 2 _ mulReal
variable {a:Action (evGL p) M} {b:Action (evGL p) N}
/-- 验证点与超平面的ClPair -/
theorem arActA (g g':evGL p):ClPair p {x:M.F × N.F | (a.smul g x.1, b.smul g' x.2) ∈ 𝒦} :=
  span19.comapSm _ (a.rank_hom_app g Unit) _ (b.rank_hom_app g' Unit)
variable [IsAlgClosed K] (hM:M.mass = 1) (hN:N.mass = 1) {X:PHM a} {X':PHM b}
  (B:SpectralRep X) (B':SpectralRep X')
include hM hN
omit [IsAlgClosed K] in
/-- 化简证数乘属于𝒦 -/
theorem setoidMem (g:evGL p) (hF: ∀ s, (X.F (g.1 (ptVec s)), X'.F (g.1 (ptVec s))) ∈ 𝒦)
    (hH: ∀ s, (X.H (toLinOnePt g (ptCovec s)), X'.H (toLinOnePt g (ptCovec s))) ∈ 𝒦) (γ s) :
    (a.smul g ((B.ofWt γ).ptFil s), b.smul g ((B'.ofWt γ).ptFil s)) ∈ 𝒦 := by
  have h := span19.arActA (a := a) (b := b) g g
  have setoidA: ∀ s, (X.ptFil s, X'.ptFil s) ∈ {x:M.F × N.F | (a.smul g x.1, b.smul g x.2) ∈ 𝒦} := fun s => by
    refine h.smul _ (_, _) (h.box (_, _) ?_ (_, _) ?_)
    · simpa only [Set.mem_ofPred_eq, PHM.smul_F _ g _ (valNeZero5 s)] using hF s
    · simpa only [Set.mem_ofPred_eq, PHM.smul_H _ g _ (linZeroApply s)] using hH s
  exact B.toLinMapMem hM hN B' _ h.closed h.smul h.box setoidA
    (fun l s => h.fib _ _ s fun v => h.smul l _ (setoidA v)) γ s
omit [IsAlgClosed K] in
/-- 由mem_ofPred_eq推得fldE -/
theorem fldE (g:evGL p) (n:ℕ)
    (hF: ∀ m > n, ∀ s, (X.F ((g*sgZMod5 p 1 m).1 (ptVec s)), X'.F ((g*sgZMod5 p 1 m).1 (ptVec s))) ∈ 𝒦)
    (hH: ∀ m > n, ∀ s, (X.H (toLinOnePt (g*sgZMod5 p 1 m) (ptCovec s)), X'.H (toLinOnePt (g*sgZMod5 p 1 m) (ptCovec s))) ∈ 𝒦)
    (γ):((B.ofWt γ).F (g.1 (e p 0)), (B'.ofWt γ).F (g.1 (e p 0))) ∈ 𝒦 ∧
      ((B.ofWt γ).H (toLinOnePt g (coordFn p 0)), (B'.ofWt γ).H (toLinOnePt g (coordFn p 0))) ∈ 𝒦 := by
  have h := span19.arActA (a := a) (b := b) g g
  have setoidA: ∀ s l, (a.smul (sgZMod5 p 1 (l+n+1)) ((B.ofWt γ).ptFil s), b.smul (sgZMod5 p 1 (l+n+1))
      ((B'.ofWt γ).ptFil s)) ∈ {x:M.F × N.F | (a.smul g x.1, b.smul g x.2) ∈ 𝒦} := fun s l => by
    simpa only [Set.mem_ofPred_eq, ← Action.mul47] using
      span19.setoidMem hM hN B B' _ (hF (l+n+1) (by omega)) (hH (l+n+1) (by omega)) γ s
  constructor
  · simpa only [Set.mem_ofPred_eq, PHM.smul_F _ g _ (valNeZero3 0)] using
      h.clTendstoMem (setoidA _) ((B.ofWt γ).tendstoGtSetoid n).1 ((B'.ofWt γ).tendstoGtSetoid n).1
  · simpa only [Set.mem_ofPred_eq, PHM.smul_H _ g _ (evMono 0)] using
      h.clTendstoMem (setoidA _) ((B.ofWt γ).tendstoGtSetoid n).2 ((B'.ofWt γ).tendstoGtSetoid n).2
end ClPair
/-- 由sgZMod10推得zMod346 -/
private theorem zMod346 (g:evGL p) {m:ℕ} (hm:0 < m) (h:g.1 (e p m) = e p m)
    (h':toLinOnePt g (coordFn p m) = coordFn p m) :
    (∀ s:ZMod p, (g*sgZMod5 p 1 m).1 (ptVec s) = g.1 (e p 0)+s • e p m) ∧
    (g*sgZMod5 p 1 m).1 (ptVec OnePoint.infty) = e p m ∧
    (∀ s:ZMod p, toLinOnePt (g*sgZMod5 p 1 m) (ptCovec s) = s • toLinOnePt g (coordFn p 0)-coordFn p m) ∧
    toLinOnePt (g*sgZMod5 p 1 m) (ptCovec OnePoint.infty) = toLinOnePt g (coordFn p 0) := by
  have s0:Equiv.swap 1 m 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have v: ∀ i, (g*sgZMod5 p 1 m).1 (e p i) = g.1 (e p (Equiv.swap 1 m i)) := fun i => by
    rw [← sgZMod9 _ (equivEqN 1 m)]; rfl
  have f: ∀ i, toLinOnePt (g*sgZMod5 p 1 m) (coordFn p i) = toLinOnePt g (coordFn p (Equiv.swap 1 m i)) := fun i => by
    rw [← sgZMod10 _ (equivEqN 1 m)]; rfl
  refine ⟨fun s => ?_, ?_, fun s => ?_, ?_⟩
  · change (g*sgZMod5 p 1 m).1 (e p 0+s • e p 1) = _
    rw [map_add, map_smul, v, v, s0, Equiv.swap_apply_left, h]
  · change (g*sgZMod5 p 1 m).1 (e p 1) = _
    rw [v, Equiv.swap_apply_left, h]
  · change s • toLinOnePt (g*sgZMod5 p 1 m) (coordFn p 0)-toLinOnePt (g*sgZMod5 p 1 m) (coordFn p 1) = _
    rw [f, f, s0, Equiv.swap_apply_left, h']
  · change toLinOnePt (g*sgZMod5 p 1 m) (coordFn p 0) = _
    rw [f, s0]
/-- 由fldE推得evalEqZero -/
theorem ClPair.evalEqZero {𝒦:Set (M.F × N.F)} (span19:ClPair p 𝒦) {a:Action (evGL p) M} {b:Action (evGL p) N}
    [IsAlgClosed K] (hM:M.mass = 1) (hN:N.mass = 1) {X:PHM a} {X':PHM b}
    (B:SpectralRep X) (B':SpectralRep X') {d:FpSpace p} {φ:FpDual p} (hφ:NZFS p φ) (hd:φ d = 1)
    (hF: ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s:ZMod p, (X.F (d+s • e p m), X'.F (d+s • e p m)) ∈ 𝒦)
    (hH: ∀ᶠ m in atTop, ∀ s:ZMod p, (X.H (s • φ-coordFn p m), X'.H (s • φ-coordFn p m)) ∈ 𝒦)
    (memSpanPair:(X.H φ, X'.H φ) ∈ 𝒦) (γ) :
    ((B.ofWt γ).F d, (B'.ofWt γ).F d) ∈ 𝒦 ∧ ((B.ofWt γ).H φ, (B'.ofWt γ).H φ) ∈ 𝒦 := by
  obtain ⟨g, hg⟩ := evGL.derE (n := 1) (fun _ => d) (fun _ => φ) (fun _ => hφ) fun i j => by
    rw [hd, Subsingleton.elim i j, ite_eq_left rfl]
  obtain ⟨rfl, rfl⟩:g.1 (e p 0) = d ∧ toLinOnePt g (coordFn p 0) = φ := hg 0
  have signE: ∀ᶠ m in atTop, g.1 (e p m) = e p m := g.2
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((signE.and (evGL.finsuppLapplyE4 g)).and (hF.and hH))
  refine span19.fldE hM hN B B' g n (fun m hm s => ?_) (fun m hm s => ?_) γ
  all_goals
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := hn m hm.le
    obtain ⟨p₁, p₂, p₃, p₄⟩ := zMod346 g (Nat.zero_lt_of_lt hm) h₁ h₂
  · induction s using OnePoint.rec with
    | infty => rwa [p₂]
    | coe s => rw [p₁]; exact h₄ s
  · induction s using OnePoint.rec with
    | infty => rwa [p₄]
    | coe s => rw [p₃]; exact h₅ s
/-- 反证得∃l,φ (e p l)≠0 -/
theorem NZFS.univLeAdd {φ:FpDual p} (h:NZFS p φ): ∃ l, φ (e p l) ≠ 0 := by
  by_contra! h0
  exact h.1 (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h0 l))
/-- 化简证明zEqZero22 -/
private theorem zEqZero22 {i:ℕ} {φ:FpDual p} (hφ:NZFS p φ) (hi: ∀ l < i, φ (e p l) = 0) :
    ∀ᶠ m in atTop, ∀ s:ZMod p, NZFS p (s • φ-coordFn p m) ∧ ∀ l < i, (s • φ-coordFn p m) (e p l) = 0 := by
  filter_upwards [hφ.2, eventually_ge_atTop i] with m hm himAux s
  refine ⟨⟨fun h => ?_, ?_⟩, fun l hl => ?_⟩
  · simpa [hm] using LinearMap.congr_fun h (e p m)
  · filter_upwards [hφ.2, eventually_gt_atTop m] with n hn hmn
    simp [hn, hmn.ne]
  · simp [hi l hl, (hl.trans_le himAux).ne']
/-- 化简得(c•coordFn p l) (e p k)=0 -/
private theorem valEqZero909 {i l:ℕ} (h:i ≤ l) (c:ZMod p): ∀ k < i, (c • coordFn p l) (e p k) = 0 :=
  fun k hk => by simp [(hk.trans_le h).ne']
/-- 核对e p l m与分段式相等 -/
private theorem memPairEq (l m:ℕ):e p l m = if m = l then 1 else 0 := finsuppLapplyE2 m l
/-- 验证和满足e -/
private theorem addNeSupp {i m:ℕ} (h:i < m) (s:ZMod p) :
    e p i+s • e p m ≠ 0 ∧ ∀ l ∈ (e p i+s • e p m).support, i ≤ l := by
  refine ⟨fun h0 => ?_, fun l hl => ?_⟩
  · simpa [memPairEq, h.ne] using DFunLike.congr_fun h0 i
  · by_contra hlt
    have hlt := not_le.1 hlt
    simp [memPairEq, hlt.ne, (hlt.trans h).ne] at hl
/-- 化简证整数运算得i≤l -/
private theorem iLeL {i m:ℕ} (h:i ≤ m): ∀ l ∈ (e p m).support, i ≤ l := fun l hl => by
  have:l = m := by simpa [memPairEq] using hl
  omega
/-- 反证证ZMod线性无关 -/
private theorem liZMod12 {i:ℕ} {d:FpSpace p} (h₀:d ≠ 0) (hi:d.support ⊆ Finset.range i) :
    LinearIndependent (ZMod p) ![d, e p i] := by
  have hd:d i = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have ht:t = 0 := by simpa [memPairEq, hd] using DFunLike.congr_fun h i
  exact ⟨by simpa [ht, h₀] using h, ht⟩
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 化简证替换box第1项X.F (d+d') -/
theorem PHM.add303 {a:Action (evGL p) M} (X:PHM a) {d d':FpSpace p}
    (h:LinearIndependent (ZMod p) ![d, d']):(APF.RMA.box (X.F (d+d')) (X.F d')) = (APF.RMA.box (X.F d) (X.F d')) :=
  (X.smulEqCongEq h <| Submodule.span_eq_span
    (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, -1, by simp⟩) (Submodule.mem_span_pair.2 ⟨0, 1, by simp⟩))
    (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, 1, by simp⟩) (Submodule.mem_span_pair.2 ⟨0, 1, by simp⟩))).symm
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 反证，把X.F d化为APF.RMA.box -/
private theorem add872 {a:Action (evGL p) M} (X:PHM a) {i:ℕ} {d:FpSpace p} (h₀:d ≠ 0)
    (hi:d.support ⊆ Finset.range i):X.F d = (APF.RMA.box (APF.RMA.box (X.F (d+e p i)) (X.f i)) (X.h i)) := by
  have hd:coordFn p i d = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  have hNeA:coordFn p i (e p i) ≠ 0 := by simp
  have topA := X.valEqZero32 (evMono i) hNeA
  rw [X.add303 (liZMod12 h₀ hi)]
  exact (BindD.equivEqZero topA ((topA.sEqStep _).1 (X.topSmul.impTopSmulEq (evMono i) hNeA h₀ (.inl hd)))).symm
namespace ClPair
variable {𝒦:Set (M.F × N.F)} (span19:ClPair p 𝒦) {a:Action (evGL p) M} {b:Action (evGL p) N}
  [IsAlgClosed K] (hM:M.mass = 1) (hN:N.mass = 1) {X:PHM a} {X':PHM b}
  (B:SpectralRep X) (B':SpectralRep X') {i:ℕ}
  (hH: ∀ φ, NZFS p φ → (∀ l < i, φ (e p l) = 0) → (X.H φ, X'.H φ) ∈ 𝒦)
include span19 hM hN hH
/-- 由单调性证明monoMem -/
theorem monoMem {d:FpSpace p} {φ:FpDual p} (hφ:NZFS p φ) (hi: ∀ l < i, φ (e p l) = 0) (hd:φ d = 1)
    (hF: ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s:ZMod p, (X.F (d+s • e p m), X'.F (d+s • e p m)) ∈ 𝒦) (γ) :
    ((B.ofWt γ).F d, (B'.ofWt γ).F d) ∈ 𝒦 ∧ ((B.ofWt γ).H φ, (B'.ofWt γ).H φ) ∈ 𝒦 :=
  span19.evalEqZero hM hN B B' hφ hd hF ((zEqZero22 hφ hi).mono fun _ h s => hH _ (h s).1 (h s).2) (hH φ hφ hi) γ
/-- 反证证F属于𝒦 -/
theorem evNIdl {d₀:FpSpace p} (h₀:d₀ ≠ 0) (hi:d₀.support ⊆ Finset.range i)
    (hF: ∀ (c:ZMod p) (d:FpSpace p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → (X.F (c • d₀+d), X'.F (c • d₀+d)) ∈ 𝒦)
    (γ):((B.ofWt γ).F d₀, (B'.ofWt γ).F d₀) ∈ 𝒦 := by
  have hd:coordFn p i d₀ = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  have main: ∀ c:ZMod p, ((B.ofWt γ).F (c • d₀+e p i), (B'.ofWt γ).F (c • d₀+e p i)) ∈ 𝒦 ∧
      ((B.ofWt γ).h i, (B'.ofWt γ).h i) ∈ 𝒦 := fun c => by
    refine span19.monoMem hM hN B B' hH (evMono i) (by simpa using valEqZero909 (p := p) (le_refl i) 1)
      (by simp [hd]) ?_ γ
    filter_upwards [eventually_gt_atTop i] with m hm
    refine ⟨by simpa using hF 0 _ (valNeZero3 m) (iLeL hm.le), fun s => ?_⟩
    rw [add_assoc]
    exact hF c _ (addNeSupp hm s).1 (addNeSupp hm s).2
  have m₀ := main 0
  have m₁ := main 1
  simp only [zero_smul, zero_add, one_smul] at m₀ m₁
  rw [add872 (B.ofWt γ) h₀ hi, add872 (B'.ofWt γ) h₀ hi]
  exact span19.box (_, _) (span19.box (_, _) m₁.1 (_, _) m₀.1) (_, _) m₀.2
/-- 反证证H属于𝒦 -/
theorem all (hF: ∀ d:FpSpace p, ¬ d.support ⊆ Finset.range i → (X.F d, X'.F d) ∈ 𝒦) (γ) :
    (∀ d, d ≠ 0 → ((B.ofWt γ).F d, (B'.ofWt γ).F d) ∈ 𝒦) ∧
      ∀ φ, NZFS p φ → (∀ l < i, φ (e p l) = 0) → ((B.ofWt γ).H φ, (B'.ofWt γ).H φ) ∈ 𝒦 := by
  have out: ∀ (d:FpSpace p) (l:ℕ), i ≤ l → d l ≠ 0 → (X.F d, X'.F d) ∈ 𝒦 := fun d l hl h => hF d fun hs => by
    have := Finset.mem_range.1 (hs (Finsupp.mem_support_iff.2 h))
    omega
  have signE: ∀ (d:FpSpace p) (l:ℕ), i ≤ l → d l ≠ 0 → ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s:ZMod p, (X.F (d+s • e p m), X'.F (d+s • e p m)) ∈ 𝒦 := fun d l hl h => by
    filter_upwards [eventually_gt_atTop l] with m hm
    exact ⟨out _ m (by omega) (by simp [memPairEq]), fun s => out _ l hl (by simpa [memPairEq, hm.ne] using h)⟩
  refine ⟨fun d hd => ?_, fun φ hφ hi => ?_⟩
  · by_cases hi:d.support ⊆ Finset.range i
    · refine span19.evNIdl hM hN B B' hH hd hi (fun c v hvAux hv' => ?_) γ
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hvAux
      have hdl:d l = 0 := by
        by_contra h
        exact (Finset.mem_range.1 (hi (Finsupp.mem_support_iff.2 h))).not_ge (hv' l hl)
      exact out _ l (hv' l hl) (by simpa [hdl] using hl)
    · obtain ⟨l, hl, hilAux⟩ := Finset.not_subset.1 hi
      have hl := Finsupp.mem_support_iff.1 hl
      have hilAux:i ≤ l := by simpa using hilAux
      exact (span19.monoMem hM hN B B' hH ((evMono l).smul (inv_ne_zero hl)) (valEqZero909 hilAux _)
        (inv_mul_cancel₀ hl) (signE d l hilAux hl) γ).1
  · obtain ⟨l, hl⟩ := hφ.univLeAdd
    have hilAux:i ≤ l := not_lt.1 fun h => hl (hi l h)
    exact (span19.monoMem hM hN B B' hH hφ hi (d := (φ (e p l))⁻¹ • e p l) (by simp [hl])
      (signE _ l hilAux (by simp [memPairEq, hl])) γ).2
end ClPair
end APF.ResGeo
end
end

/- P.M81169 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.IndepIsDns
open RMA CAT0
section Cone
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X] {σ:Type} {𝒦:Set X} {s:Finset σ} {u v:σ → X}
/-- 素幂滤过中有BoxSum 𝒦 -/
theorem coneGen (h:SmulInfixl 𝒦):BoxSum 𝒦 := ⟨h.zero, h.smul, h.box⟩
/-- 化简得boxSum ∅ u=0 -/
@[simp] theorem spanEqZero (u:σ → X):boxSum ∅ u = 0 := by simp [boxSum]
/-- 改写得boxSum s u=boxSum s v -/
theorem spanE (h: ∀ i ∈ s, u i = v i):boxSum s u = boxSum s v := by
  rw [boxSum, boxSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
/-- 核对c•boxSum s u与数乘相等 -/
theorem span3 (c:ℝ≥0) (s:Finset σ) (u:σ → X):c • boxSum s u = boxSum s fun i => c • u i := by
  rw [boxSum, boxSum]
  induction s.toList with
  | nil => exact RMA.valEqZero10 c
  | cons a l ih => exact (boxE c _ _).trans (congrArg _ ih)
/-- 把box嵌套改为右结合 -/
theorem shiftElimEq (h:SmulInfixl 𝒦) {x y z w:X} (hx:x ∈ 𝒦) (hy:y ∈ 𝒦) (hz:z ∈ 𝒦) (hw:w ∈ 𝒦) :
    (APF.RMA.box (APF.RMA.box x y) (APF.RMA.box z w)) = (APF.RMA.box (APF.RMA.box x z) (APF.RMA.box y w)) := by
  rw [h.elimA hx hy (h.box _ hz _ hw), ← h.elimA hy hz hw, boxMidEqL y z, h.elimA hz hy hw,
    ← h.elimA hx hz (h.box _ hy _ hw)]
/-- 对s归纳证boxSum与box换序 -/
theorem span5 (h:SmulInfixl 𝒦) (hu: ∀ i ∈ s, u i ∈ 𝒦) (hvAux: ∀ i ∈ s, v i ∈ 𝒦) :
    (boxSum s fun i => (APF.RMA.box (u i) (v i))) = (APF.RMA.box (boxSum s u) (boxSum s v)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => hvAux i (Finset.mem_insert_of_mem hi)
    rw [span4 h ha fun i hi => h.box _ (hu i hi) _ (hvAux i hi), span4 h ha hu, span4 h ha hvAux,
      ih hu' hv', shiftElimEq h (hu a (by simp)) (hvAux a (by simp)) ((coneGen h).spanA hu') ((coneGen h).spanA hv')]
/-- 对s归纳，将boxSum化为数乘 -/
theorem spanEqCard (h:SmulInfixl 𝒦) {x:X} (hx:x ∈ 𝒦) (s:Finset σ) :
    (boxSum s fun _ => x) = (s.card:ℝ≥0) • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [span4 h ha fun _ _ => hx, ih, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_comm,
      ← add5, one_smul]
/-- 对s归纳，把配对展开为求和 -/
theorem mat40 (h:SmulInfixl 𝒦) {z:X} (hz:z ∈ 𝒦) (hu: ∀ i ∈ s, u i ∈ 𝒦) :
    cPair z (boxSum s u) = ∑ i ∈ s, cPair z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [span4 h ha hu, h.add _ (hu a (by simp)) _ ((coneGen h).spanA hu') _ hz, ih hu', Finset.sum_insert ha]
/-- 对t归纳证映射后boxSum不变 -/
theorem span7 (h:SmulInfixl 𝒦) {τ:Type} (f:τ ↪ σ) {t:Finset τ} (hu: ∀ i ∈ t, u (f i) ∈ 𝒦) :
    boxSum (t.map f) u = boxSum t fun i => u (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.map_insert, span4 h (by simpa using ha) (by simpa using hu), span4 h ha hu,
      ih fun i hi => hu i (Finset.mem_insert_of_mem hi)]
variable {u:ℕ → X} {n:ℕ}
/-- 把boxSum化为APF.RMA.box -/
theorem span22 (h:SmulInfixl 𝒦) (hu: ∀ i < n+1, u i ∈ 𝒦) :
    boxSum (Finset.range (n+1)) u = (APF.RMA.box (boxSum (Finset.range n) u) (u n)) := by
  rw [Finset.range_add_one, span4 h Finset.notMem_range_self (by simpa [← Finset.range_add_one] using hu),
    boxMidEqL]
/-- 把boxSum化为APF.RMA.box -/
theorem span25 (h:SmulInfixl 𝒦) (hu: ∀ i < n+1, u i ∈ 𝒦) :
    boxSum (Finset.range (n+1)) u = (APF.RMA.box (u 0) (boxSum (Finset.range n) fun i => u (i+1))) := by
  rw [Finset.range_add_one', span4 h (by simp) (by simpa [← Finset.range_add_one'] using hu),
    span7 h _ fun i hi => hu (i+1) (by simpa using hi)]
  rfl
/-- 改写核对boxSum的等式 -/
theorem span31 (h:SmulInfixl 𝒦) (hu: ∀ i < n, u i ∈ 𝒦) :
    boxSum (Finset.range n) u = boxSum Finset.univ fun i:Fin n => u i := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, span7 h _ fun i _ => hu _ i.2]
  rfl
/-- 核对range对boxSum的影响 -/
theorem span44 (h:SmulInfixl 𝒦) {j:ℕ} (hj:j ≤ n) (hu: ∀ i < j, u i ∈ 𝒦)
    (h0: ∀ i, j ≤ i → i < n → u i = 0):boxSum (Finset.range n) u = boxSum (Finset.range j) u := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ n hj ih =>
    have mem: ∀ i < n+1, u i ∈ 𝒦 := fun i hi =>
      (lt_or_ge i j).elim (hu i) fun hji => (h0 i hji hi).symm ▸ h.zero
    rw [span22 h mem, h0 n hj n.lt_succ_self, boxEqTop, ih fun i hi hi' => h0 i hi (hi'.trans n.lt_succ_self)]
/-- 验证条件集满足BoxSum -/
theorem evalIffSmul6 {n n':X} (h:(APF.RMA.box n n') = 0):BoxSum {z | BindD n n' z} :=
  ⟨evalIff_2 n n', fun c _ hx => BindD.smul hx c, fun _ hx _ hy => BindD.box h hx hy⟩
end Cone
variable {K:Type} [Field K] {W:GsGeo K} [W.IsDense]
/-- 对l归纳传递BindD条件 -/
theorem spanMat {σ:Type} (s:Finset σ) {n n':σ → W.M.F} (topA: ∀ i ∈ s, (APF.RMA.box (n i) (n' i)) = 0)
    (comm: ∀ i ∈ s, ∀ l ∈ s, BindD (n i) (n' i) (n l) ∧ BindD (n i) (n' i) (n' l))
    (hn: ∀ i ∈ s, IsPolar (n i) ∧ SmSz2 (n i)) (hn': ∀ i ∈ s, IsPolar (n' i) ∧ SmSz2 (n' i)) :
    (APF.RMA.box (boxSum s n) (boxSum s n')) = 0 ∧ IsPolar (boxSum s n) ∧ IsPolar (boxSum s n') ∧
      ∀ z, (∀ i ∈ s, BindD (n i) (n' i) z) → BindD (boxSum s n) (boxSum s n') z := by
  simp only [← Finset.mem_toList] at topA comm hn hn' ⊢
  unfold boxSum
  suffices ∀ l:List σ, (∀ i ∈ l, i ∈ s.toList) →
      (∀ i ∈ s.toList, BindD (n i) (n' i) ((l.map n).foldr APF.RMA.box 0) ∧
        BindD (n i) (n' i) ((l.map n').foldr APF.RMA.box 0)) ∧
      (APF.RMA.box ((l.map n).foldr APF.RMA.box 0) ((l.map n').foldr APF.RMA.box 0)) = 0 ∧ IsPolar ((l.map n).foldr APF.RMA.box 0) ∧
      IsPolar ((l.map n').foldr APF.RMA.box 0) ∧ ∀ z, (∀ i ∈ s.toList, BindD (n i) (n' i) z) →
        BindD ((l.map n).foldr APF.RMA.box 0) ((l.map n').foldr APF.RMA.box 0) z from (this _ fun _ hi => hi).2
  intro l hl
  induction l with
  | nil => exact ⟨fun _ _ => ⟨evalIff_2 _ _, evalIff_2 _ _⟩, boxEqTop _, fun q _ => (matEqZero2 q).le,
      fun q _ => (matEqZero2 q).le, fun z _ => by simp [BindD]⟩
  | cons a l ih =>
    obtain ⟨comapBd, valEqZero32, top2, mat13, comapBdL⟩ := ih fun i hi => hl i (List.mem_cons_of_mem a hi)
    have ha := hl a List.mem_cons_self
    obtain ⟨sum, both⟩ := matHnEq (topA a ha) valEqZero32 (comapBd a ha).1 (comapBd a ha).2
    have shift := fun {x:W.M.F} (hx:IsPolar x) (k:BindD (n a) (n' a) x) =>
      mat5 (topA a ha) (hn a ha) (hn' a ha) hx ((L2F.IsOpp.sEqStep (topA a ha) x).2 k) 1
    simp only [one_smul] at shift
    simp only [List.map_cons, List.foldr_cons]
    refine ⟨fun i hi => ⟨BindD.box (topA i hi) (comm i hi a ha).1 (comapBd i hi).1,
      BindD.box (topA i hi) (comm i hi a ha).2 (comapBd i hi).2⟩, ?_⟩
    rw [boxMidEqL (n a), boxMidEqL (n' a)]
    exact ⟨sum, (shift top2 (comapBd a ha).1).1, (shift mat13 (comapBd a ha).2).2, fun z hz => both z (hz a ha) (comapBdL z hz)⟩
variable {Γ Δ:Type} {Z:MSS → Γ} {Z':MSS → Δ}
omit [W.IsDense] in
/-- 0:W.M.F满足IsPolar -/
theorem matH3:IsPolar (0:W.M.F) := fun q _ => (matEqZero2 q).le
/-- 化简证核对box对cPair的影响 -/
theorem mat51 (h:Indep Z Z') {x y u:W.M.F} (hN:IsPolar x) (hx:StabFix Z x) (hy:StabFix Z' y) (hu:StabFix Z' u) :
    cPair (APF.RMA.box x y) u = cPair y u := by
  simpa using (dist2 h hN matH3 (by simpa using hN) hx (smMatCl Z).1.zero hy hu).2.1
/-- 验证和满足cPair -/
theorem dist51 (h:Indep Z Z') {x y y':W.M.F} (hN:IsPolar x) (hx:StabFix Z x) (hy:StabFix Z' y) (hy':StabFix Z' y')
    (a b:ℝ≥0):cPair (APF.RMA.box (a • x) y) (APF.RMA.box (b • x) y') = a*b*radius x^2+cPair y y' ∧
      (APF.RMA.box (APF.RMA.box (a • x) y) (APF.RMA.box (b • x) y')) = (APF.RMA.box ((a+b) • x) (APF.RMA.box y y')) := by
  have := (dist2 h (hN.smul a) (hN.smul b) (add5 a b x ▸ hN.smul _) ((smMatCl Z).1.smul a _ hx)
    ((smMatCl Z).1.smul b _ hx) hy hy').2
  rwa [mat9, matEqPow, add5] at this
/-- 逐点传递IsAsymptotic条件 -/
theorem mat149 (h:Indep Z Z') {F Ξ x y:W.M.F} (hN:IsPolar F) (hF:StabFix Z F) (powerSeriesCoeff_13:StabFix Z' Ξ) (hx:StabFix Z' x)
    (hy:StabFix Z' y) (c:ℝ≥0) (hn:IsAsymptotic Ξ x y):IsAsymptotic (APF.RMA.box (c • F) Ξ) (APF.RMA.box F x) (APF.RMA.box F y) := by
  have cone := (smMatCl (X := W.M.F) Z').1
  have split: ∀ (t:ℝ≥0) {z:W.M.F}, StabFix Z' z →
      (APF.RMA.box (APF.RMA.box F z) (t • (APF.RMA.box (c • F) Ξ))) = (APF.RMA.box ((1+t*c) • F) (APF.RMA.box z (t • Ξ))) := fun t z hz => by
    rw [boxE, ← mul_smul, ← (dist51 h hN hF hz (cone.smul t _ powerSeriesCoeff_13) 1 (t*c)).2, one_smul]
  rw [IsAsymptotic, asymptoticDist, ← hn, asymptoticDist]
  refine congrArg iInf (funext fun t => ?_)
  rw [split t hx, split t hy]
  exact (dist3 h (hN.smul _) ((smMatCl Z).1.smul _ _ hF) (cone.box _ hx _ (cone.smul t _ powerSeriesCoeff_13))
    (cone.box _ hy _ (cone.smul t _ powerSeriesCoeff_13))).1
end APF.ResGeo.IndepIsDns
end
end

/- P.M31879 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.IndepIsDns
open RMA CAT0
section Var
variable {Γ Δ Γ' Δ':Type}
/-- 由同余性得DetBy (f∘Z) Z -/
theorem dependsGt (f:Γ → Δ) (Z:MSS → Γ):DetBy (f ∘ Z) Z := fun _ _ e => congrArg f e
/-- 由同余性得DetBy Z (pairV Z Z') -/
theorem smInj (Z:MSS → Γ) (Z':MSS → Δ):DetBy Z (pairV Z Z') := fun _ _ e => congrArg Prod.fst e
/-- 由同余性得DetBy Z' (pairV Z Z') -/
theorem smInj2 (Z:MSS → Γ) (Z':MSS → Δ):DetBy Z' (pairV Z Z') := fun _ _ e => congrArg Prod.snd e
variable [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
/-- 素幂滤过中有LocU (f∘E) -/
theorem equivOfBijective {E:MSS → Γ} (h:LocU E) {f:Γ → Δ} (hf:Function.Bijective f):LocU (f ∘ E) :=
  h.comp (uniqueSymmApply (Equiv.ofBijective f hf))
/-- 推出LocU (pairV (f∘E) (f'∘E')) -/
theorem indHf {E:MSS → Γ} {E':MSS → Δ} (h:LocU (pairV E E')) {f:Γ → Γ'} {f':Δ → Δ'}
    (hf:Sm3 f) (hf':Sm3 f'):LocU (pairV (f ∘ E) (f' ∘ E')) :=
  let ⟨u, u', ind⟩ := indepIff.1 h
  indepIff.2 ⟨u.comp hf, u'.comp hf', ind.mono (dependsGt f E) (dependsGt f' E')⟩
/-- 构造LocU所需见证 -/
theorem addGt2 [AddCommGroup Γ] {E E':MSS → Γ} (h:LocU (pairV E E')) :
    LocU (pairV (fun ω => E ω+E' ω) E') :=
  let ⟨u, u', ind⟩ := indepIff.1 h
  let ⟨v, algebraicIndependentNeZero⟩ := ind.mvPDvdEval u fun c => Equiv.addRight c
  indepIff.2 ⟨v, u', algebraicIndependentNeZero⟩
/-- 选取B使B.Is E -/
theorem exIndRange {E:MSS → Γ} (h:LocU E): ∃ B:InrD, B.Is E :=
  let ⟨_, _, ind⟩ := isRatLeSqrt Unit h.1
  (h.rangeE ind.symm).imp fun _ hB => hB.1
end Var
variable {p:ℕ} [Fact p.Prime] {j:ℕ}
variable (p) in
/-- 取zMod30为digitAt p i (E ω) -/
def zMod30 (s:Finset ℕ) {q:ℕ} (E:MSS → ZMod q):MSS → s → ZMod p := fun ω i => digitAt p i (E ω)
/-- 逐点得x=y -/
theorem xEqY10 {x y:ZMod (p^j)} (h: ∀ i < j, digitAt p i x = digitAt p i y):x = y :=
  (bijGtMod j).1 (funext fun i => h i i.2)
/-- 用量化式刻画lowDigits -/
theorem polyIffMod {i:ℕ} (hi:i ≤ j) {x y:ZMod (p^j)} :
    lowDigits p i x = lowDigits p i y ↔ ∀ l < i, digitAt p l x = digitAt p l y :=
  ⟨fun e l hl => by rw [← zModE7 hl hi, e, zModE7 hl hi],
    fun e => xEqY10 fun l hl => by rw [zModE7 hl hi, zModE7 hl hi, e l hl]⟩
/-- 整数运算证x.val的等价判据 -/
theorem zMod163 {i:ℕ} (hi:i ≤ j) {x y:ZMod (p^j)} :
    x.val/p^i = y.val/p^i ↔ ∀ l, i ≤ l → l < j → digitAt p l x = digitAt p l y := by
  have pos: ∀ n, 0 < p^n := fun n => pow_pos (Fact.out:p.Prime).pos n
  have high: ∀ (l:ℕ) (z:ZMod (p^j)), digitAt p (i+l) z = ((z.val/p^i/p^l:ℕ):ZMod p) := fun l z => by
    rw [digitAt, Nat.div_div_eq_div_mul, pow_add]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have val: ∀ z:ZMod (p^(i+k)), ((z.val/p^i:ℕ):ZMod (p^k)).val = z.val/p^i := fun z =>
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow_add p i k ▸ z.val_lt))
  refine ⟨fun e l hl _ => ?_, fun e => ?_⟩
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [high, high, e]
  · rw [← val x, ← val y]
    refine congrArg ZMod.val (xEqY10 fun l hl => ?_)
    rw [digitAt, digitAt, val, val, ← high, ← high, e _ (Nat.le_add_right i l) (by omega)]
/-- 改写证lowDigits与down换序 -/
theorem polyId8L {n:ℕ} (h:j ≤ n) (x:ZMod (p^(n+1))) :
    lowDigits p j (down p n x) = down p j (lowDigits p (j+1) x) := xEqY10 fun i hi => by
  rw [zModE7 hi h, zMod27, zMod27, zModE7 (by omega) (by omega)]
variable {E:MSS → ZMod (p^j)} {s t:Finset ℕ}
omit [Fact p.Prime] in
/-- 用量化式刻画DetBy -/
theorem zMod40 {Γ:Type} {Z:MSS → Γ}:DetBy (zMod30 p s E) Z ↔
    ∀ ω ω', Z ω = Z ω' → ∀ i ∈ s, digitAt p i (E ω) = digitAt p i (E ω') :=
  forall₃_congr fun _ _ _ => funext_iff.trans Subtype.forall
omit [Fact p.Prime] in
/-- 推出DetBy Z (zMod30 p s E) -/
theorem zMod46 {Γ:Type} {Z:MSS → Γ}
    (h: ∀ ω ω', (∀ i ∈ s, digitAt p i (E ω) = digitAt p i (E ω')) → Z ω = Z ω'):DetBy Z (zMod30 p s E) :=
  fun ω ω' e => h ω ω' fun i hi => congrFun e ⟨i, hi⟩
omit [Fact p.Prime] in
/-- 逐点验证DetBy -/
theorem zMod_189 (h:s ⊆ t):DetBy (zMod30 p s E) (zMod30 p t E) :=
  zMod46 fun _ _ e => funext fun i => e i (h i.2)
omit [Fact p.Prime] in
/-- 验证素幂滤过的DetBy -/
theorem zMod134 {i:ℕ} (h:i ∈ s):DetBy (digitAt p i ∘ E) (zMod30 p s E) := zMod46 fun _ _ e => e i h
/-- 素幂滤过中传递LocU条件 -/
theorem zModGt (hE:LocU E):LocU fun ω (i:Fin j) => (digitAt p i ∘ E) ω := equivOfBijective hE (bijGtMod j)
/-- 推出LocU (digitAt p i∘E) -/
theorem zMod17 (hE:LocU E) {i:ℕ} (hi:i < j):LocU (digitAt p i ∘ E) := hE.comp (zZMod hi)
/-- 分类传递LocU条件 -/
theorem zModRange (hE:LocU E) (hs:s ⊆ Finset.range j) :
    LocU (pairV (zMod30 p s E) (zMod30 p (Finset.range j \ s) E)) := by
  refine equivOfBijective hE (f := fun x => (fun i:s => digitAt p i x, fun i: ↥(Finset.range j \ s) => digitAt p i x)) ?_
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => xEqY10 fun i hi => ?_, ?_⟩
  · by_cases h:i ∈ s
    exacts [congrFun (congrArg Prod.fst e) ⟨i, h⟩, congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩]
  · simp only [ZMod.card, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [← pow_add, add_comm, Finset.card_sdiff_add_card_eq_card hs, Finset.card_range]
/-- 构造Indep所需见证 -/
theorem indepZMod (hE:LocU E) (hs:s ⊆ Finset.range j) (ht:t ⊆ Finset.range j) (hd:Disjoint s t) :
    Indep (zMod30 p s E) (zMod30 p t E) :=
  (indepIff.1 (zModRange hE hs)).2.2.mono (fun _ _ e => e) (zMod_189 (Finset.subset_sdiff.2 ⟨ht, hd.symm⟩))
/-- 由单调性验证Indep -/
theorem indepMod2 (hE:LocU E) {i l:ℕ} (hi:i < j) (hl:l < j) (h:i ≠ l):Indep (digitAt p i ∘ E) (digitAt p l ∘ E) :=
  (indepZMod hE (s := {i}) (t := {l}) (by simpa) (by simpa) (by simpa)).mono (zMod134 (by simp))
    (zMod134 (by simp))
variable {K:Type} [Field K] {W:GsGeo K}
/-- 核对lowDigits对entF的影响 -/
theorem polyEqMod2 {i:ℕ} (hi:i ≤ j):entF W (lowDigits p i ∘ E) = entF W (zMod30 p (Finset.range i) E) :=
  leBdEq (zMod46 fun _ _ e => (polyIffMod hi).2 (by simpa using e))
    (zMod40.2 fun _ _ e => by simpa using (polyIffMod hi).1 e)
/-- 比较entF第2个输入 -/
theorem powEqMod {i:ℕ} (hi:i ≤ j) :
    entF W (fun ω => (E ω).val/p^i) = entF W (zMod30 p (Finset.range j \ Finset.range i) E) :=
  leBdEq (zMod46 fun _ _ e => (zMod163 hi).2 fun l h h' => e l (by simp [h, h']))
    (zMod40.2 fun _ _ e l hl => (zMod163 hi).1 e l (by simpa using (Finset.mem_sdiff.1 hl).2)
      (by simpa using (Finset.mem_sdiff.1 hl).1))
/-- 逐点，把entF化为APF.RMA.box -/
theorem zMod75 (hE:LocU E) {a:ℕ} (ha:a ∉ s) (hs:insert a s ⊆ Finset.range j) :
    entF W (zMod30 p (insert a s) E) = (APF.RMA.box (entF W (digitAt p a ∘ E)) (entF W (zMod30 p s E))) := by
  obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
  have ind := (indepZMod hE (s := {a}) (by simpa using ha') hs' (by simpa)).mono (zMod134 (i := a) (by simp))
    fun _ _ e => e
  rw [← (entropyindep ind).1]
  refine leBdEq (zMod40.2 fun _ _ e i hi => ?_) (zMod46 fun _ _ e =>
    Prod.ext (e a (by simp)) (funext fun i => e i (by simp)))
  rcases Finset.mem_insert.1 hi with rfl | hi
  exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) ⟨i, hi⟩]
omit [Fact p.Prime] in
/-- 化简得entF W (zMod30 p ∅ E)=0 -/
theorem zEqZero4:entF W (zMod30 p ∅ E) = 0 := by
  rw [← valEqZero20 (W := W) ()]
  exact leBdEq (zMod40.2 (by simp)) fun _ _ _ => rfl
/-- 归纳得entF W (zMod30 p s E)∈𝒦 -/
theorem zModMem3 (hE:LocU E) {𝒦:Set W.M.F} (h:BoxSum 𝒦) (hd: ∀ i < j, entF W (digitAt p i ∘ E) ∈ 𝒦)
    (hs:s ⊆ Finset.range j):entF W (zMod30 p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact zEqZero4 (W := W) (E := E) ▸ h.zero
  | insert a s ha ih =>
    obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
    rw [zMod75 hE ha hs]
    exact h.box _ (hd a (by simpa using ha')) _ (ih hs')
/-- 对s归纳，把entF化为boxSum -/
theorem zEqSpan2 (hE:LocU E) {𝒦:Set W.M.F} (h:SmulInfixl 𝒦) (hd: ∀ i < j, entF W (digitAt p i ∘ E) ∈ 𝒦)
    (hs:s ⊆ Finset.range j):entF W (zMod30 p s E) = boxSum s fun i => entF W (digitAt p i ∘ E) := by
  induction s using Finset.induction_on with
  | empty => exact zEqZero4.trans (spanEqZero _).symm
  | insert a s ha ih =>
    rw [zMod75 hE ha hs, ih (Finset.insert_subset_iff.1 hs).2,
      span4 h ha fun i hi => hd i (by simpa using hs hi)]
/-- 逐点，比较entF第2个输入 -/
theorem zModE38:entF W E = entF W (zMod30 p (Finset.range j) E) := by
  rw [← polyEqMod2 le_rfl]
  exact congrArg _ (funext fun ω => (polyEqX _).symm)
/-- 选取B₁满足B₁.Is -/
theorem exZRange (hE:LocU E) {B:InrD} (hB:B.Is E) (hs:s ⊆ Finset.range j) :
    ∃ B₁ B₂, B.ArH B₁ B₂ ∧ B₁.Is (zMod30 p s E) ∧ B₂.Is (zMod30 p (Finset.range j \ s) E) := by
  refine InrD.fEqCoeff ?_ (zModRange hE hs)
  rw [InrD.Is, ← hB]
  refine le_antisymm (setoidBd2 fun _ _ e => xEqY10 fun i hi => ?_) (setoidBd2 fun _ _ e =>
    Prod.ext (funext fun i => congrArg (digitAt p i) e) (funext fun i => congrArg (digitAt p i) e))
  by_cases h:i ∈ s
  exacts [congrFun (congrArg Prod.fst e) ⟨i, h⟩, congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩]
variable [W.IsDense]
/-- 选取𝒦满足SmulInfixl -/
theorem zBd (hE:LocU E): ∃ 𝒦:Set W.M.F, SmulInfixl 𝒦 ∧ ∀ i < j, entF W (digitAt p i ∘ E) ∈ 𝒦 :=
  let ⟨𝒦, flat, mem, _⟩ := matCondMem (iffIndep.1 (zModGt hE)).2 (x := fun i:Fin j => entF W (digitAt p i ∘ E))
    fun i => ⟨matH (zMod17 hE i.2).1, smMat3 (zMod17 hE i.2).1⟩
  ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩
/-- 分类得BindD n n' y -/
theorem matMat4 (hE:LocU E) {B:InrD} (hB:B.Is E) (hs:s ⊆ Finset.range j) {n n':W.M.F}
    (hn:n = entF W (zMod30 p s E)) (hn':n' = (APF.RMA.box (entF W (zMod30 p (Finset.range j \ s) E)) (B.exAlgClos W))) :
    (APF.RMA.box n n') = 0 ∧ (IsPolar n ∧ SmSz2 n) ∧ (IsPolar n' ∧ SmSz2 n') ∧ (∀ i < j, ∀ y, StabFix (digitAt p i ∘ E) y → BindD n n' y) ∧
      BindD n n' (B.exAlgClos W) ∧ ∀ y, B.saMvP W y → BindD n n' y := by
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := exZRange hE hB hs
  obtain ⟨-, neg, hNegTop⟩ := split.topE (W := W)
  rw [← h₁.top] at hn
  rw [← h₂.top, ← hNegTop] at hn'
  subst hn hn'
  have hBoxE: ∀ y:W.M.F, B₁.sr3 y → BindD (B₁.top W) (B₁.exAlgClos W) y := fun y hy =>
    (B₁.topA.sEqStep y).1 (InrD.topA3 hy)
  have hTop4: ∀ y:W.M.F, B₁.saMvP W y → BindD (B₁.top W) (B₁.exAlgClos W) y := fun y hy =>
    (B₁.topA.sEqStep y).1 (InrD.lam4 hy)
  refine ⟨B₁.topA, ⟨B₁.top2.1, B₁.srTop.1.monoLeft⟩, ⟨B₁.top2.2, B₁.srTop.2.monoLeft⟩, fun i hi y hy => ?_, ?_,
    fun y hy => hTop4 y (split.exMvPEval hy)⟩
  · by_cases h:i ∈ s
    · exact hBoxE y ((hy.mono (zMod134 h)).on h₁.ge)
    · exact hTop4 y (split.srIffMat ((hy.mono (zMod134 (by simp [h, hi]))).on h₂.ge))
  · rw [neg]
    exact BindD.box B₁.topA (hBoxE _ B₁.srTop.2) (hTop4 _ (split.srIffMat B₂.srTop.2))
section Order
variable {Γ Δ Θ:Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] [AddCommGroup Δ] {x y x' y':(MSS → Γ) → W.M.F}
omit [W.IsDense] in
/-- 改写得Le x' y' -/
theorem act8 (h:Le x y) (hx: ∀ E, LocU E → x E = x' E) (hy: ∀ E, LocU E → y E = y' E):Le x' y' :=
  fun E E' hE => by
    obtain ⟨u, u', -⟩ := indepIff.1 hE
    rw [← hx _ (indepIff.1 (addGt2 hE)).1, ← hx _ u, ← hy _ u', h E E' hE]
omit [W.IsDense] in
/-- 化简传递Le条件 -/
theorem actGt4 (h:Le x y) {f:Δ → Γ} (hf:Sm3 f) (add: ∀ a b, f (a+b) = f a+f b) :
    Le (fun E => x (f ∘ E)) fun E => y (f ∘ E) := fun E E' hE => by
  have := h _ _ (indHf hE hf hf)
  simpa only [Function.comp_def, add] using this
omit [W.IsDense] [AddCommGroup Γ] [AddCommGroup Δ] in
/-- 构造CtrEqv所需见证 -/
theorem eqvTopGt (h:CtrEqv x) {f:Δ → Γ} (hf:Sm3 f):CtrEqv fun E => x (f ∘ E) :=
  ⟨h.eqv.comp hf, fun _ hE => h.isCentered _ (hE.comp hf)⟩
omit [W.IsDense] in
/-- 推出IndepDist 0 x E id (y E) -/
theorem eqvHy (h:Le x y) {E:MSS → Γ} (hE:LocU E):IndepDist 0 x E id (y E) :=
  iffIndepIff.1 (valIffComap.1 h) E hE
/-- 验证APF.RMA.box满足Le -/
theorem aLeExp (hx:CtrEqv x) (hy:Eqv y) (hy':Eqv y') (h:Le x y):Le x fun E => (APF.RMA.box (y E) (y' E)) :=
  valIffComap.2 (iffIndepIff.2 fun _ hE => (eqvHy h hE).box hx (hy.evalEqU hE) (hy'.evalEqU hE))
/-- 化简证替换box第2项x E -/
theorem add163 (hx:Eqv x) (h:Le x (entF W)) {E:MSS → Γ} {Z:MSS → Θ} (hE:LocU E) (hi:Indep E Z) (κ:Θ → Γ) :
    (APF.RMA.box (entF W Z) (x (fun ω => E ω+κ (Z ω)))) = (APF.RMA.box (entF W Z) (x E)) := by
  have := add10 hx (ϱ := 1) (by simpa only [one_smul] using h) hE hi κ
  rwa [one_smul, boxMidEqL, boxMidEqL (x E)] at this
end Order
end APF.ResGeo.IndepIsDns
end
end

/- P.M90102 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
namespace SuppIsDns
section Flat
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X] {σ τ:Type} {s t:Finset σ} {u v:σ → X}
/-- 要求存在𝒦满足各项条件 -/
def FixH (s:Finset σ) (u:σ → X):Prop := ∃ 𝒦:Set X, SmulInfixl 𝒦 ∧ ∀ i ∈ s, u i ∈ 𝒦
/-- 化简得boxSum ∅ u=0 -/
theorem spanEqZero (u:σ → X):boxSum ∅ u = 0 := by simp [boxSum]
/-- 将boxSum值化为u a -/
theorem span8 (a:σ) (u:σ → X):boxSum {a} u = u a := by simp [boxSum]
/-- 改写得boxSum s u=boxSum s v -/
theorem spanE (h: ∀ i ∈ s, u i = v i):boxSum s u = boxSum s v := by
  rw [boxSum, boxSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
/-- 素幂滤过中有FixH t u -/
theorem FixH.mono (h:FixH s u) (ht:t ⊆ s):FixH t u := h.imp fun _ h => ⟨h.1, fun i hi => h.2 i (ht hi)⟩
/-- 把boxSum化为APF.RMA.box -/
theorem FixH.insertUpdate [DecidableEq σ] {a:σ} (h:FixH (insert a s) u) (ha:a ∉ s) :
    boxSum (insert a s) u = (APF.RMA.box (u a) (boxSum s u)) := h.elim fun _ h => span4 h.1 ha h.2
/-- 把boxSum s u化为APF.RMA.box -/
theorem FixH.erase [DecidableEq σ] {a:σ} (h:FixH s u) (ha:a ∈ s) :
    boxSum s u = (APF.RMA.box (u a) (boxSum (s.erase a) u)) := by
  rw [← FixH.insertUpdate (by rwa [Finset.insert_erase ha]) (Finset.notMem_erase a s), Finset.insert_erase ha]
/-- 把boxSum s u化为APF.RMA.box -/
theorem FixH.span39 [DecidableEq σ] {a b:σ} (h:FixH s u) (ha:a ∈ s) (hb:b ∈ s) (hab:a ≠ b) :
    boxSum s u = (APF.RMA.box (APF.RMA.box (u a) (u b)) (boxSum ((s.erase a).erase b) u)) := by
  rw [h.erase ha, (h.mono (Finset.erase_subset a s)).erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)]
  obtain ⟨𝒦, flat, mem⟩ := h
  exact (flat.elimA (mem a ha) (mem b hb) (BoxSum.spanA ⟨flat.zero, flat.smul, flat.box⟩ fun i hi =>
    mem i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))).symm
/-- 对s归纳证映射保持boxSum -/
theorem FixH.map {s:Finset τ} (e:τ ↪ σ) (h:FixH (s.map e) u):boxSum (s.map e) u = boxSum s (u ∘ e) := by
  classical
  obtain ⟨𝒦, flat, mem⟩ := h
  induction s using Finset.induction_on with
  | empty => rw [Finset.map_empty, spanEqZero, spanEqZero]
  | insert a s ha ih =>
    rw [Finset.map_insert] at mem ⊢
    rw [span4 flat (by simpa using ha) mem, ih fun i hi => mem i (Finset.mem_insert_of_mem hi),
      span4 (u := u ∘ e) flat ha fun i hi => mem (e i) (by simpa using hi), Function.comp_apply]
/-- 把boxSum s u化为boxSum -/
theorem FixH.coe (h:FixH s u):boxSum s u = boxSum Finset.univ fun i:s => u i := by
  have e:(Finset.univ:Finset s).map (Function.Embedding.subtype _) = s := Finset.attach_map_val
  conv_lhs => rw [← e]
  exact FixH.map _ (e.symm ▸ h)
/-- 对l归纳，将boxSum值化为y -/
theorem span9 [DecidableEq σ] {a:σ} (ha:a ∈ s) (y:X):boxSum s (fun i => if i = a then y else 0) = y := by
  have zero: ∀ l:List σ, a ∉ l → (l.map fun i => if i = a then y else 0).foldr APF.RMA.box 0 = 0 := fun l hl => by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.map_cons, List.foldr_cons, ite_eq_right fun e:b = a => hl (e ▸ List.mem_cons_self), xIdL,
        ih fun h => hl (List.mem_cons_of_mem b h)]
  have one: ∀ l:List σ, l.Nodup → a ∈ l → (l.map fun i => if i = a then y else 0).foldr APF.RMA.box 0 = y := by
    intro l hl ha
    induction l with
    | nil => simp at ha
    | cons b l ih =>
      obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
      rcases eq_or_ne b a with rfl | hNeA
      · rw [List.map_cons, List.foldr_cons, zero l hb, boxEqTop, ite_eq_left rfl]
      · rw [List.map_cons, List.foldr_cons, ite_eq_right hNeA, xIdL, ih hl (by simpa [hNeA.symm] using ha)]
  exact one _ s.nodup_toList (Finset.mem_toList.2 ha)
end Flat
variable {K:Type} [Field K] {W:GsGeo K} {σ Γ:Type} {Z:σ → MSS → Γ} {s:Finset σ} {x x':σ → W.M.F}
/-- 0:W.M.F满足IsPolar -/
theorem matH3:IsPolar (0:W.M.F) := fun p _ => (matEqZero2 p).le
/-- 要求SmTopFix含top2及mat13 -/
structure SmTopFix (E:MSS → Γ) (x x':W.M.F):Prop where
  top2:IsPolar x
  mat13:IsPolar x'
  box:IsPolar (APF.RMA.box x x')
  fix:StabFix E x
  fix':StabFix E x'
/-- 素幂滤过中有SmTopFix E x' x -/
theorem SmTopFix.symm {E:MSS → Γ} {x x':W.M.F} (h:SmTopFix E x x'):SmTopFix E x' x :=
  ⟨h.mat13, h.top2, boxMidEqL x x' ▸ h.box, h.fix', h.fix⟩
/-- 改写得SmTopFix E x 0 -/
theorem matCondSm {E:MSS → Γ} {x:W.M.F} (h:IsPolar x) (hx:StabFix E x):SmTopFix E x 0 :=
  ⟨h, matH3, by rwa [boxEqTop], hx, (smMatCl E).1.zero⟩
/-- 化简得SmTopFix E x x -/
theorem addSmul {E:MSS → Γ} {x:W.M.F} (h:IsPolar x) (hx:StabFix E x):SmTopFix E x x :=
  ⟨h, h, by simpa [← add5] using h.smul (1+1), hx, hx⟩
variable [W.IsDense]
/-- 素幂滤过中有FixH s x -/
theorem flatMem (hZImpl:MutuallyIndep fun i:s => Z i) (hx: ∀ i ∈ s, IsPolar (x i) ∧ StabFix (Z i) (x i)):FixH s x :=
  let ⟨𝒦, flat, mem, _⟩ := matCondMem hZImpl (x := fun i:s => x i) fun i => hx i i.2
  ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩
/-- 构造IsPolar所需见证 -/
theorem matEqMat2 (hZImpl:MutuallyIndep fun i:s => Z i) (hx: ∀ i ∈ s, SmTopFix (Z i) (x i) (x' i)) :
    IsPolar (boxSum s x) ∧ cPair (boxSum s x) (boxSum s x') = ∑ i ∈ s, cPair (x i) (x' i) ∧
      (APF.RMA.box (boxSum s x) (boxSum s x')) = boxSum s fun i => (APF.RMA.box (x i) (x' i)) := by
  have loc:Loc fun ω (i:s) => Z i ω := Loc.prodSubms hZImpl.1
  obtain ⟨E, -, ind⟩ := isRatLeSqrt Unit loc
  have flat := fun i:s => smulBoxGe (x i) (x' i)
  have mem: ∀ i:s, ∀ y ∈ {y | ∃ a b:ℝ≥0, y = (APF.RMA.box (a • x i) (b • x' i))}, IsPolar y ∧ StabFix (Z i) y := by
    rintro i _ ⟨a, b, rfl⟩
    obtain ⟨n, n', n'', f, f'⟩ := hx i i.2
    exact ⟨clMat n n' n'' (fun p hp => ⟨n.matEqZero10 (f.monoLeft (hZImpl.1 i)) hp, n'.matEqZero10 (f'.monoLeft (hZImpl.1 i)) hp⟩) a b,
      (smMatCl _).1.box _ ((smMatCl _).1.smul a _ f) _ ((smMatCl _).1.smul b _ f')⟩
  obtain ⟨h₁, -, h₂, h₃⟩ := matCondEqDist hZImpl ind.symm (fun i => ⟨(flat i).zero, (flat i).smul, (flat i).box⟩) mem
    (x := fun i => x i) (x' := fun i => x' i) (fun i => ⟨1, 0, by simp⟩) (fun i => ⟨0, 1, by simp⟩)
    (smMatCl E).1.zero (smMatCl E).1.zero
  rw [(flatMem hZImpl fun i hi => ⟨(hx i hi).top2, (hx i hi).fix⟩).coe,
    (flatMem hZImpl fun i hi => ⟨(hx i hi).mat13, (hx i hi).fix'⟩).coe,
    (flatMem hZImpl (x := fun i => (APF.RMA.box (x i) (x' i))) fun i hi =>
      ⟨(hx i hi).box, (smMatCl _).1.box _ (hx i hi).fix _ (hx i hi).fix'⟩).coe, ← Finset.sum_coe_sort]
  exact ⟨h₁, by simpa using h₂, h₃⟩
/-- 构造cPair所需见证 -/
theorem mat102 [DecidableEq σ] (hZImpl:MutuallyIndep fun i:s => Z i) (hx: ∀ i ∈ s, IsPolar (x i) ∧ StabFix (Z i) (x i))
    {a:σ} (ha:a ∈ s) {y:W.M.F} (hy:SmTopFix (Z a) (x a) y):cPair (boxSum s x) y = cPair (x a) y ∧
      (APF.RMA.box (boxSum s x) y) = boxSum s fun i => if i = a then (APF.RMA.box (x a) y) else x i := by
  obtain ⟨-, h₁, h₂⟩ := matEqMat2 hZImpl (x := x) (x' := fun i => if i = a then y else 0) fun i hi => by
    split_ifs with e
    exacts [e ▸ hy, matCondSm (hx i hi).1 (hx i hi).2]
  rw [span9 ha] at h₁ h₂
  refine ⟨h₁.trans ?_, h₂.trans (spanE fun i _ => ?_)⟩
  · rw [Finset.sum_eq_single_of_mem a ha fun i _ hi => by rw [ite_eq_right hi, matEqZero], ite_eq_left rfl]
  · split_ifs with e
    exacts [by rw [e], boxEqTop _]
end SuppIsDns
end APF.ResGeo
end
end

/- P.M83197 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PreWithTop
open SMS SMS.Sub
universe u
section Span
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ρ κ:Type} [Fintype ρ] [Fintype κ]
/-- 将isUnitGtElim值化为V.pow ρ -/
theorem mat133 [DecidableEq ρ] (V:M.Sub Unit):isUnitGtElim (1:Matrix ρ ρ R) (fun _ => V) = V.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ x hx => ?_) fun x hx => ?_
  · obtain ⟨w, hw, rfl⟩ := scalarImIff.1 hx
    exact evalSm3.2 fun j => V.1.smul_mem _ hw
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine Finset.le_sup (f := fun i => colImage (fun j => (1:Matrix ρ ρ R) j i) V) (Finset.mem_univ i) ?_
    refine scalarImIff.2 ⟨x i, evalSm3.1 hx i, funext fun j => ?_⟩
    simp [Pi.single_apply, Matrix.one_apply]
/-- 按定义，将isUnitGtElim化为并 -/
theorem mat663 [DecidableEq ρ] (v:Matrix ρ κ R) (U:κ → M.Sub Unit) (V:M.Sub Unit) :
    isUnitGtElim (Matrix.fromCols v (1:Matrix ρ ρ R)) (Sum.elim U fun _ => V) = isUnitGtElim v U ⊔ V.pow ρ := by
  rw [← mat133, isUnitGtElim, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
/-- 化简证app与isUnitGtElim换序 -/
theorem app34 {N:SMS.{u} R} (ψ:M.Hom N) (v:Matrix ρ κ R) (U:κ → M.Sub Unit) :
    ψ.app ρ (isUnitGtElim v U) = isUnitGtElim v fun i => ψ.app Unit (U i) := by
  simp only [isUnitGtElim, map_finset_sup, Function.comp_def, ψ.app6]
variable {I:Type} {N:I → SMS.{u} R}
/-- 逐点得A=prodSubmsSub S -/
private theorem aE103 {A:(prodSubms N).Sub ρ} {S: ∀ p, (N p).Sub ρ}
    (h: ∀ p (π:(prodSubms N).Hom (N p)), (∀ ι [Fintype ι] S, π.app ι (prodSubmsSub S) = S p) → π.app ρ A = S p) :
    A = prodSubmsSub S := by
  obtain ⟨S', rfl⟩ := bijSub.2 A
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨π, hπ⟩ := app19 (N := N) p
  rw [← h p π hπ, hπ]
/-- isUnitGtElim与prodSubmsSub换序 -/
theorem aAppGt2 (v:Matrix ρ κ R) (U: ∀ p, κ → (N p).Sub Unit) :
    isUnitGtElim v (fun i => prodSubmsSub fun p => U p i) = prodSubmsSub fun p => isUnitGtElim v (U p) :=
  aE103 fun p π hπ => by simp only [app34, hπ]
/-- 将幂写作prodSubmsSub值 -/
theorem aAppGt (V: ∀ p, (N p).Sub Unit):(prodSubmsSub V).pow ρ = prodSubmsSub fun p => (V p).pow ρ :=
  aE103 fun p π hπ => by simp only [π.app11, hπ]
end Span
variable {T:Type} [Preorder T] (τ:PreShift T)
/-- 选取M满足Monotone -/
theorem smEqDep (𝓛:Finset T) (n:ℝ): ∃ (M:FMS.{0} ℤ) (U:T → M.Sub Unit), Monotone U ∧
    ∀ {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (l:κ → T), 𝓛.Nonempty → (∀ i, BelowA 𝓛 (l i)) →
      FMS.rank (M := M) (isUnitGtElim v fun i => U (l i)) = τ.r n v l := by
  obtain ⟨M, U, mono, -, h⟩ := (withTopA τ 𝓛 n).surjEqRel
  refine ⟨M, fun l => U l, mono.comp WithTop.coe_mono, fun v l sumAssocA hl => ?_⟩
  rw [← coeSubmatrixGt τ 𝓛 n sumAssocA hl v]
  refine Eq.trans (congrArg _ (Subtype.ext ?_)) (h (fun i => (l i:WithTop T)) v)
  rw [FMS.ofFinSupEqSupEq, isUnitGtElim, supId2L, Finset.sup_univ_eq_iSup]
/-- 选取M满足Monotone -/
theorem relEqReal24 (𝓛:Finset T) (n:ℝ): ∃ (M:FMS.{0} ℤ) (U:T → M.Sub Unit), Monotone U ∧
    ∀ φ ≤ n, ∀ {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (l:κ → T), τ.sh (-φ) τ.o ∈ 𝓛 →
      (∀ i, l i ∈ 𝓛) →
      M.rel (isUnitGtElim v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l) := by
  classical
  obtain ⟨M, U, mono, h⟩ := smEqDep τ 𝓛 n
  refine ⟨M, U, mono, fun φ hφ ρ κ _ _ v l ho hl => ?_⟩
  have logPos: ∀ {κ:Type} [Fintype κ] (v:Matrix ρ κ ℤ) (l:κ → T), (∀ i, l i ∈ 𝓛) →
      FMS.rank (M := M) (isUnitGtElim v (fun i => U (l i)) ⊔ (U (τ.sh (-φ) τ.o)).pow ρ) =
        τ.r φ v l+Fintype.card ρ*(n-φ) := fun v l hl => by
    rw [← mat663, ← τ.matEqCard3 φ n hφ, ← h _ _ ⟨_, ho⟩]
    · congr 2
      ext1 (i | j) <;> rfl
    · rintro (i | j)
      exacts [⟨⟨_, hl i⟩, le_rfl⟩, ⟨⟨_, ho⟩, le_rfl⟩]
  have empty := logPos (0:Matrix ρ Empty ℤ) Empty.elim fun i => i.elim
  rw [isUnitGtElim, Finset.univ_eq_empty, Finset.sup_empty, bot_sup_eq, τ.valEqZero86, zero_add] at empty
  rw [FMS.relEqReal2, RLat.relEqSub2, FMS.subCardEq, FMS.subCardEq, empty]
  exact congrArg _ (sub_eq_of_eq_add (logPos v l hl))
end APF.PreWithTop
end
end

/- P.M69624 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace PreShift
variable {T:Type} [Preorder T] (τ:PreShift T)
/-- 高斯模型中有0≤τ.r φ v l -/
theorem valNonneg86 (φ:ℝ) {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (l:κ → T):0 ≤ τ.r φ v l :=
  PreWithTop.valNonneg86 τ φ v l
/-- 由单调性证τ.SubShift非空 -/
theorem monoLevel:Nonempty τ.SubShift := by
  classical
  choose M U mono level using fun p:Finset T × ℕ => PreWithTop.relEqReal24 τ p.1 p.2
  let 𝒰:Ultrafilter (Finset T × ℕ) := Ultrafilter.of atTop
  have final: ∀ p, ∀ᶠ q in (𝒰:Filter (Finset T × ℕ)), p ≤ q := fun p =>
    Ultrafilter.of_le atTop (eventually_ge_atTop p)
  obtain ⟨N, ψ, -, lim⟩ := FMS.surjGtRel 𝒰 (fun p => (M p).toMSys)
    ⟨fun n => {p | n ≤ p.2}, fun n => (final (∅, n)).mono fun _ h => h.2,
      Set.eq_empty_of_forall_notMem fun p hp => Nat.not_succ_le_self _ (Set.mem_iInter.1 hp (p.2+1))⟩
  refine ⟨⟨N, fun l => ψ.app Unit (SMS.prodSubmsSub fun p => U p l),
    fun l l' h => ψ.mono (SMS.iffSubIffSub.2 fun p => mono p h), fun φ ρ κ _ _ v l => ?_⟩⟩
  rw [← PreWithTop.app34, ← ψ.app11, PreWithTop.aAppGt2, PreWithTop.aAppGt]
  refine tendsto_nhds_unique (lim ρ _ _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [final (insert (τ.sh (-φ) τ.o) (Finset.univ.image l), ⌈φ⌉₊)] with p hp
  refine (level p φ ((Nat.le_ceil φ).trans (Nat.cast_le.2 hp.2)) v l (hp.1 ?_) fun i => hp.1 ?_).symm <;> simp
end PreShift
end APF
end
end

/- P.M09162 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF
universe u
open SMS SMS.Sub GenCases
namespace SMS.Sub
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ρ κ κ':Type} [Fintype ρ] [Fintype κ] [Fintype κ']
/-- 按定义，将isUnitGtElim化为并 -/
theorem mat734 (v:Matrix ρ κ R) (v':Matrix ρ κ' R) (U:κ → M.Sub Unit) (U':κ' → M.Sub Unit) :
    isUnitGtElim (Matrix.fromCols v v') (Sum.elim U U') = isUnitGtElim v U ⊔ isUnitGtElim v' U' := by
  rw [isUnitGtElim, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
/-- 证明isUnitGtElim保持并 -/
theorem subGt17 (v:Matrix ρ κ R) (U U':κ → M.Sub Unit) :
    isUnitGtElim v (fun i => U i ⊔ U' i) = isUnitGtElim v U ⊔ isUnitGtElim v U' := by
  rw [sub17, sub17, sub17, sub10]
  exact Sub.subSubmodules _ _ _
/-- 将isUnitGtElim值化为V.pow ρ -/
theorem prodUniqueGt {v:Matrix ρ κ R} (h:ValFinty v) (V:M.Sub Unit):isUnitGtElim v (fun _ => V) = V.pow ρ := by
  have hpi:pi (fun _:κ => V) = V.pow (Unit × κ) :=
    aEqB fun x => by simp only [smsIff, evalSm3, Prod.forall, Unique.forall_iff]
  obtain ⟨s, hs⟩ := h
  rw [sub17, hpi]
  refine matIffEq ⟨fun p j => s p.2 j, fun j j' => Eq.trans ?_ (hs j j')⟩ V
  exact (Fintype.sum_prod_type _).trans (Fintype.sum_unique _)
end SMS.Sub
namespace PreShift
variable {T:Type} [Preorder T] {τ:PreShift T}
/-- 用差定义ofRealNeTop -/
def ofRealNeTop (τ:PreShift T) (ϑ:ℝ) (p:T × ℝ):T × ℝ := (τ.sh ϑ p.1, p.2-ϑ)
namespace SubShift
variable (R:τ.SubShift) {ρ κ:Type} [Fintype ρ] [Fintype κ]
/-- 取值为R.U (τ.sh (-φ) τ.o) -/
def psIdl (φ:ℝ):R.N.toSMS.Sub Unit := R.U (τ.sh (-φ) τ.o)
/-- 取值为R.U p.1⊔R.psIdl p.2 -/
def subA2 (p:T × ℝ):R.N.toSMS.Sub Unit := R.U p.1 ⊔ R.psIdl p.2
/-- 双向比较证核对sh对U的影响 -/
theorem add563 (ϑ sumSubtypeAddSumSubtype:ℝ) (l:T):R.U (τ.sh sumSubtypeAddSumSubtype (τ.sh ϑ l)) = R.U (τ.sh (ϑ+sumSubtypeAddSumSubtype) l) :=
  le_antisymm (R.mono (τ.addBd27 ϑ sumSubtypeAddSumSubtype l).1) (R.mono (τ.addBd27 ϑ sumSubtypeAddSumSubtype l).2)
/-- 双向比较得R.U (τ.sh 0 l)=R.U l -/
theorem leMonoEq3 (l:T):R.U (τ.sh 0 l) = R.U l :=
  le_antisymm (R.mono (τ.lBd l)) (R.mono (τ.lBd2 0 le_rfl l))
/-- 把R.psIdl化为R.U -/
theorem subE124 (φ ϑ:ℝ):R.psIdl (φ-ϑ) = R.U (τ.sh ϑ (τ.sh (-φ) τ.o)) := by
  rw [add563, psIdl, neg_sub, sub_eq_neg_add]
/-- 由单调性证R.psIdl反单调 -/
theorem antitone14:Antitone R.psIdl := fun φ φ' h => by
  have := R.mono (τ.lBd2 (φ'-φ) (sub_nonneg.2 h) (τ.sh (-φ') τ.o))
  rwa [← subE124, sub_sub_cancel] at this
/-- 按定义，将R.subA2化为并 -/
theorem subE85 (ϑ:ℝ) (p:T × ℝ):R.subA2 (τ.ofRealNeTop ϑ p) = R.U (τ.sh ϑ p.1) ⊔ R.psIdl (p.2-ϑ) := rfl
/-- 将subA2值化为R.psIdl (-ϑ) -/
theorem zeroNegNegEq (ϑ:ℝ):R.subA2 (τ.ofRealNeTop ϑ (τ.o, 0)) = R.psIdl (-ϑ) := by
  rw [subE85, zero_sub, psIdl, neg_neg, sup_idem]
/-- 改写得R.subA2 (τ.o,0)=R.psIdl 0 -/
theorem negZeroSupIdemEq:R.subA2 (τ.o, 0) = R.psIdl 0 := by
  rw [subA2, psIdl, neg_zero, leMonoEq3, sup_idem]
/-- 逐点，把R.N.rel化为基数 -/
theorem relEqReal4 {φ φ':ℝ} (h:φ ≤ φ') (v:Matrix ρ κ ℤ) (l:κ → T) :
    R.N.rel (isUnitGtElim v (fun i => R.U (l i)) ⊔ (R.psIdl φ).pow ρ) ((R.psIdl φ').pow ρ) =
      ENNReal.ofReal (τ.r φ v l+Fintype.card ρ*(φ'-φ)) := by
  classical
  rw [← τ.matEqCard3 φ φ' h, ← R.value, ← prodUniqueGt (v := 1) (matIff11.2 ⟨1, one_mul _⟩),
    ← mat734]
  congr 2
  funext i
  cases i <;> rfl
/-- 把R.N.rel化为基数 -/
theorem relEqReal35 {φ φ':ℝ} (h:φ ≤ φ') :
    R.N.rel ((R.psIdl φ).pow ρ) ((R.psIdl φ').pow ρ) = ENNReal.ofReal (Fintype.card ρ*(φ'-φ)) := by
  simpa [isUnitGtElim, τ.valEqZero86] using R.relEqReal4 h (0:Matrix ρ Empty ℤ) Empty.elim
/-- 把R.N.rel化为实数嵌入 -/
theorem relEqReal38 {φ φ':ℝ} (h:φ ≤ φ'):R.N.rel (R.psIdl φ) (R.psIdl φ') = ENNReal.ofReal (φ'-φ) := by
  simpa [nId] using R.relEqReal35 (ρ := Unit) h
/-- 分情形证R.N.rel与∞不等 -/
theorem relNe25 (φ φ':ℝ):R.N.rel (R.psIdl φ) (R.psIdl φ') ≠ ∞ := by
  rcases le_total φ φ' with h | h
  · rw [R.relEqReal38 h]; exact ENNReal.ofReal_ne_top
  · rw [R.N.rel_eq_zero_of_le (R.antitone14 h)]; exact ENNReal.zero_ne_top
/-- 把R.N.rel化为实数嵌入 -/
theorem relEqReal9 (φ:ℝ) (l:T) :
    R.N.rel (R.U l) (R.psIdl φ) = ENNReal.ofReal (τ.r φ (fun _ _:Unit => 1) fun _ => l) := by
  have h:ValFinty (Matrix.of fun _ _:Unit => (1:ℤ)) := ⟨Matrix.of fun _ _ => 1, by simp [Matrix.mul_apply]⟩
  have hvAux := R.value φ (Matrix.of fun _ _:Unit => (1:ℤ)) fun _ => l
  rwa [prodUniqueGt h, nId, nId] at hvAux
/-- 逐点，把R.N.rel化为实数嵌入 -/
theorem relEqReal46 (ϑ φ:ℝ) (v:Matrix ρ κ ℤ) (a:κ → T × ℝ) :
    R.N.rel (isUnitGtElim v fun i => R.subA2 (τ.ofRealNeTop ϑ (a i))) ((R.psIdl (φ-ϑ)).pow ρ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols v v) (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) := by
  rw [← τ.subE32 φ ϑ, ← R.value]
  simp only [subE85, subGt17, ← mat734]
  congr 2
  funext i
  cases i
  exacts [rfl, R.subE124 _ _]
/-- 由单调性证明subBd48 -/
theorem subBd48 (ϑ:ℝ) (p:T × ℝ): ∀ᶠ φ in atTop, R.psIdl (φ-ϑ) ≤ R.subA2 (τ.ofRealNeTop ϑ p) :=
  (eventually_ge_atTop p.2).mono fun _ h => (R.antitone14 (sub_le_sub_right h ϑ)).trans le_sup_right
/-- 选取函数c分解复合映射 -/
theorem atTopNeRel (e:GenCases ℤ (T × ℝ) ρ): ∃ c:ℝ → ℝ≥0∞, ∀ ϑ, ∀ᶠ φ in atTop, c φ ≠ ∞ ∧
    R.N.rel (e.eval (R.subA2 ∘ τ.ofRealNeTop ϑ)) ((R.psIdl (φ-ϑ)).pow ρ) = c φ := by
  obtain ⟨n, m, a, k, p, carrier18, he⟩ := e.subEqSubmSys.{0}
  have hspanA: ∀ {μ:Type} [Fintype μ] (v:Matrix μ (Unit × Fin n) ℤ), ∃ c:ℝ → ℝ, ∀ ϑ φ,
      R.N.rel ((Sub.pi fun j => R.subA2 (τ.ofRealNeTop ϑ (a j))).map v) ((R.psIdl (φ-ϑ)).pow μ) = ENNReal.ofReal (c φ) :=
    fun v => ⟨_, fun ϑ φ => (congrArg (R.N.rel · _) (sub17 (fun j i => v j ((), i)) _).symm).trans
      (R.relEqReal46 ϑ φ _ a)⟩
  obtain ⟨c, hc⟩ := hspanA (Matrix.fromRows k p)
  obtain ⟨c', hc'⟩ := hspanA k
  refine ⟨fun φ => ENNReal.ofReal (c φ)-ENNReal.ofReal (c' φ), fun ϑ => ?_⟩
  refine (eventually_all.2 fun j => R.subBd48 ϑ (a j)).mono fun φ hφ =>
    ⟨ENNReal.sub_ne_top ENNReal.ofReal_ne_top, ?_⟩
  have hle:(R.psIdl (φ-ϑ)).pow (Unit × Fin n) ≤ Sub.pi fun j => R.subA2 (τ.ofRealNeTop ϑ (a j)) :=
    fun x hx => smsIff.2 fun j => hφ j (evalSm3.1 hx ((), j))
  have h := R.N.rel34 carrier18 hle
  rw [hc, hc'] at h
  rw [he]
  exact ENNReal.eq_sub_of_add_eq' ENNReal.ofReal_ne_top ((add_comm _ _).trans h.symm)
/-- 改写核对R.N.rel的等式 -/
theorem rel90 (ϑ sumSubtypeAddSumSubtype:ℝ) (e e':GenCases ℤ (T × ℝ) ρ) :
    R.N.rel (e.eval (R.subA2 ∘ τ.ofRealNeTop ϑ)) (e'.eval (R.subA2 ∘ τ.ofRealNeTop ϑ)) =
      R.N.rel (e.eval (R.subA2 ∘ τ.ofRealNeTop sumSubtypeAddSumSubtype)) (e'.eval (R.subA2 ∘ τ.ofRealNeTop sumSubtypeAddSumSubtype)) := by
  classical
  obtain ⟨c, hc⟩ := R.atTopNeRel e
  obtain ⟨c', hc'⟩ := R.atTopNeRel (.elimRows 1 e e')
  have key: ∀ ϑ, ∀ᶠ φ in atTop,
      R.N.rel (e.eval (R.subA2 ∘ τ.ofRealNeTop ϑ)) (e'.eval (R.subA2 ∘ τ.ofRealNeTop ϑ)) = c φ-c' φ := fun ϑ => by
    filter_upwards [hc ϑ, hc' ϑ, (GenCases.elimRows 1 e e').evalBd8 (U := fun _ => R.subA2 ∘ τ.ofRealNeTop ϑ)
      (R.subBd48 ϑ)] with φ h h' hle
    rw [eval, Sub.comapIffVal4] at h' hle
    rw [← h.2, R.N.rel_add hle inf_le_left, h'.2, ENNReal.add_sub_cancel_right h'.1, R.N.rel_inf]
  obtain ⟨φ, h, h'⟩ := ((key ϑ).and (key sumSubtypeAddSumSubtype)).exists
  rw [h, h']
/-- 核对ofRealNeTop对subA2的影响 -/
theorem subZeroEq (p:T × ℝ):R.subA2 (τ.ofRealNeTop 0 p) = R.subA2 p := by
  rw [subE85, leMonoEq3, sub_zero, subA2]
/-- 由U和o构造isomRel -/
def isomRel:SubIsom R.N (T × ℝ) where
  U := R.subA2
  o := (τ.o, 0)
  σ := τ.ofRealNeTop
  isom s _ _ e e' := by
    rw [R.rel90 s 0, show R.subA2 ∘ τ.ofRealNeTop 0 = R.subA2 from funext R.subZeroEq]
  hAdd3 s t p := by
    simp only [subA2, ofRealNeTop, add563, sub_sub, add_comm s t]
  hEq4 := R.subZeroEq
  fin p := by
    rw [negZeroSupIdemEq]
    refine ⟨ne_top_of_le_ne_top ?_ (by simpa [subA2] using R.N.relBd9 (R.U p.1) (R.psIdl 0) (R.psIdl p.2) (R.psIdl 0)),
      ne_top_of_le_ne_top (R.relNe25 0 p.2) (R.N.relBd _ le_sup_right)⟩
    exact ENNReal.add_ne_top.2 ⟨R.relEqReal9 0 p.1 ▸ ENNReal.ofReal_ne_top, R.relNe25 _ _⟩
  chain s hs p := sup_le_sup (R.mono (τ.lBd2 s hs _)) (R.antitone14 (sub_le_self _ hs))
  hRelEqENNReal s hs := by rw [zeroNegNegEq, negZeroSupIdemEq, R.relEqReal38 (neg_nonpos.2 hs), zero_sub, neg_neg]
/-- 由单调性验证R.N.SuccH -/
theorem atTopGt6 (p:T × ℝ):R.N.SuccH atTop (fun _ => R.subA2 p) fun φ:ℝ => R.psIdl (-φ) := by
  refine MSys.SuccH.degBd ?_ (.lam2 ((eventually_ge_atTop (-p.2)).mono fun φ h => R.antitone14 (neg_le.1 h)))
  simpa only [MSys.SuccH, relEqReal9, ENNReal.ofReal_zero, Function.comp_def] using
    ENNReal.tendsto_ofReal ((τ.tendstoGtBot p.1).comp tendsto_neg_atTop_atBot)
/-- 化简得R.isomRel.finRelNe.lamA -/
theorem powDvdIdeal:R.isomRel.finRelNe.lamA := by
  refine R.isomRel.powDvdIdeal (fun p => ?_) fun p => .lam2 ((eventually_ge_atTop p.2).mono fun φ h => ?_)
  · simpa only [isomRel, zeroNegNegEq] using R.atTopGt6 p
  · simp only [isomRel, zeroNegNegEq, neg_neg]
    exact (R.antitone14 h).trans le_sup_right
/-- 化简证核对sub45与幂相等 -/
theorem negNegEq (φ:ℝ) (ρ:Type) [Fintype ρ]:R.isomRel.finRelNe.sub45 φ ρ = (R.psIdl φ).pow ρ := by
  refine (R.isomRel.negNegEq φ ρ).trans (congrArg (pow ρ) ?_)
  simp only [isomRel, zeroNegNegEq, neg_neg]
/-- 核对logIdx与差相等 -/
theorem intEqCard (φ:ℝ) (v:Matrix ρ κ ℤ) (l:κ → T) :
    R.isomRel.finRelNe.logIdx (isUnitGtElim v (fun i => R.U (l i)) ⊔ (R.psIdl φ).pow ρ) = τ.r φ v l-Fintype.card ρ*φ := by
  set S := isUnitGtElim v (fun i => R.U (l i)) ⊔ (R.psIdl φ).pow ρ
  set ψ := max φ 0
  have hφ:φ ≤ ψ := le_max_left _ _
  have h₀:0 ≤ ψ := le_max_right _ _
  have hle:(R.psIdl ψ).pow ρ ≤ S ⊓ (R.psIdl 0).pow ρ :=
    le_inf ((spanBd2 (R.antitone14 hφ)).trans le_sup_right) (spanBd2 (R.antitone14 h₀))
  have h₁ := (R.relEqReal4 hφ v l).symm.trans (R.N.rel_add hle inf_le_left)
  have h₂ := (R.relEqReal35 h₀).symm.trans (R.N.rel_add hle inf_le_right)
  rw [R.N.rel_inf] at h₁
  rw [inf_comm S, R.N.rel_inf, inf_comm] at h₂
  obtain ⟨f₁, f⟩ := ENNReal.add_ne_top.1 (h₁ ▸ ENNReal.ofReal_ne_top)
  obtain ⟨f₂, -⟩ := ENNReal.add_ne_top.1 (h₂ ▸ ENNReal.ofReal_ne_top)
  have e₁ := congrArg ENNReal.toReal h₁
  have e₂ := congrArg ENNReal.toReal h₂
  rw [ENNReal.toReal_add f₁ f, ENNReal.toReal_ofReal
    (add_nonneg (τ.valNonneg86 φ v l) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hφ)))] at e₁
  rw [ENNReal.toReal_add f₂ f, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 h₀))] at e₂
  change (R.N.rel S ((R.subA2 (τ.o, 0)).pow ρ)).toReal-(R.N.rel ((R.subA2 (τ.o, 0)).pow ρ) S).toReal = _
  rw [negZeroSupIdemEq]
  linarith
end SubShift
end PreShift
end APF
end
end

/- P.M55308 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace PreShift
variable {T:Type} [Preorder T] (τ:PreShift T)
/-- 逐点证τ.LamShift非空 -/
theorem SubShift.smsSub9 {τ:PreShift T} (R:τ.SubShift):Nonempty τ.LamShift := by
  have hO: ∀ φ, R.isomRel.finRelNe.sub45 φ Unit = R.psIdl φ := fun φ => (R.negNegEq φ Unit).trans (SMS.Sub.nId _)
  have hU:(fun p:T × ℝ => R.U p.1 ⊔ R.isomRel.finRelNe.sub45 p.2 Unit) = R.isomRel.U :=
    funext fun p => congrArg (R.U p.1 ⊔ ·) (hO p.2)
  refine ⟨⟨R.isomRel.finRelNe, R.powDvdIdeal, R.U, R.mono, fun φ => (hO φ).symm, hU ▸ R.isomRel.gen, fun ϑ φ l => ?_,
    fun φ ρ κ _ _ v l => ?_⟩⟩
  · simp only [hO]
    exact R.isomRel.shift12 ϑ (l, φ) _
  · rw [R.negNegEq]
    exact R.intEqCard φ v l
/-- 高斯模型中τ.LamShift非空 -/
theorem smsSub9:Nonempty τ.LamShift := τ.monoLevel.elim SubShift.smsSub9
end PreShift
end APF
end
end

/- P.M14232 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 取addSg为Fin x×Fin w -/
abbrev addSg (x w:ℕ) := Fin x × Fin w
/-- 由cond构造condA2 -/
def condA2 (v:Fin 4) (b:Bool):Fin 4 := cond b (![2, 3, 3, 2] v) (![0, 0, 1, 1] v)
/-- 由s.elim构造sm252 -/
def sm252 {x w:ℕ} (A:Fin (x+1) → Fin 4 → (Fin w ⊕ addSg x w ⊕ Bool × addSg (x+1) w → F) → sm3)
    (G:Bool → (Fin 4 × addSg x w → F) → sm3) (X:Fin 4 × addSg x w → F) (s:amAlg):sm3 :=
  s.elim (∑ c, ∑ θ:Fin w → F, ∑ u:Fin 4 → addSg (x+1) w → F,
    ∏ v, A c v (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (condA2 v p.1) p.2))) fun b => G b X
/-- 要求存在A满足有界条件 -/
def arHeights3 [Val] (D i:ℕ) (p:AMAlgD) (x w s:ℕ):Prop :=
  ∃ (A:Fin (x+1) → Fin 4 → (Fin w ⊕ addSg x w ⊕ Bool × addSg (x+1) w → F) → sm3)
    (G:Bool → (Fin 4 × addSg x w → F) → sm3), (∀ c v, sm14 s (A c v)) ∧ (∀ b, sm14 s (G b)) ∧
    (∀ c v y, CoeffSupp i (i+1) (A c v y) ∧ idealEqLog D (A c v y) ≤ 2^(2*s)) ∧
    (∀ b y, idealEqLog D (G b y) ≤ 2^(2*s)) ∧
    (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → (∀ k, y (.inl k) = y' (.inl k)) → c = c') ∧
    (∀ c v y, A c v y ≠ 0 → ∀ b j, (j.1.1 < c.1 ↔ b = true) → y (.inr (.inr (b, j))) = 0) ∧
    ∀ X, ConstSaturation D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j)) (sm252 A G X)
/-- 以C*w/32为首项构造valA7 -/
def valA7 (K x C C' β w:ℕ):AMAlgD := ⟨C*w/32, (C+β)*x*w, C'*w/32, K*w*logAbs w⟩
/-- 验证二进循环的arHeights3 -/
def Val2.{u} (x K C C' β n:ℕ) (φ:(Fin (8*n+8) → F) → SignType × ℤ):Prop :=
  (∀ v, |(φ v).2| ≤ ((C+C'+β)*n:ℕ)) ∧ ∀ (V:Val.{u}) (D i w x':ℕ), V.SrcIffTgt i φ → (C+C'+β)*n ≤ D →
    n ∣ w → 48*n ≤ w → x' ≤ x → arHeights3 D i (valA7 K x C C' β w) x' w (K*w*logAbs w)
end
end APF.DCB
end
