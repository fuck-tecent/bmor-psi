import Conjectures.Goldbach.AlreadRationalRadical.SaturatedFiltrationLimits
import Conjectures.Goldbach.AlreadRationalRadical.ProjectivePointFiltrations

/-! 借助对角矩阵和单项式支撑，比较分次截面与原滤过的秩。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M64867 -/
section
open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SMS SMS.Sub
namespace BinFm.IntSub
variable {K:Type} [Field K] {M:FMS.{0} K}
variable {g:Matrix (Fin 2) (Fin 2) K} {𝔟:SatF M}
/-- 化简证属于analyticAtE的判据 -/
theorem stepIffAdd {z:M.F} {R:ℕ} {j:Fin (2*R+1)} {w:M.W} :
    w ∈ (𝔟.oneLeVal g z R j).analyticAtE ↔ ∃ x ∈ (𝔟.suppIdeal g (2*R+1)).1,
      (∀ i:Fin (2*R+1), x i ∈ (mulDiag z (R-i+if i < j then 1 else 0)).analyticAtE) ∧
        w-x j ∈ (mulDiag z (R-j+1)).analyticAtE := by
  have e: ∀ i:Fin (2*R+1), z.step (R-i+if (i:ℕ) < j then 1 else 0) =
      mulDiag z (R-i+if i < j then 1 else 0) := fun i => step25 z (by simp [apply_ite (Int.cast (R := ℝ))])
  rw [SatF.oneLeVal, step25 z (m := R-j+1) (by simp), subIff16]
  simp only [e, arActIff3, arAct23]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx.1, (iffEquiv _ x).1 hx.2, h⟩
  · rintro ⟨x, hx, hx', h⟩
    exact ⟨_, ⟨x, ⟨hx, (iffEquiv _ x).2 hx'⟩, rfl⟩, h⟩
/-- 用𝔟.oneLeVal控制mulDiag -/
theorem addBd444 (𝔟:SatF M) (g:Matrix (Fin 2) (Fin 2) K) (z:M.F) (R j:ℕ) :
    mulDiag z (R-j+1) ≤ 𝔟.oneLeVal g z R j := (step25 z (by simp)).ge.trans le_sup_right
/-- 用mulDiag控制𝔟.oneLeVal -/
theorem expLeRange (𝔟:SatF M) (g:Matrix (Fin 2) (Fin 2) K) (z:M.F) {R:ℕ} (j:Fin (2*R+1)) :
    𝔟.oneLeVal g z R j ≤ mulDiag z (R-j) := uLeV fun w hw => by
  obtain ⟨x, -, hx, h⟩ := stepIffAdd.1 hw
  rw [← sub_add_cancel w (x j)]
  exact Submodule.add_mem _ (hALe (antitone2 z (by omega)) h) (by simpa using hx j)
/-- 把𝔟.sub12化为上确界 -/
theorem add133 (𝔟:SatF M) (g:Matrix (Fin 2) (Fin 2) K) (c:TSmul M) :
    𝔟.sub12 g c = ⨆ j:Fin (2*c.R+1), 𝔟.oneLeVal g c.z c.R j ⊓ mulDiag c.z' (-(c.R-j)) :=
  iSup_congr fun j => by rw [step25 c.z' (m := -(c.R-j)) (by simp)]
variable {c:TSmul M}
/-- 用存在性刻画w -/
theorem pairIff {w:M.W}:w ∈ (detLogIff 𝔟 g c).analyticAtE ↔ ∃ x ∈ (𝔟.suppIdeal g (2*c.R+1)).1,
    (∀ i:Fin (2*c.R+1), x i ∈ (mulDiag c.z (c.R-i)).analyticAtE) ∧ suppMonomial16 c _ c.R x = w :=
  (leadIff (infLeRightLe _ _)).trans
    ⟨fun ⟨x, hx, e⟩ => ⟨x, hx.1, prLePow.1 hx.2, e⟩, fun ⟨x, hx, hx', e⟩ => ⟨x, ⟨hx, prLePow.2 hx'⟩, e⟩⟩
/-- 分类时用sub27控制交 -/
private theorem subLeSwap2 (j:Fin (2*c.R+1)) :
    𝔟.oneLeVal g c.z c.R j ⊓ mulDiag c.z' (-(c.R-j)) ≤ (swap c).sub27 Unit (detLogIff 𝔟 g c) := by
  rw [add96]
  refine le_iSup_of_le (-(c.R-j)) (uLeV fun w hw => ?_)
  have hw₀:w ∈ (mulDiag c.z (c.R-j)).analyticAtE := hALe (expLeRange 𝔟 g c.z j) hw.1
  obtain ⟨x, hx, hx', h⟩ := stepIffAdd.1 hw.1
  have ht:suppMonomial16 c _ c.R x ∈ (mulDiag c.z' (-(c.R-j))).analyticAtE := iffStep.2 fun l hl => by
    rcases lt_or_ge (c.R:ℤ) l with hR | hR
    · exact valEqZero281 hR _
    · obtain ⟨i, rfl⟩: ∃ i:Fin (2*c.R+1), l = c.R-i := ⟨⟨(c.R-l).toNat, by omega⟩, by simp; omega⟩
      rw [subE63]
      exact iffIccIff.1 (hx' i) _ (by rw [ite_eq_left (by omega)]; omega)
  have e:degMinpoly c (c.R-j) (suppMonomial16 c _ c.R x) = w := by
    rw [subE63, ← wId6 hw₀ hw.2, eq_comm, ← sub_eq_zero, ← map_sub]
    exact iffIccIff.1 h _ (by omega)
  refine iffIffAddIff.2 ⟨subIff16.2 ⟨_, iffIffAddIff.2 ⟨pairIff.2 ⟨x, hx, fun i => ?_, rfl⟩, ht⟩, ?_⟩, ?_⟩
  · exact hALe (antitone2 _ (by split_ifs <;> omega)) (hx' i)
  · rw [← e, sub_mem_comm_iff, show -((c.R:ℤ)-j)+1 = -(c.R-j-1) by ring]
    exact subMem12 ht
  · rwa [neg_neg]
/-- 分类时用𝔟.sub12控制sub27 -/
private theorem swapBd2:(swap c).sub27 Unit (detLogIff 𝔟 g c) ≤ 𝔟.sub12 g c := by
  rw [add96, add133]
  refine iSup_le fun m => uLeV fun w hw => ?_
  obtain ⟨m, rfl⟩ := neg_surjective m
  obtain ⟨t, ht, h⟩ := subIff16.1 hw.1
  have hw₀:w ∈ (mulDiag c.z m).analyticAtE := neg_neg m ▸ hw.2
  have ht₀:t ∈ (mulDiag c.z' (-m)).analyticAtE := ht.2
  replace h:w-t ∈ (mulDiag c.z' (-(m-1))).analyticAtE := by rwa [neg_sub, sub_eq_neg_add]
  have hw₁:w ∈ (mulDiag c.z' (-m)).analyticAtE := by
    rw [← sub_add_cancel w t]
    exact Submodule.add_mem _ (hALe (antitone2 _ (by omega)) h) ht₀
  by_cases hm:m < -c.R ∨ c.R < m
  · rw [← wId6 hw₀ hw₁, hm.elim (valEqZero175 · w) (valEqZero281 · w)]
    exact Submodule.zero_mem _
  obtain ⟨j, rfl⟩: ∃ j:Fin (2*c.R+1), m = c.R-j := ⟨⟨(c.R-m).toNat, by omega⟩, by simp; omega⟩
  obtain ⟨x, hx, hx', rfl⟩ := pairIff.1 ht.1
  refine hALe (le_iSup (fun j:Fin (2*c.R+1) => 𝔟.oneLeVal g c.z c.R j ⊓ mulDiag c.z' (-(c.R-j))) j)
    (iffIffAddIff.2 ⟨stepIffAdd.2 ⟨x, hx, fun i => ?_, ?_⟩, hw₁⟩)
  · split_ifs with hi
    · have := subMemAdd (hx' i)
      rwa [← subE63, iffStep.1 ht₀ _ (by omega), sub_zero] at this
    · simpa using hx' i
  · have e:degMinpoly c (c.R-j) (x j) = w := by
      rw [← subE63, ← wId6 hw₀ hw₁, eq_comm, ← sub_eq_zero, ← map_sub]
      exact iffStep.1 h _ (by omega)
    rw [← e, sub_mem_comm_iff]
    exact subMemAdd (hx' j)
/-- 把𝔟.sub12化为sub27 -/
theorem swapE (𝔟:SatF M) (g:Matrix (Fin 2) (Fin 2) K) (c:TSmul M) :
    𝔟.sub12 g c = (swap c).sub27 Unit (detLogIff 𝔟 g c) :=
  le_antisymm ((add133 𝔟 g c).trans_le (iSup_le subLeSwap2)) swapBd2
/-- 将rank值化为𝔟.rank -/
theorem swapEq (hg:g.det ≠ 0) (𝔟:SatF M) (c:TSmul M):FMS.rank (𝔟.sub12 g c) = 𝔟.rank := by
  rw [swapE, TSmul.topMatEq, addBotEq 𝔟 hg]
/-- 改写验证L2F.PairingsAt -/
theorem sMonBd (𝔟:SatF M) (g:Matrix (Fin 2) (Fin 2) K) (c:TSmul M) :
    L2F.PairingsAt c.z c.z' (𝔟.sub12 g c) := by
  rw [swapE]
  exact swapIff.1 ((swap c).topIntSub _)
/-- 将并写作𝔟.oneLeVal值 -/
theorem step29 (𝔟:SatF M) (g:Matrix (Fin 2) (Fin 2) K) (c:TSmul M) (j:Fin (2*c.R+1)) :
    (𝔟.sub12 g c ⊓ mulDiag c.z (c.R-j)) ⊔ mulDiag c.z (c.R-j+1) = 𝔟.oneLeVal g c.z c.R j := by
  have part:𝔟.sub12 g c ≤ (𝔟.oneLeVal g c.z c.R j).sub18 (trLeCard c (c.R-j)) := by
    rw [add133]
    refine iSup_le fun i => uLeV fun w hw => iffIffSub5.2 ?_
    rw [linFunEq, ← wId6 (hALe (expLeRange 𝔟 g c.z i) hw.1) hw.2]
    rcases eq_or_ne j i with rfl | h
    · rw [linFunEq2, wId6 (hALe (expLeRange 𝔟 g c.z j) hw.1) hw.2]
      exact hw.1
    · rw [valEqZero144 c (by omega)]
      exact Submodule.zero_mem _
  refine le_antisymm (sup_le (uLeV fun w hw => ?_) (addBd444 𝔟 g c.z c.R j)) (uLeV fun w hw => ?_)
  · rw [← sub_add_cancel w (degMinpoly c (c.R-j) w)]
    exact Submodule.add_mem _ (hALe (addBd444 𝔟 g c.z c.R j) (subMemAdd hw.2)) (hALe part hw.1)
  · have h := subMemAdd (hALe (expLeRange 𝔟 g c.z j) hw)
    refine subIff16.2 ⟨_, iffIffAddIff.2 ⟨?_, stepMemMem c _ w⟩, h⟩
    rw [add133]
    refine hALe (le_iSup (fun j:Fin (2*c.R+1) => 𝔟.oneLeVal g c.z c.R j ⊓ mulDiag c.z' (-(c.R-j))) j)
      (iffIffAddIff.2 ⟨?_, stepNegMem c _ w⟩)
    rw [← sub_sub_cancel w (degMinpoly c (c.R-j) w)]
    exact Submodule.sub_mem _ hw (hALe (addBd444 𝔟 g c.z c.R j) h)
end BinFm.IntSub
end APF
end
end

/- P.M36112 -/
section
open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SMS SMS.Sub
namespace BinFm.IntSub
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 定义SuppMonomial -/
def SuppMonomial (p:M.W →ₗ[K] M.W) (c c':TSmul M):Prop :=
  (∀ m, ∀ w ∈ (mulDiag c.z m).analyticAtE, p w ∈ (mulDiag c'.z m).analyticAtE) ∧ ∀ m, ∀ w ∈ (mulDiag c.z' m).analyticAtE, p w ∈ (mulDiag c'.z' m).analyticAtE
/-- 验证swap满足SuppMonomial -/
theorem SuppMonomial.swap {p:M.W →ₗ[K] M.W} {c c':TSmul M} (h:SuppMonomial p c c'):SuppMonomial p (swap c) (swap c') := h.symm
section Projection
variable {p:M.W →ₗ[K] M.W} {B:M.Sub Unit} (ker: ∀ w, w ∈ B.analyticAtE ↔ p w = 0) (sumSm2: ∀ w, w-p w ∈ B.analyticAtE)
  {c c':TSmul M} (h:SuppMonomial p c c') (h':SuppMonomial p c' c')
include ker h' in
/-- 化简得c'.sub27 Unit B=B -/
private theorem bE44:c'.sub27 Unit B = B := by
  refine FMS.aEqB4 ?_ (c'.topMatEq _ B).ge
  rw [add96]
  refine iSup_le fun m => uLeV fun w hw => (ker w).2 (valEqZero134 (m := m) ?_ (h'.2 _ w hw.2))
  obtain ⟨b, hb, ht⟩ := subIff16.1 hw.1
  simpa only [map_sub, (ker b).1 hb.1, sub_zero] using h'.1 _ _ ht
include ker sumSm2 h h' in
/-- 用c'.sub27 Unit V控制c.sub27 -/
private theorem iSupLeCancelLe {V:M.Sub Unit} (hV:B ≤ V):c.sub27 Unit V ≤ c'.sub27 Unit V := by
  rw [add96 c]
  refine iSup_le fun m => uLeV fun w hw => ?_
  obtain ⟨v, hvAux, ht⟩ := subIff16.1 hw.1
  rw [← sub_add_cancel w (p w)]
  refine Submodule.add_mem _ (hALe ((bE44 ker h').ge.trans (c'.monotone13 _ hV)) (sumSm2 w)) ?_
  rw [add96]
  refine hALe (le_iSup (fun m => ((V ⊓ mulDiag c'.z m) ⊔ mulDiag c'.z (m+1)) ⊓ mulDiag c'.z' (-m)) m) (iffIffAddIff.2
    ⟨subIff16.2 ⟨p v, iffIffAddIff.2 ⟨?_, h.1 _ v hvAux.2⟩, map_sub p w v ▸ h.1 _ _ ht⟩, h.2 _ w hw.2⟩)
  rw [← sub_sub_cancel v (p v)]
  exact Submodule.sub_mem _ hvAux.1 (hALe hV (sumSm2 v))
variable {n:ℕ} {N:ℤ}
include ker h h' in
/-- 用并控制lead -/
private theorem leadBd3 {E:M.Sub (Fin n)} (hE:E ≤ subA (mulDiag c.z) n N) (hEImpl:E ≤ subA (mulDiag c'.z) n N) :
    lead c n N E ≤ lead c' n N E ⊔ B := uLeV fun w hw => by
  obtain ⟨x, hx, rfl⟩ := (leadIff hE).1 hw
  refine subIff16.2 ⟨_, (leadIff hEImpl).2 ⟨x, hx, rfl⟩, ?_⟩
  rw [suppMonomial16, suppMonomial16, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => (ker _).2 (valEqZero134 (c := c') (m := N-i) ?_ ?_)
  · rw [← sub_sub_sub_cancel_left _ _ (x i), map_sub]
    exact Submodule.sub_mem _ (h'.1 _ _ (subMemAdd (prLePow.1 (hEImpl hx) i)))
      (h.1 _ _ (subMemAdd (prLePow.1 (hE hx) i)))
  · rw [map_sub]
    exact Submodule.sub_mem _ (h.2 _ _ (stepNegMem c _ _)) (h'.2 _ _ (stepNegMem c' _ _))
include sumSm2 h in
/-- 线性组合估计差的上界 -/
private theorem iteratedPreimage_5P1725 (m:ℤ) :
    FMS.rank (M := M) (mulDiag c.z (m+1) ⊓ mulDiag c'.z m)-FMS.rank (M := M) (mulDiag c.z (m+1) ⊓ mulDiag c'.z (m+1)) ≤
      FMS.rank (M := M) (mulDiag c'.z m ⊓ B)-FMS.rank (M := M) (mulDiag c'.z (m+1) ⊓ B) := by
  have anti:mulDiag c'.z (m+1) ≤ mulDiag c'.z m := antitone2 _ (by omega)
  have h₁:mulDiag c.z (m+1) ⊓ mulDiag c'.z m ≤ mulDiag c.z (m+1) ⊓ (mulDiag c'.z (m+1) ⊔ mulDiag c'.z m ⊓ B) :=
    le_inf inf_le_left (uLeV fun w hw => subIff16.2 ⟨p w, h.1 _ w hw.1,
      iffIffAddIff.2 ⟨Submodule.sub_mem _ hw.2 (hALe anti (h.1 _ w hw.1)), sumSm2 w⟩⟩)
  have h₂ := RLat.subLeAdd (L := M.Sub Unit) (mulDiag c.z (m+1))
    (le_sup_left:mulDiag c'.z (m+1) ≤ mulDiag c'.z (m+1) ⊔ mulDiag c'.z m ⊓ B)
  have h₃ := FMS.rankinf (mulDiag c'.z (m+1)) (mulDiag c'.z m ⊓ B)
  rw [← inf_assoc, inf_eq_left.2 anti] at h₃
  simp only [FMS.subCardEq] at h₂
  linarith [FMS.powSucc h₁]
include sumSm2 h in
/-- 用FMS.rank B控制差 -/
private theorem suppMonomial37:FMS.rank (M := M) (subA (fun m => mulDiag c.z m ⊓ mulDiag c'.z m) n N ⊓ subA (mulDiag c.z) n (N+1)) -
    FMS.rank (subA (fun m => mulDiag c.z m ⊓ mulDiag c'.z m) n (N+1)) ≤ FMS.rank B := by
  let F:ℕ → ℝ := fun i => FMS.rank (M := M) (mulDiag c'.z (N+1-i) ⊓ B)
  have addLeMultiplicative: ∑ i:Fin n, (F (i+1)-F i) ≤ FMS.rank B := by
    rw [Fin.sum_univ_eq_sum_range (fun i => F (i+1)-F i), Finset.sum_range_sub]
    linarith [FMS.valNonneg5 (M := M) (mulDiag c'.z (N+1-(0:ℕ)) ⊓ B),
      FMS.powSucc (inf_le_right:mulDiag c'.z (N+1-n) ⊓ B ≤ B)]
  refine le_trans ?_ addLeMultiplicative
  rw [subA, subA, subA, smsSubGt, sum7, sum7, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have anti:mulDiag c.z (N-i+1) ≤ mulDiag c.z (N-i) := antitone2 _ (by omega)
  simp only [F, Nat.cast_succ, add_sub_add_right_eq_sub]
  simp only [add_sub_right_comm]
  rw [inf_right_comm, inf_eq_right.2 anti]
  exact iteratedPreimage_5P1725 sumSm2 h _
variable {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (𝔟:SatF M)
include hg sumSm2 h in
/-- 用FMS.rank B控制差 -/
private theorem leadBd2 (h₀:(c.R:ℤ) ≤ N) (h₁:N-n ≤ -c.R) (h₁':N-n ≤ -c'.R) :
    𝔟.rank-FMS.rank (lead c (n+1) N (freeLePow 𝔟 (fun m => mulDiag c.z m ⊓ mulDiag c'.z m) g (n+1) N)) ≤ FMS.rank B := by
  have full := add153 𝔟 (fun m => mulDiag c.z m ⊓ mulDiag c'.z m) hg (N := N) (n := n)
    (by rw [bot6 c.int (by omega), bot_inf_eq]) (by rw [top8 c.int h₁, top8 c'.int h₁', inf_idem])
  have le:subA (fun m => mulDiag c.z m ⊓ mulDiag c'.z m) (n+1) (N+1) ≤
      subA (fun m => mulDiag c.z m ⊓ mulDiag c'.z m) (n+1) N ⊓ subA (mulDiag c.z) (n+1) (N+1) :=
    le_inf (addBd64 ((antitone2 _).inf (antitone2 _)) _ _) (suppMonomialLe fun _ => inf_le_left)
  have evalBd := RLat.subLeAdd (L := M.Sub (Fin (n+1))) (𝔟.suppIdeal g (n+1)) le
  rw [leadEqSub ((infLeRightLe _ _).trans (suppMonomialLe fun _ => inf_le_left)), freeLePow, inf_assoc]
  simp only [FMS.subCardEq, freeLePow] at evalBd full
  linarith [suppMonomial37 (n := n+1) (N := N) sumSm2 h]
include hg ker sumSm2 h h' in
/-- 用2*FMS.rank B控制RLat.rel -/
private theorem relLeMul:RLat.rel (𝔟.sub12 g c) (𝔟.sub12 g c') ≤ 2*FMS.rank B := by
  obtain ⟨N, n, h₀, h₀', h₁, h₁'⟩: ∃ (N:ℤ) (n:ℕ), c.R ≤ N ∧ c'.R ≤ N ∧ N-n ≤ -c.R ∧ N-n ≤ -c'.R :=
    ⟨c.R+c'.R, 2*(c.R+c'.R), by omega⟩
  set E := freeLePow 𝔟 (fun m => mulDiag c.z m ⊓ mulDiag c'.z m) g (n+1) N
  have hE:E ≤ freeLePow 𝔟 (mulDiag c.z) g (n+1) N := inf_le_inf_left _ (suppMonomialLe fun _ => inf_le_left)
  have hEImpl:E ≤ freeLePow 𝔟 (mulDiag c'.z) g (n+1) N := inf_le_inf_left _ (suppMonomialLe fun _ => inf_le_right)
  have hS:lead c (n+1) N E ≤ detLogIff 𝔟 g c := (leadBd hE).trans (lead2 𝔟 hg h₀ (by omega)).le
  have hS':lead c (n+1) N E ≤ detLogIff 𝔟 g c' ⊔ B :=
    (leadBd3 ker h h' (hE.trans (infLeRightLe _ _)) (hEImpl.trans (infLeRightLe _ _))).trans
      (sup_le_sup_right ((leadBd hEImpl).trans (lead2 𝔟 hg h₀' (by omega)).le) _)
  have first:RLat.rel (𝔟.sub12 g c) ((swap c).sub27 Unit (lead c (n+1) N E)) ≤ FMS.rank B := by
    rw [RLat.rel, swapE, inf_eq_right.2 ((swap c).monotone13 _ hS), FMS.subCardEq, FMS.subCardEq,
      TSmul.topMatEq, TSmul.topMatEq, addBotEq 𝔟 hg]
    exact leadBd2 sumSm2 h hg 𝔟 h₀ h₁ h₁'
  have second:RLat.rel ((swap c).sub27 Unit (lead c (n+1) N E)) (𝔟.sub12 g c') ≤ FMS.rank B := by
    refine (RLat.relBd3 (((swap c).monotone13 _ hS').trans
      (iSupLeCancelLe ker sumSm2 h.swap h'.swap le_sup_right)) _).trans ?_
    rw [RLat.rel, swapE, inf_eq_right.2 ((swap c').monotone13 _ le_sup_left), FMS.subCardEq,
      FMS.subCardEq, TSmul.topMatEq, TSmul.topMatEq]
    linarith [FMS.rankinf (detLogIff 𝔟 g c') B, FMS.valNonneg5 (M := M) (detLogIff 𝔟 g c' ⊓ B)]
  linarith [RLat.relBd2 (𝔟.sub12 g c) ((swap c).sub27 Unit (lead c (n+1) N E)) (𝔟.sub12 g c')]
end Projection
/-- 用4*FMS.rank B控制RLat.rkDist -/
theorem stepLeMul {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (𝔟:SatF M) (c c':TSmul M)
    {A B:M.Sub Unit} (hAB:IsCompl A B)
    (hs: ∀ a, ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a], S = (S ⊓ A) ⊔ (S ⊓ B))
    (he: ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    RLat.rkDist (𝔟.sub12 g c) (𝔟.sub12 g c') ≤ 4*FMS.rank B := by
  have compl:IsCompl A.analyticAtE B.analyticAtE :=
    ⟨Submodule.disjoint_def.2 fun w ha hb => subIff11.1 (hALe hAB.inf_eq_bot.le (iffIffAddIff.2 ⟨ha, hb⟩)),
      codisjoint_iff_le_sup.2 fun w _ => Submodule.mem_sup.2 (addIff6.1 (hALe hAB.sup_eq_top.ge trivial))⟩
  let p := A.analyticAtE.projection B.analyticAtE compl
  have ker: ∀ w, w ∈ B.analyticAtE ↔ p w = 0 := fun w => (Submodule.projection_apply_eq_zero_iff compl).symm
  have sumSm2: ∀ w, w-p w ∈ B.analyticAtE := Submodule.sub_projection_mem compl
  have carry: ∀ {S S':M.Sub Unit}, S = (S ⊓ A) ⊔ (S ⊓ B) → S ⊓ A = S' ⊓ A → ∀ w ∈ S.analyticAtE, p w ∈ S'.analyticAtE := by
    intro S S' split e w hw
    rw [split] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := addIff6.1 hw
    rw [map_add, (ker b).1 hb.2, add_zero, Submodule.projection_apply_left compl ⟨a, ha.2⟩]
    exact (hALe e.le ha).1
  have h₁:SuppMonomial p c c' :=
    ⟨fun m => carry (hs m _ (by simp [mulDiag])) (he m).1, fun m => carry (hs m _ (by simp [mulDiag])) (he m).2⟩
  have h₂:SuppMonomial p c' c :=
    ⟨fun m => carry (hs m _ (by simp [mulDiag])) (he m).1.symm, fun m => carry (hs m _ (by simp [mulDiag])) (he m).2.symm⟩
  have h₃:SuppMonomial p c c := ⟨fun m => carry (hs m _ (by simp [mulDiag])) rfl, fun m => carry (hs m _ (by simp [mulDiag])) rfl⟩
  have h₄:SuppMonomial p c' c' := ⟨fun m => carry (hs m _ (by simp [mulDiag])) rfl, fun m => carry (hs m _ (by simp [mulDiag])) rfl⟩
  rw [RLat.rel2]
  linarith [relLeMul ker sumSm2 h₁ h₄ hg 𝔟, relLeMul ker sumSm2 h₂ h₃ hg 𝔟]
end BinFm.IntSub
end APF
end
end

/- P.M28212 -/
section
open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SMS SMS.Sub
namespace BinFm.IntSub
variable {K:Type} [Field K] {M:FMS.{0} K}
variable {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (𝔟:SatF M) (c:TSmul M)
/-- 验证子模系的BindD -/
theorem top48 (y:M.F):BindD c.z c.z' (c.valPolyLe.mapF y) := (c.topA.sEqStep _).1 fun _ => c.topIntSub _
/-- 验证子模系的L2F.stepCan -/
theorem topBox5 (y:M.F):L2F.stepCan c.z c.z' (APF.RMA.box (c.valPolyLe.mapF y) c.z') :=
  (c.topA.sEqStep _).2 (BindD.box c.topA (top48 c y) (matSmul (swap c).topA).symm)
/-- 推出IntStep (c.valPolyLe.mapF y) S -/
theorem bot12 {y:M.F} {S:ℕ} (hy:IntStep y S):IntStep (c.valPolyLe.mapF y) S :=
  ⟨fun a => congrArg (c.sub27 Unit) (hy.1 a), (congrArg (c.sub27 Unit) hy.2.1).trans (c.top13 _),
    (congrArg (c.sub27 Unit) hy.2.2).trans (c.bot8 _)⟩
/-- 比较rank第2参数的影响 -/
private theorem swapLeInf {U:M.Sub Unit} (hU:L2F.PairingsAt c.z c.z' U) :
    FMS.rank (M := M) (detLogIff 𝔟 g c ⊓ U) ≤ FMS.rank (M := M) (𝔟.sub12 g c ⊓ U) := by
  rw [← (swap c).topMatEq, swapE]
  refine FMS.powSucc (le_inf ((swap c).monotone13 _ inf_le_left) ?_)
  exact ((swap c).monotone13 _ inf_le_right).trans ((swap c).sId8 (swapIff.2 hU)).le
variable {n:ℕ} {N L:ℤ}
include hg
/-- 把差化为秩 -/
private theorem add545 (h₀:(c.R:ℤ) ≤ N) (h₁:N+c.R < n) :
    FMS.rank (freeLePow 𝔟 (mulDiag c.z) g n N)-FMS.rank (freeLePow 𝔟 (mulDiag c.z) g n (N+1)) = 𝔟.rank := by
  rw [← addBotEq 𝔟 hg c, ← lead2 𝔟 hg h₀ h₁, leadEqSub (infLeRightLe _ _), freeLePow, inf_assoc,
    inf_eq_right.2 (addBd64 (antitone2 _) _ _), freeLePow]
/-- 对D归纳，把差化为积 -/
private theorem addEqMul30 (h₀:(c.R:ℤ) ≤ N) (D:ℕ) (h₁:N+D+c.R ≤ n) :
    FMS.rank (freeLePow 𝔟 (mulDiag c.z) g n N)-FMS.rank (freeLePow 𝔟 (mulDiag c.z) g n (N+D)) = D*𝔟.rank := by
  induction D with
  | zero => simp
  | succ D ih =>
    have := add545 hg 𝔟 c (n := n) (N := N+D) (by omega) (by omega)
    rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc]
    linarith [ih (by omega)]
/-- 用秩控制差 -/
private theorem iteratedPreimage_5P1762 (y:M.F) (h₀:(c.R:ℤ) ≤ N) (h₁:N+c.R < n) :
    FMS.rank (M := M) (freeLePow 𝔟 (mulDiag y) g n L ⊓ subA (mulDiag c.z) n N) -
        FMS.rank (M := M) (freeLePow 𝔟 (mulDiag y) g n L ⊓ subA (mulDiag c.z) n (N+1)) ≤
      FMS.rank (M := M) (𝔟.sub12 g c ⊓ mulDiag (APF.RMA.box (c.valPolyLe.mapF y) c.z') (L-N)) := by
  have iteratedPreimage := leadEqSub (S := freeLePow 𝔟 (mulDiag y) g n L ⊓ subA (mulDiag c.z) n N) inf_le_right
  rw [inf_assoc, inf_eq_right.2 (addBd64 (antitone2 _) _ _)] at iteratedPreimage
  rw [← iteratedPreimage]
  refine (FMS.powSucc (le_inf ?_ ?_)).trans (swapLeInf 𝔟 c (topBox5 c y _))
  · exact (leadBd (inf_le_inf_right _ inf_le_left)).trans (lead2 𝔟 hg h₀ h₁).le
  · refine uLeV fun w hw => ?_
    obtain ⟨x, hx, rfl⟩ := (leadIff inf_le_right).1 hw
    refine Submodule.sum_mem _ fun i _ => ?_
    have box := L2F.stepBd3 (c.valPolyLe.mapF y) c.z' ((L-i:ℤ):ℝ) ((-(N-i):ℤ):ℝ)
    rw [show ((L-i:ℤ):ℝ)+((-(N-i):ℤ):ℝ) = (L-N:ℤ) by push_cast; ring] at box
    exact hALe box (iffIffAddIff.2 ⟨addLeSupMem (prLePow.1 hx.1.2 i) (prLePow.1 hx.2 i), stepNegMem c _ _⟩)
omit hg in
/-- 整数运算比较subA的取值 -/
private theorem ltGeBotLeLe {y y':M.F} {S S':ℕ} (hy:IntStep y S) (hy':IntStep y' S') {N':ℤ}
    (h:N'+S+S' ≤ N):subA (mulDiag y) n N ≤ subA (mulDiag y') n N' := suppMonomialLe fun i => by
  rcases lt_or_ge (S:ℤ) (N-i) with hi | hi
  · rw [bot6 hy hi]; exact bot_le
  · rw [top8 hy' (by omega)]; exact le_top
/-- 用cPair控制差 -/
theorem subLeMat6 {y:M.F} {S:ℕ} (hy:IntStep y S) :
    𝔟.intSubr g y-𝔟.intSubr g c.z ≤ cPair (L2F.ofLatEl (𝔟.sub12 g c)) (APF.RMA.box (c.valPolyLe.mapF y) c.z') := by
  obtain ⟨D, hD⟩: ∃ D, D = S+c.R := ⟨_, rfl⟩
  obtain ⟨L, hL⟩: ∃ L, L = D+c.R+1 := ⟨_, rfl⟩
  let F:ℕ → ℝ := fun i => FMS.rank (M := M) (freeLePow 𝔟 (mulDiag y) g (2*L) L ⊓ subA (mulDiag c.z) (2*L) (L-D+i))
  have first:F 0 = FMS.rank (freeLePow 𝔟 (mulDiag y) g (2*L) L) :=
    congrArg FMS.rank (inf_eq_left.2 ((infLeRightLe _ _).trans (ltGeBotLeLe hy c.int (by omega))))
  have last:F (2*D) = FMS.rank (freeLePow 𝔟 (mulDiag c.z) g (2*L) (L+D)) := by
    simp only [F, show (L:ℤ)-D+(2*D:ℕ) = L+D by omega, freeLePow]
    rw [inf_assoc, inf_eq_right.2 (ltGeBotLeLe c.int hy (by omega))]
  have addEqMin:F 0-F (2*D) ≤ ∑ i ∈ Finset.range (2*D),
      FMS.rank (M := M) (𝔟.sub12 g c ⊓ (APF.RMA.box (c.valPolyLe.mapF y) c.z').step (D-i)) := by
    rw [← Finset.sum_range_sub']
    refine Finset.sum_le_sum fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [step25 _ (m := L-(L-D+i)) (by push_cast; ring)]
    simp only [F, Nat.cast_succ, ← add_assoc]
    exact iteratedPreimage_5P1762 hg 𝔟 c y (by omega) (by omega)
  have steps := addEqMul30 hg 𝔟 c (n := 2*L) (N := L) (by omega) D (by omega)
  have total := IntStep.matEqRange2 (hD ▸ (bot12 c hy).box c.isIntIff) (𝔟.sub12 g c)
  rw [swapEq hg] at total
  rw [𝔟.natAbsInlBdEq hg (hy.mono (R' := L) (by omega)), 𝔟.natAbsInlBdEq hg (c.int.mono (R' := L) (by omega)),
    SatF.matUnder, SatF.matUnder, mul300, mul300]
  simp only [freeLePow] at first last steps
  linarith
open MeasureTheory Filter Topology
/-- 用积控制差 -/
private theorem subLeDist31 (y y':M.F):𝔟.intSubr g y-𝔟.intSubr g y' ≤ √𝔟.rank*dist y y' := by
  have hr:0 ≤ 𝔟.rank := addBotEq 𝔟 hg ⟨0, 0, 0, boxEqTop 0, IntStep.aevalIff⟩ ▸ FMS.valNonneg5 _
  refine le_of_tendsto ((𝔟.tendstoGtMat2 hg y).sub (𝔟.tendstoGtMat2 hg y')) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have e:radius (L2F.ofLatEl (𝔟.suppIdeal g q))*dist (sub25 y q) (sub25 y' q) = √𝔟.rank*dist y y'*q := by
    refine (sq_eq_sq₀ (mul_nonneg (valNN _) dist_nonneg) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, mul_pow, L2F.pow5, FMS.subCardEq, 𝔟.mul17 hg, dist37, Real.sq_sqrt hr]
    ring
  rw [← sub_div, sub_sub_sub_cancel_right, div_le_iff₀ (Nat.cast_pos.2 hq), ← e, matE, matE (sub25 y' q)]
  exact matLeDist _ _ _
/-- 子模系中𝔟.intSubr连续 -/
private theorem cont8:Continuous (𝔟.intSubr g) :=
  (LipschitzWith.of_le_add_mul' √𝔟.rank fun y y' => sub_le_iff_le_add'.1 (subLeDist31 hg 𝔟 y y')).continuous
/-- 验证intervalGtAbs -/
private theorem intervalGtAbs (x:M.F) :
    IntervalIntegrable (fun θ:ℝ => 𝔟.intSubr g ((x.shift θ).discretize 1 0 one_pos)) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ h => 𝔟.stepLeTendstoLe hg fun _ => x.anti (sub_le_sub_left h _)
omit hg in
/-- 构造IntStep所需见证 -/
private theorem natAbsInlBd3 (y:M.F) (A:ℕ) {θ:ℝ} (hθ:θ ∈ Set.Icc (0:ℝ) 1) :
    IntStep (((y.truncate A).shift θ).discretize 1 0 one_pos) (A+1) := by
  have step: ∀ m:ℤ, (((y.truncate A).shift θ).discretize 1 0 one_pos).step m = (y.truncate A).step (m-θ) := by simp
  refine ⟨fun a => by simp, ?_, ?_⟩
  · rw [show -((A+1:ℕ):ℝ) = (-(A+1):ℤ) by simp, step, L2F.stepE, ite_eq_left]
    push_cast
    linarith [hθ.1]
  · rw [show ((A+1:ℕ):ℝ)+1 = (A+2:ℤ) by push_cast; ring, step, L2F.stepE, ite_eq_right,
      ite_eq_right] <;> push_cast <;> linarith [hθ.2, (Nat.cast_nonneg A:(0:ℝ) ≤ A)]
/-- 将cPair化为和 -/
private theorem matEqConst (y:M.F):cPair (L2F.ofLatEl (𝔟.sub12 g c)) (APF.RMA.box (c.valPolyLe.mapF y) c.z') =
    (SatF.const (𝔟.sub12 g c)).intSubr g (c.valPolyLe.mapF y)+cPair (L2F.ofLatEl (𝔟.sub12 g c)) c.z' := by
  rw [SatF.constEqMat2 hg]
  exact BindD.matBd (swap c).topA (top48 c y).symm (BindD.symm (sMonBd 𝔟 g c))
/-- 用cPair控制差 -/
private theorem subLeMat5 (y:M.F) (A:ℕ) :
    𝔟.intSubr g (y.truncate A)-𝔟.intSubr g c.z ≤ cPair (L2F.ofLatEl (𝔟.sub12 g c)) (APF.RMA.box (c.valPolyLe.mapF (y.truncate A)) c.z') := by
  have int := intervalGtAbs hg (SatF.const (𝔟.sub12 g c)) (c.valPolyLe.mapF (y.truncate A))
  have mean := intervalIntegral.integral_mono_on zero_le_one (intervalGtAbs hg 𝔟 (y.truncate A))
    (int.add (intervalIntegrable_const (c := cPair (L2F.ofLatEl (𝔟.sub12 g c)) c.z'+𝔟.intSubr g c.z))) fun θ hθ => by
      have := subLeMat6 hg 𝔟 c (natAbsInlBd3 y A hθ)
      rw [matEqConst hg, sub_le_iff_le_add, add_assoc] at this
      exact this
  rw [intervalIntegral.integral_add int intervalIntegrable_const, ← SatF.natAbs8 hg,
    ← SatF.natAbs8 hg, intervalIntegral.integral_const, sub_zero, one_smul] at mean
  rw [matEqConst hg]
  linarith
set_option maxHeartbeats 1200000 in
/-- 用cPair控制差 -/
theorem subLeMat2 (y:M.F) :
    𝔟.intSubr g y-𝔟.intSubr g c.z ≤ cPair (L2F.ofLatEl (𝔟.sub12 g c)) (APF.RMA.box (c.valPolyLe.mapF y) c.z') := by
  have lim:Tendsto (fun A:ℕ => y.truncate A) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_comm y] using L2F.tendstoGtDist2 y)
  have grA:Continuous c.valPolyLe.mapF :=
    (L2F.lipschitzWithA _ (c.valPolyLe.rank_app Unit) (c.valPolyLe.app_top Unit)).continuous
  have right:Continuous fun y => cPair (L2F.ofLatEl (𝔟.sub12 g c)) (APF.RMA.box (c.valPolyLe.mapF y) c.z') :=
    contGtMat.comp (continuous_const.prodMk (contGt.comp (grA.prodMk continuous_const)))
  exact le_of_tendsto_of_tendsto' ((((cont8 hg 𝔟).tendsto y).comp lim).sub_const _)
    ((right.tendsto y).comp lim) (subLeMat5 hg 𝔟 c y)
end BinFm.IntSub
end APF
end
end

/- P.M32707 -/
section
open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SMS SMS.Sub
namespace BinFm.IntSub
variable {K:Type} [Field K] {M:FMS.{0} K}
variable {g:Matrix (Fin 2) (Fin 2) K}
/-- 推出𝔟.sub12 g c≤lim3.sub12 g c -/
theorem iSupInfLeInfRightLe {𝔟 lim3:SatF M} (h:𝔟 ≤ lim3) (g:Matrix (Fin 2) (Fin 2) K) (c:TSmul M) :
    𝔟.sub12 g c ≤ lim3.sub12 g c :=
  iSup_mono fun _ => inf_le_inf_right _
    (sup_le_sup_right (monoE _ (inf_le_inf_right _ (SatF.iSupMonoSubmSysLe2 h g _))) _)
/-- 把sub12化为c.sub27 -/
theorem const5 (hg:g.det ≠ 0) (c:TSmul M) (S:M.Sub Unit):(SatF.const S).sub12 g c = c.sub27 Unit S := by
  refine FMS.aEqB4 ?_ (by rw [swapEq hg, SatF.constE3, c.topMatEq])
  rw [add133, add96]
  refine iSup_le fun j => le_iSup_of_le (c.R-j) (inf_le_inf_right _ (uLeV fun w hw => ?_))
  obtain ⟨x, hx, hx', h⟩ := stepIffAdd.1 hw
  rw [SatF.constE S hg, iffEquiv] at hx
  exact subIff16.2 ⟨x j, iffIffAddIff.2 ⟨hx j, by simpa using hx' j⟩, h⟩
section Cells
variable {c c':TSmul M} {m:ℤ} (hz:c'.z = c.z.shift m) (hz':c'.z' = c.z'.shift (-m))
include hz hz'
omit hz' in
/-- 改写核对mulDiag的等式 -/
private theorem sub168 (k:ℤ):mulDiag c'.z k = mulDiag c.z (k-m) := by
  rw [hz, mulDiag, L2F.natAbsEqStep, step25 _ (Int.cast_sub k m).symm]
omit hz in
/-- 化简核对mulDiag的等式 -/
private theorem add460 (k:ℤ):mulDiag c'.z' k = mulDiag c.z' (k+m) := by
  rw [hz', mulDiag, L2F.natAbsEqStep, step25 _ (m := k+m) (by simp)]
/-- 逐点证c'换成c不改变detLogIff -/
theorem subVecEq (hg:g.det ≠ 0) (𝔟:SatF M):detLogIff 𝔟 g c' = detLogIff 𝔟 g c := by
  have e: ∀ n N, subA (mulDiag c'.z) n (N+m) = subA (mulDiag c.z) n N := fun n N =>
    congrArg piSp (funext fun i => by rw [sub168 hz]; congr 1; ring)
  have e': ∀ n N, wittVec3 c' n (N+m) = wittVec3 c n N := fun n N =>
    congrArg piSp (funext fun i => by simp only [sub168 hz, add460 hz']; congr 2 <;> ring)
  obtain ⟨N, n, h⟩: ∃ (N:ℤ) (n:ℕ), (c.R ≤ N ∧ N+c.R < n) ∧ c'.R ≤ N+m ∧ N+m+c'.R < n :=
    ⟨c.R+c'.R+m.natAbs, 2*(c.R+c'.R+m.natAbs)+1, by omega⟩
  rw [← lead2 𝔟 hg h.1.1 h.1.2, ← lead2 𝔟 hg h.2.1 h.2.2, lead, lead, freeLePow, freeLePow, add_right_comm, e, e, e']
/-- 由iSup_congr推得swap4 -/
theorem swap4 (S:M.Sub Unit):(swap c').sub27 Unit S = (swap c).sub27 Unit S := by
  rw [add96, add96, ← (Equiv.addRight m).iSup_comp
    (g := fun k => ((S ⊓ mulDiag (swap c).z k) ⊔ mulDiag (swap c).z (k+1)) ⊓ mulDiag (swap c).z' (-k))]
  refine iSup_congr fun k => ?_
  simp only [swap, sub168 hz, add460 hz', Equiv.coe_addRight, add_right_comm k 1 m, neg_add, sub_eq_add_neg]
/-- 改写证c'换成c不改变sub12 -/
theorem hzSwapEq (hg:g.det ≠ 0) (𝔟:SatF M):𝔟.sub12 g c' = 𝔟.sub12 g c := by
  rw [swapE, swapE, subVecEq hz hz' hg, swap4 hz hz']
end Cells
/-- 化简证c'换成c不改变sub12 -/
theorem hzEq2 (hg:g.det ≠ 0) (𝔟:SatF M) {c c':TSmul M} (hz:c'.z = c.z) (hz':c'.z' = c.z') :
    𝔟.sub12 g c' = 𝔟.sub12 g c :=
  hzSwapEq (m := 0) (by simp [hz]) (by simp [hz']) hg 𝔟
section FromBlocksDetCondition
variable {e:ℕ} {T:Matrix (Fin e) (Fin e) K} (hT: ∀ i k, i < k → T i k = 0) {y:Fin e → M.W}
  {U:Submodule K M.W} {i:Fin e}
include hT
/-- 推出arAct M.W T y i-T i i•y i∈U -/
private theorem arU (h: ∀ k < i, y k ∈ U):arAct M.W T y i-T i i • y i ∈ U := by
  rw [arEqSum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine U.sum_mem fun k hk => (lt_or_gt_of_ne (Finset.ne_of_mem_erase hk)).elim (fun hi => U.smul_mem _ (h k hi)) ?_
  exact fun hi => by rw [hT i k hi, zero_smul]; exact U.zero_mem
/-- 改写得arAct M.W T y i∈U -/
private theorem arU2 (h: ∀ k ≤ i, y k ∈ U):arAct M.W T y i ∈ U := by
  rw [← sub_add_cancel (arAct M.W T y i) (T i i • y i)]
  exact U.add_mem (arU hT fun k hk => h k hk.le) (U.smul_mem _ (h i le_rfl))
end FromBlocksDetCondition
/-- 用幂律求symMat的值 -/
private theorem coeff171 {τ:Matrix (Fin 2) (Fin 2) K} (h:τ 0 1 = 0) (e:ℕ) (i k:Fin e) :
    symMat τ e i k = if (k:ℕ) ≤ i then τ 0 0^(k:ℕ)*(rowPoly τ 1^(e-1-k)).coeff (i-k) else 0 := by
  rw [symMat, rowPoly, h, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp
/-- 分类，比较oneLeVal在τ*g和g处 -/
private theorem exNeZeroLog2 {τ:Matrix (Fin 2) (Fin 2) K} (h:τ 0 1 = 0) (hτ:τ.det ≠ 0) (hg:g.det ≠ 0)
    (𝔟:SatF M) (z:M.F) {R:ℕ} (j:Fin (2*R+1)):𝔟.oneLeVal (τ*g) z R j ≤ 𝔟.oneLeVal g z R j := by
  have mono := 𝔟.monotoneGtSm (g := τ*g) (by simp [hτ, hg]) (2*R+1)
  refine sup_le (comapSmIff.2 ?_) le_sup_right
  rw [inf_comm, SatF.suppIdeal, CRL.infLeInfLeftBdEq mono.directed_le]
  refine iSup_le fun e₀ x' hx' => ?_
  obtain ⟨e, he, he₀⟩: ∃ e, 2*R+1 ≤ e ∧ e₀ ≤ e := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨y, hy, rfl⟩ := mono he₀ hx'.2
  have hT: ∀ i k, i < k → symMat τ e i k = 0 := fun i k hi => by
    rw [coeff171 h, ite_eq_right (by omega)]
  have hjj:symMat τ e (j.castLE he) (j.castLE he) ≠ 0 := by
    rw [Matrix.det_fin_two, h, zero_mul, sub_zero, mul_ne_zero_iff] at hτ
    simp [coeff171 h, rowPoly, coeff_zero_eq_eval_zero, hτ]
  have hy': ∀ k:Fin e, ∀ i:Fin (2*R+1), (k:ℕ) = i →
      y k ∈ (mulDiag z (R-i+if i < j then 1 else 0)).analyticAtE := fun k i hk => by
    have := (iffEquiv _ _).1 hx'.1 i
    rw [arEqLE he, step25 z (m := R-i+if i < j then 1 else 0)
      (by simp [apply_ite (Int.cast (R := ℝ))])] at this
    exact (Fin.ext hk:k = i.castLE he) ▸ this
  have suppIdeal:arAct M.W (trunc K (2*R+1) e) (arAct M.W (symMat τ e) y) ∈ (𝔟.suppIdeal g (2*R+1)).1 :=
    le_iSup (fun e => ((𝔟.b e).comap (symMat g e)).map (trunc K (2*R+1) e)) e
      ⟨_, by rwa [SetLike.mem_coe, sysActIff, arAct4, ← matE16], rfl⟩
  rw [sysActIff, iffIffSub3, arAct23, arEqLE he]
  rw [arEqLE he] at suppIdeal
  refine stepIffAdd.2 ⟨_, Submodule.smul_mem _ (symMat τ e (j.castLE he) (j.castLE he))⁻¹ suppIdeal, fun i => ?_, ?_⟩
  · refine Submodule.smul_mem _ _ (arU2 hT fun k hk => ?_)
    have hk':(k:ℕ) ≤ i := hk
    refine hALe (antitone2 z ?_) (hy' k ⟨k, by omega⟩ rfl)
    simp only [Fin.lt_def]
    split_ifs <;> omega
  · beta_reduce
    rw [sub_mem_comm_iff, ← inv_smul_smul₀ hjj (y (j.castLE he)), Pi.smul_apply, ← smul_sub]
    refine Submodule.smul_mem _ _ (arU hT fun k hk => ?_)
    have hk':(k:ℕ) < j := hk
    refine hALe (antitone2 z ?_) (hy' k ⟨k, by omega⟩ rfl)
    simp only [Fin.lt_def]
    split_ifs
    omega
/-- 化简证g'换成g不改变sub12 -/
theorem hgMatEq (hg:g.det ≠ 0) {g':Matrix (Fin 2) (Fin 2) K} (hg':g'.det ≠ 0) {a:K}
    (h:g' 0 = a • g 0) (𝔟:SatF M) (c:TSmul M):𝔟.sub12 g' c = 𝔟.sub12 g c := by
  refine FMS.aEqB4 ?_ (by rw [swapEq hg, swapEq hg'])
  have e:g'*g⁻¹*g = g' := Matrix.nonsing_inv_mul_cancel_right g g' hg.isUnit
  have triA:(g'*g⁻¹) 0 1 = 0 := by
    have one:(g*g⁻¹) 0 1 = 0 := by rw [Matrix.mul_nonsing_inv g hg.isUnit]; simp
    rw [Matrix.mul_apply] at one ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, one, mul_zero]
  rw [← e]
  refine iSup_mono fun j => inf_le_inf_right _ (exNeZeroLog2 triA (fun h₀ => hg' ?_) hg 𝔟 c.z j)
  rw [← e, Matrix.det_mul, h₀, zero_mul]
end BinFm.IntSub
end APF
end
end

/- P.M31160 -/
section
open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SMS SMS.Sub
namespace BinFm.IntSub
variable {K:Type} [Field K] {M:FMS.{0} K}
variable {g:Matrix (Fin 2) (Fin 2) K}
section Hom
variable {N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS)
/-- 由同余性证app与piSp换序 -/
private theorem app25 {J:Type} [Fintype J] (A:J → M.Sub Unit) :
    φ.app J (piSp A) = piSp (M := N) fun j => φ.app Unit (A j) := by
  rw [piSp, piSp, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  exact (φ.appEqInf _ _).trans (congrArg _ (funext fun _ => φ.app_comap _ _))
/-- 将φ.app化为上确界 -/
private theorem appE7 {J:Type} [Fintype J] (A:J → M.Sub Unit) :
    φ.app Unit (⨆ j, A j) = ⨆ j, (φ.app Unit (A j):N.Sub Unit) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.appEqSup _ _
/-- 把sub12化为φ.app -/
theorem appHz (hg:g.det ≠ 0) (𝔟:SatF M) (c:TSmul M)
    (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) (c':TSmul N)
    (hz:c'.z = FMS.mapF φ hφ c.z) (hz':c'.z' = FMS.mapF φ hφ c.z') :
    (𝔟.hom φ).sub12 g c' = φ.app Unit (𝔟.sub12 g c) := by
  have step: ∀ a, c'.z.step a = φ.app Unit (c.z.step a) := fun a => by rw [hz]; rfl
  have step8: ∀ a, c'.z'.step a = φ.app Unit (c.z'.step a) := fun a => by rw [hz']; rfl
  have int:IntStep c'.z c.R :=
    ⟨c'.int.1, by rw [step, c.int.2.1, φ.appEqTop], by rw [step, c.int.2.2, φ.appEqBot]⟩
  rw [← hzEq2 hg _ (c := c') (c' := ⟨c'.z, c'.z', c.R, c'.topA, int⟩) rfl rfl, SatF.sub12, SatF.sub12, appE7]
  simp only [SatF.oneLeVal, step, step8, φ.appE, φ.appE3, φ.app_map, app25, 𝔟.app22 φ hφ]
end Hom
/-- 用mulDiag z a控制mulDiag -/
private theorem hqPosLe {z:M.F} {R:ℕ} (hz:IntStep z R) {q:ℕ} (hq:0 < q) {k a:ℤ}
    (h:q*(a-1) < k):mulDiag ((q:ℝ≥0) • z) k ≤ mulDiag z a := by
  have hq':(0:ℝ) < q := Nat.cast_pos.2 hq
  rw [mulDiag, L2F.stepBd (Nat.cast_ne_zero.2 hq.ne'), hz.1]
  refine antitone2 z (Int.lt_add_one_iff.1 (sub_lt_iff_lt_add.1 (Int.lt_ceil.2 ?_)))
  rw [NNReal.coe_natCast, lt_div_iff₀ hq', mul_comm]
  exact_mod_cast h
/-- 用外延性，将arAct值化为x k -/
private theorem arAct83 {q r e:ℕ} (x:Fin e → M.W) (j:Fin ((e+q-1-r)/q)) (k:Fin e)
    (h:(k:ℕ) = q*j+r):arAct M.W (comapEqVal K q r e) x j = x k := by
  rw [arEqSum, Finset.sum_eq_single k (fun i _ hi => ?_) (by simp), comapEqVal, ite_eq_left h, one_smul]
  rw [comapEqVal, ite_eq_right fun e => hi (Fin.ext (e.trans h.symm)), zero_smul]
/-- 由le_of_eq推得addMem25 -/
private theorem addMem25 (hg:g.det ≠ 0) (𝔟:SatF M) {q:ℕ} (hq:0 < q) {R:ℕ}
    {x:Fin (2*(q*R)+1) → M.W} (hx:x ∈ (GradedFam.pull q (𝔟.suppIdeal g) _).1)
    (f:Fin (2*R+1) → Fin (2*(q*R)+1)) (hf: ∀ i, (f i:ℕ) = q*i) :
    (fun i => x (f i)) ∈ (𝔟.suppIdeal g (2*R+1)).1 := by
  have le:2*R+1 ≤ (2*(q*R)+1+q-1-0)/q := by
    rw [Nat.le_div_iff_mul_le hq]
    exact le_of_eq (by simp only [add_mul, Nat.sub_zero, Nat.add_right_comm _ 1 q, Nat.add_sub_cancel]; ring)
  rw [← 𝔟.truncE hg le]
  refine ⟨_, iInf_le (fun r:Fin q => (𝔟.suppIdeal g _).comap (comapEqVal K q r (2*(q*R)+1))) ⟨0, hq⟩ hx, ?_⟩
  rw [arEqLE le]
  exact funext fun i => arAct83 x _ _ (hf i)
/-- 分类，把数乘化为𝔟.sub12 -/
theorem pullE4 (𝔟:SatF M) (c:TSmul M) (Λ:Frobenius K) (s:OnePoint K) :
    (𝔟.pull Λ).sub12 (toZeroMat s) (c.smul Λ.q) = 𝔟.sub12 (toZeroMat (Λ.up 1 s)) c := by
  have hg: ∀ s:OnePoint K, (toZeroMat s).det ≠ 0 := fun s => by rw [matEqOne2]; exact one_ne_zero
  refine FMS.aEqB4 ?_ (by rw [swapEq (hg _), swapEq (hg _), (𝔟.pull2 Λ).1])
  have hq:(0:ℤ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  have hR:((c.smul Λ.q).R:ℤ) = Λ.q*c.R := Nat.cast_mul _ _
  rw [add133, add133]
  refine iSup_le fun j' => uLeV fun w hw => ?_
  by_cases hj:Λ.q ∣ j'
  · have hf: ∀ i:Fin (2*c.R+1), Λ.q*i < 2*(Λ.q*c.R)+1 := fun i => by
      have := Nat.mul_le_mul_left Λ.q (Nat.lt_succ_iff.1 i.2)
      linarith
    obtain ⟨j, hj⟩ := hj
    have hjR:j < 2*c.R+1 := by
      have:Λ.q*j ≤ Λ.q*(2*c.R) := by
        linarith [Nat.lt_succ_iff.1 (show (j':ℕ) < 2*(Λ.q*c.R)+1 from j'.2)]
      exact Nat.lt_succ_iff.2 (Nat.le_of_mul_le_mul_left this Λ.q_pos)
    obtain rfl:j' = ⟨Λ.q*j, hf ⟨j, hjR⟩⟩ := Fin.ext hj
    obtain ⟨x, hx, hx', h⟩ := stepIffAdd.1 hw.1
    rw [𝔟.pullEqFam] at hx
    refine hALe (le_iSup (fun j:Fin (2*c.R+1) =>
      𝔟.oneLeVal (toZeroMat (Λ.up 1 s)) c.z c.R j ⊓ mulDiag c.z' (-(c.R-j))) ⟨j, hjR⟩) (iffIffAddIff.2 ⟨stepIffAdd.2
        ⟨_, addMem25 (hg _) 𝔟 Λ.q_pos hx (fun i => ⟨_, hf i⟩) fun _ => rfl, fun i => ?_, ?_⟩, ?_⟩)
    · refine hALe (hqPosLe c.int Λ.q_pos ?_) (hx' ⟨_, hf i⟩)
      simp only [hR, Fin.lt_def, Nat.mul_lt_mul_left Λ.q_pos, Nat.cast_mul]
      split_ifs <;> linarith
    · refine hALe (hqPosLe c.int Λ.q_pos ?_) h
      simp only [hR, Nat.cast_mul]
      linarith
    · refine hALe (hqPosLe c.isIntIff Λ.q_pos ?_) hw.2
      simp only [hR, Nat.cast_mul]
      linarith
  · have h₀:(Λ.q:ℤ)*(j'/Λ.q:ℕ)+(j' % Λ.q:ℕ) = j' := by exact_mod_cast Nat.div_add_mod j' Λ.q
    have h₁:(0:ℤ) < (j' % Λ.q:ℕ) := Nat.cast_pos.2 (Nat.emod_pos_of_not_dvd hj)
    have h₂:((j' % Λ.q:ℕ):ℤ) < Λ.q := Nat.cast_lt.2 (Nat.mod_lt _ Λ.q_pos)
    rw [valEqZero134 (c := c) (m := c.R-(j'/Λ.q:ℕ)-1)
      (hALe (hqPosLe c.int Λ.q_pos (by linarith)) (hALe (expLeRange _ _ _ j') hw.1))
      (hALe (hqPosLe c.isIntIff Λ.q_pos (by linarith)) hw.2)]
    exact Submodule.zero_mem _
end BinFm.IntSub
end APF
end
end

/- P.M90576 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 要求S=(S⊓A)⊔(S⊓B) -/
def LowAct (A B S:M.Sub Unit):Prop := S = (S ⊓ A) ⊔ (S ⊓ B)
namespace SatF
variable {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (𝔟:SatF M) (c:TSmul M)
include hg
/-- 将rank值化为𝔟.rank -/
theorem swapEq:FMS.rank (𝔟.sub12 g c) = 𝔟.rank := IntSub.swapEq hg 𝔟 c
omit hg in
/-- 推出𝔟.sub12 g c≤lim3.sub12 g c -/
theorem iSupInfLeInfRightLe {𝔟 lim3:SatF M} (h:𝔟 ≤ lim3):𝔟.sub12 g c ≤ lim3.sub12 g c := IntSub.iSupInfLeInfRightLe h g c
/-- 把sub12化为c.sub27 -/
theorem const5 (S:M.Sub Unit):(const S).sub12 g c = c.sub27 Unit S := IntSub.const5 hg c S
omit hg in
/-- 核验点与超平面中的z -/
theorem sMonBd:L2F.PairingsAt c.z c.z' (𝔟.sub12 g c) := IntSub.sMonBd 𝔟 g c
omit hg in
/-- 将并写作𝔟.oneLeVal值 -/
theorem step29 (j:ℕ) (hj:j ≤ 2*c.R) :
    (𝔟.sub12 g c ⊓ c.z.step (c.R-j)) ⊔ c.z.step (c.R-j+1) = 𝔟.oneLeVal g c.z c.R j := by
  rw [IntSub.step25 c.z (m := c.R-j) (by simp), IntSub.step25 c.z (m := c.R-j+1) (by simp)]
  exact IntSub.step29 𝔟 g c ⟨j, Nat.lt_succ_of_le hj⟩
/-- 推出𝔟.sub12 g' c'=𝔟.sub12 g c -/
theorem sMonIsomorphicEq {g':Matrix (Fin 2) (Fin 2) K} (hg':g'.det ≠ 0) {a:K} (h:g' 0 = a • g 0) (c':TSmul M)
    (m:ℤ) (hz:c'.z = c.z.shift m) (hz':c'.z' = c.z'.shift (-m)):𝔟.sub12 g' c' = 𝔟.sub12 g c :=
  (IntSub.hzSwapEq hz hz' hg' 𝔟).trans (IntSub.hgMatEq hg hg' h 𝔟 c)
omit hg in
/-- 将sub12写作𝔟.sub12值 -/
theorem algMap29 (γ:GL (Fin 2) K):(𝔟.algMap7 γ).sub12 (g*γ) c = 𝔟.sub12 g c := by
  simp only [sub12, oneLeVal, algMap41]
/-- 把sub12化为φ.app -/
theorem appHz {N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS)
    (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) (c':TSmul N)
    (hz:c'.z = FMS.mapF φ hφ c.z) (hz':c'.z' = FMS.mapF φ hφ c.z') :
    (𝔟.hom φ).sub12 g c' = φ.app Unit (𝔟.sub12 g c) := IntSub.appHz φ hg 𝔟 c hφ c' hz hz'
omit hg in
/-- 把数乘化为𝔟.sub12 -/
theorem pullE4 (Λ:Frobenius K) (s:OnePoint K) :
    (𝔟.pull Λ).sub12 (toZeroMat s) (c.smul Λ.q) = 𝔟.sub12 (toZeroMat (Λ.up 1 s)) c := IntSub.pullE4 𝔟 c Λ s
/-- 用cPair控制差 -/
theorem subLeMat2 (y:M.F) :
    𝔟.intSubr g y-𝔟.intSubr g c.z ≤ cPair (L2F.ofLatEl (𝔟.sub12 g c)) (APF.RMA.box (c.valPolyLe.mapF y) c.z') := IntSub.subLeMat2 hg 𝔟 c y
/-- 用4*FMS.rank B控制RLat.rkDist -/
theorem stepLeMul (c':TSmul M) {A B:M.Sub Unit} (hAB:IsCompl A B)
    (hs: ∀ a, LowAct A B (c.z.step a) ∧ LowAct A B (c.z'.step a) ∧ LowAct A B (c'.z.step a) ∧
      LowAct A B (c'.z'.step a))
    (he: ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    RLat.rkDist (𝔟.sub12 g c) (𝔟.sub12 g c') ≤ 4*FMS.rank B :=
  IntSub.stepLeMul hg 𝔟 c c' hAB (fun a => by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, LowAct] using hs a) he
end SatF
/-- 验证点与超平面的IsL2Fil -/
theorem SaturatedFil.stepGt18 (b:SaturatedFil M) {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (c:TSmul M) :
    IsL2Fil fun a => (b.step a).sub12 g c :=
  b.stepGt (·.sub12 g c) (fun _ _ h => SatF.iSupInfLeInfRightLe c h) ((SatF.const5 hg c _).trans (c.top13 _))
    ((SatF.const5 hg c _).trans (c.bot8 _))
/-- 用toL2F定义sub12 -/
def SaturatedFil.sub12 (b:SaturatedFil M) (g:Matrix (Fin 2) (Fin 2) K) (hg:g.det ≠ 0) (c:TSmul M):M.F :=
  (b.stepGt18 hg c).toL2F
end BinFm
end APF
end
end

/- P.M88264 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SMS SMS.Sub
namespace BinFm.OneHz
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 改写证行列式非零 -/
theorem matNeZero3 (s:OnePoint K):(toZeroMat s).det ≠ 0 := by rw [matEqOne2]; exact one_ne_zero
/-- 按定义，把z化为数乘 -/
theorem smul3 (c:TSmul M) (n:ℕ):(c.smul n).z = (n:ℝ≥0) • c.z := rfl
/-- 按定义，把z'化为数乘 -/
theorem smul2 (c:TSmul M) (n:ℕ):(c.smul n).z' = (n:ℝ≥0) • c.z' := rfl
/-- 逐点，把数乘化为平移 -/
theorem natAbs9 {n:ℕ} (hn:n ≠ 0) (x:M.F) (a:ℝ) :
    (n:ℝ≥0) • x.shift a = ((n:ℝ≥0) • x).shift (n*a) := by
  have hn':(n:ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hn'':(n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  apply APF.L2F.ext; funext b
  rw [L2F.stepBd hn', L2F.natAbsEqStep, L2F.natAbsEqStep, L2F.stepBd hn', NNReal.coe_natCast, sub_div,
    mul_div_cancel_left₀ a hn'']
variable {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (𝔟:SatF M) {c c':TSmul M}
include hg
/-- 化简证c'换成c不改变sub12 -/
theorem oneHzEq (hz:c'.z = c.z) (hz':c'.z' = c.z'):𝔟.sub12 g c' = 𝔟.sub12 g c :=
  𝔟.sMonIsomorphicEq hg c hg (one_smul K _).symm c' 0 (by simpa using hz) (by simpa using hz')
omit hg in
/-- 逐点，将sub12写作𝔟.sub12值 -/
theorem algMap29 [DecidableEq K] (γ:GL (Fin 2) K) (s:OnePoint K) (c:TSmul M) :
    (𝔟.algMap7 γ).sub12 (toZeroMat s) c = 𝔟.sub12 (toZeroMat (γ • s)) c := by
  have det:(toZeroMat (γ • s)*(γ:Matrix (Fin 2) (Fin 2) K)).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (matNeZero3 _) γ.det_ne_zero
  obtain ⟨u, -, hu⟩ := depIdEq γ s
  have zero := (matIff5 (γ • s) (γ • s)).2 rfl
  have valBd4:(toZeroMat (γ • s)*(γ:Matrix (Fin 2) (Fin 2) K)) 0 0*(homCoords s).1 +
      (toZeroMat (γ • s)*(γ:Matrix (Fin 2) (Fin 2) K)) 0 1*(homCoords s).2 = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have h₁ := congrArg Prod.fst hu
    have h₂ := congrArg Prod.snd hu
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
    linear_combination toZeroMat (γ • s) 0 0*h₁+toZeroMat (γ • s) 0 1*h₂+u*zero
  obtain ⟨a, ha⟩: ∃ a:K, (toZeroMat (γ • s)*(γ:Matrix (Fin 2) (Fin 2) K)) 0 = a • toZeroMat s 0 := by
    generalize toZeroMat (γ • s)*(γ:Matrix (Fin 2) (Fin 2) K) = t at valBd4
    cases s with
    | infty => exact ⟨t 0 1, funext (Fin.forall_fin_two.2 ⟨by simpa [homCoords, toZeroMat] using valBd4, by simp [toZeroMat]⟩)⟩
    | coe b =>
      refine ⟨t 0 0, funext (Fin.forall_fin_two.2 ⟨by simp [toZeroMat], ?_⟩)⟩
      simpa [homCoords, toZeroMat] using eq_neg_of_add_eq_zero_right valBd4
  rw [← 𝔟.algMap29 c γ]
  exact ((𝔟.algMap7 γ).sMonIsomorphicEq (matNeZero3 s) c det ha c 0 (by simp) (by simp)).symm
end BinFm.OneHz
end APF
end
end

/- P.M16939 -/
section
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.IdemStab
open BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 要求SubAntiFlag含anti及stepBd2 -/
structure SubAntiFlag (G:SASupp2 M) (P:ℤ → M.Sub Unit) (u w:M.toSMS.saEnd):Prop where
  anti:Antitone P
  stepBd2: ∀ (n:ℕ) j, (P j).sub3 (G.instMulIdCard (stab2 K (-1) 0 n)) ≤ P (j-n)
  flag: ∀ i, (G.oneLeRk i).sub3 u = P i
  mul_inv:u*w = 1
  inv_mul:w*u = 1
  up: ∀ a b, b < a → G.π a*u*G.π b = 0
  hMulEqZero_7: ∀ a b, b < a → G.π a*w*G.π b = 0
  diag: ∀ a, G.π a*u*G.π a = G.π a
/-- 用有限和定义homV -/
def homV (G:SASupp2 M) (u:M.toSMS.saEnd) (n:ℕ):M.toSMS.saEnd :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G.instMulIdCard (stab2 K (-1) 0 p.1)*u*G.instMulIdCard (stab2 K 1 0 p.2)
variable {G:SASupp2 M} {P:ℤ → M.Sub Unit} {u w:M.toSMS.saEnd}
/-- 把积化为数乘 -/
theorem mul624 (n:ℕ) (a b:ℤ) :
    G.π a*homV G u n*G.π b = ((Ring.choose (b-a) n:ℤ):K) • (G.π a*u*G.π b) := by
  rw [homV, Finset.mul_sum, Finset.sum_mul, sub_eq_neg_add, Ring.add_choose_eq n (Commute.all _ _)]
  simp only [mul164, stab2, Int.cast_sum, Int.cast_mul, Finset.sum_smul, neg_mul, one_mul, add_zero]
namespace SubAntiFlag
variable (h:SubAntiFlag G P u w)
include h
/-- 分情形证整数运算证积为零 -/
theorem mulEqZero34 (n:ℕ) {a b:ℤ} (hab:b-n < a):G.π a*homV G u n*G.π b = 0 := by
  rw [mul624]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hb)
    rw [hm, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp
/-- 用G.oneLeRk控制sub3 -/
theorem mulLeSub (n:ℕ) (j:ℤ):(G.oneLeRk j).sub3 (w*homV G u n) ≤ G.oneLeRk (j-n) := by
  have le:(G.oneLeRk j).sub3 (homV G u n) ≤ P (j-n) := SMS.Sub.sumLeB fun p hp => by
    rw [SMS.Sub.mul15, SMS.Sub.mul15]
    refine (SMS.Sub.monotoneLLe _ ((SMS.Sub.monotoneLLe _ (stab8 G _ j)).trans (h.flag j).le)).trans ?_
    exact (h.stepBd2 p.1 j).trans (h.anti
      (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega))
  rw [SMS.Sub.mul15]
  refine (SMS.Sub.monotoneLLe w le).trans ?_
  rw [← h.flag, ← SMS.Sub.mul15, h.inv_mul, SMS.Sub.aId4]
/-- 分情形证积为零 -/
theorem mulEqZero47 (n:ℕ) {a b:ℤ} (hab:a ≠ b-n):G.π a*(w*homV G u n*G.π b) = 0 := by
  rcases lt_or_gt_of_ne hab with hab | hab
  · refine mulEqZero14 G ?_ hab
    rw [mul48]
    exact (SMS.Sub.monotoneLLe _ (G.leSupLeLe le_rfl)).trans (h.mulLeSub n b)
  · rw [mul_assoc, ← mul_assoc]
    refine mulEqZero7 G fun d => ?_
    rcases lt_or_ge d a with hd | hd
    · rw [h.hMulEqZero_7 a d hd, zero_mul]
    · rw [mul_assoc, ← mul_assoc (G.π d), h.mulEqZero34 n (hab.trans_le hd), mul_zero]
/-- 把积化为数乘 -/
theorem mulEqSupp3 (n:ℕ) (a b:ℤ):G.π a*u*G.π (b-n)*u*G.π b =
    ((Ring.choose (b-a) n:ℤ):K) • (G.π a*u*G.π b) := by
  have evalId31L: ∀ c, G.π c*homV G u n*G.π b = G.π c*u*G.π (b-n)*(w*homV G u n*G.π b) := fun c => by
    rw [← mul167 G (b-n) fun d hd => by rw [mul_assoc, h.mulEqZero47 n hd, mul_zero]]
    calc G.π c*homV G u n*G.π b = G.π c*(u*w)*homV G u n*G.π b := by rw [h.mul_inv, mul_one]
      _ = _ := by noncomm_ring
  have lead := evalId31L (b-n)
  rw [h.diag, mul624, sub_sub_cancel, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Int.cast_one,
    one_smul] at lead
  rw [← mul624, evalId31L, mul_assoc _ (G.π (b-n)) (w*_*_), ← lead]
  noncomm_ring
/-- 选取f实现G.π a*f*G.π b等式 -/
theorem genEqMap (α:K): ∃ f:M.toSMS.saEnd,
    ∀ a b, G.π a*f*G.π b = α^(b-a).toNat • (G.π a*u*G.π b) := by
  rcases eq_or_ne α 0 with rfl | hα
  · refine ⟨1, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [mul_one, G.suppE a b hab.ne, zero_pow (by omega), zero_smul]
    · simp [h.diag, G.idem]
    · rw [mul_one, G.suppE a b hab.ne', h.up a b hab, smul_zero]
  · refine ⟨G.instMulIdCard (fun i => α^(-i))*u*G.instMulIdCard fun i => α^i, fun a b => ?_⟩
    rw [mul164]
    rcases lt_or_ge b a with hb | hb
    · rw [h.up a b hb, smul_zero, smul_zero]
    · rw [← zpow_add₀ hα, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hb), neg_add_eq_sub]
/-- 反证得f (α+β)=f α*f β -/
theorem addEqMul14 {f:K → M.toSMS.saEnd}
    (hf: ∀ α a b, G.π a*f α*G.π b = α^(b-a).toNat • (G.π a*u*G.π b)) (α β:K) :
    f (α+β) = f α*f β := by
  refine fEqG3 G fun a b => ?_
  have term: ∀ c, G.π a*f α*G.π c*(f β*G.π b) =
      (α^(c-a).toNat*β^(b-c).toNat) • (G.π a*u*G.π c*u*G.π b) := fun c => by
    calc _ = G.π a*f α*G.π c*(G.π c*f β*G.π b) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
      _ = _ := by
          rw [hf, hf, smul_mul_smul_comm, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
  have out: ∀ c, c < a ∨ b < c → G.π a*f α*G.π c*(f β*G.π b) = 0 := fun c hc => by
    rw [term]
    rcases hc with hc | hc
    · rw [h.up a c hc, zero_mul, zero_mul, smul_zero]
    · rw [mul_assoc, mul_assoc, ← mul_assoc (G.π c), h.up c b hc, mul_zero, smul_zero]
  rw [hf, ← mul_assoc, mul_assoc _ (f β)]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero, mulEqZero7 G fun c => out c (by omega)]
  obtain ⟨m, rfl⟩: ∃ m:ℕ, b = a+m := ⟨(b-a).toNat, by omega⟩
  rw [mulEqSupp G ((Finset.range (m+1)).image fun l:ℕ => a+l) fun c hc => out c ?_,
    Finset.sum_image fun l _ l' _ e => by simpa using e, add_sub_cancel_left, Int.toNat_natCast, add_pow,
    Finset.sum_smul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hl)
    have := h.mulEqSupp3 n a (a+(l+n:ℕ))
    rw [show a+(l+n:ℕ)-n = a+l by omega, add_sub_cancel_left, Ring.choose_natCast] at this
    rw [term, this, smul_smul, add_sub_cancel_left, show a+(l+n:ℕ)-(a+l) = n by omega, Int.toNat_natCast,
      Int.toNat_natCast, Nat.add_sub_cancel_left, Int.cast_natCast, Nat.choose_symm_add]
  · by_contra hc'
    exact hc (Finset.mem_image.2 ⟨(c-a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
end SubAntiFlag
/-- 要求SubFlag含zero及deg -/
structure SubFlag (G:SASupp2 M) (P:ℤ → M.Sub Unit) (U:ℕ → M.toSMS.saEnd) (u:K → M.toSMS.saEnd):Prop where
  zero:U 0 = 1
  deg: ∀ i (l:ℕ), G.π i*U l = U l*G.π (i+l)
  low: ∀ α i (l:ℕ), G.π i*u α*G.π (i+l) = α^l • (U l*G.π (i+l))
  up: ∀ α i j, j < i → G.π i*u α*G.π j = 0
  add: ∀ α β, u (α+β) = u α*u β
  flag: ∀ i, (G.oneLeRk i).sub3 (u 1) = P i
  adjLeSm: ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, LowAct (P i) (G.valStrictBd2 i) T) → ∀ l, Stab (U l) T
/-- 选取U使SubFlag G P U u -/
theorem appBd (G:SASupp2 M) {P:ℤ → M.Sub Unit} (anti:Antitone P) (c: ∀ i, IsCompl (P i) (G.valStrictBd2 i))
    (k: ∀ (n:ℕ) j, (P j).sub3 (G.instMulIdCard (stab2 K (-1) 0 n)) ≤ P (j-n)): ∃ U u, SubFlag G P U u := by
  obtain ⟨G', ge, lt⟩ := algCard G anti c
  obtain ⟨u, hu⟩ := G.exSpanUniv G'.π
  obtain ⟨w, hw⟩ := G'.exSpanUniv G.π
  have h:SubAntiFlag G P u w := ⟨anti, k, fun i => (mulSupCongrEq lt hu i).trans (ge i),
    mulEqOne43 (fun i => (lt i).symm) hw hu, mulEqOne43 lt hu hw, fun _ _ => mulEqZero20 lt hu,
    fun _ _ => mulEqZero16 lt hw, mul269 lt hu⟩
  choose f hf using h.genEqMap
  choose U hU using fun l:ℕ => G.exSpanUniv fun j => G.π (j-l)*u
  refine ⟨U, f, G.fEqG fun j => ?_, fun i l => G.fEqG fun j => ?_, fun α i l => ?_, fun α i j hij => ?_,
    h.addEqMul14 hf, fun i => ?_, fun T hT hP l => G.stab6 fun i j => ?_⟩
  · rw [hU, Nat.cast_zero, sub_zero, h.diag, one_mul]
  · rw [mul_assoc, mul_assoc, hU, ← mul_assoc, ← mul_assoc]
    rcases eq_or_ne (i+l) j with rfl | hj
    · rw [G.idem (i+l), hU, add_sub_cancel_right, G.idem]
    · rw [G.suppE _ _ hj, G.suppE i _ (by omega), zero_mul, zero_mul, mul_zero]
  · rw [hf, hU, add_sub_cancel_left, add_sub_cancel_right, Int.toNat_natCast]
  · rw [hf, h.up i j hij, smul_zero]
  · rw [← h.flag, fEqG3 G (f := f 1) (g := u) fun a b => by rw [hf, one_pow, one_smul]]
  · have hT' := (G'.stabIff2 T).2 fun i => by rw [ge, lt]; exact hP i
    rw [mul_assoc, hU, mul_assoc, hu]
    exact (hT i).mul ((hT _).mul ((hT' j).mul (hT j)))
end APF.ResGeo.IdemStab
end
end

/- P.M74278 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 BinFm Matrix
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K}
omit [Infinite K] in
/-- 选取S满足S.DerMid -/
theorem exStab (G:SASupp2 M) (P:ℤ → M.Sub Unit) (anti:Antitone P) (c₁: ∀ i, IsCompl (P i) (G.valStrictBd2 i))
    (c₂: ∀ i, IsCompl (P i) (G.oneLeRk (-i)))
    (k₁: ∀ (n:ℕ) j, (P j).sub3 (G.instMulIdCard (stab2 K (-1) 0 n)) ≤ P (j-n))
    (k₂: ∀ (n:ℕ) j, (P j).sub3 (G.instMulIdCard (stab2 K 1 1 n)) ≤ P (j-n)) :
    ∃ S:SAZeroStab M, S.toSASupp2 = G ∧ (∀ i, (G.oneLeRk i).sub3 (S.u 1) = P i) ∧
      ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, LowAct (P i) (G.valStrictBd2 i) T) → (∀ i, LowAct (P i) (G.oneLeRk (-i)) T) →
        S.DerMid T := by
  obtain ⟨U, u, hu⟩ := IdemStab.appBd G anti c₁ k₁
  obtain ⟨V, v, hvAux⟩ := IdemStab.appBd G.evalEqZero8 anti (fun i => IdemStab.leSupEq2 G i ▸ c₂ i) fun n j => by
    have:(fun i => stab2 K (-1) 0 n (-i-1)) = stab2 K 1 1 n := funext fun i => by
      simp only [stab2]
      congr 2
      ring
    rw [IdemStab.subE64, this]
    exact k₂ n j
  have top: ∀ i (l:ℕ), G.evalEqZero8.π (-(i+l)-1+l) = G.π i := fun i l => congrArg G.π (by ring)
  refine ⟨⟨G, U, V, u, v, hu.zero, hvAux.zero, hu.deg, fun i l => ?_, hu.low, hu.up, fun β i l => ?_, fun β i j hij => ?_,
    hu.add, hvAux.add, fun i => ?_⟩, rfl, hu.flag, fun T hT h₁ h₂ => ⟨hT, fun l => ⟨hu.adjLeSm T hT h₁ l, ?_⟩⟩⟩
  · simpa only [top, IdemStab.sub104] using hvAux.deg (-(i+l)-1) l
  · simpa only [top, IdemStab.sub104] using hvAux.low β (-(i+l)-1) l
  · simpa only [IdemStab.sub104] using hvAux.up β (-i-1) (-j-1) (by omega)
  · rw [hu.flag, ← G.leSupEq, hvAux.flag]
  · exact hvAux.adjLeSm T (fun i => hT _) (fun i => IdemStab.leSupEq2 G i ▸ h₂ i) l
end APF.ResGeo
end
end

/- P.M55302 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.OpensIsOpen
open RMA BinFm
variable {K:Type} [Field K] {M:FMS.{0} K} {I:Type} [Fintype I]
/-- 用逆像定义analyticAtE -/
def analyticAtE (S:M.Sub Unit):Submodule K M.W := S.1.comap (LinearMap.pi fun _ => LinearMap.id)
/-- 用Unit刻画w∈analyticAtE S -/
theorem iffIffSub4 {S:M.Sub Unit} {w:M.W}:w ∈ analyticAtE S ↔ (fun _:Unit => w) ∈ S.1 := Iff.rfl
/-- 子模系中有S≤T -/
theorem uLeV {S T:M.Sub Unit} (h: ∀ w ∈ analyticAtE S, w ∈ analyticAtE T):S ≤ T := fun x hx => h (x ()) hx
/-- 推出w∈analyticAtE T -/
theorem hALe {S T:M.Sub Unit} (h:S ≤ T) {w:M.W} (hw:w ∈ analyticAtE S):w ∈ analyticAtE T := h hw
/-- w属于analyticAtE -/
theorem wMemSub (w:M.W):w ∈ analyticAtE (⊤ : M.Sub Unit) := trivial
/-- 逐点证属于analyticAtE的判据 -/
theorem subIff11 {w:M.W}:w ∈ analyticAtE (⊥ : M.Sub Unit) ↔ w = 0 :=
  ⟨fun h => congrFun (SMS.Sub.subIff3.1 h) (), fun h => SMS.Sub.subIff3.2 (funext fun _ => h)⟩
/-- 按定义证w的等价判据 -/
theorem iffIffAddIff {S T:M.Sub Unit} {w:M.W}:w ∈ analyticAtE (S ⊓ T) ↔ w ∈ analyticAtE S ∧ w ∈ analyticAtE T := Iff.rfl
/-- 逐点证属于analyticAtE的判据 -/
theorem addIff6 {S T:M.Sub Unit} {w:M.W}:w ∈ analyticAtE (S ⊔ T) ↔ ∃ u ∈ analyticAtE S, ∃ v ∈ analyticAtE T, u+v = w := by
  refine ⟨fun h => ?_, fun ⟨u, hu, v, hvAux, e⟩ => SMS.Sub.addIff3.2 ⟨_, hu, _, hvAux, funext fun _ => e⟩⟩
  obtain ⟨u, hu, v, hvAux, e⟩ := SMS.Sub.addIff3.1 h
  exact ⟨u (), hu, v (), hvAux, congrFun e ()⟩
/-- 改写得analyticAtE (s.sup A)≤T -/
theorem supLeT {J:Type} {s:Finset J} {A:J → M.Sub Unit} {T:Submodule K M.W}
    (h: ∀ j ∈ s, analyticAtE (A j) ≤ T):analyticAtE (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S => analyticAtE S ≤ T) (fun w hw => ?_) (fun S hS S' hS' w hw => ?_) h
  · rw [subIff11.1 hw]; exact T.zero_mem
  · obtain ⟨u, hu, v, hvAux, rfl⟩ := addIff6.1 hw
    exact T.add_mem (hS hu) (hS' hvAux)
/-- 用外延性，将piSp值化为S -/
theorem uId (S:M.Sub Unit):piSp (fun _:Unit => S) = S :=
  SMS.Sub.ext fun x => (iffEquiv _ x).trans ⟨fun h => h (), fun h _ => h⟩
/-- 逐点证属于analyticAtE的判据 -/
theorem smsIff5 {u:M.toSMS.saEnd} (hu:u*u = u) {w:M.W} :
    w ∈ analyticAtE (SMS.Sub.sub3 u ⊤) ↔ u.1 w = w := by
  have idem: ∀ w, u.1 (u.1 w) = u.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hu) w
  refine ⟨?_, fun h => ⟨fun _ => w, trivial, funext fun _ => h⟩⟩
  rintro ⟨x, -, e⟩
  rw [← show u.1 (x ()) = w from congrFun e (), idem]
/-- SASupp3含pr及idem -/
structure SASupp3 (M:FMS.{0} K) (I:Type) [Fintype I] where
  pr:I → M.toSMS.saEnd
  idem: ∀ k, pr k*pr k = pr k
  suppE: ∀ k l, k ≠ l → pr k*pr l = 0
  sum: ∑ k, pr k = 1
namespace SASupp3
variable (F:SASupp3 M I) {A B:Set I} {w:M.W}
open Classical in
/-- 用有限和定义P -/
def P (A:Set I):M.toSMS.saEnd := ∑ k, if k ∈ A then F.pr k else 0
/-- 取p为(F.P A).1 -/
def p (A:Set I):M.W →ₗ[K] M.W := (F.P A).1
/-- 由SMS.Sub.sub3构造E -/
def E (A:Set I):M.Sub Unit := SMS.Sub.sub3 (F.P A) ⊤
/-- 逐项得F.P A*F.P B=F.P (A ∩ B) -/
theorem mulEqInter2 (A B:Set I):F.P A*F.P B = F.P (A ∩ B) := by
  classical
  simp only [P, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun l _ hl => by split_ifs <;> simp [F.suppE k l hl.symm]) (by simp)]
  by_cases hA:k ∈ A <;> by_cases hB:k ∈ B <;> simp [hA, hB, F.idem]
/-- 化简得F.P Set.univ=1 -/
theorem univEqOne5:F.P Set.univ = 1 := by simp [P, F.sum]
/-- 化简得F.P ∅=0 -/
theorem emptyEqZero5:F.P ∅ = 0 := by simp [P]
/-- 逐项，将和写作F.P值 -/
theorem add488 (A B:Set I):F.P (A ∩ B)+F.P (A ∩ Bᶜ) = F.P A := by
  simp only [P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hA:k ∈ A <;> by_cases hB:k ∈ B <;> simp [hA, hB]
/-- 逐项，把和式化为F.P -/
theorem sumEqInter {J:Type} (h:I → J) (s:Finset J) (A:Set I) :
    ∑ m ∈ s, F.P (A ∩ {k | h k = m}) = F.P (A ∩ {k | h k ∈ s}) := by
  classical
  simp only [P]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hA:k ∈ A <;> simp [hA]
/-- 推出F.p A (F.p B w)=F.p (A ∩ B) w -/
theorem interE (A B:Set I) (w:M.W):F.p A (F.p B w) = F.p (A ∩ B) w :=
  LinearMap.congr_fun (congrArg Subtype.val (F.mulEqInter2 A B)) w
/-- 改写得F.p Set.univ w=w -/
theorem univEqW (w:M.W):F.p Set.univ w = w := by rw [p, univEqOne5]; rfl
/-- 改写得F.p ∅ w=0 -/
theorem emptyEqZero3 (w:M.W):F.p ∅ w = 0 := by rw [p, emptyEqZero5]; rfl
/-- 将和写作F.p值 -/
theorem add164 (A B:Set I) (w:M.W):F.p (A ∩ B) w+F.p (A ∩ Bᶜ) w = F.p A w :=
  LinearMap.congr_fun (congrArg Subtype.val (F.add488 A B)) w
/-- 将绝对值和化为F.p A w -/
theorem univE11 {J:Type} [DecidableEq J] (h:I → J) (A:Set I) (w:M.W) :
    ∑ m ∈ Finset.univ.image h, F.p (A ∩ {k | h k = m}) w = F.p A w := by
  have := LinearMap.congr_fun (congrArg Subtype.val (F.sumEqInter h (Finset.univ.image h) A)) w
  simpa [p] using this
/-- 改写证属于analyticAtE的判据 -/
theorem stepIff:w ∈ analyticAtE (F.E A) ↔ F.p A w = w := smsIff5 (by rw [mulEqInter2, Set.inter_self])
/-- 推出F.p A w∈analyticAtE (F.E A) -/
theorem zModMem (A:Set I) (w:M.W):F.p A w ∈ analyticAtE (F.E A) := by rw [stepIff, interE, Set.inter_self]
variable {F}
/-- 用外延性得F.p B w=F.p B' w -/
theorem stepIffInterEq (hw:w ∈ analyticAtE (F.E A)) {B B':Set I} (h: ∀ k ∈ A, k ∈ B ↔ k ∈ B'):F.p B w = F.p B' w := by
  rw [← F.stepIff.1 hw, interE, interE]
  congr 2
  ext k
  exact and_congr_left (h k)
/-- 子模系中有F.p B w=0 -/
theorem valEqZero53 (hw:w ∈ analyticAtE (F.E A)) (h: ∀ k ∈ A, k ∉ B):F.p B w = 0 :=
  (stepIffInterEq hw fun k hk => iff_of_false (h k hk) (Set.notMem_empty k)).trans (F.emptyEqZero3 w)
/-- 子模系中有F.p B w=w -/
theorem wE16 (hw:w ∈ analyticAtE (F.E A)) (h: ∀ k ∈ A, k ∈ B):F.p B w = w :=
  (stepIffInterEq hw fun k hk => iff_of_true (h k hk) hk).trans (F.stepIff.1 hw)
/-- 比较E在A和B处 -/
theorem stepIffWLe (h:A ⊆ B):F.E A ≤ F.E B := uLeV fun _ hw => F.stepIff.2 (wE16 hw h)
/-- 推出F.p B w∈analyticAtE (F.E C) -/
theorem stepIffInterMem (hw:w ∈ analyticAtE (F.E A)) {B C:Set I} (h: ∀ k ∈ A, k ∈ B → k ∈ C):F.p B w ∈ analyticAtE (F.E C) := by
  rw [← F.stepIff.1 hw, interE]
  exact hALe (stepIffWLe (A := B ∩ A) fun _ hl => h _ hl.2 hl.1) (F.zModMem _ w)
/-- 改写得w∈analyticAtE (F.E C) -/
theorem wMem4 (hw:w ∈ analyticAtE (F.E A)) (h0:F.p B w = 0) {C:Set I} (h: ∀ k ∈ A, k ∉ B → k ∈ C) :
    w ∈ analyticAtE (F.E C) := by
  have e := F.add164 Set.univ B w
  rw [Set.univ_inter, Set.univ_inter, h0, zero_add, univEqW] at e
  exact e ▸ stepIffInterMem hw h
variable (F)
/-- 推出F.E Set.univ=⊤ -/
theorem univEqTop2:F.E Set.univ = ⊤ := top_unique (uLeV fun w _ => F.stepIff.2 (F.univEqW w))
/-- 子模系中有F.E ∅=⊥ -/
theorem emptyEqBot3:F.E ∅ = ⊥ := bot_unique (uLeV fun w hw => subIff11.2 ((F.stepIff.1 hw).symm.trans (F.emptyEqZero3 w)))
/-- 改写得F.E (A ∩ B)=F.E A⊓F.E B -/
theorem inter2 (A B:Set I):F.E (A ∩ B) = F.E A ⊓ F.E B :=
  le_antisymm (le_inf (stepIffWLe Set.inter_subset_left) (stepIffWLe Set.inter_subset_right))
    (uLeV fun w hw => by rw [stepIff, ← interE, F.stepIff.1 hw.2, F.stepIff.1 hw.1])
/-- 改写得F.E (A ∪ B)=F.E A⊔F.E B -/
theorem union12 (A B:Set I):F.E (A ∪ B) = F.E A ⊔ F.E B := by
  refine le_antisymm (uLeV fun w hw => ?_)
    (sup_le (stepIffWLe Set.subset_union_left) (stepIffWLe Set.subset_union_right))
  refine addIff6.2 ⟨_, stepIffInterMem hw (B := Set.univ ∩ A) fun k _ h => h.2,
    _, stepIffInterMem hw (B := Set.univ ∩ Aᶜ) fun k hk h => hk.resolve_left h.2, ?_⟩
  rw [add164, univEqW]
/-- 改写得F.E A=⊤ -/
theorem top20 (h: ∀ k, k ∈ A):F.E A = ⊤ := by rw [Set.eq_univ_of_forall h, univEqTop2]
/-- 改写得F.E A=⊥ -/
theorem bot26 (h: ∀ k, k ∉ A):F.E A = ⊥ := by rw [Set.eq_empty_of_forall_notMem h, emptyEqBot3]
/-- 改写得IsCompl (F.E A) (F.E Aᶜ) -/
theorem isComplA (A:Set I):IsCompl (F.E A) (F.E Aᶜ) :=
  ⟨disjoint_iff.2 (by rw [← inter2, Set.inter_compl_self, emptyEqBot3]),
    codisjoint_iff.2 (by rw [← union12, Set.union_compl_self, univEqTop2])⟩
/-- 改写验证LowAct -/
theorem interUnion (A B:Set I):LowAct (F.E A) (F.E Aᶜ) (F.E B) := by
  rw [LowAct, ← inter2, ← inter2, ← union12, Set.inter_union_compl]
/-- 改写证证val对并集次可加 -/
theorem unionLeAdd (A B:Set I):val (F.E (A ∪ B)) ≤ val (F.E A)+val (F.E B) := by
  rw [union12]
  linarith [RLat.val_sup_add_val_inf (F.E A) (F.E B), CRL.padicNonneg (F.E A ⊓ F.E B)]
/-- 用外延性，将val化为差 -/
theorem interEqSub (h:B ⊆ A):val (F.E (A ∩ Bᶜ)) = val (F.E A)-val (F.E B) := by
  have := RLat.val_sup_add_val_inf (F.E (A ∩ Bᶜ)) (F.E B)
  rw [← union12, ← inter2, F.bot26 (A := (A ∩ Bᶜ) ∩ B) (fun k hk => hk.1.2 hk.2), CRL.val_bot,
    show A ∩ Bᶜ ∪ B = A by ext k; have := @h k; simp; tauto] at this
  linarith
/-- 分类得F.E A≤S -/
theorem ackBd10 {S:M.Sub Unit} (h: ∀ k ∈ A, F.E {k} ≤ S):F.E A ≤ S := by
  classical
  refine uLeV fun w hw => ?_
  rw [← F.stepIff.1 hw, ← F.univE11 id]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk:k ∈ A
  · exact hALe ((stepIffWLe (A := A ∩ {l | id l = k}) fun l hl => hl.2).trans (h k hk)) (F.zModMem _ w)
  · rw [Set.eq_empty_of_forall_notMem (s := A ∩ {l | id l = k}) fun l hl => hk ((show l = k from hl.2) ▸ hl.1), emptyEqZero3]
    exact Submodule.zero_mem _
/-- 验证子模系的c.z.step -/
def InlH (c:BinFm.TSmul M) (f:I → ℤ):Prop :=
  ∀ a:ℝ, c.z.step a = F.E {k | a ≤ f k} ∧ c.z'.step a = F.E {k | a ≤ -f k}
/-- 构造IsL2Fil所需见证 -/
theorem readGt4 {f:I → ℤ} {R:ℕ} (hf: ∀ k, |f k| ≤ R):IsL2Fil fun a:ℝ => F.E {k | a ≤ f k} := by
  refine IsL2Fil.lowInt (fun a b h => stepIffWLe fun k hk => h.trans hk) (fun a => ?_) ⟨-R, F.top20 fun k => ?_⟩
    ⟨R+1, F.bot26 fun k hk => ?_⟩
  · refine ⟨a-(⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => congrArg F.E (Set.ext fun k => ?_)⟩
    have: ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    simp only [Set.mem_ofPred_eq, ← Int.ceil_le, this]
  · exact_mod_cast (abs_le.1 (hf k)).1
  · have:(R:ℤ)+1 ≤ f k := by exact_mod_cast hk
    linarith [(abs_le.1 (hf k)).2]
/-- 推出IntStep (F.readGt4 hf).toL2F R -/
theorem readGt5 {f:I → ℤ} {R:ℕ} (hf: ∀ k, |f k| ≤ R):IntStep (F.readGt4 hf).toL2F R := by
  refine ⟨fun a => congrArg F.E (Set.ext fun k => ?_), F.top20 fun k => ?_, F.bot26 fun k hk => ?_⟩
  · simp only [Set.mem_ofPred_eq, Int.cast_le, Int.ceil_le]
  · exact_mod_cast (abs_le.1 (hf k)).1
  · have:(R:ℤ)+1 ≤ f k := by exact_mod_cast hk
    linarith [(abs_le.1 (hf k)).2]
/-- 选取c使c.R=R∧F.InlH c f -/
theorem idealBd2 {f:I → ℤ} {R:ℕ} (hf: ∀ k, |f k| ≤ R): ∃ c:BinFm.TSmul M, c.R = R ∧ F.InlH c f := by
  have hf': ∀ k, |(-f) k| ≤ R := fun k => by simpa using hf k
  refine ⟨⟨_, (F.readGt4 hf').toL2F, R, ?_, F.readGt5 hf⟩, rfl, fun a => ⟨rfl, by simp⟩⟩
  refine L2F.ext (funext fun a => ?_)
  rw [((F.readGt5 hf).box (F.readGt5 hf')).1, (F.readGt5 hf).stepEqIcc (F.readGt5 hf'),
    L2F.stepEqBot]
  simp only [IsL2Fil.stepEqApp, ← inter2]
  split_ifs with ha
  · refine top_unique (F.univEqTop2 ▸ F.ackBd10 fun k _ => le_iSup_of_le (f k) (stepIffWLe ?_))
    rintro l rfl
    have: ⌈a⌉ ≤ 0 := Int.ceil_le.2 (by simpa using ha)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_le, Pi.neg_apply]
    omega
  · refine bot_unique (iSup_le fun n => (F.bot26 fun k hk => ?_).le)
    have:0 < ⌈a⌉ := Int.ceil_pos.2 (not_le.1 ha)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_le, Pi.neg_apply] at hk
    omega
/-- 选取R控制绝对值 -/
theorem ptsLeEval (f:I → ℤ): ∃ R:ℕ, ∀ k, |f k| ≤ R := by
  obtain ⟨b, hb⟩ := (Set.finite_range fun k => (f k).natAbs).bddAbove
  exact ⟨b, fun k => by rw [← Int.natCast_natAbs]; exact_mod_cast hb ⟨k, rfl⟩⟩
/-- 选取c使F.InlH c f -/
theorem exSuppInl (f:I → ℤ): ∃ c:BinFm.TSmul M, F.InlH c f :=
  (ptsLeEval f).elim fun _ h => (F.idealBd2 h).imp fun _ => And.right
end SASupp3
end APF.ResGeo.OpensIsOpen
end
end

/- P.M78842 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.OpensIsOpen
open RMA BinFm
variable {K:Type} [Field K] {M:FMS.{0} K} {I:Type} [Fintype I]
namespace SASupp3
variable (F:SASupp3 M I) {f g h:I → ℤ} {Y Z:M.Sub Unit} {A B:Set I}
/-- 用交定义zRange -/
def zRange (f:I → ℤ) (Z:M.Sub Unit) (n:ℤ):M.Sub Unit :=
  ((Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n}
/-- 用上确界定义grA -/
def grA (f:I → ℤ) (Z:M.Sub Unit):M.Sub Unit := ⨆ n, F.zRange f Z n
/-- 要求F.p属于analyticAtE -/
def rkRange (h:I → ℤ) (Z:M.Sub Unit):Prop := ∀ m, ∀ w ∈ analyticAtE Z, F.p {k | h k = m} w ∈ analyticAtE Z
variable {F}
/-- 把c.z.step n化为F.E -/
theorem InlH.polyE2 {c:BinFm.TSmul M} (hc:F.InlH c f) (n:ℤ):c.z.step n = F.E {k | n ≤ f k} := by
  simp only [(hc n).1, Int.cast_le]
/-- 把阶梯值化为F.E -/
theorem InlH.step8 {c:BinFm.TSmul M} (hc:F.InlH c f) (n:ℤ):c.z'.step (-n) = F.E {k | f k ≤ n} := by
  simp only [(hc (-n)).2, neg_le_neg_iff, Int.cast_le]
/-- 改写得c.sub27 Unit Z=F.grA f Z -/
theorem InlH.sub27 {c:BinFm.TSmul M} (hc:F.InlH c f) (Z:M.Sub Unit):c.sub27 Unit Z = F.grA f Z := by
  refine iSup_congr fun n => ?_
  rw [uId, uId, uId, hc.polyE2, hc.step8, ← Int.cast_one, ← Int.cast_add, hc.polyE2]
  rfl
/-- 逐点得c'.z=c.z∧c'.z'=c.z' -/
theorem InlH.eq {c c':BinFm.TSmul M} (hc:F.InlH c f) (hc':F.InlH c' f):c'.z = c.z ∧ c'.z' = c.z' :=
  ⟨L2F.ext (funext fun a => (hc' a).1.trans (hc a).1.symm), L2F.ext (funext fun a => (hc' a).2.trans (hc a).2.symm)⟩
variable (F)
/-- 逐点证F.grA f单调 -/
theorem monotoneSub (f:I → ℤ):Monotone (F.grA f) := by
  obtain ⟨c, hc⟩ := F.exSuppInl f
  simpa only [← funext hc.sub27] using c.monotone13 Unit
/-- 推出val (F.grA f Z)=val Z -/
theorem subBdEq (f:I → ℤ) (Z:M.Sub Unit):val (F.grA f Z) = val Z := by
  obtain ⟨c, hc⟩ := F.exSuppInl f
  exact hc.sub27 Z ▸ c.topMatEq Unit Z
/-- 用RLat.rkDist Y Z控制RLat.rkDist -/
theorem subSubLe (f:I → ℤ) (Y Z:M.Sub Unit):RLat.rkDist (F.grA f Y) (F.grA f Z) ≤ RLat.rkDist Y Z :=
  RLat.subBd4 (F.monotoneSub f) (F.subBdEq f) Y Z
/-- 用4*val (F.E B)控制RLat.rkDist -/
theorem stepLeMul {c c':BinFm.TSmul M} (hc:F.InlH c f) (hc':F.InlH c' g) (hB: ∀ k ∉ B, f k = g k) (X:SatF M)
    {γ:Matrix (Fin 2) (Fin 2) K} (hγ:γ.det ≠ 0):RLat.rkDist (X.sub12 γ c) (X.sub12 γ c') ≤ 4*val (F.E B) := by
  have sp: ∀ C, LowAct (F.E Bᶜ) (F.E B) (F.E C) := fun C => by simpa using F.interUnion Bᶜ C
  refine SatF.stepLeMul hγ X c c' (F.isComplA B).symm (fun a => ?_) fun a => ?_
  · rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
    exact ⟨sp _, sp _, sp _, sp _⟩
  · rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
    simp only [← inter2]
    constructor <;> exact congrArg F.E (Set.ext fun k => and_congr_left fun hk => by simp [hB k hk])
/-- 用4*val (F.E B)控制RLat.rkDist -/
theorem mulBd238 (hB: ∀ k ∉ B, f k = g k) (Z:M.Sub Unit) :
    RLat.rkDist (F.grA f Z) (F.grA g Z) ≤ 4*val (F.E B) := by
  obtain ⟨c, hc⟩ := F.exSuppInl f
  obtain ⟨c', hc'⟩ := F.exSuppInl g
  have one:(1:Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simp
  simpa only [SatF.const5 one, hc.sub27, hc'.sub27] using F.stepLeMul hc hc' hB (SatF.const Z) one
variable {F}
/-- 用存在性刻画y -/
theorem matV2 {n:ℤ} {y:M.W} :
    y ∈ analyticAtE (F.zRange f Z n) ↔ ∃ z ∈ analyticAtE Z, z ∈ analyticAtE (F.E {k | n ≤ f k}) ∧ F.p {k | f k = n} z = y := by
  constructor
  · rintro ⟨hy, hy'⟩
    obtain ⟨z, ⟨hz, hz'⟩, v, hvAux, e⟩ := addIff6.1 hy
    refine ⟨z, hz, hz', ?_⟩
    have h₁:F.p {k | f k ≤ n} y = y := F.stepIff.1 hy'
    rw [← h₁, ← e, map_add, valEqZero53 hvAux (B := {k | f k ≤ n}) (by (intros; simp at *; omega)), add_zero]
    exact stepIffInterEq hz' fun k hk => ⟨le_of_eq, fun h => le_antisymm h hk⟩
  · rintro ⟨z, hz, hz', rfl⟩
    refine ⟨addIff6.2 ⟨z, ⟨hz, hz'⟩, -F.p (Set.univ ∩ {k | f k = n}ᶜ) z, Submodule.neg_mem _
      (stepIffInterMem hz' fun k hk h => lt_of_le_of_ne hk (Ne.symm h.2)), ?_⟩, stepIffInterMem hz' fun k _ h => le_of_eq h⟩
    have := F.add164 Set.univ {k | f k = n} z
    rw [Set.univ_inter, univEqW] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
/-- 按定义证F.p属于analyticAtE -/
theorem iffIsHom {n:ℤ} {z:M.W} (hz:z ∈ analyticAtE Z) (hz':z ∈ analyticAtE (F.E {k | n ≤ f k})) :
    F.p {k | f k = n} z ∈ analyticAtE (F.grA f Z) := hALe (le_iSup (F.zRange f Z) n) (matV2.2 ⟨z, hz, hz', rfl⟩)
/-- 推出F.grA f Z=s.sup (F.zRange f Z) -/
theorem supE15 {s:Finset ℤ} (hs: ∀ k, f k ∈ s):F.grA f Z = s.sup (F.zRange f Z) := by
  refine le_antisymm (iSup_le fun n => ?_) (Finset.sup_le fun n _ => le_iSup (F.zRange f Z) n)
  by_cases hn:n ∈ s
  · exact Finset.le_sup hn
  · refine uLeV fun y hy => ?_
    obtain ⟨z, -, hz, rfl⟩ := matV2.1 hy
    rw [valEqZero53 hz (B := {k | f k = n}) fun k _ h => hn ((show f k = n from h) ▸ hs k)]
    exact Submodule.zero_mem _
/-- 改写得analyticAtE (F.grA f Z)≤T -/
theorem tBd8 {T:Submodule K M.W}
    (H: ∀ n, ∀ z ∈ analyticAtE Z, z ∈ analyticAtE (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ T):analyticAtE (F.grA f Z) ≤ T := by
  rw [supE15 (s := Finset.univ.image f) fun k => Finset.mem_image_of_mem f (Finset.mem_univ k)]
  refine supLeT fun n _ y hy => ?_
  obtain ⟨z, hz, hz', rfl⟩ := matV2.1 hy
  exact H n z hz hz'
/-- 点与超平面中有F.grA f Z≤T -/
theorem tBd4 {T:M.Sub Unit}
    (H: ∀ n, ∀ z ∈ analyticAtE Z, z ∈ analyticAtE (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ analyticAtE T):F.grA f Z ≤ T :=
  uLeV fun _ hw => tBd8 H hw
/-- 分类得F.grA f Z≤T -/
theorem tBd13 {T:M.Sub Unit} (hZImpl:F.rkRange h Z) (H: ∀ k₀, ∀ z ∈ analyticAtE Z,
    z ∈ analyticAtE (F.E {k | f k₀ ≤ f k ∧ h k = h k₀}) → F.p {k | f k = f k₀} z ∈ analyticAtE T):F.grA f Z ≤ T := by
  refine tBd4 fun n z hz hz' => ?_
  rw [← F.univE11 h]
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases hk: ∃ k₀, f k₀ = n ∧ h k₀ = m
  · obtain ⟨k₀, rfl, rfl⟩ := hk
    rw [← interE]
    exact H k₀ _ (hZImpl _ z hz) (stepIffInterMem hz' fun k hk hk' => ⟨hk, hk'⟩)
  · rw [valEqZero53 hz' (B := {k | f k = n} ∩ {k | h k = m}) fun k _ hk' => hk ⟨k, hk'⟩]
    exact Submodule.zero_mem _
/-- 分类得F.rkRange f (F.grA (-f) Z) -/
theorem tComap (F:SASupp3 M I) (f:I → ℤ) (Z:M.Sub Unit):F.rkRange f (F.grA (-f) Z) := by
  intro m w hw
  refine tBd8 (T := (analyticAtE (F.grA (-f) Z)).comap (F.p {k | f k = m})) (fun n z hz hz' => ?_) hw
  rw [Submodule.mem_comap]
  by_cases hn:n = -m
  · rw [wE16 (F.zModMem _ z) (B := {k | f k = m}) (by (intros; simp at *; omega))]
    exact iffIsHom hz hz'
  · rw [valEqZero53 (F.zModMem _ z) (B := {k | f k = m}) (by (intros; simp at *; omega))]
    exact Submodule.zero_mem _
/-- 推出F.grA f (F.E A)=F.E A -/
theorem tSubEq (F:SASupp3 M I) (f:I → ℤ) (A:Set I):F.grA f (F.E A) = F.E A :=
  RLat.aEqB3 (tBd4 fun _ _ hz _ => stepIffInterMem hz fun _ hk _ => hk) (F.subBdEq f _).ge
/-- 分类证核对grA对val的影响 -/
theorem leLeInfLe (F:SASupp3 M I) (f:I → ℤ) (Z:M.Sub Unit) (n:ℤ) :
    val (F.grA f Z ⊓ F.E {k | n ≤ f k}) = val (Z ⊓ F.E {k | n ≤ f k}) := by
  rw [← F.subBdEq f (Z ⊓ _)]
  congr 1
  refine le_antisymm (uLeV fun w hw => ?_)
    (le_inf (F.monotoneSub f inf_le_left) ((F.monotoneSub f inf_le_right).trans (F.tSubEq f _).le))
  rw [← F.stepIff.1 hw.2]
  refine tBd8 (T := (analyticAtE (F.grA f (Z ⊓ _))).comap (F.p {k | n ≤ f k})) (fun l z hz hz' => ?_) hw.1
  rw [Submodule.mem_comap]
  by_cases hl:n ≤ l
  · rw [wE16 (F.zModMem _ z) (B := {k | n ≤ f k}) (by (intros; simp at *; omega))]
    exact iffIsHom ⟨hz, hALe (stepIffWLe fun k hk => hl.trans hk) hz'⟩ hz'
  · rw [valEqZero53 (F.zModMem _ z) (B := {k | n ≤ f k}) (by (intros; simp at *; omega))]
    exact Submodule.zero_mem _
/-- 双向比较得F.grA f Z=F.grA g Z -/
theorem tBdHzEq (hZImpl:F.rkRange h Z) (H: ∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)):F.grA f Z = F.grA g Z := by
  refine RLat.aEqB3 (tBd13 hZImpl fun k₀ z hz hz' => ?_) (by rw [subBdEq, subBdEq])
  rw [stepIffInterEq hz' (B' := {k | g k = g k₀}) fun k hk => by
    simp only [Set.mem_ofPred_eq, le_antisymm_iff, H k k₀ hk.2, H k₀ k hk.2.symm]]
  exact iffIsHom hz (hALe (stepIffWLe (A := {k | f k₀ ≤ f k ∧ h k = h k₀}) fun k hk => (H k₀ k hk.2.symm).1 hk.1) hz')
/-- 推出F.grA g (F.grA f Y)=F.grA g Y -/
theorem tBdHzEq2 (hY:F.rkRange h Y) (H: ∀ k l, h k = h l → g k ≤ g l → f k ≤ f l):F.grA g (F.grA f Y) = F.grA g Y := by
  refine (RLat.aEqB3 (tBd13 hY fun k₀ z hz hz' => ?_) (by rw [subBdEq, subBdEq, subBdEq])).symm
  have h₁:F.p {k | f k = f k₀} z ∈ analyticAtE (F.grA f Y) :=
    iffIsHom hz (hALe (stepIffWLe (A := {k | g k₀ ≤ g k ∧ h k = h k₀}) fun k hk => H k₀ k hk.2.symm hk.1) hz')
  have h₂ := iffIsHom (f := g) (n := g k₀) h₁ (stepIffInterMem hz' fun k hk _ => hk.1)
  rwa [interE, stepIffInterEq hz' (B := _ ∩ {k | f k = f k₀}) (B' := {k | g k = g k₀}) fun k hk =>
    and_iff_left_of_imp fun e => le_antisymm (H k k₀ hk.2 (le_of_eq e)) (H k₀ k hk.2.symm hk.1)] at h₂
/-- 用4*val (F.E B)控制RLat.rkDist -/
theorem mulBd95 (hY:F.rkRange h Y) (H: ∀ k ∉ B, ∀ l, h l = h k → g l ≤ g k → f l ≤ f k) :
    RLat.rkDist (F.grA g (F.grA f Y)) (F.grA g Y) ≤ 4*val (F.E B) := by
  classical
  let s:I → Finset I := fun k => Finset.univ.filter fun l => h l = h k ∧ g l ≤ g k
  have ne: ∀ k, (s k).Nonempty := fun k => ⟨k, by simp [s]⟩
  let f':I → ℤ := fun k => (s k).sup' (ne k) f
  have ref: ∀ k l, h k = h l → g k ≤ g l → f' k ≤ f' l := fun k l e hg =>
    Finset.sup'_mono f (fun i hi => by simp only [s, Finset.mem_filter] at *; exact ⟨hi.1, hi.2.1.trans e,
      hi.2.2.trans hg⟩) (ne k)
  rw [← tBdHzEq2 hY ref]
  refine (F.subSubLe g _ _).trans (F.mulBd238 (fun k hk => le_antisymm ?_ ?_) Y)
  · exact Finset.le_sup' f (by simp [s])
  · exact Finset.sup'_le _ _ fun l hl => by simp only [s, Finset.mem_filter] at hl; exact H k hk l hl.2.1 hl.2.2
end SASupp3
/-- 用有限和定义subCard -/
def subCard (x:ℤ → M.Sub Unit) (s:Finset ℤ) (Z:M.Sub Unit):ℝ := ∑ n ∈ s, val (Z ⊓ x n)
/-- 推出subCard x s Z≤s.card*M.mass -/
theorem maxLeLog (x:ℤ → M.Sub Unit) (s:Finset ℤ) (Z:M.Sub Unit):subCard x s Z ≤ s.card*M.mass := by
  rw [subCard]
  simpa using Finset.sum_le_card_nsmul s _ M.mass fun n _ => RLat.strictMonotoneLe (le_top (a := Z ⊓ x n))
/-- 用积控制差 -/
theorem subCardLeCard (x:ℤ → M.Sub Unit) (s:Finset ℤ) (Y Z:M.Sub Unit) :
    subCard x s Y-subCard x s Z ≤ s.card*RLat.rkDist Y Z := by
  rw [subCard, subCard, ← Finset.sum_sub_distrib]
  simpa using Finset.sum_le_card_nsmul s _ (RLat.rkDist Y Z) fun n _ =>
    ((le_abs_self _).trans (RLat.subBd _ _)).trans (RLat.relLeAddLe Y Z (x n))
namespace SASupp3
variable (F:SASupp3 M I) (f g:I → ℤ) (Z:M.Sub Unit) (s:Finset ℤ)
/-- 用交控制F.grA -/
theorem leInfSubLe (A:Set I):F.grA g (Z ⊓ F.E A) ≤ F.grA g Z ⊓ F.E A :=
  le_inf (F.monotoneSub g inf_le_left) ((F.monotoneSub g inf_le_right).trans (F.tSubEq g A).le)
/-- 比较subCard第3参数的影响 -/
theorem subCardBd (A:ℤ → Set I):subCard (fun n => F.E (A n)) s Z ≤ subCard (fun n => F.E (A n)) s (F.grA g Z) :=
  Finset.sum_le_sum fun n _ => (F.subBdEq g _).ge.trans (RLat.strictMonotoneLe (F.leInfSubLe g Z (A n)))
/-- 逐项证核对grA对subCard的影响 -/
theorem subCardE:subCard (fun n => F.E {k | n ≤ f k}) s (F.grA f Z) = subCard (fun n => F.E {k | n ≤ f k}) s Z :=
  Finset.sum_congr rfl fun n _ => F.leLeInfLe f Z n
/-- 用F.grA控制交 -/
theorem isComplPredLe (n:ℤ):(F.grA g (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n} ≤
    F.grA g (F.zRange f Z n) := by
  set S := (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k} with hS
  set P := F.E {k | n < f k} with hP
  set Q := F.E {k | f k ≤ n} with hQ
  have hPQ:IsCompl P Q := by simpa only [Set.compl_ofPred, not_lt] using F.isComplA {k | n < f k}
  have hU:F.grA g (S ⊓ Q) ≤ Q := (F.leInfSubLe g S _).trans inf_le_right
  have err14:P ≤ F.grA g S := (F.tSubEq g _).ge.trans (F.monotoneSub g le_sup_right)
  have valSup: ∀ U ≤ Q, val (U ⊔ P) = val U+val P := fun U hU => by
    have := RLat.val_sup_add_val_inf U P
    rwa [(hPQ.disjoint.mono_right hU).symm.eq_bot, CRL.val_bot, add_zero] at this
  have e:F.grA g (S ⊓ Q) ⊔ P = F.grA g S := by
    refine RLat.aEqB3 (sup_le (F.monotoneSub g inf_le_left) err14) (le_of_eq ?_)
    rw [valSup _ hU, subBdEq, subBdEq, ← valSup _ inf_le_right, sup_comm, inf_comm,
      ← sup_inf_assoc_of_le _ (show P ≤ S from le_sup_right), hPQ.sup_eq_top, top_inf_eq]
  calc _ ≤ (F.grA g (S ⊓ Q) ⊔ P) ⊓ Q := inf_le_inf_right _ (e ▸ sup_le (F.monotoneSub g le_sup_left) err14)
    _ = F.grA g (S ⊓ Q) := by rw [sup_inf_assoc_of_le _ hU, hPQ.inf_eq_bot, sup_bot_eq]
/-- 以乘2的积约束RLat.rkDist -/
theorem subCardBd3 (hs: ∀ k, f k ∈ s):RLat.rkDist (F.grA f (F.grA g Z)) (F.grA g (F.grA f Z)) ≤
    2*(subCard (fun n => F.E {k | n ≤ f k}) s (F.grA g Z)-subCard (fun n => F.E {k | n ≤ f k}) s Z) := by
  have hvAux:val (F.grA f (F.grA g Z)) = val (F.grA g (F.grA f Z)) := by simp only [subBdEq]
  have h₁ := RLat.subEqRel (F.grA f (F.grA g Z)) (F.grA g (F.grA f Z))
  rw [RLat.rel2, show RLat.rel (F.grA g (F.grA f Z)) _ = RLat.rel _ (F.grA g (F.grA f Z)) by linarith, ← two_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [supE15 (f := f) (Z := F.grA g Z) hs, subCard, subCard, ← Finset.sum_sub_distrib]
  refine (RLat.relBd42 _ _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  refine (RLat.relBd _ ((F.isComplPredLe f g Z n).trans (F.monotoneSub g (le_iSup (F.zRange f Z) n)))).trans ?_
  refine ((RLat.relBd7 _ _ _).trans (RLat.relLeReal _ _ _)).trans (le_of_eq ?_)
  rw [RLat.rel, inf_eq_right.2 (F.leInfSubLe g Z _), subBdEq]
end SASupp3
end APF.ResGeo.OpensIsOpen
end
end

/- P.M93717 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.OpensIsOpen
open RMA BinFm
variable {K:Type} [Field K] {M:FMS.{0} K} {I:Type} [Fintype I]
/-- 用量化式刻画s∈(piSp A).1 -/
theorem iffCoord {J:Type} [Fintype J] {A:J → M.Sub Unit} {s:J → M.W} :
    s ∈ (piSp A).1 ↔ ∀ j, s j ∈ analyticAtE (A j) := iffEquiv A s
/-- 逐点证属于analyticAtE的判据 -/
theorem coordIff5 {n:ℕ} (j:Fin n) {S:M.Sub (Fin n)} {y:M.W} :
    y ∈ analyticAtE (S.map (coordA K n j)) ↔ ∃ s ∈ S.1, s j = y := by
  have e: ∀ s:Fin n → M.W, arAct M.W (coordA K n j) s = fun _ => s j := fun s =>
    APF.arAct10 (fun _ => j) (coordA K n j) (fun _ => ite_eq_left rfl)
      (fun _ _ h => ite_eq_right fun e => h (Fin.ext e)) s
  simp only [iffIffSub4, SMS.Sub.specIffTop, e]
  exact exists_congr fun s => and_congr_right fun _ => ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
/-- 推出(X.suppIdeal γ q).DerMid u.1 -/
theorem smsSub11 (X:SatF M) {u:M.toSMS.saEnd} (hu:u*u = u) (hX: ∀ e, (X.b e).DerMid u.1)
    (γ:Matrix (Fin 2) (Fin 2) K) (q:ℕ):(X.suppIdeal γ q).DerMid u.1 := by
  refine (SMS.Sub.subIff35 hu _).1 (le_antisymm (iSup_le fun e => ?_) (sup_le inf_le_left inf_le_left))
  have st:(((X.b e).comap (symMat γ e)).map (trunc K q e)).DerMid u.1 := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, SMS.Sub.sysActIff.2 (SMS.arAct32 u.1 _ s ▸ hX e _ hs), SMS.arAct32 u.1 _ s⟩
  have le:((X.b e).comap (symMat γ e)).map (trunc K q e) ≤ X.suppIdeal γ q :=
    le_iSup (fun e => ((X.b e).comap (symMat γ e)).map (trunc K q e)) e
  exact ((SMS.Sub.subIff35 hu _).2 st).le.trans (sup_le_sup (inf_le_inf_right _ le) (inf_le_inf_right _ le))
/-- 逐点证函数属于X.suppIdeal -/
theorem leIffLeCommMem (X:SatF M) {γ:Matrix (Fin 2) (Fin 2) K} (hγ:γ.det ≠ 0) {r ρ n m:ℕ} (hρ:ρ < r)
    (hm:r*m+ρ < n+r) {s:Fin n → M.W} (hs:s ∈ (GradedFam.pull r (X.suppIdeal γ) n).1) (ixA:Fin m → Fin n)
    (hix: ∀ b, (ixA b:ℕ) = r*b+ρ):(fun b => s (ixA b)) ∈ (X.suppIdeal γ m).1 := by
  have hr:0 < r := by omega
  have hL:m ≤ (n+r-1-ρ)/r := (Nat.le_div_iff_mul_le hr).2 (by rw [mul_comm]; omega)
  have lt: ∀ b:Fin ((n+r-1-ρ)/r), r*b+ρ < n := fun b => by
    have := (Nat.le_div_iff_mul_le hr).1 (Nat.succ_le_of_lt b.2)
    rw [Nat.succ_mul, mul_comm] at this
    omega
  have h₁ := SMS.Sub.sysActIff.1 ((iInf_le (fun ρ:Fin r => (X.suppIdeal γ _).comap (comapEqVal K r ρ n)) ⟨ρ, hρ⟩ :) hs)
  rw [APF.arAct10 (fun b => (⟨_, lt b⟩:Fin n)) (comapEqVal K r ρ n) (fun _ => ite_eq_left rfl)
    fun _ _ h => ite_eq_right fun e => h (Fin.ext e)] at h₁
  rw [← X.truncE hγ hL]
  refine ⟨_, h₁, ?_⟩
  rw [APF.arAct10 (Fin.castLE hL) (trunc K _ _) (fun _ => ite_eq_left rfl)
    fun _ _ h => ite_eq_right fun e => h (Fin.ext e.symm)]
  exact funext fun b => congrArg s (Fin.ext (hix b).symm)
/-- 用a<x∨a=x∧u≤w刻画和 -/
theorem addIff18 {r a u x w:ℤ} (hu:0 ≤ u) (hu':u ≤ r) (hw:0 ≤ w) (hw':w < r) :
    r*a+u ≤ r*x+w ↔ a < x ∨ a = x ∧ u ≤ w := by
  rcases lt_trichotomy a x with h | rfl | h
  · exact iff_of_true (by nlinarith) (.inl h)
  · simp
  · exact iff_of_false (by nlinarith) (by omega)
namespace SASupp3
variable {F:SASupp3 M I} {x:I → ℤ}
/-- 分类证属于analyticAtE的判据 -/
theorem InlH.stepIffAdd {c:BinFm.TSmul M} {f:I → ℤ} (hc:F.InlH c f) (X:SatF M) (γ:Matrix (Fin 2) (Fin 2) K)
    (j:Fin (2*c.R+1)) {y:M.W}:y ∈ analyticAtE (X.oneLeVal γ c.z c.R j ⊓ c.z'.step (j-c.R)) ↔
      ∃ s ∈ (X.suppIdeal γ (2*c.R+1)).1, (∀ i:Fin (2*c.R+1),
        s i ∈ analyticAtE (F.E {k | (c.R:ℤ)-(i:ℕ)+(if (i:ℕ) < j then 1 else 0) ≤ f k})) ∧
        F.p {k | f k = c.R-(j:ℕ)} (s j) = y := by
  have e₁: ∀ i:Fin (2*c.R+1), c.z.step (c.R-i+if (i:ℕ) < j then 1 else 0) =
      F.E {k | (c.R:ℤ)-(i:ℕ)+(if (i:ℕ) < j then 1 else 0) ≤ f k} := fun i => by
    rw [← hc.polyE2]; congr 1; split_ifs <;> simp
  have e₂:c.z.step (c.R-j+1) = F.E {k | (c.R:ℤ)-(j:ℕ)+1 ≤ f k} := by rw [← hc.polyE2]; simp
  have e₃:c.z'.step (j-c.R) = F.E {k | f k ≤ (c.R:ℤ)-(j:ℕ)} := by rw [← hc.step8]; simp
  simp only [SatF.oneLeVal, e₁, e₂, e₃, iffIffAddIff, addIff6, coordIff5]
  constructor
  · rintro ⟨⟨_, ⟨s, ⟨hs, hs'⟩, rfl⟩, v, hvAux, e⟩, hy⟩
    have hj := iffCoord.1 hs' j
    rw [ite_eq_right (lt_irrefl _)] at hj
    refine ⟨s, hs, iffCoord.1 hs', ?_⟩
    rw [← F.stepIff.1 hy, ← e, map_add, valEqZero53 hvAux (B := {k | f k ≤ c.R-(j:ℕ)}) (by (intros; simp at *; omega)), add_zero]
    exact stepIffInterEq hj (by (intros; simp at *; omega))
  · rintro ⟨s, hs, hs', rfl⟩
    have hj := hs' j
    rw [ite_eq_right (lt_irrefl _)] at hj
    refine ⟨⟨s j, ⟨s, ⟨hs, iffCoord.2 hs'⟩, rfl⟩, -F.p (Set.univ ∩ {k | f k = c.R-(j:ℕ)}ᶜ) (s j),
      Submodule.neg_mem _ (stepIffInterMem hj (by (intros; simp at *; omega))), ?_⟩, stepIffInterMem hj (by (intros; simp at *; omega))⟩
    have := F.add164 Set.univ {k | f k = c.R-(j:ℕ)} (s j)
    rw [Set.univ_inter, univEqW] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
variable (F x) in
/-- 用映射定义sub91 -/
def sub91 (R:ℕ) (J:M.Sub (Fin (2*R+1))):M.Sub Unit :=
  (((J ⊓ piSp fun i:Fin (2*R+1) => F.E {k | (R:ℤ)-(i:ℕ) ≤ x k}) ⊔
    piSp fun i:Fin (2*R+1) => F.E {k | (R:ℤ)-(i:ℕ) < x k}) ⊓
    piSp fun i:Fin (2*R+1) => F.E {k | x k ≤ (R:ℤ)-(i:ℕ)}).map fun _ _ => 1
/-- 逐项证属于analyticAtE的判据 -/
theorem sumIff5 {R:ℕ} {J:M.Sub (Fin (2*R+1))} {y:M.W}:y ∈ analyticAtE (F.sub91 x R J) ↔
    ∃ s ∈ J.1, (∀ i:Fin (2*R+1), s i ∈ analyticAtE (F.E {k | (R:ℤ)-(i:ℕ) ≤ x k})) ∧
      ∑ i:Fin (2*R+1), F.p {k | x k = R-(i:ℕ)} (s i) = y := by
  constructor
  · rintro ⟨t, ⟨ht, ht'⟩, e⟩
    obtain ⟨s, ⟨hs, hs'⟩, v, hvAux, rfl⟩ := SMS.Sub.addIff3.1 ht
    refine ⟨s, hs, iffCoord.1 hs', Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (congrFun e ())⟩
    rw [one_smul, ← F.stepIff.1 (iffCoord.1 ht' i), Pi.add_apply, map_add,
      valEqZero53 (iffCoord.1 hvAux i) (B := {k | x k ≤ R-(i:ℕ)}) (by (intros; simp at *; omega)), add_zero]
    exact stepIffInterEq (iffCoord.1 hs' i) (by (intros; simp at *; omega))
  · rintro ⟨s, hs, hs', rfl⟩
    refine ⟨fun i => F.p {k | x k = R-(i:ℕ)} (s i), ⟨SMS.Sub.addIff3.2 ⟨s, ⟨hs, iffCoord.2 hs'⟩,
      fun i => -F.p (Set.univ ∩ {k | x k = R-(i:ℕ)}ᶜ) (s i), iffCoord.2 fun i =>
        Submodule.neg_mem _ (stepIffInterMem (hs' i) (by (intros; simp at *; omega))), funext fun i => ?_⟩,
      iffCoord.2 fun i => stepIffInterMem (hs' i) (by (intros; simp at *; omega))⟩, funext fun _ => ?_⟩
    swap
    · exact (arEqSum _ _ _).trans (Finset.sum_congr rfl fun _ _ => one_smul _ _)
    have := F.add164 Set.univ {k | x k = R-(i:ℕ)} (s i)
    rw [Set.univ_inter, univEqW] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
/-- 化简得F.rkRange h (F.sub91 x R J) -/
theorem hsSumIff {R:ℕ} {J:M.Sub (Fin (2*R+1))} {h:I → ℤ} (hJA: ∀ m, J.DerMid (F.p {k | h k = m})) :
    F.rkRange h (F.sub91 x R J) := by
  intro m _ hw
  obtain ⟨s, hs, hs', rfl⟩ := sumIff5.1 hw
  refine sumIff5.2 ⟨_, hJA m s hs, fun i => stepIffInterMem (hs' i) fun _ hk _ => hk, ?_⟩
  simp only [map_sum, interE, Set.inter_comm]
/-- 分类时用X.rank控制val -/
theorem idealBdLe {R:ℕ} (hx: ∀ k, |x k| ≤ R) (X:SatF M) {γ:Matrix (Fin 2) (Fin 2) K} (hγ:γ.det ≠ 0) :
    val (F.sub91 x R (X.suppIdeal γ _)) ≤ X.rank := by
  obtain ⟨c, rfl, hc⟩ := F.idealBd2 hx
  rw [← SatF.swapEq hγ X c, ← F.subBdEq (-x)]
  refine RLat.strictMonotoneLe (tBd4 fun n _ hz hz' => ?_)
  obtain ⟨s, hs, hs', rfl⟩ := sumIff5.1 hz
  have comp: ∀ i:Fin (2*c.R+1), F.p {k | x k = c.R-(i:ℕ)}
      (∑ i:Fin (2*c.R+1), F.p {k | x k = c.R-(i:ℕ)} (s i)) = F.p {k | x k = c.R-(i:ℕ)} (s i) := by
    intro i
    rw [map_sum, Finset.sum_eq_single i (fun l _ hl => valEqZero53 (F.zModMem _ _) ?_) (by simp), interE, Set.inter_self]
    have := Fin.val_ne_of_ne hl
    (intros; simp at *; omega)
  by_cases hn: |n| ≤ c.R
  · have hn' := abs_le.1 hn
    let j:Fin (2*c.R+1) := ⟨(n+c.R).toNat, by omega⟩
    have hj:((j:ℕ):ℤ) = n+c.R := Int.toNat_of_nonneg (by omega)
    refine hALe (le_iSup _ j) ((hc.stepIffAdd X γ j).2 ⟨s, hs, fun i => ?_, ?_⟩)
    · split_ifs with hi
      · exact wMem4 (hs' i) ((comp i).symm.trans (valEqZero53 hz' (by (intros; simp at *; omega)))) (by (intros; simp at *; omega))
      · simpa using hs' i
    · exact (comp j).symm.trans (stepIffInterEq hz' (by (intros; simp at *; omega)))
  · rw [valEqZero53 hz' (B := {k | (-x) k = n}) fun k _ hk => hn (by rw [← show -x k = n from hk, abs_neg]; exact hx k)]
    exact Submodule.zero_mem _
/-- 用外延性，把sub12化为F.grA -/
theorem pullE4 {R:ℕ} (hx: ∀ k, |x k| ≤ R) (X:SatF M) (Λ:Frobenius K) (s₀:OnePoint K) {w:I → ℤ}
    (hw: ∀ k, 0 ≤ w k ∧ w k < Λ.q) {c:BinFm.TSmul M} (hc:F.InlH c fun k => Λ.q*x k+w k) :
    (X.pull Λ).sub12 (toZeroMat s₀) c = F.grA (-x) (F.grA w (F.sub91 x R (X.suppIdeal (toZeroMat (Λ.up 1 s₀)) _))) := by
  have det: ∀ s:OnePoint K, (toZeroMat s).det ≠ 0 := fun s => by rw [matEqOne2]; exact one_ne_zero
  obtain ⟨r, hr⟩: ∃ r, Λ.q = r+1 := Nat.exists_eq_succ_of_ne_zero Λ.q_pos.ne'
  obtain ⟨d, hR, hd⟩ := F.idealBd2 (f := fun k => Λ.q*x k+w k) (R := Λ.q*R+r) fun k => by
    have h₁ := abs_le.1 (hx k)
    have h₂ := hw k
    rw [hr] at h₂ ⊢
    push_cast at h₂ ⊢
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rw [SatF.sMonIsomorphicEq (det s₀) _ d (det s₀) (one_smul K _).symm c 0 (by simpa using (hd.eq hc).1)
    (by simpa using (hd.eq hc).2)]
  refine RLat.aEqB3 (iSup_le fun j => uLeV fun y hy => ?_) ?_
  swap
  · rw [subBdEq, subBdEq, FMS.subCardEq ((X.pull Λ).sub12 _ _), SatF.swapEq (det s₀), (X.pull2 Λ).1]
    exact idealBdLe hx X (det _)
  obtain ⟨s, hs, hs', rfl⟩ := (hd.stepIffAdd _ _ j).1 hy
  obtain ⟨b₀, ρ, hρ, hj⟩: ∃ b₀ ρ:ℕ, ρ < Λ.q ∧ (j:ℕ) = Λ.q*b₀+ρ :=
    ⟨j/Λ.q, j % Λ.q, Nat.mod_lt _ Λ.q_pos, (Nat.div_add_mod _ _).symm⟩
  obtain ⟨u, hu⟩: ∃ u:ℤ, u = r-ρ := ⟨_, rfl⟩
  have subMemL: ∀ b:ℕ, (d.R:ℤ)-(Λ.q*b+ρ:ℕ) = Λ.q*(R-b)+u := fun b => by rw [hR, hu]; push_cast; ring
  have lex: ∀ (a v:ℤ) k, u ≤ v → v ≤ u+1 → (Λ.q*a+v ≤ Λ.q*x k+w k ↔ a < x k ∨ a = x k ∧ v ≤ w k) :=
    fun a v k h h' => addIff18 (by omega) (by omega) (hw k).1 (hw k).2
  have top:{k | Λ.q*x k+w k = d.R-(j:ℕ)} = {k | x k = R-b₀ ∧ w k = u} := Set.ext fun k => by
    have h₁ := lex (R-b₀) u k le_rfl (by omega)
    have h₂ := lex (R-b₀) (u+1) k (by omega) le_rfl
    simp only [Set.mem_ofPred_eq, hj, subMemL]
    omega
  rw [top]
  by_cases hb:b₀ < 2*R+1
  swap
  · rw [valEqZero53 (F.stepIff.2 (F.univEqW _)) (B := {k | x k = R-b₀ ∧ w k = u}) fun k _ hk => by
      have := abs_le.1 (hx k)
      have := hk.1
      omega]
    exact Submodule.zero_mem _
  have lt: ∀ b:Fin (2*R+1), Λ.q*b+ρ < 2*d.R+1 := fun b => by
    have := Nat.mul_le_mul_left Λ.q (Nat.le_of_lt_succ b.2)
    rw [hR]; nlinarith
  let ixA:Fin (2*R+1) → Fin (2*d.R+1) := fun b => ⟨_, lt b⟩
  have hf: ∀ b:Fin (2*R+1), s (ixA b) ∈ analyticAtE (F.E {k | (R:ℤ)-(b:ℕ) < x k ∨
      (R:ℤ)-(b:ℕ) = x k ∧ u+(if (b:ℕ) < b₀ then 1 else 0) ≤ w k}) := fun b => by
    refine hALe (stepIffWLe fun k hk => (lex _ _ k (by split_ifs <;> omega) (by split_ifs <;> omega)).1 ?_) (hs' (ixA b))
    have e:(ixA b:ℕ) < j ↔ (b:ℕ) < b₀ := by
      rw [hj, add_lt_add_iff_right]; exact Nat.mul_lt_mul_left Λ.q_pos
    simpa only [Set.mem_ofPred_eq, e, ixA, subMemL, add_assoc] using hk
  rw [SatF.pullEqFam] at hs
  have hJA := leIffLeCommMem X (det _) hρ (m := 2*R+1) (by rw [hR]; nlinarith) hs ixA fun _ => rfl
  have h₁ := iffIsHom (f := w) (n := u)
    ((sumIff5 (x := x)).2 ⟨_, hJA, fun b => hALe (stepIffWLe (by intro; (intros; simp at *; omega))) (hf b), rfl⟩)
    (Submodule.sum_mem _ fun b _ => stepIffInterMem (hf b) (by split_ifs <;> (intros; simp at *; omega)))
  have h₂ := iffIsHom (f := -x) (n := -(R-b₀)) h₁ (by
    rw [map_sum]
    exact Submodule.sum_mem _ fun b _ => by rw [interE]; exact stepIffInterMem (hf b) (by split_ifs <;> (intros; simp at *; omega)))
  rw [map_sum, map_sum, Finset.sum_eq_single ⟨b₀, hb⟩ (fun b _ hb' => ?_) (by simp), interE, interE] at h₂
  · rw [show j = ixA ⟨b₀, hb⟩ from Fin.ext hj]
    rwa [stepIffInterEq (F.stepIff.2 (F.univEqW _)) (B := _ ∩ _ ∩ _) (B' := {k | x k = R-b₀ ∧ w k = u})] at h₂
    (intros; simp at *; omega)
  · have:(b:ℕ) ≠ b₀ := fun e => hb' (Fin.ext e)
    rw [interE, interE]
    exact valEqZero53 (hf b) (by (intros; simp at *; omega))
end SASupp3
end APF.ResGeo.OpensIsOpen
end
end

/- P.M58342 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.BiInfLeRec
open RMA CAT0
variable {K:Type} [Field K] {G:Type} [Group G]
variable {I:Type} {𝒰:Ultrafilter I}
/-- 改写得U.cls ι S=U.cls ι T -/
theorem univ7 {N:I → FMS.{0} K} {Ω:FMS.{0} K} (U:LieRk 𝒰 N Ω) (h: ∀ i, (N i).mass = 1) {ι:Type} [Fintype ι]
    {S T: ∀ i, (N i).Sub ι} (e: ∀ᶠ i in (𝒰:Filter I), S i = T i):U.cls ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.lim8 h
  rw [← cls, ← cls]
  exact V.clsE e
/-- UFActCls含act等字段 -/
structure UFActCls (𝒰:Ultrafilter I) (O:I → FamInter K G) (P:FamInter K G) extends LieRk 𝒰 (fun i => (O i).M) P.M where
  act: ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (cls ι A) = cls ι fun i => ((O i).a.hom g).app ι (A i)
/-- 选取P满足Nonempty -/
theorem exOfSg (𝒰:Ultrafilter I) (O:I → FamInter K G): ∃ P, Nonempty (UFActCls 𝒰 O P) := by
  have one: ∀ i, (O i).M.mass = 1 := fun i => (O i).one
  obtain ⟨Ω, ⟨U⟩⟩ := exSubGtCls 𝒰 (fun i => (O i).M) one
  obtain ⟨a, ha⟩ := U.subEqApp one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun i => (O i).a.comp (Subgroup.subtype ⊤)
  exact ⟨⟨Ω, a, U.eNNRealLeMetric one⟩, ⟨⟨U, fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm⟩⟩⟩
/-- 选取F实现α等式 -/
theorem appEqRel {α:I → Type*} [∀ i, Nonempty (α i)] (s:Set I) (f: ∀ i ∈ s, α i) :
    ∃ F: ∀ i, α i, ∀ i (hi:i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi:i ∈ s then f i hi else Classical.arbitrary _, fun i hi => dite_eq_left hi⟩
namespace UFActCls
variable {O:I → FamInter K G} {P:FamInter K G} (U:UFActCls 𝒰 O P)
/-- S换成T不改变cls -/
theorem clsE {ι:Type} [Fintype ι] {S T: ∀ i, (O i).M.Sub ι} (e: ∀ᶠ i in (𝒰:Filter I), S i = T i) :
    U.cls ι S = U.cls ι T := univ7 U.toLieRk (fun i => (O i).one) e
/-- 将Φ化为app -/
theorem app43 {Q:FamInter K G} {s:Set I} {ι:Type} [Fintype ι]
    (f: ∀ i ∈ s, Q.M.Sub ι → (O i).M.Sub ι) (Φ:Q.M.Sub ι → P.M.Sub ι)
    (hΦ: ∀ A (T: ∀ i, (O i).M.Sub ι), (∀ i (hi:i ∈ s), T i = f i hi A) → Φ A = U.cls ι T) (g:G)
    (hf: ∀ i hi A, f i hi ((Q.a.hom g).app ι A) = ((O i).a.hom g).app ι (f i hi A)) (A:Q.M.Sub ι) :
    Φ ((Q.a.hom g).app ι A) = (P.a.hom g).app ι (Φ A) := by
  obtain ⟨T, hT⟩ := appEqRel (α := fun i => (O i).M.Sub ι) s fun i hi => f i hi A
  rw [hΦ A T hT, U.act]
  exact hΦ _ _ fun i hi => by rw [hT i hi, hf]
/-- 选取D满足valPrimes -/
theorem valEqLim2 {Q:FamInter K G} {s:Set I} (hs:s ∈ 𝒰) (d: ∀ i ∈ s, ZCom Q.a (O i).a) :
    ∃ D:ZCom Q.a P.a, ∀ (x:Q.M.F) (y: ∀ i, (O i).M.F), (∀ i (hi:i ∈ s), y i = (d i hi).lmIff x) →
      valPrimes 𝒰 y ∧ D.lmIff x = U.lim y := by
  obtain ⟨D, grA, lmIff⟩ := U.toLieRk.cls2 (fun i => (O i).one) s hs fun i hi => (d i hi).toLaxHom
  exact ⟨⟨D, fun g ι _ => U.app43 (fun i hi => (d i hi).app ι) (D.app ι) (grA ι) g
    fun i hi => (d i hi).zMod_5 g ι⟩, lmIff⟩
end UFActCls
/-- 选取Φ满足valPrimes -/
theorem appSub4 {M Ω:FMS.{0} K} {N:I → FMS.{0} K} (U:LieRk 𝒰 N Ω) (h: ∀ i, (N i).mass = 1) {s:Set I}
    (hs:s ∈ 𝒰) (φ: ∀ i ∈ s, M.toSMS.Hom (N i).toSMS)
    (hφ: ∀ i hi ι [Fintype ι] (S:M.Sub ι), FMS.rank (M := N i) ((φ i hi).app ι S) = FMS.rank S) :
    ∃ (Φ:M.toSMS.Hom Ω.toSMS) (hΦ: ∀ ι [Fintype ι] (S:M.Sub ι), FMS.rank (M := Ω) (Φ.app ι S) = FMS.rank S),
      (∀ ι [Fintype ι] (S:M.Sub ι) (T: ∀ i, (N i).Sub ι), (∀ i (hi:i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T) ∧
      ∀ (x:M.F) (y: ∀ i, (N i).F), (∀ i (hi:i ∈ s), y i = FMS.mapF (φ i hi) (hφ i hi Unit) x) →
        valPrimes 𝒰 y ∧ FMS.mapF Φ (hΦ Unit) x = U.lim y := by
  obtain ⟨Φ, hΦ⟩ := U.toRingEqMap h s hs φ hφ
  refine ⟨Φ, fun ι _ S => (hΦ ι S).1, fun ι _ S => (hΦ ι S).2, fun x y e => ?_⟩
  have valuationPrimesMulVecLin:valPrimes 𝒰 y := L2F.FilterDist.boxLim (μ := x.rankMes) (mem_of_superset hs fun i hi => by
    rw [Set.mem_ofPred_eq, e i hi, FMS.cone3])
  refine ⟨valuationPrimesMulVecLin, L2F.ext (funext fun t => ?_)⟩
  rw [U.stepEqIio y valuationPrimesMulVecLin, L2F.left]
  exact biInf_congr fun r _ => (hΦ Unit (x.step r)).2 _ fun i hi => by rw [e i hi]; rfl
/-- 选取J满足valPrimes -/
theorem UFActCls.subEqLim {O:I → FamInter K G} {P Q:FamInter K G} (U:UFActCls 𝒰 O P) {s:Set I} (hs:s ∈ 𝒰)
    (j: ∀ i ∈ s, ZApp Q.a (O i).a): ∃ J:ZApp Q.a P.a,
      (∀ ι [Fintype ι] (S:Q.M.Sub ι) (T: ∀ i, (O i).M.Sub ι), (∀ i (hi:i ∈ s), T i = (j i hi).hom.app ι S) →
        J.hom.app ι S = U.cls ι T) ∧
      ∀ (x:Q.M.F) (y: ∀ i, (O i).M.F), (∀ i (hi:i ∈ s), y i = (j i hi).lmIff x) →
        valPrimes 𝒰 y ∧ J.lmIff x = U.lim y := by
  obtain ⟨Φ, logAbs, app, lmIff⟩ := appSub4 U.toLieRk (fun i => (O i).one) hs (fun i hi => (j i hi).hom)
    fun i hi => (j i hi).logAbs
  exact ⟨⟨Φ, logAbs, fun g ι _ => U.app43 (fun i hi => (j i hi).hom.app ι) (Φ.app ι) (app ι) g
    fun i hi => (j i hi).zMod_5 g ι⟩, app, lmIff⟩
/-- 选取j满足valPrimes -/
theorem isCoprimeE {O P:FamInter K G} (U:UFActCls 𝒰 (fun _ => O) P) (c:I → G) (ρ:G →* G)
    (hc: ∀ g, ∀ᶠ n in (𝒰:Filter I), c n*g*(c n)⁻¹ = ρ g) :
    ∃ j:ZApp O.a (P.a.comp ρ), ∀ x, valPrimes 𝒰 (N := fun _ => O.M) (fun n => O.a.smul (c n) x) ∧
      j.lmIff x = U.lim fun n => O.a.smul (c n) x := by
  obtain ⟨Φ, logAbs, app, lmIff⟩ := appSub4 U.toLieRk (fun _ => O.one) univ_mem (fun n _ => O.a.hom (c n))
    fun n _ => O.a.rank_hom_app (c n)
  refine ⟨⟨Φ, logAbs, fun g ι _ A => ?_⟩, fun x => lmIff x _ fun _ _ => rfl⟩
  rw [app ι _ _ fun _ _ => rfl, app ι A _ fun _ _ => rfl]
  refine (U.clsE ?_).trans (U.act (ρ g) ι _).symm
  filter_upwards [hc g] with n hn
  rw [← O.a.mul, ← O.a.mul, ← hn, inv_mul_cancel_right]
end APF.ResGeo.BiInfLeRec
end
end

/- P.M26448 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.BiInfLeRec
open RMA CAT0
variable {K:Type} [Field K] {G:Type} [Group G]
/-- 推出Set.Ici n∈hyperfilter ℕ -/
theorem iciHyperfilter (n:ℕ):Set.Ici n ∈ hyperfilter ℕ := Nat.hyperfilter_le_atTop (mem_atTop n)
section LaxHom
variable {O:ℕ → FamInter K G} (d: ∀ n, ZCom (O n).a (O (n+1)).a)
/-- 由Nat.leRec构造isHomEqMat -/
def isHomEqMat {n m:ℕ} (h:n ≤ m):ZCom (O n).a (O m).a :=
  Nat.leRec (motive := fun m _ => ZCom (O n).a (O m).a) (ZApp.reflA _).valPolyLe (fun k _ D => D.trans (d k)) h
/-- 按定义，把lmIff化为x -/
theorem leEqX (n:ℕ) (x):(isHomEqMat d (le_refl n)).lmIff x = x := by
  rw [isHomEqMat, Nat.leRec_self]; rfl
/-- 由isHomEqMat推得leSucc3 -/
theorem leSucc3 {n m:ℕ} (h:n ≤ m) (x) :
    (isHomEqMat d (h.trans m.le_succ)).lmIff x = (d m).lmIff ((isHomEqMat d h).lmIff x) := by
  rw [isHomEqMat, Nat.leRec_succ (h1 := h)]; rfl
/-- 对m归纳，把x m化为lmIff -/
theorem leBaseEq {n:ℕ} {x: ∀ m, (O m).M.F} (hx: ∀ m ≥ n, x (m+1) = (d m).lmIff (x m)) {m:ℕ} (h:n ≤ m) :
    x m = (isHomEqMat d h).lmIff (x n) := by
  induction m, h using Nat.le_induction with
  | base => rw [leEqX]
  | succ m h ih => rw [leSucc3 d h, ← ih, hx m h]
/-- 由le_induction推得leSuccE -/
theorem leSuccE {n m:ℕ} (h:n+1 ≤ m) (x) :
    (isHomEqMat d (n.le_succ.trans h)).lmIff x = (isHomEqMat d h).lmIff ((d n).lmIff x) := by
  induction m, h using Nat.le_induction with
  | base => rw [leEqX, leSucc3 d (le_refl n), leEqX]
  | succ m h ih => rw [leSucc3 d h, ← ih, leSucc3 d (n.le_succ.trans h)]
end LaxHom
/-- 改写证使lmIff与lmIff相等 -/
theorem evalEqTotalDeg (O:ℕ → FamInter K G) (d: ∀ n, ZCom (O n).a (O (n+1)).a) :
    ∃ (Ω:FamInter K G) (l: ∀ n, ZCom (O n).a Ω.a), (∀ n x, (l (n+1)).lmIff ((d n).lmIff x) = (l n).lmIff x) ∧
      ∀ (n:ℕ) (x y: ∀ m, (O m).M.F) (t:ℝ),
        (∀ m ≥ n, x (m+1) = (d m).lmIff (x m) ∧ y (m+1) = (d m).lmIff (y m) ∧ cPair (x m) (y m) = t) →
        cPair ((l n).lmIff (x n)) ((l n).lmIff (y n)) = t := by
  obtain ⟨Ω, ⟨U⟩⟩ := exOfSg (hyperfilter ℕ) O
  choose l hl using fun n => U.valEqLim2 (iciHyperfilter n) fun m (h:n ≤ m) => isHomEqMat d h
  refine ⟨Ω, l, fun n x => ?_, fun n x y t h => ?_⟩
  · obtain ⟨y, hy⟩ := appEqRel (α := fun m => (O m).M.F) (Set.Ici n) fun m h => (isHomEqMat d h).lmIff x
    rw [(hl n x y hy).2]
    exact (hl (n+1) _ y fun m h => (hy m (n.le_succ.trans h)).trans (leSuccE d h x)).2
  · obtain ⟨matrixAddBoundGt, ex⟩ := hl n (x n) x fun m => leBaseEq d fun k hk => (h k hk).1
    obtain ⟨ty, eyA⟩ := hl n (y n) y fun m => leBaseEq d fun k hk => (h k hk).2.1
    rw [ex, eyA]
    refine tendsto_nhds_unique (U.toLieRk.tendstoGtLim (fun m => (O m).one) matrixAddBoundGt ty) (tendsto_const_nhds.congr' ?_)
    filter_upwards [iciHyperfilter n] with m hm using (h m hm).2.2.symm
section Ext
variable {S:ℕ → MetDep K G} (E: ∀ n, Ext (S n) (S (n+1)))
/-- 由Nat.leRec构造ext118 -/
def ext118 {n m:ℕ} (h:n ≤ m):Ext (S n) (S m) :=
  Nat.leRec (motive := fun m _ => Ext (S n) (S m)) (Ext.reflA _) (fun k _ D => D.trans (E k)) h
/-- 把ext118化为Ext.reflA -/
theorem leEqExt (n:ℕ):ext118 E (le_refl n) = Ext.reflA _ := Nat.leRec_self _ _
/-- 把ext118化为trans -/
theorem leSucc4 {n m:ℕ} (h:n ≤ m):ext118 E (h.trans m.le_succ) = (ext118 E h).trans (E m) :=
  Nat.leRec_succ _ _ h
/-- 对m归纳，把ext118化为trans -/
theorem leSucc2 {n m:ℕ} (h:n+1 ≤ m):ext118 E (n.le_succ.trans h) = (E n).trans (ext118 E h) := by
  induction m, h using Nat.le_induction with
  | base => rw [leEqExt, leSucc4 E (le_refl n), leEqExt]; rfl
  | succ m h ih => rw [leSucc4 E h, leSucc4 E (n.le_succ.trans h), ih]; rfl
end Ext
/-- 化简证使i'与i'相等 -/
theorem extEqApp (S:ℕ → MetDep K G) (E: ∀ n, Ext (S n) (S (n+1))) :
    ∃ (T:MetDep K G) (l: ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n+1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n+1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A := by
  obtain ⟨P, ⟨U⟩⟩ := exOfSg (hyperfilter ℕ) fun m => (S m).src
  obtain ⟨P', ⟨U'⟩⟩ := exOfSg (hyperfilter ℕ) fun m => (S m).tgt
  obtain ⟨D, grA, lmIff⟩ := U.toLieRk.lim11 (fun m => (S m).src.one) U'.toLieRk fun m => (S m).d.toLaxHom
  have zMod_5: ∀ g ι [Fintype ι] A, D.app ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.app ι A) := fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [U.act, U'.act, grA, ZCom.zMod_5]
  choose j app lim using fun n => U.subEqLim (iciHyperfilter n) fun m (h:n ≤ m) => (ext118 E h).i
  choose j' app' lim' using fun n => U'.subEqLim (iciHyperfilter n) fun m (h:n ≤ m) => (ext118 E h).i'
  have comm: ∀ n x, D.mapF ((j n).lmIff x) = (j' n).lmIff ((S n).d.lmIff x) := fun n x => by
    obtain ⟨y, hy⟩ := appEqRel (α := fun m => (S m).src.M.F) (Set.Ici n) fun m h => (ext118 E h).i.lmIff x
    obtain ⟨valuationPrimesMulVecLin, e⟩ := lim n x y hy
    rw [e, lmIff y valuationPrimesMulVecLin]
    exact (lim' n _ _ fun m h => by rw [hy m h]; exact (ext118 E h).comm x).2.symm
  refine ⟨⟨P, P', ⟨D, zMod_5⟩⟩, fun n => ⟨j n, j' n, comm n⟩, fun n => ⟨fun ι _ A => ?_, fun ι _ A => ?_⟩⟩
  · obtain ⟨T, hT⟩ := appEqRel (α := fun m => (S m).src.M.Sub ι) (Set.Ici n)
      fun m h => (ext118 E h).i.hom.app ι A
    exact (app (n+1) ι _ T fun m h => by rw [hT m (n.le_succ.trans h), leSucc2 E h]; rfl).trans
      (app n ι A T hT).symm
  · obtain ⟨T, hT⟩ := appEqRel (α := fun m => (S m).tgt.M.Sub ι) (Set.Ici n)
      fun m h => (ext118 E h).i'.hom.app ι A
    exact (app' (n+1) ι _ T fun m h => by rw [hT m (n.le_succ.trans h), leSucc2 E h]; rfl).trans
      (app' n ι A T hT).symm
end APF.ResGeo.BiInfLeRec
end
end

/- P.M08945 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.DistLePos
open RMA CAT0
variable {K:Type} [Field K] {G:Type} [Group G]
section StepLog
variable {M:FMS.{0} K} {b b':M.F} {c:ℕ → BinFm.TSmul M} (hc: ∀ n, ZClip b b' (n+1) (c n))
include hc
/-- 改写证极限为零 -/
theorem tendstoGtDist13:Tendsto (fun n:ℕ => dist (((n+1:ℕ):ℝ≥0)⁻¹ • (c n).z) b) atTop (𝓝 0) := by
  have lim := ((tendsto_const_div_atTop_nhds_zero_nat (√M.mass)).add (L2F.tendstoGtDist2 b)).comp
    (tendsto_add_atTop_nat 1)
  rw [add_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hc n).filterLeDist n.succ_ne_zero) lim
/-- 由mul_zero推得tendstoGtTop72 -/
theorem tendstoGtTop72 (h:L2F.IsOpp b b') (x:M.F) :
    Tendsto (fun n => cPair ((c n).valPolyLe.mapF x) b) atTop (𝓝 (cPair x b)) ∧
      Tendsto (fun n => cPair ((c n).valPolyLe.mapF x) b') atTop (𝓝 (-cPair x b)) := by
  have lim := (tendstoGtDist13 hc).const_mul (2*radius x)
  rw [mul_zero] at lim
  have evalMemMul: ∀ n, |cPair ((c n).valPolyLe.mapF x) b-cPair x b| ≤ 2*radius x*dist (((n+1:ℕ):ℝ≥0)⁻¹ • (c n).z) b ∧
      |cPair ((c n).valPolyLe.mapF x) b' - -cPair x b| ≤ 2*radius x*dist (((n+1:ℕ):ℝ≥0)⁻¹ • (c n).z) b := fun n => by
    set δ:ℝ≥0 := ((n+1:ℕ):ℝ≥0)⁻¹
    have h₁ := abs_le.1 (matLeDist2 ((c n).valPolyLe.mapF x) (δ • (c n).z) b)
    have h₂ := abs_le.1 (matLeDist2 ((c n).valPolyLe.mapF x) (δ • (c n).z') b')
    have h₃ := abs_le.1 (matLeDist2 x (δ • (c n).z) b)
    have h₄ := (((c n).topA.smul δ).sEqStep _).1 ((c n).topA.smulStepH (sE31 (c n) x) δ)
    have h₅:cPair ((c n).valPolyLe.mapF x) (δ • (c n).z) = cPair x (δ • (c n).z) := by
      rw [matE2, matE2, (c n).lawEq]
    rw [(hc n).dist_le' h] at h₂
    rw [(c n).valPolyLe.matIdEq3] at h₁ h₂
    exact ⟨abs_le.2 ⟨by linarith [h₁.2, h₃.1], by linarith [h₁.1, h₃.2]⟩,
      abs_le.2 ⟨by linarith [h₂.2, h₃.2], by linarith [h₂.1, h₃.1]⟩⟩
  exact ⟨tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (evalMemMul n).1) lim),
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (evalMemMul n).2) lim)⟩
/-- 化简比较dist的取值 -/
theorem distBd216 (h:L2F.IsOpp b b') {N:FMS.{0} K} {g:FMS.LaxHom M N} {V':N.F} (hg:FMS.TopSuccLe g b V')
    (n:ℕ) (x y:M.F):dist (g.mapF x) (g.mapF y) ≤ dist ((c n).valPolyLe.mapF x) ((c n).valPolyLe.mapF y) := by
  obtain rfl := topBdEq hg h
  have factor := fun w => (hc n).clipStepEq n.succ_ne_zero g hg.topA (hg.lowE w).le (hg.comapBdL w)
  rw [← factor x, ← factor y]
  simpa using g.lipschitzWith2.dist_le_mul _ _
end StepLog
/-- 双向比较得FMS.TopSuccLe D V W -/
theorem topBd2 {M N P:FMS.{0} K} {g:FMS.LaxHom M N} {D:FMS.LaxHom M P} {V:M.F} {V':N.F} {W:P.F}
    (hg:FMS.TopSuccLe g V V') (topA:L2F.IsOpp (D.mapF V) W) (comapBdL: ∀ x, L2F.stepCan (D.mapF V) W (D.mapF x))
    (lowE: ∀ x, cPair (D.mapF x) (D.mapF V) = cPair x V)
    (le: ∀ x y, dist (g.mapF x) (g.mapF y) ≤ dist (D.mapF x) (D.mapF y)):FMS.TopSuccLe D V W := by
  refine ⟨topA, comapBdL, lowE, fun x y => ?_⟩
  have box: ∀ (r:ℝ≥0) w, D.mapF (APF.RMA.box (r • V) w) = (APF.RMA.box (D.mapF w) (r • D.mapF V)) := fun r w => by
    rw [boxMidEqL, D.contContEq, D.contContEq2]
    rw [D.contContEq2, matE2, matE2, lowE]
  have ge:dist (D.mapF x) (D.mapF y) ≤ dist (g.mapF x) (g.mapF y) := ge_of_tendsto' (hg.dist_eq x y) fun r => by
    rw [← (topA.smul r).distBd (topA.smulStepH (comapBdL x) r) (topA.smulStepH (comapBdL y) r), ← box, ← box]
    simpa using D.lipschitzWith2.dist_le_mul _ _
  rw [le_antisymm ge (le x y)]
  exact hg.dist_eq x y
/-- 选取T满足FMS.TopSuccLe -/
theorem exExtSrc (S:MetDep K G) (b b':S.src.M.F) (h:L2F.IsOpp (S.d.lmIff b) (S.d.lmIff b'))
    (hb: ∀ g, S.src.a.smul g b = b) (hb': ∀ g, S.src.a.smul g b' = b') :
    ∃ (T:MetDep K G) (E:Ext S T) (c:ZCom S.src.a T.src.a), FMS.TopSuccLe c.toLaxHom b (E.i.lmIff b') ∧
      (∀ x, L2F.stepCan b b' x → c.lmIff x = E.i.lmIff x) ∧
      ∀ x, cPair (S.d.lmIff x) (S.d.lmIff b) ≤ cPair x b → L2F.stepCan (S.d.lmIff b) (S.d.lmIff b') (S.d.lmIff x) →
        T.d.lmIff (c.lmIff x) = E.i'.lmIff (S.d.lmIff x) := by
  have ho:L2F.IsOpp b b' := matMatBd S.d.toLaxHom h
  choose c hc using fun n:ℕ => exComapInvInv ho n.succ_ne_zero
  obtain ⟨T, ⟨E⟩⟩ := exDiagAct (hyperfilter ℕ) S
  have one: ∀ _:ℕ, S.src.M.mass = 1 := fun _ => S.src.one
  obtain ⟨D, grA, lmIff⟩ := E.U.cls2 one Set.univ univ_mem fun n _ => (c n).valPolyLe
  have valuationPrimesMulVecLin := fun x => (lmIff x (fun n => (c n).valPolyLe.mapF x) fun _ _ => rfl).1
  have lim := fun x => (lmIff x (fun n => (c n).valPolyLe.mapF x) fun _ _ => rfl).2
  have zMod_5: ∀ g ι [Fintype ι] (A:S.src.M.Sub ι),
      D.app ι ((S.src.a.hom g).app ι A) = (T.src.a.hom g).app ι (D.app ι A) := fun g ι _ A => by
    rw [grA ι A _ fun _ _ => rfl, E.act]
    symm
    refine (grA ι _ _ fun n _ => ?_).symm
    obtain ⟨hz, hz'⟩ := (hc n).isLocRingId ho S.src.a g (hb g) (hb' g)
    exact (app33 (c n) S.src.a g hz hz' ι A).symm
  have fix: ∀ x, L2F.stepCan b b' x → D.mapF x = E.i.lmIff x := fun x hx => by
    rw [lim, E.lim6]
    exact congrArg _ (funext fun n => xE69 (c n) ((hc n).comapBdL x hx))
  have prod: ∀ x, cPair (D.mapF x) (E.i.lmIff b) = cPair x b ∧ cPair (D.mapF x) (E.i.lmIff b') = -cPair x b := fun x => by
    rw [lim, E.lim6, E.lim6]
    exact ⟨tendsto_nhds_unique (E.U.tendstoGtLim one (valuationPrimesMulVecLin x) (valPrimes.const b))
        ((tendstoGtTop72 hc ho x).1.mono_left Nat.hyperfilter_le_atTop),
      tendsto_nhds_unique (E.U.tendstoGtLim one (valuationPrimesMulVecLin x) (valPrimes.const b'))
        ((tendstoGtTop72 hc ho x).2.mono_left Nat.hyperfilter_le_atTop)⟩
  have topA:L2F.IsOpp (E.i.lmIff b) (E.i.lmIff b') := (cone5 _ _).2 ho
  rw [← fix b ho.constSmul] at prod topA
  obtain ⟨N, g, V', hg⟩ := S.src.M.exExTriv b
  refine ⟨T, E.toExt, ⟨D, zMod_5⟩, ?_, fix, fun x hip hx => ?_⟩
  · refine topBd2 hg topA (fun x => (topA.sEqStep _).2 ?_) (fun x => (prod x).1) fun x y => ?_
    · rw [(prod x).1, (prod x).2, add_neg_cancel]
    · rw [lim, lim]
      exact ge_of_tendsto' (E.U.tendstoGtDist one (valuationPrimesMulVecLin x) (valuationPrimesMulVecLin y)) fun n => distBd216 hc ho hg n x y
  · refine (congrArg T.d.lmIff (lim x)).trans ?_
    rw [E.lim5 (valuationPrimesMulVecLin x), E.lim4]
    exact congrArg _ (funext fun n => (hc n).clipStepEq n.succ_ne_zero S.d.toLaxHom h hip hx)
/-- 选取O满足FMS.TopSuccLe -/
theorem exZFix (O:FamInter K G) (V:O.M.F) (hV: ∀ g, O.a.smul g V = V) :
    ∃ (O':FamInter K G) (c:ZCom O.a O'.a) (V':O'.M.F),
      FMS.TopSuccLe c.toLaxHom V V' ∧ ∀ g, O'.a.smul g V' = V' := by
  obtain ⟨N, d, V', a', grA, zMod_5, fix, -⟩ := O.M.exSub V ⟨O.a.toAction, O.a.rank_hom_app⟩ hV
  exact ⟨⟨N, ⟨a'.toAction, a'.logAbs⟩, d.eNNRealLeMetric.trans O.one⟩, ⟨d, zMod_5⟩, V', grA, fix⟩
end APF.ResGeo.DistLePos
end
end

/- P.M48901 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {G:Type} [Group G] {p:ℕ} [Fact p.Prime]
/-- 取值为(tendstoE ι).choose -/
def approx (p:ℕ) [Fact p.Prime] (ι:ℕ ↪ ℕ):ℕ → evGL p := (tendstoE ι).choose
/-- Ar19含E及E' -/
structure Ar19 (ι:ℕ ↪ ℕ) (S T:MetDep K (evGL p)) where
  E:Ext S T
  E':Ext S (T.rkBd (valEqOne7 p ι))
  hMatEqT: ∀ x y t, (∀ᶠ n in atTop, cPair (S.src.a.smul (approx p ι n) x) y = t) → cPair (E'.i.lmIff x) (E.i.lmIff y) = t
  hMatEqT2: ∀ x y t, (∀ᶠ n in atTop, cPair (S.tgt.a.smul (approx p ι n) x) y = t) → cPair (E'.i'.lmIff x) (E.i'.lmIff y) = t
/-- 验证approxEqMod -/
private theorem approxEqMod (ι:ℕ ↪ ℕ) (v): ∀ᶠ n in atTop, (approx p ι n).1 v = zMod14 ι v :=
  (tendstoE ι).choose_spec.1 v
/-- 核验点与超平面中的approx -/
private theorem approx2 (ι:ℕ ↪ ℕ) {φ} (h:NZFS p φ): ∀ᶠ n in atTop, toLinOnePt (approx p ι n) φ = finsuppDom ι φ :=
  (tendstoE ι).choose_spec.2.1 φ h
/-- 最终满足积条件 -/
private theorem approxE (ι:ℕ ↪ ℕ) (g) :
    ∀ᶠ n in atTop, approx p ι n*g*(approx p ι n)⁻¹ = valEqOne7 p ι g := (tendstoE ι).choose_spec.2.2.1 g
/-- 逐点得∃T,Nonempty (Ar19 ι S T) -/
theorem logBd8 (ι:ℕ ↪ ℕ) (S:MetDep K (evGL p)): ∃ T, Nonempty (Ar19 ι S T) := by
  obtain ⟨T, ⟨E⟩⟩ := exDiagAct (hyperfilter ℕ) S
  have conj := fun g => Nat.hyperfilter_le_atTop (approxE (p := p) ι g)
  obtain ⟨j, hj⟩ := BiInfLeRec.isCoprimeE ⟨E.U, E.act⟩ (approx p ι) (valEqOne7 p ι) conj
  obtain ⟨j', hj'⟩ := BiInfLeRec.isCoprimeE ⟨E.U', E.act'⟩ (approx p ι) (valEqOne7 p ι) conj
  have comm: ∀ x, T.d.lmIff (j.lmIff x) = j'.lmIff (S.d.lmIff x) := fun x => by
    rw [(hj x).2, (hj' _).2, E.lim5 (hj x).1]
    exact congrArg _ (funext fun n => S.d.zModEq _ x)
  refine ⟨T, ⟨E.toExt, ⟨j, j', comm⟩, fun x y t h => ?_, fun x y t h => ?_⟩⟩
  · rw [(hj x).2, E.lim6]
    exact tendsto_nhds_unique (E.U.tendstoGtLim (fun _ => S.src.one) (hj x).1 (valPrimes.const y))
      (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop (h.mono fun _ e => e.symm)))
  · rw [(hj' x).2, E.lim4]
    exact tendsto_nhds_unique (E.U'.tendstoGtLim (fun _ => S.tgt.one) (hj' x).1 (valPrimes.const y))
      (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop (h.mono fun _ e => e.symm)))
section NumGenus3
variable {ι:ℕ ↪ ℕ} {O P:FamInter K (evGL p)} (i:ZApp O.a P.a) (j:ZApp O.a (P.a.comp (valEqOne7 p ι)))
  (h: ∀ x y t, (∀ᶠ n in atTop, cPair (O.a.smul (approx p ι n) x) y = t) → cPair (j.lmIff x) (i.lmIff y) = t)
include h
/-- 由单调性得j.lmIff x=i.lmIff y -/
private theorem prodMonoEq {x y} (e: ∀ᶠ n in atTop, O.a.smul (approx p ι n) x = y):j.lmIff x = i.lmIff y := by
  have prod := h x y (radius y^2) (e.mono fun n hn => by rw [hn, matEqPow])
  obtain ⟨n, hn⟩ := e.exists
  have norm:radius x = radius y := hn ▸ (coneE4 _ _ x).symm
  have sq := intIoi (j.lmIff x) (i.lmIff y)
  rw [prod, ZApp.lmIff, ZApp.lmIff, coneE4, coneE4, norm] at sq
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (sq.trans (by ring)))
/-- 由prodMonoEq推得eqvRkBd2 -/
private theorem eqvRkBd2 (X:PHM O.a):(X.topNull j).Eqv ((X.topNull i).rkBd ι) := by
  constructor
  · refine prodMonoEq i j h ((approxEqMod ι (e p 0)).mono fun n hn => ?_)
    rw [X.smul_F _ _ (valNeZero3 0), hn]
  · refine prodMonoEq i j h ((approx2 ι (evMono (p := p) 0)).mono fun n hn => ?_)
    exact (X.smul_H _ _ (evMono 0)).trans (congrArg X.H hn)
end NumGenus3
/-- 改写核对cPair的等式 -/
private theorem mat552 {M:FMS.{0} K} (a:Action G M) (g:G) (x y:M.F) :
    cPair (a.smul g x) y = cPair x (a.smul g⁻¹ y) := by
  conv_lhs => rw [← Action.xId9 (a := a) y, ← mul_inv_cancel g, Action.mul47]
  exact mat20 _ _ _ _
namespace Ar19
variable {ι:ℕ ↪ ℕ} {S T:MetDep K (evGL p)} (σ:Ar19 ι S T)
/-- 核验点与超平面中的topNull -/
theorem comapMap2 (X:PHM S.src.a):(X.topNull σ.E'.i).Eqv ((X.topNull σ.E.i).rkBd ι) :=
  eqvRkBd2 σ.E.i σ.E'.i σ.hMatEqT X
/-- 核验点与超平面中的topNull -/
theorem eqvRkBd (X:PHM S.tgt.a):(X.topNull σ.E'.i').Eqv ((X.topNull σ.E.i').rkBd ι) :=
  eqvRkBd2 σ.E.i' σ.E'.i' σ.hMatEqT2 X
/-- 用hvAux推出L2F.PairingsAt -/
theorem appA2 (X:PHM S.src.a) (n:ℕ) (A:S.src.M.Sub Unit)
    (h: ∀ v ψ, coordFn p n v = 0 → NZFS p ψ → ψ v ≠ 0 → L2F.PairingsAt (X.F v) (X.H ψ) A) (v ψ)
    (hvAux:coordFn p (ι n) v = 0) (hψ:NZFS p ψ) (h':ψ v ≠ 0) :
    L2F.PairingsAt ((X.topNull σ.E.i).F v) ((X.topNull σ.E.i).H ψ) (σ.E'.i.hom.app Unit A) := by
  have ne:v ≠ 0 := fun e => h' (by rw [e, map_zero])
  have zero: ∀ᶠ m in atTop, cPair (S.src.a.smul (approx p ι m) (L2F.ofLatEl A)) (X.F v) = 0 ∧
      cPair (S.src.a.smul (approx p ι m) (L2F.ofLatEl A)) (X.H ψ) = 0 := by
    filter_upwards [approx2 ι (evMono (p := p) n)] with m hm
    rw [mat552, mat552, X.smul_F _ _ ne, X.smul_H _ _ hψ]
    refine X.mat184 (.inr (evMono n)) h ?_ (hψ.toLinOnePt _) ?_
    · rw [← finsuppLapply, ← hm] at hvAux
      exact hvAux
    · exact fun e => h' ((congrArg ψ (LinearEquiv.symm_apply_apply _ v)).symm.trans e)
  rw [L2F.PairingsAt, ← coneEqApp2 _ (σ.E'.i.logAbs Unit), PHM.nullEq3, PHM.nullEq2]
  exact (congrArg₂ (· + ·) (σ.hMatEqT _ _ 0 (zero.mono fun _ e => e.1))
    (σ.hMatEqT _ _ 0 (zero.mono fun _ e => e.2))).trans (add_zero 0)
end Ar19
/-- 由hom和logAbs构造extRkBd -/
def ZApp.extRkBd {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N} (i:ZApp (a.comp (rankLeMinpoly p)) b) :
    ZApp a (b.comp (rankLeMinpoly p)) where
  hom := i.hom
  logAbs := i.logAbs
  zMod_5 g ι _ S := by
    have h := i.zMod_5 (rankLeMinpoly p g) ι S
    simp only [Action.comp, starEqV] at h
    exact h
/-- 组合Ext数据得到extRkBd -/
def Ext.extRkBd {S T:MetDep K (evGL p)} (E:Ext (S.rkBd (rankLeMinpoly p)) T):Ext S (T.rkBd (rankLeMinpoly p)) :=
  ⟨E.i.extRkBd, E.i'.extRkBd, E.comm⟩
/-- 选取O满足FMS.TopSuccLe -/
theorem exZFix (O:FamInter K G) (V:O.M.F) (hV: ∀ g, O.a.smul g V = V) :
    ∃ (O':FamInter K G) (c:ZCom O.a O'.a) (V':O'.M.F),
      FMS.TopSuccLe c.toLaxHom V V' ∧ ∀ g, O'.a.smul g V' = V' := DistLePos.exZFix O V hV
/-- 验证c.mapF满足L2F.IsOpp -/
theorem topDist {M N:FMS.{0} K} {c:FMS.LaxHom M N} {V V'} (h:FMS.TopSuccLe c V V') {x x':M.F}
    (ho:L2F.IsOpp x x') (hk:L2F.stepCan x x' V):L2F.IsOpp (c.mapF x) (c.mapF x') ∧
      L2F.stepCan (c.mapF x) (c.mapF x') (c.mapF V) ∧ L2F.stepCan (c.mapF x) (c.mapF x') V' := DistLePos.topDist h ho hk
/-- 选取T满足FMS.TopSuccLe -/
theorem exExtSrc (S:MetDep K G) (b b':S.src.M.F) (h:L2F.IsOpp (S.d.lmIff b) (S.d.lmIff b'))
    (hb: ∀ g, S.src.a.smul g b = b) (hb': ∀ g, S.src.a.smul g b' = b') :
    ∃ (T:MetDep K G) (E:Ext S T) (c:ZCom S.src.a T.src.a), FMS.TopSuccLe c.toLaxHom b (E.i.lmIff b') ∧
      (∀ x, L2F.stepCan b b' x → c.lmIff x = E.i.lmIff x) ∧
      ∀ x, cPair (S.d.lmIff x) (S.d.lmIff b) ≤ cPair x b → L2F.stepCan (S.d.lmIff b) (S.d.lmIff b') (S.d.lmIff x) →
        T.d.lmIff (c.lmIff x) = E.i'.lmIff (S.d.lmIff x) := DistLePos.exExtSrc S b b' h hb hb'
/-- 使lmIff与lmIff相等 -/
theorem evalEqTotalDeg (O:ℕ → FamInter K G) (d: ∀ n, ZCom (O n).a (O (n+1)).a) :
    ∃ (Ω:FamInter K G) (l: ∀ n, ZCom (O n).a Ω.a), (∀ n x, (l (n+1)).lmIff ((d n).lmIff x) = (l n).lmIff x) ∧
      ∀ (n:ℕ) (x y: ∀ m, (O m).M.F) (t:ℝ),
        (∀ m ≥ n, x (m+1) = (d m).lmIff (x m) ∧ y (m+1) = (d m).lmIff (y m) ∧ cPair (x m) (y m) = t) →
        cPair ((l n).lmIff (x n)) ((l n).lmIff (y n)) = t := BiInfLeRec.evalEqTotalDeg O d
/-- 使i'与i'相等 -/
theorem extEqApp (S:ℕ → MetDep K G) (E: ∀ n, Ext (S n) (S (n+1))) :
    ∃ (T:MetDep K G) (l: ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n+1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n+1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A :=
  BiInfLeRec.extEqApp S E
end APF.ResGeo
end
end

/- P.M34642 -/
section
open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace APF.ResGeo.Top
open RMA
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M:FMS.{0} K} {a:Action (evGL p) M} {Q:SubFlag a}
/-- 由haveI构造suppLeUniv -/
def suppLeUniv (Q:SubFlag a) (B:smSMon p):M.F := haveI:Nonempty M.F := ⟨0⟩; Classical.epsilon (BotCases Q B)
variable {B B' C:smSMon p} {ξ:M.F} {d:FpSpace p}
/-- 推出BotCases Q B (suppLeUniv Q B) -/
theorem epsilonSpec (Q:SubFlag a) (B:smSMon p) [FiniteDimensional (ZMod p) B]:BotCases Q B (suppLeUniv Q B) :=
  Classical.epsilon_spec (cardNeZero Q B)
variable (hQ:Q.AtTopHQ)
include hQ
/-- 推出suppLeUniv Q⊥=0 -/
theorem botEqZero5:suppLeUniv Q ⊥ = 0 := (epsilonSpec Q ⊥).isomorphicA hQ .bot
/-- 把suppLeUniv化为APF.RMA.box -/
theorem epsilonIsomorphicEq [FiniteDimensional (ZMod p) B] (hd:d ∉ B):suppLeUniv Q (evNIdl d ⊔ B) = (APF.RMA.box (Q.F d) (suppLeUniv Q B)) :=
  (epsilonSpec Q _).isomorphicA hQ ((epsilonSpec Q B).step hd)
/-- 推出suppLeUniv Q (evNIdl d)=Q.F d -/
theorem finModEq2 (hd:d ≠ 0):suppLeUniv Q (evNIdl d) = Q.F d := by
  simpa [botEqZero5 hQ] using epsilonIsomorphicEq hQ (B := ⊥) (d := d) (by simpa using hd)
/-- 把数乘化为suppLeUniv -/
theorem toLinMap3 (g:evGL p) (B:smSMon p) [FiniteDimensional (ZMod p) B] :
    a.smul g (suppLeUniv Q B) = suppLeUniv Q (B.map g.1.toLinearMap) := ((epsilonSpec Q B).map g).isomorphicA hQ (epsilonSpec Q _)
/-- 用秩计算半径平方 -/
theorem powEqRk3 (B:smSMon p) [FiniteDimensional (ZMod p) B]:radius (suppLeUniv Q B)^2 = sNeMass Q*finrank (ZMod p) B :=
  (epsilonSpec Q B).powEqRk hQ
/-- 线性组合估计差的上界 -/
theorem matBd213 [FiniteDimensional (ZMod p) B] (le:C ≤ B) {t:ℝ} (ht: ∀ u ∈ B, u ≠ 0 → t ≤ cPair ξ (Q.F u)) :
    cPair ξ (suppLeUniv Q C)-t*finrank (ZMod p) C ≤ cPair ξ (suppLeUniv Q B)-t*finrank (ZMod p) B := by
  refine submFgIffFinDim (P := fun D => _ ≤ cPair ξ (suppLeUniv Q D)-t*finrank (ZMod p) D) le le_rfl
    fun D d hD hd hd' ih => ?_
  have := finiteDimensional_of_le hD
  rw [epsilonIsomorphicEq hQ hd', rk9 hd']
  linarith [matBd ξ (Q.F d) (suppLeUniv Q D), ht d hd (dNeZero hd')]
/-- 双向比较，将cPair化为积 -/
theorem matEqRk2 [FiniteDimensional (ZMod p) B] (le:C ≤ B) :
    cPair (suppLeUniv Q C) (suppLeUniv Q B) = sNeMass Q*finrank (ZMod p) C := by
  have := finiteDimensional_of_le le
  have lines := (epsilonSpec Q B).rkModMem hQ
  have up := matBd213 hQ le lines
  rw [matEqPow, powEqRk3 hQ] at up
  rw [matE]
  exact le_antisymm (by linarith) ((epsilonSpec Q C).rkBd24 fun u hu => lines u (le hu))
/-- 用cPair控制积 -/
theorem rkLeMat [FiniteDimensional (ZMod p) B] [FiniteDimensional (ZMod p) B'] (le:C ≤ B) (le':C ≤ B') :
    sNeMass Q*finrank (ZMod p) C ≤ cPair (suppLeUniv Q B) (suppLeUniv Q B') := by
  have up := matBd213 hQ le' (t := 0) fun u _ hu => matE (Q.F u) _ ▸ (epsilonSpec Q B).valNonneg140 hu
  rw [matE, matEqRk2 hQ le] at up
  linarith
/-- 对s归纳传递L2F.stepCan条件 -/
theorem coord8 {n n':M.F} (h:L2F.IsOpp n n') (hk: ∀ i, L2F.stepCan n n' (Q.F (e p i))) (s:Finset ℕ) :
    L2F.stepCan n n' (suppLeUniv Q (coordA p s)) := by
  induction s using Finset.induction_on with
  | empty => rw [coordEqBot, botEqZero5 hQ]; exact h.iffStepComm.2 (evalIff_2 _ _)
  | insert i s hi ih =>
    rw [coord6, epsilonIsomorphicEq hQ (mt coordIff2.1 hi)]
    exact h.stepA (hk i) ih
omit hQ in
/-- 推出G.IsBalancedAt 0 (Q.F (e p i)) -/
theorem eqNeFix {G:PHM a} (h:Q.AtTopH3 G) (i:ℕ):G.IsBalancedAt 0 (Q.F (e p i)) := by
  obtain rfl | hi := eq_or_ne i 0
  · exact h.1
  have fix:Equiv.swap 1 i 0 = 0 := Equiv.swap_apply_of_ne_of_ne zero_ne_one hi.symm
  have exMatFull := (cone4 (a.hom (sgZMod5 p 1 i)) (a.rank_hom_app _ Unit)).2 h.2
  rw [← Action.smul, ← Action.smul, ← Action.smul, G.smul_F _ _ (valNeZero3 0), G.smul_H _ _ (evMono 0),
    Q.subgroupZMod_4 _ _ (valNeZero3 1)] at exMatFull
  have form:toLinOnePt (sgZMod5 p 1 i) (coordFn p 0) = coordFn p 0 := by rw [sgZMod5, sgZMod10, fix]
  rw [toLinOnePt] at form
  rwa [form, sgZMod5, sgZMod9, sgZMod9, fix, Equiv.swap_apply_left] at exMatFull
end APF.ResGeo.Top
end
end
