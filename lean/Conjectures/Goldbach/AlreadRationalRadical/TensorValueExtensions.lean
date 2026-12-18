import Conjectures.Goldbach.AlreadRationalRadical.ParallelogramBounds
import Conjectures.Goldbach.AlreadRationalRadical.BinaryFormCoordinates
import Conjectures.Goldbach.AlreadRationalRadical.TensorPowerValues

/-! 将张量取值延拓到新标记上，用原标记下的加权取值给出上界。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M97326 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.ILeSqLe
open RMA CAT0
section Space
variable {X:Type} [MetricSpace X] [CAT0 X]
/-- 线性组合得proj (closure D) u∈L -/
theorem projL {D L:Set X} (hC:ClNonemp (closure D)) (hL:IsClosed L) (u:X)
    (h: ∀ y ∈ D, ∃ y' ∈ D, y' ∈ L ∧ dist u y' ≤ dist u y):proj (closure D) u ∈ L := by
  obtain ⟨hp, angle⟩ := projLeDist hC u
  set p := proj (closure D) u
  obtain ⟨y, hy, lim⟩ := mem_closure_iff_seq_limit.1 hp
  choose y' hD hL' opTgt using fun n => h (y n) (hy n)
  have small:Tendsto (fun n => √(dist u (y n)^2-dist u p^2)) atTop (𝓝 0) := by
    have := (((tendsto_const_nhds (x := u)).dist lim).pow 2).sub_const (dist u p^2) |>.sqrt
    simpa using this
  refine hL.mem_of_tendsto (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) ?_ small))
    (.of_forall hL')
  intro n
  refine Real.le_sqrt_of_sq_le ?_
  have h₁ := angle _ (subset_closure (hD n))
  have h₂ := pow_le_pow_left₀ dist_nonneg (opTgt n) 2
  rw [dist_comm (y' n)]
  linarith
end Space
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X]
/-- 环化简，把幂化为差 -/
theorem distEqProj {K:Set X} (h:ClNonemp K) (hs: ∀ (a:ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z:X) :
    dist z (proj K z)^2 = radius z^2-radius (proj K z)^2 := by
  rw [intIoi, (proj6 h hs z).1]; ring
/-- 归纳得l.foldr APF.RMA.box 0∈K -/
theorem foldrK {K:Set X} (h0:(0:X) ∈ K) (hb: ∀ x ∈ K, ∀ y ∈ K, (APF.RMA.box x y) ∈ K) {l:List X}
    (hl: ∀ x ∈ l, x ∈ K):l.foldr APF.RMA.box 0 ∈ K := by
  induction l with
  | nil => exact h0
  | cons a l ih => exact hb _ (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))
/-- 对e归纳求l.foldr的值 -/
theorem foldrE {K:Set X} (h:SmulInfixl K) {l l':List X} (e:l.Perm l') (hl: ∀ x ∈ l, x ∈ K) :
    l.foldr APF.RMA.box 0 = l'.foldr APF.RMA.box 0 := by
  induction e with
  | nil => rfl
  | cons a _ ih => simp only [List.foldr_cons, ih fun x hx => hl x (by simp [hx])]
  | swap a b l =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hr := foldrK h.zero h.box fun x (hx:x ∈ l) => hl x (by simp [hx])
    simp only [List.foldr_cons]
    rw [← h.elimA hb ha hr, ← h.elimA ha hb hr, boxMidEqL a b]
  | trans e₁ _ ih₁ ih₂ => exact (ih₁ hl).trans (ih₂ fun x hx => hl x (e₁.mem_iff.2 hx))
/-- 要求存在K满足有界条件 -/
def OrderDualH (x:ℕ → X) (p:X):Prop := ∀ N i, ∃ K:Set X, ClNonemp K ∧ (∀ (a:ℝ≥0), ∀ y ∈ K, a • y ∈ K) ∧
  (∀ j ≤ N, j ≠ i → x j ∈ K) ∧ proj K (x i) = p
variable {x:ℕ → X} {p:X} {r:ℝ}
/-- 化简得dist (x i) p≤r -/
theorem OrderDualH.filterLeDist (h:OrderDualH x p) (hr: ∀ i, radius (x i) ≤ r) (i:ℕ):dist (x i) p ≤ r := by
  obtain ⟨K, hK, hs, -, e⟩ := h 0 i
  obtain ⟨y, hy⟩ := hK.ne
  exact e ▸ (distBd14 hK (x i) (by simpa using hs 0 y hy)).trans (hr i)
/-- 用r^2/(n+1)控制幂 -/
theorem OrderDualH.eNNRealLeBall (h:OrderDualH x p) (hr: ∀ i, radius (x i) ≤ r) (n:ℕ) :
    dist (distUnder x n) p^2 ≤ r^2/(n+1) := by
  refine distLePow9 n (fun i _ => h.filterLeDist hr i) fun i _ => ?_
  obtain ⟨K, hK, -, hx, e⟩ := h i (i+1)
  have := (projLeDist hK (x (i+1))).2 _ (kMem4 hK.convex i fun j hj => hx j hj (by omega))
  rw [e] at this
  rw [dist_comm _ p, dist_comm p (x _), dist_comm _ (x _)]
  linarith
variable [Nonempty X]
/-- 化简证清分母证明toNNRealId -/
private theorem toNNRealId (N:ℕ):(∀ i ∈ Finset.range (N+1), (0:ℝ) ≤ 1/(N+1:ℝ)) ∧
    ∑ _i ∈ Finset.range (N+1), 1/(N+1:ℝ) = 1 :=
  ⟨fun _ _ => by positivity, by simp; field_simp⟩
/-- 分类时用和控制cPair -/
private theorem OrderDualH.matBd258 (h:OrderDualH x p) (hr: ∀ i, radius (x i) ≤ r) (N:ℕ) {i:ℕ} (hi:i ≤ N) :
    cPair (x i) (distInter (Finset.range (N+1)) (fun _ => 1/(N+1:ℝ)) x) ≤
      cPair p (distInter (Finset.range (N+1)) (fun _ => 1/(N+1:ℝ)) x)+2*r^2/(N+1) := by
  obtain ⟨w₀, w₁⟩ := toNNRealId N
  obtain ⟨K, hK, hs, hx, e⟩ := h N i
  have hp:p ∈ K := e ▸ projMem hK _
  set β := distInter (Finset.range (N+1)) (fun _ => 1/(N+1:ℝ)) x
  set β' := distInter (Finset.range (N+1)) (fun _ => 1/(N+1:ℝ)) (Function.update x i p)
  have mem:β' ∈ K := kMem3 _ _ _ w₀ w₁ hK fun j hj => by
    by_cases hji:j = i
    · simpa [hji] using hp
    · simpa [hji] using hx j (by simpa [Nat.lt_succ_iff] using hj) hji
  have opTgt:dist β β' ≤ r/(N+1) := by
    refine (distBd58 _ _ _ w₀ w₁ _).trans ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (by simp; omega), Function.update_self, mul_comm,
      mul_one_div]
    gcongr
    exact h.filterLeDist hr i
  have val7:radius p ≤ r := by
    have h₁ := distEqProj hK hs (x i)
    rw [e] at h₁
    exact (le_of_sq_le_sq (by nlinarith [sq_nonneg (dist (x i) p)]) (valNN _)).trans (hr i)
  have r₀:0 ≤ r := (valNN _).trans val7
  have h₁ := (proj6 hK hs (x i)).2 _ mem
  have h₂ := (matLeDist (x i) β β').trans (mul_le_mul (hr i) opTgt dist_nonneg r₀)
  have h₃ := (matLeDist p β' β).trans (mul_le_mul val7 (dist_comm β β' ▸ opTgt) dist_nonneg r₀)
  rw [e] at h₁
  have:2*r^2/(N+1) = r*(r/(N+1))+r*(r/(N+1)) := by ring
  linarith
/-- 逐项时用2*r^2/(N+1)控制幂 -/
theorem OrderDualH.distLePow31 (h:OrderDualH x p) (hr: ∀ i, radius (x i) ≤ r) (N:ℕ) :
    dist (distInter (Finset.range (N+1)) (fun _ => 1/(N+1:ℝ)) x) p^2 ≤ 2*r^2/(N+1) := by
  obtain ⟨w₀, w₁⟩ := toNNRealId N
  obtain ⟨low, self⟩ := sumEqPow _ _ x w₀ w₁
  have const: ∀ c:ℝ, ∑ _i ∈ Finset.range (N+1), 1/(N+1:ℝ)*c = c := fun c => by
    rw [← Finset.sum_mul, w₁, one_mul]
  set β := distInter (Finset.range (N+1)) (fun _ => 1/(N+1:ℝ)) x
  have h₁:radius β^2 ≤ cPair p β+2*r^2/(N+1) := by
    rw [← self, ← const (cPair p β+_)]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (h.matBd258 hr N (by simpa [Nat.lt_succ_iff] using hi)) (w₀ i hi)
  have h₂:radius p^2 ≤ cPair β p := by
    refine le_trans (le_of_eq ?_) (low p)
    rw [← const (radius p^2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨K, hK, hs, -, e⟩ := h N i
    rw [← e, (proj6 hK hs (x i)).1]
  rw [intIoi, matE p β] at *
  linarith
/-- 化简证明tendstoGtRange -/
theorem OrderDualH.tendstoGtRange (h:OrderDualH x p) (hr: ∀ i, radius (x i) ≤ r) :
    Tendsto (fun N:ℕ => distInter (Finset.range (N+1)) (fun _ => 1/(N+1:ℝ)) x) atTop (𝓝 p) := by
  have small:Tendsto (fun N:ℕ => √(2*r^2/(N+1))) atTop (𝓝 0) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2*r^2)).sqrt
    simpa [div_eq_mul_inv] using this
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (h.distLePow31 hr N)) small)
end APF.ResGeo.ILeSqLe
end
end

/- P.M46753 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.CastNonneg
open RMA FMS SMS SMS.Sub
variable {K:Type} [Field K] {M N:FMS.{0} K} {ι:Type} [Fintype ι] {a b:M.F}
/-- 要求U.sub3 e≤U -/
def Read2 (a b:M.F) (e:M.toSMS.saEnd):Prop := e*e = e ∧ ∀ U, L2F.PairingsAt a b U → U.sub3 e ≤ U
/-- 要求S.sub3 e≤S -/
def SATopIdem (a b:M.F) (S:M.Sub ι):Prop := ∀ e, Read2 a b e → S.sub3 e ≤ S
/-- 验证渐近几何的SATopIdem -/
theorem sub142:SATopIdem a b (⊥ : M.Sub ι) := fun e _ => (subEqBot5 e).le
/-- 推出SATopIdem a b (S⊔T) -/
theorem SATopIdem.smEqTop {S T:M.Sub ι} (hS:SATopIdem a b S) (hT:SATopIdem a b T):SATopIdem a b (S ⊔ T) := fun e he =>
  (lSupEq e S T).trans_le (sup_le_sup (hS e he) (hT e he))
/-- 推出SATopIdem a b (U.colImage v) -/
theorem scalarColImage2 (v:ι → K) {U:M.Sub Unit} (hU:L2F.PairingsAt a b U):SATopIdem a b (U.colImage v) := fun e he =>
  (subtySubmEq e _ U).trans_le (monoE _ (he.2 U hU))
/-- 选取e满足Read2 -/
theorem topEqStep3 (h:L2F.IsOpp a b) (t:ℝ): ∃ e, Read2 a b e ∧ sub3 e ⊤ = a.step t := by
  have comm:L2F.TopConst (fun _:Unit => a) fun _ => b := ⟨fun _ => h, fun _ _ => ⟨h.constSmul, h.constConst⟩⟩
  obtain ⟨C, cell, comapBdL⟩ := comm.cellIff
  obtain ⟨e, -, inter, -, image, midNumbers⟩ := smsLeS C
  have measGt:MeasurableSet {p:Unit → ℝ | t ≤ p ()} := measurableSet_le measurable_const (measurable_pi_apply ())
  refine ⟨e _, ⟨?_, fun U hU => (midNumbers U).1 (comapBdL U fun _ => hU) _ measGt⟩, (image _ measGt).trans (cell () t).1⟩
  rw [← inter _ _ measGt measGt, Set.inter_self]
/-- 逐点，将交写作sub31值 -/
theorem memImEq {c c':M.Sub Unit} (h:c' ≤ c) {e:M.toSMS.saEnd} (he:e*e = e)
    (image:sub3 e ⊤ = c') {S T:M.Sub ι} (hS:S.sub3 e ≤ S) (hT:T.sub3 e ≤ T) :
    sub31 h ι S ⊓ sub31 h ι T = sub31 h ι (S ⊓ T) := by
  have mem: ∀ {x:ι → M.W}, x ∈ (c'.pow ι).1 ↔ ∀ i, e.1 (x i) = x i := by
    intro x
    simp only [evalSm3, ← image, subIff15 he, forall_const]
  have idem: ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  have negLeNegTransLt:sub31 h ι T ≤ sub31 h ι (T ⊓ c.pow ι ⊔ c'.pow ι) :=
    (iffSupLeIffIffLeft h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right))
  refine le_antisymm ((inf_le_inf_left _ negLeNegTransLt).trans ?_) ((sub31 h ι).mono.map_inf_le S T)
  rw [← leInfSubmSysEq h le_sup_right, iffSupLeIffIffLeft]
  rintro x ⟨⟨hxS, hxTAux⟩, hxc⟩
  obtain ⟨t, ⟨ht, -⟩, β, hβ, rfl⟩ := Submodule.mem_sup.1 hxTAux
  have low:(fun i => e.1 ((t+β) i)) ∈ (c'.pow ι).1 := mem.2 fun i => idem _
  have statement_eq_proof_type:(t+β-fun i => e.1 ((t+β) i)) = t-fun i => e.1 (t i) := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, map_add, mem.1 hβ i, add_sub_add_right_eq_sub]
  refine Submodule.mem_sup.2 ⟨_, ⟨⟨sub_mem hxS (iffSub2.1 hS _ hxS), ?_⟩,
    sub_mem hxc (spanBd2 h low)⟩, _, low, sub_add_cancel _ _⟩
  rw [statement_eq_proof_type]
  exact sub_mem ht (iffSub2.1 hT _ ht)
/-- 逐项证核对sub32对秩的影响 -/
theorem mulOneAEq (h:L2F.IsOpp a b) (C:M.AntiD) (hC: ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ t, C.c j = a.step t)
    {S T:M.Sub ι} (hS:SATopIdem a b S) (hT:SATopIdem a b T):rank (C.sub32 ι S ⊓ C.sub32 ι T) = rank (S ⊓ T) := by
  have hReadE: ∀ j, ∃ e, Read2 a b e ∧ sub3 e ⊤ = C.c j := fun j => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    · exact ⟨1, ⟨mul_one 1, fun U _ => (aId4 U).le⟩, aId4 ⊤⟩
    · exact ⟨0, ⟨mul_zero 0, fun U _ => (botE U).trans_le bot_le⟩, botE ⊤⟩
    · exact topEqStep3 h t
  rw [← C.valPolyLe.rank_app ι (S ⊓ T), ← inf_idem (C.valPolyLe.app ι (S ⊓ T))]
  refine (C.mulOneAEq S T).trans (Eq.trans ?_ (C.mulOneAEq _ _).symm)
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨e, he, image⟩ := hReadE j.succ
  rw [inf_idem, memImEq _ he.1 image (hS e he) (hT e he)]
/-- 选取N满足TopSuccLe -/
theorem exSub8 (a:M.F): ∃ (N:FMS.{0} K) (d:LaxHom M N) (a':N.F), TopSuccLe d a a' ∧
    ∀ b, L2F.IsOpp a b → ∀ (ι:Type) [Fintype ι] (S T:M.Sub ι), SATopIdem a b S → SATopIdem a b T →
      d.app ι (S ⊔ T) = d.app ι S ⊔ d.app ι T := by
  obtain ⟨C, 𝒰, N, U, a', -, hC, -, grA, -⟩ := ufLeTop M a (AppD.triv Unit M) fun _ => rfl
  refine ⟨N, _, a', grA, fun b h ι _ S T hS hT => ?_⟩
  set d := U.valPolyLe fun i => (C i).valPolyLe
  have meet:rank (d.app ι S ⊓ d.app ι T) = rank (S ⊓ T) := by
    rw [U.idealInc8, U.idealInc8, ← U.idealInc2, U.idealInc3]
    exact (congrArg _ (funext fun i => mulOneAEq h (C i) (hC i) hS hT)).trans (tendstoGtEqC _)
  refine (RLat.aEqB3 ((d.app ι).mono.le_map_sup S T) ?_).symm
  have := rankinf (d.app ι S) (d.app ι T)
  rw [subCardEq, subCardEq, d.rank_app]
  rw [meet, d.rank_app, d.rank_app] at this
  linarith [rankinf S T]
/-- 用外延性，将rank值化为rank U -/
theorem scalarNeIff {v:ι → K} (hvAux:v ≠ 0) (U:M.Sub Unit):rank (M := M) (U.colImage v) = rank U := by
  classical
  obtain ⟨i, hi⟩: ∃ i, v i ≠ 0 := Function.ne_iff.1 hvAux
  refine subInfBotEq (comapSmEqBot (s := Matrix.of fun _ k => if k = i then (v i)⁻¹ else 0) ?_) U
  ext
  simp [Matrix.mul_apply, inv_mul_cancel₀ hi]
/-- 分情形，把d.app化为colImage -/
theorem scalarIm11 (d:LaxHom M N) (v:ι → K) (U:M.Sub Unit):d.app ι (U.colImage v) = (d.app Unit U).colImage v := by
  refine (RLat.aEqB3 (L := N.Sub ι) (d.map_le _ U) ?_).symm
  rcases eq_or_ne v 0 with rfl | hvAux
  · rw [show (Matrix.of fun i (_:Unit) => (0:ι → K) i) = 0 from rfl, matEqBot, matEqBot, d.subEqBot9]
  · exact ((d.rank_app ι _).trans ((scalarNeIff hvAux U).trans ((d.rank_app Unit U).symm.trans (scalarNeIff hvAux _).symm))).le
section Sum
variable {d:LaxHom M N} (sup: ∀ S T:M.Sub ι, SATopIdem a b S → SATopIdem a b T → d.app ι (S ⊔ T) = d.app ι S ⊔ d.app ι T)
include sup
/-- 构造SATopIdem所需见证 -/
theorem scalarIm12 {κ:Type} [Fintype κ] (v:κ → ι → K) {U:κ → M.Sub Unit} (hU: ∀ i, L2F.PairingsAt a b (U i)) :
    SATopIdem a b (⨆ i, (U i).colImage (v i):M.Sub ι) ∧
      d.app ι (⨆ i, (U i).colImage (v i)) = ⨆ i, ((d.app Unit (U i)).colImage (v i):N.Sub ι) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ:Finset κ) using Finset.induction_on with
  | empty => exact ⟨sub142, d.subEqBot9⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact ⟨(scalarColImage2 _ (hU i)).smEqTop ih.1, by rw [sup _ _ (scalarColImage2 _ (hU i)) ih.1, ih.2, scalarIm11]⟩
end Sum
section smCompletion
variable {d:LaxHom M N} {a':N.F} (grA:TopSuccLe d a a') (h:L2F.IsOpp a b)
include grA h
/-- 渐近几何中有d.mapF b=a' -/
theorem topDistEq:d.mapF b = a' := by
  have topA:L2F.IsOpp (d.mapF a) (d.mapF b) :=
    d.supComm h (L2F.dist50 _ _ _ ((matE _ _).trans ((grA.lowE b).trans (matE _ _))))
  exact grA.topA.equivEqZero (grA.comapBdL b) grA.topA.constConst (Eq.trans topA.symm (Eq.symm grA.topA.symm))
/-- 改写证mapF与box换序 -/
theorem topMatIdEq {y:M.F} (hy:L2F.stepCan a b y):d.mapF (APF.RMA.box y b) = (APF.RMA.box (d.mapF y) a') := by
  rw [d.contContEq, topDistEq grA h]
  rw [topDistEq grA h, grA.topA.mat61 (grA.comapBdL y), grA.lowE, h.mat61 hy]
end smCompletion
/-- 比较rank第2个输入 -/
theorem smsSub7 {a b b':M.F} (h:L2F.IsOpp a b) (h':L2F.IsOpp a b') {ρ κ κ':Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x:κ → M.F) (y:κ' → M.F) (hx: ∀ i, L2F.stepCan a b (x i) ∧ L2F.stepCan a b' (x i))
    (hy: ∀ k, L2F.stepCan a b (y k) ∧ L2F.stepCan a b' (y k)) (v:κ → ρ → K) (v':κ' → ρ → K)
    (α:κ → ℝ) (β:κ' → ℝ) :
    rank (M := M) ((⨆ i, colImage (v i) ((x i).step (α i))) ⊔ (⨆ k, colImage (v' k) ((APF.RMA.box (y k) b).step (β k)))) =
    rank (M := M) ((⨆ i, colImage (v i) ((x i).step (α i))) ⊔ (⨆ k, colImage (v' k) ((APF.RMA.box (y k) b').step (β k)))) := by
  obtain ⟨N, d, a', grA, sup⟩ := exSub8 a
  have read: ∀ c, L2F.IsOpp a c → (∀ i, L2F.stepCan a c (x i)) → (∀ k, L2F.stepCan a c (y k)) →
      rank (M := M) ((⨆ i, colImage (v i) ((x i).step (α i))) ⊔ (⨆ k, colImage (v' k) ((APF.RMA.box (y k) c).step (β k)))) =
      rank (M := N) ((⨆ i, colImage (v i) ((d.mapF (x i)).step (α i))) ⊔
        (⨆ k, colImage (v' k) ((APF.RMA.box (d.mapF (y k)) a').step (β k)))) := fun c hc cardBd4 grpOverEqSpan => by
    obtain ⟨hAdd51, e₁⟩ := scalarIm12 (sup c hc ρ) v fun i => cardBd4 i (α i)
    obtain ⟨hSupStep, e₂⟩ := scalarIm12 (sup c hc ρ) v' fun k => hc.stepA (grpOverEqSpan k) hc.constConst (β k)
    rw [← d.rank_app, sup c hc ρ _ _ hAdd51 hSupStep, e₁, e₂]
    simp only [← d.stepEqApp, topMatIdEq grA hc (grpOverEqSpan _)]
  rw [read b h (fun i => (hx i).1) fun k => (hy k).1, read b' h' (fun i => (hx i).2) fun k => (hy k).2]
end APF.ResGeo.CastNonneg
end
end

/- P.M26162 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace Sr2
universe u
section Action
variable {R:Type} [CommRing R] {W:Type u} [AddCommGroup W] [Module R W] {ι κ μ:Type}
/-- 推出arAct W t x k=∑i,t k i•x i -/
theorem arEqSum [Fintype ι] (t:Matrix κ ι R) (x:ι → W) (k:κ):arAct W t x k = ∑ i, t k i • x i := rfl
/-- 逐点核对arAct的等式 -/
theorem arActE [Fintype ι] [Fintype κ] (s:Matrix μ κ R) (t:Matrix κ ι R) (x:ι → W) :
    arAct W (s*t) x = arAct W s (arAct W t x) := by
  funext m
  simp only [arEqSum, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
/-- 逐点，将arAct值化为x -/
theorem arEqEval [Fintype ι] [DecidableEq ι] (x:ι → W):arAct W (1:Matrix ι ι R) x = x := by
  funext i
  simp []
/-- 逐点证arAct保持加法 -/
theorem arAct5 [Fintype ι] (s t:Matrix κ ι R) (x:ι → W):arAct W (s+t) x = arAct W s x+arAct W t x := by
  funext k
  simp [arEqSum, add_smul, Finset.sum_add_distrib]
/-- 逐点证arAct为零 -/
theorem arEqZero [Fintype ι] (x:ι → W):arAct W (0:Matrix κ ι R) x = 0 := by
  funext k
  simp []
end Action
/-- 取mat287为v i -/
def mat287 {R ι:Type} (v:ι → R):Matrix ι Unit R := fun i _ => v i
/-- 推出t*mat287 v=mat287 (t.mulVec v) -/
theorem mat540 {R ι κ:Type} [CommRing R] [Fintype ι] (t:Matrix κ ι R) (v:ι → R) :
    t*mat287 v = mat287 (t.mulVec v) := rfl
section Sub
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ]
omit [Fintype ι] in
/-- 用外延性得A=B -/
theorem sId6 {A B:M.Sub ι} (h: ∀ x, x ∈ A.1 ↔ x ∈ B.1):A = B := Subtype.ext (Submodule.ext h)
/-- 用存在性刻画x -/
theorem addIff3 {A B:M.Sub ι} {x:ι → M.W}:x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y+z = x :=
  Submodule.mem_sup
/-- 用arAct刻画x∈(B.comap t).1 -/
theorem sysActIff {t:Matrix κ ι R} {B:M.Sub κ} {x:ι → M.W} :
    x ∈ (B.comap t).1 ↔ arAct M.W t x ∈ B.1 := Iff.rfl
/-- 化简证属于(U.pow ι).1的判据 -/
theorem evalSm3 {U:M.Sub Unit} {x:ι → M.W}:x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ => x i) ∈ U.1 := by
  simp only [SMS.Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
  rfl
/-- 算术度数中幂为顶元 -/
theorem subEqTop15:(⊤ : M.Sub Unit).pow ι = ⊤ := top_le_iff.1 fun _ _ => evalSm3.2 fun _ => trivial
/-- 推出(A.map t).map s=A.map (s*t) -/
theorem hIdL (s:Matrix μ κ R) (t:Matrix κ ι R) (A:M.Sub ι):(A.map t).map s = A.map (s*t) := by
  refine sId6 fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, arActE s t x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (arActE s t x).symm⟩
/-- 按定义，将map值化为A -/
theorem matEqS [DecidableEq ι] (A:M.Sub ι):A.map (1:Matrix ι ι R) = A := by
  refine sId6 fun z => ⟨?_, fun hz => ⟨z, hz, arEqEval z⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [arEqEval]
/-- 将comap值化为A -/
theorem comapIffVal4 [DecidableEq ι] (A:M.Sub ι):A.comap (1:Matrix ι ι R) = A :=
  sId6 fun z => by rw [sysActIff, arEqEval]
/-- 算术度数中逆像为顶元 -/
theorem subEqTop2 (t:Matrix κ ι R):(⊤ : M.Sub κ).comap t = ⊤ := top_le_iff.1 fun _ _ => trivial
/-- 逐点得arAct M.W t x∈(U.pow κ).1 -/
theorem arActMem11 {U:M.Sub Unit} (t:Matrix κ ι R) {x:ι → M.W} (hx:x ∈ (U.pow ι).1) :
    arAct M.W t x ∈ (U.pow κ).1 := by
  refine evalSm3.2 fun k => ?_
  have:(fun _:Unit => arAct M.W t x k) = ∑ i, t k i • fun _:Unit => x i := by
    funext _
    simp [arEqSum]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (evalSm3.1 hx i)
/-- 推出x∈(U.pow Unit).1↔x∈U.1 -/
theorem iffAr {U:M.Sub Unit} {x:Unit → M.W}:x ∈ (U.pow Unit).1 ↔ x ∈ U.1 :=
  evalSm3.trans ⟨fun h => h (), fun h _ => h⟩
/-- arAct属于(U.pow ι).1 -/
theorem arActMem9 {U:M.Sub Unit} (v:ι → R) {x:Unit → M.W} (hx:x ∈ U.1) :
    arAct M.W (mat287 v) x ∈ (U.pow ι).1 := arActMem11 _ (iffAr.2 hx)
end Sub
/-- 要求规定ArH的条件 -/
structure ArH {R ι κ:Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s:Matrix κ ι R) (r:Matrix ι κ R) (c:ι → R) (d:Matrix Unit ι R):Prop where
  bijectiveKer:s*r = 1
  hValueEqZero_4:s*mat287 c = 0
  fueterPolyaConjectureStatement:r*s+mat287 c*d = 1
namespace ArH
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s:Matrix κ ι R} {r:Matrix ι κ R} {c:ι → R} {d:Matrix Unit ι R}
/-- 按定义证映射保持ArH -/
theorem ofReal3 {R':Type} [CommRing R'] (f:R →+* R') (h:ArH s r c d) :
    ArH (s.map f) (r.map f) (fun i => f (c i)) (d.map f) where
  bijectiveKer := by rw [← Matrix.map_mul, h.bijectiveKer, Matrix.map_one _ f.map_zero f.map_one]
  hValueEqZero_4 := by
    have:mat287 (fun i => f (c i)) = (mat287 c).map f := rfl
    rw [this, ← Matrix.map_mul, h.hValueEqZero_4, Matrix.map_zero _ f.map_zero]
  fueterPolyaConjectureStatement := by
    have:mat287 (fun i => f (c i)) = (mat287 c).map f := rfl
    rw [this, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ f.map_add, h.fueterPolyaConjectureStatement,
      Matrix.map_one _ f.map_zero f.map_one]
/-- 推出arAct M.W s (arAct M.W r y)=y -/
theorem arEqY4 (h:ArH s r c d) (y:κ → M.W):arAct M.W s (arAct M.W r y) = y := by
  rw [← arActE, h.bijectiveKer, arEqEval]
/-- 改写证arAct为零 -/
theorem arEqZero3 (h:ArH s r c d) (z:Unit → M.W):arAct M.W s (arAct M.W (mat287 c) z) = 0 := by
  rw [← arActE, h.hValueEqZero_4, arEqZero]
/-- 将arAct值化为x -/
theorem arEqX4 (h:ArH s r c d) {x:ι → M.W} (hx:arAct M.W s x = 0) :
    arAct M.W (mat287 c) (arAct M.W d x) = x := by
  have := arAct5 (r*s) (mat287 c*d) x
  rw [h.fueterPolyaConjectureStatement, arEqEval, arActE, arActE, hx, map_zero, zero_add] at this
  exact this.symm
variable (U:M.Sub Unit)
/-- 推出(U.pow ι⊓Y.comap s).map s=Y -/
theorem comapEqSub (h:ArH s r c d) {Y:M.Sub κ} (hY:Y ≤ U.pow κ):(U.pow ι ⊓ Y.comap s).map s = Y := by
  refine sId6 fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx.2
  · refine ⟨arAct M.W r y, ⟨arActMem11 r (hY hy), ?_⟩, h.arEqY4 y⟩
    exact sysActIff.2 ((h.arEqY4 y).symm ▸ hy)
/-- 用交与并展开pow -/
theorem scalarEqSm (h:ArH s r c d) (B:M.Sub κ) (u:κ → R) :
    U.pow ι ⊓ (B ⊔ U.colImage u).comap s = (U.pow ι ⊓ B.comap s) ⊔ U.colImage (r.mulVec u) := by
  have hs: ∀ z, arAct M.W s (arAct M.W (mat287 (r.mulVec u)) z) = arAct M.W (mat287 u) z := fun z => by
    rw [← mat540, arActE, h.arEqY4]
  refine sId6 fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, hx'⟩
    obtain ⟨b, hb, _, ⟨z, hz, rfl⟩, hsum⟩ := addIff3.1 (sysActIff.1 hx')
    refine addIff3.2 ⟨x-arAct M.W (mat287 (r.mulVec u)) z, ⟨?_, ?_⟩, _, ⟨z, hz, rfl⟩, sub_add_cancel _ _⟩
    · exact Submodule.sub_mem _ hx (arActMem9 _ hz)
    · change arAct M.W s _ ∈ B.1
      rw [map_sub, hs, ← hsum]
      exact (add_sub_cancel_right b _).symm ▸ hb
  · obtain ⟨y, ⟨hy, hy'⟩, _, ⟨z, hz, rfl⟩, rfl⟩ := addIff3.1 hx
    refine ⟨Submodule.add_mem _ hy (arActMem9 _ hz), ?_⟩
    change arAct M.W s _ ∈ (B ⊔ U.colImage u).1
    rw [map_add]
    exact addIff3.2 ⟨_, hy', _, ⟨z, hz, (hs z).symm⟩, rfl⟩
/-- 把交化为并 -/
theorem algEqI (h:ArH s r c d) {Z:M.Sub ι} (hZImpl:Z ≤ U.pow ι) :
    U.pow ι ⊓ (Z.map s).comap s = Z ⊔ U.colImage c := by
  refine sId6 fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, z, hz, htLeRk⟩
    have hkerAux:arAct M.W s (x-z) = 0 := by rw [map_sub, htLeRk, sub_self]
    have hd:arAct M.W d (x-z) ∈ U.1 := iffAr.1 (arActMem11 d (Submodule.sub_mem _ hx (hZImpl hz)))
    exact addIff3.2 ⟨z, hz, x-z, ⟨_, hd, h.arEqX4 hkerAux⟩, add_sub_cancel _ _⟩
  · obtain ⟨z, hz, _, ⟨w, hw, rfl⟩, rfl⟩ := addIff3.1 hx
    refine ⟨Submodule.add_mem _ (hZImpl hz) (arActMem9 _ hw), z, hz, ?_⟩
    have := h.arEqZero3 (M := M) w
    rw [map_add]
    exact (add_zero _).symm.trans (congrArg _ this.symm)
end ArH
section Rel
variable {R:Type} [CommRing R] {ι κ:Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s:Matrix κ ι R} {r:Matrix ι κ R} {c:ι → R} {d:Matrix Unit ι R}
/-- 改写得M.rel (A⊔B) B=M.rel A B -/
theorem relEqReal16 (M:MSys.{u} R) (A B:M.toSMS.Sub ι):M.rel (A ⊔ B) B = M.rel A B := by
  have := M.rel_map (1:Matrix ι ι R) A B
  rwa [matEqS, comapIffVal4] at this
/-- 改写证逆像保持M.rel -/
theorem ArH.rel54 (h:ArH s r c d) (M:MSys.{u} R) (U:M.toSMS.Sub Unit) {Y:M.toSMS.Sub κ}
    (hY:Y ≤ U.pow κ) (B:M.toSMS.Sub κ) :
    M.rel (U.pow ι ⊓ Y.comap s) (U.pow ι ⊓ B.comap s) = M.rel Y B := by
  have h1 := M.rel_map s (U.pow ι ⊓ Y.comap s) B
  rw [h.comapEqSub U hY, relEqReal16] at h1
  rw [h1, ← M.rel_inf, ← M.rel_inf _ (B.comap s), ← inf_inf_distrib_left, inf_assoc]
/-- 线性组合，将FMS.rank化为和 -/
theorem ArH.comapEqSub2 (h:ArH s r c d) (M:FMS.{u} R) (hc:Fintype.card ι = Fintype.card κ+1)
    (T:M.Sub κ):FMS.rank (M := M) (T.comap s) = FMS.rank T+M.mass := by
  have key: ∀ T:M.Sub κ, FMS.rank (M := M) (T.comap s) =
      FMS.rank T+FMS.rank (M := M) (SMS.Sub.comap s (⊥ : M.Sub κ)) := fun T => by
    have hmapAux := h.comapEqSub (⊤ : M.Sub Unit) (Y := T) (le_top.trans subEqTop15.ge)
    rw [subEqTop15, top_inf_eq] at hmapAux
    have hkerAux:T.comap s ⊓ SMS.Sub.comap s ⊥ = SMS.Sub.comap s ⊥ :=
      inf_eq_right.2 fun x hx => (bot_le: ⊥ ≤ T) hx
    rw [FMS.rankMapKer s (T.comap s), hmapAux, hkerAux]
  have htop := key ⊤
  rw [subEqTop2, FMS.rankmass, FMS.rankmass, hc] at htop
  rw [key T]
  push_cast at htop
  linarith
end Rel
end Sr2
end APF
end
end

/- P.M54500 -/
section
open Finset Filter Topology
namespace APF.SpaceAt
variable {P Z Ω:Type} [Fintype Ω]
/-- 用求和定义eNNRealLeBall -/
noncomputable def eNNRealLeBall (F:TensVal P) (w:Ω → ℝ) (σ:Ω → Z → P) (x:LabTens (P ⊕ Z)):ℝ :=
  ∑ ω, w ω*(F.comapSm (Sum.elim id (σ ω))).val x
variable (F:TensVal P) {w:Ω → ℝ} (σ:Ω → Z → P)
/-- 推出0≤eNNRealLeBall F w σ x -/
theorem valNonneg114 (hw: ∀ ω, 0 ≤ w ω) (x:LabTens (P ⊕ Z)):0 ≤ eNNRealLeBall F w σ x :=
  sum_nonneg fun ω _ => mul_nonneg (hw ω) (TensVal.valNonneg3 _ x)
section finite
variable [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
/-- 核对labT对eNNRealLeBall的影响 -/
theorem poly20 (x:LabTens (P ⊕ Z)):eNNRealLeBall F w σ (labT (push x.y x.T) id) = eNNRealLeBall F w σ x :=
  sum_congr rfl fun ω _ => congrArg (w ω * ·) ((F.comapSm (Sum.elim id (σ ω))).push' x.y x.T id)
/-- 逐项，将eNNRealLeBall化为和 -/
theorem poly32 {X Y:P ⊕ Z → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S:(∀ v, X v) → ℚ}
    {T:(∀ v, Y v) → ℚ} (hS:S ≠ 0) (hT:T ≠ 0) :
    eNNRealLeBall F w σ (labT (tensKron S T) id) = eNNRealLeBall F w σ (labT S id)+eNNRealLeBall F w σ (labT T id) := by
  simp only [eNNRealLeBall, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun ω _ => congrArg (w ω * ·) (TensVal.mul _ S T id hS hT)
/-- 逐点证eNNRealLeBall为零 -/
theorem valEqZero305:eNNRealLeBall F w σ (labT (fun _:P ⊕ Z → Unit => 1) id) = 0 := by
  refine sum_eq_zero fun ω _ => ?_
  have := (F.comapSm (Sum.elim id (σ ω))).mvPE (A := Unit) (id:P ⊕ Z → P ⊕ Z)
  have e:eqTens (A := Unit) (univ:Finset (P ⊕ Z)) = fun _ => 1 := funext fun z => by simp [eqTens]
  rw [e, Fintype.card_unit, Nat.cast_one, Real.log_one, mul_zero] at this
  rw [this, mul_zero]
/-- 比较val第1参数的影响 -/
theorem polyBd45 [Inhabited P] {X:Type} [Fintype X] (f:Z → X → ℚ) (W:(P ⊕ Z → X) → ℚ) (s:Z → P) :
    F.val (labT (valSr.cjA f W) id) ≤ F.val (labT W (Sum.elim id s)) := by
  refine le_trans ?_ (F.rkBd (S := valSr.natEqQ Z (valSr.cjA f W)) (elimEquiv f W) (Sum.elim id s))
  exact F.valNonnegNeIffLe (Sum.elim id s) (valSr.cjA f W) (valSr.natEqQ Z (valSr.cjA f W)) (fun _ _ => 1) (fun _ a => a)
    (fun z => by rw [prod_const_one, one_mul]; rfl) id
/-- 用eNNRealLeBall控制F.val -/
theorem polyBd62 [Inhabited P] (hw: ∀ ω, 0 ≤ w ω) (hw1: ∑ ω, w ω = 1) {X:Type} [Fintype X]
    (f:Z → X → ℚ) (W:(P ⊕ Z → X) → ℚ):F.val (labT (valSr.cjA f W) id) ≤ eNNRealLeBall F w σ (labT W id) :=
  calc F.val (labT (valSr.cjA f W) id) = ∑ ω, w ω*F.val (labT (valSr.cjA f W) id) := by rw [← sum_mul, hw1, one_mul]
    _ ≤ _ := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (polyBd45 F f W (σ                               ω)) (hw ω)
/-- 用条件集定义expPoly2 -/
def expPoly2 (w:Ω → ℝ) (G:ℝ):Set (MulSec.TensObj ℚ (P ⊕ Z) × ℝ) :=
  {b | 0 < b.2 ∧ (b.1.f ≠ 0 → Real.exp (eNNRealLeBall F w σ (labT b.1.f id)/G) ≤ b.2)}
/-- 用mul_le_mul推出PosMatSubD -/
theorem expPoly [Inhabited P] (hw: ∀ ω, 0 ≤ w ω) (hw1: ∑ ω, w ω = 1) {G:ℝ} (hG:0 < G) :
    PosMatSubD (F.exp40 id G) (expPoly2 F σ w G) where
  one := ⟨one_pos, fun _ => by
    show Real.exp (eNNRealLeBall F w σ (labT (fun _:P ⊕ Z → Unit => 1) id)/G) ≤ 1
    rw [valEqZero305, zero_div, Real.exp_zero]⟩
  mul b hb b' hb' := ⟨mul_pos hb.1 hb'.1, fun h => by
    have h₁:b.1.f ≠ 0 := fun e => h (funext fun z => mul_eq_zero_of_left (congrFun e _) _)
    have h₂:b'.1.f ≠ 0 := fun e => h (funext fun z => mul_eq_zero_of_right _ (congrFun e _))
    show Real.exp (eNNRealLeBall F w σ (labT (tensKron b.1.f b'.1.f) id)/G) ≤ b.2*b'.2
    rw [poly32 F σ h₁ h₂, add_div, Real.exp_add]
    exact mul_le_mul (hb.2 h₁) (hb'.2 h₂) (Real.exp_pos _).le hb.1.le⟩
  pos b hb := hb.1
  le b hb f := by
    unfold TensVal.exp40
    split_ifs with h
    · exact hb.1.le
    · have h₁:b.1.f ≠ 0 := fun e => h (funext fun x => by simp [valSr.cjA, e])
      exact (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (polyBd62 F σ hw hw1 f _) hG.le)).trans (hb.2 h₁)
omit [Fintype Z] [DecidableEq Z] in
/-- 分类，将积写作F.val值 -/
theorem log77 {G:ℝ} (hG:0 < G) (x:LabTens P) :
    G*Real.log (F.exp40 id G (MulSec.mat26 (push x.y x.T))) = F.val x := by
  have hx:F.val (labT (push x.y x.T) id) = F.val x := F.push' x.y x.T id
  unfold TensVal.exp40
  split_ifs with h
  · have h':push x.y x.T = 0 := h
    rw [← hx, h', F.zero, Real.log_zero, mul_zero]
  · rw [Real.log_exp, mul_div_cancel₀ _ hG.ne', hx]
/-- 选取G控制G.val x -/
theorem comapSm20 [Inhabited P] (hw: ∀ ω, 0 ≤ w ω) (hw1: ∑ ω, w ω = 1) :
    ∃ G:TensVal (P ⊕ Z), G.comapSm Sum.inl = F ∧ ∀ x, G.val x ≤ eNNRealLeBall F w σ x := by
  have hs:0 < F.g (id:P → P)+1 := by linarith [F.valNonneg17 (id:P → P)]
  obtain ⟨φ, hφ, hu, canonicalHeights_8⟩ := (expPoly F σ hw hw1 hs).exExpMat (F.exp38 id (by linarith) hs)
  obtain ⟨G, hG⟩ := TensVal.log8 hφ
  refine ⟨G.evalIff _ hs.le, TensVal.ext (funext fun x => ?_), fun x => ?_⟩
  · rw [← log77 F hs x, ← canonicalHeights_8]
    exact congrArg (_ * ·) (hG _)
  · by_cases hT:x.T = 0
    · have:G.val x = 0 := (congrArg (fun T => G.val (labT T x.y)) hT).trans (G.zero _)
      rw [TensVal.evalIffEqMul2, this, mul_zero]
      exact valNonneg114 F σ hw x
    · obtain ⟨t, ht⟩ := Function.ne_iff.1 (pushNeZero hT x.y)
      have hle := hu (MulSec.mat26 (push x.y x.T), Real.exp (eNNRealLeBall F w σ (labT (push x.y x.T) id)/(F.g id+1)))
        ⟨Real.exp_pos _, fun _ => le_rfl⟩
      rw [TensVal.evalIffEqMul2, hG, ← le_div_iff₀' hs, ← poly20,
        Real.log_le_iff_le_exp (one_pos.trans_le (hφ.logBd2 _ t ht))]
      exact hle
end finite
/-- 要求ComapInlRight含逆像等字段 -/
structure ComapInlRight (w:Ω → ℝ) (𝒞: ∀ {Q:Type}, TensVal Q → Prop):Prop where
  comap: ∀ {Q Q':Type} {F:TensVal Q} (f:Q' → Q), 𝒞 F → 𝒞 (F.comapSm f)
  ext: ∀ {P Z:Type} [Fintype P] [DecidableEq P] [Inhabited P] [Fintype Z] [DecidableEq Z] (F:TensVal P)
    (σ:Ω → Z → P), 𝒞 F → ∃ G:TensVal (P ⊕ Z), 𝒞 G ∧ G.comapSm Sum.inl = F ∧ ∀ x, G.val x ≤ eNNRealLeBall F w σ x
/-- 选取G控制G.val x -/
theorem ComapInlRight.zRange [Nonempty P] {𝒞: ∀ {Q:Type}, TensVal Q → Prop} (h𝒞:ComapInlRight w 𝒞) (hF:𝒞 F)
    (s:Finset (P ⊕ Z)): ∃ G:TensVal (P ⊕ Z), 𝒞 G ∧
      (∀ x:LabTens P, (∀ v, .inl (x.y v) ∈ s) → (G.comapSm Sum.inl).val x = F.val x) ∧
      ∀ x:LabTens (P ⊕ Z), (∀ v, x.y v ∈ s) → G.val x ≤ eNNRealLeBall F w σ x := by
  classical
  inhabit P
  let A := Option s.toLeft ⊕ Ω × s.toRight
  let ι:A → P := Sum.elim (fun o => o.elim default Subtype.val) fun q => σ q.1 q.2
  let ρ:P → A := fun p => .inl (if h:p ∈ s.toLeft then some ⟨p, h⟩ else none)
  let τ:P ⊕ Z → A ⊕ s.toRight := Sum.elim (fun p => .inl (ρ p))
    fun z => if h:z ∈ s.toRight then .inr ⟨z, h⟩ else .inl default
  have hρ: ∀ p, .inl p ∈ s → ι (ρ p) = p := fun p hp => by simp [ι, ρ, hp]
  obtain ⟨G, hmem, hG, hle⟩ := h𝒞.ext (F.comapSm ι) (fun ω (z:s.toRight) => (.inr (ω, z):A)) (h𝒞.comap ι hF)
  refine ⟨G.comapSm τ, h𝒞.comap τ hmem, fun x hx => ?_, fun x hx => ?_⟩
  · have e:ι ∘ ρ ∘ x.y = x.y := funext fun v => hρ _ (hx v)
    calc ((G.comapSm τ).comapSm Sum.inl).val x = (G.comapSm Sum.inl).val (labT x.T (ρ ∘ x.y)) := rfl
      _ = F.val (labT x.T (ι ∘ ρ ∘ x.y)) := by rw [hG]; rfl
      _ = F.val x := by rw [e]; cases x; rfl
  · refine (hle (labT x.T (τ ∘ x.y))).trans (le_of_eq (sum_congr rfl fun ω _ => ?_))
    have e:ι ∘ Sum.elim id (fun z:s.toRight => (.inr (ω, z):A)) ∘ τ ∘ x.y = Sum.elim id (σ ω) ∘ x.y := by
      funext v
      have hvAux := hx v
      simp only [Function.comp]
      rcases hy:x.y v with p | z <;> rw [hy] at hvAux
      · exact hρ p hvAux
      · simp [ι, τ, hvAux]
    exact congrArg (fun y => w ω*F.val (labT x.T y)) e
/-- 最终有x.y v∈s -/
theorem sMem22 {Q:Type} (x:LabTens Q): ∀ᶠ s:Finset Q in atTop, ∀ v, x.y v ∈ s := by
  classical
  filter_upwards [eventually_ge_atTop (univ.image x.y)] with s hs v
  exact hs (mem_image_of_mem _ (mem_univ v))
/-- 选取G满足G.distLeAdd -/
theorem ComapInlRight.comapSmId7 [Nonempty P] {𝒞: ∀ {Q:Type}, TensVal Q → Prop} (h𝒞:ComapInlRight w 𝒞) (hmem:𝒞 F) :
    ∃ G:TensVal (P ⊕ Z), (∀ O, (∀ H:TensVal (P ⊕ Z), 𝒞 H → H.distLeAdd O) → G.distLeAdd O) ∧ G.comapSm Sum.inl = F ∧
      ∀ x, G.val x ≤ eNNRealLeBall F w σ x := by
  classical
  choose H hH hF hle using h𝒞.zRange F σ hmem
  let 𝒰:Ultrafilter (Finset (P ⊕ Z)) := Ultrafilter.of atTop
  have h𝒰:(𝒰:Filter (Finset (P ⊕ Z))) ≤ atTop := Ultrafilter.of_le _
  have htRank: ∀ x, ∀ᶠ s in (𝒰:Filter (Finset (P ⊕ Z))), (H s).val x ≤ eNNRealLeBall F w σ x := fun x =>
    ((sMem22 x).filter_mono h𝒰).mono fun s hs => hle s x hs
  obtain ⟨G, hG, hmodAux⟩ := TensVal.exTendstoFilter 𝒰 H fun p q => ⟨_, (htRank _).mono fun s hs =>
    div_le_div_of_nonneg_right hs (Real.log_nonneg one_le_two)⟩
  refine ⟨G, fun O h => hmodAux O (.of_forall fun s => h _ (hH s)), TensVal.ext (funext fun x => ?_),
    fun x => le_of_tendsto (hG x) (htRank x)⟩
  refine tendsto_nhds_unique (hG (labT x.T (Sum.inl ∘ x.y))) (tendsto_const_nhds.congr' ?_)
  exact ((sMem22 (labT x.T (Sum.inl ∘ x.y))).filter_mono h𝒰).mono fun s hs => (hF s x hs).symm
/-- 选取G控制G.val x -/
theorem comapSm44 [Nonempty P] (hw: ∀ ω, 0 ≤ w ω) (hw1: ∑ ω, w ω = 1) :
    ∃ G:TensVal (P ⊕ Z), G.comapSm Sum.inl = F ∧ ∀ x, G.val x ≤ eNNRealLeBall F w σ x :=
  have all:ComapInlRight w fun _ => True :=
    ⟨fun _ _ => trivial, fun F σ _ => (comapSm20 F σ hw hw1).imp fun _ h => ⟨trivial, h⟩⟩
  (all.comapSmId7 F σ trivial).imp fun _ h => h.2
/-- 选取G满足G.distLeAdd -/
theorem comapSm33 [IsEmpty P] (hw1: ∑ ω, w ω = 1): ∃ G:TensVal (P ⊕ Z), (∀ O, F.distLeAdd O → G.distLeAdd O) ∧
    G.comapSm Sum.inl = F ∧ ∀ x, G.val x ≤ eNNRealLeBall F w σ x := by
  rcases isEmpty_or_nonempty Ω with mvPowerSeriesPderiv | ⟨⟨dim29⟩⟩
  · simp at hw1
  refine ⟨F.comapSm (Sum.elim id (σ dim29)), fun O h => TensVal.distLeAdd.comapSm h _, TensVal.ext rfl, fun x => le_of_eq ?_⟩
  rw [← one_mul (TensVal.val _ x), ← hw1, sum_mul]
  exact sum_congr rfl fun ω _ => congrArg (fun y => w ω*F.val (labT x.T y)) (Subsingleton.elim ..)
/-- 选取G控制G.val x -/
theorem comapSm32 [IsEmpty P] (hw1: ∑ ω, w ω = 1) :
    ∃ G:TensVal (P ⊕ Z), G.comapSm Sum.inl = F ∧ ∀ x, G.val x ≤ eNNRealLeBall F w σ x :=
  (comapSm33 F σ hw1).imp fun _ h => h.2
end APF.SpaceAt
end

/- P.M29568 -/
section
open Finset
namespace APF.SubInt
variable {V ι K M:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]
/-- 由intA构造matNeAbs -/
def matNeAbs (S:ι → (∀ v, Y v) → ℚ) (u:K → ι):(∀ v, K → Y v) → ℚ :=
  intA (X := fun _ => Y) fun k => S (u k)
omit [∀ v, Fintype (X v)] in
/-- 构造MaxH所需见证 -/
theorem longMap [Nonempty V] (T:(∀ v, Y v) → ℚ):MaxH (0:(∀ v, X v) → ℚ) T :=
  ⟨fun _ _ _ => 0, fun x => by simp [applyMaps]⟩
/-- 化简验证MaxH -/
theorem inhabitDefault [Nonempty V] (c:ℤ) (T:(∀ v, Y v) → ℚ):MaxH ((c:ℚ) • T) T := by
  inhabit V
  refine MaxH.midFldGt (fun v _ => if v = default then c else 1) (fun _ y => y) fun x => ?_
  simp [apply_ite (Int.cast:ℤ → ℚ)]
omit [DecidableEq K] [DecidableEq M] in
/-- 用外延性证使l (e k)与u k相等 -/
theorem injEqTrace [DecidableEq ι] {u:K → ι} {l:M → ι} (h: ∀ j, #{k | u k = j} ≤ #{m | l m = j}) :
    ∃ e:K → M, Function.Injective e ∧ ∀ k, l (e k) = u k := by
  have hf: ∀ j, Nonempty ({k // u k = j} ↪ {m // l m = j}) := fun j =>
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_subtype] using h j)
  have f := fun j => (hf j).some
  refine ⟨fun k => f (u k) ⟨k, rfl⟩, fun k k' hk => ?_, fun k => (f (u k) ⟨k, rfl⟩).2⟩
  have hu:u k' = u k := by rw [← (f (u k) ⟨k, rfl⟩).2, ← (f (u k') ⟨k', rfl⟩).2]; exact congrArg l hk.symm
  have key: ∀ j (hj:u k' = j), (f (u k') ⟨k', rfl⟩:M) = f j ⟨k', hj⟩ := by rintro _ rfl; rfl
  exact congrArg Subtype.val ((f (u k)).injective (Subtype.ext (hk.trans (key _ hu))))
/-- 构造MaxH所需见证 -/
theorem natAbsA15 [Nonempty V] [DecidableEq ι] {S:ι → (∀ v, Y v) → ℚ} {y:ι → ∀ v, Y v} {t:ι → ℤ}
    (ht: ∀ j, S j (y j) = t j) {u:K → ι} {l:M → ι} (h: ∀ j, #{k | u k = j} ≤ #{m | l m = j}) :
    MaxH ((((∏ m, t (l m)).natAbs:ℕ):ℚ) • matNeAbs S u) (matNeAbs S l) := by
  obtain ⟨e, he, hl⟩ := injEqTrace h
  have short:MaxH (((∏ m ∈ (univ.image e)ᶜ, t (l m):ℤ):ℚ) • matNeAbs S u) (matNeAbs S l) := by
    refine MaxH.sub' (fun v a => Function.extend e a fun m => y (l m) v) fun x => ?_
    simp only [matNeAbs, intA, Pi.smul_apply, smul_eq_mul]
    rw [← prod_compl_mul_prod (univ.image e), prod_image he.injOn, Int.cast_prod]
    congr 1
    · refine prod_congr rfl fun m hm => ?_
      have hm': ¬∃ k, e k = m := by simpa using hm
      simp only [Function.extend_apply' _ _ _ hm', ht]
    · simp only [he.extend_apply, hl]
  obtain ⟨c, hc⟩: ∏ m ∈ (univ.image e)ᶜ, t (l m) ∣ ((∏ m, t (l m)).natAbs:ℤ) :=
    Int.dvd_natAbs.2 (prod_dvd_prod_of_subset _ _ _ (subset_univ _))
  have hq:(((∏ m, t (l m)).natAbs:ℕ):ℚ) = c*(∏ m ∈ (univ.image e)ᶜ, t (l m):ℤ) := by
    rw [mul_comm, ← Int.cast_mul, ← hc, Int.cast_natCast]
  rw [hq, mul_smul]
  exact (inhabitDefault c _).trans short
/-- 由matNeAbs构造term -/
def term {n L:ℕ} (S:ι → (∀ v, Y v) → ℚ) (u:Fin n × Fin L → ι) (z: ∀ v, Fin n → Fin L → Y v):ℚ :=
  matNeAbs S u fun v k => z v k.1 k.2
omit [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] in
/-- 逐点得ι,term S u -/
theorem termAux [Fintype ι] (S:ι → (∀ v, Y v) → ℚ) (n L:ℕ) :
    tensPow n (tensPow L (∑ j, S j)) = ∑ u:Fin n × Fin L → ι, term S u := by
  funext z
  simp only [tensPow, term, matNeAbs, intA, Finset.sum_apply]
  rw [← Fintype.prod_prod_type', Fintype.prod_sum]
omit [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] in
/-- 用(t^L)^n控制绝对值 -/
theorem termLePow {n L:ℕ} {S:ι → (∀ v, Y v) → ℚ} {t:ℝ} (ht: ∀ j y, |(S j y:ℝ)| ≤ t)
    (u:Fin n × Fin L → ι) (z): |(term S u z:ℝ)| ≤ (t^L)^n := by
  simp only [term, matNeAbs, intA, Rat.cast_prod, abs_prod]
  calc _ ≤ ∏ _k:Fin n × Fin L, t := prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => ht _ _
    _ = _ := by simp [← pow_mul, mul_comm]
/-- 定义ltLeLeLeMul -/
def ltLeLeLeMul [DecidableEq ι] {n L:ℕ} (u:Fin n × Fin L → ι) (j:ι):Fin (L+1) :=
  ⟨#{k | u k = j}/n, Nat.lt_succ_of_le (Nat.div_le_of_le_mul ((card_le_univ _).trans_eq (by simp)))⟩
/-- 由matNeAbs构造elimEqMat -/
abbrev elimEqMat [Fintype ι] [DecidableEq ι] {L:ℕ} (S:ι → (∀ v, Y v) → ℚ) (b:ι → Fin (L+1)) :
    (∀ v, (Σ j, Fin (b j+1)) → Y v) → ℚ :=
  matNeAbs S (Sigma.fst:(Σ j, Fin (b j+1)) → ι)
/-- 用sub推出MaxH -/
theorem natAbsTerm [Nonempty V] [Fintype ι] [DecidableEq ι] {S:ι → (∀ v, Y v) → ℚ} {y:ι → ∀ v, Y v}
    {t:ι → ℤ} (ht: ∀ j, S j (y j) = t j) {n L:ℕ} (hn:0 < n) (u:Fin n × Fin L → ι) :
    MaxH ((((∏ m:Σ j, Fin (ltLeLeLeMul u j+1), t m.1).natAbs^n:ℕ):ℚ) • term S u) (tensPow n (elimEqMat S (ltLeLeLeMul u))) := by
  have count: ∀ j, #{k | u k = j} ≤ #{m:Fin n × Σ j, Fin (ltLeLeLeMul u j+1) | m.2.1 = j} := fun j => by
    have: #(univ:Finset (Fin n × Fin (ltLeLeLeMul u j+1))) ≤ #{m:Fin n × Σ j, Fin (ltLeLeLeMul u j+1) | m.2.1 = j} :=
      card_le_card_of_injOn (fun p => (p.1, ⟨j, p.2⟩)) (fun p _ => by simp) fun p _ p' _ h => by
        simpa [Prod.ext_iff] using h
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    exact (Nat.lt_mul_div_succ _ hn).le.trans this
  have long := natAbsA15 ht (l := fun m:Fin n × Σ j, Fin (ltLeLeLeMul u j+1) => m.2.1) count
  simp only [Fintype.prod_prod_type, prod_const, card_univ, Fintype.card_fin, Int.natAbs_pow] at long
  refine MaxH.trans (MaxH.sub' (fun v (a:Fin n → Fin L → Y v) k => a k.1 k.2) fun _ => rfl) (long.trans ?_)
  exact MaxH.sub' (fun _ a i m => a (i, m)) fun x => by simp only [matNeAbs, intA, tensPow, Fintype.prod_prod_type]
/-- 用和式控制基数 -/
theorem sum130 [Fintype ι] [DecidableEq ι] {c:ι → ℝ} (hc: ∀ j, 1 ≤ c j) (n L:ℕ) (b:ι → Fin (L+1)) :
    (Fintype.card {u:Fin n × Fin L → ι // ltLeLeLeMul u = b}:ℝ) ≤ ((∑ j, c j)^L / ∏ j, c j^(b j:ℕ))^n := by
  have hc0: ∀ j, 0 < c j := fun j => one_pos.trans_le (hc j)
  have hpos:0 < ∏ j, c j^(b j:ℕ) := prod_pos fun j _ => pow_pos (hc0 j) _
  rw [div_pow, le_div_iff₀ (pow_pos hpos n), Fintype.card_subtype, ← nsmul_eq_mul]
  calc _ ≤ ∑ u:Fin n × Fin L → ι with ltLeLeLeMul u = b, ∏ k, c (u k) := by
        refine card_nsmul_le_sum _ _ _ fun u hu => ?_
        rw [← prod_fiberwise' univ u c, ← prod_pow, ← (mem_filter.1 hu).2]
        refine prod_le_prod₀ (fun j _ => by have := hc0 j; positivity) fun j _ => ?_
        rw [prod_const, ← pow_mul]
        exact pow_le_pow_right₀ (hc j) (Nat.div_mul_le_self _ n)
    _ ≤ ∑ u:Fin n × Fin L → ι, ∏ k, c (u k) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ => prod_nonneg fun k _ => (hc0 _).le
    _ = _ := by rw [← Fintype.prod_sum (fun _ j => c j)]; simp [← pow_mul, mul_comm]
variable {P Z:Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] {A:P → Type} {A':P ⊕ Z → Type}
/-- 逐分支定义ev -/
def ev (a₀: ∀ v, A' v) (e: ∀ p, A p → A' (.inl p)) (x: ∀ p, A p): ∀ v, A' v
  | .inl p => e p (x p)
  | .inr z => a₀ (.inr z)
/-- 由同余性验证MaxH -/
theorem pushGt [∀ p, Fintype (A p)] [∀ v, Fintype (A' v)] (a₀: ∀ v, A' v) (e: ∀ p, A p → A' (.inl p))
    (s:Z → P) (R:(∀ v, A' v) → ℚ):MaxH (fun x => R (ev a₀ e x)) (push (Sum.elim id s) R) := by
  refine MaxH.sub' (fun p a => Function.update a₀ (.inl p) (e p a)) fun x => congrArg R (funext fun v => ?_)
  rcases v with p | z <;> simp [ev]
end APF.SubInt
end

/- P.M46488 -/
section
open Finset Filter
namespace APF.SubInt
/-- 张量赋值中有S=0 -/
theorem sEqZero {V:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] {O:MemMaxMax}
    {S:(∀ v, X v) → ℚ} (h:MemExp O S (0:(∀ v, Y v) → ℚ)):S = 0 :=
  h.aEqZero
/-- 选取n₁控制0 -/
theorem expBd109 (k H:ℝ) (hH:1 ≤ H) {η:ℝ} (hη:0 < η): ∃ n₁:ℝ, ∀ n:ℕ, n₁ ≤ n →
    0 < n ∧ k ≤ Real.exp (η/2*n) ∧ H^n ≤ Real.exp (Real.exp (η*n)) := by
  refine ⟨max 1 (max (k/(η/2)) (2*Real.log H/η^2)), fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨h₁, h₂, h₃⟩ := hn
  refine ⟨by exact_mod_cast one_pos.trans_le h₁, ?_, ?_⟩
  · rw [div_le_iff₀' (half_pos hη)] at h₂
    linarith [Real.add_one_le_exp (η/2*n)]
  · rw [div_le_iff₀' (by positivity)] at h₃
    rw [← Real.exp_log (one_pos.trans_le hH), ← Real.exp_nat_mul, Real.exp_le_exp]
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (η*n) (by positivity) 2)
    rw [Nat.factorial_two, Nat.cast_ofNat]
    nlinarith
variable {P Z:Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] {O:MemMaxMax}
  {A D:P → Type} {A' Y:P ⊕ Z → Type} [∀ p, Fintype (A p)] [∀ p, Fintype (D p)] [∀ v, Fintype (A' v)]
  [∀ v, Fintype (Y v)]
/-- 验证张量赋值的MaxCondL -/
def SMSRet (A:P → Type) (A':P ⊕ Z → Type) (H:ℝ) (T:(∀ v, Y v) → ℚ) (U:(∀ p, D p) → ℚ):Prop :=
  ∀ (C: ∀ v, A' v → Y v → ℤ) (a₀: ∀ v, A' v) (e: ∀ p, A p → A' (.inl p)),
    MaxCondL H (fun x => applyMaps (fun v a b => (C v a b:ℚ)) T (ev a₀ e x)) U
omit [(p : P) → Fintype (A p)] [(v : P ⊕ Z) → Fintype (A' v)] in
/-- 用mul_le_mul推出MemExp -/
theorem halfPosCardGt {B':(∀ v, A' v) → ℚ} {T:(∀ v, Y v) → ℚ} {U:(∀ p, D p) → ℚ} (hU:Integral U)
    (h:MemExp O B' T) (a₀: ∀ v, A' v) (e: ∀ p, A p → A' (.inl p)) {β:Type} [Fintype β] {H:ℝ} (hH:1 ≤ H)
    (split: ∀ n, 0 < n → ∃ mat55:β → (∀ v, Fin n → Y v) → ℚ, tensPow n T = ∑ b, mat55 b ∧ ∀ b,
      (∀ y, |(mat55 b y:ℝ)| ≤ H^n) ∧
      SMSRet (fun p => Fin n → A p) (fun v => Fin n → A' v) (H^n) (mat55 b) (tensPow n U)) :
    MemExp O (fun x => B' (ev a₀ e x)) U := by
  refine MemExp.algMap20 hU fun η hη => ?_
  obtain ⟨f, hf, happ⟩ := h (η/2) (half_pos hη)
  have hc:(0:ℝ) ≤ ∏ v, (Fintype.card (Y v):ℝ) := by positivity
  obtain ⟨n₁, hn₁⟩ := expBd109 (Fintype.card β) ((∏ v, (Fintype.card (Y v):ℝ)+1)*H) (by nlinarith) hη
  obtain ⟨g, hg, hmax⟩ := O.max f hf _ (O.const n₁)
  refine ⟨g, hg, fun C hC n hn θ => ?_⟩
  obtain ⟨hn0Aux, hβ, hHn⟩ := hn₁ n ((hmax C hC).2.trans hn)
  obtain ⟨J, hJA, M, k, SubgroupIntSubmoduleMatrixToHData, hZImpl⟩ := happ C hC n ((hmax C hC).1.trans hn) θ
  obtain ⟨mat55, hT, hb⟩ := split n hn0Aux
  let ε:(∀ p, Fin n → A p) → ∀ v, Fin n → A' v := ev (fun v _ => a₀ v) fun p a i => e p (a i)
  refine ⟨Fin J × β, inferInstance, fun t x => card7 (M t.1) (mat55 t.2) (ε x), fun t => 1/2^k t.1,
    fun x => SubgroupIntSubmoduleMatrixToHData (ε x), ?_, fun t => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, show η*n = η/2*n+η/2*n by ring, Real.exp_add]
    exact mul_le_mul hJA hβ (Nat.cast_nonneg _) (Real.exp_pos _).le
  · have := (hb t.2).2 (fun v a b => M t.1 v a b) (fun v _ => a₀ v) fun p a i => e p (a i)
    simp only [SignType.intCast_cast] at this
    exact this.mono (le_trans (pow_le_pow_left₀ (by linarith) (by nlinarith) n) hHn)
  · refine (cardHterm (a := fun _ => 1) (fun v a b => ?_) (hb t.2).1 _).trans (le_trans ?_ hHn)
    · cases M t.1 v a b <;> simp
    · simp only [one_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, prod_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) n
  · have htRank:tensPow n (fun x => B' (ev a₀ e x)) x = tensPow n B' (ε x) :=
      prod_congr rfl fun i _ => congrArg B' (funext fun v => by rcases v with p | z <;> rfl)
    have hsum: ∑ t:Fin J × β, 1/2^k t.1*(card7 (M t.1) (mat55 t.2) (ε x):ℝ) =
        ∑ j, (card7 (M j) (tensPow n T) (ε x):ℝ)/2^k j := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      simp only [hT, card7, sum29, Finset.sum_apply, Rat.cast_sum, ← mul_sum]
      ring
    rw [htRank, hsum]
    exact hZImpl (ε x)
variable {ι:Type} [Fintype ι] [DecidableEq ι]
/-- 用trans推出SMSRet -/
theorem univPush {κ:Type} [Fintype κ] [DecidableEq κ] {Y':P ⊕ Z → Type}
    [∀ v, Fintype (Y' v)] {T:κ → (∀ v, Y v) → ℚ} {U:(∀ v, Y' v) → ℚ} {q:ℕ} (hq:0 < q) {H:ℝ} (hH:q ≤ H)
    (h: ∀ u, MaxH ((q:ℚ) • T u) U) (s:Z → P) :
    SMSRet A A' H (∑ u, T u) (tensKron (eqTens (A := κ) univ) (push (Sum.elim id s) U)) := by
  refine fun C a₀ e => ⟨q, hq, hH, ?_⟩
  have hsum:(q:ℚ) • (fun x => applyMaps (fun v a b => (C v a b:ℚ)) (∑ u, T u) (ev a₀ e x)) =
      ∑ u, fun x => applyMaps (fun v a b => (C v a b:ℚ)) ((q:ℚ) • T u) (ev a₀ e x) := by
    funext x
    simp only [sum29, smulEqMulEq, Pi.smul_apply, Finset.sum_apply, smul_sum]
  rw [hsum]
  refine MaxH.mprA fun u => (pushGt a₀ e s _).trans (MaxH.push ?_ _)
  exact MaxH.trans ⟨C, fun _ => rfl⟩ (h u)
/-- 由sumSm构造val6 -/
abbrev val6 {L:ℕ} (S:ι → (∀ v, Y v) → ℚ) (N:(ι → Fin (L+1)) → ℕ) (s:(ι → Fin (L+1)) → Z → P) :=
  sumSm fun b => tensKron (eqTens (A := Fin (N b)) (univ:Finset P)) (push (Sum.elim id (s b)) (elimEqMat S b))
omit [Nonempty P] in
omit [Fintype Z] [DecidableEq Z] [(v : P ⊕ Z) → Fintype (Y v)] in
/-- 推出Integral (val6 S N s) -/
theorem intVal {L:ℕ} {S:ι → (∀ v, Y v) → ℚ} (hS: ∀ j, Integral (S j)) (N:(ι → Fin (L+1)) → ℕ)
    (s:(ι → Fin (L+1)) → Z → P):Integral (val6 S N s) :=
  Integral.sumSm fun _ => (intAux2 _).kronMapEqTr ((Integral.intA fun _ => hS _).push _)
set_option synthInstance.maxSize 512 in
/-- 构造SMSRet所需见证 -/
theorem termE4 {L n:ℕ} (hn:0 < n) {S:ι → (∀ v, Y v) → ℚ} {y:ι → ∀ v, Y v} {t:ι → ℤ}
    (ht: ∀ j, S j (y j) = t j) (ht0Aux: ∀ j, t j ≠ 0) {N:(ι → Fin (L+1)) → ℕ} (s:(ι → Fin (L+1)) → Z → P)
    (b:ι → Fin (L+1)) (hN:Fintype.card {u:Fin n × Fin L → ι // ltLeLeLeMul u = b} ≤ N b^n) {H:ℝ}
    (hH:((∏ m:Σ j, Fin (b j+1), t m.1).natAbs:ℝ) ≤ H) :
    SMSRet A A' (H^n) (∑ u:{u:Fin n × Fin L → ι // ltLeLeLeMul u = b}, term S u.1) (tensPow n (val6 S N s)) := by
  intro C a₀ e
  have hq:0 < (∏ m:Σ j, Fin (b j+1), t m.1).natAbs := Int.natAbs_pos.2 (prod_ne_zero_iff.2 fun m _ => ht0Aux _)
  rcases isEmpty_or_nonempty {u:Fin n × Fin L → ι // ltLeLeLeMul u = b} with hu | hu
  · rw [Fintype.sum_empty, valEqZero171]
    exact (longMap _).onePos (one_le_pow₀ (le_trans (by exact_mod_cast hq) hH))
  have:Nonempty (Fin n → Fin (N b)) := Fintype.card_pos_iff.1 (by simpa using Fintype.card_pos.trans_le hN)
  refine (univPush (U := tensPow n (elimEqMat S b)) (pow_pos hq n) ?_ ?_ (s b) C a₀ e).leRfl5 ?_
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hH n
  · rintro ⟨u, rfl⟩
    exact natAbsTerm ht hn u
  · refine MaxH.trans ?_ ((ofIsomorphicEquiv2 _ _ n).2.trans ((MaxH.sub44 (fun b =>
      tensKron (eqTens (A := Fin (N b)) (univ:Finset P)) (push (Sum.elim id (s b)) (elimEqMat S b))) b).rkEqSm n))
    refine MaxH.kronMapEqTr ((embCardLe univ (by simpa using hN)).trans (ofIsomorphicEquiv3 univ n).2) ?_
    exact MaxH.sub' (fun _ a i v => a v i) fun _ => rfl
/-- 逐点传递MemExp条件 -/
theorem val46 {X:P → Type} [∀ p, Fintype (X p)] {B:(∀ p, X p) → ℚ} (hB:B ≠ 0) {S:ι → (∀ v, Y v) → ℚ}
    (hS: ∀ j, Integral (S j) ∧ S j ≠ 0) (h:MemExp O (push Sum.inl B) (∑ j, S j)) (L:ℕ) {N:(ι → Fin (L+1)) → ℕ}
    (hN: ∀ n, 0 < n → ∀ b, Fintype.card {u:Fin n × Fin L → ι // ltLeLeLeMul u = b} ≤ N b^n)
    (s:(ι → Fin (L+1)) → Z → P):MemExp O (tensPow L B) (val6 S N s) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hB
  choose y hy using fun j => Function.ne_iff.1 (hS j).2
  choose t ht using fun j => (hS j).1 (y j)
  have ht0Aux: ∀ j, t j ≠ 0 := fun j h0 => hy j (by rw [ht, h0]; rfl)
  obtain ⟨r, hr⟩ := Finite.exists_le fun p:ι × ∀ v, Y v => |(S p.1 p.2:ℝ)|
  obtain ⟨r', hr'⟩ := Finite.exists_le fun b:ι → Fin (L+1) => ((∏ m:Σ j, Fin (b j+1), t m.1).natAbs:ℝ)
  obtain ⟨H, exp149, coeff100, hCard_15⟩: ∃ H:ℝ, 1 ≤ H ∧ (Fintype.card ι * |r|)^L ≤ H ∧ r' ≤ H :=
    ⟨max 1 (max _ r'), by simp, le_max_of_le_right (le_max_left ..), by simp⟩
  have htRank:tensPow L B = fun x => tensPow L (push Sum.inl B) (ev (A' := fun _:P ⊕ Z => Fin L → ∀ p, X p) (fun _ _ => x₀)
      (fun p a l => Function.update x₀ p (a l)) x) := funext fun x => by simp [tensPow, push, ev]
  rw [htRank]
  refine halfPosCardGt (intVal (fun j => (hS j).1) N s) (h.rkEqSm L) _ _ (β := ι → Fin (L+1)) exp149
    fun n hn => ⟨fun b => ∑ u:{u:Fin n × Fin L → ι // ltLeLeLeMul u = b}, term S u.1, ?_, fun b => ⟨fun z => ?_,
      termE4 hn ht ht0Aux s b (hN n hn b) ((hr' b).trans hCard_15)⟩⟩
  · rw [termAux, Fintype.sum_fiberwise]
  · have hcard:Fintype.card {u:Fin n × Fin L → ι // ltLeLeLeMul u = b} ≤ (Fintype.card ι^L)^n :=
      (Fintype.card_subtype_le _).trans_eq (by simp [← pow_mul, mul_comm])
    simp only [Finset.sum_apply, Rat.cast_sum]
    calc _ ≤ ∑ _u:{u:Fin n × Fin L → ι // ltLeLeLeMul u = b}, (|r| ^ L)^n := (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun u _ => termLePow (fun j y => (hr (j, y)).trans (le_abs_self r)) _ _)
      _ ≤ ((Fintype.card ι:ℝ)^L)^n*(|r| ^ L)^n := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ H^n := by
          rw [← mul_pow, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) coeff100 n
end APF.SubInt
end

/- P.M60486 -/
section
open Finset
namespace APF
namespace GridNetworks.AlgA
variable {g k:ℕ} {Q:Type}
/-- 按条件分段定义alg8 -/
def alg8 (i:Fin 2) (a n:Fin g):DenseD g := fun t => if t = i then a else n
/-- 化简求succSucc的值 -/
theorem succ18 (i:Fin 2) (a n:Fin g) (b:Bool) :
    succSucc (alg8 i a n) (i, b) = (i, if b then a.succ else a.castSucc, n) := by
  have hi:i.rev ≠ i := by revert i; decide
  simp [succSucc, alg8, hi]
/-- 对a归纳得∃s l,succSucc s l=v -/
theorem vE28 (v:MesProd g): ∃ s l, succSucc s l = v := by
  obtain ⟨i, a, n⟩ := v
  induction a using Fin.lastCases with
  | cast a => exact ⟨alg8 i a n, (i, false), by simp [succ18]⟩
  | last =>
    obtain _ | g := g
    · exact n.elim0
    · exact ⟨alg8 i (Fin.last g) n, (i, true), by simp [succ18]⟩
/-- 用量化式刻画succSucc -/
theorem iffSucc (e:MesProd g → Q) :
    (∀ s i, e (succSucc s (i, true)) = e (succSucc s (i, false))) ↔ ∀ i a n, e (i, a, n) = e (i, 0, n) := by
  constructor
  · intro h i a n
    induction a using Fin.induction with
    | zero => rfl
    | succ a ih =>
      have := h (alg8 i a n) i
      simp only [succ18, ite_true, Bool.false_eq_true, ite_false] at this
      exact this.trans ih
  · intro h s i
    exact (h _ _ _).trans (h _ _ _).symm
variable [Fintype Q] [DecidableEq Q]
/-- 将algMap15值化为eval9 g Q -/
theorem cutEqEval:algMap15 (fun _:DenseD g => cutCoord Q) = eval9 g Q := by
  funext x
  have htermA: ∀ e:MesProd g → Q,
      (if ∀ p, e (lastA p) = x p then ∏ s:DenseD g, cutCoord Q (fun l => e (succSucc s l)) else 0) =
        if e = fun v => x (v.1, false, v.2.2) then eval9 g Q x else 0 := by
    intro e
    simp only [cutCoord, Fintype.prod_boole, iffSucc, eval9, ← ite_and]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨hp, hc⟩
      have h0: ∀ i n, e (i, 0, n) = x (i, false, n) := fun i n => hp (i, false, n)
      refine ⟨funext fun v => (hc v.1 v.2.1 v.2.2).trans (h0 _ _), fun i n => ?_⟩
      exact (hp (i, true, n)).symm.trans ((hc _ _ _).trans (h0 _ _))
    · rintro ⟨rfl, hx⟩
      refine ⟨?_, fun _ _ _ => rfl⟩
      rintro ⟨i, _ | _, n⟩
      · rfl
      · exact (hx i n).symm
  simp only [algMap15, htermA, sum_ite_eq', mem_univ, ite_true]
/-- 逐项验证algMap15 -/
theorem algPolyGt {ι:Type} [Fintype ι] [DecidableEq ι] (B:DenseD g → ι → (curveSubm → Q) → ℚ) :
    algMap15 (fun s => ∑ i, B s i) = ∑ i:DenseD g → ι, algMap15 fun s => B s (i s) := by
  funext x
  simp only [algMap15, Finset.sum_apply, Fintype.prod_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp
/-- 逐点得algMap15 B=0 -/
theorem valEqZero772 {B:DenseD g → (curveSubm → Q) → ℚ} {s:DenseD g} (h:B s = 0):algMap15 B = 0 := by
  funext x
  refine sum_eq_zero fun e _ => ?_
  rw [prod_eq_zero (mem_univ s) (by rw [h]; rfl), ite_self]
/-- 分类证algMap15与if换序 -/
theorem iteTrueNotForallGt (c:DenseD g → Prop) [DecidablePred c] (B:DenseD g → (curveSubm → Q) → ℚ) :
    algMap15 (fun s => if c s then B s else 0) = if ∀ s, c s then algMap15 B else 0 := by
  split_ifs with h
  · simp only [h, ite_true]
  · obtain ⟨s, hs⟩ := not_forall.1 h
    exact valEqZero772 (s := s) (by simp [hs])
/-- 分类时用和式控制绝对值 -/
theorem sumBd25 (B:DenseD g → (curveSubm → Q) → ℚ) (x): |(algMap15 B x:ℝ)| ≤ ∏ s, ∑ z, |(B s z:ℝ)| := by
  have hinj:Function.Injective fun (e:MesProd g → Q) (s:DenseD g) (l:curveSubm) => e (succSucc s l) := by
    intro e e' h
    funext v
    obtain ⟨s, l, rfl⟩ := vE28 v
    exact congrFun (congrFun h s) l
  calc |(algMap15 B x:ℝ)| ≤ ∑ e:MesProd g → Q, ∏ s, |(B s (fun l => e (succSucc s l)):ℝ)| := by
        rw [algMap15, Rat.cast_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
        split_ifs
        · rw [Rat.cast_prod, abs_prod]
        · rw [Rat.cast_zero, abs_zero]; positivity
    _ ≤ ∑ z:DenseD g → curveSubm → Q, ∏ s, |(B s (z s):ℝ)| := by
        rw [← sum_image (f := fun z:DenseD g → curveSubm → Q => ∏ s, |(B s (z s):ℝ)|) hinj.injOn]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = ∏ s, ∑ z, |(B s z:ℝ)| := (Fintype.prod_sum fun s z => |(B s z:ℝ)|).symm
/-- 构造MaxH所需见证 -/
theorem pushGt2 (B:DenseD g → (curveSubm → Q) → ℚ) :
    MaxH (push lastA (algMap15 B)) (intA fun s => push (succSucc s) (B s)) := by
  refine ⟨fun v x y => ∑ q:Q, if y = fun _ _ => q then (if ∀ p, lastA p = v → q = x p then 1 else 0) else 0,
    fun x => ?_⟩
  push_cast
  rw [sum104 fun (v:MesProd g) (q:Q) (x:mvMat g → Q) (y:DenseD g → curveSubm → Q) =>
    if y = fun _ _ => q then (if ∀ p, lastA p = v → q = x p then (1:ℚ) else 0) else 0]
  simp only [push, algMap15, Finset.sum_apply]
  refine sum_congr rfl fun e _ => ?_
  refine Eq.trans ?_ (prod8 (Y := fun _ => DenseD g → curveSubm → Q)
    (fun (v:MesProd g) (x:mvMat g → Q) => if ∀ p, lastA p = v → e v = x p then (1:ℚ) else 0)
    (fun v _ _ _ => e v) _ x).symm
  rw [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h v p hp => hp ▸ h p, fun h p => h _ p rfl⟩ rfl rfl
/-- 逐项时用和式控制F.val -/
theorem polyBd5 {P:Type} (F:TensVal P) (B:DenseD g → (curveSubm → Q) → ℚ) (Φ:MesProd g → P) :
    F.val (labT (algMap15 B) (Φ ∘ lastA)) ≤ ∑ s, F.val (labT (B s) (Φ ∘ succSucc s)) := by
  by_cases h: ∀ s, B s ≠ 0
  · rw [← F.push']
    refine (F.rkBd (pushGt2 B).rkBd Φ).trans_eq ?_
    rw [F.intA _ fun s => pushNeZero (h s) _]
    exact sum_congr rfl fun s _ => F.push' _ _ _
  · obtain ⟨s, hs⟩ := not_forall.1 h
    rw [valEqZero772 (not_not.1 hs), F.zero]
    exact sum_nonneg fun s _ => F.valNonneg3 _
omit [Fintype Q] in
/-- 由同余性求tensPow的值 -/
theorem eval15 (n:ℕ) (x:mvMat g → Fin n → Q) :
    tensPow n (eval9 g Q) x = if ∀ i d l, x (d, true, l) i = x (d, false, l) i then 1 else 0 := by
  simp only [tensPow, eval9, Fintype.prod_boole]
  congr
omit [Fintype Q] in
/-- 选取r满足所列等式 -/
theorem exTopGt [Nonempty Q] {a h j n:ℕ} (hn:n ≤ h*k*j) :
    ∃ r: ∀ _:mvMat (a*h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x:mvMat a → Fin n → Q,
      tensPow n (eval9 a Q) x = tensPow j (eval9 (a*h) (Fin k → Q)) fun e => r e (x (exTop e)) := by
  obtain ⟨ι⟩:Nonempty (Fin n ↪ Fin h × Fin j × Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_right_comm, mul_assoc, mul_comm j k] using hn)
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  refine ⟨fun e u j' k' => Function.extend ι u (fun _ => q₀) (e.2.2.modNat, j', k'), fun x => ?_⟩
  rw [eval15, eval15]
  refine if_congr ⟨fun H j' d l => ?_, fun H i d l => ?_⟩ rfl rfl
  · simp only [exTop]
    rw [show x (d, true, l.divNat) = x (d, false, l.divNat) from funext fun i => H i d _]
  · have := congrFun (H (ι i).2.1 d (finProdFinEquiv (l, (ι i).1))) (ι i).2.2
    have hd:(finProdFinEquiv (l, (ι i).1)).divNat = l :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (l, (ι i).1))
    have hm:(finProdFinEquiv (l, (ι i).1)).modNat = (ι i).1 :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (l, (ι i).1))
    simpa only [exTop, hd, hm, Prod.mk.eta, ι.injective.extend_apply] using this
end GridNetworks.AlgA
end APF
end

/- P.M59074 -/
section
open Finset
namespace APF
namespace GridNetworks.AlgA
section NumHt
variable {P:Type} [Fintype P] [DecidableEq P] (f:P → Fin 3 → ℚ)
/-- 逐项，把连乘化为分段连乘 -/
theorem prod82 (S:Finset P) :
    ∑ w:P → Fin 3, (if ({p | w p = 2}:Finset P) = S then ∏ p, f p (w p) else 0) =
      ∏ p, if p ∈ S then f p 2 else f p 0+f p 1 := by
  have hp: ∀ p, (if p ∈ S then f p 2 else f p 0+f p 1) = ∑ c, if (c = 2 ↔ p ∈ S) then f p c else 0 := by
    intro p
    by_cases h:p ∈ S <;> simp [h, Fin.sum_univ_three]
  simp only [hp, Fintype.prod_sum, Fintype.prod_ite_zero]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  simp [Finset.ext_iff]
/-- 由hs推得prodSg -/
theorem prodSg (hs: ∀ p, ∃ n:ℤ, f p 0+f p 1+f p 2 = n) (h2: ∀ p, ∃ n:ℤ, f p 2 = 2*n) (A:ℕ) :
    ∑ w:P → Fin 3, (if A ≤ #{p | w p = 2} then ∏ p, f p (w p) else 0) ∈ AddSubgroup.zmultiples (2^A:ℚ) := by
  choose m hm using hs
  choose n hn using h2
  have hProd8: ∑ w:P → Fin 3, (if A ≤ #{p | w p = 2} then ∏ p, f p (w p) else 0) =
      ∑ S:Finset P, if A ≤ #S then ∏ p, (if p ∈ S then f p 2 else f p 0+f p 1) else 0 := by
    rw [← sum_fiberwise univ fun w:P → Fin 3 => ({p | w p = 2}:Finset P)]
    refine sum_congr rfl fun S _ => ?_
    rw [← prod82, sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2], sum_filter]
    split_ifs <;> simp
  rw [hProd8]
  refine sum_mem fun S _ => ?_
  split_ifs with hS
  · refine ⟨2^(#S-A) * ∏ p, if p ∈ S then n p else m p-2*n p, ?_⟩
    have hp: ∀ p, (if p ∈ S then f p 2 else f p 0+f p 1) =
        (if p ∈ S then 2 else 1)*((if p ∈ S then n p else m p-2*n p:ℤ):ℚ) := by
      intro p
      split_ifs
      · exact hn p
      · push_cast; linarith [hm p, hn p]
    simp only [hp, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, zsmul_eq_mul]
    rw [← pow_sub_mul_pow (2:ℚ) hS]
    push_cast
    ring
  · exact zero_mem _
end NumHt
/-- 选取m控制0 -/
theorem mul24 (θ:ℝ) (A:ℕ) :
    ∃ m t:ℤ, 0 ≤ (t:ℝ)/2^A ∧ (t:ℝ)/2^A ≤ 1 ∧ |θ-m-t/2^A| ≤ 1/2^A := by
  have hp:(0:ℝ) < 2^A := by positivity
  have h0 := Int.fract_nonneg θ
  have h1 := Int.fract_lt_one θ
  have h2 := Int.floor_le (Int.fract θ*2^A)
  have h3 := Int.lt_floor_add_one (Int.fract θ*2^A)
  refine ⟨⌊θ⌋, ⌊Int.fract θ*2^A⌋, by positivity, ?_, ?_⟩
  · rw [div_le_one hp]; nlinarith
  · rw [Int.self_sub_floor, sub_div' hp.ne', abs_div, abs_of_pos hp, abs_of_nonneg (by linarith)]
    gcongr
    linarith
/-- 定义SubBotBotCases -/
abbrev SubBotBotCases (g k j:ℕ) := Fin j → DenseD g → Fin k → Fin 3
/-- 取值为Fin j×DenseD g×Fin k -/
abbrev ElimInr2 (g k j:ℕ) := Fin j × DenseD g × Fin k
variable {g k j:ℕ} {Q:Type}
/-- 环化简，将card值化为j*k*g^2 -/
theorem cardPos:Fintype.card (ElimInr2 g k j) = j*k*g^2 := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  ring
/-- 由p和l构造flat -/
def flat:SubBotBotCases g k j ≃ (ElimInr2 g k j → Fin 3) where
  toFun ω p := ω p.1 p.2.1 p.2.2
  invFun w i s l := w (i, s, l)
/-- 用基数定义ackBd -/
def ackBd (ω:SubBotBotCases g k j) (c:Fin 3):ℕ := #{p | flat ω p = c}
/-- 将ackBd ω c展开为二重和 -/
theorem ackEqSum (ω:SubBotBotCases g k j) (c:Fin 3):ackBd ω c = ∑ i, ∑ s, #{l | ω i s l = c} := by
  simp only [ackBd, card_filter, Fintype.sum_prod_type]
  rfl
/-- 定义cardEqGenus -/
def cardEqGenus (ω:SubBotBotCases g k j) (i:Fin j):GeneratorsH g k := fun s c =>
  ⟨#{l | ω i s l = c}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin k))⟩
/-- 化简证属于comapBd的判据 -/
theorem ackBdIff (ω:SubBotBotCases g k j) (A A':ℕ) :
    cardEqGenus ω ∈ comapBd g k j A A' ↔ ackBd ω 2 < A ∧ ackBd ω 1 < A' := by
  have h: ∀ i s, ∑ c, #{l | ω i s l = c} = k := fun i s => by
    rw [← card_eq_sum_card_fiberwise (t := univ) fun _ _ => mem_univ _, card_univ, Fintype.card_fin]
  simp [comapBd, cardEqGenus, ackEqSum, h]
variable [Fintype Q] [DecidableEq Q] (L:Fin 3 → (curveSubm → Q) → ℚ)
/-- 用连乘定义valueAux -/
def valueAux (ω:SubBotBotCases g k j) (x:mvMat g → Fin j → Fin k → Q):ℚ :=
  ∏ i, algMap15 (fun s => matNeAbs L (ω i s)) fun e => x e i
/-- 将tensPow展开为求和 -/
theorem val20 (h:L 0+L 1+L 2 = cutCoord Q) (x:mvMat g → Fin j → Fin k → Q) :
    tensPow j (eval9 g (Fin k → Q)) x = ∑ ω:SubBotBotCases g k j, valueAux L ω x := by
  rw [← cutEqEval, cutCoord3 L h, algPolyGt]
  simp only [tensPow, Finset.sum_apply, Fintype.prod_sum, valueAux]
/-- 按定义验证elimEqMat -/
theorem push4 (τ:GeneratorsH g k):elimEqMat L τ = ∑ w:DenseD g → Fin k → Fin 3,
    if ∀ s c, #{l | w s l = c} = τ s c then algMap15 fun s => matNeAbs L (w s) else 0 := by
  simp only [elimEqMat, expInt2]
  rw [algPolyGt]
  refine sum_congr rfl fun w _ => ?_
  rw [iteTrueNotForallGt]
/-- 逐项，将intA展开为求和 -/
theorem intAux26 (τ:Fin j → GeneratorsH g k) (x:mvMat g → Fin j → Fin k → Q) :
    intA (X := fun _ _ => Fin k → Q) (fun i => elimEqMat L (τ i)) x =
      ∑ ω:SubBotBotCases g k j, if cardEqGenus ω = τ then valueAux L ω x else 0 := by
  simp only [intA, push4, Finset.sum_apply, Fintype.prod_sum, ite_apply, Pi.zero_apply,
    Fintype.prod_ite_zero, valueAux]
  refine sum_congr rfl fun ω _ => ?_
  congr 1
  simp only [funext_iff, cardEqGenus, Fin.ext_iff]
/-- 由intAux26推得sumInt -/
theorem sumInt (A A':ℕ) (x:mvMat g → Fin j → Fin k → Q) :
    ∑ τ ∈ comapBd g k j A A', intA (X := fun _ _ => Fin k → Q) (fun i => elimEqMat L (τ i)) x =
      ∑ ω:SubBotBotCases g k j, if ackBd ω 2 < A ∧ ackBd ω 1 < A' then valueAux L ω x else 0 := by
  simp only [intAux26]
  rw [sum_comm]
  simp only [sum_ite_eq, ackBdIff]
/-- 由同余性求Q的值 -/
theorem intgEqExp (ω:SubBotBotCases g k j) (x:mvMat g → Fin j → Fin k → Q) :
    valueAux L ω x = ∑ E:Fin j → MesProd g → Fin k → Q, if ∀ i p, E i (lastA p) = x p i then
      ∏ p:ElimInr2 g k j, L (flat ω p) (fun l => E p.1 (succSucc p.2.1 l) p.2.2) else 0 := by
  simp only [valueAux, algMap15, Fintype.prod_sum, Fintype.prod_ite_zero, Fintype.prod_prod_type, matNeAbs]
  refine sum_congr rfl fun E _ => ?_
  congr
variable {L} {e b:ℝ}
/-- 选取n实现求和等式 -/
theorem ackEqPow (h:ArH L e b) (A:ℕ) (x:mvMat g → Fin j → Fin k → Q) :
    ∃ n:ℤ, ∑ ω:SubBotBotCases g k j, (if A ≤ ackBd ω 2 then valueAux L ω x else 0) = 2^A*n := by
  have hs: ∀ z, ∃ n:ℤ, L 0 z+L 1 z+L 2 z = n := fun z => by
    refine ⟨if ∀ i, z (i, true) = z (i, false) then 1 else 0, (congrFun h.sum z).trans ?_⟩
    rw [cutCoord]
    split_ifs <;> simp
  suffices H: ∑ ω:SubBotBotCases g k j, (if A ≤ ackBd ω 2 then valueAux L ω x else 0) ∈ AddSubgroup.zmultiples (2^A:ℚ) by
    obtain ⟨n, hn⟩ := H
    exact ⟨n, by rw [← hn, mul_comm]; exact zsmul_eq_mul ..⟩
  have hswap: ∑ ω:SubBotBotCases g k j, (if A ≤ ackBd ω 2 then valueAux L ω x else 0) =
      ∑ E:Fin j → MesProd g → Fin k → Q, if ∀ i p, E i (lastA p) = x p i then
        ∑ w:ElimInr2 g k j → Fin 3, (if A ≤ #{p | w p = 2} then
          ∏ p:ElimInr2 g k j, L (w p) (fun l => E p.1 (succSucc p.2.1 l) p.2.2) else 0) else 0 := by
    simp only [intgEqExp, ← flat.sum_comp, Finset.ite_sum_zero]
    rw [sum_comm]
    refine sum_congr rfl fun E _ => sum_congr rfl fun ω _ => ?_
    rw [ackBd, ← ite_and, ← ite_and]
    exact if_congr and_comm rfl rfl
  rw [hswap]
  refine sum_mem fun E _ => ?_
  split_ifs
  · exact prodSg (fun (p:ElimInr2 g k j) c => L c fun l => E p.1 (succSucc p.2.1 l) p.2.2) (fun _ => hs _)
      (fun _ => h.even _) A
  · exact zero_mem _
/-- 张量赋值中有0≤e -/
theorem ArH.valNonneg3 (h:ArH L e b):0 ≤ e := (sum_nonneg fun _ _ => abs_nonneg _).trans h.small
/-- 以乘e^A'的积约束绝对值 -/
theorem valueLePow_3 (h:ArH L e b) {A':ℕ} {ω:SubBotBotCases g k j} (hω:A' ≤ ackBd ω 1)
    (x:mvMat g → Fin j → Fin k → Q): |(valueAux L ω x:ℝ)| ≤ e^A'*b^(j*k*g^2-A') := by
  have he := ArH.valNonneg3 h
  have hb := h.one_le
  obtain ⟨S, hS, rfl⟩ := exists_subset_card_eq hω
  have hnorm: ∀ p, ∑ z, |(L (flat ω p) z:ℝ)| ≤ if p ∈ S then e else b := by
    intro p
    split_ifs with hp
    · rw [(mem_filter.1 (hS hp)).2]; exact h.small
    · generalize flat ω p = c
      fin_cases c
      exacts [h.first, h.small.trans (h.le_one.trans hb), h.last]
  calc |(valueAux L ω x:ℝ)| ≤ ∏ i, ∏ s, ∑ z, |(matNeAbs L (ω i s) z:ℝ)| := by
        rw [valueAux, Rat.cast_prod, abs_prod]
        exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => sumBd25 _ _
    _ = ∏ p, ∑ z, |(L (flat ω p) z:ℝ)| := by
        simp only [sum121, Fintype.prod_prod_type]
        rfl
    _ ≤ ∏ p, if p ∈ S then e else b := prod_le_prod₀ (fun _ _ => by positivity) fun p _ => hnorm p
    _ = e ^ #S*b^(j*k*g^2 - #S) := by
        rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, ← cardPos, ← card_compl]
        congr 3
        ext p
        simp
/-- 分类时用积控制和式 -/
theorem ackVal (h:ArH L e b) (A A':ℕ) (x:mvMat g → Fin j → Fin k → Q) :
    |((∑ ω:SubBotBotCases g k j, if ackBd ω 2 < A ∧ A' ≤ ackBd ω 1 then valueAux L ω x else 0:ℚ):ℝ)| ≤
      3^(j*k*g^2)*e^A'*b^(j*k*g^2-A') := by
  have he := ArH.valNonneg3 h
  have hb := zero_le_one.trans h.one_le
  have hcard:Fintype.card (SubBotBotCases g k j) = 3^(j*k*g^2) := by
    rw [Fintype.card_congr flat, Fintype.card_fun, Fintype.card_fin, cardPos]
  rw [Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (e^A'*b^(j*k*g^2-A')) ?_).trans_eq ?_)
  · intro ω _
    split_ifs with hω
    · exact valueLePow_3 h hω.2 x
    · rw [Rat.cast_zero, abs_zero]; positivity
  · rw [card_univ, hcard, nsmul_eq_mul, ← mul_assoc]
    norm_cast
/-- 选取θ₁控制和式之差 -/
theorem pSExpand (h:ArH L e b) (g k j A A':ℕ) (θ:ℝ) :
    ∃ (θ₁:ℝ) (Z:(mvMat g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ*tensPow j (eval9 g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ comapBd g k j A A', (intA (X := fun _ _ => Fin k → Q) (fun i => elimEqMat L (τ i)) x:ℝ)-Z x| ≤
      1/2^A+3^(j*k*g^2)*e^A'*b^(j*k*g^2-A') := by
  obtain ⟨m, t, ht0Aux, ht1Aux, hθ⟩ := mul24 θ A
  choose n hn using fun x:mvMat g → Fin j → Fin k → Q => ackEqPow h A x
  have hu: ∀ x:mvMat g → Fin j → Fin k → Q, ∃ u:ℤ, tensPow j (eval9 g (Fin k → Q)) x = u ∧ |(u:ℝ)| ≤ 1 := by
    intro x
    rw [eval15]
    split_ifs
    exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  choose u hu hu1 using hu
  refine ⟨t/2^A, fun x => m*u x+t*n x, fun x => ?_⟩
  have hdrop := ackVal h A A' x
  rw [← Rat.cast_sum, sumInt]
  set mvPolynomialIff := ∑ ω:SubBotBotCases g k j, if ackBd ω 2 < A ∧ ackBd ω 1 < A' then valueAux L ω x else 0 with hkp
  set comapA := ∑ ω:SubBotBotCases g k j, if ackBd ω 2 < A ∧ A' ≤ ackBd ω 1 then valueAux L ω x else 0 with hdr
  have hallAux:(u x:ℚ) = 2^A*n x+mvPolynomialIff+comapA := by
    rw [← hu, val20 L h.sum, ← hn, hkp, hdr, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h2:A ≤ ackBd ω 2 <;> by_cases h1:A' ≤ ackBd ω 1 <;> simp only [← not_le, h1, h2] <;> simp
  have hAlgMapEqBy5:(mvPolynomialIff:ℝ) = u x-2^A*n x-comapA := by
    have:((u x:ℚ):ℝ) = ((2^A*n x+mvPolynomialIff+comapA:ℚ):ℝ) := congrArg _ hallAux
    push_cast at this
    linarith
  have hidAux:θ*((tensPow j (eval9 g (Fin k → Q)) x:ℚ):ℝ)-t/2^A*(mvPolynomialIff:ℝ)-((m*u x+t*n x:ℤ):ℝ) =
      (θ-m-t/2^A)*u x+t/2^A*comapA := by
    rw [hu, hAlgMapEqBy5]
    push_cast
    field_simp
    ring
  rw [hidAux]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu1 x)).trans hθ
  · rw [abs_mul, abs_of_nonneg ht0Aux]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht1Aux).trans hdrop
end GridNetworks.AlgA
end APF
end

/- P.M22577 -/
section
open Finset Filter Topology
namespace APF
namespace GridNetworks
variable {g k:ℕ} {Q:Type} [Fintype Q] [DecidableEq Q]
/-- 验证张量赋值的algMap15 -/
theorem algPolyGt {ι:Type} [Fintype ι] [DecidableEq ι] (B:DenseD g → ι → (curveSubm → Q) → ℚ) :
    algMap15 (fun s => ∑ i, B s i) = ∑ i:DenseD g → ι, algMap15 fun s => B s (i s) :=
  AlgA.algPolyGt B
/-- 用和式控制绝对值 -/
theorem sumBd25 (B:DenseD g → (curveSubm → Q) → ℚ) (x): |(algMap15 B x:ℝ)| ≤ ∏ s, ∑ z, |(B s z:ℝ)| :=
  AlgA.sumBd25 B x
/-- 用和式控制F.val -/
theorem polyBd5 {P:Type} (F:TensVal P) (B:DenseD g → (curveSubm → Q) → ℚ) (Φ:MesProd g → P) :
    F.val (labT (algMap15 B) (Φ ∘ lastA)) ≤ ∑ s, F.val (labT (B s) (Φ ∘ succSucc s)) :=
  AlgA.polyBd5 F B Φ
variable (L:Fin 3 → (curveSubm → Q) → ℚ)
omit [Fintype Q] [DecidableEq Q] in
/-- 将expInt展开为有限和 -/
theorem powsetCardId (τ:Fin 3 → ℕ) {μ:ℕ} (hμ:μ ≤ τ 0) (z) :
    expInt L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i)*sumSm2 L k τ M z :=
  AlgA.powsetCardId L τ hμ z
omit [Fintype Q] [DecidableEq Q] in
/-- z换成z'不改变sumSm2 -/
theorem algEq (τ:Fin 3 → ℕ) (M:Finset (Fin k)) {z z':curveSubm → Fin k → Q}
    (h: ∀ l, ∀ i ∉ M, z l i = z' l i):sumSm2 L k τ M z = sumSm2 L k τ M z' :=
  AlgA.algEq L τ M h
/-- 选取θ₁控制和式之差 -/
theorem pSExpand {e b:ℝ} (h:ArH L e b) (g k j A A':ℕ) (θ:ℝ) :
    ∃ (θ₁:ℝ) (Z:(mvMat g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ*tensPow j (eval9 g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ comapBd g k j A A', (intA (X := fun _ _ => Fin k → Q) (fun i => elimEqMat L (τ i)) x:ℝ)-Z x| ≤
      1/2^A+3^(j*k*g^2)*e^A'*b^(j*k*g^2-A') :=
  AlgA.pSExpand h g k j A A' θ
omit [Fintype Q] in
/-- 选取r满足所列等式 -/
theorem exTopGt [Nonempty Q] {a h j n:ℕ} (hn:n ≤ h*k*j) :
    ∃ r: ∀ _e:mvMat (a*h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x:mvMat a → Fin n → Q,
      tensPow n (eval9 a Q) x = tensPow j (eval9 (a*h) (Fin k → Q)) fun e => r e (x (exTop e)) :=
  AlgA.exTopGt hn
end GridNetworks
end APF
end

/- P.M61052 -/
section
open Finset
namespace APF.ProjVarsCond2
open AccPow
variable {V:Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]
/-- 要求存在n满足有界条件 -/
def Protected2 (J H:ℝ) (S:(∀ v, X v) → ℚ) (T:(∀ v, Y v) → ℚ):Prop :=
  ∃ (n:ℕ) (R:Fin n → (∀ v, X v) → ℚ), (n:ℝ) ≤ J ∧ S = ∑ t, R t ∧
    ∀ t, MaxCondL H (R t) T ∧ ∀ x, |(R t x:ℝ)| ≤ H
variable {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} {U:(∀ v, Z v) → ℚ} {J J' H H':ℝ}
namespace Protected2
omit [(v : V) → Fintype (X v)] in
/-- 换指标得Protected2 J H S T -/
theorem equivFinComp {τ:Type} [Fintype τ] (R:τ → (∀ v, X v) → ℚ) (hJA:(Fintype.card τ:ℝ) ≤ J)
    (hS:S = ∑ t, R t) (hR: ∀ t, MaxCondL H (R t) T ∧ ∀ x, |(R t x:ℝ)| ≤ H):Protected2 J H S T :=
  ⟨_, fun t => R ((Fintype.equivFin τ).symm t), hJA, hS.trans (Equiv.sum_comp _ R).symm, fun _ => hR _⟩
omit [(v : V) → Fintype (X v)] in
/-- 由单调性得Protected2 J' H' S T -/
theorem mono (h:Protected2 J H S T) (hJA:J ≤ J') (hH:H ≤ H'):Protected2 J' H' S T :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn.trans hJA, hS, fun t => ⟨(hR t).1.mono hH, fun x => ((hR t).2 x).trans hH⟩⟩
omit [(v : V) → Fintype (X v)] in
/-- 推出Protected2 J (H*H') S U -/
theorem leOneLeRightZeroLeOne (h:Protected2 J H S T) (h':MaxCondL H' T U):Protected2 J (H*H') S U :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn, hS, fun t => ⟨(hR t).1.trans h', fun x => ((hR t).2 x).trans
    (le_mul_of_one_le_right (zero_le_one.trans (hR t).1.logBd2) h'.logBd2)⟩⟩
omit [(v : V) → Fintype (X v)] in
/-- 化简得Protected2 J H S U -/
theorem leRfl5 (h:Protected2 J H S T) (h':MaxH T U):Protected2 J H S U := by
  simpa using h.leOneLeRightZeroLeOne (h'.onePos le_rfl)
omit [(v : V) → Fintype (X v)] in
/-- 逐点得Protected2 J H S U -/
theorem midFldGt (h:Protected2 J H T U) (g: ∀ v, X v → Y v) (hS: ∀ x, S x = T fun v => g v (x v)) :
    Protected2 J H S U := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  refine ⟨n, fun t x => R t fun v => g v (x v), hn, funext fun x => ?_, fun t =>
    ⟨(MaxH.sub' g fun _ => rfl).leOneLeRightZeroLeOne (hR t).1, fun x => (hR t).2 _⟩⟩
  rw [hS, Finset.sum_apply, Finset.sum_apply]
/-- 逐点证连乘保持Protected2 -/
protected theorem intA {ι:Type} [Fintype ι] [DecidableEq ι] {X Y:ι → V → Type} [∀ i v, Fintype (X i v)]
    [∀ i v, Fintype (Y i v)] {S: ∀ i, (∀ v, X i v) → ℚ} {T: ∀ i, (∀ v, Y i v) → ℚ} {J H:ι → ℝ}
    (h: ∀ i, Protected2 (J i) (H i) (S i) (T i)):Protected2 (∏ i, J i) (∏ i, H i) (intA S) (intA T) := by
  choose n R hn hS hR using h
  refine equivFinComp (fun t: ∀ i, Fin (n i) => intA fun i => R i (t i)) ?_ (funext fun x => ?_) fun t =>
    ⟨MaxCondL.intA fun i => (hR i (t i)).1, fun x => ?_⟩
  · simpa [Fintype.card_pi] using prod_le_prod₀ (fun i _ => (n i).cast_nonneg) fun i _ => hn i
  · simp only [intA, hS, Finset.sum_apply, Fintype.prod_sum]
  · simp only [intA, Rat.cast_prod, abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (hR i (t i)).2 _
/-- 化简传递Protected2条件 -/
protected theorem rkEqSm (h:Protected2 J H S T) (n:ℕ):Protected2 (J^n) (H^n) (tensPow n S) (tensPow n T) := by
  simpa [intId4] using Protected2.intA (ι := Fin n) (X := fun _ => X) (Y := fun _ => Y) (J := fun _ => J)
    (H := fun _ => H) fun _ => h
omit [(v : V) → Fintype (X v)] in
/-- 用mul_le_mul推出Protected2 -/
protected theorem kronMapEqTr {X' Y':V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)] {S':(∀ v, X' v) → ℚ}
    {T':(∀ v, Y' v) → ℚ} (h:Protected2 J H S T) (h':Protected2 J' H' S' T') :
    Protected2 (J*J') (H*H') (tensKron S S') (tensKron T T') := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  obtain ⟨n', R', hn', rfl, hR'⟩ := h'
  refine equivFinComp (fun t:Fin n × Fin n' => tensKron (R t.1) (R' t.2)) ?_ (funext fun x => ?_) fun t =>
    ⟨(hR t.1).1.kronMapEqTr (hR' t.2).1, fun x => ?_⟩
  · simpa using mul_le_mul hn hn' n'.cast_nonneg (n.cast_nonneg.trans hn)
  · simp only [tensKron, Finset.sum_apply, sum_mul_sum, Fintype.sum_prod_type]
  · simp only [tensKron, Rat.cast_mul, abs_mul]
    exact mul_le_mul ((hR t.1).2 _) ((hR' t.2).2 _) (abs_nonneg _) (zero_le_one.trans (hR t.1).1.logBd2)
variable [Nonempty V]
/-- 选取H控制1 -/
theorem zX2 {A:Type} [Fintype A] [DecidableEq A] (h:RatTens S (tensKron (eqTens (A := A) univ) T)) :
    ∃ H, 1 ≤ H ∧ Protected2 (Fintype.card A) H S T := by
  obtain ⟨H, q, hq, hH, h⟩ := h.exCardPosCard
  obtain ⟨R, hS, hR⟩ := h.exSpanUniv
  have hq':(q:ℚ) ≠ 0 := by positivity
  have hl:0 ≤ ∑ a, expLeY ((q:ℚ)⁻¹ • R a) := sum_nonneg fun _ _ => valNonneg35 _
  have exp149:1 ≤ H := (Nat.one_le_cast.2 hq).trans hH
  refine ⟨H + ∑ a, expLeY ((q:ℚ)⁻¹ • R a), by linarith, equivFinComp (fun a => (q:ℚ)⁻¹ • R a) le_rfl ?_ fun a =>
    ⟨⟨q, hq, by linarith, ?_⟩, fun x => ?_⟩⟩
  · rw [← smul_sum, ← hS, inv_smul_smul₀ hq']
  · rw [smul_inv_smul₀ hq']
    exact hR a
  · have := single_le_sum (f := fun a => expLeY ((q:ℚ)⁻¹ • R a)) (fun _ _ => valNonneg35 _) (mem_univ a)
    linarith [singleLeAbsNonnegLe ((q:ℚ)⁻¹ • R a) x]
/-- 选取H控制1 -/
theorem mat127 (S:(∀ v, X v) → ℚ) (hT:T ≠ 0): ∃ H, 1 ≤ H ∧ Protected2 (Fintype.card (∀ v, X v)) H S T := by
  classical
  refine zX2 ((RatTens.mvPE S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have h1:RatTens (fun _:V → Unit => ∏ _v:V, (1:ℚ)) T := RatTens.prodGt7 (fun _ _ => 1) hT
  exact RatTens.trans (RatTens.sub' (fun _ x => (x, ())) fun x => by simp [tensKron]) ((RatTens.reflA _).kronMapEqTr h1)
/-- 选取K控制0 -/
theorem valEqPow (hT:T ≠ 0) {η:ℝ} (hη:0 ≤ η) {m J:ℕ} (hm:0 < m) (hJA:(J:ℝ) ≤ Real.exp (η*m))
    (h:RatTens (tensPow m S) (tensKron (eqTens (A := Fin J) univ) (tensPow m T))) :
    ∃ K H:ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n:ℕ, Protected2 (K*Real.exp (η*n)) (H^n) (tensPow n S) (tensPow n T) := by
  obtain ⟨H₁, hH₁, h₁⟩ := zX2 h
  obtain ⟨H₀, memSpanPair, h₀⟩ := mat127 S hT
  set c:ℝ := (Fintype.card (∀ v, X v):ℝ)
  have hc:0 ≤ c := Nat.cast_nonneg _
  refine ⟨(c+1)^m, H₀*H₁, by positivity, one_le_mul_of_one_le_of_one_le memSpanPair hH₁, fun n => ?_⟩
  obtain ⟨l, r, hr, rfl⟩: ∃ l r, r < m ∧ n = l*m+r :=
    ⟨n/m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  obtain ⟨g₀, g₁, hg⟩ := addEqMul11 l m r S
  have hZImpl:MaxH (tensKron (tensPow r T) (tensPow l (tensPow m T))) (tensPow (l*m+r) T) :=
    ((ofIsomorphicEquiv5 _ _).1.trans ((ofIsomorphicEquiv T l m).2.kronMapEqTr (MaxH.reflA _))).trans (singleEqMul T _ _).2
  refine ((((h₀.rkEqSm r).kronMapEqTr (h₁.rkEqSm l)).leRfl5 hZImpl).midFldGt (fun v x => (g₀ v x, g₁ v x)) hg).mono ?_ ?_
  · refine mul_le_mul ((pow_le_pow_left₀ hc (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)) ?_
      (by positivity) (by positivity)
    rw [Fintype.card_fin]
    refine (pow_le_pow_left₀ J.cast_nonneg hJA l).trans ?_
    rw [← Real.exp_nat_mul, mul_left_comm]
    gcongr
    exact_mod_cast Nat.le_add_right _ _
  · rw [mul_pow]
    have:l ≤ l*m+r := (Nat.le_mul_of_pos_right l hm).trans (Nat.le_add_right _ _)
    gcongr
    omega
end Protected2
end APF.ProjVarsCond2
end

/- P.M89028 -/
section
open Finset
namespace APF.ProjVarsCond2
open AccPow
variable {V:Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {ι:Type} [Fintype ι] [DecidableEq ι]
/-- 验证张量赋值的MaxH -/
theorem intAux29 {κ:Type} [Fintype κ] [DecidableEq κ] (T:(∀ v, X v) → ℚ) :
    MaxH (intA (X := fun _:κ => X) fun _ => T) (tensPow (Fintype.card κ) T) :=
  MaxH.sub' (fun _ x i => x ((Fintype.equivFin κ).symm i)) fun x =>
    ((Fintype.equivFin κ).symm.prod_comp fun k => T fun v => x v k).symm
/-- 化简验证MaxH -/
theorem accA (S:(∀ v, X v) → ℚ) (T:(∀ v, Y v) → ℚ) (n a c:ι → ℕ) :
    MaxH (intA fun i => tensPow (n i) (tensKron (tensPow (a i) S) (tensPow (c i) T)))
      (tensKron (tensPow (∑ i, n i*a i) S) (tensPow (∑ i, n i*c i) T)) := by
  have hcard: ∀ b:ι → ℕ, Fintype.card (Σ i, Fin (n i) × Fin (b i)) = ∑ i, n i*b i := fun b => by simp
  rw [← hcard, ← hcard]
  refine MaxH.trans (MaxH.sub' (fun _ x => (fun k => (x k.1 k.2.1).1 k.2.2, fun k => (x k.1 k.2.1).2 k.2.2))
    fun x => ?_) ((intAux29 S).kronMapEqTr (intAux29 T))
  simp only [intA, tensPow, tensKron, prod_mul_distrib, Fintype.prod_sigma, Fintype.prod_prod_type]
/-- 用基数定义countA -/
def countA {j:ℕ} (ω:Fin j → ι) (i:ι):ℕ := Fintype.card {l // ω l = i}
/-- 由countA推得countEqSum -/
theorem countEqSum {j:ℕ} (ω:Fin j → ι) (a:ι → ℕ): ∑ i, countA ω i*a i = ∑ l, a (ω l) := by
  rw [← Fintype.sum_fiberwise' ω a]
  simp [countA]
/-- 化简得∑i,countA ω i=j -/
theorem countEqJ {j:ℕ} (ω:Fin j → ι): ∑ i, countA ω i = j := by
  simpa using countEqSum ω fun _ => 1
omit [Fintype V] [DecidableEq V] [(v : V) → Fintype (X v)] in
/-- 选取g满足所列等式 -/
theorem exCountInt {j:ℕ} (ω:Fin j → ι) (B:ι → (∀ v, X v) → ℚ) :
    ∃ g: ∀ v, (Fin j → X v) → ∀ i, Fin (countA ω i) → X v, ∀ x,
      intA (X := fun _ => X) (fun l => B (ω l)) x = intA (fun i => tensPow (countA ω i) (B i)) fun v => g v (x v) := by
  refine ⟨fun _ x i k => x ((Fintype.equivFin {l // ω l = i}).symm k), fun x => ?_⟩
  rw [intA, ← Fintype.prod_fiberwise ω]
  refine prod_congr rfl fun i _ => ?_
  rw [← (Fintype.equivFin {l // ω l = i}).symm.prod_comp]
  exact prod_congr rfl fun k _ => by rw [((Fintype.equivFin {l // ω l = i}).symm k).2]
variable [Nonempty V]
/-- 由单调性验证MaxCondL -/
theorem exp82 {T:(∀ v, X v) → ℚ} (hT:Integral T ∧ T ≠ 0) {m n:ℕ} (h:m ≤ n) :
    MaxCondL (Real.exp (expLeY T*n)) (tensPow m T) (tensPow n T) := by
  refine (MaxCondL.exEqLeNeIff hT.1 hT.2 (singleLeAbsNonnegLe T) h).mono ((powLeExp2 (valNonneg35 T) _).trans ?_)
  gcongr
  exacts [valNonneg35 T, Nat.sub_le _ _]
/-- 改写证连乘保持Protected2 -/
theorem Protected2.expInt {B:ι → (∀ v, X v) → ℚ} {S:(∀ v, Y v) → ℚ} {T:(∀ v, Z v) → ℚ}
    (hS:Integral S ∧ S ≠ 0) (hT:Integral T ∧ T ≠ 0) {a c:ι → ℕ} {K:ι → ℝ} {η H:ℝ}
    (h: ∀ i (n:ℕ), Protected2 (K i*Real.exp (η*n)) (H^n) (tensPow n (B i)) (tensPow n (tensKron (tensPow (a i) S) (tensPow (c i) T))))
    {j:ℕ} (ω:Fin j → ι) {α β:ℕ} (hα: ∑ l, a (ω l) ≤ α) (hβ: ∑ l, c (ω l) ≤ β) :
    Protected2 ((∏ i, K i)*Real.exp (η*j)) (H^j*(Real.exp (expLeY S*α)*Real.exp (expLeY T*β)))
      (intA (X := fun _ => X) fun l => B (ω l)) (tensKron (tensPow α S) (tensPow β T)) := by
  obtain ⟨g, hg⟩ := exCountInt ω B
  rw [← countEqSum] at hα hβ
  have key := (((Protected2.intA fun i => h i (countA ω i)).leRfl5 (accA S T _ a c)).leOneLeRightZeroLeOne
    ((exp82 hS hα).kronMapEqTr (exp82 hT hβ))).midFldGt g hg
  rwa [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, ← Nat.cast_sum, prod_pow_eq_pow_sum, countEqJ] at key
end APF.ProjVarsCond2
end

/- P.M52546 -/
section
open Finset
namespace APF.GridNetworks.DivRev
/-- 由sum_congr推得divEqSum -/
theorem divEqSum {n h:ℕ} (φ:Fin n → ℕ → ℝ) :
    ∑ x:Fin (n*h), (φ x.divNat x-φ x.divNat (x+1)) = ∑ a:Fin n, (φ a (a*h)-φ a ((a+1)*h)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have hdivAux: ∀ k:Fin h, (finProdFinEquiv (a, k)).divNat = a := fun k =>
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, k))
  have := sum_range_sub' (fun k => φ a (k+h*a)) h
  rw [sum_range, zero_add] at this
  simp only [hdivAux, finProdFinEquiv_apply_val, add_right_comm _ (h*a) 1, this]
  congr 2 <;> ring
variable {P:Type} (F:TensVal P) {g m h:ℕ} {κ:ℝ} (ι:TendstoSum m → P) (Φ:EuPl → P)
/-- 用绝对值控制F.d -/
def ElimExp:Prop :=
  ∀ a a':EuPl, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → F.d (Φ a) (Φ a') ≤ |a 0-a' 0| + |a 1-a' 1|
/-- 用κ控制绝对值 -/
def SuccH (κ:ℝ):Prop := ∀ a:EuPl, (∀ i, |a i| ≤ 2) → ∀ p, |F.d (Φ a) (ι p)-dist a (withLp p)| ≤ κ
/-- 用差定义evalNeTop -/
noncomputable def evalNeTop (s:DenseD (2*m*h)) (l:curveSubm):ℝ :=
  1/(2*m*h:ℕ) -
    (F.d (Φ (withLp3 s)) (ι (target (oneLeVal s) l))-F.d (Φ (withLp2 (succSucc s l))) (ι (target (oneLeVal s) l)))
variable {F Φ}
/-- 分情形时用1/g控制F.d -/
theorem ElimExp.transEqFalseEqTrueLe (hΦ:ElimExp F Φ) (s:DenseD g) (l:curveSubm) :
    F.d (Φ (withLp3 s)) (Φ (withLp2 (succSucc s l))) ≤ 1/g := by
  obtain ⟨i, b⟩ := l
  refine (hΦ _ _ (addBdLe s) (isLeBdLe _)).trans_eq ?_
  have hg:(0:ℝ) ≤ 1/g := by positivity
  rw [midE6 s i, midE3, finCases2]
  cases b
  · simp only [Bool.false_eq_true, ite_false, midE4, abs_of_nonneg hg]
  · simp only [ite_true, mid5, abs_neg, abs_of_nonneg hg]
/-- 用差控制evalNeTop -/
theorem ElimExp.midBd (hΦ:ElimExp F Φ) (s:DenseD (2*m*h)) (i:Fin 2) (b:Bool) :
    evalNeTop F ι Φ s (i, b) ≤ 2/(2*m*h:ℕ)-(if b then 1 else -1) *
      (F.d (Φ (mvPEqEval i (divNatA (2*m*h) (s i)) (mid (2*m*h) (s i.rev)))) (ι (target (oneLeVal s) (i, b))) -
        F.d (Φ (mvPEqEval i (divNatA (2*m*h) (s i+1)) (mid (2*m*h) (s i.rev)))) (ι (target (oneLeVal s) (i, b)))) := by
  have h₁ := F.addBd12 (Φ (withLp2 (succSucc s (i, !b)))) (Φ (withLp3 s)) (ι (target (oneLeVal s) (i, b)))
  have h₂ := hΦ.transEqFalseEqTrueLe s (i, !b)
  have h₃:(2:ℝ)/(2*m*h:ℕ) = 1/(2*m*h:ℕ)+1/(2*m*h:ℕ) := by ring
  rw [F.orCommEq] at h₂
  rw [evalNeTop]
  rw [midE3] at h₁ h₂ ⊢
  cases b <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] at h₁ h₂ ⊢ <;> linarith
variable {ι}
/-- 以乘2的积约束和式 -/
theorem ElimExp.sumLePow10 (hΦ:ElimExp F Φ) (hι:SuccH F ι Φ κ) (hm:2 ≤ m) (i:Fin 2) (b:Bool)
    (r:Fin (2*m*h)): ∑ x, evalNeTop F ι Φ (toExt2 i x r) (i, b) ≤ 2*m*(1/m^2+2*κ) := by
  have hg:((2*m*h:ℕ):ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
  have hm0:(m:ℝ) ≠ 0 := by positivity
  set φ:Fin (2*m) → ℕ → ℝ := fun a n =>
    F.d (Φ (mvPEqEval i (divNatA (2*m*h) n) (mid (2*m*h) r))) (ι (target (toExt2 i a r.divNat) (i, b))) with hφ
  have hcell: ∀ a:Fin (2*m),
      1/m-1/m^2-2*κ ≤ (if b then 1 else -1:ℝ)*(φ a (a*h)-φ a ((a+1)*h)) := fun a => by
    have hE := powLeDist7 hm i b a r
    have h₁ := abs_le.1 (hι _ (divNatLe i (divLeLeZeroLeTwoLe (Nat.mul_le_mul_right h a.2.le)) (midBd2 r))
      (target (toExt2 i a r.divNat) (i, b)))
    have h₂ := abs_le.1 (hι _ (divNatLe i (divLeLeZeroLeTwoLe (Nat.mul_le_mul_right h (Nat.succ_le_of_lt a.2)))
      (midBd2 r)) (target (toExt2 i a r.divNat) (i, b)))
    simp only [hφ]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hE ⊢ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  calc ∑ x, evalNeTop F ι Φ (toExt2 i x r) (i, b)
      ≤ ∑ x:Fin (2*m*h), (2/(2*m*h:ℕ)-(if b then 1 else -1:ℝ) *
          (φ x.divNat x-φ x.divNat (x+1))) := sum_le_sum fun x _ => by
        simpa only [toExtEqX, toExtEqR, toExtE] using hΦ.midBd ι (toExt2 i x r) i b
    _ = 2 - ∑ a:Fin (2*m), (if b then 1 else -1:ℝ)*(φ a (a*h)-φ a ((a+1)*h)) := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, divEqSum, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel₀ _ hg]
    _ ≤ 2 - ∑ _a:Fin (2*m), (1/m-1/m^2-2*κ) := sub_le_sub_left (sum_le_sum fun a _ => hcell a) _
    _ = 2*m*(1/m^2+2*κ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring
/-- 以乘4的积约束和式 -/
theorem ElimExp.sumLePow6 (hΦ:ElimExp F Φ) (hι:SuccH F ι Φ κ) (hm:2 ≤ m) :
    ∑ s:DenseD (2*m*h), ∑ l, evalNeTop F ι Φ s l ≤ 4*((2*m*h:ℕ)*(2*m*(1/m^2+2*κ))) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ ((2*m*h:ℕ)*(2*m*(1/m^2+2*κ))) fun l _ => ?_).trans_eq
    (by simp)
  rw [sumEqExt l.1]
  exact (sum_le_card_nsmul _ _ _ fun r _ => hΦ.sumLePow10 hι hm l.1 l.2 r).trans_eq (by simp)
/-- 用κ+2/m控制两项之差 -/
theorem SuccH.tgtAbsSubLe (hι:SuccH F ι Φ κ) (s:DenseD (2*m*h)) (l:curveSubm) :
    |F.d (Φ (withLp3 s)) (ι (target (oneLeVal s) l))-1| ≤ κ+2/m :=
  (abs_sub_le ..).trans (add_le_add (hι _ (addBdLe s) _) (distTgt s l))
/-- 用κ+1/m控制F.d -/
theorem SuccH.exTopLeAdd (hι:SuccH F ι Φ κ) (e:mvMat (2*m*h)) :
    F.d (Φ (withLp2 (lastA e))) (ι (elimCenterInv (exTop e))) ≤ κ+1/m := by
  have := (abs_le.1 (hι _ (isLeBdLe (lastA e)) (elimCenterInv (exTop e)))).2
  linarith [distBd137 e]
end APF.GridNetworks.DivRev
end

/- P.M00329 -/
section
open Finset Filter Topology
namespace APF
variable {V V':Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]
variable {O:MemMaxMax} [Nonempty V]
/-- 求和保持MemExp -/
theorem MemExp.orderDualA {ι:Type} [Fintype ι] [DecidableEq ι] {W:ι → V → Type} [∀ i v, Fintype (W i v)]
    {S:ι → (∀ v, X v) → ℚ} {T: ∀ i, (∀ v, W i v) → ℚ} (hT: ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h: ∀ i, MemExp O (S i) (T i)):MemExp O (∑ i, S i) (sumSm T) :=
  OrderDual.comapHq hT h
omit [Nonempty V] in
/-- 比较val第1参数的影响 -/
theorem TensVal.distLeAdd.le' {P:Type} {F:TensVal P} (hF:F.distLeAdd O) {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ}
    (hT:Integral T) (h0:T ≠ 0) (h:MemExp O S T) (y:V → P):F.val (labT S y) ≤ F.val (labT T y) := by
  rcases eq_or_ne S 0 with rfl | hS0
  · rw [F.zero]
    exact F.valNonneg3 _
  obtain ⟨q, hq, hS⟩ := cNeAbs S
  have hq':(q:ℚ) ≠ 0 := by positivity
  rw [← F.smul hq' S y]
  exact hF.le hT h0 (h.stepH q) hS (smul_ne_zero hq' hS0) y
/-- 张量赋值中有MemExp O S T -/
theorem MemExp.expBd12 {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} (hT:Integral T) (h0:T ≠ 0)
    (h: ∀ F:TensVal V, F.distLeAdd O → F.val (labT S id) ≤ F.val (labT T id)):MemExp O S T := by
  inhabit V
  exact OrderDual.h0Push hT h0 h
end APF
end

/- P.M13061 -/
section
open Finset Filter Topology
namespace APF.SubInt
/-- 化简得∃ω,f ω≤∑ω,w ω*f ω -/
theorem sumBd12 {Ω:Type} [Fintype Ω] {w:Ω → ℝ} (hw: ∀ ω, 0 ≤ w ω) (hw1: ∑ ω, w ω = 1) (f:Ω → ℝ) :
    ∃ ω, f ω ≤ ∑ ω, w ω*f ω := by
  rcases isEmpty_or_nonempty Ω with mvPowerSeriesPderiv | mvPowerSeriesPderiv
  · simp at hw1
  obtain ⟨dim29, h⟩ := Finite.exists_min f
  exact ⟨dim29, calc f dim29 = ∑ ω, w ω*f dim29 := by rw [← sum_mul, hw1, one_mul]
    _ ≤ _ := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left   (h ω) (hw ω)⟩
/-- 线性组合得k≤⌊2*x⌋₊^n -/
theorem kLePow3 {k n:ℕ} (hn:0 < n) {x:ℝ} (hx:0 ≤ x) (h:(k:ℝ) ≤ x^n):k ≤ ⌊2*x⌋₊ ^ n := by
  rcases lt_or_ge x 1 with h1 | h1
  · have:k < 1 := by exact_mod_cast h.trans_lt (pow_lt_one₀ hx h1 hn.ne')
    omega
  · have:x ≤ ⌊2*x⌋₊ := by linarith [Nat.lt_floor_add_one (2*x)]
    exact_mod_cast h.trans (pow_le_pow_left₀ hx this n)
/-- 由单调性证清分母得x≤y -/
theorem xLeY8 {x y a d:ℝ} (h: ∀ L:ℕ, L*x ≤ L*y+a+d*Real.log (L+1)):x ≤ y := by
  have hl:Tendsto (fun L:ℕ => Real.log (L+1)/L) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)
  have ht:Tendsto (fun L:ℕ => y+a/L+d*(Real.log (L+1)/L)) atTop (𝓝 (y+0+d*0)) :=
    (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat a)).add (hl.const_mul d)
  rw [add_zero, mul_zero, add_zero] at ht
  refine ge_of_tendsto ht ((eventually_gt_atTop 0).mono fun L hL => ?_)
  have hL':(0:ℝ) < L := by exact_mod_cast hL
  refine le_of_mul_le_mul_left ((h L).trans_eq ?_) hL'
  field_simp
variable {P Z Ω:Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  {F:TensVal P} {O:MemMaxMax} {w:Ω → ℝ} {σ:Ω → Z → P} {X:P → Type} [∀ p, Fintype (X p)]
  {ι:Type} [Fintype ι] [DecidableEq ι] {Y:P ⊕ Z → Type} [∀ v, Fintype (Y v)]
omit [Nonempty P] in
/-- 选取ω控制F.val -/
theorem polyBd33 (hw: ∀ ω, 0 ≤ w ω) (hw1: ∑ ω, w ω = 1) {S:ι → (∀ v, Y v) → ℚ} (hS: ∀ j, S j ≠ 0)
    {L:ℕ} (b:ι → Fin (L+1)): ∃ ω, F.val (labT (push (Sum.elim id (σ ω)) (elimEqMat S b)) id) ≤
      ∑ j, ((b j:ℕ)+1) * ∑ ω, w ω*F.val (labT (S j) (Sum.elim id (σ ω))) := by
  obtain ⟨ω, hω⟩ := sumBd12 hw hw1 fun ω => ∑ j, ((b j:ℕ)+1)*F.val (labT (S j) (Sum.elim id (σ ω)))
  refine ⟨ω, le_trans (le_of_eq ?_) (hω.trans_eq ?_)⟩
  · rw [F.push', elimEqMat, matNeAbs, F.intA _ fun m:Σ j, Fin (b j+1) => hS m.1, Fintype.sum_sigma]
    simp
  · simp only [mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm]
omit [DecidableEq ι] in
/-- 用对数控制指数 -/
theorem poly44 {D:P → Type} [∀ p, Fintype (D p)] {U:(∀ p, D p) → ℚ} {m:ι → ℝ} (hm: ∀ j, 0 ≤ m j)
    {G Λ:ℝ} (hG:F.g (id:P → P) ≤ G) (h0:0 < G) (hΛ:1 ≤ Λ) {L:ℕ} {b:ι → ℕ}
    (hU:F.val (labT U id) ≤ ∑ j, (b j+1)*m j) :
    F.val (labT (tensKron (eqTens (A := Fin ⌊2*(Λ^L / ∏ j, Real.exp (m j/G)^b j)⌋₊) univ) U) id) ≤
      L*(G*Real.log Λ)+(G*Real.log 2 + ∑ j, m j) := by
  generalize hN: ⌊2*(Λ^L / ∏ j, Real.exp (m j/G)^b j)⌋₊ = N
  rcases N.eq_zero_or_pos with rfl | hpos
  · have:tensKron (eqTens (A := Fin 0) univ) U = 0 := funext fun z => (z (Classical.arbitrary P)).1.elim0
    rw [this, F.zero]
    have := Real.log_nonneg hΛ
    have := Real.log_nonneg one_le_two
    have := sum_nonneg fun j (_:j ∈ univ) => hm j
    positivity
  have diffExp:Real.log N ≤ Real.log 2+(L*Real.log Λ-(∑ j, b j*m j)/G) := by
    refine (Real.log_le_log (by exact_mod_cast hpos) (hN ▸ Nat.floor_le (by positivity))).trans_eq ?_
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_prod fun j _ => by positivity, sum_div]
    simp only [Real.log_pow, Real.log_exp, mul_div_assoc]
  have hG' := (mul_le_mul_of_nonneg_right hG (Real.log_natCast_nonneg N)).trans
    (mul_le_mul_of_nonneg_left diffExp h0.le)
  rw [mul_add, mul_sub, mul_div_cancel₀ _ h0.ne'] at hG'
  refine (F.mulLeMax _ _ _).trans ?_
  rw [F.mvPE, Fintype.card_fin]
  simp only [add_mul, one_mul, sum_add_distrib] at hU
  linarith
/-- 反证时用二重和控制指数 -/
theorem expBd53 (hF:F.distLeAdd O) (hw: ∀ ω, 0 ≤ w ω) (hw1: ∑ ω, w ω = 1) {B:(∀ p, X p) → ℚ} (hB:B ≠ 0)
    {S:ι → (∀ v, Y v) → ℚ} (hS: ∀ j, Integral (S j) ∧ S j ≠ 0) (h:MemExp O (push Sum.inl B) (∑ j, S j)) {G:ℝ}
    (hG:F.g (id:P → P) ≤ G) (h0:0 < G):Real.exp (F.val (labT B id)/G) ≤
      ∑ j, Real.exp ((∑ ω, w ω*F.val (labT (S j) (Sum.elim id (σ ω))))/G) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j₀⟩⟩
  · rw [Fintype.sum_empty] at h
    exact absurd (sEqZero h) (pushNeZero hB _)
  set m:ι → ℝ := fun j => ∑ ω, w ω*F.val (labT (S j) (Sum.elim id (σ ω))) with hMEqAdd
  have hm: ∀ j, 0 ≤ m j := fun j => sum_nonneg fun ω _ => mul_nonneg (hw ω) (F.valNonneg3 _)
  have hc: ∀ j, 1 ≤ Real.exp (m j/G) := fun j => Real.one_le_exp (div_nonneg (hm j) h0.le)
  set Λ := ∑ j, Real.exp (m j/G) with exp162
  have hΛ:1 ≤ Λ := (hc j₀).trans (single_le_sum (f := fun j => Real.exp (m j/G)) (fun j _ => (Real.exp_pos _).le)
    (mem_univ j₀))
  rw [← Real.le_log_iff_exp_le (one_pos.trans_le hΛ), div_le_iff₀' h0]
  refine xLeY8 (a := G*Real.log 2 + ∑ j, m j) (d := F.g (id:P → P)*Fintype.card ι) fun L => ?_
  choose ω hω using fun b:ι → Fin (L+1) => polyBd33 (F := F) (σ := σ) hw hw1 (fun j => (hS j).2) b
  let N:(ι → Fin (L+1)) → ℕ := fun b => ⌊2*(Λ^L / ∏ j, Real.exp (m j/G)^(b j:ℕ))⌋₊
  have hcov := val46 hB hS h L (N := N)
    (fun n hn b => kLePow3 hn (by positivity) (sum130 hc n L b)) fun b => σ (ω b)
  have hNeA:val6 S N (fun b => σ (ω b)) ≠ 0 := by
    have:Nonempty (Fin (N 0)) := by
      refine ⟨⟨0, Nat.floor_pos.2 ?_⟩⟩
      simp only [Pi.zero_apply, Fin.val_zero, pow_zero, prod_const_one, div_one]
      linarith [one_le_pow₀ (n := L) hΛ]
    exact (MaxH.sub44 _ 0).rkBd.lamNeZero
      (valNeZero9 (neIffArbitrary _) (pushNeZero (intNeZero fun _ => (hS _).2) _))
  have hvalAux := (TensVal.distLeAdd.le' hF (intVal (fun j => (hS j).1) N _) hNeA hcov id).trans
    (F.logBd24 _ id (le_trans (F.valNonneg3 _) (poly44 hm hG h0 hΛ (L := L) (hω 0)))
      fun b => poly44 hm hG h0 hΛ (hω b))
  rw [F.pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_succ] at hvalAux
  exact hvalAux.trans_eq (by ring)
end APF.SubInt
end

/- P.M53543 -/
section
open Finset
namespace APF.SubInt
open SpaceAt
/-- 由sum_subtype推得sum351 -/
theorem sum351 {ι M:Type} [Fintype ι] [AddCommMonoid M] (p:ι → Prop) [DecidablePred p] {f:ι → M}
    (h: ∀ j, f j ≠ 0 → p j): ∑ j, f j = ∑ j:{j // p j}, f j := by
  rw [← sum_subtype (univ.filter p) (by simp) f, sum_filter_of_ne fun j _ => h j]
/-- IndepH含O及F -/
structure IndepH (P Z Ω:Type) [Fintype Ω] where
  O:MemMaxMax
  F:TensVal P
  w:Ω → ℝ
  σ:Ω → Z → P
  mod:F.distLeAdd O
  nonneg: ∀ ω, 0 ≤ w ω
  total: ∑ ω, w ω = 1
namespace IndepH
variable {P Z Ω:Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D:IndepH P Z Ω)
  {X X':P → Type} {Y Y' Y'':P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (X' p)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]
/-- 取G为D.F.g (id:P→P)+1 -/
noncomputable def G:ℝ := D.F.g (id:P → P)+1
/-- 用指数定义φ -/
noncomputable def φ (B:(∀ p, X p) → ℚ):ℝ := Real.exp (D.F.val (labT B id)/D.G)
open Classical in
/-- 按条件分段定义u -/
noncomputable def u (T:(∀ v, Y v) → ℚ):ℝ := if T = 0 then 0 else Real.exp (eNNRealLeBall D.F D.w D.σ (labT T id)/D.G)
omit [Fintype Z] [DecidableEq Z] in
/-- 按定义证线性组合得0<D.G -/
theorem valPos63:0 < D.G := by linarith [D.F.valNonneg17 (id:P → P), show D.G = D.F.g (id:P → P)+1 from rfl]
omit [Fintype Z] [DecidableEq Z] in
/-- 张量赋值中D.φ B为正 -/
theorem valPos48 (B:(∀ p, X p) → ℚ):0 < D.φ B := Real.exp_pos _
omit [Fintype Z] [DecidableEq Z] in
/-- 将φ值化为D.φ B*D.φ B' -/
theorem mul334 {B:(∀ p, X p) → ℚ} {B':(∀ p, X' p) → ℚ} (h:B ≠ 0) (h':B' ≠ 0) :
    D.φ (tensKron B B') = D.φ B*D.φ B' := by
  rw [φ, D.F.mul B B' id h h', add_div, Real.exp_add]
  rfl
/-- 化简证D.u为零 -/
theorem valLeGam:D.u (0:(∀ v, Y v) → ℚ) = 0 := by simp [u]
/-- 把D.u T化为指数 -/
theorem exp46 {T:(∀ v, Y v) → ℚ} (h:T ≠ 0):D.u T = Real.exp (eNNRealLeBall D.F D.w D.σ (labT T id)/D.G) := by
  simp [u, h]
/-- 分类得0≤D.u T -/
theorem valNonneg173 (T:(∀ v, Y v) → ℚ):0 ≤ D.u T := by
  unfold u
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]
/-- 逐项比较得D.u S≤D.u T -/
theorem eqNeLeLe {S:(∀ v, Y v) → ℚ} {T:(∀ v, Y' v) → ℚ} (h:RatTens S T):D.u S ≤ D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · exact D.valLeGam.trans_le (D.valNonneg173 T)
  rw [D.exp46 hS, D.exp46 (h.lamNeZero hS), Real.exp_le_exp]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (TensVal.rkBd _ h id) (D.nonneg ω)) D.valPos63.le
/-- 推出D.u (tensKron S T)=D.u S*D.u T -/
theorem mul474 (S:(∀ v, Y v) → ℚ) (T:(∀ v, Y' v) → ℚ):D.u (tensKron S T) = D.u S*D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · rw [show tensKron (0:(∀ v, Y v) → ℚ) T = 0 from funext fun _ => zero_mul _, valLeGam, valLeGam, zero_mul]
  rcases eq_or_ne T 0 with rfl | hT
  · rw [show tensKron S (0:(∀ v, Y' v) → ℚ) = 0 from funext fun _ => mul_zero _, valLeGam, valLeGam, mul_zero]
  rw [D.exp46 (valNeZero9 hS hT), D.exp46 hS, D.exp46 hT, poly32 _ _ hS hT, add_div, Real.exp_add]
omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
/-- 将eNNRealLeBall值化为D.F.val x -/
theorem poly33 (x:LabTens P):eNNRealLeBall D.F D.w D.σ (labT x.T (Sum.inl ∘ x.y)) = D.F.val x := by
  rw [← one_mul (D.F.val x), ← D.total, sum_mul]
  rfl
/-- 改写得D.u (push Sum.inl B)=D.φ B -/
theorem push5 {B:(∀ p, X p) → ℚ} (h:B ≠ 0):D.u (push Sum.inl B) = D.φ B := by
  rw [D.exp46 (pushNeZero h _), poly20 D.F D.σ (labT B Sum.inl), φ, ← D.poly33 (labT B id)]
  rfl
/-- 要求存在ι满足有界条件 -/
def IntH (T:(∀ v, Y v) → ℚ) (r:ℝ):Prop :=
  ∃ (ι:Type) (_:Fintype ι) (S:ι → (∀ v, Y v) → ℚ), T = ∑ j, S j ∧ (∀ j, Integral (S j)) ∧ ∑ j, D.u (S j) ≤ r
variable {D} {T T':(∀ v, Y v) → ℚ} {W:(∀ v, Y' v) → ℚ} {r r':ℝ}
/-- 化简得D.IntH T (D.u T) -/
theorem IntH.self (h:Integral T):D.IntH T (D.u T) :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩
/-- 张量赋值中有D.IntH T r' -/
theorem IntH.mono (h:D.IntH T r) (hr:r ≤ r'):D.IntH T r' :=
  let ⟨ι, _, S, hT, hS, hu⟩ := h
  ⟨ι, _, S, hT, hS, hu.trans hr⟩
/-- 张量赋值中有0≤r -/
theorem IntH.valNonneg3 (h:D.IntH T r):0 ≤ r :=
  let ⟨_, _, _, _, _, hu⟩ := h
  (sum_nonneg fun _ _ => D.valNonneg173 _).trans hu
/-- 化简得Integral T -/
theorem IntH.valLeMul (h:D.IntH T r):Integral T := by
  obtain ⟨ι, _, S, rfl, hS, -⟩ := h
  intro x
  choose n hn using fun j => hS j x
  exact ⟨∑ j, n j, by simp [hn]⟩
/-- 化简得D.IntH (T+T') (r+r') -/
theorem IntH.add (h:D.IntH T r) (h':D.IntH T' r'):D.IntH (T+T') (r+r') := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  obtain ⟨ι', _, S', rfl, hS', hu'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim S S', by simp, Sum.forall.2 ⟨hS, hS'⟩, ?_⟩
  simpa using add_le_add hu hu'
/-- 逐点得D.IntH W r -/
theorem IntH.rkBd19 (h:D.IntH T r) (hW:MaxH W T):D.IntH W r := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  obtain ⟨C, hC⟩ := hW
  have hres: ∀ j, MaxH (applyMaps (fun v a b => (C v a b:ℚ)) (S j)) (S j) := fun j => ⟨C, fun _ => rfl⟩
  exact ⟨ι, _, _, (funext hC).trans (sum29 ..), fun j => (hres j).valLeMul (hS j),
    (sum_le_sum fun j _ => D.eqNeLeLe (hres j).rkBd).trans hu⟩
/-- 推出D.IntH (tensKron T W) (r*D.u W) -/
protected theorem IntH.kronMapEqTr (h:D.IntH T r) (hW:Integral W):D.IntH (tensKron T W) (r*D.u W) := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  refine ⟨ι, inferInstance, fun j => tensKron (S j) W, funext fun z => by simp [tensKron, sum_mul], fun j => (hS j).kronMapEqTr hW, ?_⟩
  simp only [mul474, ← sum_mul]
  exact mul_le_mul_of_nonneg_right hu (D.valNonneg173 W)
variable [Nonempty P]
/-- 逐项比较得D.φ B≤r -/
theorem IntH.le {B:(∀ p, X p) → ℚ} (h:D.IntH T r) (hB:B ≠ 0) (hle:MemExp D.O (push Sum.inl B) T) :
    D.φ B ≤ r := by
  classical
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  rw [sum351 (fun j => S j ≠ 0) fun _ h => h] at hle
  rw [sum351 (fun j => S j ≠ 0) fun _ h h0 => h (by rw [h0, valLeGam])] at hu
  have hsum := expBd53 D.mod D.nonneg D.total (σ := D.σ) hB (S := fun j:{j // S j ≠ 0} => S j)
    (fun j => ⟨hS j.1, j.2⟩) hle (G := D.G) (le_add_of_nonneg_right zero_le_one) D.valPos63
  refine hsum.trans (le_trans (sum_le_sum fun j _ => ?_) hu)
  rw [D.exp46 j.2]
  rfl
/-- 选取U满足MemExp -/
theorem IntH.exIntH {S S':(∀ v, Y'' v) → ℚ} (h:D.IntH T r) (h':D.IntH W r') (hT:T ≠ 0) (hW:W ≠ 0)
    (hS:MemExp D.O S T) (hS':MemExp D.O S' W) :
    ∃ U:(∀ v, Σ _:Bool, Y v × Y' v) → ℚ, MemExp D.O (S+S') U ∧ D.IntH U (r+r') := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hT
  obtain ⟨y', hy'⟩ := Function.ne_iff.1 hW
  let R:Bool → (∀ v, Y v × Y' v) → ℚ := fun b z => cond b (T fun v => (z v).1) (W fun v => (z v).2)
  have h₁:D.IntH (R true) r := h.rkBd19 (MaxH.sub' (fun _ => Prod.fst) fun _ => rfl)
  have h₂:D.IntH (R false) r' := h'.rkBd19 (MaxH.sub' (fun _ => Prod.snd) fun _ => rfl)
  have r₁:RatTens T (R true) := RatTens.sub' (fun v a => (a, y' v)) fun _ => rfl
  have r₂:RatTens W (R false) := RatTens.sub' (fun v a => (y v, a)) fun _ => rfl
  have hsum := MemExp.orderDualA (O := D.O) (S := fun b => cond b S S') (T := R)
    (Bool.forall_bool.2 ⟨⟨h₂.valLeMul, r₂.lamNeZero hW⟩, h₁.valLeMul, r₁.lamNeZero hT⟩)
    (Bool.forall_bool.2 ⟨hS'.zX5 h₂.valLeMul r₂, hS.zX5 h₁.valLeMul r₁⟩)
  obtain ⟨R', hR', hres⟩ := sum58 (W := fun _:Bool => fun v => Y v × Y' v) R
  rw [Fintype.sum_bool] at hsum hR'
  exact ⟨_, hsum, hR' ▸ (h₁.rkBd19 (hres true)).add (h₂.rkBd19 (hres false))⟩
end IndepH
end APF.SubInt
end

/- P.M69465 -/
section
open Finset
namespace APF.SubInt.IndepH
open SpaceAt
variable {P Z Ω:Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D:IndepH P Z Ω)
  {X:P → Type} {Y Y' Y'':P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Y' v)]
  [∀ v, Fintype (Y'' v)]
/-- 要求存在X满足各项条件 -/
def IntPush (U:(∀ v, Y v) → ℚ) (r:ℝ):Prop :=
  ∃ (X:P → Type) (_: ∀ p, Fintype (X p)) (B:(∀ p, X p) → ℚ) (Y':P ⊕ Z → Type) (_: ∀ v, Fintype (Y' v))
    (T:(∀ v, Y' v) → ℚ), Integral B ∧ B ≠ 0 ∧ MemExp D.O (tensKron (push Sum.inl B) U) T ∧ D.IntH T (r*D.φ B)
variable {D} {U U':(∀ v, Y v) → ℚ} {r r':ℝ}
omit [∀ v, Fintype (Y v)] in
/-- 由单调性得D.IntPush U r' -/
theorem IntPush.mono (h:D.IntPush U r) (hr:r ≤ r'):D.IntPush U r' :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle, hT.mono (mul_le_mul_of_nonneg_right hr (D.valPos48 B).le)⟩
omit [∀ v, Fintype (Y v)] in
/-- 张量赋值中有0≤r -/
theorem IntPush.valNonneg3 (h:D.IntPush U r):0 ≤ r :=
  let ⟨_, _, B, _, _, _, _, _, _, hT⟩ := h
  nonneg_of_mul_nonneg_left hT.valNonneg3 (D.valPos48 B)
variable [Nonempty P]
/-- 张量赋值中有D.IntPush W r -/
theorem IntPush.rkBd {W:(∀ v, Y' v) → ℚ} (h:D.IntPush U r) (hW:RatTens W U):D.IntPush W r :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle.inlLeRfl2 hT.valLeMul ((RatTens.reflA _).kronMapEqTr hW), hT⟩
/-- 选取T满足Integral -/
theorem exInt {V:Type} {A:V → Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (A v)] (T:(∀ v, A v) → ℚ): ∃ T':(∀ v, A v) → ℚ, Integral T' ∧ RatTens T T' ∧ RatTens T' T := by
  obtain ⟨q, hq, hT⟩ := cNeAbs T
  have := RatTens.smul (q:ℚ)⁻¹ ((q:ℚ) • T)
  rw [inv_smul_smul₀ (by exact_mod_cast hq.ne')] at this
  exact ⟨_, hT, this, RatTens.smul _ T⟩
/-- 由单调性得D.IntPush U (D.u U) -/
theorem IntPush.self (U:(∀ v, Y v) → ℚ):D.IntPush U (D.u U) := by
  obtain ⟨T, hT, h₁, h₂⟩ := exInt U
  refine ⟨fun _ => Unit, inferInstance, eqTens univ, Y, inferInstance, T, intAux2 _, neIffArbitrary _,
    MemExp.zX2 hT (RatTens.trans ?_ h₁), (IntH.self hT).mono ?_⟩
  · exact RatTens.sub' (fun _ => Prod.snd) fun x => by simp [tensKron, push, eqTens]
  · rw [φ, D.F.mvPE]
    simpa using D.eqNeLeLe h₂
/-- 逐点得D.IntPush (U+U') (r+r') -/
theorem IntPush.add (h:D.IntPush U r) (h':D.IntPush U' r'):D.IntPush (U+U') (r+r') := by
  rcases eq_or_ne U 0 with rfl | hU
  · simpa using h'.mono (le_add_of_nonneg_left h.valNonneg3)
  rcases eq_or_ne U' 0 with rfl | hU'
  · simpa using h.mono (le_add_of_nonneg_right h'.valNonneg3)
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  obtain ⟨X', _, B', Y₂, _, T', hB', h0Aux, hle', hT'⟩ := h'
  have hNeA:T ≠ 0 := fun e => valNeZero9 (pushNeZero h0 _) hU (sEqZero (e ▸ hle))
  have hne':T' ≠ 0 := fun e => valNeZero9 (pushNeZero h0Aux _) hU' (sEqZero (e ▸ hle'))
  have p₁ := hT.kronMapEqTr (hB'.push Sum.inl)
  have p₂ := hT'.kronMapEqTr (hB.push Sum.inl)
  have l₁:MemExp D.O (tensKron (push Sum.inl (tensKron B B')) U) (tensKron T (push Sum.inl B')) :=
    (hle.kronMapEqTr _ (hB'.push _)).inlLeRfl2 p₁.valLeMul <| RatTens.sub'
      (fun _ a => ((fun p => (a.1 p).1, a.2), fun p => (a.1 p).2)) fun x => mul_right_comm ..
  have l₂:MemExp D.O (tensKron (push Sum.inl (tensKron B B')) U') (tensKron T' (push Sum.inl B)) :=
    (hle'.kronMapEqTr _ (hB.push _)).inlLeRfl2 p₂.valLeMul <| RatTens.sub'
      (fun _ a => ((fun p => (a.1 p).2, a.2), fun p => (a.1 p).1)) fun x => by simp only [tensKron, push]; ring
  obtain ⟨R, hR, powBd76⟩ := p₁.exIntH p₂ (valNeZero9 hNeA (pushNeZero h0Aux _)) (valNeZero9 hne' (pushNeZero h0 _)) l₁ l₂
  refine ⟨_, inferInstance, tensKron B B', _, inferInstance, R, hB.kronMapEqTr hB', valNeZero9 h0 h0Aux, ?_, powBd76.mono (le_of_eq ?_)⟩
  · rwa [show tensKron (push Sum.inl (tensKron B B')) (U+U') = _+_ from funext fun _ => mul_add ..]
  · rw [D.push5 h0, D.push5 h0Aux, D.mul334 h0 h0Aux]
    ring
/-- 用sub推出D.IntPush -/
theorem IntPush.exIntBd (h:D.IntPush U r) (W:(∀ v, Y' v) → ℚ):D.IntPush (tensKron W U) (D.u W*r) := by
  obtain ⟨W', hW, h₁, h₂⟩ := exInt W
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have p := hT.kronMapEqTr hW
  refine IntPush.rkBd (U := tensKron W' U)
    ⟨X, inferInstance, B, _, _, _, hB, h0, (hle.kronMapEqTr _ hW).inlLeRfl2 p.valLeMul ?_, p.mono ?_⟩ (h₁.kronMapEqTr (RatTens.reflA U))
  · exact RatTens.sub' (fun _ a => ((a.1, a.2.2), a.2.1)) fun x => by simp only [tensKron]; ring
  · calc r*D.φ B*D.u W' ≤ r*D.φ B*D.u W := mul_le_mul_of_nonneg_left (D.eqNeLeLe h₂) hT.valNonneg3
      _ = _ := by ring
/-- 推出D.IntPush U ((D.φ T)⁻¹*r) -/
theorem IntPush.hTExInt {T:(∀ p, X p) → ℚ} (h0:T ≠ 0) (h:D.IntPush (tensKron (push Sum.inl T) U) r) :
    D.IntPush U ((D.φ T)⁻¹*r) := by
  obtain ⟨T', hT', h₁, h₂⟩ := exInt T
  obtain ⟨X', _, B, Y₁, _, R, hB, hB0, hle, hR⟩ := h.rkBd ((h₂.push Sum.inl).kronMapEqTr (RatTens.reflA U))
  have hφ:D.φ T' = D.φ T := by rw [φ, φ, le_antisymm (D.F.rkBd h₂ id) (D.F.rkBd h₁ id)]
  refine ⟨_, inferInstance, tensKron B T', Y₁, _, R, hB.kronMapEqTr hT', valNeZero9 hB0 (h₁.lamNeZero h0),
    hle.inlLeRfl2 hR.valLeMul ?_, hR.mono (le_of_eq ?_)⟩
  · exact RatTens.sub' (fun _ a => (fun p => (a.1 p).1, fun p => (a.1 p).2, a.2)) fun x => mul_assoc ..
  · rw [D.mul334 hB0 (h₁.lamNeZero h0), hφ]
    field_simp [(D.valPos48 T).ne']
/-- 推出D.IntPush (tensKron S U) r -/
theorem IntPush.hUExInt {S:(∀ v, Y' v) → ℚ} {T:(∀ v, Y'' v) → ℚ} (hST:MemExp D.O S T) (h:D.IntPush (tensKron T U) r) :
    D.IntPush (tensKron S U) r := by
  obtain ⟨U', hU', h₁, h₂⟩ := exInt U
  obtain ⟨X, _, B, Y₁, _, R, hB, h0, hle, hR⟩ := h.rkBd ((RatTens.reflA T).kronMapEqTr h₂)
  refine IntPush.rkBd (U := tensKron S U') ⟨X, inferInstance, B, Y₁, _, R, hB, h0, ?_, hR⟩ ((RatTens.reflA S).kronMapEqTr h₁)
  have step := (hST.kronMapEqTr _ ((hB.push Sum.inl).kronMapEqTr hU')).trans hR.valLeMul (hle.inlLeRfl2 hR.valLeMul
    (RatTens.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..))
  exact step.inlLeRfl2 hR.valLeMul (RatTens.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..)
/-- 张量赋值中有1≤r -/
theorem IntPush.logBd2 (h:D.IntPush (fun _:P ⊕ Z → Unit => 1) r):1 ≤ r := by
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have := hT.le h0 (hle.inlLeRfl2 hT.valLeMul (RatTens.sub' (fun _ a => (a, ())) fun x => (mul_one _).symm))
  exact (le_mul_iff_one_le_left (D.valPos48 B)).1 this
variable (D)
/-- 用下确界定义ν -/
noncomputable def ν (U:MulSec.TensObj ℚ (P ⊕ Z)):ℝ := sInf {r | D.IntPush U.f r}
variable {D} {A A':MulSec.TensObj ℚ (P ⊕ Z)}
omit [Nonempty P] in
/-- 张量赋值中有D.ν A≤r -/
theorem dimBd7 (h:D.IntPush A.f r):D.ν A ≤ r := csInf_le ⟨0, fun _ h => IntPush.valNonneg3 h⟩ h
/-- 张量赋值中有r≤D.ν A -/
theorem rBd18 (h: ∀ r', D.IntPush A.f r' → r ≤ r'):r ≤ D.ν A := le_csInf ⟨_, IntPush.self A.f⟩ h
/-- 改写得D.ν A'≤c*D.ν A -/
theorem mulBd83 {c:ℝ} (hc:0 < c) (h: ∀ r, D.IntPush A.f r → D.IntPush A'.f (c*r)):D.ν A' ≤ c*D.ν A := by
  rw [← div_le_iff₀' hc]
  exact rBd18 fun r hr => (div_le_iff₀' hc).2 (dimBd7 (h r hr))
/-- 改写得MulSec.ProjVarsCond2 D.ν -/
theorem monoRBd:MulSec.ProjVarsCond2 D.ν where
  mono S T h := rBd18 fun _ hr => dimBd7 (hr.rkBd h)
  add X _ S T := by
    rw [← sub_le_iff_le_add]
    refine rBd18 fun r hr => ?_
    rw [sub_le_comm]
    exact rBd18 fun r' hr' => sub_le_iff_le_add'.2 (dimBd7 (hr.add hr'))
  zero X _ := le_antisymm ((dimBd7 (IntPush.self _)).trans_eq D.valLeGam) (rBd18 fun _ h => h.valNonneg3)
/-- 改写证双向比较得D.ν 1=1 -/
theorem one60:D.ν 1 = 1 := by
  refine le_antisymm ((dimBd7 (IntPush.self _)).trans_eq ?_) (rBd18 fun _ h => h.logBd2)
  have h1:(fun _:P ⊕ Z → Unit => (1:ℚ)) ≠ 0 := fun e => one_ne_zero (congrFun e fun _ => ())
  exact (D.exp46 h1).trans (by rw [valEqZero305, zero_div, Real.exp_zero])
end APF.SubInt.IndepH
end

/- P.M78498 -/
section
open Finset
namespace APF.SubInt.IndepH
open SpaceAt MulSec
variable {P Z Ω:Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] [Inhabited P]
  (D:IndepH P Z Ω)
/-- 选取ψ控制ψ S -/
theorem exExpMat: ∃ ψ:TensObj ℚ (P ⊕ Z) → ℝ, smSMon ψ ∧ (∀ W:TensObj ℚ (P ⊕ Z), W.f ≠ 0 → ψ W ≤ D.u W.f) ∧
    (∀ x:LabTens P, x.T ≠ 0 → Real.exp (D.F.val x/D.G) ≤ ψ (mat26 (push (Sum.inl ∘ x.y) x.T))) ∧
    ∀ S T:TensObj ℚ (P ⊕ Z), MemExp D.O S.f T.f → ψ S ≤ ψ T := by
  have drop: ∀ U:TensObj ℚ (P ⊕ Z), APF.RatTens U.f (1*U).f := fun U =>
    APF.RatTens.sub' (fun _ a => ((), a)) fun _ => (one_mul _).symm
  have pad: ∀ U:TensObj ℚ (P ⊕ Z), APF.RatTens (1*U).f U.f := fun U =>
    APF.RatTens.sub' (fun _ => Prod.snd) fun _ => one_mul _
  obtain ⟨ψ, hψ, H⟩ := (monoRBd (D := D)).eval2 one60
    {r | (∃ W:TensObj ℚ (P ⊕ Z), W.f ≠ 0 ∧ r = (1, W, D.u W.f, 1)) ∨
      (∃ x:LabTens P, x.T ≠ 0 ∧ r = (Real.exp (D.F.val x/D.G), 1, 1, mat26 (push (Sum.inl ∘ x.y) x.T))) ∨
      ∃ S T:TensObj ℚ (P ⊕ Z), MemExp D.O S.f T.f ∧ r = (1, S, 1, T)} (by
      rintro _ (⟨W, hW, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨S, T, h, rfl⟩) U <;> simp only [one_mul]
      · exact mulBd83 (D.exp46 hW ▸ Real.exp_pos _) fun r hr => (hr.rkBd (drop U)).exIntBd W.f
      · have hφ:D.φ (push x.y x.T) = Real.exp (D.F.val x/D.G) := by rw [φ, D.F.push']; rfl
        have move:APF.RatTens (push Sum.inl (push x.y x.T)) (push (Sum.inl ∘ x.y:x.V → P ⊕ Z) x.T) :=
          APF.RatTens.sub' (fun _ a v => a (x.y v) v) fun _ => rfl
        rw [← hφ, ← le_inv_mul_iff₀ (D.valPos48 _)]
        exact mulBd83 (inv_pos.2 (D.valPos48 _)) fun r hr =>
          ((hr.rkBd (move.kronMapEqTr (APF.RatTens.reflA U.f))).hTExInt (pushNeZero hx _)).rkBd (pad U)
      · exact rBd18 fun r hr => dimBd7 (IntPush.hUExInt h hr))
  refine ⟨ψ, hψ, fun W hW => ?_, fun x hx => ?_, fun S T h => ?_⟩
  · simpa [hψ.one] using H _ (.inl ⟨W, hW, rfl⟩)
  · simpa [hψ.one] using H _ (.inr (.inl ⟨x, hx, rfl⟩))
  · simpa using H _ (.inr (.inr ⟨S, T, h, rfl⟩))
/-- 选取G满足G.distLeAdd -/
theorem comapSm20: ∃ G:TensVal (P ⊕ Z), G.distLeAdd D.O ∧ G.comapSm Sum.inl = D.F ∧ ∀ x, G.val x ≤ eNNRealLeBall D.F D.w D.σ x := by
  obtain ⟨ψ, hψ, hu, hφ, hmodAux⟩ := D.exExpMat
  obtain ⟨G, hG⟩ := TensVal.log8 hψ
  have hpos: ∀ x:LabTens (P ⊕ Z), x.T ≠ 0 → 0 < ψ (mat26 (push x.y x.T)) := fun x hx =>
    let ⟨t, ht⟩ := Function.ne_iff.1 (pushNeZero hx x.y)
    one_pos.trans_le (hψ.logBd2 _ t ht)
  have hG0Aux: ∀ {Q:Type} (H:TensVal Q) (x:LabTens Q), x.T = 0 → H.val x = 0 := fun H x hx =>
    (congrArg (fun T => H.val (labT T x.y)) hx).trans (H.zero _)
  have upper: ∀ x, (G.evalIff _ D.valPos63.le).val x ≤ eNNRealLeBall D.F D.w D.σ x := fun x => by
    by_cases hx:x.T = 0
    · exact (hG0Aux _ x hx).trans_le (valNonneg114 _ _ D.nonneg x)
    rw [TensVal.evalIffEqMul2, hG, ← le_div_iff₀' D.valPos63, ← poly20, Real.log_le_iff_le_exp (hpos x hx)]
    exact (hu _ (pushNeZero hx _)).trans_eq (D.exp46 (pushNeZero hx _))
  refine ⟨G.evalIff _ D.valPos63.le, TensVal.distLeAdd.evalIff (fun {V} _ _ _ _ _ _ S T y _ _ hS hT h => ?_) _ _,
    TensVal.ext (funext fun x => le_antisymm ((upper _).trans_eq (D.poly33 x)) ?_), upper⟩
  · rcases isEmpty_or_nonempty V with hV | hV
    · rw [G.const S y fun v => isEmptyElim v, G.const T y fun v => isEmptyElim v]
    rw [hG, hG]
    exact Real.log_le_log (hpos (labT S y) hS) (hmodAux _ _ (h.push y))
  · by_cases hx:x.T = 0
    · exact (hG0Aux _ x hx).trans_le (TensVal.valNonneg3 _ x)
    show _ ≤ D.G*G.val (labT x.T (Sum.inl ∘ x.y))
    rw [hG, ← div_le_iff₀' D.valPos63, Real.le_log_iff_exp_le (hpos (labT x.T (Sum.inl ∘ x.y)) hx)]
    exact hφ x hx
end APF.SubInt.IndepH
end

/- P.M13128 -/
section
open Finset
namespace APF.ForTranscendental.ProdType
variable {X Y R A B A' B':Type}
/-- 按条件分段定义mvPGtBit -/
def mvPGtBit [DecidableEq X] (x:Fin 4 → X):ℤ := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0
/-- 用求和定义signType2 -/
def signType2 [Fintype A] [Fintype B] (T:Fin 4 → X → A → B → SignType) (x:Fin 4 → X):ℤ :=
  ∑ hAbel, ∑ i₂₃, ∑ signType_10, ∑ signType_9, (T 0 (x 0) hAbel signType_10:ℤ)*(T 1 (x 1) hAbel signType_9:ℤ) *
    (T 2 (x 2) i₂₃ signType_9:ℤ)*(T 3 (x 3) i₂₃ signType_10:ℤ)
/-- 将t.contract化为商 -/
theorem intgEqExp {N:ℕ} (t:DyadicTable N) (x:Fin 4 → Fin (2^N)) :
    t.contract x = signType2 t.table x/2^t.h := by
  simp [DyadicTable.contract, signType2]
/-- 用基数控制绝对值 -/
theorem cardType [Fintype A] [Fintype B] (T:Fin 4 → X → A → B → SignType) (x:Fin 4 → X) :
    |signType2 T x| ≤ (Fintype.card A*Fintype.card B:ℕ)^2 := by
  have one: ∀ a b c d:SignType, |(a:ℤ)*b*c*d| ≤ 1 := by decide
  have step: ∀ {ι:Type} [Fintype ι] (f:ι → ℤ) (c:ℤ), (∀ i, |f i| ≤ c) → |∑ i, f i| ≤ Fintype.card ι*c :=
    fun f c h => (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_card_nsmul univ _ c fun i _ => h i)
  refine (step _ _ fun _ => step _ _ fun _ => step _ _ fun _ => step _ _ fun _ => one ..).trans_eq ?_
  push_cast
  ring
/-- 按定义得∑a',f a'=∑a,f (e a) -/
private theorem sum213 [Fintype A] [Fintype A'] {e:A → A'} (he:Function.Injective e) (f:A' → ℤ)
    (h: ∀ a', a' ∉ Set.range e → f a' = 0): ∑ a', f a' = ∑ a, f (e a) :=
  (Fintype.sum_of_injective e he _ _ h fun _ => rfl).symm
/-- 将signType2值化为signType2 T -/
private theorem extend5 [Fintype A] [Fintype B] [Fintype B'] (T:Fin 4 → X → A → B → SignType)
    {e:B → B'} (he:Function.Injective e) :
    signType2 (fun v x i => Function.extend e (T v x i) 0) = signType2 T := by
  have h0: ∀ (g:B → SignType) (k:B'), k ∉ Set.range e → Function.extend e g 0 k = 0 :=
    fun g k hk => Function.extend_apply' _ _ _ hk
  funext x
  refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
  rw [sum213 he _ fun k hk => by simp [h0 _ k hk]]
  refine sum_congr rfl fun k _ => ?_
  rw [sum213 he _ fun k hk => by simp [h0 _ k hk]]
  simp only [he.extend_apply]
/-- 将signType2值化为signType2 T -/
private theorem extend4 [Fintype A] [Fintype A'] [Fintype B] (T:Fin 4 → X → A → B → SignType)
    {e:A → A'} (he:Function.Injective e) :
    signType2 (fun v x => Function.extend e (T v x) 0) = signType2 T := by
  have h0: ∀ (g:A → B → SignType) (i:A'), i ∉ Set.range e → Function.extend e g 0 i = 0 :=
    fun g i hi => Function.extend_apply' _ _ _ hi
  funext x
  unfold signType2
  rw [sum213 he _ fun i hi => by simp [h0 _ i hi]]
  refine sum_congr rfl fun i _ => ?_
  rw [sum213 he _ fun i hi => by simp [h0 _ i hi]]
  simp only [he.extend_apply]
/-- 要求存在p使f=signType2 T -/
def SignType2 (N:ℕ) (f:(Fin 4 → X) → ℤ):Prop :=
  ∃ p ≤ N, ∃ T:Fin 4 → X → Fin (2^p) → Fin (2^(N-p)) → SignType, f = signType2 T
/-- 化简得SignType2 N (signType2 T) -/
theorem embCardLe3 [Fintype A] [Fintype B] (T:Fin 4 → X → A → B → SignType) {p q N:ℕ} (hN:p+q ≤ N)
    (hA:Fintype.card A ≤ 2^p) (hB:Fintype.card B ≤ 2^q):SignType2 N (signType2 T) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := Fin (2^p)) (by simpa using hA)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := B) (β := Fin (2^(N-p)))
    (by simpa using hB.trans (Nat.pow_le_pow_right two_pos (by omega)))
  exact ⟨p, by omega, _, ((extend4 _ e.injective).trans (extend5 T e'.injective)).symm⟩
/-- 整数运算得SignType2 N' f -/
theorem SignType2.mono {N N':ℕ} {f:(Fin 4 → X) → ℤ} (h:SignType2 N f) (hN:N ≤ N'):SignType2 N' f := by
  obtain ⟨p, hp, T, rfl⟩ := h
  exact embCardLe3 T (p := p) (q := N-p) (by omega) (by simp) (by simp)
/-- 逐项证连乘保持SignType2 -/
theorem SignType2.midFldGt {N:ℕ} {f:(Fin 4 → X) → ℤ} (h:SignType2 N f) (a:Fin 4 → Y → SignType) (g:Y → X) :
    SignType2 N fun y => (∏ v, (a v (y v):ℤ))*f fun v => g (y v) := by
  obtain ⟨p, hp, T, rfl⟩ := h
  refine ⟨p, hp, fun v y i k => a v y*T v (g y) i k, funext fun y => ?_⟩
  simp only [signType2, mul_sum, SignType.coe_mul, Fin.prod_univ_four]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring
/-- 要求存在ι满足有界条件 -/
def CardAcc2 (X:Type) [DecidableEq X] (N:ℕ) (J θ acc:ℝ):Prop :=
  ∃ (ι:Type) (_:Fintype ι) (f:ι → (Fin 4 → X) → ℤ) (h:ι → ℕ) (Z:(Fin 4 → X) → ℤ),
    (Fintype.card ι:ℝ) ≤ J ∧ (∀ i, SignType2 N (f i)) ∧
    ∀ x, |θ*mvPGtBit x - ∑ i, (f i x:ℝ)/2^h i-Z x| ≤ acc
variable {N n:ℕ} {J θ acc:ℝ}
/-- 选取J控制J' -/
theorem CardAcc2.accBd (h:CardAcc2 (Fin (2^n)) N J θ acc) (hN:N ≤ n) :
    ∃ J':ℕ, (J':ℝ) ≤ J ∧ HasDyadCycApprox n J' θ acc := by
  obtain ⟨ι, _, f, e, Z, hJA, hf, h⟩ := h
  choose p hp T hT using fun i => (hf i).mono hN
  let t:ι → DyadicTable n := fun i => ⟨p i, hp i, e i, T i⟩
  refine ⟨_, hJA, fun j => t ((Fintype.equivFin ι).symm j), Z, fun x => ?_⟩
  rw [(Fintype.equivFin ι).symm.sum_comp fun i => (t i).contract x]
  simpa only [intgEqExp, t, ← hT, oppositeIndicator, mvPGtBit] using h x
/-- 分类，将求和化为mvPGtBit x -/
private theorem signTypeE7 [Fintype R] [DecidableEq R] (x:Fin 4 → R) :
    ∑ a:R × R, ∏ v, (((if x v = ![a.1, a.2, a.1, a.2] v then 1 else 0:SignType):ℤ)) = mvPGtBit x := by
  rw [Fintype.sum_eq_single (x 0, x 1)]
  · by_cases h0:x 0 = x 2 <;> by_cases h1:x 1 = x 3 <;> simp [mvPGtBit, Fin.prod_univ_four, h0, h1, eq_comm]
  · rintro ⟨a, b⟩ hab
    by_cases h0:x 0 = a <;> by_cases h1:x 1 = b <;> simp_all [Fin.prod_univ_four]
/-- 用if_congr推出CardAcc2 -/
theorem CardAcc2.mvPId6 [DecidableEq X] [DecidableEq Y] [Fintype R] [DecidableEq R] (h:CardAcc2 X N J θ acc)
    (e:Y ≃ X × R):CardAcc2 Y N (J*Fintype.card R^2) θ acc := by
  obtain ⟨ι, _, f, d, Z, hJA, hf, h⟩ := h
  refine ⟨ι × R × R, inferInstance, _, fun i => d i.1,
    fun y => mvPGtBit (fun v => (e (y v)).2)*Z fun v => (e (y v)).1, ?_,
    fun i => (hf i.1).midFldGt (fun v y => if (e y).2 = ![i.2.1, i.2.2, i.2.1, i.2.2] v then 1 else 0) fun y => (e y).1,
    fun y => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, ← sq]
    push_cast
    gcongr
  · have hc:mvPGtBit y = mvPGtBit (fun v => (e (y v)).2)*mvPGtBit fun v => (e (y v)).1 := by
      simp only [mvPGtBit, ← e.injective.eq_iff (a := y _), Prod.ext_iff, ite_zero_mul_ite_zero, mul_one]
      exact if_congr (by tauto) rfl rfl
    have hs := signTypeE7 fun v => (e (y v)).2
    have hle: |(mvPGtBit (fun v => (e (y v)).2):ℝ)| ≤ 1 := by
      unfold mvPGtBit
      split_ifs <;> simp
    have := mul_le_mul hle (h fun v => (e (y v)).1) (abs_nonneg _) zero_le_one
    rw [one_mul, ← abs_mul] at this
    convert this using 2
    rw [Fintype.sum_prod_type, hc, mul_sub, mul_sub, mul_sum]
    simp only [Int.cast_mul, mul_div_assoc, ← sum_mul, ← Int.cast_sum, hs]
    ring
end APF.ForTranscendental.ProdType
end
