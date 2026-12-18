import Conjectures.Goldbach.AlreadRationalRadical.SymmetricTensorReindexing
import Conjectures.Goldbach.AlreadRationalRadical.OrthogonalWindowFiltrations
import Conjectures.Goldbach.AlreadRationalRadical.ModularVectorComparisons

/-! 将稠密模型中的局部估计与次数相结合，控制各素数剩余模型的对数贡献。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M32373 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.IncludeEquiv
open RMA ResGeo
variable {p:ℕ} [Fact p.Prime]
section flat16
variable {γ γ':ℝ → ℝ≥0} {η l:ℝ}
/-- 化简证wtInner的对称性 -/
theorem mulFilterEq (γ γ':ℝ → ℝ≥0):wtInner p γ γ' = wtInner p γ' γ := by simp only [wtInner, mul_comm]
/-- 化简得wtInner p γ 0=0 -/
theorem valEqZero149 (γ:ℝ → ℝ≥0):wtInner p γ 0 = 0 := by simp [wtInner]
/-- 将wtInner展开为有限和 -/
theorem sum61 {ι:Type} {s:Finset ι} {f:ι → ℝ → ℝ≥0} (hγ:WinWt p γ) (hf: ∀ i ∈ s, WinWt p (f i)) :
    wtInner p γ (∑ i ∈ s, f i) = ∑ i ∈ s, wtInner p γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valEqZero149]
  | insert a s ha ih =>
    have hs: ∀ i ∈ s, WinWt p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mesPrE (hf a (Finset.mem_insert_self a s)).1 (WinWt.mprA hs).1 hγ.1,
      ih hs]
/-- 用数乘定义limNe -/
abbrev limNe (η l:ℝ):ℝ → ℝ≥0 := (lo η l).toNNReal • winInd η l
omit [Fact p.Prime] in
/-- 多项式估算得l/2≤lo η l -/
theorem intMulLe (h:ResGeo.WinOK p η l):l/2 ≤ lo η l := by
  rw [lo]
  nlinarith [h.eta_lt, h.two_le_l]
/-- 逐点，将wtInner化为积 -/
theorem pow129 (h:ResGeo.WinOK p η l):wtInner p (limNe η l) (limNe η l) = lo η l^2*winMass η := by
  have existsToAlgebraIsIntegral:0 ≤ lo η l := by linarith [intMulLe h, h.two_le_l]
  rw [← h.indicatorBase.1, ← MeasureTheory.integral_const_mul, wtInner]
  refine congrArg _ (funext fun μ => ?_)
  by_cases hμ:μ ∈ window η l <;> simp [winInd, hμ, existsToAlgebraIsIntegral, pow_two]
/-- 分类证wtInner为零 -/
theorem valEqZero309 {l':ℝ} (h:hiEnd η l ≤ lo η l'):wtInner p (limNe η l) (limNe η l') = 0 := by
  refine MeasureTheory.integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  by_cases hμ:μ ∈ window η l
  · simp [winInd, show μ ∉ window η l' from fun h' => (h'.1.trans hμ.2).not_ge h]
  · simp [winInd, hμ]
/-- 逐项，将wtInner展开为有限和 -/
theorem sum51 {Λ:Finset ℝ} (h:IsDnsHj.ParSpan p η Λ) (hI: ∀ l ∈ Λ, window η l ⊆ windowRange p) :
    wtInner p (∑ l ∈ Λ, limNe η l) (∑ l ∈ Λ, limNe η l) = ∑ l ∈ Λ, wtInner p (limNe η l) (limNe η l) := by
  have pf: ∀ l ∈ Λ, WinWt p (limNe η l) := fun l hl => (filterBase (hI l hl)).smul _
  rw [sum61 (WinWt.mprA pf) pf]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [mulFilterEq, sum61 (pf l hl) pf]
  refine Finset.sum_eq_single_of_mem l hl fun l' hl' ne => ?_
  rcases ne.lt_or_gt with lt | lt
  · rw [mulFilterEq, valEqZero309 (h.disjointSpan l' hl' l hl lt)]
  · exact valEqZero309 (h.disjointSpan l hl l' hl' lt)
/-- 分类得limNe η l≤gam U -/
theorem gamBd {U:Set ℝ} (h:window η l ⊆ U):limNe η l ≤ gam U := fun μ => by
  by_cases hμ:μ ∈ window η l
  · simpa [winInd, gam, hμ, h hμ] using Real.toNNReal_le_toNNReal hμ.1.le
  · simp [winInd, hμ]
/-- 由pow_two推得powBd115 -/
theorem powBd115 (h:ResGeo.WinOK p η l) {t:ℝ} (ht:0 < t) (ht1Aux:t ≤ 1) (hη:η ≤ t^2) :
    √(2*(η*l)^2*winMass η) ≤ 4*t*wtInner p (limNe η l) (limNe η l) ∧
      2*(η*l)^2*winMass η ≤ 8*t*wtInner p (limNe η l) (limNe η l) := by
  have hValuePos_3 := h.eta_pos
  have intBd6:0 ≤ winMass η := by linarith [h.expBd2.1]
  have mulReal := intMulLe h
  have one:1 ≤ lo η l^2 := one_le_pow₀ (by linarith [h.two_le_l])
  have sq:l^2 ≤ 4*lo η l^2 := by nlinarith [h.two_le_l]
  rw [pow129 h]
  have low:η/2 ≤ lo η l^2*winMass η := h.expBd2.1.trans (le_mul_of_one_le_left intBd6 one)
  have err:2*(η*l)^2*winMass η ≤ 8*η^2*(lo η l^2*winMass η) := by
    nlinarith [mul_le_mul_of_nonneg_left sq (mul_nonneg (sq_nonneg η) intBd6)]
  generalize lo η l^2*winMass η = P at low err
  have P0:0 ≤ P := by linarith
  have hSrEqSimp:η ≤ t := hη.trans (by nlinarith)
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, err.trans ?_⟩, err.trans (mul_le_mul_of_nonneg_right ?_ P0)⟩
  · have:η^2 ≤ t^2*(2*P) := by rw [pow_two η]; exact mul_le_mul hη (by linarith) hValuePos_3.le (sq_nonneg t)
    nlinarith [mul_le_mul_of_nonneg_right this P0]
  · nlinarith [h.eta_lt]
end flat16
variable {W:ResGG p} {D:DigMod W} [W.IsDense] (S:PrSys D) {γ γ':ℝ → ℝ≥0} {n:ℕ}
/-- 选取ℒ满足SmulInfixl -/
theorem iciBd {A B:MSS → ZMod (p^n)} (hE:LocU (pairV A B)): ∃ ℒ:Set W.M.F, SmulInfixl ℒ ∧
    (∀ {γ j}, WinWt p γ → j ≤ n → S.G γ n j A ∈ ℒ ∧ S.G γ n j B ∈ ℒ) ∧
    ∀ {γ γ' j j'}, WinWt p γ → WinWt p γ' → j ≤ n → j' ≤ n → cPair (S.G γ n j A) (S.G γ' n j' B) = 0 := by
  have two:LocU fun ω α => ![A, B] α ω := by
    convert hE.comp (uniqueSymmApply (finTwoArrowEquiv _).symm) using 3 with ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, flat, mem, -, suppE⟩ := S.matEqZero5 two
  have gen: ∀ {γ j} (E:MSS → ZMod (p^n)), WinWt p γ → j ≤ n → Cone (S.rangeEqTop n E) (S.G γ n j E) :=
    fun E hγ hj => .gen (.inl ⟨_, _, hγ, hj, rfl⟩)
  exact ⟨ℒ, flat, fun hγ hj => ⟨mem 0 _ (gen A hγ hj), mem 1 _ (gen B hγ hj)⟩,
    fun hγ hγ' hj hj' => suppE 0 1 _ _ Fin.zero_ne_one (gen A hγ hj) (gen B hγ' hj')⟩
/-- 把box的加法改为迭代 -/
theorem add255 (hγ:WinWt p γ) (hγ':WinWt p γ') {j j':ℕ} (hj:j ≤ n) (hj':j' ≤ n) {A B:MSS → ZMod (p^n)}
    (hE:LocU (pairV A B)):(APF.RMA.box (S.G (γ+γ') n j A) (S.G (γ+γ') n j' B)) =
      (APF.RMA.box (APF.RMA.box (S.G γ n j A) (S.G γ n j' B)) (APF.RMA.box (S.G γ' n j A) (S.G γ' n j' B))) := by
  obtain ⟨ℒ, flat, mem, -⟩ := iciBd S hE
  obtain ⟨hA, hB, -⟩ := indepIff.1 hE
  rw [S.add39 hγ hγ' hj hA, S.add39 hγ hγ' hj' hB,
    flat.elimBoxEq2 (mem hγ hj).1 (mem hγ' hj).1 (mem hγ hj').2 (mem hγ' hj').2]
/-- 推出0≤cPair u (S.G γ n j E) -/
theorem matNonneg12 (hγ:WinWt p γ) {j:ℕ} (hj:j ≤ n) {E:MSS → ZMod (p^n)} (hE:LocU E) {u:W.M.F}
    (hu:SmSz u):0 ≤ cPair u (S.G γ n j E) :=
  (matNonneg (S.eqvReflMat hγ hj) (S.diffHj hγ hγ le_rfl le_rfl hj) hE hu).trans_eq (matE _ _)
variable {m:ℕ} {X Y:MSS → ZMod (p^(m+1))}
/-- 由onePtSF7构造onePtSF -/
abbrev onePtSF (γ:ℝ → ℝ≥0) (X Y:MSS → ZMod (p^(m+1))):OnePoint (PFC p) → W.M.F :=
  onePtSF7 (S.G γ (m+1) (m+1)) (S.G γ (m+1) m) X Y
/-- 由onePtSF6构造onePt3 -/
abbrev onePt3 (γ:ℝ → ℝ≥0) (X Y:MSS → ZMod (p^(m+1))):OnePoint (PFC p) → W.M.F :=
  onePtSF6 (S.G γ (m+1) (m+1)) (S.G γ (m+1) m) X Y
/-- 由zMod38构造zMod25 -/
abbrev zMod25 (γ:ℝ → ℝ≥0) (X Y:MSS → ZMod (p^(m+1))) (s:ZMod p):W.M.F :=
  zMod38 (S.G γ (m+1) (m+1)) (S.G γ (m+1) m) X Y s
variable (hE:LocU (pairV X Y))
include hE
omit [W.IsDense] in
/-- 化简验证LocU -/
theorem addGt2:LocU (pairV (fun ω => X ω+Y ω) Y) := by simpa only [one_mul] using IsDnsHj.addGt4 hE 1
/-- 把onePtSF化为APF.RMA.box -/
theorem add193 (hγ:WinWt p γ) (hγ':WinWt p γ') (v):onePtSF S (γ+γ') X Y v = (APF.RMA.box (onePtSF S γ X Y v) (onePtSF S γ' X Y v)) := by
  obtain ⟨hX, hY, -⟩ := indepIff.1 hE
  simp only [onePtSF, onePtSF7]
  rw [← unfoldEq2, add255 S hγ hγ' le_rfl m.le_succ (addGt2 hE), S.add39 hγ hγ' le_rfl hX,
    S.add39 hγ hγ' le_rfl hY]
/-- 把onePt3化为APF.RMA.box -/
theorem onePtE25 (hγ:WinWt p γ) (hγ':WinWt p γ') (v):onePt3 S (γ+γ') X Y v = (APF.RMA.box (onePt3 S γ X Y v) (onePt3 S γ' X Y v)) := by
  obtain ⟨hS, hY, -⟩ := indepIff.1 (addGt2 hE)
  simp only [onePt3, onePtSF6]
  rw [← unfoldEq2, add255 S hγ hγ' le_rfl m.le_succ hE, S.add39 hγ hγ' le_rfl hS, S.add39 hγ hγ' le_rfl hY]
omit [W.IsDense] in
/-- 由同余性传递P条件 -/
theorem onePt22 {P:W.M.F → Prop} (box: ∀ x y, P x → P y → P (APF.RMA.box x y))
    (h: ∀ j ≤ m+1, ∀ E, LocU E → DetBy E (pairV X Y) → P (S.G γ (m+1) j E)) (v) :
    P (onePtSF S γ X Y v) ∧ P (onePt3 S γ X Y v) := by
  obtain ⟨hX, hY, -⟩ := indepIff.1 hE
  have x := h _ le_rfl X hX fun _ _ e => congrArg Prod.fst e
  have y := fun j hj => h j hj Y hY fun _ _ e => congrArg Prod.snd e
  have s := h _ le_rfl _ (indepIff.1 (addGt2 hE)).1 fun _ _ e =>
    congrArg (fun a:ZMod (p^(m+1)) × ZMod (p^(m+1)) => a.1+a.2) e
  exact ⟨unfoldOnePt x (box _ _ s (y _ m.le_succ)) (y _ le_rfl) v, unfoldOnePt (box _ _ x (y _ m.le_succ)) s (y _ le_rfl) v⟩
omit [GsGeo.IsDense W] in
/-- 由单调性验证StabFix -/
theorem smOnePt (hγ:WinWt p γ) (v):StabFix (pairV X Y) (onePtSF S γ X Y v) ∧ StabFix (pairV X Y) (onePt3 S γ X Y v) :=
  onePt22 S hE (fun x y hx hy => (smMatCl _).1.box x hx y hy)
    (fun _ hj _ hEImpl fn => ((S.eqvReflMat hγ hj).eqv.evalEqU hEImpl).mono fn) v
/-- 验证matNonneg22 -/
theorem matNonneg22 (hγ:WinWt p γ) {u:W.M.F} (hu:SmSz u) (v) :
    0 ≤ cPair u (onePtSF S γ X Y v) ∧ 0 ≤ cPair u (onePt3 S γ X Y v) :=
  onePt22 S hE (P := fun x => 0 ≤ cPair u x) (fun x y hx hy => (add_nonneg hx hy).trans (matBd u x y))
    (fun _ hj _ hEImpl _ => matNonneg12 S hγ hj hEImpl hu) v
/-- 验证幂满足radius -/
theorem powLeMat12 (hγ:WinWt p γ) (hγ':WinWt p γ') (le:γ ≤ γ') :
    radius (sm34 p (oneMod3 p) (onePtSF S γ X Y))^2 ≤ cPair (sm34 p (oneMod3 p) (onePtSF S γ X Y)) (sm34 p (oneMod3 p) (onePtSF S γ' X Y)) ∧
    radius (sm34 p (oneMod3 p) (onePt3 S γ X Y))^2 ≤ cPair (sm34 p (oneMod3 p) (onePt3 S γ X Y)) (sm34 p (oneMod3 p) (onePt3 S γ' X Y)) := by
  have sumSm2:WinWt p (γ'-γ) := hγ'.midFldGt hγ.1.1
  have split:γ' = γ+(γ'-γ) := funext fun μ => (add_tsub_cancel_of_le (le μ)).symm
  constructor
  · refine powLeMat7 p (r := onePtSF S (γ'-γ) X Y) (fun v _ => ?_) fun v _ s => ?_
    · rw [← add193 S hE hγ sumSm2, ← split]
    · exact ((matNonneg22 S hE sumSm2 ((smMat32 (fun v _ => (smOnePt S hE hγ v).1) s).impMono hE.1) v).1).trans_eq
        (matE _ _)
  · refine powLeMat7 p (r := onePt3 S (γ'-γ) X Y) (fun v _ => ?_) fun v _ s => ?_
    · rw [← onePtE25 S hE hγ sumSm2, ← split]
    · exact ((matNonneg22 S hE sumSm2 ((smMat32 (fun v _ => (smOnePt S hE hγ v).2) s).impMono hE.1) v).2).trans_eq
        (matE _ _)
/-- 环化简，将cPair化为积 -/
theorem matEqAdd13 (hγ:WinWt p γ) (hγ':WinWt p γ') (s:ZMod p) :
    cPair (zMod25 S γ X Y s) (zMod25 S γ' X Y s) = (8*m+5)*wtInner p γ γ' := by
  have hEImpl := IsDnsHj.addGt4 hE (s.val:ZMod (p^(m+1)))
  have frame: ∀ {γ}, WinWt p γ → (APF.RMA.box (S.G γ (m+1) (m+1) X) (S.G γ (m+1) (m+1) Y)) =
      (APF.RMA.box (S.G γ (m+1) (m+1) (fun ω => X ω+(s.val:ZMod (p^(m+1)))*Y ω)) (S.G γ (m+1) (m+1) Y)) :=
    fun hγ => by simpa only [pow_zero, one_mul] using (S.smZMod25 (i := 0) hγ le_rfl le_rfl le_rfl s.val X Y hE).symm
  obtain ⟨ℒ, flat, mem, suppE⟩ := iciBd S hEImpl
  obtain ⟨hA, hY, -⟩ := indepIff.1 hEImpl
  simp only [zMod25, zMod38]
  rw [frame hγ, frame hγ']
  generalize (fun ω => X ω+(s.val:ZMod (p^(m+1)))*Y ω) = A at *
  have right: ∀ {z}, z ∈ ℒ → ∀ {γ}, WinWt p γ → cPair z (APF.RMA.box (APF.RMA.box (S.G γ (m+1) (m+1) A) (S.G γ (m+1) (m+1) Y)) (APF.RMA.box (S.G γ (m+1) (m+1) A) (S.G γ (m+1) m Y))) = 2*cPair z (S.G γ (m+1) (m+1) A) +
        cPair z (S.G γ (m+1) (m+1) Y)+cPair z (S.G γ (m+1) m Y) := fun hz _ hγ => by
    obtain ⟨a, b⟩ := mem hγ le_rfl
    have c := (mem hγ m.le_succ).2
    rw [flat.add _ (flat.box _ a _ b) _ (flat.box _ a _ c) _ hz, flat.add _ a _ b _ hz, flat.add _ a _ c _ hz]
    ring
  obtain ⟨a, b⟩ := mem hγ le_rfl
  have c := (mem hγ m.le_succ).2
  rw [right (flat.box _ (flat.box _ a _ b) _ (flat.box _ a _ c)) hγ', matE _ (S.G γ' _ _ A),
    matE _ (S.G γ' _ (m+1) Y), matE _ (S.G γ' _ m Y), right (mem hγ' le_rfl).1 hγ, right (mem hγ' le_rfl).2 hγ,
    right (mem hγ' m.le_succ).2 hγ, suppE hγ' hγ le_rfl le_rfl, suppE hγ' hγ le_rfl m.le_succ,
    matE (S.G γ' _ (m+1) Y) (S.G γ _ _ A), matE (S.G γ' _ m Y) (S.G γ _ _ A), suppE hγ hγ' le_rfl le_rfl,
    suppE hγ hγ' le_rfl m.le_succ, S.gram _ _ _ _ _ _ hγ' hγ le_rfl le_rfl hA,
    S.gram _ _ _ _ _ _ hγ' hγ le_rfl le_rfl hY, S.gram _ _ _ _ _ _ hγ' hγ le_rfl m.le_succ hY,
    S.gram _ _ _ _ _ _ hγ' hγ m.le_succ le_rfl hY, S.gram _ _ _ _ _ _ hγ' hγ m.le_succ m.le_succ hY,
    min_self, min_self, min_eq_right m.le_succ, min_eq_left m.le_succ, mulFilterEq γ' γ]
  push_cast
  ring
/-- 把幂化为积 -/
theorem zEqAdd (hγ:WinWt p γ) (s:ZMod p):radius (zMod25 S γ X Y s)^2 = (8*m+5)*wtInner p γ γ := by
  rw [← matEqPow, matEqAdd13 S hE hγ hγ]
/-- 环化简，把幂化为积 -/
theorem distEqAdd2 (hγ:WinWt p γ) (hγ':WinWt p γ') (s:ZMod p) :
    dist (zMod25 S γ X Y s) (zMod25 S γ' X Y s)^2 = (8*m+5)*hasGtSum p γ γ' := by
  rw [intIoi, zEqAdd S hE hγ, zEqAdd S hE hγ', matEqAdd13 S hE hγ hγ', mesPr3 hγ.1 hγ'.1]
  ring
/-- 把zMod25化为APF.RMA.box -/
theorem zMod78 (hγ:WinWt p γ) (hγ':WinWt p γ') (s:ZMod p) :
    zMod25 S (γ+γ') X Y s = (APF.RMA.box (zMod25 S γ X Y s) (zMod25 S γ' X Y s)) := by
  have sum := hγ.add hγ'
  have norm:radius (APF.RMA.box (zMod25 S γ X Y s) (zMod25 S γ' X Y s))^2 = (8*m+5)*wtInner p (γ+γ') (γ+γ') := by
    rw [powEqMat, zEqAdd S hE hγ, zEqAdd S hE hγ', matEqAdd13 S hE hγ hγ', mesPrE hγ.1 hγ'.1 sum.1,
      mulFilterEq (γ+γ') γ, mulFilterEq (γ+γ') γ', mesPrE hγ.1 hγ'.1 hγ.1, mesPrE hγ.1 hγ'.1 hγ'.1, mulFilterEq γ' γ]
    ring
  refine wId ((sq_le_sq₀ (valNN _) (valNN _)).1 ?_) ?_
  · rw [norm, zEqAdd S hE sum]
  · rw [norm, matEqAdd13 S hE sum hγ, matEqAdd13 S hE sum hγ', mesPrE hγ.1 hγ'.1 sum.1, mul_add]
/-- 用cPair控制有限和 -/
theorem matBd35 {ι:Type} {t:Finset ι} {f:ι → ℝ → ℝ≥0} (hf: ∀ i ∈ t, WinWt p (f i)) (s:ZMod p) (u:W.M.F) :
    ∑ i ∈ t, cPair u (zMod25 S (f i) X Y s) ≤ cPair u (zMod25 S (∑ i ∈ t, f i) X Y s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have zero := zEqAdd S hE WinWt.aevalIff s
    rw [valEqZero149, mul_zero, pow_eq_zero_iff two_ne_zero, iffEqZeroDist] at zero
    rw [Finset.sum_empty, Finset.sum_empty, zero, matEqZero]
  | insert a t ha ih =>
    have ht: ∀ i ∈ t, WinWt p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, zMod78 S hE (hf a (Finset.mem_insert_self a t)) (WinWt.mprA ht)]
    exact (add_le_add le_rfl (ih ht)).trans (matBd ..)
end APF.PPM.IncludeEquiv
end
end

/- P.M56548 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.IncludeEquiv
open RMA ResGeo
variable {p m:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W} {X Y:MSS → ZMod (p^(m+1))}
  (hE:LocU (pairV X Y))
include hE
/-- 构造onePtSF7所需见证 -/
theorem zMod189 {x x' y y':PPF W (m+1)} (hx: ∀ E, LocU E → x E = x' E) (hy: ∀ E, LocU E → y E = y' E) :
    onePtSF7 x y X Y = onePtSF7 x' y' X Y ∧ onePtSF6 x y X Y = onePtSF6 x' y' X Y ∧ ∀ s, zMod38 x y X Y s = zMod38 x' y' X Y s := by
  obtain ⟨hX, hY, -⟩ := indepIff.1 hE
  have hS := (indepIff.1 (addGt2 hE)).1
  refine ⟨?_, ?_, fun s => ?_⟩
  · rw [onePtSF7, onePtSF7, hx X hX, hx Y hY, hy Y hY, hx _ hS]
  · rw [onePtSF6, onePtSF6, hx X hX, hx Y hY, hy Y hY, hx _ hS]
  · rw [zMod38, zMod38, hx X hX, hx Y hY, hy Y hY, hx _ (indepIff.1 (IsDnsHj.addGt4 hE _)).1]
variable [W.IsDense] (S:PrSys D) {η l:ℝ}
/-- 用toNNRealZMod推出sm34 -/
theorem onePtE17 (h:ResGeo.WinOK p η l) (hI:window η l ⊆ windowRange p) :
    sm34 p (oneMod3 p) (onePtSF S (limNe η l) X Y) = sm34 p (oneMod3 p) (onePt3 S (limNe η l) X Y) ∧
      ∀ s:ZMod p, dist (frobLim p (oneMod3 p) (onePtSF S (limNe η l) X Y) (ptEmb p s)) (zMod25 S (limNe η l) X Y s)^2 ≤
        2*(η*l)^2*winMass η := by
  obtain ⟨L⟩ := strictEqUniv (D := D) h
  have top: ∀ E, LocU E → S.G (limNe η l) (m+1) (m+1) E = PPF.mul (lo η l).toNNReal (L.G (m+1)) E :=
    fun E hE => by rw [S.pow10 (filterBase hI) _ le_rfl hE, S.addFilterEq2, S.link η l h hI L _ E hE]
  have low: ∀ E, LocU E → S.G (limNe η l) (m+1) m E = PPF.mul (lo η l).toNNReal ((L.G m).up (m+1)) E :=
    fun E hE => (S.pow10 (filterBase hI) _ m.le_succ hE).trans
      (congrArg _ (S.link η l h hI L m _ (hE.comp (polyMod m.le_succ))))
  obtain ⟨eA, eB, eVA⟩ := zMod189 hE top low
  simp only [onePtSF, onePt3, zMod25, eA, eB, eVA]
  exact toNNRealZMod h L m hE
variable {ξ:MonotoneZero p W.M} (s:ZMod p)
/-- 用cPair控制积 -/
theorem addLeMat8 (h:ResGeo.WinOK p η l) (hI:window η l ⊆ windowRange p) {t:ℝ} (ht:0 < t) (ht1Aux:t ≤ 1) (hη:η ≤ t^2)
    (test:radius (sm34 p (oneMod3 p) (onePtSF S (limNe η l) X Y))^2 ≤ cPair (sm34 p (oneMod3 p) (onePtSF S (limNe η l) X Y)) ξ) :
    (8*m+5-(12*radius ξ+8)*t)*wtInner p (limNe η l) (limNe η l) ≤
      cPair (ξ.rHBd (ptEmb p s)) (zMod25 S (limNe η l) X Y s) := by
  have fib := test.trans (BinFm.monEnd.matBd5 _ _ (ptEmb p s))
  rw [smId7 p _ _ (ptEmb p s), smId2] at fib
  have opTgt := (onePtE17 hE S h hI).2 s
  obtain ⟨e₁, e₂⟩ := powBd115 h ht ht1Aux hη
  have key := powLeMat6 fib le_rfl (y := zMod25 S (limNe η l) X Y s)
  rw [zEqAdd S hE ((filterBase hI).smul _), BinFm.monEnd.matMatEq] at key
  have lin := mul_le_mul_of_nonneg_left ((Real.le_sqrt_of_sq_le opTgt).trans e₁) (valNN ξ)
  linarith
/-- 用cPair控制乘(8*m+5)的积 -/
theorem gamLeMat2 {U:Set ℝ} (hU:IsOpen U) (hI:U ⊆ windowRange p)
    (test: ∀ η l, ResGeo.WinOK p η l → window η l ⊆ U →
      radius (sm34 p (oneMod3 p) (onePtSF S (limNe η l) X Y))^2 ≤ cPair (sm34 p (oneMod3 p) (onePtSF S (limNe η l) X Y)) ξ) :
    (8*m+5)*wtInner p (gam U) (gam U) ≤ cPair (ξ.rHBd (ptEmb p s)) (zMod25 S (gam U) X Y s) := by
  have pf := filterGam hU.measurableSet hI
  have one:(1:ℝ) ≤ 8*m+5 := by linarith [m.cast_nonneg (α := ℝ)]
  have hOne16 := valNN ξ
  rw [← zEqAdd S hE pf s]
  refine powLeMat9 (8*m+5+(12*radius ξ+8)) fun t ht ht1Aux => ?_
  obtain ⟨η, Λ, hη, sm132, sub, opTgt⟩ := gamStrictBd S.seven_le hU hI (pow_pos ht 2)
  have logLeFinrank_19: ∀ l ∈ Λ, WinWt p (limNe η l) := fun l hl => (filterBase ((sub l hl).trans hI)).smul _
  refine ⟨zMod25 S (∑ l ∈ Λ, limNe η l) X Y s, ?_, ?_⟩
  · refine le_trans (b := (8*m+5)*t) (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      (mul_le_mul_of_nonneg_right (by linarith) ht.le)
    rw [dist_comm, distEqAdd2 S hE pf (WinWt.mprA logLeFinrank_19), mul_pow]
    exact mul_le_mul (le_self_pow₀ one two_ne_zero) opTgt.le
      (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  · have sum := (Finset.sum_le_sum fun l hl => addLeMat8 hE S s (sm132.par l hl) ((sub l hl).trans hI) ht ht1Aux hη.le
      (test η l (sm132.par l hl) (sub l hl))).trans (matBd35 S hE logLeFinrank_19 s _)
    rw [← Finset.mul_sum, ← sum51 sm132 fun l hl => (sub l hl).trans hI] at sum
    rw [zEqAdd S hE (WinWt.mprA logLeFinrank_19), ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (MeasureTheory.integral_nonneg fun _ => by positivity)) sum
    have:0 ≤ (12*radius ξ+8)*t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left one this, mul_nonneg (sq_nonneg (8*m+5:ℝ)) ht.le]
end APF.PPM.IncludeEquiv
end
end

/- P.M49262 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p m:ℕ} [Fact p.Prime]
/-- 验证积满足radius -/
theorem SFSrModules.univBd2 {M:FMS.{0} (PFC p)} {κ:ℝ} {ζ:sr5 p m → M.F} (h:SFSrModules m κ ζ) (g:stabPow p m) :
    radius (sm34 p (oneMod3 p) (oneMod8 (ζ (.span _ {ResGeo.column g 0})) (ζ (sr63 g 1)) (ζ (.span _ {ResGeo.column g 1}))))^2 ≤
      (8*m+5)*κ ∧
    radius (sm34 p (oneMod3 p) (oneMod8 (ζ (sr63 g 0)) (ζ (.span _ {ResGeo.column g 0+ResGeo.column g 1})) (ζ (.span _ {ResGeo.column g 1}))))^2 ≤
      (8*m+5)*κ ∧
    ∀ s, radius (APF.RMA.box (ζ (.span _ {ResGeo.column g 0, ResGeo.column g 1})) (ζ (sr63 g s)))^2 = (8*m+5)*κ :=
  ⟨IncludeEquiv.smLeAdd5 g h, IncludeEquiv.smLeAdd4 g h, IncludeEquiv.srEqAdd g h⟩
variable {W:ResGG p} {D:DigMod W} [W.IsDense] (S:PrSys D) {U:Set ℝ} (hU:IsOpen U) (hI:U ⊆ windowRange p)
include hU hI
/-- 由gamLeMat2推得gamMid -/
theorem PrSys.gamMid {X Y:MSS → ZMod (p^(m+1))} (hE:LocU (pairV X Y)) (s:ZMod p) :
    let x := S.G (gam U) (m+1) (m+1)
    let y := S.G (gam U) (m+1) m
    let h := sm34 p (oneMod3 p) (onePtSF7 x y X Y)
    let h' := sm34 p (oneMod3 p) (onePtSF6 x y X Y)
    ∀ ξ, ξ = h ∨ ξ = h' ∨ ξ = CAT0.mid h h' →
      (8*m+5)*wtInner p (gam U) (gam U) ≤ cPair (BinFm.monEnd.rHBd ξ (ptEmb p s)) (zMod38 x y X Y s) := by
  intro x y h h' ξ hξ
  refine IncludeEquiv.gamLeMat2 hE S s hU hI fun η l par sub => ?_
  obtain ⟨first, second⟩ := IncludeEquiv.powLeMat12 S hE ((filterBase (sub.trans hI)).smul _) (filterGam hU.measurableSet hI)
    (IncludeEquiv.gamBd sub)
  rw [← (IncludeEquiv.onePtE17 hE S par (sub.trans hI)).1] at second
  rcases hξ with rfl | rfl | rfl
  exacts [first, second, IncludeEquiv.rLeMat3 first second]
omit hU hI in
/-- 把S.wittLow化为S.G -/
private theorem PrSys.lamEqAdd2 {γ:ℝ → ℝ≥0} (hγ:WinWt p γ) (lam:ℝ≥0) (ι:ℕ ↪ ℕ) {a:VecPow p m} (ha:SgRk a) :
    S.wittLow γ lam ι (.span _ {a}) = S.G γ (m+1) (m+1) (isHomE ι a) := by
  rw [← addEqSpan, S.lamEqVec (smSingleton _ _), S.wittEqAdd hγ ha le_rfl]
omit hU hI in
/-- 把S.wittLow化为APF.RMA.box -/
private theorem PrSys.lamEqRk3 {γ:ℝ → ℝ≥0} (hγ:WinWt p γ) (lam:ℝ≥0) (ι:ℕ ↪ ℕ) (g:stabPow p m) {j:ℕ}
    (hj:j ≤ m+1):S.wittLow γ lam ι (wittVec3 g ![m+1, j]) =
      (APF.RMA.box (S.G γ (m+1) (m+1) (isHomE ι (ResGeo.column g 0))) (S.G γ (m+1) j (isHomE ι (ResGeo.column g 1)))) := by
  rw [S.lamEqVec (smSup _ _), S.wittVecE6 hγ (Fin.forall_fin_two.2 ⟨le_rfl, hj⟩), PrSys.fderivEqZero2, span23]
  rfl
omit hU hI in
/-- 验证和满足S.wittLow -/
private theorem PrSys.lamEqRk2 {γ:ℝ → ℝ≥0} (hγ:WinWt p γ) (lam:ℝ≥0) (ι:ℕ ↪ ℕ) (g:stabPow p m)
    (s:ZMod (p^(m+1))) :
    S.wittLow γ lam ι (sr63 g s) = (APF.RMA.box (S.G γ (m+1) (m+1) (fun ω => isHomE ι (ResGeo.column g 0) ω+s*isHomE ι (ResGeo.column g 1) ω)) (S.G γ (m+1) m (isHomE ι (ResGeo.column g 1)))) ∧
    S.wittLow γ lam ι (.span _ {ResGeo.column g 0+s • ResGeo.column g 1}) =
      S.G γ (m+1) (m+1) fun ω => isHomE ι (ResGeo.column g 0) ω+s*isHomE ι (ResGeo.column g 1) ω := by
  obtain ⟨g', e₀, e, diag⟩ := add117 g s
  have form:isHomE ι (ResGeo.column g 0+s • ResGeo.column g 1) = fun ω => isHomE ι (ResGeo.column g 0) ω+s*isHomE ι (ResGeo.column g 1) ω := by
    rw [isHomE, fmEqSym, mulEqMvP]
  exact ⟨by rw [diag, S.lamEqRk3 hγ lam ι g' m.le_succ, e₀, e 1 one_ne_zero, form],
    by rw [S.lamEqAdd2 hγ lam ι ⟨g', e₀⟩, form]⟩
/-- 由zero_mul推得algMap -/
theorem PrSys.algMap {lam:ℝ≥0} {ι:ℕ ↪ ℕ} (ok:SrLam p (gam U) lam) (g:stabPow p m) :
    let ζ := S.wittLow (m := m) (gam U) lam ι
    sm34 p (oneMod3 p) (oneMod8 (ζ (.span _ {ResGeo.column g 0})) (ζ (sr63 g 1)) (ζ (.span _ {ResGeo.column g 1}))) =
      sm34 p (oneMod3 p) (oneMod8 (ζ (sr63 g 0)) (ζ (.span _ {ResGeo.column g 0+ResGeo.column g 1})) (ζ (.span _ {ResGeo.column g 1}))) ∧
    ∀ s:ZMod p,
      frobLim p (oneMod3 p) (oneMod8 (ζ (.span _ {ResGeo.column g 0})) (ζ (sr63 g 1)) (ζ (.span _ {ResGeo.column g 1}))) (ptEmb p s) =
        (APF.RMA.box (ζ (.span _ {ResGeo.column g 0, ResGeo.column g 1})) (ζ (sr63 g s.val))) := by
  intro ζ
  obtain ⟨first, second, norm⟩ := (S.lam23 (m := m) (ι := ι) ok).univBd2 g
  have hE:LocU (pairV (isHomE ι (ResGeo.column g 0)) (isHomE ι (ResGeo.column g 1))) :=
    (matModGt g 2).comp (uniqueSymmApply (finTwoArrowEquiv _))
  have test := S.gamMid hU hI hE
  have one := S.lamEqRk2 ok.pf lam ι g 1
  have zero := (S.lamEqRk2 ok.pf lam ι g 0).1
  simp only [one_mul, one_smul] at one
  simp only [zero_mul, add_zero] at zero
  have eA:oneMod8 (ζ (.span _ {ResGeo.column g 0})) (ζ (sr63 g 1)) (ζ (.span _ {ResGeo.column g 1})) =
      IncludeEquiv.onePtSF S (gam U) (isHomE ι (ResGeo.column g 0)) (isHomE ι (ResGeo.column g 1)) := by
    simp only [ζ, S.lamEqAdd2 ok.pf lam ι (rk4 g _), one.1, IncludeEquiv.onePtSF, onePtSF7]
  have eB:oneMod8 (ζ (sr63 g 0)) (ζ (.span _ {ResGeo.column g 0+ResGeo.column g 1})) (ζ (.span _ {ResGeo.column g 1})) =
      IncludeEquiv.onePt3 S (gam U) (isHomE ι (ResGeo.column g 0)) (isHomE ι (ResGeo.column g 1)) := by
    simp only [ζ, S.lamEqAdd2 ok.pf lam ι (rk4 g _), one.2, zero, IncludeEquiv.onePt3, onePtSF6]
  have eVA: ∀ s:ZMod p, (APF.RMA.box (ζ (.span _ {ResGeo.column g 0, ResGeo.column g 1})) (ζ (sr63 g s.val))) =
      IncludeEquiv.zMod25 S (gam U) (isHomE ι (ResGeo.column g 0)) (isHomE ι (ResGeo.column g 1)) s := fun s => by
    simp only [ζ, smId29, S.lamEqRk3 ok.pf lam ι g le_rfl, (S.lamEqRk2 ok.pf lam ι g _).1, IncludeEquiv.zMod25, zMod38]
  rw [eA] at first ⊢
  rw [eB] at second ⊢
  have fib: ∀ {ξ:MonotoneZero p W.M} (s:ZMod p), radius ξ^2 ≤ (8*m+5)*wtInner p (gam U) (gam U) →
      (8*m+5)*wtInner p (gam U) (gam U) ≤
        cPair (ξ.rHBd (ptEmb p s)) (IncludeEquiv.zMod25 S (gam U) (isHomE ι (ResGeo.column g 0)) (isHomE ι (ResGeo.column g 1)) s) →
      ξ.rHBd (ptEmb p s) = IncludeEquiv.zMod25 S (gam U) (isHomE ι (ResGeo.column g 0)) (isHomE ι (ResGeo.column g 1)) s := fun s short le =>
    IncludeEquiv.uEqW (by rwa [BinFm.monEnd.matMatEq, IncludeEquiv.zEqAdd S hE ok.pf]) (by rwa [IncludeEquiv.zEqAdd S hE ok.pf])
  refine ⟨IncludeEquiv.xEqY26 first second ?_, fun s => ?_⟩
  · rw [← BinFm.monEnd.matMatEq _ (ptEmb p (0:ZMod p)),
      fib 0 (IncludeEquiv.midLeR first second) (test 0 _ (.inr (.inr rfl))), IncludeEquiv.zEqAdd S hE ok.pf]
  · rw [eVA, ← smId2, fib s first (test s _ (.inl rfl))]
end APF.PPM
end
end

/- P.M95040 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W} [W.IsDense] (S:PrSys D) {U:Set ℝ}
  (hU:IsOpen U) (hI:U ⊆ windowRange p) {lam:ℝ≥0} (ok:SrLam p (gam U) lam)
namespace PrSys
include hU hI ok
/-- 验证素数误差的SFFlatModules -/
theorem mesGam (m:ℕ) (ι:ℕ ↪ ℕ):SFFlatModules m (wtInner p (gam U) (gam U)) (S.wittLow (gam U) lam ι) where
  toSFSrModules := S.lam23 ok
  flat := S.coneLam2 ok
  normal := S.atTopAnd ok
  base g := (S.algMap hU hI ok g).1
  zMod_43 g := (S.algMap hU hI ok g).2
/-- 使FMS.mapF与S.wittLow相等 -/
theorem gam4 (m:ℕ) (ι:ℕ ↪ ℕ): ∃ (Ω:FMS.{0} (PFC p)) (X:SFModules m Ω (wtInner p (gam U) (gam U)))
    (φ:Ω.toSMS.Hom W.M.toSMS) (hφ:FMS.SubAppH φ),
      ∀ N, ModulesH N → FMS.mapF φ (hφ Unit) (X.ζ N) = S.wittLow (gam U) lam ι N :=
  PPM.gam4 (S.mesGam hU hI ok m ι) (S.matGtSingle ok) fun l _ hj => S.lamEqRk ok l hj
omit hU hI in
/-- 将数乘写作S.G值 -/
private theorem gam5 {m:ℕ} (ι:ℕ ↪ ℕ) (g:MixRen) {a:VecPow p m} (ha:SgRk a) {i:ℕ} (hi:i ≤ m+1) :
    g • S.wittLow (gam U) lam ι (isHomMap a i) = S.G (gam U) (m+1) i (moveVar g (isHomE ι a)) := by
  rw [S.lamEqVec (smSingleton a i), S.wittEqAdd ok.pf ha hi, (S.eqvReflMat ok.pf hi).eqv g _ (lowDepends ha)]
omit hU hI in
/-- 素数误差中cPair为零 -/
private theorem matEqZero51 {m m':ℕ} {ι ι':ℕ ↪ ℕ} (h: ∀ l l', ι l ≠ ι' l') {N:sr5 p m} {N':sr5 p m'}
    (hN:ModulesH N) (hN':ModulesH N'):cPair (S.wittLow (gam U) lam ι N) (S.wittLow (gam U) lam ι' N') = 0 :=
  let ⟨n, _, on⟩ := S.lamIm ok hN
  let ⟨_, _, hcovA⟩ := S.lamIm ok hN'
  matEqZero6 (disjointA h _ _ _ _) n on hcovA
variable [NeZero p]
omit hU hI in
/-- 把S.G化为S.gramEqDet -/
private theorem gam16 {m n:ℕ} (hm:m < n) {L:MSS → ZMod (p^n)} (hL:LocU fun ω (_:Unit) => L ω)
    {i:Fin n} (hi:(i:ℕ) ≤ m):S.G (gam U) (m+1) (i+1) (lowDigits p (m+1) ∘ L) =
      S.gramEqDet (gam U) n (fun _:Unit => L) (Pi.single ((), i) 1) := by
  rw [S.finsupp3 ok.pf hL, ← S.addFilterEq (Nat.succ_le_succ hi) hm]
/-- 逐点证SmModules非空 -/
theorem detGtBlocks {n:ℕ} {σ:Type} [Fintype σ] [DecidableEq σ] (j:σ → ℕ) (E:σ × Bool → MSS → ZMod (p^n))
    (hj: ∀ β, j β < n) (hE:LocU fun ω α => E α ω) :
    Nonempty (SmModules (S.gramEqDet (gam U) n) (wtInner p (gam U) (gam U)) j E) := by
  obtain ⟨ι, g, sep, hg⟩ := pairwiseGtDisjoint hj hE
  choose Ω X φ hφ e using fun β => S.gam4 hU hI ok (j β) (ι β)
  have logAbs: ∀ β, FMS.SubAppH ((W.act.hom g).comp (φ β)) := fun β => (hφ β).comp (W.rank_act g)
  have val: ∀ β N, ModulesH N → FMS.mapF _ (logAbs β Unit) ((X β).ζ N) = g • S.wittLow (gam U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  refine ⟨⟨Ω, X, _, logAbs, fun β β' N N' ne hN hN' => ?_, fun β y i hi => ?_, fun β i hi => ?_⟩⟩
  · rw [val β N hN, val β' N' hN', mat11]
    exact S.matEqZero51 ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
  · rw [val β _ (.inl (smSingleton _ _)), S.gam5 ok _ g (smSF16 _) (Nat.succ_le_succ hi),
      ← S.gam16 ok (hj β) (addGt26 hE β y) hi]
    congr 1
    funext ω
    have Z := congrFun (hg β false) ω
    have X := congrFun (hg β true) ω
    simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
    simp only [isHomE, fmEqSym, mulEqMvP, finsuppEqCoord, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      polyId2L (hj β), polyIdL (hj β), Z, X]
  · rw [val β _ (.inl (smSingleton _ _)), S.gam5 ok _ g smSF19 (Nat.succ_le_succ hi),
      ← S.gam16 ok (hj β) (amHomGt hE β) hi, isHomE, finsuppEqCoord, ← hg β true, Bool.toNat_true]
/-- 构造ValMvP所需见证 -/
theorem exact (n:ℕ):ValMvP (S.gramEqDet (gam U) n) (wtInner p (gam U) (gam U)) where
  pos := ok.pos
  zeta := ⟨_, _, S.lam3 ok.pf ok.le⟩
  normal _ a hE := S.spanGeDigits ok.pf hE a
  blocks := S.detGtBlocks hU hI ok
end PrSys
end APF.PPM
end
end

/- P.M11504 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
/-- 用有限和定义zetaA -/
def zetaA (η:ℝ) (Λ:Finset ℝ):ℝ := ∑ l ∈ Λ, (hiEnd η l^2-lo η l^2)/2
/-- 用有限和定义zeta2 -/
def zeta2 (η:ℝ) (Λ:Finset ℝ):ℝ := ∑ l ∈ Λ, (hiEnd η l-lo η l)
section Prime
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} {n:ℕ} {η:ℝ} {Λ:Finset ℝ}
/-- 要求存在ζ满足有界条件 -/
def LamSm (𝒥:ExpSr W n η Λ):Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, window η l ⊆ windowRange p) → ∀ lam:ℝ≥0, (∀ l ∈ Λ, hiEnd η l ≤ lam) → ∃ ζ:Ultralimits.BotCases W n,
    Ultralimits.SmOnePt ζ (zetaA η Λ) (zeta2 η Λ) lam ∧ ValMvP ζ (zetaA η Λ) ∧
    ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) (a:σ × Fin n → ℝ≥0),
      LocU (fun ω α => E α ω) →
      dist (ζ E a) (Ultralimits.limNe 𝒥 E a)^2 ≤ n*(∑ q, (a q:ℝ))^2*((η*lam)^2*(Λ.card*winMass η))
omit [NeZero p] in
/-- 选取T使T.G j=(L.G j).up n -/
theorem exZeta [W.IsDense] {D:DigMod W} {l:ℝ} (h:ResGeo.WinOK p η l) (L:GoodTower D η l) (n:ℕ) :
    ∃ T:SubRead D n η l, ∀ j, T.G j = (L.G j).up n :=
  SrcSrc.prLeIcc h L n
end Prime
end APF.PPM
end
end

/- P.M06879 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.SideWindows
open Ultralimits Ultralimits.BddDeg ResGeo
section Windows
variable {η x:ℝ} {Λ:Finset ℝ} (hη:0 < η) (existsCongr:η < 1/4)
include hη existsCongr
/-- 线性组合得winMass η≤η -/
theorem expBd2:winMass η ≤ η := by linarith [Real.add_one_le_exp (winMass η), CombToNNRealThry.expLeAdd2 hη existsCongr]
/-- 用差控制积 -/
theorem mulLeSub2 (hx:0 < x):lo η x*winMass η ≤ hiEnd η x-lo η x := by
  have pos:0 < 1-η/4 := by linarith
  have log := Real.log_le_sub_one_of_pos (div_pos (by linarith:0 < 1+η/2) pos)
  refine (mul_le_mul_of_nonneg_left log (CombToNNRealThry.valPos9 existsCongr hx).le).trans_eq ?_
  rw [lo, hiEnd, mul_sub, mul_assoc, mul_div_cancel₀ _ pos.ne', mul_one]
/-- 改写得hiEnd η x≤(1+η)*lo η x -/
theorem lamBd5 (hx:0 < x):hiEnd η x ≤ (1+η)*lo η x := by
  rw [lo, hiEnd, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hx.le
/-- 逐项比较证zetaA的上下界 -/
theorem sumBd18 (hΛ: ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l^2*winMass η ≤ zetaA η Λ ∧ zetaA η Λ ≤ (1+η)^2 * ∑ l ∈ Λ, lo η l^2*winMass η := by
  rw [Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun l hl => ?_, Finset.sum_le_sum fun l hl => ?_⟩
  all_goals
    have pos := CombToNNRealThry.valPos9 existsCongr (hΛ l hl)
    have le := CombToNNRealThry.mulLeNonnegLeftLe hη (hΛ l hl)
    rw [show (hiEnd η l^2-lo η l^2)/2 = (hiEnd η l+lo η l)/2*(hiEnd η l-lo η l) by ring]
  · rw [sq, mul_assoc]
    exact mul_le_mul (by linarith) (mulLeSub2 hη existsCongr (hΛ l hl)) (mul_nonneg pos.le (CombToNNRealThry.valNonneg31 hη existsCongr))
      (by linarith)
  · refine (mul_le_mul (show _ ≤ (1+η)*lo η l by linarith [lamBd5 hη existsCongr (hΛ l hl)])
      (CombToNNRealThry.subLeAdd4 hη existsCongr (hΛ l hl)) (by linarith) (by positivity)).trans_eq (by ring)
end Windows
section Side
variable {θ η L:ℝ} (h0:1/2 ≤ θ) (h1:θ < 1) (hη:0 < η) (existsCongr:η < 1/4)
include h0 h1 hη existsCongr
/-- 反证得(cardLI θ η L).Nonempty -/
theorem nonempIffNeEmptyEmpty (hL:0 < L) (small:3*η < 1-θ):(cardLI θ η L).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro empty
  have sum := sumLeMul4 h0 h1 hη existsCongr hL
  rw [empty, Finset.sum_empty, zero_sub, abs_neg] at sum
  exact absurd ((le_abs_self _).trans sum) (not_le.2 (mul_lt_mul_of_pos_right small hL))
/-- 改写得window η l⊆windowRange p -/
theorem lowSubset (hL:27 ≤ L) {p:ℕ} (hp:2*L ≤ p): ∀ l ∈ cardLI θ η L, window η l ⊆ windowRange p := by
  intro l hl
  obtain ⟨low, high⟩ := memPosMem h0 h1 hη existsCongr (by linarith) l hl
  refine Set.Ioo_subset_Ioo ?_ (by linarith)
  rw [lo]
  nlinarith
/-- 用2控制积 -/
theorem cardBd21:(cardLI θ η L).card*winMass η ≤ 2 :=
  (mul_le_mul (cardBd16 h0 h1 hη existsCongr) (expBd2 hη existsCongr) (CombToNNRealThry.valNonneg31 hη existsCongr) (by positivity)).trans_eq
    (div_mul_cancel₀ _ hη.ne')
end Side
/-- 要求PrNeZeroSide含lam3及opTgt -/
structure PrNeZeroSide {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} {n:ℕ} (η:ℝ) (Λ:Finset ℝ) (lam:ℝ≥0)
    (ζ' ζ:BotCases W n):Prop where
  lam3:SmOnePt ζ' (zetaA η Λ) (zeta2 η Λ) lam
  exact:ValMvP ζ' (zetaA η Λ)
  opTgt: ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod (p^n)) (a:σ × Fin n → ℝ≥0),
    LocU (fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ √(2*n)*η*(∑ q, (a q:ℝ))*lam
/-- 用h推出PrNeZeroSide -/
theorem PrNeZeroSide.congr {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} {n:ℕ} {η:ℝ} {Λ:Finset ℝ} {lam:ℝ≥0}
    {ζ' ζ finIdx ξ:BotCases W n} (h:PrNeZeroSide η Λ lam ζ' ζ) (e': @finIdx = @ζ') (e: @ξ = @ζ):PrNeZeroSide η Λ lam finIdx ξ := by
  subst e' e
  exact h
/-- 选取ζ满足PrNeZeroSide -/
theorem exLam {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} {n:ℕ} {η:ℝ} {Λ:Finset ℝ}
    {𝒥:ExpSr W n η Λ} (h:LamSm 𝒥) (hη:0 ≤ η) (ne:Λ.Nonempty) (sub: ∀ l ∈ Λ, window η l ⊆ windowRange p)
    (card:Λ.card*winMass η ≤ 2) {lam:ℝ≥0} (hl: ∀ l ∈ Λ, hiEnd η l ≤ lam): ∃ ζ', PrNeZeroSide η Λ lam ζ' (limNe 𝒥) := by
  obtain ⟨ζ', lam3, exact, opTgt⟩ := h ne sub lam hl
  refine ⟨ζ', lam3, exact, fun E a hE => le_of_sq_le_sq ((opTgt E a hE).trans ?_) (by positivity)⟩
  calc _ ≤ n*(∑ q, (a q:ℝ))^2*((η*lam)^2*2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
end APF.PPM.SideWindows
end
end

/- P.M62188 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.PPM RMA ResGeo
/-- 用和定义towerA -/
private def towerA {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {D:DigMod W} {n:ℕ} {η l:ℝ}
    (T:SubRead D n η l) (h:ResGeo.WinOK p η l):TowerConstsAux W n l η where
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
    have line:ResGeo.isHomMap E E' p = fun ω => E ω+p*E' ω := funext fun ω => by rw [ResGeo.isHomMap, Int.cast_natCast]
    exact line ▸ T.submoduleZMod_38 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 hLamBd3) E E' hE
  toNNRealDist _ hj _ _ s _ _ _ hk hc hα hα₁ hE := SrcSrc.toNNRealDist T hj hE hk hc h hα hα₁ s
  distLeMul6 _ hj _ _ s _ _ hk hc hE := SrcSrc.distLeMul6 T hj hE hk hc s
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} {n:ℕ} {η:ℝ} {Λ:Finset ℝ}
/-- 要求存在D实现S.T.G j等式 -/
def Coeff2 {l:ℝ} (S:DenseD W n l η):Prop :=
  ∃ (D:DigMod S.W) (L:GoodTower D η l), ∀ j, S.T.G j = (L.G j).up n
/-- 用并集定义sm132 -/
private def sm132 (η:ℝ) (Λ:Finset ℝ):Set ℝ := ⋃ l ∈ Λ, window η l
/-- 剩余逼近中sm132 η Λ开 -/
private theorem isOpenSm:IsOpen (sm132 η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo
omit [Fact p.Prime] [NeZero p] in
/-- 推出sm132 η Λ⊆windowRange p -/
private theorem submInclusion (hI: ∀ l ∈ Λ, window η l ⊆ windowRange p):sm132 η Λ ⊆ windowRange p := Set.iUnion₂_subset hI
omit [Fact p.Prime] [NeZero p] in
/-- 线性组合得0<zetaA η Λ -/
private theorem valPos55 (h:IsDnsHj.ParSpan p η Λ) (hNeA:Λ.Nonempty):0 < zetaA η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) hNeA
  obtain ⟨-, hValuePos_3, hLtA, l2A, -⟩ := h.par l hl
  have valPos9:0 < lo η l := mul_pos (by linarith) (by linarith)
  have hLoLtHi:lo η l < hiEnd η l := by rw [lo, hiEnd]; nlinarith
  nlinarith
omit [NeZero p] in
/-- 推出SrLam p (gam (sm132 η Λ)) lam -/
private theorem gamSm (h:IsDnsHj.ParSpan p η Λ) (hNeA:Λ.Nonempty) (hI: ∀ l ∈ Λ, window η l ⊆ windowRange p) {lam:ℝ≥0}
    (hl: ∀ l ∈ Λ, hiEnd η l ≤ lam):SrLam p (gam (sm132 η Λ)) lam where
  pf := filterGam isOpenSm.measurableSet (submInclusion hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, hSm14, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l hSm14))
  pos := (mesPr4 h hl).1 ▸ valPos55 h hNeA
open Classical in
/-- 改写得LamSm 𝒥 -/
private theorem lamGamSm [W.IsDense] {D:DigMod W} (S:PrSys D) (h:IsDnsHj.ParSpan p η Λ)
    (L: ∀ l:Λ, GoodTower D η l) (𝒥:ExpSr W n η Λ) (e: ∀ (l:Λ) (j:Fin n) E, LocU E →
      𝒥.comb (fun _:Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j+1)).up n E) :
    LamSm 𝒥 := by
  intro hNeA hI lam hl
  have ok := gamSm h hNeA hI hl
  obtain ⟨zilberHeights, srMem3, opTgt⟩ := mesPr4 h hl
  have zeta := S.lam3 (n := n) ok.pf ok.le
  have exact := S.exact isOpenSm (submInclusion hI) ok n
  rw [sm132, zilberHeights] at zeta exact
  rw [srMem3] at zeta
  refine ⟨_, zeta, exact, fun E a hE => ?_⟩
  have link: ∀ (l:Λ) (j:Fin n) E, LocU E → 𝒥.comb (fun _:Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (winInd η l) n (j+1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (PrP3.poly4 j.2 hE)).symm
  have steps:WinWt p (∑ l ∈ Λ, (lo η l).toNNReal • winInd η l) := WinWt.mprA fun l hl => (filterBase (hI l hl)).smul _
  rw [S.toNNRealId5 hI 𝒥 link hE a]
  exact (S.distLeSum ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left opTgt (by positivity))
/-- 由同余性得LamSm zeta4 -/
private theorem lamZeta (c:Core W) {𝒥:ExpSr c.W' n η Λ} (h:LamSm 𝒥) {zeta4:ExpSr W n η Λ}
    (e: ∀ {σ:Type} [Fintype σ] (E:σ → MSS → ZMod (p^n)) a, zeta4.comb E a = c.evalEqZero2 (𝒥.comb E a)) :
    LamSm zeta4 := by
  intro hNeA hI lam hl
  obtain ⟨ζ, zeta, exact, opTgt⟩ := h hNeA hI lam hl
  refine ⟨backA c ζ, smulGram c zeta, exact.evalEqZero2 c, fun E a hE => ?_⟩
  have limNe:Ultralimits.limNe zeta4 E a = c.evalEqZero2 (Ultralimits.limNe 𝒥 E a) := e _ _
  rw [limNe]
  exact (congrArg (· ^ 2) (c.isoA.dist_eq _ _)).trans_le (opTgt E a hE)
open Classical in
/-- 选取𝒥满足𝒥.SmMod2 -/
theorem combEqAdd2 (W:ResGG p) (n:ℕ) (η:ℝ) (Λ:Finset ℝ) (h0:0 < η) (h4:η < 1/4)
    (hl: ∀ l ∈ Λ, 2 ≤ l ∧ 2*l ≤ p) (hd: ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l') (hp:7 ≤ p) :
    ∃ 𝒥:ExpSr W n η Λ, (𝒥.SmMod2 ∧ LamSm 𝒥) ∧ ∀ l:Λ, ∃ S:DenseD W n l η, Coeff2 S ∧ ∀ (j:Fin n) E, LocU E →
      𝒥.comb (fun _:Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.evalEqZero2 (S.T.G (j+1) E) := by
  obtain ⟨c⟩ := core6 (exAlgClosZMod p) W
  obtain ⟨D⟩ := nonempModel (W := c.W')
  obtain ⟨S⟩ := nonemple D hp
  have h: ∀ l ∈ Λ, ResGeo.WinOK p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L: ∀ l:Λ, GoodTower D η l := fun l => (strictEqUniv (h l l.2)).some
  choose T hT using fun l:Λ => exZeta (h l l.2) (L l) n
  obtain ⟨𝒥, hK, e⟩ := combEqAdd h hd T hp ⟨h0, h4⟩
  obtain ⟨zeta4, hK', e'⟩ := c.zEqComb 𝒥 hK
  have ex:LamSm 𝒥 := lamGamSm S ⟨h, hd⟩ L 𝒥 fun l j E hE => by rw [e l j E hE, hT]
  exact ⟨zeta4, ⟨hK', lamZeta c ex e'⟩, fun l => ⟨⟨c.W', c.φ, c.logAbs Unit, c.g, c.F, towerA (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.evalEqZero2 (e l j E hE))⟩⟩
end Arithmetic.E.DnsEstimates
end
end

/- P.M40786 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.Reg
open APF APF.ResGeo APF.PPM RMA
section CoeffH
variable [K:srA] {A:AGG} {d:ArakDeg A} {C:ℝ} {n C₀:ℕ}
variable [Bd (n:ℝ)] [Bd (C₀:ℝ)] [Bd C]
end CoeffH
open Classical in
/-- 要求resLog要求存在见证 -/
def resLog {A:AGG} (d:ArakDeg A)
    (Q: ∀ (p:Nat.Primes) (n:ℕ) (η:ℝ) (Λ:Finset ℝ), ExpSr (p := p) (A.res p) n η Λ → Prop)
    (n C₀:ℕ) (C₁:ℝ) (b C:ℕ) (J t:ℝ):Prop :=
    ∀ Λ:Finset ℝ, (∀ l ∈ Λ, t^b/2 ≤ l ∧ l ≤ t^b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd (t⁻¹^2) l ≤ lo (t⁻¹^2) l') →
    ∃ 𝒥: ∀ p:Nat.Primes, J^C₀ ≤ (p:ℕ) → (p:ℕ) ≤ 2*J^C₀ →
        ExpSr (p := p) (A.res p) n (t⁻¹^2) Λ,
      (∀ p h h', (𝒥 p h h').SmMod2 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l:Λ) (j:Fin n) (z:ℝ) (L:MSS → ℤ), C*t ≤ z → z ≤ C₁*J → MesUnif J z L →
        ∃ (y:A.M.F) (suppLeLog:Finset ℕ), A.IsFinGenerated y ∧ y.mom1 = 0 ∧
          y.step (t+2) = ⊥ ∧ y.step (-(t+2)) = ⊤ ∧
          d.D y ≤ (1+3 / √t)*(j+1)*lo (t⁻¹^2) l*winMass (t⁻¹^2)*z +
            t^C ∧
          (suppLeLog.card:ℝ) ≤ t⁻¹^5 *
            ((Finset.Icc ⌈J^C₀⌉₊ ⌊2*J^C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p:Nat.Primes) h h', p.1 ∉ suppLeLog → ∀ (E:MSS → ZMod ((p:ℕ)^n)) (I:Finset MAI), LocU E →
            SampPart.IsSuppOn (Setoid.ker E) I → SampPart.IsSuppOn (Setoid.ker L) I →
            sz3 I (fun ω => E ω ≠ L ω) ≤ J⁻¹^4 →
            dist (A.reduceFil p y) ((𝒥 p h h').comb (fun _:Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2*t⁻¹^5
end Arithmetic.Reg
end
end
end

/- P.M27798 -/
section
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.LeIffPrimes
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 取srMem为t⁻¹^2 -/
abbrev srMem (t:ℝ):ℝ := t⁻¹^2
/-- 多项式估算得0<srMem t<1/4 -/
theorem valNonneg19 {t:ℝ} (h:3 ≤ t):0 < srMem t ∧ srMem t < 1/4 := by
  refine ⟨by positivity, ?_⟩
  rw [srMem, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
/-- 取lePrimes为⌈t^b⌉₊ -/
abbrev lePrimes (b:ℕ) (t:ℝ):ℕ := ⌈t^b⌉₊
/-- 推出t^b≤lePrimes b t -/
theorem logBd17 {b:ℕ} {t:ℝ}:t^b ≤ lePrimes b t := Nat.le_ceil _
/-- 定义PrimesCarrier -/
abbrev PrimesCarrier (A:AGG) (n:ℕ) (J t:ℝ) (Λ:Finset ℝ):Type 1 :=
  ∀ p:Nat.Primes, J^10 ≤ (p:ℕ) → (p:ℕ) ≤ 2*J^10 → ResGeo.ExpSr (p := p) (A.res p) n (srMem t) Λ
variable {A:AGG} (d:ArakDeg A) {n:ℕ} {J t:ℝ} {Λ:Finset ℝ} (𝒥:PrimesCarrier A n J t Λ)
open Classical in
/-- 用2*t⁻¹^5控制距离 -/
def RedFun (C:ℕ) (l:Λ) (j:Fin n) (z:ℝ) (L:MSS → ℤ) (y:A.M.F) (suppLeLog:Finset ℕ):Prop :=
  A.IsFinGenerated y ∧ y.mom1 = 0 ∧ y.step (t+2) = ⊥ ∧ y.step (-(t+2)) = ⊤ ∧
    d.D y ≤ (1+3 / √t)*(j+1)*ResGeo.lo (srMem t) l*ResGeo.winMass (srMem t)*z+t^C ∧
    (suppLeLog.card:ℝ) ≤ t⁻¹^5*idealNeZero J ∧
    ∀ (p:Nat.Primes) h h', p.1 ∉ suppLeLog → ∀ (E:MSS → ZMod ((p:ℕ)^n)) (I:Finset MAI), LocU E →
      SampPart.IsSuppOn (Setoid.ker E) I → SampPart.IsSuppOn (Setoid.ker L) I → ResGeo.sz3 I (fun ω => E ω ≠ L ω) ≤ J⁻¹^4 →
      dist (A.reduceFil p y) ((𝒥 p h h').comb (fun _:Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
        2*t⁻¹^5
/-- 用有限和定义zilberHeights -/
abbrev zilberHeights (t:ℝ) (Λ:Finset ℝ):ℝ := ∑ l ∈ Λ, ResGeo.lo (srMem t) l^2*ResGeo.winMass (srMem t)
/-- 用有限和定义srMem3 -/
abbrev srMem3 (t:ℝ) (Λ:Finset ℝ):ℝ := ∑ l ∈ Λ, ResGeo.lo (srMem t) l*ResGeo.winMass (srMem t)
/-- 要求PrimesResErr含largeAux及mem -/
structure PrimesResErr (b C:ℕ) (J t:ℝ) (Λ:Finset ℝ) (ζ: ∀ P:Nat.Primes, BotCases (p := P) (A.res P) n):Prop where
  largeAux:3 ≤ t
  mem: ∀ l ∈ Λ, 0 < l ∧ ResGeo.hiEnd (srMem t) l ≤ t^b
  card:(Λ.card:ℝ) ≤ 2*t^2
  matNeZero: ∃ 𝒥:PrimesCarrier A n J t Λ, (∀ P h h', (𝒥 P h h').SmMod2 ∧ @ζ P = @limNe _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l:Λ) (j:Fin n) (z:ℝ) (L:MSS → ℤ), C*t ≤ z → z ≤ 2*J → ResGeo.MesUnif J z L →
      ∃ y suppLeLog, RedFun d 𝒥 C l j z L y suppLeLog
/-- 要求PrimesSmErr含mean及高度 -/
structure PrimesSmErr (c:ℝ) (b C:ℕ) (J t κ:ℝ) (ζ: ∀ P:Nat.Primes, BotCases (p := P) (A.res P) n) (j:Fin n) (z:ℝ)
    (L:MSS → ℤ) (y:A.M.F) (suppLeLog:Finset ℕ) (err:Nat.Primes → ℝ):Prop where
  mean: |y.mom1| ≤ 4*t^2
  valueNonneg_13: ∀ P, 0 ≤ err P
  height: ∀ T:Finset Nat.Primes, d.D y + ∑ P ∈ T, err P*Real.log P ≤
    (1+3 / √t)*(j+1)*κ*z +
      2*t^2*(t^b*t^C+2*c*(t^(b+5))^2)
  hCardLeLog:(suppLeLog.card:ℝ) ≤ 2*t⁻¹^3*idealNeZero J
  red: ∀ P:Nat.Primes, J^10 ≤ (P:ℕ) → (P:ℕ) ≤ 2*J^10 → P.1 ∉ suppLeLog →
    ∀ E:Unit → MSS → ZMod ((P:ℕ)^n), (LocU fun ω α => E α ω) →
    (eventProb fun ω => ∃ α, E α ω ≠ (L ω:ZMod _)) ≤ J⁻¹^4 → dist (A.reduceFil P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2*t^2*(2+t^b*(2*t⁻¹^5) + √(8*t^(b+5)*err P))
variable {d 𝒥} {C:ℕ} {l:Λ} {j:Fin n} {z:ℝ} {L:MSS → ℤ} {y:A.M.F} {suppLeLog:Finset ℕ}
/-- 素数误差中有y.LowS (t+2) -/
theorem RedFun.exComputableCase (h:RedFun d 𝒥 C l j z L y suppLeLog):y.LowS (t+2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩
open Classical in
/-- 用2*t⁻¹^5控制距离 -/
theorem RedFun.polyE (h:RedFun d 𝒥 C l j z L y suppLeLog) (hL:Loc L) {P:Nat.Primes} (h₁ h₂) (hP:P.1 ∉ suppLeLog)
    {E:Unit → MSS → ZMod ((P:ℕ)^n)} (hE:LocU fun ω α => E α ω)
    (hat:(eventProb fun ω => ∃ α, E α ω ≠ (L ω:ZMod _)) ≤ J⁻¹^4) :
    dist (A.reduceFil P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤ 2*t⁻¹^5 := by
  have hEImpl:LocU (E ()) := (ResGeo.iffIndep.1 hE).1 ()
  obtain ⟨I, hI⟩ := hEImpl.1.evalEqZero hL
  have contDiffAtA:DependsOn (E ()) (I:Set MAI) := fun _ _ e => congrArg Prod.fst (hI e)
  have matrixIdentityToLieHom:DependsOn L (I:Set MAI) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep:DependsOn (fun ω => E () ω ≠ L ω) (I:Set MAI) := fun _ _ e => by simp only [contDiffAtA e, matrixIdentityToLieHom e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I hEImpl (ResGeo.dependsIffInr.1 contDiffAtA) (ResGeo.dependsIffInr.1 matrixIdentityToLieHom) ?_
  rw [← ResGeo.smUnivEq dep]
  exact (IdxDiscrete.mesSmLe fun ω hω => ⟨(), hω⟩).trans hat
/-- 选取y满足A.IsFinGenerated -/
theorem PrimesResErr.exErrLog {c:ℝ} (hA:d.NumMap c) {b:ℕ} {ζ} (h:PrimesResErr d b C J t Λ ζ) (j:Fin n)
    (hz:C*t ≤ z) (hz':z ≤ 2*J) (size:ResGeo.MesUnif J z L): ∃ y suppLeLog err,
      (A.IsFinGenerated y ∧ BinFm.IntStep y ⌊t^(b+5)⌋₊) ∧ PrimesSmErr d c b C J t (zilberHeights t Λ) ζ j z L y suppLeLog err := by
  classical
  obtain ⟨ht, mem, card, 𝒥, hζ, h⟩ := h
  obtain ⟨hη, existsCongr⟩ := valNonneg19 ht
  have hΛ: ∀ l ∈ Λ, 0 ≤ ResGeo.lo (srMem t) l ∧ ResGeo.lo (srMem t) l ≤ t^b := fun l hl =>
    ⟨mul_nonneg (mem l hl).1.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mem l hl).1.le) (mem l hl).2⟩
  have hL := size.detLog
  choose y₀ hAdd33 lift using fun l => h l j z L hz hz' size
  choose y₁ fin lab ht₁ opTgt using fun l:Λ =>
    suppLeDist d (lift l).1 (lift l).exComputableCase (ResGeo.lo (srMem t) l).toNNReal
  have coe: ∀ l:Λ, ((ResGeo.lo (srMem t) l).toNNReal:ℝ) = ResGeo.lo (srMem t) l := fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at lab ht₁
  have t₀:0 < t := by linarith
  have hUnivEqCard:((Finset.univ:Finset Λ).card:ℝ) ≤ 2*t^2 := by simpa using card
  have algMapIff: ∀ {f:Λ → ℝ} {m:ℝ}, 0 ≤ m → (∀ l, f l ≤ m) → ∑ l, f l ≤ 2*t^2*m := fun hm hf =>
    (Finset.sum_le_card_nsmul _ _ _ fun l _ => hf l).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right hUnivEqCard hm))
  have range := sqrtBd4 ht b hUnivEqCard
  have floor:(⌊t^(b+5)⌋₊ : ℝ) ≤ t^(b+5) := Nat.floor_le (by positivity)
  obtain ⟨y, err, core14, sum⟩ := exErrMonomial d y₁ hA (r := ⌈t^b*(t+2)⌉₊ + 1)
    (Nat.le_floor (by exact_mod_cast one_le_pow₀ (by linarith:1 ≤ t))) fin
    (fun l => (lab l).lam2 (by gcongr; exact (hΛ l l.2).2)) Finset.univ range
  refine ⟨y, Finset.univ.biUnion hAdd33, err, ⟨sum.fin, core14.lam2 range⟩, ?_, sum.valueNonneg_13, fun T => ?_, ?_,
    fun P h₁ h₂ hP E hE hat => ?_⟩
  ·
    have one: ∀ l, |(y₁ l).mom1| ≤ 2 := fun l => by
      have := (L2F.subLeDist2 (TransIsLtOne.matE7 A) _ _).trans (opTgt l)
      rwa [L2F.mul2, (lift l).2.1, mul_zero, sub_zero] at this
    rw [sum.mean]
    linarith [Finset.abs_sum_le_sum_abs (fun l => (y₁ l).mom1) Finset.univ, algMapIff zero_le_two one]
  ·
    have one: ∀ l:Λ, d.D (y₁ l)-(1+3 / √t)*(j+1)*(ResGeo.lo (srMem t) l^2*ResGeo.winMass (srMem t))*z ≤
        t^b*t^C := fun l => by
      linarith [ht₁ l, mul_le_mul_of_nonneg_left (lift l).2.2.2.2.1 (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ C).le]
    have all := algMapIff (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => ResGeo.lo (srMem t) l^2*ResGeo.winMass (srMem t)] at all
    have powLeAdd:(Finset.univ:Finset Λ).card*(2*c*(⌊t^(b+5)⌋₊ : ℝ)^2) ≤
        2*t^2*(2*c*(t^(b+5))^2) := by
      have := hA.nonneg
      gcongr
    linarith [sum.height T]
  ·
    have union:((Finset.univ.biUnion hAdd33).card:ℝ) ≤ ∑ l, ((hAdd33 l).card:ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine union.trans ((algMapIff (by positivity) fun l => (lift l).2.2.2.2.2.1).trans_eq ?_)
    field_simp
  ·
    have zero:(𝒥 P h₁ h₂).comb E 0 = 0 := by simpa using (𝒥 P h₁ h₂).spanEq E 0 0 hE
    have main := sum.red P ((𝒥 P h₁ h₂).comb E)
      (fun l => (ResGeo.lo (srMem t) l).toNNReal • fun q => if q.2 = (l, j) then (1:ℝ≥0) else 0) zero
      fun u v => (𝒥 P h₁ h₂).add7 E u v hE
    have one: ∀ l:Λ, dist (A.reduceFil P (y₁ l)) ((𝒥 P h₁ h₂).comb E
        ((ResGeo.lo (srMem t) l).toNNReal • fun q => if q.2 = (l, j) then (1:ℝ≥0) else 0)) ≤
        2+t^b*(2*t⁻¹^5) := fun l => by
      have round := ((AGG.distBd3 P).dist_le_mul _ _).trans ((one_mul _).trans_le (opTgt l))
      have red := (lift l).polyE hL h₁ h₂ (fun hb => hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hb⟩)) hE hat
      rw [(𝒥 P h₁ h₂).spanEq E _ _ hE]
      rw [AGG.resE] at round
      refine (dist_triangle _ _ _).trans (add_le_add round ?_)
      rw [RMA.distE, coe]
      exact mul_le_mul (hΛ l l.2).2 red dist_nonneg (by positivity)
    have polyMvP2:(Finset.univ:Finset Λ).card * √(8*(⌊t^(b+5)⌋₊ : ℝ)*err P) ≤
        2*t^2 * √(8*t^(b+5)*err P) := by
      have := sum.valueNonneg_13 P
      gcongr
    rw [(hζ P h₁ h₂).2, limNe, toNNRealId10]
    linarith [algMapIff (by positivity) one]
open APF.PPM APF.PPM.SideWindows in
/-- 选取ζ满足PrNeZeroSide -/
theorem primesRes {b:ℕ} {θ:ℝ} (h0:1/2 ≤ θ) (h1:θ < 1) (hb:3 ≤ b) (ht:3 ≤ t)
    (small:3*srMem t < 1-θ) (range:t^b ≤ J) (hJA:2 ≤ J)
    (matNeZero:Arithmetic.Reg.resLog d (fun p _ _ _ 𝒥 => LamSm (p := p) 𝒥) n 10 2 b C J t) :
    ∃ ζ ζ': ∀ P:Nat.Primes, BotCases (p := P) (A.res P) n, PrimesResErr d b C J t (cardLI θ (srMem t) (t^b)) ζ ∧
      ∀ P:Nat.Primes, J^10 ≤ (P:ℕ) → (P:ℕ) ≤ 2*J^10 →
        PrNeZeroSide (srMem t) (cardLI θ (srMem t) (t^b)) (lePrimes b t) (ζ' P) (ζ P) := by
  classical
  obtain ⟨hη, existsCongr⟩ := valNonneg19 ht
  have hL:0 < t^b := by positivity
  have mem := memPosMem h0 h1 hη existsCongr hL
  have pos: ∀ l ∈ cardLI θ (srMem t) (t^b), 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := matNeZero (cardLI θ (srMem t) (t^b)) (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (hlImMem h0 hη existsCongr hL)
  have low:27 ≤ t^b :=
    le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
  have high:2*t^b ≤ J^10 := by
    nlinarith [pow_le_pow_right₀ (by linarith:1 ≤ J) (by norm_num:2 ≤ 10)]
  choose ζ' comapSm3 using fun (P:Nat.Primes) (h:J^10 ≤ (P:ℕ) ∧ (P:ℕ) ≤ 2*J^10) =>
    exLam (hKN P h.1 h.2).2 hη.le (nonempIffNeEmptyEmpty h0 h1 hη existsCongr hL small)
      (lowSubset h0 h1 hη existsCongr low (high.trans h.1)) (cardBd21 h0 h1 hη existsCongr) (lam := (lePrimes b t))
      fun l hl => (mem l hl).2.trans logBd17
  refine ⟨fun P => if h:J^10 ≤ (P:ℕ) ∧ (P:ℕ) ≤ 2*J^10 then limNe (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h:J^10 ≤ (P:ℕ) ∧ (P:ℕ) ≤ 2*J^10 then ζ' P h else fun _ _ => 0,
    ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (cardBd16 h0 h1 hη existsCongr).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
  · rw [srMem, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (comapSm3 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
end Arithmetic.E.LeIffPrimes
end
end
end

/- P.M78262 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo RMA
open Arithmetic.Reg (srA sumEv srMem erA val5)
/-- 要求存在v满足有界条件 -/
def CharZeroMonomial:Prop := ∀ {K:Type} [Field K] [CharZero K] {M:FMS.{0} K} {k m' R:ℕ} (z:ℕ → M.F) {r:ℝ},
  0 < k → 0 < m' → (∀ s, BinFm.IntStep (z s) R) → (∀ s, radius (z s) = r) →
  ∃ (v:Fin k → ℕ) (E:BinFm.Data M k), (∀ a, 1 ≤ v a ∧ v a ≤ k*m') ∧
    (∀ a, E.g a = matZ K !![1, -(v a:ℤ); 0, 1]) ∧ (∀ a, E.z a = z (v a)) ∧ (∀ a, E.R a = R) ∧
    (𝔼 s:Fin (k*m'), dist (z (s+1)) ((k:ℝ≥0)⁻¹ • E.saturatedFil.fiber (((s:ℕ)+1:ℕ), 1))^2) ≤
      r^2-radius ((k:ℝ≥0)⁻¹ • E.saturatedFil.fiber (0, 1))^2+4*r^2/k
section Defs
variable [K:srA] {A:AGG} (d:ArakDeg A) (n a:ℕ)
/-- 用toNNReal定义bMem -/
def bMem (s:Sc):ℝ≥0 := (8*n*sumEv s^(2*a)).toNNReal
/-- 取值为srMem s+2/bMem n a s -/
def srBMem (s:Sc):ℝ := srMem s+2/bMem n a s
/-- 取mvP4为sumEv s^(2*a+2) -/
def mvP4 (s:Sc):ℝ := sumEv s^(2*a+2)
/-- 由erA构造inlEqOne -/
def inlEqOne (s:Sc):ℝ := erA s ((4*a+4)*(n+1)+1)
/-- 用积定义rankLeMinpoly -/
def rankLeMinpoly (s:Sc):ℝ := inlEqOne n a s*s.lam/sumEv s
/-- 由s.logLeRk2构造size -/
abbrev size (s:Sc) (i:ℕ):ℕ := s.logLeRk2 n 10 (3*n+51-i)
/-- 要求NatAbsMin含阶数及accuracy -/
structure NatAbsMin (s:Sc):Prop where
  order:1 ≤ n
  accuracy:1 ≤ a
  exponent:(12*a+12)*(n+1)+9 ≤ K.al
  ok:srA.SrLam s
variable {n}
/-- ArName含D及low -/
structure ArName {s:Sc} (𝒮:Arithmetic.Reg.FamA A n 10 s) where
  D: ∀ p, DigMod (𝒮 p).W
  low: ∀ p, GoodTower (D p) (srMem s) s.lamE
  high: ∀ p, GoodTower (D p) (srBMem n a s) s.lamE
  link: ∀ p j, (𝒮 p).T.G j = ((low p).G j).up n
variable {a} {s:Sc} {𝒮:Arithmetic.Reg.FamA A n 10 s} (T:ArName a 𝒮)
/-- 要求MvPIsLeft含rat及mem -/
structure MvPIsLeft (c:MvPCases n (size n s)) (I:Finset MAI) (u:A.M.F) (uo: ∀ p, (𝒮 p).W.M.F) (R B ς e δ:ℝ):Prop where
  rat:IsRat d u R B
  mem: ∀ i < n, c.name i ∈ I
  fix: ∀ p, StabFix (smSz I) (uo p)
  good:EvalGtNcard ς fun p => dist (A.reduceFil p.1 u) ((𝒮 p).evalEqZero2 (uo p)) ≤ e ∧ HermiteH (T.low p) c I δ (uo p)
/-- 要求存在y满足有界条件 -/
def EqvMvP (k j:ℕ):Prop := ∃ y: ∀ p, PPF (𝒮 p).W j, (∀ p, Eqv (y p)) ∧
  (EvalGtNcard (9*mvP4 a s^k*inlEqOne n a s) fun p =>
    DistSm (mvP4 a s^k * √(sumEv s*inlEqOne n a s)*s.lam) (fun E => s.lamE • (T.low p).G j E) (y p) ∧
    DistSm (mvP4 a s^k * √(sumEv s*inlEqOne n a s)*s.lam) (y p) (fun E => s.lamE • logLeRk3 (T.high p) (j-k) j E) ∧
    ∀ E, LocU E → radius (polyIff (y p E)) ≤ 2*(mvP4 a s^k*inlEqOne n a s*s.lam)) ∧
  ∀ V, MatPosBits s n 10 V → (∀ ω, |(V ω:ℝ)| ≤ s.logLeRk2 n 10 (2*n+50-k)) →
    ∃ u, IsRat d u (6*mvP4 a s^k*s.lam*sumEv s^2) (3*mvP4 a s^k*s.lam^255) ∧
      Arithmetic.Reg.RedFun 𝒮 (9*mvP4 a s^k*inlEqOne n a s) (mvP4 a s^k*inlEqOne n a s*s.lam) u (fun p => (y p).up n) V
end Defs
/-- 验证幂满足NumHt -/
def SrSm:Prop := ∀ [srA.{0}] {n a:ℕ} {s:Sc} [Reg.Bd (n:ℝ)] [Reg.Bd ((10:ℕ):ℝ)], NatAbsMin n a s →
  ∀ p:sm12 10 s.J, NumHt p.1 n s.lamE (toNNRealSubm3 (srBMem n a s) s.lamE) (hiN (srBMem n a s) s.lamE) (sumEv s) s.J ∧
    ResGeo.WinOK p.1 (srMem s) s.lamE ∧ ResGeo.WinOK p.1 (srBMem n a s) s.lamE ∧ ((p.1:ℕ):ℝ)^n ≤ s.logLeRk2 n 10 1
/-- 定义SrBMemH -/
def SrBMemH:Prop := ∀ [srA.{0}] {n a:ℕ} {s:Sc} [Reg.Bd (n:ℝ)] [Reg.Bd ((10:ℕ):ℝ)], NatAbsMin n a s →
  1 ≤ bMem n a s ∧ 202*(bMem n a s:ℝ) ≤ mvP4 a s ∧ sumEv s^6 ≤ inlEqOne n a s^3*s.lam ∧
    mvP4 a s^(n+1) * √(sumEv s*inlEqOne n a s) = 1 ∧ n*(winMass (srBMem n a s)-winMass (srMem s)) ≤ erA s a^2/4 ∧
    n*winMass (srBMem n a s) ≤ 1 ∧ (∀ k, 2*(s.logLeRk2 n 10 k:ℝ)*s.J^45 ≤ s.logLeRk2 n 10 (k+1)) ∧
    400*n*Real.log (size n s 0) ≤ sumEv s^2
/-- 验证和满足d.NumMap -/
def SrAr5:Prop := ∀ [srA.{0}] {A:AGG} {d:ArakDeg A} {C:ℝ} {n a:ℕ} {s:Sc} [Reg.Bd (n:ℝ)] [Reg.Bd ((10:ℕ):ℝ)] [Reg.Bd C]
  {𝒮:Arithmetic.Reg.FamA A n 10 s} (T:ArName a 𝒮) {c:MvPCases n (size n s)} {I:Finset MAI} {u:A.M.F}
  {uo: ∀ p, (𝒮 p).W.M.F} {R B ς e δ:ℝ}, d.NumMap C → NatAbsMin n a s → MvPIsLeft d T c I u uo R B ς e δ →
  R ≤ 2*s.lam*sumEv s^2 → B ≤ s.J → radius u ≤ 3/2*s.lam*sumEv s → c.name n ∉ I → ∀ i:Fin n,
  ∃ (Ψ:ℝ) (u':A.M.F) (name3: ∀ p, (𝒮 p).W.M.F),
    MvPIsLeft d T c (insert (c.name n) I) u' name3 (R+4) (B+s.lam^4) (ς+2*s.tiA 3) (e+5) (δ+2) ∧
    radius u'^2 ≤ radius u^2-Ψ+23*s.lam*sumEv s^2 ∧
    EvalGtNcard (ς+2*s.tiA 3) fun p => dist ((c.box i).g p.1 • uo p) (uo p) ≤ 3 * √Ψ+2*e+5
/-- 验证积满足d.NumMap -/
def SrAr6:Prop := ∀ [srA.{0}] {A:AGG} {d:ArakDeg A} {C:ℝ} {n a:ℕ} {s:Sc} [Reg.Bd (n:ℝ)] [Reg.Bd ((10:ℕ):ℝ)] [Reg.Bd C]
  {𝒮:Arithmetic.Reg.FamA A n 10 s} (T:ArName a 𝒮), d.NumMap C → NatAbsMin n a s →
  ∃ (c:MvPCases n (size n s)) (I:Finset MAI) (u:A.M.F) (uo: ∀ p, (𝒮 p).W.M.F),
    MvPIsLeft d T c I u uo (2*s.lam*sumEv s^2) (s.lam^5) (inlEqOne n a s) (rankLeMinpoly n a s) (rankLeMinpoly n a s) ∧ c.name n ∉ I ∧
    EvalGtNcard (inlEqOne n a s) fun p => ∀ i, dist ((c.box i).g p.1 • uo p) (uo p) ≤ 6*rankLeMinpoly n a s
/-- 要求存在u满足各项条件 -/
def SrAr4:Prop := ∀ [srA.{0}] {A:AGG} {d:ArakDeg A} {C:ℝ} {n a:ℕ} {s:Sc} [Reg.Bd (n:ℝ)] [Reg.Bd ((10:ℕ):ℝ)] [Reg.Bd C]
  {𝒮:Arithmetic.Reg.FamA A n 10 s} {Δ:Type} {k j Q:ℕ} [NeZero Q] {Z:MSS → Δ} {x:Δ → ZMod Q}
  {v:A.M.F} {R B ς e δ:ℝ} {b: ∀ p, (𝒮 p).W.M.F} {Y: ∀ p, PPF (𝒮 p).W j}, d.NumMap C → NatAbsMin n a s →
  1 ≤ k → k ≤ 2*n+50 → j ≤ n → Q ≤ size n s 0 → IsRat d v R B → R ≤ s.lam^2 → B ≤ s.J →
  (∀ p, LocSource Z x (b p) j (2*s.logLeRk2 n 10 k) s.J) → (∀ p, EqvIndep Z x (b p) s.lamE (Y p)) →
  (EvalGtNcard ς fun p => dist (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 (b p)) ≤ e ∧ PderivGt Z x (b p) j (2*s.logLeRk2 n 10 k) s.J δ) →
  (EvalGtNcard (ς+3*s.tiA 1) fun p => ∀ E, LocU E → radius (polyIff (Y p E)) ≤ e+δ+5) ∧
  ∀ V, MatPosBits s n 10 V → (∀ ω, |(V ω:ℝ)| ≤ s.logLeRk2 n 10 k) →
    ∃ u, IsRat d u (R+s.lam*sumEv s^2+2) (B+s.lam^138) ∧
      Arithmetic.Reg.RedFun 𝒮 (ς+2*s.tiA 1) (e+δ+4) u (fun p => (Y p).up n) V
/-- 验证和满足d.NumMap -/
def SrAr8:Prop := ∀ [srA.{0}] {A:AGG} {d:ArakDeg A} {C:ℝ} {n a:ℕ} {s:Sc} [Reg.Bd (n:ℝ)] [Reg.Bd ((10:ℕ):ℝ)] [Reg.Bd C]
  {𝒮:Arithmetic.Reg.FamA A n 10 s} {k j:ℕ} (B:Box (s.logLeRk2 n 10 k) (s.logLeRk2 n 10 1)) {θ:ℝ≥0}
  {v v':A.M.F} {R D ς e:ℝ} {y y₄: ∀ p, PPF (𝒮 p).W (j+1)} {y': ∀ p, PPF (𝒮 p).W j}, d.NumMap C →
  NatAbsMin n a s → 2 ≤ k → k ≤ 2*n+50 → j < n → θ ≤ 2*s.lam → IsRat d v R D → IsRat d v' R D →
  3*R ≤ s.lam^2 → 3*D ≤ s.J → 30 ≤ e → (∀ p, Eqv (y p) ∧ Eqv (y' p)) → (∀ p, EqvEqvH θ (y p) (y' p) (y₄ p)) →
  Arithmetic.Reg.RedFun 𝒮 ς e v (fun p => (y p).up n) (lieLeNorm B.X) → Arithmetic.Reg.RedFun 𝒮 ς e v' (fun p => (y' p).up n) (lieLeNorm B.Y) →
  ∃ (u:A.M.F) (b: ∀ p, (𝒮 p).W.M.F), IsRat d u (6*R+4*s.lam*sumEv s^2) (6*D+2*s.lam^255) ∧
    (∀ p, StabFix B.smZMod5 (b p)) ∧ EvalGtNcard (2*ς+s.tiA 1) fun p => dist (A.reduceFil p.1 u) ((𝒮 p).evalEqZero2 (b p)) ≤ 7*e ∧
      (∀ E E₂, LocU (pairV E E₂) → radius (polyIff (eqv7 θ (y p) (y' p) E E₂)) ≤ 19*e) ∧
      ∀ E:MSS → ZMod ((p.1:ℕ)^n), LocU E → eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm B.smZMod5) ω) ≤ s.J⁻¹^4/2 →
        dist (b p) ((y₄ p).up n E) ≤ 12*e
/-- 要求EqvMvP d T 0 j -/
def SrAr:Prop := ∀ [srA.{0}] {A:AGG} {d:ArakDeg A} {C:ℝ} {n a:ℕ} {s:Sc} [Reg.Bd (n:ℝ)] [Reg.Bd ((10:ℕ):ℝ)] [Reg.Bd C]
  {𝒮:Arithmetic.Reg.FamA A n 10 s} (T:ArName a 𝒮), d.NumMap C → NatAbsMin n a s →
  ∀ j ≤ n, EqvMvP d T 0 j
/-- 要求EqvMvP d T (k+1) (j+1) -/
def SrAr3:Prop := ∀ [srA.{0}] {A:AGG} {d:ArakDeg A} {C:ℝ} {n a:ℕ} {s:Sc} [Reg.Bd (n:ℝ)] [Reg.Bd ((10:ℕ):ℝ)] [Reg.Bd C]
  {𝒮:Arithmetic.Reg.FamA A n 10 s} (T:ArName a 𝒮), d.NumMap C → NatAbsMin n a s →
  ∀ k j, k ≤ j → j < n → EqvMvP d T k (j+1) → EqvMvP d T k j → EqvMvP d T (k+1) (j+1)
/-- 要求存在y满足各项条件 -/
def SrAr2:Prop := ∀ [srA.{0}] {A:AGG} {d:ArakDeg A} {C:ℝ} {n a:ℕ} {s:Sc} [Reg.Bd (n:ℝ)] [Reg.Bd ((10:ℕ):ℝ)] [Reg.Bd C]
  {𝒮:Arithmetic.Reg.FamA A n 10 s} (T:ArName a 𝒮), d.NumMap C → NatAbsMin n a s →
  ∀ j ≤ n, EqvMvP d T j j → ∀ V:MSS → ℤ, MatPosBits s n 10 V → (∀ ω, |(V ω:ℝ)| ≤ s.logLeRk2 n 10 (ex n j)) →
  ∃ y, IsRat d y (sumEv s+1) (s.lam^256) ∧ Arithmetic.Reg.RedFun 𝒮 (erA s a) (erA s a) y (fun p => (𝒮 p).T.G j) V
end Arithmetic.E.DnsEstimates
end
end

/- P.M46881 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo RMA
open Arithmetic.Reg (srA sumEv srMem erA val5)
namespace SrAr5
/-- 改写得radius (g•x)=radius x -/
private theorem distHgEq {K:Type} [Field K] {W:GsGeo K} (g:MixRen) (x:W.M.F):radius (g • x) = radius x := by
  rw [radius, radius, ← dist_smul g x 0, valEqZero4]
/-- 化简得BinFm.IntStep y ⌊R⌋₊ -/
private theorem suppMonomial28 {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} {y:M.F} {R:ℝ} (hR:0 ≤ R)
    (h:StepStep y 1 R):BinFm.IntStep y ⌊R⌋₊ := by
  obtain ⟨hm, top, bot⟩ := h
  have step: ∀ a, y.step a = y.step (⌈a⌉ : ℤ) := fun a => by simpa using hm a
  have fl:((⌊R⌋₊ : ℕ):ℝ) = ((⌊R⌋ : ℤ):ℝ) := by
    rw [← Int.natCast_floor_eq_floor hR]; rfl
  refine ⟨step, ?_, bot _ ?_⟩
  · rw [← top, step (-R), step (-((⌊R⌋₊ : ℕ):ℝ)), fl, Int.ceil_neg, Int.ceil_neg, Int.floor_intCast]
  · exact Nat.lt_floor_add_one R
/-- 由a和a构造rangeBd -/
private def rangeBd {K:Type} [Field K] {M:FMS.{0} K} {k:ℕ} (v:Fin k → ℕ)
    (hvAux:Function.Injective fun a => ((v a:ℤ):K)) (z:Fin k → M.F) (R:Fin k → ℕ)
    (hz: ∀ a, BinFm.IntStep (z a) (R a)):BinFm.Data M k where
  g a := matZ K !![1, -(v a:ℤ); 0, 1]
  det a := by simp [matZ, Matrix.det_fin_two]
  pairwise_point_ne a b h e := h (hvAux (by simpa [matZ] using e.symm))
  z := z
  R := R
  int := hz
/-- 反证证函数为单射 -/
private theorem injGt11 {K:Type} [Field K] (p:ℕ) [CharP K p] {k:ℕ} {v:Fin k → ℕ}
    (h: ∀ a b, a ≠ b → ¬ (p:ℤ) ∣ (v a:ℤ)-v b):Function.Injective fun a => ((v a:ℤ):K) :=
  fun a b e => by
    by_contra hab
    refine h a b hab ((CharP.intCast_eq_zero_iff K p _).1 ?_)
    push_cast
    exact sub_eq_zero.2 (by exact_mod_cast e)
/-- 由rangeBd推得rangeBd26 -/
private theorem rangeBd26 {K:Type} [Field K] {M:FMS.{0} K} {k:ℕ} (v:Fin k → ℕ)
    (hvAux:Function.Injective fun a => ((v a:ℤ):K)) (z:Fin k → M.F) (R:Fin k → ℕ)
    (hz: ∀ a, BinFm.IntStep (z a) (R a)) {x:ℤ} (hx: ∀ a, ((x-v a:ℤ):K) ≠ 0) :
    (rangeBd v hvAux z R hz).saMvP ((x:K), ((1:ℤ):K)) :=
  ⟨fun e => by simpa using congrArg Prod.snd e, fun a => by
    have := hx a
    push_cast at this
    simpa [rangeBd, BinFm.Data.degNeEval, matZ, sub_eq_add_neg] using this⟩
variable {p:ℕ} [Fact p.Prime] [NeZero p] {sm29:ResGG p} {n k:ℕ} {lam η:ℝ}
/-- 逐项相加控制距离 -/
private theorem distBd180 (S:DenseD sm29 n lam η) {v:Fin k → ℕ}
    (hvAux:Function.Injective fun a => ((v a:ℤ):AlgebraicClosure (ZMod p))) (z:Fin k → sm29.M.F) (R:Fin k → ℕ)
    (hz: ∀ a, BinFm.IntStep (z a) (R a)) (h0: ∀ a, ((v a:ℤ):AlgebraicClosure (ZMod p)) ≠ 0) (y:Fin k → S.W.M.F) :
    dist ((rangeBd v hvAux z R hz).rHBd (((0:ℤ):AlgebraicClosure (ZMod p)), ((1:ℤ):AlgebraicClosure (ZMod p))))
      (S.evalEqZero2 (hZImpl p (fun a => (v a:ℤ)) y 0)) ≤ ∑ a, dist (z a) (S.evalEqZero2 (y a)) := by
  set D := rangeBd v hvAux z R hz
  have hQ:D.saMvP (((0:ℤ):AlgebraicClosure (ZMod p)), ((1:ℤ):AlgebraicClosure (ZMod p))) :=
    rangeBd26 v hvAux z R hz fun a => by simpa using h0 a
  have hg: ∀ a, D.g a = BinFm.toZeroMat ((((v a:ℤ):AlgebraicClosure (ZMod p))):OnePoint _) := fun a => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, rangeBd, BinFm.toZeroMat, matZ]
  have e:D.rHBd (((0:ℤ):AlgebraicClosure (ZMod p)), ((1:ℤ):AlgebraicClosure (ZMod p))) =
      hZImpl p (fun a => (v a:ℤ)) D.z 0 := by
    rw [rangeBdOnePtEq p hvAux sm29.mass D hg, ← D.stepVarEq hQ, Int.cast_one]
  rw [e, DenseD.evalEqZero2, ← appA p hvAux]
  exact distBd19 p hvAux _ _ 0
/-- 由toData和a构造dAux5 -/
private def dAux5 {A:AGG} {k:ℕ} (E:BinFm.Data A.M k) (v:Fin k → ℕ) (H:ℕ)
    (hg: ∀ a, E.g a = matZ ℚ !![1, -(v a:ℤ); 0, 1]) (hf: ∀ a, A.IsFinGenerated (E.z a)) (hH: ∀ a, v a ≤ H)
    (h1:1 ≤ H):AGG.SuppDeg A k where
  toData := E
  exIsFac a := !![1, -(v a:ℤ); 0, 1]
  cast := hg
  one a := by simp [Matrix.det_fin_two]
  fin := hf
  H := H
  bound a := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := hH a
    fin_cases i <;> fin_cases j <;> simp <;> omega
/-- 构造IsRat所需见证 -/
private theorem isRatE {A:AGG} {d:ArakDeg A} {C:ℝ} (hA:d.NumMap C) {k R₀:ℕ} (hk:0 < k)
    (E:AGG.SuppDeg A k) (oneInfty2:E.saMvP (atTopElim (0, 1))) (hR: ∀ a, E.R a = R₀) {B L μ:ℝ}
    (hD: ∀ a, d.D (E.z a) ≤ B) (hμ: ∀ a, (E.z a).mom1 = μ) (coeffFinsupp_4: |μ| ≤ 2)
    (hL:C*((k:ℝ)*R₀)^2*Real.log (2*E.H*(k*R₀)) ≤ k*L) :
    IsRat d ((k:ℝ≥0)⁻¹ • E.rHBd (atTopElim (0, 1))).negShift (R₀+2) (B+L) ∧
      ((k:ℝ≥0)⁻¹ • E.rHBd (atTopElim (0, 1))).mom1 = μ := by
  have hk':(0:ℝ) < k := by exact_mod_cast hk
  have ne:atTopElim (0, 1) ≠ 0 := oneInfty2.1
  have dEqAdd:(E.sumR:ℝ) = k*R₀ := by
    simp [BinFm.Data.sumR, hR]
  have fib := E.stepVarEq oneInfty2
  have mean:((k:ℝ≥0)⁻¹ • E.rHBd (atTopElim (0, 1))).mom1 = μ := by
    rw [L2F.mul2, ← fib, BinFm.Data.sum3 _ ne]
    simp only [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have range:StepH ((k:ℝ≥0)⁻¹ • E.rHBd (atTopElim (0, 1))) R₀ := by
    have := (InjNat.leBotIffLtCeil (E.oneInfty ne)).smul (k:ℝ≥0)⁻¹
    rw [fib] at this
    convert this using 1
    rw [dEqAdd]
    push_cast
    field_simp
  have fin := (AGG.imSubset E.toData E.fin (atTopElim (0, 1))).smul (k:ℝ≥0)⁻¹
  refine ⟨(IsRat.isMaxIffAlgMap hA fin range).mono (by rw [mean]; linarith) ?_, mean⟩
  have ht0Aux:ht ((0:ℤ), (1:ℤ)) = 0 := by simp [ht]
  have h₁ := hA.clsA E (0, 1) (isCoprime_zero_left.2 isUnit_one) oneInfty2
  have hs:d.D ((k:ℝ≥0)⁻¹ • E.rHBd (atTopElim (0, 1))) = (k:ℝ)⁻¹*d.D (E.rHBd (atTopElim (0, 1))) := by
    simpa using d.natAbsEqMul2 (k:ℝ≥0)⁻¹ 0 (E.rHBd (atTopElim (0, 1)))
  have hsum: ∑ a, d.D (E.z a) ≤ k*B := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ B fun a _ => hD a
  rw [ht0Aux, dEqAdd] at h₁
  rw [hs, inv_mul_le_iff₀ hk']
  nlinarith
/-- 用filterH推出EvalGtNcard -/
private theorem subDvd8 {C₀:ℕ} {J ε V:ℝ} {k:ℕ} {v:Fin k → ℕ} (hvAux:Function.Injective v)
    (hv0Aux: ∀ a, 1 ≤ v a) (hV: ∀ a, (v a:ℝ) ≤ V) (diffExp:2*Real.log V ≤ ε*instProperSpaceMat C₀ J) (hε:0 ≤ ε) :
    EvalGtNcard ((k*k+k)*ε) fun p:sm12 C₀ J =>
      (∀ a b, a ≠ b → ¬ ((p.1:ℕ):ℤ) ∣ (v a:ℤ)-v b) ∧ ∀ a, ¬ ((p.1:ℕ):ℤ) ∣ (v a:ℤ) := by
  have hLog124: ∀ m:ℤ, m ≠ 0 → |(m:ℝ)| ≤ V → 2*Real.log |(m:ℝ)| ≤ ε*instProperSpaceMat C₀ J := fun m hm h =>
    le_trans (by gcongr) diffExp
  have pair: ∀ a b:Fin k, EvalGtNcard ε fun p:sm12 C₀ J => a ≠ b → ¬ ((p.1:ℕ):ℤ) ∣ (v a:ℤ)-v b := fun a b => by
    by_cases hab:a = b
    · exact EvalGtNcard.filterH hε fun _ h => absurd hab h
    have hm:(v a:ℤ)-v b ≠ 0 := sub_ne_zero.2 fun e => hab (hvAux (by exact_mod_cast e))
    refine (EvalGtNcard.coeffBd hm (hLog124 _ hm ?_)).mono le_rfl fun _ h _ => h
    have h₁ := hV a
    have h₂ := hV b
    have h₃:(1:ℝ) ≤ v a := by exact_mod_cast hv0Aux a
    have h₄:(1:ℝ) ≤ v b := by exact_mod_cast hv0Aux b
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have one: ∀ a:Fin k, EvalGtNcard ε fun p:sm12 C₀ J => ¬ ((p.1:ℕ):ℤ) ∣ (v a:ℤ) := fun a => by
    have hm:(v a:ℤ) ≠ 0 := by have := hv0Aux a; omega
    refine EvalGtNcard.coeffBd hm (hLog124 _ hm ?_)
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact hV a
  refine ((EvalGtNcard.mulGt4 fun a => EvalGtNcard.mulGt4 (pair a)).depGt (EvalGtNcard.mulGt4 one)).mono (le_of_eq (by ring))
    fun p h => ⟨fun a b => h.1 a b, h.2⟩
/-- 按定义，比较𝔼第2个输入 -/
private theorem meanEq {N N':ℕ} (h:N = N') (F:ℕ → ℝ) :
    (𝔼 t:Fin N, F t) = 𝔼 t:Fin N', F t := by
  subst h
  rfl
/-- 线性组合得Real.log x≤11*t -/
private theorem logLeMul15 {x J t:ℝ} (hx:0 ≤ x) (h:x ≤ J^11) (hJA:1 ≤ J) (ht:Real.log J ≤ t) :
    Real.log x ≤ 11*t := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using (Real.log_nonneg hJA).trans ht
  · calc Real.log x ≤ Real.log (J^11) := Real.log_le_log hx h
      _ = 11*Real.log J := by rw [Real.log_pow]; norm_num
      _ ≤ 11*t := by linarith
/-- 推出C*(k*R₀)^2*Real.log X≤k*l^4 -/
private theorem logLePow37 {C t l k R₀ X:ℝ} (C0:0 ≤ C) (hC:198*C ≤ t) (t1:1 ≤ t) (tendstoGtCoeff:t^6 ≤ l)
    (mvPA:0 ≤ k) (hk:k ≤ 2*l) (midFrame:0 ≤ R₀) (hR:R₀ ≤ 3*l*t^2) (hX:Real.log X ≤ 11*t) :
    C*(k*R₀)^2*Real.log X ≤ k*l^4 := by
  have t0:0 ≤ t := by linarith
  have analyticAtA:0 ≤ l := le_trans (by positivity) tendstoGtCoeff
  calc C*(k*R₀)^2*Real.log X ≤ C*(k*R₀)^2*(11*t) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = k*(11*C*(k*R₀^2*t)) := by ring
    _ ≤ k*(11*C*((2*l)*(3*l*t^2)^2*t)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) mvPA
        refine mul_le_mul_of_nonneg_right (mul_le_mul hk (pow_le_pow_left₀ midFrame hR 2) (by positivity) (by positivity)) t0
    _ = k*((198*C)*(l^3*t^5)) := by ring
    _ ≤ k*(t*(l^3*t^5)) := by gcongr
    _ = k*(l^3*t^6) := by ring
    _ ≤ k*(l^3*l) := by gcongr
    _ = k*l^4 := by ring
/-- 由单调性得2*H*(k*R₀)≤J^11 -/
private theorem mulLePow40 {t l J H k R₀:ℝ} (t1:1 ≤ t) (tendstoGtCoeff:t^6 ≤ l) (addLePow2:10^6 ≤ l) (comapSubtype:l^20 ≤ J)
    (hH:H ≤ 9*J^10) (mvPA:0 ≤ k) (hk:k ≤ 2*l) (midFrame:0 ≤ R₀) (hR:R₀ ≤ 3*l*t^2) :
    2*H*(k*R₀) ≤ J^11 := by
  have t0:0 ≤ t := by linarith
  have analyticAtA:0 ≤ l := by linarith
  have t2:t^2 ≤ l := le_trans (pow_le_pow_right₀ t1 (by norm_num)) tendstoGtCoeff
  have hValueEqZero_15:k*R₀ ≤ 6*l^3 := by
    calc k*R₀ ≤ (2*l)*(3*l*t^2) := mul_le_mul hk hR midFrame (by positivity)
      _ = 6*l^2*t^2 := by ring
      _ ≤ 6*l^2*l := by gcongr
      _ = 6*l^3 := by ring
  have logLeMul:108*l^3 ≤ J := by
    calc 108*l^3 ≤ l*l^3 := by gcongr; linarith
      _ = l^4 := by ring
      _ ≤ l^20 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ J := comapSubtype
  calc 2*H*(k*R₀) ≤ 2*(9*J^10)*(6*l^3) := by gcongr
    _ = J^10*(108*l^3) := by ring
    _ ≤ J^10*J := by gcongr
    _ = J^11 := by ring
/-- 推出2*Real.log (J^11)≤l⁻¹^7*N -/
private theorem logLePow39 {t l J N:ℝ} (tendstoGtCoeff:t ≤ l) (addLePow2:10^6 ≤ l) (comapSubtype:l^20 ≤ J) (hLogLeT_5:Real.log J ≤ t)
    (hN:J^9 ≤ N):2*Real.log (J^11) ≤ l⁻¹^7*N := by
  have analyticAtA:0 < l := by linarith
  have LamAlgebraicNumbersCondition:1 ≤ J := (one_le_pow₀ (by linarith)).trans comapSubtype
  rw [Real.log_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have diffExp:Real.log J ≤ l := hLogLeT_5.trans tendstoGtCoeff
  calc 2*((11:ℕ)*Real.log J)*l^7 ≤ 22*l*l^7 := by
        push_cast
        have := mul_le_mul_of_nonneg_right diffExp (pow_nonneg analyticAtA.le 7)
        linarith
    _ ≤ l*l*l^7 := by gcongr; linarith
    _ = l^9 := by ring
    _ ≤ l^20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ J := comapSubtype
    _ ≤ J^9 := le_self_pow₀ LamAlgebraicNumbersCondition (by norm_num)
    _ ≤ N := hN
/-- 用2*l⁻¹^3控制和 -/
private theorem powBd385 {l k:ℝ} (addLePow2:10^6 ≤ l) (mvPA:0 ≤ k) (hk:k ≤ 2*l) :
    l⁻¹^5+(k*k+k)*l⁻¹^7 ≤ 2*l⁻¹^3 := by
  have analyticAtA:0 < l := by linarith
  have x0:0 < l⁻¹ := inv_pos.2 analyticAtA
  have x1:l⁻¹ ≤ 1/10 := by rw [inv_le_comm₀ analyticAtA (by norm_num)]; linarith
  have cardBd4:k*l⁻¹ ≤ 2 := by rw [← div_eq_mul_inv, div_le_iff₀ analyticAtA]; linarith
  have hMul91:0 ≤ k*l⁻¹ := by positivity
  have hx2:l⁻¹^2 ≤ 1/100 := by nlinarith
  have a1:l⁻¹^5 ≤ l⁻¹^3/100 := by
    have := mul_le_mul_of_nonneg_left hx2 (pow_pos x0 3).le
    rw [show l⁻¹^5 = l⁻¹^3*l⁻¹^2 by ring]
    linarith
  have a2:l⁻¹^6 ≤ l⁻¹^5 := pow_le_pow_of_le_one x0.le (by linarith) (by norm_num)
  calc l⁻¹^5+(k*k+k)*l⁻¹^7 = l⁻¹^5+(k*l⁻¹)^2*l⁻¹^5+(k*l⁻¹)*l⁻¹^6 := by ring
    _ ≤ l⁻¹^5+2^2*l⁻¹^5+2*l⁻¹^6 := by gcongr
    _ ≤ 2*l⁻¹^3 := by linarith [pow_pos x0 3]
/-- 线性组合得Yc≤nu^2-Ψ+23*l*t^2 -/
private theorem powBd471 {nu r Y Yc Ψ l t k:ℝ} (powBoundOneBound:0 ≤ nu) (tendstoGtAtTop:0 ≤ r) (hr:r ≤ nu+2)
    (hu:nu ≤ 3/2*l*t) (hk:l ≤ k) (addLePow2:10^6 ≤ l) (univPiFinset:4 ≤ t) (hexpAux:Ψ ≤ r^2-Y+4*r^2/k)
    (hY:Yc ≤ Y):Yc ≤ nu^2-Ψ+23*l*t^2 := by
  have analyticAtA:0 < l := by linarith
  have r2:r ≤ 2*l*t := by nlinarith
  have h1:4*r^2/k ≤ 4*r^2/l := div_le_div_of_nonneg_left (by positivity) analyticAtA hk
  have h2:4*r^2/l ≤ 16*l*t^2 := by
    rw [div_le_iff₀ analyticAtA]
    nlinarith [pow_le_pow_left₀ tendstoGtAtTop r2 2]
  have h3:r^2 ≤ nu^2+4*nu+4 := by nlinarith
  have h4:4*nu+4 ≤ 7*l*t^2 := by nlinarith
  linarith
end SrAr5
/-- 由单调性合并积与和的条件 -/
theorem arLeRfl (mean6:CharZeroMonomial) (res18:SrSm) (res19:SrBMemH)
    (mean5:PrNeZero9):SrAr5 := by
  intro _ A d C n a s _ _ _ 𝒮 T c I u uo R B ς e δ hA hs st hR hB hu hn i
  classical
  have ok := hs.ok
  obtain ⟨-, -, -, -, -, -, htLeRk, -⟩ := res19 hs
  have powBd10:(10:ℝ)^6 ≤ sumEv s := (Arithmetic.Reg.xLeSr le_rfl).trans ok.1
  have halAux:57 ≤ Arithmetic.Reg.srA.al := by
    have := hs.exponent
    have := hs.order
    have := hs.accuracy
    nlinarith
  have tendstoGtCoeff:sumEv s^57 ≤ s.lam := ok.powLeLam halAux
  have comapSubtype:s.lam^530 ≤ s.J := ok.lamBd13 Arithmetic.Reg.srA.hBeBound
  have hLogLeT_5:Real.log s.J ≤ sumEv s := ok.2.2.2
  have hC:198*C ≤ sumEv s :=
    (Arithmetic.Reg.xLeSr3 (by linarith only [(inferInstance:Arithmetic.Reg.Bd C).le, (Arithmetic.Reg.srA.m).cast_nonneg (α := ℝ)])).trans ok.1
  have C0:0 ≤ C := hA.nonneg
  have t1:(1:ℝ) ≤ sumEv s := le_trans (by norm_num) powBd10
  have hLamEqPowLePowRight_6:sumEv s^6 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans tendstoGtCoeff
  have hLamEqLeSelfPow_5:sumEv s ≤ s.lam := (le_self_pow₀ t1 (by norm_num)).trans tendstoGtCoeff
  have hLamEqPowLePowRight_5:sumEv s^2 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans hLamEqPowLePowRight_6
  have t11:11*sumEv s ≤ s.lam := by nlinarith only [hLamEqPowLePowRight_5, powBd10, t1]
  have addLePow2:(10:ℝ)^6 ≤ s.lam := powBd10.trans hLamEqLeSelfPow_5
  have analyticAtA:0 < s.lam := by linarith only [addLePow2]
  have l1:(1:ℝ) ≤ s.lam := by linarith only [addLePow2]
  have hLamEqPowLePowRight_2:s.lam^20 ≤ s.J := (pow_le_pow_right₀ l1 (by norm_num)).trans comapSubtype
  have LamAlgebraicNumbersCondition:(1:ℝ) ≤ s.J := (one_le_pow₀ l1).trans hLamEqPowLePowRight_2
  have hLamEqLeSelfPow_4:s.lam ≤ s.J := (le_self_pow₀ l1 (by norm_num)).trans hLamEqPowLePowRight_2
  have hJ2:2*s.lam ≤ s.J := by
    have:2*s.lam ≤ s.lam^20 := by
      calc 2*s.lam ≤ s.lam*s.lam := by gcongr; linarith only [addLePow2]
        _ = s.lam^2 := by ring
        _ ≤ s.lam^20 := pow_le_pow_right₀ l1 (by norm_num)
    exact this.trans hLamEqPowLePowRight_2
  have hPowEqLeSelfPow_30:s.J ≤ s.J^10 := le_self_pow₀ LamAlgebraicNumbersCondition (by norm_num)
  have midFrame:0 ≤ R := MatIsSymmCases.IsRat.rNonneg st.rat
  obtain ⟨w, sm223, hSmRat3, mvPolynomialWittVector_3, hSmRat2, hSmRat⟩ := st.rat.inlBd hA one_pos (R' := R+2) (by linarith only [])
  obtain ⟨R₀, hR₀⟩: ∃ R₀:ℕ, R₀ = ⌊R+2⌋₊ := ⟨_, rfl⟩
  have hSuppMonomial7:BinFm.IntStep w R₀ := hR₀ ▸ SrAr5.suppMonomial28 (by linarith only [midFrame]) hSmRat3
  have hAddEqFloorLe:(R₀:ℝ) ≤ R+2 := hR₀ ▸ Nat.floor_le (by linarith only [midFrame])
  set g := (c.box i).g
  have lab: ∀ t, BinFm.IntStep (g t • w) R₀ := fun t =>
    suppMonomialIff.1 ((stepH3 (g t) (δ := 1)).2 (suppMonomialIff.2 hSuppMonomial7))
  set k := ⌈s.lam⌉₊ with hk
  set m' := ⌈8*s.J^10/k⌉₊ with hm'
  have existsDenCast:s.lam ≤ k := Nat.le_ceil _
  have hku:(k:ℝ) ≤ 2*s.lam := (Nat.ceil_lt_add_one analyticAtA.le).le.trans (by linarith only [l1])
  have mvPA:0 < k := by exact_mod_cast analyticAtA.trans_le existsDenCast
  have injRingHom:8*s.J^10 ≤ (k:ℝ)*m' := by
    have := Nat.le_ceil (8*s.J^10/k)
    rw [div_le_iff₀ (by positivity)] at this
    linarith only [this]
  have hPowEqBy_132:(k:ℝ)*m' ≤ 9*s.J^10 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 8*s.J^10/k by positivity)
    rw [← hm'] at this
    have h1:(k:ℝ)*m' ≤ k*(8*s.J^10/k+1) := by gcongr
    rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_one] at h1
    have:(k:ℝ) ≤ s.J^10 := hku.trans (hJ2.trans hPowEqLeSelfPow_30)
    linarith only [h1, this]
  have m0:0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · rw [h] at injRingHom
      push_cast at injRingHom
      linarith only [injRingHom, pow_pos (by linarith only [LamAlgebraicNumbersCondition]:(0:ℝ) < s.J) 10]
    · exact h
  obtain ⟨v, E, hvAux, natural39, hEq43, hAlgMapMem, hexpAux⟩ := mean6 (K := ℚ) (M := A.M) (k := k) (m' := m') (R := R₀)
    (fun t => g t • w) (r := radius w) mvPA m0 lab (fun t => SrAr5.distHgEq _ _)
  have subMemSubmodule_2:Function.Injective v := fun a b h => by
    by_contra hab
    exact E.pairwise_point_ne hab (by simp [natural39, matZ, h])
  have hMulEqOneLeIffNeZero_2:1 ≤ k*m' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero mvPA.ne' m0.ne')
  set Z := SrAr5.dAux5 E v (k*m') natural39 (fun a => by rw [hEq43]; exact sm223.valStrictBd _) (fun a => (hvAux a).2) hMulEqOneLeIffNeZero_2 with space38
  have oneInfty2:Z.saMvP (atTopElim (0, 1)) := ⟨by simp [atTopElim], fun a => by
    have := (hvAux a).1
    simp [Z, SrAr5.dAux5, BinFm.Data.degNeEval, natural39, matZ, atTopElim]
    omega⟩
  have hMulEqMulLtOfLtOneLeft:2 ≤ s.lam*sumEv s^2 :=
    le_trans (by linarith only [addLePow2]) (le_mul_of_one_le_right analyticAtA.le (one_le_pow₀ t1))
  have hR3:(R₀:ℝ) ≤ 3*s.lam*sumEv s^2 := by linarith only [hAddEqFloorLe, hR, hMulEqMulLtOfLtOneLeft]
  have hH:(Z.H:ℝ) ≤ 9*s.J^10 := by
    show (((k*m':ℕ)):ℝ) ≤ _
    push_cast
    exact hPowEqBy_132
  have hX := SrAr5.mulLePow40 t1 hLamEqPowLePowRight_6 addLePow2 hLamEqPowLePowRight_2 hH (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) hR3
  have hSumNeZero := SrAr5.logLeMul15 (by positivity) hX LamAlgebraicNumbersCondition hLogLeT_5
  have hL:C*((k:ℝ)*R₀)^2*Real.log (2*Z.H*(k*R₀)) ≤ k*s.lam^4 :=
    SrAr5.logLePow37 C0 hC t1 hLamEqPowLePowRight_6 (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) hR3 hSumNeZero
  have hSuppMonomial8:(Z.sumR:ℝ) = k*R₀ := by simp [BinFm.Data.sumR, Z, SrAr5.dAux5, hAlgMapMem]
  obtain ⟨matrixEqQ, mean'⟩ := SrAr5.isRatE hA mvPA Z oneInfty2 (fun a => hAlgMapMem a) (B := B) (L := s.lam^4) (μ := w.mom1)
    (fun a => by show d.D (E.z a) ≤ B; rw [hEq43]; exact (d.actAbsEq _ sm223).trans_le mvPolynomialWittVector_3)
    (fun a => by show (E.z a).mom1 = w.mom1; rw [hEq43]; exact (actIndEq _ _).2) (by linarith only [hSmRat]) hL
  set y := (k:ℝ≥0)⁻¹ • Z.rHBd (atTopElim (0, 1)) with hy
  have hCardLeR:(Z.sumR:ℝ) ≤ s.lam^5 := by
    rw [hSuppMonomial8]
    calc (k:ℝ)*R₀ ≤ (2*s.lam)*(3*s.lam*sumEv s^2) :=
          mul_le_mul hku hR3 (Nat.cast_nonneg _) (by positivity)
      _ = 6*s.lam^2*sumEv s^2 := by ring
      _ ≤ s.lam*s.lam^2*s.lam := by
          gcongr
          linarith only [addLePow2]
      _ = s.lam^4 := by ring
      _ ≤ s.lam^5 := pow_le_pow_right₀ l1 (by norm_num)
  have log157:Real.log (2*Z.H*Z.sumR) ≤ s.lam^5 := by
    rw [hSuppMonomial8]
    exact hSumNeZero.trans (t11.trans (le_self_pow₀ l1 (by norm_num)))
  have hSLeMul_2: ∑ a, d.D (Z.z a) ≤ s.J^4 := by
    have hle: ∀ a, d.D (Z.z a) ≤ B := fun a => by
      show d.D (E.z a) ≤ B; rw [hEq43]; exact (d.actAbsEq _ sm223).trans_le mvPolynomialWittVector_3
    have := Finset.sum_le_card_nsmul Finset.univ (fun a => d.D (Z.z a)) B fun a _ => hle a
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    calc ∑ a, d.D (Z.z a) ≤ k*B := this
      _ ≤ (2*s.lam)*s.J := by
          rcases le_total 0 B with hB0 | hB0
          · exact mul_le_mul hku hB hB0 (by positivity)
          · have h1 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k:(0:ℝ) ≤ k) hB0
            have h2:0 ≤ 2*s.lam*s.J := by positivity
            linarith only [h1, h2]
      _ ≤ s.J*s.J := by gcongr
      _ = s.J^2 := by ring
      _ ≤ s.J^4 := pow_le_pow_right₀ LamAlgebraicNumbersCondition (by norm_num)
  have hSLeUniv := Arithmetic.Reg.iffIffSr.1 (Arithmetic.Reg.sumLeD (C₀ := 10) hA le_rfl 5
    (Arithmetic.Reg.mvP3 (by intro _ _; omega))) s ok Z hCardLeR log157 hSLeMul_2
  have hnPAux := Arithmetic.Reg.iffIffSr.1 (Arithmetic.Reg.powBd30 (C₀ := 10) le_rfl) s ok
  have hSmId5: ∀ a, (v a:ℝ) ≤ s.J^11 := fun a => by
    have:(v a:ℝ) ≤ k*m' := by exact_mod_cast (hvAux a).2
    calc (v a:ℝ) ≤ 9*s.J^10 := this.trans hPowEqBy_132
      _ ≤ s.J*s.J^10 := by gcongr; linarith only [hJ2, addLePow2]
      _ = s.J^11 := by ring
  have hLog123:2*Real.log (s.J^11) ≤ s.tiA 7*instProperSpaceMat 10 s.J :=
    SrAr5.logLePow39 hLamEqLeSelfPow_5 addLePow2 hLamEqPowLePowRight_2 hLogLeT_5 hnPAux
  have hRangeEqOnePt := SrAr5.subDvd8 (C₀ := 10) (J := s.J) subMemSubmodule_2 (fun a => (hvAux a).1) hSmId5 hLog123
    (by unfold Sc.tiA; exact pow_nonneg (inv_nonneg.2 analyticAtA.le) _)
  have good := (st.good.depGt hSLeUniv).depGt hRangeEqOnePt
  have hε:ς+s.tiA 5+(k*k+k)*s.tiA 7 ≤ ς+2*s.tiA 3 := by
    have := SrAr5.powBd385 addLePow2 (Nat.cast_nonneg k) hku
    unfold Sc.tiA
    linarith only [this]
  set Q:sm12 10 s.J → Prop := fun p => ((∀ a b, a ≠ b → ¬ ((p.1:ℕ):ℤ) ∣ (v a:ℤ)-v b) ∧
    ∀ a, ¬ ((p.1:ℕ):ℤ) ∣ (v a:ℤ)) ∧ HermiteH (T.low p) c I δ (uo p) with hQ
  set name3: ∀ p, (𝒮 p).W.M.F := fun p => if Q p then
    (k:ℝ≥0)⁻¹ • hZImpl (p.1:ℕ) (fun a => (v a:ℤ)) (fun a => g (v a) • uo p) 0 else 0 with mean8
  obtain ⟨Ψ, hΨ⟩: ∃ Ψ:ℝ, Ψ = 𝔼 t:Fin (k*m'),
      dist (g ((t:ℕ)+1) • w) ((k:ℝ≥0)⁻¹ • E.saturatedFil.fiber ((((t:ℕ)+1:ℕ):ℚ), 1))^2 := ⟨_, rfl⟩
  have hRingIntegers:Ψ ≤ radius w^2-radius ((k:ℝ≥0)⁻¹ • E.saturatedFil.fiber (0, 1))^2+4*radius w^2/k := by
    rw [hΨ]; exact hexpAux
  have hm1:k*m' = (k*m'-1)+1 := by omega
  have hBy148:s.tiA 5 ≤ 1/2 := by
    unfold Sc.tiA
    rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    linarith only [le_self_pow₀ l1 (show 5 ≠ 0 by norm_num), addLePow2]
  have hUnfold16:0 ≤ s.tiA 5 := by unfold Sc.tiA; exact pow_nonneg (inv_nonneg.2 analyticAtA.le) _
  have det3:((k:ℝ≥0)⁻¹:ℝ) ≤ 1 := by
    push_cast
    exact inv_le_one_of_one_le₀ (by exact_mod_cast mvPA)
  have k1A:(1:ℝ) ≤ k := by exact_mod_cast mvPA
  have prodGt2: ∀ p:sm12 10 s.J, ((dist (A.reduceFil p.1 u) ((𝒮 p).evalEqZero2 (uo p)) ≤ e ∧ HermiteH (T.low p) c I δ (uo p)) ∧
      (∀ E':BinFm.Data (A.res p.1).M k, Z.ResH p.1 E' → ∀ x:ℤ × ℤ, E'.saMvP (x.1, x.2) →
        dist (A.reduceFil p.1 (Z.rHBd (atTopElim x))) (E'.rHBd (x.1, x.2)) ≤ s.tiA 5)) ∧
      ((∀ a b, a ≠ b → ¬ ((p.1:ℕ):ℤ) ∣ (v a:ℤ)-v b) ∧ ∀ a, ¬ ((p.1:ℕ):ℤ) ∣ (v a:ℤ)) →
      Q p ∧ dist (A.reduceFil p.1 y.negShift) ((𝒮 p).evalEqZero2 (name3 p)) ≤ e+5 ∧
        dist (g p.1 • uo p) (uo p) ≤ 3 * √Ψ+2*e+5 := by
    rintro p ⟨⟨⟨hd, hab⟩, hf⟩, hnd⟩
    have hq:Q p := ⟨hnd, hab⟩
    set P := p.1 with hP
    have hc:Function.Injective fun a => ((v a:ℤ):AlgebraicClosure (ZMod P)) :=
      SrAr5.injGt11 (P:ℕ) hnd.1
    have h0: ∀ a, ((v a:ℤ):AlgebraicClosure (ZMod P)) ≠ 0 := fun a h =>
      hnd.2 a ((CharP.intCast_eq_zero_iff _ (P:ℕ) _).1 h)
    set E' := SrAr5.rangeBd (M := (A.res P).M) v hc (fun a => A.reduceFil P (E.z a)) E.R
      (fun a => AGG.suppRes _ (E.int a)) with hEImpl
    have hred:Z.ResH P E' := ⟨fun _ => rfl, fun _ => rfl, rfl⟩
    have isUnitA:dist (A.reduceFil P w) ((𝒮 p).evalEqZero2 (uo p)) ≤ 2+e :=
      (dist_triangle _ (A.reduceFil P u) _).trans (add_le_add ((distBd3 P w u).trans (by linarith only [hSmRat2])) hd)
    have e0:0 ≤ e := dist_nonneg.trans hd
    refine ⟨hq, ?_, ?_⟩
    · have e1:dist (A.reduceFil P y.negShift) (A.reduceFil P y) ≤ 2 := by
        refine (distBd3 P _ _).trans ?_
        rw [show y.negShift = y.shift (-y.mom1) from rfl, L2F.dist14 (subEqOne A), abs_neg, mean']
        linarith only [hSmRat]
      have hAlgClosId2:E'.saMvP (((0:ℤ):AlgebraicClosure (ZMod P)), ((1:ℤ):AlgebraicClosure (ZMod P))) :=
        SrAr5.rangeBd26 _ _ _ _ _ fun a => by simpa using h0 a
      have f1 := hf E' hred (0, 1) hAlgClosId2
      have f2 := SrAr5.distBd180 (𝒮 p) hc (fun a => A.reduceFil P (E.z a)) E.R
        (fun a => AGG.suppRes _ (E.int a)) h0 (fun a => g (v a) • uo p)
      have f3A: ∑ a, dist (A.reduceFil P (E.z a)) ((𝒮 p).evalEqZero2 (g (v a) • uo p)) ≤ k*(2+e) := by
        have := Finset.sum_le_card_nsmul Finset.univ
          (fun a => dist (A.reduceFil P (E.z a)) ((𝒮 p).evalEqZero2 (g (v a) • uo p))) (2+e) fun a _ => by
          rw [hEq43, res7, DenseD.appTopEq, dist_smul]
          exact isUnitA
        rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have e2:dist (A.reduceFil P y) ((𝒮 p).evalEqZero2 (name3 p)) ≤ s.tiA 5+(2+e) := by
        simp only [mean8, hq, ↓reduceIte]
        rw [DenseD.isoEqEq, hy, AGG.resE, RMA.distE]
        have := (dist_triangle _ _ _).trans (add_le_add f1 (f2.trans f3A))
        rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by linarith only [k1A])]
        linarith only [this, mul_nonneg (sub_nonneg.2 k1A) hUnfold16]
      linarith only [dist_triangle (A.reduceFil P y.negShift) (A.reduceFil P y) ((𝒮 p).evalEqZero2 (name3 p)), e1, e2, hBy148]
    · have h8Aux:8*k ≤ (P:ℕ) := by
        have:(8*k:ℝ) ≤ (P:ℕ) := by
          calc (8*k:ℝ) ≤ 8*s.J := by linarith only [hku, hJ2]
            _ ≤ s.J*s.J := by gcongr; linarith only [hJ2, addLePow2]
            _ = s.J^2 := by ring
            _ ≤ s.J^10 := pow_le_pow_right₀ LamAlgebraicNumbersCondition (by norm_num)
            _ ≤ _ := p.2.1
        exact_mod_cast this
      have h4:4*(P:ℕ) ≤ (k*m'-1)+1 := by
        rw [← hm1]
        have:(4*(P:ℕ):ℝ) ≤ k*m' := by linarith only [p.2.2, injRingHom]
        exact_mod_cast this
      have hξ: ∀ x:ℕ, (∀ a, (x:AlgClosZMod P) ≠ ((v a:ℕ):AlgClosZMod P)) →
          dist (A.reduceFil P ((k:ℝ≥0)⁻¹ • E.saturatedFil.fiber ((x:ℚ), 1))) ((k:ℝ≥0)⁻¹ • E'.saturatedFil.fiber ((x:AlgClosZMod P), 1)) ≤
            s.tiA 5 := fun x hx => by
        have hMean:E.saMvP ((x:ℚ), 1) := ⟨by simp, fun a h => hx a (by
          rw [BinFm.Data.degNeEval, natural39] at h
          simp [matZ] at h
          have:x = v a := by exact_mod_cast (sub_eq_zero.1 (by linarith only [h]:(x:ℚ)-v a = 0))
          rw [this])⟩
        have hAlgClosId3:E'.saMvP ((((x:ℤ)):AlgebraicClosure (ZMod P)), ((1:ℤ):AlgebraicClosure (ZMod P))) :=
          SrAr5.rangeBd26 _ _ _ _ _ fun a h => hx a (by
            push_cast at h
            exact sub_eq_zero.1 h)
        have f := hf E' hred ((x:ℤ), 1) hAlgClosId3
        have hMean_2 := hAlgClosId3
        rw [Int.cast_natCast, Int.cast_one] at hMean_2
        simp only [atTopElim, Int.cast_natCast, Int.cast_one] at f
        rw [E.stepVarEq hMean, E'.stepVarEq hMean_2, AGG.resE, RMA.distE]
        exact (mul_le_of_le_one_left dist_nonneg det3).trans f
      have mv := MatIsSymmCases.distBd56 P (m := k*m'-1) h8Aux h4 (g := g) (c.box i).g_add w
        (fun x:ℚ => (k:ℝ≥0)⁻¹ • E.saturatedFil.fiber (x, 1)) (fun x => (k:ℝ≥0)⁻¹ • E'.saturatedFil.fiber (x, 1))
        (fun a => ((v a:ℕ):AlgClosZMod P)) hξ
      have hMeanEq := SrAr5.meanEq hm1.symm
        (fun t:ℕ => dist (g (t+1) • w) ((k:ℝ≥0)⁻¹ • E.saturatedFil.fiber (((t+1:ℕ):ℚ), 1))^2)
      have hCardEqBy_5:dist (g P • A.reduceFil P w) (A.reduceFil P w) ≤ 3 * √Ψ+2*s.tiA 5 := by
        rw [hΨ, ← hMeanEq]
        exact mv
      rw [← DenseD.dist8 (𝒮 p), DenseD.appTopEq]
      have t1:dist (g P • (𝒮 p).evalEqZero2 (uo p)) (g P • A.reduceFil P w) ≤ 2+e := by
        rw [dist_smul, dist_comm]
        exact isUnitA
      linarith only [dist_triangle4 (g P • (𝒮 p).evalEqZero2 (uo p)) (g P • A.reduceFil P w) (A.reduceFil P w) ((𝒮 p).evalEqZero2 (uo p)),
        dist_comm (A.reduceFil P w) ((𝒮 p).evalEqZero2 (uo p)), t1, hCardEqBy_5, isUnitA, hBy148]
  set I' := insert (c.name n) I with hI'
  have sub:I ⊆ I' := Finset.subset_insert _ _
  have: ∀ j, NeZero (size n s j) := fun j => ⟨by simp [size, Sc.logLeRk2]⟩
  have hSz4: ∀ j < n, ((size n s (j+1):ℕ):ℝ)*s.J^45 ≤ (size n s j:ℕ) := fun j hj => by
    have e:3*n+51-j = (3*n+51-(j+1))+1 := by omega
    simp only [size]
    rw [e]
    have := htLeRk (3*n+51-(j+1))
    have:(0:ℝ) ≤ (s.logLeRk2 n 10 (3*n+51-(j+1)):ℝ)*s.J^45 := by positivity
    linarith
  have hq2Aux: ∀ j, 2 ≤ size n s j := fun j => by simp [size, Sc.logLeRk2]
  have hmem: ∀ j ≤ n, c.name j ∈ I' := fun j hj => by
    rcases hj.lt_or_eq with hj | rfl
    · exact Finset.mem_insert_of_mem (st.mem j hj)
    · exact Finset.mem_insert_self _ _
  have h3:3 ≤ k := by exact_mod_cast (show (3:ℝ) ≤ k by linarith only [existsDenCast, addLePow2])
  have hlk:(s.lamE:ℝ) ≤ k := by rw [Sc.lamE, Real.coe_toNNReal _ analyticAtA.le]; exact existsDenCast
  have hPowEqPowLePowRight_62: ∀ a, (v a:ℝ) ≤ s.J^40 := fun a => (hSmId5 a).trans (pow_le_pow_right₀ LamAlgebraicNumbersCondition (by norm_num))
  have hAb: ∀ p, Q p → StabFix (smSz I') (name3 p) ∧ HermiteH (T.low p) c I' (δ+2) (name3 p) := fun p hq => by
    simp only [mean8, hq, ↓reduceIte]
    have num := res18 hs p
    have hinj:Function.Injective fun a => ((v a:ℕ):ZMod (p.1:ℕ)) := fun a b h =>
      SrAr5.injGt11 (K := ZMod (p.1:ℕ)) (p.1:ℕ) hq.1.1 (by simpa using h)
    exact mean5 (T.low p) c i v num.1 num.2.1 hSz4 hq2Aux le_rfl hmem
      ((st.fix p).mono (UnionSdiff.smSz2 sub))
      (fun E hE hind => hq.2 E hE (hind.mono (fun _ _ h => h) (UnionSdiff.smSz2 sub))) h3 hlk hPowEqPowLePowRight_62 hinj
  have hnorm:radius y.negShift^2 ≤ radius u^2-Ψ+23*s.lam*sumEv s^2 := by
    have hy0:radius y.negShift^2 ≤ radius y^2 := by
      rw [L2F.pow3 (subEqOne A)]
      linarith only [sq_nonneg y.mom1]
    have hLtOfLtOfLe7:atTopElim (0, 1) = ((0:ℚ), (1:ℚ)) := by simp [atTopElim]
    have isAlgAux148:y = (k:ℝ≥0)⁻¹ • E.saturatedFil.fiber (0, 1) := by
      rw [hy, hLtOfLtOfLe7, E.stepVarEq (hLtOfLtOfLe7 ▸ oneInfty2)]
      rfl
    have hr:radius w ≤ radius u+2 := by
      unfold radius
      linarith only [dist_triangle w u 0, hSmRat2]
    rw [← isAlgAux148] at hRingIntegers
    exact SrAr5.powBd471 (valNN u) (valNN w) hr hu existsDenCast addLePow2 (by linarith only [powBd10]) hRingIntegers hy0
  refine ⟨Ψ, y.negShift, name3, ⟨matrixEqQ.mono (by linarith only [hAddEqFloorLe]) le_rfl, fun j hj => Finset.mem_insert_of_mem (st.mem j hj),
    fun p => ?_, good.mono hε fun p hp => ⟨(prodGt2 p hp).2.1, (hAb p (prodGt2 p hp).1).2⟩⟩, hnorm,
    good.mono hε fun p hp => (prodGt2 p hp).2.2⟩
  by_cases hq:Q p
  · exact (hAb p hq).1
  · simp only [mean8, hq, ↓reduceIte]
    exact fun h _ => valEqZero4 h
end Arithmetic.E.DnsEstimates
end
end

/- P.M71915 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo RMA APF.ResGeo.ShareSmul
namespace SrAr8
section Word
variable [Arithmetic.Reg.srA] {A:AGG} {d:ArakDeg A} {C:ℝ} {n C₀:ℕ}
/-- 由单调性证使C'与36*c+183相等 -/
theorem matNeAbs (hA:NumMap d C) (h₀:10 ≤ C₀) (c:ℕ) [Arithmetic.Reg.Bd (C:ℝ)]
    (hAddLeAr:36*c+183 ≤ Arithmetic.Reg.srA.be): ∃ C':ℕ, C' = 36*c+183 ∧ (∀ᶠ s:Sc in Arithmetic.Reg.subIff2,
    ∀ (𝒮:Arithmetic.Reg.FamA A n C₀ s) {q q':ℕ} (B:Box q q') (z:A.M.F) (R D:ℝ) (valueNonpos: ∀ p, (𝒮 p).W.M.F)
    (θ:ℝ≥0), 2 ≤ q → 2 ≤ q' → Real.log q+Real.log q' ≤ (Arithmetic.Reg.sumEv s)^2 → IsRat d z R D →
    R ≤ s.lam^c → D ≤ s.J → (∀ p, StabFix (pairV B.X B.Y) (valueNonpos p)) → (θ:ℝ) ≤ 2*s.lam →
    ∃ w, IsRat d w (3*R+3*s.lam*(Arithmetic.Reg.sumEv s)^2) (3*D+s.lam^C') ∧ EvalGtNcard (s.tiA c) fun p =>
      dist (B.g 6 • A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj B.smZMod5 (ctbleAlgNums θ B (valueNonpos p)))) ≤
          3*dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p))+20 ∧
        radius (polyIff (ctbleAlgNums θ B (valueNonpos p))) ≤ 3*dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p))+20) := by
  obtain ⟨C₁, hAr2, pre⟩ := Arithmetic.Reg.exSubIffIsRat hA h₀ (c+3) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArBd, proj⟩ := Arithmetic.Reg.bLeIsRat (n := n) hA h₀ (c+3) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  set m := C₁+C₂
  refine ⟨m+1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    Arithmetic.Reg.isRelBind (n := n) hA h₀ (c+3) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.smBd4 h₀,
    Arithmetic.Reg.cLeLam 18 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.evalE9 1 2 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.evalEqDep 1 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.lamBd 3 m (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cBd 2 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.lamBd4 5 0 c (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.antitoneBd]
    with s pre proj isRelBind idealLeOne hl tendstoGtCoeff ht hm hJA small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D valueNonpos θ hq hq' partEnt hz hR hD fix hθ
  clear hAddLeAr hAr2 hArBd
  have h1:1 ≤ s.lam := by linarith
  have rkEqSm: ∀ {a b:ℕ}, a ≤ b → s.lam^a ≤ s.lam^b := pow_le_pow_right₀ h1
  have hOneBd28:s.tiA (c+3) ≤ 1 := by simpa [Sc.tiA] using anti (Nat.zero_le (c+3))
  have real90:5*s.tiA (c+3) ≤ s.tiA c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c+0+1 ≤ c+3 by omega)]
  have step: ∀ a, 18*s.lam^a ≤ s.lam^(a+1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm:s.lam^C₁ ≤ s.lam^m ∧ s.lam^C₂ ≤ s.lam^m ∧ 0 ≤ s.lam^m :=
    ⟨rkEqSm (by omega), rkEqSm (by omega), by positivity⟩
  have low:18 ≤ s.lam*(Arithmetic.Reg.sumEv s)^2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range:3*R+3*s.lam*(Arithmetic.Reg.sumEv s)^2 ≤ s.lam^(c+3) := by
    nlinarith [step c, step (c+2), rkEqSm (show c+1 ≤ c+2 by omega), rkEqSm (show 2 ≤ c+2 by omega),
      mul_le_mul_of_nonneg_left tendstoGtCoeff (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height:3*D+3*s.lam^m ≤ 2*s.J^2 := by nlinarith
  rw [← Lift.logE7 B hq hq'] at partEnt
  obtain ⟨v, hPreAr2, -, hPreAr⟩ := pre (fun i => B.g (toNNRealSubm i) • z) R D B.I θ (fun _ => hz.g hA _)
    (hR.trans (rkEqSm (by omega))) hD partEnt hθ
  obtain ⟨u, hProjSz, -, hProjSz2⟩ := proj 𝒮 (smSz B.I) v _ _ (fun p => (APF.RMA.box (hZImpl p.1 (fun i => (toNNRealSubm i:ℤ))
    (fun i => B.g (toNNRealSubm i) • valueNonpos p) 6) (θ • negFil (𝒮 p).W B.I))) (smSz4 _).1 hPreAr2 (by linarith) (by linarith)
  have hLoc3:Loc B.smZMod5 := Loc.locA ⟨_, dependsCoord q B.natural3⟩ _
  obtain ⟨w, sm67, -, hBoxRat⟩ := proj 𝒮 B.smZMod5 u _ _ (fun p => ctbleAlgNums θ B (valueNonpos p)) hLoc3 hProjSz (by linarith) (by linarith)
  have hAr3 := isRelBind 𝒮 u _ _ (fun p => ctbleAlgNums θ B (valueNonpos p)) hProjSz (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (sm67.g hA _).mono (by linarith) (by linarith [step m]),
    (((hPreAr.depGt hProjSz2).depGt hBoxRat).depGt hAr3).mono (by linarith [pos (c+3)]) ?_⟩
  rintro p ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  have h₁ := h₁ fun i => (𝒮 p).evalEqZero2 (B.g (toNNRealSubm i) • valueNonpos p)
  rw [← Lift.labelMonoGt B hq hq' (idealLeOne p) _ (fix p), DenseD.coneMatEq, DenseD.isoEqEq, DenseD.smId10,
    DenseD.appIncGt _ (injGtCl (idealLeOne p))] at h₂
  have lab: ∀ g:MixRen, dist (A.reduceFil p.1 (g • z)) ((𝒮 p).evalEqZero2 (g • valueNonpos p)) = dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) :=
    fun g => by rw [res7, DenseD.appTopEq, dist_smul]
  simp only [lab, Fin.sum_univ_three] at h₁
  have h₂ := h₂.trans (add_le_add_left h₁ _)
  rw [res7, smul_inv_smul]
  exact ⟨by linarith, by linarith [pos (c+3)]⟩
end Word
section Prime
variable {p:ℕ} [Fact p.Prime] [NeZero p] {s:Sc} {n:ℕ}
omit [Fact p.Prime] in
/-- 逐点，将复合写作isHomMap值 -/
theorem polyE20 {m:ℕ} (h:m ≤ n) (E₁ E₂:MSS → ZMod (p^n)) (c:ℤ) :
    lowDigits p m ∘ isHomMap E₁ E₂ c = isHomMap (lowDigits p m ∘ E₁) (lowDigits p m ∘ E₂) c := by
  have hr: ∀ x:ZMod (p^n), lowDigits p m x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m)) x := fun x => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, lowDigits]
  funext ω
  simp only [Function.comp, isHomMap, hr, map_add, map_mul, map_intCast]
/-- 比较eventProb第1个输入 -/
theorem locEqSm2 {m:ℕ} [NeZero m] {E:MSS → ZMod m} {V:MSS → ℤ} (hE:Loc E) (hV:Loc V) (g:MixRen) :
    eventProb (fun ω => moveVar g E ω ≠ sm2 m (moveVar g V) ω) = eventProb (fun ω => E ω ≠ sm2 m V ω) :=
  locE2 g (AbsLeEqCard.locGt hE hV fun e v => e ≠ (v:ZMod m))
/-- 选取a控制距离 -/
theorem distLeLam5 (padicNormA:PrNeZero25) {sm29:ResGG p} {lam η:ℝ} (S:DenseD sm29 n lam η) {m:ℕ}
    [NeZero m] {X:MSS → ZMod m} (hX:LocU X) {i:ℕ} (hi:i ≤ n) {x:PPF S.W i} (hx:Eqv x)
    {E₀:MSS → ZMod (p^n)} (h₀:FilterPrimesPrimes s E₀ (lieLeNorm X)) (r:sm29.M.F) (e:ℝ): ∃ a:S.W.M.F, StabFix X a ∧
      ((∀ E, FilterPrimesPrimes s E (lieLeNorm X) → dist r (S.evalEqZero2 (x.up n E)) ≤ e) → dist r (S.evalEqZero2 a) ≤ e) := by
  have ex:Eqv fun F:MSS → ZMod (p^n) => x (lowDigits p i ∘ F) := hx.comp (polyMod hi)
  refine ⟨stabProj X (x.up n E₀), smMat11 _ _, fun H => padicNormA S hX.1 h₀.1.1 (ex.evalEqU h₀.1) fun g hg => ?_⟩
  rw [ex g E₀ h₀.1]
  exact H _ (locA7 h₀ hX.1 (shareA X) hg)
variable {W:ResGG p} [W.IsDense] {q q':ℕ} [NeZero q] [NeZero q']
omit [W.IsDense] in
/-- 由单调性验证StabFix -/
theorem smMat98 {j:ℕ} {y:PPF W (j+1)} {y':PPF W j} (hy:Eqv y) (hy':Eqv y')
    {E E₂:MSS → ZMod (p^(j+1))} (hE:LocU (pairV E E₂)) (v:Fin 3) :
    StabFix (pairV E E₂) (APF.RMA.box (y (isHomMap E E₂ ((toNNRealSubm v:ℤ)-6))) (y'.up (j+1) E₂)) :=
  smMatGt ((hy.evalEqU (shiftMod hE _).computableGt).mono fun ω ω' h => by
      simp only [isHomMap, Prod.mk.injEq] at h ⊢
      rw [h.1, h.2])
    (((hy'.comp (polyMod (Nat.le_succ j))).evalEqU hE.snd).mono (ENNIsDns.smInj2 _ _))
/-- 逐点，将数乘写作eqv7值 -/
theorem eqvId (hp:7 ≤ p) {j:ℕ} (θ:ℝ≥0) {y:PPF W (j+1)} {y':PPF W j} (hy:Eqv y) (hy':Eqv y')
    {E E₂:MSS → ZMod (p^(j+1))} (hE:LocU (pairV E E₂)) (g:MixRen) :
    g • eqv7 θ y y' E E₂ = eqv7 θ y y' (moveVar g E) (moveVar g E₂) := by
  rw [eqv7, eqv7, smLocGt hp hE.1 (smMat98 hy hy' hE) θ g]
  congr 1
  funext v
  rw [isoWithEq, hy g _ (shiftMod hE _).computableGt, (hy'.comp (polyMod (Nat.le_succ j))) g _ hE.snd]
  rfl
/-- 逐点证使moveVar与B.smZMod5相等 -/
theorem genEqEval (uXYAux:SmIndep2) (B:Box q q') (hs:PairComm s (p^n) q q') (hp:7 ≤ p) {j:ℕ}
    (hj:j < n) {θ:ℝ≥0} {y:PPF W (j+1)} {y':PPF W j} (hy:Eqv y) (hy':Eqv y') {a a':W.M.F} {e:ℝ}
    (ha: ∀ E, FilterPrimesPrimes s E (lieLeNorm B.X) → dist a (y.up n E) ≤ 2*e) (ha': ∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist a' (y'.up n E) ≤ 2*e)
    (hfaAux:StabFix B.X a) (hfa':StabFix B.Y a') {E:MSS → ZMod (p^n)} (hE:LocU E)
    (hEX:eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm B.smZMod5) ω) ≤ s.J⁻¹^4/2) :
    ∃ (g:MixRen) (E₂:MSS → ZMod (p^n)), moveVar g B.smZMod5 = B.smZMod5 ∧ LocU (pairV (moveVar g E) E₂) ∧
      Indep B.Y (pairV (moveVar g E) B.smZMod5) ∧ Indep E₂ (pairV (moveVar g E) B.smZMod5) ∧
      dist (ctbleAlgNums θ B (APF.RMA.box a a')) (eqv7 θ y y' (lowDigits p (j+1) ∘ moveVar g E) (lowDigits p (j+1) ∘ E₂)) ≤ 12*e := by
  have hSuppEqLeNsmul := hs.smZMod18 B 6
  obtain ⟨g, hg, hi₁⟩ := uXYAux (T := smZMod4 B 6) (Z := B.Y) (E := E) hSuppEqLeNsmul.pEqZero hE.1
  obtain ⟨H, hH, hAevalEqZero_4⟩ := hs.subMemQ B.Y hSuppEqLeNsmul.snd
  obtain ⟨g₂, hg₂, hi₂⟩ := uXYAux (T := B.Y) (Z := pairV (moveVar g E) (smZMod4 B 6)) (E := H) hi₁.symm hH.1
  set E₁ := moveVar g E
  set E₂ := moveVar g₂ H
  have hIndep5:Indep E₂ (pairV E₁ (smZMod4 B 6)) := ENNIsDns.indep3 hi₂ (ENNIsDns.smInj _ _)
  have hUXY_2:LocU (pairV E₁ E₂) :=
    indepIff.2 ⟨hE.locA g, hH.locA g₂, (ENNIsDns.indep2 hIndep5 (ENNIsDns.smInj _ _)).symm⟩
  have locA4 := hs.locA22 B
  have hLoc3:Loc (lieLeNorm (smZMod4 B 6)) := hSuppEqLeNsmul.computableGt.1.rootConjecture (shareA _)
  have h₁:eventProb (fun ω => E₁ ω ≠ sm2 _ (lieLeNorm (smZMod4 B 6)) ω) ≤ s.J⁻¹^4/2 := by
    have := locEqSm2 hE.1 hLoc3 g
    rw [show moveVar g (lieLeNorm (smZMod4 B 6)) = lieLeNorm (moveVar g (smZMod4 B 6)) from rfl, show moveVar g (smZMod4 B 6) = smZMod4 B 6 from hg] at this
    exact this.trans_le hEX
  have h₂:eventProb (fun ω => E₂ ω ≠ sm2 _ (lieLeNorm B.Y) ω) ≤ 2*s.J⁻¹^5 := by
    have := locEqSm2 hH.1 locA4 g₂
    rw [show moveVar g₂ (lieLeNorm B.Y) = lieLeNorm (moveVar g₂ B.Y) from rfl, hg₂] at this
    exact this.trans_le hAevalEqZero_4
  have share := hs.share
  have j0A:0 ≤ s.J⁻¹^5 := hs.powNonneg
  have hLamSm:FilterPrimesPrimes s E₂ (lieLeNorm B.Y) := ⟨hH.locA g₂, h₂.trans (by linarith)⟩
  have hjn:j+1 ≤ n := hj
  have eyA:Eqv fun F:MSS → ZMod (p^n) => y (lowDigits p (j+1) ∘ F) := hy.comp (polyMod hjn)
  have label: ∀ v:Fin 3, dist (B.g (toNNRealSubm v) • (APF.RMA.box a a'))
      (APF.RMA.box (y (isHomMap (lowDigits p (j+1) ∘ E₁) (lowDigits p (j+1) ∘ E₂) ((toNNRealSubm v:ℤ)-6))) (y'.up (j+1) (lowDigits p (j+1) ∘ E₂))) ≤
        4*e := fun v => by
    set F := isHomMap E₁ E₂ ((toNNRealSubm v:ℤ)-6)
    have hF:FilterPrimesPrimes s F (lieLeNorm (smZMod4 B (toNNRealSubm v))) := by
      refine ⟨(shiftMod hUXY_2 _).computableGt, ?_⟩
      refine (ENNIsDns.addBd5 (ENNIsDns.addBd10 (ENNIsDns.addBd10 h₁ h₂) (hs.smLePow B le_rfl))
        (hs.smLePow B (revertNeZeroLe v)) fun ω e₁ e₂ => ?_).trans (by linarith)
      simp only [not_or, not_not, sm2] at e₁ e₂ ⊢
      simp only [F, isHomMap, e₁.1.1, e₁.1.2, e₁.2, e₂]
      push_cast
      ring
    have back := ha _ (hs.smZLoc B hF)
    have hu:LocU (moveVar (B.g (toNNRealSubm v))⁻¹ F) := hF.1.locA _
    rw [← dist_smul (B.g (toNNRealSubm v)), eyA _ _ hu, zId7] at back
    rw [isoWithEq, hfa' _ (B.mvPolynomialInl_2 _), ← polyE20 hjn]
    have up':y'.up (j+1) (lowDigits p (j+1) ∘ E₂) = y'.up n E₂ := by
      simp only [PPF.up]
      congr 1
      funext ω
      exact poly5 (Nat.le_succ j) hjn _
    rw [up']
    exact (distBd _ _ _ _).trans (by linarith [ha' E₂ hLamSm])
  have hSmEqIndep:LocU (pairV (lowDigits p (j+1) ∘ E₁) (lowDigits p (j+1) ∘ E₂)) := PrP3.polyE8 hjn hjn hUXY_2
  have algMap40: ∀ v:Fin 3, StabFix (pairV B.X B.Y) (B.g (toNNRealSubm v) • (APF.RMA.box a a')) := fun v =>
    smulMono B (smMatGt (hfaAux.mono (ENNIsDns.smInj _ _)) (hfa'.mono (ENNIsDns.smInj2 _ _))) _
  refine ⟨g, E₂, hg, hUXY_2, hi₁.symm, hIndep5, ?_⟩
  have evalBd := distBd42 hp (B.valE2 hs.two hs.vId2).1 hSmEqIndep.1 algMap40 (smMat98 hy hy' hSmEqIndep) θ
  simp only [Fin.sum_univ_three] at evalBd
  exact evalBd.trans (by linarith [label 0, label 1, label 2])
end Prime
end SrAr8
open SrAr8
set_option maxRecDepth 4096 in
/-- 由单调性合并和与积的条件 -/
theorem accAdm (_res18:SrSm) (res19:SrBMemH) (res21:SmIndep2)
    (uXY2:PrNeZero25):SrAr8 := by
  intro K A d C n acc s hn h10Aux hC 𝒮 k j B θ v v' R D ς e y y₄ y' hA adm hk hk' hj hθ hvAux hv' hR hD he heqv hCutEqMin
    hX hY
  obtain ⟨C₁, rfl, box⟩ := Arithmetic.Reg.isRatBd (C₀ := 10) hA le_rfl 2 (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, rfl, aMemSubmodule⟩ := matNeAbs (n := n) (C₀ := 10) hA le_rfl 2 (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  obtain ⟨box, aMemSubmodule, sizes, idealLeOne, hl, ht, hJA, small, -, -, pos, anti⟩ := Arithmetic.Reg.iffIffSr.1
    (box.and <| aMemSubmodule.and <| (Arithmetic.Reg.kLtPow n le_rfl).and <| (Arithmetic.Reg.smBd4 le_rfl).and <|
      (Arithmetic.Reg.cLeLam 3 (Arithmetic.Reg.xLeSr (by norm_num))).and <|
      (Arithmetic.Reg.evalEqDep 1 (Arithmetic.Reg.xLeSr (by norm_num))).and <|
      (Arithmetic.Reg.lamBd 3 8 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))).and <|
      (Arithmetic.Reg.lamBd4 2 0 1 (Arithmetic.Reg.xLeSr (by norm_num))).and Arithmetic.Reg.antitoneBd) s adm.ok
  obtain ⟨-, -, -, -, -, -, mvPolynomialLePow_2, diffExp⟩ := res19 adm
  have hjn:j+1 ≤ n := hj
  have h1:1 ≤ s.lam := by linarith
  have hJ1:1 ≤ s.J := by nlinarith [one_le_pow₀ (n := 8) h1]
  have sz: ∀ p:sm12 10 s.J, PairComm s (((p.1:ℕ))^n) (s.logLeRk2 n 10 k) (s.logLeRk2 n 10 1) := fun p => sizes p 1 k le_rfl (by omega)
  have two := Sc.leLeftLamLe s n 10 k
  have vId2 := Sc.leLeftLamLe s n 10 1
  have uXY := B.valE2 two vId2
  have hat: ∀ p:sm12 10 s.J, 2*s.J⁻¹^5 ≤ s.J⁻¹^4/2 := fun p => by
    linarith [(sz p).share, (sz p).powNonneg]
  have mono:Monotone fun i => (s.logLeRk2 n 10 i:ℝ) := monotone_nat_of_le_succ fun i => by
    have := mvPolynomialLePow_2 i
    have:(1:ℝ) ≤ s.J^45 := one_le_pow₀ hJ1
    nlinarith [(s.logLeRk2 n 10 i).cast_nonneg (α := ℝ)]
  have hLogNonneg:0 ≤ Real.log (size n s 0) := Real.log_nonneg (by exact_mod_cast (Sc.leLeftLamLe s n 10 _).trans' one_le_two)
  have existsNeZeroInjective:Real.log (s.logLeRk2 n 10 k)+Real.log (s.logLeRk2 n 10 1) ≤ Arithmetic.Reg.sumEv s^2 := by
    have l₁ := Real.log_le_log (by show (0:ℝ) < s.logLeRk2 n 10 k; exact_mod_cast (show 0 < s.logLeRk2 n 10 k by omega)) (mono (show k ≤ 3*n+51-0 by omega))
    have l₂ := Real.log_le_log (by show (0:ℝ) < s.logLeRk2 n 10 1; exact_mod_cast (show 0 < s.logLeRk2 n 10 1 by omega)) (mono (show 1 ≤ 3*n+51-0 by omega))
    have:(1:ℝ) ≤ n := by exact_mod_cast adm.order
    nlinarith
  have cenA: ∀ p:sm12 10 s.J, ∃ a:(𝒮 p).W.M.F, StabFix B.X a ∧ ((∀ E, FilterPrimesPrimes s E (lieLeNorm B.X) →
      dist (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 ((y p).up n E)) ≤ e) → dist (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 a) ≤ e) := fun p => by
    obtain ⟨E₀, dist12, hpr⟩ := (sz p).mulEqCard B.X uXY.computableGt
    exact distLeLam5 uXY2 (𝒮 p) uXY.computableGt hjn (heqv p).1 ⟨dist12, hpr.trans (by linarith [(sz p).share, (sz p).powNonneg])⟩ _ e
  have hCE2: ∀ p:sm12 10 s.J, ∃ a:(𝒮 p).W.M.F, StabFix B.Y a ∧ ((∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) →
      dist (A.reduceFil p.1 v') ((𝒮 p).evalEqZero2 ((y' p).up n E)) ≤ e) → dist (A.reduceFil p.1 v') ((𝒮 p).evalEqZero2 a) ≤ e) := fun p => by
    obtain ⟨E₀, dist12, hpr⟩ := (sz p).subMemQ B.Y uXY.snd
    exact distLeLam5 uXY2 (𝒮 p) uXY.snd hj.le (heqv p).2 ⟨dist12, hpr.trans (by linarith [(sz p).share, (sz p).powNonneg])⟩ _ e
  choose a fa sumLeMul using cenA
  choose a' fa' na' using hCE2
  have sr8: ∀ p, StabFix (pairV B.X B.Y) (APF.RMA.box (a p) (a' p)) := fun p =>
    smMatGt ((fa p).mono (ENNIsDns.smInj _ _)) ((fa' p).mono (ENNIsDns.smInj2 _ _))
  have l2A:9 ≤ s.lam^2 := by nlinarith
  have IdealCondition:s.J ≤ s.J^3 := le_self_pow₀ hJ1 (by norm_num)
  obtain ⟨z, hBoxHv_2, -, hBoxHv⟩ := box v v' R R D D hvAux hv' (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨w, sm67, hTwoVE⟩ := aMemSubmodule 𝒮 B z _ _ (fun p => (APF.RMA.box (a p) (a' p))) θ two vId2 existsNeZeroInjective hBoxHv_2 (by nlinarith)
    (by rw [show 3*2+2 = 8 from rfl]; linarith) sr8 hθ
  have lt := one_le_pow₀ (n := 2) ht
  have dim3:s.lam^9 ≤ s.lam^255 := pow_le_pow_right₀ h1 (by norm_num)
  refine ⟨B.g 6 • w, fun p => stabProj B.smZMod5 (ctbleAlgNums θ B (APF.RMA.box (a p) (a' p))), (sm67.g hA _).mono (by nlinarith [mul_le_mul hl lt (by norm_num) (by linarith)])
    (by rw [show 3*2+2 = 8 from rfl, show 36*2+183 = 255 from rfl]; nlinarith [pow_succ s.lam 8, mul_le_mul_of_nonneg_left hl (pow_nonneg (by linarith:(0:ℝ) ≤ s.lam) 8)]), fun p => smMat11 _ _, (((hBoxHv.depGt hTwoVE).depGt hX).depGt hY).mono
    (by rw [pow_zero, mul_one] at small; linarith) fun p ⟨⟨⟨hz, hw⟩, hx⟩, hy⟩ => ?_⟩
  have bsA:s.tiA 2 ≤ 1 := by simpa [Sc.tiA] using anti (Nat.zero_le 2)
  have totalDegreeEqElim:dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (APF.RMA.box (a p) (a' p))) ≤ 2*e+1 := by
    rw [DenseD.coneMatEq]
    linarith [dist_triangle (A.reduceFil p.1 z) (APF.RMA.box (A.reduceFil p.1 v) (A.reduceFil p.1 v')) (APF.RMA.box ((𝒮 p).evalEqZero2 (a p)) ((𝒮 p).evalEqZero2 (a' p))),
      distBd (A.reduceFil p.1 v) (A.reduceFil p.1 v') ((𝒮 p).evalEqZero2 (a p)) ((𝒮 p).evalEqZero2 (a' p)), sumLeMul p hx, na' p hy]
  have hy4Aux := (hCutEqMin p)
  have boundedDegreePolynomial: ∀ E, FilterPrimesPrimes s E (lieLeNorm B.X) → dist (a p) ((y p).up n E) ≤ 2*e := fun E hE => by
    rw [← DenseD.dist8 (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).evalEqZero2 (a p)) ((𝒮 p).evalEqZero2 ((y p).up n E)) (A.reduceFil p.1 v), hx E hE, sumLeMul p hx,
      dist_comm (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 (a p))]
  have hAddEqZero_2: ∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist (a' p) ((y' p).up n E) ≤ 2*e := fun E hE => by
    rw [← DenseD.dist8 (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).evalEqZero2 (a' p)) ((𝒮 p).evalEqZero2 ((y' p).up n E)) (A.reduceFil p.1 v'), hy E hE, na' p hy,
      dist_comm (A.reduceFil p.1 v') ((𝒮 p).evalEqZero2 (a' p))]
  have opTgt := fun E:MSS → ZMod ((p.1:ℕ)^n) => genEqEval (E := E) res21 B (sz p) (idealLeOne p) hj (θ := θ) (heqv p).1 (heqv p).2 boundedDegreePolynomial hAddEqZero_2 (fa p) (fa' p)
  refine ⟨?_, fun E' E₂' hEImpl => ?_, fun E hE hpr => ?_⟩
  · rw [res7]
    exact hw.1.trans (by linarith)
  · obtain ⟨E₀, dist12, hpr⟩ := (sz p).mulEqCard (smZMod4 B 6) ((sz p).smZMod18 B 6).computableGt
    obtain ⟨g, E₂, -, hSmEqIndep, -, -, hn⟩ := opTgt E₀ dist12 (hpr.trans (hat p))
    obtain ⟨h, rfl, rfl⟩ := LocU.residualEqLog (PrP3.polyE8 hjn hjn hSmEqIndep) hEImpl
    rw [← eqvId (idealLeOne p) θ (heqv p).1 (heqv p).2 (PrP3.polyE8 hjn hjn hSmEqIndep), (polyIffE _ _).1]
    linarith [distBd16 (eqv7 θ (y p) (y' p) (lowDigits (p.1:ℕ) (j+1) ∘ moveVar g E₀) (lowDigits (p.1:ℕ) (j+1) ∘ E₂))
      (ctbleAlgNums θ B (APF.RMA.box (a p) (a' p))), dist_comm (eqv7 θ (y p) (y' p) (lowDigits (p.1:ℕ) (j+1) ∘ moveVar g E₀) (lowDigits (p.1:ℕ) (j+1) ∘ E₂))
      (ctbleAlgNums θ B (APF.RMA.box (a p) (a' p))), hw.2]
  · obtain ⟨g, E₂, hg, hSmEqIndep, iY, hIndep5, hn⟩ := opTgt E hE hpr
    have mvP95 := PrP3.polyE8 hjn hjn hSmEqIndep
    have hu:StabFix (pairV B.Y (smZMod4 B 6)) (ctbleAlgNums θ B (APF.RMA.box (a p) (a' p))) := by
      have:StabFix (smSz B.I) (ctbleAlgNums θ B (APF.RMA.box (a p) (a' p))) := by
        rw [Lift.labelMonoGt B two vId2 (idealLeOne p) θ (sr8 p)]
        exact smMat11 _ _
      exact this.mono (ENNIsDns.zA2 (B.smSz2 two vId2).2 (smZMod47 B 6))
    have hc := (smLoc (idealLeOne p) mvP95.1 (smMat98 (heqv p).1 (heqv p).2 mvP95) θ).mono
      (ENNIsDns.zAux (ENNIsDns.smInj2 _ _) (ENNIsDns.smInj _ _))
    have hSmInj2 := eqvEq iY (ENNIsDns.smInj2 _ _) hu
    have hPolyE := eqvEq (E := lowDigits (p.1:ℕ) (j+1) ∘ moveVar g E) (V := lowDigits (p.1:ℕ) (j+1) ∘ E₂) (ENNIsDns.indep3 hIndep5 fun ω ω' h => congrArg (lowDigits (p.1:ℕ) (j+1)) h)
      (fun ω ω' h => congrArg (lowDigits (p.1:ℕ) (j+1)) (congrArg Prod.fst h)) hc
    have e4:Eqv fun F:MSS → ZMod ((p.1:ℕ)^n) => y₄ p (lowDigits (p.1:ℕ) (j+1) ∘ F) := (hCutEqMin p).1.comp (polyMod hjn)
    have key:dist (stabProj B.smZMod5 (ctbleAlgNums θ B (APF.RMA.box (a p) (a' p)))) (y₄ p (lowDigits (p.1:ℕ) (j+1) ∘ moveVar g E)) ≤ 12*e := by
      rw [(hCutEqMin p).2 _ _ mvP95, ← hSmInj2, eqv7, ← hPolyE]
      exact (distBd12 _ _ _).trans hn
    rw [← dist_smul g, smMat11 _ _ g hg]
    exact (e4 g E hE).symm ▸ key
end Arithmetic.E.DnsEstimates
end
end

/- P.M50694 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo RMA Finset
namespace CharZeroMonomial
variable {K:Type} [Field K] {M:FMS.{0} K} {k:ℕ}
/-- 分类时用和控制距离 -/
theorem distLeAdd36 [Infinite K] (D D':BinFm.Data M k) (b:Fin k) (hg: ∀ a ≠ b, D.g a = D'.g a)
    (hz: ∀ a ≠ b, D.z a = D'.z a) {p:K × K} (hp:p ≠ 0) :
    dist (D.saturatedFil.fiber p) (D'.saturatedFil.fiber p) ≤ radius (D.z b)+radius (D'.z b) := by
  classical
  obtain ⟨j, rfl⟩: ∃ j, k = j+1 := ⟨k-1, by have := b.pos; omega⟩
  let drop:BinFm.Data M (j+1) → BinFm.Data M (j+1) := fun E =>
    { E with z := Function.update E.z b 0, R := Function.update E.R b 0,
             int := fun a => by
               by_cases h:a = b
               · subst h; simpa using ExpectConst.ceilNonpos
               · simpa [Function.update_of_ne h] using E.int a }
  let sumSm2:BinFm.Data M j :=
    { g := D.g ∘ b.succAbove, det := fun v => D.det _,
      pairwise_point_ne := fun v w h => D.pairwise_point_ne (b.succAbove_right_injective.ne h),
      z := D.z ∘ b.succAbove, R := D.R ∘ b.succAbove, int := fun v => D.int _ }
  have opTgt: ∀ E:BinFm.Data M (j+1), dist (E.saturatedFil.fiber p) ((drop E).saturatedFil.fiber p) ≤ radius (E.z b) := fun E => by
    refine (BinFm.distBd11 E (drop E) rfl p hp).trans_eq ?_
    rw [Finset.sum_eq_single b (fun a _ ha => by simp [drop, Function.update_of_ne ha]) (by simp)]
    simp [drop, radius]
  have left: ∀ E:BinFm.Data M (j+1), (∀ a ≠ b, E.g a = D.g a) → (∀ a ≠ b, E.z a = D.z a) →
      (drop E).saturatedFil.fiber p = sumSm2.saturatedFil.fiber p := fun E hE hEImpl => by
    have := BinFm.natAbs4 sumSm2 (drop E) b.succAboveEmb 0
      (fun v => ⟨1, by simp [drop, sumSm2, hE _ (b.succAbove_ne v)]⟩)
      (fun v => by simp [drop, sumSm2, hEImpl _ (b.succAbove_ne v)])
      (fun w hw => by
        obtain rfl:w = b := by simpa using hw
        simp [drop]) p 1 one_ne_zero
    simpa using this
  have e₁ := left D (fun _ _ => rfl) (fun _ _ => rfl)
  have e₂ := left D' (fun a ha => (hg a ha).symm) (fun a ha => (hz a ha).symm)
  have n₁ := opTgt D
  have n₂ := opTgt D'
  rw [e₁] at n₁
  rw [e₂] at n₂
  linarith [dist_triangle_right (D.saturatedFil.fiber p) (D'.saturatedFil.fiber p) (sumSm2.saturatedFil.fiber p)]
/-- 用和定义exMvIdeal -/
def exMvIdeal {m':ℕ} (σ:Fin k → Fin m') (a:Fin k):ℕ := (finProdFinEquiv (a, σ a):ℕ)+1
/-- 用外延性证exMvIdeal σ为单射 -/
theorem injGtOnePt {m':ℕ} (σ:Fin k → Fin m'):Function.Injective (exMvIdeal σ) := fun _ _ h =>
  (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (Nat.succ_injective h)))).1
/-- 推出1≤exMvIdeal σ a≤k*m' -/
theorem algI {m':ℕ} (σ:Fin k → Fin m') (a:Fin k):1 ≤ exMvIdeal σ a ∧ exMvIdeal σ a ≤ k*m' :=
  ⟨Nat.le_add_left 1 _, (finProdFinEquiv (a, σ a)).2⟩
/-- 将exMvIdeal化为和 -/
theorem updateEqEquiv {m':ℕ} (σ:Fin k → Fin m') (b:Fin k) (i:Fin m') :
    exMvIdeal (Function.update σ b i) b = (finProdFinEquiv (b, i):ℕ)+1 := by
  simp [exMvIdeal]
/-- 核对update对exMvIdeal的影响 -/
theorem update14 {m':ℕ} (σ:Fin k → Fin m') {a b:Fin k} (h:a ≠ b) (i:Fin m') :
    exMvIdeal (Function.update σ b i) a = exMvIdeal σ a := by
  simp [exMvIdeal, Function.update_of_ne h]
variable [CharZero K]
/-- 由a和a构造dAux -/
def dAux (z:ℕ → M.F) {R:ℕ} (hz: ∀ s, BinFm.IntStep (z s) R) (x:Fin k → ℕ) (hx:Function.Injective x) :
    BinFm.Data M k where
  g a := matZ K !![1, -(x a:ℤ); 0, 1]
  det a := by simp [Matrix.det_fin_two]
  pairwise_point_ne a b h := by simpa [matZ] using (hx.ne h).symm
  z a := z (x a)
  R _ := R
  int a := hz _
/-- 用和式控制saturatedFil -/
theorem dLeMat (z:ℕ → M.F) {R:ℕ} (hz: ∀ s, BinFm.IntStep (z s) R) (x:Fin k → ℕ)
    (hx:Function.Injective x) :
    (dAux z hz x hx).saturatedFil.limCofinite (dAux z hz x hx).saturatedFil ≤
      ∑ a, cPair (z (x a)) ((dAux z hz x hx).saturatedFil.fiber ((x a:K), 1)) := by
  rw [← BinFm.Data.oneInftyEq, BinFm.Data.TotalTop]
  have dg := ExpectConst.valNonneg59 (dAux z hz x hx).saturatedFil
  have powNeZero: ∀ a, (dAux z hz x hx).saturatedFil.matUnder ((dAux z hz x hx).g a) ((dAux z hz x hx).z a)
      ((dAux z hz x hx).R a) ≤ cPair (z (x a)) ((dAux z hz x hx).saturatedFil.fiber ((x a:K), 1)) := fun a => by
    have := (BinFm.limLeMat ((dAux z hz x hx).det a) (dAux z hz x hx).saturatedFil _ _
      ((dAux z hz x hx).int a)).2
    have e:(-(dAux z hz x hx).g a 0 1, (dAux z hz x hx).g a 0 0) = ((x a:K), 1) := by
      simp [dAux, matZ]
    rwa [e] at this
  linarith [Finset.sum_le_sum fun a (_:a ∈ univ) => powNeZero a]
/-- 清分母时用逆元控制和 -/
theorem powBd382 {k G E r:ℝ} (hk:0 < k) (h:G-k*E ≤ k*(2*r^2)) :
    r^2+k⁻¹^2*G-2*k⁻¹*E ≤ r^2-k⁻¹^2*G+4*r^2*k⁻¹ := by
  have injEqMap := mul_le_mul_of_nonneg_left h (sq_nonneg k⁻¹)
  have e₁:k⁻¹^2*(G-k*E) = k⁻¹^2*G-k⁻¹*E := by field_simp
  have e₂:k⁻¹^2*(k*(2*r^2)) = 2*r^2*k⁻¹ := by field_simp
  linarith
end CharZeroMonomial
open CharZeroMonomial in
/-- 选取v使1≤v -/
theorem neZeroMonomial:CharZeroMonomial := by
  intro K _ _ M k m' R z r hk hm hz hr
  classical
  have:NeZero m' := ⟨by omega⟩
  let D:(Fin k → Fin m') → BinFm.Data M k := fun σ => dAux z hz (exMvIdeal σ) (injGtOnePt σ)
  let h:(Fin k → Fin m') → ℕ → M.F := fun σ x => (D σ).saturatedFil.fiber ((x:K), 1)
  let G:(Fin k → Fin m') → ℝ := fun σ => (D σ).saturatedFil.limCofinite (D σ).saturatedFil
  let f:Fin k → (Fin k → Fin m') → ℝ := fun b σ => cPair (z (exMvIdeal σ b)) (h σ (exMvIdeal σ b))
  let q:(Fin k → Fin m') → Fin k → Fin m' → ℝ := fun σ b i =>
    cPair (z (exMvIdeal (Function.update σ b i) b)) (h σ (exMvIdeal (Function.update σ b i) b))
  have tendstoGtAtTop:0 ≤ r := hr 0 ▸ dist_nonneg
  have deg: ∀ σ, G σ ≤ ∑ b, f b σ := fun σ => dLeMat z hz (exMvIdeal σ) (injGtOnePt σ)
  have move: ∀ σ b i, f b (Function.update σ b i)-q σ b i ≤ 2*r^2 := fun σ b i => by
    refine (matLeDist _ _ _).trans ?_
    have opTgt:dist (h (Function.update σ b i) (exMvIdeal (Function.update σ b i) b))
        (h σ (exMvIdeal (Function.update σ b i) b)) ≤ r+r :=
      (distLeAdd36 (D (Function.update σ b i)) (D σ) b
        (fun a ha => by simp [D, dAux, update14 σ ha])
        (fun a ha => by simp [D, dAux, update14 σ ha]) (ExpectConst.valNeZero4 (K := K) _)).trans_eq
        (congrArg₂ (· + ·) (hr _) (hr _))
    rw [hr]
    nlinarith
  have avg: ∀ σ, (k:ℝ)*(𝔼 s:Fin (k*m'), cPair (z (s+1)) (h σ (s+1))) = ∑ b, 𝔼 i, q σ b i := fun σ => by
    rw [← Fintype.expect_equiv finProdFinEquiv (fun p => cPair (z (finProdFinEquiv p+1)) (h σ (finProdFinEquiv p+1)))
      _ (fun _ => rfl), ← univ_product_univ, expect_product]
    have := Fintype.card_mul_expect fun b:Fin k => 𝔼 i, q σ b i
    rw [Fintype.card_fin] at this
    rw [← this]
    simp only [q, updateEqEquiv]
  have swap:𝔼 σ, ∑ b, 𝔼 i, f b (Function.update σ b i) = 𝔼 σ, ∑ b, f b σ := by
    rw [expect_sum_comm, expect_sum_comm]
    exact sum_congr rfl fun b _ => ExpectConst.update4 (f b) b
  have bound: ∀ σ, ∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i ≤ k*(2*r^2) := fun σ => by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ _b:Fin k, 2*r^2 := sum_le_sum fun b _ => by
          rw [← expect_sub_distrib]
          exact expect_le univ_nonempty fun i _ => move σ b i
      _ = k*(2*r^2) := by simp
  have mean:𝔼 σ, (G σ-k*𝔼 s:Fin (k*m'), cPair (z (s+1)) (h σ (s+1))) ≤ k*(2*r^2) := by
    have le:𝔼 σ, (G σ-k*𝔼 s:Fin (k*m'), cPair (z (s+1)) (h σ (s+1))) ≤
        𝔼 σ, ((∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) +
          (∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i)) :=
      expect_le_expect fun σ _ => by rw [avg]; linarith [deg σ]
    have e:𝔼 σ, (∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) = 0 := by
      rw [expect_sub_distrib, swap, sub_self]
    rw [expect_add_distrib, e, zero_add] at le
    exact le.trans (expect_le univ_nonempty fun σ _ => bound σ)
  obtain ⟨σ, -, hσ⟩ := exists_le_of_expect_le univ_nonempty mean
  refine ⟨exMvIdeal σ, D σ, algI σ, fun a => rfl, fun a => rfl, fun a => rfl, ?_⟩
  have norm: ∀ x:ℕ, radius (h σ x)^2 = G σ := fun x => ((D σ).saturatedFil.pow8 (ExpectConst.valNeZero4 _)).symm
  have term: ∀ s:Fin (k*m'), dist (z (s+1)) ((k:ℝ≥0)⁻¹ • h σ (s+1))^2 =
      r^2+(k:ℝ)⁻¹^2*G σ-2*(k:ℝ)⁻¹*cPair (z (s+1)) (h σ (s+1)) := fun s => by
    rw [intIoi, val3, matE2, hr, mul_pow, norm]
    push_cast
    ring
  have zero:radius ((k:ℝ≥0)⁻¹ • (D σ).saturatedFil.fiber (0, 1))^2 = (k:ℝ)⁻¹^2*G σ := by
    rw [val3, mul_pow, ← (D σ).saturatedFil.pow8 (ExpectConst.valNeZero4 _)]
    push_cast
    rfl
  have:NeZero (k*m') := ⟨Nat.mul_ne_zero hk.ne' hm.ne'⟩
  change 𝔼 s:Fin (k*m'), dist (z (s+1)) ((k:ℝ≥0)⁻¹ • h σ (s+1))^2 ≤ _
  rw [expect_congr rfl fun s _ => term s, zero, expect_sub_distrib, expect_add_distrib, ← mul_expect,
    ← mul_expect, Fintype.expect_const, Fintype.expect_const, div_eq_mul_inv]
  exact powBd382 (by exact_mod_cast hk) hσ
end Arithmetic.E.DnsEstimates
end
end
