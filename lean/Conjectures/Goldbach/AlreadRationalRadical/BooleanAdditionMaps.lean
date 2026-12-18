import Conjectures.Goldbach.AlreadRationalRadical.FiniteCoordinateEncoding
import Conjectures.Goldbach.AlreadRationalRadical.ProjectiveExtensions

/-! 构造由布尔坐标控制的加法表示，界定所需的辅助变量数。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M76089 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
namespace mvPS6
/-- 用向量定义zMod7 -/
def zMod7:Fin 4 → Fin 4 := ![0, 2, 0, 1]
/-- 用向量定义normLeC -/
def normLeC:Fin 4 → Bool := ![false, false, true, true]
/-- 推出condA2 (zMod7 s) (normLeC s)=s -/
lemma condEqS: ∀ s, condA2 (zMod7 s) (normLeC s) = s := by decide
/-- 推出normLeC (condA2 v b)=b -/
lemma condEqB: ∀ v b, normLeC (condA2 v b) = b := by decide
section mask2
variable {J O:Type} [Fintype J] [Fintype O] {N N':ℕ}
/-- 定义ArHeights4 -/
def ArHeights4 (ε:Bool → O ≃ Fin N) (m:Option Bool → J → F) (d:J → F) (L:Fin N' → F) (u:Bool → O → F):Prop :=
  (∀ k, L k = smGtAct (m none · = 1) d k) ∧ ∀ b j, u b j = smGtAct (m (some b) · = 1) d (ε b j)
/-- 用外延性求F的值 -/
lemma cond6 (ε:Bool → O ≃ Fin N) {m:Option Bool → J → F} (h0:wt (m none) ≤ N')
    (h1: ∀ b, wt (m (some b)) ≤ N) (d:Fin 4 → J → F) :
    ∑ L:Fin N' → F, ∑ u:Fin 4 → O → F, (adjTop (∀ v, ArHeights4 ε m (d v) L fun b => u (condA2 v b)):sm3) =
      adjTop (MaskH m d) := by
  rw [← Fintype.sum_prod_type']
  refine sum19 (fun a h ch e hm v v' hl => ?_) fun h => ⟨(fun k => smGtAct (m none · = 1) (d 0) k,
    fun s j => smGtAct (m (some (normLeC s)) · = 1) (d (zMod7 s)) (ε (normLeC s) j)), fun v => ⟨fun k => ?_, fun b j => ?_⟩,
    fun a ha => Prod.ext (funext (ha 0).1) (funext₂ fun s j => ?_)⟩
  · rcases ch with _ | b
    · exact (iffTransLe (Equiv.refl (Fin N')) h0 _ _).1 (fun k => ((h v).1 k).symm.trans ((h v').1 k)) e hm
    · refine (iffTransLe (ε b) (h1 b) _ _).1 (fun k => ((h v).2 b k).symm.trans ?_) e hm
      exact (congrArg (a.2 · k) (hl:condA2 v b = condA2 v' b)).trans ((h v').2 b k)
  · exact (iffTransLe (Equiv.refl (Fin N')) h0 _ _).2 (fun e he => h none e he 0 v trivial) k
  · simp only [condEqB]
    refine (iffTransLe (ε b) (h1 b) _ _).2 (fun e he => h (some b) e he _ v ?_) j
    have := condEqS (condA2 v b)
    rwa [condEqB] at this
  · have := (ha (zMod7 s)).2 (normLeC s) j
    simpa only [condEqS] using this
/-- 逐项证F对积的封闭性 -/
lemma condA6 (ε:Bool → O ≃ Fin N) {m:Option Bool → J → F} (h0:wt (m none) ≤ N')
    (h1: ∀ b, wt (m (some b)) ≤ N) (T:Fin 4 → (J → F) → sm3) :
    ∑ L:Fin N' → F, ∑ u:Fin 4 → O → F, ∏ v, ∑ d, adjTop (ArHeights4 ε m d L fun b => u (condA2 v b))*T v d =
      ∑ d:Fin 4 → J → F, adjTop (MaskH m d) * ∏ v, T v (d v) := by
  simp only [← sum8, prod_mul_distrib, prodId, ← cond6 ε h0 h1, sum_mul]
  rw [sum_comm (γ := Fin 4 → J → F)]
  exact sum_congr rfl fun L _ => sum_comm
end mask2
/-- 用trans定义surjIffVal -/
def surjIffVal (x w:ℕ) (b:Bool):addSg x w ≃ Fin (x*w) :=
  ((cond b Fin.revPerm (Equiv.refl _)).prodCongr (Equiv.refl _)).trans finProdFinEquiv
/-- 将surjIffVal值化为j.2+w*j.1 -/
lemma add389 {x w:ℕ} (j:addSg x w):(surjIffVal x w false j:ℕ) = j.2+w*j.1 := rfl
/-- 按定义，将surjIffVal化为和 -/
lemma add456 {x w:ℕ} (j:addSg x w):(surjIffVal x w true j:ℕ) = j.2+w*(x-(j.1+1)) := rfl
/-- 要求P≤c*w<P+w -/
def MvPSr (w c P:ℕ):Prop := P ≤ c*w ∧ c*w < P+w
/-- 整数运算证双向比较得c=c' -/
lemma MvPSr.toPE {w c c' P:ℕ} (h:MvPSr w c P) (h':MvPSr w c' P):c = c' := by
  have k: ∀ {a b}, MvPSr w a P → MvPSr w b P → a ≤ b := fun {a b} h h' =>
    Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (a := w) (by have := h.2; have := h'.1; rw [Nat.succ_mul]; omega))
  exact (k h h').antisymm (k h' h)
/-- 用外延性证有限和为一 -/
lemma smEqOne5 {w x P:ℕ} (hw:0 < w) (h:P ≤ x*w): ∑ c:Fin (x+1), (adjTop (MvPSr w c P):sm3) = 1 := by
  have h1 := Nat.div_mul_le_self (P+w-1) w
  have h2 := Nat.lt_div_mul_add (a := P+w-1) hw
  refine (sum19 (p := True) (fun _ _ => trivial) fun _ => ?_).trans one4
  have hc:MvPSr w ((P+w-1)/w) P := ⟨by omega, by omega⟩
  exact ⟨⟨_, Nat.div_lt_of_lt_mul (by rw [mul_add, mul_comm]; omega)⟩, hc, fun c h => Fin.ext (h.toPE hc)⟩
namespace MaskedModel
variable {E mid6 Y Bl sa5:Type} [Fintype E] [Fintype Bl] [Fintype mid6] [Fintype sa5] (S:MaskedModel (sa5 → F) E mid6 Y)
  {x w N:ℕ} (i:ℕ) (Q:mid6 → ℕ → Prop) (q:Bl × sa5 ⊕ Fin N ↪ Fin w)
/-- 用积定义filterLoc -/
def filterLoc (c:ℕ) (v:Fin 4) (cd:Bl → sa5 → F) (L:Fin N → F) (y:Bl → Y → F) (u:Bool → addSg (x+1) w → F) :
    sm3 := adjTop (S.IsAlgSubrCond Q cd ∧ MvPSr w c (wt (S.maskSm cd (some false)))) *
  ∑ d:Bl × E → F, adjTop (ArHeights4 (surjIffVal (x+1) w) (S.maskSm cd) d L u)*S.trdegEqCardinal i v cd y d
/-- 用积定义ring -/
def ring (e:Bl × Y → addSg x w) (c:Fin (x+1)) (v:Fin 4)
    (y:Fin w ⊕ addSg x w ⊕ Bool × addSg (x+1) w → F):sm3 :=
  adjTop (∀ k, (¬ ∃ a, q a = k) → y (.inl k) = 0)*S.filterLoc i Q c v (fun b k => y (.inl (q (.inl (b, k)))))
    (fun k => y (.inl (q (.inr k)))) (fun b r => y (.inr (.inl (e (b, r))))) fun b j => y (.inr (.inr (b, j)))
variable {S i Q q} {e:Bl × Y → addSg x w}
omit [Fintype mid6] [Fintype sa5] in
/-- 用外延性得c=c' -/
lemma cId7 {c c' v v' y y'} (h:S.ring i Q q e c v y ≠ 0) (h':S.ring i Q q e c' v' y' ≠ 0)
    (hy: ∀ k, y (.inl k) = y' (.inl k)):c = c' := by
  have k := (prodIndep (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  have k' := (prodIndep (left_ne_zero_of_mul (right_ne_zero_of_mul h'))).2
  simp only [hy] at k
  exact Fin.ext (k.toPE k')
omit [Fintype mid6] [Fintype sa5] in
/-- 分情形得y (.inr (.inr (b,j)))=0 -/
lemma inrEqZero2 (hm: ∀ cd:Bl → sa5 → F, wt (S.maskSm cd (some false))+wt (S.maskSm cd (some true)) ≤ x*w) {c v y}
    (h:S.ring i Q q e c v y ≠ 0) (b j) (hj:j.1.1 < c.1 ↔ b = true):y (.inr (.inr (b, j))) = 0 := by
  have k := (prodIndep (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ((prodIndep (left_ne_zero_of_mul hd)).2 b j).trans (valEqZero265 ?_ _)
  have := hm fun b k => y (.inl (q (.inl (b, k))))
  cases b
  · have := Nat.mul_le_mul_left w (not_lt.1 (by simpa using hj):c.1 ≤ j.1.1)
    refine k.1.trans ?_
    rw [add389, mul_comm]; omega
  · have h1:j.1.1+1 ≤ c := hj.2 rfl
    have h2 := c.2
    have h3 := Nat.mul_le_mul_left w (show x+1 ≤ (x+1-(j.1.1+1))+c by omega)
    have h4 := k.2
    rw [add456]
    rw [mul_add, mul_add, mul_comm w x, mul_comm w c] at h3
    omega
omit [Fintype mid6] in
/-- 由prodId推得elimE36 -/
lemma elimE36 (hw:0 < w)
    (hm: ∀ cd:Bl → sa5 → F, wt (S.maskSm cd (some false))+wt (S.maskSm cd (some true)) ≤ x*w)
    (hN: ∀ cd:Bl → sa5 → F, S.IsAlgSubrCond Q cd → wt (S.maskSm cd none) ≤ N) (X:Fin 4 × addSg x w → F) :
    ∑ c, ∑ θ:Fin w → F, ∑ u:Fin 4 → addSg (x+1) w → F, ∏ v, S.ring i Q q e c v
      (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (condA2 v p.1) p.2)) =
    S.matNeAbs i Q fun b v r => X (v, e (b, r)) := by
  have h4: ∀ p:Prop, ∏ _v:Fin 4, (adjTop p:sm3) = adjTop p := fun p => by rw [prodId]; simp
  simp only [ring, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum]
  rw [sum_congr rfl fun (c:Fin (x+1)) _ => range6 0 q q.injective fun a => ∑ u:Fin 4 → addSg (x+1) w → F, ∏ v,
    S.filterLoc i Q c v (fun b k => a (.inl (b, k))) (fun k => a (.inr k)) (fun b r => X (v, e (b, r)))
      fun b j => u (condA2 v b) j, sum_comm, inlEqSum, matNeAbs, ← sum10]
  refine sum_congr rfl fun cd _ => ?_
  simp only [filterLoc, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum, ← sum_mul, ← mul11]
  by_cases hA:S.IsAlgSubrCond Q fun b k => cd (b, k)
  swap
  · simp only [valEqZero9 hA, zero_mul]
  have := hm fun b k => cd (b, k)
  rw [smEqOne5 hw (by omega), mul_one, termSm, condA6 _ (hN _ hA)]
  rintro (_ | _) <;> rw [add_mul] <;> omega
omit [Fintype sa5] in
/-- 构造sm14所需见证 -/
lemma smCard12 [V:Val] (hS:S.MidMask V i) (hw:0 < w) {σ Z:ℕ} (h1:card Bl+1 ≤ Z) (h2:w ≤ Z)
    (h3:card (Bl × E)+(x+1)*w ≤ Z) (h4:card (Bl × E)+N ≤ Z) (hσ:Z ≤ 2^σ) (c v) :
    sm14 (10^6*(card mid6+1)*Z*(σ+2)^3) (S.ring i Q q e c v) := by
  have:Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  let ι := Fin w ⊕ addSg x w ⊕ Bool × addSg (x+1) w
  let cd:(ι → F) → Bl → sa5 → F := fun y b k => y (.inl (q (.inl (b, k))))
  have lc: ∀ b k, CompH (cd · b k) := fun _ _ => CompH.exHt _
  have hInl10: ∀ b k, CompH fun y:ι ⊕ Bl × E → F => cd (fun j => y (.inl j)) b k := fun b k => (lc b k).suppAlg Sum.inl
  have p1 := smGt fun k:Fin w => smGt2 (ι := ι) (CompH.exHt (.inl k)) (CompH.exHt (.inl k)) (CompH.exHt (.inl k))
    fun z _ _ => (¬ ∃ a, q a = k) → z = 0
  have p2 := smGt3 (smGt22 hS lc Q) (smGtElim (hS.mask (some false)) lc
    (smGt17 (a := fun y p => y (.inr p)) (fun _ => CompH.exHt _) (MvPSr w c)))
  have p3A := smGtElim (hS.mask none) hInl10 (smGtOut (Equiv.refl (Fin N)) (act := fun y p => y (.inr p))
    (val := fun y p => y (.inl (.inr p))) (out := fun y k => y (.inl (.inl (.inl (q (.inr k)))))) (h4.trans hσ)
    (fun _ => CompH.exHt _) (fun _ => CompH.exHt _) fun _ => CompH.exHt _)
  have primrecGtPair := smGt fun b:Bool => smGtElim (hS.mask (some b)) hInl10 (smGtOut (surjIffVal (x+1) w b)
    (act := fun y p => y (.inr p)) (val := fun y p => y (.inl (.inr p)))
    (out := fun y j => y (.inl (.inl (.inr (.inr (b, j)))))) (h3.trans hσ)
    (fun _ => CompH.exHt _) (fun _ => CompH.exHt _) fun _ => CompH.exHt _)
  have primrecGt := smGt34 hS hInl10 v (y := fun y b r => y (.inl (.inr (.inl (e (b, r)))))) (d := fun y p => y (.inr p))
    (fun _ _ => CompH.exHt _) fun _ => CompH.exHt _
  refine sm27 (p1.mul (p2.mul (smCard ((smGt3 p3A primrecGtPair).mul primrecGt)))) ?_
  simp only [Fintype.card_fin, Fintype.card_bool]
  have a1:Z*1 ≤ Z*(σ+2)^3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
  have a2 := Nat.mul_le_mul_right ((σ+2)^3) h3
  have a3 := Nat.mul_le_mul_right ((σ+2)^3) h4
  have a4A:(card mid6+1)*(card Bl+1) ≤ (card mid6+1)*(Z*(σ+2)^3) := Nat.mul_le_mul_left _ (by omega)
  simp only [mul_assoc] at a2 a3 a4A ⊢
  generalize Z*(σ+2)^3 = U at *
  rw [add_mul (card mid6) 1 U] at *
  omega
end MaskedModel
end mvPS6
end
end APF.DCB
end

/- P.M48890 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
namespace mvPS6
variable {n J z:ℕ}
/-- 用有限函数等价编码 -/
def exNumRk (n:ℕ):(Fin n → F) ≃ Fin (2^n) := finFunctionFinEquiv (m := 2)
/-- 按两类分支定义snocLast -/
abbrev snocLast (n:ℕ) := (Bool ⊕ Fin 4) × Fin n
/-- 取cond5为cond b (n-p) p -/
def cond5 (n p:ℕ) (b:Bool):ℕ := cond b (n-p) p
/-- 逐点证使dec (enc y)与y相等 -/
lemma encEqA {l:ℕ} (h:l ≤ n): ∃ (enc:Fin (2^l) → Fin n → F) (dec:(Fin n → F) → Fin (2^l)),
    (∀ y, dec (enc y) = y) ∧ (∀ y (r:Fin n), ¬ r < l → enc y r = 0) ∧
    ∀ a, (∀ r:Fin n, ¬ r < l → a r = 0) → enc (dec a) = a := by
  refine ⟨fun y => mvPId6 n ((exNumRk l).symm y), fun a => exNumRk l fun r => a (r.castLE h), fun y => ?_,
    fun y r hr => dite_eq_right hr, fun a ha => funext fun r => ?_⟩
  · simp [mvPId6]
  · by_cases hr:r < l
    · simp [mvPId6, hr]
    · simp [mvPId6, hr, ha r hr]
/-- 由adjTop构造inlH -/
def inlH (n p:ℕ) (ch:Option Bool) (e:snocLast n):F := adjTop (∃ b, ch = some b ∧ e.1 = .inl b ∧ e.2 < cond5 n p b)
/-- 由adjTop构造inr22 -/
def inr22 (n:ℕ) (ch:Option Bool) (e:snocLast n):F := adjTop (ch = none ∧ ∃ k, e.1 = .inr k)
/-- 用cond5 n p b控制权重 -/
lemma inlLe (p:ℕ) (b:Bool):wt (inlH n p (some b)) ≤ cond5 n p b := by
  refine (card_le_card_of_injOn (t := range (cond5 n p b)) (fun e => e.2.1) (fun e he => ?_)
    fun e he e' heAux k => ?_).trans_eq (card_range _)
  · obtain ⟨_, ⟨⟩, -, k⟩ := pIff.1 (mem_filter.1 he).2
    exact mem_range.2 k
  · obtain ⟨_, ⟨⟩, k1A, -⟩ := pIff.1 (mem_filter.1 he).2
    obtain ⟨_, ⟨⟩, k2A, -⟩ := pIff.1 (mem_filter.1 heAux).2
    exact Prod.ext (k1A.trans k2A.symm) (Fin.ext k)
/-- 化简得wt (inlH n p none)=0 -/
lemma inlCondEqZero (p:ℕ):wt (inlH n p none) = 0 := by simp [wt, inlH]
/-- 化简得wt (inr22 n (some b))=0 -/
lemma inrEqZero7 (b:Bool):wt (inr22 n (some b)) = 0 := by simp [wt, inr22]
/-- 化简得wt (inr22 n none)≤4*n -/
lemma inrLeMul5:wt (inr22 n none) ≤ 4*n := by
  refine (card_le_card_of_injOn (t := (univ:Finset (Fin 4 × Fin n))) (fun e => (e.1.elim (fun _ => 0) id, e.2))
    (fun e he => mem_univ _) fun e he e' heAux k => ?_).trans_eq (by simp)
  obtain ⟨-, a, k1A⟩ := pIff.1 (mem_filter.1 he).2
  obtain ⟨-, b, k2A⟩ := pIff.1 (mem_filter.1 heAux).2
  simp only [k1A, k2A, Sum.elim_inr, id, Prod.mk.injEq] at k
  exact Prod.ext (by rw [k1A, k2A, k.1]) k.2
/-- 选取函数T满足F -/
lemma signSm {X:Type} {p:ℕ} (hp:p ≤ n) {t:(Fin 4 → X) → ℤ}
    (h:SignTypeH (curveSubm := fun _ => X) resultantIffRoots ![p, p, n-p, n-p] t) :
    ∃ T:Fin 4 → X → (snocLast n → F) → SignType, ∀ x, (t x:sm3) =
      ∑ d:Fin 4 → snocLast n → F, adjTop (MaskH (inlH n p) d) * ∏ v, (T v (x v) (d v):sm3) := by
  obtain ⟨A, h1, h2⟩ := h
  generalize hl:(![p, p, n-p, n-p]:Fin 4 → ℕ) = ld at A h1 h2
  have hLdNonneg: ∀ s, ld s = cond5 n p (normLeC s) := fun s => by subst hl; fin_cases s <;> rfl
  choose enc dec e1 e2 e3A using fun s => encEqA (n := n) (l := ld s) (by
    rw [hLdNonneg]; cases normLeC s <;> simp [cond5, hp])
  let matLePow4:snocLast n → Prop := fun e => ∀ b, e.1 = .inl b → ¬ e.2 < cond5 n p b
  let H:((s:Fin 4) → Fin (2^ld s)) → Fin 4 → Fin n → F := fun y s => enc s (y s)
  refine ⟨fun v x d => if ∀ e, matLePow4 e → d e = 0 then A v x fun s => dec s fun r => d (.inl (normLeC s), r) else 0,
    fun x => ?_⟩
  rw [show (t x:sm3) = ∑ y:(s:Fin 4) → Fin (2^ld s), ∏ v, (A v (x v) y:sm3) by
    rw [h2]; push_cast; congr!]
  refine Fintype.sum_of_injective (fun y v e => e.1.elim (fun b => H y (condA2 v b) e.2) fun _ => 0)
    (fun y y' k => funext fun s => ?_) _ _ (fun d hd => ?_) fun y => ?_
  · have:H y s = H y' s := funext fun r => by
      simpa only [Sum.elim_inl, condEqS] using congrFun₂ k (zMod7 s) (.inl (normLeC s), r)
    rw [← e1 s (y s), ← e1 s (y' s)]
    exact congrArg (dec s) this
  · by_contra hNeA
    have hc := prodIndep (left_ne_zero_of_mul hNeA)
    have hz: ∀ v e, matLePow4 e → d v e = 0 := fun v => by
      by_contra k
      exact prod_ne_zero_iff.1 (right_ne_zero_of_mul hNeA) v (mem_univ _) (by beta_reduce; rw [ite_eq_right k]; rfl)
    refine hd ⟨fun s => dec s fun r => d (zMod7 s) (.inl (normLeC s), r), funext₂ fun v e => ?_⟩
    rcases e with ⟨b | k, r⟩
    swap
    · exact (hz v _ (by rintro _ ⟨⟩)).symm
    have k: ∀ s, H (fun s => dec s fun r => d (zMod7 s) (.inl (normLeC s), r)) s = fun r => d (zMod7 s) (.inl (normLeC s), r) :=
      fun s => e3A s _ fun r hr => hz _ _ (by rintro _ ⟨⟩; rwa [← hLdNonneg])
    simp only [Sum.elim_inl, k, condEqB]
    by_cases hr:r < cond5 n p b
    · refine hc (some b) _ (one2 ⟨b, rfl, rfl, hr⟩) _ _ ?_
      have := condEqS (condA2 v b)
      rwa [condEqB] at this
    · rw [hz _ _ (by rintro _ ⟨⟩; exact hr), hz _ _ (by rintro _ ⟨⟩; exact hr)]
  · rw [one2, one_mul]
    · refine prod_congr rfl fun v _ => ?_
      beta_reduce
      rw [ite_eq_left, h1 v (x v) y fun s => dec s fun r => H y (condA2 v (normLeC s)) r]
      · rfl
      · intro s hs
        rw [(by decide: ∀ v s, (∃ b, resultantIffRoots s b = v) → condA2 v (normLeC s) = s) v s hs]
        exact (e1 ..).symm
      · rintro ⟨b | k, r⟩ hd
        exacts [e2 _ _ r (by rw [hLdNonneg, condEqB]; exact hd b rfl), rfl]
    · rintro ch ⟨a, r⟩ hm v v' hl
      obtain ⟨b, rfl, rfl, -⟩ := pIff.1 hm
      exact congrArg (H y · r) hl
/-- 按条件分段定义signType8 -/
def signType8 (f:(Fin 4 → Fin n → F) → SignType × ℤ) (v:Fin 4) (x:Fin n → F) (d:snocLast n → F):SignType × ℤ :=
  if (∀ b r, d (.inl b, r) = 0) ∧ ∀ r, d (.inr v, r) = x r then
    if v = 0 then f fun k r => d (.inr k, r) else (1, 0) else (0, 0)
/-- 反证，将积写作mono值 -/
lemma inrEqMono (i:ℕ) (f:(Fin 4 → Fin n → F) → SignType × ℤ) (x:Fin 4 → Fin n → F) :
    ∑ d:Fin 4 → snocLast n → F, adjTop (MaskH (inr22 n) d) * ∏ v, mono i (signType8 f v (x v) (d v)) = mono i (f x) := by
  rw [Fintype.sum_eq_single (fun _ e => e.1.elim (fun _ => 0) fun k => x k e.2) fun d hd => ?_]
  · rw [one2, one_mul]
    · simp [signType8, Fin.prod_univ_four, monoEqSm2]
    · exact fun _ _ _ _ _ _ => rfl
  · by_contra hNeA
    have hc := prodIndep (left_ne_zero_of_mul hNeA)
    have hz := fun v => prod_ne_zero_iff.1 (right_ne_zero_of_mul hNeA) v (mem_univ _)
    simp only [signType8, mono4] at hz
    refine hd (funext₂ fun v e => ?_)
    rcases e with ⟨b | k, r⟩
    · exact (prodIndep (left_ne_zero_of_mul (hz v))).1 b r
    · exact (hc none _ (one2 ⟨rfl, k, rfl⟩) v k trivial).trans ((prodIndep (left_ne_zero_of_mul (hz k))).2 r)
/-- 由k.elim构造elimInr19 -/
def elimInr19 (st:BsA J z) (k:Fin 3 ⊕ Bool):F :=
  k.elim (fun c => adjTop (∃ a, st = .inr (some (c, a)))) fun b => cond b (adjTop (∃ j, st = .inl j)) (adjTop (st = .inr none))
/-- 验证二进循环的s.elim -/
def ElimCondL (κ:ℕ) (s:amAlg) (k:Fin 3 ⊕ Bool) (m:ℕ):Prop :=
  s.elim (k.elim ![m ≤ κ, m ≤ κ, m = 0] fun b => cond b True (m = 0)) fun c => cond c
    (k.elim ![m ≤ κ, κ < m, m = 0] fun b => cond b True (m = 0))
    (k.elim ![κ < m, m = 0, True] fun b => cond b (m = 0) True)
/-- 用CharZero4刻画量化式 -/
lemma elimInrIff2 {Bl:Type} [Fintype Bl] (κ:ℕ) (s:amAlg) (st:Bl → BsA J z) :
    (∀ k, ElimCondL κ s k (wt fun b => elimInr19 (st b) k)) ↔ CharZero4 κ s st := by
  have h1: ∀ c, (wt fun b => elimInr19 (st b) (.inl c)) = mulEqZero st c := fun c => by
    simp only [wt, mulEqZero, elimInr19, Sum.elim_inl, pIff]
  have h2:(wt fun b => elimInr19 (st b) (.inr false)) = 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [wt, elimInr19, pIff]
  have h3:(wt fun b => elimInr19 (st b) (.inr true)) = 0 ↔ ∀ b j, st b ≠ .inl j := by
    simp [wt, elimInr19, pIff]
  rcases s with _ | _ | _ <;>
    simp only [ElimCondL, CharZero4, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, h1, Option.elim, cond, Sum.elim_inl,
      Sum.elim_inr, h2, h3] <;> simp <;> tauto
/-- 反证时用2*κ控制基数 -/
lemma isRightLeMul {Bl:Type} [Fintype Bl] {κ:ℕ} {st:Bl → BsA J z} (h:CharZero4 κ none st) :
    #{b | (st b).isRight} ≤ 2*κ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine (card_le_card (t := univ.filter (fun b => ∃ k, st b = .inr (some (0, k))) ∪
    univ.filter fun b => ∃ k, st b = .inr (some (1, k))) fun b hb => ?_).trans
    ((card_union_le _ _).trans (by unfold mulEqZero at h3 h4; omega))
  have h5: ¬ ∃ k, st b = .inr (some (2, k)) := by simpa using filter_eq_empty_iff.1 (card_eq_zero.1 h2) (mem_univ b)
  have h6Aux := h1 b
  simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
  rcases e:st b with j | _ | ⟨c, k⟩
  · simp [e] at hb
  · exact absurd e h6Aux
  · fin_cases c <;> simp_all
/-- 逐项证使S.flag与elimInr19相等 -/
theorem exDenCof {B:InrD (Fin 4 → Fin (2^n)) J z} {lo hi acc R:ℕ} {I:(Fin 4 → Fin (2^n)) → Prop}
    (hG: ∀ j, ∃ p ≤ n, SignTypeH (curveSubm := fun _ => Fin (2^n)) resultantIffRoots ![p, p, n-p, n-p] (B.t j))
    (hB:B.Spec lo hi acc I) (h1:lo ≤ R) (h2:hi+z ≤ R) :
    ∃ S:MaskedModel (BsA J z) (snocLast n) (Fin 3 ⊕ Bool) (Fin n), S.flag = elimInr19 ∧
      (∀ i st x, S.term i st x = B.term lo hi i I (fun v => exNumRk n (x v)) st) ∧
      (∀ st, wt (S.mask st (some false))+wt (S.mask st (some true)) ≤ n) ∧
      (∀ st, wt (S.mask st none) ≤ if st.isRight then 4*n else 0) ∧ ∀ v st x d, |(S.τ v st x d).2| ≤ R := by
  choose p hp hw using hG
  choose T hT using fun j => signSm (hp j) (hw j)
  let f:Option (Fin 3 × Fin (z+1)) → (Fin 4 → Fin n → F) → SignType × ℤ := fun o x =>
    o.elim (if I fun v => exNumRk n (x v) then (1, 0) else (0, 0)) fun d => B.signType lo hi d.1 d.2 fun v => exNumRk n (x v)
  have hf: ∀ o x, |(f o x).2| ≤ R := by
    rintro (_ | ⟨c, k⟩) x
    · simp only [f, Option.elim]
      split_ifs <;> simp
    · have := k.2
      fin_cases c <;> simp [f, InrD.signType, abs_le] <;> omega
  refine ⟨⟨Sum.elim (fun j => inlH n (p j)) fun _ => inr22 n, elimInr19, fun v => Sum.elim
    (fun j x d => (T j v (exNumRk n x) d, if v = 0 then -B.h j else 0)) fun o => signType8 (f o) v⟩, rfl, ?_, ?_, ?_, ?_⟩
  · rintro i (j | o) x
    · simp only [MaskedModel.term, InrD.term, Sum.elim_inl, hT, sum_mul, mul_assoc]
      refine sum_congr rfl fun d _ => congrArg _ ?_
      simp only [monoEqSm i (T ..), prod_mul_distrib]
      simp [Fin.prod_univ_four, monoEqSm2]
    · refine (inrEqMono i (f o) x).trans ?_
      rcases o with _ | d
      · exact (mono4 ..).trans (by rw [monoEqSm2]; exact mul_one _)
      · rfl
  · rintro (j | o)
    · have := hp j
      exact (add_le_add (inlLe _ false) (inlLe _ true)).trans (by simp only [cond5, cond]; omega)
    · simp [inrEqZero7]
  · rintro (j | o)
    · exact (inlCondEqZero _).le
    · exact inrLeMul5
  · rintro v (j | o) x d
    · have := hB.1 j
      simp only [Sum.elim_inl]
      split_ifs
      · rw [abs_le]; omega
      · simp
    · simp only [Sum.elim_inr, signType8]
      split_ifs
      exacts [hf _ _, by simp, by simp]
end mvPS6
end
end APF.DCB
end

/- P.M82510 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
namespace mvPS6
/-- 定义ackMem -/
abbrev ackMem {a:ℕ} (i:ℕ) (φ:(Fin a → F) → SignType × ℤ):Val :=
  { a := a, mat55 := Unit, var := fun _ => i, φ := fun _ => φ }
/-- 用2的幂控制idealEqLog -/
lemma smLePow15 {x w D s:ℕ} {A:Fin (x+1) → Fin 4 → (Fin w ⊕ addSg x w ⊕ Bool × addSg (x+1) w → F) → sm3}
    (G:Bool → (Fin 4 × addSg x w → F) → sm3) (h: ∀ c v y, idealEqLog D (A c v y) ≤ 2^(2*s)) (X) :
    idealEqLog D (sm252 A G X none) ≤ 2^(x+w+4*((x+1)*w)+8*s) := by
  have k: ∀ {ι:Type} [Fintype ι] (f:ι → sm3) (a b:ℕ), card ι ≤ 2^a → (∀ j, idealEqLog D (f j) ≤ 2^b) →
      idealEqLog D (∑ j, f j) ≤ 2^(a+b) := fun f a b h1 h2 => by
    refine (sumBd2 _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans ?_)
    rw [nsmul_eq_mul, pow_add, card_univ]
    gcongr
    exact_mod_cast h1
  rw [add_assoc, add_assoc, sm252, Option.elim]
  refine k _ x _ (by simpa using Nat.succ_le_of_lt x.lt_two_pow_self) fun c => ?_
  refine k _ w _ (by simp) fun θ => ?_
  refine k _ _ _ (by simp [← pow_mul, mul_comm]) fun u => (prodBd _ _).trans ?_
  refine (prod_le_prod₀ (fun v _ => valNN _ _) fun v _ => h c v _).trans_eq ?_
  simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  congr 1; ring
/-- 逐点得arHeights3 D i p x w s' -/
theorem saEmb [V:Val] {E mid6 Y Bl sa5:Type} [Fintype E] [Fintype Bl] [Fintype mid6] [Fintype sa5]
    {S:MaskedModel (sa5 → F) E mid6 Y} {x w N i D a σ Z s s':ℕ} {p:AMAlgD} {φ:(Fin a → F) → SignType × ℤ}
    (hφ:V.SrcIffTgt i φ) (hD: ∀ y, |(φ y).2| ≤ D) (hS: ∀ V i, V.SrcIffTgt i φ → S.MidMask V i)
    (Q:amAlg → mid6 → ℕ → Prop) (e:Bl × Y → addSg x w) (hw:0 < w) (hq:card Bl*card sa5+N ≤ w)
    (hm: ∀ cd:Bl → sa5 → F, wt (S.maskSm cd (some false))+wt (S.maskSm cd (some true)) ≤ x*w)
    (hN: ∀ cd:Bl → sa5 → F, S.IsAlgSubrCond (Q none) cd → wt (S.maskSm cd none) ≤ N)
    (h1:card Bl+1 ≤ Z) (h2:w ≤ Z) (h3:card (Bl × E)+(x+1)*w ≤ Z) (h4:card (Bl × E)+N ≤ Z)
    (hσ:Z ≤ 2^σ) (hs:10^6*(card mid6+1)*Z*(σ+2)^3 ≤ s) (hs':s ≤ s')
    (hp:x+w+4*((x+1)*w)+8*s ≤ p.m)
    (triA: ∀ X:Fin 4 × addSg x w → F, (∀ t, idealEqLog D (S.matNeAbs i (Q t) fun b v r => X (v, e (b, r))) ≤ 2^p.m) →
      ConstSaturation D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j))
        fun t => S.matNeAbs i (Q t) fun b v r => X (v, e (b, r))):arHeights3 D i p x w s' := by
  obtain ⟨q⟩:Nonempty (Bl × sa5 ⊕ Fin N ↪ Fin w) := Function.Embedding.nonempty_of_card_le (by simpa using hq)
  have ok:(ackMem i φ).SrLam D i (i+1) := fun _ => ⟨le_rfl, Nat.lt_succ_self _, hD⟩
  have le:(ackMem i φ).Le V := fun _ => hφ
  have fractionMap:S.MidMask (ackMem i φ) i := hS _ _ ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩
  have pAA: ∀ c v, @sm14 (ackMem i φ) _ s (S.ring i (Q none) q e c v) := fun c v =>
    @sm27 (ackMem i φ) _ _ _ _ (MaskedModel.smCard12 (V := ackMem i φ) fractionMap hw h1 h2 h3 h4 hσ c v) hs
  have morMvPolynomialGt: ∀ b, @sm14 (ackMem i φ) _ s fun X:Fin 4 × addSg x w → F =>
      S.matNeAbs i (Q (some b)) fun b v r => X (v, e (b, r)) := fun b => by
    let _ := ackMem i φ
    refine sm27 (smGtElim2 (MaskedModel.smGt23 (ι := Unit ⊕ Fin 4 × addSg x w) fractionMap (Q (some b))
      (y := fun X b v r => X (.inr (v, e (b, r)))) fun _ _ _ => CompH.exHt _) 0) (le_trans ?_ hs)
    have a1:(card mid6+1)*Z*1 ≤ (card mid6+1)*Z*(σ+2)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    have a2 := Nat.mul_le_mul_left (card mid6+2) h1
    rw [Fintype.card_prod Bl sa5]
    nlinarith [Nat.zero_le (card mid6*Z)]
  have up:(2:ℝ)^(2*s) ≤ 2^(2*s') := pow_le_pow_right₀ one_le_two (by omega)
  have hFnBd := fun c v y => @sm14.filterLeB (ackMem i φ) _ _ _ _ _ _ (pAA c v) ok y
  have real41 := fun b y => @sm14.filterLeB (ackMem i φ) _ _ _ _ _ _ (morMvPolynomialGt b) ok y
  refine ⟨S.ring i (Q none) q e, fun b X => S.matNeAbs i (Q (some b)) fun b v r => X (v, e (b, r)),
    fun c v => sm27 ((pAA c v).lift' le) hs', fun b => sm27 ((morMvPolynomialGt b).lift' le) hs',
    fun c v y => ⟨@sm14.epA (ackMem i φ) _ _ _ _ _ _ (pAA c v) ok y, (hFnBd c v y).trans up⟩, fun b y => (real41 b y).trans up,
    fun _ _ _ _ _ _ => MaskedModel.cId7, fun _ _ _ => MaskedModel.inrEqZero2 hm, fun X => ?_⟩
  have key:sm252 (S.ring i (Q none) q e) (fun b X => S.matNeAbs i (Q (some b)) fun b v r => X (v, e (b, r))) X =
      fun t => S.matNeAbs i (Q t) fun b v r => X (v, e (b, r)) := by
    funext t
    rcases t with _ | b
    exacts [MaskedModel.elimE36 hw hm hN X, rfl]
  rw [key]
  refine triA X fun t => ?_
  rcases t with _ | b
  · rw [← congrFun key none]
    exact (smLePow15 _ hFnBd X).trans (pow_le_pow_right₀ one_le_two hp)
  · exact (real41 b X).trans (pow_le_pow_right₀ one_le_two (by omega))
/-- 选取σ控制(σ+2)的幂 -/
lemma sqrtBd (x w:ℕ): ∃ σ, 8*(x+1)*w ≤ 2^σ ∧ (σ+2)^3 ≤ (x+6)^3*logAbs w := by
  refine ⟨3+x+(Nat.log 2 w+1), ?_, ?_⟩
  · rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 x.lt_two_pow_self) (Nat.lt_pow_succ_log_self one_lt_two w).le
  · rw [logAbs, ← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (x*Nat.log 2 w)]) 3
/-- 多项式估算证明logBd -/
lemma logBd {x x' b n m w:ℕ} (hb:11 ≤ b) (hn:6*(x+1)*b ≤ n) (hm:w = n*m) (hw:48*n ≤ w)
    (hx:x' ≤ x):0 < w ∧ 64*(x'*m) ≤ w ∧ ∃ κ, x'*m*(b+2)+8*(n*κ) ≤ w ∧ w ≤ 16*(n*κ) := by
  have n2A:66*(x+1) ≤ n := le_trans (by nlinarith) hn
  have toNNRealSubm:3*x'*(b+2) ≤ n := (Nat.mul_le_mul (show _ ≤ 3*(x+1) by omega) (show _ ≤ 2*b by omega)).trans
    (by linarith)
  have smSym := Nat.mul_le_mul_right m (show 64*x' ≤ n by omega)
  have smAux20 := Nat.mul_le_mul_right m toNNRealSubm
  have k1A := Nat.div_mul_le_self w (12*n)
  have k2A := Nat.lt_div_mul_add (a := w) (show 0 < 12*n by omega)
  exact ⟨by omega, by linarith, w/(12*n), by linarith, by linarith⟩
/-- 线性组合证C对和的封闭性 -/
lemma addBd315 {x C C' β N L V w:ℕ} (hC:1 ≤ C) (hC':32*(x+1)*(C+β) ≤ C') (h1:64*N ≤ w)
    (h2:w ≤ 16*L) (h3:V ≤ (C+β)*x*w):C*w/32+2*N ≤ C*L ∧ C'*w/32+V ≤ C'*L := by
  have c1 := Nat.div_mul_le_self (C*w) 32
  have c2 := Nat.div_mul_le_self (C'*w) 32
  have c3A := Nat.mul_le_mul_left C h2
  have ofNatH := Nat.mul_le_mul_left C' h2
  have ofNat2 := Nat.mul_le_mul_right w hC
  have dvdRflAlg := Nat.mul_le_mul_right w ((Nat.mul_le_mul_right _ (show 32*x ≤ _ by omega)).trans hC')
  exact ⟨by linarith, by linarith⟩
/-- 用积控制和 -/
lemma addBd385 {x x' w l K:ℕ} (hx:x' ≤ x) (hw:0 < w) (hl:0 < l) :
    x'+w+4*((x'+1)*w)+8*(K*w*l) ≤ (8*K+6*(x+1))*w*l := by
  have a1 := Nat.mul_le_mul_left (6*(x+1)*w) hl
  have a2 := Nat.mul_le_mul_right w hx
  have a3 := Nat.mul_le_mul_left x' hw
  nlinarith [Nat.zero_le (x*w)]
/-- 选取φ满足Val2 -/
theorem specHC.{u} {x C C' β n b J K:ℕ} {B:InrD (Fin 4 → Fin (2^n)) J (β*n)}
    (hG: ∀ j, ∃ p ≤ n, SignTypeH (curveSubm := fun _ => Fin (2^n)) resultantIffRoots ![p, p, n-p, n-p] (B.t j))
    (hB:B.Spec ((C+β)*n) (C'*n) (C*n) fun y => y 0 = y 2 ∧ y 1 = y 3) (hC:1 ≤ C)
    (hC':32*(x+1)*(C+β) ≤ C') (hb:11 ≤ b) (hn:6*(x+1)*b ≤ n)
    (hJA:card (BsA J (β*n)) ≤ 2^(b+2)) (hK:K = 48*10^6*(x+1)*(x+6)^3) :
    ∃ φ, Val2.{u} x (8*K+6*(x+1)) C C' β n φ := by
  obtain ⟨S, sf, st, smA, isUnitEqMul, mat54⟩ := exDenCof (R := (C+C'+β)*n) hG hB (Nat.mul_le_mul_right _ (by omega))
    ((add_mul ..).ge.trans (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨enc⟩:Nonempty (BsA J (β*n) ↪ (Fin (b+2) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin] using hJA)
  obtain ⟨dec, hd⟩: ∃ dec:(Fin (b+2) → F) → BsA J (β*n), ∀ s, dec (enc s) = s :=
    ⟨_, Function.leftInverse_invFun enc.injective⟩
  have n1:6*b ≤ n := le_trans (Nat.mul_le_mul_right _ (by omega)) hn
  obtain ⟨φ, f1, f2⟩ := MaskedModel.rkEqVal.{u} (S.encodeBd2 enc dec) (a := 8*n) (R := (C+C'+β)*n) (by simp; omega)
    (by simp; omega) fun v c y d => by
      simp only [MaskedModel.encodeBd2]
      split_ifs
      exacts [mat54 .., Int.natCast_nonneg _]
  refine ⟨φ, f1, fun V D i w x' hφ hD ⟨m, hm⟩ hw hx => ?_⟩
  obtain ⟨σ, s1, s2⟩ := sqrtBd x w
  obtain ⟨e⟩:Nonempty (Fin (x'*m) × Fin n ≃ addSg x' w) := Fintype.card_eq.1 (by simp [hm]; ring)
  obtain ⟨finsuppStrictBd, smSym, κ, k1A, k2A⟩ := logBd hb hn hm hw hx
  have w1A:x'*m*n = x'*w := by rw [hm]; ring
  have w2A:x'*w ≤ x*w := Nat.mul_le_mul_right _ hx
  have hValEqMax:card (Fin (x'*m) × snocLast n) = 6*(x'*w) := by simp [← w1A]; ring
  have mvPEval:8*(x+1)*w = 8*(x*w)+8*w := by ring
  refine saEmb (N := 8*(n*κ)) (Z := 8*(x+1)*w) (s := K*w*logAbs w)
    hφ (fun y => (f1 y).trans (by exact_mod_cast hD)) f2 (ElimCondL κ) e finsuppStrictBd (by simpa using k1A) (fun cd => ?_)
    (fun cd h => ?_) (by rw [Fintype.card_fin]; omega) (by omega) (by rw [hValEqMax, add_mul x']; omega)
    (by rw [hValEqMax]; omega) s1 ((Nat.mul_le_mul_left _ s2).trans_eq (by simp [hK]; ring)) (by gcongr; omega)
    (addBd385 hx finsuppStrictBd (Nat.pow_pos (by omega))) fun X h => ?_
  · rw [MaskedModel.maskEqMask, MaskedModel.maskEqMask, ← sum_add_distrib]
    exact (sum_le_card_nsmul _ _ n fun c _ => smA _).trans_eq (by simp [w1A])
  · have h':CharZero4 κ none fun c => dec (cd c) := (elimInrIff2 ..).1 (by simpa only [MaskedModel.IsAlgSubrCond, MaskedModel.encodeBd2, sf] using h)
    rw [MaskedModel.maskEqMask]
    refine (sum_le_sum fun c _ => isUnitEqMul (dec (cd c))).trans ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (isRightLeMul h')).trans_eq (by ring)
  have key: ∀ t, (S.encodeBd2 enc dec).matNeAbs i (ElimCondL κ t) (fun c v r => X (v, e (c, r))) = B.matNeAbs ((C+β)*n) (C'*n)
      i κ (fun y => y 0 = y 2 ∧ y 1 = y 3) (fun c v => exNumRk n fun r => X (v, e (c, r))) t := fun t => by
    rw [MaskedModel.encodeBdE _ hd]
    simp only [MaskedModel.matNeAbs, InrD.matNeAbs, st, MaskedModel.IsAlgSubrCond, sf, elimInrIff2]
  simp only [key] at h ⊢
  have dvdRflMk:(C+β)*n*(x'*m) ≤ (C+β)*x*w := by
    rw [mul_assoc, mul_assoc, mul_comm n, w1A]
    exact Nat.mul_le_mul_left _ w2A
  obtain ⟨c1, c2⟩ := addBd315 hC hC' smSym k2A dvdRflMk
  convert termSumA hB (by rwa [Fintype.card_fin, mul_assoc C]) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin, mul_assoc C']) _ h using 1
  simp only [(exNumRk n).injective.eq_iff, funext_iff, e.surjective.forall, Prod.forall, forall_and]
end mvPS6
end
end APF.DCB
end

/- P.M17604 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 选取n₀控制0 -/
theorem impMid (h:Perm2) (x:ℕ): ∃ n₀ β K:ℕ, 0 < K ∧ ∀ C C' n:ℕ, 1 ≤ C → 32*(x+1)*(C+β) ≤ C' →
    n₀*(C+C')^3 ≤ n → ∃ φ, Val2 x K C C' β n φ := by
  obtain ⟨n₁, β, H⟩ := h (6*(x+1)) (by omega)
  obtain ⟨b₀, hb⟩ := powGe (2*(6*(x+1))*β) 1
  refine ⟨n₁+6*(x+1)*(b₀+11), β, 8*(48*10^6*(x+1)*(x+6)^3)+6*(x+1), by omega,
    fun C C' n hC hC' hn => ?_⟩
  have h1:1 ≤ C' := le_trans (Nat.mul_pos (by omega) (by omega)) hC'
  have h2 := Nat.mul_le_mul_left (6*(x+1)*(b₀+11)) (Nat.pow_pos (n := 3) (show 0 < C+C' by omega))
  rw [add_mul] at hn
  obtain ⟨B, hG, hB⟩ := exValSpec (I := fun y:Fin 4 → Fin (2^n) => y 0 = y 2 ∧ y 1 = y 3)
    (H C C' n hC h1 (by omega)) (add_mul ..).le
  have h3:b₀+11 ≤ n/(6*(x+1)) := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; omega)
  refine mvPS6.specHC hG hB hC hC' (b := n/(6*(x+1))) (by omega) (Nat.mul_div_le ..) ?_ rfl
  have h4 := hb (n/(6*(x+1))) (by omega)
  have h5 := Nat.lt_mul_div_succ n (show 0 < 6*(x+1) by omega)
  generalize n/(6*(x+1)) = b at *
  have h6Aux:β*n ≤ 2*(6*(x+1))*β*b :=
    (Nat.mul_le_mul_left β (h5.le.trans (Nat.mul_le_mul_left _ (show b+1 ≤ 2*b by omega)))).trans_eq (by ring)
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, pow_add, pow_one] at h4 ⊢
  omega
end
end APF.DCB
end

/- P.M93054 -/
section
namespace APF.DCB.matSg
open Finset hPow7 Classical
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
variable [Val] {D i x w s:ℕ} {p:AMAlgD}
/-- 定义MatFail -/
abbrev MatFail (x w:ℕ) := (c:Fin (x+1)) → Fin 4 → (Fin w → F) → (addSg x w → F) → (addSg c w → F) →
  (addSg (x+1-c) w → F) → sm3
/-- 用求和定义hat -/
def hat (P:MatFail x w) (c:Fin (x+1)) (X:Fin 4 → addSg x w → F):sm3 :=
  ∑ θ, ∑ f₀, ∑ f₁, ∑ t₀, ∑ t₁,
    P c 0 θ (X 0) f₀ t₀*P c 1 θ (X 1) f₀ t₁*P c 2 θ (X 2) f₁ t₁*P c 3 θ (X 3) f₁ t₀
/-- sa3含P及G -/
structure sa3 (D i:ℕ) (p:AMAlgD) (x w s:ℕ) where
  P:MatFail x w
  G:Bool → (Fin 4 → addSg x w → F) → sm3
  addSg23: ∀ {ι:Type} [Nonempty ι] (c:Fin (x+1)) v {θ:(ι → F) → Fin w → F} {X:(ι → F) → addSg x w → F}
    {f:(ι → F) → addSg c w → F} {t:(ι → F) → addSg (x+1-c) w → F},
    (∀ k, CompH (θ · k)) → (∀ k, CompH (X · k)) → (∀ k, CompH (f · k)) → (∀ k, CompH (t · k)) →
    sg3 D i s fun z => P c v (θ z) (X z) (f z) (t z)
  hSmGt3: ∀ {ι:Type} b {X:(ι → F) → Fin 4 → addSg x w → F}, (∀ v k, CompH (X · v k)) → sm14 s fun z => G b (X z)
  hPowBd64: ∀ b X, idealEqLog D (G b X) ≤ 2^(2*s)
  triA: ∀ X, ConstSaturation D i p (X 0 = X 2 ∧ X 1 = X 3) fun st => st.elim (∑ c, hat P c X) (G · X)
/-- 构造sg3所需见证 -/
lemma sa3.sgGt (S:sa3 D i p x w s) {ι:Type} (b) {X:(ι → F) → Fin 4 → addSg x w → F}
    (h: ∀ v k, CompH (X · v k)):sg3 D i s fun z => S.G b (X z) :=
  ⟨S.hSmGt3 b h, fun z => ⟨(S.triA (X z)).epA (some b), S.hPowBd64 ..⟩⟩
omit [Val] in
/-- 由extendIdL推得suppEqP -/
lemma suppEqP {A B:Type} [Fintype A] [Fintype B] (e:A ↪ B) (H:(B → F) → sm3)
    (h: ∀ y, H y ≠ 0 → ∀ q, (¬ ∃ a, e a = q) → y q = 0): ∑ y, H y = ∑ y, H (Function.extend e y 0) := by
  rw [← extendIdL]
  refine sum_congr rfl fun y _ => ?_
  by_cases q:H y = 0
  · simp [q]
  · rw [one2 (h y q), one_mul]
omit [Val] in
/-- 按定义证明sumEqExtend2 -/
lemma sumEqExtend2 {A A' B:Type} [Fintype A] [Fintype A'] [Fintype B] (e:A ↪ B) (e':A' ↪ B)
    (H:(B → F) → (B → F) → (B → F) → (B → F) → sm3) (h: ∀ a b c d, H a b c d ≠ 0 →
      (∀ q, (¬ ∃ a, e a = q) → a q = 0 ∧ b q = 0) ∧ ∀ q, (¬ ∃ a, e' a = q) → c q = 0 ∧ d q = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, H a b c d = ∑ a, ∑ b, ∑ c, ∑ d, H (Function.extend e a 0) (Function.extend e b 0)
      (Function.extend e' c 0) (Function.extend e' d 0) := by
  have ex: ∀ {f:(B → F) → sm3}, ∑ y, f y ≠ 0 → ∃ y, f y ≠ 0 := fun h =>
    (exists_ne_zero_of_sum_ne_zero h).imp fun _ => And.right
  refine (suppEqP e _ fun a k q hq => ?_).trans (sum_congr rfl fun a _ => (suppEqP e _ fun b k q hq => ?_).trans
    (sum_congr rfl fun b _ => (suppEqP e' _ fun c k q hq => ?_).trans
    (sum_congr rfl fun c _ => suppEqP e' _ fun d k q hq => ((h _ _ _ _ k).2 q hq).2)))
  · obtain ⟨b, k⟩ := ex k; obtain ⟨c, k⟩ := ex k; obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).1 q hq).1
  · obtain ⟨c, k⟩ := ex k; obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).1 q hq).2
  · obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).2 q hq).1
omit [Val] in
/-- 分类，将α展开为求和 -/
lemma sum376 {α:Type} [Fintype α] (H:α → α → α → α → sm3) :
    ∑ u:Fin 4 → α, H (u 0) (u 1) (u 2) (u 3) = ∑ a, ∑ b, ∑ c, ∑ d, H a b c d := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun u => (u 0, u 1, u 2, u 3), fun q => ![q.1, q.2.1, q.2.2.1, q.2.2.2],
    fun u => by ext j:1; fin_cases j <;> rfl, fun _ => rfl⟩ _ _ fun _ => rfl
/-- 用prodMap定义lo -/
def lo (c:Fin (x+1)):addSg c w ↪ addSg (x+1) w :=
  (Fin.castLEEmb c.2.le).prodMap (.refl _)
/-- 给出二进循环条件 -/
def differentiableGtInt (c:Fin (x+1)):addSg (x+1-c) w ↪ addSg (x+1) w :=
  ⟨fun q => (⟨c+q.1, by omega⟩, q.2), fun q q' h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) h.2⟩
omit [Val] in
/-- 按定义得∃a,lo c a=q -/
lemma qE12 {c:Fin (x+1)} {q:addSg (x+1) w} (h:q.1.1 < c.1): ∃ a, lo c a = q := ⟨(⟨q.1, h⟩, q.2), rfl⟩
omit [Val] in
/-- 推出∃a,differentiableGtInt c a=q -/
lemma qE24 {c:Fin (x+1)} {q:addSg (x+1) w} (h: ¬ q.1.1 < c.1): ∃ a, differentiableGtInt c a = q :=
  ⟨(⟨q.1-c, by omega⟩, q.2), Prod.ext (Fin.ext (Nat.add_sub_cancel' (not_lt.1 h))) rfl⟩
omit [Val] in
/-- 二进循环中传递CompH条件 -/
lemma extendGt {α β ι:Type} [Nonempty ι] (e:α → β) {f:(ι → F) → α → F} (hf: ∀ k, CompH (f · k)) (b) :
    CompH fun z => Function.extend e (f z) 0 b := CompH.diteTrueFalseGt (fun _ => hf _) fun _ => .const _
/-- 逐项证sa3非空 -/
theorem sa73 (h:arHeights3 D i p x w s):Nonempty (sa3 D i p x w s) := by
  obtain ⟨A, G, hA, hG, hAuxBnd, real41, -, supp, triA⟩ := h
  let A' := fun c v θ X (f t:addSg (x+1) w → F) => A c v (Sum.elim θ (Sum.elim X fun q => cond q.1 t f q.2))
  have s0: ∀ c v θ X f t, A' c v θ X f t ≠ 0 → ∀ q, (¬ ∃ a, lo c a = q) → f q = 0 := fun c v θ X f t h q hq =>
    supp c v _ h false q (by simpa using mt qE12 hq)
  have s1: ∀ c v θ X f t, A' c v θ X f t ≠ 0 → ∀ q, (¬ ∃ a, differentiableGtInt c a = q) → t q = 0 := fun c v θ X f t h q hq =>
    supp c v _ h true q (by simpa using mt qE24 hq)
  refine ⟨fun c v θ X f t => A' c v θ X (Function.extend (lo c) f 0) (Function.extend (differentiableGtInt c) t 0),
    fun b X => G b fun q => X q.1 q.2, fun c v _ _ _ _ h1 h2 h3 h4 => sg3.comp ⟨hA c v, hAuxBnd c v⟩ ?_,
    fun b _ h => (hG b).comp fun q => h q.1 q.2, fun b X => real41 b _, fun X => ?_⟩
  · rintro (k | k | ⟨_ | _, k⟩)
    exacts [h1 k, h2 k, extendGt _ h3 k, extendGt _ h4 k]
  have := triA fun q => X q.1 q.2
  simp only [← funext_iff] at this
  convert this using 2 with st
  rcases st with _ | b
  swap; · rfl
  refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => ?_
  have e: ∀ u:Fin 4 → addSg (x+1) w → F, ∏ v, A c v (Sum.elim θ (Sum.elim (X v) fun q => u (condA2 v q.1) q.2)) =
      A' c 0 θ (X 0) (u 0) (u 2)*A' c 1 θ (X 1) (u 0) (u 3)*A' c 2 θ (X 2) (u 1) (u 3) *
        A' c 3 θ (X 3) (u 1) (u 2) := fun u => by
    have k: ∀ v, (fun q:Bool × addSg (x+1) w => u (condA2 v q.1) q.2) =
        fun q => cond q.1 (u (condA2 v true)) (u (condA2 v false)) q.2 := fun v => funext fun ⟨b, k⟩ => by cases b <;> rfl
    simp only [k, Fin.prod_univ_four]
    rfl
  simp only [e]
  rw [sum376 fun a b c' d => A' c 0 θ (X 0) a c'*A' c 1 θ (X 1) a d*A' c 2 θ (X 2) b d*A' c 3 θ (X 3) b c',
    sumEqExtend2 (lo c) (differentiableGtInt c) _ fun a b c' d h => ?_]
  simp only [ne_eq, mul_eq_zero, not_or] at h
  exact ⟨fun q hq => ⟨s0 _ _ _ _ _ _ h.1.1.1 q hq, s0 _ _ _ _ _ _ h.2 q hq⟩,
    fun q hq => ⟨s1 _ _ _ _ _ _ h.2 q hq, s1 _ _ _ _ _ _ h.1.2 q hq⟩⟩
end
end APF.DCB.matSg
end

/- P.M61814 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
/-- 要求a (.inl c)=adjTop (s=some c) -/
def Inl2 {R:Type} (a:Bool ⊕ R → F) (s:amAlg):Prop := ∀ c, a (.inl c) = adjTop (s = some c)
/-- 将a (.inl c)代入wt -/
def hvAux {R:Type} (a:Bool ⊕ R → F):ℕ := wt fun c => a (.inl c)
/-- 要求存在A满足有界条件 -/
def AddSm (D i:ℕ) (p:AMAlgD) (x x' w s:ℕ):Prop :=
  ∃ A:Bool → (((Bool ⊕ Fin (2*x+1)) ⊕ (Bool ⊕ Fin (2*x+1)) × Fin w) ⊕ Bool × addSg x' w → F) → sm3,
  (∀ b, sm14 s (A b)) ∧ (∀ b y, CoeffSupp i (i+1) (A b y) ∧ idealEqLog D (A b y) ≤ 2^(2*s)) ∧
  (∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → (∀ j k, a j = 0 → θ (j, k) = 0) ∧ hvAux a ≤ 1) ∧
  (∀ y:Bool × Bool × addSg x' w → F, ConstSaturation D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, adjTop (Inl2 a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))) ∧
  ∀ a, CutWt (fun q:Bool × Bool × addSg x' w => q.2.1) (2*(x'*w)+4*w-wt a*w+(2*x+2)*w*hvAux a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))
/-- 用布尔值定义sm7 -/
abbrev sm7 (x w:ℕ) := Bool × Σ c:Fin (x+2), addSg c w
/-- 要求存在A满足有界条件 -/
def AddSm3 (D i:ℕ) (p:AMAlgD) (x w s:ℕ):Prop :=
  ∃ A:Bool → ((((Bool ⊕ Fin (x+1)) ⊕ Bool × Fin (x+2)) ⊕ (Bool ⊕ Fin (x+1)) × Fin w) ⊕
    (addSg x w ⊕ sm7 x w) ⊕ Bool × addSg x w → F) → sm3,
  (∀ b, sm14 s (A b)) ∧ (∀ b y, CoeffSupp i (i+1) (A b y) ∧ idealEqLog D (A b y) ≤ 2^(2*s)) ∧
  (∀ u y t t', A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))) ∧
  (∀ b a m θ y σ t, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
    (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
    (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ hvAux a ≤ 1 ∧ wt a ≤ 1+(x+1)*hvAux a) ∧
  (∀ (y:Bool → addSg x w → F) t, ConstSaturation D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st =>
    ∑ a, adjTop (Inl2 a st) * ∑ m, ∑ θ, ∑ σ,
      ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))) ∧
  ∀ h a m, CutWt (Sum.elim (fun q:Bool × (addSg x w ⊕ sm7 x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h)
      fun q:Bool × addSg x w => q.1 == h)
    (x*w - ∑ c:Fin (x+2), (if m (h, c) = 1 then (c.1*w:ℝ) else 0)+2*w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))
end
end APF.DCB
end

/- P.M22134 -/
section
namespace APF.DCB.matSg
open Finset hPow7 Classical
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
variable [Val] {R J K M A ι Λ:Type} {D i w s:ℕ}
omit [Val] in
/-- 用p刻画(adjTop p:F)=1 -/
lemma pIff2 {p:Prop}:(adjTop p:F) = 1 ↔ p := by by_cases q:p <;> simp [q]
omit [Val] in
/-- 分类证adjTop p:F为零的判据 -/
lemma iffR {p:Prop}:(adjTop p:F) = 0 ↔ ¬ p := by by_cases q:p <;> simp [q]
/-- 按左右分支定义elim36 -/
def elim36 (t:amAlg) (e:J → R):Bool ⊕ R → F := Sum.elim (fun c => adjTop (t = some c)) fun r => adjTop (∃ j, e j = r)
omit [Val] in
/-- 改写得Inl2 (elim36 t e) t'↔t=t' -/
lemma elimIff3 {t t':amAlg} {e:J → R}:Inl2 (elim36 t e) t' ↔ t = t' := by
  refine ⟨fun h => ?_, fun h c => h ▸ rfl⟩
  have k: ∀ c, t = some c ↔ t' = some c := fun c => by
    rw [← pIff2 (p := t = some c), ← pIff2 (p := t' = some c), ← h c]; rfl
  rcases t with _ | c
  · rcases t' with _ | c
    exacts [rfl, (k c).2 rfl]
  · exact ((k c).1 rfl).symm
omit [Val] in
/-- 改写得t=t' -/
lemma tId4 {J':Type} {t t':amAlg} {e:J → R} {e':J' → R} (h:elim36 t e = elim36 t' e'):t = t' :=
  (elimIff3 (e := e)).1 (by rw [h]; exact elimIff3.2 rfl)
omit [Val] in
/-- 化简得hvAux (elim36 none e)=0 -/
lemma elimEqZero3 (e:J → R):hvAux (elim36 none e) = 0 := by simp [hvAux, wt, elim36]
omit [Val] in
/-- 化简得hvAux (elim36 (some b) e)=1 -/
lemma elimEqOne (b:Bool) (e:J → R):hvAux (elim36 (some b) e) = 1 := by
  simp [hvAux, wt, elim36, pIff2, filter_eq]
omit [Val] in
/-- 用外延性，将wt化为和 -/
lemma elimE10 [Fintype R] [Fintype J] (t:amAlg) {e:J → R} (he:e.Injective) :
    wt (elim36 t e) = hvAux (elim36 t e)+card J := by
  have: #{r | ∃ j, e j = r} = card J := by
    rw [← card_univ, ← card_image_of_injective univ he]; congr 1; ext; simp
  rw [hvAux, wt, wt, ← this, card_filter, card_filter, card_filter, Fintype.sum_sum_type]
  simp only [elim36, Sum.elim_inr, pIff2]
/-- 要求θ q=0 -/
def IsLeftH (a:Bool ⊕ R → F) (θ:(Bool ⊕ R) × Fin w → F):Prop := ∀ q, a q.1 = 0 ∨ q.1.isLeft → θ q = 0
/-- 由单调性验证sg3 -/
lemma sgGt2 [Fintype R] {a:(ι → F) → Bool ⊕ R → F} {θ:(ι → F) → (Bool ⊕ R) × Fin w → F} (ha: ∀ k, CompH (a · k))
    (hθ: ∀ k, CompH (θ · k)):sg3 D i ((2+card R)*w) fun z => adjTop (IsLeftH (a z) (θ z)) :=
  .fderivBd ((smGt fun q => smGt2 (ha q.1) (hθ q) (hθ q) fun a b _ => a = 0 ∨ q.1.isLeft → b = 0).mono (by simp)
    fun _ => rfl)
/-- 通过θ构造inr2 -/
def inr2 (e:J → R) (θ:(Bool ⊕ R) × Fin w → F) (q:J × Fin w):F := θ (.inr (e q.1), q.2)
omit [Val] in
/-- 由sum_congr推得elimEqSum -/
lemma elimEqSum [Fintype R] [Fintype J] (t:amAlg) {e:J → R} (he:e.Injective) (H:(J × Fin w → F) → sm3) :
    ∑ θ, adjTop (IsLeftH (elim36 t e) θ)*H (inr2 e θ) = ∑ z, H z := by
  rw [← range6 0 (fun q:J × Fin w => ((.inr (e q.1), q.2):(Bool ⊕ R) × Fin w))
    fun q q' h => Prod.ext (he (by simpa using congrArg Prod.fst h)) (Prod.ext_iff.1 h).2]
  refine sum_congr rfl fun θ _ => congrArg (· * _) (propextExactsEq (forall_congr' ?_))
  rintro ⟨c | r, k⟩ <;> simp [elim36, iffR]
/-- 用求和定义comapEqVal -/
def comapEqVal [Fintype M] (maskSm:M → K → F) (a:K → F) (B:M → sm3):sm3 := ∑ m, adjTop (a = maskSm m)*B m
section
variable [Fintype M] {maskSm:M → K → F} {a:K → F} {B:M → sm3}
omit [Val] in
/-- 将comapEqVal值化为B m -/
lemma maskSmE (h:maskSm.Injective) (m:M):comapEqVal maskSm (maskSm m) B = B m := by
  simp only [comapEqVal, h.eq_iff, sumEqP]
omit [Val] in
/-- 选取m使a=maskSm m -/
lemma aEqSm (h:comapEqVal maskSm a B ≠ 0): ∃ m, a = maskSm m :=
  (exists_ne_zero_of_sum_ne_zero h).imp fun _ k => prodIndep (left_ne_zero_of_mul k.2)
/-- 由单调性传递sg3条件 -/
lemma sgGtSm [Fintype K] {a:(ι → F) → K → F} {B:(ι → F) → M → sm3} (ha: ∀ k, CompH (a · k))
    (h: ∀ m, sg3 D i s (B · m)) :
    sg3 D i (card M*(card M+11+10*(card K+s))+11) fun z => comapEqVal maskSm (a z) (B z) :=
  .xGtCols fun m => (sg3.fderivBd ((smGt fun k => smGt2 (ha k) (ha k) (ha k) fun u _ _ => u = maskSm m k).mono (by simp)
    fun _ => propextExactsEq funext_iff.symm)).mul (h m)
omit [Val] in
/-- 反证得∑a,f a=∑m,f (maskSm m) -/
lemma sumEqMaskSm [Fintype K] (h:maskSm.Injective) {f:(K → F) → sm3} (hf: ∀ a, f a ≠ 0 → ∃ m, a = maskSm m) :
    ∑ a, f a = ∑ m, f (maskSm m) :=
  (Fintype.sum_of_injective maskSm h _ _ (fun a ha => by_contra fun k => ha ((hf a k).imp fun _ => Eq.symm))
    fun _ => rfl).symm
end
omit [Val] in
/-- 将二重和写作t.elim值 -/
lemma sumEqElim2 {n:ℕ} (t:amAlg) (f:Fin n → sm3) (g:Bool → sm3) :
    ∑ c, adjTop (none = t)*f c + ∑ b, adjTop (some b = t)*g b = t.elim (∑ c, f c) g := by
  rcases t with _ | _ | _ <;> simp
section
variable {sd:Λ → Bool} {b:ℝ}
omit [Val] in
/-- 化简证求和保持CutWt -/
lemma cutGtSum [Fintype A] {T:(A → F) → (Λ → F) → sm3} (h: ∀ u, CutWt sd b (T u)) :
    CutWt sd (b+card A) fun x => ∑ u, T u x := CutWt.algMapIff (by simp) h
omit [Val] in
/-- 由同余性验证CutWt -/
lemma cutWtGt4 (r:A → Λ) (p:Bool) (hr: ∀ a, sd (r a) = p) (T:(A → F) → sm3) :
    CutWt sd 0 fun x => T fun a => x (r a) := .detLog p fun _ _ h => congrArg T (funext fun a => h _ (hr a))
omit [Val] in
/-- 由同余性验证CutWt -/
lemma cutWtGt3 {A':Type} (r:A → Λ) (r':A' → Λ) (p:Bool) (hr: ∀ a, sd (r a) = p) (hr': ∀ a, sd (r' a) = p)
    (T:(A → F) → (A' → F) → sm3):CutWt sd 0 fun x => T (fun a => x (r a)) fun a => x (r' a) :=
  .detLog p fun _ _ h => congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a))
omit [Val] in
/-- 由同余性验证CutWt -/
lemma cutGtR {A' A'':Type} (r:A → Λ) (r':A' → Λ) (r'':A'' → Λ) (p:Bool) (hr: ∀ a, sd (r a) = p)
    (hr': ∀ a, sd (r' a) = p) (rA3: ∀ a, sd (r'' a) = p) (T:(A → F) → (A' → F) → (A'' → F) → sm3) :
    CutWt sd 0 fun x => T (fun a => x (r a)) (fun a => x (r' a)) fun a => x (r'' a) :=
  .detLog p fun _ _ h => congr (congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a)))
    (funext fun a => h _ (rA3 a))
omit [Val] in
/-- 由单调性传递CutWt条件 -/
lemma cutWtGt2 [Fintype A] (r:A → Λ) (p:Bool) (hr: ∀ a, sd (r a) = p) {T:(A → F) → (Λ → F) → sm3}
    (h: ∀ u, CutWt sd 0 (T u)):CutWt sd (card A) fun x => T (fun a => x (r a)) x :=
  ((cutGtSum fun u => (cutWtGt4 r p hr fun v => adjTop (u = v)).mul (h u)).mono (by simp)).congr fun x =>
    (sum4 _ (T · x)).symm
end
end
end APF.DCB.matSg
end

/- P.M50888 -/
section
namespace APF.DCB.matSg
open Finset hPow7 Classical
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
variable [Val] {D i x w s:ℕ} {p:AMAlgD} {ι:Type}
/-- 用向量定义addSg41 -/
def addSg41 (y:Bool → addSg x w → F) (t:Bool × addSg x w → F):Fin 4 → addSg x w → F :=
  ![y false, fun q => t (false, q), y true, fun q => t (true, q)]
/-- 由cond构造sm371 -/
def sm371 (S:sa3 D i p x w s) (c:Fin (x+1)) (b:Bool) (θ:Unit × Fin w → F) (y:addSg x w → F)
    (f₁:addSg c w → F) (t₁:addSg (x+1-c) w → F) (t:Bool × addSg x w → F):sm3 :=
  cond b (S.P c 2 (fun k => θ ((), k)) y f₁ t₁) (∑ f₀, ∑ t₀, S.P c 0 (fun k => θ ((), k)) y f₀ t₀ *
    S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀)
/-- 由cond构造sm479 -/
def sm479 (S:sa3 D i p x w s) (h b:Bool) (z y:addSg x w → F) (t:Bool × addSg x w → F):sm3 :=
  cond b (adjTop (z = y)) (S.G h ![y, fun q => t (false, q), z, fun q => t (true, q)])
variable (S:sa3 D i p x w s)
/-- 多项式估算验证sg3 -/
lemma sgGtSm2 [Nonempty ι] (hs:w ≤ s) (c:Fin (x+1)) (b:Bool) {θ:(ι → F) → Unit × Fin w → F}
    {y:(ι → F) → addSg x w → F} {f₁:(ι → F) → addSg c w → F} {t₁:(ι → F) → addSg (x+1-c) w → F}
    {t:(ι → F) → Bool × addSg x w → F} (hθ: ∀ k, CompH (θ · k)) (hy: ∀ k, CompH (y · k)) (hf: ∀ k, CompH (f₁ · k))
    (ht₁: ∀ k, CompH (t₁ · k)) (ht: ∀ k, CompH (t · k)) :
    sg3 D i ((x+4)*s) fun u => sm371 S c b (θ u) (y u) (f₁ u) (t₁ u) (t u) := by
  cases b
  swap
  · exact (S.addSg23 c 2 (fun _ => hθ _) hy hf ht₁).mono (by nlinarith) fun _ => rfl
  let κ := (ι ⊕ addSg c w) ⊕ addSg (x+1-c) w
  let r:ι → κ := fun j => .inl (.inl j)
  have v0: ∀ q:addSg c w, CompH fun u:κ → F => u (.inl (.inr q)) := fun _ => .exHt _
  have v1: ∀ q:addSg (x+1-c) w, CompH fun u:κ → F => u (.inr q) := fun _ => .exHt _
  refine (((S.addSg23 c 0 (fun k => (hθ ((), k)).suppAlg r) (fun k => (hy k).suppAlg r) v0 v1).mul
    (S.addSg23 c 1 (fun k => (hθ ((), k)).suppAlg r) (fun k => (ht (false, k)).suppAlg r) v0 fun k => (ht₁ k).suppAlg r)).mul
    (S.addSg23 c 3 (fun k => (hθ ((), k)).suppAlg r) (fun k => (ht (true, k)).suppAlg r) (fun k => (hf k).suppAlg r)
      v1)).mprA.mprA.mono ?_ fun _ => rfl
  have:(c+(x+1-c))*w ≤ (x+1)*s := Nat.mul_le_mul (by omega) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith
/-- 分类证多项式估算验证sg3 -/
lemma subgpGtSubm (hs:w ≤ s) (h b:Bool) {z y:(ι → F) → addSg x w → F} {t:(ι → F) → Bool × addSg x w → F}
    (hz: ∀ k, CompH (z · k)) (hy: ∀ k, CompH (y · k)) (ht: ∀ k, CompH (t · k)) :
    sg3 D i ((x+4)*s) fun u => sm479 S h b (z u) (y u) (t u) := by
  cases b
  · refine (S.sgGt h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, ht _, hz _, ht _]
  · refine (sg3.fderivBd (smGt8 hz hy)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left x hs]
/-- 逐项，把和式化为hat -/
lemma smEqSg3 (c:Fin (x+1)) (y:Bool → addSg x w → F) (t:Bool × addSg x w → F) :
    ∑ θ, ∑ f₁, ∑ t₁, ∏ b, sm371 S c b θ (y b) f₁ t₁ t = hat S.P c (addSg41 y t) := by
  refine Fintype.sum_equiv ((Equiv.uniqueProd (Fin w) Unit).arrowCongr (.refl F)) _ _ fun θ => ?_
  simp only [Fintype.prod_bool, sm371, cond, mul_sum]
  refine Eq.trans (sum_congr rfl fun f₁ _ => sum_comm.trans (sum_congr rfl fun f₀ _ => sum_comm)) (sum_comm.trans ?_)
  refine sum_congr rfl fun f₀ _ => sum_congr rfl fun f₁ _ => sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  exact (mul_assoc ..).symm.trans (congrArg (· * _) (mul_comm ..))
/-- 将求和化为S.G h (addSg41 y t) -/
lemma smEqSg5 (h:Bool) (y:Bool → addSg x w → F) (t:Bool × addSg x w → F) :
    ∑ z, ∏ b, sm479 S h b z (y b) t = S.G h (addSg41 y t) := by
  simp only [Fintype.prod_bool, sm479, cond, sum4]
  rfl
/-- 由cond构造idlInc -/
def idlInc (c:Fin (x+1)) (h:Bool):Fin (x+2) := cond h ⟨c, by omega⟩ ⟨x+1-c, by omega⟩
/-- 给出二进循环条件 -/
def idealIsDisjoint (c:Fin (x+1)) (q:Bool × Fin (x+2)):F := adjTop (idlInc c q.1 = q.2)
/-- 要求σ q=0 -/
def IsDisjointCenters (m:Bool × Fin (x+2) → F) (σ:sm7 x w → F):Prop := ∀ q:sm7 x w, m (q.1, q.2.1) = 0 → σ q = 0
/-- 定义dep11 -/
def dep11 (c:Fin (x+1)) (q:addSg c w):sm7 x w := (true, ⟨idlInc c true, q⟩)
/-- 定义sm422 -/
def sm422 (c:Fin (x+1)) (q:addSg (x+1-c) w):sm7 x w := (false, ⟨idlInc c false, q⟩)
omit [Val] in
/-- 逐项，将积展开为二重和 -/
lemma elimEqCard2 (c:Fin (x+1)) (H:(addSg c w → F) → (addSg (x+1-c) w → F) → sm3) :
    ∑ σ:sm7 x w → F, adjTop (IsDisjointCenters (idealIsDisjoint c) σ)*H (fun q => σ (dep11 c q)) (fun q => σ (sm422 c q)) =
      ∑ f, ∑ t, H f t := by
  have inj:(Sum.elim (dep11 c) (sm422 c):_ → sm7 x w).Injective := by
    rintro (q | q) (q' | q') h
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).1
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
  have := range6 0 _ inj fun u => H (fun q => u (.inl q)) fun q => u (.inr q)
  rw [inlEqSum] at this
  refine Eq.trans (sum_congr rfl fun σ _ => congrArg (· * _) (propextExactsEq (forall_congr' ?_))) this
  rintro ⟨h, c', q⟩
  refine imp_congr_left (iffR.trans (not_congr ⟨fun e => ?_, ?_⟩))
  · dsimp only at e
    subst e
    cases h
    exacts [⟨.inr q, rfl⟩, ⟨.inl q, rfl⟩]
  · rintro ⟨k | k, e⟩ <;> cases e <;> rfl
omit [Val] in
/-- 将积写作r值 -/
lemma isDisjointEqR (r:sm3): ∑ σ:sm7 x w → F, adjTop (IsDisjointCenters 0 σ)*r = r := by
  simp only [IsDisjointCenters, Pi.zero_apply, forall_const, ← funext_iff, sum4]
omit [Val] in
/-- 以乘2的积约束基数 -/
lemma cardLeAdd13:card (sm7 x w) ≤ 2*((x+2)*((x+2)*w)) := by
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ _ fun c _ => Nat.mul_le_mul_right w c.2.le).trans_eq (by simp))
/-- 按左右分支定义elimLast2 -/
def elimLast2:Fin (x+1) ⊕ Bool → (Bool ⊕ Fin (x+1)) ⊕ Bool × Fin (x+2) → F :=
  Sum.elim (fun c => Sum.elim (elim36 none fun _:Unit => Fin.last x) (idealIsDisjoint c))
    fun h => Sum.elim (elim36 (some h) Fin.castSucc) 0
omit [Val] in
/-- 逐点得a=a'∧b=b' -/
lemma aE87 {A B:Type} {a a':A → F} {b b':B → F} (h:Sum.elim a b = Sum.elim a' b'):a = a' ∧ b = b' :=
  ⟨funext fun j => congrFun h (.inl j), funext fun j => congrFun h (.inr j)⟩
omit [Val] in
/-- 用外延性证明elimLast -/
lemma elimLast:(elimLast2 (x := x)).Injective := by
  rintro (c | h) (c' | h') k
  · have := pIff2.1 ((congrFun (aE87 k).2 (true, idlInc c true)).symm.trans (one2 rfl))
    exact congrArg _ (Fin.ext (congrArg Fin.val this).symm)
  · cases tId4 (aE87 k).1
  · cases tId4 (aE87 k).1
  · cases tId4 (aE87 k).1; rfl
/-- 用积定义sm511 -/
def sm511 (b:Bool) (u:(Bool ⊕ Fin (x+1)) ⊕ Bool × Fin (x+2) → F) (θ:(Bool ⊕ Fin (x+1)) × Fin w → F)
    (y:addSg x w → F) (σ:sm7 x w → F) (t:Bool × addSg x w → F):sm3 :=
  adjTop (IsLeftH (fun j => u (.inl j)) θ)*adjTop (IsDisjointCenters (fun j => u (.inr j)) σ)*comapEqVal elimLast2 u
    (Sum.elim (fun c => sm371 S c b (inr2 (fun _ => Fin.last x) θ) y (fun q => σ (dep11 c q)) (fun q => σ (sm422 c q)) t)
      fun h => sm479 S h b (inr2 Fin.castSucc θ) y t)
/-- 构造IsLeftH所需见证 -/
lemma inlEqLast {b u θ y σ t} (h:sm511 S b u θ y σ t ≠ 0) :
    IsLeftH (fun j => u (.inl j)) θ ∧ IsDisjointCenters (fun j => u (.inr j)) σ ∧ ∃ m, u = elimLast2 m :=
  ⟨prodIndep (left_ne_zero_of_mul (left_ne_zero_of_mul h)), prodIndep (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    aEqSm (right_ne_zero_of_mul h)⟩
variable (y:Bool → addSg x w → F) (σ:Bool → sm7 x w → F) (t:Bool × addSg x w → F)
/-- 逐项，把求和化为积 -/
lemma smEqIsCenters2 (c): ∑ θ, ∏ b, sm511 S b (elimLast2 (.inl c)) θ (y b) (σ b) t =
    (∏ b, adjTop (IsDisjointCenters (idealIsDisjoint c) (σ b))) *
      ∑ θ, ∏ b, sm371 S c b θ (y b) (fun q => σ b (dep11 c q)) (fun q => σ b (sm422 c q)) t := by
  rw [← elimEqSum (R := Fin (x+1)) none (e := fun _:Unit => Fin.last x) fun _ _ _ => rfl, mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [sm511, maskSmE elimLast, prod_mul_distrib, prodId (X := Bool) fun _ => IsLeftH _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)
/-- 逐项，把求和化为积 -/
lemma smEqIsCenters (h): ∑ θ, ∏ b, sm511 S b (elimLast2 (.inr h)) θ (y b) (σ b) t =
    (∏ b, adjTop (IsDisjointCenters 0 (σ b)))*S.G h (addSg41 y t) := by
  rw [← smEqSg5, ← elimEqSum (some h) (Fin.castSucc_injective x), mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [sm511, maskSmE elimLast, prod_mul_distrib, prodId (X := Bool) fun _ => IsLeftH _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)
/-- 逐项，把和式化为m.elim -/
lemma smEqElim9 (m): ∑ θ, ∑ σ, ∏ b, sm511 S b (elimLast2 m) θ (y b) σ t =
    m.elim (hat S.P · (addSg41 y t)) (S.G · (addSg41 y t)) := by
  rw [sum_comm]
  rcases m with c | h
  · simp only [smEqIsCenters2 S y (fun _ => _), prodId, forall_const]
    rw [elimEqCard2 c fun f₁ t₁ => ∑ θ, ∏ b, sm371 S c b θ (y b) f₁ t₁ t, Sum.elim_inl, ← smEqSg3]
    exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  · simp only [smEqIsCenters S y (fun _ => _), prodId, forall_const, isDisjointEqR, Sum.elim_inr]
/-- 按左右分支定义addSgSm2 -/
abbrev addSgSm2 (x w:ℕ) (h:Bool):Bool × (addSg x w ⊕ sm7 x w) ⊕ Bool × addSg x w → Bool :=
  Sum.elim (fun q => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h) fun q => q.1 == h
omit [Val] in
/-- 由单调性验证CutWt -/
lemma cutGtIsDisjoint (h:Bool) (m:Bool × Fin (x+2) → F) :
    CutWt (addSgSm2 x w h) 0 fun Y => ∏ b, adjTop (IsDisjointCenters m fun q => Y (.inl (b, .inr q))) :=
  ((CutWt.inlMemInr fun b => CutWt.inlMemInr fun q:sm7 x w => cutWtGt4 (fun _:Unit => .inl (b, .inr q)) _ (fun _ => rfl)
    fun u => adjTop (m (q.1, q.2.1) = 0 → u () = 0)).mono (by simp)).congr fun Y => by simp only [prodId, IsDisjointCenters]
/-- 用sum_congr推出CutWt -/
lemma cutGtSm4 (h:Bool) (c:Fin (x+1)):CutWt (addSgSm2 x w h) ((x+1-idlInc c h)*w+w) fun Y =>
    ∑ θ, ∏ b, sm371 S c b θ (fun q => Y (.inl (b, .inl q))) (fun q => Y (.inl (b, .inr (dep11 c q))))
      (fun q => Y (.inl (b, .inr (sm422 c q)))) fun q => Y (.inr q) := by
  refine (cutGtSum (b := (x+1-idlInc c h)*w) fun θ => ?_).mono (by simp)
  let P := fun v => S.P c v fun k => θ ((), k)
  have k2A := cutGtR (sd := addSgSm2 x w h) (fun q => .inl (true, .inl q)) (fun q => .inl (true, .inr (dep11 c q)))
    (fun q => .inl (true, .inr (sm422 c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (P 2)
  cases h
  · have k1A := fun f₀ => cutWtGt3 (sd := addSgSm2 x w false) (fun q => .inr (false, q))
      (fun q => .inl (false, .inr (sm422 c q))) true (fun _ => rfl) (fun _ => rfl) fun X t₁ => P 1 X f₀ t₁
    have hKey4 := fun f₀ => cutGtR (sd := addSgSm2 x w false) (fun q => .inl (false, .inl q))
      (fun q => .inr (true, q)) (fun q => .inl (false, .inr (dep11 c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₃ f₁ => ∑ t₀, P 0 X₀ f₀ t₀*P 3 X₃ f₁ t₀
    refine ((k2A.mul (cutGtSum fun f₀ => (k1A f₀).mul (hKey4 f₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [idlInc, Nat.cast_sub c.2.le]
    · refine (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_congr rfl fun f₀ _ => ?_))
      rw [mul_sum]
      exact sum_congr rfl fun t₀ _ => (mul_assoc ..).trans (mul_left_comm ..)
  · have k3 := fun t₀ => cutWtGt3 (sd := addSgSm2 x w true) (fun q => .inr (true, q))
      (fun q => .inl (false, .inr (dep11 c q))) true (fun _ => rfl) (fun _ => rfl) fun X f₁ => P 3 X f₁ t₀
    have hInl16 := fun t₀ => cutGtR (sd := addSgSm2 x w true) (fun q => .inl (false, .inl q))
      (fun q => .inr (false, q)) (fun q => .inl (false, .inr (sm422 c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₁ t₁ => ∑ f₀, P 0 X₀ f₀ t₀*P 1 X₁ f₀ t₁
    refine ((k2A.mul (cutGtSum fun t₀ => (hInl16 t₀).mul (k3 t₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [idlInc, Nat.cast_sub c.2.le]
    · exact (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_comm.trans (sum_congr rfl fun t₀ _ => (sum_mul ..).symm)))
omit [Val] in
/-- 用k推出CutWt -/
lemma cutGtSg (h:Bool) (G:(Fin 4 → addSg x w → F) → sm3):CutWt (addSgSm2 x w h) (x*w) fun Y =>
    G (addSg41 (fun b q => Y (.inl (b, .inl q))) fun q => Y (.inr q)) := by
  have k := fun (T:(addSg x w → F) → (Bool × addSg x w → F) → (addSg x w → F) → sm3) =>
    (cutWtGt2 (sd := addSgSm2 x w h) (fun q => .inr (h, q)) true (fun _ => by simp) fun u =>
      cutWtGt3 (fun q:Bool × addSg x w => .inl (q.1, .inl q.2)) (fun q => .inr (!h, q)) false (fun _ => rfl)
        (fun _ => by simp) (T u)).mono (b' := x*w) (by simp)
  cases h
  · exact k fun u y v => G ![fun q => y (false, q), u, fun q => y (true, q), v]
  · exact k fun u y v => G ![fun q => y (false, q), v, fun q => y (true, q), u]
/-- 多项式估算验证sg3 -/
lemma sgGtSm5 [Nonempty ι] (hs:w ≤ s) (b:Bool) {u:(ι → F) → (Bool ⊕ Fin (x+1)) ⊕ Bool × Fin (x+2) → F}
    {θ:(ι → F) → (Bool ⊕ Fin (x+1)) × Fin w → F} {y:(ι → F) → addSg x w → F} {σ:(ι → F) → sm7 x w → F}
    {t:(ι → F) → Bool × addSg x w → F} (hu: ∀ k, CompH (u · k)) (hθ: ∀ k, CompH (θ · k)) (hy: ∀ k, CompH (y · k))
    (hσ: ∀ k, CompH (σ · k)) (ht: ∀ k, CompH (t · k)) :
    sg3 D i (1000*(x+2)^2*(s+1)) fun z => sm511 S b (u z) (θ z) (y z) (σ z) (t z) := by
  refine (((sgGt2 (fun j => hu (.inl j)) hθ).mul (sg3.fderivBd (smGt fun q:sm7 x w =>
    smGt2 (hu (.inr (q.1, q.2.1))) (hσ q) (hσ q) fun a b _ => a = 0 → b = 0))).mul
    (sgGtSm (s := (x+4)*s) hu ?_)).mono ?_ fun _ => rfl
  · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [sgGtSm2 S hs c b (fun _ => hθ _) hy (fun _ => hσ _) (fun _ => hσ _) ht,
      subgpGtSubm S hs h b (fun _ => hθ _) hy ht]
  · have h1 := (cardLeAdd13 (x := x) (w := w)).trans (by gcongr:_ ≤ 2*((x+2)*((x+2)*s)))
    have h2 := Nat.mul_le_mul_left (2+(x+1)) hs
    generalize card (sm7 x w) = n at h1 ⊢
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.zero_le (x*s), Nat.zero_le (x*x*s), Nat.zero_le (x*x)]
omit [Val] in
/-- 化简证权重不超过一 -/
lemma oneBd178 (c:Fin (x+1)) (h:Bool):wt (fun c' => idealIsDisjoint c (h, c')) ≤ 1 := by
  simp [wt, idealIsDisjoint, pIff2, filter_eq]
/-- 按定义，把sm371化为S.P -/
private lemma sm186 {c θ y f₁ t₁ t} :
    sm371 S c true θ y f₁ t₁ t = S.P c 2 (fun k => θ ((), k)) y f₁ t₁ := (rfl)
/-- 将sm479值化为adjTop (z=y) -/
private lemma sm143 {h z y t}:sm479 S h true z y t = adjTop (z = y) := (rfl)
/-- 化简证t换成t'不改变sm511 -/
private lemma sm182 {u θ y σ t t'}:sm511 S true u θ y σ t = sm511 S true u θ y σ t' := by
  simp only [sm511, sm186, sm143]
include S in
/-- 用sm182推出AddSm3 -/
theorem inlGtInl (hs:w ≤ s):AddSm3 D i p x w (1000*(x+2)^2*(s+1)) := by
  have inlGt := fun b => sgGtSm5 S hs b (ι := (_ ⊕ _) ⊕ (_ ⊕ _) ⊕ _) (u := fun z j => z (.inl (.inl j)))
    (θ := fun z j => z (.inl (.inr j))) (y := fun z j => z (.inr (.inl (.inl j))))
    (σ := fun z j => z (.inr (.inl (.inr j)))) (t := fun z j => z (.inr (.inr j))) (fun _ => .exHt _) (fun _ => .exHt _)
    (fun _ => .exHt _) (fun _ => .exHt _) fun _ => .exHt _
  refine ⟨_, fun b => (inlGt b).1, fun b => (inlGt b).2, fun u y t t' => ?_, fun b a m θ y σ t h => ?_, fun y t => ?_,
    fun h a m => ?_⟩
  · exact sm182 S
  · obtain ⟨h1, h2, n, e⟩ := inlEqLast S (u := Sum.elim a m) (θ := θ) (σ := σ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), fun h c k => h2 (h, ⟨c, k⟩), ?_⟩
    rcases n with c | h <;> obtain ⟨rfl, rfl⟩ := aE87 e
    · simp [oneBd178, elimEqZero3, elimE10 none fun (_ _:Unit) _ => rfl]
    · refine ⟨fun _ => by simp [wt], ?_⟩
      simp [elimE10 _ (Fin.castSucc_injective x), elimEqOne]
  · have := S.triA (addSg41 y t)
    convert this using 1
    · simp [addSg41, funext_iff]
    · funext st
      simp only [Sum.elim_inl, Sum.elim_inr, mul_sum (s := univ (α := Bool × Fin (x+2) → F))]
      refine (inlEqSum fun u => adjTop (Inl2 (fun j => u (.inl j)) st) *
        ∑ θ, ∑ σ, ∏ b, sm511 S b u θ (y b) σ t).symm.trans ?_
      rw [sumEqMaskSm elimLast fun u h => ?_]
      · simp only [smEqElim9, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        simp only [elimLast2, Sum.elim_inl, Sum.elim_inr, elimIff3, sumEqElim2]
      · obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
        obtain ⟨σ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
        exact (inlEqLast S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q: ∃ n, Sum.elim a m = elimLast2 n
    swap
    · refine CutWt.aevalIff.congr fun Y => by_contra fun k => q ?_
      obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
      exact (inlEqLast S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
    obtain ⟨c | h', e⟩ := q <;> obtain ⟨rfl, rfl⟩ := aE87 e
    · refine (((cutGtIsDisjoint h _).mul (cutGtSm4 S h c)).mono (le_of_eq ?_)).congr fun Y => smEqIsCenters2 S ..
      simp only [idealIsDisjoint, pIff2, sum_ite_eq, mem_univ, ite_true]
      ring
    · refine (((cutGtIsDisjoint h _).mul (cutGtSg h (S.G h'))).mono ?_).congr fun Y => smEqIsCenters S ..
      simp
end
end APF.DCB.matSg
end

/- P.M91622 -/
section
namespace APF.DCB.matSg
open Finset hPow7 Classical
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
variable [Val] {D i x x' w s:ℕ} {p:AMAlgD} {ι:Type}
/-- 用向量定义addSg44 -/
def addSg44 (y:Bool × Bool × addSg x' w → F):Fin 4 → addSg x' w → F :=
  ![fun q => y (false, false, q), fun q => y (true, false, q), fun q => y (true, true, q), fun q => y (false, true, q)]
/-- 用求和定义sm410 -/
def sm410 (S:sa3 D i p x' w s) (c:Fin (x'+1)) (b:Bool) (z:Option (Bool × Fin c) × Fin w → F)
    (y:Bool × addSg x' w → F):sm3 :=
  ∑ t, S.P c (cond b 1 0) (fun k => z (none, k)) (fun q => y (false, q)) (fun q => z (some (false, q.1), q.2)) t *
    S.P c (cond b 2 3) (fun k => z (none, k)) (fun q => y (true, q)) (fun q => z (some (true, q.1), q.2)) t
/-- 由cond构造sm398 -/
def sm398 (S:sa3 D i p x' w s) (h b:Bool) (z:(Bool × Fin x') × Fin w → F) (y:Bool × addSg x' w → F):sm3 :=
  cond b (adjTop (z = fun q => y (q.1.1, q.1.2, q.2))) (S.G h ![fun q => y (false, q), fun q => z ((false, q.1), q.2),
    fun q => z ((true, q.1), q.2), fun q => y (true, q)])
variable (S:sa3 D i p x' w s)
/-- 多项式估算验证sg3 -/
lemma sgGtSm3 [Nonempty ι] (hs:w ≤ s) (c:Fin (x'+1)) (b:Bool)
    {z:(ι → F) → Option (Bool × Fin c) × Fin w → F} {y:(ι → F) → Bool × addSg x' w → F} (hz: ∀ k, CompH (z · k))
    (hy: ∀ k, CompH (y · k)):sg3 D i ((2*x'+3)*s) fun u => sm410 S c b (z u) (y u) := by
  have k: ∀ (v:Fin 4) (e:Bool), sg3 D i s fun u:ι ⊕ addSg (x'+1-c) w → F =>
      S.P c v (fun k => z (fun j => u (.inl j)) (none, k)) (fun q => y (fun j => u (.inl j)) (e, q))
        (fun q => z (fun j => u (.inl j)) (some (e, q.1), q.2)) fun q => u (.inr q) := fun v e =>
    S.addSg23 c v (fun _ => (hz _).suppAlg _) (fun _ => (hy _).suppAlg _) (fun _ => (hz _).suppAlg _) fun _ => .exHt _
  refine ((k (cond b 1 0) false).mul (k (cond b 2 3) true)).mprA.mono ?_ fun _ => rfl
  have:(x'+1-c)*w ≤ (x'+1)*s := Nat.mul_le_mul (Nat.sub_le ..) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith
/-- 分类证多项式估算验证sg3 -/
lemma sgGtSm4 (hs:w ≤ s) (h b:Bool) {z:(ι → F) → (Bool × Fin x') × Fin w → F}
    {y:(ι → F) → Bool × addSg x' w → F} (hz: ∀ k, CompH (z · k)) (hy: ∀ k, CompH (y · k)) :
    sg3 D i ((2*x'+3)*s) fun u => sm398 S h b (z u) (y u) := by
  cases b
  · refine (S.sgGt h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, hz _, hz _, hy _]
  · refine (sg3.fderivBd (smGt8 hz fun _ => hy _)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (2*x') hs]
omit [Val] in
/-- 逐点，将F展开为求和 -/
lemma sum151 {A B:Type} [Fintype A] [Fintype B] (H:(B → F) → (A × B → F) → (A × B → F) → sm3) :
    ∑ z:Option (Bool × A) × B → F, H (fun k => z (none, k)) (fun q => z (some (false, q.1), q.2))
      (fun q => z (some (true, q.1), q.2)) = ∑ θ, ∑ f₀, ∑ f₁, H θ f₀ f₁ := by
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun z => (fun k => z (none, k), fun q => z (some (false, q.1), q.2),
    fun q => z (some (true, q.1), q.2)), fun u q => q.1.elim (u.1 q.2) fun a => cond a.1 u.2.2 u.2.1 (a.2, q.2),
    fun z => funext ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  rintro ⟨_ | ⟨_ | _, a⟩, k⟩ <;> rfl
/-- 环化简，把和式化为hat -/
lemma smEqSg4 (c:Fin (x'+1)) (y:Bool × Bool × addSg x' w → F) :
    ∑ z, ∏ b, sm410 S c b z (fun q => y (b, q)) = hat S.P c (addSg44 y) := by
  rw [hat, ← sum151]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.prod_bool, mul_comm, sm410, sm410, Fintype.sum_mul_sum]
  refine sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  simp only [addSg44, cond, Matrix.cons_val]
  ring
/-- 将求和化为S.G h (addSg44 y) -/
lemma smEqSg2 (h:Bool) (y:Bool × Bool × addSg x' w → F) :
    ∑ z, ∏ b, sm398 S h b z (fun q => y (b, q)) = S.G h (addSg44 y) := by
  simp only [Fintype.prod_bool, sm398, cond, sum4]
  rfl
omit [Val] in
/-- 由sum_equiv推得sum275 -/
lemma sum275 {A B:Type} [Fintype A] [Fintype B] (H:A → A → B → B → sm3) :
    ∑ a, ∑ a', ∑ b, ∑ b', H a a' b b' = ∑ b, ∑ b', ∑ a, ∑ a', H a a' b b' := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1), fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
omit [Val] in
/-- 由单调性验证CutWt -/
lemma cutGtSg3 (P:MatFail x' w) (c:Fin (x'+1)):CutWt (fun q:Bool × Bool × addSg x' w => q.2.1)
    (w+2*((x'+1-c)*w)) fun y => hat P c (addSg44 y) := by
  refine ((cutGtSum fun θ => cutGtSum fun t₀ => cutGtSum fun t₁ =>
    (cutWtGt3 (fun q => (false, false, q)) (fun q => (true, false, q)) false (fun _ => rfl) (fun _ => rfl)
      fun X₀ X₁ => ∑ f, P c 0 θ X₀ f t₀*P c 1 θ X₁ f t₁).mul
    (cutWtGt3 (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => ∑ f, P c 2 θ X₂ f t₁*P c 3 θ X₃ f t₀)).mono (le_of_eq ?_)).congr fun y => ?_
  · simp [Nat.cast_sub c.2.le]; ring
  · refine sum_congr rfl fun θ _ => (sum275 _).trans ?_
    simp only [Fintype.sum_mul_sum, mul_assoc]
    rfl
omit [Val] in
/-- 由单调性验证CutWt -/
lemma cutGtSg2 (G:(Fin 4 → addSg x' w → F) → sm3):CutWt (fun q:Bool × Bool × addSg x' w => q.2.1) (2*(x'*w))
    fun y => G (addSg44 y) :=
  (cutWtGt2 (fun q:Bool × addSg x' w => (q.1, false, q.2)) false (fun _ => rfl) fun u =>
    cutWtGt3 (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => G ![fun q => u (false, q), fun q => u (true, q), X₂, X₃]).mono (by simp)
section
variable (e: ∀ c:Fin (x'+1), Option (Bool × Fin c) ↪ Fin (2*x+1)) (e':Bool × Fin x' ↪ Fin (2*x+1))
/-- 按左右分支定义elimInl11 -/
def elimInl11:Fin (x'+1) ⊕ Bool → Bool ⊕ Fin (2*x+1) → F :=
  Sum.elim (fun c => elim36 none (e c)) fun h => elim36 (some h) e'
omit [Val] in
/-- 将wt值化为2*c+1 -/
lemma elimInlEqAdd (c):wt (elimInl11 e e' (.inl c)) = 2*c+1 := by
  simp [elimInl11, elimE10 none (e c).injective, elimEqZero3]
omit [Val] in
/-- 推出(elimInl11 e e').Injective -/
lemma elimInlInj:(elimInl11 e e').Injective := by
  rintro (c | h) (c' | h') k
  · have := (elimInlEqAdd e e' c).symm.trans ((congrArg wt k).trans (elimInlEqAdd e e' c'))
    exact congrArg _ (Fin.ext (by omega))
  · cases tId4 k
  · cases tId4 k
  · cases tId4 k; rfl
/-- 用积定义sm414 -/
def sm414 (b:Bool) (a:Bool ⊕ Fin (2*x+1) → F) (θ:(Bool ⊕ Fin (2*x+1)) × Fin w → F)
    (y:Bool × addSg x' w → F):sm3 :=
  adjTop (IsLeftH a θ)*comapEqVal (elimInl11 e e') a
    (Sum.elim (fun c => sm410 S c b (inr2 (e c) θ) y) fun h => sm398 S h b (inr2 e' θ) y)
/-- 分情形，把和式化为m.elim -/
lemma smEqElim6 (m) (y:Bool × Bool × addSg x' w → F) :
    ∑ θ, ∏ b, sm414 S e e' b (elimInl11 e e' m) θ (fun q => y (b, q)) =
      m.elim (hat S.P · (addSg44 y)) (S.G · (addSg44 y)) := by
  simp only [sm414, maskSmE (elimInlInj e e'), prod_mul_distrib, prodId, forall_const]
  rcases m with c | h
  · exact (elimEqSum none (e c).injective fun z => ∏ b, sm410 S c b z fun q => y (b, q)).trans (smEqSg4 ..)
  · exact (elimEqSum (some h) e'.injective fun z => ∏ b, sm398 S h b z fun q => y (b, q)).trans (smEqSg2 ..)
/-- 构造IsLeftH所需见证 -/
lemma elimInl {b a θ y} (h:sm414 S e e' b a θ y ≠ 0):IsLeftH a θ ∧ ∃ m, a = elimInl11 e e' m :=
  ⟨prodIndep (left_ne_zero_of_mul h), aEqSm (right_ne_zero_of_mul h)⟩
/-- 选取m使a=elimInl11 e e' m -/
lemma aEqInl {a} {y:Bool × Bool × addSg x' w → F}
    (h: ∑ θ, ∏ b, sm414 S e e' b a θ (fun q => y (b, q)) ≠ 0): ∃ m, a = elimInl11 e e' m :=
  let ⟨_, _, k⟩ := exists_ne_zero_of_sum_ne_zero h
  (elimInl S e e' (fun q => k (prod_eq_zero (mem_univ false) q))).2
end
include S in
/-- 用congr推出AddSm -/
theorem embCardLe5 (hx:x' ≤ x) (hs:w ≤ s):AddSm D i p x x' w (1000*(x+2)^2*(s+1)) := by
  have e := fun c:Fin (x'+1) => (Function.Embedding.nonempty_of_card_le (α := Option (Bool × Fin c))
    (β := Fin (2*x+1)) (by simp; omega)).some
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin x') (β := Fin (2*x+1)) (by simp; omega)
  have inlGt: ∀ b, sg3 D i (1000*(x+2)^2*(s+1)) fun u:(_ ⊕ _) ⊕ _ → F => sm414 S e e' b
      (fun j => u (.inl (.inl j))) (fun q => u (.inl (.inr q))) fun q => u (.inr q) := fun b => by
    refine ((sgGt2 (fun _ => .exHt _) fun _ => .exHt _).mul (sgGtSm (s := (2*x'+3)*s) (fun _ => .exHt _)
      ?_)).mono ?_ fun _ => rfl
    · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      exacts [sgGtSm3 S hs c b (fun _ => .exHt _) fun _ => .exHt _,
        sgGtSm4 S hs h b (fun _ => .exHt _) fun _ => .exHt _]
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
      calc _ ≤ (2+(2*x+1))*s +
            ((x+1+2)*(x+1+2+11+10*(2+(2*x+1)+(2*x+3)*s))+11) := by gcongr
        _ ≤ _ := by nlinarith [Nat.zero_le (x*s), Nat.zero_le (x*x*s), Nat.zero_le (x*x)]
  refine ⟨_, fun b => (inlGt b).1, fun b => (inlGt b).2, fun b a θ y h => ?_, fun y => ?_, fun a => ?_⟩
  · obtain ⟨h1, m, rfl⟩ := elimInl S e e' (a := a) (θ := θ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), ?_⟩
    rcases m with c | h
    exacts [(elimEqZero3 _).trans_le zero_le_one, (elimEqOne ..).le]
  · have := S.triA (addSg44 y)
    convert this using 1
    · simp [addSg44, funext_iff]
    · funext t
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [sumEqMaskSm (elimInlInj e e') fun a h => aEqInl S e e' (right_ne_zero_of_mul h)]
      simp only [smEqElim6, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      simp only [elimInl11, Sum.elim_inl, Sum.elim_inr, elimIff3, sumEqElim2]
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q: ∃ m, a = elimInl11 e e' m
    swap
    · exact CutWt.aevalIff.congr fun y => by_contra fun k => q (aEqInl S e e' k)
    obtain ⟨c | h, rfl⟩ := q
    · refine ((cutGtSg3 S.P c).mono (le_of_eq ?_)).congr fun y => smEqElim6 ..
      rw [elimInlEqAdd, show hvAux (elimInl11 e e' (.inl c)) = 0 from elimEqZero3 _]
      push_cast; ring
    · refine ((cutGtSg2 (S.G h)).mono ?_).congr fun y => smEqElim6 ..
      have h1:hvAux (elimInl11 e e' (.inr h)) = 1 := elimEqOne ..
      have h2:wt (elimInl11 e e' (.inr h)) = _ := elimE10 _ e'.injective
      have h3:(x':ℝ)*w ≤ x*w := by gcongr
      rw [h2, elimEqOne, h1]
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      push_cast
      nlinarith [w.cast_nonneg (α := ℝ)]
end
end APF.DCB.matSg
end

/- P.M21893 -/
section
namespace APF.DCB
variable [Val] {D i x x' w s:ℕ} {p:AMAlgD}
/-- 验证二进循环的AddSm -/
theorem elim57 (h:arHeights3 D i p x' w s) (hx:x' ≤ x) (hs:w ≤ s) :
    AddSm D i p x x' w (1000*(x+2)^2*(s+1)) :=
  (matSg.sa73 h).elim fun S => matSg.embCardLe5 S hx hs
/-- 验证二进循环的AddSm3 -/
theorem elimA62 (h:arHeights3 D i p x w s) (hs:w ≤ s):AddSm3 D i p x w (1000*(x+2)^2*(s+1)) :=
  (matSg.sa73 h).elim fun S => matSg.inlGtInl S hs
end APF.DCB
end

/- P.M03968 -/
section
namespace APF.DCB.HtTransferA
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
/-- 取sm75为R ⊕ R×Fin w -/
abbrev sm75 (R:Type) (w:ℕ) := R ⊕ R × Fin w
/-- 用布尔值定义sm25 -/
abbrev sm25 (R:Type) := Bool ⊕ Bool × Option R
/-- 由Option构造sm49 -/
abbrev sm49 (R:Type) (τ:ℕ) := Option (Bool × Option R) ⊕ Fin τ
/-- 按两类分支定义BtA -/
abbrev BtA (R:Type) (τ w:ℕ) := (Bool ⊕ sm49 R τ) ⊕ Fin w
/-- 由Option构造sm23 -/
abbrev sm23 (τ:ℕ) (L:Type) := Option (Bool × Fin τ) ⊕ Bool × L
/-- 用布尔值定义sm66 -/
abbrev sm66 (R:Type) (k w:ℕ) (L:Type) := Bool × Fin 3 × Fin k ⊕ L ⊕ Bool × sm75 R w
variable {R L:Type} [Fintype R] [Fintype L] {k τ w s:ℕ} (e₁:Bool × Fin k ↪ Fin τ) (e₂:Fin 3 × Fin k ↪ Fin w)
  (e₃:R ↪ Fin w) (A:Bool → (sm75 R w ⊕ Bool × L → F) → sm3)
/-- 由fldNorm构造toLinMapHom -/
def toLinMapHom (u:Bool × Fin 3 × Fin k → F) (b i) := fldNorm fun j => u (b, i, j)
/-- 给出cbA的取值规则 -/
def cbA (e:ℕ) (u:Bool × Fin 3 × Fin k → F):Option (Bool × Bool) → F :=
  (·.elim (adjTop (toLinMapHom u false 0 < e)) fun p => adjTop (cond p.2 (toLinMapHom u false 1 < toLinMapHom u p.1 2) (toLinMapHom u p.1 2 < toLinMapHom u false 1)))
/-- 按条件分段定义extendH -/
def extendH (u:Bool × Fin 3 × Fin k → F) (s:Bool) (g:F) (i:Fin τ):F :=
  if g = 1 then Function.extend e₁ (fun q => u (false, cond q.1 1 0, q.2)) 0 i
  else Function.extend e₁ (fun q => u (cond q.1 (s, 2, q.2) (false, 0, q.2))) 0 i
/-- 按左右分支定义evalEqUniv -/
def evalEqUniv (c:Option (Bool × Fin τ) → F) (u:Bool × Fin 3 × Fin k → F) (m:Bool × sm75 R w → F)
    (g:Option (Bool × Bool) → F):sm25 R → BtA R τ w → F := Sum.elim
  (fun b => Sum.elim (Sum.elim (cond · (c none) (adjTop b)) (Sum.elim (adjTop <| none = ·) fun i => c (b, i)))
    (Function.extend e₂ (fun p => u (b, p)) 0))
  fun p => Sum.elim
    (Sum.elim (cond · ((g (p.1, true)+g (p.1, false))*p.2.elim 1 fun j => m (p.1, .inl j)) (g (p.1, true)))
      (Sum.elim (adjTop <| some p = ·) (extendH e₁ u p.1 (g (p.1, true)))))
    (p.2.elim (Function.extend e₃ (fun j => m (p.1, .inl j)) 0) fun j i => m (p.1, .inr (j, i)))
/-- 按条件分段定义exNumMvP -/
def exNumMvP (g g':F) (m:sm75 R w → F) (x:Bool × L → F):sm3 :=
  if g = 1 then A true (Sum.elim m x) else if g' = 1 then A false (Sum.elim m x)
  else adjTop (m = 0 ∧ (fun i => x (false, i)) = fun i => x (true, i))
/-- 定义Sm50 -/
def Sm50 (e:ℕ) (c:Option (Bool × Fin τ) → F) (y:sm25 R × BtA R τ w → F) (u:Bool × Fin 3 × Fin k → F)
    (m:Bool × sm75 R w → F):Prop :=
  (∀ p, y p = evalEqUniv e₁ e₂ e₃ c u m (cbA e u) p.1 p.2) ∧ ComplIsRev e (toLinMapHom u true) (toLinMapHom u false) ∧
    (c none ≠ 1 → ∀ p, u (true, p) = u (false, p))
/-- 用积定义exMvIdeal -/
def exMvIdeal (e:ℕ) (x:sm23 τ L ⊕ sm25 R × BtA R τ w → F) (u:Bool × Fin 3 × Fin k → F) (v:L → F)
    (m:Bool × sm75 R w → F):sm3 :=
  adjTop (Sm50 e₁ e₂ e₃ e (fun i => x (.inl (.inl i))) (fun p => x (.inr p)) u m) *
    ∏ s, exNumMvP A (cbA e u (s, true)) (cbA e u (s, false)) (fun j => m (s, j))
      fun p => if p.1 = s then x (.inl (.inr p)) else v p.2
/-- 用求和定义argA2 -/
def argA2 (e:ℕ) (x:sm23 τ L ⊕ sm25 R × BtA R τ w → F):sm3 := ∑ u, ∑ v, ∑ m, exMvIdeal e₁ e₂ e₃ A e x u v m
/-- 用sm8推出sm14 -/
lemma smGt73 {ι:Type} [Nonempty ι] (hA: ∀ b, sm14 s (A b)) {g g':(ι → F) → F} {m:(ι → F) → sm75 R w → F}
    {x:(ι → F) → Bool × L → F} (hg:CompH g) (hg':CompH g') (hm: ∀ j, CompH (m · j)) (hx: ∀ j, CompH (x · j)) :
    sm14 (10*s+10*(10*s+10*(card (sm75 R w)+card L))) fun z => exNumMvP A (g z) (g' z) (m z) (x z) := by
  have host: ∀ b, sm14 s fun z => A b (Sum.elim (m z) (x z)) := fun b =>
    (hA b).comp (by rintro (j | j); exacts [hm j, hx j])
  exact sm8 hg (host _) (sm8 hg' (host _) (smGt3 (smGt8 hm fun _ => .const 0)
    (smGt8 (fun i => hx (false, i)) fun i => hx (true, i))))
omit [Val] in
/-- 构造sm4所需见证 -/
lemma cardA89 {ι:Type} {e:ℕ} (he:e < 2^k) (r:Bool × Fin 3 × Fin k → ι) :
    sm4 (card (Option (Bool × Bool))*(5*k+1)) fun x:ι → F => cbA e fun p => x (r p) := by
  let _ := Val.aevalEqZero_2.{0}
  have lt: ∀ {a b:(ι ⊕ Option (Bool × Bool) → F) → Fin k → F} o, (∀ i, CompH (a · i)) → (∀ i, CompH (b · i)) →
      sm14 (5*k+1) fun x => adjTop (x o = adjTop (fldNorm (a x) < fldNorm (b x))) := fun o a b =>
    sm40 (smSmGt5.smGt7 k a b (.const 0) (.exHt o)) fun x => by simp; rw [iffAE]
  have lieSubalgebraLieSpan: ∀ b i j, CompH fun x:ι ⊕ Option (Bool × Bool) → F => x (.inl (r (b, i, j))) := fun _ _ _ => .exHt _
  refine sm40 (smGt ?_) fun x => propextExactsEq funext_iff
  rintro (_ | ⟨s, _ | _⟩)
  exacts [sm40 (lt (b := fun _ => valLeOne k e) _ (lieSubalgebraLieSpan false 0) fun _ => .const _) fun x => by rw [kId he]; rfl,
    lt _ (lieSubalgebraLieSpan s 2) (lieSubalgebraLieSpan false 1), lt _ (lieSubalgebraLieSpan false 1) (lieSubalgebraLieSpan s 2)]
omit [Fintype R] in
/-- 用v推出sm14 -/
lemma powGt {ι:Type} (rc:Option (Bool × Fin τ) → ι) (pow6:Bool × Fin 3 × Fin k → ι) (zMod_10:Bool × sm75 R w → ι)
    (coeffIffRange:Option (Bool × Bool) → ι) (o:ι) (p:sm25 R × BtA R τ w):sm14 128 fun x:ι → F => adjTop (x o =
      evalEqUniv e₁ e₂ e₃ (fun i => x (rc i)) (fun i => x (pow6 i)) (fun i => x (zMod_10 i)) (fun i => x (coeffIffRange i)) p.1 p.2) := by
  have:Nonempty ι := ⟨o⟩
  have c0:CompH fun _:ι → F => (0:F) := .const _
  have v: ∀ {f:_ → F}, CompH f → sm14 128 fun x => adjTop (x o = f x) := fun h =>
    smGt10 (.exHt o) h c0 c0 fun a b _ _ => a = b
  obtain ⟨b | ⟨s, t⟩, ((_ | _) | i | i) | i⟩ := p
  · exact v (.const _)
  · exact v (.exHt _)
  · exact v (.const _)
  · exact v (.exHt _)
  · exact v (extendGt e₂ (fun p => pow6 (b, p)) i)
  · exact v (.exHt _)
  · exact smGt10 (.exHt _) (.exHt _) (.exHt _) (by cases t; exacts [.const _, .exHt _]) fun a b c e => a = (b+c)*e
  · exact v (.const _)
  · exact smGt10 (.exHt _) (.exHt _) (extendGt e₁ (fun q => pow6 (false, cond q.1 1 0, q.2)) i)
      (extendGt e₁ (fun q => pow6 (cond q.1 (s, 2, q.2) (false, 0, q.2))) i) fun a b c e => a = if b = 1 then c else e
  · exact v (by cases t; exacts [extendGt e₃ (fun j => zMod_10 (s, .inl j)) i, .exHt _])
/-- 选取函数Φ满足sm14 -/
lemma smEqPow {ι:Type} {e:ℕ} (he:e < 2^k) (pow6:Bool × Fin 3 × Fin k → ι) (g:ι) :
    ∃ Φ:(ι → F) → sm3, sm14 (200*k+100) Φ ∧ ∀ x, x g = adjTop (toLinMapHom (fun i => x (pow6 i)) false 0 < e) →
      Φ x = adjTop (ComplIsRev e (toLinMapHom (fun i => x (pow6 i)) true) (toLinMapHom (fun i => x (pow6 i)) false)) := by
  have:Nonempty ι := ⟨g⟩
  have c0:CompH fun _:ι → F => (0:F) := .const _
  have lieSubalgebraLieSpan: ∀ b i j, CompH fun x:ι → F => x (pow6 (b, i, j)) := fun _ _ _ => .exHt _
  refine ⟨_, sm27 ((smGt8 (lieSubalgebraLieSpan false 0) (lieSubalgebraLieSpan true 0)).mul (sm8 (.exHt g)
    (smGt3 (smGtAdd k (lieSubalgebraLieSpan true 1) (fun _ => c0) (lieSubalgebraLieSpan false 1) (.const 1))
      (smGtAdd k (lieSubalgebraLieSpan false 2) (fun _ => c0) (lieSubalgebraLieSpan true 2) (.const 1)))
    (smGt3 (smGt8 (lieSubalgebraLieSpan false 0) fun i => .const (valLeOne k e i))
      (smGt3 (smGt8 (lieSubalgebraLieSpan false 1) fun _ => c0) (smGt8 (lieSubalgebraLieSpan true 2) fun _ => c0))))) (by simp; omega), fun x hx => ?_⟩
  have z:fldNorm (fun _:Fin k => (0:F)) = 0 := by simp [Comp.sumE]
  rw [sm163, mul11, hx]
  refine propextExactsEq ?_
  simp only [← injA.eq_iff, z, kId he, ComplIsRev, toLinMapHom, pIff, ZMod.val_one]
  omega
/-- 用exHt推出sm14 -/
lemma smCard5 (hA: ∀ b, sm14 s (A b)) {e:ℕ} (he:e < 2^k) :
    sm14 (1000*(s+card (sm25 R × BtA R τ w)+card (sm66 R k w L)+1)) (argA2 e₁ e₂ e₃ A e) := by
  let ι := (sm23 τ L ⊕ sm25 R × BtA R τ w) ⊕ sm66 R k w L
  let κ := ι ⊕ Option (Bool × Bool)
  let pow6:Bool × Fin 3 × Fin k → κ := fun p => .inl (.inr (.inl p))
  obtain ⟨Φ, h1, h2⟩ := smEqPow he pow6 (.inr none)
  have slots := smGt fun p => powGt e₁ e₂ e₃ (ι := κ) (fun i => .inl (.inl (.inl (.inl i)))) pow6
    (fun p => .inl (.inr (.inr (.inr p)))) .inr (.inl (.inl (.inr p))) p
  have idle := smGt fun p:Fin 3 × Fin k => smGt2 (ι := κ) (.exHt (.inl (.inl (.inl (.inl none)))))
    (.exHt (pow6 (true, p))) (.exHt (pow6 (false, p))) fun a b c => a ≠ 1 → b = c
  have filter2 := smGtProd fun s:Bool => smGt73 A (ι := κ) hA (.exHt (.inr (some (s, true))))
    (.exHt (.inr (some (s, false)))) (m := fun x j => x (.inl (.inr (.inr (.inr (s, j)))))) (fun _ => .exHt _)
    (x := fun x p => if p.1 = s then x (.inl (.inl (.inl (.inr p)))) else x (.inl (.inr (.inr (.inl p.2)))))
    fun p => by split_ifs <;> exact .exHt _
  refine sm27 (sm40 (smCard ((cardA89 he fun p => (.inr (.inl p):ι)).use
    (((slots.mul h1).mul idle).mul filter2))) fun x => ?_) (by simp; omega)
  simp only [inlEqSum, argA2, exMvIdeal]
  refine sum_congr rfl fun u _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [h2 _ rfl]
  simp only [Sum.elim_inl, Sum.elim_inr, pow6, mul11, Sm50, and_assoc, forall_comm (β := _ ≠ _)]
variable {D i:ℕ}
omit [Val] [Fintype R] [Fintype L] in
/-- 分类证CoeffSupp对幂的封闭性 -/
lemma addLePow59 (hA: ∀ b y, CoeffSupp i (i+1) (A b y) ∧ idealEqLog D (A b y) ≤ 2^(2*s)) (g g' m x) :
    CoeffSupp i (i+1) (exNumMvP A g g' m x) ∧ idealEqLog D (exNumMvP A g g' m x) ≤ 2^(2*s) := by
  unfold exNumMvP
  split_ifs
  exacts [hA .., hA .., ⟨(SignExacts.adjTop _).epA, (oneBd3 _).trans (one_le_pow₀ one_le_two)⟩]
omit [Val] in
/-- 用2^(card B+n)控制和式 -/
lemma sumLeCard23 {B:Type} [Fintype B] {f:(B → F) → sm3} {n:ℕ} (h: ∀ b, idealEqLog D (f b) ≤ 2^n) :
    idealEqLog D (∑ b, f b) ≤ 2^(card B+n) :=
  (sumBd2 _ _).trans ((sum_le_card_nsmul _ _ _ fun b _ => h b).trans_eq (by simp [pow_add]))
omit [Val] in
/-- 用2^(card B*n)控制连乘 -/
lemma prodLeCard2 {B:Type} [Fintype B] {f:B → sm3} {n:ℕ} (h: ∀ b, idealEqLog D (f b) ≤ 2^n) :
    idealEqLog D (∏ b, f b) ≤ 2^(card B*n) :=
  (prodBd _ _).trans ((prod_le_prod₀ (fun _ _ => valNN _ _) fun b _ => h b).trans_eq
    (by rw [prod_const, card_univ, ← pow_mul, mul_comm]))
omit [Val] in
/-- 比较idealEqLog第2参数的影响 -/
lemma mulBd38 {p:Prop} {a:sm3}:idealEqLog D (adjTop p*a) ≤ idealEqLog D a :=
  mulLeCard.trans (mul_le_of_le_one_left (valNN _ _) (oneBd3 _))
omit [Val] in
/-- 化简证CoeffSupp对幂的封闭性 -/
lemma addLeCard5 (hA: ∀ b y, CoeffSupp i (i+1) (A b y) ∧ idealEqLog D (A b y) ≤ 2^(2*s)) (e x) :
    CoeffSupp i (i+1) (argA2 e₁ e₂ e₃ A e x) ∧ idealEqLog D (argA2 e₁ e₂ e₃ A e x) ≤ 2^(card (sm66 R k w L)+4*s) := by
  refine ⟨.mprA fun _ _ => .mprA fun _ _ => .mprA fun _ _ => (SignExacts.adjTop _).epA.mul
    (.inlMemInr fun _ _ => (addLePow59 A hA ..).1), ?_⟩
  refine (sumLeCard23 fun _ => sumLeCard23 fun _ => sumLeCard23 fun _ =>
    mulBd38.trans (prodLeCard2 fun _ => (addLePow59 A hA ..).2)).trans_eq ?_
  congr 1
  simp only [Fintype.card_sum, Fintype.card_bool]
  omega
end
end APF.DCB.HtTransferA
end

/- P.M54149 -/
section
namespace APF.DCB.HtTransferA
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
variable {J:Type} [Fintype J]
/-- smMat23含a及σ -/
structure smMat23 (π:Equiv.Perm J) where
  a:J → Fin 3 → ℕ
  σ:Bool → J → J
  lt: ∀ y i, a y i < card J
  lab: ∀ b:J → Fin 3 → ℕ, (∀ y, ComplIsRev (Fintype.equivFin J (π y)) (b y) (b (π y))) ↔ b = a
  inj: ∀ y z, a y 0 = a z 0 → a y 1 = a z 1 → y = z
  inv: ∀ s y, σ s (σ s y) = y
  lead: ∀ s y, a (σ s y) 0 = a y 0
  pos: ∀ s y, a (σ s y) 1 = a (cond s (π⁻¹ y) y) 2
  fix: ∀ s y, π y = y → σ s y = y
  comp: ∀ y, σ true (σ false y) = π y
omit [Val] in
/-- 用外延性证smMat23 π非空 -/
lemma smMat67 (π:Equiv.Perm J):Nonempty (smMat23 π) := by
  obtain ⟨a, σ, a1, a2, a3, a4A, ackBd2⟩ := exEquivPerm π (Fintype.equivFin J ·) (fun _ _ h => Equiv.injective _ (Fin.ext h))
    fun _ => Fin.is_lt _
  exact ⟨a, σ, a1, a2, a3, fun s y => (a4A s y).1, fun s y => (a4A s y).2.1, fun s y => (a4A s y).2.2.1,
    fun s y => (a4A s y).2.2.2, ackBd2⟩
namespace smMat23
variable {π:Equiv.Perm J} (C:smMat23 π) {k:ℕ}
/-- 要求C.a y 1<C.a (C.σ s y) 1 -/
def toPAct (s:Bool) (y:J):Prop := C.a y 1 < C.a (C.σ s y) 1
/-- 由valLeOne构造u -/
def u (k:ℕ) (y:J) (p:Bool × Fin 3 × Fin k):F := valLeOne k (C.a (cond p.1 (π⁻¹ y) y) p.2.1) p.2.2
omit [Val] in
/-- 改写证C.σ的等价判据 -/
lemma aevalIff_17 (s y):C.σ s y = y ↔ C.a (C.σ s y) 1 = C.a y 1 := ⟨fun h => by rw [h], C.inj _ _ (C.lead s y)⟩
omit [Val] in
/-- 化简得C.σ s y≠y -/
lemma yNe {s y} (h:C.toPAct s y):C.σ s y ≠ y := fun e => by simp [toPAct, e] at h
omit [Val] in
/-- 用¬ C.toPAct s y刻画C.toPAct -/
lemma iffIffYNe {s y} (h:C.σ s y ≠ y):C.toPAct s (C.σ s y) ↔ ¬ C.toPAct s y := by
  simp only [toPAct, C.inv, Ne, C.aevalIff_17] at h ⊢; omega
omit [Val] in
/-- 分类，将和写作adjTop值 -/
lemma add505 (s y):(adjTop (C.toPAct s y)+adjTop (C.toPAct s (C.σ s y)):F) = adjTop (C.σ s y ≠ y) := by
  by_cases h:C.σ s y = y
  · have: ¬ C.toPAct s y := fun t => C.yNe t h
    simp [h, this]
  · by_cases t:C.toPAct s y <;> simp [C.iffIffYNe h, h, t]
omit [Val] in
/-- 把toLinMapHom化为C.a -/
lemma condE (hk:card J ≤ 2^k) (y b i):toLinMapHom (C.u k y) b i = C.a (cond b (π⁻¹ y) y) i :=
  kId ((C.lt (cond b (π⁻¹ y) y) i).trans_le hk)
omit [Val] in
/-- 分情形，把cbA化为adjTop -/
lemma condE2 (hk:card J ≤ 2^k) (e s y b) :
    cbA e (C.u k y) (some (s, b)) = adjTop (C.toPAct s (cond b y (C.σ s y))) := by
  cases b <;> simp [cbA, C.condE hk, toPAct, C.inv, C.pos]
variable {τ:ℕ} (e₁:Bool × Fin k ↪ Fin τ)
omit [Val] in
/-- 用z=y∨z=C.σ s y刻画extendH -/
lemma extendCondIff (hk:card J ≤ 2^k) {s y} (z) (n:C.σ s y ≠ y) :
    extendH e₁ (C.u k y) s (adjTop (C.toPAct s y)) = extendH e₁ (C.u k z) s (adjTop (C.toPAct s z)) ↔ z = y ∨ z = C.σ s y := by
  have v: ∀ i j i' j', (∀ t, valLeOne k (C.a i j) t = valLeOne k (C.a i' j') t) ↔ C.a i j = C.a i' j' := fun i j i' j' => by
    rw [← funext_iff, ← injA.eq_iff, kId ((C.lt ..).trans_le hk), kId ((C.lt ..).trans_le hk)]
  have := C.inv s y; have := C.inv s z; have := C.lead s y; have := C.lead s z; have := C.pos s y
  have := C.pos s z; have := C.aevalIff_17 s y
  have := C.inj y z; have := C.inj y (C.σ s z); have := C.inj (C.σ s y) z; have := C.inj (C.σ s y) (C.σ s z)
  by_cases a:C.toPAct s y <;> by_cases b:C.toPAct s z <;>
    simp only [funext_iff, extendH, pIff, a, b, ite_true, ite_false, extendIff, Prod.forall, Bool.forall_bool,
      Bool.cond_true, Bool.cond_false, u, v] <;> unfold toPAct at a b <;> grind
end smMat23
variable {R L:Type} [Fintype R] [Fintype L] {k τ w:ℕ} (e₁:Bool × Fin k ↪ Fin τ) (e₂:Fin 3 × Fin k ↪ Fin w)
  (e₃:R ↪ Fin w) {π:Equiv.Perm J} (c:J → Option (Bool × Fin τ) → F)
/-- 要求NameKind含idle及tag -/
structure NameKind (c:J → Option (Bool × Fin τ) → F) (π:Equiv.Perm J):Prop where
  idle: ∀ y, c y none ≠ 1 → π y = y
  tag: ∀ y z, c y none = 1 → c z none = 1 → ((∀ i, c y (some (false, i)) = c z (some (true, i))) ↔ z = π y)
omit [Val] [Fintype J] in
/-- 改写得c (π y) none=1↔c y none=1 -/
lemma NameKind.arActA {c:J → Option (Bool × Fin τ) → F} (h:NameKind c π) (y):c (π y) none = 1 ↔ c y none = 1 :=
  not_iff_not.1 ⟨fun t => by rwa [π.injective (h.idle _ t)] at t, fun t => by rwa [h.idle y t]⟩
/-- 由evalEqUniv构造cardLeN -/
def cardLeN (u:J → Bool × Fin 3 × Fin k → F) (m:J → Bool × sm75 R w → F) (p:(J × sm25 R) × BtA R τ w):F :=
  evalEqUniv e₁ e₂ e₃ (c p.1.1) (u p.1.1) (m p.1.1) (cbA (Fintype.equivFin J p.1.1) (u p.1.1)) p.1.2 p.2
variable {c}
omit [Val] [Fintype R] in
/-- 反证得u=C.u k -/
lemma uId7 (h:NameKind c π) (C:smMat23 π) {u:J → Bool × Fin 3 × Fin k → F} {m:J → Bool × sm75 R w → F}
    (h1: ∀ j, ComplIsRev (Fintype.equivFin J j) (toLinMapHom (u j) true) (toLinMapHom (u j) false))
    (h2: ∀ j, c j none ≠ 1 → ∀ p, u j (true, p) = u j (false, p)) (h3:PrA (cardLeN e₁ e₂ e₃ c u m) ≠ 0) :
    u = C.u k := by
  rw [inl3] at h3
  have link: ∀ z p, u (π z) (true, p) = u z (false, p) := fun z p => by
    by_cases t:c z none = 1
    · obtain ⟨⟨j, s⟩, b1A, b2A, b3A, b4A, -⟩ := prodIndep h3 (z, .inl false) t
      rw [funext_iff] at b2A b4A
      rcases s with (_ | _) | s
      · exact absurd rfl b3A
      · rw [← (h.tag z j t b1A).1 fun i => b2A (.inr i)]
        exact ((extendIff e₂ (fun p => u z (false, p)) fun p => u j (true, p)).1 b4A p).symm
      · simpa [cardLeN, evalEqUniv] using b2A (.inl none)
    · rw [h.idle z t]; exact h2 z t p
  have := congrFun₂ ((C.lab fun z => toLinMapHom (u z) false).1 fun z => by
    convert h1 (π z) using 1; ext; simp only [toLinMapHom, link])
  ext z ⟨_ | _, i, j⟩
  · exact congrFun (aId2 (this z i)) j
  · exact (by simpa using link (π⁻¹ z) (i, j):u z _ = _).trans (congrFun (aId2 (this _ i)) j)
omit [Fintype R] in
omit [Val] in
/-- 构造InlInl所需见证 -/
lemma elimGtExtend (h:NameKind c π) (C:smMat23 π) :
    InlInl (fun p:J × Bool => c p.1 none = 1) (fun p => adjTop p.2)
      (fun p => Sum.elim (fun i:Option (Bool × Option R) => (adjTop (none = i):F)) fun i => c p.1 (some (p.2, i)))
      fun p => Function.extend e₂ (fun i => C.u k p.1 (p.2, i)) 0 := by
  refine (iffInrExacts (fun p => (cond p.2 (π⁻¹ p.1) (π p.1), !p.2)) ?_).2 (by rintro ⟨y, _ | _⟩ - <;> simp [smMat23.u])
  rintro ⟨y, b⟩ t
  have t' := (h.arActA (π⁻¹ y)).1 (by simpa using t)
  refine ⟨by cases b; exacts [(h.arActA y).2 t, t'], by cases b <;> simp, fun ⟨z, b'⟩ t₁ => ?_⟩
  have := h.tag y z t t₁; have := h.tag z y t₁ t; have := h.tag y _ t ((h.arActA y).2 t)
  have := h.tag z _ t₁ ((h.arActA y).2 t); have := h.tag _ y t' t; have := h.tag _ z t' t₁
  have := π.injective.eq_iff (a := y) (b := z)
  have:π (π⁻¹ y) = y := by simp
  have:π⁻¹ (π z) = z := by simp
  simp only [Sum.elim_eq_iff, true_and, ← funext_iff, Prod.ext_iff] at *
  cases b <;> cases b' <;> grind
omit [Fintype R] in
omit [Val] in
/-- 用量化式刻画InlInl -/
lemma iffElimInl (hk:card J ≤ 2^k) (C:smMat23 π) (m:J → Bool × sm75 R w → F) (s:Bool) (o:Option R)
    (t: ∀ y j, C.σ s y ≠ y → o = some j → m y (s, .inl j) = m (C.σ s y) (s, .inl j)) {V:Type} (polyMvP3:J → V) :
    InlInl (fun y => adjTop (C.σ s y ≠ y)*o.elim 1 (fun j => m y (s, .inl j)) = 1) (fun y => adjTop (C.toPAct s y))
      (fun y => Sum.elim (fun i => (adjTop (some (s, o) = i):F)) (extendH e₁ (C.u k y) s (adjTop (C.toPAct s y)))) polyMvP3 ↔
    ∀ y, adjTop (C.σ s y ≠ y)*o.elim 1 (fun j => m y (s, .inl j)) = 1 → polyMvP3 y = polyMvP3 (C.σ s y) := by
  refine iffInrExacts (C.σ s) fun y n => ?_
  have n':C.σ s y ≠ y := prodIndep (left_ne_zero_of_mul_eq_one n)
  refine ⟨?_, ?_, fun z _ => Sum.elim_eq_iff.trans ((and_iff_right rfl).trans (C.extendCondIff e₁ hk z n'))⟩
  · rw [C.inv, ne_comm]; cases o; exacts [n, (congrArg _ (t y _ n' rfl)).symm.trans n]
  · by_cases a:C.toPAct s y <;> simp [C.iffIffYNe n', a]
omit [Fintype R] in
omit [Val] in
/-- 分类，把PrA化为adjTop -/
lemma inlRecEq (hk:card J ≤ 2^k) (h:NameKind c π) (C:smMat23 π) (m:J → Bool × sm75 R w → F)
    (sp: ∀ s y j i, m y (s, .inl j) ≠ 1 → m y (s, .inr (j, i)) = 0) :
    PrA (cardLeN e₁ e₂ e₃ c (C.u k) m) = adjTop (∀ s y j, m y (s, j) = m (C.σ s y) (s, j)) := by
  rw [inl3]
  refine propextExactsEq ?_
  rw [iffImp (I := fun κ:Option (Bool × Option R) => κ.rec (J × Bool) fun _ => J)
    (fun κ => κ.rec (Prod.map id .inl) fun p y => (y, .inr p))
    (by rintro (_ | _); exacts [Function.injective_id.prodMap Sum.inl_injective, fun _ _ h => congrArg Prod.fst h])
    (by rintro ⟨y, b | p⟩ -; exacts [⟨none, (y, b), rfl⟩, ⟨some p, y, rfl⟩])
    (fun κ i κ' i' h => by
      have := congrFun h (.inl κ)
      cases κ <;> cases κ' <;> exact (pIff.1 (this.symm.trans (pIff.2 rfl))).symm), Option.forall]
  refine (and_iff_right (elimGtExtend e₂ h C)).trans ?_
  simp only [Function.comp_def, cardLeN, evalEqUniv, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false,
    C.condE2 hk, C.add505, Prod.forall]
  refine forall_congr' fun s => ⟨fun H y => ?_, fun H o =>
    (iffElimInl e₁ hk C m s o (fun y j _ _ => H y _) _).2 fun y _ => by simp only [H y]⟩
  have mask := fun y (n:C.σ s y ≠ y) => (extendIff e₃ (fun j => m y (s, .inl j)) fun j => m (C.σ s y) (s, .inl j)).1
    (congrFun ((iffElimInl e₁ hk C m s none (by simp) _).1 (H none) y (by simp [n])))
  by_cases n:C.σ s y = y
  · simp [n]
  rintro (j | ⟨j, i⟩)
  · exact mask y n j
  by_cases t:m y (s, .inl j) = 1
  · exact congrFun ((iffElimInl e₁ hk C m s j (fun y j' n e => mask y n j') _).1 (H j) y (by simp [n, t])) i
  · exact (sp _ _ _ _ t).trans (sp _ _ _ _ (mask y n j ▸ t)).symm
omit [Fintype R] in
omit [Val] in
/-- 将cardLeN化为积 -/
lemma inrEqElim (hk:card J ≤ 2^k) (C:smMat23 π) (m:J → Bool × sm75 R w → F) (y s o) :
    cardLeN e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      adjTop (C.σ s y ≠ y)*o.elim 1 fun j => m y (s, .inl j) := by
  simp only [cardLeN, evalEqUniv, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, C.condE2 hk, C.add505]
omit [Fintype R] in
omit [Val] in
/-- 把cardLeN化为adjTop -/
lemma inr15 (hk:card J ≤ 2^k) (C:smMat23 π) (m:J → Bool × sm75 R w → F) (y s o) :
    cardLeN e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) = adjTop (C.toPAct s y) := by
  simp only [cardLeN, evalEqUniv, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, C.condE2 hk]
end
end APF.DCB.HtTransferA
end

/- P.M77604 -/
section
namespace APF.DCB.HtTransferA
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
variable {J:Type} [Fintype J] {π:Equiv.Perm J}
namespace smMat23
variable (C:smMat23 π)
/-- 由C.σ构造fderivInl -/
def fderivInl (p:J × Bool):J × Bool := (C.σ p.2 p.1, p.2)
/-- 取满足¬ C.toPAct p.2 p.1的子型 -/
abbrev InlH := {p:J × Bool // ¬ C.toPAct p.2 p.1}
omit [Val] in
/-- 用C.σ p.2 p.1=p.1刻画fderivInl -/
lemma iffIffConj (p:J × Bool):C.fderivInl p = p ↔ C.σ p.2 p.1 = p.1 := by simp [fderivInl, Prod.ext_iff]
omit [Val] in
/-- 推出C.fderivInl (C.fderivInl p)=p -/
lemma pE14 (p:J × Bool):C.fderivInl (C.fderivInl p) = p := by simp [fderivInl, C.inv]
omit [Val] in
/-- 构造C.fderivInl所需见证 -/
lemma conjE (p:J × Bool):C.fderivInl (C.fderivInl p) = p ∧ (C.fderivInl p = p → ¬ C.toPAct p.2 p.1) ∧
    (C.fderivInl p ≠ p → (¬ C.toPAct (C.fderivInl p).2 (C.fderivInl p).1 ↔ ¬ ¬ C.toPAct p.2 p.1)) :=
  ⟨C.pE14 p, fun h t => C.yNe t ((C.iffIffConj p).1 h), fun h => not_congr (C.iffIffYNe (mt (C.iffIffConj p).2 h))⟩
/-- 按条件分段定义rep -/
def rep (p:J × Bool):C.InlH :=
  if h:C.toPAct p.2 p.1 then ⟨C.fderivInl p, fun t => (C.iffIffYNe (C.yNe h)).1 t h⟩ else ⟨p, h⟩
omit [Val] in
/-- 推出C.rep r.1=r -/
lemma repEqR (r:C.InlH):C.rep r.1 = r := dite_eq_right r.2
omit [Val] in
/-- 推出C.rep (C.fderivInl p)=C.rep p -/
lemma rep7 (p:J × Bool):C.rep (C.fderivInl p) = C.rep p := by
  have := C.conjE p
  unfold rep
  split_ifs <;> simp only [Subtype.mk.injEq] <;> grind
omit [Val] in
/-- 分类证明rep11 -/
lemma rep11 (p:J × Bool):(C.rep p).1 = p ∨ (C.rep p).1 = C.fderivInl p := by
  unfold rep; split_ifs <;> simp
omit [Val] in
/-- 由congrFun推得iccEqRange -/
lemma iccEqRange {V:Type} [Fintype V] (G:(J × Bool → V) → sm3) :
    ∑ m:J × Bool → V, adjTop (∀ p, m p = m (C.fderivInl p))*G m = ∑ μ:C.InlH → V, G fun p => μ (C.rep p) := by
  refine (Fintype.sum_of_injective (fun (μ:C.InlH → V) p => μ (C.rep p)) (fun μ μ' e => funext fun r => ?_) _ _
    (fun m n => ?_) fun μ => ?_).symm
  · simpa [C.repEqR] using congrFun e r
  · refine mul_eq_zero_of_left (valEqZero9 fun e => n ⟨fun r => m r, funext fun p => ?_⟩) _
    rcases C.rep11 p with t | t <;> simp only [t, ← e]
  · rw [one2 fun p => by simp only [C.rep7], one_mul]
end smMat23
variable {R L:Type} [Fintype R] [Fintype L] {k τ w:ℕ} (e₁:Bool × Fin k ↪ Fin τ) (e₂:Fin 3 × Fin k ↪ Fin w)
  (e₃:R ↪ Fin w) (A:Bool → (sm75 R w ⊕ Bool × L → F) → sm3) (c:J → Option (Bool × Fin τ) → F)
/-- 用连乘定义inlGt -/
def inlGt (x:J × Bool × L → F) (y:(J × sm25 R) × BtA R τ w → F):sm3 :=
  ∏ j, argA2 e₁ e₂ e₃ A (Fintype.equivFin J j)
    (Sum.elim (Sum.elim (c j) fun p => x (j, p)) fun p => y ((j, p.1), p.2))
/-- 按条件分段定义mat73 -/
def mat73 (x:J × Bool × L → F) (v:J × L → F) (p:J × Bool) (q:Bool × L):F :=
  if q.1 = p.2 then x (p.1, q) else v (p.1, q.2)
/-- 由cardLeN构造idealA -/
def smMat23.idealA (C:smMat23 π) (m:J × Bool → sm75 R w → F):(J × sm25 R) × BtA R τ w → F :=
  cardLeN e₁ e₂ e₃ c (C.u k) fun j q => m (j, q.1) q.2
/-- 按条件分段定义mvPEqEval -/
def smMat23.mvPEqEval (C:smMat23 π) (X:J × Bool → Bool × L → F) (r:J × Bool) (μ:sm75 R w → F):sm3 :=
  if C.fderivInl r = r then adjTop (μ = 0 ∧ ∀ i, X r (false, i) = X r (true, i))
  else ∏ b, A b (Sum.elim μ (X (cond b (C.fderivInl r) r)))
/-- 要求θ (j,i)=0 -/
def Elim5:Prop := ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → ∀ j i, a j = 0 → θ (j, i) = 0
variable {A c}
omit [Val] [Fintype R] [Fintype L] in
/-- 分类得m (.inr (j,i))=0 -/
lemma inrEqZero8 (h2:Elim5 A) {g g' m x} (h:exNumMvP A g g' m x ≠ 0) (j i) (t:m (.inl j) ≠ 1) :
    m (.inr (j, i)) = 0 := by
  rw [exNumMvP, ← Sum.elim_comp_inl_inr m] at h
  have t:m (.inl j) = 0 := (aId3 _).resolve_right t
  split_ifs at h
  exacts [h2 _ _ _ _ h j i t, h2 _ _ _ _ h j i t, congrFun (prodIndep h).1 (.inr (j, i))]
omit [Fintype R] in
omit [Val] in
/-- 用y刻画量化式 -/
lemma smIff (hk:card J ≤ 2^k) (h:NameKind c π) (C:smMat23 π) (y:(J × sm25 R) × BtA R τ w → F)
    (m:J → Bool × sm75 R w → F):(∀ j, Sm50 e₁ e₂ e₃ (Fintype.equivFin J j) (c j) (fun p => y ((j, p.1), p.2))
      (C.u k j) (m j)) ↔ y = cardLeN e₁ e₂ e₃ c (C.u k) m := by
  refine ⟨fun n => funext fun p => (n p.1.1).1 (p.1.2, p.2), fun e j => ⟨fun p => congrFun e _, ?_, fun t p => ?_⟩⟩
  · simpa [funext (C.condE hk _ _)] using (C.lab C.a).2 rfl (π⁻¹ j)
  · simp [smMat23.u, (Equiv.symm_apply_eq π).2 (h.idle j t).symm]
omit [Val] in
/-- 验证积满足F -/
theorem centerInv (hk:card J ≤ 2^k) (h2:Elim5 A) (h:NameKind c π) (C:smMat23 π) (x y) :
    inlGt e₁ e₂ e₃ A c x y*PrA y = ∑ v, ∑ m:J × Bool → sm75 R w → F, adjTop (∀ p, m p = m (C.fderivInl p)) *
      (adjTop (y = C.idealA e₁ e₂ e₃ c m) *
        ∏ p, exNumMvP A (adjTop (C.toPAct p.2 p.1)) (adjTop (C.toPAct p.2 (C.σ p.2 p.1))) (m p) (mat73 x v p)) := by
  simp only [inlGt, argA2, ← sum8, sum_mul]
  rw [Fintype.sum_eq_single (C.u k), ← sum10]
  swap
  · intro u hu
    refine sum_eq_zero fun v _ => sum_eq_zero fun m _ => by_contra fun n => hu ?_
    simp only [mul_eq_zero, not_or, exMvIdeal, prod_mul_distrib, prodId] at n
    have ok := prodIndep n.1.1
    obtain rfl:y = cardLeN e₁ e₂ e₃ c u m := funext fun p => (ok p.1.1).1 (p.1.2, p.2)
    exact uId7 e₁ e₂ e₃ h C (fun j => (ok j).2.1) (fun j => (ok j).2.2) n.2
  refine sum_congr rfl fun v _ => (sumEquivEquivGt _).trans (sum_congr rfl fun m _ => ?_)
  simp only [exMvIdeal, prod_mul_distrib, prodId, Sum.elim_inl, Sum.elim_inr, smIff e₁ e₂ e₃ hk h C, C.condE2 hk,
    Fintype.prod_prod_type, Bool.cond_true, Bool.cond_false]
  rw [mul_comm]
  change PrA y*(adjTop (y = C.idealA e₁ e₂ e₃ c m) * ∏ j, ∏ s, exNumMvP A _ _ (m (j, s)) (mat73 x v (j, s))) = _
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain rfl := prodIndep (left_ne_zero_of_mul z)
  refine (inlRecEq e₁ e₂ e₃ hk h C _ fun s y j i t => inrEqZero8 h2 (prod_ne_zero_iff.1 (prod_ne_zero_iff.1
    (right_ne_zero_of_mul z) y (mem_univ _)) s (mem_univ _)) j i t).trans (propextExactsEq ?_)
  exact ⟨fun H p => funext (H p.2 p.1), fun H s y => congrFun (H (y, s))⟩
omit [Fintype R] [Fintype L] in
omit [Val] in
/-- 由prod_congr推得repEqInl -/
lemma repEqInl (C:smMat23 π) (μ:C.InlH → sm75 R w → F) (X:J × Bool → Bool × L → F) :
    ∏ p:J × Bool, exNumMvP A (adjTop (C.toPAct p.2 p.1)) (adjTop (C.toPAct p.2 (C.σ p.2 p.1))) (μ (C.rep p)) (X p) =
      ∏ r:C.InlH, C.mvPEqEval A X r (μ r) := by
  rw [prod_pair C.conjE]
  refine prod_congr (by ext; simp) fun r _ => ?_
  rw [C.rep7, C.repEqR, smMat23.mvPEqEval]
  by_cases n:C.fderivInl r = r
  · simp [exNumMvP, n, (C.iffIffConj _).1 n, r.2, funext_iff (α := L)]
  · have := (C.iffIffYNe (mt (C.iffIffConj _).2 n)).2 r.2
    simp only [n, ite_false, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
    simp [exNumMvP, smMat23.fderivInl, r.2, this, mul_comm]
omit [Val] in
/-- 逐项证连乘保持F -/
theorem idealGtRep (hk:card J ≤ 2^k) (h2:Elim5 A) (h:NameKind c π) (C:smMat23 π) (x)
    (G:((J × sm25 R) × BtA R τ w → F) → sm3): ∑ y, G y*(inlGt e₁ e₂ e₃ A c x y*PrA y) =
      ∑ v, ∑ μ:C.InlH → sm75 R w → F, G (C.idealA e₁ e₂ e₃ c fun p => μ (C.rep p)) *
        ∏ r:C.InlH, C.mvPEqEval A (mat73 x v) r (μ r) := by
  simp only [centerInv e₁ e₂ e₃ hk h2 h C, C.iccEqRange, repEqInl, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun v _ => sum_comm.trans (sum_congr rfl fun μ _ => ?_))
  simp only [mul_left_comm (G _), sum4]
omit [Val] in
/-- 改写证使y与C.idealA相等 -/
lemma ideal22 (hk:card J ≤ 2^k) (h2:Elim5 A) (h:NameKind c π) (C:smMat23 π) {x y}
    (n:inlGt e₁ e₂ e₃ A c x y*PrA y ≠ 0) :
    ∃ m:J × Bool → sm75 R w → F, (∀ p, m p = m (C.fderivInl p)) ∧ y = C.idealA e₁ e₂ e₃ c m := by
  rw [centerInv e₁ e₂ e₃ hk h2 h C] at n
  obtain ⟨v, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨m, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  exact ⟨m, prodIndep (left_ne_zero_of_mul n), prodIndep (left_ne_zero_of_mul (right_ne_zero_of_mul n))⟩
omit [Val] in
/-- 逐点，将adjTop展开为求和 -/
lemma smEqMat4 (C:smMat23 π) (x:J × Bool × L → F) :
    (adjTop (∀ y i, x (y, false, i) = x (π y, true, i)):sm3) =
      ∑ v, adjTop (∀ p i, mat73 x v p (false, i) = mat73 x v (C.fderivInl p) (true, i)) := by
  simp only [Prod.forall, Bool.forall_bool, forall_and, mat73, smMat23.fderivInl, ← C.comp, ite_true, ite_false,
    Bool.false_eq_true, Bool.true_eq_false]
  exact (sum19 (fun v h y i => (h.1 y i).trans (h.2 _ i)) fun h => ⟨fun p => x (C.σ false p.1, false, p.2),
    ⟨fun y i => by simp [C.inv], fun y i => by simpa [C.inv] using h (C.σ false y) i⟩, fun v h =>
    funext fun p => by simpa [C.inv] using (h.1 (C.σ false p.1) p.2).symm⟩).symm
end
end APF.DCB.HtTransferA
end

/- P.M44252 -/
section
namespace APF.DCB.HtTransferA
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
variable {J ι α:Type}
omit [Val] in
/-- 逐点传递MvPInlCarrier条件 -/
lemma cardGt11 {K:Type} [Fintype K] {A:ℕ} {φ:K → (ι → F) → α} (h: ∀ k, MvPInlCarrier A (φ k)) :
    MvPInlCarrier (card K*A) fun x k => φ k x := by
  choose s a b using h
  exact ⟨univ.biUnion s, card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun k _ => a k), fun x y e =>
    funext fun k => b k x y fun i h => e i (mem_biUnion.2 ⟨k, mem_univ _, h⟩)⟩
section
variable (g:ℕ → Equiv.Perm J) (ty:J → Bool → Prop)
/-- 逐分支定义rkE -/
def rkE:ℕ → J → Prop
  | 0, _ => True
  | r+1, j => rkE r j ∧ ¬ (ty j false ∧ ty (g r j) true ∧ rkE r (g r j)) ∧
      ¬ (ty j true ∧ ty ((g r)⁻¹ j) false ∧ rkE r ((g r)⁻¹ j))
omit [Val] in
/-- 对h归纳得rkE g ty r j -/
lemma rkBd37 {r r' j} (h:r ≤ r'):rkE g ty r' j → rkE g ty r j := by
  induction h with
  | refl => exact id
  | step _ i => exact fun h => i h.1
omit [Val] in
/-- 对r归纳传递MvPInlCarrier条件 -/
lemma powGtRk {ty:(ι → F) → J → Bool → Prop} (h: ∀ j, MvPInlCarrier 2 (ty · j)) (r j) :
    MvPInlCarrier (2*6^r) fun x => (ty x j, rkE g (ty x) r j) := by
  induction r generalizing j with
  | zero => exact (h j).starE (MvPInlCarrier.const (A := 0) ()) fun a _ => (a, True)
  | succ r i => exact ((i j).starE ((i (g r j)).starE (i ((g r)⁻¹ j)) Prod.mk) fun a b => (a.1, a.2 ∧
      ¬ (a.1 false ∧ b.1.1 true ∧ b.1.2) ∧ ¬ (a.1 true ∧ b.2.1 false ∧ b.2.2))).mono (by omega)
variable (D:ℕ)
/-- 按条件分段定义valStrictBd -/
def valStrictBd (r:Fin (D+1)):Equiv.Perm J := if r.1 = D then 1 else g r
/-- 验证匹配的ty -/
def Rk2 (y:J) (r:Fin (D+1)):Prop := ty ((valStrictBd g D r)⁻¹ y) false ∧ rkE g ty r ((valStrictBd g D r)⁻¹ y) ∧ rkE g ty r y ∧
  (r.1 ≠ D → ty y true)
variable {g ty D}
omit [Val] in
/-- 由Rk2推得notRkE -/
lemma notRkE {y r r'} (h:Rk2 g ty D y r) (l:r.1 < r') (l':r' ≤ D) :
    ¬ rkE g ty r' y ∧ ¬ rkE g ty r' ((valStrictBd g D r)⁻¹ y) := by
  have n:r.1 ≠ D := by omega
  simp only [Rk2, valStrictBd, n, ite_false] at h ⊢
  exact ⟨fun f => (rkBd37 _ _ l f).2.2 ⟨h.2.2.2 n, h.1, h.2.1⟩, fun f => (rkBd37 _ _ l f).2.1
    ⟨h.1, by simpa using h.2.2.2 n, by simpa using h.2.2.1⟩⟩
omit [Val] in
/-- 推出r=r' -/
lemma rId7 {y y' r r'} (h:Rk2 g ty D y r) (h':Rk2 g ty D y' r')
    (e:y = y' ∨ (valStrictBd g D r)⁻¹ y = (valStrictBd g D r')⁻¹ y'):r = r' := by
  have := notRkE h (r' := r') (l' := r'.is_le); have := notRkE h' (r' := r) (l' := r.is_le)
  have := h.2; have := h'.2; grind
omit [Val] in
/-- 选取s满足Rk2 -/
lemma exAbsurdSucc {j r} (l:r ≤ D) (h: ¬ rkE g ty r j) :
    ∃ s, ty j false ∧ Rk2 g ty D (valStrictBd g D s j) s ∨ ty j true ∧ Rk2 g ty D j s := by
  induction r with
  | zero => exact absurd trivial h
  | succ r i =>
    by_cases q:rkE g ty r j
    · exact ⟨⟨r, by omega⟩, by simp [Rk2, valStrictBd, (Nat.lt_of_succ_le l).ne, q, rkE] at h ⊢; grind⟩
    · exact i (by omega) q
end
/-- 按条件分段定义selA -/
def selA {K V:Type} [Zero V] (p:K → Prop) (v:K → V):V := if h: ∃ k, p k then v h.choose else 0
variable [Fintype J] {smEnd:Type} [Fintype smEnd] {t n:ℕ} (g:ℕ → Equiv.Perm J) (D:ℕ) (e₄:smEnd ↪ Fin t)
  (e₅:Fin n ↪ Fin t) (c:J × (Bool ⊕ smEnd) → F)
/-- 验证匹配的c -/
def idealSpan4 (j:J) (b:Bool):Prop := c (j, .inl true) = 1 ∧ (c (j, .inl false) = 1 ↔ b = true)
/-- 要求∃s,Rk2 g (idealSpan4 c) D y s -/
def mvDvdDiagonal (y:J):Prop := ∃ s, Rk2 g (idealSpan4 c) D y s
/-- 按条件分段定义constSA -/
def constSA (y:J):J := if h:mvDvdDiagonal g D c y then (valStrictBd g D h.choose)⁻¹ y else y
/-- 验证匹配的cond -/
def finAdj (b:Bool) (y:J):Prop := cond b (Rk2 g (idealSpan4 c) D y (.last D)) (idealSpan4 c y true ∧ ¬ ∃ s, Rk2 g (idealSpan4 c) D y s)
/-- 通过extend构造degEqVal -/
def degEqVal (y:J):Fin t → F := Function.extend e₄ (fun i => c (y, .inr i)) 0
/-- 由cond构造valLtOne5 -/
def valLtOne5 (v:J → F) (b:Bool) (y:J):F :=
  cond b (adjTop (idealSpan4 c y true)*v y) (selA (Rk2 g (idealSpan4 c) D y) fun s => v ((valStrictBd g D s)⁻¹ y))
/-- 由i.elim构造comapE -/
def comapE (ν:Bool → J → Fin n → F) (y:J) (i:Option (Bool × Fin (t+1))):F :=
  i.elim (adjTop (idealSpan4 c y true ∨ finAdj g D c true y)) fun i => Fin.cases (motive := fun _ => F) (adjTop (finAdj g D c i.1 y))
    (fun j => if finAdj g D c i.1 y then Function.extend e₅ (ν i.1 y) 0 j else valLtOne5 g D c (degEqVal e₄ c · j) i.1 y) i.2
/-- 由valLeOne构造rkId2 -/
def rkId2 (n:ℕ) (b:Bool) (y:J):Fin n → F := valLeOne n (rkLeMinpoly (finAdj g D c b) y)
variable {g D c}
omit [Val] [Fintype J] [Fintype smEnd] in
/-- 化简得¬ idealSpan4 c y true -/
lemma notSpan {y} (a:idealSpan4 c y false): ¬ idealSpan4 c y true := fun b => by simpa using a.2.symm.trans b.2
omit [Val] [Fintype J] [Fintype smEnd] in
/-- 化简验证idealSpan4 -/
lemma idealSpan16 {y} (h:mvDvdDiagonal g D c y):idealSpan4 c (constSA g D c y) false := by
  simp only [constSA, dite_eq_left h]; exact h.choose_spec.1
omit [Fintype J] [Fintype smEnd] in
omit [Val] in
/-- 化简得y=z -/
lemma yEqZ3 {y z} (h:mvDvdDiagonal g D c y) (h':mvDvdDiagonal g D c z) (e:constSA g D c y = constSA g D c z):y = z := by
  simp only [constSA, dite_eq_left h, dite_eq_left h'] at e
  rw [rId7 h.choose_spec h'.choose_spec (.inr e)] at e
  exact Equiv.injective _ e
omit [Fintype J] [Fintype smEnd] in
omit [Val] in
/-- 选取y满足mvDvdDiagonal -/
lemma xE97 {x} (h:idealSpan4 c x false): ∃ y, mvDvdDiagonal g D c y ∧ constSA g D c y = x := by
  obtain ⟨s, k⟩: ∃ s, Rk2 g (idealSpan4 c) D (valStrictBd g D s x) s := by
    by_cases f:rkE g (idealSpan4 c) D x
    · exact ⟨.last D, by simp [Rk2, valStrictBd, h, f]⟩
    · exact (exAbsurdSucc le_rfl f).imp fun s k => (k.resolve_right fun k => notSpan h k.1).2
  have k':mvDvdDiagonal g D c _ := ⟨s, k⟩
  exact ⟨_, k', by rw [constSA, dite_eq_left k', rId7 k'.choose_spec k (.inl rfl)]; simp⟩
omit [Val] [Fintype J] [Fintype smEnd] in
/-- 分类求valLtOne5的值 -/
lemma ifPosPosEq (v:J → F) (y):valLtOne5 g D c v false y = if mvDvdDiagonal g D c y then v (constSA g D c y) else 0 := by
  by_cases h:mvDvdDiagonal g D c y
  · rw [ite_eq_left h, constSA, dite_eq_left h]; exact dite_eq_left h
  · rw [ite_eq_right h]; exact dite_eq_right h
omit [Val] [Fintype J] [Fintype smEnd] in
/-- 分类求valLtOne5的值 -/
lemma idealSpan11 (v:J → F) (y):valLtOne5 g D c v true y = if idealSpan4 c y true then v y else 0 := by
  by_cases t:idealSpan4 c y true <;> simp [valLtOne5, t]
omit [Val] [Fintype J] [Fintype smEnd] in
/-- 用mvDvdDiagonal刻画finAdj -/
lemma idealSpanIff6 (y):finAdj g D c true y ↔ mvDvdDiagonal g D c y ∧ ¬ idealSpan4 c y true := by
  refine ⟨fun h => ⟨⟨_, h⟩, notSpan (by simpa [valStrictBd] using h.1)⟩, fun ⟨⟨s, h⟩, n⟩ => ?_⟩
  obtain rfl:s = .last D := Fin.ext (not_not.1 fun e => n (h.2.2.2 e))
  exact h
omit [Val] [Fintype J] [Fintype smEnd] in
/-- 用idealSpan4刻画finAdj -/
lemma idealSpanIff5 (y):finAdj g D c false y ↔ idealSpan4 c y true ∧ ¬ mvDvdDiagonal g D c y := .rfl
omit [Val] [Fintype J] [Fintype smEnd] in
/-- 用idealSpan4刻画comapE -/
lemma comapIffSpan (ν:Bool → J → Fin n → F) (y):comapE g D e₄ e₅ c ν y none = 1 ↔ idealSpan4 c y true ∨ mvDvdDiagonal g D c y :=
  pIff.trans (by rw [idealSpanIff6]; tauto)
/-- 要求InlGrind含fderivInl及role -/
structure InlGrind (c:J × (Bool ⊕ smEnd) → F) (μ:J → J):Prop where
  fderivInl: ∀ y, c (y, .inl true) = 1 → InlInrH (fun j k => c (j, k)) y (μ y)
  role: ∀ y, c (y, .inl true) = 1 → c (y, .inl false) ≠ c (μ y, .inl false)
  uniq: ∀ y, c (y, .inl true) = 1 → ∀ z, InlInrH (fun j k => c (j, k)) y z → z = y ∨ z = μ y
omit [Val] [Fintype J] [Fintype smEnd] in
/-- 选取μ使InlGrind c μ -/
lemma exGrind (h:rangeRenaming fun j k => c (j, k)): ∃ μ, InlGrind c μ := by
  choose! μ m1 prodEqMul maxLeMaxRightMap using h
  exact ⟨μ, m1, prodEqMul, maxLeMaxRightMap⟩
namespace InlGrind
variable {μ:J → J} (h:InlGrind c μ)
include h
omit [Val] [Fintype J] [Fintype smEnd] in
/-- 化简得idealSpan4 c (μ y) !b -/
lemma idealSpan25 {y b} (a:idealSpan4 c y b):idealSpan4 c (μ y) !b := by
  have two: ∀ a b:F, a ≠ b → (b = 1 ↔ ¬ a = 1) := by decide
  exact ⟨(h.fderivInl y a.1).2.1, by rw [two _ _ (h.role y a.1), a.2]; simp⟩
omit [Val] [Fintype J] [Fintype smEnd] in
/-- 用z=μ y刻画量化式 -/
lemma inrIff4 {y b} (z) (a:idealSpan4 c y b) (a':idealSpan4 c z (!b)):(∀ i, c (y, .inr i) = c (z, .inr i)) ↔ z = μ y :=
  ⟨fun t => (h.uniq y a.1 z ⟨a.1, a'.1, t⟩).resolve_left (by rintro rfl; simpa using a.2.symm.trans a'.2),
    by rintro rfl; exact (h.fderivInl y a.1).2.2⟩
omit [Val] [Fintype J] [Fintype smEnd] in
/-- 化简得μ (μ y)=y -/
lemma fderivE {y b} (a:idealSpan4 c y b):μ (μ y) = y :=
  ((h.inrIff4 _ (h.idealSpan25 a) (by simpa)).1 fun j => ((h.inrIff4 _ a (h.idealSpan25 a)).2 rfl j).symm).symm
omit [Val] [Fintype smEnd] in
/-- 化简估计基数的上界 -/
lemma rkLeNcard (b): #{y | idealSpan4 c y b} ≤ #{y | idealSpan4 c y !b} :=
  card_le_card_of_injOn μ (fun y a => by simpa using h.idealSpan25 (b := b) (by simpa using a)) fun y a z a' e => by
    rw [← h.fderivE (y := y) (b := b) (by simpa using a), e, h.fderivE (b := b) (by simpa using a')]
omit [Fintype smEnd] in
omit [Val] in
/-- 由filter_filter推得idealBijEq -/
lemma idealBijEq: #{y | finAdj g D c true y} = #{y | finAdj g D c false y} := by
  have a: #{y | mvDvdDiagonal g D c y} = #{y | idealSpan4 c y false} := card_bij (fun y _ => constSA g D c y)
    (by simpa using fun y => idealSpan16) (by simpa using fun y h z => yEqZ3 h) (by simpa using fun y => xE97)
  have b := card_filter_add_card_filter_not (s := {y | mvDvdDiagonal g D c y}) (idealSpan4 c · true)
  have b' := card_filter_add_card_filter_not (s := {y | idealSpan4 c y true}) (mvDvdDiagonal g D c)
  have := h.rkLeNcard true; have := h.rkLeNcard false
  simp only [filter_filter, idealSpanIff6, idealSpanIff5, and_comm (a := mvDvdDiagonal g D c _) (b := idealSpan4 c _ true), Bool.not_true,
    Bool.not_false] at *
  omega
omit [Fintype smEnd] in
omit [Val] in
/-- 反证时用card J控制乘Q的积 -/
lemma mvPLeRk {Q:ℕ} (hg: ∀ A B:Finset J, card J < Q * #A → card J < Q * #B → ∃ r < D, ∃ a ∈ A, g r a ∈ B) :
    Q * #{y | finAdj g D c true y} ≤ card J := by
  refine le_of_not_gt fun H => ?_
  obtain ⟨i, hi, x, a, b⟩ := hg _ _ H (h.idealBijEq ▸ H)
  have a:Rk2 .. := (mem_filter.1 a).2
  have b := (mem_filter.1 b).2
  simp only [Rk2, valStrictBd, Fin.val_last, ite_true] at a
  refine (rkBd37 _ _ hi a.2.1).2.1 ⟨a.1, b.1, rkBd37 _ _ hi.le (by_contra fun f => ?_)⟩
  obtain ⟨s, f⟩ := exAbsurdSucc le_rfl f
  exact f.elim (fun f => notSpan f.1 b.1) fun f => b.2 ⟨s, f.2⟩
omit [Val] [Fintype smEnd] in
/-- 用和控制乘2的积 -/
lemma comapLeInl (ν:Bool → J → Fin n → F) :
    2*wt (comapE g D e₄ e₅ c ν · none) ≤ wt (fun j => c (j, .inl true))+2 * #{y | finAdj g D c true y} := by
  have a:wt (comapE g D e₄ e₅ c ν · none) ≤ _ := (card_le_card fun y h => mem_union.2
    ((pIff.1 (mem_filter.1 h).2).imp (fun t => mem_filter.2 ⟨mem_univ y, t⟩)
      fun t => mem_filter.2 ⟨mem_univ y, t⟩)).trans (card_union_le {y | idealSpan4 c y true} {y | finAdj g D c true y})
  have b: #{y | idealSpan4 c y true} + #{y | idealSpan4 c y false} ≤ wt fun j => c (j, .inl true) := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ a b => notSpan b a)]
    exact card_le_card fun y h => by
      simp only [mem_union, mem_filter, mem_univ, true_and] at h ⊢; exact h.elim (·.1) (·.1)
  have := h.rkLeNcard true
  simp only [Bool.not_true] at this
  omega
/-- 验证匹配的mvDvdDiagonal -/
def IdealCard (g:ℕ → Equiv.Perm J) (D:ℕ) (c:J × (Bool ⊕ smEnd) → F) (μ:J → J) (y z:J):Prop :=
  mvDvdDiagonal g D c y ∧ z = μ (constSA g D c y) ∨ ¬ mvDvdDiagonal g D c y ∧ ¬ idealSpan4 c z true ∧ rkLeMinpoly (finAdj g D c false) y = rkLeMinpoly (finAdj g D c true) z
omit [Val] [Fintype smEnd] in
/-- 用IdealCard刻画量化式 -/
lemma comapIff3 (hk:card J < 2^n) {y z} (a:idealSpan4 c y true ∨ mvDvdDiagonal g D c y) (b:idealSpan4 c z true ∨ mvDvdDiagonal g D c z) :
    (∀ i, comapE g D e₄ e₅ c (rkId2 g D c n) y (some (false, i)) = comapE g D e₄ e₅ c (rkId2 g D c n) z (some (true, i))) ↔
      IdealCard g D c μ y z := by
  have v: ∀ S j, fldNorm (valLeOne n (rkLeMinpoly S j)) = rkLeMinpoly (J := J) S j := fun S j => kId ((card_le_univ _).trans_lt hk)
  simp only [IdealCard, comapE, Option.elim, Fin.forall_fin_succ (n := t), Fin.cases_zero, Fin.cases_succ, ifPosPosEq, idealSpan11,
    idealSpanIff6, idealSpanIff5]
  have := fun k:mvDvdDiagonal g D c y => h.idealSpan25 (idealSpan16 k)
  have := fun k:mvDvdDiagonal g D c y => h.inrIff4 z (idealSpan16 k)
  by_cases p:mvDvdDiagonal g D c y <;> by_cases p':idealSpan4 c z true <;> simp only [p, p', or_false, false_or] at a b <;>
    simp [p, p', a, b, degEqVal, extendIff, rkId2, ← funext_iff (β := fun _:Fin n => F), ← injA.eq_iff, v] <;> grind
omit [Fintype smEnd] in
omit [Val] in
/-- 选取置换满足NameKind -/
theorem cardLeFac (hk:card J < 2^n): ∃ π:Equiv.Perm J, NameKind (comapE g D e₄ e₅ c (rkId2 g D c n)) π ∧ ∀ v:J → F,
    (∀ a b, InlInrH (fun j k => c (j, k)) a b → v a = v b) ↔ ∀ y, valLtOne5 g D c v false y = valLtOne5 g D c v true (π y) := by
  choose! π p1 p2 using fun y (a:idealSpan4 c y true ∨ mvDvdDiagonal g D c y) =>
    show ∃ z, (idealSpan4 c z true ∨ mvDvdDiagonal g D c z) ∧ IdealCard g D c μ y z from by
      by_cases p:mvDvdDiagonal g D c y
      · exact ⟨_, .inl (h.idealSpan25 (idealSpan16 p)), .inl ⟨p, rfl⟩⟩
      · obtain ⟨z, b, e⟩ := nId5 (S := finAdj g D c true)
          ((cardLtFinLt ((idealSpanIff5 y).2 ⟨by tauto, p⟩)).trans_eq h.idealBijEq.symm)
        exact ⟨z, .inr ((idealSpanIff6 z).1 b).1, .inr ⟨p, ((idealSpanIff6 z).1 b).2, e.symm⟩⟩
  have t1 := fun y (k:mvDvdDiagonal g D c y) => h.idealSpan25 (idealSpan16 k)
  have t3A := fun y (k:mvDvdDiagonal g D c y) => h.fderivE (idealSpan16 k)
  obtain ⟨π', hπ⟩: ∃ π':Equiv.Perm J, ∀ y, π' y = if idealSpan4 c y true ∨ mvDvdDiagonal g D c y then π y else y :=
    ⟨.ofBijective (fun y => if idealSpan4 c y true ∨ mvDvdDiagonal g D c y then π y else y)
      (Finite.injective_iff_bijective.1 fun y z h => by
        have := p1 y; have := p1 z; have := p2 y; have := p2 z
        have := yEqZ3 (g := g) (D := D) (c := c) (y := y) (z := z)
        have := idealSpanIff5 (g := g) (D := D) (c := c) y; have := idealSpanIff5 (g := g) (D := D) (c := c) z
        have := t3A y; have := t3A z; have := iEqJ (S := finAdj g D c false) (i := y) (j := z)
        have := t1 y; have := t1 z
        unfold IdealCard at *; grind), fun _ => rfl⟩
  refine ⟨π', ⟨fun y k => by rw [hπ, ite_eq_right (mt (comapIffSpan e₄ e₅ _ y).2 k)], fun y z a b => ?_⟩, fun v => ?_⟩
  · rw [comapIffSpan] at a b
    have := p1 y a; have := p2 y a; have := iEqJ (S := finAdj g D c true) (i := z) (j := π y)
    have := idealSpanIff6 (g := g) (D := D) (c := c) z; have := idealSpanIff6 (g := g) (D := D) (c := c) (π y)
    rw [h.comapIff3 e₄ e₅ hk a b, hπ, ite_eq_left a]; unfold IdealCard at *; grind
  simp only [ifPosPosEq, idealSpan11, hπ]
  refine ⟨fun H y => ?_, fun H y z t => ?_⟩
  · have := p2 y; have := t1 y; have := fun k:mvDvdDiagonal g D c y => H _ _ (h.fderivInl _ (idealSpan16 k).1)
    unfold IdealCard at *; grind
  have k: ∀ y, idealSpan4 c y false → v y = v (μ y) := fun y t => by
    obtain ⟨y, t', rfl⟩ := xE97 (g := g) (D := D) t
    have := p2 y; have := t1 y t'; have := H y
    unfold IdealCard at *; grind
  rcases h.uniq y t.1 z t with rfl | rfl
  · rfl
  by_cases b:c (y, .inl false) = 1
  · rw [k _ (h.idealSpan25 (b := true) ⟨t.1, by simp [b]⟩), h.fderivE (b := true) ⟨t.1, by simp [b]⟩]
  · exact k y ⟨t.1, by simp [b]⟩
end InlGrind
end
end APF.DCB.HtTransferA
end
