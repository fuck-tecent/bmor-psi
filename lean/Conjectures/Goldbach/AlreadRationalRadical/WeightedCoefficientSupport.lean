import Conjectures.Goldbach.AlreadRationalRadical.FiniteCoordinateEncoding

/-! 以标记的权限制有限乘积展开中的系数支撑，估计各层的规模。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType65 {T:Sort*} (_:T):= T

/- P.M42219 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open Fintype (card)
noncomputable section
open W (F)
/-- 取值为2*(2*(frameA.D*h)+1)^i -/
def Frame.ρ (frameA:Frame) (h i:ℕ):ℝ:= 2*(2*(frameA.D*h)+1)^i
section
variable {Z T hExpE EquivPerm4:Type} [Fintype Z] [Fintype T]
/-- 要求EncTopEnc含epA及范数 -/
structure EncTopEnc (D i c:ℕ) (n:ℝ) (L:hExpE → EquivPerm4 → Z → T → T → sm3):Prop where
  epA: ∀ xl ofRealMulVec z tendstoGtCoeff tr,CoeffSupp 0 i (L xl ofRealMulVec z tendstoGtCoeff tr)
  norm: ∀ xl ofRealMulVec, ∑ z, ∑ tendstoGtCoeff, ∑ tr,idealEqLog D (L xl ofRealMulVec z tendstoGtCoeff tr) ≤ 2^c
  left:idealPS6 n fun (p:hExpE × T) (q:EquivPerm4 × Z × T) => L p.1 q.1 q.2.1 p.2 q.2.2
  right:idealPS6 n fun (p:hExpE × Z × T) (q:EquivPerm4 × T) => L p.1 q.1 p.2.1 p.2.2 q.2
/-- 用求和定义sm485 -/
def sm485 (L:hExpE → EquivPerm4 → Z → T → T → sm3) (Φ:Z → T → T → sm3) (xl:hExpE) (ofRealMulVec:EquivPerm4):sm3 :=
  ∑ z, ∑ tendstoGtCoeff, ∑ tr,L xl ofRealMulVec z tendstoGtCoeff tr*Φ z tendstoGtCoeff tr
end
/-- 要求存在矩阵满足有界条件 -/
def SuccH {hExpE EquivPerm4:Type} [Fintype EquivPerm4] (s h k:ℕ) (r:ℝ) (A B:hExpE → EquivPerm4 → ℚ):Prop :=
  ∃ TrdegOverCondition:Matrix hExpE EquivPerm4 ℚ,(TrdegOverCondition.rank:ℝ) ≤ r ∧ (∀ x y, |TrdegOverCondition x y| ≤ k*2^(h+1)) ∧
    ∀ x y,CoreH (2*k/2^s) (A x y) (B x y+TrdegOverCondition x y)
namespace SuccH
variable {hExpE EquivPerm4:Type} [Fintype EquivPerm4] {s h k k':ℕ} {r r':ℝ} {A B C:hExpE → EquivPerm4 → ℚ}
/-- 推出SuccH s h k r' A B -/
lemma mono (H:SuccH s h k r A B) (e:r ≤ r'):SuccH s h k r' A B:= H.imp fun _ a => ⟨a.1.trans e,a.2⟩
/-- 化简得SuccH s h k r A B -/
lemma matZeroApply (hr:0 ≤ r) (H: ∀ x y,CoreH (2*k/2^s) (A x y) (B x y)):SuccH s h k r A B :=
  ⟨0,by simpa using hr,fun x y => by simp only [Matrix.zero_apply,abs_zero]; positivity,
    fun x y => by simpa using H x y⟩
/-- 推出SuccH s h k r A B -/
lemma ofeqA (hr:0 ≤ r) (H: ∀ x y,A x y = B x y):SuccH s h k r A B :=
  matZeroApply hr fun x y => H x y ▸ CoreH.reflA (by positivity) _
/-- 改写得SuccH s h k r A' B' -/
lemma congr {A' B':hExpE → EquivPerm4 → ℚ} (H:SuccH s h k r A B) (e: ∀ x y,A' x y = A x y) (e': ∀ x y,B' x y = B x y) :
    SuccH s h k r A' B':= by
  rwa [show A' = A from funext₂ e,show B' = B from funext₂ e']
/-- 推出SuccH s h (k+k') (r+r') A C -/
lemma trans (H:SuccH s h k r A B) (H':SuccH s h k' r' B C):SuccH s h (k+k') (r+r') A C:= by
  obtain ⟨M,r1,a1,c1⟩:= H
  obtain ⟨M',r2,a2,c2⟩:= H'
  refine ⟨M'+M, ?_,fun x y => ?_,fun x y => ?_⟩
  · have:((M'+M).rank:ℝ) ≤ M'.rank+M.rank:= by exact_mod_cast rankBd5 M' M
    linarith
  · have:= abs_add_le (M' x y) (M x y)
    rw [Matrix.add_apply,Nat.cast_add,add_mul]
    linarith [a1 x y,a2 x y]
  · rw [Matrix.add_apply, ← add_assoc]
    refine ((c1 x y).trans ((c2 x y).elimSumType _)).mono (le_of_eq ?_)
    push_cast
    ring
end SuccH
/-- 展开得0≤frameA.ρ h i -/
lemma Frame.frameNonneg (frameA:Frame) (h i:ℕ):0 ≤ frameA.ρ h i:= by
  unfold Frame.ρ
  positivity
/-- 比较ρ在i和j处 -/
lemma Frame.frameBd (frameA:Frame) (h:ℕ) {i j:ℕ} (e:i ≤ j):frameA.ρ h i ≤ frameA.ρ h j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) e) zero_le_two
section
variable {Z T hExpE EquivPerm4:Type} [Fintype Z] [Fintype T] {D i i' c c' m:ℕ} {n:ℝ} {L:hExpE → EquivPerm4 → Z → T → T → sm3}
  {Φ:Z → T → T → sm3}
/-- 由单调性得EncTopEnc D i' c' n L -/
lemma EncTopEnc.mono (H:EncTopEnc D i c n L) (e:i ≤ i') (e':c ≤ c'):EncTopEnc D i' c' n L :=
  ⟨fun xl ofRealMulVec z a b => (H.epA xl ofRealMulVec z a b).mono le_rfl e,
    fun xl ofRealMulVec => (H.norm xl ofRealMulVec).trans (pow_le_pow_right₀ one_le_two e'),H.left,H.right⟩
/-- 二进循环中有0≤n -/
lemma EncTopEnc.valNonneg3 (H:EncTopEnc D i c n L):0 ≤ n:= H.left.valNonneg3
/-- 二进循环中积非负 -/
private lemma EncTopEnc.rkNonneg (H:EncTopEnc D i c n L) (frameA:Frame) (h j k:ℕ) :
    0 ≤ k*frameA.ρ h j*n*card T/2^frameA.Δ:= by
  have:= H.valNonneg3
  have:= frameA.frameNonneg h j
  positivity
/-- 由单调性传递CoeffSupp条件 -/
lemma EncTopEnc.sm477 (H:EncTopEnc D i c n L) (e:i ≤ i') (he: ∀ z a b,CoeffSupp 0 i' (Φ z a b)) (xl ofRealMulVec) :
    CoeffSupp 0 i' (sm485 L Φ xl ofRealMulVec) :=
  CoeffSupp.mprA fun z _ => CoeffSupp.mprA fun a _ => CoeffSupp.mprA fun b _ => ((H.epA xl ofRealMulVec z a b).mono le_rfl e).mul (he z a b)
/-- 将sm485展开为求和 -/
private lemma smEqSum6 (xl ofRealMulVec):sm485 L Φ xl ofRealMulVec = ∑ q:Z × T × T,L xl ofRealMulVec q.1 q.2.1 q.2.2*Φ q.1 q.2.1 q.2.2:= by
  simp only [sm485,Fintype.sum_prod_type]
/-- 用2^c控制和式 -/
private lemma EncTopEnc.norm' (H:EncTopEnc D i c n L) (xl ofRealMulVec): ∑ q:Z × T × T,idealEqLog D (L xl ofRealMulVec q.1 q.2.1 q.2.2) ≤ 2^c:= by
  simpa only [Fintype.sum_prod_type] using H.norm xl ofRealMulVec
/-- 用2^(c+m)控制idealEqLog -/
lemma EncTopEnc.smLePow14 (H:EncTopEnc D i c n L) (hn: ∀ z a b,idealEqLog D (Φ z a b) ≤ 2^m) (xl ofRealMulVec) :
    idealEqLog D (sm485 L Φ xl ofRealMulVec) ≤ 2^(c+m):= by
  rw [smEqSum6]
  refine (sumBd2 _ _).trans ?_
  simpa using sumLePow7 (M:= fun q (_:Unit) => Φ q.1 q.2.1 q.2.2) (H.norm' xl ofRealMulVec) fun q => by
    simpa using hn _ _ _
/-- 将sm485展开为求和 -/
private lemma smEqSum4 {Y:Type} [Fintype Y] (M G:Z → T → T → Y → sm3) (xl ofRealMulVec) :
    sm485 L (fun z a b => ∑ y,M z a b y*G z a b y) xl ofRealMulVec = ∑ q:(Z × T × T) × Y,
      L xl ofRealMulVec q.1.1 q.1.2.1 q.1.2.2*M q.1.1 q.1.2.1 q.1.2.2 q.2*G q.1.1 q.1.2.1 q.1.2.2 q.2:= by
  simp only [sm485,Fintype.sum_prod_type,mul_sum,mul_assoc]
/-- 用2^(c+m)控制和式 -/
private lemma EncTopEnc.norm13 {Y:Type} [Fintype Y] (H:EncTopEnc D i c n L) {M:Z → T → T → Y → sm3}
    (hn: ∀ z a b, ∑ y,idealEqLog D (M z a b y) ≤ 2^m) (xl ofRealMulVec): ∑ q:(Z × T × T) × Y,
      idealEqLog D (L xl ofRealMulVec q.1.1 q.1.2.1 q.1.2.2*M q.1.1 q.1.2.1 q.1.2.2 q.2) ≤ 2^(c+m):= by
  rw [Fintype.sum_prod_type]
  exact sumLePow7 (L:= fun q:Z × T × T => L xl ofRealMulVec q.1 q.2.1 q.2.2)
    (M:= fun q y => M q.1 q.2.1 q.2.2 y) (H.norm' xl ofRealMulVec) fun q => hn q.1 q.2.1 q.2.2
/-- 化简得idealPS6 (n*n') (sm485 L Φ) -/
private lemma EncTopEnc.sm484 {n':ℝ} (H:EncTopEnc D i c n L) (hl:idealPS6 n' fun a (q:Z × T) => Φ q.1 a q.2) :
    idealPS6 (n*n') (sm485 L Φ) :=
  (H.left.mul (hl.comp Prod.snd Prod.snd)).mprA.congr fun xl ofRealMulVec => by
    simp only [sm485,Fintype.sum_prod_type]
    exact sum_comm
/-- 化简得idealPS6 (n*n') (sm485 L Φ) -/
private lemma EncTopEnc.sm470 {n':ℝ} (H:EncTopEnc D i c n L) (hr:idealPS6 n' fun (q:Z × T) b => Φ q.1 q.2 b) :
    idealPS6 (n*n') (sm485 L Φ) :=
  (H.right.mul (hr.comp Prod.snd Prod.snd)).mprA.congr fun xl ofRealMulVec => by simp only [sm485,Fintype.sum_prod_type]
/-- 由matLePow11推得matLePow4 -/
private lemma EncTopEnc.matLePow4 [Fintype hExpE] [Fintype EquivPerm4] {H:ℕ → ℕ} {h:ℕ} {n':ℝ} (hL:EncTopEnc D i c n L) (hD:0 < D)
    (hi:1 ≤ i) (he: ∀ z a b,CoeffSupp 0 i (Φ z a b)) (hn: ∀ z a b,idealEqLog D (Φ z a b) ≤ 2^m) (hc:c+m ≤ h)
    (hw:idealPS6 n' (sm485 L Φ)) :
    ((Matrix.of fun x y => comapBd H i (sm485 L Φ x y)).rank:ℝ) ≤ (2*(D*h)+1)^i*n' ∧
      ∀ x y, |comapBd H i (sm485 L Φ x y)| ≤ 2^h:= by
  have hn' x y:idealEqLog D (sm485 L Φ x y) ≤ 2^h:= (hL.smLePow14 hn x y).trans (pow_le_pow_right₀ one_le_two hc)
  refine ⟨?_,fun x y => ?_⟩
  · simpa only [Nat.cast_mul,comapBd] using
      matLePow11 (d:= D*h) (RangeSm H i) _ hw (hL.sm477 le_rfl he) fun x y e => finBd hD (hn' x y)
  · exact_mod_cast (subPosSumLe (H:= H) hi (hL.sm477 le_rfl he x y)).trans (hn' x y)
end
section
variable {Z Z' T T' A hExpE EquivPerm4:Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T'] [Fintype A] {D i c m:ℕ}
  {n:ℝ} {L:hExpE → EquivPerm4 → Z' → T' × T → T' × T → sm3} {M:Z' → T' → T' → A → sm3}
/-- 由sm270构造sm391 -/
private def sm391 (L:hExpE → EquivPerm4 → Z' → T' × T → T' × T → sm3) (M:Z' → T' → T' → A → sm3)
    (r:Z' → T' → T' → A → Z) (xl:hExpE) (ofRealMulVec:EquivPerm4) (z:Z) (a b:T):sm3 :=
  sm270 (fun q:(Z' × T' × T') × A => L xl ofRealMulVec q.1.1 (q.1.2.1,a) (q.1.2.2,b)*M q.1.1 q.1.2.1 q.1.2.2 q.2)
    (fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) z
/-- 把和式化为sm485 -/
private lemma smId133 (r:Z' → T' → T' → A → Z) (Φ:Z → T → T → sm3) (xl ofRealMulVec) :
    sm485 L (fun z a b => ∑ y,M z a.1 b.1 y*Φ (r z a.1 b.1 y) a.2 b.2) xl ofRealMulVec = sm485 (sm391 L M r) Φ xl ofRealMulVec:= by
  rw [smEqSum4,sum112,sm485]
  refine Eq.symm ((sum163 _).trans ?_)
  simp only [sm391,smEqSum]
/-- 化简证交换两重求和次序 -/
private lemma sumShuffleLeft {k z t a:Type} [CommSemiring k] [Fintype z] [Fintype t] [Fintype a]
    (f g h:z → t → t → a → k) :
    (∑ u:(z × t × t) × a,f u.1.1 u.1.2.1 u.1.2.2 u.2 *
        (g u.1.1 u.1.2.1 u.1.2.2 u.2*h u.1.1 u.1.2.1 u.1.2.2 u.2)) =
    ∑ i:t, ∑ w:z × t × a,g w.1 i w.2.1 w.2.2*(h w.1 i w.2.1 w.2.2*f w.1 i w.2.1 w.2.2):= by
  simp only [Fintype.sum_prod_type,mul_comm (f _ _ _ _),mul_assoc]
  exact sum_comm
/-- 将求和展开为二重和 -/
private lemma sumShuffleRight {k z t a:Type} [CommSemiring k] [Fintype z] [Fintype t] [Fintype a]
    (f g h:z → t → t → a → k) :
    (∑ u:(z × t × t) × a,f u.1.1 u.1.2.1 u.1.2.2 u.2 *
        (g u.1.1 u.1.2.1 u.1.2.2 u.2*h u.1.1 u.1.2.1 u.1.2.2 u.2)) =
    ∑ i:t, ∑ w:z × t × a,g w.1 w.2.1 i w.2.2*(h w.1 w.2.1 i w.2.2*f w.1 w.2.1 i w.2.2):= by
  simp only [Fintype.sum_prod_type,mul_comm (f _ _ _ _),mul_assoc]
  exact (sum163 _).symm
/-- 逐项证求和保持idealPS6 -/
private lemma tensorReduce {X Y U V B I:Type} [Fintype I] [Fintype B] {G:X → Y → sm3}
    (H:idealPS6 n G) (d:I → U → X) (e:V → B → Y) (w:I → V → B → sm3) :
    idealPS6 (card I*n) fun x y => ∑ i:I, ∑ b:B,G (d i x) (e y b)*w i y b:= by
  obtain ⟨J,_,P,Q,h,hPQ⟩:= H
  refine ⟨I × J,inferInstance,fun ij x => P ij.2 (d ij.1 x),
    fun ij y => ∑ b,Q ij.2 (e y b)*w ij.1 y b, ?_,fun x y => ?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    simp only [hPQ,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    exact sum_comm
set_option maxHeartbeats 400000 in
omit [Fintype Z] in
/-- 由同余性验证idealPS6 -/
private lemma EncTopEnc.comapLeft (H:EncTopEnc D i c n L) (r:Z' → T' → T' → A → Z):
    idealPS6 (card T'*n) fun (p:hExpE × T) (q:EquivPerm4 × Z × T) => sm391 L M r p.1 q.1 q.2.1 p.2 q.2.2 :=
  (tensorReduce H.left (fun (i:T') (p:hExpE × T) => (p.1,i,p.2))
      (fun (q:EquivPerm4 × Z × T) (s:Z' × T' × A) => (q.1,s.1,s.2.1,q.2.2))
      (fun i q s => M s.1 i s.2.1 s.2.2*adjTop (q.2.1 = r s.1 i s.2.1 s.2.2))).congr fun p q => by


    exact sumShuffleLeft (fun z a b y => adjTop (q.2.1 = r z a b y)) (fun z a b _ => L p.1 q.1 z (a,p.2) (b,q.2.2)) M
set_option maxHeartbeats 400000 in
omit [Fintype Z] in
/-- 由同余性验证idealPS6 -/
private lemma EncTopEnc.comapRight (H:EncTopEnc D i c n L) (r:Z' → T' → T' → A → Z):
    idealPS6 (card T'*n) fun (p:hExpE × Z × T) (q:EquivPerm4 × T) => sm391 L M r p.1 q.1 p.2.1 p.2.2 q.2 :=
  (tensorReduce H.right.swap (fun (i:T') (q:EquivPerm4 × T) => (q.1,i,q.2))
      (fun (p:hExpE × Z × T) (s:Z' × T' × A) => (p.1,s.1,s.2.1,p.2.2))
      (fun i p s => M s.1 s.2.1 i s.2.2*adjTop (p.2.1 = r s.1 s.2.1 i s.2.2))).swap.congr fun p q => by


    exact sumShuffleRight (fun z a b y => adjTop (p.2.1 = r z a b y)) (fun z a b _ => L p.1 q.1 z (a,p.2.2) (b,q.2)) M
set_option maxHeartbeats 500000 in
/-- 逐项比较传递EncTopEnc条件 -/
private lemma EncTopEnc.comapMap (H:EncTopEnc D i c n L) (r:Z' → T' → T' → A → Z) (he: ∀ z a b y,CoeffSupp 0 i (M z a b y))
    (hn: ∀ z a b, ∑ y,idealEqLog D (M z a b y) ≤ 2^m):EncTopEnc D i (c+m) (card T'*n) (sm391 L M r) where
  epA xl ofRealMulVec z a b:= sm267 (w:= fun q:(Z' × T' × T') × A =>
    L xl ofRealMulVec q.1.1 (q.1.2.1,a) (q.1.2.2,b)*M q.1.1 q.1.2.1 q.1.2.2 q.2)
    (fun _ => (H.epA _ _ _ _ _).mul (he _ _ _ _)) (fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) z
  norm xl ofRealMulVec:= by
    have:= H.norm13 (M:= fun z a b y => M z a.1 b.1 y) (fun z a b => hn z a.1 b.1) xl ofRealMulVec
    rw [sum112] at this
    rw [sum163]
    exact (sum_le_sum fun a _ => sum_le_sum fun b _ => smLeSum2
      (fun q:(Z' × T' × T') × A =>
        L xl ofRealMulVec q.1.1 (q.1.2.1,a) (q.1.2.2,b)*M q.1.1 q.1.2.1 q.1.2.2 q.2)
      (fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2)).trans this
  left:= H.comapLeft (M:= M) r
  right:= H.comapRight (M:= M) r
end
/-- 验证二进循环的EncTopEnc -/
def SmSpan3 (frameA:Frame) (h i k c:ℕ) {Z T:Type} [Fintype Z] [Fintype T] (Φ Φ':Z → T → T → sm3):Prop :=
  ∀ (hExpE EquivPerm4:Type) [Fintype hExpE] [Fintype EquivPerm4] (n:ℝ) (L:hExpE → EquivPerm4 → Z → T → T → sm3),EncTopEnc frameA.D i c n L →
    SuccH frameA.s h k (k*frameA.ρ h (i+k)*n*card T/2^frameA.Δ)
      (fun xl ofRealMulVec => comapBd frameA.H i (sm485 L Φ xl ofRealMulVec)) fun xl ofRealMulVec => comapBd frameA.H (i+k) (sm485 L Φ' xl ofRealMulVec)
namespace SmSpan3
variable {frameA:Frame} {h i k k' c c':ℕ} {Z Z' T T':Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T']
  {Φ Φ' hGt_14:Z → T → T → sm3}
/-- 推出SmSpan3 frameA h i 0 c Φ Φ -/
lemma reflA (Φ:Z → T → T → sm3):SmSpan3 frameA h i 0 c Φ Φ :=
  fun _ _ _ _ _ _ hL => .ofeqA (hL.rkNonneg ..) fun _ _ => rfl
/-- 推出SmSpan3 frameA h i k c' Φ Φ' -/
lemma mono (H:SmSpan3 frameA h i k c Φ Φ') (e:c' ≤ c):SmSpan3 frameA h i k c' Φ Φ' :=
  fun _ _ _ _ n L hL => H _ _ n L (hL.mono le_rfl e)
/-- 改写传递SmSpan3条件 -/
lemma congr {Ψ toAffinePoint_50} (H:SmSpan3 frameA h i k c Φ Φ') (e: ∀ z a b,Ψ z a b = Φ z a b) (e': ∀ z a b,toAffinePoint_50 z a b = Φ' z a b) :
    SmSpan3 frameA h i k c Ψ toAffinePoint_50:= by
  rwa [show Ψ = Φ from funext₃ e,show toAffinePoint_50 = Φ' from funext₃ e']
/-- 用frameBd推出SmSpan3 -/
lemma trans (H:SmSpan3 frameA h i k c Φ Φ') (H':SmSpan3 frameA h (i+k) k' c Φ' hGt_14):SmSpan3 frameA h i (k+k') c Φ hGt_14:= by
  intro hExpE EquivPerm4 _ _ n L hL
  rw [← add_assoc]
  refine ((H _ _ n L hL).trans (H' _ _ n L (hL.mono (Nat.le_add_right ..) le_rfl))).mono ?_
  have:= hL.valNonneg3
  rw [Nat.cast_add,add_mul,add_mul,add_mul,add_div]
  gcongr
  exact frameA.frameBd h (Nat.le_add_right ..)
/-- 推出SmSpan3 frameA h i k c Φ Φ -/
lemma sumSmallGt {h'} (hF:frameA.Flat i (i+k) h') (he: ∀ z a b,CoeffSupp 0 i (Φ z a b)):SmSpan3 frameA h i k c Φ Φ :=
  fun _ _ _ _ _ _ hL => .ofeqA (hL.rkNonneg ..) fun xl ofRealMulVec => (frame2 hF (hL.sm477 le_rfl he xl ofRealMulVec)).symm
/-- 推出SmSpan3 frameA h i 1 c Φ Φ' -/
lemma aevalEqEval {m h'} (hF:frameA.Flat i (i+1) h') (hE: ∀ z a b,MatFinsupp i (Φ' z a b) (Φ z a b))
    (he: ∀ z a b,CoeffSupp 0 (i+1) (Φ' z a b)) (hn: ∀ z a b,idealEqLog frameA.D (Φ' z a b) ≤ 2^m) (hc:c+m+frameA.s ≤ h') :
    SmSpan3 frameA h i 1 c Φ Φ':= by
  refine fun _ _ _ _ n L hL => .matZeroApply (hL.rkNonneg ..) fun xl ofRealMulVec => ?_
  have e:comapBd frameA.H i (sm485 L Φ xl ofRealMulVec) = comapBd frameA.H i (sm485 L Φ' xl ofRealMulVec):= by
    have:= (MatFinsupp.mprA (s:= univ) fun z _ => MatFinsupp.mprA (s:= univ) fun a _ => MatFinsupp.mprA (s:= univ) fun b _ =>
      (MatFinsupp.reflA (L xl ofRealMulVec z a b)).mul (hE z a b)).comapBd (H:= frameA.H) 1
    simpa only [one_mul,sm485] using this.symm
  rw [e]
  refine (trunc (s:= frameA.s) (hL.sm477 i.le_succ he xl ofRealMulVec) (hL.smLePow14 hn xl ofRealMulVec) ?_).mono ?_
  · exact hc.trans (hF.logPos le_rfl i.lt_succ_self).2.2
  · gcongr
    norm_num
/-- 验证积满足SmSpan3 -/
lemma pSExpand {Y U:Type} [Fintype Y] [Fintype U] {m u σ h':ℕ} {p:AMAlgD} (hF:frameA.Flat i (i+1) h')
    (L:Z → T → T → Y → sm3) (I:Z → T → T → Y → U → Prop) (g:Z → T → T → Y → U → amAlg → sm3)
    (hL: ∀ z a b y,CoeffSupp 0 i (L z a b y)) (hn: ∀ z a b, ∑ y,idealEqLog frameA.D (L z a b y) ≤ 2^m)
    (hg: ∀ z a b y u,ConstSaturation frameA.D i p (I z a b y u) (g z a b y u)) (hU:card U ≤ u)
    (hc:c+m+u*(p.m+2)+frameA.s ≤ h') (hp:p.SignVec h' u σ) :
    SmSpan3 frameA h i 1 c (fun z a b => ∑ y,L z a b y * ∏ u,adjTop (I z a b y u))
      fun z a b => ∑ y,L z a b y * ∑ st:U → amAlg,adjTop (CutOutWt σ st) * ∏ u,g z a b y u (st u):= by
  refine fun _ _ _ _ n L' hL' => .matZeroApply (hL'.rkNonneg ..) fun xl ofRealMulVec => ?_
  obtain ⟨h1,h2,h3⟩:= hF.logPos le_rfl i.lt_succ_self
  rw [smEqSum4,smEqSum4,Nat.cast_one,mul_one]
  exact sumLeMap _ (fun q:(Z × T × T) × Y => I q.1.1 q.1.2.1 q.1.2.2 q.2) (fun q => g q.1.1 q.1.2.1 q.1.2.2 q.2)
    h1 h2 h3 (fun q => (hL'.epA _ _ _ _ _).mul (hL _ _ _ _)) (hL'.norm13 hn xl ofRealMulVec) (fun q u => hg ..) hU hc hp
/-- 推出SmSpan3 frameA h i 1 c Φ Φ' -/
lemma drop {m:ℕ} {end3 KillKillData:Z → T → T → sm3} (hF:frameA.Flat i (i+1) h)
    (e: ∀ z a b,Φ z a b = Φ' z a b+end3 z a b+KillKillData z a b)
    (he: ∀ z a b,CoeffSupp 0 i (Φ' z a b) ∧ CoeffSupp 0 i (end3 z a b) ∧ CoeffSupp 0 i (KillKillData z a b))
    (hn: ∀ z a b,idealEqLog frameA.D (end3 z a b) ≤ 2^m ∧ idealEqLog frameA.D (KillKillData z a b) ≤ 2^m) (hc:c+m ≤ h)
    (hl:idealPS6 (card T/2^frameA.Δ) fun a (q:Z × T) => end3 q.1 a q.2)
    (hr:idealPS6 (card T/2^frameA.Δ) fun (q:Z × T) b => KillKillData q.1 q.2 b):SmSpan3 frameA h i 1 c Φ Φ':= by
  intro hExpE EquivPerm4 _ _ n L hL
  obtain ⟨r1,a1⟩:= hL.matLePow4 (H:= frameA.H) frameA.valuePos_26 hF.1 (fun z a b => (he z a b).2.1) (fun z a b => (hn z a b).1) hc
    (hL.sm484 hl)
  obtain ⟨r2,a2⟩:= hL.matLePow4 (H:= frameA.H) frameA.valuePos_26 hF.1 (fun z a b => (he z a b).2.2) (fun z a b => (hn z a b).2) hc
    (hL.sm470 hr)
  refine ⟨(.of fun x y => comapBd frameA.H i (sm485 L end3 x y)) + .of fun x y => comapBd frameA.H i (sm485 L KillKillData x y), ?_,
    fun x y => ?_,fun x y => ?_⟩
  · refine (Nat.cast_le.2 (rankBd5 _ _)).trans ?_
    have:= hL.valNonneg3
    calc _ ≤ frameA.ρ h i*n*card T/2^frameA.Δ:= by
          rw [Nat.cast_add,Frame.ρ]
          refine (add_le_add r1 r2).trans (le_of_eq ?_)
          ring
      _ ≤ _:= by
          rw [Nat.cast_one,one_mul]
          gcongr
          exact frameA.frameBd h i.le_succ
  · refine (abs_add_le _ _).trans ((add_le_add (a1 x y) (a2 x y)).trans (le_of_eq ?_))
    push_cast
    ring
  · have split:sm485 L Φ x y = sm485 L Φ' x y+(sm485 L end3 x y+sm485 L KillKillData x y):= by
      simp only [sm485,e,mul_add,sum_add_distrib,add_assoc]
    simp only [Matrix.add_apply,Matrix.of_apply]
    rw [frame2 hF (hL.sm477 le_rfl (fun z a b => (he z a b).1) x y),split,comapBd,coeffSum2,coeffSum2]
    exact CoreH.reflA (by positivity) _
/-- 环化简证SmSpan3对积的封闭性 -/
lemma comapMap {A:Type} [Fintype A] {m:ℕ} (H:SmSpan3 frameA h i k (c+m) Φ Φ') (M:Z' → T' → T' → A → sm3)
    (r:Z' → T' → T' → A → Z) (he: ∀ z a b y,CoeffSupp 0 i (M z a b y))
    (hn: ∀ z a b, ∑ y,idealEqLog frameA.D (M z a b y) ≤ 2^m) :
    SmSpan3 frameA h i k c (fun z (a b:T' × T) => ∑ y,M z a.1 b.1 y*Φ (r z a.1 b.1 y) a.2 b.2)
      fun z a b => ∑ y,M z a.1 b.1 y*Φ' (r z a.1 b.1 y) a.2 b.2:= by
  intro hExpE EquivPerm4 _ _ n L hL
  refine ((H _ _ _ _ (hL.comapMap r he hn)).congr (fun xl ofRealMulVec => ?_) fun xl ofRealMulVec => ?_).mono (le_of_eq ?_)
  · rw [smId133]
  · rw [smId133]
  · rw [Fintype.card_prod,Nat.cast_mul]
    ring
/-- 由同余性传递SmSpan3条件 -/
lemma frameGt (H:SmSpan3 frameA h i k c Φ Φ') (e:T' ≃ T) :
    SmSpan3 frameA h i k c (fun z a b => Φ z (e a) (e b)) fun z a b => Φ' z (e a) (e b):= by
  intro hExpE EquivPerm4 _ _ n L hL
  have hp (Ψ:Z → T → T → sm3) xl ofRealMulVec:sm485 L (fun z a b => Ψ z (e a) (e b)) xl ofRealMulVec =
      sm485 (fun xl ofRealMulVec z a b => L xl ofRealMulVec z (e.symm a) (e.symm b)) Ψ xl ofRealMulVec:= by
    simp only [sm485, ← e.sum_comp,e.symm_apply_apply]
  have hL':EncTopEnc frameA.D i c n fun xl ofRealMulVec z a b => L xl ofRealMulVec z (e.symm a) (e.symm b) :=
    ⟨fun _ _ _ _ _ => hL.epA _ _ _ _ _,fun xl ofRealMulVec => by
      simpa only [← e.sum_comp,e.symm_apply_apply] using hL.norm xl ofRealMulVec,
    hL.left.comp (fun p:hExpE × T => (p.1,e.symm p.2)) fun q:EquivPerm4 × Z × T => (q.1,q.2.1,e.symm q.2.2),
    hL.right.comp (fun p:hExpE × Z × T => (p.1,p.2.1,e.symm p.2.2)) fun q:EquivPerm4 × T => (q.1,e.symm q.2)⟩
  rw [Fintype.card_congr e]
  exact (H _ _ n _ hL').congr (fun xl ofRealMulVec => by rw [hp]) fun xl ofRealMulVec => by rw [hp]
end SmSpan3
/-- 用二重和定义evNIdl -/
def evNIdl {Γ srMvP O T hExpE EquivPerm4:Type} [Fintype Γ] [Fintype srMvP] {B:ℕ} (e:Fin B → (srMvP ≃ O × T))
    (Ll:Γ → hExpE → srMvP → sm3) (Lr:Γ → EquivPerm4 → srMvP → sm3) (saMat:Fin B → Γ × O × O → T → T → sm3) (xl:hExpE) (ofRealMulVec:EquivPerm4):sm3 :=
  ∑ γ, ∑ sg:Fin (B+1) → srMvP,Ll γ xl (sg 0)*Lr γ ofRealMulVec (sg (.last B)) *
    ∏ c,saMat c (γ,(e c (sg c.castSucc)).1,(e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg c.succ)).2
section
variable {Γ srMvP O T hExpE EquivPerm4:Type} [Fintype Γ] [Fintype srMvP] [Fintype O] [Fintype T]
/-- 通过C构造oneLeVal -/
private def oneLeVal (e:srMvP ≃ O × T) (C:Γ × O × O → T → T → sm3) (γ:Γ) (s s':srMvP):sm3 :=
  C (γ,(e s).1,(e s').1) (e s).2 (e s').2
/-- 用积定义sm447 -/
private def sm447 (e:srMvP ≃ O × T) (Ll:Γ → hExpE → srMvP → sm3) (R:Γ → EquivPerm4 → srMvP → sm3) (xl:hExpE) (ofRealMulVec:EquivPerm4)
    (z:Γ × O × O) (a b:T):sm3:= Ll z.1 xl (e.symm (z.2.1,a))*R z.1 ofRealMulVec (e.symm (z.2.2,b))
/-- 逐项证交换两重求和次序 -/
private lemma sum373 {K:Type} [AddCommMonoid K] (e:srMvP ≃ O × T) (G:Γ → srMvP → srMvP → K) :
    ∑ z:Γ × O × O, ∑ a, ∑ b,G z.1 (e.symm (z.2.1,a)) (e.symm (z.2.2,b)) = ∑ γ, ∑ s, ∑ s',G γ s s':= by
  simp only [← e.symm.sum_comp,Fintype.sum_prod_type]
  exact sum_congr rfl fun γ _ => sum_congr rfl fun o _ => sum_comm
/-- 逐项，将sm485展开为求和 -/
private lemma smEqSum2 (e:srMvP ≃ O × T) (Ll:Γ → hExpE → srMvP → sm3) (R:Γ → EquivPerm4 → srMvP → sm3)
    (C:Γ × O × O → T → T → sm3) (xl ofRealMulVec) :
    sm485 (sm447 e Ll R) C xl ofRealMulVec = ∑ γ, ∑ s',(∑ s,Ll γ xl s*oneLeVal e C γ s s')*R γ ofRealMulVec s':= by
  simp only [sum_mul]
  rw [sum_congr rfl fun γ _ => sum_comm, ← sum373 e]
  simp only [sm485,sm447,oneLeVal,e.apply_symm_apply,mul_right_comm]
/-- 由单调性验证EncTopEnc -/
private lemma cardSm7 {D i g a b:ℕ} (e:srMvP ≃ O × T) {Ll:Γ → hExpE → srMvP → sm3} {R:Γ → EquivPerm4 → srMvP → sm3}
    (e1: ∀ γ x s,CoeffSupp 0 i (Ll γ x s)) (e2: ∀ γ x s,CoeffSupp 0 i (R γ x s)) (n1: ∀ γ x s,idealEqLog D (Ll γ x s) ≤ 2^a)
    (n2A: ∀ γ x s,idealEqLog D (R γ x s) ≤ 2^b) (hΓ:card Γ ≤ 2^g) (hS:card srMvP ≤ 2^g) :
    EncTopEnc D i (g+g+g+(a+b)) (card (Γ × O)) (sm447 e Ll R) where
  epA _ _ _ _ _:= (e1 _ _ _).mul (e2 _ _ _)
  norm xl ofRealMulVec:= by
    refine (sum373 e fun γ s s' => idealEqLog D (Ll γ xl s*R γ ofRealMulVec s')).le.trans ?_
    simp only [← Fintype.sum_prod_type']
    refine sumLePow2 ?_ fun q => mulLePow9 (n1 _ _ _) (n2A _ _ _)
    simp only [Fintype.card_prod,pow_add, ← mul_assoc]
    gcongr
  left:= idealPS6.index (fun (j:Γ × O) (p:hExpE × T) => Ll j.1 p.1 (e.symm (j.2,p.2)))
    (fun q:EquivPerm4 × (Γ × O × O) × T => R q.2.1.1 q.1 (e.symm (q.2.1.2.2,q.2.2))) fun q => (q.2.1.1,q.2.1.2.1)
  right:= (idealPS6.index (fun (j:Γ × O) (q:EquivPerm4 × T) => R j.1 q.1 (e.symm (j.2,q.2)))
    (fun p:hExpE × (Γ × O × O) × T => Ll p.2.1.1 p.1 (e.symm (p.2.1.2.1,p.2.2)))
    fun p => (p.2.1.1,p.2.1.2.2)).swap.congr fun _ _ => mul_comm _ _
/-- 归纳证求和保持SuccH -/
private lemma frameGt20 {frameA:Frame} [Fintype hExpE] [Fintype EquivPerm4] {B h i k c l m g:ℕ} (e:Fin B → (srMvP ≃ O × T))
    (Ll:Γ → hExpE → srMvP → sm3) (Lr:Γ → EquivPerm4 → srMvP → sm3) (saMat submoduleSubalgebraMatrix_2:Fin B → Γ × O × O → T → T → sm3)
    (H: ∀ j,SmSpan3 frameA h (i+j.1*k) k c (saMat j) (submoduleSubalgebraMatrix_2 j))
    (e1: ∀ γ x s,CoeffSupp 0 i (Ll γ x s)) (e2: ∀ γ x s,CoeffSupp 0 i (Lr γ x s)) (e3A: ∀ j z a b,CoeffSupp 0 i (saMat j z a b))
    (e4: ∀ j z a b,CoeffSupp 0 (i+(j.1+1)*k) (submoduleSubalgebraMatrix_2 j z a b))
    (n1: ∀ γ x s,idealEqLog frameA.D (Ll γ x s) ≤ 2^l) (n2A: ∀ γ x s,idealEqLog frameA.D (Lr γ x s) ≤ 2^m)
    (toNNRealSubm: ∀ j z a b,idealEqLog frameA.D (saMat j z a b) ≤ 2^m) (powBdA3: ∀ j z a b,idealEqLog frameA.D (submoduleSubalgebraMatrix_2 j z a b) ≤ 2^m)
    (hΓ:card Γ ≤ 2^g) (hS:card srMvP ≤ 2^g) (hc:l+2*g+B*(g+m) ≤ c) :
    SuccH frameA.s h (B*k) (B*k*frameA.ρ h (i+B*k)*card Γ*card srMvP/2^frameA.Δ)
      (fun xl ofRealMulVec => comapBd frameA.H i (∑ γ, ∑ s,Ll γ xl s*sm251 (fun j => oneLeVal (e j) (saMat j) γ) (Lr γ ofRealMulVec) s))
      fun xl ofRealMulVec => comapBd frameA.H (i+B*k)
        (∑ γ, ∑ s,Ll γ xl s*sm251 (fun j => oneLeVal (e j) (submoduleSubalgebraMatrix_2 j) γ) (Lr γ ofRealMulVec) s):= by
  induction B generalizing i l Ll with
  | zero => exact .ofeqA (by simp) fun xl ofRealMulVec => by simp [sm251]
  | succ B ih =>
    have first:= H 0 _ _ _ _ ((cardSm7 (e 0)
      (R:= fun γ ofRealMulVec => sm251 (fun j:Fin B => oneLeVal (e j.succ) (saMat j.succ) γ) (Lr γ ofRealMulVec)) e1
      (fun γ x s => smMat94 (fun _ _ _ => e3A _ _ _ _) (e2 γ x) s) n1
      (fun γ x s => smLePow6 hS (fun _ _ _ => toNNRealSubm _ _ _ _) (n2A γ x) s) hΓ hS).mono (Nat.le_add_right ..)
      (by rw [add_one_mul] at hc; omega))
    have hk:i ≤ i+k:= Nat.le_add_right ..
    have sumSm2:= ih (i:= i+k) (l:= g+(l+m)) (fun j => e j.succ)
      (fun γ xl s' => ∑ s,Ll γ xl s*oneLeVal (e 0) (submoduleSubalgebraMatrix_2 0) γ s s') (fun j => saMat j.succ) (fun j => submoduleSubalgebraMatrix_2 j.succ)
      (fun j => by convert H j.succ using 1; rw [Fin.val_succ]; ring)
      (fun γ x s' => CoeffSupp.mprA fun s _ => ((e1 _ _ _).mono le_rfl hk).mul ((e4 0 _ _ _).mono le_rfl (by simp)))
      (fun γ x s => (e2 γ x s).mono le_rfl hk) (fun j z a b => (e3A _ z a b).mono le_rfl hk)
      (fun j z a b => (e4 j.succ z a b).mono le_rfl (by rw [Fin.val_succ]; exact le_of_eq (by ring)))
      (fun γ x s' => (sumBd2 _ _).trans
        (sumLePow2 hS fun s => mulLePow9 (n1 _ _ _) (powBdA3 0 _ _ _)))
      (fun j => toNNRealSubm j.succ) (fun j => powBdA3 j.succ) (by rw [add_one_mul] at hc; omega)
    simp only [smEqSum2,Fin.val_zero,zero_mul,add_zero] at first
    simp only [smEqMat3]
    rw [show (B+1)*k = k+B*k by ring, ← add_assoc]
    refine (first.trans sumSm2).mono ?_
    rw [Fintype.card_congr (e 0),Fintype.card_prod,Fintype.card_prod]
    have:= frameA.frameBd h (Nat.le_add_right (i+k) (B*k))
    calc _ ≤ k*frameA.ρ h (i+k+B*k)*(card Γ*card O:ℕ)*card T/2^frameA.Δ+_:= by gcongr
      _ = _:= by
        push_cast
        ring
end
/-- 用frameGt20推出SuccH -/
theorem frameGt6 {frameA:Frame} {Γ srMvP O T hExpE EquivPerm4:Type} [Fintype Γ] [Fintype srMvP] [Fintype O] [Fintype T] [Fintype hExpE]
    [Fintype EquivPerm4] {B h i k c m g:ℕ} (e:Fin B → (srMvP ≃ O × T)) (Ll:Γ → hExpE → srMvP → sm3) (Lr:Γ → EquivPerm4 → srMvP → sm3)
    (saMat submoduleSubalgebraMatrix_2:Fin B → Γ × O × O → T → T → sm3) (H: ∀ j,SmSpan3 frameA h (i+j.1*k) k c (saMat j) (submoduleSubalgebraMatrix_2 j))
    (e1: ∀ γ x s,CoeffSupp 0 i (Ll γ x s)) (e2: ∀ γ x s,CoeffSupp 0 i (Lr γ x s)) (e3A: ∀ j z a b,CoeffSupp 0 i (saMat j z a b))
    (e4: ∀ j z a b,CoeffSupp 0 (i+(j.1+1)*k) (submoduleSubalgebraMatrix_2 j z a b))
    (n1: ∀ γ x s,idealEqLog frameA.D (Ll γ x s) ≤ 2^m) (n2A: ∀ γ x s,idealEqLog frameA.D (Lr γ x s) ≤ 2^m)
    (toNNRealSubm: ∀ j z a b,idealEqLog frameA.D (saMat j z a b) ≤ 2^m) (powBdA3: ∀ j z a b,idealEqLog frameA.D (submoduleSubalgebraMatrix_2 j z a b) ≤ 2^m)
    (hΓ:card Γ ≤ 2^g) (hS:card srMvP ≤ 2^g) (hc:(B+2)*(g+m) ≤ c) :
    SuccH frameA.s h (B*k) (B*k*frameA.ρ h (i+B*k)*card Γ*card srMvP/2^frameA.Δ)
      (fun xl ofRealMulVec => comapBd frameA.H i (evNIdl e Ll Lr saMat xl ofRealMulVec))
      fun xl ofRealMulVec => comapBd frameA.H (i+B*k) (evNIdl e Ll Lr submoduleSubalgebraMatrix_2 xl ofRealMulVec):= by
  have hl (C:Fin B → Γ × O × O → T → T → sm3) xl ofRealMulVec:evNIdl e Ll Lr C xl ofRealMulVec =
      ∑ γ, ∑ s,Ll γ xl s*sm251 (fun j => oneLeVal (e j) (C j) γ) (Lr γ ofRealMulVec) s :=
    sum_congr rfl fun γ _ => lastEqSm (Ll γ xl) (fun j => oneLeVal (e j) (C j) γ) (Lr γ ofRealMulVec)
  simp only [hl]
  exact frameGt20 e Ll Lr saMat submoduleSubalgebraMatrix_2 H e1 e2 e3A e4 n1 n2A toNNRealSubm powBdA3 hΓ hS (by rw [add_mul] at hc; omega)
/-- 用基数定义logLeRk -/
def logLeRk {R:Type} [Fintype R] (lab:R → Option (ℕ × Bool)) (κ:R → F) (j:ℕ × Bool):ℕ :=
  #{r | lab r = some j ∧ κ r = 1}
/-- FrameNorm含frameA及h -/
structure FrameNorm where
  frameA:Frame
  h:ℕ
  i₀:ℕ
  Q:ℕ
  c:ℕ
  σ:ℕ
/-- 验证二进循环的CoreH -/
def DepSmDep (p:FrameNorm) (k:ℕ) {X R:Type} [Fintype X] [Fintype R] (f:X → sm3) (lab:R → Option (ℕ × Bool))
    (V:(R → F) → X → sm3):Prop :=
  (∀ r j,lab r = some j → p.i₀ ≤ j.1 ∧ j.1 < p.i₀+k) ∧
  ∀ (Q:Type) [Fintype Q],card Q ≤ p.Q → ∀ L:(Q → X) → sm3,(∀ x,CoeffSupp 0 p.i₀ (L x)) →
    ∑ x,idealEqLog p.frameA.D (L x) ≤ 2^p.c →
    CoreH (2*k/2^p.frameA.s) (comapBd p.frameA.H p.i₀ (∑ x,L x * ∏ q,f (x q)))
      (comapBd p.frameA.H (p.i₀+k) (∑ x,L x * ∑ κ:Q → R → F,adjTop (∀ j, ∑ q,logLeRk lab (κ q) j ≤ p.σ) *
        ∏ q,V (κ q) (x q)))
namespace DepSmDep
variable {p:FrameNorm} {k:ℕ} {X R R':Type} [Fintype X] [Fintype R] [Fintype R'] {f:X → sm3}
  {lab:R → Option (ℕ × Bool)} {V:(R → F) → X → sm3}
/-- 用reflA推出DepSmDep -/
lemma reflA (f:X → sm3):DepSmDep p 0 (R:= Empty) f nofun fun _ => f:= by
  refine ⟨nofun,fun Q _ _ L _ _ => ?_⟩
  have e (x:Q → X): ∑ κ:Q → Empty → F,adjTop (∀ j, ∑ q,logLeRk nofun (κ q) j ≤ p.σ) * ∏ q,f (x q) =
      ∏ q,f (x q):= by
    rw [Fintype.sum_eq_single (fun _ => nofun) fun _ h => absurd (Subsingleton.elim _ _) h,one2 (by simp [logLeRk]),
      one_mul]
  simp only [e]
  exact CoreH.reflA (by simp) _
/-- 改写得DepSmDep p (k+1) f lab V -/
lemma sumSmallGt (H:DepSmDep p k f lab V) (hF:p.frameA.Flat p.i₀ (p.i₀+k+1) p.h) (he: ∀ κ x,CoeffSupp 0 (p.i₀+k) (V κ x)) :
    DepSmDep p (k+1) f lab V:= by
  refine ⟨fun r j e => ⟨(H.1 r j e).1,(H.1 r j e).2.trans (by omega)⟩,fun Q _ hQ L hL hn => ?_⟩
  obtain ⟨h1,h2,h3⟩:= hF.logPos (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  rw [← add_assoc,add139 h1 (CoeffSupp.mprA fun x _ => ((hL x).mono le_rfl (Nat.le_add_right ..)).mul
    (CoeffSupp.mprA fun κ _ => (SignExacts.adjTop _).epA.mul (CoeffSupp.inlMemInr fun q _ => he _ _))) (h2.trans h3)]
  refine (H.2 Q hQ L hL hn).mono ?_
  gcongr
  omega
/-- 分类，将logLeRk化为和 -/
private lemma elimEqLab {U B:Type} [Fintype U] [Fintype B] (lab:R → Option (ℕ × Bool)) (n:ℕ)
    (ω:R ⊕ U × (Bool ⊕ B) → F) (j:ℕ × Bool) :
    logLeRk (Sum.elim lab fun r => r.2.elim (fun c => some (n,c)) fun _ => none) ω j =
      logLeRk lab (fun r => ω (.inl r)) j+if j.1 = n then #{u | ω (.inr (u, .inl j.2)) = 1} else 0:= by
  obtain ⟨a,c⟩:= j
  simp only [logLeRk,card_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_bool]
  congr 1
  by_cases h:a = n
  · cases c <;> simp [h]
  · simp [h,Ne.symm h]
/-- 用logLeRk刻画量化式 -/
private lemma elimIffLab {Q U B:Type} [Fintype Q] [Fintype U] [Fintype B] {n σ:ℕ}
    (hl: ∀ r j,lab r = some j → j.1 < n) (ω:Q → R ⊕ U × (Bool ⊕ B) → F) :
    (∀ j, ∑ q,logLeRk (Sum.elim lab fun r => r.2.elim (fun c => some (n,c)) fun _ => none) (ω q) j ≤ σ) ↔
      (∀ j, ∑ q,logLeRk lab (fun r => ω q (.inl r)) j ≤ σ) ∧
        ∀ c, #{v:Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} ≤ σ:= by
  have toLexE q c:logLeRk lab (fun r => ω q (.inl r)) (n,c) = 0 :=
    card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ h => (hl r _ h.1).false)
  have new c: #{v:Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} = ∑ q, #{u | ω q (.inr (u, .inl c)) = 1}:= by
    simp only [card_filter,Fintype.sum_prod_type]
  simp only [elimEqLab,new]
  refine ⟨fun h => ⟨fun j => (sum_le_sum fun q _ => Nat.le_add_right ..).trans (h j),fun c => ?_⟩,fun h j => ?_⟩
  · simpa [toLexE] using h (n,c)
  · obtain ⟨a,c⟩:= j
    by_cases e:a = n
    · simpa [e,toLexE] using h.2 c
    · simpa [e] using h.1 (a,c)
/-- 逐项证DepSmDep对积的封闭性 -/
theorem polyE2 (H:DepSmDep p k f lab V) {A U B:Type} [Fintype A] [Fintype U] [Fintype B] {m u:ℕ} {t:AMAlgD}
    (hF:p.frameA.Flat p.i₀ (p.i₀+k+1) p.h) (M:(R → F) → X → A → sm3) (I:(R → F) → X → A → U → Prop)
    (g:(R → F) → X → A → U → amAlg → sm3) (g':(R → F) → X → A → U → (Bool ⊕ B → F) → sm3)
    (hV: ∀ κ x,V κ x = ∑ a,M κ x a * ∏ u,adjTop (I κ x a u))
    (hM: ∀ κ x a,CoeffSupp 0 (p.i₀+k) (M κ x a)) (hn: ∀ x, ∑ κ, ∑ a,idealEqLog p.frameA.D (M κ x a) ≤ 2^m)
    (hg: ∀ κ x a u,ConstSaturation p.frameA.D (p.i₀+k) t (I κ x a u) (g κ x a u))
    (hg': ∀ κ x a u s,g κ x a u s = ∑ b:Bool ⊕ B → F,adjTop (∀ c,b (.inl c) = adjTop (s = some c))*g' κ x a u b)
    (hz: ∀ κ x a u b,b (.inl false) = 1 → b (.inl true) = 1 → g' κ x a u b = 0)
    (hU:card U ≤ u) (hc:p.c+p.Q*m+p.Q*u*(t.m+2)+p.frameA.s ≤ p.h) (ht:t.SignVec p.h (p.Q*u) p.σ) :
    DepSmDep p (k+1) (R:= R ⊕ U × (Bool ⊕ B)) f
      (Sum.elim lab fun r => r.2.elim (fun c => some (p.i₀+k,c)) fun _ => none)
      fun ω x => ∑ a,M (fun r => ω (.inl r)) x a * ∏ u,g' (fun r => ω (.inl r)) x a u fun b => ω (.inr (u,b)):= by
  refine ⟨?_,fun Q _ hQ L hL hn' => ?_⟩
  · rintro (r | ⟨u,c | b⟩) j e
    · exact ⟨(H.1 r j e).1,(H.1 r j e).2.trans (by omega)⟩
    · obtain rfl:= Option.some.inj e
      exact ⟨Nat.le_add_right .., Nat.lt_succ_self _⟩
    · cases e
  obtain ⟨h1,h2,h3⟩:= hF.logPos (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  let N (x:Q → X) (y:(Q → R → F) × (Q → A)):sm3 :=
    adjTop (∀ j, ∑ q,logLeRk lab (y.1 q) j ≤ p.σ) * ∏ q,M (y.1 q) (x q) (y.2 q)
  have hN x: ∑ y,idealEqLog p.frameA.D (N x y) ≤ 2^(p.Q*m):= by
    refine le_trans (sum_le_sum fun y _ => ?_) (prodLePow2 hQ fun q => hn (x q))
    exact mulLeCard.trans ((mul_le_of_le_one_left (valNN _ _) (oneBd3 _)).trans (prodBd _ _))
  have sumBd38:= sumLeMap (H:= p.frameA.H) (c:= p.c+p.Q*m) (u:= p.Q*u)
    (fun y:(Q → X) × (Q → R → F) × (Q → A) => L y.1*N y.1 y.2)
    (fun y (v:Q × U) => I (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2)
    (fun y v => g (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2) h1 h2 h3
    (fun y => ((hL _).mono le_rfl (Nat.le_add_right ..)).mul ((SignExacts.adjTop _).epA.mul (CoeffSupp.inlMemInr fun q _ => hM _ _ _)))
    (by rw [Fintype.sum_prod_type]; exact sumLePow7 (L:= L) (M:= N) hn' hN) (fun y v => hg _ _ _ _)
    (by rw [Fintype.card_prod]; exact Nat.mul_le_mul hQ hU) hc ht
  refine (CoreH.trans (H.2 Q hQ L hL hn') ?_).mono (ε:= _+2/2^p.frameA.s) (le_of_eq (by push_cast; ring))
  rw [← add_assoc]
  convert sumBd38 using 2
  · simp only [hV,N, ← sum8,prod_mul_distrib,Fintype.sum_prod_type,Fintype.prod_prod_type,mul_sum,
      mul_assoc]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_assoc, ← mul_sum]
    congr 1
    have flags (y:(Q → R → F) × (Q → A)):= inlLeProd p.σ
      (fun v:Q × U => g (y.1 v.1) (x v.1) (y.2 v.1) v.2) (fun v => g' (y.1 v.1) (x v.1) (y.2 v.1) v.2)
      (fun v => hg' _ _ _ _) fun v => hz _ _ _ _
    simp only [flags,elimIffLab fun r j e => (H.1 r j e).2]
    refine (inlEqSum3 fun (κ:Q → R → F) (β:Q × U → Bool ⊕ B → F) =>
      adjTop ((∀ j, ∑ q,logLeRk lab (κ q) j ≤ p.σ) ∧ ∀ c, #{v | β v (.inl c) = 1} ≤ p.σ) *
        ∏ q, ∑ a,M (κ q) (x q) a * ∏ u,g' (κ q) (x q) a u (β (q,u))).trans ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun κ _ => ?_
    simp only [N, ← sum8,prod_mul_distrib,Fintype.prod_prod_type,mul_sum, ← mul11]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun β _ => by ring
/-- 验证积满足SmSpan3 -/
theorem rw (H:DepSmDep p k f lab V) {Z T Y Q:Type} [Fintype Z] [Fintype T] [Fintype Y] [Fintype Q] {h c m:ℕ}
    (hQ:card Q ≤ p.Q) (M:Z → T → T → Y → sm3) (r:Z → T → T → Y → Q → X)
    (he: ∀ z a b y,CoeffSupp 0 p.i₀ (M z a b y)) (hn: ∀ z a b, ∑ y,idealEqLog p.frameA.D (M z a b y) ≤ 2^m) (hc:c+m ≤ p.c) :
    SmSpan3 p.frameA h p.i₀ k c (fun z a b => ∑ y,M z a b y * ∏ q,f (r z a b y q))
      fun z a b => ∑ y,M z a b y * ∑ κ:Q → R → F,adjTop (∀ j, ∑ q,logLeRk lab (κ q) j ≤ p.σ) *
        ∏ q,V (κ q) (r z a b y q):= by
  refine fun _ _ _ _ n L hL => .matZeroApply (hL.rkNonneg ..) fun xl ofRealMulVec => ?_
  have:= H.2 Q hQ (sm270 (fun q:(Z × T × T) × Y => L xl ofRealMulVec q.1.1 q.1.2.1 q.1.2.2*M q.1.1 q.1.2.1 q.1.2.2 q.2)
    fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) (sm267 (fun _ => (hL.epA _ _ _ _ _).mul (he _ _ _ _)) _)
    ((smLeSum2 _ _).trans ((hL.norm13 hn xl ofRealMulVec).trans (pow_le_pow_right₀ one_le_two hc)))
  rw [smEqSum,smEqSum] at this
  rwa [smEqSum4,smEqSum4]
end DepSmDep
end
end APF.DCB
end

/- P.M55284 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open Fintype (card)
noncomputable section
/-- 要求存在Y满足有界条件 -/
def FilterExp2 (D i:ℕ) (p:AMAlgD) (u m:ℕ) {X A:Type} [Fintype A] (f:X → sm3) (f':X → A → sm3)
    (n:X → A → Bool → ℕ):Prop :=
  ∀ x, ∃ (Y U:Type) (_:Fintype Y) (_:Fintype U) (L:Y → sm3) (I:Y → U → Prop) (g:Y → U → amAlg → sm3),
    card U ≤ u ∧ (∀ y,CoeffSupp 0 i (L y)) ∧ ∑ y,idealEqLog D (L y) ≤ 2^m ∧ (∀ y v,ConstSaturation D i p (I y v) (g y v)) ∧
    f x = ∑ y,L y * ∏ v,adjTop (I y v) ∧
    ∀ k:Bool → ℕ, ∑ y,L y * ∑ st:U → amAlg,adjTop (∀ c, #{v | st v = some c} = k c) * ∏ v,g y v (st v) =
      ∑ a,adjTop (n x a = k)*f' x a
namespace FilterExp2
variable {D i u u' m m':ℕ} {p:AMAlgD} {X X' A A' B J:Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype J]
  {f:X → sm3} {f':X → A → sm3} {n:X → A → Bool → ℕ}
/-- 构造Sm53所需见证 -/
private lemma subEqSubmSys (h:FilterExp2 D i p u m f f' n) (x:X):Sm53 D i p (Fin u) m (f x) (f' x) (n x):= by
  obtain ⟨Y,U,iY,iU,L,I,g,hU,hL,hn,hg,hf,hk⟩:= h x
  refine Sm53.fin (U:= U) ⟨Y,iY,L,I,g,hL,hn,hg,hf,fun G => ?_⟩ hU
  have hSmGt:Sm28 (fun t:Y × (U → amAlg) => sm18 t.2) (fun t => L t.1 * ∏ v,g t.1 v (t.2 v))
      (n x) (f' x):= by
    intro k
    rw [← hk, ← sumSumEq L g fun c => adjTop (c = k)]
    simp only [funext_iff,sm18]
  rw [sumSumEq,hSmGt.expBd G]
/-- 化简得FilterExp2 D i p u m f f' n -/
private lemma funextIff {U:Type} [Fintype U] (hU:card U ≤ u) (h: ∀ x,Sm53 D i p U m (f x) (f' x) (n x)) :
    FilterExp2 D i p u m f f' n:= by
  intro x
  obtain ⟨Y,iY,L,I,g,hL,hn,hg,hf,hG⟩:= h x
  refine ⟨Y,U,iY,inferInstance,L,I,g,hU,hL,hn,hg,hf,fun k => ?_⟩
  rw [← hG fun c => adjTop (c = k)]
  simp only [funext_iff,sm18]
/-- 推出FilterExp2 D i p u' m' f f' n -/
lemma mono (h:FilterExp2 D i p u m f f' n) (h1:u ≤ u') (h2:m ≤ m'):FilterExp2 D i p u' m' f f' n:= by
  intro x
  obtain ⟨Y,U,iY,iU,L,I,g,hU,hL,hn,sumSm2⟩:= h x
  exact ⟨Y,U,iY,iU,L,I,g,hU.trans h1,hL,hn.trans (pow_le_pow_right₀ one_le_two h2),sumSm2⟩
/-- 推出FilterExp2 D i p u m g g' n' -/
lemma congr (h:FilterExp2 D i p u m f f' n) {g:X → sm3} {g':X → A' → sm3} {n'} (e: ∀ x,g x = f x)
    (e': ∀ x k, ∑ a,adjTop (n' x a = k)*g' x a = ∑ a,adjTop (n x a = k)*f' x a):FilterExp2 D i p u m g g' n':= by
  intro x
  obtain ⟨Y,U,iY,iU,L,I,t,hU,hL,hn,ht,hf,hk⟩:= h x
  exact ⟨Y,U,iY,iU,L,I,t,hU,hL,hn,ht,(e x).trans hf,fun k => (hk k).trans (e' x k).symm⟩
/-- 逐点，把FilterExp2化为some -/
lemma ackMem {I:X → Prop} {g:X → amAlg → sm3} (h: ∀ x,ConstSaturation D i p (I x) (g x)) :
    FilterExp2 D i p 1 0 (fun x => adjTop (I x)) g fun _ s c => if s = some c then 1 else 0:= by
  refine funextIff (U:= Unit) (by simp) fun x => ⟨Unit,inferInstance,fun _ => 1,fun _ _ => I x,fun _ _ => g x,
    fun _ => SignExacts.ackMem.epA,by simp,fun _ _ => h x,by simp,fun G => ?_⟩
  rw [Fintype.sum_unique,one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique Unit amAlg) _ _ fun st => ?_
  have count:sm18 st = fun c => if st default = some c then 1 else 0 :=
    funext fun c => by rw [sm18,card_filter,Fintype.sum_unique]
  rw [Fintype.prod_unique,count]
  rfl
/-- 构造FilterExp2所需见证 -/
lemma const (he: ∀ x,CoeffSupp 0 i (f x)) (hn: ∀ x,idealEqLog D (f x) ≤ 2^m) :
    FilterExp2 D i p 0 m f (fun x (_:Unit) => f x) fun _ _ _ => 0:= by
  refine funextIff (U:= Empty) (by simp) fun x => ⟨Unit,inferInstance,fun _ => f x,nofun,nofun,
    fun _ => he x,by simpa using hn x,nofun,by simp,fun G => ?_⟩
  have none (st:Empty → amAlg):sm18 st = fun _ => 0:= funext fun c => by simp [sm18]
  simp [none,mul_comm]
/-- 逐点证求和保持FilterExp2 -/
lemma inlMemInr {f:J → X → sm3} {f':J → X → A → sm3} {n:J → X → A → Bool → ℕ}
    (h: ∀ j,FilterExp2 D i p u m (f j) (f' j) (n j)) :
    FilterExp2 D i p (card J*u) (card J*m) (fun x => ∏ j,f j x) (fun x (a:J → A) => ∏ j,f' j x (a j))
      fun x a c => ∑ j,n j x (a j) c:= by
  refine funextIff (U:= J × Fin u) (by simp) fun x => ?_
  convert Sm53.inlMemInr fun j => (h j).subEqSubmSys x using 2
  funext c
  rw [Finset.sum_apply]
/-- 化简传递FilterExp2条件 -/
lemma comapMap (h:FilterExp2 D i p u m f f' n) (M:X' → B → sm3) (r:X' → B → X) (he: ∀ x b,CoeffSupp 0 i (M x b))
    (hn: ∀ x, ∑ b,idealEqLog D (M x b) ≤ 2^m'):FilterExp2 D i p u (m'+m) (fun x => ∑ b,M x b*f (r x b))
      (fun x (a:B × A) => M x a.1*f' (r x a.1) a.2) fun x a => n (r x a.1) a.2 :=
  funextIff (U:= Fin u) (by simp) fun x => Sm53.comapMap (fun b => h.subEqSubmSys (r x b)) (M x) (he x) (hn x)
/-- 用sum_eq_single推出SmSpan3 -/
theorem rw {frameA:Frame} {Z T:Type} [Fintype Z] [Fintype T] {h h' c σ:ℕ} {f:Z × T × T → sm3}
    {f':Z × T × T → A → sm3} {n} (H:FilterExp2 frameA.D i p u m f f' n) (hF:frameA.Flat i (i+1) h')
    (hc:c+m+u*(p.m+2)+frameA.s ≤ h') (hp:p.SignVec h' u σ) :
    SmSpan3 frameA h i 1 c (fun z a b => f (z,a,b))
      fun z a b => ∑ y,adjTop (∀ c,n (z,a,b) y c ≤ σ)*f' (z,a,b) y:= by
  choose Y iY L I g hL hn hg hf hG using H.subEqSubmSys
  have fibre {K:Type} [AddCommMonoid K] (x:Z × T × T) (Φ:(Σ x,Y x) → K) (h0: ∀ y,y.1 ≠ x → Φ y = 0) :
      ∑ y,Φ y = ∑ y,Φ ⟨x,y⟩:= by
    rw [Fintype.sum_sigma]
    exact Fintype.sum_eq_single x fun x' e => sum_eq_zero fun y _ => h0 ⟨x',y⟩ e
  refine (SmSpan3.pSExpand (Y:= Σ x,Y x) (U:= Fin u) (m:= m) hF (fun z a b y => adjTop (y.1 = (z,a,b))*L y.1 y.2)
    (fun _ _ _ y => I y.1 y.2) (fun _ _ _ y => g y.1 y.2) (fun z a b y => (SignExacts.adjTop _).epA.mul (hL _ _))
    (fun z a b => ?_) (fun z a b y v => hg _ _ _) (by simp) hc hp).congr (fun z a b => ?_) fun z a b => ?_
  · rw [fibre (z,a,b) _ fun y e => by rw [valEqZero9 e,zero_mul,valEqZero8]]
    simpa using hn (z,a,b)
  · rw [fibre (z,a,b) _ fun y e => by rw [valEqZero9 e,zero_mul,zero_mul]]
    simpa using hf (z,a,b)
  · rw [fibre (z,a,b) _ fun y e => by rw [valEqZero9 e,zero_mul,zero_mul],
      ← hG (z,a,b) fun k => adjTop (∀ c,k c ≤ σ)]
    simp only [one4,one_mul,CutOutWt,sm18]
end FilterExp2
end
end APF.DCB
end

/- P.M76981 -/
section
namespace APF.DCB.PrP11
open Finset hPow7 Classical
open Fintype (card)
noncomputable section
/-- 用2^(a+b)控制和式 -/
lemma sumLePow5 {ι:Type} [Fintype ι] {D a b:ℕ} {f:ι → sm3} (ha:card ι ≤ 2^a)
    (hb: ∀ i,idealEqLog D (f i) ≤ 2^b):idealEqLog D (∑ i,f i) ≤ 2^(a+b):= by
  refine (sumBd2 _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => hb i).trans ?_)
  have:(card ι:ℝ) ≤ 2^a:= by exact_mod_cast ha
  rw [card_univ,nsmul_eq_mul,pow_add]
  gcongr
/-- 用2^(card ι*b)控制连乘 -/
lemma prodLeCard3 {ι:Type} [Fintype ι] {D b:ℕ} {f:ι → sm3} (hb: ∀ i,idealEqLog D (f i) ≤ 2^b) :
    idealEqLog D (∏ i,f i) ≤ 2^(card ι*b):= by
  refine (prodBd _ _).trans ((prod_le_prod₀ (fun i _ => valNN _ _) fun i _ => hb i).trans_eq ?_)
  rw [prod_const,card_univ, ← pow_mul,mul_comm]
/-- 改写得idealEqLog D (u*v)≤2^(a+b) -/
lemma mulLePow9 {D a b:ℕ} {u v:sm3} (hu:idealEqLog D u ≤ 2^a) (hvAux:idealEqLog D v ≤ 2^b) :
    idealEqLog D (u*v) ≤ 2^(a+b):= by
  rw [pow_add]
  exact mulLeCard.trans (mul_le_mul hu hvAux (valNN _ _) (by positivity))
/-- 化简得idealEqLog D (u*v)≤2^a -/
lemma mulLePow22 {D a:ℕ} {u v:sm3} (hu:idealEqLog D u ≤ 2^a) (hvAux:SignExacts v):idealEqLog D (u*v) ≤ 2^a :=
  mulLePow9 (b:= 0) hu (by simpa using hvAux.filterLeB)
/-- 推出idealEqLog D u≤2^b -/
lemma powBd145 {D a b:ℕ} {u:sm3} (hu:idealEqLog D u ≤ 2^a) (h:a ≤ b):idealEqLog D u ≤ 2^b :=
  hu.trans (pow_le_pow_right₀ one_le_two h)
/-- 推出idealEqLog D u≤2^a -/
lemma powBd213 {D a:ℕ} {u:sm3} (hu:SignExacts u):idealEqLog D u ≤ 2^a :=
  hu.filterLeB.trans (one_le_pow₀ one_le_two)
/-- 由normEqCastGt构造range5 -/
def range5 (h:ℕ):sm3:= normEqCastGt (Finsupp.single 0 (h:ℤ))
/-- 化简得CoeffSupp 0 1 (range5 h) -/
lemma range29 (h:ℕ):CoeffSupp 0 1 (range5 h):= amAlg3 fun j hj => by
  have:= Finsupp.support_single_subset hj
  simp only [mem_singleton] at this
  omega
/-- 用2^(h/D+1)控制idealEqLog -/
lemma rangeLePow {D:ℕ} (hD:0 < D) (h:ℕ):idealEqLog D (range5 h) ≤ 2^(h/D+1):= by
  have e:lengthA (Finsupp.single 0 (h:ℤ)) = h:= by
    rw [lengthA,Finsupp.sum_single_index rfl,Int.natAbs_natCast]
  have hD':(0:ℝ) < D:= by exact_mod_cast hD
  rw [range5,pow119,e, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_iff₀ hD').2 ?_)
  exact_mod_cast (mul_comm D _ ▸ Nat.lt_mul_div_succ h hD).le
section line
variable {Γ srMvP O T hExpE EquivPerm4:Type} [Fintype Γ] [Fintype srMvP] {B:ℕ} (e:Fin B → (srMvP ≃ O × T))
  {Ll:Γ → hExpE → srMvP → sm3} {Lr:Γ → EquivPerm4 → srMvP → sm3} {saMat:Fin B → Γ × O × O → T → T → sm3}
/-- 将积写作evNIdl值 -/
lemma saMatE (w:sm3) (xl:hExpE) (ofRealMulVec:EquivPerm4) :
    w*evNIdl e Ll Lr saMat xl ofRealMulVec = evNIdl e (fun γ x s => w*Ll γ x s) Lr saMat xl ofRealMulVec:= by
  simp only [evNIdl,mul_sum,mul_assoc]
/-- 验证evNIdl满足CoeffSupp -/
lemma saMat4 {i:ℕ} (e1: ∀ γ x s,CoeffSupp 0 i (Ll γ x s)) (e2: ∀ γ x s,CoeffSupp 0 i (Lr γ x s))
    (e3A: ∀ j z a b,CoeffSupp 0 i (saMat j z a b)) (xl:hExpE) (ofRealMulVec:EquivPerm4):CoeffSupp 0 i (evNIdl e Ll Lr saMat xl ofRealMulVec) :=
  CoeffSupp.mprA fun _ _ => CoeffSupp.mprA fun _ _ => ((e1 _ _ _).mul (e2 _ _ _)).mul (CoeffSupp.inlMemInr fun _ _ => e3A _ _ _ _)
/-- 用2的幂控制idealEqLog -/
lemma saLePow {D m g:ℕ} (n1: ∀ γ x s,idealEqLog D (Ll γ x s) ≤ 2^m) (n2A: ∀ γ x s,idealEqLog D (Lr γ x s) ≤ 2^m)
    (toNNRealSubm: ∀ j z a b,idealEqLog D (saMat j z a b) ≤ 2^m) (hΓ:card Γ ≤ 2^g) (hS:card srMvP ≤ 2^g) (xl:hExpE) (ofRealMulVec:EquivPerm4) :
    idealEqLog D (evNIdl e Ll Lr saMat xl ofRealMulVec) ≤ 2^((B+2)*(g+m)):= by
  have hs:card (Fin (B+1) → srMvP) ≤ 2^(g*(B+1)):= by
    rw [pow_mul]
    simpa using Nat.pow_le_pow_left hS (B+1)
  refine powBd145 (sumLePow5 hΓ fun γ => sumLePow5 hs fun sg =>
    mulLePow9 (mulLePow9 (n1 ..) (n2A ..)) (prodLeCard3 fun c => toNNRealSubm ..)) (le_of_eq ?_)
  rw [Fintype.card_fin]
  ring
end line
section rw
variable {frameA:Frame} {h i k c:ℕ} {Z Z' T:Type} [Fintype Z] [Fintype Z'] [Fintype T]
/-- 由同余性传递SmSpan3条件 -/
lemma frameGt5 {Φ Φ':Z → T → T → sm3} (H:SmSpan3 frameA h i k c Φ Φ') (r:Z' → Z) :
    SmSpan3 frameA h i k c (fun z => Φ (r z)) fun z => Φ' (r z) :=
  ((SmSpan3.comapMap (m:= 0) (A:= Unit) (T':= Unit) H (fun _ _ _ _ => 1) (fun z _ _ _ => r z)
    (fun _ _ _ _ => SignExacts.ackMem.epA) fun _ _ _ => by simp).frameGt (Equiv.punitProd T).symm).congr
    (fun _ _ _ => by simp) fun _ _ _ => by simp
/-- 化简证SmSpan3对积的封闭性 -/
lemma frameGtMul {f f':Z → sm3} (H:SmSpan3 frameA h i k c (fun z (_ _:Unit) => f z) fun z _ _ => f' z) :
    SmSpan3 frameA h i k c (fun z (a b:T) => f z*adjTop (a = b)) fun z a b => f' z*adjTop (a = b) :=
  ((SmSpan3.comapMap (m:= 0) (A:= Unit) (T':= T) H (fun _ a b _ => adjTop (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (SignExacts.adjTop _).epA) fun _ _ _ => by simpa using oneBd3 _).frameGt
    (Equiv.prodPUnit T).symm).congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end rw
/-- 展开得(A+B).rank≤A.rank+B.rank -/
lemma rankBd8 {X Y:Type} [Fintype Y] (A B:Matrix X Y ℚ):(A+B).rank ≤ A.rank+B.rank:= by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
/-- 由单调性，比较ρ在i和j处 -/
lemma matZBd (frameA:Frame) (h:ℕ) {i j:ℕ} (hij:i ≤ j):frameA.ρ h i ≤ frameA.ρ h j:= by
  unfold Frame.ρ
  gcongr
  exact le_add_of_nonneg_left (by positivity)
/-- 选取矩阵控制A.rank -/
lemma rankLeCore {X:Type} [Fintype X] {s h k₀ k₁ k₂ r:ℕ} {ρ₁ ρ₂:ℝ} {A₁ A₂ A₃ A₄:X → X → ℚ}
    (h₀: ∀ x y,CoreH (2*k₀/2^s) (adjTop (x = y)/2+A₄ x y) (A₁ x y)) (h₁:SuccH s h k₁ ρ₁ A₁ A₂)
    (h₂: ∀ x y,CoreH (1/2^s) (A₂ x y) (A₃ x y)) (h₃:SuccH s h k₂ ρ₂ A₃ A₄) (hr:k₀+k₁+1+k₂ ≤ r) :
    ∃ A:Matrix X X ℚ,(A.rank:ℝ) ≤ ρ₁+ρ₂ ∧ (∀ x y, |A x y| ≤ 2^(h+1+r)) ∧
      ∀ x y,CoreH (2*r/2^s) (adjTop (x = y)/2) (A x y):= by
  obtain ⟨D₁,r₁,a₁,c₁⟩:= h₁
  obtain ⟨D₂,r₂,a₂,c₂⟩:= h₃
  have hr':(k₀:ℚ)+k₁+1+k₂ ≤ r:= by exact_mod_cast hr
  refine ⟨D₁+D₂, ?_,fun x y => ?_,fun x y => ?_⟩
  · have:((D₁+D₂).rank:ℝ) ≤ D₁.rank+D₂.rank:= by exact_mod_cast rankBd8 D₁ D₂
    linarith
  · have h2:(r:ℚ) ≤ 2^r:= by exact_mod_cast Nat.lt_two_pow_self.le
    have h3:(k₁:ℚ)+k₂ ≤ 2^r:= by linarith [(Nat.cast_nonneg k₀:(0:ℚ) ≤ k₀)]
    calc |D₁ x y+D₂ x y| ≤ k₁*2^(h+1)+k₂*2^(h+1) :=
          (abs_add_le _ _).trans (add_le_add (a₁ x y) (a₂ x y))
      _ = (k₁+k₂)*2^(h+1):= by ring
      _ ≤ 2^r*2^(h+1):= by gcongr
      _ = 2^(h+1+r):= by ring
  · have c:= ((((h₀ x y).trans (c₁ x y)).trans ((h₂ x y).elimSumType _)).trans
      ((c₂ x y).elimSumType _)).elimSumType (-A₄ x y)
    have e:(2*k₀/2^s+2*k₁/2^s+1/2^s+2*k₂/2^s:ℚ) ≤ 2*r/2^s:= by
      rw [← add_div, ← add_div, ← add_div]
      gcongr
      linarith
    convert c.mono e using 1
    · ring
    · rw [Matrix.add_apply]; ring
/-- 用not_ge推出False -/
lemma accAcc {X:Type} [Fintype X] [Nonempty X] {s h r n R Δ:ℕ} (hX:card X = 2^n) (A:Matrix X X ℚ)
    (hA:(A.rank:ℝ) ≤ R*card X/2^Δ) (ha: ∀ x y, |A x y| ≤ 2^(h+1+r))
    (hc: ∀ x y,CoreH (2*r/2^s) (adjTop (x = y)/2) (A x y)) (acc:64*r*2^n ≤ 2^s)
    (mvP4:R*(h+r+n+9) < 2^Δ):False:= by
  have acc':(64*r*2^n:ℚ) ≤ 2^s:= by exact_mod_cast acc
  have h1:= cardLeRank_2 A ha fun x y => (hc x y).mono (by
    rw [hX,div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have:(0:ℚ) ≤ r*2^n:= by positivity
    linarith)
  rw [hX,Nat.log_pow one_lt_two] at h1
  rw [hX,le_div_iff₀ (by positivity)] at hA
  have h2:A.rank*2^Δ ≤ R*2^n:= by exact_mod_cast hA
  have h3:2^n*2^Δ ≤ 2^n*(R*(h+r+n+9)) :=
    calc 2^n*2^Δ ≤ A.rank*(h+1+r+n+8)*2^Δ:= Nat.mul_le_mul_right _ h1
      _ = A.rank*2^Δ*(h+r+n+9):= by ring
      _ ≤ R*2^n*(h+r+n+9):= Nat.mul_le_mul_right _ h2
      _ = 2^n*(R*(h+r+n+9)):= by ring
  exact mvP4.not_ge (Nat.le_of_mul_le_mul_left h3 (by positivity))
end
end APF.DCB.PrP11
end

/- P.M44891 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
/-- 由同余性传递CompH条件 -/
lemma valGt_2 {ι κ:Type} {f:(ι → F) → F} {g:(κ → F) → ι → F} (hf:CompH f) (hg: ∀ i,CompH (g · i)) :
    CompH fun x => f (g x) :=
  let ⟨i,φ,e⟩:= hf
  let ⟨j,ψ,e'⟩:= hg i
  ⟨j,φ ∘ ψ,fun x => (e _).trans (congrArg φ (e' x))⟩
/-- 推出StarCastGtH s α Φ -/
lemma StarCastGtH.liftVal [V:Val] {T s α:ℕ} {ι I:Type} {Φ:I → (zMod T → ι → F) → sm3} (H: @StarCastGtH Val.aevalEqZero_2.{0} _ _ _ s α Φ) :
    StarCastGtH s α Φ:= StarCastGtH.lift' (V:= Val.aevalEqZero_2.{0}) (fun t => Empty.elim t) H
/-- 用幂律，把card值写成二的幂 -/
lemma card84 (T:ℕ) (A:Type) [Fintype A]:card (zMod T → A → F) = 2^(card A*2^T):= by
  simp [pow_mul]
/-- 用2的幂控制和式 -/
lemma sumLeCard8 {D T m:ℕ} {A:Type} [Fintype A] {f:(zMod T → A → F) → sm3}
    (hf: ∀ u,idealEqLog D (f u) ≤ 2^(m*2^T)): ∑ u,idealEqLog D (f u) ≤ 2^((m+card A)*2^T):= by
  rw [add_comm,add_mul]
  exact sumLePow2 (card84 T A).le hf
/-- 由a和g构造toFunInl2 -/
def toFunInl2 (X S S':Type):(X → S ⊕ S' → F) ≃ (X → S → F) × (X → S' → F) where
  toFun a:= (fun g s => a g (.inl s),fun g s => a g (.inr s))
  invFun p g:= Sum.elim (p.1 g) (p.2 g)
  left_inv a:= by ext g (s | s) <;> rfl
  right_inv _:= rfl
/-- 将adjTop化为积 -/
lemma sm58 {X S S':Type} (a b:X → S ⊕ S' → F) :
    (adjTop (a = b):sm3) = adjTop ((toFunInl2 X S S' a).1 = (toFunInl2 X S S' b).1) *
      adjTop ((toFunInl2 X S S' a).2 = (toFunInl2 X S S' b).2):= by
  rw [mul11, ← Prod.ext_iff,(toFunInl2 X S S').apply_eq_iff_eq]
/-- 由单调性验证ArgH -/
lemma card62 [Val] {T:ℕ} {κ S:Type} [Fintype S] (l r:S → κ) :
    ArgH (card S) 0 fun x:zMod T → κ → F => adjTop ((fun g s => x g (l s)) = fun g s => x g (r s)) :=
  (StarCastGtH.detLog (smGt fun s:S => smGt2 (.exHt (l s)) (.exHt (r s)) (.exHt (r s)) fun a b _ => a = b)).mono
    (by simp) le_rfl fun _ x => by simp only [prodId,funext_iff]
namespace SmSpan3
variable {frameA:Frame} {h i k c:ℕ} {Z Z' T:Type} [Fintype Z] [Fintype Z'] [Fintype T] {Φ Φ':Z → T → T → sm3}
/-- 化简证SmSpan3对积的封闭性 -/
lemma mvPId6 (H:SmSpan3 frameA h i k c Φ Φ') (T':Type) [Fintype T'] :
    SmSpan3 frameA h i k c (fun z (a b:T × T') => Φ z a.1 b.1*adjTop (a.2 = b.2))
      fun z a b => Φ' z a.1 b.1*adjTop (a.2 = b.2) :=
  ((comapMap (m:= 0) (A:= Unit) H (fun _ (a b:T') _ => adjTop (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (SignExacts.adjTop _).epA) fun _ _ _ => by simpa using oneBd3 _).frameGt (.prodComm T T')).congr
    (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
/-- 化简证SmSpan3对积的封闭性 -/
lemma iccBd (H:SmSpan3 frameA h i k c Φ Φ') (r:Z' → Z) {M:Z' → sm3} (hM: ∀ z,SignExacts (M z)) :
    SmSpan3 frameA h i k c (fun z a b => Φ (r z) a b*M z) fun z a b => Φ' (r z) a b*M z :=
  ((comapMap (m:= 0) (A:= Unit) H (fun z (_ _:Unit) _ => M z) (fun z _ _ _ => r z)
    (fun z _ _ _ => (hM z).epA) fun z _ _ => by simpa using (hM z).filterLeB).frameGt (Equiv.punitProd T).symm).congr
    (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end SmSpan3
end
end APF.DCB
end

/- P.M08877 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType65实例 -/
local instance gi720x16x0:projectionType65 @Val.aevalEqZero_2.{0}:= @Val.aevalEqZero_2.{0}
/-- MidSum含mid6及NumRk4 -/
structure MidSum (l:ℕ) where
  mid6:Type
  NumRk4:mid6 → Type
  [i1A:Fintype mid6] [i2A: ∀ k,Fintype (NumRk4 k)]
  base: ∀ k,(NumRk4 k → sm6 l) → sm3
/-- 为@MidSum.i1A给出projectionType65 -/
instance gi720x22x0:projectionType65 @MidSum.i1A:= @MidSum.i1A
/-- 为@MidSum.i2A给出projectionType65 -/
instance gi720x22x1:projectionType65 @MidSum.i2A:= @MidSum.i2A
/-- 要求存在k实现f a等式 -/
def MidSum.RelativeAt {l} (𝓜:MidSum l) (Λ:Type) (f:(Λ → sm6 l) → sm3):Prop :=
  ∃ (k:𝓜.mid6) (arg:𝓜.NumRk4 k → Option Λ) (sh:𝓜.NumRk4 k → zMod l),
    ∀ a,f a = 𝓜.base k fun r p => (arg r).elim 0 a (p+sh r)
/-- 要求存在I满足有界条件 -/
def DecCard {R N:Type} (m S:ℕ) (ν:(R → F) → N):Prop :=
  ∃ (I:Type) (_:Fintype I) (μ:(R → F) → I → F) (dec:(I → F) → N),
    card I ≤ m ∧ (∀ ω,ν ω = dec (μ ω)) ∧ sm4 S μ
/-- 逐分支定义IsSaturatedA -/
def IsSaturatedA {T W:Type} [Zero W] (x:T → W):Option (Option T) → W → Prop
  | none,w => w = 0
  | some none,_ => True
  | some (some t),w => w = x t
namespace LevelRed
variable {R R' N α ι:Type} {M S M' S' c c':ℕ} {ν:(R → F) → N}
/-- 要求存在I满足有界条件 -/
def psIdl (M S:ℕ) (ν:(R → F) → N):Prop :=
  ∃ (I:Type) (_:Fintype I) (μ:(R → F) → I → F) (dec:(I → F) → N),
    2^card I ≤ M ∧ (∀ ω,ν ω = dec (μ ω)) ∧ sm4 S μ
/-- 二进循环中有psIdl M' S' ν -/
lemma psIdl.mono (h:psIdl M S ν) (h1:M ≤ M') (h2:S ≤ S'):psIdl M' S' ν:= by
  obtain ⟨I,_,μ,d,a,b,c⟩:= h; exact ⟨I,_,μ,d,a.trans h1,b,sm27 c h2⟩
/-- 由同余性传递psIdl条件 -/
lemma psIdl.map (h:psIdl M S ν) (g:N → α):psIdl M S fun ω => g (ν ω):= by
  obtain ⟨I,_,μ,d,a,b,c⟩:= h; exact ⟨I,_,μ,g ∘ d,a,fun ω => congrArg g (b ω),c⟩
/-- 构造psIdl所需见证 -/
lemma psIdl.comp (h:psIdl M S ν) (r:R → R'):psIdl M S fun ω => ν fun i => ω (r i):= by
  obtain ⟨I,_,μ,d,a,b,c⟩:= h; exact ⟨I,_,_,d,a,fun ω => b _,smGt5 c (Sum.map r id)⟩
/-- 构造psIdl所需见证 -/
lemma psIdl.const (n:N):psIdl 1 0 fun _:R → F => n :=
  ⟨Empty,inferInstance,fun _ => 0,fun _ => n,by simp,fun _ => rfl,
    sm40 oneGt fun _ => by simp [funext_iff]⟩
/-- 逐点传递psIdl条件 -/
lemma psIdl.prodSubms [Fintype ι] {ν:ι → (R → F) → N} (h: ∀ i,psIdl M S (ν i)) :
    psIdl (M^card ι) (card ι*S) fun ω i => ν i ω:= by
  choose I _ μ dec h1 h2 h3 using h
  refine ⟨Σ i,I i,inferInstance,fun ω k => μ k.1 ω k.2,fun u i => dec i fun k => u ⟨i,k⟩, ?_,
    fun ω => funext fun i => h2 i ω,sm40 (smGt fun i => smGt5 (h3 i) (Sum.map id (Sigma.mk i)))
      fun x => by simp [funext_iff,Sigma.forall]⟩
  rw [Fintype.card_sigma, ← prod_pow_eq_pow_sum]
  exact prod_le_pow_card _ _ _ fun i _ => h1 i
/-- 由单调性传递psIdl条件 -/
lemma psIdl.evalEqZero {ν':(R → F) → α} (h:psIdl M S ν) (h':psIdl M' S' ν') :
    psIdl (M*M') (S+S') fun ω => (ν ω,ν' ω):= by
  obtain ⟨I,_,μ,d,a,b,c⟩:= h
  obtain ⟨I',_,μ',d',a',b',c'⟩:= h'
  exact ⟨I ⊕ I',inferInstance,fun ω => Sum.elim (μ ω) (μ' ω),fun u => (d fun k => u (.inl k),
    d' fun k => u (.inr k)),by rw [Fintype.card_sum,pow_add]; gcongr,fun ω => by simp [b,b'],
    sm40 (smGt3 (smGt5 c (Sum.map id .inl)) (smGt5 c' (Sum.map id .inr)))
      fun x => by simp [funext_iff]⟩
/-- 用exHt推出psIdl -/
lemma psIdl.mprA [Fintype ι] (h:psIdl M S ν) (r:ι → Option R) (f:ι → N → F → ℕ) (w:ℕ)
    (hw: ∀ n (b:ι → F), ∑ j,f j n (b j) < 2^(w+1)) :
    psIdl (2^(w+1)) (S+400*(card ι+1)*M*2^(w+1)) fun ω =>
            ∑ j,f j (ν ω) ((r j).elim 0 ω):= by
  obtain ⟨I,_,μ,d,a,b,c⟩:= h
  have hf: ∀ j n t,f j n t < 2^(w+1):= fun j n t =>
    (single_le_sum (f:= fun j => f j n t) (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw n fun _ => t)
  refine ⟨Fin (w+1),inferInstance,fun ω => valLeOne _ (∑ j,f j (ν ω) ((r j).elim 0 ω)),fldNorm,by simp,
    fun ω => (kId (hw _ _)).symm, ?_⟩
  have k:= sm4.use (g:= fun (x:R ⊕ Fin (w+1) → F) => μ fun i => x (.inl i)) (smGt5 c (Sum.map Sum.inl id))
    (smGt13 (G:= ι) (v:= fun x j => f j (d fun i => x (.inr i)) ((r j).elim 0 fun i => x (.inl (.inl i))))
      (p:= fun x v => fldNorm (fun i => x (.inl (.inr i))) = ∑ j,v j) (fun _ _ => hf _ _ _)
      (smGt fun j => smCard3 (K:= Option (I ⊕ Fin (w+1))) (g:= fun (x:((R ⊕ Fin (w+1)) ⊕ I) ⊕ ι × Fin (w+1) → F) k => k.elim ((r j).elim 0 fun i =>
        x (.inl (.inl (.inl i)))) fun k => x (k.map Sum.inr (j, ·))) (by
          rintro (_ | k)
          · cases r j; exacts [CompH.const _,CompH.exHt _]
          · exact CompH.exHt _)
        fun u => adjTop (fldNorm (fun i => u (some (.inr i))) = f j (d fun i => u (some (.inl i))) (u none)))
      (smGtSum (fun _ _ => CompH.exHt _) fun _ => CompH.exHt _))
  refine sm40 (sm27 k ?_) fun x => propextExactsEq ?_
  · have h1:card I < 2^card I:= Nat.lt_two_pow_self
    have h2:w+1 < 2^(w+1):= Nat.lt_two_pow_self
    simp only [Fintype.card_option,Fintype.card_sum,Fintype.card_fin,pow_succ _ (_+(w+1)),pow_add 2 (card I)]
    generalize 2^(w+1) = t at *
    have h3:t ≤ M*t:= Nat.le_mul_of_pos_left _ (by omega)
    have h4:M ≤ M*t:= Nat.le_mul_of_pos_right _ (by omega)
    have h5:= Nat.mul_le_mul_right t a
    rw [mul_assoc (400*_)]
    generalize M*t = q at *
    nlinarith [Nat.mul_le_mul_left (card ι) h5,Nat.mul_le_mul_left (card ι) (h2.trans_le h3)]
  · simp only [Sum.elim_inl,Sum.elim_inr, ← b]
    exact ⟨fun h => h ▸ kId (hw _ _),aId2⟩
variable {z:ℕ} [hz:Fact (2 ≤ z)] {Γ:RealDep (Fin z) z}
/-- 比较logLeRk2在c和c'处 -/
lemma powBdLe (h:c ≤ c'):Γ.logLeRk2 c ≤ Γ.logLeRk2 c':= rangePolyLe h
/-- 用Γ.logLeRk2控制乘n的积 -/
lemma monomialLeK (n):n*Γ.logLeRk2 c ≤ Γ.logLeRk2 (n+c):= mulLeAdd9 n
/-- 推出a+b≤Γ.logLeRk2 (2+(c+c')) -/
lemma addBd80 {a b} (h:a ≤ Γ.logLeRk2 c) (h':b ≤ Γ.logLeRk2 c'):a+b ≤ Γ.logLeRk2 (2+(c+c')):= addBd14 h h'
omit hz in
/-- 推出z^c≤Γ.logLeRk2 c -/
lemma powBd79:z^c ≤ Γ.logLeRk2 c:= powBd65
/-- 验证二进循环的psIdl -/
def MonoH (Γ:RealDep (Fin z) z) (c:ℕ) (ν:(R → F) → N):Prop:= psIdl (z^(c+2)) (Γ.logLeRk2 c) ν
/-- 验证二进循环的psIdl -/
def srNumbers (Γ:RealDep (Fin z) z) (c:ℕ) (ν:(R → F) → N):Prop:= psIdl (Γ.logLeRk2 c) (Γ.logLeRk2 c) ν
/-- 由单调性得MonoH Γ c' ν -/
lemma MonoH.mono (h:MonoH Γ c ν) (hc:c ≤ c'):MonoH Γ c' ν:= psIdl.mono h (powBd46 (by omega)) (powBdLe hc)
/-- 由单调性得srNumbers Γ c' ν -/
lemma srNumbers.mono (h:srNumbers Γ c ν) (hc:c ≤ c'):srNumbers Γ c' ν:= psIdl.mono h (powBdLe hc) (powBdLe hc)
/-- 由单调性得srNumbers Γ (c+2) ν -/
lemma MonoH.optionLeftEqPoly (h:MonoH Γ c ν):srNumbers Γ (c+2) ν:= psIdl.mono h powBd79 (powBdLe (by omega))
omit hz in
/-- 化简得srNumbers (Γ.up c) 0 ν -/
lemma srNumbers.up (h:srNumbers Γ c ν):srNumbers (Γ.up c) 0 ν :=
  psIdl.mono h (by simp [RealDep.up,RealDep.logLeRk2]) (by simp [RealDep.up,RealDep.logLeRk2])
omit hz in
/-- 二进循环中传递MonoH条件 -/
lemma MonoH.map (h:MonoH Γ c ν) (g:N → α):MonoH Γ c fun ω => g (ν ω):= psIdl.map h g
omit hz in
/-- 逐点得MonoH Γ c ν' -/
lemma MonoH.congr (h:MonoH Γ c ν) {ν'} (e: ∀ ω,ν' ω = ν ω):MonoH Γ c ν':= by rwa [funext e]
omit hz in
/-- 二进循环中传递MonoH条件 -/
lemma MonoH.comp (h:MonoH Γ c ν) (r:R → R'):MonoH Γ c fun ω => ν fun i => ω (r i):= psIdl.comp h r
/-- 由单调性验证MonoH -/
lemma MonoH.const (n:N):MonoH Γ c fun _:R → F => n:= (psIdl.const n).mono (powBd46 (c:= 0) zero_le) zero_le
/-- 用powBd46推出MonoH -/
lemma MonoH.prodSubms [Fintype ι] {ν:ι → (R → F) → N} (h: ∀ i,MonoH Γ c (ν i)) :
    MonoH Γ (card ι*(c+2)+c) fun ω i => ν i ω :=
  (psIdl.prodSubms h).mono (by rw [← pow_mul]; exact powBd46 (by nlinarith)) ((monomialLeK _).trans (powBdLe (by nlinarith)))
/-- 由单调性传递MonoH条件 -/
lemma MonoH.evalEqZero {ν':(R → F) → α} (h:MonoH Γ c ν) (h':MonoH Γ c' ν') :
    MonoH Γ (2+(c+c')) fun ω => (ν ω,ν' ω) :=
  (psIdl.evalEqZero h h').mono ((castMat2 le_rfl le_rfl).trans (powBd46 (by omega))) (addBd80 le_rfl le_rfl)
/-- 由单调性验证psIdl -/
lemma MonoH.sum' [Fintype ι] (h:MonoH Γ c ν) (r:ι → Option R) (f:ι → N → F → ℕ) (hι:sr5 z c' ι) {m:ℕ}
    (hm:m ≤ z^c') (hw: ∀ n (b:ι → F), ∑ j,f j n (b j) ≤ m) (h0:0 < m) :
    psIdl (2*m) (Γ.logLeRk2 (2*c+2*c'+410)) fun ω => ∑ j,f j (ν ω) ((r j).elim 0 ω):= by
  have k:2^(Nat.log 2 m+1) ≤ 2*m:= by have:= Nat.pow_log_le_self 2 h0.ne'; omega
  refine (psIdl.mprA h r f (Nat.log 2 m) fun n b => (hw n b).trans_lt
    (Nat.lt_pow_succ_log_self one_lt_two _)).mono k ((addBd80 le_rfl ((castMat2 (castMat2 (castMat2 (aLePow3 400)
    (addLePow4 hι (powBd46 (c:= 0) le_rfl))) le_rfl) (k.trans (castMat2 (aLePow3 2) hm))).trans powBd79)).trans (powBdLe (by omega)))
/-- 由单调性传递MonoH条件 -/
lemma MonoH.logLeRk [Fintype ι] (h:MonoH Γ c ν) (r:ι → R) (p:ι → N → F → Prop) (hι:sr5 z c' ι) :
    MonoH Γ (2*c+2*c'+410) fun ω => #{j | p j (ν ω) (ω (r j))}:= by
  simp only [card_filter]
  exact (h.sum' (fun j => some (r j)) (fun j n t => if p j n t then 1 else 0) hι le_rfl (fun n b => by
    rw [← card_filter]; exact (card_le_univ _).trans hι) (powBd46 (c:= 0) zero_le)).mono
    ((castMat2 (aLePow3 2) le_rfl).trans (powBd46 (by omega))) le_rfl
/-- 由同余性验证MonoH -/
lemma MonoH.sub8 (r:R):MonoH Γ 412 fun ω => ω r :=
  (((MonoH.const (c:= 0) ()).logLeRk (fun _:Unit => r) (fun _ _ t => t = 1) (sr5.coeffEqSupp _)).map
    fun n => (n:F)).congr fun ω => by
      have: ∀ a:F,a = ((if a = 1 then 1 else 0:ℕ):F):= by decide
      rw [card_filter,Fintype.sum_unique]; convert this _
/-- 由单调性得MonoH (Γ.up c') 0 n -/
lemma MonoH.up {n:(R → F) → ℕ} (h:MonoH Γ c n) (hn: ∀ ω,n ω ≤ z) (hc:2*c+412 ≤ c') :
    MonoH (Γ.up c') 0 n:= by
  have:= hz.out
  refine MonoH.congr ((h.sum' (fun _:Unit => none) (fun _ n _ => min n z) (sr5.coeffEqSupp _) (m:= z) (by simp)
    (by simp) (by omega)).mono (by simp; nlinarith) ((powBdLe hc).trans (by simp [RealDep.up,RealDep.logLeRk2]))) (by simp [hn])
/-- 分类传递srNumbers条件 -/
lemma srNumbers.computableGt2 {p:(R → F) → Prop} (h:srNumbers Γ c ν) (hp:MonoH Γ c' p) (g:N → α) (d:α) :
    srNumbers Γ (c+2*c'+414) fun ω => if p ω then g (ν ω) else d:= by
  have:= (((hp.sum' (fun _:Unit => none) (fun _ n _ => if n then 1 else 0) (sr5.coeffEqSupp _) (m:= 1)
    (powBd46 (c:= 0) zero_le) (fun n _ => by by_cases n <;> simp [*]) one_pos).evalEqZero h).map
    fun s => if s.1 = 1 then g s.2 else d).mono ((monomialLeK 2).trans (powBdLe (by omega:_ ≤ c+2*c'+414)))
    ((addBd80 le_rfl le_rfl).trans (powBdLe (by simp; omega:_ ≤ c+2*c'+414)))
  simpa [srNumbers] using this
end LevelRed
end
end APF.DCB
end

/- P.M29512 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 用基数定义sgEval -/
def sgEval {α:Type} [Fintype α] (p:α → Prop):ℕ:= #{x | p x}
/-- 把sgEval p化为基数 -/
lemma depE3 {α:Type} [Fintype α] (p:α → Prop) [DecidablePred p]:sgEval p = #{x | p x}:= by
  unfold sgEval; congr
/-- 将sgEval p展开为求和 -/
lemma sum17 {α:Type} [Fintype α] (p:α → Prop) [DecidablePred p]:sgEval p = ∑ x,if p x then 1 else 0:= by
  rw [depE3,card_filter]
/-- 把sgEval p化为基数 -/
lemma card73 {α:Type} [Fintype α] (p:α → Prop) [Fintype {x // p x}]:sgEval p = card {x // p x} :=
  (Fintype.card_of_subtype _ (by simp)).symm
/-- 化简得sgEval p≤sgEval q -/
lemma depLePow {α β:Type} [Fintype α] [Fintype β] {p:α → Prop} {q:β → Prop} (f:β → α)
    (h: ∀ a,p a → ∃ b,q b ∧ f b = a):sgEval p ≤ sgEval q :=
  card_le_card_of_surjOn f fun a ha => by simpa using h a (by simpa using ha)
/-- 将sgEval值化为card α -/
@[simp] lemma card67 {α:Type} [Fintype α]:sgEval (fun _:α => True) = card α:= by simp [sgEval]
/-- 化简证sgEval为零 -/
@[simp] lemma valEqZero410 {α:Type} [Fintype α]:sgEval (fun _:α => False) = 0:= by simp [sgEval]
/-- 推出(∃a,x=.inl a)∨∃b,x=.inr b -/
lemma inlEqInr4 {α β:Type} (x:α ⊕ β):(∃ a,x = .inl a) ∨ ∃ b,x = .inr b:= by cases x <;> simp
/-- ZeroSm含W及i1A -/
structure ZeroSm where
  W:Type
  [i1A:Fintype W] [i2A:Zero W]
  RelativeAt: ∀ Λ:Type,((Λ → W) → sm3) → Prop
  suppAlg: ∀ {Λ Λ' f},RelativeAt Λ f → ∀ r:Λ → Option Λ',RelativeAt Λ' fun a => f fun i => (r i).elim 0 a
  eq: ∀ {Λ} (i j:Λ),RelativeAt Λ fun a => adjTop (a i = a j)
  coeffEqSupp: ∀ {Λ} (c:sm3),c = 0 ∨ c = 1 → RelativeAt Λ fun _ => c
/-- 为@ZeroSm.i1A给出projectionType65 -/
instance gi709x37x0:projectionType65 @ZeroSm.i1A:= @ZeroSm.i1A
/-- 为@ZeroSm.i2A给出projectionType65 -/
instance gi709x37x1:projectionType65 @ZeroSm.i2A:= @ZeroSm.i2A
variable {𝓦:ZeroSm} {Λ Λ' ι V P J:Type} [Fintype V] {N N':ℕ} {en:P → Bool → V} {n n':P → ℕ}
  {g g':(V → Λ → 𝓦.W) → sm3}
/-- 验证r满足𝓦.RelativeAt -/
lemma ZeroSm.comp {f} (h:𝓦.RelativeAt Λ f) (r:Λ → Λ'):𝓦.RelativeAt Λ' fun a => f fun i => a (r i) :=
  𝓦.suppAlg h fun i => some (r i)
/-- 验证二进循环的k.elim -/
def evalEqZero2 (en:P → Bool → V) (k:P ⊕ V) (v:V):Prop:= k.elim (fun p => ∃ b,en p b = v) (· = v)
/-- 要求存在Θ满足有界条件 -/
def ssrMvP (N:ℕ) (en:P → Bool → V) (n:P → ℕ) (g:(V → Λ → 𝓦.W) → sm3):Prop :=
  ∃ (Θ C:Type) (_:Fintype Θ) (_:Fintype C) (k:Θ → P ⊕ V) (h:C → V) (A:C → (Λ ⊕ Θ → 𝓦.W) → sm3),
    card Θ+card C ≤ N ∧ (∀ p,sgEval (k · = .inl p) ≤ n p) ∧ (∀ c,𝓦.RelativeAt _ (A c)) ∧
    (∀ c x θ θ',(∀ t,evalEqZero2 en (k t) (h c) → θ t = θ' t) → A c (Sum.elim x θ) = A c (Sum.elim x θ')) ∧
    ∀ x,g x = ∑ θ:Θ → 𝓦.W, ∏ c,A c (Sum.elim (x (h c)) θ)
omit [Fintype V] in
/-- 推出ssrMvP N' en n' g -/
lemma ssrMvP.mono (h:ssrMvP N en n g) (hc:N ≤ N') (hn: ∀ p,n p ≤ n' p):ssrMvP N' en n' g:= by
  obtain ⟨Θ,C,_,_,k,h,A,h1,h2,h3⟩:= h
  exact ⟨Θ,C,_,_,k,h,A,h1.trans hc,fun p => (h2 p).trans (hn p),h3⟩
omit [Fintype V] in
/-- 逐点得ssrMvP N en n g' -/
lemma ssrMvP.congr (h:ssrMvP N en n g) (e: ∀ x,g' x = g x):ssrMvP N en n g':= by rwa [funext e]
omit [Fintype V] in
/-- 用外延性证求和保持ssrMvP -/
lemma ssrMvP.inlMemInr [Fintype ι] {g:ι → (V → Λ → 𝓦.W) → sm3} {n:ι → P → ℕ} {N:ι → ℕ}
    (h: ∀ i,ssrMvP (N i) en (n i) (g i)):ssrMvP (∑ i,N i) en (fun p => ∑ i,n i p) fun x => ∏ i,g i x:= by
  choose Θ C i1A i2A k h A h1 h2 h3 h4 h5 using h
  have e: ∀ i (x:Λ → 𝓦.W) (θ:(Σ i,Θ i) → 𝓦.W),(fun j => Sum.elim x θ (Sum.map id (Sigma.mk i) j))
      = Sum.elim x fun t => θ ⟨i,t⟩:= fun i x θ => by ext (j | j) <;> rfl
  refine ⟨Σ i,Θ i,Σ i,C i,inferInstance,inferInstance,fun t => k t.1 t.2,fun t => h t.1 t.2,
    fun c y => A c.1 c.2 fun j => y (j.map id (Sigma.mk c.1)), ?_,fun p => ?_,
    fun c => ZeroSm.comp (h3 _ _) _,fun v x θ θ' H => ?_,fun x => ?_⟩
  · simp only [Fintype.card_sigma, ← sum_add_distrib]; exact sum_le_sum fun i _ => h1 i
  · rw [sum17,Fintype.sum_sigma]
    exact sum_le_sum fun i _ => sum17 (fun t => k i t = .inl p) ▸ h2 i p
  · simp only [e]; exact h4 _ _ _ _ _ fun t b => H ⟨_,t⟩ b
  · simp only [h5, ← prodEqSum_2,e,Fintype.prod_sigma]
omit [Fintype V] in
/-- 化简证ssrMvP对积的封闭性 -/
lemma ssrMvP.mul (h:ssrMvP N en n g) (h':ssrMvP N' en n' g') :
    ssrMvP (N+N') en (fun p => n p+n' p) fun x => g x*g' x:= by
  simpa using ssrMvP.inlMemInr (ι:= Bool) (g:= fun b => cond b g g') (n:= fun b => cond b n n')
    (N:= fun b => cond b N N') (by rintro (_ | _); exacts [h',h])
omit [Fintype V] in
/-- 构造ssrMvP所需见证 -/
lemma ssrMvP.detLog (v:V) {f:(Λ → 𝓦.W) → sm3} (h:𝓦.RelativeAt _ f):ssrMvP 1 en n fun x => f (x v) :=
  ⟨Empty,Unit,inferInstance,inferInstance,Empty.elim,fun _ => v,fun _ w => f fun i => w (.inl i),
    by simp,by simp [sgEval],fun _ => ZeroSm.comp h _,fun _ _ _ _ _ => rfl,fun x => by simp⟩
omit [Fintype V] in
/-- 用外延性证求和保持ssrMvP -/
lemma ssrMvP.hideA [Fintype Λ'] {g:(V → Λ ⊕ Λ' → 𝓦.W) → sm3} (h:ssrMvP N en n g) (hm:Λ' → V) :
    ssrMvP (card Λ'+N) en n fun x => ∑ y:Λ' → 𝓦.W,g fun v => Sum.elim (x v) fun l => if hm l = v then y l else 0:= by
  obtain ⟨Θ,C,_,_,k,h,A,h1,h2,h3,h4,h5⟩:= h
  refine ⟨Λ' ⊕ Θ,C,inferInstance,_,Sum.elim (fun l => .inr (hm l)) k,h,fun c w => A c (Sum.elim (Sum.elim
    (fun i => w (.inl i)) fun l => if hm l = h c then w (.inr (.inl l)) else 0) fun t => w (.inr (.inr t))),
    by simp; omega,fun p => le_trans (depLePow Sum.inr (by simp)) (h2 p),fun c => ?_,fun c x θ θ' H => ?_,fun x => ?_⟩
  · convert 𝓦.suppAlg (Λ':= Λ ⊕ Λ' ⊕ Θ) (h3 c) (Sum.elim (Sum.elim (fun i => some (.inl i)) fun l => if hm l = h c then
      some (.inr (.inl l)) else none) fun t => some (.inr (.inr t))) using 3 with w
    ext ((i | l) | t) <;> simp; split_ifs <;> rfl
  · simp only [Sum.elim_inl,Sum.elim_inr]
    rw [h4 c _ _ _ fun t => H (.inr t)]
    congr 3; ext l; split_ifs with e; exacts [H (.inl l) e,rfl]
  · simp only [h5,inlEqSum]; rfl
omit [Fintype V] in
/-- 分情形传递ssrMvP条件 -/
lemma ssrMvP.split {P':Type} [Fintype P'] {m:ℕ} {e:Bool → V} {n':P' → ℕ}
    (h:ssrMvP N (fun _:Unit => e) (fun _ => m) g) (hm:m ≤ ∑ p,n' p):ssrMvP N (fun _:P' => e) n' g:= by
  obtain ⟨Θ,C,_,_,k,h,A,h1,h2,h3,h4,h5⟩:= h
  obtain ⟨f⟩:Nonempty ({t // k t = .inl ()} ↪ Σ p,Fin (n' p)):= Function.Embedding.nonempty_of_card_le
    (by simpa [← card73] using (h2 ()).trans hm)
  obtain ⟨k',a,b⟩: ∃ k':Θ → P' ⊕ V,(∀ t v,k t = .inr v → k' t = .inr v) ∧
      ∀ t e,k' t = .inl (f ⟨t,e⟩).1:= by
    choose k' hk using fun t => show ∃ u:P' ⊕ V,(∀ v,k t = .inr v → u = .inr v) ∧ ∀ e,u = .inl (f ⟨t,e⟩).1 by
      rcases inlEqInr4 (k t) with ⟨_,e⟩ | ⟨v,e⟩
      exacts [⟨.inl (f ⟨t,e⟩).1,by simp [e],fun _ => rfl⟩,⟨.inr v,by simp [e],by simp [e]⟩]
    exact ⟨k',fun t => (hk t).1,fun t => (hk t).2⟩
  refine ⟨Θ,C,_,_,k',h,A,h1,fun p => ?_,h3,fun c x θ θ' H => h4 _ _ _ _ fun t ht => H t ?_,h5⟩
  · refine le_trans (depLePow (q:= fun t => (f t).1 = p) Subtype.val fun t ht => ?_)
      (le_trans (card_le_card_of_injOn (t:= univ.image (Sigma.mk p)) f (fun t ht => ?_)
      f.injective.injOn) (card_image_le.trans (by simp)))
    · rcases e:k t with _ | v
      · exact ⟨⟨t,e⟩,by simpa [b t e] using ht,rfl⟩
      · simp [a t v e] at ht
    · obtain rfl:(f t).1 = p:= by simpa using ht
      simp
  · rcases e:k t with _ | v <;> rw [e] at ht
    exacts [b t e ▸ ht,a t v e ▸ ht]
/-- 验证二进循环的ssrMvP -/
def Wf (𝓦:ZeroSm) (N:ℕ) (en:P → Bool → V) (n:P → ℕ) (a b:J → V):Prop :=
  ∀ (Λ:Type) (cl hContEqFin:J → Λ),ssrMvP N en n fun x:V → Λ → 𝓦.W => adjTop (∀ j,x (a j) (cl j) = x (b j) (hContEqFin j))
variable {a b c:J → V} [Fintype J]
omit [Fintype J] in
omit [Fintype V] in
/-- 由单调性得Wf 𝓦 N' en n' a b -/
lemma Wf.mono (h:Wf 𝓦 N en n a b) (hc:N ≤ N') (hn: ∀ p,n p ≤ n' p):Wf 𝓦 N' en n' a b :=
  fun _ _ _ => (h _ _ _).mono hc hn
omit [Fintype V] in
/-- 逐点传递Wf条件 -/
lemma Wf.trans (h:Wf 𝓦 N en n a b) (h':Wf 𝓦 N' en n' b c) :
    Wf 𝓦 (card J+(N+N')) en (fun p => n p+n' p) a c:= fun Λ cl hContEqFin =>
  (((h _ (fun j => .inl (cl j)) .inr).mul (h' _ .inr fun j => .inl (hContEqFin j))).hideA b).congr fun x => by
    simp only [Sum.elim_inl,Sum.elim_inr,ite_true,mul11]
    exact (sum19 (fun y h j => (h.1 j).trans (h.2 j)) fun h =>
      ⟨_,⟨h,fun _ => rfl⟩,fun y h => funext h.2⟩).symm
omit [Fintype V] in
/-- 构造Wf所需见证 -/
lemma Wf.cardGt3 (k:J → Option P) (hk: ∀ j,(k j).elim (a j = b j) fun p => ∃ o o',en p o = a j ∧ en p o' = b j) :
    Wf 𝓦 (3*card J) en (fun p => sgEval (k · = some p)) a b:= fun Λ cl hContEqFin => by
  refine ⟨J,J × Bool,_,inferInstance,fun j => (k j).elim (.inr (a j)) .inl,fun c => cond c.2 a b c.1,
    fun c w => adjTop (w (.inl (cond c.2 cl hContEqFin c.1)) = w (.inr c.1)),by simp; omega,fun p => le_of_eq ?_,
    fun c => 𝓦.eq .., fun c x θ θ' H => ?_,fun x => ?_⟩
  · congr! 2 with j; dsimp only; cases k j <;> simp
  · simp only [Sum.elim_inl,Sum.elim_inr]
    rw [H]
    have:= hk c.1
    rcases c with ⟨j,_ | _⟩ <;> dsimp only at * <;> generalize k j = o at * <;> cases o <;>
      simp only [evalEqZero2,Option.elim,Sum.elim_inl,Sum.elim_inr,cond] at * <;> grind
  · simp only [prodId,Prod.forall,Bool.forall_bool,Sum.elim_inl,Sum.elim_inr,cond]
    exact (sum19 (fun y h j => (h j).2.trans (h j).1.symm) fun h =>
      ⟨_,fun j => ⟨rfl,h j⟩,fun y h => funext fun j => (h j).1.symm⟩).symm
/-- 要求连乘保持𝓦.W -/
def RelativeElim {U C:Type} [Fintype U] [Fintype C] {z:ℕ} (N:ℕ) (en:P → Bool → V) (n:P → ℕ)
    (g:(V → Λ → 𝓦.W) → sm3) (cl:P × Fin z → U) (lv:V → U → Prop) (op:V → C → (Λ ⊕ U → 𝓦.W) → sm3):Prop :=
  (∀ v c,𝓦.RelativeAt _ (op v c)) ∧ ∑ v,(sgEval (lv v)+sgEval (op v · ≠ 1)) ≤ N ∧
    ∀ x,g x = ∑ y:V → U → 𝓦.W,(∏ v,adjTop (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c,op v c (Sum.elim (x v) (y v)))*adjTop (smCompletion en n fun v s => y v (cl s))
/-- 选取函数lv满足RelativeElim -/
lemma ssrMvP.matAckMem [Fintype P] {z Z:ℕ} (h:ssrMvP N en n g) (hn: ∀ p,n p ≤ z) (hZImpl:N ≤ Z) :
    ∃ lv, ∃ op:V → Fin Z → _,RelativeElim (U:= P × Fin z ⊕ Fin Z) (card V*N) en n g Sum.inl lv op:= by
  have:= Val.aevalEqZero_2.{0}
  obtain ⟨Θ,C,_,_,k,h,A,h1,h2,h3,h4,h5⟩:= h
  obtain ⟨f⟩:Nonempty (Θ ↪ Fin Z):= Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨f'⟩:Nonempty (C ↪ Fin Z):= Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hr: ∀ t p,k t = .inl p → rkLeMinpoly (k · = .inl p) t < n p:= fun t p e =>
    (cardLtFinLt (S:= (k · = .inl p)) e).trans_le (h2 p)
  choose e a1 a2 using fun t => show ∃ u:P × Fin z ⊕ Fin Z,(∀ v,k t = .inr v → u = .inr (f t)) ∧
      ∀ p (e:k t = .inl p),u = .inl (p,⟨_,(hr t p e).trans_le (hn p)⟩) by
    rcases inlEqInr4 (k t) with ⟨p,e⟩ | ⟨v,e⟩
    exacts [⟨.inl (p,⟨_,(hr t p e).trans_le (hn p)⟩),by simp [e],fun _ h => by
      cases e.symm.trans h; rfl⟩,⟨.inr (f t),by simp,by simp [e]⟩]
  have he:e.Injective:= fun t t' H => by
    rcases b:k t with p | v <;> rcases b':k t' with p' | v'
    · rw [a2 _ _ b,a2 _ _ b'] at H
      obtain ⟨rfl,H⟩:= Prod.ext_iff.1 (Sum.inl.inj H)
      exact iEqJ b b' (congrArg Fin.val H)
    · simp [a2 _ _ b,a1 _ _ b'] at H
    · simp [a1 _ _ b,a2 _ _ b'] at H
    · simpa [a1 _ _ b,a1 _ _ b'] using H
  let Q:V → _ → Prop:= fun v s => ∃ t,e t = s ∧ evalEqZero2 en (k t) v
  refine ⟨Q,fun v => Function.extend f' (fun c w => if h c = v then A c fun j => w (j.map id e) else 1) 1,
    fun v c => ?_,sum_le_card_nsmul _ _ _ fun v _ => le_trans (add_le_add ?_ ?_) h1,fun x => ?_⟩
  · simp only [Function.extend_def]; split_ifs
    exacts [ZeroSm.comp (h3 _) _,𝓦.coeffEqSupp 1 (.inr rfl),𝓦.coeffEqSupp 1 (.inr rfl)]
  · exact (depLePow e fun u ⟨t,a,_⟩ => ⟨t,trivial,a⟩).trans_eq card67
  · exact (depLePow f' fun u hu => by_contra fun hh =>
      hu (Function.extend_apply' _ _ _ (by simpa using hh))).trans_eq card67
  let Y:(Θ → 𝓦.W) → V → _ → 𝓦.W:= fun θ v s => if Q v s then Function.extend e θ 0 s else 0
  have hY: ∀ θ t v,evalEqZero2 en (k t) v → Y θ v (e t) = θ t:= fun θ t v b => by
    simp only [Y]; rw [ite_eq_left ⟨t,rfl,b⟩,he.extend_apply]
  let hvAux:Θ → V:= fun t => (k t).elim (en · true) id
  have lieLeNorm: ∀ t,evalEqZero2 en (k t) (hvAux t):= fun t => by
    simp only [hvAux]; cases k t; exacts [⟨true,rfl⟩,rfl]
  rw [h5]
  refine Fintype.sum_of_injective Y (fun θ θ' h => funext fun t => by
    rw [← hY θ t _ (lieLeNorm t),h,hY _ _ _ (lieLeNorm t)]) _ _ (fun y hy => ?_) fun θ => ?_
  · by_contra hNeA
    have b1A:= prodIndep (right_ne_zero_of_mul hNeA)
    have b2A:= fun v => prodIndep (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul hNeA) v (mem_univ v)))
    refine hy ⟨fun t => y (hvAux t) (e t),funext₂ fun v s => ?_⟩
    by_cases hQ:Q v s
    · obtain ⟨t,rfl,b⟩:= hQ
      rw [hY _ _ _ b]
      rcases q:k t with p | u <;> simp only [hvAux,q] at b ⊢
      · obtain ⟨_ | _,rfl⟩:= b
        exacts [a2 _ _ q ▸ (b1A p _ (hr t p q)).symm,rfl]
      · cases b; rfl
    · simp only [Y,ite_eq_right hQ]; exact (b2A v s hQ).symm
  · have b1A:smCompletion en n fun v s => Y θ v (.inl s):= fun p j _ => by
      by_cases ht: ∃ t,e t = .inl (p,j)
      · obtain ⟨t,ht⟩:= ht
        rcases q:k t with p' | u
        · obtain rfl:p' = p:= by simp [a2 _ _ q] at ht; exact ht.1
          simp only [← ht]; rw [hY,hY] <;> exact q ▸ ⟨_,rfl⟩
        · simp [a1 _ _ q] at ht
      · simp only [Y]; rw [ite_eq_right,ite_eq_right] <;> exact fun ⟨t,h,_⟩ => ht ⟨t,h⟩
    simp only [b1A,one4,mul_one]
    rw [prod_congr rfl fun (v:V) _ => by
      rw [propextExactsEq (iff_true_intro fun s hs => by simp [Y,hs]),one4,one_mul],prod_comm]
    refine Fintype.prod_of_injective f' f'.injective _ _ (fun c hc => by
      simp [Function.extend_apply' _ _ _ hc]) fun c => ?_
    simp only [f'.injective.extend_apply,prod_ite_eq,mem_univ,ite_true]
    rw [h4 c _ θ (fun t => Y θ (h c) (e t)) fun t b => (hY _ _ _ b).symm]
    congr 1; ext (j | j) <;> rfl
end
end APF.DCB.LevelRed
end

/- P.M32581 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType65实例 -/
local instance gi772x15x0:projectionType65 @Val.aevalEqZero_2.{0}:= @Val.aevalEqZero_2.{0}
section
variable {q N a b i j:ℕ}
/-- 化简得a≤q^1 -/
lemma aLePow6 (h:a ≤ q):a ≤ q^1:= by simpa
/-- 由单调性得a^n≤q^(i*n) -/
lemma powBd497 (n) (h:a ≤ q^i):a^n ≤ q^(i*n):= by rw [pow_mul]; gcongr
/-- 化简得a≤N*q^0 -/
lemma aLePow7 (h:a ≤ N):a ≤ N*q^0:= by simpa
/-- 由单调性得a*b≤N*q^(i+j) -/
lemma mulLePow27 (h:a ≤ N*q^i) (h':b ≤ q^j):a*b ≤ N*q^(i+j):= by
  rw [pow_add, ← mul_assoc]; gcongr
/-- 二进循环中有b*a≤N*q^(i+j) -/
lemma mulLePow8 (h:a ≤ N*q^i) (h':b ≤ q^j):b*a ≤ N*q^(i+j):= mul_comm a b ▸ mulLePow27 h h'
/-- 改写得a+b≤N*q^(i+j+1) -/
lemma addLePow33 [Fact (2 ≤ q)] (h:a ≤ N*q^i) (h':b ≤ N*q^j):a+b ≤ N*q^(i+j+1) :=
  (add_le_add h h').trans (by rw [← mul_add]; exact Nat.mul_le_mul_left _ (addLePow4 le_rfl le_rfl))
/-- 二进循环中有a≤N*q^j -/
lemma aLePow10 [Fact (2 ≤ q)] (h:a ≤ N*q^i) (h':i ≤ j):a ≤ N*q^j :=
  h.trans (Nat.mul_le_mul_left _ (powBd46 h'))
end
variable {ι κ R N N':Type} {s s' m S:ℕ}
/-- 逐点得sm4 s' g' -/
lemma sm4.le {g g':(ι → F) → κ → F} (h:sm4 s g) (hs:s ≤ s') (e: ∀ x,g' x = g x):sm4 s' g':= by
  rw [funext e]; exact sm27 h hs
/-- 二进循环中传递sm4条件 -/
lemma sm4.suppAlg {g:(ι → F) → κ → F} (h:sm4 s g) (r:ι → R):sm4 s fun x => g fun i => x (r i) :=
  smGt5 h (Sum.map r id)
/-- 二进循环中传递sm4条件 -/
lemma sm4.comp [Fintype κ] {g:(ι → F) → κ → F} {f:(κ → F) → R → F} (h:sm4 s g) (h':sm4 s' f) :
    sm4 (card κ+(s+s')) fun x => f (g x) :=
  sm4.use (h.suppAlg (R:= ι ⊕ R) .inl)
    (smGt5 h' (Sum.elim Sum.inr fun r => Sum.inl (Sum.inr r)) :)
/-- 化简传递sm4条件 -/
lemma sm4.prodSubms [Fintype N] {g:N → (ι → F) → κ → F} (h: ∀ j,sm4 s (g j)) :
    sm4 (card N*s) fun x (p:N × κ) => g p.1 x p.2 :=
  sm40 (smGt fun j => smGt5 (h j) (Sum.map id (j, ·))) fun x => by simp [funext_iff]
/-- 化简得sm4 (card κ*s) g -/
lemma sm4.smCard2 [Fintype κ] {g:(ι → F) → κ → F} (h: ∀ k,sm4 s fun x (_:Unit) => g x k) :
    sm4 (card κ*s) g :=
  sm40 (smGt fun k => smGt5 (h k) (Sum.map id fun _ => k)) fun x => by simp [funext_iff]
/-- 用幂律证整数运算验证sm4 -/
lemma sm4.smGt11 [Fintype κ] (r:κ → ι) (g:(κ → F) → F) :
    sm4 (16*2^card κ) fun x (_:Unit) => g fun k => x (r k) :=
  sm27 (smGt5 (smCard4 (κ ⊕ Unit) fun y => adjTop ((fun k => y (.inr k)) = fun _ => g fun k => y (.inl k)))
    (Sum.map r id)) (by simp [pow_succ]; omega)
/-- 化简验证sm4 -/
lemma sm4.smGtAct {J V:Type} [Fintype J] [Fintype V] {σ n:ℕ} (h:card J+n ≤ 2^σ) (act:J → ι)
    (val:J → V → ι):sm4 (10^5*(card J+n)*(card V+σ+1)*(σ+1)^2)
      fun x (p:Fin n × V) => smGtAct (fun j => x (act j) = 1) (fun j k => x (val j k)) p.1 p.2 :=
  sm40 (actMat2 _ J V σ n _ _ _ h (fun j => CompH.exHt (Sum.inl (act j))) (fun j k => CompH.exHt (.inl (val j k)))
    fun i k => CompH.exHt (.inr (i,k))) fun x => by simp [funext_iff]
/-- 构造sm4所需见证 -/
lemma DecCard.selA {Λ:Type} [Fintype Λ] {ν:(R → F) → N} {σ:Λ → (R → F) → N'} (h:DecCard m S ν)
    (h': ∀ i,DecCard m S (σ i)) (sl:N → Option Λ) (g:N → Option N' → F) :
    sm4 ((card Λ+1)*(2*(m+S)+16*(2^m)^2)) fun ω (_:Unit) => g (ν ω) ((sl (ν ω)).map (σ · ω)):= by
  obtain ⟨I,_,μ,dec,h1,h2,h3⟩:= h
  refine sm40 (sm27 (smGt (p:= fun (o:Option Λ) x => sl (ν fun i => x (.inl i)) = o →
    x (.inr ()) = g (ν fun i => x (.inl i)) (o.map (σ · fun i => x (.inl i)))) fun o => ?_) (by simp; rfl))
    fun x => by simp [funext_iff,Unique.forall_iff]
  obtain ⟨I',_,μ',bIdentity,k1A,k2A,k3⟩:DecCard m S fun ω => o.map (σ · ω):= by
    cases o with
    | none => exact ⟨Empty,inferInstance,0,fun _ => none,by simp,fun _ => rfl,
        sm40 oneGt fun _ => by simp [funext_iff]⟩
    | some i =>
      obtain ⟨I',_,μ',bIdentity,k1A,k2A,k3⟩:= h' i
      exact ⟨I',_,μ',fun u => some (bIdentity u),k1A,fun ω => congrArg some (k2A ω),k3⟩
  have:= sm4.use (h3.suppAlg (R:= R ⊕ Unit) .inl)
    (sm4.use (k3.suppAlg fun i => .inl (.inl i))
    (smGt5 (smCard4 ((Unit ⊕ I) ⊕ I') fun y => adjTop (sl (dec fun i => y (.inl (.inr i))) = o →
      y (.inl (.inl ())) = g (dec fun i => y (.inl (.inr i))) (bIdentity fun i => y (.inr i))))
      (Sum.map (Sum.map .inr id) id)))
  refine sm40 (sm27 this ?_) fun x => by simp only [h2,k2A]; rfl
  have:= Nat.mul_le_mul (sub7 h1) (sub7 k1A)
  simp [pow_add,mul_assoc,sq]; omega
/-- 按条件分段定义canHeights9 -/
def canHeights9 {J:Type} [Fintype J] (S:J → Prop) (i:ℕ):Option J :=
  if h: ∃ j,S j ∧ rkLeMinpoly S j = i then some h.choose else none
/-- 分类，把smGtAct化为elim -/
lemma canHeights3 {J V:Type} [Fintype J] [Zero V] (S:J → Prop) (v:J → V) (i) :
    smGtAct S v i = (canHeights9 S i).elim 0 v:= by unfold smGtAct canHeights9; split_ifs <;> rfl
/-- 分类证canHeights9的等价判据 -/
lemma canHeightsIff {J:Type} [Fintype J] {S:J → Prop} {i j}:canHeights9 S i = some j ↔ S j ∧ rkLeMinpoly S j = i:= by
  unfold canHeights9; split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
      fun e => congrArg _ (iEqJ h.choose_spec.1 e.1 (h.choose_spec.2.trans e.2.symm))⟩
  · simpa using fun a b => h ⟨j,a,b⟩
/-- 选取e使e none=0 -/
lemma valEqZero140 {A K:Type} [Fintype A] [Fintype K] (h:card A < 2^card K) :
    ∃ e:Option A ↪ (K → F),e none = 0:= by
  obtain ⟨e⟩:Nonempty (Option A ↪ (K → F)):= Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨⟨fun o => e o-e none,fun a b h => by simpa using h⟩,sub_self _⟩
/-- 逐项证交换两重连乘次序 -/
lemma elimEqProd2 {S C:Type} [Fintype S] [Fintype C] (o:S → Option C) (f:C → sm3)
    (h: ∀ c,f c ≠ 1 → ∃! s,o s = some c): ∏ s,(o s).elim 1 f = ∏ c,f c:= by
  rw [prod_congr rfl (g:= fun s => ∏ c,if o s = some c then f c else 1) fun s _ => by cases o s <;> simp,prod_comm]
  refine prod_congr rfl fun c _ => ?_
  by_cases q:f c = 1
  · simp [q]
  obtain ⟨s,a,b⟩:= h c q
  rw [Fintype.prod_eq_single s fun t e => ite_eq_right fun r => e (b t r),ite_eq_left a]
/-- 双射换元核对两个和式 -/
lemma sum68 {A B:Type} [Fintype A] [Fintype B] {p:A → Prop} {q:B → Prop} {f:A → sm3} {g:B → sm3} (φ:A → B)
    (h1: ∀ a,p a → q (φ a) ∧ g (φ a) = f a) (h2: ∀ a b,p a → p b → φ a = φ b → a = b)
    (h3: ∀ b,q b → ∃ a,p a ∧ φ a = b): ∑ a,adjTop (p a)*f a = ∑ b,adjTop (q b)*g b:= by
  simp only [indep5,ite_mul,one_mul,zero_mul, ← sum_filter]
  exact sum_bij (fun a _ => φ a) (fun a h => by simpa using (h1 a (by simpa using h)).1)
    (fun a h b h' => h2 a b (by simpa using h) (by simpa using h')) (fun b h => by simpa using h3 b (by simpa using h))
    fun a h => (h1 a (by simpa using h)).2.symm
/-- 用基数定义distBd5 -/
def distBd5 {J:Type} [Fintype J] (S:J → Prop):ℕ:= #{j | S j}
/-- 用distBd5 S≤i刻画canHeights9 -/
lemma canIffBd {J:Type} [Fintype J] {S:J → Prop} {i}:canHeights9 S i = none ↔ distBd5 S ≤ i:= by
  rw [← not_lt,Option.eq_none_iff_forall_ne_some]
  exact ⟨fun h hi => let ⟨j,a⟩:= nId5 hi; h j (canHeightsIff.2 a),
    fun h j a => h ((canHeightsIff.1 a).2 ▸ cardLtFinLt (canHeightsIff.1 a).1)⟩
/-- 核对(adjTop p:F)=1与p相等 -/
lemma pE11 (p:Prop):((adjTop p:F) = 1) = p:= propext (iffAE.1 rfl)
end
end APF.DCB
end

/- P.M60289 -/
section
namespace APF.DCB.ParSpan
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
/-- 实现projectionType65实例 -/
local instance gi764x14x0:projectionType65 @Val.aevalEqZero_2.{0}:= @Val.aevalEqZero_2.{0}
variable {R X ValVal V:Type} [Fintype X] [Fintype ValVal] [Fintype V] {J γ:ℕ}
/-- 用存在性刻画S -/
lemma canHeightsIff2 {S:ValVal → Prop} {n:ℕ} (h:distBd5 S ≤ n) (j:ValVal):S j ↔ ∃ s:Fin n,canHeights9 S s = some j :=
  ⟨fun a => ⟨⟨_,(cardLtFinLt a).trans_le h⟩,canHeightsIff.2 ⟨a,rfl⟩⟩,fun ⟨_,a⟩ => (canHeightsIff.1 a).1⟩
/-- 二进循环中有i=i' -/
lemma iId {S:ValVal → Prop} {i i':ℕ} {j:ValVal} (h:canHeights9 S i = some j) (h':canHeights9 S i' = some j):i = i' :=
  (canHeightsIff.1 h).2.symm.trans (canHeightsIff.1 h').2
/-- 用2^j*cond b 1 γ控制distBd5 -/
def MatPosBits (γ:ℕ) (ac:Bool → ValVal → Prop) (j:ℕ):Prop:= ∀ b,distBd5 (ac b) ≤ 2^j*cond b 1 γ
/-- 验证二进循环的MatPosBits -/
def MvPSr (γ:ℕ) (ac:X → Bool → ValVal → Prop) (j:ℕ) (v:X):Prop :=
  MatPosBits γ (ac v) j ∧ (j = 0 ∨ ¬ MatPosBits γ (ac v) (j-1))
/-- 由canHeights9构造equivFin2 -/
def equivFin2 (γ:ℕ) (ac:X → Bool → ValVal → Prop) (Pl:Fin (J+1) → Type) [∀ j,Fintype (Pl j)] (p:Σ j,Pl j) :
    Option X:= canHeights9 (MvPSr γ ac p.1) (Fintype.equivFin _ p.2)
/-- 推出MatPosBits γ ac j -/
lemma MatPosBits.mono {ac:Bool → ValVal → Prop} {i j:ℕ} (H:MatPosBits γ ac i) (h:i ≤ j):MatPosBits γ ac j:= fun b =>
  (H b).trans (Nat.mul_le_mul_right _ (sub7 h))
variable {ac:X → Bool → ValVal → Prop} {Pl:Fin (J+1) → Type} [∀ j,Fintype (Pl j)]
omit [Fintype X] in
/-- 由单调性证双向比较得i=j -/
lemma MvPSr.isomorphicA {i j:ℕ} {v:X} (hi:MvPSr γ ac i v) (hj:MvPSr γ ac j v):i = j:= by
  have k: ∀ i j,MvPSr γ ac i v → MvPSr γ ac j v → j ≤ i:= fun i j a b => not_lt.1 fun l =>
    b.2.resolve_left (by omega) (a.1.mono (by omega))
  exact (k _ _ hj hi).antisymm (k _ _ hi hj)
omit [Fintype X] in
/-- 选取j使MvPSr γ ac j v -/
lemma exCardLeLePosRight (hγ:1 ≤ γ) (h1:card ValVal ≤ 2^J) (v:X): ∃ j:Fin (J+1),MvPSr γ ac j v:= by
  have e:MatPosBits γ (ac v) J:= fun b => ((card_le_univ _).trans h1).trans
    (Nat.le_mul_of_pos_right _ (by cases b <;> simp; omega))
  exact ⟨⟨Nat.find ⟨J,e⟩,Nat.lt_succ_of_le (Nat.find_min' _ e)⟩,Nat.find_spec ⟨J,e⟩,
    (Nat.eq_zero_or_pos _).imp id fun h => Nat.find_min ⟨J,e⟩ (Nat.sub_lt h one_pos)⟩
omit [Fintype X] in
/-- 以乘2的积约束乘2^j的积 -/
lemma MvPSr.logBd {j:ℕ} {v:X} (h:MvPSr γ ac j v) :
    2^j*γ ≤ 2*(γ*(1+distBd5 (ac v true))+distBd5 (ac v false)):= by
  rcases j with _ | j
  · rw [mul_add γ]; omega
  obtain ⟨b,hb⟩:= not_forall.1 (h.2.resolve_left (by omega))
  cases b <;> simp [pow_succ] at hb ⊢ <;> nlinarith [Nat.zero_le (γ*distBd5 (ac v true))]
/-- 分类时用和式控制积 -/
lemma distBdBd3 (j:ℕ) :
    distBd5 (MvPSr γ ac j)*(2^j*γ) ≤ 2 * ∑ v,(γ*(1+distBd5 (ac v true))+distBd5 (ac v false)):= by
  rw [distBd5,card_filter,sum_mul,mul_sum]
  refine sum_le_sum fun u _ => ?_
  split_ifs with hu
  · simpa using hu.logBd
  · simp
/-- 用积控制distBd5 -/
lemma distBdLeH {p:Σ j,Pl j} {v:X} (h:equivFin2 γ ac Pl p = some v) (b:Bool) :
    distBd5 (ac v b) ≤ 2^p.1.1*cond b 1 γ:= (canHeightsIff.1 h).1.1 b
/-- 使equivFin2与some v相等 -/
lemma equivFinE2 (hγ:1 ≤ γ) (h1:card ValVal ≤ 2^J)
    (h3: ∀ j,2 * ∑ v,(γ*(1+distBd5 (ac v true))+distBd5 (ac v false)) ≤ card (Pl j)*(2^j.1*γ)) (v:X) :
    ∃! p,equivFin2 γ ac Pl p = some v:= by
  obtain ⟨j,hj⟩:= exCardLeLePosRight (ac:= ac) hγ h1 v
  have hcap:distBd5 (MvPSr γ ac j) ≤ card (Pl j) :=
    Nat.le_of_mul_le_mul_right ((distBdBd3 j).trans (h3 j)) (by positivity)
  refine ⟨⟨j,(Fintype.equivFin _).symm ⟨_,(cardLtFinLt hj).trans_le hcap⟩⟩,canHeightsIff.2 ⟨hj,by simp⟩, ?_⟩
  rintro ⟨i,p⟩ h
  obtain ⟨hi,hp⟩:= canHeightsIff.1 h
  obtain rfl:i = j:= Fin.ext (hi.isomorphicA hj)
  exact congrArg _ ((Equiv.eq_symm_apply _).2 (Fin.ext hp.symm))
/-- 用smGt11推出sm4 -/
lemma smGtFin {N q σ:ℕ} [Fact (2 ≤ q)] (ac:(R → F) → X → Bool → ValVal → Prop) (polyMvP3:(R → F) → X → ValVal → V → F)
    (ha: ∀ v b j,sm4 q fun κ (_:Unit) => adjTop (ac κ v b j)) (hvAux: ∀ v j k,sm4 q fun κ (_:Unit) => polyMvP3 κ v j k)
    (Pl:Fin (J+1) → Type) [∀ j,Fintype (Pl j)] (hγ:1 ≤ γ) (h1:card ValVal ≤ 2^J) (h2: ∀ j,card (Pl j) ≤ N)
    (h4:card X ≤ N) (h5:2^J*γ+1 ≤ q) (h6Aux:card V ≤ q) (h7:σ ≤ q) (h8Aux:10^5 ≤ q)
    (h9Aux:2*N ≤ 2^σ) (h10Aux:2*(2^J*γ+1) ≤ 2^σ) :
    sm4 (N*q^100) fun κ (y:(Σ j,Pl j) × Bool × Fin (2^J*γ+1) × V) =>
      (equivFin2 γ (ac κ) Pl y.1).elim 0 fun v => (canHeights9 (ac κ v y.2.1) y.2.2.1).elim 0 (polyMvP3 κ v) y.2.2.2:= by
  have hc: ∀ j ≤ J, ∀ b,2^j*cond b 1 γ < 2^J*γ+1:= fun j hj b =>
    Nat.lt_succ_of_le (Nat.mul_le_mul (sub7 hj) (by cases b <;> simp [hγ]))
  have hJA:= Nat.le_mul_of_pos_right (2^J) hγ
  have g1:= sm4.smCard2 (s:= q) (g:= fun κ (y:X × ValVal × (Bool ⊕ Option V)) => y.2.2.elim
    (fun b => adjTop (ac κ y.1 b y.2.1)) fun o => o.elim 1 (polyMvP3 κ y.1 y.2.1)) (by
      rintro ⟨v,j,b | _ | k⟩
      exacts [ha .., (sm4.smGt11 Empty.elim fun _ => 1).le (by simp; omega) fun _ => rfl,hvAux ..])
  have g2:= g1.comp (sm4.prodSubms fun y:X × Bool => sm4.smGtAct (σ:= σ) (n:= 2^J*γ+1) (by omega)
    (fun j => (y.1,j, .inl y.2)) fun j k => (y.1,j, .inr k))
  have contMap:= g2.comp (sm4.smCard2 (s:= 256) (g:= fun x (y:X × (Fin (J+1) ⊕ Bool × Fin (2^J*γ+1) × V)) =>
    y.2.elim (fun j:Fin (J+1) => adjTop ((∀ b,x ((y.1,b),(Fin.mk _ (hc j (by omega) b)),none) = 0) ∧
      (j.1 = 0 ∨ ¬ ∀ b,x ((y.1,b),(Fin.mk _ (hc (j-1) (by omega) b)),none) = 0)))
      fun z => x ((y.1,z.1),z.2.1,some z.2.2)) (by
    rintro ⟨v,j | z⟩
    · exact sm4.smGt11 (fun z:Bool × Bool => ((v,z.2),cond z.1 (Fin.mk _ (hc j (by omega) z.2))
        (Fin.mk _ (hc (j-1) (by omega) z.2)),none)) fun x => adjTop ((∀ b,x (true,b) = 0) ∧
        (j.1 = 0 ∨ ¬ ∀ b,x (false,b) = 0))
    · exact (sm4.smGt11 (fun _:Unit => _) fun x => x ()).le (by simp) fun _ => rfl))
  have sgAux2:= contMap.comp (sm4.prodSubms fun j:Fin (J+1) => sm4.smGtAct (σ:= σ) (n:= N) (by omega)
    (fun v => (v, .inl j)) fun v k => (v, .inr k))
  have decayLog:= sgAux2.comp (sm4.smCard2 fun y:(Σ j,Pl j) × Bool × Fin (2^J*γ+1) × V => sm4.smGt11
    (fun _:Unit => (y.1.1,(Fintype.equivFin _ y.1.2).castLE (h2 _),y.2)) fun x => x ())
  refine decayLog.le ?_ fun κ => funext fun y => ?_
  · have a1:J+1 ≤ q:= by have:= Nat.lt_two_pow_self (n:= J); omega
    have a2:card (Σ j,Pl j) ≤ N*q^1:= by
      rw [Fintype.card_sigma]
      exact (sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans (by simp; rw [mul_comm]; gcongr)
    simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,Fintype.card_bool,
      Fintype.card_unit]
    have a3:card ValVal ≤ q:= by omega
    clear g1 g2 contMap sgAux2 decayLog
    generalize 2^J*γ+1 = K,card (Σ j,Pl j) = P at *
    (apply aLePow10; (case h => repeat' first | with_reducible assumption | exact aLePow7 (by omega) | with_reducible apply addLePow33 | ((with_reducible apply mulLePow27); (case h' => (solve | repeat' first | with_reducible assumption | exact aLePow6 (by omega) | with_reducible apply addLePow4 | with_reducible apply castMat2 | with_reducible apply powBd497))) | ((with_reducible apply mulLePow8); (case h' => exact aLePow6 (by omega)))); omega)
  have e: ∀ v b i,((canHeights9 (ac κ v b) i).elim (0:Option V → F) (fun j o => o.elim 1 (polyMvP3 κ v j)) none = 0) =
      (distBd5 (ac κ v b) ≤ i):= fun v b i => by rw [← canIffBd]; cases canHeights9 (ac κ v b) i <;> simp
  simp only [canHeights3,Sum.elim_inl,Sum.elim_inr,pE11,e,Fin.val_castLE]
  change (canHeights9 (MvPSr γ (ac κ) _) _).elim _ _ = Option.elim (β:= _ → F) (canHeights9 (MvPSr γ (ac κ) _) _) _ _ _
  cases canHeights9 (MvPSr γ (ac κ) _) _
  · rfl
  · simp only [Option.elim_some]; cases canHeights9 (ac κ _ _) _ <;> rfl
end
end APF.DCB.ParSpan
end

/- P.M06569 -/
section
namespace APF.DCB.MatIsSymmCases
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
/-- 验证x满足FilterExp2 -/
lemma flatGt {D i u m:ℕ} {p:AMAlgD} {X X' A:Type} [Fintype A] {f:X → sm3} {f':X → A → sm3}
    {n:X → A → Bool → ℕ} (h:FilterExp2 D i p u m f f' n) (r:X' → X) :
    FilterExp2 D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x):= fun x => h (r x)
/-- 整数运算得p.SignVec h u' σ -/
lemma leLeLeft {p:AMAlgD} {h u u' σ:ℕ} (H:p.SignVec h u σ) (e:u' ≤ u):p.SignVec h u' σ :=
  ⟨le_trans (by omega) H.1,le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _) H.2⟩
/-- 推出card (A→B)=card B^card A -/
lemma card53 (A B:Type) [Fintype A] [Fintype B]:card (A → B) = card B^card A:= by
  convert Fintype.card_fun (α:= A) (β:= B)
/-- 要求∑t,n (a t) c≤σ -/
def FlatH {ValVal A:Type} [Fintype ValVal] (n:A → Bool → ℕ) (σ:ℕ) (a:ValVal → A):Prop:= ∀ c, ∑ t,n (a t) c ≤ σ
/-- 验证积满足SmSpan3 -/
lemma frame57 {frameA:Frame} {h i c u m m' σ:ℕ} {p:AMAlgD} {Z AddSubgroupMatrixWIdentityData ValVal X A₁ A₂:Type} [Fintype Z] [Fintype AddSubgroupMatrixWIdentityData]
    [Fintype ValVal] [Fintype A₁] [Fintype A₂] {f:X → sm3} {F₁:X → A₁ → sm3} {G:X × A₁ → A₂ → sm3}
    {n₁:A₁ → Bool → ℕ} {n₂:A₂ → Bool → ℕ} (E₁:FilterExp2 frameA.D i p u m f F₁ fun _ => n₁)
    (E₂:FilterExp2 frameA.D (i+1) p u m (fun z:X × A₁ => F₁ z.1 z.2) G fun _ => n₂) (hF:frameA.Flat i (i+2) h)
    (hA:card A₁ ≤ 2^m') (hc:c+card ValVal*(m'+m+u*(p.m+2))+frameA.s ≤ h)
    (hp:p.SignVec h (card ValVal*u) σ) (ρ:Z × AddSubgroupMatrixWIdentityData × AddSubgroupMatrixWIdentityData → ValVal → X) :
    SmSpan3 frameA h i 2 c (fun z a b => ∏ t,f (ρ (z,a,b) t)) fun z a b => ∑ y₁:ValVal → A₁, ∑ y₂:ValVal → A₂,
      adjTop (FlatH n₁ σ y₁ ∧ FlatH n₂ σ y₂) * ∏ t,G (ρ (z,a,b) t,y₁ t) (y₂ t):= by
  have hc':c+(card ValVal*m'+card ValVal*m)+card ValVal*u*(p.m+2)+frameA.s ≤ h:= by
    rw [mul_add,mul_add, ← mul_assoc] at hc; omega
  have hcoordEach:frameA.Flat i (i+1) h:= hF.midFldGt le_rfl (by omega) (by omega)
  have NumLam:frameA.Flat (i+1) (i+1+1) h:= hF.midFldGt (by omega) (by omega) le_rfl
  have R₁:= (FilterExp2.inlMemInr fun t:ValVal => flatGt E₁ fun x => ρ x t).rw (h:= h) (c:= c) hcoordEach (by omega) hp
  have hn: ∀ _:Z × AddSubgroupMatrixWIdentityData × AddSubgroupMatrixWIdentityData, ∑ y₁:ValVal → A₁,idealEqLog frameA.D (adjTop (FlatH n₁ σ y₁)) ≤ 2^(card ValVal*m'):= fun _ => by
    refine (sum_le_card_nsmul _ _ 1 fun _ _ => oneBd3 _).trans ?_
    rw [card_univ,card53,nsmul_one,mul_comm,pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hA _
  have R₂:= ((FilterExp2.inlMemInr fun t:ValVal => flatGt E₂ fun x:ValVal → X × A₁ => x t).comapMap
    (fun _ y₁ => adjTop (FlatH n₁ σ y₁)) (fun x y₁ t => (ρ x t,y₁ t)) (fun _ _ => (SignExacts.adjTop _).epA) hn).rw
    (h:= h) (c:= c) NumLam hc' hp
  refine (R₁.trans R₂).congr (fun _ _ _ => rfl) fun z a b => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
  rw [← mul_assoc,mul11,and_comm]
  rfl
end
end APF.DCB.MatIsSymmCases
end

/- P.M65418 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType65实例 -/
local instance gi784x13x0:projectionType65 @Val.aevalEqZero_2.{0}:= @Val.aevalEqZero_2.{0}
variable {ι:Type} {l cardFac:ℕ}
/-- 由单调性验证sm4 -/
lemma smGtAdd2 (sh:Fin l → ι) (u:zMod l → ι) :
    sm4 (1000*(2^l+2^l)*(l+1+1)*(l+1+1)^2) fun x p => x (u (p+fun i => x (sh i))):= by
  have smFrame4:= smGt19 (ι:= ι ⊕ zMod l) (σ:= l+1) (J:= zMod l) (K1:= Fin l) (K2:= Unit)
    (by simp [pow_succ]; omega) (fun p i => (CompH.exHt (Sum.inl (sh i))).map (p i + ·))
    (fun p _ => CompH.exHt (.inr p)) fun p _ => CompH.exHt (.inl (u p))
  refine smFrame4.mono (by simp) fun x => propextExactsEq ?_
  simp only [funext_iff,forall_const]
  rfl
/-- 化简验证sm4 -/
lemma smGt33 (cardFactorial_24:Fin cardFac → ι) (c:Fin cardFac → F) :
    sm4 (5*cardFac+1) fun x (_:Unit) => adjTop ((fun i => x (cardFactorial_24 i)) = c):= by
  have cmp:= DCB.smSmGt5.smGt7 cardFac (ι:= ι ⊕ Unit) (a:= fun x i => x (.inl (cardFactorial_24 i))-c i) (b:= fun _ => 0)
    (fun i => (CompH.exHt (Sum.inl (cardFactorial_24 i))).map (· - c i)) (fun _ => CompH.const _) (CompH.const 1) (CompH.exHt (.inr ()))
  refine sm40 cmp fun x => propextExactsEq ?_
  have zero:fldNorm (0:Fin cardFac → F) = 0:= by simp [sumE]
  have gate:fldNorm (fun i => x (.inl (cardFactorial_24 i))-c i) = fldNorm (0:Fin cardFac → F) ↔ (fun i => x (.inl (cardFactorial_24 i))) = c:= by
    simp only [injA.eq_iff,funext_iff,Pi.zero_apply,sub_eq_zero]
  rw [gate,zero]
  simp [funext_iff,iffAE,Unique.forall_iff]
end
end APF.DCB
end

/- P.M53093 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable {l a n cardFac:ℕ} {𝓜:MidSum l} (e: ∀ k,𝓜.NumRk4 k ↪ Fin a) (cd:𝓜.mid6 → Fin cardFac → F)
/-- 按两类分支定义CoeffZero -/
abbrev CoeffZero (cardFac l a n:ℕ):= Fin cardFac ⊕ Fin a × Fin l ⊕ Fin a × Fin n
/-- 用连乘定义toExt2 -/
def toExt2 (cardFactorial_24:Fin cardFac → F) (sh:Fin a × Fin l → F) (u:Fin a → sm6 l):sm3 :=
  ∏ k,if cardFactorial_24 = cd k then 𝓜.base k fun r p => u (e k r) (p+fun i => sh (e k r,i)) else 1
/-- 要求j.elim 0 v=j'.elim 0 v -/
def ElimZero {J T V:Type} [Zero T] [Zero V] (t:J → T) (v:J → V):Prop :=
  ∀ j j':Option J,j.elim 0 t = j'.elim 0 t → j.elim 0 v = j'.elim 0 v
/-- 用存在性刻画ElimZero -/
lemma elim26 {J A T V:Type} [Zero T] [Zero V] {c:Option A ↪ T} (hc:c none = 0) (t:J → Option A)
    (v:J → V):ElimZero (fun j => c (t j)) v ↔
      ∃ w:A → V,(∀ i,(∀ j,t j ≠ some i) → w i = 0) ∧ ∀ j,v j = (t j).elim 0 w:= by
  simp only [ElimZero,Option.forall,Option.elim_none,Option.elim_some, ← hc,c.injective.eq_iff]
  refine ⟨fun h => ⟨fun i => if h: ∃ j,t j = some i then v h.choose else 0,
    fun i hi => dite_eq_right (not_exists.2 hi),fun j => ?_⟩,fun ⟨w,_,h⟩ => ?_⟩
  · rcases ht:t j with _ | i
    · exact (h.2 j).1 ht
    · have: ∃ j,t j = some i:= ⟨j,ht⟩
      rw [Option.elim_some,dite_eq_left this]
      exact (h.2 j).2 _ (ht.trans this.choose_spec.symm)
  · simp only [h]
    exact ⟨⟨fun _ => trivial,fun j e => by rw [← e]; rfl⟩,fun j => ⟨fun e => by rw [e]; rfl,fun j' e => by rw [e]⟩⟩
variable {matMod3 sub46:Type} [Fintype matMod3] [Fintype sub46]
/-- 用有限和定义sr10 -/
def sr10 (morSubalgebraEndGt:matMod3 → CoeffZero cardFac l a n → F) (degEv:sub46 → Fin n → F) (w:sub46 → sm6 l):sm3 :=
  ∑ u:matMod3 × Fin a → sm6 l,adjTop (ElimZero (Sum.elim (fun j k => morSubalgebraEndGt j.1 (.inr (.inr (j.2,k)))) degEv) (Sum.elim u w)) *
    ∏ j,toExt2 e cd (fun k => morSubalgebraEndGt j (.inl k)) (fun k => morSubalgebraEndGt j (.inr (.inl k))) fun r => u (j,r)
/-- 由单调性验证sm14 -/
private lemma smGtExt2 [Val] {ι:Type} {s:ℕ} (h: ∀ k,smPoly s (𝓜.base k)) (cardFactorial_24:Fin cardFac → ι)
    (sh:Fin a × Fin l → ι) (u:Fin a → zMod l → ι) :
    sm14 (card 𝓜.mid6+(card 𝓜.mid6*(5*cardFac+1)+(a*2^l +
      (a*(1000*(2^l+2^l)*(l+1+1)*(l+1+1)^2)+card 𝓜.mid6*(10*s))))) fun x =>
      toExt2 e cd (fun k => x (cardFactorial_24 k)) (fun k => x (sh k)) fun r p => x (u r p):= by
  have hCard88:= sm4.smCard2 (g:= fun (x:ι → F) k => adjTop ((fun i => x (cardFactorial_24 i)) = cd k)) fun k => smGt33 cardFactorial_24 (cd k)
  have args:= sm4.prodSubms fun r => smGtAdd2 (ι:= ι ⊕ 𝓜.mid6) (fun i => .inl (sh (r,i))) fun p => .inl (u r p)
  have ops:= smGtProd fun k => actOutMat ((ι ⊕ 𝓜.mid6) ⊕ Fin a × zMod l) _ _ _ (CompH.exHt (.inl (.inr k)))
    (smGt5 (h k) fun p => .inr (e k p.1,p.2))
  refine (hCard88.use (args.use ops)).mono (by simp) fun x => ?_
  simp only [toExt2,Sum.elim_inl,Sum.elim_inr,pIff]
/-- 用aLePow6推出sm14 -/
private lemma smGtExt [Val] {ι:Type} {s q:ℕ} (h: ∀ k,smPoly s (𝓜.base k)) (cardFactorial_24:Fin cardFac → ι)
    (sh:Fin a × Fin l → ι) (u:Fin a → zMod l → ι) (h2:card 𝓜.mid6+cardFac ≤ q) (h3:a+999 ≤ q)
    (h3Aux:1000 ≤ q) (h4:l ≤ q) (h6Aux:2^l ≤ s):sm14 (s*q^25) fun x =>
      toExt2 e cd (fun k => x (cardFactorial_24 k)) (fun k => x (sh k)) fun r p => x (u r p):= by
  refine sm27 (smGtExt2 e cd h cardFactorial_24 sh u) ?_
  have:Fact (2 ≤ q):= ⟨by omega⟩
  have hL:0 < 2^l:= by positivity
  have hl:l+1+1 ≤ q^2:= by nlinarith
  have hk:5*cardFac+1 ≤ q^2:= by nlinarith
  have hCard88:card 𝓜.mid6+card 𝓜.mid6*(5*cardFac+1) ≤ s*q^5 :=
    le_trans (le_trans (by (solve | repeat' first | with_reducible assumption | exact aLePow6 (by omega) | with_reducible apply addLePow4 | with_reducible apply castMat2)) (powBd46 (by omega))) (Nat.le_mul_of_pos_left _ (by omega))
  rw [← add_assoc]
  generalize 2^l = L at *
  (apply aLePow10; (case h => repeat' first | with_reducible assumption | exact aLePow7 (by omega) | with_reducible apply addLePow33 | ((with_reducible apply mulLePow27); (case h' => (solve | repeat' first | with_reducible assumption | exact aLePow6 (by omega) | with_reducible apply addLePow4 | with_reducible apply castMat2 | with_reducible apply powBd497))) | ((with_reducible apply mulLePow8); (case h' => exact aLePow6 (by omega)))); omega)
/-- 用aLePow10推出sm14 -/
private lemma smGtSr [Val] {ι:Type} [Nonempty ι] {s σ q N:ℕ} (h: ∀ k,smPoly s (𝓜.base k))
    (morSubalgebraEndGt:matMod3 → CoeffZero cardFac l a n → ι) (degEv:sub46 → Fin n → ι) (w:sub46 → zMod l → ι) (hi:card matMod3 ≤ N) (ho:card sub46 ≤ N)
    (hN:1 ≤ N) (hσ:N*(a+2) ≤ 2^σ) (hσ':σ+1 ≤ q^2) (h2:card 𝓜.mid6+cardFac ≤ q) (h3:a+999 ≤ q)
    (h3Aux:1000 ≤ q) (h4:l ≤ q) (h5:n ≤ 2^l) (h6Aux:2^l ≤ s):sm14 (N*(s*q^50)) fun x =>
      sr10 e cd (fun j k => x (morSubalgebraEndGt j k)) (fun j k => x (degEv j k)) fun j k => x (w j k):= by
  have rangeUnion:card (Option (matMod3 × Fin a ⊕ sub46)) ≤ N*(a+2):= by simp; nlinarith
  have cons:= consMvP (ι ⊕ (matMod3 × Fin a) × zMod l) _ (Fin n) (zMod l) σ
    (fun x j => j.elim 0 (Sum.elim (fun j k => x (.inl (morSubalgebraEndGt j.1 (.inr (.inr (j.2,k)))))) fun j k => x (.inl (degEv j k))))
    (fun x j => j.elim 0 (Sum.elim (fun j p => x (.inr (j,p))) fun j p => x (.inl (w j p)))) (rangeUnion.trans hσ)
    (by rintro (_ | _ | _) _; exacts [CompH.const _,CompH.exHt _,CompH.exHt _])
    (by rintro (_ | _ | _) _; exacts [CompH.const _,CompH.exHt _,CompH.exHt _])
  have hInl26:= smGtProd fun j => smGtExt (ι:= ι ⊕ (matMod3 × Fin a) × zMod l) e cd h (fun k => .inl (morSubalgebraEndGt j (.inl k)))
    (fun k => .inl (morSubalgebraEndGt j (.inr (.inl k)))) (fun r p => .inr ((j,r),p)) h2 h3 h3Aux h4 h6Aux
  refine (smCard (cons.mul hInl26)).mono ?_ fun x => by rw [sr10, ← sum10]; rfl
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,ZMod.card]
  have:Fact (2 ≤ q):= ⟨by omega⟩
  have hL:0 < 2^l:= by positivity
  generalize 2^l = L at *
  have hLeRefl2:= le_refl (s*q^25)
  calc _ ≤ N*a*L+(1000*(N*(a+2))*(n+L+1)*(σ+1)^2+N*(s*q^25)):= by gcongr
    _ = N*(a*L+(1000*(a+2)*(n+L+1)*(σ+1)^2+s*q^25)):= by ring
    _ ≤ _:= Nat.mul_le_mul_left _ (by
      have hAL:= mulLePow8 (aLePow7 (q:= q) h6Aux) (aLePow6 (show a ≤ q by omega))
      have hsum:= addLePow33 (addLePow33 (aLePow7 (q:= q) (show n ≤ s by omega))
          (aLePow7 h6Aux)) (aLePow7 (show 1 ≤ s by omega))
      have hfac:= castMat2 (aLePow6 h3Aux) (aLePow6 (show a+2 ≤ q by omega))
      have hmid:= mulLePow27 (mulLePow8 hsum hfac) (powBd497 2 hσ')
      exact aLePow10 (addLePow33 hAL (addLePow33 hmid hLeRefl2)) (by decide))
/-- 用inr推出toExt2 -/
private lemma toExt3 (hc:cd.Injective) (cardFactorial_24 sh u) :
    toExt2 e cd cardFactorial_24 sh u = 1 ∨ ∃ k x,toExt2 e cd cardFactorial_24 sh u = 𝓜.base k x:= by
  by_cases h: ∃ k,cardFactorial_24 = cd k
  · obtain ⟨k,rfl⟩:= h
    exact .inr ⟨k,_,by simp only [toExt2,hc.eq_iff,Fintype.prod_ite_eq]; rfl⟩
  · exact .inl (prod_eq_one fun k _ => ite_eq_right fun hk => h ⟨k,hk⟩)
omit [Fintype sub46] in
/-- 分情形传递CoeffSupp条件 -/
private lemma sr290 {lo hi:ℕ} (hc:cd.Injective) (h: ∀ k x,CoeffSupp lo hi (𝓜.base k x)) (morSubalgebraEndGt:matMod3 → CoeffZero cardFac l a n → F)
    (degEv:sub46 → Fin n → F) (w:sub46 → sm6 l):CoeffSupp lo hi (sr10 e cd morSubalgebraEndGt degEv w):= by
  refine CoeffSupp.mprA fun u _ => (SignExacts.adjTop _).epA.mul (CoeffSupp.inlMemInr fun j _ => ?_)
  rcases toExt3 e cd hc _ _ _ with h1 | ⟨k,x,h1⟩ <;> rw [h1]
  exacts [SignExacts.ackMem.epA,h k x]
omit [Fintype sub46] in
/-- 用2的幂控制idealEqLog -/
private lemma srLeCard2 {D finsuppAntidiagIffDegree:ℕ} (hc:cd.Injective) (h: ∀ k x,idealEqLog D (𝓜.base k x) ≤ 2^finsuppAntidiagIffDegree)
    (morSubalgebraEndGt:matMod3 → CoeffZero cardFac l a n → F) (degEv:sub46 → Fin n → F) (w:sub46 → sm6 l) :
    idealEqLog D (sr10 e cd morSubalgebraEndGt degEv w) ≤ 2^(card matMod3*(a*2^l+finsuppAntidiagIffDegree)):= by
  have hToExt6: ∀ cardFactorial_24 sh u,idealEqLog D (toExt2 e cd cardFactorial_24 sh u) ≤ 2^finsuppAntidiagIffDegree:= fun cardFactorial_24 sh u => by
    rcases toExt3 e cd hc cardFactorial_24 sh u with h1 | ⟨k,x,h1⟩ <;> rw [h1]
    exacts [one84.trans_le (one_le_pow₀ one_le_two),h k x]
  have term: ∀ (p:Prop) (f:matMod3 → sm3),(∀ j,idealEqLog D (f j) ≤ 2^finsuppAntidiagIffDegree) →
      idealEqLog D (adjTop p * ∏ j,f j) ≤ 2^(card matMod3*finsuppAntidiagIffDegree):= fun p f hf =>
    calc _ ≤ idealEqLog D (adjTop p)*idealEqLog D (∏ j,f j):= mulLeCard
      _ ≤ 1 * ∏ _j:matMod3,(2:ℝ)^finsuppAntidiagIffDegree:= mul_le_mul (oneBd3 p)
          ((prodBd _ _).trans (prod_le_prod₀ (fun j _ => valNN _ _) fun j _ => hf j))
          (valNN _ _) zero_le_one
      _ = _:= by simp [← pow_mul,mul_comm]
  refine (sumBd2 _ _).trans ((sum_le_card_nsmul _ _ _ fun u _ => term _ _ fun j => hToExt6 _ _ _).trans_eq ?_)
  simp only [card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,ZMod.card,nsmul_eq_mul, ← pow_mul]
  push_cast
  rw [← pow_add]
  congr 1
  ring
omit [Fintype sub46] in
/-- 逐点证sr10为一 -/
private lemma one118 (h0: ∀ k,cd k ≠ 0):sr10 e cd (0:matMod3 → CoeffZero cardFac l a n → F) (0:sub46 → Fin n → F) 0 = 1:= by
  have hToExt5: ∀ sh u,toExt2 e cd (fun _ => 0) sh u = 1:= fun sh u =>
    prod_eq_one fun k _ => ite_eq_right fun hk => h0 k hk.symm
  have zeroLocusGt: ∀ u:matMod3 × Fin a → sm6 l,ElimZero (Sum.elim (fun (_:matMod3 × Fin a) (_:Fin n) => (0:F)) (0:sub46 → Fin n → F))
      (Sum.elim u (0:sub46 → sm6 l)) ↔ u = 0:= fun u => by
    refine ⟨fun H => funext fun j => H (some (.inl j)) none rfl, ?_⟩
    rintro rfl (_ | _ | _) (_ | _ | _) - <;> rfl
  simp only [sr10,Pi.zero_apply,hToExt5,zeroLocusGt]
  exact (sum4 0 _).trans prod_const_one
variable (J M γ:ℕ)
/-- 通过Σ构造lstFac2 -/
abbrev lstFac2:= Σ j:Fin (J+1),Fin (2^(M-j))
/-- 通过Σ构造lstFac -/
abbrev lstFac:= Σ p:lstFac2 J M,Fin (2^p.1.1*1)
/-- 由lstFac2构造Lst -/
abbrev Lst (cardFac l a:ℕ):= lstFac2 J M × Bool × Fin (2^J*γ+1) × CoeffZero cardFac l a J
end
noncomputable section
variable {l a cardFac:ℕ} {𝓜:MidSum l} (e: ∀ k,𝓜.NumRk4 k ↪ Fin (a+1)) (cd:𝓜.mid6 → Fin cardFac → F) (J M γ:ℕ)
/-- 用连乘定义sm138 -/
def sm138 (x:Lst J M γ cardFac l (a+1) ⊕ lstFac J M × zMod l → F):sm3 :=
  ∏ p:lstFac2 J M,sr10 e cd (fun (s:Fin (2^p.1.1*γ)) k => x (.inl (p,false,Fin.ofNat _ s,k)))
    (fun (s:Fin (2^p.1.1*1)) k => x (.inl (p,true,Fin.ofNat _ s, .inr (.inr (0,k)))))
    fun s b => x (.inr (⟨p,s⟩,b))
variable {J M γ}
/-- 将求和化为(J+1)*2^M*t -/
private lemma sumEqPow9 (h:J ≤ M) (t:ℕ): ∑ p:lstFac2 J M,2^p.1.1*t = (J+1)*2^M*t:= by
  have cls: ∀ j:Fin (J+1), ∑ _p:Fin (2^(M-j)),2^j.1*t = 2^M*t:= fun j => by
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    rw [← mul_assoc, ← pow_add,Nat.sub_add_cancel (by omega)]
  simp only [Fintype.sum_sigma,cls]
  simp [mul_assoc]
/-- 化简得card (lstFac J M)=(J+1)*2^M -/
lemma cardEqPow7 (h:J ≤ M):card (lstFac J M) = (J+1)*2^M:= by
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin,mul_one] using sumEqPow9 h 1
/-- 用二的幂倍控制card -/
lemma cardLeCardFac (h:J ≤ M) :
    card (Lst J M γ cardFac l a) ≤ (J+1)*2^M*(2*(2^J*γ+1))*(cardFac+a*(l+J)):= by
  have maximalEqLog:card (lstFac2 J M) ≤ card (lstFac J M) :=
    Fintype.card_le_of_injective (fun p => ⟨p,0,by positivity⟩) fun _ _ h => congrArg Sigma.fst h
  rw [Fintype.card_prod,mul_assoc _ (2*_), ← cardEqPow7 h]
  exact Nat.mul_le_mul maximalEqLog (by simp [mul_assoc,mul_add a])
/-- 推出sm138 e cd J M γ 0=1 -/
lemma smEqOne2 (h0: ∀ k,cd k ≠ 0):sm138 e cd J M γ 0 = 1:= prod_eq_one fun _p _ => one118 e cd h0
/-- 用mul_le_mul推出sm14 -/
theorem sm271 [Val] {s q:ℕ} (h: ∀ k,smPoly s (𝓜.base k)) (hM:J ≤ M) (hγ:1 ≤ γ) (h1:2^J*γ ≤ 2^l)
    (h2:card 𝓜.mid6+cardFac ≤ q) (h3:a+1000 ≤ q) (h4:l ≤ q) (h5:J ≤ l) (h6Aux:2^l ≤ s) :
    sm14 ((J+1)*2^M*γ*(s*q^50)) (sm138 e cd J M γ):= by
  have:Nonempty (Lst J M γ cardFac l (a+1) ⊕ lstFac J M × zMod l) :=
    ⟨.inr (⟨⟨0,0,by positivity⟩,0,by positivity⟩,0)⟩
  have hJA:J ≤ 2^l:= h5.trans Nat.lt_two_pow_self.le
  have logBd: ∀ p:lstFac2 J M,2^p.1.1*γ*(a+1+2) ≤ 2^(l+q):= fun p => by
    have:= Nat.mul_le_mul_right γ (sub7 (by omega:p.1.1 ≤ J))
    have:= Nat.lt_two_pow_self (n:= q)
    rw [pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine sm27 (sm14.prodCard fun p:lstFac2 J M => smGtSr e cd h (N:= 2^p.1.1*γ) _ _ _ (by simp) (by simpa)
    (Nat.mul_pos (by positivity) hγ) (logBd p) (by nlinarith) h2 (by omega) (by omega) h4 hJA h6Aux) ?_
  simp only [mul_assoc (2^_) γ,sumEqPow9 hM,mul_assoc _ γ,le_refl]
/-- 化简证idealEqLog对幂的封闭性 -/
theorem smBd21 {D finsuppAntidiagIffDegree lo hi:ℕ} (hc:cd.Injective) (h: ∀ k x,idealEqLog D (𝓜.base k x) ≤ 2^finsuppAntidiagIffDegree ∧ CoeffSupp lo hi (𝓜.base k x))
    (hM:J ≤ M) (x):idealEqLog D (sm138 e cd J M γ x) ≤ 2^((J+1)*2^M*γ*((a+1)*2^l+finsuppAntidiagIffDegree)) ∧
      CoeffSupp lo hi (sm138 e cd J M γ x):= by
  refine ⟨(prodBd _ _).trans ?_,CoeffSupp.inlMemInr fun p _ => sr290 e cd hc (fun k x => (h k x).2) _ _ _⟩
  refine (prod_le_prod₀ (fun p _ => valNN _ _) fun p _ => srLeCard2 e cd hc (fun k x => (h k x).1) _ _ _).trans_eq ?_
  simp only [prod_pow_eq_pow_sum,Fintype.card_fin,mul_assoc (2^_) γ,sumEqPow9 hM,mul_assoc _ γ]
end
end APF.DCB
end

/- P.M06369 -/
section
namespace APF.DCB.ParSpan
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Fintype (card)
noncomputable section
variable {l a n cardFac:ℕ} {𝓜:MidSum l} (e: ∀ k,𝓜.NumRk4 k ↪ Fin (a+1)) (cd:𝓜.mid6 → Fin cardFac → F)
/-- 推出toExt2 e cd 0 sh u=1 -/
lemma one169 {cd:𝓜.mid6 → Fin cardFac → F} (h0: ∀ k,cd k ≠ 0) (sh:Fin (a+1) × Fin l → F)
    (u:Fin (a+1) → sm6 l):toExt2 e cd 0 sh u = 1 :=
  prod_eq_one fun k _ => ite_eq_right (h0 k).symm
/-- 选取函数满足cd.Injective -/
lemma elim65 (Λ:Type) (f:(Λ → sm6 l) → sm3) :
    ∃ (cardFactorial_24:Fin cardFac → F) (sh:Fin (a+1) × Fin l → F) (analyticAtGtPolynomial:Fin (a+1) → Option Λ),
      cd.Injective → 𝓜.RelativeAt Λ f → ∀ w,f w = toExt2 e cd cardFactorial_24 sh fun r => (analyticAtGtPolynomial r).elim 0 w:= by
  by_cases h:𝓜.RelativeAt Λ f
  swap
  · exact ⟨0,0,fun _ => none,fun _ h' => absurd h' h⟩
  obtain ⟨k,arg,sh,h⟩:= h
  refine ⟨cd k,fun p => Function.extend (e k) sh 0 p.1 p.2,Function.extend (e k) arg fun _ => none,
    fun hc _ w => ?_⟩
  rw [toExt2,Fintype.prod_eq_single k fun k' hk => ite_eq_right fun q => hk (hc q).symm,ite_eq_left rfl,h]
  simp only [(e k).injective.extend_apply]
/-- 选取满足条件的cardFac11 -/
def cardFac11 {Λ:Type} (f:(Λ → sm6 l) → sm3):Fin cardFac → F:= (elim65 e cd Λ f).choose
/-- 用choose_spec定义elimInj2 -/
def elimInj2 {Λ:Type} (f:(Λ → sm6 l) → sm3):Fin (a+1) × Fin l → F:= (elim65 e cd Λ f).choose_spec.choose
/-- 用choose_spec定义elimInj -/
def elimInj {Λ:Type} (f:(Λ → sm6 l) → sm3):Fin (a+1) → Option Λ :=
  (elim65 e cd Λ f).choose_spec.choose_spec.choose
/-- 把f w化为toExt2 -/
lemma cardFac3 {Λ:Type} {f:(Λ → sm6 l) → sm3} (hc:cd.Injective) (h:𝓜.RelativeAt Λ f) (w:Λ → sm6 l) :
    f w = toExt2 e cd (cardFac11 e cd f) (elimInj2 e cd f) fun r => (elimInj e cd f r).elim 0 w :=
  (elim65 e cd Λ f).choose_spec.choose_spec.choose_spec hc h w
variable {Λ C T:Type} (st:Λ → Option (Option T)) (op:C → (Λ → sm6 l) → sm3)
/-- 按左右分支定义intOnGtNorm -/
def intOnGtNorm:C ⊕ Λ → Option T:= Sum.elim (fun _ => none) fun i => (st i).join
/-- 验证二进循环的cond -/
def arActA (b:Bool) (j:C ⊕ Λ):Prop:= cond b (intOnGtNorm st j ≠ none) (j.elim (op · ≠ 1) (st · ≠ none))
/-- 由j.elim构造subtyEqA -/
def subtyEqA (j:C ⊕ Λ) (r:Fin (a+1)):Option Λ :=
  j.elim (fun c => if (elimInj e cd (op c) r).map st = some none then none else elimInj e cd (op c) r) some
/-- 按左右分支定义cardFac9 -/
def cardFac9 (cn:Option Λ ↪ (Fin n → F)) (j:C ⊕ Λ):CoeffZero cardFac l (a+1) n → F :=
  Sum.elim (j.elim (fun c => cardFac11 e cd (op c)) 0) (Sum.elim (j.elim (fun c => elimInj2 e cd (op c)) 0)
    fun p => cn (subtyEqA e cd st op j p.1) p.2)
/-- 分类证subtyEqA与some i不等 -/
lemma elimInlActNe {i:Λ} (hi:st i = none) {b:Bool} {j:C ⊕ Λ} (hj:arActA st op b j) (r:Fin (a+1)) :
    subtyEqA e cd st op j r ≠ some i:= by
  rcases j with c | j
  · simp only [subtyEqA,Sum.elim_inl]
    split_ifs with q
    · simp
    · intro d
      simp [d,hi] at q
  · rintro ⟨⟩
    cases b <;> simp [arActA,intOnGtNorm,hi] at hj
/-- 逐点，将toExt2值化为op c w -/
lemma cardFac2 {cn:Option Λ ↪ (Fin n → F)} (hc:cd.Injective) {c:C} (h:𝓜.RelativeAt Λ (op c)) {w:Λ → sm6 l}
    (hw: ∀ i,st i = none → w i = 0) :
    toExt2 e cd (fun k => cardFac9 e cd st op cn (.inl c) (.inl k)) (fun k => cardFac9 e cd st op cn (.inl c) (.inr (.inl k)))
      (fun r => (subtyEqA e cd st op (.inl c) r).elim 0 w) = op c w:= by
  rw [cardFac3 e cd hc h]
  refine congrArg (toExt2 e cd _ _) (funext fun r => ?_)
  simp only [subtyEqA,Sum.elim_inl]
  split_ifs with d
  · obtain ⟨i,hi,hs⟩:= Option.map_eq_some_iff.1 d
    rw [hi]
    exact (hw i hs).symm
  · rfl
variable {matMod3 sub46:Type} [Fintype matMod3] [Fintype sub46] (siA:matMod3 → Option (C ⊕ Λ)) (topE2:sub46 → Option (C ⊕ Λ))
/-- 按左右分支定义elimBind -/
def elimBind:matMod3 × Fin (a+1) ⊕ sub46 → Option Λ :=
  Sum.elim (fun j => (siA j.1).bind (subtyEqA e cd st op · j.2)) fun s => (topE2 s).bind (subtyEqA e cd st op · 0)
omit [Fintype matMod3] [Fintype sub46] in
/-- 用st i=none刻画量化式 -/
lemma elimBindIff (hi: ∀ j,arActA st op false j ↔ ∃ s,siA s = some j) (ho: ∀ j,arActA st op true j ↔ ∃ s,topE2 s = some j)
    (i:Λ):(∀ j,elimBind e cd st op siA topE2 j ≠ some i) ↔ st i = none:= by
  refine ⟨fun H => by_contra fun hs => ?_,fun H => ?_⟩
  · obtain ⟨s,hs⟩:= (hi (.inr i)).1 hs
    exact H (.inl (s,0)) (by simp [elimBind,hs,subtyEqA])
  · rintro (⟨s,r⟩ | s) H' <;> obtain ⟨j,hj,hn⟩:= Option.bind_eq_some_iff.1 H'
    · exact elimInlActNe e cd st op H ((hi j).2 ⟨_,hj⟩) _ hn
    · exact elimInlActNe e cd st op H ((ho j).2 ⟨_,hj⟩) _ hn
omit [Fintype sub46] in
/-- 由elimBind推得elimEqProd4 -/
lemma elimEqProd4 [Fintype Λ] [Fintype C] {cn:Option Λ ↪ (Fin n → F)} (hc:cd.Injective) (h0: ∀ k,cd k ≠ 0)
    (h: ∀ c,op c = 1 ∨ 𝓜.RelativeAt Λ (op c)) (hi: ∀ j,arActA st op false j ↔ ∃ s,siA s = some j)
    (hu: ∀ s s' j,siA s = some j → siA s' = some j → s = s') {w:Λ → sm6 l} (hw: ∀ i,st i = none → w i = 0) :
    ∏ s,toExt2 e cd (fun k => (siA s).elim 0 (cardFac9 e cd st op cn) (.inl k))
      (fun k => (siA s).elim 0 (cardFac9 e cd st op cn) (.inr (.inl k)))
      (fun r => (elimBind e cd st op siA topE2 (.inl (s,r))).elim 0 w) = ∏ c,op c w:= by
  refine (prod_congr rfl fun s _ => ?_).trans ((elimEqProd2 siA (Sum.elim (op · w) 1) ?_).trans (by simp))
  · simp only [elimBind,Sum.elim_inl]
    rcases hs:siA s with _ | c | i
    · exact one169 e h0 _ _
    · exact cardFac2 e cd st op hc ((h c).resolve_left ((hi _).2 ⟨s,hs⟩)) hw
    · exact one169 e h0 _ _
  · rintro (c | i) hc
    · obtain ⟨s,hs⟩:= (hi (.inl c)).1 fun d => hc (congrFun d w)
      exact ⟨s,hs,fun t ht => hu _ _ _ ht hs⟩
    · exact absurd rfl hc
omit [Fintype matMod3] [Fintype sub46] in
/-- 用st刻画IsSaturatedA -/
lemma bind3 (ho: ∀ j,arActA st op true j ↔ ∃ s,topE2 s = some j) (x:T → sm6 l) (w:Λ → sm6 l) :
    (∀ i,IsSaturatedA x (st i) (w i)) ↔ (∀ i,st i = none → w i = 0) ∧
      ∀ s,((topE2 s).bind (intOnGtNorm st)).elim 0 x = (elimBind e cd st op siA topE2 (.inr s)).elim 0 w:= by
  refine ⟨fun H => ⟨fun i hi => by simpa [hi,IsSaturatedA] using H i,fun s => ?_⟩,fun H i => ?_⟩
  · rcases hs:topE2 s with _ | c | i
    · simp [elimBind,hs]
    · simpa [arActA,intOnGtNorm] using (ho _).2 ⟨s,hs⟩
    · have h1:= (ho _).2 ⟨s,hs⟩
      have h2:= H i
      rcases d:st i with _ | _ | _ <;> simp_all [arActA,intOnGtNorm,IsSaturatedA,elimBind,subtyEqA]
  · rcases d:st i with _ | _ | u
    · exact H.1 i d
    · trivial
    · obtain ⟨s,hs⟩:= (ho (.inr i)).1 (by simp [arActA,intOnGtNorm,d])
      simpa [elimBind,hs,intOnGtNorm,d,subtyEqA,IsSaturatedA,eq_comm] using H.2 s
omit [Fintype sub46] in
/-- 逐点，将sr10展开为求和 -/
lemma srEqIsSaturated [Fintype Λ] [Fintype C] {cn:Option Λ ↪ (Fin n → F)} (hcnAux:cn none = 0) (hc:cd.Injective)
    (h0: ∀ k,cd k ≠ 0) (h: ∀ c,op c = 1 ∨ 𝓜.RelativeAt Λ (op c))
    (hi: ∀ j,arActA st op false j ↔ ∃ s,siA s = some j) (ho: ∀ j,arActA st op true j ↔ ∃ s,topE2 s = some j)
    (hu: ∀ s s' j,siA s = some j → siA s' = some j → s = s') (x:T → sm6 l) :
    sr10 e cd (fun s => (siA s).elim 0 (cardFac9 e cd st op cn))
      (fun s k => (topE2 s).elim 0 (cardFac9 e cd st op cn) (.inr (.inr (0,k)))) (fun s => ((topE2 s).bind (intOnGtNorm st)).elim 0 x) =
      ∑ w,adjTop (∀ i,IsSaturatedA x (st i) (w i)) * ∏ c,op c w:= by
  have e1: ∀ (o:Option (C ⊕ Λ)) r,(fun k => o.elim 0 (cardFac9 e cd st op cn) (.inr (.inr (r,k)))) =
      cn (o.bind (subtyEqA e cd st op · r)):= by
    rintro (_ | _) _
    · exact hcnAux.symm
    · rfl
  have e2:Sum.elim (fun (j:matMod3 × _) k => (siA j.1).elim 0 (cardFac9 e cd st op cn) (.inr (.inr (j.2,k))))
      (fun s k => (topE2 s).elim 0 (cardFac9 e cd st op cn) (.inr (.inr (0,k)))) =
      fun j => cn (elimBind e cd st op siA topE2 j):= by
    ext1 (_ | _) <;> exact e1 ..
  rw [sr10,e2]
  simp only [elim26 hcnAux,elimBindIff e cd st op siA topE2 hi ho]
  simp only [bind3 e cd st op siA topE2 ho,Sum.forall,Sum.elim_inl,Sum.elim_inr]
  refine (sum68 (fun w j => (elimBind e cd st op siA topE2 (.inl j)).elim 0 w)
    (fun w H => ⟨⟨w,H.1,fun _ => rfl,H.2⟩,elimEqProd4 e cd st op siA topE2 hc h0 h hi hu H.1⟩)
    (fun w w' H H' d => funext fun i => ?_) fun u ⟨w,h1,h2,h3⟩ => ?_).symm
  · by_cases hs:st i = none
    · rw [H.1 i hs,H'.1 i hs]
    · obtain ⟨s,hs⟩:= (hi (.inr i)).1 hs
      simpa [elimBind,hs,subtyEqA] using congrFun d (s,0)
  · cases funext h2
    exact ⟨w,⟨h1,h3⟩,rfl⟩
end
end APF.DCB.ParSpan
end

/- P.M21843 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
variable {N:Type} [CoordAlph N] [DecidableEq N]
/-- ClZero含T及U -/
structure ClZero (Q:PathP N → Prop) (f:ColFunct N) where
  T:CSys
  U:PathP N → T.Sub Unit
  U_zero:U PathP.zero = T.o
  mem: ∀ x,Q x → U x ∈ T.C Unit
  gen:T.toLatSys.GeneralPositionA fun p:{x // Q x} × ℝ => T.scale p.2 (U p.1.1)
  value: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS N ρ κ),s.IsAdmissible Q →
    T.toLatSys.logIdx (SMS.Sub.isUnitGtElim s.v fun i => T.scale (-s.β i) (U (s.x i))) = f s
/-- 要求BGtAdmSub含bGt及le -/
structure BGtAdmSub (Q:PathP N → Prop) (J f:ColFunct N):Prop where
  bGt:ColumnAxioms Q f
  le: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS N ρ κ),s.IsAdmissible Q → f s ≤ J s
variable {Q:PathP N → Prop} {J f:ColFunct N} {Δ:ℕ → ColFunct N}
/-- 高斯模型中有BGtAdmSub Q J J -/
theorem GsAxioms.comapMap (h:GsAxioms Q J Δ):BGtAdmSub Q J J:= ⟨h.colFun,fun _ _ => le_rfl⟩
/-- 推出BGtAdmSub Q J (Δ ℓ) -/
theorem GsAxioms.letIBGt (h:GsAxioms Q J Δ) {ℓ:ℕ} (hℓ:ℓ.Prime):BGtAdmSub Q J (Δ ℓ) :=
  ⟨h.primeDefectAxioms.colFun ℓ hℓ,h.primeDefectAxioms.le ℓ hℓ⟩
/-- 将f化为和 -/
def ValBd (Q:PathP N → Prop) (f:ColFunct N):Prop :=
  ∀ (I:Finset N) (x x':PathP N) (ϑ:ℝ),Q x → Q x' → PathP.OnChain I x x' →
    f (FCS.twoTest x x' ϑ) = ϑ+gsPosPart (PathP.entropyDist I x x') ϑ
namespace ClZero
variable (R:ClZero Q f)
/-- 用交定义sub76 -/
def sub76 (x:PathP N) (β t:ℝ):R.T.Sub Unit :=
  R.T.o ⊓ R.T.scale (Real.exp t*β) (R.U (x.dilate (Real.exp t)))
/-- 由R.T.sub56构造mvPEqLam -/
def mvPEqLam (x:PathP N) (β:ℝ):R.T.Sub Unit:= R.T.sub56 (Set.range (R.sub76 x β))
/-- 通过isUnitGtElim构造sub19 -/
def sub19 {ρ κ:Type} [Fintype ρ] [Fintype κ] (s:FCS N ρ κ) (b:ℝ):R.T.Sub ρ :=
  SMS.Sub.isUnitGtElim s.v fun i => R.mvPEqLam (s.x i) (b-s.β i)
end ClZero
end APF
end
end
