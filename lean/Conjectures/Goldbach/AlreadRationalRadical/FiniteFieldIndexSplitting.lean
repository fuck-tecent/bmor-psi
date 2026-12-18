import Conjectures.Goldbach.AlreadRationalRadical.BooleanAdditionMaps
import Conjectures.Goldbach.AlreadRationalRadical.IntegratedColumnModels

/-! 将有限域变量按不交指标集拆分，并利用等式条件消去配对坐标。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType75 {T:Sort*} (_:T) := T

/- P.M58773 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable {ι κ κ':Type} {T:ℕ}
/-- AddBoxD含epA及cm -/
structure AddBoxD where
  epA:ℕ
  cm:ℕ
  s:ℕ
  α:ℕ
  S:ℕ
/-- 赋予AddBoxD加法 -/
instance:Add AddBoxD := ⟨fun p q => ⟨p.epA+q.epA, p.cm+q.cm, p.s+q.s, p.α+q.α, p.S+q.S⟩⟩
/-- 验证二进循环的p.epA -/
def AddBoxD.Le (p q:AddBoxD):Prop := p.epA ≤ q.epA ∧ p.cm ≤ q.cm ∧ p.s ≤ q.s ∧ p.α ≤ q.α ∧ p.S ≤ q.S
/-- 按左右分支定义algIndepAlg -/
def algIndepAlg {S:Type} (z:zMod T → ι → F) (a b:zMod T → S → F):zMod T → ι ⊕ Bool × S → F :=
  fun g => Sum.elim (z g) fun p => cond p.1 (b g p.2) (a g p.2)
/-- 要求存在S满足有界条件 -/
def Box [Val] (frameA:Frame) (h i:ℕ) (p:AddBoxD) [Fintype ι] (f:(zMod T → ι → F) → sm3):Prop :=
  ∃ (S:Type) (_:Fintype S) (B:(zMod T → ι ⊕ Bool × S → F) → sm3), card S ≤ p.S ∧ ArgH p.s p.α B ∧
    (∀ x, idealEqLog frameA.D (B x) ≤ 2^(p.cm*2^T) ∧ CoeffSupp 0 (i+p.epA) (B x)) ∧
    ∀ c, c+p.cm*2^T+frameA.s ≤ h →
      SmSpan3 frameA h i p.epA c (fun z (a b:zMod T → S → F) => f z*adjTop (a = b)) fun z a b => B (algIndepAlg z a b)
/-- 要求存在A满足有界条件 -/
def SmCard4 (s α a:ℕ) (f:(zMod T → ι → F) → sm3) (g:(zMod T → κ → F) → sm3):Prop :=
  ∃ (A:Type) (_:Fintype A) (L:(zMod T → ι ⊕ A → F) → sm3) (r:(ι ⊕ A → F) → κ → F), card A ≤ a ∧
    @ArgH Val.aevalEqZero_2.{0} _ _ s α L ∧ (∀ x, SignExacts (L x)) ∧ (∀ k, CompH (r · k)) ∧
    ∀ x, f x = ∑ u:zMod T → A → F, L (fun g => Sum.elim (x g) (u g))*g fun h => r (Sum.elim (x h) (u h))
/-- 用二重积定义sm87 -/
def sm87 {Q J smEnd Kv:Type} [Fintype Q] (x:zMod T → Q × J × ((Bool ⊕ smEnd) ⊕ Kv) → F):sm3 :=
  ∏ g, ∏ q, PrA fun p => x g (q, p)
/-- 用二重积定义sm148 -/
def sm148 {Q J smEnd Kv:Type} [Fintype Q] (x:zMod T → Q × J × (smEnd ⊕ Kv) → F):sm3 :=
  ∏ g, ∏ q, DeductionA fun p => x g (q, p)
/-- 由PrA构造sm93 -/
def sm93 {J smEnd Kv:Type} (x:zMod T → J × ((Bool ⊕ smEnd) ⊕ Kv) → F):sm3 :=
  PrA (J := zMod T × J) fun p => x p.1.1 (p.1.2, p.2)
/-- 用积定义both -/
def both (f:(zMod T → ι → F) → sm3) (g:(zMod T → κ → F) → sm3) (x:zMod T → ι ⊕ κ → F):sm3 :=
  f (fun h i => x h (.inl i))*g fun h i => x h (.inr i)
section
variable [V:Val] (frameA:Frame) (T h i:ℕ) (p:AddBoxD)
/-- 验证二进循环的Box -/
def HFH (W N τ v:ℕ):Prop := ∀ (Q J smEnd Kv:Type) [Fintype Q] [Fintype J] [Fintype smEnd] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card smEnd ≤ τ → card Kv ≤ v → Box frameA h i p (sm87 (T := T) (Q := Q) (J := J) (smEnd := smEnd) (Kv := Kv))
/-- 验证二进循环的Box -/
def CardBox (W N b:ℕ):Prop := ∀ (Q J smEnd Kv:Type) [Fintype Q] [Fintype J] [Fintype smEnd] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card smEnd+card Kv ≤ b → Box frameA h i p (sm148 (T := T) (Q := Q) (J := J) (smEnd := smEnd) (Kv := Kv))
/-- 验证二进循环的Box -/
def XB (N τ v:ℕ):Prop := ∀ (J smEnd Kv:Type) [Fintype J] [Fintype smEnd] [Fintype Kv],
  card J ≤ N → card smEnd ≤ τ → card Kv ≤ v → Box frameA h i p (sm93 (T := T) (J := J) (smEnd := smEnd) (Kv := Kv))
end
/-- 验证积满足frameA.Flat -/
def FrameFlat (V:Val) (frameA:Frame) (x C T h i₀ i₁ v₀ K n:ℕ):Prop :=
  frameA.Flat i₀ i₁ h ∧ frameA.Δ ≤ v₀*2^T ∧ 10^8 ≤ T ∧ 0 < n ∧ n ≤ T ∧ 0 < K ∧ ∃ C₀ C₀' β φ, Val2.{0} (x+1) K C₀ C₀' β n φ ∧
    (∀ j, i₀ ≤ j → j < i₁ → V.SrcIffTgt j φ) ∧ 256*C*h ≤ C₀*v₀*2^T ∧ 512*C^2 ≤ C₀ ∧
    256*C^2*(x+2)*(C₀+β) ≤ C₀' ∧ (C₀+C₀'+β)*n ≤ frameA.D
section
variable {s s' α α' a a':ℕ} {f:(zMod T → ι → F) → sm3} {g:(zMod T → κ → F) → sm3} {k:(zMod T → κ' → F) → sm3}
/-- 由单调性得SmCard4 s' α' a' f g -/
lemma SmCard4.mono (H:SmCard4 s α a f g) (h1:s ≤ s') (h2:α ≤ α') (h3:a ≤ a'):SmCard4 s' α' a' f g :=
  let ⟨A, _, L, r, hA, hL, H⟩ := H
  ⟨A, _, L, r, hA.trans h3, @StarCastGtH.mono Val.aevalEqZero_2.{0} _ _ _ _ _ _ _ _ _ hL h1 h2 fun _ _ => rfl, H⟩
/-- 用外延性传递SmCard4条件 -/
lemma SmCard4.trans (H:SmCard4 s α a f g) (H':SmCard4 s' α' a' g k):SmCard4 (s+s') (α+α') (a+a') f k := by
  let := Val.aevalEqZero_2.{0}
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  let ρ:ι ⊕ A → ι ⊕ (A ⊕ A') := Sum.map id .inl
  let φ (x:ι ⊕ (A ⊕ A') → F):κ ⊕ A' → F := Sum.elim (r (x ∘ ρ)) fun j => x (.inr (.inr j))
  have hφ: ∀ j, CompH (φ · j) := by
    rintro (j | j)
    exacts [(hr j).suppAlg ρ, .exHt _]
  have hElim5 (x:ι → F) (u:A → F) (u':A' → F):Sum.elim x (Sum.elim u u') ∘ ρ = Sum.elim x u := by
    ext (j | j) <;> rfl
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => x g ∘ ρ)*L' fun g => φ (x g), fun x => r' (φ x),
    by rw [Fintype.card_sum]; omega, (hL.suppAlg ρ).mul (hL'.comp φ hφ), fun x => (hs _).mul (hs' _),
    fun j => valGt_2 (hr' j) hφ, fun x => ?_⟩
  simp only [e, e', elimGt4, mul_sum, mul_assoc, φ, hElim5, Sum.elim_inr]
/-- 构造SmCard4所需见证 -/
lemma SmCard4.comp (r:(ι → F) → κ → F) (hr: ∀ j, CompH (r · j)):SmCard4 0 0 0 (fun x => g fun h => r (x h)) g := by
  let := Val.aevalEqZero_2.{0}
  refine ⟨Empty, inferInstance, fun _ => 1, fun x => r fun j => x (.inl j), by simp,
    (StarCastGtH.detLog oneGt).mono le_rfl le_rfl fun _ _ => prod_const_one, fun _ => .ackMem, fun j => (hr j).suppAlg _, fun x => ?_⟩
  simp
variable [V:Val] [Fintype ι] [Fintype κ] {frameA:Frame} {h i i₁:ℕ} {p q:AddBoxD}
/-- 由单调性得Box frameA h i q f -/
private lemma Box.boxFrame2 (H:Box frameA h i p f) (e:p.Le q) (he:q.epA = p.epA):Box frameA h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, e3A, e4⟩ := e
  have := Nat.mul_le_mul_right (2^T) e1
  rw [Box, he]
  exact ⟨S, _, B, hS.trans e4, hB.mono e2 e3A fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (pow_le_pow_right₀ one_le_two this), (hn x).2⟩, fun c hc => hR c (by omega)⟩
/-- 由单调性得Box frameA h i q f -/
lemma Box.mono (H:Box frameA h i p f) (e:p.Le q) (hF:frameA.Flat i (i+q.epA) h):Box frameA h i q f := by
  refine Box.boxFrame2 (p := { p with epA := q.epA }) ?_ ⟨le_rfl, e.2⟩ rfl
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le e.1
  refine ⟨S, _, B, hS, hB, fun x => ⟨(hn x).1, (hn x).2.mono le_rfl (by simp only; omega)⟩, fun c hc => ?_⟩
  simp only [hk]
  exact (hR c hc).trans (.sumSmallGt (hF.midFldGt (by omega) (by omega) (by omega)) fun _ _ _ => (hn _).2)
/-- 逐点得Box frameA h i p f' -/
lemma Box.congr {f'} (H:Box frameA h i p f) (e: ∀ x, f' x = f x):Box frameA h i p f' := by rwa [funext e]
/-- 构造Box所需见证 -/
lemma Box.srMap (H: @ArgH Val.aevalEqZero_2.{0} _ _ s α f) (hf: ∀ x, SignExacts (f x)):Box frameA h i ⟨0, 0, s, α, 0⟩ f :=
  ⟨Empty, inferInstance, fun x => f fun g j => x g (.inl j), by simp, (StarCastGtH.liftVal H).suppAlg _,
    fun x => ⟨by simpa using (hf _).filterLeB, (hf _).epA⟩, fun c _ =>
      (SmSpan3.reflA _).congr (fun _ _ _ => rfl) fun z a b => by simp [algIndepAlg, Subsingleton.elim a b]⟩
section
variable {S S':Type}
/-- 用映射定义inl37 -/
private def inl37:ι ⊕ Bool × S → ι ⊕ Bool × (S ⊕ S') := Sum.map id (Prod.map id .inl)
omit V in
omit [Fintype ι] in
/-- 将复合写作algIndepAlg值 -/
private lemma inl74 (z:zMod T → ι → F) (a b:zMod T → S ⊕ S' → F) (g:zMod T) :
    algIndepAlg z a b g ∘ inl37 = algIndepAlg z (toFunInl2 _ S S' a).1 (toFunInl2 _ S S' b).1 g := by
  ext (j | ⟨_ | _, s⟩) <;> rfl
omit V in
omit [Fintype ι] [Fintype κ] in
/-- 把Sum.elim化为algIndepAlg -/
private lemma elim78 (w:zMod T → κ → F) (z:zMod T → ι → F) (a b:zMod T → S ⊕ S' → F) :
    (fun g => Sum.elim (w g) fun p:Bool × S' => algIndepAlg z a b g (.inr (p.1, .inr p.2))) =
      algIndepAlg w (toFunInl2 _ S S' a).2 (toFunInl2 _ S S' b).2 := by
  ext g (j | ⟨_ | _, s⟩) <;> rfl
end
/-- 用外延性传递Box条件 -/
lemma Box.primesLeX {S A:Type} [Fintype S] [Fintype A] {e m:ℕ} (L:(zMod T → (ι ⊕ Bool × S) ⊕ A → F) → sm3)
    (r:((ι ⊕ Bool × S) ⊕ A → F) → κ → F) (hr: ∀ j, CompH (r · j)) (hL:ArgH s α L)
    (hn: ∀ x, idealEqLog frameA.D (L x) ≤ 2^(m*2^T) ∧ CoeffSupp 0 (i+e) (L x))
    (H: ∀ c, c+m*2^T+frameA.s ≤ h → SmSpan3 frameA h i e c (fun z (a b:zMod T → S → F) => f z*adjTop (a = b))
      fun z a b => ∑ u:zMod T → A → F, L (fun g => Sum.elim (algIndepAlg z a b g) (u g)) *
        g fun h => r (Sum.elim (algIndepAlg z a b h) (u h))) (H':Box frameA h (i+e) p g) :
    Box frameA h i (⟨e, m+card A, s+card A, α, card S⟩+p) f := by
  obtain ⟨S', _, B, hS, hB, hNatLeN3, hR⟩ := H'
  let ρ:(ι ⊕ Bool × S) ⊕ A → (ι ⊕ Bool × (S ⊕ S')) ⊕ A := Sum.map inl37 id
  let φ (x:(ι ⊕ Bool × (S ⊕ S')) ⊕ A → F):κ ⊕ Bool × S' → F :=
    Sum.elim (r (x ∘ ρ)) fun p => x (.inl (.inr (p.1, .inr p.2)))
  have hφ: ∀ j, CompH (φ · j) := by
    rintro (j | j)
    exacts [(hr j).suppAlg ρ, .exHt _]
  have hElim5 (x:ι ⊕ Bool × (S ⊕ S') → F) (u:A → F):Sum.elim x u ∘ ρ = Sum.elim (x ∘ inl37) u := by
    ext (j | j) <;> rfl
  refine ⟨S ⊕ S', inferInstance, fun x => ∑ u:zMod T → A → F,
    L (fun g => Sum.elim (x g) (u g) ∘ ρ)*B fun g => φ (Sum.elim (x g) (u g)), ?_, ?_, fun x => ⟨?_, ?_⟩,
    fun c hc => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add_left hS _
  · refine ((hL.suppAlg ρ).mul (hB.comp φ hφ)).mprA.mono (le_of_eq ?_) le_rfl fun _ _ => rfl
    change _ = s+card A+p.s
    omega
  · refine (sumBd2 _ _).trans ((sumLeCard8 (m := m+p.cm) fun u => ?_).trans (le_of_eq ?_))
    · rw [add_mul]
      exact mulLePow9 (hn _).1 (hNatLeN3 _).1
    · rw [add_right_comm]
      rfl
  · change CoeffSupp 0 (i+(e+p.epA)) _
    rw [← add_assoc]
    exact CoeffSupp.mprA fun u _ => ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (hNatLeN3 _).2
  change c+(m+card A+p.cm)*2^T+frameA.s ≤ h at hc
  rw [add_mul] at hc
  have first := ((H c (by rw [add_mul] at hc; omega)).mvPId6 (zMod T → S' → F)).frameGt (toFunInl2 _ S S')
  have second := ((hR (c+(m+card A)*2^T) (by omega)).comapMap
    (fun z (a b:zMod T → S → F) (u:zMod T → A → F) => L fun g => Sum.elim (algIndepAlg z a b g) (u g))
    (fun z a b u g => r (Sum.elim (algIndepAlg z a b g) (u g))) (fun _ _ _ _ => (hn _).2)
    fun _ _ _ => sumLeCard8 fun _ => (hn _).1).frameGt (toFunInl2 _ S S')
  refine (first.trans (second.congr (fun z a b => ?_) fun _ _ _ => rfl)).congr (fun z a b => ?_) fun z a b => ?_
  · simp only [sum_mul, mul_assoc]
  · rw [sm58, mul_assoc]
  · simp only [φ, hElim5, inl74, Sum.elim_inl, elim78]
/-- 用外延性传递Box条件 -/
lemma Box.use (H:SmCard4 s α a f g) (H':Box frameA h i p g):Box frameA h i (p+⟨0, a, s+a, α, 0⟩) f := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  let ρ:ι ⊕ A → (ι ⊕ Bool × Empty) ⊕ A := Sum.map .inl id
  have hElim5 (z:zMod T → ι → F) (a b:zMod T → Empty → F) (g:zMod T) (u:A → F) :
      Sum.elim (algIndepAlg z a b g) u ∘ ρ = Sum.elim (z g) u := by
    ext (j | j) <;> rfl
  refine (Box.primesLeX (e := 0) (m := 0) (fun x => L fun g => x g ∘ ρ) (fun x => r (x ∘ ρ))
    (fun j => (hr j).suppAlg ρ) ((StarCastGtH.liftVal hL).suppAlg ρ)
    (fun x => ⟨by simpa using (hs _).filterLeB, (hs _).epA⟩)
    (fun c _ => (SmSpan3.reflA _).congr (fun _ _ _ => rfl) fun z a b => ?_) H').boxFrame2 ?_ (add_comm _ _)
  · simp only [hElim5, e z, Subsingleton.elim a b, one4, mul_one]
  · change 0+p.epA ≤ p.epA+0 ∧ 0+card A+p.cm ≤ p.cm+a ∧ s+card A+p.s ≤ p.s+(s+a) ∧
      α+p.α ≤ p.α+α ∧ card Empty+p.S ≤ p.S+0
    rw [Fintype.card_empty]
    omega
/-- 推出Box frameA h i (p+q) (both f g) -/
lemma Box.both (H:Box frameA h i p f) (H':Box frameA h (i+p.epA) q g) (_hf: ∀ x, SignExacts (f x)) (hg: ∀ x, SignExacts (g x))
    (_hF:frameA.Flat i (i+(p.epA+q.epA)) h):Box frameA h i (p+q) (both f g) := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  let ρ:ι ⊕ Bool × S → ((ι ⊕ κ) ⊕ Bool × S) ⊕ Empty := fun j => .inl (j.map .inl id)
  have hElim5 (z:zMod T → ι ⊕ κ → F) (a b:zMod T → S → F) (u:zMod T → Empty → F) :
      (fun g j => Sum.elim (algIndepAlg z a b g) (u g) (ρ j)) = algIndepAlg (fun g j => z g (.inl j)) a b := by
    ext g (j | j) <;> rfl
  refine (Box.primesLeX (A := Empty) (fun x => B fun g j => x g (ρ j)) (fun x j => x (.inl (.inl (.inr j))))
    (fun j => .exHt _) (hB.suppAlg ρ) (fun x => hn _) (fun c hc => ((hR c hc).iccBd (fun z g j => z g (.inl j))
      fun z => hg fun g j => z g (.inr j)).congr (fun z a b => ?_) fun z a b => ?_) H').boxFrame2 ?_ rfl
  · exact mul_right_comm _ _ _
  · simp only [hElim5, Fintype.sum_unique]
    rfl
  · change p.epA+q.epA ≤ p.epA+q.epA ∧ p.cm+card Empty+q.cm ≤ p.cm+q.cm ∧
      p.s+card Empty+q.s ≤ p.s+q.s ∧ p.α+q.α ≤ p.α+q.α ∧ card S+q.S ≤ p.S+q.S
    rw [Fintype.card_empty]
    omega
/-- 选取函数B满足ArgH -/
lemma Box.mvPId6 (H:Box frameA h i p f) (S:Type) [Fintype S] (hS:p.S ≤ card S) :
    ∃ B:(zMod T → ι ⊕ Bool × S → F) → sm3, ArgH (p.s+card S) p.α B ∧
    (∀ x, idealEqLog frameA.D (B x) ≤ 2^(p.cm*2^T) ∧ CoeffSupp 0 (i+p.epA) (B x)) ∧
    ∀ c, c+p.cm*2^T+frameA.s ≤ h →
      SmSpan3 frameA h i p.epA c (fun z (a b:zMod T → S → F) => f z*adjTop (a = b)) fun z a b => B (algIndepAlg z a b) := by
  obtain ⟨S₀, _, B, hCard4, hB, hn, hR⟩ := H
  obtain ⟨emb⟩:Nonempty (S₀ ↪ S) := Function.Embedding.nonempty_of_card_le (hCard4.trans hS)
  let R := {s // s ∉ Set.range emb}
  let e:S₀ ⊕ R ≃ S := (Equiv.sumCongr emb.toEquivRange (.refl R)).trans (.sumCompl _)
  let ρ:ι ⊕ Bool × S₀ → ι ⊕ Bool × S := Sum.map id (Prod.map id fun s => e (.inl s))
  let E:(zMod T → S → F) ≃ (zMod T → S₀ → F) × (zMod T → R → F) :=
    (Equiv.piCongrRight fun _ => e.symm.arrowCongr (.refl F)).trans (toFunInl2 _ S₀ R)
  have hElim5 (z:zMod T → ι → F) (a b:zMod T → S → F) :
      (fun g j => algIndepAlg z a b g (ρ j)) = algIndepAlg z (E a).1 (E b).1 := by
    ext g (j | ⟨_ | _, s⟩) <;> rfl
  refine ⟨fun x => B (fun g j => x g (ρ j))*adjTop ((fun g (s:R) => x g (.inr (false, e (.inr s)))) =
    fun g s => x g (.inr (true, e (.inr s)))), ?_, fun x => ⟨?_, (hn _).2.mul (SignExacts.adjTop _).epA⟩, fun c hc => ?_⟩
  · exact ((hB.suppAlg ρ).mul (card62 _ _)).mono (Nat.add_le_add_left (Fintype.card_subtype_le _) _) le_rfl
      fun _ _ => rfl
  · exact mulLePow9 (m := 0) (hn _).1 (by simpa using oneBd3 _)
  · refine (((hR c hc).mvPId6 (zMod T → R → F)).frameGt E).congr (fun z a b => ?_) fun z a b => ?_
    · rw [mul_assoc, mul11, ← Prod.ext_iff, E.apply_eq_iff_eq]
    · simp only [hElim5]
      rfl
end
end
end APF.DCB
end

/- P.M22786 -/
section
namespace APF.DCB.MatIsSymmCases
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
/-- 逐项证连乘保持CutWt -/
lemma prodGt58 {ValVal Λ A mat2:Type} [Fintype ValVal] [Fintype A] [Fintype mat2] {sd:Λ → Bool} (G:(Λ → F) → A → sm3)
    (nm:(Λ → F) → A → mat2 → F) (b:(mat2 → F) → ℝ)
    (hb: ∀ ν, CutWt sd (b ν) fun z => ∑ a, adjTop (nm z a = ν)*G z a) (P:(ValVal → Λ → F) → (ValVal → A) → Prop)
    (hP: ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → P z a → P z' a') {B:ℝ}
    (hB: ∀ z a, P z a → (∀ t, G (z t) (a t) ≠ 0) → ∑ t, b (nm (z t) (a t)) ≤ B) :
    CutWt (fun p:ValVal × Λ => sd p.2) (B+(card ValVal*card mat2:ℕ)) fun z =>
      ∑ a:ValVal → A, adjTop (P (fun t l => z (t, l)) a) * ∏ t, G (fun l => z (t, l)) (a t) := by
  let IsDisjointCenters:(ValVal → mat2 → F) → Prop := fun ν =>
    ∃ z a, (∀ t, nm (z t) (a t) = ν t) ∧ P z a ∧ ∀ t, G (z t) (a t) ≠ 0
  have one: ∀ ν, CutWt (fun p:ValVal × Λ => sd p.2) B fun z => adjTop (IsDisjointCenters ν) *
      ∏ t, ∑ a, adjTop (nm (fun l => z (t, l)) a = ν t)*G (fun l => z (t, l)) a := fun ν => by
    by_cases hν:IsDisjointCenters ν
    · obtain ⟨z, a, e, p, g⟩ := id hν
      refine ((CutWt.inlMemInr fun t => (hb (ν t)).suppAlg (t, ·) fun _ => rfl).mono ?_).congr fun _ => by
        rw [one2 hν, one_mul]
      simpa only [e] using hB z a p g
    · exact CutWt.aevalIff.congr fun _ => by rw [valEqZero9 hν, zero_mul]
  refine (CutWt.algMapIff (by simp [← pow_mul, mul_comm]) one).congr fun z => ?_
  simp only [← sum8, mul_sum, prod_mul_distrib, prodId, ← funext_iff]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_left_comm (adjTop (IsDisjointCenters _)), sumEqP]
  by_cases g: ∀ t, G (fun l => z (t, l)) (a t) ≠ 0
  · exact congrArg (· * _)
      (propextExactsEq ⟨fun p => ⟨_, _, fun _ => rfl, p, g⟩, fun ⟨z', a', e, p, _⟩ => hP _ _ _ _ e p⟩)
  · obtain ⟨t, ht⟩ := not_forall.1 g
    rw [prod_eq_zero (mem_univ t) (not_not.1 ht), mul_zero, mul_zero]
variable {T:ℕ} {Q Λ S:Type}
/-- 用映射定义supId -/
def supId (q:Q):Λ ⊕ Bool × S → Q × Λ ⊕ Bool × Q × S := Sum.map (q, ·) fun p => (p.1, q, p.2)
/-- 取isAlgMidFld3为x t.1 (supId t.2 v) -/
def isAlgMidFld3 (x:zMod T → Q × Λ ⊕ Bool × Q × S → F) (t:zMod T × Q):Λ ⊕ Bool × S → F := fun v => x t.1 (supId t.2 v)
/-- 构造idealPS6所需见证 -/
lemma condGt [Fintype Q] [Fintype S] {Δ:ℕ} {B:ℝ} {Φ:((zMod T × Q) × (Λ ⊕ Bool × S) → F) → sm3} (c:Bool)
    (H:CutWt (fun p => Sum.elim (fun _ => false) (fun q:Bool × S => q.1 == c) p.2) B Φ)
    (hB:B ≤ (card (Q × S)*2^T:ℕ)-Δ) :
    idealPS6 (card (zMod T → Q × S → F)/2^Δ) (fun (q:(zMod T → Q × Λ → F) × (zMod T → Q × S → F)) b =>
      Φ fun p => isAlgMidFld3 (algIndepAlg q.1 (cond c q.2 b) (cond c b q.2)) p.1 p.2) := by
  refine ((idealPS6.comp H (fun q p => isAlgMidFld3 (algIndepAlg q.1 q.2 q.2) p.1 p.2) fun b p => isAlgMidFld3 (algIndepAlg 0 b b) p.1 p.2).mono
    ?_).congr fun q b => congrArg Φ (funext fun p => ?_)
  · refine (Real.rpow_le_rpow_of_exponent_le one_le_two hB).trans_eq ?_
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, card53, card53]
    simp [pow_mul]
  · rcases p with ⟨t, l | ⟨_ | _, s⟩⟩ <;> cases c <;> rfl
/-- 验证积满足SmSpan3 -/
lemma frameGtSum [Fintype Q] [Fintype Λ] [Fintype S] {A mat2:Type} [Fintype A] [Fintype mat2] {frameA:Frame}
    {h i c m m':ℕ} (hF:frameA.Flat i (i+1) h) (G:(Λ ⊕ Bool × S → F) → A → sm3)
    (nm:(Λ ⊕ Bool × S → F) → A → mat2 → F) (b:(mat2 → F) → Bool → ℝ)
    (hG: ∀ z a, CoeffSupp 0 i (G z a) ∧ idealEqLog frameA.D (G z a) ≤ 2^m) (hA:card A ≤ 2^m')
    (hc:c+card (zMod T × Q)*(m'+m) ≤ h)
    (hb: ∀ ν c, CutWt (Sum.elim (fun _ => false) fun q:Bool × S => q.1 == c) (b ν c)
      fun z => ∑ a, adjTop (nm z a = ν)*G z a)
    (Bd FamSym:(zMod T × Q → Λ ⊕ Bool × S → F) → (zMod T × Q → A) → Prop)
    (hP: ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → (Bd z a → Bd z' a') ∧ (FamSym z' a' → FamSym z a))
    (hB: ∀ z a, Bd z a → ¬ FamSym z a → (∀ t, G (z t) (a t) ≠ 0) →
      ∑ t, (b (nm (z t) (a t)) false+b (nm (z t) (a t)) true) ≤
        2*((card (Q × S)*2^T:ℕ)-frameA.Δ-(card (zMod T × Q)*card mat2:ℕ))) :
    SmSpan3 frameA h i 1 c
      (fun z a a' => ∑ y, adjTop (Bd (isAlgMidFld3 (algIndepAlg z a a')) y) * ∏ t, G (isAlgMidFld3 (algIndepAlg z a a') t) (y t))
      fun z a a' => ∑ y, adjTop (Bd (isAlgMidFld3 (algIndepAlg z a a')) y ∧ FamSym (isAlgMidFld3 (algIndepAlg z a a')) y) *
        ∏ t, G (isAlgMidFld3 (algIndepAlg z a a') t) (y t) := by
  let sd:(zMod T × Q → Λ ⊕ Bool × S → F) → (zMod T × Q → A) → Bool := fun z a =>
    decide (∑ t, b (nm (z t) (a t)) true ≤ ∑ t, b (nm (z t) (a t)) false)
  let P := fun c z a => Bd z a ∧ ¬ FamSym z a ∧ sd z a = c
  have cut := fun c => condGt (Δ := frameA.Δ) c (prodGt58 G nm (b · c) (hb · c) (P c)
    (B := (card (Q × S)*2^T:ℕ)-frameA.Δ-(card (zMod T × Q)*card mat2:ℕ))
    (fun z a z' a' e p => ⟨(hP _ _ _ _ e).1 p.1, mt (hP _ _ _ _ e).2 p.2.1, by simpa only [sd, e] using p.2.2⟩)
    fun z a p g => by
      have := hB z a p.1 p.2.1 g
      have e := p.2.2
      rw [sum_add_distrib] at this
      cases c <;> simp only [sd, decide_eq_true_eq, decide_eq_false_iff_not, not_le] at e <;> linarith)
    (by linarith)
  have epA: ∀ (R:(zMod T × Q → A) → Prop) (z:zMod T × Q → _), CoeffSupp 0 i (∑ y, adjTop (R y) * ∏ t, G (z t) (y t)) :=
    fun R z => CoeffSupp.mprA fun _ _ => (SignExacts.adjTop _).epA.mul (CoeffSupp.inlMemInr fun _ _ => (hG _ _).1)
  have finrankEqProd: ∀ (R:(zMod T × Q → A) → Prop) (z:zMod T × Q → _),
      idealEqLog frameA.D (∑ y, adjTop (R y) * ∏ t, G (z t) (y t)) ≤ 2^(card (zMod T × Q)*(m'+m)) := fun R z => by
    refine (sumBd2 _ _).trans ((sum_le_card_nsmul _ _ ((2^m)^card (zMod T × Q)) fun y _ => ?_).trans ?_)
    · refine mulLeCard.trans ((mul_le_of_le_one_left (valNN _ _) (oneBd3 _)).trans ?_)
      refine (prodBd _ _).trans ((prod_le_prod₀ (fun _ _ => valNN _ _) fun _ _ => (hG _ _).2).trans_eq ?_)
      rw [prod_const, card_univ]
    · rw [card_univ, card53, nsmul_eq_mul, mul_comm _ (m'+m), pow_mul, pow_add, mul_pow]
      gcongr
      exact_mod_cast Nat.pow_le_pow_left hA _
  refine SmSpan3.drop (end3 := fun z a a' => ∑ y, adjTop (P false (isAlgMidFld3 (algIndepAlg z a a')) y) * ∏ t, G (isAlgMidFld3 (algIndepAlg z a a') t) (y t))
    (KillKillData := fun z a a' => ∑ y, adjTop (P true (isAlgMidFld3 (algIndepAlg z a a')) y) * ∏ t, G (isAlgMidFld3 (algIndepAlg z a a') t) (y t)) hF
    (fun z a a' => ?_) (fun _ _ _ => ⟨epA _ _, epA _ _, epA _ _⟩) (fun _ _ _ => ⟨finrankEqProd _ _, finrankEqProd _ _⟩) hc (cut false).swap
    (cut true)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← add_mul, ← add_mul]
  generalize isAlgMidFld3 (algIndepAlg z a a') = x
  by_cases h1:Bd x y <;> by_cases h2:FamSym x y <;> cases h3:sd x y <;> simp [P, h1, h2, h3]
end
end APF.DCB.MatIsSymmCases
end

/- P.M29154 -/
section
namespace APF.DCB.MidRange
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType75实例 -/
local instance gi713x16x0:projectionType75 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
/-- 二进循环中传递sa7条件 -/
lemma cardGt7 {T s:ℕ} {ι B:Type} [Fintype B] {p:(zMod T → ι ⊕ B → F) → Prop} {q:(zMod T → ι → F) → Prop}
    (h:sa7 s fun x => adjTop (p x)) (f:(zMod T → ι → F) → zMod T → B → F)
    (e: ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x):sa7 (card B+s) fun x => adjTop (q x) :=
  smArg (elimGt2 h) le_rfl fun x => (DCB.smSmGt5.sumEqP _ (e x)).symm
/-- 构造SmCard4所需见证 -/
lemma mulGt15 {T s a:ℕ} {ι κ A:Type} [Fintype A] {f:(zMod T → ι → F) → sm3} {g:(zMod T → κ → F) → sm3}
    {P:(zMod T → ι → F) → Prop} (U:(zMod T → ι → F) → zMod T → A → F) (hA:card A ≤ a)
    (hL:ArgH s 0 fun x:zMod T → ι ⊕ A → F =>
      adjTop (P (fun h i => x h (.inl i)) ∧ (fun h i => x h (.inr i)) = U fun h i => x h (.inl i)))
    (r:(ι ⊕ A → F) → κ → F) (hr: ∀ k, CompH (r · k)) (e: ∀ x, P x → f x = g fun h => r (Sum.elim (x h) (U x h))) :
    SmCard4 s 0 a (fun x => adjTop (P x)*f x) g := by
  refine ⟨A, inferInstance, _, r, hA, hL, fun _ => SignExacts.adjTop _, hr, fun x => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, smEqMul, mul_assoc, ← mul_sum]
  rw [sum4 (U x) fun u => g fun h => r (Sum.elim (x h) (u h))]
  by_cases h:P x
  · rw [e x h]
  · rw [valEqZero9 h, zero_mul, zero_mul]
/-- 以乘(d+1)的积约束和 -/
lemma powBd700 {c d j W a t k T P q n:ℕ} (hq:q ≤ W) (hn:n ≤ c*(j+1)*P*a) (hT:T ≤ a*(t+1))
    (a0:0 < a) (P0:0 < P) :
    q*(1+n*(2+t))+(q*(c*(j+1)^2*P*a*(t+k+1)) +
      d*(j+1)^4*W*(n*(2+t)+T+1)) ≤
      (d+1)*(3*c+2)*(j+1)^5*P*W*a*(t+k+1) := by
  obtain ⟨u, hu⟩: ∃ u, u = P*a*(t+k+1) := ⟨_, rfl⟩
  have u1:a*(t+1) ≤ u := by
    rw [hu, mul_assoc]; exact le_trans (by gcongr; omega) (Nat.le_mul_of_pos_left _ P0)
  have u0:0 < a*(t+1) := by positivity
  have h1:n*(2+t) ≤ 2*c*(j+1)*u :=
    (Nat.mul_le_mul hn (show 2+t ≤ 2*(t+k+1) by omega)).trans_eq (by rw [hu]; ring)
  have h2:u ≤ (j+1)*u := Nat.le_mul_of_pos_left _ (by omega)
  have h3:n*(2+t)+T+1 ≤ (2*c+2)*((j+1)*u) := by linarith
  have primrecGtPair: ∀ e ≤ 4, (j+1)^e ≤ (j+1)^4 := fun e h => Nat.pow_le_pow_right (by omega) h
  have h4:q*(1+n*(2+t)) ≤ W*((j+1)^4*((2*c+2)*((j+1)*u))) :=
    Nat.mul_le_mul hq (le_trans (by omega) (h3.trans (Nat.le_mul_of_pos_left _ (by positivity))))
  have h5:q*(c*(j+1)^2*P*a*(t+k+1)) ≤ W*(c*((j+1)^4*((j+1)*u))) :=
    Nat.mul_le_mul hq (le_trans (le_of_eq (by rw [hu]; ring))
      (Nat.mul_le_mul_left c (Nat.mul_le_mul_right ((j+1)*u) (primrecGtPair 1 (by omega)))))
  have h6Aux := Nat.mul_le_mul_left (d*(j+1)^4*W) h3
  rw [show (d+1)*(3*c+2)*(j+1)^5*P*W*a*(t+k+1) =
    (d+1)*(3*c+2)*(W*((j+1)^4*((j+1)*u))) by rw [hu]; ring]
  have:0 ≤ d*c*(W*((j+1)^4*((j+1)*u))) := Nat.zero_le _
  linarith
/-- 选取c控制乘2^κ的积 -/
lemma exCardVal: ∃ c, ∀ (T W a j k κ:ℕ) (Q J smEnd Kv:Type) [Fintype Q] [Fintype J] [Fintype smEnd] [Fintype Kv],
    card Q ≤ W → card J ≤ 2^j*a → a ≤ 2^k → 0 < a → κ ≤ j → 2^(T/2+1+j) ≤ W → W ≤ 2^T →
    T ≤ a*(card smEnd+card Kv+1) →
    ∃ (Q₁ J₁:Type) (_:Fintype Q₁) (_:Fintype J₁) (ValH:(zMod T × Q × J → F) → Prop)
      (Z:(zMod T → Q × J × snocLast smEnd Kv → F) → zMod T → Q₁ × J₁ × snocLast smEnd Kv → F),
      2^κ*card Q₁ ≤ c*(j+1)^3*W ∧ card J₁ ≤ c*(j+1)*2^κ*a ∧
      (∀ S, wt S ≤ a*W*2^T → ValH S) ∧
      (∀ x, ValH (fun p => x p.1 (p.2.1, p.2.2, arActA)) → sm87 (Z x) =
        ∏ g, ∏ q, if MvPSr a κ (wt fun i => x g (q, i, arActA)) then PrA fun p => x g (q, p) else 1) ∧
      sa7 (c*(j+1)^5*2^j*W*a*(card smEnd+card Kv+k+1))
        fun x:zMod T → Q × J × snocLast smEnd Kv ⊕ Q₁ × J₁ × snocLast smEnd Kv → F =>
          adjTop (ValH (fun p => x p.1 (.inl (p.2.1, p.2.2, arActA))) ∧
            (fun g p => x g (.inr p)) = Z fun g p => x g (.inl p)) := by
  obtain ⟨c, H⟩ := sm79
  obtain ⟨d, D⟩ := valGt
  refine ⟨(d+1)*(3*c+2), fun T W a j k κ Q J smEnd Kv _ _ _ _ hQ hJA hk a0 hκ hW hW' hT => ?_⟩
  obtain ⟨J₁, _, Y, y1A, y2, hRLeY⟩ := H a j k κ J smEnd Kv hJA hk a0 hκ
  obtain ⟨Q₁, _, FamSym, ν, d1, d2, d3, mulLePow⟩ := D T W j κ Q (J₁ × snocLast smEnd Kv) hQ hκ hW hW'
  let fl:(zMod T × Q × J → F) → zMod T × Q → F := fun S p => adjTop (MvPSr a κ (wt fun i => S (p.1, p.2, i)))
  let fx:(zMod T → Q × J × snocLast smEnd Kv → F) → zMod T × Q → F := fun x => fl fun p => x p.1 (p.2.1, p.2.2, arActA)
  refine ⟨Q₁, J₁, inferInstance, inferInstance, fun S => FamSym (fl S),
    fun x g p => exMatFull (fx x) (ν (fx x)) (fun r => Y (fun s => x r.1 (r.2, s)) p.2) (g, p.1),
    d1.trans (by gcongr; nlinarith), y1A.trans (by gcongr; nlinarith), fun S h => d2 _ ?_, fun x h => ?_, ?_⟩
  · rw [mul_assoc] at h ⊢
    exact powLeMul4 a0 (by simpa [mul_comm] using hQ) S h
  · rw [sm87, ← Fintype.prod_prod_type', ← Fintype.prod_prod_type']
    refine (prod26 (d3 _ h) (fun r => Y fun s => x r.1 (r.2, s)) PrA (one42 fun _ => zero_ne_one)).trans
      (prod_congr rfl fun r _ => ?_)
    by_cases q:MvPSr a κ (wt fun i => x r.1 (r.2, i, arActA))
    · rw [ite_eq_left q, ite_eq_left (one2 q), y2 _ q]
    · rw [ite_eq_right q, ite_eq_right fun o => q (pIff.1 o)]
  refine mat12.mono (cardGt7 (B := Q × (Unit ⊕ J₁ × snocLast smEnd Kv)) (smArg (mat25 (mat12.loc (smGt fun q:Q =>
    smGt5 hRLeY (Sum.elim (fun s => .inl (.inl (q, s))) fun s => .inr (q, s))))
    (argRelGt (f := fun x => Sum.elim (fun q => x (.inr (q, .inl ()))) fun p =>
      p.1.elim (fun q => x (.inr (q, .inr p.2))) fun q => x (.inl (.inr (q, p.2)))) mulLePow ?_)) le_rfl
      fun x => by rw [prodId, mul11])
    (fun x g p => Sum.elim (fun _ => fx (fun g s => x g (.inl s)) (g, p.1)) (Y fun s => x g (.inl (p.1, s))) p.2)
    fun x b => ?_) ?_
  · rintro (q | ⟨q | q, p⟩) <;> exact .exHt _
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (h g p.1) p.2, fun h g q => h ▸ rfl⟩).trans
      (and_congr_right ?_)
    rintro rfl
    exact and_congr_right' ⟨fun h => funext₂ fun g p => h g p.1 p.2, fun h g q p => congrFun₂ h g (q, p)⟩
  · have e:card (snocLast smEnd Kv) = 2+(card smEnd+card Kv) := by simp [add_assoc]
    simp only [Fintype.card_prod, e, Fintype.card_sum (α := Unit),           Fintype.card_unit]
    exact powBd700 hQ (y1A.trans (by gcongr)) hT a0 (Nat.two_pow_pos      j)
end
end APF.DCB.MidRange
end

/- P.M44782 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType75实例 -/
local instance gi714x18x0:projectionType75 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
/-- 对j归纳得(j+1)^6*2^j≤64*8^j -/
private lemma powBd493 (j:ℕ):(j+1)^6*2^j ≤ 64*8^j := by
  have h3:(j+1)^3 ≤ 8*2^j := by
    rcases Nat.lt_or_ge j 3 with h | h
    · interval_cases j <;> norm_num
    · induction j, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [pow_succ 2]; nlinarith [Nat.zero_le (m^3), Nat.zero_le (m^2)]
  calc (j+1)^6*2^j = (j+1)^3*(j+1)^3*2^j := by ring
    _ ≤ (8*2^j)*(8*2^j)*2^j := by gcongr
    _ = 64*8^j := by rw [show 8^j = 2^j*2^j*2^j by rw [← mul_pow, ← mul_pow]; rfl]; ring
/-- 分类，把分段连乘化为PrA y -/
private lemma prod51 {a j n:ℕ} (h:n ≤ 2^j*a) {J smEnd Kv:Type} (y:J × MidRange.snocLast smEnd Kv → F) :
    (∏ κ:Fin (j+1), if MidRange.MvPSr a κ n then PrA y else 1) = PrA y := by
  obtain ⟨κ, hκ⟩ := MidRange.exRkLtSuccLe h
  unfold PrA
  generalize (_ ∧ _:Prop) = p
  by_cases q:p
  · simp [q]
  · rw [valEqZero9 q]
    exact prod_eq_zero (mem_univ κ) (by simp [hκ])
/-- 选取c控制card J' -/
theorem exCardVal2: ∃ c, ∀ (T W a j k:ℕ) (Q J smEnd Kv:Type) [Fintype Q] [Fintype J] [Fintype smEnd] [Fintype Kv],
    card Q ≤ W → card J ≤ 2^j*a → a ≤ 2^k → 2^(T/2+1+j) ≤ W → W ≤ 2^T → 2*j ≤ T →
    T ≤ a*(card smEnd+card Kv+1) →
    ∃ (Q' J':Type) (_:Fintype Q') (_:Fintype J') (ValH:(zMod T × Q × J → F) → Prop),
      card J' ≤ c*(j+1)*2^j*a ∧ 2^j*card Q' ≤ c*(j+1)^4*W ∧
      (∀ S, wt S ≤ a*W*2^T → ValH S) ∧
      SmCard4 (c*8^j*W*a*(card smEnd+card Kv+k+1)) 0 (c*8^j*W*a*(card smEnd+card Kv+1))
        (fun x:zMod T → Q × J × ((Bool ⊕ smEnd) ⊕ Kv) → F =>
          adjTop (ValH fun p => x p.1 (p.2.1, p.2.2, .inl (.inl true)))*sm87 x)
        (sm87 (Q := Q') (J := J') (smEnd := Fin j ⊕ smEnd) (Kv := Kv)) := by
  obtain ⟨c, H⟩ := MidRange.exCardVal
  refine ⟨128*(c+1)^2, fun T W a j k Q J smEnd Kv _ _ _ _ hQ hJA hk hW hW' _ hT => ?_⟩
  rcases isEmpty_or_nonempty (Q × J × MidRange.snocLast smEnd Kv) with hE | hE
  ·
    refine ⟨Empty, Empty, inferInstance, inferInstance, fun _ => True, by simp, by simp, fun _ _ => trivial, ?_⟩
    convert (SmCard4.comp (g := sm87 (Q := Empty) (J := Empty)) (fun _ p => p.1.elim) fun p => p.1.elim).mono
      (Nat.zero_le _) le_rfl (Nat.zero_le _) using 2 with x
    simp only [sm87, one4, one_mul, univ_eq_empty (α := Empty), prod_empty, prod_const_one]
    exact prod_eq_one fun g _ => prod_eq_one fun q _ => MidRange.one42 fun i => hE.elim (q, i, MidRange.arActA)
  have hj:T/2+1+j ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans hW')
  have a0:0 < a := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by omega) hT)
  have hjW:2^j ≤ W := (Nat.pow_le_pow_right two_pos (by omega)).trans hW
  have hκ: ∀ κ:Fin (j+1), κ.1 ≤ j := fun κ => Nat.le_of_lt_succ κ.2
  choose Q₁ J₁ _ _ ValH Z b1A b2A b3A b4A ptLePow using fun κ:Fin (j+1) =>
    H T W a j k κ Q J smEnd Kv hQ hJA hk a0 (hκ κ) hW hW' hT
  choose m ρ r1 r2 using fun κ:Fin (j+1) => MidRange.elimEqProd3 (Q := Q₁ κ) (J := J₁ κ) (smEnd := smEnd) (Kv := Kv)
    (N := c*(j+1)*2^j*a) (hκ κ) ((Nat.mul_le_mul_left _ (b2A κ)).trans_eq (by
      rw [← pow_sub_mul_pow 2 (hκ κ)]; ring))
  have c1:c ≤ 128*(c+1)^2 := by nlinarith
  refine ⟨Σ κ, Fin (m κ), Fin (c*(j+1)*2^j*a), inferInstance, inferInstance, fun S => ∀ κ, ValH κ S,
    by rw [Fintype.card_fin]; gcongr, ?_, fun S h κ => b3A κ S h, ?_⟩
  · have: ∀ κ, 2^j*m κ ≤ (c+1)*(j+1)^3*W := fun κ => by
      have := r1 κ; have := b1A κ
      have:W ≤ (j+1)^3*W := Nat.le_mul_of_pos_left _ (by positivity)
      linarith
    simp only [Fintype.card_sigma, Fintype.card_fin, mul_sum]
    refine (sum_le_card_nsmul _ _ _ fun κ _ => this κ).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul,
      show (j+1)*((c+1)*(j+1)^3*W) = (c+1)*(j+1)^4*W by ring]
    gcongr; nlinarith
  refine MidRange.mulGt15 (A := Σ κ, Q₁ κ × J₁ κ × MidRange.snocLast smEnd Kv) (fun x g p => Z p.1 x g p.2) ?_
    ((StarCastGtH.inlMemInr fun κ => (StarCastGtH.srMap (ptLePow κ)).suppAlg (Sum.map id fun p => ⟨κ, p⟩)).mono ?_ (by simp) fun _ x => ?_)
    (fun x p => (ρ p.1.1 (p.1.2, p.2)).elim id fun s => x (.inr ⟨p.1.1, s⟩)) (fun p => ?_) fun x h => ?_
  · have: ∀ κ, card (Q₁ κ × J₁ κ × MidRange.snocLast smEnd Kv) ≤
        c*(j+1)^4*W*(c*(j+1)*2^j*a*(2*(card smEnd+card Kv+1))) := fun κ => by
      rw [Fintype.card_prod, Fintype.card_prod]
      refine Nat.mul_le_mul (((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (b1A κ)).trans (by gcongr; omega))
        (Nat.mul_le_mul ((b2A κ).trans (by gcongr; exact hκ κ)) (by simp; omega))
    rw [Fintype.card_sigma]
    refine (sum_le_card_nsmul _ _ _ fun κ _ => this κ).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul]
    calc _ = 2*c^2*((j+1)^6*2^j)*W*a*(card smEnd+card Kv+1) := by ring
      _ ≤ 2*(c+1)^2*(64*8^j)*W*a*(card smEnd+card Kv+1) := by
        gcongr 2 * ?_^2 * ?_*_*_*_; exacts [by omega, powBd493 j]
      _ = _ := by ring
  · rw [Fintype.card_fin]
    calc _ = c*((j+1)^6*2^j)*W*a*(card smEnd+card Kv+k+1) := by ring
      _ ≤ 2*(c+1)^2*(64*8^j)*W*a*(card smEnd+card Kv+k+1) := by
        gcongr ?_ * ?_*_*_*_; exacts [by nlinarith, powBd493 j]
      _ = _ := by ring
  · rw [prodId]
    exact propextExactsEq ⟨fun h => ⟨fun κ => (h κ).1, funext₂ fun g p => congrFun₂ (h p.1).2 g p.2⟩,
      fun h κ => ⟨h.1 κ, funext₂ fun g p => congrFun₂ h.2 g ⟨κ, p⟩⟩⟩
  · cases ρ p.1.1 (p.1.2, p.2)
    exacts [.const _, .exHt _]
  · have e: ∀ κ, sm87 (Z κ x) = _ := fun κ => b4A κ x (h κ)
    simp only [sm87, Fintype.prod_sigma, Sum.elim_inr, r2] at e ⊢
    rw [prod_comm (t := univ (α := Fin (j+1)))]
    simp only [e]
    rw [prod_comm (s := univ (α := Fin (j+1)))]
    refine prod_congr rfl fun g _ => ?_
    rw [prod_comm]
    exact prod_congr rfl fun q _ => (prod51 ((card_le_univ _).trans hJA) _).symm
end
end APF.DCB
end

/- P.M45888 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType75实例 -/
local instance gi722x14x0:projectionType75 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
namespace LengthNil
section
variable {J:Type} (E:J → J → Prop) (g:Equiv.Perm J) (A B:J → F)
/-- 要求A a=1∧B (g a)=1∧E a (g a) -/
def hitAux (a:J):Prop := A a = 1 ∧ B (g a) = 1 ∧ E a (g a)
/-- 用和定义equivPerm28 -/
def equivPerm28 (a:J):F := A a+adjTop (hitAux E g A B a)
/-- 用和定义equivPerm33 -/
def equivPerm33 (s:J):F := B s+adjTop (hitAux E g A B (g.symm s))
/-- 逐分支定义equivPerm21 -/
def equivPerm21:List (Equiv.Perm J) → (J → F) → (J → F) → J → Option J
  | [], _, _, _ => none
  | g :: valLtIsAlg, A, B, a => if hitAux E g A B a then some (g a) else equivPerm21 valLtIsAlg (equivPerm28 E g A B) (equivPerm33 E g A B) a
variable {E g A B} {valLtIsAlg:List (Equiv.Perm J)} {a a' s:J}
/-- 分类证equivPerm28的等价判据 -/
lemma equivPermIff:equivPerm28 E g A B a = 1 ↔ A a = 1 ∧ ¬ hitAux E g A B a := by
  by_cases h:hitAux E g A B a
  · simp [equivPerm28, h, h.1]
  · simp [equivPerm28, h]
/-- 分类证equivPerm33的等价判据 -/
lemma equivPermIff2:equivPerm33 E g A B s = 1 ↔ B s = 1 ∧ ¬ hitAux E g A B (g.symm s) := by
  by_cases h:hitAux E g A B (g.symm s)
  · have:B s = 1 := by simpa using h.2.1
    simp [equivPerm33, h, this]
  · simp [equivPerm33, h]
/-- 将equivPerm21值化为some (g a) -/
lemma equivPerm13 (h:hitAux E g A B a):equivPerm21 E (g :: valLtIsAlg) A B a = some (g a) := by simp [equivPerm21, h]
/-- 化简核对equivPerm21的等式 -/
lemma equivPermE11 (h: ¬ hitAux E g A B a):equivPerm21 E (g :: valLtIsAlg) A B a = equivPerm21 E valLtIsAlg (equivPerm28 E g A B) (equivPerm33 E g A B) a := by
  simp [equivPerm21, h]
/-- 归纳得A a=1∧B s=1∧E a s -/
lemma nilAbsurdEq (h:equivPerm21 E valLtIsAlg A B a = some s):A a = 1 ∧ B s = 1 ∧ E a s := by
  induction valLtIsAlg generalizing A B with
  | nil => exact absurd h nofun
  | cons g valLtIsAlg ih =>
    by_cases c:hitAux E g A B a
    · obtain rfl := Option.some.inj ((equivPerm13 c).symm.trans h)
      exact c
    · obtain ⟨h1, h2, h3⟩ := ih ((equivPermE11 c).symm.trans h)
      exact ⟨(equivPermIff.1 h1).1, (equivPermIff2.1 h2).1, h3⟩
/-- 将equivPerm21值化为none -/
lemma equivEqNone (h:hitAux E g A B a):equivPerm21 E valLtIsAlg (equivPerm28 E g A B) (equivPerm33 E g A B) a = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ e => (equivPermIff.1 (nilAbsurdEq e).1).2 h
/-- 反证证归纳得a=a' -/
lemma aE71 (h:equivPerm21 E valLtIsAlg A B a = some s) (h':equivPerm21 E valLtIsAlg A B a' = some s):a = a' := by
  induction valLtIsAlg generalizing A B with
  | nil => exact absurd h nofun
  | cons g valLtIsAlg ih =>
    have detEqUniv: ∀ {a a'}, hitAux E g A B a → ¬ hitAux E g A B a' → equivPerm21 E (g :: valLtIsAlg) A B a = some s →
        equivPerm21 E (g :: valLtIsAlg) A B a' ≠ some s := fun c c' h h' => by
      obtain rfl := Option.some.inj ((equivPerm13 c).symm.trans h)
      exact (equivPermIff2.1 (nilAbsurdEq ((equivPermE11 c').symm.trans h')).2.1).2 (by simpa using c)
    by_cases c:hitAux E g A B a <;> by_cases c':hitAux E g A B a'
    · rw [equivPerm13 c] at h
      rw [equivPerm13 c', ← h] at h'
      exact (g.injective (Option.some.inj h')).symm
    · exact absurd h' (detEqUniv c c' h)
    · exact absurd h (detEqUniv c' c h')
    · exact ih ((equivPermE11 c).symm.trans h) ((equivPermE11 c').symm.trans h')
/-- 反证证归纳得g a≠s -/
lemma sNe5 (ha:A a = 1) (hs:B s = 1) (e:E a s) (h:equivPerm21 E valLtIsAlg A B a = none)
    (h': ∀ a', equivPerm21 E valLtIsAlg A B a' ≠ some s): ∀ g ∈ valLtIsAlg, g a ≠ s := by
  induction valLtIsAlg generalizing A B with
  | nil => exact nofun
  | cons g valLtIsAlg ih =>
    have c: ¬ hitAux E g A B a := fun c => absurd ((equivPerm13 c).symm.trans h) nofun
    have c': ¬ hitAux E g A B (g.symm s) := fun c => h' _ ((equivPerm13 c).trans (by simp))
    refine List.forall_mem_cons.2 ⟨fun n => c ⟨ha, n ▸ hs, n ▸ e⟩, ih (equivPermIff.2 ⟨ha, c⟩)
      (equivPermIff2.2 ⟨hs, c'⟩) ((equivPermE11 c).symm.trans h) fun a' n => h' a' ?_⟩
    exact (equivPermE11 (equivPermIff.1 (nilAbsurdEq n).1).2).trans n
/-- 分类，将adjTop化为和 -/
lemma equivPerm6:(adjTop (equivPerm21 E (g :: valLtIsAlg) A B a ≠ none):F) =
    adjTop (hitAux E g A B a)+adjTop (equivPerm21 E valLtIsAlg (equivPerm28 E g A B) (equivPerm33 E g A B) a ≠ none) := by
  by_cases c:hitAux E g A B a
  · simp [equivPerm13 c, equivEqNone c, c]
  · simp [equivPermE11 c, c]
/-- 逐项，将exMatFull化为和 -/
lemma equivPerm8 [Fintype J] (u:J → F):exMatFull (fun _ => 1) (equivPerm21 E (g :: valLtIsAlg) A B) u (some s) =
    adjTop (hitAux E g A B (g.symm s))*u (g.symm s) +
      exMatFull (fun _ => 1) (equivPerm21 E valLtIsAlg (equivPerm28 E g A B) (equivPerm33 E g A B)) u (some s) := by
  rw [← sum4 (g.symm s) fun a => adjTop (hitAux E g A B a)*u a, exMatFull, exMatFull, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases c:hitAux E g A B a
  · simp [equivPerm13 c, equivEqNone c, c, Equiv.eq_symm_apply]
  · simp [equivPermE11 c, c]
end
/-- 二进循环中传递sm14条件 -/
lemma smGtElim6 {ι κ:Type} [Fintype κ] {s s':ℕ} {G:(ι → F) → κ → F} {Φ:(ι ⊕ κ → F) → sm3}
    (h: ∀ k, sm14 s fun x:ι ⊕ κ → F => adjTop (x (.inr k) = G (fun i => x (.inl i)) k)) (h':sm14 s' Φ) :
    sm14 (card κ+(card κ*s+s')) fun x => Φ (Sum.elim x (G x)) :=
  sm4.use (sm40 (smGt h) fun _ => propextExactsEq funext_iff) h'
/-- 有限集归纳验证CompH -/
lemma smGt83 {sa15:Type} (L:Finset sa15): ∀ {ι:Type} {o a b:(ι → F) → F} {f f':(ι → F) → sa15 → F},
    CompH o → CompH a → CompH b → (∀ t, CompH (f · t)) → (∀ t, CompH (f' · t)) →
    sm14 (129 * #L+1) fun x => adjTop (o x = adjTop (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) := by
  induction L using Finset.induction_on with
  | empty =>
    exact fun ho ha hb _ _ => sm40 (smGt2 ho ha hb fun o a b => o = adjTop (a = 1 ∧ b = 1)) fun x => by simp
  | insert t L ht ih =>
    intro ι o a b f f' ho ha hb hf hf'
    have before := ih (ι := ι ⊕ Unit) (.exHt (.inr ())) (ha.suppAlg .inl) (hb.suppAlg .inl) (fun t => (hf t).suppAlg .inl)
      fun t => (hf' t).suppAlg .inl
    have step := smGt10 (ι := ι ⊕ Unit) (ho.suppAlg .inl) (.exHt (.inr ())) ((hf t).suppAlg .inl) ((hf' t).suppAlg .inl)
      fun o w c c' => o = w*adjTop (c = c')
    refine (smGtElim6 (G := fun x _ => adjTop (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) (fun _ => before) step).mono
      (by simp [ht]; omega) fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, mul11, forall_mem_insert]
    exact congrArg (fun p => adjTop (o x = adjTop p)) (propext (by tauto))
variable {J sa15 Kv:Type} [Fintype J] [Fintype sa15] [Fintype Kv]
/-- 由equivPerm21推得smGtPerm -/
lemma smGtPerm (valLtIsAlg:List (Equiv.Perm J)): ∀ {ι:Type} {A B m:(ι → F) → J → F} {f f':(ι → F) → J → sa15 → F}
    {u o:(ι → F) → J → Kv → F}, (∀ a, CompH (A · a)) → (∀ s, CompH (B · s)) → (∀ a, CompH (m · a)) →
    (∀ a t, CompH (f · a t)) → (∀ s t, CompH (f' · s t)) → (∀ a v, CompH (u · a v)) → (∀ s v, CompH (o · s v)) →
    sm14 ((400*valLtIsAlg.length+1)*(card J*(card sa15+card Kv+1))) fun x =>
      adjTop ((∀ a, m x a = adjTop (equivPerm21 (fun a s => ∀ t, f x a t = f' x s t) valLtIsAlg (A x) (B x) a ≠ none)) ∧
        ∀ s v, o x s v = exMatFull (fun _ => 1) (equivPerm21 (fun a s => ∀ t, f x a t = f' x s t) valLtIsAlg (A x) (B x))
          (u x · v) (some s)) := by
  induction valLtIsAlg with
  | nil =>
    intro ι A B m f f' u o _ _ hm _ _ _ ho
    refine (smGt3 (smGt fun a => smGt2 (hm a) (hm a) (hm a) fun c _ _ => c = 0)
      (smGt fun p:J × Kv => smGt2 (ho p.1 p.2) (ho p.1 p.2) (ho p.1 p.2) fun c _ _ => c = 0)).mono ?_ fun x => ?_
    · simp only [Fintype.card_prod, List.length_nil]
      nlinarith [Nat.zero_le (card J*card sa15)]
    · simp [equivPerm21, exMatFull]
  | cons g valLtIsAlg ih =>
    intro ι A B m f f' u o hA hB hm hf hf' hu ho
    have toLexE: ∀ {φ:(ι → F) → F}, CompH φ →
        CompH fun x:(ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => φ fun i => x (.inl (.inl i)) :=
      fun h => h.suppAlg fun i => Sum.inl (Sum.inl i)
    have hh: ∀ a, CompH fun x:(ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => x (.inl (.inr a)) := fun _ => .exHt _
    have hSuppMem := ih (ι := (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv) (A := fun x a => x (.inr (.inl (.inl a))))
      (B := fun x s => x (.inr (.inl (.inr s)))) (m := fun x a => x (.inr (.inr (.inl a))))
      (o := fun x s v => x (.inr (.inr (.inr (s, v))))) (fun _ => .exHt _) (fun _ => .exHt _) (fun _ => .exHt _)
      (fun a t => toLexE (hf a t)) (fun s t => toLexE (hf' s t)) (fun a v => toLexE (hu a v)) fun _ _ => .exHt _
    have update := smGtElim6 (s := 128) (G := fun x:ι ⊕ J → F => Sum.elim
      (Sum.elim (fun a => A (fun i => x (.inl i)) a+x (.inr a)) fun s =>
        B (fun i => x (.inl i)) s+x (.inr (g.symm s)))
      (Sum.elim (fun a => m (fun i => x (.inl i)) a+x (.inr a)) fun p =>
        o (fun i => x (.inl i)) p.1 p.2+x (.inr (g.symm p.1))*u (fun i => x (.inl i)) (g.symm p.1) p.2)) (by
        rintro ((a | s) | a | ⟨s, v⟩)
        · exact sm27 (smGt2 (.exHt _) (toLexE (hA a)) (hh a) fun w c h => w = c+h) (by omega)
        · exact sm27 (smGt2 (.exHt _) (toLexE (hB s)) (hh (g.symm s)) fun w c h => w = c+h) (by omega)
        · exact sm27 (smGt2 (.exHt _) (toLexE (hm a)) (hh a) fun w c h => w = c+h) (by omega)
        · exact smGt10 (.exHt _) (toLexE (ho s v)) (hh (g.symm s)) (toLexE (hu (g.symm s) v)) fun w c h y => w = c+h*y) hSuppMem
    have round := smGtElim6 (G := fun x a => adjTop (hitAux (fun a s => ∀ t, f x a t = f' x s t) g (A x) (B x) a))
      (fun a => sm40 (smGt83 univ (.exHt (.inr a)) ((hA a).suppAlg .inl) ((hB (g a)).suppAlg .inl)
        (fun t => (hf a t).suppAlg .inl) fun t => (hf' (g a) t).suppAlg .inl) fun x => by simp [hitAux]) update
    refine round.mono ?_ fun x => propextExactsEq ?_
    · simp only [Fintype.card_sum, Fintype.card_prod, List.length_cons, card_univ]
      nlinarith [Nat.zero_le (card J*card sa15), Nat.zero_le (card J*card Kv)]
    have flip: ∀ c h w:F, c+h = w ↔ c = h+w := by decide
    simp only [Sum.elim_inl, Sum.elim_inr, equivPerm6, equivPerm8, flip]
    rfl
end LengthNil
open LengthNil in
/-- 选取c满足μ -/
theorem mulLeCard7: ∃ c, ∀ (J sa15 Kv:Type) [Fintype J] [Fintype sa15] [Fintype Kv] (q:ℕ), 0 < q →
    ∃ μ:(Bool × J × Option sa15 → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ:sa15 → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
      sm14 (c*q^2*card J*(card sa15+card Kv+1)) fun x:Bool × J × Option sa15 ⊕ J ⊕ Bool × J × Kv → F =>
        adjTop ((∀ a, x (.inr (.inl a)) = adjTop (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = exMatFull (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := by
  refine ⟨801, fun J sa15 Kv _ _ _ q hq => ?_⟩
  obtain ⟨g, hg⟩ := cardLtMul (J := J) q
  refine ⟨fun k => equivPerm21 (fun a s => ∀ t, k (false, a, some t) = k (true, s, some t)) (List.ofFn g)
    (fun a => k (false, a, none)) fun s => k (true, s, none), fun k a b s => aE71, fun k a s => nilAbsurdEq,
    fun k γ => ?_, ?_⟩
  · by_contra facBd
    rw [not_or, not_le, not_le] at facBd
    obtain ⟨r, a, ha, hs⟩ := hg _ _ facBd.1 facBd.2
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 ha
    obtain ⟨-, s1, s2, s3A⟩ := mem_filter.1 hs
    refine sNe5 ?_ ?_ ?_ a3 s3A (g r) (List.mem_ofFn.2 ⟨r, rfl⟩) rfl
    exacts [a1, s1, fun t => (a2 t).trans (s2 t).symm]
  · refine sm27 (smGtPerm (List.ofFn g) (fun _ => .exHt _) (fun _ => .exHt _) (fun _ => .exHt _) (fun _ _ => .exHt _)
      (fun _ _ => .exHt _) (fun _ _ => .exHt _) fun _ _ => .exHt _) ?_
    rw [List.length_ofFn, mul_assoc (801*q^2)]
    exact Nat.mul_le_mul_right _ (by nlinarith)
end
end APF.DCB
end

/- P.M43962 -/
section
namespace APF.DCB.PlaceA
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType75实例 -/
local instance gi723x15x0:projectionType75 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {J P P' C Kv tuple2 I:Type} [Fintype J] {s b T:ℕ}
section
variable {O G:Type} {Ψ:O → Option (G × P)} (ρ:P ↪ P')
/-- 用映射定义rename -/
def rename (Ψ:O → Option (G × P)) (o:O):Option (G × P') := (Ψ o).map (Prod.map id ρ)
/-- 用存在性刻画rename -/
lemma renameIff {o:O} {g:G} {p':P'}:rename ρ Ψ o = some (g, p') ↔ ∃ p, Ψ o = some (g, p) ∧ ρ p = p' := by
  unfold rename
  rcases Ψ o with _ | ⟨g', p⟩
  · simp
  · simp only [Option.map_some, Prod.map, id, Option.some.injEq, Prod.mk.injEq]; grind
/-- 按定义得Place4 (rename ρ Ψ) -/
lemma Place4.rename (h:Place4 Ψ):Place4 (rename ρ Ψ) := by
  rintro a b ⟨g, p⟩ e e'
  obtain ⟨p, e1, rfl⟩ := (renameIff ρ).1 e
  obtain ⟨p', e2, e3A⟩ := (renameIff ρ).1 e'
  exact h _ _ _ e1 (ρ.injective e3A ▸ e2)
variable [Fintype O] (v:O → F) (g:G)
/-- 化简证重标号保持valStrictBd -/
lemma rename21 (p:P):valStrictBd (rename ρ Ψ) v (g, ρ p) = valStrictBd Ψ v (g, p) := sumEq2 fun _ => by simp [renameIff]
/-- 二进循环中valStrictBd为零 -/
lemma renameEqZero4 {p':P'} (h: ¬ ∃ p, ρ p = p'):valStrictBd (rename ρ Ψ) v (g, p') = 0 :=
  valEqZero228 fun _ e => h (((renameIff ρ).1 e).imp fun _ => And.right)
end
/-- 分类传递ValInl条件 -/
lemma ValInl.rename [Fintype P'] [Fintype C] [Fintype Kv] {ValH:(zMod T × J → C → F) → Prop}
    {Ψ:(zMod T × J → C → F) → zMod T × J → Option (zMod T × P)} (h:ValInl Kv s ValH Ψ) (ρ:P ↪ P') :
    ValInl Kv (s+card P'*(card C+card Kv)) ValH fun c => rename ρ (Ψ c) := by
  have h1 := argRelGt (f := fun (y:(J ⊕ P') × (C ⊕ Kv) → F) (i:(J ⊕ P) × (C ⊕ Kv)) => y (i.1.map id ρ, i.2))
    h fun _ => CompH.exHt _
  have h2 := mat12.loc (T := T) (smGt fun i:P' × (C ⊕ Kv) => smGt2 (ι := (J ⊕ P') × (C ⊕ Kv))
    (CompH.exHt (.inr i.1, i.2)) (CompH.exHt (.inr i.1, i.2)) (CompH.exHt (.inr i.1, i.2))
    fun u _ _ => (¬ ∃ p, ρ p = i.1) → u = 0)
  refine smArg (mat25 h1 h2) (by simp) fun x => ?_
  simp only [prodId, mul11, Sum.map_inl, Sum.map_inr, id, and_assoc, Prod.forall]
  refine propextExactsEq (and_congr_right' ⟨fun H => ⟨fun g p r => (H ..).trans (rename21 ..), fun g p r n =>
    (H ..).trans (renameEqZero4 ρ _ _ n)⟩, fun H g p r => ?_⟩)
  by_cases n: ∃ p₀, ρ p₀ = p
  · obtain ⟨p, rfl⟩ := n
    exact (H.1 ..).trans (rename21 ..).symm
  · exact (H.2 g p r n).trans (renameEqZero4 ρ _ _ n).symm
/-- 用extendGt推出sa7 -/
lemma ValInl.valGt2 [Fintype P] [Nonempty P] [Fintype I] [Nonempty I] {ValH:(zMod T × J → Option (Fin b) → F) → Prop}
    {Ψ:(zMod T × J → Option (Fin b) → F) → zMod T × J → Option (zMod T × P)} (h:ValInl Kv s ValH Ψ)
    (ε:tuple2 ↪ I × Kv):sa7 (card P*(b+1)+card I*s) fun x:zMod T → J × Fin b ⊕ (J ⊕ P) × tuple2 → F =>
      adjTop (ValH (fun o => arActA fun t => x o.1 (.inl (o.2, t))) ∧ ∀ g p v, x g (.inr (.inr p, v)) =
        valStrictBd (Ψ fun o => arActA fun t => x o.1 (.inl (o.2, t))) (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  have h1 := fun i:I => argRelGt (f := fun (y:(J × Fin b ⊕ (J ⊕ P) × tuple2) ⊕ P × Option (Fin b) → F)
    (j:(J ⊕ P) × (Option (Fin b) ⊕ Kv)) => j.2.elim
      (fun t => j.1.elim (fun a => arActA (fun t => y (.inl (.inl (a, t)))) t) fun p => y (.inr (p, t)))
      fun v => Function.extend ε (fun v' => y (.inl (.inr (j.1, v')))) 0 (i, v)) h (by
      rintro ⟨j, t | v⟩
      · rcases j with a | p
        exacts [t.rec (CompH.const 1) fun _ => CompH.exHt _, CompH.exHt _]
      · exact extendGt ε (fun v' => Sum.inl (Sum.inr (j, v'))) (i, v))
  refine smArg (cardGt7 (cardGt8 h1) (fun x g j => valStrictBd (Ψ fun o => arActA fun t => x o.1 (.inl (o.2, t)))
    (fun o => arActA (fun t => x o.1 (.inl (o.2, t))) j.2) (g, j.1)) fun x u => ?_) (by simp) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall (α := Option (Fin b))]
  constructor
  · intro H
    have H₀ := H (Classical.arbitrary I)
    refine ⟨funext₂ fun g j => (H₀.2 g j.1).1 j.2, H₀.1, fun g p v => ?_⟩
    have := ((H (ε v).1).2 g p).2 (ε v).2
    simpa only [Prod.mk.eta, ε.injective.extend_apply] using this
  · rintro ⟨rfl, h1, h2⟩ i
    refine ⟨h1, fun g p => ⟨fun _ => rfl, fun v => ?_⟩⟩
    by_cases n: ∃ v', ε v' = (i, v)
    · obtain ⟨v', e⟩ := n
      simp only [← e, ε.injective.extend_apply, h2]
    · simp [Function.extend_apply' _ _ _ n, sum32]
omit [Fintype J] in
/-- 选取ρ满足所列等式 -/
lemma pEqInl {J':Type} [Fintype J'] {R:ℕ} (h:3*card J' ≤ R) :
    ∃ ρ:PostCarrier J J' ↪ J ⊕ Fin R, ∀ p s, ρ p = .inl s → p = .inl (.inl (.inl s)) := by
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (α := (J' ⊕ J') ⊕ J') (β := Fin R) (by simp; omega)
  refine ⟨(((Equiv.sumAssoc ..).sumCongr (.refl _)).trans (Equiv.sumAssoc ..)).toEmbedding.trans
    ((Function.Embedding.refl J).sumMap r), ?_⟩
  rintro (((p | p) | p) | p) s <;> simp
/-- 选取c满足sa7 -/
theorem exLogInj {c₁:ℕ} (hM:SA6 c₁): ∃ c, ∀ (T B π q b R:ℕ), 0 < q → 0 < B → B ≤ 2^b → b ≤ T →
    q*B*2^(T/2+3) ≤ B*π → B*π ≤ 2^T → c*(Nat.log 2 q+1)*B*(B*π) ≤ q*R → R ≤ B*π →
    ∃ ψ:(zMod T × Fin B × Fin π → Fin b → F) → zMod T × Fin B × Fin π → zMod T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ:Fin B, #{o | fldNorm (k o) = γ} ≤ (π+1)*2^T) → (∀ o, fldNorm (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → fldNorm (k o) = p.1) ∧
      ∀ (Kv:Type) [Fintype Kv],
        ∃ Θ:(zMod T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → sm3,
        sa7 (c*q^2*(B*π)*(card Kv+(T+1)^4)) Θ ∧ ∀ x, (∀ γ:Fin B,
          #{o:zMod T × Fin B × Fin π | fldNorm (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π+1)*2^T) →
          (∀ o:zMod T × Fin B × Fin π, fldNorm (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = adjTop (∀ g p v, x g (.inr (.inr p, v)) = exMatFull (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  obtain ⟨c, h⟩ := eval8 hM
  refine ⟨3*c+6, fun T B π q b R hq hB hb hT h1 h2 hR hR' => ?_⟩
  obtain ⟨J', _, ValH, Ψ, a1, a2, a3⟩ := h T B π q b hq hB hb hT h1 h2
  obtain ⟨ρ, hρ⟩ := pEqInl (J := Fin B × Fin π) (J' := J') (R := R) (Nat.le_of_mul_le_mul_left (c := q)
    (by nlinarith [Nat.zero_le ((Nat.log 2 q+1)*B*(B*π))]) hq)
  let ψ := fun (k:zMod T × Fin B × Fin π → Fin b → F) o =>
    (rename ρ (Ψ fun o => arActA (k o)) o).getD (o.1, .inl o.2)
  have hψ: ∀ k:zMod T × Fin B × Fin π → Fin b → F, (∀ o, Ψ (fun o => arActA (k o)) o ≠ none) → ∀ o p,
      ψ k o = p ↔ rename ρ (Ψ fun o => arActA (k o)) o = some p := fun k hk o p => by
    obtain ⟨p', e⟩ := Option.ne_none_iff_exists'.1 (hk o)
    simp [ψ, rename, e]
  refine ⟨ψ, fun k k1A k2A => ?_, fun Kv _ => ?_⟩
  · obtain ⟨-, i, t, key⟩ := a2 k k1A k2A
    refine ⟨fun o o' e => i.rename ρ _ _ _ ((hψ k t _ _).1 e) ((hψ k t _ _).1 rfl), fun o g p e => ?_⟩
    obtain ⟨p', e1, e2⟩ := (renameIff ρ).1 ((hψ k t _ _).1 e)
    exact key o g p (hρ _ _ e2 ▸ e1)
  have finsuppStrictBd:T+1 ≤ (T+1)^4 := Nat.le_self_pow (by simp) _
  generalize (T+1)^4 = w at a3 finsuppStrictBd ⊢
  have hN:0 < B*π := lt_of_lt_of_le (by positivity) h1
  have:Nonempty (Fin B × Fin π) := Fintype.card_pos_iff.1 (by simpa using hN)
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin (card Kv/w+1) × Fin w) (by
    simpa [mul_comm] using (Nat.lt_mul_div_succ (card Kv) (show 0 < w by omega)).le)
  refine ⟨_, mat12.mono ((a3.rename ρ).valGt2 ε) ?_, fun x k1A k2A => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    have b1A:(card Kv/w+1)*w ≤ card Kv+w := by
      rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    have b2A:1 ≤ q^2 := Nat.one_le_pow _ _ hq
    generalize card Kv/w+1 = n at b1A ⊢
    generalize B*π = N, q^2 = Q, card Kv = v at b1A b2A hR' ⊢
    calc (N+R)*(b+1)+n*(c*Q*N*w+(N+R)*(b+1+w))
        ≤ Q*(2*N)*(v+w)+n*(c*Q*N*w+Q*(2*N)*(2*w)) := by
          have:N+R ≤ Q*(2*N) := le_trans (by omega) (Nat.le_mul_of_pos_left _ b2A)
          gcongr ?_ * ?_+n*(_ + ?_ * ?_) <;> omega
      _ = Q*(2*N)*(v+w)+(c+4)*Q*N*(n*w) := by ring
      _ ≤ Q*(2*N)*(v+w)+(c+4)*Q*N*(v+w) := by gcongr
      _ = (c+6)*Q*N*(v+w) := by ring
      _ ≤ _ := by gcongr; omega
  · obtain ⟨g, -, t, -⟩ := a2 (fun o t => x o.1 (.inl (o.2, t))) k1A k2A
    simp only [g, true_and, valStrictBd, exMatFull, hψ _ t]
end
end APF.DCB.PlaceA
end

/- P.M22174 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType75实例 -/
local instance gi718x19x0:projectionType75 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
/-- 选取c满足μ -/
theorem mulLeCard12: ∃ c, ∀ (J sa15 Kv:Type) [Fintype J] [Fintype sa15] [Fintype Kv] (q:ℕ), 0 < q →
    ∃ μ:(Bool × J × Option sa15 → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ:sa15 → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
      sm14 (c*q^2*card J*(card sa15+card Kv+1)) fun x:Bool × J × Option sa15 ⊕ J ⊕ Bool × J × Kv → F =>
        adjTop ((∀ a, x (.inr (.inl a)) = adjTop (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = exMatFull (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := mulLeCard7
/-- 选取c满足sa7 -/
theorem exLogInj2: ∃ c, ∀ (T B π q b R:ℕ), 0 < q → 0 < B → B ≤ 2^b → b ≤ T →
    q*B*2^(T/2+3) ≤ B*π → B*π ≤ 2^T → c*(Nat.log 2 q+1)*B*(B*π) ≤ q*R → R ≤ B*π →
    ∃ ψ:(zMod T × Fin B × Fin π → Fin b → F) → zMod T × Fin B × Fin π → zMod T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ:Fin B, #{o | fldNorm (k o) = γ} ≤ (π+1)*2^T) → (∀ o, fldNorm (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → fldNorm (k o) = p.1) ∧
      ∀ (Kv:Type) [Fintype Kv], ∃ Θ:(zMod T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → sm3,
        sa7 (c*q^2*(B*π)*(card Kv+(T+1)^4)) Θ ∧ ∀ x, (∀ γ:Fin B,
          #{o:zMod T × Fin B × Fin π | fldNorm (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π+1)*2^T) →
          (∀ o:zMod T × Fin B × Fin π, fldNorm (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = adjTop (∀ g p v, x g (.inr (.inr p, v)) = exMatFull (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) :=
  let ⟨_, h⟩ := mulLeCard12
  PlaceA.exLogInj h
/-- 验证二进循环的ArgH -/
theorem inrGt7 {T' l T:ℕ} (ε:zMod T' × zMod l ≃+ zMod T) (Q:Type) [Fintype Q] (S:zMod l → Prop) :
    ArgH (1000*(l+1)*2^l*card Q) T fun x:zMod T → zMod l × Q ⊕ Q × {j // S j} → F =>
      adjTop (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := inrGt5 ε Q S
end
end APF.DCB
end

/- P.M48178 -/
section
namespace APF.DCB.MinInfDist
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
/-- 实现projectionType75实例 -/
local instance gi689x16x0:projectionType75 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {ι κ A G Q J J' smEnd powLtPowIffRight Kv:Type} {T s:ℕ}
/-- 化简得PrA y'=PrA y -/
lemma prodEq {e:J → J'} (he:e.Injective) {y:J × ((Bool ⊕ smEnd) ⊕ Kv) → F} {y':J' × ((Bool ⊕ powLtPowIffRight) ⊕ Kv) → F}
    (h0: ∀ j, y' (j, .inl (.inl true)) = 1 → ∃ i, e i = j)
    (h1: ∀ j b, y' (e j, .inl (.inl b)) = y (j, .inl (.inl b))) (h2: ∀ j k, y' (e j, .inr k) = y (j, .inr k))
    (h3: ∀ i j, (∀ k, y' (e i, .inl (.inr k)) = y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y (j, .inl (.inr k))):PrA y' = PrA y := by
  refine (prod6 (K := Unit) (I := fun _ => J) (fun _ => y) y' (fun _ => e) (fun j a => ?_) fun _ i _ =>
    ⟨h1 i, h2 i, fun _ _ _ => rfl, fun j _ => ⟨fun h => he h, h3 i j⟩⟩).trans (by simp)
  obtain ⟨i, rfl⟩ := h0 j a
  exact ⟨(), i, (h1 i _).symm.trans a, rfl⟩
/-- 通过extend构造extend2 -/
def extend2 (e:J → J') (e':smEnd → powLtPowIffRight) (y:J × ((Bool ⊕ smEnd) ⊕ Kv) → F):J' × ((Bool ⊕ powLtPowIffRight) ⊕ Kv) → F :=
  Function.extend (Prod.map e (Sum.map (Sum.map id e') id)) y 0
section
variable {e:J → J'} {e':smEnd → powLtPowIffRight} {y y':J × ((Bool ⊕ smEnd) ⊕ Kv) → F}
/-- 核对extend2与y相等 -/
lemma extend3 (he:e.Injective) (heAux:e'.Injective) (j t) :
    extend2 e e' y (e j, Sum.map (Sum.map id e') id t) = y (j, t) :=
  (he.prodMap ((Function.injective_id.sumMap heAux).sumMap Function.injective_id)).extend_apply y 0 (j, t)
/-- 反证得∃i,e i=j -/
lemma jE11 {j} (h:extend2 e e' y (j, .inl (.inl true)) = 1): ∃ i, e i = j := by
  by_contra n
  rw [extend2, Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => n ⟨p.1, congrArg Prod.fst hp⟩] at h
  exact zero_ne_one h
/-- 用量化式刻画extend2 -/
lemma extendIffInl (he:e.Injective) (heAux:e'.Injective) (i j) :
    (∀ k, extend2 e e' y (e i, .inl (.inr k)) = extend2 e e' y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y' (j, .inl (.inr k)) := by
  refine ⟨fun h k => (extend3 he heAux i (.inl (.inr k))).symm.trans ((h _).trans (extend3 he heAux j (.inl (.inr k)))),
    fun h k => ?_⟩
  by_cases q: ∃ t, e' t = k
  · obtain ⟨t, rfl⟩ := q
    exact (extend3 he heAux i (.inl (.inr t))).trans ((h _).trans (extend3 he heAux j (.inl (.inr t))).symm)
  · have z: ∀ (y:J × ((Bool ⊕ smEnd) ⊕ Kv) → F) i, extend2 e e' y (i, .inl (.inr k)) = 0 := fun y i =>
      Function.extend_apply' _ _ _ (by
        rintro ⟨⟨j, (b | t) | t⟩, h⟩ <;> simp at h
        exact q ⟨t, h.2⟩)
    rw [z, z]
end
/-- 逐项得SmCard4 1 0 1 f g -/
lemma inrLog {f:(zMod T → ι → F) → sm3} {g:(zMod T → κ → F) → sm3} (r:(ι ⊕ Unit → F) → κ → F)
    (hr: ∀ k, CompH (r · k)) (h: ∀ x, f x = g fun h => r (Sum.elim (x h) 0)):SmCard4 1 0 1 f g := by
  have z:CompH fun x:ι ⊕ Unit → F => x (.inr ()) := .exHt _
  refine ⟨Unit, inferInstance, _, r, by simp, StarCastGtH.detLog (smGt2 z z z fun a _ _ => a = 0),
    fun x => SignExacts.inlMemInr fun _ => SignExacts.adjTop _, hr, fun x => ?_⟩
  refine (h x).trans ((sum4 (0:zMod T → Unit → F) fun u => g fun h => r (Sum.elim (x h) (u h))).symm.trans ?_)
  refine sum_congr rfl fun u _ => ?_
  rw [prodId]
  exact congrArg (· * _) (propextExactsEq (by simp [funext_iff, Unique.forall_iff]))
variable [Fintype Q] [Fintype J] [Fintype J'] [Fintype smEnd] [Fintype powLtPowIffRight]
/-- 构造SmCard4所需见证 -/
lemma embCardLe2 (hJA:card J ≤ card J') (hK:card smEnd ≤ card powLtPowIffRight) :
    SmCard4 1 0 1 (sm87 (T := T) (Q := Q) (J := J) (smEnd := smEnd) (Kv := Kv))
      (sm87 (Q := Q) (J := J') (smEnd := powLtPowIffRight) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hJA
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le hK
  refine inrLog (fun x p => extend2 e e' (fun o => x (.inl (p.1, o))) p.2) (fun p => extendGt _ _ _) fun x => ?_
  refine prod_congr rfl fun g _ => prod_congr rfl fun q _ =>
    (prodEq (y' := extend2 e e' fun o => x g (q, o)) e.injective (fun j => jE11) ?_ ?_ ?_).symm
  · exact fun j b => extend3 e.injective e'.injective j (.inl (.inl b))
  · exact fun j k => extend3 e.injective e'.injective j (.inr k)
  · exact extendIffInl e.injective e'.injective
omit [Fintype smEnd] in
/-- 构造SmCard4所需见证 -/
lemma embCardLe4 (hJA:card J ≤ card J') :
    SmCard4 1 0 1 (sm93 (T := T) (J := J) (smEnd := smEnd) (Kv := Kv)) (sm93 (J := J') (smEnd := smEnd) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hJA
  have he := e.injective
  have hi:Function.Injective (id:smEnd → smEnd) := Function.injective_id
  refine inrLog (fun x => extend2 e id fun o => x (.inl o)) (fun p => extendGt _ _ _) fun x => ?_
  refine (prodEq (e := Prod.map id e) (Function.injective_id.prodMap he) (fun j a => ?_) ?_ ?_ ?_).symm
  · obtain ⟨i, h⟩ := jE11 a
    exact ⟨(j.1, i), Prod.ext rfl h⟩
  · exact fun j b => extend3 he hi j.2 (.inl (.inl b))
  · exact fun j k => extend3 he hi j.2 (.inr k)
  · exact fun i j => extendIffInl (y := x i.1) (y' := x j.1) he hi i.2 j.2
/-- 构造SmCard4所需见证 -/
lemma prodGt20 [Fintype A] [Fintype G] {f:(ι → F) → sm3} {g:(κ → F) → sm3} {L:(ι ⊕ A → F) → sm3}
    (r:(ι ⊕ A → F) → G → κ → F) (hL:sm14 s L) (sg: ∀ x, SignExacts (L x)) (hr: ∀ n k, CompH (r · n k))
    (h: ∀ x, f x = ∑ a, L (Sum.elim x a) * ∏ n, g (r (Sum.elim x a) n)) :
    SmCard4 (card Q*s) 0 (card Q*card A) (fun x:zMod T → Q × ι → F => ∏ h, ∏ q, f fun p => x h (q, p))
      fun y:zMod T → (Q × G) × κ → F => ∏ h, ∏ q, g fun p => y h (q, p) := by
  let res:Q → ι ⊕ A → Q × ι ⊕ Q × A := fun q => Sum.map (q, ·) (q, ·)
  have e: ∀ (x:Q × ι → F) (u:Q × A → F) q, (fun i => Sum.elim x u (res q i)) =
      Sum.elim (fun p => x (q, p)) fun p => u (q, p) := fun x u q => funext (by rintro (i | i) <;> rfl)
  refine ⟨Q × A, inferInstance, _, fun x p => r (fun i => x (res p.1.1 i)) p.1.2 p.2, by simp,
    StarCastGtH.detLog (smGtProd fun q => smGt5 hL (res q)), fun x => SignExacts.inlMemInr fun _ => SignExacts.inlMemInr fun _ => sg _,
    fun p => (hr _ _).suppAlg _, fun x => ?_⟩
  simp only [e, h, Fintype.prod_prod_type, ← prod_mul_distrib]
  let Ψ:zMod T → Q → (A → F) → sm3 := fun h q a =>
    L (Sum.elim (fun p => x h (q, p)) a) * ∏ n, g (r (Sum.elim (fun p => x h (q, p)) a) n)
  refine (prod_congr rfl fun h _ => ?_).trans (sum8 fun h (u:Q × A → F) => ∏ q, Ψ h q fun p => u (q, p)).symm
  exact (sum8 (Ψ h)).symm.trans (sum10 fun u => ∏ q, Ψ h q (u q)).symm
end
end APF.DCB.MinInfDist
end

/- P.M76823 -/
section
namespace APF.DCB.MinInfDist
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
/-- 实现projectionType75实例 -/
local instance gi698x16x0:projectionType75 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {T η:ℕ} {ι smEnd Kv:Type}
/-- 把card值写成二的幂 -/
lemma cardEqPow10:card (encodeElim2 T η) = 2^T*2^η := by simp
/-- 将card值化为2*(2^T*2^η) -/
lemma cardEqPow16:card (encodeElim T η) = 2*(2^T*2^η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin]
  ring
namespace MatZeroLocus
variable (G:MatZeroLocus T η) {m:(ι → F) → encodeElim2 T η → zMod η}
/-- 二进循环中传递CompH条件 -/
lemma elimBindGt (hm: ∀ i t, CompH (m · i t)) (s i t):CompH fun x => G.elimBind s (m x) i t :=
  (hm i t).map (· + G.zRange s i.1 t)
/-- 化简传递CompH条件 -/
lemma midGt [Nonempty ι] (hm: ∀ i t, CompH (m · i t)) (i t):CompH fun x => G.mid (m x) i t := by
  simp only [mid7]
  exact CompH.diteTrueFalseGt (fun _ => hm i _) fun _ => .const _
/-- 由cond构造starE -/
def starE (col:(encodeElim2 T η → zMod T) → encodeElim2 T η → zMod η) (s:Bool):encodeElim2 T η → zMod η :=
  cond s (col (G.mid (col Prod.fst))) (col Prod.fst)
/-- 选取函数m满足G.SrLam -/
lemma smGtValBd (hc:CardCol) (smEnd:Type) [Fintype smEnd] (hT:5 ≤ T) (hη:η ≤ T) :
    ∃ m:(encodeElim2 T η → Bool ⊕ smEnd → F) → Bool → encodeElim2 T η → zMod η, (∀ c, rangeRenaming c → G.SrLam c (m c)) ∧
    ∀ (ι:Type) (c:(ι → F) → encodeElim2 T η → Bool ⊕ smEnd → F) (o:(ι → F) → Bool → encodeElim T η → Option (Bool × Fin η) → F),
      (∀ j t, CompH (c · j t)) → (∀ s p t, CompH (o · s p t)) →
      sm14 (10^16*(2^T*2^η)*(card smEnd+T)^5) fun x => adjTop (o x = G.valBd20 (c x) (m (c x)) ∧ rangeRenaming (c x)) := by
  have hJA:2^T*2^η ≤ 2^(2*T) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨col, h1, h2⟩ := exColSm hc (encodeElim2 T η) smEnd (Fin T) (σ := 2*T) (η := η) (cardEqPow10.trans_le hJA) (by omega)
  have ok: ∀ c, rangeRenaming c → G.SrLam c (G.starE (col c)) := fun c h => by
    have n0 := (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
    refine ⟨?_, ?_⟩ <;> rintro (_ | _)
    exacts [(h2 c _ h).1, (h2 c _ h).1, n0, (h2 c _ h).2 _ (midBind n0)]
  refine ⟨fun c => G.starE (col c), ok, fun ι c o lc lo => ?_⟩
  have:Nonempty ι := ⟨(lo true (0, 0, 0) none).choose⟩
  let B := Option Bool × encodeElim2 T η × Fin η
  have lb: ∀ b j t, CompH fun x:ι ⊕ B → F => x (.inr (b, j, t)) := fun _ _ _ => .exHt _
  have hInl10: ∀ j t, CompH fun x:ι ⊕ B → F => c (fun i => x (.inl i)) j t := fun j t => (lc j t).suppAlg Sum.inl
  let m:(ι ⊕ B → F) → Bool → encodeElim2 T η → zMod η := fun x s j t => x (.inr (some s, j, t))
  have leCiSupBddAboveRangeLe: ∀ s j t, CompH fun x => G.numSpan (m x) s j t := by
    rintro (_ | _) j t
    exacts [.const _, G.midGt (lb _) j t]
  have lp: ∀ (s:Bool) (j:encodeElim2 T η) t, CompH fun x => cond s (G.elimBind false (m x false) j) j.2 t := by
    rintro (_ | _) j t
    exacts [.const _, G.elimBindGt (lb _) _ j t]
  have hM:3*(2^T*2^η) ≤ 2^(2*T+2) := by rw [pow_add]; omega
  refine sm27 (smGt6 (smGt3 (smGt3
    (smGt fun s:Bool => h1 _ _ (fun x => G.numSpan (m x) s) (fun x => m x s) hInl10 (leCiSupBddAboveRangeLe s) (lb (some s)))
    (smGtLab (b := 10*(card smEnd+T)) (lab := fun x => G.elimBind true (m x true)) hInl10 (G.elimBindGt (lb _) _)
      (lb none) (cardEqPow10.le.trans (by omega)) hM (by simp; omega)))
    (smGt fun s:Bool => smGtAct2 (b := 10*(card smEnd+T)) (ν := fun x => G.evalEqUniv (c fun i => x (.inl i)) (m x) s)
      (val := fun x i => condExacts (cond s (G.elimBind false (m x false) i) i.2) fun t => x (.inr (none, i, t))) elimInjective
      (fun j => hInl10 j (.inl true)) (fun j => elimInjGt (leCiSupBddAboveRangeLe s j) (hInl10 j _) (G.elimBindGt (lb _) s j))
      (fun j => condExactsGt (lp s j) (lb none j)) (fun p t => (lo s p t).suppAlg Sum.inl)
      ((congrArg₂ (· + ·) cardEqPow10 cardEqPow16).le.trans (by omega)) hM (by simp; omega)))
    (fun x p => p.1.elim (lead (c x) (G.elimBind true (G.starE (col (c x)) true)) p.2.1 p.2.2)
      fun s => G.starE (col (c x)) s p.2.1 p.2.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, repr2]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, e3A⟩
      have e:m (Sum.elim x b) = G.starE (col (c x)) := by
        have e0:m (Sum.elim x b) false = col (c x) Prod.fst := e1 false
        funext s
        cases s
        · exact e0
        · exact (e1 true).trans (congrArg (fun y => col (c x) (G.mid y)) e0)
      rw [e] at e2 e3A
      refine ⟨funext ?_, funext fun s => ?_, h⟩
      · rintro ⟨_ | s, j, t⟩
        exacts [congrFun₂ e2 j t, congrFun₃ e s j t]
      · simpa only [valBd20, ← e2] using (actIffOut injElimInj ((ok _ h).rowInj s)).1 (e3A s)
    · rintro ⟨rfl, e, h⟩
      refine ⟨⟨?_, rfl, h⟩, fun s => (actIffOut injElimInj ((ok _ h).rowInj s)).2 (congrFun e s)⟩
      rintro (_ | _) <;> rfl
  · simp only [B, Fintype.card_prod (Option Bool), Fintype.card_prod (encodeElim2 T η), cardEqPow10, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_option]
    have a1:(card smEnd+T+2*T+1)^5 ≤ (4*(card smEnd+T))^5 := Nat.pow_le_pow_left (by omega) 5
    have a2:(card smEnd+T)^3 ≤ (card smEnd+T)^5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3:η ≤ (card smEnd+T)^5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card smEnd+T)^5 = y, (card smEnd+T)^3 = z, (card smEnd+T+2*T+1)^5 = w,
      2^T*2^η = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]
end MatZeroLocus
end
end APF.DCB.MinInfDist
end

/- P.M59099 -/
section
namespace APF.DCB.MinInfDist
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
/-- 实现projectionType75实例 -/
local instance gi693x16x0:projectionType75 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {smEnd Kv:Type} {η:ℕ}
/-- 取ValVal为zMod η×zMod η -/
abbrev ValVal (η:ℕ) := zMod η × zMod η
/-- 取sm25为zMod η×F×zMod η -/
abbrev sm25 (η:ℕ) := zMod η × F × zMod η
/-- 用幂律得card (ValVal η)=2^(2*η) -/
lemma cardEqPow17:card (ValVal η) = 2^(2*η) := by simp [two_mul, pow_add]
/-- 环化简得card (sm25 η)=2*2^(2*η) -/
lemma cardEqPow13:card (sm25 η) = 2*2^(2*η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin, two_mul η, pow_add]
  ring
/-- 由i.1构造evalEqUniv -/
def evalEqUniv (c:ValVal η → Bool ⊕ smEnd → F) (m:ValVal η → zMod η) (i:ValVal η):sm25 η := (i.1, inlSubDep c i, m i)
/-- 由valStrictBd构造valBd20 -/
def valBd20 (c:ValVal η → Bool ⊕ smEnd → F) (m:ValVal η → zMod η):sm25 η → Option (Bool × Fin η) → F :=
  valStrictBd (AppD c) (evalEqUniv c m) fun i => elim40 (condExacts i.2 (lead c Prod.fst i))
/-- 由同余性得i=j -/
lemma rowInj {c:ValVal η → Bool ⊕ smEnd → F} {m:ValVal η → zMod η} (h:NameKind c Prod.fst m) (i j:ValVal η) (a:AppD c i)
    (b:AppD c j) (e:evalEqUniv c m i = evalEqUniv c m j):i = j :=
  h i j a b (congrArg (·.1) e) (congrArg (·.2.1) e) (congrArg (·.2.2) e)
/-- 用u刻画valBd20 -/
lemma elimE7 {V:Type} [Zero V] {c:ValVal η → Bool ⊕ smEnd → F} {m:ValVal η → zMod η} (h:rangeRenaming c)
    (hm: ∀ i, AppD c i → m (subDep c i) = m i) (hn:NameKind c Prod.fst m) (v:ValVal η → V) (u:sm25 η → V) :
    ((∀ s, valBd20 c m s none ≠ 1 → u s = 0) ∧
      (∀ μ:zMod η, InlInl (fun n:zMod η ⊕ F × zMod η =>
          Sum.elim (fun _ => 0) (fun n => valBd20 c m (n.2, n.1, μ) none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (fun _ => 0) fun n t => valBd20 c m (n.2, n.1, μ) (some (true, t)))
        (Sum.elim (fun _ => 0) fun n => u (n.2, n.1, μ))) ∧
      ∀ a:zMod η, InlInl (fun n => Sum.elim (fun n => c (a, n) (.inl true)) (fun n => valBd20 c m (a, n) none) n = 1)
        (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => valBd20 c m (a, n) (some (false, t)))
        (Sum.elim (fun n => v (a, n)) fun n => u (a, n))) ↔
    u = valStrictBd (AppD c) (evalEqUniv c m) v ∧ ∀ i, AppD c i → v i = v (subDep c i) := by
  have fl: ∀ s, valBd20 c m s none = 1 ↔ ∃ i, AppD c i ∧ evalEqUniv c m i = s := iffUnfold (r := none) fun _ => rfl
  have polyA: ∀ i, AppD c i → valBd20 c m (evalEqUniv c m i) = elim40 (condExacts i.2 (lead c Prod.fst i)) := fun i a =>
    diteEqLeftEqRightEq (rowInj hn) a
  rw [subDepE h m Prod.fst Prod.fst, cardFacE (ac := AppD c) Prod.fst Prod.snd fun i => (inlSubDep c i, m i),
    valEqZero74 (rowInj hn)]
  · simp only [ne_eq, fl]
    constructor
    · rintro ⟨z, e1, e2⟩
      exact ⟨⟨fun i a => (e2 i a).symm, z⟩, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (subDep4 h a)).symm)⟩
    · rintro ⟨⟨e2, z⟩, e1⟩
      exact ⟨z, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (subDep4 h a)).symm), fun i a => (e2 i a).symm⟩
  · exact fun g n => ⟨fun a => ⟨(g, n), a, rfl, rfl⟩, by rintro ⟨i, a, rfl, rfl⟩; exact a⟩
  · exact fun g n => (fl _).trans (by simp only [evalEqUniv, Prod.ext_iff])
  · exact fun i a => funext fun t => congrFun (polyA i a) (some (false, t))
  · exact fun i j _ _ e e' => Prod.ext e e'
  · exact fun g n => (fl _).trans (exists_congr fun i => by simp only [evalEqUniv, Prod.ext_iff]; tauto)
  · exact hm
  · exact fun i a => funext fun t => congrFun (polyA i a) (some (true, t))
  · exact fun i j a b e r g => hn i j a b g r e
variable [Fintype smEnd] [Fintype Kv]
/-- 选取col满足各项条件 -/
lemma smGtValBd2 (hc:CardCol) (smEnd:Type) [Fintype smEnd] (η:ℕ): ∃ col:(ValVal η → Bool ⊕ smEnd → F) → ValVal η → zMod η,
    (∀ c, rangeRenaming c → (∀ i, AppD c i → col c (subDep c i) = col c i) ∧ NameKind c Prod.fst (col c)) ∧
    ∀ (ι:Type) (c:(ι → F) → ValVal η → Bool ⊕ smEnd → F) (o:(ι → F) → sm25 η → Option (Bool × Fin η) → F),
      (∀ j t, CompH (c · j t)) → (∀ s t, CompH (o · s t)) →
      sm14 (3*10^14*2^(2*η)*(card smEnd+η+1)^5) fun x => adjTop (o x = valBd20 (c x) (col (c x)) ∧ rangeRenaming (c x)) := by
  have hJA:card (ValVal η) = 2^(2*η) := cardEqPow17
  obtain ⟨col, h1, h2⟩ := exColSm hc (ValVal η) smEnd (Fin η) (σ := 2*η) (η := η) hJA.le (by omega)
  have h3 := fun c (h:rangeRenaming c) => (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
  refine ⟨fun c => col c Prod.fst, fun c h => ⟨(h2 c _ h).1, h3 c h⟩, fun ι c o lc lo => ?_⟩
  have:Nonempty ι := ⟨(lo (0, 0, 0) none).choose⟩
  have lb: ∀ b j t, CompH fun x:ι ⊕ Bool × ValVal η × Fin η → F => x (.inr (b, j, t)) := fun _ _ _ => .exHt _
  have hInl10: ∀ j t, CompH fun x:ι ⊕ Bool × ValVal η × Fin η → F => c (fun i => x (.inl i)) j t :=
    fun j t => (lc j t).suppAlg Sum.inl
  have hM:3*2^(2*η) ≤ 2^(2*η+2) := by rw [pow_add]; omega
  refine sm27 (smGt6 (smGt3 (smGt3 (h1 _ _ (fun _ => Prod.fst) _ hInl10 (fun _ _ => .const _) (lb false))
    (smGtLab (M := 3*2^(2*η)) (b := 9*(card smEnd+η+1)) (lab := fun _ => Prod.fst) hInl10 (fun _ _ => .const _)
      (lb true) (cardEqPow17.le.trans (by omega)) hM (by simp; omega)))
    (smGtAct2 (M := 3*2^(2*η)) (b := 9*(card smEnd+η+1))
      (ν := fun x => evalEqUniv (c fun i => x (.inl i)) fun j t => x (.inr (false, j, t)))
      (val := fun x i => condExacts i.2 fun t => x (.inr (true, i, t))) elimInjective (fun j => hInl10 j (.inl true))
      (fun j => elimInjGt (fun _ => .const _) (hInl10 j _) (lb false j)) (fun j => condExactsGt (fun _ => .const _) (lb true j))
      (fun s t => (lo s t).suppAlg Sum.inl) ((congrArg₂ (· + ·) cardEqPow17 cardEqPow13).le.trans (by omega)) hM (by simp; omega)))
    (fun x p => cond p.1 (lead (c x) Prod.fst p.2.1 p.2.2) (col (c x) Prod.fst p.2.1 p.2.2)) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, repr2]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, e3A⟩
      rw [e1, actIffOut injElimInj (rowInj (h3 _ h))] at e3A
      refine ⟨funext ?_, ?_, h⟩
      · rintro ⟨_ | _, j, t⟩
        exacts [congrFun₂ e1 j t, congrFun₂ e2 j t]
      · simpa only [valBd20, ← e2] using e3A
    · rintro ⟨rfl, e, h⟩
      exact ⟨⟨rfl, rfl, h⟩, (actIffOut injElimInj (rowInj (h3 _ h))).2 e⟩
  · simp only [Fintype.card_prod (Bool), Fintype.card_prod (ValVal η), hJA, Fintype.card_bool, Fintype.card_fin]
    have a1:(card smEnd+η+2*η+1)^5 ≤ (3*(card smEnd+η+1))^5 := Nat.pow_le_pow_left (by omega) 5
    have a2:(card smEnd+η+1)^3 ≤ (card smEnd+η+1)^5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3:η ≤ (card smEnd+η+1)^5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card smEnd+η+1)^5 = y, (card smEnd+η+1)^3 = z, (card smEnd+η+2*η+1)^5 = w,
      2^(2*η) = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]
/-- 由sm25构造roleA -/
abbrev roleA (η:ℕ) (Kv:Type) := sm25 η × (Option (Bool × Fin η) ⊕ Kv)
/-- 由cond构造isAlgMidFld3 -/
def isAlgMidFld3 (x:ValVal η × ((Bool ⊕ smEnd) ⊕ Kv) ⊕ roleA η Kv → F) (p:Bool × zMod η) :
    (zMod η ⊕ F × zMod η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
  cond p.1
    (elimH (Sum.elim (fun _ => 0) fun n => x (.inr ((n.2, n.1, p.2), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim (fun _ => 0) fun n t => x (.inr ((n.2, n.1, p.2), .inl (some (true, t)))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((n.2, n.1, p.2), .inr k))))
    (elimH (Sum.elim (fun n => x (.inl ((p.2, n), .inl (.inl true)))) fun n => x (.inr ((p.2, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => x (.inr ((p.2, n), .inl (some (false, t)))))
      (Sum.elim (fun n k => x (.inl ((p.2, n), .inr k))) fun n k => x (.inr ((p.2, n), .inr k))))
omit [Fintype smEnd] [Fintype Kv] in
/-- 用exHt推出CompH -/
lemma inrInlGt3 (p n):CompH fun x:ValVal η × ((Bool ⊕ smEnd) ⊕ Kv) ⊕ roleA η Kv → F => isAlgMidFld3 x p n := by
  have:Nonempty (ValVal η × ((Bool ⊕ smEnd) ⊕ Kv) ⊕ roleA η Kv) := ⟨.inr ((0, 0, 0), .inl none)⟩
  rcases p with ⟨_ | _, a⟩ <;> refine elimGt ?_ ?_ ?_ ?_ n <;> rintro (j | j) <;> intros <;>
    first | exact .exHt _ | exact .const _
/-- 选取L满足sm14 -/
lemma smEqElim (hc:CardCol) (smEnd Kv:Type) [Fintype smEnd] [Fintype Kv] (η:ℕ) :
    ∃ L:(ValVal η × ((Bool ⊕ smEnd) ⊕ Kv) ⊕ roleA η Kv → F) → sm3,
      sm14 (3*10^14*2^(2*η)*(card smEnd+η+1)^5+2*2^(2*η)*card Kv) L ∧ (∀ x, SignExacts (L x)) ∧
      ∀ x, PrA x = ∑ a, L (Sum.elim x a) * ∏ p, PrA (isAlgMidFld3 (Sum.elim x a) p) := by
  obtain ⟨col, h1, h2⟩ := smGtValBd2 hc smEnd η
  refine ⟨_, sm27 (smGt3 (h2 _ (fun x j t => x (.inl (j, .inl t))) (fun x s t => x (.inr (s, .inl t)))
    (fun _ _ => .exHt _) fun _ _ => .exHt _) (smGt fun s:sm25 η => smGt fun k:Kv => smGt2
      (.exHt (.inr (s, .inl none))) (.exHt (.inr (s, .inr k))) (.exHt (.inr (s, .inr k))) fun a b _ => a ≠ 1 → b = 0))
    (by rw [cardEqPow13, mul_one]), fun x => SignExacts.adjTop _, fun x => ?_⟩
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, isAlgMidFld3, Bool.cond_true, Bool.cond_false, elimE, prodId,
    mul11, rangeRenaming2 x, Sum.elim_inl, Sum.elim_inr]
  generalize hc:(fun j t => x (j, .inl t)) = c
  simp only [congrFun₂ hc]
  let v:ValVal η → Kv → F := fun i k => x (i, .inr k)
  refine (smSmGt5.sumEqP (fun p => p.2.elim (valBd20 c (col c) p.1) (valStrictBd (AppD c) (evalEqUniv c (col c)) v p.1)) fun a => ?_).symm
  have key := fun h:rangeRenaming c => elimE7 h (h1 c h).1 (h1 c h).2 v fun s k => a (s, .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z⟩, H⟩
    simp only [congrFun₂ e] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s n => funext fun k => z s k n, H⟩
    refine ⟨funext ?_, h, e2⟩
    rintro ⟨s, t | k⟩
    exacts [congrFun₂ e s t, congrFun₂ e1 s k]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H⟩ := (key h).2 ⟨rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun s k n => congrFun (z s n) k⟩, H⟩
/-- 构造SmCard4所需见证 -/
theorem cardSm4 (hc:CardCol) (T η:ℕ) (Q J smEnd Kv:Type) [Fintype Q] [Fintype J] [Fintype smEnd] [Fintype Kv]
    (hJA:card J ≤ 2^(2*η)) :
    SmCard4 (10^15*card Q*2^(2*η)*(card Kv+(card smEnd+η+1)^5)) 0
      (20*card Q*2^(2*η)*(card Kv+card smEnd+η+1)) (sm87 (T := T) (Q := Q) (J := J) (smEnd := smEnd) (Kv := Kv))
      (sm87 (Q := Q × Bool × zMod η) (J := Fin 3 × zMod η) (smEnd := Fin η) (Kv := Kv)) := by
  rcases isEmpty_or_nonempty Q with _ | _
  · exact ⟨Empty, inferInstance, _, fun _ p => isEmptyElim p.1.1, by simp, StarCastGtH.detLog oneGt,
      fun x => SignExacts.inlMemInr fun _ => SignExacts.ackMem, fun p => isEmptyElim p.1.1, fun x => by simp [sm87]⟩
  obtain ⟨L, l1, l2A, expLeNorm⟩ := smEqElim hc smEnd Kv η
  have H := ((embCardLe2 (T := T) (Q := Q) (Kv := Kv) (hJA.trans cardEqPow17.ge) (le_refl (card smEnd))).trans
    (prodGt20 isAlgMidFld3 l1 l2A inrInlGt3 expLeNorm)).trans
    (embCardLe2 (Q := Q × Bool × zMod η) (J' := Fin 3 × zMod η) (powLtPowIffRight := Fin η) (by simp; omega) le_rfl)
  have hq:1 ≤ card Q := Fintype.card_pos
  have hn:1 ≤ 2^(2*η) := Nat.one_le_two_pow
  have hy:1 ≤ (card smEnd+η+1)^5 := Nat.one_le_pow _ _ (by omega)
  refine H.mono ?_ le_rfl ?_
  · generalize (card smEnd+η+1)^5 = y, 2^(2*η) = n, card Q = q, card Kv = v at *
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hq hn) hy, Nat.zero_le (q*n*v)]
  · rw [Fintype.card_prod, cardEqPow13]
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    generalize 2^(2*η) = n, card Q = q, card Kv = v, card smEnd = τ at *
    nlinarith [Nat.mul_le_mul hq hn, Nat.zero_le (q*n*v), Nat.zero_le (q*n*τ), Nat.zero_le (q*n*η)]
end
end APF.DCB.MinInfDist
end

/- P.M14036 -/
section
namespace APF.DCB.MinInfDist
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
/-- 实现projectionType75实例 -/
local instance gi691x15x0:projectionType75 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {T η:ℕ} {smEnd Kv:Type}
/-- 按两类分支定义zModInl3 -/
abbrev zModInl3 (η:ℕ) (Kv:Type) := (Bool × Bool × F × zMod η) × (Option (Bool × Fin η) ⊕ Kv)
/-- 由zMod构造inl40 -/
abbrev inl40 (η:ℕ) (smEnd Kv:Type) := zMod η × ((Bool ⊕ smEnd) ⊕ Kv) ⊕ zModInl3 η Kv
/-- 由zMod构造inl36 -/
abbrev inl36 (η:ℕ) (smEnd:Type) := zMod η × (Bool ⊕ smEnd) ⊕ Bool × (F × zMod η) × Option (Bool × Fin η)
/-- 用映射定义inl45 -/
def inl45:inl36 η smEnd → inl40 η smEnd Kv :=
  Sum.map (fun p => (p.1, .inl p.2)) fun p => ((p.1, false, p.2.1), .inl p.2.2)
/-- 用向量定义elimInl10 -/
def elimInl10 (x:inl40 η smEnd Kv → F):Fin 3 → ((F × zMod η) ⊕ F × zMod η) × ((Bool ⊕ Option (Fin η)) ⊕ Kv) → F :=
  ![elimH (Sum.elim (fun n => if n.1 = 0 then x (.inl (n.2, .inl (.inl true))) else 0)
            fun n => x (.inr ((false, false, n), .inl none))) (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim encodeBd2 fun n => encodeBd2 (0, fun t => x (.inr ((false, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inl (n.2, .inr k))) fun n k => x (.inr ((false, false, n), .inr k))),
    elimH (Sum.elim (fun n => x (.inr ((false, true, n), .inl none))) fun n => x (.inr ((true, false, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim encodeBd2 fun n => encodeBd2 (n.1, fun t => x (.inr ((true, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inr ((false, true, n), .inr k))) fun n k => x (.inr ((true, false, n), .inr k))),
    elimH (Sum.elim (fun _ => 0) fun n => x (.inr ((true, true, n), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim encodeBd2 fun n => encodeBd2 (0, fun t => x (.inr ((true, true, n), .inl (some (true, t))))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((true, true, n), .inr k)))]
/-- 用exHt推出CompH -/
lemma elimInlGt (q p):CompH fun x:inl40 η smEnd Kv → F => elimInl10 x q p := by
  have:Nonempty (inl40 η smEnd Kv) := ⟨.inr ((true, true, 0, 0), .inl none)⟩
  fin_cases q <;> refine elimGt ?_ ?_ ?_ ?_ p <;> rintro (j | j) <;>
    first
    | exact .exHt _
    | exact .const _
    | exact CompH.diteTrueFalseGt (fun _ => .exHt _) fun _ => .const _
    | exact fun _ => .exHt _
    | exact fun _ => .const _
    | (rintro (_ | t); exacts [.const _, .exHt _])
variable [Fintype smEnd] [Fintype Kv]
/-- 定义InrInlH3 -/
def InrInlH3 (G:MatZeroLocus T η) (y:zMod T × inl40 η smEnd Kv → F):Prop := ∀ (s:Bool) (n:F × zMod η),
  (∀ k, y (0, .inr ((s, false, n), .inl none)) ≠ 1 → y (0, .inr ((s, false, n), .inr k)) = 0) ∧
    ∀ r, y (0, .inr ((s, true, n), r)) = y (G.mvPPoly2 s n.2, .inr ((s, false, n), r))
omit [Fintype smEnd] in
/-- 用le_of_eq推出sm14 -/
lemma smCard15 (G:MatZeroLocus T η) :
    sm14 (4*2^η*(2*card Kv+2*η+1)) fun y:zMod T × inl40 η smEnd Kv → F => adjTop (InrInlH3 G y) := by
  refine sm27 (smGt fun s => smGt fun n => smGt3
    (smGt fun k => smGt2 (.exHt _) (.exHt _) (.exHt (0, .inr ((s, false, n), .inl none))) fun a b _ => a ≠ 1 → b = 0)
    (smGt fun r => smGt2 (.exHt _) (.exHt _) (.exHt (0, .inr ((s, false, n), .inl none))) fun a b _ => a = b)) ?_
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)
omit [Fintype smEnd] in
/-- 验证积满足sm93 -/
lemma inlGtElimInl (G:MatZeroLocus T η) (m:(encodeElim2 T η → Bool ⊕ smEnd → F) → Bool → encodeElim2 T η → zMod η) (ok: ∀ c, rangeRenaming c → G.SrLam c (m c))
    (x:zMod T → zMod η × ((Bool ⊕ smEnd) ⊕ Kv) → F):sm93 x = ∑ u:zMod T → zModInl3 η Kv → F,
      (adjTop ((fun s (p:encodeElim T η) t => u p.1 ((s, false, p.2), .inl t)) =
          G.valBd20 (fun j t => x j.1 (j.2, .inl t)) (m fun j t => x j.1 (j.2, .inl t)) ∧
          rangeRenaming fun (j:encodeElim2 T η) t => x j.1 (j.2, .inl t)) *
        ∏ g, adjTop (InrInlH3 G fun p => Sum.elim (x (g+p.1)) (u (g+p.1)) p.2)) *
      sm87 fun g p => elimInl10 (Sum.elim (x g) (u g)) p.1 p.2 := by
  simp only [sm93, sm87, rangeRenaming2 fun p:encodeElim2 T η × _ => x p.1.1 (p.1.2, p.2), Fin.prod_univ_three, elimInl10, Matrix.cons_val,
    elimE, prodId, mul11, InrInlH3, Sum.elim_inl, Sum.elim_inr, add_zero, forall_and]
  generalize hc:(fun (j:encodeElim2 T η) t => x j.1 (j.2, .inl t)) = c
  have hc': ∀ g j t, x g (j, .inl t) = c (g, j) t := fun g j t => congrFun₂ hc (g, j) t
  simp only [hc']
  let v:encodeElim2 T η → Kv → F := fun i k => x i.1 (i.2, .inr k)
  let full:Bool → encodeElim T η → Option (Bool × Fin η) ⊕ Kv → F := fun s p =>
    Sum.elim (G.valBd20 c (m c) s p) (valStrictBd (AppD c) (G.evalEqUniv c (m c) s) v p)
  refine (smSmGt5.sumEqP (fun g p => cond p.1.2.1 (G.charTwo p.1.1 (full p.1.1) g p.1.2.2) (full p.1.1 (g, p.1.2.2)) p.2)
    fun u => ?_).symm
  have key := fun h:rangeRenaming c => MatZeroLocus.elim19 h (ok c h) v fun s p k => u p.1 ((s, false, p.2), .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z, w⟩, H⟩
    have e': ∀ s g n t, u g ((s, false, n), .inl t) = G.valBd20 c (m c) s (g, n) t := fun s g n => congrFun₃ e s (g, n)
    simp only [w, e'] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s p n => funext fun k => z p.1 s p.2 k n, H.1.1, H.1.2, H.2⟩
    have e3A: ∀ s g n r, u g ((s, false, n), r) = full s (g, n) r := by
      rintro s g n (t | k)
      exacts [e' s g n t, congrFun₂ (e1 s) (g, n) k]
    refine ⟨funext₂ ?_, h, e2⟩
    rintro g ⟨⟨s, _ | _, n⟩, r⟩
    exacts [e3A s g n r, (w g s n r).trans (e3A ..)]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H1, H2, H3A⟩ := (key h).2 ⟨fun _ => rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun g s n k a => congrFun (z s (g, n) a) k, fun _ _ _ _ => rfl⟩, ⟨H1, H2⟩, H3A⟩
/-- 用le_of_eq推出SmCard4 -/
lemma card92 (hc:CardCol) (smEnd Kv:Type) [Fintype smEnd] [Fintype Kv] (hT:10^8 ≤ T) (h1:T/2+1 ≤ η)
    (h2:η ≤ T) {x:ℕ} (h3:10^16*2^η*(card smEnd+T)^5 ≤ x) (h4:x ≤ 2^T) :
    SmCard4 (x*T^4+4*2^η*(2*card Kv+2*η+1)) (x*T^2) (8*2^η*(2*η+1+card Kv))
      (sm93 (T := T) (J := zMod η) (smEnd := smEnd) (Kv := Kv))
      (sm87 (Q := Fin 3) (J := (F × zMod η) ⊕ F × zMod η) (smEnd := Option (Fin η)) (Kv := Kv)) := by
  obtain ⟨G⟩ := decideEqInjEq h1
  obtain ⟨m, ok, hm⟩ := G.smGtValBd hc smEnd (by omega) h2
  have inlGt := hm (zMod T × inl36 η smEnd) (fun y j t => y (j.1, .inl (j.2, t))) (fun y s p t => y (p.1, .inr (s, p.2, t)))
    (fun _ _ => .exHt _) fun _ _ _ => .exHt _
  have hx:card (inl36 η smEnd) < x := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card,
      Fintype.card_fun, Fintype.card_fin]
    have a:card smEnd+T ≤ (card smEnd+T)^5 := Nat.le_self_pow (by omega) _
    have b:1 ≤ 2^η := Nat.one_le_two_pow
    generalize 2^η = n, (card smEnd+T)^5 = y at *
    nlinarith [Nat.mul_le_mul_left n a, Nat.mul_le_mul_left n h2, Nat.mul_le_mul_left n hT, Nat.zero_le (n*card smEnd)]
  have aevalMemSubmodule := ((StarCastGtH.sub9 (I := Unit) hT (fun _ => sm27 inlGt (by nlinarith [Nat.mul_le_mul_right (2^T) h3])) hx h4).suppAlg
    (inl45 (Kv := Kv))).mul (StarCastGtH.srMap (prodGt3 (smCard15 (smEnd := smEnd) (Kv := Kv) G)))
  refine ⟨zModInl3 η Kv, inferInstance, _, fun y p => elimInl10 y p.1 p.2, ?_, aevalMemSubmodule,
    fun y => (SignExacts.adjTop _).mul (SignExacts.inlMemInr fun _ => SignExacts.adjTop _), fun p => elimInlGt _ _, inlGtElimInl G m ok⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)
/-- 用le_trans推出SmCard4 -/
theorem cardA54 (hc:CardCol) (T N:ℕ) (J smEnd Kv:Type) [Fintype J] [Fintype smEnd] [Fintype Kv] (hT:10^8 ≤ T)
    (hJA:card J ≤ N) (h1:2^(T/2+1) ≤ N) (h2:N*(card smEnd+T)^8 ≤ 2^T) :
    SmCard4 (100*N*(card Kv+(card smEnd+T)^12)) (N*(card smEnd+T)^10) (100*N*(card Kv+card smEnd+T))
      (sm93 (T := T) (J := J) (smEnd := smEnd) (Kv := Kv))
      (sm87 (Q := Fin 3) (J := Fin (16*N)) (smEnd := Fin T) (Kv := Kv)) := by
  have hN:1 ≤ N := Nat.one_le_two_pow.trans h1
  obtain ⟨η, e1, e2⟩: ∃ η, N < 2^η ∧ 2^η ≤ 2*N := ⟨Nat.log 2 N+1, Nat.lt_pow_succ_log_self one_lt_two N, by
    have := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    omega⟩
  generalize hy:card smEnd+T = y at h2 ⊢
  have y1A:10^8 ≤ y := by omega
  have hPowEqPowMul_4:y ≤ y^8 := Nat.le_self_pow (by omega) _
  have e3A:T/2+1 ≤ η := ((Nat.pow_lt_pow_iff_right one_lt_two).1 (h1.trans_lt e1)).le
  have e4:η < T := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by nlinarith [Nat.mul_le_mul_left N (y1A.trans hPowEqPowMul_4)])
  have e5:10^16*2^η*y^5 ≤ N*y^8 :=
    calc 10^16*2^η*y^5 ≤ 10^16*(2*N)*y^5 := by gcongr
      _ = N*(2*10^16*y^5) := by ring
      _ ≤ N*(y^3*y^5) := by
        gcongr
        exact le_trans (by norm_num) (Nat.pow_le_pow_left y1A 3)
      _ = _ := by ring
  have H := ((embCardLe4 (J' := zMod η) (hJA.trans (by simpa using e1.le))).trans
    (card92 hc smEnd Kv hT e3A e4.le (hy ▸ e5) h2)).trans
    (embCardLe2 (J' := Fin (16*N)) (powLtPowIffRight := Fin T) (by simp; omega) (by simp; omega))
  have t: ∀ a, N*y^8*T^a ≤ N*y^(8+a) := fun a => by
    rw [pow_add, mul_assoc]
    gcongr
    omega
  have hPowEqLeSelfPow_38:y ≤ y^12 := Nat.le_self_pow (by omega) _
  refine H.mono ?_ (by simpa using t 2) ?_
  · have a:N*y^8*T^4 ≤ N*y^12 := t 4
    have b:2^η*(2*card Kv+2*η+1) ≤ 2*N*(2*card Kv+2*y^12) := Nat.mul_le_mul e2 (by omega)
    have c:1*1 ≤ N*y^12 := Nat.mul_le_mul hN (by omega)
    rw [mul_assoc 4]
    generalize N*y^8*T^4 = p, 2^η*(2*card Kv+2*η+1) = q, y^12 = z at a b c ⊢
    nlinarith [Nat.zero_le (N*card Kv)]
  · have b:2^η*(2*η+1+card Kv) ≤ 2*N*(2*T+card Kv) := Nat.mul_le_mul e2 (by omega)
    have c:1*1 ≤ N*T := Nat.mul_le_mul hN (by omega)
    nlinarith [Nat.zero_le (N*card Kv), Nat.zero_le (N*card smEnd)]
end
end APF.DCB.MinInfDist
end

/- P.M88266 -/
section
namespace APF.DCB.CompVar
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType75实例 -/
local instance gi701x15x0:projectionType75 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {ι ι' κ κ' μ:Type} {s s' a a':ℕ}
/-- 要求存在A满足有界条件 -/
def SmCard10 (s a:ℕ) (f:(ι → F) → sm3) (g:(κ → F) → sm3):Prop :=
  ∃ (A:Type) (_:Fintype A) (L:(ι ⊕ A → F) → sm3) (r:(ι ⊕ A → F) → κ → F), card A ≤ a ∧ SmVal s L ∧
    (∀ x, SignExacts (L x)) ∧ (∀ k, CompH (r · k)) ∧ ∀ x, f x = ∑ u:A → F, L (Sum.elim x u)*g (r (Sum.elim x u))
/-- 验证二进循环的SmCard10 -/
def InrInl7 (s a:ℕ) (φ:(ι → F) → μ → F) (g:(κ → F) → sm3):Prop :=
  SmCard10 s a (fun x:ι ⊕ μ → F => adjTop ((fun k => x (.inr k)) = φ fun i => x (.inl i))) g
/-- 用积定义evalEqZero -/
def evalEqZero (f:(ι → F) → sm3) (g:(κ → F) → sm3) (x:ι ⊕ κ → F):sm3 :=
  f (fun i => x (.inl i))*g fun i => x (.inr i)
/-- 用连乘定义exCardVal -/
def exCardVal (Q:Type) [Fintype Q] (f:(ι → F) → sm3) (x:Q × ι → F):sm3 := ∏ q, f fun i => x (q, i)
/-- 化简传递CompH条件 -/
lemma ownGt {f:(κ → F) → F} (hf:CompH f) {r:(ι → F) → κ → F} (hr: ∀ k, CompH (r · k)) :
    CompH fun x => f (r x) := by
  obtain ⟨k, φ, e⟩ := hf
  simpa only [e] using (hr k).map φ
namespace SmCard10
variable {f f':(ι → F) → sm3} {g:(κ → F) → sm3} {g':(κ' → F) → sm3}
/-- 推出SmCard10 s' a' f g -/
lemma mono (H:SmCard10 s a f g) (h1:s ≤ s') (h2:a ≤ a'):SmCard10 s' a' f g :=
  let ⟨A, i, L, r, c, p, o⟩ := H
  ⟨A, i, L, r, c.trans h2, sm27 p h1, o⟩
/-- 逐点得SmCard10 s a f' g -/
lemma congr (H:SmCard10 s a f g) (e: ∀ x, f' x = f x):SmCard10 s a f' g := by rwa [funext e]
/-- 化简得SmCard10 s 0 f g -/
lemma srMap [IsEmpty κ] (H:SmVal s f) (hf: ∀ x, SignExacts (f x)) (hg: ∀ y, g y = 1):SmCard10 s 0 f g := by
  refine ⟨Empty, inferInstance, _, fun _ => isEmptyElim, by simp, smGt5 H .inl, fun _ => hf _, isEmptyElim,
    fun x => ?_⟩
  simp [hg]
/-- 构造SmCard10所需见证 -/
lemma comp (H:SmCard10 s a f g) (ρ:(ι' → F) → ι → F) (hρ: ∀ i, CompH (ρ · i)) :
    SmCard10 s a (fun x => f (ρ x)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  have hl: ∀ i, CompH fun x:ι' ⊕ A → F => Sum.elim (ρ fun j => x (.inl j)) (fun j => x (.inr j)) i := by
    rintro (i | i)
    exacts [(hρ i).suppAlg Sum.inl, .exHt _]
  exact ⟨A, _, _, _, c, p.comp hl, fun _ => sg _, fun k => ownGt (l k) hl, fun x => e _⟩
/-- 化简得SmCard10 s a f g' -/
lemma target (H:SmCard10 s a f g) (ρ:(κ → F) → κ' → F) (hρ: ∀ k, CompH (ρ · k)) (e': ∀ y, g y = g' (ρ y)) :
    SmCard10 s a f g' := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  exact ⟨A, _, L, fun x => ρ (r x), c, p, sg, fun k => ownGt (hρ k) l, fun x => by simp only [e, e']⟩
/-- 用sum_congr推出SmCard10 -/
lemma mul (H:SmCard10 s a f g) (H':SmCard10 s' a' f' g') :
    SmCard10 (s+s') (a+a') (fun x => f x*f' x) (evalEqZero g g') := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  obtain ⟨A', _, L', r', c', p', leAddSelf, l', e'⟩ := H'
  refine ⟨A ⊕ A', inferInstance, _, fun x => Sum.elim (r fun i => x (i.map id .inl)) (r' fun i => x (i.map id .inr)),
    by rw [Fintype.card_sum]; omega, (smGt5 p (Sum.map id .inl)).mul (smGt5 p' (Sum.map id .inr)),
    fun _ => (sg _).mul (leAddSelf _), ?_, fun x => ?_⟩
  · rintro (k | k)
    exacts [(l k).suppAlg _, (l' k).suppAlg _]
  have e1: ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inl i:ι ⊕ A ⊕ A')) = Sum.elim x u :=
    fun u v => by ext (_ | _) <;> rfl
  have e2: ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inr i:ι ⊕ A ⊕ A')) = Sum.elim x v :=
    fun u v => by ext (_ | _) <;> rfl
  rw [inlEqSum]
  simp only [e x, e' x, sum_mul_sum, e1, e2, evalEqZero, Sum.elim_inl, Sum.elim_inr]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => mul_mul_mul_comm ..
/-- 用外延性证求和保持SmCard10 -/
lemma mprA [Fintype μ] {f:(ι ⊕ μ → F) → sm3} (H:SmCard10 s a f g) :
    SmCard10 s (card μ+a) (fun x => ∑ b, f (Sum.elim x b)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨μ ⊕ A, inferInstance, _, fun x => r fun i => x (Equiv.sumAssoc _ _ _ i), by rw [Fintype.card_sum]; omega,
    smGt5 p (Equiv.sumAssoc _ _ _), fun _ => sg _, fun k => (l k).suppAlg _, fun x => ?_⟩
  have e1: ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Equiv.sumAssoc ι μ A i)) = Sum.elim (Sum.elim x u) v :=
    fun u v => by ext ((_ | _) | _) <;> rfl
  rw [inlEqSum]
  simp only [e1, e]
/-- 用外延性传递SmCard10条件 -/
lemma inlMemInr (Q:Type) [Fintype Q] (H:SmCard10 s a f g):SmCard10 (card Q*s) (card Q*a) (exCardVal Q f) (exCardVal Q g) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨Q × A, inferInstance, _, fun x k => r (fun i => x (i.map (k.1, ·) (k.1, ·))) k.2,
    by rw [Fintype.card_prod]; gcongr, smGtProd fun q:Q => smGt5 p (Sum.map (q, ·) (q, ·)),
    fun _ => SignExacts.inlMemInr fun _ => sg _, fun k => (l k.2).suppAlg _, fun x => ?_⟩
  have e1: ∀ (u:Q × A → F) q, (fun i => Sum.elim x u (Sum.map (q, ·) (q, ·) i)) =
      Sum.elim (fun i => x (q, i)) fun i => u (q, i) := fun u q => by ext (_ | _) <;> rfl
  simp only [exCardVal, e, e1, ← prod_mul_distrib, ← sum8, ← sum10]
/-- 构造SmCard4所需见证 -/
lemma prodGt18 (T:ℕ) (H:SmCard10 s a f g) :
    SmCard4 s 0 a (fun x:zMod T → ι → F => ∏ c, f (x c)) fun y => ∏ c, g (y c) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨A, _, _, r, c, StarCastGtH.detLog p, fun _ => SignExacts.inlMemInr fun _ => sg _, l, fun x => ?_⟩
  simp only [e, ← prod_mul_distrib, ← sum8]
/-- 逐点传递SmCard10条件 -/
lemma mvPEqMap3 (H:SmCard10 s a f g) (ρ:(ι' ⊕ Unit → F) → ι → F) (hρ: ∀ i, CompH (ρ · i)) :
    SmCard10 (1+s) (1+a) (fun x => f (ρ (Sum.elim x 0))) g := by
  have v:CompH fun x:ι' ⊕ Unit → F => x (.inr ()) := .exHt _
  have Z:SmCard10 1 0 (fun x:ι' ⊕ Unit → F => adjTop (x (.inr ()) = 0)) fun _:Empty → F => 1 :=
    srMap (smGt2 v v v fun a _ _ => a = 0) (fun _ => SignExacts.adjTop _) fun _ => rfl
  refine (((Z.mul (H.comp ρ hρ)).mprA.target (fun y k => y (.inr k)) (fun _ => .exHt _) fun y => one_mul _).mono
    le_rfl (by simp)).congr fun x => ?_
  have e: ∀ b:Unit → F, b () = 0 ↔ b = 0 := fun b => ⟨fun h => funext fun _ => h, fun h => h ▸ rfl⟩
  simp only [Sum.elim_inr, e, sum4]
/-- 验证evalEqZero满足SmCard10 -/
lemma elimA {real77:Type} {g'':(real77 → F) → sm3} (H:SmCard10 s a f (evalEqZero g (evalEqZero g' g''))) :
    SmCard10 s a f (evalEqZero (evalEqZero g g') g'') :=
  H.target (fun y k => y (Equiv.sumAssoc _ _ _ k)) (fun _ => .exHt _) fun _ => (mul_assoc ..).symm
/-- 分情形传递SmCard10条件 -/
lemma logGtRec {r:ℕ} (H:SmCard10 s a f (evalEqZero g (exCardVal (Fin r) g))):SmCard10 s a f (exCardVal (Fin (r+1)) g) :=
  H.target (fun y k => y (Fin.cases (.inl k.2) (fun q => .inr (q, k.2)) k.1)) (fun _ => .exHt _) fun y => by
    simp only [evalEqZero, exCardVal, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ]
end SmCard10
/-- 由同余性传递SmCard10条件 -/
lemma InrInl7.use [Fintype μ] {φ:(ι → F) → μ → F} {f:(μ → F) → sm3} {g:(κ → F) → sm3} {g':(κ' → F) → sm3}
    (H:InrInl7 s a φ g) (H':SmCard10 s' a' f g') :
    SmCard10 (s+s') (card μ+(a+a')) (fun x => f (φ x)) (evalEqZero g g') :=
  (SmCard10.mul H (H'.comp (fun (x:ι ⊕ μ → F) k => x (.inr k)) fun _ => .exHt _)).mprA.congr
    fun x => (sum4 (φ x) f).symm
end
end APF.DCB.CompVar
end

/- P.M07456 -/
section
namespace APF.DCB.CompVar
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType75实例 -/
local instance gi688x17x0:projectionType75 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {I I' smEnd Kv:Type} {n:ℕ}
/-- 要求X p (.inr k)=X q (.inr k) -/
def InrInlH (X:I → smEnd ⊕ Option Kv → F):Prop := ∀ p q, X p (.inr none) = 1 → X q (.inr none) = 1 →
  (∀ t, X p (.inl t) = X q (.inl t)) → ∀ k, X p (.inr k) = X q (.inr k)
/-- 要求X p (.inl t)=X q (.inl t) -/
def InrInlH2 [LT I] (T:smEnd → Prop) (X:I → smEnd ⊕ Option Kv → F):Prop := ∀ p q u, p < q → q < u →
  X p (.inr none) = 1 → X q (.inr none) = 1 → X u (.inr none) = 1 →
  (∀ t, T t → X p (.inl t) = X u (.inl t)) → ∀ t, T t → X p (.inl t) = X q (.inl t)
/-- 由Fin.induction构造algEval -/
def algEval (X:Fin (n+1) → smEnd ⊕ Option Kv → F):Fin (n+1) → Fin (n+1) :=
  Fin.induction 0 fun p l => if X p.succ (.inr none) = 1 then p.succ else l
section
variable (X:Fin (n+1) → smEnd ⊕ Option Kv → F)
/-- 按定义得algEval X 0=0 -/
lemma valEqZero549:algEval X 0 = 0 := rfl
/-- 按定义求algEval的值 -/
lemma succ12 (p:Fin n) :
    algEval X p.succ = if X p.succ (.inr none) = 1 then p.succ else algEval X p.castSucc := rfl
/-- 对q归纳传递p条件 -/
lemma inrEqOne3 (q:Fin (n+1)) :
    algEval X q ≤ q ∧ ∀ p ≤ q, X p (.inr none) = 1 → p ≤ algEval X q ∧ X (algEval X q) (.inr none) = 1 := by
  induction q using Fin.induction with
  | zero => simp [valEqZero549]
  | succ q ih =>
    rw [succ12]
    split_ifs with r
    · exact ⟨le_rfl, fun p l _ => ⟨l, r⟩⟩
    · exact ⟨ih.1.trans q.castSucc_lt_succ.le, fun p l a =>
        ih.2 p (Fin.le_castSucc_iff.2 (l.lt_of_ne fun j => r (j ▸ a))) a⟩
/-- 验证二进循环的InrInlH -/
def SuccH:Prop := ∀ p:Fin n, InrInlH fun c:Bool => X (cond c p.succ (algEval X p.castSucc))
/-- 对q归纳得SuccH X↔InrInlH X -/
lemma genIff (c:InrInlH2 (fun _ => True) X):SuccH X ↔ InrInlH X := by
  refine ⟨fun H p q => ?_, fun H p _ _ => H _ _⟩
  wlog l:p ≤ q generalizing p q
  · exact fun a b t i => (this q p (le_of_not_ge l) b a (fun j => (t j).symm) i).symm
  induction q using WellFoundedLT.induction with | ind q ih => ?_
  obtain rfl | l := l.eq_or_lt
  · simp
  cases q using Fin.cases with | zero => simp at l | succ q => ?_
  intro a b t i
  obtain ⟨f1, f2⟩ := (inrEqOne3 X _).2 p (Fin.le_castSucc_iff.2 l) a
  have f3A := (inrEqOne3 X _).1.trans_lt q.castSucc_lt_succ
  have g: ∀ j, X p (.inl j) = X (algEval X q.castSucc) (.inl j) := fun j =>
    f1.eq_or_lt.elim (fun e => e ▸ rfl) fun e => c _ _ _ e f3A a f2 b (fun j _ => t j) j trivial
  exact (ih _ f3A f1 a f2 g i).trans (H q false true f2 b (fun j => (g j).symm.trans (t j)) i)
/-- 用U刻画量化式 -/
lemma succEqSucc (U:Fin (n+1) → smEnd ⊕ Option Kv → F):(∀ p, U p = X (algEval X p)) ↔ U 0 = X 0 ∧ ∀ (p:Fin n) i,
    (X p.succ (.inr none) = 1 → U p.succ i = X p.succ i) ∧
      (X p.succ (.inr none) ≠ 1 → U p.succ i = U p.castSucc i) := by
  refine ⟨fun H => by simp +contextual [H, valEqZero549, succ12], fun ⟨a, b⟩ p => ?_⟩
  induction p using Fin.induction with
  | zero => exact a
  | succ p ih =>
    rw [succ12]
    split_ifs with r
    exacts [funext fun i => (b p i).1 r, (funext fun i => (b p i).2 r).trans ih]
end
variable [Fintype smEnd] [Fintype Kv]
/-- 分类证整数运算验证SmVal -/
lemma cardGt10 {ι:Type} (u:Bool → smEnd ⊕ Option Kv → ι) :
    SmVal (10^6*(card smEnd+card Kv+2)) fun x => adjTop (InrInlH fun c i => x (u c i)) :=
  sm40 (sm27 (actOutMat _ _ _ _ (.exHt (u true (.inr none))) (actOutMat _ _ _ _ (.exHt (u false (.inr none)))
    (smGt5 (smCard8 (σ := 1) (by simp)) fun y:Bool × _ => u y.1 y.2))) (by simp; omega))
    fun x => by split_ifs <;> simp [InrInlH, DeductionA, *]
/-- 多项式估算验证SmVal -/
lemma curryGt:SmVal (10^7*((n+1)*(card smEnd+card Kv+1)))
    fun x:Fin (n+1) × (smEnd ⊕ Option Kv) → F => adjTop (SuccH x.curry) := by
  let V := Fin (n+1) × (smEnd ⊕ Option Kv)
  have x: ∀ p i, CompH fun z:V ⊕ V → F => z (.inl (p, i)) := fun _ _ => .exHt _
  have u: ∀ p i, CompH fun z:V ⊕ V → F => z (.inr (p, i)) := fun _ _ => .exHt _
  have start := smGt8 (u 0) (x 0)
  have step := smGt fun p:Fin n => smGt fun i => smGt3
    (smGt2 (x p.succ (.inr none)) (u p.succ i) (x p.succ i) fun r u v => r = 1 → u = v)
    (smGt2 (x p.succ (.inr none)) (u p.succ i) (u p.castSucc i) fun r u v => r ≠ 1 → u = v)
  have test := smGt fun p:Fin n =>
    cardGt10 (ι := V ⊕ V) fun c i => cond c (.inl (p.succ, i)) (.inr (p.castSucc, i))
  refine sm27 (smGt6 (smGt3 (smGt3 start step) test) (fun x y => x (algEval x.curry y.1, y.2)) fun x u => ?_)
    (by simp [V]; nlinarith)
  have e:(u = fun y => x (algEval x.curry y.1, y.2)) ↔ ∀ p, u.curry p = x.curry (algEval x.curry p) := by
    simp [funext_iff, V]
  refine (and_congr_left' (e.trans (succEqSucc ..)).symm).trans (and_congr_right fun a => ?_)
  refine forall_congr' fun p => iff_of_eq (congrArg _ ?_)
  subst a
  ext (_ | _) <;> rfl
/-- 选取Φ满足SmVal -/
lemma curryE [Fintype I] [LinearOrder I] [Nonempty I]: ∃ Φ:(I × (smEnd ⊕ Option Kv) → F) → sm3,
    SmVal (10^7*(card I*(card smEnd+card Kv+1))) Φ ∧ (∀ x, SignExacts (Φ x)) ∧
    ∀ x, InrInlH2 (fun _ => True) x.curry → Φ x = adjTop (InrInlH x.curry) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  refine ⟨_, sm27 (smGt5 (curryGt (n := n)) (Prod.map o id)) (by rw [e]), fun _ => SignExacts.adjTop _,
    fun x c => propextExactsEq ?_⟩
  refine (genIff _ fun p q u l1 l2A => c _ _ _ (o.strictMono l1) (o.strictMono l2A)).trans ?_
  exact (o.surjective.forall₂ (p := fun p q => x.curry p (.inr none) = 1 → x.curry q (.inr none) = 1 →
    (∀ t, x.curry p (.inl t) = x.curry q (.inl t)) → ∀ k, x.curry p (.inr k) = x.curry q (.inr k))).symm
end
end APF.DCB.CompVar
end

/- P.M16093 -/
section
namespace APF.DCB.CompVar
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType75实例 -/
local instance gi694x17x0:projectionType75 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {I J J' smEnd Kv tuple2:Type}
/-- 要求二进循环中传递f条件 -/
def mvP2 [LinearOrder I] (f:I → ℕ) (σ:I → I):Prop :=
  ∀ p q, p < q → f (σ p) < f (σ q) ∨ f (σ p) = f (σ q) ∧ σ p < σ q
/-- 通过x构造cardLeFac -/
def cardLeFac (σ:(I × Kv → F) → Equiv.Perm I) (x:I × Kv → F) (p:I × Kv):F := x (σ x p.1, p.2)
/-- 按条件分段定义mvPId6 -/
def mvPId6 (e:J → J') (f:tuple2 → Kv) (y:J × ((Bool ⊕ smEnd) ⊕ Kv) → F) (p:J' × ((Bool ⊕ smEnd) ⊕ tuple2)):F :=
  if o: ∃ j, e j = p.1 then y (o.choose, p.2.map id f) else 0
/-- 推出CompH (mvPId6 e f · p) -/
lemma const19 [Nonempty J] (e:J → J') (f:tuple2 → Kv) (p:J' × ((Bool ⊕ smEnd) ⊕ tuple2)):CompH (mvPId6 e f · p) :=
  CompH.diteTrueFalseGt (fun _ => .exHt _) fun _ => .const _
/-- 按定义求mvPId6的值 -/
lemma diteEqLeftEq4 {e:J → J'} (he:e.Injective) (f:tuple2 → Kv) (y:J × ((Bool ⊕ smEnd) ⊕ Kv) → F) (j k) :
    mvPId6 e f y (e j, k) = y (j, k.map id f) := by
  have o: ∃ i, e i = e j := ⟨j, rfl⟩
  rw [mvPId6, dite_eq_left o, he o.choose_spec]
/-- 分类得PrA y=PrA (mvPId6 e f y) -/
lemma mapInlInrEq {e:J → J'} (he:e.Injective) {f:tuple2 → Kv} (hf:f.Surjective) (y:J × ((Bool ⊕ smEnd) ⊕ Kv) → F) :
    PrA y = PrA (mvPId6 e f y) := by
  have h1:PrA y = PrA fun p:J × ((Bool ⊕ smEnd) ⊕ tuple2) => y (p.1, p.2.map id f) := by
    simp only [PrA, hf.forall, Sum.map_inl, Sum.map_inr, id]
  rw [h1, prod6 (K := Unit) (fun _ (p:J × ((Bool ⊕ smEnd) ⊕ tuple2)) => y (p.1, p.2.map id f)) (mvPId6 e f y) fun _ => e]
  · simp
  · intro j hj
    by_cases o: ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, (diteEqLeftEq4 he ..).symm.trans hj, rfl⟩
    · simp [mvPId6, o] at hj
  · intro _ i _
    simp only [diteEqLeftEq4 he]
    exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun j _ => ⟨fun o => he o, trivial⟩⟩
variable [Fintype I] [LinearOrder I] [Fintype Kv] {h n N τ v:ℕ}
/-- 构造SmCard10所需见证 -/
lemma embCardLe6 [Nonempty Kv] (grpOverEqSpan:Fin h → Kv) (hn:n+1 ≤ N) (hN:N ≤ 2^τ) (hvAux:card Kv ≤ v) :
    SmCard10 (N*(5*(h+τ)+3)) (N*τ) (sm134 (n := n+1) grpOverEqSpan) (PrA (J := Fin (2*N)) (smEnd := Fin τ) (Kv := Fin v)) := by
  obtain ⟨L, r, h1, h2, h3, h4⟩ := exSm5 grpOverEqSpan (hn.trans hN)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n+1)) (β := Fin (2*N))
    (by simp; omega)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simpa using hvAux)
  refine SmCard10.target ⟨_, inferInstance, L, r, ?_, sm27 h2 ?_, h3, h1, h4⟩ _ (const19 e _)
    (mapInlInrEq e.injective (Function.invFun_surjective e'.injective))
  · simpa using Nat.mul_le_mul_right τ hn
  · exact Nat.mul_le_mul_right _ (by omega)
/-- 选取函数σ满足InrInl7 -/
lemma equivGtAdd [Nonempty I] [Nonempty Kv] (grpOverEqSpan:Fin h → Kv) (hI:card I ≤ N) (hN:N ≤ 2^τ) (hvAux:card Kv ≤ v) :
    ∃ σ:(I × Kv → F) → Equiv.Perm I, (∀ x, mvP2 (fun p => fldNorm fun b => x (p, grpOverEqSpan b)) (σ x)) ∧
      InrInl7 (N*(5*(h+τ)+3)) (N*τ) (cardLeFac σ) (PrA (J := Fin (2*N)) (smEnd := Fin τ) (Kv := Fin v)) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort fun q => fldNorm fun b => x (o q, grpOverEqSpan b)), fun x p q l => ?_, ?_⟩
  · obtain ⟨a, b⟩ := Tuple.eq_sort_iff.1 (rfl:Tuple.sort (fun q => fldNorm fun b => x (o q, grpOverEqSpan b)) = _)
    have l := o.symm.strictMono l
    exact (a l.le).lt_or_eq.imp id fun c => ⟨c, o.strictMono ((b l.le c).lt_of_ne (Equiv.injective _ |>.ne l.ne))⟩
  · refine ((embCardLe6 grpOverEqSpan (e.symm.trans_le hI) hN hvAux).comp (fun (x:I × Kv ⊕ I × Kv → F) y =>
      x (cond y.1 Sum.inr Sum.inl (o y.2.1, y.2.2))) fun _ => .exHt _).congr fun x => propextExactsEq ?_
    rw [funext_iff, Prod.forall, o.surjective.forall]
    simp [cardLeFac]
end
end APF.DCB.CompVar
end

/- P.M15553 -/
section
namespace APF.DCB.CompVar
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 用a<a'∨a=a'∧b<b'刻画toLex -/
lemma toLexIff2 {α β:Type} [LT α] [LT β] (a a':α) (b b':β) :
    toLex (a, b) < toLex (a', b') ↔ a < a' ∨ a = a' ∧ b < b' := Prod.Lex.toLex_lt_toLex
/-- 比较f第1个输入 -/
lemma toLexE3 {n β:ℕ} {f:Fin n ×ₗ Fin (β+1) → ℕ} {σ:Equiv.Perm _} (H:mvP2 f σ) (b i) (c:Fin n)
    (h1: ∀ j, σ (toLex (b, i)) < toLex (c, j)) (h2: ∀ j, f (toLex (c, j)) = f (σ (toLex (b, i)))) :
    f (σ (toLex (b, i))) = f (σ (toLex (b, .last β))) := by
  obtain rfl | l := i.le_last.eq_or_lt
  · rfl
  refine ((H _ _ ((toLexIff2 ..).2 (.inr ⟨rfl, l⟩))).resolve_left fun o => ?_).1
  have place: ∀ j, ∃ u, σ (toLex (b, u)) = toLex (c, j) ∧ u ≠ .last β := fun j => by
    obtain ⟨⟨a, u⟩, e⟩ := σ.surjective (toLex (c, j))
    change σ (toLex (a, u)) = _ at e
    have a1 := H (toLex (a, u)) (toLex (b, i))
    have a2 := H (toLex (b, .last β)) (toLex (a, u))
    rw [e, h2, toLexIff2] at a1 a2
    have := (h1 j).not_gt
    obtain rfl:a = b := by grind
    exact ⟨u, e, fun r => o.ne (by rw [← r, e, h2])⟩
  choose π p1 p2 using place
  obtain ⟨j, e⟩ := Finite.surjective_of_injective (f := π) (fun j j' e =>
    congrArg Prod.snd ((p1 j).symm.trans (e ▸ p1 j'):(c, j) = (c, j'))) (.last β)
  exact p2 j e
variable {G B β L h:ℕ} {Kv:Type}
/-- 按两类分支定义valSr8 -/
abbrev valSr8 (L h:ℕ) (Kv:Type) := Fin L × Fin h ⊕ Option Kv
/-- 定义valSr -/
abbrev valSr (B β:ℕ) := Fin (B+1) ×ₗ Fin (β+1)
/-- 定义Bd -/
abbrev Bd (G B:ℕ) := Fin (G+1) ×ₗ Fin (B+1)
/-- 取值为Bd G B×ₗ Fin (β+1) -/
abbrev toLexA (G B β:ℕ) := Bd G B ×ₗ Fin (β+1)
/-- 由fldNorm构造signType -/
def signType (r:Fin L) (v:valSr8 L h Kv → F):ℕ := fldNorm fun b => v (.inl (r, b))
section
variable {I I':Type} {X:I → valSr8 L h Kv → F} {Y:I' → valSr8 L h Kv → F} {src:I' → I}
/-- 改写得InrInlH Y↔InrInlH X -/
lemma iffSrc2 (h1: ∀ p, Y p (.inr none) = 1 → Y p = X (src p)) (h2: ∀ p, ∃ q, X p = Y q):InrInlH Y ↔ InrInlH X := by
  refine ⟨fun H p q => ?_, fun H p q a b => ?_⟩
  · obtain ⟨p', e⟩ := h2 p
    obtain ⟨q', e'⟩ := h2 q
    rw [e, e']
    exact H p' q'
  · have := H (src p) (src q)
    rw [← h1 p a, ← h1 q b] at this
    exact this a b
/-- 逐点得InrInlH2 (r.1≤·.1.1) Y -/
lemma signLeRflLe [LT I] [LT I'] (r:Fin L) (h1: ∀ p, Y p (.inr none) = 1 → Y p = X (src p))
    (h2: ∀ p q, p < q → Y p (.inr none) = 1 → Y q (.inr none) = 1 →
      signType r (Y p) ≤ signType r (Y q) ∧ (signType r (Y p) = signType r (Y q) → src p < src q))
    (c:InrInlH2 (r.1+1 ≤ ·.1.1) X):InrInlH2 (r.1 ≤ ·.1.1) Y := by
  intro p q u l1 l2A a1 a2 a3 a4A ⟨t, j⟩ ht
  obtain ⟨b1A, b2A⟩ := h2 p q l1 a1 a2
  obtain ⟨b3A, b4A⟩ := h2 q u l2A a2 a3
  have e:signType r (Y p) = signType r (Y u) := congrArg fldNorm (funext fun b => a4A (r, b) le_rfl)
  obtain e' | ht := ht.eq_or_lt
  · obtain rfl:r = t := Fin.ext e'
    exact congrFun (injA (b1A.antisymm (e ▸ b3A))) j
  have := c _ _ _ (b2A (by omega)) (b4A (by omega))
  rw [← h1 p a1, ← h1 q a2, ← h1 u a3] at this
  exact this a1 a2 a3 (fun t o => a4A t (Nat.le_of_succ_le o)) _ ht
end
/-- 化简得B+1≤2^h+B+1 -/
lemma addLePow96:B+1 ≤ 2^h+B+1 := by simp
/-- 给出二进循环条件 -/
def ext (x:toLexA G B β × valSr8 L h Kv → F) (g:Fin (G+1)) (y:valSr (2^h+B) β × valSr8 L h Kv):F :=
  if o:(ofLex y.1).1.1 < B+1 then x (toLex (toLex (g, ⟨_, o⟩), (ofLex y.1).2), y.2)
  else y.2.elim (fun t => valLeOne h ((ofLex y.1).1.1-(B+1)) t.2) 0
/-- 推出CompH (ext · g y) -/
lemma constA8 (g:Fin (G+1)) (y:valSr (2^h+B) β × valSr8 L h Kv):CompH (ext · g y) :=
  CompH.diteTrueFalseGt (fun _ => .exHt _) fun _ => .const _
/-- 核对toLex与x相等 -/
lemma toLexE2 (x:toLexA G B β × valSr8 L h Kv → F) (g) (b:Fin (B+1)) (i t) :
    ext x g (toLex (Fin.castLE addLePow96 b, i), t) = x (toLex (toLex (g, b), i), t) := dite_eq_left b.2
/-- 核对toLex与t.elim相等 -/
lemma toLexEqElim (x:toLexA G B β × valSr8 L h Kv → F) (g b i t) (o:B < b.1) :
    ext x g (toLex (b, i), t) = t.elim (fun t => valLeOne h (b.1-(B+1)) t.2) 0 := dite_eq_right (not_lt.2 o)
/-- 要求ValLex含hσ及ha -/
structure ValLex (r:Fin L) (x:toLexA G B β × valSr8 L h Kv → F) (σ:Fin (G+1) → Equiv.Perm (valSr (2^h+B) β))
    (a:Bd G (2^h+B) → Fin (β+1) → valSr8 L h Kv → F) (ρ:Equiv.Perm (Bd G (2^h+B))):Prop where
  hσ: ∀ g, mvP2 (fun p => signType r ((ext x g).curry p)) (σ g)
  ha: ∀ g b i, a (toLex (g, b)) i = (ext x g).curry (σ g (toLex (b, i)))
  hρ:mvP2 (fun u => signType r (a u (.last β))) ρ
namespace ValLex
variable {r:Fin L} {x:toLexA G B β × valSr8 L h Kv → F} {σ:Fin (G+1) → Equiv.Perm (valSr (2^h+B) β)}
  {a:Bd G (2^h+B) → Fin (β+1) → valSr8 L h Kv → F} {ρ:Equiv.Perm (Bd G (2^h+B))}
  (P:ValLex r x σ a ρ)
include P
/-- 选取c实现σ等式 -/
lemma toLexE {g b i} (o:a (toLex (g, b)) i (.inr none) = 1) :
    ∃ (c:Fin (B+1)) (j:Fin (β+1)), σ g (toLex (b, i)) = toLex (Fin.castLE addLePow96 c, j) := by
  rw [P.ha] at o
  generalize σ _ _ = y at o ⊢
  exact ⟨⟨y.1, not_le.1 fun q => zero_ne_one ((toLexEqElim _ _ _ _ _ q).symm.trans o)⟩, y.2, rfl⟩
/-- 逐点，比较signType第2个输入 -/
lemma signType6 {u i} (o:a u i (.inr none) = 1):signType r (a u i) = signType r (a u (.last β)) := by
  obtain ⟨⟨g, b⟩, rfl⟩ := toLex.surjective u
  obtain ⟨c, j, e⟩ := P.toLexE o
  have lt:signType r (a (toLex (g, b)) i) < 2^h := powLt _
  rw [P.ha, P.ha]
  refine toLexE3 (P.hσ g) b i ⟨signType r (a (toLex (g, b)) i)+(B+1), by omega⟩
    (fun k => e.trans_lt ((toLexIff2 ..).2 (.inl (Nat.lt_add_left _ c.2)))) fun k => ?_
  rw [← P.ha]
  refine (congrArg fldNorm (funext fun t => (toLexEqElim _ _ _ _ _ (by simp; omega)).trans ?_)).trans (kId lt)
  simp only [Sum.elim_inl, Nat.add_sub_cancel]
/-- 用inr推出signType -/
lemma order {p q:toLexA G (2^h+B) β} (l:p < q) (a1:a (ρ p.1) p.2 (.inr none) = 1)
    (a2:a (ρ q.1) q.2 (.inr none) = 1):signType r (a (ρ p.1) p.2) < signType r (a (ρ q.1) q.2) ∨
      signType r (a (ρ p.1) p.2) = signType r (a (ρ q.1) q.2) ∧ toLex (ρ p.1, p.2) < toLex (ρ q.1, q.2) := by
  rw [P.signType6 a1, P.signType6 a2, toLexIff2]
  rcases (toLexIff2 p.1 q.1 p.2 q.2).1 l with o | o
  · exact (P.hρ _ _ o).imp id (.imp id .inl)
  · exact .inr ⟨o.1 ▸ rfl, .inr ⟨o.1 ▸ rfl, o.2⟩⟩
/-- 选取src控制src u i -/
lemma srcStrictBd: ∃ src:Bd G (2^h+B) → Fin (β+1) → toLexA G B β,
    (∀ u i, a u i (.inr none) = 1 → a u i = x.curry (src u i)) ∧
    ∀ u i v j, a u i (.inr none) = 1 → a v j (.inr none) = 1 → signType r (a u i) = signType r (a v j) →
      toLex (u, i) < toLex (v, j) → src u i < src v j := by
  choose! constantCoeffEqAdd siA k using fun g b i => P.toLexE (g := g) (b := b) (i := i)
  refine ⟨fun u i => toLex (toLex (u.1, constantCoeffEqAdd u.1 u.2 i), siA u.1 u.2 i), fun u i o => ?_, fun u i v j a1 a2 e l => ?_⟩
  · exact (P.ha ..).trans ((congrArg _ (k _ _ _ o)).trans (funext fun t => toLexE2 ..))
  obtain ⟨⟨γ, u⟩, rfl⟩ := toLex.surjective u
  obtain ⟨⟨γ', v⟩, rfl⟩ := toLex.surjective v
  simp only [toLexIff2, toLex_inj, Prod.mk.injEq] at l ⊢
  by_cases q:γ < γ'
  · exact .inl (.inl q)
  obtain rfl:γ = γ' := by tauto
  rw [P.ha, P.ha] at e
  have := ((P.hσ γ (toLex (u, i)) (toLex (v, j)) ((toLexIff2 ..).2 (by tauto))).resolve_left e.not_lt).2
  rw [k _ _ _ a1, k _ _ _ a2, toLexIff2] at this
  exact this.imp (fun o => .inr ⟨rfl, o⟩) fun o => ⟨⟨rfl, Fin.castLE_injective _ o.1⟩, o.2⟩
/-- 选取u实现x.curry p等式 -/
lemma gEqInl (p:toLexA G B β): ∃ u:toLexA G (2^h+B) β, x.curry p = a (ρ u.1) u.2 := by
  obtain ⟨y, e⟩ := (σ p.1.1).surjective (toLex (Fin.castLE addLePow96 p.1.2, p.2))
  obtain ⟨g, e'⟩ := ρ.surjective (toLex (p.1.1, y.1))
  exact ⟨(g, y.2), (e' ▸ (P.ha ..).trans ((congrArg _ e).trans (funext fun t => toLexE2 ..))).symm⟩
/-- 构造spec的见证 -/
theorem spec:(InrInlH (fun p:toLexA G (2^h+B) β => a (ρ p.1) p.2) ↔ InrInlH x.curry) ∧
    (InrInlH2 (r.1+1 ≤ ·.1.1) x.curry → InrInlH2 (r.1 ≤ ·.1.1) fun p:toLexA G (2^h+B) β => a (ρ p.1) p.2) := by
  obtain ⟨src, s1, s2⟩ := P.srcStrictBd
  refine ⟨iffSrc2 (fun p => s1 _ _) P.gEqInl, signLeRflLe r (fun p => s1 _ _) fun p q l a1 a2 => ?_⟩
  have o := P.order l a1 a2
  exact ⟨o.elim (·.le) (·.1.le), fun e => s2 _ _ _ _ a1 a2 e (o.resolve_left e.not_lt).2⟩
end ValLex
end
end APF.DCB.CompVar
end

/- P.M43272 -/
section
namespace APF.DCB.MatIsSymmCases
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
/-- 选取l控制1 -/
theorem exValFrame: ∃ l, 1 ≤ l ∧ ∀ [Val] {frameA:Frame} {T h i W W' N j k τ τ' w:ℕ} {p:AddBoxD} (Q J:Type) [Fintype Q]
    [Fintype J], card Q ≤ W → card J ≤ 2^j*64*N → N ≤ 2^k → 2^(T/2+1+j) ≤ W → W ≤ 2^T → 2*j ≤ T →
    T ≤ N*w → τ+1 ≤ w → k+6 ≤ w → j+τ ≤ τ' → 64*l^2*(j+1)^5*W ≤ l*(j+1)*2^j*64*W' →
    HFH frameA T h i p W' (l*(j+1)*2^j*64*N) τ' w →
    ∃ ValH:(zMod T × Q × J → F) → Prop, (∀ S, wt S ≤ 64*N*W*2^T → ValH S) ∧
      Box frameA h i (p+⟨0, l*8^j*64*(W*N)*(2*w),
          l*8^j*64*(W*N)*(3*w)+l*8^j*64*(W*N)*(2*w), 0, 0⟩)
        fun y:zMod T → Q × J × ((Bool ⊕ Fin τ) ⊕ Fin w) → F =>
          adjTop (ValH fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true)))*sm87 y := by
  obtain ⟨l₀, inr2⟩ := exCardVal2
  refine ⟨l₀+1, by omega, fun {_ frameA T h i W W' N j k τ τ' w p} Q J _ _ hQ hJA hN hW hWT hj hT hτ hk hτ' hc pb => ?_⟩
  have hl:l₀ ≤ l₀+1 := by omega
  have analyticAtA:0 < l₀+1 := by omega
  generalize l₀+1 = l at *
  obtain ⟨Q', J', _, _, ValH, a1, a2, a3, a4A⟩ := inr2 T W (64*N) j (k+6) Q J (Fin τ) (Fin w) hQ
    (hJA.trans_eq (mul_assoc ..)) (by rw [pow_add]; omega) hW hWT hj
    (hT.trans (Nat.mul_le_mul (by omega) (by simp; omega)))
  have intE:l₀*8^j*W*(64*N) ≤ l*8^j*64*(W*N) :=
    le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (8^j*64*(W*N)) hl) |>.trans_eq (by ring)
  refine ⟨ValH, a3, Box.use (a4A.mono (Nat.mul_le_mul intE (by simp; omega)) le_rfl
    (Nat.mul_le_mul intE (by simp; omega))) (pb Q' J' _ _ ?_ ?_ (by simpa using hτ') (by simp))⟩
  · refine Nat.le_of_mul_le_mul_left (le_trans ?_ hc) (by positivity)
    calc _ = 64*l*(j+1)*(2^j*card Q') := by ring
      _ ≤ 64*l*(j+1)*(l*(j+1)^4*W) := Nat.mul_le_mul_left _ (a2.trans (by gcongr))
      _ = _ := by ring
  · rw [mul_assoc _ 64]
    exact a1.trans (by gcongr)
end
end APF.DCB.MatIsSymmCases
end

/- P.M58573 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace PowModel
variable (Z:PowModel)
/-- 线性组合得HasGsLaw PathP.FSF Z.F -/
theorem differentialEqEval:HasGsLaw PathP.FSF Z.F := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  obtain ⟨p', q', r', h⟩ := Z.normal x x' hx hx'
  obtain ⟨left, prod, right⟩ := L2F.powEqMat3 (L := Z.M.Sub Unit) h
  have norm: ∀ {y:PathP MAI}, y.IsFilOn I → radius (Z.F y)^2 = PathP.entProfilePair I y y := fun hy => by
    rw [(Z.rep.addEqRange evalIffMap Z.model ⟨I, hy⟩).2, hy.normEqBd]
  rw [cPair, Z.rep.distEqBd Z.model hx hx' hc, PathP.valBdE2 hc.1 hc.2.1, norm hc.1,
    norm hc.2.1] at prod
  rw [h]
  exact lawCombinationEq (by rw [← left, norm hc.1, hp]) (by linarith) (by rw [← right, norm hc.2.1, hr]) a b
/-- 分情形，比较rank第2个输入 -/
theorem exSubalgAlgIndep {m:ℕ} (c:BlockCopies m) {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℚ)
    (x:κ → Fin m → PathP MAI) (a:κ → ℝ) (h: ∀ i j, (x i j).IsFilOn (c.I j)) :
    FMS.rank (M := Z.M) (⨆ i, SMS.Sub.colImage (fun r => v r i) ((Z.F (c.pow (x i))).step (a i))) =
      FMS.rank (M := Z.M) (⨆ i, SMS.Sub.colImage (fun r => v r i)
        ((Z.F (PathP.listSum (List.ofFn (x i)))).step (a i))) := by
  let X:Option κ → Fin m → PathP MAI := fun o => o.elim (fun _ => .zero) x
  have on: ∀ o j, (X o j).IsFilOn (c.I j) := fun o j => by
    cases o
    exacts [PathP.evalIff6, h _ j]
  rw [← FMS.sms7, ← FMS.sms7]
  refine Z.rep.smsSub14 evalIffMap Z.model (fun o => PathP.listSum (List.ofFn (X o)))
    (fun o => c.pow (X o)) (fun o => (c.ofFnA (on o)).2) (fun o => (c.ofFnA (on o)).1)
    ⟨none, c.evalIff4.2, c.evalIff4.1⟩ (fun o => ?_)
    (fun w s β hw => Z.powerInvariant_J c w (fun i => X (s i)) β hw fun i => on (s i)) v some a
  rw [← (c.ofFnA (on o)).2.normIff4, ← (c.ofFnA (on o)).1.normIff4, c.normEqFn (on o)]
/-- 由M和mass构造massRep -/
def massRep:GsGeo ℚ where
  M := Z.M
  mass := Z.rep.mass
  F := Z.F
  act := (Z.rep.subEqApp evalIffMap Z.model Z.gen).choose
  rank_act := (Z.rep.subEqApp evalIffMap Z.model Z.gen).choose_spec.1
  act_step_eq_step_move g x a h := (Z.rep.subEqApp evalIffMap Z.model Z.gen).choose_spec.2 g x a h
  chain := Z.differentialEqEval
  normal := Z.normal
  scale _ _ hξ hx := Z.rep.evalIffEqRoots evalIffMap Z.model hx hξ
  add := Z.add
  lift := Z.lift
  dist_lift := Z.dist_lift
  power := Z.exSubalgAlgIndep
end PowModel
end APF
end
end
