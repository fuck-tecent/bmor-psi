import Conjectures.Goldbach.AlreadRationalRadical.SignedCoordinateProducts

/-! 以有限族映射压缩小集合的像，并将有限域坐标上的求和拆为分块求和。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType55 {T:Sort*} (_:T) := T

/- P.M76094 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι κ:Type} {s s':ℕ}
/-- 验证二进循环的sm14 -/
lemma smCard3 {K:Type} [Fintype K] {g:(ι → F) → K → F} (hg: ∀ k, CompH (g · k)) (Φ:(K → F) → sm3)
    (hΦ: ∀ x, SignExacts (Φ x) := by (intros; repeat' first | exact SignExacts.adjTop _ | exact SignExacts.ackMem | exact SignExacts.aevalIff | exact SignExacts.signInd | exact SignExacts.coe _ | assumption | apply SignExacts.computableGt2 | apply SignExacts.mul)):sm14 (8*2^card K) fun x => Φ (g x) := (smCard4 K Φ hΦ).comp hg
/-- 由单调性验证sm14 -/
lemma smGt8 {K:Type} [Fintype K] {f g:(ι → F) → K → F} (hf: ∀ k, CompH (f · k)) (hg: ∀ k, CompH (g · k)) :
    sm14 (card K) fun x => adjTop (f x = g x) :=
  (smGt fun k => smGt2 (hf k) (hg k) (hf k) fun a b _ => a = b).mono (by simp) fun x => by
    simp only [funext_iff]
omit [Val] in
/-- 逐项，将fldNorm化为和 -/
lemma succ6 {n} (c:Fin (n+1) → F):fldNorm c = (c 0).val+2*fldNorm fun i => c i.succ := by
  simp only [sumE, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
  congr 1; exact sum_congr rfl fun i _ => by ring
omit [Val] in
/-- 改写得a=valLeOne n k -/
lemma aId2 {n k} {a:Fin n → F} (h:fldNorm a = k):a = valLeOne n k :=
  injA (by rw [kId (h ▸ powLt a), h])
/-- 由sumE推得smGtAdd4 -/
lemma smGtAdd4 (n:ℕ): ∀ {ι:Type} {a b c:(ι → F) → Fin n → F} {ci:(ι → F) → F},
    (∀ i, CompH (a · i)) → (∀ i, CompH (b · i)) → (∀ i, CompH (c · i)) → CompH ci →
    sm14 (257*n+1) fun x => adjTop (fldNorm (c x) = fldNorm (a x)+fldNorm (b x)+(ci x).val) := by
  induction n with
  | zero => exact fun _ _ _ hi => sm40 (smGt2 hi hi hi fun o _ _ => 0 = o.val) fun x => by simp [sumE]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v:CompH fun x:ι ⊕ Unit → F => x (.inr ()) := CompH.exHt _
    refine sm27 (smGt6 (smGt3 (smCard3 (K := Fin 5) (g := fun x => ![a (fun j => x (.inl j)) 0,
      b (fun j => x (.inl j)) 0, c (fun j => x (.inl j)) 0, ci fun j => x (.inl j), x (.inr ())]) (fun k => by
        fin_cases k
        exacts [(ha 0).suppAlg Sum.inl, (hb 0).suppAlg Sum.inl, (hc 0).suppAlg Sum.inl, hi.suppAlg Sum.inl, v])
      fun w => adjTop ((w 2).val+2*(w 4).val = (w 0).val+(w 1).val+(w 3).val))
      (ih (a := fun x i => a (fun j => x (.inl j)) i.succ) (b := fun x i => b (fun j => x (.inl j)) i.succ)
        (c := fun x i => c (fun j => x (.inl j)) i.succ) (fun i => (ha _).suppAlg Sum.inl)
        (fun i => (hb _).suppAlg Sum.inl) (fun i => (hc _).suppAlg Sum.inl) v))
      (fun x _ => a x 0*b x 0+a x 0*ci x+b x 0*ci x) fun x u => ?_) (by simp; omega)
    simp only [Sum.elim_inl, Sum.elim_inr, succ6 (a x), succ6 (b x), succ6 (c x), funext_iff,
      Unique.forall_iff]
    simp
    generalize (fldNorm fun i => a x i.succ) = A, (fldNorm fun i => b x i.succ) = B, (fldNorm fun i => c x i.succ) = C,
      a x 0 = p, b x 0 = q, ci x = i, u () = y, c x 0 = z
    have k: ∀ p q i y:F, y = p*q+p*i+q*i ↔ y.val = (p.val+q.val+i.val)/2 := by decide
    have := ZMod.val_lt z
    rw [k]; omega
/-- 归纳证求和保持sm14 -/
lemma smGtSum [Nonempty ι] {J:Type} [Fintype J] {w} {a:(ι → F) → J → Fin w → F}
    {o:(ι → F) → Fin w → F} (ha: ∀ j i, CompH (a · j i)) (ho: ∀ i, CompH (o · i)) :
    sm14 (300*(card J+1)*(w+1)) fun x => adjTop (fldNorm (o x) = ∑ j, fldNorm (a x j)) := by
  have key: ∀ (S:Finset J) (ι:Type) [Nonempty ι] (a:(ι → F) → J → Fin w → F) (o:(ι → F) → Fin w → F),
      (∀ j i, CompH (a · j i)) → (∀ i, CompH (o · i)) →
      sm14 (300*(#S+1)*(w+1)) fun x => adjTop (fldNorm (o x) = ∑ j ∈ S, fldNorm (a x j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact fun ι _ a o ha ho => (smGtAdd4 w ho ho ho (CompH.const 0)).mono (by simp; omega) fun x =>
        propextExactsEq (by simp)
    | insert j S hj ih =>
      intro ι _ a o ha ho
      refine sm27 (smGt6 (smGt3 (ih (ι ⊕ Fin w) (fun x => a fun i => x (.inl i)) (fun x i => x (.inr i))
        (fun j i => (ha j i).suppAlg Sum.inl) fun i => CompH.exHt _) (smGtAdd4 w (fun i => (ha j i).suppAlg Sum.inl)
        (fun i => CompH.exHt (.inr i)) (fun i => (ho i).suppAlg Sum.inl) (CompH.const 0)))
        (fun x => valLeOne w (∑ j ∈ S, fldNorm (a x j))) fun x u => ?_) (by simp [hj]; nlinarith)
      simp only [Sum.elim_inl, Sum.elim_inr, sum_insert hj, ZMod.val_zero, add_zero]
      refine ⟨fun h => ⟨aId2 h.1, by rw [h.2, h.1]⟩, fun h => ?_⟩
      have := powLt (o x)
      have e:fldNorm u = _ := h.1 ▸ kId (by omega)
      exact ⟨e, by rw [h.2, ← e]⟩
  exact key univ ι a o ha ho
/-- 按条件分段定义mvPId6 -/
def mvPId6 {n} (w:ℕ) (a:Fin n → F) (i:Fin w):F := if h:i < n then a ⟨i, h⟩ else 0
omit [Val] in
/-- 推出fldNorm (mvPId6 w a)=fldNorm a -/
lemma sumEqSubsetEq {n w} (h:n ≤ w) (a:Fin n → F):fldNorm (mvPId6 w a) = fldNorm a := by
  rw [sumE, sumE, Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range,
    ← sum_subset (range_mono h) fun i _ hi => by simp at hi; simp [mvPId6, hi.not_gt]]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  simp [mvPId6, this, this.trans_le h]
omit [Val] in
/-- 二进循环中传递CompH条件 -/
lemma constGt [Nonempty ι] {n w} {a:(ι → F) → Fin n → F} (h: ∀ i, CompH (a · i)) (i) :
    CompH fun x => mvPId6 w (a x) i := CompH.diteTrueFalseGt (fun _ => h _) fun _ => CompH.const _
/-- 逐点传递sm14条件 -/
lemma smGt13 {G:Type} [Fintype G] {w} {v:(ι → F) → G → ℕ} (hvAux: ∀ x g, v x g < 2^w)
    {p:(ι → F) → (G → ℕ) → Prop}
    (h:sm14 s fun x:ι ⊕ G × Fin w → F => adjTop (∀ g, fldNorm (fun i => x (.inr (g, i))) = v (fun i => x (.inl i)) g))
    (h':sm14 s' fun x:ι ⊕ G × Fin w → F => adjTop (p (fun i => x (.inl i)) fun g => fldNorm fun i => x (.inr (g, i)))) :
    sm14 (card G*w+(s+s')) fun x => adjTop (p x (v x)) := by
  refine sm27 (smGt6 (smGt3 h h') (fun x k => valLeOne w (v x k.1) k.2) fun x u => ?_) (by simp)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨funext fun k => congrFun (aId2 (h.1 k.1)) k.2, by simpa only [h.1] using h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  simpa only [kId (hvAux ..), implies_true, true_and] using h
/-- 构造sm14所需见证 -/
lemma smGt19 [Nonempty ι] {J K1 K2:Type} [Fintype J] [Fintype K1] [Fintype K2] {σ:ℕ}
    (h:card J+2^card K1 ≤ 2^σ) {a:(ι → F) → J → K1 → F} {o:(ι → F) → J → K2 → F}
    {g:(ι → F) → (K1 → F) → K2 → F} (ha: ∀ j k, CompH (a · j k)) (ho: ∀ j k, CompH (o · j k))
    (hg: ∀ j k, CompH (g · j k)):sm14 (1000*(card J+2^card K1)*(card K1+card K2+1)*(σ+1)^2)
      fun x => adjTop (∀ j, o x j = g x (a x j)) := by
  refine (consMvP ι (J ⊕ (K1 → F)) K1 K2 σ (fun x => Sum.elim (a x) id) (fun x => Sum.elim (o x) (g x))
    (by simpa) (by rintro (j | j) k; exacts [ha _ _, CompH.const _])
    (by rintro (j | j) k; exacts [ho _ _, hg _ _])).mono (by simp) fun x => propextExactsEq
    ⟨fun H j => H (.inl j) (.inr _) rfl, fun H => ?_⟩
  rintro (j | j) (j' | j') e <;> simp at e ⊢ <;> simp [H, e]
/-- 构造sm14所需见证 -/
lemma smGtBd2 {ι J:Type} [Fintype J] {w n:ℕ} {act:(ι → F) → J → F} (ha: ∀ j, CompH (act · j))
    (hJA:card J < 2^(w+1)) (hn:n < 2^(w+1)) :
    sm14 (20*(card J+1)*(w+1)) fun x => adjTop (addBd2 (act x · = 1) (card J) ≤ n) := by
  have v: ∀ t, CompH fun x:ι ⊕ Fin (card J+1) × Fin (w+1) → F => x (.inr t) := fun t => CompH.exHt _
  have hc: ∀ (p:J → Prop) t, fldNorm (valLeOne (w+1) (addBd2 p t)) = addBd2 p t := fun p t =>
    kId ((card_le_univ _).trans_lt hJA)
  refine sm27 (smGt6 (smGt3 (smGtBd (fun j => (ha j).suppAlg Sum.inl) fun t k => v (t, k))
    (DCB.smSmGt5.smGt7 (w+1) (fun k => v (.last _, k)) (fun k => CompH.const (valLeOne (w+1) n k))
      (CompH.const 1) (CompH.const 1))) (fun x p => valLeOne (w+1) (addBd2 (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J*w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, true_iff, kId hn, ← le_iff_lt_or_eq]
  refine ⟨fun h => ⟨funext fun p => congrFun (injA ((h.1 p.1).trans (hc _ _).symm)) p.2,
    (h.1 (.last _)).ge.trans h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc (act x · = 1) t, (hc (act x · = 1) _).le.trans h⟩
/-- 构造sm14所需见证 -/
lemma smGt10 {ι:Type} {a b c e:(ι → F) → F} (ha:CompH a) (hb:CompH b) (hc:CompH c) (he:CompH e)
    (p:F → F → F → F → Prop):sm14 128 fun x => adjTop (p (a x) (b x) (c x) (e x)) :=
  smCard3 (K := Bool × Bool) (g := fun x k => cond k.1 (cond k.2 (a x) (b x)) (cond k.2 (c x) (e x)))
    (by rintro ⟨_ | _, _ | _⟩ <;> assumption) fun u => adjTop (p (u (true, true)) (u (true, false)) (u (false, true))
      (u (false, false)))
section
variable {J:Type} [Fintype J] {S:J → Prop} {v v':J → F}
omit [Val] in
/-- 逐点得smGtAct S v=smGtAct S v' -/
lemma unfoldExactsEq2 (h: ∀ j, S j → v j = v' j):smGtAct S v = smGtAct S v' := funext fun i => by
  unfold smGtAct; split_ifs with q
  exacts [h _ q.choose_spec.1, rfl]
omit [Val] in
/-- 分类核对smGtAct的等式 -/
lemma unfoldExtendIffEq {K:Type} (v:J → K → F) (i k):smGtAct S v i k = smGtAct S (v · k) i := by
  unfold smGtAct; split_ifs <;> rfl
omit [Val] in
/-- 用p刻画(adjTop p:F)=1 -/
lemma pIff {p:Prop}:(adjTop p:F) = 1 ↔ p := by by_cases p <;> simp [*]
end
omit [Val] in
/-- 由funext_iff推得extendIff -/
lemma extendIff {α β:Type} (s:α ↪ β) (f g:α → F):(∀ b, Function.extend s f 0 b = Function.extend s g 0 b) ↔
    ∀ a, f a = g a := by rw [← funext_iff, (Function.extend_injective s.injective 0).eq_iff, funext_iff]
omit [Val] in
/-- 验证二进循环的CompH -/
lemma extendGt {α β ι:Type} [Nonempty ι] (s:α → β) (r:α → ι) (b) :
    CompH fun x:ι → F => Function.extend s (fun a => x (r a)) 0 b := CompH.diteTrueFalseGt (fun _ => .exHt _) fun _ => .const _
/-- 化简证整数运算传递sm14条件 -/
lemma smGtElim2 {D:Type} {Φ:(D ⊕ ι → F) → sm3} (h:sm14 s Φ) (d:D → F) :
    sm14 (s+2) fun x => Φ (Sum.elim d x) := by
  have z:CompH fun x:ι ⊕ Unit → F => x (.inr ()) := CompH.exHt _
  refine sm40 (sm27 (smCard ((smGt2 z z z fun a _ _ => a = 0).mul (h.comp
    (g := fun x => Sum.elim d fun i => x (.inl i)) ?_))) (by simp; omega)) fun x => ?_
  · rintro (i | i); exacts [CompH.const _, CompH.exHt _]
  · simpa [funext_iff, Unique.forall_iff] using (sum4 (0:Unit → F) fun _ => Φ (Sum.elim d x)).symm
omit [Val] in
/-- 选取b₀使(κ*b+2)^a≤2^b -/
lemma powGe (κ a:ℕ): ∃ b₀, ∀ b ≥ b₀, (κ*b+2)^a ≤ 2^b := by
  have := (tendsto_pow_const_div_const_pow_of_one_lt (2*a) (r := 2) one_lt_two).eventually_lt_const one_pos
  obtain ⟨b₀, h⟩ := Filter.eventually_atTop.1 this
  refine ⟨b₀+κ+2, fun b hb => ?_⟩
  have := (div_lt_one (by positivity)).1 (h b (by omega))
  refine le_trans ?_ (by exact_mod_cast this.le:b^(2*a) ≤ 2^b)
  rw [pow_mul]; gcongr; nlinarith [(by omega:κ+2 ≤ b)]
/-- 分类求sm14的值 -/
lemma sm8 {Φ Ψ:(ι → F) → sm3} {b:(ι → F) → F} (hb:CompH b) (h:sm14 s Φ) (h':sm14 s' Ψ) :
    sm14 (10*s+10*s') fun x => if b x = 1 then Φ x else Ψ x :=
  sm40 ((actOutMat _ _ _ _ hb h).mul (actOutMat _ _ _ _ (hb.map fun a => adjTop (a ≠ 1)) h')) fun x => by
    by_cases q:b x = 1 <;> simp [q]
omit [Val] in
/-- 核对分段式与adjTop相等 -/
lemma sm163 (c:Prop) {_:Decidable c} (p q:Prop) :
    (if c then adjTop p else adjTop q:sm3) = adjTop ((c → p) ∧ (¬ c → q)) := by by_cases c <;> simp [*]
/-- 由单调性得sm14 (8*2^A) Φ -/
lemma smSmCard2 {A:ℕ} {Φ:(ι → F) → sm3} (h:MvPInlCarrier A Φ) (hΦ: ∀ x, SignExacts (Φ x) := by (intros; repeat' first | exact SignExacts.adjTop _ | exact SignExacts.ackMem | exact SignExacts.aevalIff | exact SignExacts.signInd | exact SignExacts.coe _ | assumption | apply SignExacts.computableGt2 | apply SignExacts.mul)) :
    sm14 (8*2^A) Φ := by
  obtain ⟨s, a, b⟩ := h
  exact sm27 (sm40 (smCard3 (K := s) (fun k => .exHt k.1)
    (fun u => Φ fun i => if h:i ∈ s then u ⟨i, h⟩ else 0) fun _ => hΦ _)
    fun x => b _ _ fun i h => by simp [h]) (by simp; gcongr)
omit [Val] in
/-- 由valEqZero9推得extendIdL -/
lemma extendIdL {A B:Type} [Fintype A] [Fintype B] (e:A ↪ B) (H:(B → F) → sm3) :
    ∑ y, adjTop (∀ p, (¬ ∃ a, e a = p) → y p = 0)*H y = ∑ y, H (Function.extend e y 0) :=
  (Fintype.sum_of_injective _ (Function.extend_injective e.injective 0) _ _ (fun y h => by
    rw [valEqZero9 fun z => h ⟨y ∘ e, funext fun p => ?_⟩, zero_mul]
    by_cases q: ∃ a, e a = p
    exacts [by obtain ⟨a, rfl⟩ := q; exact e.injective.extend_apply .., (Function.extend_apply' _ _ _ q).trans (z p q).symm])
    fun y => by rw [indep5, ite_eq_left, one_mul]; exact fun p q => Function.extend_apply' _ _ _ q).symm
/-- 用基数定义wt -/
def wt {J:Type} [Fintype J] (a:J → F):ℕ := #{j | a j = 1}
/-- 取logAbs为(Nat.log 2 w+1)^3 -/
def logAbs (w:ℕ):ℕ := (Nat.log 2 w+1)^3
omit [Val] in
/-- 把求和化为二重和 -/
lemma sumEqElim {J J':Type} [Fintype J] [Fintype J'] (f:(J ⊕ J' → F) → sm3) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := inlEqSum f
omit [Val] in
/-- 二进循环中有a=0∨a=1 -/
lemma aId3 (a:F):a = 0 ∨ a = 1 := by revert a; decide
end
end APF.DCB
end

/- P.M59936 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [V:Val]
namespace CardAbs
/-- 由单调性验证sm14 -/
lemma smGt114 {ι:Type} [Nonempty ι] {m n:ℕ} {a:(ι → F) → Fin m → F} {b:(ι → F) → Fin n → F}
    (ha: ∀ i, CompH (a · i)) (hb: ∀ i, CompH (b · i)):sm14 (m+n) fun x => adjTop (fldNorm (a x) = fldNorm (b x)) := by
  refine (smGt8 (constGt (w := m+n) ha) (constGt (w := m+n) hb)).mono (by simp) fun x => propextExactsEq ?_
  rw [← injA.eq_iff, sumEqSubsetEq (Nat.le_add_right m n), sumEqSubsetEq (Nat.le_add_left n m)]
omit V in
/-- 推出∑j∈S,fldNorm (a j)<2^(v+n) -/
lemma sumLtPow4 {J:Type} {v n:ℕ} {S:Finset J} (h: #S ≤ 2^n) (a:J → Fin v → F) :
    ∑ j ∈ S, fldNorm (a j) < 2^(v+n) := by
  have h1: ∑ j ∈ S, fldNorm (a j) ≤ #S*(2^v-1) :=
    sum_le_card_nsmul _ _ _ fun j _ => Nat.le_sub_one_of_lt (powLt _)
  have h2:2^n*(2^v-1) < 2^n*2^v :=
    Nat.mul_lt_mul_of_pos_left (Nat.sub_one_lt (by positivity)) (by positivity)
  have h3 := Nat.mul_le_mul_right (2^v-1) h
  rw [pow_add, mul_comm]; omega
omit V in
/-- 选取函数H给出m的下界 -/
lemma sum709 {J:Type} {m:ℕ} {S:Finset J} (h: #S ≤ 2*m) :
    ∃ H:Bool → Finset J, (∀ b, #(H b) ≤ m) ∧ ∀ f:J → ℕ, ∑ j ∈ S, f j = ∑ j ∈ H true, f j + ∑ j ∈ H false, f j := by
  obtain ⟨A, hA, hc⟩ := exists_subset_card_eq (s := S) (n := min m #S) (min_le_right _ _)
  refine ⟨fun b => cond b (S \ A) A, ?_, fun f => (sum_sdiff hA).symm⟩
  rintro (_ | _)
  · simp [hc]
  · simp only [Bool.cond_true, card_sdiff_of_subset hA, hc]; omega
/-- 选取s控制和 -/
lemma ncardLePow {J:Type} {v:ℕ} (n:ℕ): ∃ s, s+8*(v+n)+15 ≤ 2^n*(15*(v+1)) ∧
    ∀ (S:Finset J) (ι:Type) [Nonempty ι] (a:(ι → F) → J → Fin v → F) (o:(ι → F) → Fin (v+n) → F),
      Finset.card S ≤ 2^n → (∀ j i, CompH (a · j i)) → (∀ i, CompH (o · i)) →
      sm14 s fun x => adjTop (fldNorm (o x) = ∑ j ∈ S, fldNorm (a x j)) := by
  induction n with
  | zero =>
    refine ⟨2*v, by omega, fun S ι _ a o hS ha ho => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact (smGt114 (b := fun _ => (0:Fin 0 → F)) ho nofun).mono (by omega) fun x => by simp [sumE]
    · obtain rfl:S = {j} := eq_singleton_iff_unique_mem.2 ⟨hj, fun i hi => card_le_one.1 hS i hi j hj⟩
      exact (smGt114 ho (ha j)).mono (by omega) fun x => by simp
  | succ n ih =>
    obtain ⟨s, hs, ih⟩ := ih
    refine ⟨2*(v+n)+(2*s+(6*(v+(n+1))+1)), by rw [pow_succ, mul_right_comm]; omega,
      fun S ι _ a o hS ha ho => ?_⟩
    obtain ⟨H, hH, e⟩ := sum709 (m := 2^n) (hS.trans_eq (pow_succ' 2 n))
    have hw:v+n ≤ v+(n+1) := by omega
    refine (smGt13 (w := v+n) (v := fun x b => ∑ j ∈ H b, fldNorm (a x j))
      (p := fun x c => fldNorm (o x) = c true+c false) (fun x b => sumLtPow4 (hH b) _)
      (smGt fun b => ih (H b) (ι ⊕ Bool × Fin (v+n)) (fun x => a fun i => x (.inl i))
        (fun x i => x (.inr (b, i))) (hH b) (fun j i => (ha j i).suppAlg Sum.inl) fun i => CompH.exHt _)
      (sm40 (smGtAdd (v+(n+1)) (a := fun x => mvPId6 _ fun i => x (.inr (true, i)))
        (b := fun x => mvPId6 _ fun i => x (.inr (false, i))) (constGt fun _ => CompH.exHt _) (constGt fun _ => CompH.exHt _)
        (fun i => (ho i).suppAlg Sum.inl) (CompH.const 0)) fun x => ?_)).mono (by simp) fun x => by rw [e]
    simp only [sumEqSubsetEq hw, ZMod.val_zero, add_zero]
omit V in
/-- 推出∃n,m≤2^n∧2^n≤2*m+1 -/
lemma distStrictBd (m:ℕ): ∃ n, m ≤ 2^n ∧ 2^n ≤ 2*m+1 := by
  refine ⟨Nat.clog 2 m, Nat.le_pow_clog one_lt_two _, ?_⟩
  rcases le_or_gt m 1 with h | h
  · simp [Nat.clog_of_right_le_one h]
  · have := Nat.pow_pred_clog_lt_self 2 h
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h), pow_succ]; omega
variable {ι J:Type} [Nonempty ι] [Fintype J]
/-- 构造sm14所需见证 -/
lemma smGtSum3 {v w:ℕ} {a:(ι → F) → J → Fin v → F} {o:(ι → F) → Fin w → F} (ha: ∀ j i, CompH (a · j i))
    (ho: ∀ i, CompH (o · i)) :
    sm14 (45*(card J*(v+1))+w) fun x => adjTop (fldNorm (o x) = ∑ j, fldNorm (a x j)) := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact (smGt114 (b := fun _ => (0:Fin 0 → F)) ho nofun).mono (by omega) fun x => by simp [sumE]
  obtain ⟨n, h1, h2⟩ := distStrictBd (card J)
  obtain ⟨s, hs, ht⟩ := ncardLePow (J := J) (v := v) n
  refine (smGt13 (G := Unit) (w := v+n) (v := fun x _ => ∑ j, fldNorm (a x j))
    (p := fun x c => fldNorm (o x) = c ()) (fun x _ => sumLtPow4 h1 _)
    (smGt fun b => ht univ (ι ⊕ Unit × Fin (v+n)) (fun x => a fun i => x (.inl i))
      (fun x i => x (.inr (b, i))) h1 (fun j i => (ha j i).suppAlg Sum.inl) fun i => CompH.exHt _)
    (smGt114 (fun i => (ho i).suppAlg Sum.inl) fun i => CompH.exHt (Sum.inr ((), i)))).mono ?_ fun x => rfl
  have h3:2^n ≤ 3*card J := by have:0 < card J := Fintype.card_pos; omega
  have h4 := Nat.mul_le_mul_right (15*(v+1)) h3
  have h5:3*card J*(15*(v+1)) = 45*(card J*(v+1)) := by ring
  simp only [Fintype.card_unit]; omega
omit [Nonempty ι] in
omit V in
/-- 逐项，将权重展开为有限和 -/
lemma sum41 (a:J → F):wt a = ∑ j, fldNorm fun _:Fin 1 => a j := by
  rw [wt, card_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases aId3 (a j) with e | e <;> simp [e, sumE, ZMod.val_one]
omit V [Nonempty ι] in
/-- 二进循环中有wt a≤card J -/
lemma eNNRealLeMul (a:J → F):wt a ≤ card J := card_le_univ _
/-- 由单调性验证sm14 -/
lemma countA {w:ℕ} {a:(ι → F) → J → F} {o:(ι → F) → Fin w → F} (ha: ∀ j, CompH (a · j))
    (ho: ∀ i, CompH (o · i)):sm14 (90*card J+w) fun x => adjTop (fldNorm (o x) = wt (a x)) :=
  (smGtSum3 (a := fun x j (_:Fin 1) => a x j) (fun j _ => ha j) ho).mono (by omega) fun x => by rw [sum41]
/-- 以j-1为首项构造prev2 -/
def prev2 {n:ℕ} (j:Fin n):Fin n := ⟨j-1, (Nat.sub_le _ _).trans_lt j.2⟩
omit V in
/-- 用prev2刻画量化式 -/
lemma iffPrev {n N:ℕ} (o:Fin n → F):(∀ j, o j = adjTop (j.1 < N)) ↔
    (∀ j, o j = 1 → o (prev2 j) = 1) ∧ wt o ≤ N ∧ (wt o < N → ∀ j, o j = 1) := by
  simp only [iffAE]
  have key:(∀ j, o j = 1 → o (prev2 j) = 1) → ∀ j:Fin n, j.1 < wt o ↔ o j = 1 := fun h j => by
    refine Fin.lt_card_filter_univ_iff_apply_of_imp (o · = 1) fun i k hk hi => ?_
    obtain ⟨i, hi'⟩ := i
    induction i with
    | zero => rwa [show k = ⟨0, hi'⟩ from Fin.ext (Nat.le_zero.1 hk)]
    | succ i ih =>
      rcases hk.eq_or_lt with e | l
      exacts [e ▸ hi, ih (by omega) (Nat.le_of_lt_succ l) (h _ hi)]
  have hn:wt o ≤ n := (eNNRealLeMul o).trans_eq (Fintype.card_fin n)
  constructor
  · intro h
    have mono: ∀ j, o j = 1 → o (prev2 j) = 1 := fun j hj => (h _).2 ((Nat.sub_le _ _).trans_lt ((h j).1 hj))
    refine ⟨mono, not_lt.1 fun l => ?_, fun l j => ?_⟩
    · exact lt_irrefl N ((h ⟨N, l.trans_le hn⟩).1 ((key mono _).1 l))
    · rcases hn.eq_or_lt with e | l'
      · exact (key mono j).1 (j.2.trans_eq e.symm)
      · exact absurd ((key mono ⟨_, l'⟩).2 ((h _).2 l)) (lt_irrefl _)
  · rintro ⟨mono, h1, h2⟩ j
    rcases h1.eq_or_lt with e | l
    · rw [← key mono, e]
    · exact iff_of_true (h2 l j) (((key mono j).2 (h2 l j)).trans l)
omit [Nonempty ι] in
/-- 构造sm14所需见证 -/
lemma smGt24 {n w:ℕ} {a:(ι → F) → Fin w → F} {o:(ι → F) → Fin n → F} (ha: ∀ i, CompH (a · i))
    (ho: ∀ i, CompH (o · i)):sm14 (200*(n+w+1)) fun x => adjTop (∀ j, o x j = adjTop (j.1 < fldNorm (a x))) := by
  have c: ∀ t, CompH fun x:ι ⊕ Option (Fin (n+w)) → F => x (.inr t) := fun t => CompH.exHt _
  have ho' := fun j => (ho j).suppAlg (Sum.inl:ι → ι ⊕ Option (Fin (n+w)))
  have ha' := constGt (w := n+w) fun j => (ha j).suppAlg (Sum.inl:ι → ι ⊕ Option (Fin (n+w)))
  refine sm27 (smGt6 (smGt3 (smGt3 (countA ho' fun i => c (some i))
    (smSmGt5.smGt7 (n+w) (fun i => c (some i)) ha' (CompH.const 0) (c none)))
    (smGt3 (smGt fun j => smGt2 (ho' j) (ho' (prev2 j)) (ho' j) fun p q _ => p = 1 → q = 1)
    (smGt3 (smSmGt5.smGt7 (n+w) (fun i => c (some i)) ha' (CompH.const 1) (CompH.const 1))
      (smGt fun j => smGt2 (c none) (ho' j) (ho' j) fun p q _ => p = 1 → q = 1))))
    (fun x t => t.elim (adjTop (wt (o x) < fldNorm (a x))) (valLeOne (n+w) (wt (o x)))) fun x u => ?_) (by simp; omega)
  have hlt:wt (o x) < 2^(n+w) :=
    ((eNNRealLeMul _).trans (by simp)).trans_lt (Nat.lt_two_pow_self (n := n+w))
  simp only [Sum.elim_inl, Sum.elim_inr, sumEqSubsetEq (Nat.le_add_left w n), zero_ne_one, and_false, or_false, and_true,
    true_iff, ← le_iff_lt_or_eq, iffPrev]
  refine (and_congr_left' ⟨fun h => funext ?_, ?_⟩).trans (and_congr_right ?_)
  · rintro (_ | i)
    exacts [iffAE.2 (h.1 ▸ h.2), congrFun (aId2 h.1) i]
  · rintro rfl
    simp only [Option.elim, kId hlt, pIff, and_self]
  · rintro rfl
    simp only [Option.elim, kId hlt, pIff, imp_forall_iff]
end CardAbs
end
end APF.DCB
end

/- P.M96772 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
namespace CardAbs
variable {T:ℕ}
/-- 按条件分段定义mvPE -/
def mvPE (T i:ℕ):zMod T := fun j => if j.1 = i then 1 else 0
/-- 逐点得mvPE T i+mvPE T i=0 -/
lemma addEqZero14 (i:ℕ):mvPE T i+mvPE T i = 0 := funext fun _ => CharTwo.add_self_eq_zero _
/-- 逐分支定义zMod155 -/
def zMod155 (c:zMod T → ℕ):ℕ → zMod T → ℕ
  | 0, g => c g
  | i+1, g => zMod155 c i g+zMod155 c i (g+mvPE T i)
variable {c:zMod T → ℕ} {m:ℕ}
/-- 整数运算得zMod155 c i g≤2^i*m -/
lemma powBd730 (h: ∀ g, c g ≤ m): ∀ i g, zMod155 c i g ≤ 2^i*m
  | 0, g => by simpa [zMod155] using h g
  | i+1, g => by
    have h1 := powBd730 h i g
    have h2 := powBd730 h i (g+mvPE T i)
    rw [zMod155, pow_succ, mul_right_comm]; omega
/-- 推出∑g,zMod155 c i g=2^i*∑g,c g -/
lemma sum391: ∀ i, ∑ g, zMod155 c i g = 2^i * ∑ g, c g
  | 0 => by simp [zMod155]
  | i+1 => by
    have: ∑ g, zMod155 c i (g+mvPE T i) = ∑ g, zMod155 c i g :=
      Equiv.sum_comp (Equiv.addRight (mvPE T i)) (zMod155 c i)
    simp only [zMod155, sum_add_distrib, this, sum391 i]; ring
/-- 将zMod155值化为zMod155 c i g -/
lemma add481: ∀ i j, j < i → ∀ g, zMod155 c i (g+mvPE T j) = zMod155 c i g
  | i+1, j, h, g => by
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | l
    · rw [zMod155, zMod155, add_assoc, addEqZero14, add_zero, add_comm]
    · rw [zMod155, zMod155, add_right_comm, add481 i j l, add481 i j l]
/-- 对S归纳得c g=c 0 -/
lemma singleIndOnEq (h: ∀ j < T, ∀ g, c (g+mvPE T j) = c g) (g):c g = c 0 := by
  have: ∀ S:Finset (Fin T), c (∑ i ∈ S, Pi.single i (g i)) = c 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have e:(Pi.single a 1:zMod T) = mvPE T a := funext fun j => by simp [mvPE, Pi.single_apply, Fin.ext_iff]
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide: ∀ c:F, c = 0 ∨ c = 1) (g a) with k | k <;> simp [k, e, h a a.2]
  simpa [univ_sum_single] using this univ
/-- 化简得zMod155 c T g=∑g,c g -/
lemma sum276 (g):zMod155 c T g = ∑ g, c g := by
  have k := singleIndOnEq (add481 (c := c) T)
  have := sum391 (c := c) T
  simp only [k, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul] at this
  rw [k]; exact Nat.eq_of_mul_eq_mul_left (by positivity) this
/-- 用量化式刻画zMod155 -/
lemma succIff (r:zMod T → Fin (T+1) → ℕ):(∀ g i, r g i = zMod155 c i g) ↔
    ∀ g, r g 0 = c g ∧ ∀ i:Fin T, r g i.succ = r g i.castSucc+r (g+mvPE T i) i.castSucc := by
  refine ⟨fun h g => ⟨h g 0, fun i => by rw [h, h, h]; rfl⟩, fun h g i => ?_⟩
  induction i using Fin.induction generalizing g with
  | zero => exact (h g).1
  | succ i ih => rw [(h g).2, ih, ih]; rfl
variable [Val] {ι J:Type} [Fintype J]
/-- 构造sa7所需见证 -/
lemma sumGt46 {a:(ι → F) → J → F} (ha: ∀ j, CompH (a · j)) {σ:ℕ} (hσ:σ < 2^(2*T+1))
    (hJA:card J ≤ 2^T):sa7 (100*(card J+(T+1)^2)) fun x:zMod T → ι → F =>
      adjTop (∑ g, wt (a (x g)) ≤ σ) := by
  let B := Fin (T+1) × Fin (2*T+1)
  have v: ∀ g i k, CompH fun x:zMod T × (ι ⊕ B) → F => x (g, .inr (i, k)) := fun _ _ _ => CompH.exHt _
  have:Nonempty (zMod T × (ι ⊕ B)) := ⟨0, .inr (0, 0)⟩
  refine smArg (elimGt2 (prodGt3 (smGt3 (smGt3 (countA (fun j => (ha j).suppAlg fun i => (0, .inl i)) (v 0 0))
    (smGt fun i:Fin T => smGtAdd _ (v 0 i.castSucc) (v (mvPE T i) i.castSucc) (v 0 i.succ) (CompH.const 0)))
    (smSmGt5.smGt7 _ (v 0 (.last T)) (fun k => CompH.const (valLeOne (2*T+1) σ k)) (CompH.const 1) (CompH.const 1)))))
    (by simp [B]; nlinarith [Nat.zero_le (T^2)]) fun x => ?_
  have hlt: ∀ (i:Fin (T+1)) g, zMod155 (fun g => wt (a (x g))) i g < 2^(2*T+1) := fun i g =>
    calc _ ≤ 2^i.1*2^T := powBd730 (fun g => (eNNRealLeMul _).trans hJA) i g
      _ < _ := by rw [← pow_add]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
  simp only [prodId, add_zero, Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, and_true, true_iff, kId hσ,
    ← le_iff_lt_or_eq]
  refine (smSmGt5.sumEqP (fun g p => valLeOne _ (zMod155 (fun g => wt (a (x g))) p.1 g) p.2) fun b => ?_).symm
  rw [forall_and, ← succIff (c := fun g => wt (a (x g))) fun g i => fldNorm fun k => b g (i, k)]
  refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (aId2 (h g p.1)) p.2, ?_⟩).trans
    (and_congr_right ?_)
  · rintro rfl g i
    exact kId (hlt i g)
  · rintro rfl
    simp only [kId (hlt _ _)]
    simp only [Fin.val_last, sum276, forall_const]
/-- 用sumGt46推出sa7 -/
lemma sqrtLeAdd {a:(ι → F) → J → F} (ha: ∀ j, CompH (a · j)) (σ:ℕ) (hJA:card J ≤ 2^T) :
    sa7 (100*(card J+(T+1)^2)) fun x:zMod T → ι → F => adjTop (∑ g, wt (a (x g)) ≤ σ) := by
  rcases lt_or_ge σ (2^(2*T+1)) with h | h
  · exact sumGt46 ha h hJA
  refine smArg (mat12.loc oneGt) le_rfl fun x => ?_
  rw [prod_const_one, one2]
  calc _ ≤ Finset.card univ*2^T := sum_le_card_nsmul _ _ _ fun g _ => (eNNRealLeMul _).trans hJA
    _ ≤ 2^(2*T+1) := by simp [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ σ := h
end CardAbs
end
end APF.DCB
end

/- P.M78752 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
section
variable {J smEnd Kv:Type}
/-- 要求二进循环中传递c条件 -/
def InlInrH (c:J → Bool ⊕ smEnd → F) (i j:J):Prop :=
  c i (.inl true) = 1 ∧ c j (.inl true) = 1 ∧ ∀ k, c i (.inr k) = c j (.inr k)
/-- 要求存在j满足各项条件 -/
def rangeRenaming (c:J → Bool ⊕ smEnd → F):Prop := ∀ i, c i (.inl true) = 1 →
  ∃ j, InlInrH c i j ∧ c i (.inl false) ≠ c j (.inl false) ∧ ∀ k, InlInrH c i k → k = i ∨ k = j
/-- 由adjTop构造PrA -/
def PrA (x:J × ((Bool ⊕ smEnd) ⊕ Kv) → F):sm3 := adjTop (rangeRenaming (fun j k => x (j, .inl k)) ∧
  ∀ i j, InlInrH (fun j k => x (j, .inl k)) i j → ∀ k, x (i, .inr k) = x (j, .inr k))
/-- 由adjTop构造DeductionA -/
def DeductionA (x:J × (smEnd ⊕ Kv) → F):sm3 :=
  adjTop (∀ i j, (∀ k, x (i, .inl k) = x (j, .inl k)) → ∀ k, x (i, .inr k) = x (j, .inr k))
end
/-- 要求存在c满足有界条件 -/
def MaskH:Prop := ∃ c, ∀ (J Kv:Type) [Fintype J] [Fintype Kv] (i a k:ℕ), card J ≤ 2^i*a → a ≤ 2^k →
  ∃ (J':Type) (_:Fintype J') (ν:(J → F) → J → J'), card J' ≤ c*(i+1)*a ∧
  (∀ S, wt S ≤ a → Set.InjOn (ν S) {j | S j = 1}) ∧
  sm14 (c*(i+1)*(2^i*a)*(card Kv+k+i+1)) fun x:J ⊕ (J ⊕ J') × Kv → F =>
    adjTop (wt (fun j => x (.inl j)) ≤ a ∧ ∀ p k, x (.inr (.inr p, k)) =
      ∑ j, adjTop (x (.inl j) = 1 ∧ ν (fun j => x (.inl j)) j = p)*x (.inr (.inl j, k)))
section
variable {J J' T T' V:Type}
/-- 要求二进循环中传递π条件 -/
def IsAlgInlIdCond (c:J → Bool ⊕ T → F) (π:J → J):Prop := ∀ i, π (π i) = i ∧ (c i (.inl true) ≠ 1 → π i = i) ∧
  (c i (.inl true) = 1 → c i (.inl false) ≠ c (π i) (.inl false) ∧ ∀ k, InlInrH c i k ↔ k = i ∨ k = π i)
omit [Val] in
/-- 选取π满足IsAlgInlIdCond -/
lemma fderivE (c:J → Bool ⊕ T → F): ∃ π, rangeRenaming c → IsAlgInlIdCond c π := by
  by_cases h:rangeRenaming c
  swap; · exact ⟨id, (absurd · h)⟩
  choose π a b e using h
  refine ⟨fun i => if h:_ then π i h else i, fun _ i => ?_⟩
  by_cases h:c i (.inl true) = 1
  swap; · simp [h]
  have m := a i h
  simp only [dite_eq_left h, dite_eq_left m.2.1]
  refine ⟨((e _ m.2.1 i ⟨m.2.1, h, fun k => (m.2.2 k).symm⟩).resolve_left fun o => b i h (by rw [← o])).symm,
    (absurd h ·), fun _ => ⟨b i h, fun k => ⟨e i h k, ?_⟩⟩⟩
  rintro (rfl | rfl); exacts [⟨h, h, fun _ => rfl⟩, m]
omit [Val] in
/-- 用量化式刻画rangeRenaming -/
lemma IsAlgInlIdCond.midFldGt {c:J → Bool ⊕ T → F} {π} (h:IsAlgInlIdCond c π) (c':J → Bool ⊕ T' → F)
    (a: ∀ i, c' i (.inl true) = 1 → c i (.inl true) = 1 ∧ c' (π i) (.inl true) = 1)
    (b: ∀ i, c' i (.inl false) = c i (.inl false))
    (t: ∀ i j, (∀ k, c' i (.inr k) = c' j (.inr k)) ↔ ∀ k, c i (.inr k) = c j (.inr k)):rangeRenaming c' ∧ ∀ x:J → V → F,
    (∀ i j, InlInrH c' i j → ∀ k, x i k = x j k) ↔ ∀ i, c' i (.inl true) = 1 → ∀ k, x i k = x (π i) k := by
  have k1A: ∀ i, c' i (.inl true) = 1 → InlInrH c' i (π i) := fun i m =>
    ⟨m, (a i m).2, (t ..).2 ((((h i).2.2 (a i m).1).2 _).2 (.inr rfl)).2.2⟩
  have k2A: ∀ i k, InlInrH c' i k → k = i ∨ k = π i := fun i k m =>
    (((h i).2.2 (a i m.1).1).2 _).1 ⟨(a i m.1).1, (a k m.2.1).1, (t ..).1 m.2.2⟩
  refine ⟨fun i m => ⟨_, k1A i m, by rw [b, b]; exact ((h i).2.2 (a i m).1).1, k2A i⟩,
    fun x => ⟨fun e i m => e _ _ (k1A i m), fun e i j m => ?_⟩⟩
  rcases k2A i j m with rfl | rfl; exacts [fun _ => rfl, e i m.1]
omit [Val] in
/-- 化简得PrA y'=∏κ,PrA (y κ) -/
lemma prod6 {K:Type} [Fintype K] {I:K → Type} (y: ∀ κ, I κ × ((Bool ⊕ T) ⊕ V) → F) (y':J × ((Bool ⊕ T') ⊕ V) → F)
    (ν: ∀ κ, I κ → J) (h0: ∀ j, y' (j, .inl (.inl true)) = 1 → ∃ κ i, y κ (i, .inl (.inl true)) = 1 ∧ ν κ i = j)
    (h: ∀ κ i, y κ (i, .inl (.inl true)) = 1 → (∀ b, y' (ν κ i, .inl (.inl b)) = y κ (i, .inl (.inl b))) ∧
      (∀ k, y' (ν κ i, .inr k) = y κ (i, .inr k)) ∧ (∀ κ' j, InlInrH (fun j k => y' (j, .inl k)) (ν κ i) (ν κ' j) → κ = κ') ∧
      ∀ j, y κ (j, .inl (.inl true)) = 1 → (ν κ i = ν κ j → i = j) ∧ ((∀ k, y' (ν κ i, .inl (.inr k)) =
        y' (ν κ j, .inl (.inr k))) ↔ ∀ k, y κ (i, .inl (.inr k)) = y κ (j, .inl (.inr k)))):PrA y' = ∏ κ, PrA (y κ) := by
  have k1A: ∀ κ i j, InlInrH (fun j k => y κ (j, .inl k)) i j → InlInrH (fun j k => y' (j, .inl k)) (ν κ i) (ν κ j) :=
    fun κ i j m => ⟨((h κ i m.1).1 _).trans m.1, ((h κ j m.2.1).1 _).trans m.2.1, ((h κ i m.1).2.2.2 j m.2.1).2.2 m.2.2⟩
  have k2A: ∀ κ i j, y κ (i, .inl (.inl true)) = 1 → InlInrH (fun j k => y' (j, .inl k)) (ν κ i) j →
      ∃ k, ν κ k = j ∧ InlInrH (fun j k => y κ (j, .inl k)) i k := fun κ i j a m => by
    obtain ⟨κ', k, b, rfl⟩ := h0 j m.2.1
    obtain rfl := (h κ i a).2.2.1 _ _ m
    exact ⟨k, rfl, a, b, ((h κ i a).2.2.2 k b).2.1 m.2.2⟩
  simp only [PrA, prodId]
  refine propextExactsEq ⟨fun H κ => ⟨fun i a => ?_, fun i j m k => ?_⟩, fun H => ⟨fun i b => ?_, fun i j n k => ?_⟩⟩
  · obtain ⟨j, n, r, u⟩ := H.1 (ν κ i) (((h κ i a).1 _).trans a)
    obtain ⟨j, rfl, m⟩ := k2A κ i j a n
    exact ⟨j, m, by simpa only [(h κ i a).1, (h κ j m.2.1).1] using r, fun k e => (u _ (k1A κ i k e)).imp
      ((h κ k e.2.1).2.2.2 i a).1 ((h κ k e.2.1).2.2.2 j m.2.1).1⟩
  · simpa only [(h κ i m.1).2.1, (h κ j m.2.1).2.1] using H.2 _ _ (k1A κ i j m) k
  · obtain ⟨κ, i, a, rfl⟩ := h0 i b
    obtain ⟨j, m, r, u⟩ := (H κ).1 i a
    refine ⟨_, k1A κ i j m, by simpa only [(h κ i a).1, (h κ j m.2.1).1] using r, fun k n => ?_⟩
    obtain ⟨k, rfl, e⟩ := k2A κ i k a n
    exact (u k e).imp (congrArg _) (congrArg _)
  · obtain ⟨κ, i, a, rfl⟩ := h0 i n.1
    obtain ⟨j, rfl, m⟩ := k2A κ i j a n
    simpa only [(h κ i m.1).2.1, (h κ j m.2.1).2.1] using (H κ).2 _ _ m k
variable [Fintype J] {π:J → J} {R:J → Prop} (h: ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
include h
omit [Val] in
/-- 把连乘化为分段连乘 -/
lemma prod_pair {M:Type} [CommMonoid M] (g:J → M) :
    ∏ j, g j = ∏ j:{j // R j}, (g j*if π j = j then 1 else g (π j)) := by
  rw [← prod_subtype (univ.filter R) (by simp) fun j => g j*if π j = j then 1 else g (π j), prod_mul_distrib,
    ← prod_filter_mul_prod_filter_not univ R, prod_ite, prod_const_one, one_mul]
  exact congrArg _ (prod_nbij' π π (by simp; grind) (by simp; grind) (by grind) (by grind) (by grind))
omit [Val] in
/-- 由sum_subtype推得sum_pair -/
lemma sum_pair {M:Type} [AddCommMonoid M] (g:J → M) :
    ∑ j, g j = ∑ j:{j // R j}, (g j+if π j = j then 0 else g (π j)) := by
  rw [← sum_subtype (univ.filter R) (by simp) fun j => g j+if π j = j then 0 else g (π j), sum_add_distrib,
    ← sum_filter_add_sum_filter_not univ R, sum_ite, sum_const_zero, zero_add]
  exact congrArg _ (sum_nbij' π π (by simp; grind) (by simp; grind) (by grind) (by grind) (by grind))
omit [Val] in
/-- 逐项，将积展开为连乘 -/
lemma cardEqMap [Fintype V] (f:J → V → sm3): ∑ u:J → V, adjTop (∀ j, u j = u (π j)) * ∏ j, f j (u j) =
    ∏ j:{j // R j}, ∑ v, f j v*if π j = j then 1 else f (π j) v := by
  rw [← sum8]
  refine (sum_of_injOn (fun (v:{j // R j} → V) j => if c:R j then v ⟨j, c⟩ else v ⟨π j, by grind⟩)
    (fun v _ v' _ e => funext fun j => by simpa [j.2] using congrFun e j) (by simp) (fun u _ n => ?_) fun v _ => ?_).symm
  · exact mul_eq_zero_of_left (valEqZero9 fun e => n ⟨fun j => u j, by simp, funext fun j => by grind⟩) _
  · rw [prod_pair h, propextExactsEq (iff_true_intro (by grind)), one4, one_mul]
    exact prod_congr rfl fun j _ => by grind
end
end
end APF.DCB
end

/- P.M27676 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι J:Type}
/-- 由induction_on推得smGtSum7 -/
lemma smGtSum7 (S:Finset J): ∀ {ι:Type} {a b:(ι → F) → J → F} {o:(ι → F) → F}, (∀ j, CompH (a · j)) →
    (∀ j, CompH (b · j)) → CompH o → sm14 (129 * #S+1) fun x => adjTop (o x = ∑ j ∈ S, a x j*b x j) := by
  induction S using Finset.induction_on with
  | empty => exact fun _ _ h => smGt2 h h h fun u _ _ => u = 0
  | insert j S k ih =>
    intro ι a b o ha hb ho
    refine sm27 (smGt6 (smGt3 (ih (fun j => (ha j).suppAlg .inl) (fun j => (hb j).suppAlg .inl) (.exHt (.inr ())))
      (smCard3 (g := fun x => ![o fun i => x (.inl i), a (fun i => x (.inl i)) j, b (fun i => x (.inl i)) j, x (.inr ())])
      (fun i => by fin_cases i; exacts [ho.suppAlg _, (ha j).suppAlg _, (hb j).suppAlg _, .exHt _]) fun v => adjTop (v 0 = v 1*v 2+v 3)))
      (fun x _ => ∑ j ∈ S, a x j*b x j) fun x u => ?_) (by simp [k]; omega)
    simp only [sum_insert k, funext_iff, Unique.forall_iff]
    exact and_congr_right fun h => by rw [← show u () = ∑ j ∈ S, a x j*b x j from h]; rfl
/-- 由induction_on推得cardGt10 -/
lemma cardGt10 (S:Finset J): ∀ {ι:Type} {a:(ι → F) → J → F} {o o':(ι → F) → F}, (∀ j, CompH (a · j)) → CompH o →
    CompH o' → sm14 (258 * #S+1) fun x => adjTop (o x = adjTop (1 ≤ #{j ∈ S | a x j = 1}) ∧ o' x = adjTop (2 ≤ #{j ∈ S | a x j = 1})) := by
  induction S using Finset.induction_on with
  | empty => exact fun _ h h' => sm40 (smGt2 h h' h fun u v _ => u = 0 ∧ v = 0) fun x => by simp
  | insert j S k ih =>
    intro ι a o o' ha ho ho'
    refine sm27 (smGt6 (smGt3 (ih (fun j => (ha j).suppAlg .inl) (.exHt (.inr false)) (.exHt (.inr true)))
      (smCard3 (g := fun x => ![o fun i => x (.inl i), o' fun i => x (.inl i), a (fun i => x (.inl i)) j, x (.inr false),
      x (.inr true)]) (fun i => by fin_cases i; exacts [ho.suppAlg _, ho'.suppAlg _, (ha j).suppAlg _, .exHt _, .exHt _]) fun v =>
      adjTop ((v 2 = 1 → v 0 = 1 ∧ v 1 = v 3) ∧ (v 2 ≠ 1 → v 0 = v 3 ∧ v 1 = v 4))))
      (fun x b => adjTop (cond b 2 1 ≤ #{j ∈ S | a x j = 1})) fun x u => ?_) (by simp [k]; omega)
    simp only [funext_iff, Bool.forall_bool, cond, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, filter_insert]
    refine and_congr_right fun h => ?_
    split_ifs with q
    · rw [card_insert_of_notMem (by simp [k]), h.1]; simp [q]; intro; congr!
    · rw [h.1, h.2]; simp [q]; congr!
variable [Fintype J] {P:Type} [Fintype P] [DecidableEq P]
/-- 用条件集定义scalarIm -/
def scalarIm (g:J → P) (A:Finset J):Finset J := {j ∈ A | 2 ≤ #{i ∈ A | g i = g j}}
omit [Val] [Fintype J] [Fintype P] in
/-- 化简得scalarIm g A⊆scalarIm g B -/
lemma scalarInc (g:J → P) {A B} (h:A ⊆ B):scalarIm g A ⊆ scalarIm g B := fun j k => by
  simp only [scalarIm, mem_filter] at *; exact ⟨h k.1, k.2.trans (card_le_card (filter_subset_filter _ h))⟩
omit [Val] in
/-- 用积控制基数 -/
lemma mulLeIm (A:Finset J) (u:ℕ) :
    #{g:J → P | 2*u ≤ #(scalarIm g A)+1} ≤ 2 ^ #A*(#A^u*card P^(card J-u)) := by
  refine (card_le_card (t := (A.powersetCard u).biUnion fun B => {g | ∀ b ∈ B, ∃ a ∈ A, a ∉ B ∧ g a = g b}) fun g h => ?_).trans
    ((card_biUnion_le_card_mul _ _ _ fun B h => ?_).trans (Nat.mul_le_mul_right _ (by simpa using Nat.choose_le_two_pow ..)))
  · obtain ⟨R, r1, r2, addBound⟩ := exists_subset_injOn_image_eq_of_surjOn (f := g) (scalarIm g A) ((scalarIm g A).image g) (by simp [Set.surjOn_image])
    have := mul_card_image_le_card (f := g) (scalarIm g A) 2 fun p q => by
      obtain ⟨j, o, rfl⟩ := mem_image.1 q
      exact (mem_filter.1 o).2.trans (card_le_card fun i => by simp +contextual [scalarIm, (mem_filter.1 o).2])
    rw [← addBound, card_image_of_injOn r2] at this
    obtain ⟨B, b1A, b2A⟩ := exists_subset_card_eq (s := scalarIm g A \ R) (n := u) (by
      have := (mem_filter.1 h).2; rw [card_sdiff_of_subset (coe_subset.1 r1)]; omega)
    refine mem_biUnion.2 ⟨B, mem_powersetCard.2 ⟨b1A.trans (sdiff_subset.trans (filter_subset ..)), b2A⟩,
      mem_filter.2 ⟨mem_univ _, fun b k => ?_⟩⟩
    obtain ⟨a, a1, a2⟩ := mem_image.1 (addBound ▸ mem_image_of_mem g (sdiff_subset (b1A k)))
    exact ⟨a, filter_subset _ _ (r1 a1), fun q => (mem_sdiff.1 (b1A q)).2 a1, a2⟩
  · rw [← Fintype.card_coe]
    choose f f1 f2 f3A using fun (g:({g | ∀ b ∈ B, ∃ a ∈ A, a ∉ B ∧ g a = g b}:Finset (J → P))) (b:B) =>
      (mem_filter.1 g.2).2 b b.2
    refine (Fintype.card_le_of_injective (fun g => (fun b => (⟨f g b, f1 g b⟩:A), fun j:{j // j ∉ B} => g.1 j))
      fun g g' e => Subtype.ext (funext fun j => ?_)).trans (by simp [(mem_powersetCard.1 h).2])
    have e2 := fun j k => congrFun (congrArg Prod.snd e) ⟨j, k⟩
    by_cases k:j ∈ B
    · exact (f3A g ⟨j, k⟩).symm.trans ((e2 _ (f2 g _)).trans ((congrArg (fun a:A => g'.1 a)
        (congrFun (congrArg Prod.fst e) ⟨j, k⟩)).trans (f3A ..)))
    · exact e2 j k
omit [Val] in
/-- 选取g控制乘2的积 -/
lemma scalarBd11 {i a:ℕ} (a0:0 < a) (hJA:card J ≤ 2^i*a): ∃ g:Fin (i+4) → J → Fin (256*a),
    ∀ A:Finset J, #A ≤ a → ∃ r, 2 * #(scalarIm (g r) A) ≤ #A := by
  by_contra h
  push Not at h
  obtain ⟨M, hM⟩: ∃ M:ℝ, M = ((256*a)^card J)^(i+4) := ⟨_, rfl⟩
  have M0:0 < M := hM ▸ by positivity
  have := (card_le_card (s := univ) (t := (range a).biUnion fun s => (univ.powersetCard (s+1)).biUnion fun A =>
    Fintype.piFinset fun _ => {g | 2*(s/4+1) ≤ #(scalarIm g A)+1}) fun g _ => by
      obtain ⟨A, h1, h2⟩ := h g
      have := (h2 0).trans_le (Nat.mul_le_mul_left _ (card_le_card (filter_subset ..)))
      simp only [mem_biUnion, mem_range, mem_powersetCard, Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
      exact ⟨#A-1, by omega, A, ⟨subset_univ _, by omega⟩, fun r => by have := h2 r; omega⟩).trans card_biUnion_le
  refine absurd ((Nat.cast_le (α := ℝ)).2 this) (not_le.2 ?_)
  rw [Nat.cast_sum]
  refine (sum_le_sum (g := fun s => (1/2)^s*(M/4)) fun s k => ?_).trans_lt (by
    rw [← sum_mul]; simp only [card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast
    nlinarith [sum_geometric_two_le a])
  rcases lt_or_ge (card J) (s+1) with q | q
  · rw [powersetCard_eq_empty.2 q]; simp; positivity
  refine (Nat.cast_le.2 (card_biUnion_le_card_mul _ _ ((2^(s+1)*((s+1)^(s/4+1)*(256*a)^(card J-(s/4+1)))) ^
    (i+4)) fun A k => ?_)).trans ?_
  · rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, ← (mem_powersetCard.1 k).2]
    exact Nat.pow_le_pow_left (by simpa using mulLeIm (P := Fin (256*a)) A _) _
  obtain ⟨ρ, ackBd4, hρ⟩: ∃ ρ:ℝ, 0 < ρ ∧ ρ*a = s+1 := ⟨_, by positivity, div_mul_cancel₀ _ (by positivity)⟩
  have real37:ρ ≤ 1 := le_of_mul_le_mul_right (by rw [hρ, one_mul]; exact_mod_cast mem_range.1 k) (Nat.cast_pos.2 a0)
  have c1:((card J).choose (s+1):ℝ)*ρ^(s+1) ≤ (2^i*3)^(s+1) := by
    refine (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div ..) (by positivity)).trans ?_
    have := (Real.pow_div_factorial_le_exp (s+1:ℕ) (by positivity) (s+1)).trans (Real.exp_one_pow _).ge
    rw [div_mul_eq_mul_div, ← mul_pow, mul_pow (2^i)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (this.trans (pow_le_pow_left₀ (by positivity) Real.exp_one_lt_three.le _))
      (by positivity))
    rw [mul_div_assoc', ← mul_pow]; gcongr ?_^_/_
    rify at hJA; push_cast; rw [← hρ]; nlinarith
  obtain ⟨u, hu⟩: ∃ u, s/4+1 = u := ⟨_, rfl⟩
  have c2:(2:ℝ)^(s+1)*((s+1)^u*(256*a)^(card J-u)) ≤ (1/2)^(s+1)*ρ^u*(256*a)^card J := by
    have:(2:ℝ)^(s+1) ≤ (1/2)^(s+1)*256^u := by
      rw [one_div, inv_pow, le_inv_mul_iff₀ (by positivity), ← pow_add, show (256:ℝ) = 2^8 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by omega)
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq ?_)
    rw [← hρ, ← pow_sub_mul_pow _ (show u ≤ card J by omega)]; simp only [mul_pow]; ring
  rw [hu, card_powersetCard, card_univ]; push_cast
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c2 _) (by positivity)).trans ?_
  rw [mul_pow, mul_pow, ← hM, ← pow_mul ρ, pow_right_comm, ← mul_assoc, mul_left_comm, mul_div_assoc', mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ackBd4.le real37
    (show s+1 ≤ u*(i+4) by nlinarith [show s+1 ≤ u*4 by omega])) (by positivity)).trans c1) (by positivity)).trans ?_) M0.le
  rw [← mul_pow, show (1/2:ℝ)^(i+4)*(2^i*3) = 3/16 by rw [pow_add, one_div, inv_pow]; field_simp; norm_num,
    pow_succ, div_eq_mul_inv _ 4]
  refine (mul_le_mul (pow_le_pow_left₀ (b := 1/2) (by norm_num) (by norm_num) s) (show 3/16 ≤ (1/4:ℝ) by norm_num)
    (by norm_num) (by positivity)).trans (by norm_num)
/-- 用le_trans推出MaskH -/
theorem intSubr:MaskH := by
  refine ⟨10^4, fun J Kv _ _ i a k hJA ha => ?_⟩
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨Empty, inferInstance, fun _ => isEmptyElim, by simp, fun _ _ j => isEmptyElim j,
      sm40 oneGt fun x => by simp [wt]⟩
  have a0:0 < a := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hJA)
  obtain ⟨g, hg⟩ := scalarBd11 a0 hJA
  obtain ⟨D, hD⟩: ∃ D, i+4 = D+1 := ⟨i+3, rfl⟩
  revert g; rw [hD]; intro g hg
  let G := fun t => g (Fin.ofNat _ t)
  obtain ⟨A, A0A, As⟩: ∃ A:(J → F) → ℕ → Finset J, (∀ S, A S 0 = univ.filter (S · = 1)) ∧
    ∀ S t, A S (t+1) = scalarIm (G t) (A S t) := ⟨fun S t => t.rec {j | S j = 1} fun t B => scalarIm (G t) B, fun _ => rfl, fun _ _ => rfl⟩
  have analyticAtGtPolynomial: ∀ S, Antitone (A S) := fun S => antitone_nat_of_succ_le fun t => As S t ▸ filter_subset ..
  have minpolyIdentity: ∀ q (r:Fin (D+1)), Fin.ofNat (D+1) ((D+1)*q+r) = r := fun q r => Fin.ext (by
    simp [Nat.mod_eq_of_lt r.2])
  have fin: ∀ S j, ∃ t, wt S ≤ a → S j = 1 → t < (D+1)*(k+1) ∧ ∀ s, j ∈ A S s ↔ s ≤ t := fun S j => by
    by_cases h:wt S ≤ a ∧ S j = 1
    swap; · exact ⟨0, fun p q => absurd ⟨p, q⟩ h⟩
    have: ∀ q, 2^q * #(A S ((D+1)*q)) ≤ a := fun q => by
      induction q with
      | zero => simpa [A0A, wt] using h.1
      | succ q ih =>
        obtain ⟨r, e⟩ := hg _ ((Nat.le_mul_of_pos_left _ (by positivity)).trans ih)
        have := card_le_card ((analyticAtGtPolynomial S (show (D+1)*q+r+1 ≤ (D+1)*(q+1) by have := r.2; linarith)).trans
          ((As ..).le.trans (scalarInc _ (analyticAtGtPolynomial S (Nat.le_add_right ..)))))
        simp only [G, minpolyIdentity] at this
        exact le_trans (by rw [pow_succ, mul_assoc]; gcongr; omega) ih
    have e:j ∉ A S ((D+1)*(k+1)) := fun q => by
      have := (Nat.le_mul_of_pos_right _ (card_pos.2 ⟨j, q⟩)).trans (this _); omega
    have ex: ∃ t, j ∉ A S t := ⟨_, e⟩
    have l := Nat.find_min' ex e
    have z:Nat.find ex ≠ 0 := by simp [A0A, h.2]
    exact ⟨Nat.find ex-1, fun _ _ => ⟨by omega, fun s => ⟨fun q => by_contra fun r => Nat.find_spec ex (analyticAtGtPolynomial S (by omega) q),
      fun q => not_not.1 (Nat.find_min ex (by omega))⟩⟩⟩
  choose τ hτ using fin
  refine ⟨Fin (D+1) × Fin (256*a), inferInstance, fun S j => (Fin.ofNat _ (τ S j), G (τ S j) j), by simp [← hD]; nlinarith,
    fun S h j hj j' hj' e => ?_, ?_⟩
  · wlog l:τ S j ≤ τ S j' generalizing j j'
    · exact (this _ hj' _ hj e.symm (le_of_not_ge l)).symm
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have m := ((hτ S j h hj).2 _).2 le_rfl
    refine by_contra fun n => absurd (((hτ S j h hj).2 (τ S j+1)).1 ?_) (by omega)
    exact As .. ▸ mem_filter.2 ⟨m, one_lt_card.2 ⟨j, by simp [m], j', mem_filter.2 ⟨((hτ S j' h hj').2 _).2 l,
      (congrArg (g · j') e1).trans e2.symm⟩, n⟩⟩
  obtain ⟨T, hT⟩: ∃ T, (D+1)*(k+1) = T := ⟨_, rfl⟩
  let B := (Fin T × J ⊕ Fin T × Fin (256*a) × Bool) ⊕ J × Fin (D+1)
  let al := fun (x:(J ⊕ (J ⊕ Fin (D+1) × Fin (256*a)) × Kv) ⊕ B → F) (t:Fin (T+1)) j =>
    x (Fin.cases (.inl (.inl j)) (fun t => .inr (.inl (.inl (t, j)))) t)
  have fib: ∀ (c:ℕ) (f:J → Fin (256*a)), ∑ p, (c * #{j | f j = p}+1) = c*card J+256*a := fun c f => by
    rw [sum_add_distrib, ← mul_sum, ← card_eq_sum_card_fiberwise (by simp)]; simp
  have all: ∀ {ι J:Type} [Fintype J] {s:J → ℕ} {p:J → (ι → F) → Prop}, (∀ j, sm14 (s j) fun x => adjTop (p j x)) →
      sm14 (∑ j, s j) fun x => adjTop (∀ j, p j x) := fun h => sm40 (sm14.prodCard h) fun x => (prodId _).symm
  refine sm27 (smGt6 (B := B) (smGt3 (smGt3 (smGtBd2 (w := k+i) (n := a) (fun j => CompH.exHt (.inl (.inl j)))
    (hJA.trans_lt (by rw [pow_succ, pow_add]; nlinarith [Nat.two_pow_pos i, Nat.two_pow_pos k]))
    (ha.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega)))) (smGt fun t:Fin T => smGt3 (sm27 (all fun p =>
      cardGt10 {j | G t j = p} (a := fun x => al x t.castSucc) (fun _ => .exHt _) (.exHt (.inr (.inl (.inr (t, p, false)))))
      (.exHt (.inr (.inl (.inr (t, p, true)))))) (fib ..).le) (smGt fun j => smGt2 (f := (al · t.succ j))
      (g := (al · t.castSucc j)) (.exHt _) (.exHt _) (.exHt (.inr (.inl (.inr (t, G t j, true))))) fun u v w => u = v*w)))
    (smGt3 (smGt fun j => all fun r => smGtSum7 {t:Fin T | Fin.ofNat (D+1) t = r} (a := fun x t => al x t.castSucc j)
      (b := fun x t => 1+al x t.succ j) (fun _ => .exHt _) (fun _ => (CompH.exHt _).map (1 + ·)) (.exHt (.inr (.inr (j, r)))))
    (smGt fun r => smGt fun c:Kv => sm27 (all fun p => smGtSum7 {j | g r j = p} (fun j => .exHt (.inr (.inr (j, r))))
      (fun j => .exHt (.inl (.inr (.inl j, c)))) (.exHt (.inl (.inr (.inr (r, p), c))))) (fib ..).le)))
    (fun x => Sum.elim (Sum.elim (fun y => adjTop (y.2 ∈ A (fun j => x (.inl j)) (y.1+1))) fun y =>
      adjTop (cond y.2.2 2 1 ≤ #{j ∈ A (fun j => x (.inl j)) y.1 | G y.1 j = y.2.1})) fun y =>
      adjTop (x (.inl y.1) = 1 ∧ Fin.ofNat _ (τ (fun j => x (.inl j)) y.1) = y.2)) fun x u => ?_) ?_
  swap
  · rw [sum_add_distrib, ← mul_sum, ← card_eq_sum_card_fiberwise (by simp)]
    have := Nat.le_mul_of_pos_left a (Nat.two_pow_pos i)
    simp only [B, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, card_univ, sum_const, smul_eq_mul, ← hT]
    generalize 2^i*a = n at *
    refine le_trans (b := (D+1)*(2000*n*(card Kv+k+i+1))) ?_ (by rw [← hD]; nlinarith [(n*(card Kv+k+i+1)).zero_le])
    have h1 := Nat.mul_le_mul_left ((D+1)*(k+1)) hJA; have h2 := Nat.mul_le_mul_left ((D+1)*(k+1)) this
    have h3 := Nat.mul_le_mul_left ((D+1)*card Kv) hJA; have h4 := Nat.mul_le_mul_left ((D+1)*card Kv) this
    have h5 := Nat.mul_le_mul_left (D+1) hJA
    have h6Aux := Nat.mul_le_mul (show card J+1 ≤ 2*n by omega) (Nat.le_mul_of_pos_left (k+i+1) D.succ_pos)
    linarith [((D+1)*n*k).zero_le, ((D+1)*n*i).zero_le, ((D+1)*n*card Kv).zero_le, ((D+1)*n).zero_le]
  simp only [addBdE, Sum.elim_inl, Sum.elim_inr]
  generalize hS:(fun j => x (.inl j)) = S
  have hS' := congrFun hS
  by_cases w:wt S ≤ a
  swap; · exact iff_of_false (fun h => w (by simp only [hS'] at h; unfold wt; convert h.1.1)) fun h => w h.2.1
  have e1: ∀ p:Prop, (adjTop p:F) = 1 ↔ p := fun p => by by_cases p <;> simp [*]
  have z: ∀ j, al (Sum.elim x u) 0 j = adjTop (j ∈ A S 0) := fun j => by simp [al, A0A, aE14, hS']
  have k1A: ∀ (t:ℕ) p, ({j ∈ ({j | G t j = p}:Finset J) | j ∈ A S t}:Finset J) = {j ∈ A S t | G t j = p} :=
    fun t p => by ext; simp [and_comm]
  have k2A: ∀ t j, (adjTop (j ∈ A S (t+1)):F) = adjTop (j ∈ A S t)*adjTop (2 ≤ #{i ∈ A S t | G t i = G t j}) := fun t j => by
    simp only [mul11, As, scalarIm, mem_filter]
  have k3: ∀ j r, ∑ t:Fin T with Fin.ofNat (D+1) t.1 = r, (adjTop (j ∈ A S t.1)*(1+adjTop (j ∈ A S (t.1+1))):F) =
      adjTop (S j = 1 ∧ Fin.ofNat _ (τ S j) = r) := fun j r => by
    by_cases q:S j = 1
    · obtain ⟨l, m⟩ := hτ S j w q
      rw [sum_filter, Fintype.sum_eq_single ⟨_, hT ▸ l⟩ fun t n => by
        rcases (Fin.val_ne_iff.2 n).lt_or_gt with o | o <;> simp [m, o.le, o, o.not_ge]; exact fun _ => rfl]
      simp [m, q, indep5]
    · rw [valEqZero9 fun o => q o.1]
      exact sum_eq_zero fun t _ => mul_eq_zero_of_left (valEqZero9 fun o => q (by simpa [A0A] using analyticAtGtPolynomial S t.1.zero_le o)) _
  have k4: ∀ r p c, ∑ j with g r j = p, adjTop (S j = 1 ∧ Fin.ofNat _ (τ S j) = r)*x (.inr (.inl j, c)) =
      ∑ j, adjTop (S j = 1 ∧ (Fin.ofNat _ (τ S j), G (τ S j) j) = (r, p))*x (.inr (.inl j, c)) := fun r p c => by
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rw [← boole_mul, ← indep5, ← mul_assoc, mul11]; congr 2; simp only [G, Prod.mk.injEq]; grind
  simp only [hS']
  refine ⟨fun ⟨⟨_, h1⟩, h2, h3⟩ => ?_, fun ⟨h1, _, h3⟩ => ?_⟩
  · have b: ∀ t:Fin (T+1), ∀ j, al (Sum.elim x u) t j = adjTop (j ∈ A S t) := fun t => by
      induction t using Fin.induction with
      | zero => exact z
      | succ t ih => intro j; rw [(h1 t).2, ((h1 t).1 _).2]; simp only [ih, e1, Fin.val_castSucc, k1A, Fin.val_succ, k2A]
    simp only [b, e1, Fin.val_castSucc, Fin.val_succ, k1A, k3] at h1 h2
    simp only [h2, k4] at h3
    refine ⟨funext ?_, w, fun p c => h3 _ _ _⟩
    rintro ((⟨t, j⟩ | ⟨t, p, _ | _⟩) | y)
    exacts [b t.succ j, ((h1 t).1 p).1, ((h1 t).1 p).2, h2 _ _]
  · have b: ∀ t:Fin (T+1), ∀ j, al (Sum.elim x u) t j = adjTop (j ∈ A S t) := fun t j => by
      cases t using Fin.cases; exacts [z j, congrFun h1 _]
    simp only [b, e1, Fin.val_castSucc, Fin.val_succ, k1A, k3]
    simp only [h1, Sum.elim_inl, Sum.elim_inr, k4, k2A, h3, cond, implies_true, and_true]
    unfold wt at w; convert w
end
end APF.DCB
end

/- P.M52794 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 用求和定义exMatFull -/
def exMatFull {J P:Type} [Fintype J] (S:J → F) (ν:J → P) (v:J → F) (p:P):F :=
  ∑ j, adjTop (S j = 1 ∧ ν j = p)*v j
namespace CompCol
section
variable {J P P':Type} [Fintype J] [Fintype P] {S v:J → F} {ν:J → P}
omit [Fintype P] in
/-- 改写得exMatFull S ν v p=0 -/
lemma valEqZero236 {p:P} (h: ∀ j, S j = 1 → ν j ≠ p):exMatFull S ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [valEqZero9 fun e => h j e.1 e.2, zero_mul]
omit [Fintype P] in
/-- 化简得exMatFull S ν v (ν j)=v j -/
lemma trueEqIffGt (h:Set.InjOn ν {j | S j = 1}) {j:J} (hj:S j = 1):exMatFull S ν v (ν j) = v j := by
  rw [exMatFull, Fintype.sum_eq_single j fun i hi => by rw [valEqZero9 fun e => hi (h e.1 hj e.2), zero_mul]]
  simp [hj]
omit [Fintype P] in
/-- 用存在性刻画exMatFull -/
lemma iffZeroNeOne (h:Set.InjOn ν {j | S j = 1}) {p:P}:exMatFull S ν S p = 1 ↔ ∃ j, S j = 1 ∧ ν j = p := by
  refine ⟨fun e => by_contra fun n => ?_, ?_⟩
  · rw [valEqZero236 fun j a b => n ⟨j, a, b⟩] at e
    exact zero_ne_one e
  · rintro ⟨j, hj, rfl⟩
    rw [trueEqIffGt h hj, hj]
/-- 逐项证合并两次exMatFull运算 -/
lemma keyEqSingleGt (h:Set.InjOn ν {j | S j = 1}) (ν':P → P') (p:P') :
    exMatFull (exMatFull S ν S) ν' (exMatFull S ν v) p = exMatFull S (fun j => ν' (ν j)) v p := by
  have key: ∀ j, ∑ q, adjTop (exMatFull S ν S q = 1 ∧ ν' q = p)*(adjTop (S j = 1 ∧ ν j = q)*v j) =
      adjTop (S j = 1 ∧ ν' (ν j) = p)*v j := fun j => by
    rw [Fintype.sum_eq_single (ν j) fun q hq => by rw [valEqZero9 (p := _ ∧ ν j = q) fun e => hq e.2.symm]; simp]
    by_cases hj:S j = 1
    · simp [trueEqIffGt h hj, hj]
    · simp [hj]
  conv_rhs => rw [exMatFull, ← sum_congr rfl fun j _ => key j, sum_comm]
  exact sum_congr rfl fun q _ => by rw [exMatFull.eq_1 S ν v, mul_sum]
omit [Fintype P] in
/-- 按定义传递Set.InjOn条件 -/
lemma injOn2 (h:Set.InjOn ν {j | S j = 1}) {ν':P → P'} (h':Set.InjOn ν' {p | exMatFull S ν S p = 1}) :
    Set.InjOn (fun j => ν' (ν j)) {j | S j = 1} := fun i hi j hj e =>
  h hi hj (h' ((iffZeroNeOne h).2 ⟨i, hi, rfl⟩) ((iffZeroNeOne h).2 ⟨j, hj, rfl⟩) e)
end
variable [Val]
/-- 定义ValInj -/
def ValInj (s:ℕ) (Kv:Type) {J P:Type} [Fintype J] (ValH:(J → F) → Prop) (ν:(J → F) → J → P):Prop :=
  (∀ S, ValH S → Set.InjOn (ν S) {j | S j = 1}) ∧
  sm14 s fun x:J ⊕ (J ⊕ P) × Kv → F => adjTop (ValH (fun j => x (.inl j)) ∧ ∀ p k, x (.inr (.inr p, k)) =
    exMatFull (fun j => x (.inl j)) (ν fun j => x (.inl j)) (fun j => x (.inr (.inl j, k))) p)
/-- 定义ValInj2 -/
def ValInj2 {T:ℕ} (s:ℕ) (Kv:Type) {Q Q':Type} [Fintype Q] (ValH:(zMod T × Q → F) → Prop)
    (ν:(zMod T × Q → F) → zMod T × Q → zMod T × Q'):Prop :=
  (∀ S, ValH S → Set.InjOn (ν S) {p | S p = 1}) ∧
  sa7 s fun x:zMod T → Q ⊕ (Q ⊕ Q') × Kv → F => adjTop (ValH (fun p => x p.1 (.inl p.2)) ∧ ∀ g q k,
    x g (.inr (.inr q, k)) = exMatFull (fun p => x p.1 (.inl p.2)) (ν fun p => x p.1 (.inl p.2))
      (fun p => x p.1 (.inr (.inl p.2, k))) (g, q))
variable {T s s':ℕ} {Kv Q Q₁ Q₂:Type} [Fintype Kv] [Fintype Q] [Fintype Q₁]
/-- 用和定义shift -/
def shift (ν:(Q → F) → Q → Q₁) (sh:Q₁ → zMod T) (S:zMod T × Q → F) (p:zMod T × Q):zMod T × Q₁ :=
  (p.1+sh (ν (fun q => S (p.1, q)) p.2), ν (fun q => S (p.1, q)) p.2)
omit [Val] in
omit [Fintype Q₁] in
/-- 逐项核对exMatFull的等式 -/
lemma shift19 (ν:(Q → F) → Q → Q₁) (sh:Q₁ → zMod T) (S v:zMod T × Q → F) (g:zMod T) (p:Q₁) :
    exMatFull S (shift ν sh S) v (g+sh p, p) =
      exMatFull (fun q => S (g, q)) (ν fun q => S (g, q)) (fun q => v (g, q)) p := by
  rw [exMatFull, Fintype.sum_prod_type, Fintype.sum_eq_single g fun g' hg => sum_eq_zero fun q _ => ?_]
  · refine sum_congr rfl fun q _ => congrArg (· * _) (propextExactsEq (and_congr_right fun _ => ?_))
    simp only [shift, Prod.mk.injEq]
    exact ⟨fun e => e.2, fun e => ⟨by rw [e], e⟩⟩
  · rw [valEqZero9, zero_mul]
    simp only [shift, Prod.mk.injEq]
    rintro ⟨-, e, rfl⟩
    exact hg (add_right_cancel e)
omit [Fintype Kv] in
omit [Fintype Q₁] in
/-- 用congrArg推出ValInj2 -/
lemma ValInj.shift {ValH:(Q → F) → Prop} {ν:(Q → F) → Q → Q₁} (h:ValInj s Kv ValH ν) (sh:Q₁ → zMod T) :
    ValInj2 s Kv (fun S => ∀ g, ValH fun q => S (g, q)) (shift ν sh) := by
  refine ⟨fun S hS p hp p' hp' e => ?_, ?_⟩
  · obtain ⟨g, q⟩ := p
    obtain ⟨g', q'⟩ := p'
    simp only [CompCol.shift, Prod.mk.injEq] at e
    obtain rfl:g = g' := add_right_cancel (e.2 ▸ e.1)
    exact congrArg _ (h.1 _ (hS g) hp hp' e.2)
  refine smArg (prodGt3 (smGt5 h.2 fun i => (i.elim (fun _ => 0) fun r => r.1.elim (fun _ => 0) sh, i))) le_rfl
    fun x => ?_
  simp only [prodId, Sum.elim_inl, Sum.elim_inr, add_zero, forall_and]
  refine propextExactsEq (and_congr_right fun _ => ⟨fun H g p k => ?_, fun H g p k => ?_⟩)
  · rw [H, shift19]
  · rw [← sub_add_cancel g (sh p), H, shift19]
/-- 用congrArg推出ValInj2 -/
lemma ValInj2.comp {G:(zMod T × Q → F) → Prop} {ν:(zMod T × Q → F) → zMod T × Q → zMod T × Q₁}
    {G':(zMod T × Q₁ → F) → Prop} {ν':(zMod T × Q₁ → F) → zMod T × Q₁ → zMod T × Q₂}
    (h:ValInj2 s (Option Kv) G ν) (h':ValInj2 s' Kv G' ν') :
    ValInj2 (card Q₁*(card Kv+1)+(s+s')) Kv (fun S => G S ∧ G' (exMatFull S (ν S) S))
      fun S p => ν' (exMatFull S (ν S) S) (ν S p) := by
  refine ⟨fun S hS => injOn2 (h.1 S hS.1) (h'.1 _ hS.2), ?_⟩
  let r₁:Q ⊕ (Q ⊕ Q₁) × Option Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
    Sum.elim (fun q => .inl (.inl q)) fun r => r.1.elim
      (fun q => r.2.elim (.inl (.inl q)) fun k => .inl (.inr (.inl q, k))) fun p => .inr (p, r.2)
  let r₂:Q₁ ⊕ (Q₁ ⊕ Q₂) × Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
    Sum.elim (fun p => .inr (p, none)) fun r => r.1.elim
      (fun p => .inr (p, some r.2)) fun p => .inl (.inr (.inr p, r.2))
  refine smArg (elimGt2 (mat25 (argRelGt (f := fun y i => y (r₁ i)) h.2 fun _ => .exHt _)
    (argRelGt (f := fun y i => y (r₂ i)) h'.2 fun _ => .exHt _))) (by simp) fun x => ?_
  simp only [r₁, r₂, Sum.elim_inl, Sum.elim_inr, mul11, Option.forall, Option.elim_none, Option.elim_some]
  generalize (fun p:zMod T × Q => x p.1 (.inl p.2)) = S
  refine (smSmGt5.sumEqP (fun g b => exMatFull S (ν S) (b.2.elim S fun k p => x p.1 (.inr (.inl p.2, k))) (g, b.1))
    fun u => ⟨?_, ?_⟩).symm
  · rintro ⟨⟨g₁, m₁⟩, g₂, m₂⟩
    have e:(fun p:zMod T × Q₁ => u p.1 (p.2, none)) = exMatFull S (ν S) S := funext fun p => (m₁ _ _).1
    refine ⟨funext₂ fun g b => ?_, ⟨g₁, e ▸ g₂⟩, fun g q k => ?_⟩
    · rcases b with ⟨p, _ | k⟩
      exacts [(m₁ g p).1, (m₁ g p).2 k]
    · rw [m₂, e, ← keyEqSingleGt (h.1 S g₁)]
      exact congrArg (exMatFull _ _ · _) (funext fun p => (m₁ _ _).2 k)
  · rintro ⟨rfl, ⟨g₁, g₂⟩, m⟩
    exact ⟨⟨g₁, fun g p => ⟨rfl, fun _ => rfl⟩⟩, g₂, fun g q k => (m g q k).trans (keyEqSingleGt (h.1 S g₁) _ _).symm⟩
omit [Fintype Kv] in
/-- 由单调性得ValInj2 s' Kv G ν -/
lemma ValInj2.mono {G:(zMod T × Q → F) → Prop} {ν:(zMod T × Q → F) → zMod T × Q → zMod T × Q₂}
    (h:ValInj2 s Kv G ν) (hs:s ≤ s'):ValInj2 s' Kv G ν := ⟨h.1, mat12.mono h.2 hs⟩
omit [Val] in
/-- 用基数和控制权重 -/
lemma shiftLeCol {D:Type} [Fintype D] {ν:(Q → F) → Q → Q₁} (col:Q₁ → D) (ι:D → zMod T) {S:zMod T × Q → F}
    (h:Set.InjOn (shift ν (fun p => ι (col p)) S) {p | S p = 1}) (g:zMod T) :
    wt (fun p => exMatFull S (shift ν (fun p => ι (col p)) S) S (g, p)) ≤
      ∑ d, #{q | S (g-ι d, q) = 1 ∧ col (ν (fun q => S (g-ι d, q)) q) = d} := by
  refine (card_le_card (t := univ.biUnion fun d => image (ν fun q => S (g-ι d, q))
    {q | S (g-ι d, q) = 1 ∧ col (ν (fun q => S (g-ι d, q)) q) = d}) fun p hp => ?_).trans
    (card_biUnion_le.trans (sum_le_sum fun d _ => card_image_le))
  obtain ⟨⟨g', q⟩, a, e⟩ := (iffZeroNeOne h).1 (mem_filter.1 hp).2
  simp only [shift, Prod.mk.injEq] at e
  obtain rfl:g' = g-ι (col p) := eq_sub_of_add_eq (e.2 ▸ e.1)
  exact mem_biUnion.2 ⟨col p, mem_univ _, mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ _, a, congrArg col e.2⟩, e.2⟩⟩
end CompCol
end
end APF.DCB
end

/- P.M83122 -/
section
namespace APF.DCB.MidRange
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType55实例 -/
local instance gi704x15x0:projectionType55 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
/-- 逐分支定义rkBd3 -/
def rkBd3 (a:ℕ):ℕ → ℕ
  | 0 => 0
  | κ+1 => 2^κ*a+1
/-- 要求rkBd3 a κ≤n<rkBd3 a (κ+1) -/
def MvPSr (a κ n:ℕ):Prop := rkBd3 a κ ≤ n ∧ n < rkBd3 a (κ+1)
variable {a j k n κ w:ℕ}
/-- 二进循环中有n≤2^κ*a -/
lemma MvPSr.le (h:MvPSr a κ n):n ≤ 2^κ*a := Nat.le_of_lt_succ h.2
/-- 选取κ使MvPSr a κ n -/
lemma exRkLtSuccLe (h:n ≤ 2^j*a): ∃ κ:Fin (j+1), MvPSr a κ n := by
  have ex: ∃ κ, n < rkBd3 a (κ+1) := ⟨j, Nat.lt_succ_of_le h⟩
  refine ⟨⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex (Nat.lt_succ_of_le h))⟩, ?_, Nat.find_spec ex⟩
  show rkBd3 a (Nat.find ex) ≤ n
  rcases e:Nat.find ex with _ | κ
  · exact Nat.zero_le _
  · exact not_lt.1 (Nat.find_min ex (by omega))
/-- 整数运算得rkBd3 a κ<2^(j+k+1+1) -/
lemma rkLeFac (hκ:κ ≤ j+1) (ha:a ≤ 2^k):rkBd3 a κ < 2^(j+k+1+1) := by
  rcases κ with _ | κ
  · exact Nat.two_pow_pos _
  · have h1:2^κ*a ≤ 2^j*2^k := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) ha
    have h2:0 < 2^j*2^k := by positivity
    show 2^κ*a+1 < _
    rw [pow_succ, pow_succ, pow_add]; omega
section
variable {G Q J ι:Type} [Fintype G] [Fintype Q] [Fintype J]
/-- 将权重展开为求和 -/
lemma sum41 (S:G × Q × J → F):wt S = ∑ p:G × Q, wt fun i => S (p.1, p.2, i) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]
/-- 分类时用2*N控制乘2^κ的积 -/
lemma powLeMul4 {N:ℕ} (a0:0 < a) (hN:card G*card Q ≤ N) (S:G × Q × J → F) (h:wt S ≤ a*N) :
    2^κ*wt (fun p:G × Q => (adjTop (MvPSr a κ (wt fun i => S (p.1, p.2, i))):F)) ≤ 2*N := by
  rcases κ with _ | κ
  · have:wt (fun p:G × Q => (adjTop (MvPSr a 0 (wt fun i => S (p.1, p.2, i))):F)) ≤ card G*card Q :=
      (card_le_univ _).trans (by simp)
    omega
  have key:wt (fun p:G × Q => (adjTop (MvPSr a (κ+1) (wt fun i => S (p.1, p.2, i))):F))*(2^κ*a) ≤ wt S := by
    rw [sum41 S, wt, card_filter, sum_mul]
    refine sum_le_sum fun p _ => ?_
    split_ifs with c
    · rw [one_mul]; exact Nat.le_of_succ_le (pIff.1 c).1
    · simp
  refine Nat.le_of_mul_le_mul_left ?_ a0
  rw [pow_succ]; nlinarith
/-- 用trans推出sm14 -/
lemma smGtAct6 {act:(ι → F) → J → F} {o:(ι → F) → F} (ha: ∀ i, CompH (act · i)) (ho:CompH o)
    (hJA:card J < 2^(w+1)) (hn:n < 2^(w+1)) :
    sm14 (20*(card J+1)*(w+1)) fun x => adjTop (o x = adjTop (wt (act x) < n)) := by
  have v: ∀ t, CompH fun x:ι ⊕ Fin (card J+1) × Fin (w+1) → F => x (.inr t) := fun t => CompH.exHt _
  have hc: ∀ (p:J → Prop) t, fldNorm (valLeOne (w+1) (addBd2 p t)) = addBd2 p t := fun p t =>
    kId ((card_le_univ _).trans_lt hJA)
  have hw: ∀ x, wt (act x) = addBd2 (act x · = 1) (card J) := fun x => by rw [addBdE, wt]; congr
  refine sm27 (smGt6 (smGt3 (smGtBd (fun j => (ha j).suppAlg Sum.inl) fun t k => v (t, k))
    (DCB.smSmGt5.smGt7 (w+1) (fun k => v (.last _, k)) (fun k => CompH.const (valLeOne (w+1) n k))
      (CompH.const 0) (ho.suppAlg Sum.inl))) (fun x p => valLeOne (w+1) (addBd2 (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J*w)])
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, kId hn, iffAE, hw]
  refine ⟨fun h => ⟨funext fun p => congrFun (injA ((h.1 p.1).trans (hc _ _).symm)) p.2, ?_⟩, ?_⟩
  · have := h.2
    rwa [h.1 (.last _)] at this
  · rintro ⟨rfl, h⟩
    refine ⟨fun t => hc (act x · = 1) t, ?_⟩
    exact h.trans (by rw [← hc (act x · = 1) (card J)]; rfl)
/-- 多项式估算验证sm14 -/
lemma smGtAct3 {act:(ι → F) → J → F} {o:(ι → F) → F} (ha: ∀ i, CompH (act · i)) (ho:CompH o)
    (hJA:card J ≤ 2^j*a) (hk:a ≤ 2^k) (hκ:κ ≤ j) :
    sm14 (50*(card J+1)*(j+k+2)) fun x => adjTop (o x = adjTop (MvPSr a κ (wt (act x)))) := by
  have v: ∀ t, CompH fun x:ι ⊕ Bool → F => x (.inr t) := fun t => CompH.exHt _
  have hJ':card J < 2^(j+k+1+1) :=
    lt_trans (Nat.lt_succ_of_le hJA) (rkLeFac (κ := j+1) le_rfl hk)
  refine sm27 (smGt6 (smGt3 (smGt3
    (smGtAct6 (fun i => (ha i).suppAlg Sum.inl) (v false) hJ' (rkLeFac (κ := κ) (by omega) hk))
    (smGtAct6 (fun i => (ha i).suppAlg Sum.inl) (v true) hJ' (rkLeFac (κ := κ+1) (by omega) hk)))
    (smGt2 (ho.suppAlg Sum.inl) (v false) (v true) fun o p q => o = 1 ↔ p ≠ 1 ∧ q = 1))
    (fun x b => adjTop (wt (act x) < rkBd3 a (cond b (κ+1) κ))) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J*(j+k))])
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Bool.forall_bool, cond]
  refine and_congr_right fun h => ?_
  rw [h.1, h.2, iffAE, ne_eq, pIff, pIff, not_lt, MvPSr]
end
end
end APF.DCB.MidRange
end

/- P.M65946 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType55实例 -/
local instance gi726x13x0:projectionType55 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
/-- 用有限和定义single19 -/
def single19 {l:ℕ} (L:Finset (Fin l)) (s:zMod l):zMod l := ∑ i ∈ L, Pi.single i (s i)
/-- 推出single19 univ s=s -/
lemma singleEqS2 {l:ℕ} (s:zMod l):single19 univ s = s := univ_sum_single s
/-- 由induction_on推得smGtSingle -/
lemma smGtSingle {l:ℕ} {Q K:Type} [Fintype Q] [Fintype K] (r:K → zMod l × Q) (L:Finset (Fin l)) :
    ∀ {ι:Type} {s:(ι → F) → zMod l} {u:(ι → F) → zMod l × Q → F} {v:(ι → F) → K → F},
      (∀ i, CompH (s · i)) → (∀ p, CompH (u · p)) → (∀ k, CompH (v · k)) →
      sm14 (129 * #L*card (zMod l × Q)+card K) fun x =>
        adjTop (∀ k, v x k = u x ((r k).1+single19 L (s x), (r k).2)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro ι s u v _ hu hvAux
    refine (smGt fun k => smGt2 (hvAux k) (hu (r k)) (hvAux k) fun a b _ => a = b).mono (by simp) fun x => ?_
    simp [single19]
  | insert i L hi ih =>
    intro ι s u v hs hu hvAux
    have cardBd2:sm14 (card (zMod l × Q)*128) fun x:ι ⊕ zMod l × Q → F => adjTop (∀ p:zMod l × Q, x (.inr p) =
        u (fun j => x (.inl j)) (p.1+Pi.single i (s (fun j => x (.inl j)) i), p.2)) := by
      refine sm40 (smGt fun p:zMod l × Q => smGt10 (.exHt (.inr p)) ((hs i).suppAlg .inl) ((hu p).suppAlg .inl)
        ((hu (p.1+Pi.single i 1, p.2)).suppAlg .inl) fun w c a b => w = if c = 1 then b else a) fun x => ?_
      rcases aId3 (s (fun j => x (.inl j)) i) with c | c <;> simp [c]
    have sumSm2 := ih (ι := ι ⊕ zMod l × Q) (u := fun x p => x (.inr p)) (fun i => (hs i).suppAlg .inl) (fun _ => .exHt _)
      fun k => (hvAux k).suppAlg .inl
    refine sm27 (smGt6 (smGt3 cardBd2 sumSm2) (fun x p => u x (p.1+Pi.single i (s x i), p.2)) fun x w => ?_) ?_
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff (f := w)]
      refine and_congr_right fun e => ?_
      simp only [e, single19, sum_insert hi, add_comm (Pi.single i (s x i):zMod l), add_assoc]
    · rw [card_insert_of_notMem hi]
      exact le_of_eq (by ring)
/-- 化简验证sm14 -/
lemma smGtAdd3 {l:ℕ} {Q K ι:Type} [Fintype Q] [Fintype K] (r:K → zMod l × Q) {s:(ι → F) → zMod l}
    {u:(ι → F) → zMod l × Q → F} {v:(ι → F) → K → F} (hs: ∀ i, CompH (s · i)) (hu: ∀ p, CompH (u · p))
    (hvAux: ∀ k, CompH (v · k)) :
    sm14 (129*l*card (zMod l × Q)+card K) fun x => adjTop (∀ k, v x k = u x ((r k).1+s x, (r k).2)) := by
  simpa only [singleEqS2, card_univ, Fintype.card_fin] using smGtSingle r univ hs hu hvAux
/-- 化简验证sa7 -/
lemma inlGt12 {l T:ℕ} (τ:zMod l → zMod T) (Q K:Type) [Fintype Q] [Fintype K] (r:K → zMod l × Q) :
    sa7 (card (zMod l × Q)+((129*l*card (zMod l × Q)+card (zMod l × Q)) +
      (129*l*card (zMod l × Q)+card K))) fun z:zMod T → Fin l ⊕ zMod l × Q ⊕ K → F =>
      adjTop (∀ g k, ∀ d, d = (r k).1+(fun i => z g (.inl i)) →
        z g (.inr (.inr k)) = z (g+τ d) (.inr (.inl (d+fun i => z (g+τ d) (.inl i), (r k).2)))) := by
  have hZMod58 := smGtAdd3 (ι := zMod T × ((Fin l ⊕ zMod l × Q ⊕ K) ⊕ zMod l × Q)) id
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (0, .inl (.inr (.inl p))))
    (v := fun w p => w (0, .inr p)) (fun _ => .exHt _) (fun _ => .exHt _) fun _ => .exHt _
  have hZMod69 := smGtAdd3 (ι := zMod T × ((Fin l ⊕ zMod l × Q ⊕ K) ⊕ zMod l × Q)) r
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (τ p.1, .inr p))
    (v := fun w k => w (0, .inl (.inr (.inr k)))) (fun _ => .exHt _) (fun _ => .exHt _) fun _ => .exHt _
  refine smArg (elimGt2 (prodGt3 (smGt3 hZMod58 hZMod69))) le_rfl fun z => ?_
  simp only [prodId, add_zero, Sum.elim_inl, Sum.elim_inr, id, forall_and, forall_eq]
  refine (DCB.smSmGt5.sumEqP (fun g p => z g (.inr (.inl (p.1+fun i => z g (.inl i), p.2)))) fun y => ?_).symm
  rw [funext_iff]
  simp only [funext_iff]
  exact and_congr_right fun e => by simp only [e]
/-- 构造ArgH所需见证 -/
theorem inrGt5 {T' l T:ℕ} (ε:zMod T' × zMod l ≃+ zMod T) (Q:Type) [Fintype Q] (S:zMod l → Prop) :
    ArgH (1000*(l+1)*2^l*card Q) T fun x:zMod T → zMod l × Q ⊕ Q × {j // S j} → F =>
      adjTop (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  have hl:l ≤ T := by
    have h:2^(T'+l) = 2^T := by simpa [pow_add] using Fintype.card_congr ε.toEquiv
    have := Nat.pow_right_injective le_rfl h
    omega
  have hK:card (Q × {j // S j}) ≤ card (zMod l × Q) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
    exact Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
  refine ⟨Fin l, inferInstance, _, fun _ g => (ε.symm g).2, by simpa using hl,
    smArg (inlGt12 (fun d => ε (0, d)) Q (Q × {j // S j}) fun k => (k.2.1, k.1)) ?_ fun _ => rfl,
    fun _ x => propextExactsEq ?_⟩
  · rw [mul_assoc (1000*(l+1)), show 2^l*card Q = card (zMod l × Q) by simp]
    nlinarith [Nat.zero_le (l*card (zMod l × Q))]
  have two: ∀ a b:zMod l, a+(b+a) = b := fun a b => funext fun i => by
    have: ∀ c e:F, c+(e+c) = e := by decide
    exact this _ _
  have vId2: ∀ a b:zMod l, b+a+b = a := fun a b => by rw [add_comm, add_comm b a, two]
  rw [ε.surjective.forall]
  simp only [Sum.elim_inl, Sum.elim_inr, forall_eq, Prod.forall, ← map_add, AddEquiv.symm_apply_apply,
    Prod.mk_add_mk, add_zero, two, vId2, Subtype.forall]
end
end APF.DCB
end

/- P.M88508 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [V:Val]
variable {ι κ I:Type} {s s' α α' T D lo hi x:ℕ}
/-- 分类得idealEqLog D (f.ev v)≤2 -/
lemma MatOver.filterLeB (f:MatOver) (hV:V.SrLam D lo hi) (v):idealEqLog D (f.ev v) ≤ 2 := by
  rcases f with f | c
  · exact (SignExacts.coe _).filterLeB.trans one_le_two
  · simp only [MatOver.ev, Sum.elim_inr]
    split_ifs
    exacts [monoBd ((hV _).2.2 _), by simp]
/-- 分类得CoeffSupp lo hi (f.ev v) -/
lemma MatOver.epA (f:MatOver) (hV:V.SrLam D lo hi) (v):CoeffSupp lo hi (f.ev v) := by
  rcases f with f | c
  · exact (SignExacts.coe _).epA
  · simp only [MatOver.ev, Sum.elim_inr]
    split_ifs
    exacts [mono3 _ (hV _).1 (hV _).2.1, SignExacts.ackMem.epA]
/-- 推出idealEqLog D (Φ x)≤2^(2*s) -/
lemma sm14.filterLeB {Φ:(ι → F) → sm3} (h:sm14 s Φ) (hV:V.SrLam D lo hi) (x):idealEqLog D (Φ x) ≤ 2^(2*s) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have term: ∀ a:A → F, idealEqLog D (∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)) ≤ 2^s := fun a =>
    calc _ ≤ _ := prodBd ..
      _ ≤ ∏ _c:C, (2:ℝ) := prod_le_prod₀ (fun _ _ => valNN ..) fun c _ => (rel c).filterLeB hV _
      _ ≤ 2^s := by rw [prod_const, card_univ]; exact pow_le_pow_right₀ one_le_two h2
  rw [h3]
  calc _ ≤ _ := sumBd2 ..
    _ ≤ ∑ _a:A → F, (2:ℝ)^s := sum_le_sum fun a _ => term a
    _ = 2^card A*2^s := by simp
    _ ≤ 2^s*2^s := by gcongr; exact one_le_two
    _ = _ := by rw [← pow_add, two_mul]
/-- 改写得CoeffSupp lo hi (Φ x) -/
lemma sm14.epA {Φ:(ι → F) → sm3} (h:sm14 s Φ) (hV:V.SrLam D lo hi) (x):CoeffSupp lo hi (Φ x) := by
  obtain ⟨A, C, _, _, arg, rel, -, -, h3⟩ := h
  rw [h3]
  exact CoeffSupp.mprA fun a _ => CoeffSupp.inlMemInr fun c _ => (rel c).epA hV _
omit V in
/-- 核验二进循环中的SrLam -/
lemma Val.valA9:Val.aevalEqZero_2.SrLam D lo hi := fun t => t.elim
/-- 整数运算验证sm14 -/
lemma smGt15 [Nonempty ι] {J:Type} [Fintype J] {w:ℕ} {a:(ι → F) → J → F} {o:(ι → F) → Fin w → F}
    (ha: ∀ j, CompH (a · j)) (ho: ∀ i, CompH (o · i)) :
    sm14 (1000*(card J+w+1)) fun x => adjTop (fldNorm (o x) = wt (a x)) :=
  sm27 (CardAbs.countA ha ho) (by omega)
/-- 整数运算验证sm14 -/
lemma smGtSum2 [Nonempty ι] {J:Type} [Fintype J] {v w:ℕ} {a:(ι → F) → J → Fin v → F}
    {o:(ι → F) → Fin w → F} (ha: ∀ j i, CompH (a · j i)) (ho: ∀ i, CompH (o · i)) :
    sm14 (1000*(card J*(v+1)+w+1)) fun x => adjTop (fldNorm (o x) = ∑ j, fldNorm (a x j)) :=
  sm27 (CardAbs.smGtSum3 ha ho) (by omega)
/-- 由单调性验证sa7 -/
lemma sumGt7 {J:Type} [Fintype J] {a:(ι → F) → J → F} (ha: ∀ j, CompH (a · j)) (σ:ℕ)
    (hJA:card J ≤ 2^T):sa7 (10^5*(card J+(T+1)^2)) fun x:zMod T → ι → F =>
      adjTop (∑ g, wt (a (x g)) ≤ σ) := mat12.mono (CardAbs.sqrtLeAdd ha σ hJA) (by omega)
/-- 整数运算验证sm14 -/
lemma smGt28 [Nonempty ι] {n w:ℕ} {a:(ι → F) → Fin w → F} {o:(ι → F) → Fin n → F} (ha: ∀ i, CompH (a · i))
    (ho: ∀ i, CompH (o · i)):sm14 (1000*(n+w+1)) fun x => adjTop (∀ j, o x j = adjTop (j.1 < fldNorm (a x))) :=
  sm27 (CardAbs.smGt24 ha ho) (by omega)
namespace StarCastGtH
variable {Φ Ψ:I → (zMod T → ι → F) → sm3}
/-- 构造StarCastGtH所需见证 -/
lemma srMap {Θ:(zMod T → ι → F) → sm3} (h:sa7 s Θ):StarCastGtH s 0 fun _:I => Θ :=
  ⟨Empty, inferInstance, _, 0, by simp, mat12.comp (f := fun x i => x (.inr i)) h fun _ => .exHt _, fun _ _ => rfl⟩
/-- 验证二进循环的StarCastGtH -/
lemma detLog {f:(ι → F) → sm3} (h:sm14 s f):StarCastGtH s 0 fun (_:I) (x:zMod T → ι → F) => ∏ g, f (x g) := srMap (mat12.loc h)
/-- 由单调性得StarCastGtH s' α' Ψ -/
lemma mono (h:StarCastGtH s α Φ) (a:s ≤ s') (b:α ≤ α') (e: ∀ i x, Φ i x = Ψ i x):StarCastGtH s' α' Ψ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := h
  ⟨D, i, Θ, d, p.trans b, mat12.mono q a, fun i x => (r i x).trans (e i x)⟩
/-- 构造StarCastGtH所需见证 -/
lemma evalEqZero_3 {I':Type} (h:StarCastGtH s α Φ) (r:I' → I):StarCastGtH s α fun i => Φ (r i) :=
  let ⟨D, i, Θ, d, p, q, e⟩ := h
  ⟨D, i, Θ, fun i => d (r i), p, q, fun i => e (r i)⟩
/-- 用r推出StarCastGtH -/
lemma comp (h:StarCastGtH s α Φ) (f:(κ → F) → ι → F) (hf: ∀ i, CompH (f · i)) :
    StarCastGtH s α fun i x => Φ i fun g => f (x g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, mat12.comp (f := fun x => Sum.elim (fun i => x (.inl i)) (f fun i => x (.inr i))) q
    (by rintro (i | i); exacts [.exHt _, (hf i).suppAlg _]), fun _ _ => by exact r _ _⟩
/-- 验证r满足StarCastGtH -/
lemma suppAlg (h:StarCastGtH s α Φ) (r:ι → κ):StarCastGtH s α fun i x => Φ i fun g j => x g (r j) := h.comp _ fun _ => .exHt _
/-- StarCastGtH对积的封闭性 -/
lemma mul (h:StarCastGtH s α Φ) (h':StarCastGtH s' α' Ψ):StarCastGtH (s+s') (α+α') fun i x => Φ i x*Ψ i x :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  let ⟨D', _, _, d', p', q', r'⟩ := h'
  ⟨D ⊕ D', inferInstance, _, fun i g => Sum.elim (d i g) (d' i g), by simp; omega, mat12.mul
    (mat12.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) fun i => x (.inr i)) q
      (by rintro (_ | _) <;> exact .exHt _))
    (mat12.comp (f := fun x => Sum.elim (fun i => x (.inl (.inr i))) fun i => x (.inr i)) q'
      (by rintro (_ | _) <;> exact .exHt _)),
    fun i x => by exact congrArg₂ (· * ·) (r i x) (r' i x)⟩
/-- 对S归纳证连乘保持StarCastGtH -/
lemma inlMemInr {J:Type} [Fintype J] {Φ:J → I → (zMod T → ι → F) → sm3} (h: ∀ j, StarCastGtH s α (Φ j)) :
    StarCastGtH (card J*s) (card J*α) fun i x => ∏ j, Φ j i x := by
  have key: ∀ S:Finset J, StarCastGtH (#S*s) (#S*α) fun i x => ∏ j ∈ S, Φ j i x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact (detLog (s := 0) oneGt).mono (by simp) (by simp) fun _ _ => by simp
    | insert j S hj ih =>
      exact ((h j).mul ih).mono (by rw [card_insert_of_notMem hj]; linarith)
        (by rw [card_insert_of_notMem hj]; linarith) fun _ _ => by rw [prod_insert hj]
  exact key univ
/-- 逐项证求和保持StarCastGtH -/
lemma mprA [Fintype κ] {Φ:I → (zMod T → ι ⊕ κ → F) → sm3} (h:StarCastGtH s α Φ) :
    StarCastGtH (card κ+s) α fun i x => ∑ b:zMod T → κ → F, Φ i fun g => Sum.elim (x g) (b g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, mat12.sum (mat12.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) (Sum.elim
    (fun i => x (.inl (.inr i))) fun i => x (.inr i))) q (by rintro (_ | _ | _) <;> exact .exHt _)),
    fun _ _ => sum_congr rfl fun _ _ => by exact r _ _⟩
/-- 用exHt推出StarCastGtH -/
lemma fullEqSingle [Fintype κ] {Φ:I → (zMod T → ι ⊕ κ → F) → sm3} (h:StarCastGtH s α Φ) (c:I → zMod T → κ → F) :
    StarCastGtH s (α+card κ) fun i x => Φ i fun g => Sum.elim (x g) (c i g) :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  ⟨D ⊕ κ, inferInstance, _, fun i g => Sum.elim (d i g) (c i g), by simpa,
    mat12.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i)))
      (Sum.elim (fun i => x (.inr i)) fun i => x (.inl (.inr i)))) q (by rintro (_ | _ | _) <;> exact .exHt _),
    fun _ _ => by exact r _ _⟩
omit V in
/-- 构造lift'的见证 -/
lemma lift' {V V':Val} (h:V.Le V') (H: @StarCastGtH V _ _ _ s α Φ): @StarCastGtH V' _ _ _ s α Φ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := H
  ⟨D, i, Θ, d, p, sa7.lift' h q, r⟩
/-- 构造StarCastGtH所需见证 -/
lemma sub9 [Fintype κ] (pSL:10^8 ≤ T) {f:I → (zMod T × κ → F) → sm3} (h: ∀ i, SmVal (x*2^T) (f i))
    (h1:card κ < x) (h2:x ≤ 2^T) :
    StarCastGtH (x*T^4) (x*T^2) fun i (y:zMod T → κ → F) => f i fun p => y p.1 p.2 := by
  obtain ⟨D, i, Θ, a, b, c⟩ := matA403 κ T x (T+2)
    (by have := @Nat.lt_two_pow_self T; rw [pow_add]; omega) (by omega)
  choose d hd using fun i => c (f i) (h i)
  refine ⟨D, i, Θ, d, a.trans ?_, mat12.mono b ?_, hd⟩
  · calc _ ≤ 100*(2*x)*(3*T) := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x*T), Nat.mul_le_mul_left (x*T) pSL]
  · calc _ ≤ 10^6*(2*x)*(3*T)^3 := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x*T^3), Nat.mul_le_mul_left (x*T^3) pSL]
/-- 逐项传递StarCastGtH条件 -/
lemma instMulIdCard [Fintype κ] (pSL:10^8 ≤ T) {μ:Type} [Fintype μ] {Φ:I → (zMod T → ι ⊕ κ → F) → sm3} (H:StarCastGtH s α Φ)
    (r:μ → ι) (G:I → (zMod T × μ → F) → zMod T × κ → F) (h: ∀ i, sm4 (x*2^T) (G i))
    (h1:card μ+card κ < x) (h2:x ≤ 2^T):StarCastGtH (x+(x*T^4+s)) (x*T^2+α)
      fun i y => Φ i fun g => Sum.elim (y g) fun k => G i (fun p => y p.1 (r p.2)) (g, k) :=
  (((sub9 pSL (fun i => @smGt5 Val.aevalEqZero_2 _ _ _ _ (h i) (Equiv.prodSumDistrib _ μ κ).symm) (by simpa) h2).suppAlg
    (Sum.map r id)).mul H).mprA.mono (by omega) le_rfl fun i y =>
    (sum_congr rfl fun b _ => congrArg (· * _) (propextExactsEq (by simp [funext_iff]))).trans
      (sum4 (fun g k => G i (fun p => y p.1 (r p.2)) (g, k)) _)
end StarCastGtH
end
end APF.DCB
end

/- P.M28709 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
namespace CompCol
/-- 选取函数col控制积 -/
lemma cardBd161 (P D:Type) [Fintype P] [Fintype D] [Nonempty D] :
    ∃ col:P → D, ∀ d, card D * #{p | col p = d} ≤ card P+card D := by
  have h0:0 < card D := Fintype.card_pos
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := P) (β := D × Fin (card P/card D+1))
    (by simpa using (Nat.lt_mul_div_succ _ h0).le)
  refine ⟨fun p => (e p).1, fun d => ?_⟩
  have h: #{p | (e p).1 = d} ≤ card P/card D+1 := by
    refine (card_le_card_of_injOn (t := univ) (fun p => (e p).2) (fun _ _ => mem_univ _)
      fun p hp q hq r => e.injective (Prod.ext ?_ r)).trans (by simp)
    exact (mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm
  have := Nat.mul_div_le (card P) (card D)
  exact (Nat.mul_le_mul_left _ h).trans (by rw [mul_add]; omega)
/-- 逐分支定义rkBd3 -/
def rkBd3 (a:ℕ):ℕ → ℕ
  | 0 => 0
  | l+1 => a*2^l+1
/-- 多项式估算证rkBd3 a单调 -/
lemma monotoneBd (a:ℕ):Monotone (rkBd3 a) := monotone_nat_of_le_succ fun l => by
  cases l with
  | zero => exact Nat.zero_le _
  | succ l => simp only [rkBd3, pow_succ]; nlinarith [Nat.zero_le (a*2^l)]
/-- 整数运算得a*2^l≤2*n+a -/
lemma addLePow5 {a n l:ℕ} (h:rkBd3 a l ≤ n):a*2^l ≤ 2*n+a := by
  cases l with
  | zero => omega
  | succ l => rw [pow_succ, ← mul_assoc]; simp only [rkBd3] at h; omega
/-- 选取l控制rkBd3 a m -/
lemma genEqMap (a j n:ℕ): ∃ l:Fin (j+1), n ≤ 2^j*a →
    ∀ m:Fin (j+1), rkBd3 a m ≤ n ∧ n < rkBd3 a (m+1) ↔ l = m := by
  by_cases h:n ≤ 2^j*a
  swap; · exact ⟨0, (absurd · h)⟩
  have hj:n < rkBd3 a (j+1) := by rw [rkBd3, mul_comm]; omega
  have ex: ∃ l, n < rkBd3 a (l+1) := ⟨j, hj⟩
  have h1 := Nat.find_spec ex
  have h2:rkBd3 a (Nat.find ex) ≤ n := by
    rcases e:Nat.find ex with _ | l
    exacts [Nat.zero_le _, not_lt.1 (Nat.find_min ex (by omega))]
  refine ⟨⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex hj)⟩, fun _ m => ⟨fun k => Fin.ext ?_, ?_⟩⟩
  · have := (monotoneBd a).reflect_lt (k.1.trans_lt h1)
    have := Nat.find_min' ex k.2
    simp only; omega
  · rintro rfl; exact ⟨h2, h1⟩
variable [Val]
/-- 用n控制sm14 -/
lemma smGt62 {ι J:Type} [Fintype J] {s s' w n:ℕ} {Φ Ψ:(ι → F) → sm3} (r:J → ι) (h:sm14 s Φ) (h':sm14 s' Ψ)
    (hJA:card J < 2^w) (hn:n < 2^w) :
    sm14 (10*s+10*s'+2000*(card J+w+1)) fun x => if wt (fun j => x (r j)) < n then Φ x else Ψ x := by
  have v: ∀ t, CompH fun x:ι ⊕ Option (Fin w) → F => x (.inr t) := fun t => CompH.exHt _
  have hw: ∀ x:ι → F, fldNorm (valLeOne w (wt fun j => x (r j))) = wt fun j => x (r j) := fun x =>
    kId ((card_le_univ _).trans_lt hJA)
  refine sm40 (sm27 (smCard ((smGt3 (smGt15 (fun j => CompH.exHt (.inl (r j))) fun i => v (some i))
    (smSmGt5.smGt7 w (fun i => v (some i)) (fun i => CompH.const (valLeOne w n i)) (CompH.const 0) (v none))).mul
    (sm8 (v none) (smGt5 h .inl) (smGt5 h' .inl)))) (by simp; omega)) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, kId hn]
  have e: ∀ u:Option (Fin w) → F, ((fldNorm fun i => u (some i)) = wt (fun j => x (r j)) ∧
      (u none = 1 ↔ (fldNorm fun i => u (some i)) < n)) ↔
      u = fun t => t.elim (adjTop (wt (fun j => x (r j)) < n)) (valLeOne w (wt fun j => x (r j))) := fun u => by
    refine ⟨fun ⟨a, b⟩ => funext ?_, ?_⟩
    · rintro (_ | i)
      exacts [iffAE.2 (a ▸ b), congrFun (aId2 a) i]
    · rintro rfl
      exact ⟨hw x, pIff.trans (iff_of_eq (congrArg (· < n) (hw x).symm))⟩
  simp only [e, sum4, Option.elim_none, pIff]
/-- 选取c控制0 -/
theorem cardBd: ∃ c, 0 < c ∧ ∀ (J Kv D:Type) [Fintype J] [Fintype Kv] [Fintype D] [Nonempty D] (j a k:ℕ),
    card J ≤ 2^j*a → 2^j*a ≤ 2^k → card D ≤ a →
    ∃ (P:Type) (_:Fintype P) (ν:(J → F) → J → P) (col:P → D), card P ≤ c*(j+1)*(2^j*a) ∧
      ValInj (c*(j+1)^2*(2^j*a)*(card Kv+k+j+1)) Kv (fun _ => True) ν ∧
      ∀ S d, card D * #{i | S i = 1 ∧ col (ν S i) = d} ≤ c*(j+1)*(2*wt S+a) := by
  obtain ⟨c, hc⟩ := intSubr
  refine ⟨210*c+88000, by omega, fun J Kv D _ _ _ _ j a k hJA hk hD => ?_⟩
  have a0:0 < a := Fintype.card_pos.trans_le hD
  have split: ∀ l:Fin (j+1), 2^(j-l)*(a*2^(l:ℕ)) = 2^j*a := fun l => by
    rw [mul_comm a, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ l.2)]
  have small: ∀ l:Fin (j+1), a*2^(l:ℕ) ≤ 2^j*a := fun l =>
    split l ▸ Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  choose P _ ν hP inj inlGt using fun l:Fin (j+1) =>
    hc J Kv (j-l) (a*2^(l:ℕ)) k (split l ▸ hJA) ((small l).trans hk)
  replace hP: ∀ l, card (P l) ≤ c*(j+1)*(a*2^(l:ℕ)) := fun l => (hP l).trans (by gcongr; omega)
  choose col hcol using fun l => cardBd161 (P l) D
  choose sc hscAux using genEqMap a j
  have hw: ∀ S:J → F, wt S ≤ 2^j*a := fun S => (card_le_univ _).trans hJA
  have subA: ∀ S:J → F, rkBd3 a (sc (wt S)) ≤ wt S ∧ wt S ≤ a*2^(sc (wt S):ℕ) := fun S =>
    ((hscAux _ (hw S) _).2 rfl).imp_right Nat.le_of_lt_succ
  refine ⟨Σ l, P l, inferInstance, fun S i => ⟨sc (wt S), ν _ S i⟩, fun p => col _ p.2, ?_,
    ⟨fun S _ i hi i' hi' e => inj _ S (subA S).2 hi hi' (by simpa using e), ?_⟩, fun S d => ?_⟩
  · rw [Fintype.card_sigma]
    refine (sum_le_sum fun l _ => hP l).trans ?_
    rw [← mul_sum, ← mul_sum, Fin.sum_univ_eq_sum_range (2 ^ ·), Nat.geomSum_eq le_rfl]
    calc c*(j+1)*(a*((2^(j+1)-1)/(2-1))) ≤ c*(j+1)*(a*(2^j*2)) := by gcongr; omega
      _ = 2*c*(j+1)*(2^j*a) := by ring
      _ ≤ _ := by gcongr; omega
  swap
  · have h1: #{i | S i = 1 ∧ col _ (ν (sc (wt S)) S i) = d} ≤ #{p | col (sc (wt S)) p = d} :=
      card_le_card_of_injOn (ν _ S) (fun i hi => by simpa using (mem_filter.1 hi).2.2)
        fun i hi i' hi' e => inj _ S (subA S).2 (mem_filter.1 hi).2.1 (mem_filter.1 hi').2.1 e
    refine (Nat.mul_le_mul_left _ h1).trans ((hcol _ d).trans ?_)
    have h2 := (hP _).trans (Nat.mul_le_mul_left _ (addLePow5 (subA S).1))
    have h3:a ≤ (j+1)*(2*wt S+a) := by nlinarith
    nlinarith [Nat.zero_le (c*((j+1)*(2*wt S+a)))]
  obtain ⟨M, hM⟩: ∃ M, M = (j+1)*(2^j*a)*(card Kv+k+j+1) := ⟨_, rfl⟩
  have inlInr_2:0 < 2^j*a := by positivity
  have countableMvPolynomial:c*M = c*(j+1)*(2^j*a)*(card Kv+k+j+1) := by rw [hM]; ring
  have zero: ∀ l, sm14 (c*M) fun x:J ⊕ (J ⊕ Σ l, P l) × Kv → F =>
      adjTop (∀ (p:P l) k, x (.inr (.inr ⟨l, p⟩, k)) = 0) := fun l =>
    sm27 (smGt fun p:P l => smGt fun k:Kv =>
      have v := CompH.exHt (ι := J ⊕ (J ⊕ Σ l, P l) × Kv) (.inr (.inr ⟨l, p⟩, k))
      smGt2 v v v fun u _ _ => u = 0)
      (countableMvPolynomial ▸ Nat.mul_le_mul ((hP l).trans (Nat.mul_le_mul_left _ (small l))) (by omega))
  have fill := fun l:Fin (j+1) => sm27 (s' := c*M) (smGt5 (κ := J ⊕ (J ⊕ Σ l, P l) × Kv) (inlGt l)
    (Sum.map id (Prod.map (Sum.map id (Sigma.mk l)) id))) (by rw [split, countableMvPolynomial]; gcongr <;> omega)
  have hk':2^j*a+1 < 2^(k+2) := by have := Nat.two_pow_pos k; rw [pow_add]; omega
  have ht: ∀ l:Fin (j+1), rkBd3 a (l+1) < 2^(k+2) := fun l => by have := small l; rw [rkBd3]; omega
  have hcnt:card J+(k+2)+1 ≤ 4*M := by
    have h1:2^j*a*(k+1) ≤ M := by
      rw [hM]; exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ j.succ_pos) (by omega)
    nlinarith [Nat.zero_le (2^j*a*k), Nat.le_mul_of_pos_left k inlInr_2]
  refine sm40 (sm27 (smGtProd fun l:Fin (j+1) => smGt62 Sum.inl (smGt62 Sum.inl (zero l) (fill l)
    (w := k+2) (by omega) ((monotoneBd a (Nat.le_succ _)).trans_lt (ht l))) (zero l) (by omega) (ht l)) ?_) fun x => ?_
  · rw [Fintype.card_fin]
    refine (Nat.mul_le_mul_left _ (show _ ≤ (210*c+88000)*M by linarith)).trans (le_of_eq ?_)
    rw [hM]; ring
  simp only [Sum.map_inl, Sum.map_inr, Prod.map_apply, id, true_and, Sigma.forall, smEqProd (J := Fin (j+1))]
  generalize hS:(fun j => x (.inl j)) = S
  simp only [congrFun hS]
  refine prod_congr rfl fun l _ => ?_
  by_cases hl:sc (wt S) = l
  · subst hl
    have h1:wt S < rkBd3 a (sc (wt S)+1) := Nat.lt_succ_of_le (subA S).2
    simp [exMatFull, (subA S).2, h1, (subA S).1.not_gt]
  · have e: ∀ v (p:P l), exMatFull S (fun i => (⟨sc (wt S), ν _ S i⟩:Σ l, P l)) v ⟨l, p⟩ = 0 := fun v p =>
      valEqZero236 fun i _ e => hl (congrArg Sigma.fst e)
    simp only [e]
    split_ifs with h1 h2
    exacts [rfl, absurd ((hscAux _ (hw S) l).1 ⟨not_lt.1 h2, h1⟩) hl, rfl]
end CompCol
end
end APF.DCB
end

/- P.M07608 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
namespace CompCol
/-- 用权重定义appendEquivA -/
def appendEquivA {T:ℕ} {Q:Type} [Fintype Q] (S:zMod T × Q → F) (g:zMod T):ℕ := wt fun q => S (g, q)
/-- 化简得∑g,appendEquivA S g=wt S -/
lemma sum137 {T:ℕ} {Q:Type} [Fintype Q] (S:zMod T × Q → F): ∑ g, appendEquivA S g = wt S := by
  simp only [appendEquivA, wt, card_filter, Fintype.sum_prod_type]
/-- 选取T₁控制T₁ -/
lemma sum11 (T:ℕ): ∃ (T₁ T₂:ℕ) (ι₁:zMod T₁ → zMod T) (ι₂:zMod T₂ → zMod T), T₁ ≤ T/2+1 ∧
    T₂ ≤ T/2+1 ∧ T₁+T₂ = T ∧ ∀ (n:zMod T → ℕ) (g:zMod T), ∑ e, ∑ d, n (g-ι₂ e-ι₁ d) = ∑ g, n g := by
  obtain ⟨T₁, T₂, h₁, h₂, rfl⟩: ∃ T₁ T₂, T₁ ≤ T/2+1 ∧ T₂ ≤ T/2+1 ∧ T = T₁+T₂ :=
    ⟨T/2, T-T/2, by omega, by omega, by omega⟩
  refine ⟨T₁, T₂, (Fin.append · 0), Fin.append 0, h₁, h₂, rfl, fun n g => ?_⟩
  rw [sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Fin.appendEquiv T₁ T₂).trans (Equiv.subLeft g)) _ _ fun p =>
    congrArg n (funext fun i => ?_)
  induction i using Fin.addCases <;> simp [Fin.appendEquiv]
variable [Val]
/-- 选取c控制0 -/
theorem dAt: ∃ c, 0 < c ∧ ∀ (T:ℕ) (Q Kv:Type) [Fintype Q] [Fintype Kv] (t:ℕ) (ι:zMod t → zMod T)
    (j a k:ℕ), card Q ≤ 2^j*a → 2^j*a ≤ 2^k → 2^t ≤ a →
    ∃ (Q':Type) (_:Fintype Q') (G:(zMod T × Q → F) → Prop) (ν:(zMod T × Q → F) → zMod T × Q → zMod T × Q'),
      card Q' ≤ c*(j+1)*(2^j*a) ∧ (∀ S, G S) ∧
      ValInj2 (c*(j+1)^2*(2^j*a)*(card Kv+k+j+1)) Kv G ν ∧
      ∀ S g, 2^t*appendEquivA (exMatFull S (ν S) S) g ≤ c*(j+1)*(2 * ∑ d, appendEquivA S (g-ι d)+2^t*a) := by
  obtain ⟨c, c0, hc⟩ := cardBd
  refine ⟨c, c0, fun T Q Kv _ _ t ι j a k hQ hk ht => ?_⟩
  have addBd2:card (zMod t) = 2^t := by simp
  obtain ⟨P, _, ν, col, hP, mv, logLeRk⟩ := hc Q Kv (zMod t) j a k hQ hk (addBd2 ▸ ht)
  have cm := mv.shift fun p => ι (col p)
  refine ⟨P, inferInstance, _, _, hP, fun _ _ => trivial, cm, fun S g => ?_⟩
  refine (Nat.mul_le_mul_left _ (shiftLeCol col ι (cm.1 S fun _ => trivial) g)).trans ?_
  rw [mul_sum, ← addBd2]
  refine (sum_le_sum fun d _ => logLeRk (fun q => S (g-ι d, q)) d).trans (le_of_eq ?_)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]
  rfl
omit [Val] in
/-- 逐项比较得n₂ g≤11*b^2*a' -/
lemma powBd350 {T T₁ T₂ b a a' w:ℕ} {ι₁:zMod T₁ → zMod T} {ι₂:zMod T₂ → zMod T} (hT:T₁+T₂ = T)
    {n₀ n₁ n₂:zMod T → ℕ} (g:zMod T) (hs: ∑ e, ∑ d, n₀ (g-ι₂ e-ι₁ d) = w) (hw:w ≤ 2*a'*2^T)
    (ha:a ≤ a') (h₁: ∀ g, 2^T₁*n₁ g ≤ b*(2 * ∑ d, n₀ (g-ι₁ d)+2^T₁*a))
    (h₂:2^T₂*n₂ g ≤ b*(2 * ∑ e, n₁ (g-ι₂ e)+2^T₂*(b*a))):n₂ g ≤ 11*b^2*a' := by
  have e:2^T = 2^T₁*2^T₂ := by rw [← pow_add, hT]
  have h:2^T₁ * ∑ e, n₁ (g-ι₂ e) ≤ b*(5*a'*2^T) := by
    rw [mul_sum]
    refine (sum_le_sum fun e _ => h₁ (g-ι₂ e)).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, hs, sum_const, card_univ, smul_eq_mul]
    have:card (zMod T₂)*(2^T₁*a) ≤ a'*2^T := by
      rw [e, show card (zMod T₂) = 2^T₂ by simp]
      exact (le_of_eq (by ring)).trans (Nat.mul_le_mul_right _ ha)
    exact Nat.mul_le_mul_left _ (by linarith)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos T)
  calc 2^T*n₂ g = 2^T₁*(2^T₂*n₂ g) := by rw [e, mul_assoc]
    _ ≤ 2^T₁*(b*(2 * ∑ e, n₁ (g-ι₂ e)+2^T₂*(b*a))) := Nat.mul_le_mul_left _ h₂
    _ = b*(2*(2^T₁ * ∑ e, n₁ (g-ι₂ e))+2^T*(b*a)) := by rw [e]; ring
    _ ≤ b*(2*(b*(5*a'*2^T))+2^T*(b*a')) := by gcongr
    _ = _ := by ring
end CompCol
end
end APF.DCB
end

/- P.M44042 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType55实例 -/
local instance gi728x18x0:projectionType55 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
/-- 改写得W≤2^i*(W/2^i+1)≤2*W -/
private lemma ncardCard {W i:ℕ} (h:2^i ≤ W):W ≤ 2^i*(W/2^i+1) ∧ 2^i*(W/2^i+1) ≤ 2*W := by
  have := Nat.mul_div_le W (2^i)
  exact ⟨(Nat.lt_mul_div_succ _ (Nat.two_pow_pos i)).le, by rw [mul_add]; omega⟩
/-- 选取c控制乘2^κ的积 -/
theorem valGt: ∃ c, ∀ (T W j κ:ℕ) (Q Kv:Type) [Fintype Q] [Fintype Kv], card Q ≤ W → κ ≤ j →
    2^(T/2+1+j) ≤ W → W ≤ 2^T →
    ∃ (Q':Type) (_:Fintype Q') (ValH:(zMod T × Q → F) → Prop) (ν:(zMod T × Q → F) → zMod T × Q → zMod T × Q'),
      2^κ*card Q' ≤ c*(j+1)^3*W ∧ (∀ S, 2^κ*wt S ≤ 2*W*2^T → ValH S) ∧
      (∀ S, ValH S → Set.InjOn (ν S) {p | S p = 1}) ∧
      sa7 (c*(j+1)^4*W*(card Kv+T+1)) fun x:zMod T → Q ⊕ (Q ⊕ Q') × Kv → F =>
        adjTop (ValH (fun p => x p.1 (.inl p.2)) ∧ ∀ g q k, x g (.inr (.inr q, k)) =
          exMatFull (fun p => x p.1 (.inl p.2)) (ν fun p => x p.1 (.inl p.2))
            (fun p => x p.1 (.inr (.inl p.2, k))) (g, q)) := by
  obtain ⟨c, c0, dAt⟩ := CompCol.dAt
  obtain ⟨c', con⟩ := intSubr
  obtain ⟨C, hC⟩: ∃ C, C = 11*c^2 := ⟨_, rfl⟩
  refine ⟨2*c+2*c*(C+4)+2*c^2+2*c^2*(C+4)+2*c'*C*(C+4),
    fun T W j κ Q Kv _ _ hQ hκ hW hT => ?_⟩
  obtain ⟨T₁, T₂, ι₁, ι₂, hT₁, hT₂, hsum, cover⟩ := CompCol.sum11 T
  have hjT:T/2+1+j ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans hT)
  have rkEqSm: ∀ i ≤ j, 2^i ≤ W := fun i hi => (Nat.pow_le_pow_right two_pos (by omega)).trans hW
  obtain ⟨ha, ha2Aux⟩ := ncardCard (rkEqSm j le_rfl)
  obtain ⟨ha', hIdealEqHa_2⟩ := ncardCard (rkEqSm κ hκ)
  have haaAux:W/2^j+1 ≤ W/2^κ+1 :=
    Nat.succ_le_succ (Nat.div_le_div_left (Nat.pow_le_pow_right two_pos hκ) (Nat.two_pow_pos κ))
  have addBoundCls: ∀ t ≤ T/2+1, 2^t ≤ W/2^j+1 := fun t ht => Nat.le_succ_of_le
    ((Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).2 (le_trans (by rw [← pow_add]; gcongr) hW))
  generalize W/2^j+1 = a, W/2^κ+1 = a' at *
  obtain ⟨b, hb⟩: ∃ b, b = c*(j+1) := ⟨_, rfl⟩
  have b0A:0 < b := hb ▸ by positivity
  have hBijOnGt:11*b^2 = C*(j+1)^2 := by rw [hb, hC]; ring
  obtain ⟨k, hk⟩: ∃ k, k = C+2*j+T+1 := ⟨_, rfl⟩
  have facBd:11*b^2*(2*W) ≤ 2^k := by
    calc 11*b^2*(2*W) ≤ 2^C*(2^j)^2*(2*2^T) := by
          rw [hBijOnGt]; gcongr
          exacts [Nat.lt_two_pow_self.le, Nat.lt_two_pow_self]
      _ = 2^k := by rw [hk]; ring
  have hN₂:2^j*(b*a) ≤ b*(2*W) := by rw [mul_left_comm]; gcongr
  have hN₃:2^κ*(11*b^2*a') ≤ 11*b^2*(2*W) := by rw [mul_left_comm]; gcongr
  have hb2:b ≤ 11*b^2 := by nlinarith
  obtain ⟨Q₁, _, G₁, ν₁, hQ₁, g₁, m₁, n₁⟩ := dAt T Q (Option Kv) T₁ ι₁ j a k (hQ.trans ha)
    (ha2Aux.trans (le_trans (Nat.le_mul_of_pos_left _ (by positivity)) facBd)) (addBoundCls _ hT₁)
  rw [← hb] at hQ₁ n₁
  obtain ⟨Q₂, _, G₂, ν₂, hQ₂, g₂, m₂, n₂⟩ := dAt T Q₁ (Option Kv) T₂ ι₂ j (b*a) k (by rwa [mul_left_comm])
    (hN₂.trans (le_trans (Nat.mul_le_mul_right _ hb2) facBd)) ((addBoundCls _ hT₂).trans (Nat.le_mul_of_pos_left _ b0A))
  rw [← hb] at hQ₂ n₂
  replace hQ₁:card Q₁ ≤ b*(2*W) := hQ₁.trans (Nat.mul_le_mul_left _ ha2Aux)
  replace hQ₂:card Q₂ ≤ b*(b*(2*W)) := hQ₂.trans (Nat.mul_le_mul_left _ hN₂)
  obtain ⟨Q', _, hPderiv, hQ', m₃⟩ := con Q₂ Kv κ (11*b^2*a') k
    (hQ₂.trans (by nlinarith [Nat.mul_le_mul_left (b^2) ha', Nat.zero_le (b^2*(2^κ*a'))]))
    (le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos κ)) (hN₃.trans facBd))
  have all := m₁.comp (m₂.comp (CompCol.ValInj.shift (T := T) (ValH := fun S => wt S ≤ 11*b^2*a') m₃ 0))
  refine ⟨Q', inferInstance, _, _, ?slots, fun S hS => ⟨g₁ _, g₂ _, fun g => ?good⟩, all.mono ?size⟩
  case slots =>
    calc 2^κ*card Q' ≤ 2^κ*(c'*(j+1)*(11*b^2*a')) :=
          Nat.mul_le_mul_left _ (hQ'.trans (by gcongr))
      _ = c'*(j+1)*(2^κ*(11*b^2*a')) := by ring
      _ ≤ c'*(j+1)*(11*b^2*(2*W)) := by gcongr
      _ = 2*c'*C*1*(j+1)^3*W := by rw [hBijOnGt]; ring
      _ ≤ _ := by
          have:2*c'*C*1 ≤ 2*c'*C*(C+4) := by gcongr; omega
          gcongr; omega
  case good =>
    refine CompCol.powBd350 hsum g ((cover _ g).trans (CompCol.sum137 S)) ?_ haaAux (n₁ S) (n₂ _ g)
    refine Nat.le_of_mul_le_mul_left (hS.trans ?_) (Nat.two_pow_pos κ)
    calc 2*W*2^T ≤ 2*(2^κ*a')*2^T := by gcongr
      _ = _ := by ring
  obtain ⟨u, hu⟩: ∃ u, u = card Kv+T+1 := ⟨_, rfl⟩
  have u₁:card Kv+1 ≤ u := by omega
  have lamSm:card (Option Kv)+k+j+1 ≤ (C+4)*u := by
    rw [Fintype.card_option, add_mul]
    have := Nat.le_mul_of_pos_right C (show 0 < u by omega)
    omega
  have u₃:card Kv+k+κ+1 ≤ (C+4)*u := by rw [Fintype.card_option] at lamSm; omega
  have J: ∀ i ≤ 4, ∀ z, z*(j+1)^i*W*u ≤ z*(j+1)^4*W*u := fun i hi z => by gcongr
  have s₁:card Q₁*(card Kv+1) ≤ 2*c*(j+1)^1*W*u :=
    (Nat.mul_le_mul hQ₁ u₁).trans_eq (by rw [hb]; ring)
  have s₂:c*(j+1)^2*(2^j*a)*(card (Option Kv)+k+j+1) ≤ 2*c*(C+4)*(j+1)^2*W*u :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha2Aux) lamSm).trans_eq (by ring)
  have s₃:card Q₂*(card Kv+1) ≤ 2*c^2*(j+1)^2*W*u :=
    (Nat.mul_le_mul hQ₂ u₁).trans_eq (by rw [hb]; ring)
  have s₄:c*(j+1)^2*(2^j*(b*a))*(card (Option Kv)+k+j+1) ≤
      2*c^2*(C+4)*(j+1)^3*W*u :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hN₂) lamSm).trans_eq (by rw [hb]; ring)
  have s₅:c'*(κ+1)*(2^κ*(11*b^2*a'))*(card Kv+k+κ+1) ≤
      2*c'*C*(C+4)*(j+1)^3*W*u :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right hκ 1)) hN₃) u₃).trans_eq
      (by rw [hBijOnGt]; ring)
  rw [← hu]
  refine (Nat.add_le_add (s₁.trans (J 1 (by omega) _)) (Nat.add_le_add (s₂.trans (J 2 (by omega) _))
    (Nat.add_le_add (s₃.trans (J 2 (by omega) _)) (Nat.add_le_add (s₄.trans (J 3 (by omega) _))
    (s₅.trans (J 3 (by omega) _)))))).trans_eq (by ring)
end
end APF.DCB
end

/- P.M92676 -/
section
namespace APF.DCB.MidRange
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType55实例 -/
local instance gi706x16x0:projectionType55 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
/-- 按两类分支定义snocLast -/
abbrev snocLast (smEnd Kv:Type) := (Bool ⊕ smEnd) ⊕ Kv
/-- 取arActA为.inl (.inl true) -/
abbrev arActA {smEnd Kv:Type}:snocLast smEnd Kv := .inl (.inl true)
section
variable {J P V smEnd Kv:Type} [Fintype J] {S:J → F} {ν:J → P}
/-- 改写得exMatFull S ν v (ν i)=v i -/
lemma sumEqEqZeroLeftEq (h:Set.InjOn ν {i | S i = 1}) {i:J} (hi:S i = 1) (v:J → F):exMatFull S ν v (ν i) = v i := by
  rw [exMatFull, Fintype.sum_eq_single i fun j n => mul_eq_zero_of_left (valEqZero9 fun o => n (h o.1 hi o.2)) _,
    one2 ⟨hi, rfl⟩, one_mul]
/-- 推出exMatFull S ν v p=0 -/
lemma valEqZero673 {p:P} (h: ¬ ∃ i, S i = 1 ∧ ν i = p) (v:J → F):exMatFull S ν v p = 0 :=
  sum_eq_zero fun i _ => mul_eq_zero_of_left (valEqZero9 fun o => h ⟨i, o⟩) _
/-- 反证得PrA x=1 -/
lemma one42 {x:P × snocLast smEnd Kv → F} (h: ∀ i, x (i, arActA) ≠ 1):PrA x = 1 :=
  one2 ⟨fun i m => absurd m (h i), fun i _ m => absurd m.1 (h i)⟩
/-- 反证，将PrA值化为PrA x -/
lemma arProdGt (x:J × snocLast smEnd Kv → F) (hS: ∀ i, S i = x (i, arActA)) (h:Set.InjOn ν {i | S i = 1}) :
    PrA (fun p:P × snocLast smEnd Kv => exMatFull S ν (fun i => x (i, p.2)) p.1) = PrA x := by
  have q: ∀ i, x (i, arActA) = 1 → ∀ c, exMatFull S ν (fun i => x (i, c)) (ν i) = x (i, c) :=
    fun i m c => sumEqEqZeroLeftEq h ((hS i).trans m) _
  refine (prod6 (K := Unit) (fun _ => x) _ (fun _ => ν) (fun p m => ?_) fun _ i m => ⟨fun _ => q i m _,
    fun _ => q i m _, fun _ _ _ => rfl, fun j m' => ⟨fun o => h ((hS i).trans m) ((hS j).trans m') o,
    by simp only [q i m, q j m']⟩⟩).trans (Fintype.prod_unique _)
  by_contra n
  refine zero_ne_one ((valEqZero673 (fun ⟨i, a, b⟩ => n ⟨(), i, (hS i).symm.trans a, b⟩) _).symm.trans m)
/-- 逐点，把连乘化为分段连乘 -/
lemma prod26 [Fintype P] (h:Set.InjOn ν {i | S i = 1}) (Y:J → V → F) (Φ:(V → F) → sm3) (h0:Φ 0 = 1) :
    ∏ p, Φ (fun c => exMatFull S ν (Y · c) p) = ∏ i, if S i = 1 then Φ (Y i) else 1 := by
  rw [← prod_filter]
  refine (prod_of_injOn ν (by simpa using h) (by simp) (fun p _ n => ?_) fun i m => ?_).symm
  · rw [← h0]
    exact congrArg Φ (funext fun c => valEqZero673 (by simpa using n) _)
  · exact congrArg Φ (funext fun c => (sumEqEqZeroLeftEq h (mem_filter.1 m).2 (Y · c)).symm)
end
/-- 选取c控制card J₁ -/
lemma sm79: ∃ c, ∀ (a j k κ:ℕ) (J smEnd Kv:Type) [Fintype J] [Fintype smEnd] [Fintype Kv],
    card J ≤ 2^j*a → a ≤ 2^k → 0 < a → κ ≤ j →
    ∃ (J₁:Type) (_:Fintype J₁) (Y:(J × snocLast smEnd Kv → F) → J₁ × snocLast smEnd Kv → F), card J₁ ≤ c*(j+1)*2^κ*a ∧
      (∀ x, MvPSr a κ (wt fun i => x (i, arActA)) → PrA (Y x) = PrA x) ∧
      sm4 (c*(j+1)^2*2^j*a*(card smEnd+card Kv+k+1))
        fun x => Sum.elim (fun _:Unit => adjTop (MvPSr a κ (wt fun i => x (i, arActA)))) (Y x) := by
  obtain ⟨c, H⟩ := intSubr
  refine ⟨60*c+300, fun a j k κ J smEnd Kv _ _ _ hJA hk a0 hκ => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  obtain ⟨J₁, _, ν, c1, c2, c3A⟩ := H J (snocLast smEnd Kv) i (2^κ*a) (κ+k) (hJA.trans_eq (by ring))
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ hk)
  refine ⟨J₁, inferInstance, fun x p => if MvPSr a κ (wt fun i => x (i, arActA)) then
    exMatFull (fun i => x (i, arActA)) (ν fun i => x (i, arActA)) (fun i => x (i, p.2)) p.1 else 0,
    c1.trans (by rw [mul_assoc (_*_)]; gcongr <;> omega), fun x h => ?_, ?_⟩
  · simp only [h, ite_true]
    exact arProdGt x (fun _ => rfl) (c2 _ h.le)
  have fl:CompH fun x:J × snocLast smEnd Kv ⊕ Unit ⊕ J₁ × snocLast smEnd Kv → F => x (.inr (.inl ())) := .exHt _
  refine ((smGtAct3 (act := fun x i => x (.inl (i, arActA))) (fun _ => .exHt _) fl hJA hk hκ).mul (sm8 fl
    (smGt5 c3A (Sum.elim (fun i => .inl (i, arActA)) fun p =>
      p.1.elim (fun i => .inl (i, p.2)) fun i => .inr (.inr (i, p.2))))
    (smGt8 (f := fun x p => x (.inr (.inr p))) (g := fun _ _ => 0) (fun _ => .exHt _) fun _ => .const _))).mono
    ?_ fun x => ?_
  · have e:card (snocLast smEnd Kv) = 2+card smEnd+card Kv := by simp
    rw [Fintype.card_prod, e]
    have hN:0 < 2^(κ+i)*a := by positivity
    have hCardEqGcongr:card J₁ ≤ c*(κ+i+1)*(2^(κ+i)*a)           := c1.trans (by gcongr; omega)
    rw [show 2^i*(2^κ*a) = 2^(κ+i)*a by ring, mul_assoc      _ (2^_) a]
    generalize 2^(κ+i)*a = N at *
    obtain ⟨M, hM⟩: ∃ M, M = (κ+i+1)*(card smEnd+card Kv+k+1) := ⟨_, rfl⟩
    have hM':2+card smEnd+card Kv+(κ+k)+i+1 ≤ 3*M := by
      rw [hM]; nlinarith [Nat.zero_le ((κ+i)*(card smEnd+card Kv+k))]
    have h1:50*(card J+1)*(κ+i+k+2) ≤ 50*(2*N)*(3*M) := by gcongr <;> omega
    have h2:c*(i+1)*N*(2+card smEnd+card Kv+(κ+k)+i+1) ≤ c*(κ+i+1)*N*(3*M) := by
      gcongr; omega
    have h3:card J₁*(2+card smEnd+card Kv) ≤ c*(κ+i+1)*N*(3*M) := Nat.mul_le_mul hCardEqGcongr (by omega)
    have h4:N*M ≤ (κ+i+1)*(N*M) := Nat.le_mul_of_pos_left _ (by omega)
    rw [show (60*c+300)*(κ+i+1)^2*N*(card smEnd+card Kv+k+1) =
      (60*c+300)*(κ+i+1)*N*M by rw [hM]; ring]
    linarith
  · rw [sm163, mul11]
    refine propextExactsEq ?_
    simp only [funext_iff, Sum.forall, Unique.forall_iff, Sum.elim_inl, Sum.elim_inr, Prod.forall (α := J₁)]
    refine and_congr_right fun h => ?_
    rw [h, pIff]
    by_cases q:MvPSr a κ (wt fun i => x (.inl (i, arActA)))
    · simp only [q, q.le, ite_true, true_and, not_true, false_imp_iff, and_true, true_imp_iff, exMatFull]
    · simp only [q, ite_false, false_imp_iff, true_and, not_false_iff, true_imp_iff]
end
end APF.DCB.MidRange
end

/- P.M85880 -/
section
namespace APF.DCB.PlaceA
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType55实例 -/
local instance gi705x15x0:projectionType55 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {O P Q G J J':Type}
/-- 由exMatFull构造valStrictBd -/
abbrev valStrictBd [Fintype O] (φ:O → Option P) (v:O → F) (p:P):F := exMatFull (fun _ => 1) φ v (some p)
/-- 要求a=b -/
def Place4 (φ:O → Option P):Prop := ∀ a b p, φ a = some p → φ b = some p → a = b
section
variable [Fintype O] {φ:O → Option P} {v:O → F} {p:P}
/-- 将valStrictBd展开为求和 -/
lemma sum32 (φ:O → Option P) (v:O → F) (p:P):valStrictBd φ v p = ∑ o, adjTop (φ o = some p)*v o := by
  simp [valStrictBd, exMatFull]
/-- 化简得valStrictBd φ v p=v o -/
lemma sumEqZeroMulEq (h:Place4 φ) {o:O} (e:φ o = some p):valStrictBd φ v p = v o := by
  rw [sum32, Fintype.sum_eq_single o fun o' n => by rw [valEqZero9 fun e' => n (h _ _ _ e' e), zero_mul]]
  simp [e]
/-- 改写得valStrictBd φ v p=0 -/
lemma valEqZero228 (e: ∀ o, φ o ≠ some p):valStrictBd φ v p = 0 := by
  rw [sum32]; exact sum_eq_zero fun o _ => by rw [valEqZero9 (e o), zero_mul]
/-- 反证得∃o,φ o=some p -/
lemma exZeroNeOne (e:valStrictBd φ v p = 1): ∃ o, φ o = some p := by
  by_contra h
  rw [valEqZero228 fun o e => h ⟨o, e⟩] at e
  exact zero_ne_one e
/-- 化简核对valStrictBd的等式 -/
lemma sumEq2 {φ':O → Option Q} {q:Q} (e: ∀ o, φ o = some p ↔ φ' o = some q):valStrictBd φ v p = valStrictBd φ' v q := by
  simp only [sum32, e]
/-- 逐项核对valStrictBd的等式 -/
lemma bind7 [Fintype P] (φ:O → Option P) (ψ:P → Option Q) (v:O → F) (q:Q) :
    valStrictBd ψ (valStrictBd φ v) q = valStrictBd (fun o => (φ o).bind ψ) v q := by
  simp only [sum32, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  cases h:φ o with
  | none => simp
  | some p => simp [indep5]
end
/-- 用bind定义mvPEqT -/
def mvPEqT (Ψ:O → Option (G × (J ⊕ P))) (o:O):Option (G × J) :=
  (Ψ o).bind fun p => p.2.elim (fun s => some (p.1, s)) fun _ => none
/-- 用Ψ刻画mvPEqT Ψ o=some p -/
lemma inlIff_2 {Ψ:O → Option (G × (J ⊕ P))} {o:O} {p:G × J}:mvPEqT Ψ o = some p ↔ Ψ o = some (p.1, .inl p.2) := by
  unfold mvPEqT
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]
/-- 推出Place4 (mvPEqT Ψ) -/
lemma Place4.mvPEqT {Ψ:O → Option (G × (J ⊕ P))} (h:Place4 Ψ):Place4 (mvPEqT Ψ) := fun a b _p e e' =>
  h a b _ (inlIff_2.1 e) (inlIff_2.1 e')
/-- 用bind定义evalE5 -/
def evalE5 (Ψ:O → Option (G × (J ⊕ P))) (toAffinePoint_50:G × J → Option (G × Q)) (o:O):Option (G × (Q ⊕ P)) :=
  (Ψ o).bind fun p => p.2.elim (fun s => (toAffinePoint_50 (p.1, s)).map (Prod.map id .inl)) fun j => some (p.1, .inr j)
section
variable {Ψ:O → Option (G × (J ⊕ P))} {toAffinePoint_50:G × J → Option (G × Q)} {o:O} {g:G}
/-- 分情形证evalE5的等价判据 -/
lemma evalIffBind {q:Q}:evalE5 Ψ toAffinePoint_50 o = some (g, .inl q) ↔ (mvPEqT Ψ o).bind toAffinePoint_50 = some (g, q) := by
  unfold evalE5 mvPEqT
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]
/-- 分情形证evalE5的等价判据 -/
lemma evalIffInr {j:P}:evalE5 Ψ toAffinePoint_50 o = some (g, .inr j) ↔ Ψ o = some (g, .inr j) := by
  unfold evalE5
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]
/-- 用mvPEqT推出Place4 -/
lemma Place4.evalE5 (h:Place4 Ψ) (h':Place4 toAffinePoint_50):Place4 (evalE5 Ψ toAffinePoint_50) := by
  rintro a b ⟨g, q | j⟩ e e'
  · obtain ⟨p, e1, e2⟩ := Option.bind_eq_some_iff.1 (evalIffBind.1 e)
    obtain ⟨p', e3A, e4⟩ := Option.bind_eq_some_iff.1 (evalIffBind.1 e')
    obtain rfl := h' _ _ _ e2 e4
    exact h.mvPEqT _ _ _ e1 e3A
  · exact h _ _ _ (evalIffInr.1 e) (evalIffInr.1 e')
/-- 反证证evalE5与none不等 -/
lemma evalNeNone (h:Ψ o ≠ none) (h': ∀ p, mvPEqT Ψ o = some p → toAffinePoint_50 p ≠ none):evalE5 Ψ toAffinePoint_50 o ≠ none := by
  unfold evalE5
  rcases e:Ψ o with _ | ⟨g, s | s⟩
  · exact absurd e h
  · simpa using h' (g, s) (inlIff_2.2 e)
  · simp
variable [Fintype O] [Fintype G] [Fintype J] (v:O → F)
/-- 改写核对valStrictBd的等式 -/
lemma eval41 (q:Q):valStrictBd (evalE5 Ψ toAffinePoint_50) v (g, .inl q) = valStrictBd toAffinePoint_50 (valStrictBd (mvPEqT Ψ) v) (g, q) := by
  rw [bind7]; exact sumEq2 fun _ => evalIffBind
omit [Fintype G] [Fintype J] in
/-- 核对evalE5对valStrictBd的影响 -/
lemma aevalIdEqInr (j:P):valStrictBd (evalE5 Ψ toAffinePoint_50) v (g, .inr j) = valStrictBd Ψ v (g, .inr j) := sumEq2 fun _ => evalIffInr
omit [Fintype G] [Fintype J] in
/-- 核对valStrictBd的等式 -/
lemma inl35 (p:G × J):valStrictBd (mvPEqT Ψ) v p = valStrictBd Ψ v (p.1, .inl p.2) := sumEq2 fun _ => inlIff_2
end
/-- 用映射定义addGtCard -/
def addGtCard {T:ℕ} (d:P → zMod T) (φ:zMod T → J → Option P) (o:zMod T × J):Option (zMod T × P) :=
  (φ o.1 o.2).map fun p => (o.1+d p, p)
section
variable {T:ℕ} {d:P → zMod T} {φ:zMod T → J → Option P}
/-- 用和刻画addGtCard -/
lemma latEqPair {o:zMod T × J} {p:zMod T × P}:addGtCard d φ o = some p ↔ φ o.1 o.2 = some p.2 ∧ o.1+d p.2 = p.1 := by
  unfold addGtCard
  cases φ o.1 o.2 with
  | none => simp
  | some s => simp only [Option.map_some, Option.some.injEq, Prod.ext_iff]; grind
/-- 按定义得Place4 (addGtCard d φ) -/
lemma Place4.addGtCard (h: ∀ g, Place4 (φ g)):Place4 (addGtCard d φ) := by
  rintro ⟨g, a⟩ ⟨g', b⟩ p e e'
  obtain ⟨e1, e2⟩ := latEqPair.1 e
  obtain ⟨e3A, e4⟩ := latEqPair.1 e'
  obtain rfl:g = g' := add_right_cancel (e2.trans e4.symm)
  exact congrArg _ (h g a b _ e1 e3A)
/-- 化简核对valStrictBd的等式 -/
lemma add222 [Fintype J] (v:zMod T × J → F) (g:zMod T) (p:P) :
    valStrictBd (addGtCard d φ) v (g+d p, p) = valStrictBd (φ g) (fun a => v (g, a)) p := by
  simp only [sum32, latEqPair, Fintype.sum_prod_type, add_left_inj]
  rw [Fintype.sum_eq_single g fun g' n => by simp [n]]
  simp
end
end
end APF.DCB.PlaceA
end

/- P.M42852 -/
section
namespace APF.DCB.PlaceA
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType55实例 -/
local instance gi717x15x0:projectionType55 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {J J' P Q C Kv ι:Type} {s s' T:ℕ}
/-- 二进循环中传递sa7条件 -/
lemma cardGt7 {B:Type} [Fintype B] {p:(zMod T → ι ⊕ B → F) → Prop} {q:(zMod T → ι → F) → Prop}
    (h:sa7 s fun x => adjTop (p x)) (f:(zMod T → ι → F) → zMod T → B → F)
    (e: ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x):sa7 (card B+s) fun x => adjTop (q x) :=
  smArg (elimGt2 h) le_rfl fun x => (smSmGt5.sumEqP _ (e x)).symm
/-- 二进循环中传递sa7条件 -/
lemma addGt40 {p q:(zMod T → ι → F) → Prop} (h:sa7 s fun x => adjTop (p x)) (h':sa7 s' fun x => adjTop (q x)) :
    sa7 (s+s') fun x => adjTop (p x ∧ q x) := smArg (mat25 h h') le_rfl fun _ => smEqMul _ _
/-- 用smArg推出sa7 -/
lemma cardGt8 {I:Type} [Fintype I] {p:I → (zMod T → ι → F) → Prop} (h: ∀ i, sa7 s fun x => adjTop (p i x)) :
    sa7 (card I*s) fun x => adjTop (∀ i, p i x) := by
  have key: ∀ S:Finset I, sa7 (#S*s) fun x => adjTop (∀ i ∈ S, p i x) := fun S => by
    induction S using Finset.induction_on with
    | empty => exact smArg (mat12.loc (oneGt (s := 0))) (by simp) fun x => by simp
    | insert i S hi ih => exact smArg (addGt40 (h i) ih) (by simp [hi, add_mul, add_comm]) fun x => by simp
  simpa using key univ
variable [Fintype J] [Fintype J']
/-- 验证二进循环的sm14 -/
def SmValH (Kv:Type) (s:ℕ) (ValH:(J → C → F) → Prop) (φ:(J → C → F) → J → Option P):Prop :=
  sm14 s fun x:(J ⊕ P) × (C ⊕ Kv) → F => adjTop (ValH (fun a t => x (.inl a, .inl t)) ∧
    ∀ p r, x (.inr p, r) = valStrictBd (φ fun a t => x (.inl a, .inl t)) (fun a => x (.inl a, r)) p)
/-- 验证二进循环的sa7 -/
def ValInl (Kv:Type) (s:ℕ) (ValH:(zMod T × J → C → F) → Prop)
    (Ψ:(zMod T × J → C → F) → zMod T × J → Option (zMod T × P)):Prop :=
  sa7 s fun x:zMod T → (J ⊕ P) × (C ⊕ Kv) → F => adjTop (ValH (fun o t => x o.1 (.inl o.2, .inl t)) ∧
    ∀ g p r, x g (.inr p, r) = valStrictBd (Ψ fun o t => x o.1 (.inl o.2, .inl t)) (fun o => x o.1 (.inl o.2, r)) (g, p))
/-- 由单调性得ValInl Kv s' ValH Ψ -/
lemma ValInl.mono {ValH:(zMod T × J → C → F) → Prop} {Ψ:(zMod T × J → C → F) → zMod T × J → Option (zMod T × P)}
    (h:ValInl Kv s ValH Ψ) (hs:s ≤ s'):ValInl Kv s' ValH Ψ := mat12.mono h hs
/-- 构造ValInl所需见证 -/
lemma SmValH.addGtCard {ValH:(J → C → F) → Prop} {φ:(J → C → F) → J → Option P} (h:SmValH Kv s ValH φ) (d:P → zMod T) :
    ValInl Kv s (fun c => ∀ g, ValH fun a => c (g, a)) fun c => addGtCard d fun g => φ fun a => c (g, a) := by
  refine smArg (prodGt3 (smGt5 h fun y => (y.1.elim 0 d, y))) le_rfl fun x => ?_
  simp only [prodId, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, forall_and]
  refine propextExactsEq (and_congr_right' ⟨fun H g p r => by rw [H, add222], fun H g p r => ?_⟩)
  obtain ⟨g, rfl⟩: ∃ g', g = g'+d p := ⟨g-d p, by simp⟩
  rw [H, add222]
/-- 由valStrictBd构造rangeEqD -/
def rangeEqD {O G:Type} [Fintype O] (Ψ:O → Option (G × (J' ⊕ P))) (c:O → C → F) (o:G × J') (t:C):F :=
  valStrictBd (mvPEqT Ψ) (c · t) o
/-- 化简传递ValInl条件 -/
lemma ValInl.evalE5 [Fintype C] [Fintype Kv] {ValH:(zMod T × J → C → F) → Prop} {zMod_275:(zMod T × J' → C → F) → Prop}
    {Ψ:(zMod T × J → C → F) → zMod T × J → Option (zMod T × (J' ⊕ P))}
    {toAffinePoint_50:(zMod T × J' → C → F) → zMod T × J' → Option (zMod T × Q)} (h:ValInl Kv s ValH Ψ) (h':ValInl Kv s' zMod_275 toAffinePoint_50) :
    ValInl Kv (card J'*(card C+card Kv)+(s+s')) (fun c => ValH c ∧ zMod_275 (rangeEqD (Ψ c) c))
      fun c => evalE5 (Ψ c) (toAffinePoint_50 (rangeEqD (Ψ c) c)) := by
  have h1 := argRelGt (f := fun (y:(J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i:(J ⊕ J' ⊕ P) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inl (.inl a, i.2)) (Sum.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inr p), i.2))))
    h fun _ => CompH.exHt _
  have h2 := argRelGt (f := fun (y:(J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i:(J' ⊕ Q) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inl p), i.2))) h' fun _ => CompH.exHt _
  refine smArg (cardGt7 (addGt40 h1 h2) (fun x g i => valStrictBd (mvPEqT (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
    (fun o => x o.1 (.inl o.2, i.2)) (g, i.1)) fun x b => ?_) (by simp) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall (α := J'), Sum.forall (α := Q), eval41, aevalIdEqInr]
  constructor
  · rintro ⟨⟨g1, e1⟩, g2, e2⟩
    obtain rfl:b = fun g i => valStrictBd (mvPEqT (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
        (fun o => x o.1 (.inl o.2, i.2)) (g, i.1) :=
      funext₂ fun g i => ((e1 g).1 i.1 i.2).trans (inl35 _ (g, i.1)).symm
    exact ⟨rfl, ⟨g1, g2⟩, fun g => ⟨e2 g, (e1 g).2⟩⟩
  · rintro ⟨rfl, ⟨g1, g2⟩, e⟩
    exact ⟨⟨g1, fun g => ⟨fun _ _ => inl35 .., (e g).2⟩⟩, g2, fun g => (e g).1⟩
end
end APF.DCB.PlaceA
end

/- P.M29250 -/
section
namespace APF.DCB.MidRange
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType55实例 -/
local instance gi721x15x0:projectionType55 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {Q J B J' smEnd Kv:Type} {j:ℕ}
/-- 按左右分支定义matEqPlace -/
def matEqPlace (t:Fin j → F):snocLast (Fin j ⊕ smEnd) Kv → F ⊕ snocLast smEnd Kv :=
  Sum.elim (Sum.elim (fun b => .inr (.inl (.inl b))) (Sum.elim (fun s => .inl (t s)) fun k => .inr (.inl (.inr k))))
    fun v => .inr (.inr v)
/-- 由prod_congr推得prod64 -/
lemma prod64 [Fintype Q] [Fintype B] (powEqHasAntidiagonal:Q → B) (tg:Q → Fin j → F) (pl:Q → J → J')
    (h1: ∀ q q', powEqHasAntidiagonal q = powEqHasAntidiagonal q' → tg q = tg q' → q = q') (h2: ∀ q, (pl q).Injective)
    (z:Q × J × snocLast smEnd Kv → F) (z':B × J' × snocLast (Fin j ⊕ smEnd) Kv → F)
    (hz: ∀ q i c, z' (powEqHasAntidiagonal q, pl q i, c) = (matEqPlace (tg q) c).elim id fun c => z (q, i, c))
    (h0: ∀ b i', z' (b, i', arActA) = 1 → ∃ q i, powEqHasAntidiagonal q = b ∧ pl q i = i') :
    ∏ b, PrA (fun p => z' (b, p)) = ∏ q, PrA fun p => z (q, p) := by
  rw [← Fintype.prod_fiberwise powEqHasAntidiagonal]
  refine prod_congr rfl fun b _ => ?_
  have hz': ∀ (q:{q // powEqHasAntidiagonal q = b}) i c,
      z' (b, pl q i, c) = (matEqPlace (tg q) c).elim id fun c => z (q, i, c) := by
    rintro ⟨q, rfl⟩; exact hz q
  refine prod6 (I := fun _ => J) (fun q:{q // powEqHasAntidiagonal q = b} => fun p => z (q, p)) _ (fun q => pl q)
    (fun i' m => ?_) fun q i _ => ⟨fun _ => hz' .., fun _ => hz' .., fun q' i' m => ?_,
      fun i' _ => ⟨fun e => h2 _ e, ?_⟩⟩
  · obtain ⟨q, i, rfl, rfl⟩ := h0 b i' m
    exact ⟨⟨q, rfl⟩, i, (hz q i arActA).symm.trans m, rfl⟩
  · refine Subtype.ext (h1 _ _ (q.2.trans q'.2.symm) (funext fun s => ?_))
    exact (hz' q i _).symm.trans ((m.2.2 (.inl s)).trans (hz' q' i' _))
  · simp [hz', matEqPlace]
/-- 选取m控制乘2^j的积 -/
lemma elimEqProd3 [Fintype Q] [Fintype J] {κ N:ℕ} (hκ:κ ≤ j) (hN:2^(j-κ)*card J ≤ N) :
    ∃ (m:ℕ) (ρ:Fin m × Fin N × snocLast (Fin j ⊕ smEnd) Kv → F ⊕ Q × J × snocLast smEnd Kv),
      2^j*m ≤ 2^κ*card Q+2^j ∧
      ∀ z:Q × J × snocLast smEnd Kv → F, ∏ b, PrA (fun p => (ρ (b, p)).elim id z) = ∏ q, PrA fun p => z (q, p) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  rw [Nat.add_sub_cancel_left] at hN
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Q) (β := Fin (card Q/2^i+1) × Fin (2^i)) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact (Nat.lt_mul_div_succ _ (Nat.two_pow_pos i)).le)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (2^i) × J) (β := Fin N) (by simpa using hN)
  let E:Q × J → Fin (card Q/2^i+1) × Fin N := fun p => ((e p.1).1, e' ((e p.1).2, p.2))
  have hE:E.Injective := fun p p' h => by
    obtain ⟨a, b⟩ := Prod.ext_iff.1 h
    obtain ⟨b1A, b2A⟩ := Prod.ext_iff.1 (e'.injective b)
    exact Prod.ext (e.injective (Prod.ext a b1A)) b2A
  let tg:Q → Fin (κ+i) → F := fun q => valLeOne (κ+i) (e q).2
  have hlt: ∀ s:Fin (2^i), fldNorm (valLeOne (κ+i) s) = s :=
    fun s => kId (s.2.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  let ρ:Fin (card Q/2^i+1) × Fin N → snocLast (Fin (κ+i) ⊕ smEnd) Kv → F ⊕ Q × J × snocLast smEnd Kv :=
    Function.extend E (fun p c => (matEqPlace (tg p.1) c).map id fun c => (p.1, p.2, c)) fun _ _ => .inl 0
  refine ⟨_, fun p => ρ (p.1, p.2.1) p.2.2, ?_, fun z => ?_⟩
  · have := Nat.mul_le_mul_left (2^κ) (Nat.mul_div_le (card Q) (2^i))
    rw [mul_add, mul_one, pow_add, mul_assoc]; omega
  refine prod64 (fun q => (e q).1) tg (fun q i => e' ((e q).2, i))
    (fun q q' a b => e.injective (Prod.ext a (Fin.ext ?_))) (fun q i i' h => (Prod.ext_iff.1 (e'.injective h)).2) z
    (fun p => (ρ (p.1, p.2.1) p.2.2).elim id z) (fun q i c => ?_) fun b i' m => ?_
  · rw [← hlt, ← hlt (e q').2]; exact congrArg fldNorm b
  · show (ρ (E (q, i)) c).elim id z = _
    simp only [ρ, hE.extend_apply]
    cases matEqPlace (tg q) c <;> rfl
  · by_contra n
    have:ρ (b, i') = fun _ => .inl 0 := Function.extend_apply' _ _ _ fun ⟨p, h⟩ => n ⟨p.1, p.2, Prod.ext_iff.1 h⟩
    simp only [this] at m
    exact zero_ne_one m
end
end APF.DCB.MidRange
end

/- P.M28635 -/
section
namespace APF.DCB.NormSpace2
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable {G C:Type} [Fintype G] [Fintype C] {r D:ℕ} {H:ℕ → ℕ}
/-- 用二重和定义primrecGtRange -/
def primrecGtRange (vr:C → Fin r) (n:G → C → ℕ) (j:Fin r):ℕ := ∑ g, ∑ c with vr c ≤ j, n g c
/-- 要求二进循环中和的上下界 -/
def AMAlg (H:ℕ → ℕ) (D:ℕ) (vr:C → Fin r) (n:G → C → ℕ):Prop := ∀ j,
  primrecGtRange vr (fun (_:G) _ => D) j < H 0+primrecGtRange vr n j ∧ H 0+primrecGtRange vr n j ≤ H j+primrecGtRange vr (fun (_:G) _ => D) j
/-- 按条件分段定义expBd -/
def expBd (H:ℕ → ℕ) (D:ℕ) (vr:C → Fin (r+1)) (n:G → C → ℕ):ℤ :=
  if AMAlg H D vr n then 2^(primrecGtRange vr (fun (_:G) _ => D) (.last r)-primrecGtRange vr n (.last r)) else 0
/-- 用积控制primrecGtRange -/
lemma cardBd72 (vr:C → Fin r) {n:G → C → ℕ} {m:ℕ} (h: ∀ g c, n g c ≤ m) (j:Fin r) :
    primrecGtRange vr n j ≤ card G*(card C*m) :=
  sum_le_card_nsmul _ _ _ fun g _ => (sum_le_card_nsmul _ _ m fun c _ => h g c).trans
    (Nat.mul_le_mul_right m (card_le_univ _))
/-- 用和定义eeA -/
def eeA (h D:ℕ) (vr:C → Fin r) (n:G → C → ℕ):mat7 :=
  Finsupp.single 0 (h:ℤ) + ∑ g, ∑ c, Finsupp.single (vr c:ℕ) ((n g c:ℤ)-D)
/-- 逐项，把有限和化为和 -/
lemma rangeEqAdd12 (h:ℕ) (vr:C → Fin r) (n:G → C → ℕ) (j:Fin r) :
    ∑ k ∈ range (j+1), eeA h D vr n k = h+primrecGtRange vr n j-primrecGtRange vr (fun (_:G) _ => D) j := by
  have one: ∀ (i:ℕ) (a:ℤ), ∑ k ∈ range (j+1), Finsupp.single i a k = if i ≤ j then a else 0 :=
    fun i a => by simp [Finsupp.single_apply]
  simp only [eeA, Finsupp.add_apply, sum_add_distrib, Finsupp.finsetSum_apply]
  rw [one, ite_eq_left (Nat.zero_le _), sum_comm, add_sub_assoc]
  congr 1
  simp only [primrecGtRange, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm, sum_filter]
  exact sum_congr rfl fun c _ => by rw [one]; rfl
/-- 反证，将suppLeUniv化为和 -/
lemma last6 (h:ℕ) (vr:C → Fin (r+1)) (n:G → C → ℕ) :
    suppLeUniv (eeA h D vr n) = h+primrecGtRange vr n (.last r)-primrecGtRange vr (fun (_:G) _ => D) (.last r) := by
  rw [← rangeEqAdd12, suppLeUniv]
  refine Finsupp.sum_of_support_subset _ (fun k hk => ?_) _ fun _ _ => rfl
  by_contra hk'
  have hk0Aux:r+1 ≤ k := by simpa using hk'
  have: ∀ c, (vr c:ℕ) ≠ k := fun c => ((vr c).2.trans_le hk0Aux).ne
  have h0:0 ≠ k := by omega
  simp [eeA, this, h0] at hk
/-- 用AMAlg H D vr n刻画RangeSm -/
lemma iffAlg (vr:C → Fin r) (n:G → C → ℕ):RangeSm H r (eeA (H 0) D vr n) ↔ AMAlg H D vr n := by
  refine ⟨fun h j => ?_, fun h j hj => ?_⟩
  · have := h j j.2
    rw [rangeEqAdd12] at this; omega
  · have := h ⟨j, hj⟩
    have e := rangeEqAdd12 (D := D) (H 0) vr n ⟨j, hj⟩
    simp only at this e
    rw [e]; omega
/-- 对S归纳，把连乘化为和式 -/
lemma amAlgE {X:Type} (S:Finset X) (e:X → mat7) (z:X → ℤ) :
    ∏ x ∈ S, (AddMonoidAlgebra.single (e x) (z x):sm3) = AddMonoidAlgebra.single (∑ x ∈ S, e x) (∏ x ∈ S, z x) := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [prod_insert ha, sum_insert ha, prod_insert ha, ih, AddMonoidAlgebra.single_mul_single]
/-- 分类证核对积与expBd相等 -/
lemma finsuppEqBd (hH:H r = H 0) (vr:C → Fin (r+1)) (n:G → C → ℕ) (z:G → C → ℤ) :
    2^H 0*comapBd H (r+1) (normEqCastGt (Finsupp.single 0 (H 0)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c:ℕ) ((n g c:ℤ)-D)) (z g c)) =
      (((∏ g, ∏ c, z g c)*expBd H D vr n:ℤ):ℚ) := by
  simp only [amAlgE, normEqCastGt, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [comapBd, coeffEqPow]
  change _*(if RangeSm H (r+1) (eeA (H 0) D vr n) then _*(2:ℚ)^(-suppLeUniv (eeA (H 0) D vr n)) else 0) = _
  rw [iffAlg, expBd, last6]
  split_ifs with hw
  · have := (hw (.last r)).2
    rw [Fin.val_last, hH] at this
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_le_add_left this)
    rw [hq, Nat.add_sub_cancel_left, mul_left_comm, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    push_cast
    rw [← zpow_natCast]
    congr 2; ring
  · simp
end
end APF.DCB.NormSpace2
end

/- P.M16380 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open Fintype (card)
noncomputable section
/-- 比较idealEqLog在D'和D处 -/
lemma unfoldFinsuppLe {D D':ℕ} (h0:0 < D) (h:D ≤ D') (w:sm3):idealEqLog D' w ≤ idealEqLog D w := by
  unfold idealEqLog Finsupp.sum
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (abs_nonneg _)
  have:(0:ℝ) < D := by exact_mod_cast h0
  gcongr
/-- 推出ConstSaturation D' i p I g -/
lemma ConstSaturation.normLeSingle {D D' i:ℕ} {p:AMAlgD} {I:Prop} {g:amAlg → sm3} (H:ConstSaturation D i p I g) (h0:0 < D) (h:D ≤ D') :
    ConstSaturation D' i p I g := ⟨H.epA, H.sum, H.small, H.pole, H.div, fun s => (unfoldFinsuppLe h0 h _).trans (H.norm s)⟩
end
end APF.DCB
end
