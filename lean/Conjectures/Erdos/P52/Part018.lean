import Mathlib
import Conjectures.Erdos.P52.Part013
import Conjectures.Erdos.P52.Part017

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Block

open Function Finset
variable {M B : ℕ} {V A : Type} {G : Map V} {n p : V → Fin M}

variable (S : SumScheme M B) [Fintype V]

set_option maxHeartbeats 4000000 in
lemma chk (hn : Injective n) (hp : Led G n p) (w : V → ℕ) (hw : ∀ v, w v ≤ B) :
    ∃! a, Checks S G n p w a := by
  have sol (i) : ∃! b, Within S G n p w i b := by
    cases isEmpty_or_nonempty {v // p v = i} with
    | inl h => exact ⟨isEmptyElim,fun v => isEmptyElim v,fun _ _ => Subsingleton.elim ..⟩
    | inr e =>
      have small : Nat.card {v // p v = i} ≤ M := by
        simpa using Nat.card_le_card_of_injective (fun v : {v // p v = i} => n v)
          (hn.comp Subtype.val_injective)
      exact S.valid _ _ small (fiberRoot hn hp i (Classical.choice e)) (hp.part i)
        _ (fun y => hw y)
  choose b hb force using sol
  let a (v : V) := b (p v) ⟨v,rfl⟩
  simp_rw [checks_iff]
  refine ⟨a,fun i => ?_,fun c hc => funext fun v => congrFun
    (force (p v) _ (hc (p v))) ⟨v,rfl⟩⟩
  have restrict : (fun v => a v.val) = b i := by
    funext v
    obtain ⟨x,rfl⟩ := v
    rfl
  rw [restrict]
  exact hb i

set_option maxHeartbeats 4000000 in
lemma total (hn : Injective n) (hp : Led G n p)
    (w : V → ℕ) {a} (h : Checks S G n p w a) (v : V) :
    S.total (a v) = ∑ z, if p z = p v then w z else 0 := by
  let u : {z // p z = p v} := ⟨v,rfl⟩
  have k := S.sound _ _ (fiberRoot hn hp _ u) (fun y => w y) (fun y => a y)
    ((checks_iff ..).mp h (p v)) u
  apply k.trans
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) w).symm

end SumProductProof.Separator.Block

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Block

open Function Finset
variable {M B : ℕ} {V A : Type} {G : Map V} {n p : V → Fin M}

structure RouteSystem (M B : ℕ) (A T : Type) where
  weight : Env (Fin M × A) → T → ℕ
  bound : ∀ e t, weight e t ≤ B
  check : Fin M → A → (T → ℕ) → Prop

variable {T : Type} (S : SumScheme M B) (R : RouteSystem M B A T)

def pay (G : Map V) (p : V → Fin M) (a : V → A) (t : T) (v : V) :=
  R.weight (G.env (fun v => (p v,a v)) v) t

def tot [Fintype V] (G : Map V) (p : V → Fin M) (a : V → A) (i : Fin M) (t : T) :=
  ∑ v, if p v = i then pay R G p a t v else 0

def Solution [Fintype V] (G : Map V) (p : V → Fin M) (a : Fin M → A) :=
  ∀ i, R.check i (a i) (tot R G p (a ∘ p) i)

abbrev Label (A T : Type) := A × (T → S.alphabet)

def Test (e : Env (Fin M × Fin M × Label S A T)) :=
  let b := e.map fun x => (x.2.1,x.2.2.1)
  (∀ i, (b.nbr i).1.1 = b.self.1 → b.self.2 = (b.nbr i).1.2) ∧
  (∀ t, S.test (mask (e.map fun x => (x.2.1,x.2.2.2 t)))
    (decide (e.self.1 = b.self.1)) (R.weight b t)) ∧
  R.check b.self.1 b.self.2 (fun t => S.total (e.self.2.2.2 t))

def Valid (G : Map V) (n p : V → Fin M) (c : V → Label S A T) :=
  ∀ v, Test S R (G.env (fun u => (n u,p u,c u)) v)

variable {S R} {c : V → Label S A T}

set_option maxHeartbeats 4000000 in
lemma Valid.agree (a : Valid S R G n p c) (h : Led G n p)
    {x y : V} (e : p x = p y) : (c x).1 = (c y).1 := by
  apply (h.part (p y) ⟨x,e⟩ ⟨y,rfl⟩).const (fun v => (c v).1)
  intro d
  by_cases z : p (G.flip (d.1.val,d.2)).1 = p y
  · rw [G.induce_flip_of_pos _ d z]
    exact (a d.1).1 _ (z.trans d.1.property.symm)
  rw [G.induce_flip_of_neg _ d z]

set_option maxHeartbeats 4000000 in
lemma Valid.chk (a : Valid S R G n p c) (t) :
    Checks S G n p (pay R G p (fun v => (c v).1) t) (fun v => (c v).2 t) :=
  fun v => (a v).2.1 t

end SumProductProof.Separator.Block

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Block

open Function Finset
variable {M B : ℕ} {V A : Type} {G : Map V} {n p : V → Fin M}

variable [Fintype V] {T : Type} {S : SumScheme M B} {R : RouteSystem M B A T} {c : V → Label S A T}

set_option maxHeartbeats 4000000 in
lemma Valid.solution (a : Valid S R G n p c) (hn : Injective n) (hp : Led G n p)
    (any : ∃ h, Solution R G p h) :
    ∃ h, Solution R G p h ∧ (fun v => (c v).1) = h ∘ p := by
  obtain ⟨base,ok⟩ := any
  let h (i : Fin M) := if g : ∃ v, p v = i then (c g.choose).1 else base i
  have eq v : (c v).1 = h (p v) := by
    have g : ∃ x, p x = p v := ⟨v,rfl⟩
    unfold h
    rw [dite_eq_left g]
    exact a.agree hp g.choose_spec.symm
  have func : (fun v => (c v).1) = h ∘ p := funext eq
  refine ⟨h,fun i => ?_,func⟩
  by_cases g : ∃ v, p v = i
  · obtain ⟨v,rfl⟩ := g
    have ts : (fun t => S.total ((c v).2 t)) = tot R G p (fun v => (c v).1) (p v) :=
      funext fun t => total S hn hp _ (a.chk t) v
    rw [← eq v,← func,← ts]
    exact (a v).2.2
  have z : tot R G p (h ∘ p) i = tot R G p (base ∘ p) i := by
    funext t
    simp [tot,not_exists.mp g]
  rw [z,show h i = base i from dite_eq_right g]
  exact ok _

set_option maxHeartbeats 4000000 in
lemma compile (S : SumScheme M B) (hn : Injective n) (hp : Led G n p)
    (unique : ∃! h, Solution R G p h) : ∃! c, Valid S R G n p c := by
  obtain ⟨h,ok⟩ := unique.exists
  choose labels pass force using fun t =>
    chk S hn hp (pay R G p (h ∘ p) t) (fun _ => R.bound ..)
  let c v := (h (p v),fun t => labels t v)
  refine ⟨c,fun v => ⟨fun _ e => congrArg h e.symm,fun t => pass t v,?_⟩,?_⟩
  · have eq : (fun t => S.total (labels t v)) = tot R G p (h ∘ p) (p v) :=
      funext fun t => total S hn hp _ (pass t) v
    exact eq.symm ▸ ok _
  intro b hb
  obtain ⟨h',yes,eq⟩ := hb.solution hn hp unique.exists
  obtain rfl := unique.unique ok yes
  funext v
  refine Prod.ext (congrFun eq v) (funext fun t => ?_)
  have g := hb.chk t
  rw [eq] at g
  exact congrFun (force t _ g) v

end SumProductProof.Separator.Block

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {V I : Type} [DecidableEq I] [Fintype V] {G : Map V} {p n : V → I} {Q : ℕ} {f : I → I}

def vol (p : V → I) (i : I) := ∑ v, if p v = i then 1 else 0

def wt (G : Map V) (p : V → I) (i j : I) : ℕ :=
  ∑ d : Dart V, if p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j then 1 else 0

set_option maxHeartbeats 4000000 in
lemma vol_card (p : V → I) (i) : vol p i = Nat.card {v // p v = i} := by
  simp [vol,Nat.card_eq_fintype_card,Fintype.card_subtype]

set_option maxHeartbeats 4000000 in
lemma wt_symm (G : Map V) (p : V → I) (i j : I) : wt G p i j = wt G p j i := by
  refine Fintype.sum_equiv G.involutive.toPerm _ _ (fun d => ?_)
  change _ = if p (G.flip d).1 = j ∧ j ≠ i ∧ p (G.flip (G.flip d)).1 = i then _ else _
  simp only [Map.flip_flip]
  exact if_congr (by rw [ne_comm];tauto) rfl rfl

set_option maxHeartbeats 4000000 in
lemma dart_of_pos {i j} (h : 0 < wt G p i j) :
    ∃ d, p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j := by
  by_contra no
  apply h.ne'
  exact sum_eq_zero fun d _ => ite_eq_right (not_exists.mp no d)

variable [Fintype I]

def degree (G : Map V) (p : V → I) (i) := ∑ j, wt G p i j

def load (G : Map V) (p : V → I) (Q : ℕ) (i) := Q * degree G p i + vol p i

set_option maxHeartbeats 4000000 in
lemma hist (G : Map V) (p : V → I) (i : I) (P : I → Prop) [DecidablePred P] :
    (∑ j, if P j then wt G p i j else 0) =
      ∑ v, if p v = i then
        ∑ t : Port, if i ≠ p (G.flip (v,t)).1 ∧ P (p (G.flip (v,t)).1) then 1 else 0
      else 0 := by
  unfold wt
  rw [← sum_filter,sum_comm,Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  by_cases e : p v = i
  · rw [ite_eq_left e]
    apply sum_congr rfl
    intro t _
    rw [sum_filter,sum_eq_single_of_mem (p (G.flip (v,t)).1) (mem_univ _)]
    · by_cases hp : P (p (G.flip (v,t)).1) <;> simp [hp,e]
    exact fun j _ h => by simp [Ne.symm h]
  simp [e]

set_option maxHeartbeats 4000000 in
lemma degree_eq (G : Map V) (p : V → I) (i) :
    degree G p i = ∑ v, if p v = i then
      ∑ t : Port, if p v ≠ p (G.flip (v,t)).1 then 1 else 0
      else 0 := by
  simpa +contextual [degree] using hist G p i (fun _ => True)

end SumProductProof.Separator

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {M : ℕ}

abbrev Trial := Fin 64

def Hit (i : Fin M) (k : Trial) (d : ℕ) (x : Fin M) (left mass : ℕ) :=
  (d = 0 → x = i) ∧ (d ≠ 0 → 64*left < (k.val+1)*d ∧ (k.val+1)*d ≤ 64*(left+mass))

variable (w : Fin M → ℕ)

def below (x : Fin M) := ∑ j, if j < x then w j else 0

set_option maxHeartbeats 4000000 in
lemma inclusive (x : Fin M) : below w x + w x = ∑ j, if j ≤ x then w j else 0 := by
  rw [below,show w x = ∑ j, if j = x then w j else 0 by simp,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma prior {x y : Fin M} (h : x < y) : below w x + w x ≤ below w y := by
  rw [inclusive]
  exact sum_le_sum fun j _ => by split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma locate {n : ℕ} (hn : 0 < n) (t : Fin M) (h : n ≤ 64*(below w t+w t)) :
    ∃ x, 64*below w x < n ∧ n ≤ 64*(below w x+w x) := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    by_cases e : 64*below w t < n
    · exact ⟨t,e,h⟩
    have pos : 0 < t.val := by
      by_contra no
      have a : below w t = 0 := sum_eq_zero fun _ _ => ite_eq_right (by omega)
      omega
    let y : Fin M := ⟨t.val-1,by omega⟩
    have : y.val = t.val-1 := rfl
    apply ih y (by omega)
    rw [inclusive,show (∑ j, if j ≤ y then w j else 0) = below w t from
      sum_congr rfl fun _ _ => if_congr (by omega) rfl rfl]
    omega

set_option maxHeartbeats 4000000 in
lemma hit (i : Fin M) (k : Trial) :
    ∃! x, Hit i k (∑ j, w j) x (below w x) (w x) := by
  by_cases hd : (∑ j, w j) = 0
  · simp [Hit,hd]
  let t : Fin M := ⟨M-1,by have := i.isLt;omega⟩
  have ht : t.val = M-1 := rfl
  have last : below w t + w t = ∑ j, w j := by
    rw [inclusive]
    exact sum_congr rfl fun j _ => ite_eq_left (by omega)
  have pos := Nat.pos_of_ne_zero hd
  obtain ⟨x,a,b⟩ := locate w (n:=(k.val+1)*(∑ j,w j)) (by positivity) t
    (by rw [last];exact Nat.mul_le_mul_right _ k.isLt)
  refine ⟨x,⟨fun z => (hd z).elim,fun _ => ⟨a,b⟩⟩,?_⟩
  intro y h
  obtain ⟨u,v⟩ := h.2 hd
  rcases lt_trichotomy y x with g|g|g
  · have := prior w g;omega
  · exact g
  have := prior w g;omega

def quantile (i : Fin M) (k : Trial) := (hit w i k).exists.choose

set_option maxHeartbeats 4000000 in
lemma hit_iff (i x : Fin M) (k) :
    Hit i k (∑ j, w j) x (below w x) (w x) ↔ x = quantile w i k :=
  ⟨fun g => (hit w i k).unique g (hit w i k).exists.choose_spec,
    fun e => e.symm ▸ (hit w i k).exists.choose_spec⟩

end SumProductProof.Separator

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator

set_option maxHeartbeats 4000000 in
lemma triangular {I A : Type} [Nonempty A] {r : I → I → Prop} (order : WellFounded r)
    (F : (I → A) → I → A) (dep : ∀ i f g, (∀ j, r j i → f j = g j) → F f i = F g i) :
    ∃! f, ∀ i, f i = F f i := by
  let extend (i) (v : ∀ j, r j i → A) (j) := if h : r j i then v j h else Classical.ofNonempty
  let op i (v : ∀ j, r j i → A) := F (extend i v) i
  let f := order.fix (C:=fun _ => A) op
  have eq (i) : f i = F f i :=
    (order.fix_eq op i).trans (dep i _ _ fun j h => dite_eq_left h)
  refine ⟨f,eq,fun g e => funext fun i => ?_⟩
  induction i using order.induction with
  | h i ih => exact (e i).trans ((dep i g f ih).trans (eq i).symm)

namespace Parent

abbrev Label (M : ℕ) := Fin M × Port

variable {M : ℕ}
def depth (x : Label M) := x.1.val

def Test (e : Env (Label M)) (root : Bool) : Prop :=
  (∀ i, depth e.self ≤ depth (e.nbr i).1 + 1) ∧
  (root = true → depth e.self = 0 ∧ e.self.2 = 0) ∧
  (root = false → depth e.self = depth (e.nbr e.self.2).1 + 1 ∧
    ∀ i, depth e.self = depth (e.nbr i).1 + 1 → e.self.2 ≤ i)

def Valid {V : Type} (G : Map V) (root : V → Bool) (p : V → Label M) :=
  ∀ v, Test (G.env p v) (root v)

inductive Path {V : Type} (G : Map V) (root : V → Bool) : V → ℕ → Prop
  | nil (x) : root x = true → Path G root x 0
  | step {v y n} : G.Adj v y → Path G root y n → Path G root v (n+1)

end Parent

end SumProductProof.Separator

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {M : ℕ}

abbrev Before (i j : Fin M) (a b : ℕ) := b < a ∨ (a = b ∧ i < j)

set_option maxHeartbeats 4000000 in
lemma before_wf {T : Type} [Finite T] (q : T → Fin M) (u : T → ℕ) :
    WellFounded (fun i j => Before (q i) (q j) (u i) (u j)) := by
  let r i j := Before (q i) (q j) (u i) (u j)
  have : IsTrans _ r := ⟨by intros;unfold r Before at *;omega⟩
  have : Std.Irrefl r := ⟨by intros;unfold r Before at *;omega⟩
  exact Finite.wellFounded_of_trans_of_irrefl r

def Pick (i : Fin M) (q : Trial → Fin M) (u : Trial → ℕ) (P : Trial → Prop) (x : Fin M) :=
  ((∀ k, ¬P k) ∧ x = i) ∨
    ∃ k, P k ∧ x = q k ∧ ∀ l, P l → ¬ Before (q l) (q k) (u l) (u k)

set_option maxHeartbeats 4000000 in
lemma pick (i : Fin M) (q : Trial → Fin M) (u : Trial → ℕ) (P : Trial → Prop) :
    ∃! x, Pick i q u P x := by
  by_cases e : ∃ k, P k
  · obtain ⟨k,hk,first⟩ := (before_wf q u).has_min {k | P k} e
    change P k at hk
    change ∀ l, P l → ¬ Before (q l) (q k) (u l) (u k) at first
    refine ⟨q k,.inr ⟨k,hk,rfl,first⟩,?_⟩
    rintro y (⟨no,_⟩|⟨l,hl,rfl,g⟩)
    · exact (no k hk).elim
    have a := first l hl
    have b := g k hk
    unfold Before at a b
    omega
  simp [Pick,not_exists.mp e]

end SumProductProof.Separator

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {M : ℕ}

variable (w : Fin M → ℕ)

set_option maxHeartbeats 4000000 in
lemma heavy_quantile (i x : Fin M) (pos : 0 < w x) (h : ∑ j, w j ≤ 64*w x) :
    ∃ k, x = quantile w i k := by
  let d := ∑ j, w j
  change d ≤ _ at h
  have t : below w x + w x ≤ d := by
    rw [inclusive]
    exact sum_le_sum fun j _ => by split <;> omega
  have p : 0 < d := by omega
  let k := (64*below w x)/d
  have b : k < 64 := (Nat.div_lt_iff_lt_mul p).mpr (by omega)
  refine ⟨⟨k,b⟩,(hit_iff ..).mp ⟨fun e => (p.ne' e).elim,fun _ => ?_⟩⟩
  change 64*below w x < (k+1)*d ∧ (k+1)*d ≤ 64*(below w x+w x)
  have a : k*d ≤ 64*below w x := Nat.div_mul_le_self ..
  exact ⟨(Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self k),by rw [Nat.succ_mul];omega⟩

set_option maxHeartbeats 4000000 in
lemma quantile_spec (i : Fin M) (k) : Hit i k (∑ j, w j) (quantile w i k)
    (below w (quantile w i k)) (w (quantile w i k)) := (hit w i k).exists.choose_spec

set_option maxHeartbeats 4000000 in
lemma quantile_pos (i : Fin M) (k) (h : ∑ j, w j ≠ 0) : 0 < w (quantile w i k) := by
  have a := (quantile_spec w i k).2 h
  omega

end SumProductProof.Separator

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {V I : Type} [DecidableEq I] [Fintype V] [Fintype I] {G : Map V} {p n : V → I} {Q : ℕ} {f : I → I}

set_option maxHeartbeats 4000000 in
lemma degree_le (G : Map V) (p : V → I) (i) : degree G p i ≤ 4*vol p i := by
  rw [degree_eq,vol,mul_sum]
  refine sum_le_sum fun v _ => ?_
  split
  · have g : (∑ _t : Port, (1:ℕ)) = 4 := by simp [Port]
    rw [mul_one]
    apply le_trans _ g.le
    apply sum_le_sum
    intro t _
    split <;> decide
  simp

set_option maxHeartbeats 4000000 in
lemma sum_degree (G : Map V) (p : V → I) : ∑ i, degree G p i = G.cross p := by
  simp_rw [degree_eq]
  rw [sum_comm,Map.cross,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,
    Fintype.sum_prod_type]
  simp only [sum_ite_eq,mem_univ,↓reduceIte]

set_option maxHeartbeats 4000000 in
lemma sum_vol (p : V → I) : ∑ i, vol p i = Nat.card V := by
  unfold vol
  rw [sum_comm]
  simp [Nat.card_eq_fintype_card]

set_option maxHeartbeats 4000000 in
lemma sum_load (G : Map V) (p : V → I) (Q : ℕ) :
    ∑ i, load G p Q i = Q*G.cross p + Nat.card V := by
  unfold load
  rw [sum_add_distrib,← mul_sum,sum_degree,sum_vol]

set_option maxHeartbeats 4000000 in
lemma load_singleton (G : Map V) (n : V → I) (hn : Function.Injective n) (Q : ℕ) (i) :
    load G n Q i ≤ Q*4+1 := by
  have v : vol n i ≤ 1 := by
    rw [vol_card,Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr
      ⟨fun x y => Subtype.ext (hn (x.2.trans y.2.symm))⟩
  have a := degree_le G n i
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) v

structure Step (G : Map V) (p : V → I) (Q : ℕ) (f : I → I) : Prop where
  idem : ∀ i, f (f i) = f i
  heavy : ∀ i, f i ≠ i → 0 < wt G p i (f i) ∧ load G p Q i ≤ 64*Q*wt G p i (f i)
  light : ∀ i j, f i = i → f j = j → 64*Q*wt G p i j ≤ load G p Q i

end SumProductProof.Separator

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator

variable {M : ℕ} {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)

def targets (i : Fin M) := quantile (wt G p i) i

def Heavy (Q u n : ℕ) := 0 < n ∧ u ≤ 64*Q*n

def Ok (f : Fin M → Fin M) (i j : Fin M) :=
  Before j i (load G p Q j) (load G p Q i) ∧ f j = j ∧ Heavy Q (load G p Q i) (wt G p i j)

def Rule (f : Fin M → Fin M) :=
  ∀ i, Pick i (targets G p i) (load G p Q ∘ targets G p i)
    (fun k => Ok G p Q f i (targets G p i k)) (f i)

set_option maxHeartbeats 4000000 in
lemma rule : ∃! f, Rule G p Q f := by
  cases isEmpty_or_nonempty (Fin M) with
  | inl h => exact ⟨id,fun i => isEmptyElim i,fun _ _ => Subsingleton.elim ..⟩
  | inr e =>
    let q := targets G p
    let u i := load G p Q ∘ q i
    let P f i k := Ok G p Q f i (q i k)
    let F f i := (pick i (q i) (u i) (P f i)).exists.choose
    have value f i : Pick i (q i) (u i) (P f i) (F f i) := (pick ..).exists.choose_spec
    have dep i (f g : Fin M → Fin M) (a : ∀ j, Before j i (load G p Q j) (load G p Q i) → f j = g j) :
        F f i = F g i := by
      have eq : P f i = P g i := by
        funext k
        unfold P Ok
        apply propext
        apply and_congr_right
        intro earlier
        rw [a _ earlier]
      apply (pick i (q i) (u i) (P f i)).unique (value f i)
      rw [eq]
      exact value g i
    obtain ⟨f,ok,unique⟩ := triangular (before_wf id (load G p Q)) F dep
    refine ⟨f,fun i => ?_,fun g h => unique g (fun i => (pick ..).unique (h i) (value g i))⟩
    rw [ok i]
    exact value f i

set_option maxHeartbeats 4000000 in
lemma targeted (hq : 0 < Q) (i j : Fin M)
    (h : Heavy Q (load G p Q i) (wt G p i j)) : ∃ k, j = targets G p i k := by
  apply heavy_quantile _ _ _ h.1
  apply Nat.le_of_mul_le_mul_left _ hq
  rw [mul_left_comm Q 64,← mul_assoc]
  exact (Nat.le_add_right ..).trans h.2

end SumProductProof.Separator

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Round

open Finset
variable {M : ℕ}

abbrev Data (M : ℕ) := Fin (M+1) × Fin (4*M+1)
abbrev Header (M : ℕ) := Fin M × Data M × (Trial → Fin M) × (Trial → Data M)
def own (a : Header M) := a.2.1
def targetsOf (a : Header M) := a.2.2.1
def copies (a : Header M) := a.2.2.2
def priority (Q : ℕ) (z : Data M) := Q*z.2.val + z.1.val
def loadOf (Q : ℕ) (a : Header M) := priority Q (own a)

abbrev DartStat := Option (Trial ⊕ Trial ⊕ Trial ⊕ Trial)
abbrev Stat := Option DartStat

abbrev less (k : Trial) : DartStat := some (.inl k)
abbrev mass (k : Trial) : DartStat := some (.inr (.inl k))
abbrev agree (k : Trial) : DartStat := some (.inr (.inr (.inl k)))
abbrev eligible (k : Trial) : DartStat := some (.inr (.inr (.inr k)))

def counts (Q : ℕ) (i : Fin M) (a : Header M) (j : Fin M) (b : Header M) : DartStat → Prop
  | none => True
  | some (.inl k) => j < targetsOf a k
  | some (.inr (.inl k)) => j = targetsOf a k
  | some (.inr (.inr (.inl k))) => j = targetsOf a k ∧ copies a k = own b
  | some (.inr (.inr (.inr k))) => j = targetsOf a k ∧
      Before j i (loadOf Q b) (loadOf Q a) ∧ b.1 = j

def weight (Q : ℕ) (e : Env (Fin M × Header M)) : Stat → ℕ
  | none => 1
  | some s => ∑ t : Port, if e.self.1 ≠ (e.nbr t).1.1 ∧
      counts Q e.self.1 e.self.2 (e.nbr t).1.1 (e.nbr t).1.2 s then 1 else 0

def CopyCheck (a : Header M) (k : Trial) (d n : ℕ) :=
  (d = 0 → copies a k = own a) ∧ (d ≠ 0 → 0 < n)

def Check (Q : ℕ) (i : Fin M) (a : Header M) (z : Stat → ℕ) :=
  (own a).1.val = z none ∧ (own a).2.val = z (some none) ∧
  (∀ k, Hit i k (own a).2.val (targetsOf a k) (z (some (less k))) (z (some (mass k)))) ∧
  (∀ k, CopyCheck a k (own a).2.val (z (some (agree k)))) ∧
  Pick i (targetsOf a) (priority Q ∘ copies a)
    (fun k => Heavy Q (loadOf Q a) (z (some (eligible k)))) a.1

def system (M Q : ℕ) : Block.RouteSystem M 4 (Header M) Stat where
  weight := weight Q
  bound e t := by
    cases t with
    | none => exact (by decide : 1 ≤ 4)
    | some t =>
      have eq : (∑ _i : Port, (1:ℕ)) = 4 := by simp [Port]
      apply le_trans _ eq.le
      exact sum_le_sum fun i _ => by split <;> decide
  check := Check Q

end SumProductProof.Separator.Round

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Parent

variable {V : Type} {M : ℕ} {G : Map V} {root : V → Bool} {p : V → Label M}

set_option maxHeartbeats 4000000 in
lemma Valid.root_iff (h : Valid G root p) (v : V) : root v = true ↔ depth (p v) = 0 := by
  cases e : root v
  · have d : depth (p v) = depth (p (G.flip (v,(p v).2)).1)+1 := ((h v).2.2 e).1
    simp [d]
  simp [show depth (p v) = 0 from ((h v).2.1 e).1]

set_option maxHeartbeats 4000000 in
lemma Valid.path (h : Valid G root p) (x : V) : Path G root x (depth (p x)) := by
  induction x using (measure (fun v => depth (p v))).wf.induction with
  | h x ih =>
    cases e : root x
    · have d : depth (p x) = depth (p (G.flip (x,(p x).2)).1)+1 := ((h x).2.2 e).1
      rw [d]
      exact .step (G.adj_flip (x,(p x).2)) (ih _ (Nat.lt_of_succ_le d.symm.le))
    rw [(h.root_iff x).mp e]
    exact .nil x e

set_option maxHeartbeats 4000000 in
lemma Path.reached {v n} (h : Path G root v n) : ∃ y, root y = true ∧ G.Reach v y := by
  induction h with
  | nil x e => exact ⟨x,e,.refl _⟩
  | step a _ ih =>
    obtain ⟨y,e,k⟩ := ih
    exact ⟨y,e,a.reach.trans k⟩

set_option maxHeartbeats 4000000 in
lemma Valid.preconn (h : Valid G root p) (a : ∃! x, root x = true) : G.Preconn := by
  intro x y
  obtain ⟨v,e,k⟩ := (h.path x).reached
  obtain ⟨u,f,t⟩ := (h.path y).reached
  rw [a.unique f e] at t
  exact k.trans t.symm

set_option maxHeartbeats 4000000 in
lemma Valid.lower (h : Valid G root p) {x n} (a : Path G root x n) : depth (p x) ≤ n := by
  induction a with
  | nil x e => exact ((h.root_iff x).mp e).le
  | step adj _ ih =>
    obtain ⟨i,rfl⟩ := adj
    exact ((h _).1 i).trans (Nat.succ_le_succ ih)

set_option maxHeartbeats 4000000 in
lemma Valid.le (h : Valid G root p) {q : V → Label M} (u : Valid G root q) : p ≤ q := by
  have d (v) := h.lower (u.path v)
  have e (v) := le_antisymm (d v) (u.lower (h.path v))
  intro x
  refine ⟨d x,?_⟩
  cases f : root x
  · apply ((h x).2.2 f).2
    simp only [Map.env_self,Map.env_nbr,e]
    exact ((u x).2.2 f).1
  exact le_of_eq (((h x).2.1 f).2.trans ((u x).2.1 f).2.symm)

set_option maxHeartbeats 4000000 in
lemma Valid.unique (h : Valid G root p) {q : V → Label M} (u : Valid G root q) :
    p = q := le_antisymm (h.le u) (u.le h)

end SumProductProof.Separator.Parent

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Parent

variable {V : Type} {M : ℕ} {G : Map V} {root : V → Bool} {p : V → Label M}

abbrev sends (a : Label M) (i : Port) := depth a ≠ 0 ∧ i = a.2
def child (G : Map V) (p : V → Label M) (x : V) (i : Port) :=
  sends (p (G.flip (x,i)).1) (G.flip (x,i)).2

instance {x : V} {i : Port} : Decidable (child G p x i) := by unfold child;infer_instance

set_option maxHeartbeats 4000000 in
lemma child_flip (G : Map V) (p : V → Label M) (d : Dart V) :
    child G p (G.flip d).1 (G.flip d).2 ↔ sends (p d.1) d.2 := by simp [child]

set_option maxHeartbeats 4000000 in
lemma Valid.send_lt (h : Valid G root p) (d : Dart V) (e : sends (p d.1) d.2) :
    depth (p (G.flip d).1) < depth (p d.1) := by
  obtain ⟨v,i⟩ := d
  change sends (p v) i at e
  obtain ⟨a,rfl : i = _⟩ := e
  have f := Bool.eq_false_iff.mpr (mt (h.root_iff v).mp a)
  exact Nat.lt_of_succ_le (((h v).2.2 f).1.symm.le)

set_option maxHeartbeats 4000000 in
lemma Valid.child_lt (h : Valid G root p) (v : V) (i : Port) (e : child G p v i) :
    depth (p v) < depth (p (G.flip (v,i)).1) := by simpa using h.send_lt (G.flip (v,i)) e

set_option maxHeartbeats 4000000 in
lemma Valid.topDown (h : Valid G root p) {P : V → Prop}
    (base : ∀ v, root v = true → P v)
    (step : ∀ v i, child G p v i → P v → P (G.flip (v,i)).1) (v) : P v := by
  induction v using (measure (fun x => depth (p x))).wf.induction with
  | h v ih =>
    by_cases r : root v = true
    · exact base v r
    let d := (v,(p v).2)
    have a : sends (p d.1) d.2 := ⟨mt (h.root_iff v).mpr r,rfl⟩
    have g := step _ _ ((child_flip G p d).mpr a) (ih _ (h.send_lt d a))
    simpa [d] using g

end SumProductProof.Separator.Parent

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Parent

variable {V : Type} {M : ℕ} {G : Map V} {root : V → Bool} {p : V → Label M}

def subpay (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) :=
  if child G p v i then s (G.flip (v,i)).1 else 0

def Totals (G : Map V) (p : V → Label M) (w s : V → ℕ) :=
  ∀ v, s v = w v + ∑ i, subpay G p s v i

variable {s w : V → ℕ}

set_option maxHeartbeats 4000000 in
lemma totals (h : Valid G root p) (w : V → ℕ) : ∃! s, Totals G p w s := by
  apply triangular (measure (fun v => M-depth (p v))).wf
    (fun f v => w v + ∑ i, subpay G p f v i)
  intro v a b dep
  apply congrArg (w v + ·)
  apply Finset.sum_congr rfl
  intro i _
  unfold subpay
  split
  next e =>
    have g := h.child_lt v i e
    have l : depth (p (G.flip (v,i)).1) < M := (p _).1.isLt
    apply dep
    change M-depth _ < M-depth _
    omega
  rfl

set_option maxHeartbeats 4000000 in
lemma Totals.root_val [Fintype V] (t : Totals G p w s) (h : Valid G root p)
    (u : ∃! x, root x = true) (r : V) (er : root r = true) : s r = ∑ v, w v := by
  have sum : ∑ v, ∑ i, subpay G p s v i = ∑ v, if v = r then 0 else s v := calc
    _ = ∑ d : Dart V, subpay G p s d.1 d.2 := (Fintype.sum_prod_type ..).symm
    _ = ∑ d : Dart V, if sends (p d.1) d.2 then s d.1 else 0 :=
      Fintype.sum_equiv G.involutive.toPerm _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro v _
      by_cases e : v = r
      · simp [sends,e,(h.root_iff r).mp er]
      have d : depth (p v) ≠ 0 := fun a => e (u.unique ((h.root_iff v).mpr a) er)
      simp [sends,d,e]
  have a : ∑ v, s v = _ := Finset.sum_congr rfl fun v _ => t v
  rw [Finset.sum_add_distrib,sum] at a
  have b : (∑ v, s v) = s r + ∑ v, if v = r then 0 else s v := by
    conv_rhs => lhs;rw [show s r = ∑ v, if v = r then s v else 0 by simp]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by split <;> simp
  exact Nat.add_right_cancel (b.symm.trans a)

set_option maxHeartbeats 4000000 in
lemma Totals.child_le (h : Totals G p w s) (v) (i) (c : child G p v i) :
    s (G.flip (v,i)).1 ≤ s v := by
  have g : subpay G p s v i ≤ ∑ j, subpay G p s v j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [subpay,ite_eq_left c] at g
  rw [h v]
  exact g.trans (Nat.le_add_left ..)

set_option maxHeartbeats 4000000 in
lemma Totals.bound [Fintype V] (t : Totals G p w s) (h : Valid G root p)
    (u : ∃! x, root x = true) (v) : s v ≤ ∑ z, w z :=
  h.topDown (P:=fun x => s x ≤ ∑ z, w z)
    (fun _ e => (t.root_val h u _ e).le) (fun _ _ c b => (t.child_le _ _ c).trans b) v

end SumProductProof.Separator.Parent

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Parent

variable {V : Type} {M : ℕ} {G : Map V} {root : V → Bool} {p : V → Label M}

variable {s n : V → ℕ}

def start (G : Map V) (p : V → Label M) (s : V → ℕ) (v) (i : Port) :=
  1 + ∑ j, if j < i then subpay G p s v j else 0

def Prefix (G : Map V) (root : V → Bool) (p : V → Label M) (s n : V → ℕ) :=
  ∀ v, (root v = true → n v = 0) ∧
    ∀ i, child G p v i → n (G.flip (v,i)).1 = n v + start G p s v i

set_option maxHeartbeats 4000000 in
lemma prefix_exists (h : Valid G root p) (s : V → ℕ) : ∃ n, Prefix G root p s n := by
  let up v := G.flip (v,(p v).2)
  let F (n : V → ℕ) v := if root v then 0 else n (up v).1 + start G p s (up v).1 (up v).2
  obtain ⟨n,hn,_⟩ := triangular (measure (fun x => depth (p x))).wf F (by
    intro v a b e
    unfold F
    split
    · rfl
    next g =>
      have lt := h.send_lt (v,(p v).2) ⟨mt (h.root_iff v).mpr g,rfl⟩
      rw [e (up v).1 lt])
  refine ⟨n,fun v => ⟨fun hv => (hn v).trans (ite_eq_left hv),?_⟩⟩
  intro i c
  have g := mt (h.root_iff (G.flip (v,i)).1).mp c.1
  have eq : up (G.flip (v,i)).1 = (v,i) := by simp [up,← c.2]
  exact (hn _).trans (by simp [F,g,eq])

set_option maxHeartbeats 4000000 in
lemma Prefix.unique (t : Prefix G root p s n) (h : Valid G root p)
    {m} (u : Prefix G root p s m) : n = m :=
  funext fun v => h.topDown (P:= fun y => n y = m y)
    (fun x e => ((t x).1 e).trans ((u x).1 e).symm)
    (fun x i c e => by rw [(t x).2 i c,(u x).2 i c,e]) v

set_option maxHeartbeats 4000000 in
lemma four (a : ℕ) (f : Port → ℕ) (x : ℕ)
    (lo : a < x) (hi : x < a+(1+∑ i, f i)) :
    ∃ i : Port, (let b := a + (1+∑ j, if j < i then f j else 0); b ≤ x ∧ x < b + f i) := by
  by_contra h
  have h0 := not_exists.mp h 0
  have h1 := not_exists.mp h 1
  have h2 := not_exists.mp h 2
  have h3 := not_exists.mp h 3
  simp only [Fin.sum_univ_four] at hi h0 h1 h2 h3
  simp +decide only [↓reduceIte] at h0 h1 h2 h3
  omega

end SumProductProof.Separator.Parent

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Parent

variable {V : Type} {M : ℕ} {G : Map V} {root : V → Bool} {p : V → Label M}

abbrev Row (M t u : ℕ) := Label M × Fin (t+1) × Fin u

set_option maxHeartbeats 4000000 in
lemma row_card (M t u X : ℕ) (hx : 2 ≤ X) (hm : M ≤ X)
    (ht : t+1 ≤ X^2) (hu : u ≤ X^2) : Nat.card (Row M t u) ≤ X^10 := by
  simp only [Row,Label,Port,Nat.card_prod,Nat.card_fin]
  have a : 4 ≤ X^2 := Nat.pow_le_pow_left hx 2
  calc
    _ ≤ X * X^2 * (X^2 * X^2) := Nat.mul_le_mul (Nat.mul_le_mul hm a) (Nat.mul_le_mul ht hu)
    _ = X^7 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

variable {t u : ℕ} {w : V → ℕ}

def read (e : Env (Row M t u)) (i : Port) :=
  if sends (e.nbr i).1.1 (e.nbr i).2 then (e.nbr i).1.2.1.val else 0

def Check (e : Env (Row M t u)) (r : Bool) (v : ℕ) :=
  Test (e.map Prod.fst) r ∧ e.self.2.1.val = v + ∑ i, read e i

def CountCheck (e : Env (Row M t u)) (r : Bool) (v : ℕ) :=
  Check e r v ∧ (r = true → e.self.2.2.val = e.self.2.1.val) ∧ ∀ i, e.self.2.2 = (e.nbr i).1.2.2

def NameCheck (e : Env (Row M t u)) (r : Bool) :=
  Check e r 1 ∧ (r = true → e.self.2.2.val = 0) ∧
  ∀ i, sends (e.nbr i).1.1 (e.nbr i).2 →
    (e.nbr i).1.2.2.val = e.self.2.2.val + (1+∑ j, if j < i then read e j else 0)

set_option maxHeartbeats 4000000 in
lemma checked (c : V → Row M t u) (h : ∀ v, Check (G.env c v) (root v) (w v)) :
    Valid G root (fun v => (c v).1) ∧
    Totals G (fun v => (c v).1) w (fun v => (c v).2.1.val) :=
  ⟨fun v => (h v).1,fun v => (h v).2⟩

set_option maxHeartbeats 4000000 in
lemma checkedPrefix (c : V → Row M t u) (h : ∀ v, NameCheck (G.env c v) (root v)) :
    Prefix G root (fun v => (c v).1) (fun v => (c v).2.1.val) (fun v => (c v).2.2.val) :=
  fun v => (h v).2

set_option maxHeartbeats 4000000 in
lemma count [Fintype V] (c : V → Row M t u) (hr : ∃! v, root v = true)
    (h : ∀ v, CountCheck (G.env c v) (root v) (w v)) (v : V) :
    (c v).2.2.val = ∑ z, w z := by
  obtain ⟨a,b⟩ := checked (w:=w) c (fun v => (h v).1)
  obtain ⟨r,e⟩ := hr.exists
  have same := (a.preconn hr v r).const (fun x => (c x).2.2) (fun d => (h d.1).2.2 d.2)
  exact (congrArg Fin.val same).trans (((h r).2.1 e).trans (b.root_val a hr r e))

end SumProductProof.Separator.Parent

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Parent

variable {V : Type} {M : ℕ} {G : Map V} {root : V → Bool} {p : V → Label M}

set_option maxHeartbeats 4000000 in
lemma depth_bound [Finite V] (f : V → ℕ)
    (step : ∀ v, 0 < f v → ∃ y, f v = f y + 1) (v : V) : f v < Nat.card V := by
  have reached k u (h : k ≤ f u) : ∃ x, f x = k := by
    induction u using (measure f).wf.induction with
    | h u ih =>
      rcases h.eq_or_lt with e|e
      · exact ⟨u,e.symm⟩
      obtain ⟨y,hy⟩ := step u (by omega)
      exact ih y (show f y < f u by omega) (by omega)
  choose g hg using fun i : Fin (f v+1) => reached i.val v (by omega)
  have inj : Function.Injective g := fun i j eq =>
    Fin.ext ((hg i).symm.trans ((congrArg f eq).trans (hg j)))
  simpa only [Nat.card_fin,Nat.lt_iff_add_one_le] using Nat.card_le_card_of_injective g inj

set_option maxHeartbeats 4000000 in
lemma exists_valid [Finite V] (hm : Nat.card V ≤ M) (hg : G.Preconn)
    (hr : ∃! x, root x = true) : ∃ p : V → Label M, Valid G root p := by
  obtain ⟨u,e,_⟩ := hr
  have walks v : ∃ k, Path G root v k := by
    refine (hg u v).induct (P := fun v => ∃ k, Path G root v k) ⟨_,.nil u e⟩ ?_
    rintro w i ⟨k,b⟩
    exact ⟨_,.step (G.adj_flip (w,i)).symm b⟩
  let d v := Nat.find (walks v)
  have path v : Path G root v (d v) := Nat.find_spec (walks v)
  have zero v (h : root v = true) : d v = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' _ (.nil _ h))
  have lip v i : d v ≤ d (G.flip (v,i)).1 + 1 := Nat.find_min' _
    (.step (G.adj_flip (v,i)) (path _))
  let down v i := d v = d (G.flip (v,i)).1 + 1
  have one v (h : root v = false) : ∃ i, down v i := by
    have a := path v
    unfold down
    generalize eq : d v = k at a ⊢
    cases a with
    | nil _ hh => simp [h] at hh
    | step w g =>
      obtain ⟨i,rfl⟩ := w
      exact ⟨i,le_antisymm (eq ▸ lip v i) (Nat.succ_le_succ (Nat.find_min' _ g))⟩
  have bound v : d v < M := by
    refine (depth_bound d ?_ v).trans_le hm
    intro y pos
    obtain ⟨i,g⟩ := one y (Bool.eq_false_iff.mpr (fun t => pos.ne' (zero _ t)))
    exact ⟨_,g⟩
  have port v : ∃ i : Port, (root v = true → i = 0) ∧
      (root v = false → down v i ∧ ∀ j, down v j → i ≤ j) := by
    cases h : root v
    · obtain ⟨i,hi,min⟩ := wellFounded_lt.has_min {i | down v i} (one v h)
      exact ⟨i,by simp,fun _ => ⟨hi,fun j g => not_lt.mp (min j g)⟩⟩
    exact ⟨0,by simp⟩
  choose q hq using port
  exact ⟨fun v => (⟨d v,bound v⟩,q v),fun v =>
    ⟨lip v,fun g => ⟨zero _ g,(hq v).1 g⟩,(hq v).2⟩⟩

end SumProductProof.Separator.Parent

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Parent

def sumScheme (M B : ℕ) : SumScheme M B where
  alphabet := Row M (M*B) (M*B+1)
  finite := inferInstance
  card := by
    have bound : M*B+1 ≤ (M+B+2)^2 := by nlinarith
    exact row_card _ _ _ _ (by omega) (by omega) bound bound
  test := CountCheck
  total r := r.2.2.val
  valid {V} _ G root hm hr hg w hw := by
    let _ := Fintype.ofFinite V
    have bound : ∑ u, w u ≤ M*B := by
      apply (Finset.sum_le_card_nsmul _ _ B (fun v _ => hw v)).trans
      rw [smul_eq_mul,Finset.card_univ,Fintype.card_eq_nat_card]
      exact Nat.mul_le_mul_right B hm
    obtain ⟨p,hp⟩ := exists_valid hm hg hr
    obtain ⟨s,t,force⟩ := totals hp w
    let label (v : V) : Row M (M*B) (M*B+1) :=
      (p v,⟨s v,Nat.lt_succ_of_le ((t.bound hp hr v).trans bound)⟩,⟨_,Nat.lt_succ_of_le bound⟩)
    refine ⟨label,fun v => ⟨⟨hp v,t v⟩,fun e => (t.root_val hp hr v e).symm,fun _ => rfl⟩,?_⟩
    intro c hc
    obtain ⟨a,b⟩ := checked (w:=w) c (fun v => (hc v).1)
    have eq := a.unique hp
    rw [eq] at b
    exact funext fun v => Prod.ext (congrFun eq v)
      (Prod.ext (Fin.ext (congrFun (force _ b) v)) (Fin.ext (count _ hr hc v)))
  sound _ _ hr _ c hc v := count c hr hc v

end SumProductProof.Separator.Parent

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Round

abbrev sums (M) := Parent.sumScheme M 4
abbrev Label (M) := Block.Label (sums M) (Header M) Stat
def merge {M : ℕ} (a : Label M) := a.1.1

def Test {M : ℕ} (Q : ℕ) : Env (Fin M × Fin M × Label M) → Prop :=
  Block.Test (sums M) (system M Q)

def Valid {V : Type} {M : ℕ} (G : Map V) (n p : V → Fin M) (Q) (c : V → Label M) :=
  ∀ v, Test Q (G.env (fun u => (n u,p u,c u)) v)

set_option maxHeartbeats 4000000 in
lemma stat_card : Nat.card Stat = 258 := by
  simp [Stat,DartStat,Trial,Nat.card_eq_fintype_card]

set_option maxHeartbeats 4000000 in
lemma data_card (M : ℕ) : Nat.card (Data M) ≤ (M+2)^3 := by
  simp only [Data,Nat.card_prod,Nat.card_fin]
  rw [show (3:ℕ) = 1+2 from rfl,pow_add,pow_one]
  exact Nat.mul_le_mul (by omega) (by nlinarith)

set_option maxHeartbeats 4000000 in
lemma header_card (M : ℕ) : Nat.card (Header M) ≤ (M+2)^260 := by
  have hd := data_card M
  simp only [Header,Data,Trial,Nat.card_prod,Nat.card_fun,Nat.card_fin] at hd ⊢
  rw [show (260:ℕ) = 1+(3+(64+3*64)) from rfl,pow_add,pow_one,pow_add,pow_add,pow_mul]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul hd
    (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left hd _)))

set_option maxHeartbeats 4000000 in
lemma round_card (M : ℕ) : Nat.card (Label M) ≤ (M+2)^8000 := by
  have b : Nat.card (sums M).alphabet ≤ (M+2)^30 := by
    apply (sums M).card.trans
    rw [show (30:ℕ)=3*10 from rfl,pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (M^3)]) _
  rw [Nat.card_prod,Nat.card_fun,stat_card,show (8000:ℕ) = 260+30*258 from rfl,
    pow_add,pow_mul]
  exact Nat.mul_le_mul (header_card M) (Nat.pow_le_pow_left b _)

end SumProductProof.Separator.Round

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Round

open Function Finset
variable {M : ℕ} {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ) (h : Fin M → Header M)

abbrev total := Block.tot (system M Q) G p (h ∘ p)

set_option maxHeartbeats 4000000 in
lemma volume (i) : total G p Q h i none = vol p i := rfl

set_option maxHeartbeats 4000000 in
lemma census (i) (s : DartStat) :
    total G p Q h i (some s) = ∑ j, if counts Q i (h i) j (h j) s then wt G p i j else 0 := by
  rw [hist G p i (fun j => counts Q i (h i) j (h j) s)]
  apply sum_congr rfl
  intro v _
  split
  next e =>
    rw [← e]
    rfl
  rfl

set_option maxHeartbeats 4000000 in
lemma outerPart (i) : total G p Q h i (some none) = degree G p i := by
  simp [census,counts,degree]

set_option maxHeartbeats 4000000 in
lemma earlier (i k) :
    total G p Q h i (some (less k)) = below (wt G p i) (targetsOf (h i) k) := by
  rw [census,below]
  exact sum_congr rfl fun _ _ => by apply if_congr <;> rfl

set_option maxHeartbeats 4000000 in
lemma equal (i k) : total G p Q h i (some (mass k)) = wt G p i (targetsOf (h i) k) := by
  rw [census,sum_eq_single_of_mem (targetsOf (h i) k) (mem_univ _)]
  · rw [ite_eq_left];rfl
  exact fun _ _ z => ite_eq_right z

set_option maxHeartbeats 4000000 in
lemma selected (i j s) (A : Fin M → Prop) [DecidablePred A]
    (eq : ∀ t, counts Q i (h i) t (h t) s ↔ t = j ∧ A t) :
    total G p Q h i (some s) = if A j then wt G p i j else 0 := by
  rw [census,sum_eq_single_of_mem j (mem_univ _)]
  · exact if_congr ((eq j).trans (and_iff_right rfl)) rfl rfl
  exact fun t _ z => ite_eq_right fun e => z ((eq t).mp e).1

set_option maxHeartbeats 4000000 in
lemma same (i k) :
    let j := targetsOf (h i) k
    total G p Q h i (some (agree k)) = if copies (h i) k = own (h j) then wt G p i j else 0 := by
  intro j
  exact selected G p Q h i j (agree k) (fun t => copies (h i) k = own (h t)) (fun _ => Iff.rfl)

set_option maxHeartbeats 4000000 in
lemma allowed (i k) :
    let j := targetsOf (h i) k
    total G p Q h i (some (eligible k)) =
      if Before j i (loadOf Q (h j)) (loadOf Q (h i)) ∧ (h j).1 = j then wt G p i j else 0 := by
  intro j
  exact selected G p Q h i j (eligible k)
    (fun t => Before t i (loadOf Q (h t)) (loadOf Q (h i)) ∧ (h t).1 = t) (fun _ => Iff.rfl)

end SumProductProof.Separator.Round

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Round

open Function Finset
variable {M : ℕ} {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ) (h : Fin M → Header M)

set_option maxHeartbeats 4000000 in
lemma copy_iff (i k) (t : targetsOf (h i) = targets G p i) :
    CopyCheck (h i) k (degree G p i) (total G p Q h i (some (agree k))) ↔
      copies (h i) k = own (h (targets G p i k)) := by
  rw [CopyCheck,same,t]
  by_cases e : degree G p i = 0
  · have ownKey : targets G p i k = i := (quantile_spec (wt G p i) i k).1 e
    simp [e,ownKey]
  have mass : 0 < wt G p i (targets G p i k) := quantile_pos (wt G p i) i k e
  by_cases matchData : copies (h i) k = own (h (targets G p i k)) <;> simp [matchData,e,mass]

set_option maxHeartbeats 4000000 in
lemma elig_iff (i k)
    (key : targetsOf (h i) = targets G p i)
    (cap : ∀ j, loadOf Q (h j) = load G p Q j) :
    Heavy Q (loadOf Q (h i)) (total G p Q h i (some (eligible k))) ↔
      Ok G p Q (fun j => (h j).1) i (targets G p i k) := by
  rw [allowed,key,cap,cap,Ok,← and_assoc]
  split
  next a => exact (and_iff_right a).symm
  next a => simp [a,Heavy]

end SumProductProof.Separator.Round

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator

variable {M Q : ℕ} {V : Type} [Fintype V] {G : Map V} {p : V → Fin M} {f : Fin M → Fin M}

set_option maxHeartbeats 4000000 in
lemma Rule.ok (h : Rule G p Q f) (i) (n : f i ≠ i) : Ok G p Q f i (f i) := by
  rcases h i with ⟨_,e⟩|⟨_,g,e,_⟩
  · exact (n e).elim
  rwa [e]

set_option maxHeartbeats 4000000 in
lemma Rule.skip (h : Rule G p Q f) (hq : 0 < Q) {i j} (a : f i = i) (b : f j = j)
    (z : Before j i (load G p Q j) (load G p Q i)) :
    64*Q*wt G p i j ≤ load G p Q i := by
  by_contra no
  have heavy : Heavy Q (load G p Q i) (wt G p i j) :=
    ⟨Nat.pos_of_ne_zero (fun e => by simp [e] at no),(not_le.mp no).le⟩
  obtain ⟨k,eq⟩ := targeted _ _ _ hq i j heavy
  rcases h i with ⟨none,_⟩ | ⟨l,ok,e,_⟩
  · apply none k
    rw [← eq]
    exact ⟨z,b,heavy⟩
  have first := ok.1
  rw [e.symm.trans a] at first
  unfold Before at first
  omega

set_option maxHeartbeats 4000000 in
lemma Rule.step (h : Rule G p Q f) (hq : 0 < Q) : Step G p Q f := by
  constructor
  · intro i
    by_cases n : f i = i
    · exact congrArg f n
    exact (h.ok i n).2.1
  · exact fun i n => (h.ok i n).2.2
  intro i j a b
  by_cases eq : i = j
  · simp [eq,wt]
  by_cases e : Before j i (load G p Q j) (load G p Q i)
  · exact h.skip hq a b e
  unfold Before at e
  rw [wt_symm]
  exact (h.skip hq b a (by unfold Before;omega)).trans (by omega)

end SumProductProof.Separator

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Round

open Function Finset
variable {M : ℕ} {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ) (h : Fin M → Header M)

set_option maxHeartbeats 4000000 in
lemma solution_iff :
    Block.Solution (system M Q) G p h ↔
      (∀ i, (own (h i)).1.val = vol p i) ∧
      (∀ i, (own (h i)).2.val = degree G p i) ∧
      (∀ i, targetsOf (h i) = targets G p i) ∧
      (∀ i k, copies (h i) k = own (h (targets G p i k))) ∧
      Rule G p Q (fun i => (h i).1) := by
  change (∀ i, Check Q i (h i) (total G p Q h i)) ↔ _
  simp only [Check,volume,outerPart,earlier,equal,forall_and]
  refine and_congr_right fun size => and_congr_right fun deg => ?_
  have pos (i) : (∀ k, Hit i k (own (h i)).2.val (targetsOf (h i) k)
      (below (wt G p i) (targetsOf (h i) k)) (wt G p i (targetsOf (h i) k))) ↔
      targetsOf (h i) = targets G p i := by
    rw [funext_iff,deg]
    exact forall_congr' fun k => hit_iff _ _ _ _
  simp only [pos]
  refine and_congr_right fun key => ?_
  simp only [deg,copy_iff G p Q h _ _ (key _)]
  refine and_congr_right fun rep => ?_
  have cap j : loadOf Q (h j) = load G p Q j := by
    rw [loadOf,priority,size,deg];rfl
  have code i : priority Q ∘ copies (h i) = load G p Q ∘ targets G p i := by
    funext k
    rw [comp_apply,rep]
    exact cap _
  unfold Rule
  apply forall_congr'
  intro i
  rw [code,key]
  have e : (fun k => Heavy Q (loadOf Q (h i)) (total G p Q h i (some (eligible k)))) =
      (fun k => Ok G p Q (fun j => (h j).1) i (targets G p i k)) :=
    funext fun k => propext (elig_iff G p Q h i k (key i) cap)
  rw [e]

end SumProductProof.Separator.Round

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Round

open Function Finset
variable {M : ℕ} {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)

set_option maxHeartbeats 4000000 in
lemma solved {n : V → Fin M} (hn : Injective n) :
    ∃! h, Block.Solution (system M Q) G p h := by
  have small i : vol p i ≤ M := by
    rw [vol_card]
    simpa using Nat.card_le_card_of_injective (fun v : {v // p v = i} => n v)
      (hn.comp Subtype.val_injective)
  let data i : Data M :=
    (⟨vol p i,Nat.lt_succ_of_le (small i)⟩,⟨degree G p i,Nat.lt_succ_of_le
      ((degree_le ..).trans (Nat.mul_le_mul_left _ (small i)))⟩)
  obtain ⟨f,hf,force⟩ := rule G p Q
  let a (i) : Header M := (f i,data i,targets G p i,data ∘ targets G p i)
  simp_rw [solution_iff]
  refine ⟨a,⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,hf⟩,?_⟩
  rintro b ⟨hv,hd,ht,hc,hr⟩
  have eq i : own (b i) = data i := Prod.ext (Fin.ext (hv i)) (Fin.ext (hd i))
  funext i
  exact Prod.ext (congrFun (force _ hr) i)
    (Prod.ext (eq i) (Prod.ext (ht i) (funext fun k => (hc i k).trans (eq _))))

variable {G p} {n : V → Fin M}

set_option maxHeartbeats 4000000 in
lemma valid (hn : Injective n) (hp : Led G n p) : ∃! c, Valid G n p Q c :=
  Block.compile (sums M) hn hp (solved G p Q hn)

set_option maxHeartbeats 4000000 in
lemma step (hq : 0 < Q) (hn : Injective n) (hp : Led G n p) {c}
    (a : Valid G n p Q c) : ∃ f, Step G p Q f ∧ ∀ v, merge (c v) = f (p v) := by
  obtain ⟨h,ok,eq⟩ := Block.Valid.solution (S:=sums M) a hn hp (solved G p Q hn).exists
  have rule := ((solution_iff ..).mp ok).2.2.2.2
  exact ⟨_,rule.step hq,fun v => congrArg Prod.fst (congrFun eq v)⟩

end SumProductProof.Separator.Round

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {V I : Type} [DecidableEq I] [Fintype V] [Fintype I] {G : Map V} {p n : V → I} {Q : ℕ} {f : I → I}

set_option maxHeartbeats 4000000 in
lemma Step.dart (s : Step G p Q f) {i} (h : f i ≠ i) :
    ∃ d, p d.1 = i ∧ i ≠ f i ∧ p (G.flip d).1 = f i := dart_of_pos (s.heavy i h).1

set_option maxHeartbeats 4000000 in
lemma Step.to_center (s : Step G p Q f) (hp : G.Part p) {i}
    (v : {v // f (p v) = i}) :
    ∃ u : {v // f (p v) = i}, (G.induce (fun x => f (p x) = i)).Reach v u ∧ p u = i := by
  by_cases e : f (p v) = p v
  · exact ⟨v,.refl _,e.symm.trans v.property⟩
  obtain ⟨d,hd,_,endpt⟩ := s.dart e
  let r x := f (p x) = i
  have inc : ∀ x, p x = p v → r x := fun _ k => (congrArg f k).trans v.property
  let x : Subtype r := ⟨d.1,inc d.1 hd⟩
  have path : (G.induce r).Reach v x := Map.flood (hp _) inc rfl hd
  have e' : r (G.flip d).1 := (congrArg f endpt).trans ((s.idem _).trans v.property)
  have edge := (G.induce r).reach_flip (x,d.2)
  rw [G.induce_flip_of_pos r (x,d.2) e'] at edge
  exact ⟨_,path.trans edge,endpt.trans v.property⟩

set_option maxHeartbeats 4000000 in
lemma Step.led (s : Step G p Q f) (a : Led G n p) : Led G n (fun v => f (p v)) := by
  constructor
  · intro i v w
    obtain ⟨x,px,ex⟩ := s.to_center a.part v
    obtain ⟨y,py,ey⟩ := s.to_center a.part w
    have incl : ∀ z, p z = i → f (p z) = i :=
      fun _ h => (congrArg f (h.trans ex.symm)).trans x.property
    exact px.trans ((Map.flood (a.part i) incl ex ey).trans py.symm)
  intro v
  obtain ⟨u,_,eu⟩ := s.to_center a.part (i := f (p v)) ⟨v,rfl⟩
  obtain ⟨x,h,h'⟩ := a.leader u
  exact ⟨x,(congrArg f (h.trans eu)).trans (s.idem _),h'.trans eu⟩

end SumProductProof.Separator

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator

set_option maxHeartbeats 4000000 in
lemma decay (x : ℕ → ℕ) {b F : ℕ}
    (h : ∀ i < 100*b, 100*x (i+1) ≤ 99*x i + F) :
    2^b * (x (100*b) - F) ≤ x 0 := by
  let y i := x i - F
  have one (i) (hi : i < 100*b) : 100*y (i+1) ≤ 99*y i := by
    have := h i hi
    dsimp [y]
    omega
  have many (i j) (hj : i+j ≤ 100*b) : j*y (i+j) + 100*y (i+j) ≤ 100*y i := by
    induction j with
    | zero => simp
    | succ j ih =>
      have g := one (i+j) (by omega)
      have k := Nat.mul_le_mul_left j (show y (i+j+1) ≤ y (i+j) by omega)
      specialize ih (by omega)
      rw [Nat.succ_mul,← Nat.add_assoc]
      omega
  suffices ∀ n ≤ b, 2^n*y (100*n) ≤ x 0 from this _ le_rfl
  intro n hn
  induction n with
  | zero => simp [y]
  | succ n ih =>
    have a := many (100*n) 100 (by omega)
    rw [pow_succ,mul_assoc,Nat.mul_succ]
    exact le_trans (Nat.mul_le_mul_left (2^n) (show 2*y (100*n+100) ≤ y (100*n) by omega))
      (ih (by omega))

end SumProductProof.Separator

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator

set_option maxHeartbeats 4000000 in
lemma shrink (z : ℕ → ℕ) {Q a b n N C : ℕ} (ha : 2*a ≤ Q)
    (hb : 8*a ≤ 2^b) (hn : 100*b ≤ n) (start : z 0 ≤ 4*N)
    (h : ∀ t < n, 100*(Q*z (t+1)) ≤ 99*(Q*z t)+(N+C)) :
    a*z n ≤ N+C := by
  by_cases q : Q = 0
  · have e : a = 0 := by omega
    simp [e]
  have step (i) (hi : i < n) : Q*z (i+1)-(N+C) ≤ Q*z i-(N+C) := by
    have := h i hi
    omega
  have atEnd : Q*z n-(N+C) ≤ Q*z (100*b)-(N+C) := by
    suffices ∀ i, 100*b ≤ i → i ≤ n → Q*z i-(N+C) ≤ Q*z (100*b)-(N+C) from
      this n hn le_rfl
    intro i ge le
    induction i,ge using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih => exact (step i le).trans (ih (by omega))
  have d := decay (fun i => Q*z i) (b:=b) (F:=N+C) (fun t ht => h t (ht.trans_le hn))
  have r := (Nat.mul_le_mul hb atEnd).trans (d.trans (Nat.mul_le_mul_left _ start))
  rw [mul_assoc,mul_left_comm Q] at r
  have loss := Nat.mul_le_mul_right (N+C) ha
  have w := Nat.mul_le_mul_left a (show Q*z n ≤ Q*z n-(N+C)+(N+C) by omega)
  rw [mul_add] at w
  rw [mul_assoc] at loss
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero q)
  rw [mul_left_comm Q]
  have grow := Nat.mul_le_mul_left Q (Nat.le_add_right N C)
  omega

end SumProductProof.Separator

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {V I : Type} [DecidableEq I] [Fintype V] [Fintype I] {G : Map V} {p n : V → I} {Q : ℕ} {f : I → I}

omit [DecidableEq I] in
set_option maxHeartbeats 4000000 in
lemma layers (a : I → ℕ) {m} (bound : ∀ i, a i ≤ m) :
    (∑ i, a i) = ∑ t ∈ range m, (univ.filter (fun i => t < a i)).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter]
  have eq : (range m).filter (fun t => t < a i) = range (a i) := by
    ext t
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun h => h.trans_le (bound i)
  rw [eq,card_range]

set_option maxHeartbeats 4000000 in
lemma Step.centers (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    ∑ i, ∑ j, (if f i = i ∧ f j = j then 64*Q*wt G p i j else 0) ≤
      6*(Q*G.cross p + Nat.card V) + 12*(m*k) := by
  let a (x : I × I) := if f x.1 = x.1 ∧ f x.2 = x.2 then 64*Q*wt G p x.1 x.2 else 0
  let b := load G p Q
  have bound (x) : a x ≤ m := by
    unfold a
    split
    next e => exact (h.light _ _ e.1 e.2).trans (hm _)
    exact Nat.zero_le _
  have count (t) : (univ.filter fun x => t < a x).card ≤
      6*(univ.filter fun i => t < b i).card + 12*k := by
    apply le_trans _ (hs p hp _)
    apply card_le_card
    rintro ⟨i,j⟩ hx
    have g := (mem_filter.mp hx).2
    dsimp only [a] at g
    split at g
    next u =>
      obtain ⟨d,hd,ne,hj⟩ := dart_of_pos (show 0 < wt G p i j from
        Nat.pos_of_ne_zero fun e => by simp [e] at g)
      have v := g.trans_le (h.light _ _ u.1 u.2)
      rw [wt_symm] at g
      have w := g.trans_le (h.light _ _ u.2 u.1)
      exact (G.mem_arcs p ..).mpr ⟨mem_filter.mpr ⟨mem_univ _,v⟩,
        mem_filter.mpr ⟨mem_univ _,w⟩,ne,d,hd,hj⟩
    omega
  have sums := sum_le_sum (s := range m) fun t _ => count t
  rw [← layers a bound,sum_add_distrib,← mul_sum,← layers b hm,sum_const,
    card_range,smul_eq_mul,Fintype.sum_prod_type] at sums
  rw [← sum_load G p Q,mul_left_comm 12 m]
  exact sums

end SumProductProof.Separator

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {V I : Type} [DecidableEq I] [Fintype V] [Fintype I] {G : Map V} {p n : V → I} {Q : ℕ} {f : I → I}

set_option maxHeartbeats 4000000 in
lemma degree_merge (G : Map V) (p : V → I) (f : I → I) (i) :
    degree G (fun v => f (p v)) i =
      ∑ j, if f j = i then ∑ l, if f l ≠ i then wt G p j l else 0 else 0 := by
  simp_rw [hist]
  rw [degree_eq]
  symm
  rw [← sum_filter,sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_ite_eq]
  simp only [mem_filter,mem_univ,true_and]
  split
  next h =>
    refine sum_congr rfl fun k _ => ?_
    by_cases e : p v = p (G.flip (v,k)).1
    · simp [e]
    simp [h,e,ne_comm]
  rfl

set_option maxHeartbeats 4000000 in
lemma load_merge (G : Map V) (p : V → I) (f : I → I) (Q : ℕ) (i) :
    load G (fun v => f (p v)) Q i ≤ ∑ j, if f j = i then load G p Q j else 0 := by
  unfold load
  rw [← sum_filter,sum_add_distrib,← mul_sum,degree_merge,← sum_filter]
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left _ (sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => by split <;> omega)
  unfold vol
  conv_rhs => rw [sum_comm]
  simp

set_option maxHeartbeats 4000000 in
lemma Step.load_le (a : Step G p Q f) (i) :
    load G (fun v => f (p v)) Q i ≤ 65 * load G p Q i := by
  apply (load_merge ..).trans
  calc
    _ ≤ ∑ j, ((if i = j then load G p Q j else 0) + 64*Q*wt G p i j) := by
      apply sum_le_sum
      intro j _
      by_cases e : f j = i
      · rw [ite_eq_left e]
        by_cases h : i = j
        · rw [ite_eq_left h];omega
        rw [ite_eq_right h,zero_add,wt_symm,← e]
        exact (a.heavy j (e.symm ▸ h : f j ≠ j)).2
      rw [ite_eq_right e];omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_ite_eq,← mul_sum]
      simp only [mem_univ,↓reduceIte,mul_assoc,load,degree]
      omega

end SumProductProof.Separator

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {V I : Type} [DecidableEq I] [Fintype V] [Fintype I] {G : Map V} {p n : V → I} {Q : ℕ} {f : I → I}

set_option maxHeartbeats 4000000 in
lemma cross_merge (G : Map V) (p : V → I) (f : I → I) :
    G.cross (fun v => f (p v)) = ∑ i, ∑ j, if f j ≠ f i then wt G p i j else 0 := by
  rw [← sum_degree]
  simp_rw [degree_merge]
  rw [sum_comm]
  simp

set_option maxHeartbeats 4000000 in
lemma Step.removed (a : Step G p Q f) :
    G.cross (fun v => f (p v)) + 2 * (∑ i, wt G p i (f i)) ≤ G.cross p := by
  let attach (i j) := if j = f i then wt G p i j else 0
  have row : (∑ i, ∑ j, attach i j) = ∑ i, wt G p i (f i) := by simp [attach]
  have col : (∑ i, ∑ j, attach j i) = ∑ i, wt G p i (f i) := by rw [sum_comm,row]
  rw [cross_merge,two_mul,← row]
  conv_lhs => rhs;rhs;rw [row,← col]
  rw [← sum_add_distrib,← sum_add_distrib,← sum_degree]
  refine sum_le_sum fun i _ => ?_
  unfold degree
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases e : i = j
  · simp [attach,e,wt]
  dsimp [attach]
  rw [wt_symm G p j i]
  by_cases h : j = f i
  · have d : i ≠ f j := by rw [h,a.idem,← h];exact e
    rw [ite_eq_left h,ite_eq_right d,ite_eq_right (not_ne_iff.mpr (by rw [h,a.idem]))]
    omega
  rw [ite_eq_right h]
  by_cases g : i = f j
  · rw [ite_eq_left g,ite_eq_right (not_ne_iff.mpr (by rw [g,a.idem]))]
    omega
  rw [ite_eq_right g]
  split <;> omega

end SumProductProof.Separator

end
end
