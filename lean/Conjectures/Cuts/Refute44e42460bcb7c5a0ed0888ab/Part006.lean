import Mathlib
import Conjectures.Cuts.Refute44e42460bcb7c5a0ed0888ab.Part005

/- Vendored from the open-math-agents registry (Apache-2.0): github.com/lefttosolve2/open-math-agents
   file proofs/Erdos713.erdos_713.parts.i.lean, PR 266490 by jsk1004ha (head 894b82023a149da3f5fe50ded2ecc17828eb83ea,
   merged into main as 349cb6593b810f34beb1ed69f1a1ff8c1073db11 on 2026-12-12). Mathematics: Wang and Zhao,
   A Turan number with no asymptotic leading coefficient, hexagonmath 2612.00389; Janzer and Sudakov, Forum Math Sigma 12 (2024).
   Changes: comments removed, the final wrapper over the upstream statement removed, a few identifiers renamed for the
   static guard, split into parts. -/

section

open Finset Equiv
open scoped Classical
noncomputable section
namespace Long713.Recovery
variable {S : Type} [Fintype S]

set_option maxRecDepth 100000 in
def bad (P : S → Prop) : ℕ := #{x | ¬ P x}

set_option maxRecDepth 100000 in
lemma mono {P Q : S → Prop} (h : ∀ x, P x → Q x) : bad Q ≤ bad P := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ x, fun hp => (mem_filter.mp hx).2 (h x hp)⟩

set_option maxRecDepth 100000 in
lemma both (P Q : S → Prop) :
    bad (fun x => P x ∧ Q x) ≤ bad P + bad Q := by
  refine le_trans ?_ (card_union_le _ _)
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_union, mem_univ, true_and] at *
  by_cases h : P x
  · exact Or.inr fun hq => hx ⟨h,hq⟩
  · exact Or.inl h

set_option maxRecDepth 100000 in
lemma perm (p : Perm S) (P : S → Prop) : bad (fun x => P (p x)) = bad P := by
  unfold bad
  rw [card_filter, card_filter]
  exact Equiv.sum_comp p (fun x => if ¬P x then (1:ℕ) else 0)

set_option maxRecDepth 100000 in
lemma witness {P : S → Prop} (h : bad P < Fintype.card S) : ∃ x, P x := by
  by_contra! h'
  simp [bad,h'] at h

set_option maxRecDepth 100000 in
def d (p q : Perm S) : ℕ := bad fun x => p x = q x

set_option maxRecDepth 100000 in
lemma symm (p q : Perm S) : d p q = d q p := by
  unfold d
  simp only [eq_comm]

set_option maxRecDepth 100000 in
lemma triangle (p q w : Perm S) : d p w ≤ d p q + d q w :=
  le_trans (mono fun _ h => h.1.trans h.2) (both _ _)

set_option maxRecDepth 100000 in
lemma left (a p q : Perm S) : d (a*p) (a*q) = d p q := by
  simp [d,Perm.mul_apply]

set_option maxRecDepth 100000 in
lemma right (p q a : Perm S) : d (p*a) (q*a) = d p q :=
  perm a (fun x => p x = q x)

set_option maxRecDepth 100000 in
lemma product (p q v w : Perm S) :
    d (p*q) (v*w) ≤ d p v + d q w := by
  simpa only [left,right] using triangle (p*q) (v*q) (v*w)

set_option maxRecDepth 100000 in
lemma self (p : Perm S) : d p p = 0 := by simp [d,bad]

set_option maxRecDepth 100000 in
def cell (A : S → Perm S) (r : ℕ) (a b : S) : Prop :=
  A a b = A b a ∧ d (A a * A b) (A (A a b)) ≤ r ∧ d (A b * A a) (A (A a b)) ≤ r

set_option maxRecDepth 100000 in
structure Data (S : Type) [Fintype S] where
  A : S → Perm S
  r : ℕ
  U : Finset S
  small : 100*r < Fintype.card S
  miss : bad (fun x => x ∈ U) ≤ r
  row : ∀ a ∈ U, bad (fun b => b ∈ U ∧ A a b ∈ U ∧ cell A r a b) ≤ r

namespace Data
variable (D : Data S)

set_option maxRecDepth 100000 in
def slot (k : ℕ) (p : Perm S) (x : S) : Prop :=
  x ∈ D.U ∧ p x ∈ D.U ∧ d (p * D.A x) (D.A (p x)) ≤ k

set_option maxRecDepth 100000 in
def valid (k : ℕ) (p : Perm S) : Prop := bad (D.slot k p) ≤ k

set_option maxRecDepth 100000 in
lemma widen {p : Perm S} {k l : ℕ} (hp : D.valid k p) (h : k ≤ l) : D.valid l p :=
  (mono (P := D.slot k p) fun _ hs => ⟨hs.1,hs.2.1,hs.2.2.trans h⟩).trans
    (hp.trans h)

set_option maxRecDepth 100000 in
lemma unit : D.valid D.r 1 := by
  refine le_trans (mono ?_) D.miss
  intro x hx
  simp [slot,hx,self]

set_option maxRecDepth 100000 in
lemma row_valid (a : S) (ha : a ∈ D.U) : D.valid D.r (D.A a) := by
  refine le_trans (mono ?_) (D.row a ha)
  exact fun _ hs => ⟨hs.1,hs.2.1,hs.2.2.2.1⟩

set_option maxRecDepth 100000 in
lemma inverse {p : Perm S} {k : ℕ} (hp : D.valid k p) : D.valid k p⁻¹ := by
  unfold valid
  rw [← perm p]
  refine le_trans (mono ?_) hp
  intro x hx
  have hx' : p⁻¹ (p x) = x := p.symm_apply_apply x
  rw [slot,hx']
  refine ⟨hx.2.1,hx.1,?_⟩
  rw [← left p,mul_inv_cancel_left,symm]
  exact hx.2.2

set_option maxRecDepth 100000 in
lemma compose {p q : Perm S} {k l : ℕ} (hp : D.valid k p) (hq : D.valid l q) :
    D.valid (k+l) (p*q) := by
  have a := both (fun x => D.slot k p (q x)) (D.slot l q)
  rw [perm] at a
  refine le_trans (mono ?_) (a.trans (Nat.add_le_add hp hq))
  rintro x ⟨u,v⟩
  refine ⟨v.1,u.2.1,?_⟩
  rw [Perm.mul_apply,mul_assoc]
  have b := triangle (p * (q * D.A x)) (p * D.A (q x)) (D.A (p (q x)))
  rw [left] at b
  exact b.trans ((Nat.add_le_add v.2.2 u.2.2).trans (Nat.add_comm _ _).le)

set_option maxRecDepth 100000 in
lemma agree {p q : Perm S} {x : S}
    (hp : D.slot (2*D.r) p x) (hq : D.slot (2*D.r) q x) (h : p x = q x) :
    d p q ≤ 4*D.r := by
  have a := hp.2.2
  rw [h] at a
  have b := triangle (p * D.A x) (D.A (q x)) (q * D.A x)
  rw [right, symm (D.A (q x))] at b
  have c := hq.2.2
  omega

set_option maxRecDepth 100000 in
abbrev Word := {p : Perm S // D.valid (2*D.r) p}

set_option maxRecDepth 100000 in
lemma shrink (p q : D.Word) (h : d p.val q.val ≤ 90*D.r) : d p.val q.val ≤ 4*D.r := by
  have a := both (D.slot (2*D.r) p.val) (D.slot (2*D.r) q.val)
  have b := both (fun x => D.slot (2*D.r) p.val x ∧ D.slot (2*D.r) q.val x)
    (fun x => p.val x = q.val x)
  have c := p.property
  have e := q.property
  unfold valid at c e
  unfold d at h
  obtain ⟨x,⟨hp,hq⟩,he⟩ := witness (b.trans_lt (by have := D.small; omega))
  exact D.agree hp hq he

set_option maxRecDepth 100000 in
def rel : Setoid D.Word where
  r p q := d p.val q.val ≤ 4*D.r
  iseqv := by
    refine ⟨fun p => by simp [self], ?_, ?_⟩
    · intro p q h
      rwa [symm]
    · intro p q w h h'
      apply D.shrink
      have := triangle p.val q.val w.val
      omega

set_option maxRecDepth 100000 in
abbrev K := Quotient D.rel

set_option maxRecDepth 100000 in
def rep (a : D.K) : Perm S := a.out.val

set_option maxRecDepth 100000 in
lemma rep_valid (a : D.K) : D.valid (2*D.r) (D.rep a) := a.out.property

set_option maxRecDepth 100000 in
def cls (w : D.Word) : D.K := Quotient.mk D.rel w

set_option maxRecDepth 100000 in
lemma rep_cls (w : D.Word) : d (D.rep (D.cls w)) w.val ≤ 4*D.r :=
  @Quotient.exact _ D.rel _ _ (Quotient.out_eq (D.cls w))

set_option maxRecDepth 100000 in
lemma eq_of_close {a b : D.K} (h : d (D.rep a) (D.rep b) ≤ 90*D.r) : a = b := by
  have t : D.cls a.out = D.cls b.out := @Quotient.sound _ D.rel _ _ (D.shrink _ _ h)
  simpa only [cls,Quotient.out_eq] using t

set_option maxRecDepth 100000 in
def rowWord (a : S) (ha : a ∈ D.U) : D.Word :=
  ⟨D.A a, D.widen (D.row_valid a ha) (by omega)⟩

set_option maxRecDepth 100000 in
lemma approx (w : Perm S) (hw : D.valid (2*D.r+2*D.r) w) :
    ∃ c : D.K, d (D.rep c) w ≤ 8*D.r := by
  obtain ⟨x,hx⟩ := witness (lt_of_le_of_lt hw (by have := D.small; omega))
  let t : D.Word := ⟨D.A (w x) * (D.A x)⁻¹, D.widen
    (D.compose (D.row_valid _ hx.2.1) (D.inverse (D.row_valid _ hx.1))) (by omega)⟩
  have c : d t.val w ≤ 2*D.r+2*D.r := by
    rw [symm]
    change d w (D.A (w x) * (D.A x)⁻¹) ≤ _
    rw [← right _ _ (D.A x),mul_assoc,inv_mul_cancel, mul_one]
    exact hx.2.2
  refine ⟨D.cls t, (triangle _ t.val _).trans ?_⟩
  have := D.rep_cls t
  omega

set_option maxRecDepth 100000 in
def plus (a b : D.K) : D.K :=
  (D.approx _ (D.compose (D.rep_valid a) (D.rep_valid b))).choose

set_option maxRecDepth 100000 in
lemma add_bound (a b : D.K) :
    d (D.rep (D.plus a b)) (D.rep a * D.rep b) ≤ 8*D.r :=
  (D.approx _ (D.compose (D.rep_valid a) (D.rep_valid b))).choose_spec

set_option maxRecDepth 100000 in
def zeroK : D.K := D.cls ⟨1, D.widen D.unit (by omega)⟩

set_option maxRecDepth 100000 in
lemma zero_bound : d (D.rep D.zeroK) 1 ≤ 4*D.r :=
  D.rep_cls ⟨1, D.widen D.unit (by omega)⟩

set_option maxRecDepth 100000 in
def negK (a : D.K) : D.K := D.cls ⟨(D.rep a)⁻¹, D.inverse (D.rep_valid a)⟩

set_option maxRecDepth 100000 in
lemma neg_bound (a : D.K) : d (D.rep (D.negK a)) (D.rep a)⁻¹ ≤ 4*D.r :=
  D.rep_cls ⟨(D.rep a)⁻¹, D.inverse (D.rep_valid a)⟩

set_option maxRecDepth 100000 in
lemma assoc (a b c : D.K) :
    D.plus (D.plus a b) c = D.plus a (D.plus b c) := by
  apply D.eq_of_close
  have t := triangle (D.rep (D.plus (D.plus a b) c)) (D.rep (D.plus a b) * D.rep c)
    (D.rep a * D.rep b * D.rep c)
  rw [right, mul_assoc] at t
  have u := triangle (D.rep (D.plus a (D.plus b c))) (D.rep a * D.rep (D.plus b c))
    (D.rep a * (D.rep b * D.rep c))
  rw [left] at u
  have h₁ := D.add_bound (D.plus a b) c
  have h₂ := D.add_bound a b
  have h₃ := D.add_bound a (D.plus b c)
  have h₄ := D.add_bound b c
  refine (triangle _ (D.rep a * (D.rep b * D.rep c)) _).trans ?_
  rw [symm (D.rep a * (D.rep b * D.rep c))]
  omega

set_option maxRecDepth 100000 in
lemma zero_left (a : D.K) : D.plus D.zeroK a = a := by
  apply D.eq_of_close
  have h := D.add_bound D.zeroK a
  have h' := D.zero_bound
  rw [← right _ _ (D.rep a), one_mul] at h'
  refine (triangle _ (D.rep D.zeroK * D.rep a) _).trans ?_
  omega

set_option maxRecDepth 100000 in
lemma neg_left (a : D.K) : D.plus (D.negK a) a = D.zeroK := by
  apply D.eq_of_close
  have h := D.add_bound (D.negK a) a
  have h' := D.neg_bound a
  rw [← right _ _ (D.rep a),inv_mul_cancel] at h'
  have t := triangle (D.rep (D.plus (D.negK a) a)) (D.rep (D.negK a) * D.rep a) 1
  have z := D.zero_bound
  refine (triangle _ 1 _).trans ?_
  rw [symm 1]
  omega

set_option maxRecDepth 100000 in
lemma commute_aux {p q : Perm S} {x : S} {m : ℕ} (hq : D.slot (2*D.r) q x)
    (hx : d (p * D.A x) (D.A x * p) ≤ m)
    (hy : d (p * D.A (q x)) (D.A (q x) * p) ≤ m) :
    d (p*q) (q*p) ≤ 4*D.r+2*m := by
  have h := hq.2.2
  let a := D.A x
  let b := D.A (q x)
  have c₁ := triangle (p * (q * a)) (p * b) (b * p)
  rw [left] at c₁
  have c₂ := triangle (q * (p * a)) (q * (a * p)) (b * p)
  rw [left, ← mul_assoc q a p, right] at c₂
  rw [← right _ _ a, mul_assoc, mul_assoc]
  refine (triangle _ (b*p) _).trans ?_
  rw [symm (b*p)]
  unfold a b at *
  omega

set_option maxRecDepth 100000 in
lemma commute_cell {a b : S} (hc : cell D.A D.r a b) :
    d (D.A a * D.A b) (D.A b * D.A a) ≤ 2*D.r := by
  refine (triangle _ (D.A (D.A a b)) _).trans ?_
  rw [symm (D.A (D.A a b))]
  have := hc.2.1
  have := hc.2.2
  omega

set_option maxRecDepth 100000 in
lemma commute_row (a : S) (ha : a ∈ D.U) (q : D.K) :
    d (D.A a * D.rep q) (D.rep q * D.A a) ≤ 8*D.r := by
  let P := fun b => b ∈ D.U ∧ D.A a b ∈ D.U ∧ cell D.A D.r a b
  have h : bad P ≤ D.r := D.row a ha
  have t := both P (fun x => P (D.rep q x))
  rw [perm] at t
  have u := both (D.slot (2*D.r) (D.rep q)) (fun x => P x ∧ P (D.rep q x))
  have v := D.rep_valid q
  unfold valid at v
  obtain ⟨x,hx,h₁,h₂⟩ := witness (u.trans_lt (by have := D.small; omega))
  exact (D.commute_aux hx (D.commute_cell h₁.2.2) (D.commute_cell h₂.2.2)).trans (by omega)

set_option maxRecDepth 100000 in
lemma comm (a b : D.K) : D.plus a b = D.plus b a := by
  apply D.eq_of_close
  obtain ⟨x,hx⟩ := witness (lt_of_le_of_lt (D.rep_valid b) (by have := D.small; omega))
  have ca := D.commute_row _ hx.1 a
  have cb := D.commute_row _ hx.2.1 a
  rw [symm] at ca cb
  have h := D.commute_aux hx ca cb
  have u := D.add_bound a b
  have v := D.add_bound b a
  have t := triangle (D.rep (D.plus a b)) (D.rep a * D.rep b) (D.rep b * D.rep a)
  refine (triangle _ (D.rep b * D.rep a) _).trans ?_
  rw [symm (D.rep b * D.rep a)]
  omega

set_option maxRecDepth 100000 in
abbrev group : AddCommGroup D.K := by
  letI : Zero D.K := ⟨D.zeroK⟩
  letI : Add D.K := ⟨D.plus⟩
  letI : Neg D.K := ⟨D.negK⟩
  exact {
    add := D.plus, add_assoc := D.assoc, add_comm := D.comm
    zero := D.zeroK
    zero_add := D.zero_left, add_zero := fun a => (D.comm _ _).trans (D.zero_left a)
    neg := D.negK
    neg_add_cancel := D.neg_left
    nsmul := nsmulRec
    zsmul := zsmulRec }

set_option maxRecDepth 100000 in
def φ (a : S) : D.K := if ha : a ∈ D.U then D.cls (D.rowWord a ha) else D.zeroK

set_option maxRecDepth 100000 in
lemma φ_bound {a : S} (ha : a ∈ D.U) : d (D.rep (D.φ a)) (D.A a) ≤ 4*D.r := by
  rw [φ,dif_pos ha]
  exact D.rep_cls (D.rowWord a ha)

set_option maxRecDepth 100000 in
lemma injective : Set.InjOn D.φ (↑D.U : Set S) := by
  intro a ha b hb he
  have t : d (D.A a) (D.A b) ≤ 8*D.r := by
    have h₁ := D.φ_bound ha
    have h₂ := D.φ_bound hb
    rw [he,symm] at h₁
    refine (triangle _ (D.rep (D.φ b)) _).trans ?_
    omega
  let P := fun a x => x ∈ D.U ∧ D.A a x ∈ D.U ∧ cell D.A D.r a x
  have h : bad (fun x => P a x ∧ P b x) ≤ D.r + D.r :=
    (both _ _).trans (Nat.add_le_add (D.row a ha) (D.row b hb))
  obtain ⟨x,⟨u,v⟩,hx⟩ := witness ((both _ _).trans_lt
    ((Nat.add_le_add h t).trans_lt (by have := D.small; omega)))
  exact (D.A x).injective (u.2.2.1.symm.trans (hx.trans v.2.2.1))

set_option maxRecDepth 100000 in
lemma preserves {a b : S} (ha : a ∈ D.U) (hb : b ∈ D.U)
    (ho : D.A a b ∈ D.U) (h : cell D.A D.r a b) :
    D.φ (D.A a b) = D.plus (D.φ a) (D.φ b) := by
  symm
  apply D.eq_of_close
  have h₁ := D.add_bound (D.φ a) (D.φ b)
  have h₂ := (product _ _ _ _).trans (Nat.add_le_add (D.φ_bound ha) (D.φ_bound hb))
  have h₃ := h.2.1
  have h₄ := D.φ_bound ho
  rw [symm] at h₄
  have t := (triangle _ _ _).trans (Nat.add_le_add h₃ h₄)
  have u := (triangle _ _ _).trans (Nat.add_le_add h₂ t)
  exact ((triangle _ _ _).trans (Nat.add_le_add h₁ u)).trans (by omega)

set_option maxRecDepth 100000 in
lemma order [Fintype D.K] :
    (Fintype.card S - 2*D.r) * Fintype.card D.K ≤ Fintype.card S ^ 2 := by
  let T := fun a : D.K => {x : S // D.slot (2*D.r) (D.rep a) x}
  let f (v : (a : D.K) × T a) : S × S := (v.2.val,D.rep v.1 v.2.val)
  have hf : Function.Injective f := by
    rintro ⟨a,⟨x,hx⟩⟩ ⟨b,⟨y,hy⟩⟩ he
    change (x,D.rep a x) = (y,D.rep b y) at he
    obtain ⟨rfl,hxy⟩ := Prod.mk.inj he
    have hab : a = b := D.eq_of_close ((D.agree hx hy hxy).trans (by omega))
    subst b
    rfl
  have c := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sigma,Fintype.card_prod,← pow_two] at c
  refine le_trans ?_ c
  rw [show (Fintype.card S - 2*D.r) * Fintype.card D.K =
      ∑ _a : D.K, (Fintype.card S - 2*D.r) by simp [mul_comm]]
  apply sum_le_sum
  intro a _
  dsimp [T]
  rw [Fintype.card_subtype]
  have h := D.rep_valid a
  unfold valid bad at h
  have t := card_filter_add_card_filter_not (s := univ) (D.slot (2*D.r) (D.rep a))
  rw [card_univ] at t
  exact Nat.sub_le_iff_le_add.mpr (t.ge.trans (Nat.add_le_add_left h _))

end Data

set_option maxRecDepth 100000 in
lemma markov (E : S → ℕ) (s : ℕ) :
    bad (fun x => E x ≤ s) * s ≤ ∑ x, E x := by
  unfold bad
  rw [card_filter, sum_mul]
  apply sum_le_sum
  intro x _
  split <;> simp_all; omega

set_option maxRecDepth 100000 in
def test (A : S → Perm S) (a b x : S) : Prop :=
  A a b = A b a ∧ A (A a b) x = A a (A b x)

set_option maxRecDepth 100000 in
lemma cell_of_tests (A : S → Perm S) {s : ℕ} (hs : s < Fintype.card S)
    {a b : S} (h₁ : bad (test A a b) ≤ s) (h₂ : bad (test A b a) ≤ s) :
    cell A s a b := by
  obtain ⟨x,hx⟩ := witness (h₁.trans_lt hs)
  have e := hx.1
  refine ⟨e, (mono ?_).trans h₁, (mono ?_).trans h₂⟩
  · exact fun _ h => h.2.symm
  · intro y h
    rw [e]
    exact h.2.symm

set_option maxRecDepth 100000 in
lemma few_pair_errors (A : S → Perm S) {s : ℕ} (hs : 0 < s)
    (hsmall : s < Fintype.card S)
    (htest : (∑ a, ∑ b, bad (test A a b)) ≤ s^3) :
    (∑ a, bad (cell A s a)) ≤ 2*s*s := by
  let E := fun a b => bad (test A a b)
  have hp (a : S) :
      bad (cell A s a) * s ≤ (∑ b, E a b) + (∑ b, E b a) := by
    have h := (both (fun b => E a b ≤ s) (fun b => E b a ≤ s))
    have t : bad (cell A s a) ≤ bad (fun b => E a b ≤ s ∧ E b a ≤ s) :=
      mono fun b hb => cell_of_tests A hsmall hb.1 hb.2
    refine (Nat.mul_le_mul_right s (t.trans h)).trans ?_
    rw [add_mul]
    exact Nat.add_le_add (markov (E a) s) (markov (fun b => E b a) s)
  have ht := sum_le_sum (s := univ) fun a _ => hp a
  rw [← sum_mul,sum_add_distrib,sum_comm (f := fun a b => E b a)] at ht
  apply Nat.le_of_mul_le_mul_right _ hs
  refine ht.trans ?_
  change (∑ a, ∑ b, E a b) ≤ s^3 at htest
  rw [show 2*s*s*s = s^3+s^3 by ring]
  exact Nat.add_le_add htest htest

set_option maxRecDepth 100000 in
def retained (A : S → Perm S) (s : ℕ) : Finset S :=
  {a | bad (cell A s a) ≤ 2*s}

set_option maxRecDepth 100000 in
lemma few_missing (A : S → Perm S) {s : ℕ} (hs : 0 < s)
    (hp : (∑ a, bad (cell A s a)) ≤ 2*s*s) :
    bad (fun x => x ∈ retained A s) ≤ s := by
  simp only [retained,mem_filter,mem_univ,true_and]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*s by omega)
  rw [mul_comm s]
  exact (markov _ _).trans hp

set_option maxRecDepth 100000 in
lemma retained_row (A : S → Perm S) {s : ℕ} {U : Finset S}
    (hU : U = retained A s) (hm : bad (fun x => x ∈ U) ≤ s)
    (a : S) (ha : a ∈ U) :
    bad (fun b => b ∈ U ∧ A a b ∈ U ∧ cell A (4*s) a b) ≤ 4*s := by
  have h₁ := both (fun b => A a b ∈ U) (cell A s a)
  rw [perm] at h₁
  have h₂ := both (fun b => b ∈ U) (fun b => A a b ∈ U ∧ cell A s a b)
  have t : bad (cell A s a) ≤ 2*s := (mem_filter.mp (hU ▸ ha : a ∈ retained A s)).2
  have hm' : bad (Membership.mem U) ≤ s := hm
  refine (mono ?_).trans (h₂.trans (by omega))
  rintro b ⟨hb,ho,he,hg,hg'⟩
  exact ⟨hb,ho,he,by omega,by omega⟩

set_option maxRecDepth 100000 in
lemma Data.additive_failures (D : Data S) :
    (∑ a, bad (fun b => a ∈ D.U ∧ b ∈ D.U ∧ D.A a b ∈ D.U ∧
      D.φ (D.A a b) = D.plus (D.φ a) (D.φ b))) ≤
        (D.r + bad (fun x => x ∈ D.U)) * Fintype.card S := by
  calc
    _ ≤ ∑ a, (D.r + (if ¬a ∈ D.U then (1:ℕ) else 0) * Fintype.card S) := by
      apply sum_le_sum
      intro a _
      by_cases ha : a ∈ D.U
      · rw [if_neg (not_not.mpr ha),zero_mul,add_zero]
        refine (mono ?_).trans (D.row a ha)
        rintro b ⟨hb,ho,hc⟩
        exact ⟨ha,hb,ho,D.preserves ha hb ho hc⟩
      · simp [ha,bad]
    _ = _ := by
      rw [sum_add_distrib,← sum_mul, sum_const, card_univ,smul_eq_mul,
        (add_mul), mul_comm (Fintype.card S)]
      unfold bad
      rw [card_filter]
      congr 2
      apply sum_congr rfl
      intro i _
      by_cases he : i ∈ D.U <;> simp [he]

set_option maxRecDepth 100000 in
theorem recover (A : S → Perm S) {s : ℕ} (hs : 0 < s)
    (hsmall : 400*s < Fintype.card S)
    (htest : (∑ a, ∑ b, bad (test A a b)) ≤ s^3) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Fintype K) (φ : S → K) (U : Finset S),
      Set.InjOn φ (↑U : Set S) ∧ bad (fun x => x ∈ U) ≤ s ∧
      (Fintype.card S - 8*s) * Fintype.card K ≤ Fintype.card S ^ 2 ∧
      (∑ a, bad (fun b => a ∈ U ∧ b ∈ U ∧ A a b ∈ U ∧
        φ (A a b) = φ a + φ b)) ≤ 5*s*Fintype.card S := by
  have hm := few_missing A hs (few_pair_errors A hs (by omega) htest)
  let D : Data S := {
    A := A, r := 4*s, U := retained A s
    small := by omega
    miss := hm.trans (by omega)
    row := retained_row A rfl hm }
  let : Fintype D.K := Fintype.ofFinite _
  refine ⟨D.K,D.group,inferInstance,D.φ,D.U,D.injective,hm,?_,?_⟩
  · rw [show 8*s = 2*D.r by dsimp [D]; omega]
    exact D.order
  · exact D.additive_failures.trans (Nat.mul_le_mul_right _ (show
      4*s + bad (fun x => x ∈ retained A s) ≤ 5*s by omega))

end Long713.Recovery

end
end

section

open Finset Equiv
open scoped Classical
noncomputable section
namespace Long713
namespace Recovery
variable {V : Type} [Fintype V]

set_option maxRecDepth 100000 in
lemma bad_card (P : V → Prop) [DecidablePred fun x => ¬P x] :
    bad P = #{x | ¬ P x} := by
  unfold bad
  congr 1
  ext x
  simp

set_option maxRecDepth 100000 in
lemma transpose_bad (P : V → V → Prop) :
    (∑ a, bad (fun b => P b a)) = ∑ a, bad (P a) := by
  unfold bad
  simp only [card_filter]
  rw [sum_comm]

set_option maxRecDepth 100000 in
lemma choose_anchor {P : V → V → Prop} {m : ℕ} (h : (∑ a, bad (P a)) ≤ m * Fintype.card V)
    (hpos : 0 < Fintype.card V) : ∃ a, bad (P a) ≤ m := by
  by_contra! he
  have t := sum_lt_sum_of_nonempty (s := (univ : Finset V))
    (card_pos.mp (by rwa [card_univ])) (fun a _ => he a)
  rw [sum_const,card_univ, smul_eq_mul, mul_comm] at t
  exact t.not_ge h

variable {K : Type} [AddCommGroup K]

set_option maxRecDepth 100000 in
def additive (S : RevRows V) (h : V) (φ : V → K) (U : Finset V) (a b : V) : Prop :=
  a ∈ U ∧ b ∈ U ∧ S.M h (S.M a b) ∈ U ∧ φ (S.M h (S.M a b)) = φ a + φ b

set_option maxRecDepth 100000 in
def shift (S : RevRows V) (h : V) (φ : V → K) (x : V) : K :=
  φ x + φ (S.M h x)

omit [Fintype V] in
set_option maxRecDepth 100000 in
lemma shift_agreement (S : RevRows V) (h : V) (φ : V → K) (U : Finset V)
    (x y : V) (hg : S.good x y)
    (hx : additive S h φ U x (S.M x y))
    (hy : additive S h φ U y (S.M y x)) :
    shift S h φ x = shift S h φ y := by
  have a := hx.2.2.2
  have b := hy.2.2.2
  rw [S.inv] at a
  rw [S.inv,← S.swap x y hg] at b
  unfold shift
  rw [a,b]
  abel

set_option maxRecDepth 100000 in
lemma shift_constant (S : RevRows V) (h : V) (φ : V → K) (U : Finset V)
    (s : ℕ) (hpos : 0 < Fintype.card V)
    (hm : (∑ a, bad (S.good a)) ≤ s * Fintype.card V)
    (ha : (∑ a, bad (additive S h φ U a)) ≤ 5*s*Fintype.card V) :
    ∃ g, bad (fun x => shift S h φ x = g) ≤ 11*s := by
  let P := fun a b => additive S h φ U a (S.M a b)
  have hP : (∑ a, bad (P a)) ≤ 5*s*Fintype.card V := by
    simp only [P,perm]
    exact ha
  have t : (∑ a, bad (fun b => shift S h φ b = shift S h φ a)) ≤
      11*s*Fintype.card V := by
    calc
      _ ≤ ∑ a, (bad (S.good a) + (bad (P a) + bad (fun b => P b a))) := by
        apply sum_le_sum
        intro a _
        refine (mono ?_).trans ((both (S.good a) (fun b => P a b ∧ P b a)).trans
          (Nat.add_le_add le_rfl (both (P a) (fun b => P b a))))
        rintro b ⟨hg,h₁,h₂⟩
        exact (shift_agreement S h φ U a b hg h₁ h₂).symm
      _ ≤ _ := by
        rw [sum_add_distrib,sum_add_distrib,transpose_bad P,
          show 11*s*Fintype.card V = s*Fintype.card V +
            (5*s*Fintype.card V + 5*s*Fintype.card V) by ring]
        exact Nat.add_le_add hm (Nat.add_le_add hP hP)
  obtain ⟨x,hx⟩ := choose_anchor (P := fun a b => shift S h φ b = shift S h φ a) t hpos
  exact ⟨_,hx⟩

set_option maxRecDepth 100000 in
lemma affine_failures (S : RevRows V) (h : V) (φ : V → K) (U : Finset V)
    (s : ℕ) (hm : (∑ a, bad (S.good a)) ≤ s * Fintype.card V)
    (ha : (∑ a, bad (additive S h φ U a)) ≤ 5*s*Fintype.card V)
    (hu : bad (fun x => x ∈ U) ≤ s)
    (g : K) (hg : bad (fun x => shift S h φ x = g) ≤ 11*s) :
    (∑ a, bad (fun b => S.good a b ∧ a ∈ U ∧ b ∈ U ∧ S.M a b ∈ U ∧
      φ (S.M a b) = g - φ a - φ b)) ≤ 18*s*Fintype.card V := by
  let P := fun x => x ∈ U ∧ shift S h φ x = g
  have hp : bad P ≤ 12*s := (both _ _).trans ((Nat.add_le_add hu hg).trans (by omega))
  calc
    _ ≤ ∑ a, (bad (S.good a) + (bad (additive S h φ U a) + 12*s)) := by
      apply sum_le_sum
      intro a _
      have ht : bad (fun b => P (S.M a b)) ≤ 12*s := (perm _ _).le.trans hp
      refine (mono ?_).trans ((both (S.good a) (fun b =>
        additive S h φ U a b ∧ P (S.M a b))).trans
          (Nat.add_le_add le_rfl ((both _ _).trans (Nat.add_le_add le_rfl ht))))
      rintro b ⟨hgood,⟨h₁,h₂,_,he⟩,ho,ht'⟩
      refine ⟨hgood,h₁,h₂,ho,?_⟩
      unfold shift at ht'
      rw [← ht',he]
      abel
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_const, card_univ, smul_eq_mul,
        show 18*s*Fintype.card V = s*Fintype.card V +
          (5*s*Fintype.card V + Fintype.card V * (12*s)) by ring]
      exact Nat.add_le_add hm (Nat.add_le_add ha le_rfl)

end Recovery

open Recovery

set_option maxRecDepth 100000 in
theorem recoverSteiner {V : Type} (S : RevRows V) [Fintype V] (h : V) (s : ℕ)
    (hs : 0 < s) (hsmall : 400*s < Fintype.card V)
    (ht : (∑ a, ∑ b, #{x | ¬ revAssoc S h a b x}) ≤ s^3)
    (hm : (∑ a, #{b | ¬ S.good a b}) ≤ s*Fintype.card V) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Fintype K) (φ : V → K) (U : Finset V) (g : K),
      Set.InjOn φ (↑U : Set V) ∧ #{x | x ∉ U} ≤ s ∧
      (Fintype.card V - 8*s)*Fintype.card K ≤ Fintype.card V ^ 2 ∧
      (∑ a, #{b | ¬ (S.good a b ∧ a ∈ U ∧ b ∈ U ∧ S.M a b ∈ U ∧
        φ (S.M a b) = g - φ a - φ b)}) ≤ 18*s*Fintype.card V := by
  let A := fun a => S.M h * S.M a
  have test_ok : (∑ a, ∑ b, bad (test A a b)) ≤ s^3 := by
    refine le_trans ?_ ht
    apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro b _
    refine (mono (P := revAssoc S h a b) ?_).trans (bad_card _).le
    intro x hx
    exact ⟨(revTwist_symm S h a b hx.1).2,hx.2.2.2.2⟩
  obtain ⟨K,grp,fint,φ,U,hi,hu,ho,ha⟩ := recover A hs hsmall test_ok
  have hm' : (∑ a, bad (S.good a)) ≤ s*Fintype.card V := hm
  obtain ⟨g,hg⟩ := shift_constant S h φ U s (by omega) hm' ha
  have hu' : #{x | x ∉ U} ≤ s := (bad_card (fun x => x ∈ U)).ge.trans hu
  refine ⟨K,grp,fint,φ,U,g,hi,hu',ho,?_⟩
  refine le_trans ?_ (affine_failures S h φ U s hm' ha hu g hg)
  apply sum_le_sum
  intro a _
  exact (bad_card (fun b => S.good a b ∧ a ∈ U ∧ b ∈ U ∧ S.M a b ∈ U ∧
    φ (S.M a b) = g - φ a - φ b)).ge

set_option maxRecDepth 100000 in
theorem recoverSteiner_of_expectation {V W : Type} (S : RevRows V) [Fintype V]
    [Nonempty V] [Fintype W] [Nonempty W] (T : W → Perm V) (s : ℕ)
    (hs : 0 < s) (hsmall : 400*s < Fintype.card V)
    (herror : 5 * revConcentration S T + 11 * revMissing S ≤
      ((s : ℝ) / Fintype.card V)^3) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Fintype K) (φ : V → K) (U : Finset V) (g : K),
      Set.InjOn φ (↑U : Set V) ∧ #{x | x ∉ U} ≤ s ∧
      (Fintype.card V - 8*s)*Fintype.card K ≤ Fintype.card V ^ 2 ∧
      (∑ a, #{b | ¬ (S.good a b ∧ a ∈ U ∧ b ∈ U ∧ S.M a b ∈ U ∧
        φ (S.M a b) = g - φ a - φ b)}) ≤ 18*s*Fintype.card V := by
  obtain ⟨h,ht,hm⟩ := rev_recovery_input S T s hs hsmall herror
  exact recoverSteiner S h s hs hsmall ht hm

end Long713

end
end

section

namespace Long713
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] [dv : DecidableEq V] (G : SimpleGraph V)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem certificate_of_concentration {W : Type} [Fintype W] [Nonempty W]
    (T : W → Equiv.Perm V)
    (hn : 10^23 ≤ Fintype.card V)
    (he : 10^20 * excessMass G ≤ Fintype.card V ^ 2)
    (hd : (3 * 10^20 - 1) * Fintype.card V ^ 3 ≤ 10^20 * (∑ v, G.degree v)^2)
    (ht : 10^75 * (revConcentration (steinerRows G) T + revMissing (steinerRows G)) ≤ 1) :
    GroupCertificate (Fintype.card V) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let s := Fintype.card V / 10^23
  have hs : 0 < s := by unfold s; omega
  have hs' : 10^23 * s ≤ Fintype.card V := Nat.mul_div_le _ _
  obtain ⟨A,grp,fin,φ,U,g,hi,hU,hA,hbad⟩ :=
    recoverSteiner_of_expectation (steinerRows G) T s hs (by omega) (recovery_input_budget hn ht)
  have hdv : (fun a b : V => Classical.propDecidable (a = b)) = dv := Subsingleton.elim _ _
  rw [hdv] at hU hbad
  refine label_model_certificate G U φ g s hs hs' hi hU hA ?_ he ?_
  · refine le_trans ?_ hbad
    apply sum_le_sum
    intro x _
    apply card_le_card
    intro y hy
    obtain ⟨hy',hf⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hy',?_⟩
    rintro ⟨h,hx,hy,hz,hl⟩
    exact hf ⟨hx,hy,_,hz,(steinerRows_good G).mp h,hl⟩
  · exact fun ha hu => label_variance G U φ hi ha hu he hd

set_option maxRecDepth 100000 in
lemma error_budget {n e m t : ℕ} (hn : 0 < n) (hsmall : 10^90 * m ≤ n^2)
    (hex : n*t + (2*e)^2 ≤ n*(3*n^2 + 2*m))
    (hd : (3*10^90-1)*n^3 ≤ 10^90 * (2*e)^2) :
    10^90 * t ≤ 3*n^2 := by
  have h := Nat.mul_le_mul_left (10^90) hex
  have hb := Nat.mul_le_mul_left n hsmall
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add, mul_add, mul_add, mul_left_comm n 3, mul_left_comm n 2,
    ← pow_succ', mul_left_comm _ 3, mul_left_comm _ 2, mul_left_comm _ n m] at h
  rw [← pow_succ'] at hb
  rw [mul_left_comm n 3, mul_left_comm n (10^90), ← pow_succ']
  norm_num only [Nat.reduceAdd] at h hb ⊢
  omega

set_option maxRecDepth 100000 in
theorem graph_certificate {W : Type} [Fintype W] [Nonempty W]
    (m : ℕ) (hm : 3 < m)
    (T : W → Equiv.Perm V)
    (hn : 10^90 ≤ Fintype.card V)
    (hd : (3 * 10^90 - 1) * Fintype.card V ^ 3 ≤ 10^90 * (∑ v, G.degree v)^2)
    (hpressure : 10^90 * (2 * G.edgeFinset.card + highMass G m + mediumMass G m) ≤
      Fintype.card V ^ 2)
    (hcross : 10^90 * lowOppositeMass G m ≤ Fintype.card V ^ 2)
    (hamb : 10^90 * (ambiguous G).card ≤ Fintype.card V ^ 2)
    (hcycle : 10^76 * revConcentration (steinerRows G) T ≤ 1) :
    GroupCertificate (Fintype.card V) := by
  have hp : 0 < Fintype.card V := by omega
  apply certificate_of_concentration G T (by omega)
  · have hh : excessMass G ≤ _ := excess_bound G m
    omega
  · omega
  · rw [G.sum_degrees_eq_twice_card_edges] at hd
    have hpair := error_budget hp hpressure (pairError_bound G m) hd
    have hx := Nat.mul_le_mul_left (Fintype.card V) hn
    rw [← sq, mul_comm] at hx
    have hmiss : 10^76 * (holes G).card ≤ Fintype.card V ^ 2 := by
      have hh := holes_bound G m hm
      omega
    have hm' : 10^76 * revMissing (steinerRows G) ≤ 1 := by
      rw [steinerRows_missing, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast hmiss
    linarith only [hm', hcycle]

end Long713

end

section

open SimpleGraph Finset
open scoped Classical
namespace Long713

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

set_option maxRecDepth 100000 in
lemma revHigh_eq (m : ℕ) : highMass G m = highPairMass G m := by
  rw [highMass, ← sum_filter, distinctPairs, filter_filter]
  rfl

set_option maxRecDepth 100000 in
lemma revCross_eq (m : ℕ) : lowOppositeMass G m = crossPairMass G m := by
  rw [lowOppositeMass, ← sum_filter, distinctPairs, filter_filter, crossPairMass]
  apply sum_congr rfl
  intro p _
  unfold oppositePairs
  simp only [filter_filter]
  rfl

set_option maxRecDepth 100000 in
lemma revLow_eq (m : ℕ) : mediumMass G m = lowSquareMass G m := by
  rw [mediumMass, ← sum_filter, distinctPairs, filter_filter]
  rfl

set_option maxRecDepth 100000 in
theorem revGraph_certificate (m : ℕ) (hm : 3 < m) (hf : H.Free G)
    (hdmax : ∀ t, 10^90 * (G.degree t + 2) ≤ Fintype.card V)
    (hn : 10^90 ≤ Fintype.card V)
    (hd : (3 * 10^90 - 1) * Fintype.card V ^ 3 ≤ 10^90 * (∑ v, G.degree v)^2)
    (hpressure : 10^90 * (2 * G.edgeFinset.card + highMass G m + mediumMass G m) ≤
      Fintype.card V ^ 2)
    (hcross : 10^90 * lowOppositeMass G m ≤ Fintype.card V ^ 2)
    (hamb : 10^90 * (ambiguous G).card ≤ Fintype.card V ^ 2) :
    GroupCertificate (Fintype.card V) := by
  have hp : 0 < Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp hp
  apply graph_certificate G m hm (revInternal (steinerRows G)) hn hd hpressure hcross hamb
  rw [G.sum_degrees_eq_twice_card_edges] at hd
  have hpair := error_budget hp hpressure (pairError_bound G m) hd
  have hx := Nat.mul_le_mul_left (Fintype.card V) hn
  rw [← sq, mul_comm] at hx
  have hmiss : 10^85 * (holes G).card ≤ Fintype.card V ^ 2 := by
    have hh := holes_bound G m hm
    omega
  have hm' : 10^85 * revMissing (steinerRows G) ≤ 1 := by
    rw [steinerRows_missing, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hmiss
  have hc : 10^90 * revCrowd V G.maxDegree ≤ 1 := by
    obtain ⟨t,ht⟩ := G.exists_maximal_degree_vertex
    rw [revCrowd, ht, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hdmax t
  have ht := revConcentration_bound G hf G.maxDegree G.degree_le_maxDegree
  linarith only [hm', hc, ht]

set_option maxRecDepth 100000 in
theorem sparse_certificate (q : ℕ) (hq : 10^110 ≤ q) (hn : Fintype.card V = q^200)
    (hdmax : ∀ v, G.degree v ≤ q^101) (hf : H.Free G)
    (hd : (3*10^90-1)*Fintype.card V^3 ≤ 10^90*(∑ v,G.degree v)^2)
    (hhigh : highPairMass G (q^24) < q^390)
    (hcross : crossPairMass G (q^24) < q^398)
    (hlow : lowSquareMass G (q^24) < q^399)
    (hamb : (ambiguous G).card < q^399) : GroupCertificate (Fintype.card V) := by
  have hq1 : 1 ≤ q := by omega
  have hpow (i j : ℕ) (h : i ≤ j) : q^i ≤ q^j := Nat.pow_le_pow_right hq1 h
  have hn' : 10^90 ≤ Fintype.card V := by
    have hh := hpow 1 200 (by decide)
    rw [pow_one] at hh
    omega
  have hm : 3 < q^24 := by
    have hh := hpow 1 24 (by decide)
    rw [pow_one] at hh
    omega
  have hdeg : ∀ t, 10^90 * (G.degree t + 2) ≤ Fintype.card V := by
    intro t
    rw [hn]
    calc
      _ ≤ (3*10^90) * q^101 := by
        have h := hdmax t
        have hh := hpow 0 101 (by decide)
        rw [pow_zero] at hh
        omega
      _ ≤ q * q^101 := Nat.mul_le_mul_right _ (by omega)
      _ = q^102 := (pow_succ' q 101).symm
      _ ≤ _ := hpow _ _ (by decide)
  have budget : (3*10^90) * q^399 ≤ Fintype.card V ^ 2 := by
    rw [hn, ← pow_mul, show 200*2 = 400 from rfl]
    calc
      _ ≤ q * q^399 := Nat.mul_le_mul_right _ (by omega)
      _ = q^400 := (pow_succ' q 399).symm
  have hedge : 2 * G.edgeFinset.card ≤ q^399 := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc
      _ ≤ ∑ _v : V, q^101 := sum_le_sum fun v _ => hdmax v
      _ = q^301 := by rw [sum_const, card_univ, smul_eq_mul, hn, ← pow_add]
      _ ≤ q^399 := hpow _ _ (by decide)
  apply revGraph_certificate G (q^24) hm hf hdeg hn' hd
  · rw [revHigh_eq, revLow_eq]
    have := hpow 390 399 (by decide)
    omega
  · rw [revCross_eq]
    have := hpow 398 399 (by decide)
    omega
  · omega

end Long713

end

section

open SimpleGraph Finset
open scoped Classical
namespace Long713

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

set_option maxRecDepth 100000 in
def ForcedSteps (q : ℕ) : Prop :=
  ∃ (I : Type) (L : StepFamily G I) (M B : ℕ),
    L.Costs M B ∧ (L.LightNext q ∨ L.BoundedCosts M B) ∧ 0 < L.S.card ∧
      14*q^200*B ≤ L.S.card ∧ 6*q^5*(q^200)^3*M*B ≤ L.S.card^2

omit [Fintype V] in
set_option maxRecDepth 100000 in
lemma bounded_forces_steps {I : Type} (L : StepFamily G I) (q : ℕ) (hq : 10^110 ≤ q)
    (ht : q^398 ≤ L.S.card) (hb : L.BoundedCosts (q^49) (q^130)) : ForcedSteps G q :=
  ⟨I,L,_,_,hb.toCosts,Or.inr hb,step_numbers_small q _ hq ht⟩

set_option maxRecDepth 100000 in
theorem forced_steps_of_no_certificate (q : ℕ) (hq : 10^110 ≤ q)
    (hn : Fintype.card V = q^200) (hmc : momentConstant ≤ q)
    (hlog : Fintype.card V < 2^q) (hf : H.Free G) (hd : ∀ v, G.degree v ≤ q^101)
    (hs : (3*10^90-1)*Fintype.card V^3 ≤ 10^90*(∑ v,G.degree v)^2)
    (hc : ¬ GroupCertificate (Fintype.card V)) : ForcedSteps G q := by
  have hp : 0 < q := by omega
  by_cases ha : q^399 ≤ (ambiguous G).card
  · obtain ⟨I,L,ht,hb⟩ := ambiguous_step_family G q hq hn hd ha
    refine bounded_forces_steps G L q hq ht ⟨⟨hb.fixLabel,?_,hb.fixSourceMark⟩,hb.fixSourceNext⟩
    exact fun x p => (hb.fixSourceLabel x p).trans (Nat.pow_le_pow_right hp (by decide))
  have he : q^390 ≤ highPairMass G (q^24) ∨ q^398 ≤ crossPairMass G (q^24) ∨
      q^399 ≤ lowSquareMass G (q^24) := by
    by_contra! hem
    exact hc (sparse_certificate G q hq hn hd hf hs hem.1 hem.2.1 hem.2.2 (lt_of_not_ge ha))
  have hn' : Fintype.card V ≤ q^201 := hn.le.trans (Nat.pow_le_pow_right hp (by decide))
  rcases polygon_altpick G q (by omega) hmc hn' hlog hd hf he with hh | hx | hq'
  · obtain ⟨m,R,P,hm,hu,hr,ht⟩ := hh
    obtain ⟨L,hl,hlc,hln⟩ := list_step_family G q m R hq hd
      (hu.trans (Nat.pow_le_pow_right hp (by decide))) hr P
    exact ⟨_,L,_,_,hlc,Or.inl hln,step_numbers_high q m R _ hq hm hu hr
      ((Nat.mul_le_mul_right _ ht).trans hl)⟩
  · obtain ⟨R,P,hr,ht⟩ := hx
    obtain ⟨L,hl,hlc,hln⟩ := list_step_family G q (q^24) R hq hd
      (Nat.pow_le_pow_right hp (by decide)) hr P
    exact ⟨_,L,_,_,hlc,Or.inl hln,step_numbers_cross q R _ hq hr
      ((Nat.mul_le_mul_right _ ht).trans hl)⟩
  · obtain ⟨I,L,ht,hb⟩ := quad_step_family G q hq hn hd hq'
    exact bounded_forces_steps G L q hq ht hb

set_option maxRecDepth 100000 in
theorem test_steps (h : Statement) :
    ∃ (q : ℕ) (G : SimpleGraph (Fin (q^200))) (I : Type) (L : StepFamily G I) (M B : ℕ),
      10^110 ≤ q ∧ Fintype.card (Fin (q^200)) = q^200 ∧ H.Free G ∧
      L.Costs M B ∧ (L.LightNext q ∨ L.BoundedCosts M B) ∧ 0 < L.S.card ∧
      14*q^200*B ≤ L.S.card ∧ 6*q^5*(q^200)^3*M*B ≤ L.S.card^2 := by
  obtain ⟨q,G,hq,hmc,hlog,hf,hd,hs,hc⟩ := test_order h
  have hstep := forced_steps_of_no_certificate G q hq (Fintype.card_fin _) hmc
    (by rwa [Fintype.card_fin]) hf hd (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  obtain ⟨I,L,M,B,rest⟩ := hstep
  exact ⟨q,G,I,L,M,B,hq,Fintype.card_fin _,hf,rest⟩

end Long713

end

section

namespace Long713
open Finset
open scoped Classical

variable {ι σ C D : Type*} [DecidableEq ι]
variable [Fintype σ] [Fintype C] [Fintype D]

set_option maxRecDepth 100000 in
structure ArcCore (src dst : σ → ι) (edgeMark : C → σ → Prop)
    (stateMark : D → ι → Prop) (k q : ℝ) : Prop where
  reverse : ∃ rev : σ ≃ σ, (∀ s, src (rev s) = dst s) ∧
    (∀ s, dst (rev s) = src s) ∧ (∀ c s, edgeMark c (rev s) ↔ edgeMark c s)
  adjacent : ∀ c s, stateMark c (src s) → ¬ stateMark c (dst s)
  k0 : 0 ≤ k
  q0 : 0 ≤ q
  degree : ∀ i, 0 < (univ.filter fun s => src s = i).card
  edgeRow : ∀ c i, ((univ.filter fun s => src s = i ∧ edgeMark c s).card : ℝ) ≤
    q * (univ.filter fun s => src s = i).card
  stateRow : ∀ c i, ((univ.filter fun s => src s = i ∧ stateMark c (dst s)).card : ℝ) ≤
    q * (univ.filter fun s => src s = i).card
  edgeTotal : ∀ s, ((univ.filter fun c => edgeMark c s).card : ℝ) ≤ k
  stateTotal : ∀ i, ((univ.filter fun c => stateMark c i).card : ℝ) ≤ k

end Long713

end

section

namespace Long713
open Finset
open scoped Classical

variable {ι σ C : Type*}

set_option maxRecDepth 100000 in
private def respectsRole (χ : C → Bool) (E V : Finset C) : Prop :=
  (∀ c ∈ E, χ c = true) ∧ ∀ c ∈ V, χ c = false

set_option maxRecDepth 100000 in
private lemma role_fraction [Fintype C] [DecidableEq C] (E V : Finset C)
    (apart : Disjoint E V) (bound : (E ∪ V).card ≤ 12) :
    Fintype.card (C → Bool) ≤ 4096 * (univ.filter fun χ => respectsRole χ E V).card := by
  let P := univ.filter fun χ => respectsRole χ E V
  let M := E ∪ V
  let paint (χ : C → Bool) (c : C) := if c ∈ M then decide (c ∈ E) else χ c
  have hp (χ : C → Bool) : paint χ ∈ P := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, ?_⟩
    · intro c hc
      have hm : c ∈ M := mem_union_left _ hc
      simp [paint,hm,hc]
    · intro c hc
      have hm : c ∈ M := mem_union_right _ hc
      have hn : c ∉ E := fun h => disjoint_left.mp apart h hc
      simp [paint,hm,hn]
  let f : (C → Bool) → P × (M → Bool) := fun χ =>
    (⟨paint χ, hp χ⟩, fun c => χ c.val)
  have hi : Function.Injective f := by
    intro χ ψ h
    funext c
    by_cases hc : c ∈ M
    · exact congrFun (congrArg Prod.snd h) (⟨c,hc⟩ : M)
    · have he : paint χ = paint ψ := congrArg (fun p => p.1.val) h
      simpa only [paint,if_neg hc] using congrFun he c
  have h := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun (α := ↥M),
    Fintype.card_coe, Fintype.card_bool, mul_comm] at h
  apply h.trans
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) bound)

set_option maxRecDepth 100000 in
private lemma choose_roles [Fintype C] [DecidableEq C] (S : Finset σ)
    (E V : σ → Finset C) (apart : ∀ s ∈ S, Disjoint (E s) (V s))
    (bound : ∀ s ∈ S, (E s ∪ V s).card ≤ 12) :
    ∃ χ : C → Bool, S.card ≤ 4096 * (S.filter fun s => respectsRole χ (E s) (V s)).card := by
  let R := fun (s : σ) (χ : C → Bool) => respectsRole χ (E s) (V s)
  obtain ⟨χ,_,hχ⟩ := univ.exists_max_image (fun ψ => (S.bipartiteBelow R ψ).card)
    univ_nonempty
  refine ⟨χ, ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := C → Bool))
  calc
    _ = ∑ _s ∈ S, Fintype.card (C → Bool) := by simp
    _ ≤ ∑ s ∈ S, 4096 * (univ.bipartiteAbove R s).card :=
      sum_le_sum fun s hs => role_fraction (E s) (V s) (apart s hs) (bound s hs)
    _ = 4096 * ∑ ψ, (S.bipartiteBelow R ψ).card := by
      rw [← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R]
    _ ≤ 4096 * ∑ _ψ : C → Bool, (S.bipartiteBelow R χ).card :=
      Nat.mul_le_mul_left _ (sum_le_sum hχ)
    _ = _ := by
      rw [sum_const, smul_eq_mul, card_univ, mul_left_comm, mul_comm (Fintype.card _)]
      rfl

set_option maxRecDepth 100000 in
structure CoreInput [DecidableEq C] (S : Finset σ) (src dst : σ → ι) (rev : σ → σ)
    (edge : σ → Finset C) (state : ι → Finset C) : Prop where
  nonempty : S.Nonempty
  flip : ∀ s ∈ S, rev s ∈ S
  invol : ∀ s ∈ S, rev (rev s) = s
  left : ∀ s ∈ S, src (rev s) = dst s
  right : ∀ s ∈ S, dst (rev s) = src s
  marks : ∀ s ∈ S, edge (rev s) = edge s
  adjacent : ∀ s ∈ S, Disjoint (state (src s)) (state (dst s))
  apart : ∀ s ∈ S, Disjoint (edge s) (state (src s) ∪ state (dst s))
  bound : ∀ s ∈ S, (edge s ∪ (state (src s) ∪ state (dst s))).card ≤ 12

variable [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 100000 in
structure PrunedCore (S : Finset σ) (src dst : σ → ι) (rev : σ → σ)
    (edge : σ → Finset C) (state : ι → Finset C) where
  X : Finset ι
  T : Finset σ
  χ : C → Bool
  nonempty : X.Nonempty
  sub : T ⊆ S
  left : ∀ s ∈ T, src s ∈ X
  right : ∀ s ∈ T, dst s ∈ X
  flip : ∀ s ∈ T, rev s ∈ T
  edgeMark : ∀ s ∈ T, ∀ c ∈ edge s, χ c = true
  stateMark : ∀ i ∈ X, ∀ c ∈ state i, χ c = false
  degree : ∀ i ∈ X, (S.filter fun s => src s = i).card * Fintype.card ι + S.card ≤
    32768 * Fintype.card ι * (T.filter fun s => src s = i).card

set_option maxRecDepth 100000 in
private def coreSpan (B : Finset σ) (src dst : σ → ι) (X : Finset ι) : Finset σ :=
  B.filter fun s => src s ∈ X ∧ dst s ∈ X

omit [Fintype ι] in
set_option maxRecDepth 100000 in
private lemma coreSpan_drop (B : Finset σ) (src dst : σ → ι) (rev : σ → σ)
    (flip : ∀ s ∈ B, rev s ∈ B) (invol : ∀ s ∈ B, rev (rev s) = s)
    (left : ∀ s ∈ B, src (rev s) = dst s) (right : ∀ s ∈ B, dst (rev s) = src s)
    (X : Finset ι) (i : ι) :
    (coreSpan B src dst X).card ≤ (coreSpan B src dst (X.erase i)).card +
      2 * ((coreSpan B src dst X).filter fun s => src s = i).card := by
  let T := coreSpan B src dst X
  let T' := coreSpan B src dst (X.erase i)
  let L := T.filter fun s => src s = i
  let R := T.filter fun s => dst s = i
  have hR : R.card ≤ L.card := by
    apply card_le_card_of_injOn rev
    · intro s hs
      obtain ⟨ht, he⟩ := mem_filter.mp hs
      obtain ⟨hb, hx, hy⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨flip s hb,
        (left s hb).symm ▸ hy, (right s hb).symm ▸ hx⟩, (left s hb).trans he⟩
    · intro s hs t ht h
      have hs' := invol s (mem_filter.mp (mem_filter.mp hs).1).1
      have ht' := invol t (mem_filter.mp (mem_filter.mp ht).1).1
      exact hs'.symm.trans ((congrArg rev h).trans ht')
  have cover : T ⊆ T' ∪ (L ∪ R) := by
    intro s hs
    by_cases hl : src s = i
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hs,hl⟩))
    by_cases hr : dst s = i
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hs,hr⟩))
    obtain ⟨hb,hx,hy⟩ := mem_filter.mp hs
    exact mem_union_left _ (mem_filter.mpr
      ⟨hb,mem_erase.mpr ⟨hl,hx⟩,mem_erase.mpr ⟨hr,hy⟩⟩)
  have h := (card_le_card cover).trans (card_union_le T' (L ∪ R))
  have := card_union_le L R
  change T.card ≤ T'.card + 2 * L.card
  omega

set_option maxRecDepth 100000 in
private lemma core_prune (S B : Finset σ) (src dst : σ → ι) (rev : σ → σ)
    (hne : S.Nonempty) (many : S.card ≤ 4096 * B.card)
    (flip : ∀ s ∈ B, rev s ∈ B) (invol : ∀ s ∈ B, rev (rev s) = s)
    (left : ∀ s ∈ B, src (rev s) = dst s) (right : ∀ s ∈ B, dst (rev s) = src s) :
    ∃ X : Finset ι, X.Nonempty ∧ ∀ i ∈ X,
      (S.filter fun s => src s = i).card * Fintype.card ι + S.card ≤
      32768 * Fintype.card ι * ((coreSpan B src dst X).filter fun s => src s = i).card := by
  let N := Fintype.card ι
  let w := 16384 * N
  let d := fun i => (S.filter fun s => src s = i).card
  let cost := fun i => d i * N + S.card
  let score := fun X => w * (coreSpan B src dst X).card - ∑ i ∈ X, cost i
  have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨src hne.choose⟩
  have hs : (∑ i, d i) = S.card := by
    exact (card_eq_sum_card_fiberwise (f := src) (t := univ)
      (fun s _ => mem_univ (src s))).symm
  have hc : (∑ i, cost i) = 2 * (N * S.card) := by
    simp only [cost, sum_add_distrib, ← sum_mul, sum_const, hs, card_univ, smul_eq_mul]
    unfold N
    ring
  have hp : 0 < score univ := by
    have he : coreSpan B src dst univ = B := by simp [coreSpan]
    unfold score
    rw [he,hc]
    have h : 4 * (N * S.card) ≤ w * B.card := by
      calc
        _ ≤ 4 * (N * (4096 * B.card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ many)
        _ = _ := by unfold w; ring
    have := Nat.mul_pos hN (card_pos.mpr hne)
    omega
  obtain ⟨X,_,maximal⟩ := (univ : Finset (Finset ι)).exists_max_image score univ_nonempty
  have hX := hp.trans_le (maximal univ (mem_univ _))
  refine ⟨X,?_,?_⟩
  · by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hX
    simp [score,coreSpan] at hX
  intro i hi
  have hdrop := Nat.mul_le_mul_left w (coreSpan_drop B src dst rev flip invol left right X i)
  rw [mul_add, ← mul_assoc w 2, show w * 2 = 32768 * Fintype.card ι by unfold w N; ring] at hdrop
  have maximal' := maximal (X.erase i) (mem_univ _)
  have he := sum_erase_add X cost hi
  unfold score at maximal' hX
  change cost i ≤ _
  omega

variable [Fintype C] [DecidableEq C]
variable {S : Finset σ} {src dst : σ → ι} {rev : σ → σ}
variable {edge : σ → Finset C} {state : ι → Finset C}

set_option maxRecDepth 100000 in
theorem CoreInput.prune (h : CoreInput S src dst rev edge state) :
    Nonempty (PrunedCore S src dst rev edge state) := by
  let ends := fun s => state (src s) ∪ state (dst s)
  obtain ⟨χ, many⟩ := choose_roles S edge ends h.apart h.bound
  let B := S.filter fun s => respectsRole χ (edge s) (ends s)
  have sub : B ⊆ S := filter_subset _ _
  have flip (s) (hs : s ∈ B) : rev s ∈ B := by
    have hS := sub hs
    refine mem_filter.mpr ⟨h.flip s hS, ?_⟩
    rw [h.marks s hS,show ends (rev s) = ends s by
      unfold ends; rw [h.left s hS,h.right s hS,union_comm]]
    exact (mem_filter.mp hs).2
  obtain ⟨X,hX,hdeg⟩ := core_prune S B src dst rev h.nonempty many flip
    (fun s hs => h.invol s (sub hs)) (fun s hs => h.left s (sub hs))
    (fun s hs => h.right s (sub hs))
  let T := coreSpan B src dst X
  refine ⟨⟨X,T,χ,hX,(filter_subset _ B).trans sub,
    fun _ hs => (mem_filter.mp hs).2.1, fun _ hs => (mem_filter.mp hs).2.2,
    ?_,?_,?_,hdeg⟩⟩
  · intro s hs
    obtain ⟨hb,hx,hy⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨flip s hb, (h.left s (sub hb)).symm ▸ hy,
      (h.right s (sub hb)).symm ▸ hx⟩
  · intro s hs
    exact (mem_filter.mp (mem_filter.mp hs).1).2.1
  · intro i hi c hc
    have hpos : 0 < (T.filter fun s => src s = i).card := by
      by_contra! hn
      have hh := hdeg i hi
      rw [show ((coreSpan B src dst X).filter fun s => src s = i).card = 0 by
        change (T.filter fun s => src s = i).card = 0; omega, mul_zero] at hh
      have := card_pos.mpr h.nonempty
      omega
    obtain ⟨s,hs⟩ := card_pos.mp hpos
    obtain ⟨ht,rfl⟩ := mem_filter.mp hs
    exact (mem_filter.mp (mem_filter.mp ht).1).2.2 c (mem_union_left _ hc)

set_option maxRecDepth 100000 in
def PrunedCore.source (P : PrunedCore S src dst rev edge state) (s : P.T) : P.X :=
  ⟨src s.val, P.left s.val s.property⟩

set_option maxRecDepth 100000 in
def PrunedCore.target (P : PrunedCore S src dst rev edge state) (s : P.T) : P.X :=
  ⟨dst s.val, P.right s.val s.property⟩

set_option maxRecDepth 100000 in
def PrunedCore.reverse (P : PrunedCore S src dst rev edge state)
    (h : CoreInput S src dst rev edge state) : P.T ≃ P.T where
  toFun s := ⟨rev s.val, P.flip s.val s.property⟩
  invFun s := ⟨rev s.val, P.flip s.val s.property⟩
  left_inv s := Subtype.ext (h.invol _ (P.sub s.property))
  right_inv s := Subtype.ext (h.invol _ (P.sub s.property))

set_option maxRecDepth 100000 in
private lemma core_filter_card (T : Finset σ) (p : σ → Prop) (q : T → Prop)
    [DecidablePred p] [DecidablePred q] (eq : ∀ s : T, q s ↔ p s.val) :
    (univ.filter q).card = (T.filter p).card := by
  have e : univ.filter q = (univ.filter fun s : T => p s.val) := by
    ext s
    simp only [mem_filter,eq]
  rw [e, univ_eq_attach, filter_attach, card_map, card_attach]

omit [Fintype C] [DecidableEq C] in
set_option maxRecDepth 100000 in
lemma PrunedCore.row_card (P : PrunedCore S src dst rev edge state) (i : P.X) :
    (univ.filter fun s => P.source s = i).card = (P.T.filter fun s => src s = i.val).card :=
  core_filter_card _ _ _ (fun _ => Subtype.ext_iff)

omit [Fintype C] in
set_option maxRecDepth 100000 in
lemma PrunedCore.positive (P : PrunedCore S src dst rev edge state)
    (h : CoreInput S src dst rev edge state) (i : P.X) :
    0 < (univ.filter fun s => P.source s = i).card := by
  rw [P.row_card]
  by_contra! hzero
  have hdeg := P.degree i.val i.property
  rw [show (P.T.filter fun s => src s = i.val).card = 0 by omega,mul_zero] at hdeg
  have := card_pos.mpr h.nonempty
  omega

omit [Fintype C] [DecidableEq C] in

set_option maxRecDepth 100000 in
lemma PrunedCore.row_bound (P : PrunedCore S src dst rev edge state)
    (L : ℕ) (hL : 0 < L) (i : P.X) (p : σ → Prop) (q : P.T → Prop)
    [DecidablePred p] (eq : ∀ s : P.T, q s ↔ p s.val)
    (bound : L * (S.filter fun s => src s = i.val ∧ p s).card * Fintype.card ι ≤
      (S.filter fun s => src s = i.val).card * Fintype.card ι + S.card) :
    ((univ.filter fun s => P.source s = i ∧ q s).card : ℝ) ≤
      (32768 / (L : ℝ)) * (univ.filter fun s => P.source s = i).card := by
  have e : (univ.filter fun s => P.source s = i ∧ q s).card =
      (P.T.filter fun s => src s = i.val ∧ p s).card :=
    core_filter_card _ _ _ (fun s => and_congr (Subtype.ext_iff) (eq s))
  have npos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i.val⟩
  have hs := card_le_card (filter_subset_filter (fun s => src s = i.val ∧ p s) P.sub)
  have hn : L * (P.T.filter fun s => src s = i.val ∧ p s).card ≤
      32768 * (P.T.filter fun s => src s = i.val).card := by
    apply Nat.le_of_mul_le_mul_right _ npos
    rw [mul_right_comm 32768]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left L hs)).trans
      (bound.trans (P.degree _ i.property))
  rw [e,P.row_card,div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast hL),
    mul_comm _ (L : ℝ)]
  exact_mod_cast hn

set_option maxRecDepth 100000 in
private lemma core_mark_count (p : C → Prop) (B : Finset C)
    (eq : ∀ c, p c ↔ c ∈ B) (bound : B.card ≤ 12) :
    ((univ.filter p).card : ℝ) ≤ 12 := by
  have e : univ.filter p = B := by ext c; simp [eq]
  rw [e]
  exact_mod_cast bound

set_option maxRecDepth 100000 in
theorem PrunedCore.toArcCore (P : PrunedCore S src dst rev edge state)
    (h : CoreInput S src dst rev edge state) (L : ℕ) (hL : 0 < L)
    (he : ∀ c i, L * (S.filter fun s => src s = i ∧ c ∈ edge s).card * Fintype.card ι ≤
      (S.filter fun s => src s = i).card * Fintype.card ι + S.card)
    (hv : ∀ c i, L * (S.filter fun s => src s = i ∧ c ∈ state (dst s)).card * Fintype.card ι ≤
      (S.filter fun s => src s = i).card * Fintype.card ι + S.card) :
    ArcCore P.source P.target (fun c s => c ∈ edge s.val) (fun c i => c ∈ state i.val)
      12 (32768 / (L : ℝ)) := by
  refine ⟨⟨P.reverse h, ?_, ?_, ?_⟩, ?_, by norm_num, by positivity,
    P.positive h, ?_, ?_, ?_, ?_⟩
  · exact fun s => Subtype.ext (h.left _ (P.sub s.property))
  · exact fun s => Subtype.ext (h.right _ (P.sub s.property))
  · intro c s
    change c ∈ edge (rev s.val) ↔ c ∈ edge s.val
    rw [h.marks _ (P.sub s.property)]
  · intro c s
    exact fun hc hd => disjoint_left.mp (h.adjacent _ (P.sub s.property)) hc hd
  · intro c i
    exact P.row_bound L hL i (fun s => c ∈ edge s) (fun s => c ∈ edge s.val)
      (fun _ => Iff.rfl) (he c i.val)
  · intro c i
    exact P.row_bound L hL i (fun s => c ∈ state (dst s))
      (fun s => c ∈ state (P.target s).val) (fun _ => Iff.rfl) (hv c i.val)
  · intro s
    have hu := h.bound _ (P.sub s.property)
    have hb : (edge s.val).card ≤ 12 := (card_le_card subset_union_left).trans hu
    exact core_mark_count (fun c => c ∈ edge s.val) _ (fun _ => Iff.rfl) hb
  · intro i
    obtain ⟨s,hs⟩ := card_pos.mp (P.positive h i)
    have heq : src s.val = i.val := congrArg Subtype.val (mem_filter.mp hs).2
    have hu := h.bound _ (P.sub s.property)
    rw [heq] at hu
    have hb : (state i.val).card ≤ 12 := (card_le_card
      (subset_union_left.trans subset_union_right)).trans hu
    exact core_mark_count (fun c => c ∈ state i.val) _ (fun _ => Iff.rfl) hb

end Long713

end
