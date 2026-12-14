import Mathlib
import Conjectures.Erdos.P52.Part013
import Conjectures.Erdos.P52.Part014

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

namespace Test
variable {P Q R : σ → Prop}

set_option maxHeartbeats 4000000 in
lemma map (h : Test w S k P) (f : Prop → Prop) : Test w S (k+1) (fun x => f (P x)) :=
  (h.bit.map (fun t => decide (f (t = true)))).test.congr (by simp)
set_option maxHeartbeats 4000000 in
lemma map₂ (h : Test w S k P) (g : Test w S l Q) (f : Prop → Prop → Prop) :
    Test w S (k+l+1) (fun x => f (P x) (Q x)) :=
  (h.bit.map₂ g.bit (fun t u => decide (f (t = true) (u = true)))).test.congr (by simp)
set_option maxHeartbeats 4000000 in
lemma not (h : Test w S k P) : Test w S (k+1) (fun x => ¬P x) := h.map Not
set_option maxHeartbeats 4000000 in
lemma and (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun x => P x ∧ Q x) := h.map₂ g (fun a b => a ∧ b)
set_option maxHeartbeats 4000000 in
lemma or (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun x => P x ∨ Q x) := h.map₂ g (fun a b => a ∨ b)
set_option maxHeartbeats 4000000 in
lemma imp (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun x => P x → Q x) := h.map₂ g (fun a b => a → b)
set_option maxHeartbeats 4000000 in
lemma iff (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun x => P x ↔ Q x) := h.map₂ g (fun a b => a ↔ b)

set_option maxHeartbeats 4000000 in
lemma ite [DecidablePred P] (h : Test w S k P) (g : Test w S l Q) (r : Test w S m R) :
    Test w S (k+l+m+1) (fun s => if P s then Q s else R s) := by
  refine (Bit.ite h g.bit r.bit).test.congr ?_
  intro s
  split <;> simp

set_option maxHeartbeats 4000000 in
lemma ball (t : Finset I) {f : I → σ → Prop} (h : ∀ i ∈ t, Test w S k (f i)) :
    Test w S (t.card*(k+1)) (fun s => ∀ i ∈ t, f i s) := by
  induction t using Finset.induction_on with
  | empty => simpa using (Test.const True : Test w S 0 _)
  | @insert i t hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
    have a := h i (Finset.mem_insert_self ..)
    have b := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa using (a.and b).mono (show k+t.card*(k+1)+1 ≤ t.card*(k+1)+(k+1) by omega)
set_option maxHeartbeats 4000000 in
lemma all [Finite I] {f : I → σ → Prop} (h : ∀ i, Test w S k (f i)) :
    Test w S (Nat.card I*(k+1)) (fun s => ∀ i, f i s) := by
  let _ := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using ball Finset.univ (fun i _ => h i)

set_option maxHeartbeats 4000000 in
lemma bex (t : Finset I) {f : I → σ → Prop} (h : ∀ i ∈ t, Test w S k (f i)) :
    Test w S (t.card*(k+1)) (fun s => ∃ i ∈ t, f i s) := by
  induction t using Finset.induction_on with
  | empty => simpa using (Test.const False : Test w S 0 _)
  | @insert i t hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
    have a := h i (Finset.mem_insert_self ..)
    have b := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa using (a.or b).mono (show k+t.card*(k+1)+1 ≤ t.card*(k+1)+(k+1) by omega)
set_option maxHeartbeats 4000000 in
lemma ex [Finite I] {f : I → σ → Prop} (h : ∀ i, Test w S k (f i)) :
    Test w S (Nat.card I*(k+1)) (fun s => ∃ i, f i s) := by
  let _ := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using bex Finset.univ (fun i _ => h i)

end Test

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}
variable {x y : σ → ℤ} {n : ℕ}

namespace Digits
set_option maxHeartbeats 4000000 in
lemma add (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (b : ∀ s, (x s + y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+2)) (fun s => x s + y s) := by
  refine of_low (((h.low (n+2)).add (g.low (n+2))).mono ?_) b
  exact le_of_eq (by ring)
set_option maxHeartbeats 4000000 in
lemma sub (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (b : ∀ s, (x s - y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3)) (fun s => x s - y s) := by
  refine of_low (((h.low (n+2)).sub (g.low (n+2))).mono ?_) b
  exact le_of_eq (by ring)
set_option maxHeartbeats 4000000 in
lemma mul (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (b : ∀ s, (x s * y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3*(n+2))) (fun s => x s * y s) := by
  refine of_low (((h.low (n+2)).mul (g.low (n+2))).mono ?_) b
  exact le_of_eq (by ring)
set_option maxHeartbeats 4000000 in
lemma lt (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (p : ∀ s, (x s).natAbs ≤ 2^n) (q : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  have b (s) : (x s - y s).natAbs ≤ 2^(n+1) := by
    rw [pow_succ,mul_two]
    exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (p s) (q s))
  exact ((h.sub g _ b).sign_test _ b).congr fun _ => sub_neg
set_option maxHeartbeats 4000000 in
lemma le (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (p : ∀ s, (x s).natAbs ≤ 2^n) (q : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  rw [add_comm k l]
  exact (g.lt h n q p).not.congr fun _ => not_lt
end Digits

def NDigits (w : ℕ) (S : Signals σ) (k : ℕ) (z : σ → ℕ) :=
  Digits w S k (fun s => (z s : ℤ))

namespace NDigits
variable {a b : σ → ℕ}

set_option maxHeartbeats 4000000 in
lemma cast (h : NDigits w S k a) : Digits w S k (fun s => (a s : ℤ)) := h
set_option maxHeartbeats 4000000 in
lemma mono (h : NDigits w S k a) (e : k ≤ l) : NDigits w S l a := h.cast.mono e
set_option maxHeartbeats 4000000 in
lemma const (a : ℕ) : NDigits w S k (fun _ => a) := Digits.const a
set_option maxHeartbeats 4000000 in
lemma testBit (h : NDigits w S k a) (i : ℕ) : Bit w S k (fun s => (a s).testBit i) := h.cast i
set_option maxHeartbeats 4000000 in
lemma add (h : NDigits w S k a) (g : NDigits w S l b) (n : ℕ)
    (r : ∀ s, a s + b s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+2)) (fun s => a s + b s) := by
  simp only [NDigits,Nat.cast_add]
  exact h.cast.add g.cast n (by intro s; rw [← Nat.cast_add,Int.natAbs_natCast]; exact r s)
set_option maxHeartbeats 4000000 in
lemma mul (h : NDigits w S k a) (g : NDigits w S l b) (n : ℕ)
    (r : ∀ s, a s * b s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+3*(n+2))) (fun s => a s * b s) := by
  simp only [NDigits,Nat.cast_mul]
  exact h.cast.mul g.cast n (by intro s; rw [← Nat.cast_mul,Int.natAbs_natCast]; exact r s)
set_option maxHeartbeats 4000000 in
lemma lt (h : NDigits w S k a) (g : NDigits w S l b) (n : ℕ)
    (p : ∀ s, a s ≤ 2^n) (q : ∀ s, b s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => a s < b s) := by
  simpa using h.cast.lt g.cast n (fun s => by simpa using p s) (fun s => by simpa using q s)
set_option maxHeartbeats 4000000 in
lemma le (h : NDigits w S k a) (g : NDigits w S l b) (n : ℕ)
    (p : ∀ s, a s ≤ 2^n) (q : ∀ s, b s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => a s ≤ b s) := by
  simpa using h.cast.le g.cast n (fun s => by simpa using p s) (fun s => by simpa using q s)
end NDigits

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

structure Codec (α : Type) where
  idx : Type
  [finite : Finite idx]
  val : α → idx → Bool
  inj : Function.Injective val
instance instP52Codecfinite : (fun {α : Sort _} (_ : α) => α) (@Codec.finite) := @Codec.finite

namespace Codec
variable (c : Codec α)

def len := Nat.card c.idx
def ofFn (x : σ → α) : Signals σ := Set.range fun i s => c.val (x s) i
def src : Signals α := c.ofFn id
def Easy (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → α) :=
  ∀ i, Bit w S k (fun s => c.val (x s) i)

structure Fast (c : Codec α) (w k : ℕ) : Prop where
  len_le : c.len ≤ k
  test : Test w (coords c.idx) k (fun x => x ∈ Set.range c.val)

def word (I : Type) [Finite I] : Codec (I → Bool) := { idx := I, val := id, inj := Function.injective_id }

def prod (d : Codec β) : Codec (α × β) where
  idx := c.idx ⊕ d.idx
  val x := Sum.elim (c.val x.1) (d.val x.2)
  inj _ _ h := Prod.ext (c.inj (funext fun i => congrFun h (.inl i)))
    (d.inj (funext fun j => congrFun h (.inr j)))

def pi [Finite I] {B : I → Type} (d : ∀ i, Codec (B i)) : Codec (∀ i, B i) where
  idx := Σ i, (d i).idx
  val x ij := (d ij.1).val (x ij.1) ij.2
  inj _ _ e := funext fun i => (d i).inj (funext fun j => congrFun e ⟨i,j⟩)

include c in
set_option maxHeartbeats 4000000 in
lemma finite_dom : Finite α := Finite.of_injective c.val c.inj

set_option maxHeartbeats 4000000 in
lemma len_prod (d : Codec β) : (c.prod d).len = c.len+d.len := Nat.card_sum

end Codec

set_option maxHeartbeats 4000000 in
lemma finBit_hi {n i : ℕ} (x : Fin n) (h : Nat.clog 2 n ≤ i) :
    x.val.testBit i = false :=
  Nat.testBit_lt_two_pow (x.isLt.trans_le ((Nat.clog_le_iff_le_pow (by decide)).mp h))

def Codec.fin (m : ℕ) : Codec (Fin m) where
  idx := Fin (Nat.clog 2 m)
  val x i := x.val.testBit i
  inj x y e := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i < Nat.clog 2 m
    · exact congrFun e ⟨i,h⟩
    rw [finBit_hi x (not_lt.mp h),finBit_hi y (not_lt.mp h)]

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}
variable {c : Codec α} {d : Codec β} {x y : σ → α}

def Signals.pull (A : Signals σ) (u : τ → σ) : Signals τ := (· ∘ u) '' A
set_option maxHeartbeats 4000000 in
lemma Signals.available_pull (A : Signals σ) (u : τ → σ) :
    available (A.pull u) = (available A).pull u := by
  rw [available,available,Signals.pull,Signals.pull,Set.image_union,← Set.range_comp]
  rfl
set_option maxHeartbeats 4000000 in
lemma Signals.pull_range (a : I → σ → Bool) (u : τ → σ) :
    Signals.pull (Set.range a) u = Set.range (fun i => a i ∘ u) := by
  rw [Signals.pull,← Set.range_comp]
  rfl
set_option maxHeartbeats 4000000 in
lemma Codec.pull_src (c : Codec α) (u : τ → α) : c.src.pull u = c.ofFn u :=
  Signals.pull_range .. 

set_option maxHeartbeats 4000000 in
lemma Makes.pull (h : Makes w S k D) (u : τ → σ) : Makes w (S.pull u) k (D.pull u) := by
  induction h with
  | stop s =>
    apply stop
    rw [Signals.available_pull]
    exact Set.image_mono s
  | step ar a ha f _ ih =>
    have ainsert (x : σ → Bool) (A : Signals σ) :
        Signals.pull (insert x A) u = insert (x ∘ u) (A.pull u) := Set.image_insert_eq
    rw [ainsert] at ih
    apply step ar (fun i => a i ∘ u) _ f ih
    rw [Signals.available_pull]
    exact fun i => ⟨a i,ha i,rfl⟩

set_option maxHeartbeats 4000000 in
lemma Bit.pull {b : σ → Bool} (h : Bit w S k b) (u : τ → σ) :
    Bit w (S.pull u) k (fun t => b (u t)) :=
  (Makes.pull h u).bit ⟨b,rfl,rfl⟩
set_option maxHeartbeats 4000000 in
lemma Test.pull {P : σ → Prop} (h : Test w S k P) (u : τ → σ) :
    Test w (S.pull u) k (fun t => P (u t)) := Bit.pull h u
set_option maxHeartbeats 4000000 in
lemma Codec.Easy.pull (h : c.Easy w S k x) (u : τ → σ) :
    c.Easy w (S.pull u) k (fun t => x (u t)) := fun i => (h i).pull u

set_option maxHeartbeats 4000000 in
lemma Bit.src (c : Codec α) (i : c.idx) : Bit w c.src k (fun s => c.val s i) := input ⟨i,rfl⟩

namespace Codec.Easy
set_option maxHeartbeats 4000000 in
lemma mono (h : c.Easy w S k x) (e : k ≤ l) : c.Easy w S l x := fun i => (h i).mono e
set_option maxHeartbeats 4000000 in
lemma widen (h : c.Easy w S k x) (e : w ≤ l) : c.Easy l S k x := fun i => (h i).widen e
set_option maxHeartbeats 4000000 in
lemma more (h : c.Easy w S k x) (e : S ⊆ D) : c.Easy w D k x := fun i => (h i).more e
set_option maxHeartbeats 4000000 in
lemma const (a : α) : c.Easy w S k (fun _ => a) := fun _ => Bit.const _
set_option maxHeartbeats 4000000 in
lemma congr (h : c.Easy w S k x) (e : ∀ s, x s = y s) : c.Easy w S k y := (funext e : x = y) ▸ h
set_option maxHeartbeats 4000000 in
lemma after (h : c.Easy w D k x) (u : Makes w S l D) : c.Easy w S (l+k) x :=
  fun i => (h i).after u
set_option maxHeartbeats 4000000 in
lemma make (h : c.Easy w S k x) : Makes w S (c.len*k) (c.ofFn x) := Makes.range h
set_option maxHeartbeats 4000000 in
lemma id (c : Codec α) : c.Easy w c.src k (fun x => x) := Bit.src c
end Codec.Easy

set_option maxHeartbeats 4000000 in
lemma Codec.Fast.mono (h : c.Fast w k) (e : k ≤ l) : c.Fast w l :=
  ⟨h.len_le.trans e,h.test.mono e⟩
set_option maxHeartbeats 4000000 in
lemma Codec.Fast.widen (h : c.Fast w k) (e : w ≤ l) : c.Fast l k :=
  ⟨h.len_le,h.test.widen e⟩

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}
variable {c : Codec α} {d : Codec β} {x y : σ → α}

set_option maxHeartbeats 4000000 in
lemma Bit.comp {a : α → Bool} (h : Bit w c.src k a) (g : c.Easy w S l x) :
    Bit w S (c.len*l + k) (fun s => a (x s)) := by
  have b := h.pull x
  rw [Codec.pull_src] at b
  exact b.after g.make
set_option maxHeartbeats 4000000 in
lemma Test.comp {p : α → Prop} (h : Test w c.src k p) (g : c.Easy w S l x) :
    Test w S (c.len*l+k) (fun s => p (x s)) := Bit.comp h g
set_option maxHeartbeats 4000000 in
lemma Codec.Easy.comp {u : α → β} (h : d.Easy w c.src k u) (g : c.Easy w S l x) :
    d.Easy w S (c.len*l+k) (fun s => u (x s)) := fun i => (h i).comp g

set_option maxHeartbeats 4000000 in
lemma Test.comp_word [Finite I] {p : (I → Bool) → Prop} {f : σ → I → Bool}
    (h : Test w (coords I) k p) (g : ∀ i, Bit w S l (fun s => f s i)) :
    Test w S (Nat.card I*l+k) (fun s => p (f s)) := h.comp (c:=Codec.word I) g

namespace Codec
set_option maxHeartbeats 4000000 in
lemma Easy.eq (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S (c.len*(k+l+2)) (fun s => x s = y s) :=
  (Test.all (fun i => (h i).eq (g i))).congr fun _ =>
    ⟨fun e => c.inj (funext e),fun e i => congrArg (fun z => c.val z i) e⟩

set_option maxHeartbeats 4000000 in
lemma Easy.eq_const (h : c.Easy w S k x) (a : α) :
    Test w S (c.len*(k+2)) (fun s => x s = a) := h.eq (.const (k:=0) a)
set_option maxHeartbeats 4000000 in
lemma Easy.ite {P : σ → Prop} [DecidablePred P] (h : Test w S k P)
    (g : c.Easy w S l x) (u : c.Easy w S m y) :
    c.Easy w S (k+l+m+1) (fun s => if P s then x s else y s) := by
  intro i
  exact (Bit.ite h (g i) (u i)).congr (by intro s; by_cases hs : P s <;> simp [hs])

set_option maxHeartbeats 4000000 in
lemma Fast.check (h : c.Fast w k) (u : σ → c.idx → Bool)
    (g : ∀ i, Bit w S l (u · i)) : Test w S (c.len*l+k) (fun s => u s ∈ Set.range c.val) :=
  h.test.comp_word g
set_option maxHeartbeats 4000000 in
lemma Fast.check_input (h : c.Fast w k) (u : σ → c.idx → Bool)
    (g : ∀ i, Bit w S 0 (u · i)) : Test w S k (fun s => u s ∈ Set.range c.val) := by
  simpa using h.check u g
set_option maxHeartbeats 4000000 in
lemma fast_word (I : Type) [Finite I] : (word I).Fast w (Nat.card I) :=
  ⟨le_rfl,(Test.const True).congr fun u => ⟨fun _ => ⟨u,rfl⟩,fun _ => trivial⟩⟩
end Codec

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}
variable {c : Codec α} {d : Codec β} {x y : σ → α}

namespace Codec

set_option maxHeartbeats 4000000 in
lemma Easy.fst {p : σ → α × β} (h : (c.prod d).Easy w S k p) :
    c.Easy w S k (fun s => (p s).1) := fun i => h (.inl i)
set_option maxHeartbeats 4000000 in
lemma Easy.snd {p : σ → α × β} (h : (c.prod d).Easy w S k p) :
    d.Easy w S k (fun s => (p s).2) := fun i => h (.inr i)
set_option maxHeartbeats 4000000 in
lemma Easy.prod {z : σ → β} (h : c.Easy w S k x) (g : d.Easy w S k z) :
    (c.prod d).Easy w S k (fun s => (x s,z s)) := by
  rintro (i|j)
  · exact h i
  · exact g j

set_option maxHeartbeats 4000000 in
lemma Fast.prod (h : c.Fast w k) (g : d.Fast w l) : (c.prod d).Fast w (k+l+1) where
  len_le := by rw [len_prod]; exact (Nat.add_le_add h.len_le g.len_le).trans (by omega)
  test := by
    let u (t : (c.prod d).idx → Bool) i := t (Sum.inl i)
    let v (t : (c.prod d).idx → Bool) j := t (Sum.inr j)
    refine ((h.check_input u (fun _ => .coord _)).and
      (g.check_input v (fun _ => .coord _))).congr ?_
    intro t
    constructor
    · rintro ⟨⟨a,e⟩,⟨b,f⟩⟩
      refine ⟨(a,b),funext ?_⟩
      rintro (i|j)
      · exact congrFun e i
      · exact congrFun f j
    · rintro ⟨p,rfl⟩
      exact ⟨⟨p.1,rfl⟩,⟨p.2,rfl⟩⟩

variable {A : I → Type} {e : ∀ i, Codec (A i)}
set_option maxHeartbeats 4000000 in
lemma len_pi [Fintype I] : (pi e).len = ∑ i, (e i).len := Nat.card_sigma

variable [Finite I]
set_option maxHeartbeats 4000000 in
lemma Easy.apply {u : σ → ∀ i, A i} (h : (Codec.pi e).Easy w S k u) (i : I) :
    (e i).Easy w S k (fun s => u s i) := fun j => h ⟨i,j⟩
set_option maxHeartbeats 4000000 in
lemma Easy.pi {u : ∀ i, σ → A i} (h : ∀ i, (e i).Easy w S k (u i)) :
    (Codec.pi e).Easy w S k (fun s i => u i s) := fun ij => h ij.1 ij.2

set_option maxHeartbeats 4000000 in
lemma Fast.pi (h : ∀ i, (e i).Fast w k) : (Codec.pi e).Fast w (Nat.card I*(k+1)) where
  len_le := by
    let _ := Fintype.ofFinite I
    rw [len_pi]
    calc
      _ ≤ ∑ _ : I, (k+1) := Finset.sum_le_sum fun i _ => (h i).len_le.trans (Nat.le_succ _)
      _ = _ := by simp [Nat.card_eq_fintype_card]
  test := by
    let read (i : I) (t : (Codec.pi e).idx → Bool) j := t ⟨i,j⟩
    apply (Test.all (fun i => (h i).check_input (read i) (fun _ => .coord _))).congr
    intro t
    constructor
    · intro hs
      choose a ha using hs
      exact ⟨a,funext fun ij => congrFun (ha ij.1) ij.2⟩
    · rintro ⟨a,rfl⟩ i
      exact ⟨a i,rfl⟩

end Codec

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

variable {n : ℕ}
set_option maxHeartbeats 4000000 in
lemma testBit_ofBits_fin (u : Fin n → Bool) (i : Fin n) : (Nat.ofBits u).testBit i = u i := by
  simp [i.isLt]

set_option maxHeartbeats 4000000 in
lemma NDigits.ofBits_iff {a : σ → Fin n → Bool} :
    NDigits w S k (fun s => Nat.ofBits (a s)) ↔ ∀ i, Bit w S k (a · i) := by
  constructor
  · exact fun h i => (h.testBit i.val).congr fun s => testBit_ofBits_fin (a s) i
  intro h i
  change Bit w S k (fun s => (Nat.ofBits (a s)).testBit i)
  by_cases e : i < n
  · exact (h ⟨i,e⟩).congr (by simp [e])
  exact (Bit.const false).congr (by intro s; simp only [Nat.testBit_ofBits]; simp [e])

namespace Codec
@[simp] lemma len_fin (m : ℕ) : (fin m).len = Nat.clog 2 m := Nat.card_fin _
set_option maxHeartbeats 4000000 in
lemma easy_fin_iff {x : σ → Fin m} :
    (fin m).Easy w S k x ↔ NDigits w S k (fun s => (x s).val) := by
  refine ⟨?_,fun h i => h.testBit i.val⟩
  intro h i
  by_cases e : i < Nat.clog 2 m
  · exact h ⟨i,e⟩
  exact (Bit.const false).congr fun s => (finBit_hi (x s) (not_lt.mp e)).symm

set_option maxHeartbeats 4000000 in
lemma Easy.fin_val {x : σ → Fin m} (h : (fin m).Easy w S k x) :
    NDigits w S k (fun s => (x s).val) := easy_fin_iff.mp h

set_option maxHeartbeats 4000000 in
lemma range_fin (u : Fin (Nat.clog 2 m) → Bool) :
    u ∈ Set.range (fin m).val ↔ Nat.ofBits u < m := by
  constructor
  · rintro ⟨x,rfl⟩
    change Nat.ofBits (fun i : Fin (Nat.clog 2 m) => x.val.testBit i) < m
    rw [Nat.ofBits_testBit,Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.le_pow_clog (by decide) m))]
    exact x.isLt
  exact fun h => ⟨⟨_,h⟩,funext (testBit_ofBits_fin u)⟩

set_option maxHeartbeats 4000000 in
lemma fast_fin (m : ℕ) : (fin m).Fast w ((Nat.clog 2 m+3)*3) where
  len_le := by rw [len_fin]; omega
  test := by
    have h : NDigits w (coords (Fin (Nat.clog 2 m))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr fun i => .coord i
    exact (h.lt (.const (k:=0) m) _ (fun u => (Nat.ofBits_lt_two_pow u).le)
      (fun _ => Nat.le_pow_clog (by decide) m)).congr (fun u => (range_fin u).symm)
end Codec

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Codec

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

def bool : Codec Bool where
  idx := Unit
  val b _ := b
  inj _ _ h := congrFun h ()

set_option maxHeartbeats 4000000 in
lemma easy_bool_iff {x : σ → Bool} : bool.Easy w S k x ↔ Bit w S k x :=
  ⟨fun h => h (), fun h _ => h⟩

@[simp] lemma len_bool : bool.len = 1 := by simp [len,bool]

set_option maxHeartbeats 4000000 in
lemma fast_bool : bool.Fast w 1 where
  len_le := len_bool.le
  test := (Test.const True).congr fun f =>
    ⟨fun _ => ⟨f (),funext fun _ => rfl⟩,fun _ => trivial⟩

variable (c : Codec α)
def restrict (g : β → α) (h : Function.Injective g) : Codec β :=
  { idx := c.idx, val := c.val ∘ g, inj := c.inj.comp h }
def subtype (P : α → Prop) : Codec (Subtype P) := c.restrict _ Subtype.val_injective
def equiv (e : β ≃ α) : Codec β := c.restrict _ e.injective

variable {c} {d : Codec β}
set_option maxHeartbeats 4000000 in
lemma easy_restrict_iff {g : β → α} {h : Function.Injective g} {u : σ → β} :
    (c.restrict g h).Easy w S k u ↔ c.Easy w S k (fun s => g (u s)) := Iff.rfl
set_option maxHeartbeats 4000000 in
lemma easy_equiv_iff {e : β ≃ α} {u : σ → β} :
    (c.equiv e).Easy w S k u ↔ c.Easy w S k (fun s => e (u s)) := Iff.rfl
set_option maxHeartbeats 4000000 in
lemma easy_subtype_iff {P : α → Prop} {u : σ → Subtype P} :
    (c.subtype P).Easy w S k u ↔ c.Easy w S k (fun s => (u s).val) := Iff.rfl
set_option maxHeartbeats 4000000 in
lemma Easy.val {P : α → Prop} {u : σ → Subtype P} (h : (c.subtype P).Easy w S k u) :
    c.Easy w S k (fun s => (u s).val) := h
set_option maxHeartbeats 4000000 in
lemma easy_prod_iff {u : σ → α × β} : (c.prod d).Easy w S k u ↔
    c.Easy w S k (fun s => (u s).1) ∧ d.Easy w S k (fun s => (u s).2) :=
  ⟨fun h => ⟨h.fst,h.snd⟩,fun h => h.1.prod h.2⟩
set_option maxHeartbeats 4000000 in
lemma easy_pi_iff [Finite I] {B : I → Type} {q : ∀ i, Codec (B i)} {u : σ → ∀ i, B i} :
    (pi q).Easy w S k u ↔ ∀ i, (q i).Easy w S k (fun s => u s i) :=
  ⟨fun h i => h.apply i,fun h => Easy.pi h⟩

set_option maxHeartbeats 4000000 in
lemma Fast.equiv (h : c.Fast w k) (e : β ≃ α) : (c.equiv e).Fast w k := by
  refine ⟨h.len_le,h.test.congr fun f => ?_⟩
  change f ∈ Set.range c.val ↔ f ∈ Set.range (c.val ∘ e)
  rw [Set.range_comp,e.surjective.range_eq,Set.image_univ]

end SumProductProof.Codec

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Scale

open Filter

set_option maxHeartbeats 4000000 in
lemma pow_small (d : ℕ) : ∀ᶠ s in large, s.T^d < s.B 1 := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ)<2)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  refine eventually_comap.mpr (h.mono ?_)
  intro n a s e
  rw [s.B_one,e]
  have b : (n:ℝ)^d < 2^n := by
    simpa using (div_lt_iff₀ (by positivity : (0:ℝ) < 2^n)).mp a
  exact_mod_cast b

def Short (x : Scale → ℕ) := ∃ d : ℕ, ∀ᶠ s in large, x s ≤ 2^(s.T^d)

namespace Short
variable {x y : Scale → ℕ}
set_option maxHeartbeats 4000000 in
lemma tight (h : Short x) : ∀ᶠ s in large, x s ≤ 2^(s.B 1) := by
  obtain ⟨d,b⟩ := h
  filter_upwards [b,pow_small d] with s a g
  exact a.trans (Nat.pow_le_pow_right (by decide) g.le)
set_option maxHeartbeats 4000000 in
lemma const (k : ℕ) : Short (fun _ => k) :=
  ⟨1,by simpa only [B_one,pow_one] using large_B k⟩
set_option maxHeartbeats 4000000 in
lemma budget (i : ℕ) : Short (fun s => s.B i) := by
  refine ⟨2,?_⟩
  filter_upwards [large_T i] with s a
  rw [s.B_eq,pow_two]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ a)

set_option maxHeartbeats 4000000 in
lemma smaller (a : Short x) (h : ∀ s, y s ≤ x s) : Short y := by
  obtain ⟨d,g⟩ := a
  exact ⟨d,g.mono (fun s b => (h s).trans b)⟩

set_option maxHeartbeats 4000000 in
lemma pair (a : Short x) (b : Short y) : Short (fun s => max (x s + y s) (x s * y s)) := by
  obtain ⟨d,h⟩ := a
  obtain ⟨e,g⟩ := b
  refine ⟨max d e+1,?_⟩
  filter_upwards [h,g,large_T 2] with s u v t
  let m := s.T^(max d e)
  let z := 2^m
  have z2 : 2 ≤ z := Nat.le_self_pow (Nat.pow_pos s.T_pos).ne' _
  have hx : x s ≤ z := u.trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right s.T_pos (le_max_left ..)))
  have hy : y s ≤ z := v.trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right s.T_pos (le_max_right ..)))
  have ha : x s + y s ≤ z*z := by
    apply (Nat.add_le_add hx hy).trans
    rw [← two_mul]
    exact Nat.mul_le_mul_right z z2
  apply (max_le ha (Nat.mul_le_mul hx hy)).trans
  change 2^m * 2^m ≤ _
  rw [← pow_add,← mul_two,pow_succ]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ t)

set_option maxHeartbeats 4000000 in
lemma add (a : Short x) (b : Short y) : Short (fun s => x s + y s) :=
  (a.pair b).smaller fun _ => le_max_left ..
set_option maxHeartbeats 4000000 in
lemma mul (a : Short x) (b : Short y) : Short (fun s => x s * y s) :=
  (a.pair b).smaller fun _ => le_max_right ..
set_option maxHeartbeats 4000000 in
lemma power {e : ℕ} (a : Short x) (h : ∀ᶠ s in large, y s ≤ s.T^e) :
    Short (fun s => x s ^ y s) := by
  obtain ⟨d,g⟩ := a
  refine ⟨d+e,?_⟩
  filter_upwards [g,h] with s u v
  rw [pow_add,pow_mul]
  exact (Nat.pow_le_pow_left u _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) v)
set_option maxHeartbeats 4000000 in
lemma pow (a : Short x) (n : ℕ) : Short (fun s => x s ^ n) :=
  a.power (e:=1) (by simpa using large_T n)
set_option maxHeartbeats 4000000 in
lemma powT (a : Short x) : Short (fun s => x s ^ s.T) := a.power (e:=1) (by simp)
end Short

end SumProductProof.Scale

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Scale

open Filter

abbrev horizon : ℕ := 10^6000
class Ample (s : Scale) : Prop where
  far : horizon ≤ s.T
  logs : s.T ^ horizon < s.B 1

set_option maxHeartbeats 4000000 in
lemma ample_often : ∀ᶠ s in large, s.Ample := by
  filter_upwards [large_T horizon,pow_small horizon] with s h k
  exact ⟨h,k⟩

variable (s : Scale)

set_option maxHeartbeats 4000000 in
lemma tiny [s.Ample] {a : ℕ} (h : a ≤ horizon) : a ≤ s.B 1 :=
  (h.trans (Ample.far (s:=s))).trans s.T_lt.le

set_option maxHeartbeats 4000000 in
lemma log_power [s.Ample] {i : ℕ} (h : i ≤ horizon) : s.T^i ≤ s.B 1 :=
  (Nat.pow_le_pow_right s.T_pos h).trans (Ample.logs (s:=s)).le

set_option maxHeartbeats 4000000 in
lemma two_B : 2 ≤ s.B 1 := by have := s.T_pos; have := s.T_lt; omega

variable {s : Scale} {i j a b k : ℕ}

set_option maxHeartbeats 4000000 in
lemma Bprod (e : a ≤ s.B i) (h : b ≤ s.B j) : a*b ≤ s.B (i+j) :=
  by rw [s.B_add]; exact Nat.mul_le_mul e h

set_option maxHeartbeats 4000000 in
lemma Bsum (e : a ≤ s.B i) (h : b ≤ s.B j) : a+b ≤ s.B (max i j+1) := by
  have q := Nat.add_le_add (e.trans (s.B_mono (le_max_left i j))) (h.trans (s.B_mono (le_max_right i j)))
  rw [← mul_two] at q
  exact q.trans (Bprod le_rfl s.two_B)

set_option maxHeartbeats 4000000 in
lemma Bpow (e : a ≤ s.B i) : a^k ≤ s.B (i*k) := by
  rw [s.B_mul]
  exact Nat.pow_le_pow_left e _

set_option maxHeartbeats 4000000 in
lemma Bpay (e : a ≤ s.B i) (h : i ≤ j) : a ≤ s.B j := e.trans (s.B_mono h)

end SumProductProof.Scale

end
end

section
noncomputable section
open Classical
namespace SumProductProof

set_option maxHeartbeats 4000000 in
lemma Scale.base_size (s : Scale) [s.Ample] {n : ℕ} (h : n ≤ 10^100) : n ≤ s.B 1 :=
  s.tiny (h.trans (Nat.pow_le_pow_right (by decide) (by decide : 100 ≤ 6000)))

set_option maxHeartbeats 4000000 in
example (s : Scale) [s.Ample] {x : ℕ} (h : x ≤ s.B 24) : x * (s.L + 1) + 2 ≤ s.B 10029 := by
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | apply SumProductProof.Scale.Bsum | apply SumProductProof.Scale.Bprod | apply SumProductProof.Scale.Bpow | exact (SumProductProof.Scale.T_lt s).le | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open Codec
namespace Scale

variable (s : Scale)
abbrev pidCodec : Codec s.pid := word _
abbrev pinCodec : Codec s.Pin := fin _
abbrev headerCodec : Codec s.Header := s.pidCodec.prod (bool.prod s.pinCodec)
abbrev cablesCodec : Codec s.Cables := pi fun _ => word _
abbrev invocCodec : Codec s.Invoc := s.headerCodec.prod s.cablesCodec

@[simp] lemma pid_len : s.pidCodec.len = s.L := Nat.card_fin _
set_option maxHeartbeats 4000000 in
lemma pin_len : s.pinCodec.len ≤ 2*s.L+1 := by
  rw [pinCodec, len_fin,Nat.clog_le_iff_le_pow (by decide),pow_succ]
  have e : s.D = 2^(2*s.L) := by rw [D,N,←pow_mul,mul_comm]
  have h : 0 < (2:ℕ)^(2*s.L) := by positivity
  rw [e]
  omega
set_option maxHeartbeats 4000000 in
lemma header_len : s.headerCodec.len ≤ 3*s.L+2 := by
  simp only [headerCodec,len_prod,len_bool,pid_len]
  have := s.pin_len
  omega
set_option maxHeartbeats 4000000 in
lemma cables_len : s.cablesCodec.len = s.L*s.n := by
  simp [cablesCodec,len_pi,show (word (Fin s.n)).len = s.n from Nat.card_fin _]

variable [s.Ample] {w : ℕ}

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma fast_pidCodec : s.pidCodec.Fast w s.L := by
  simpa only [Nat.card_fin] using (fast_word (w:=w) (Fin s.L))
set_option maxHeartbeats 4000000 in
lemma fast_pinCodec : s.pinCodec.Fast w (s.B 10020) := by
  refine (fast_fin _).mono ?_
  have a : Nat.clog 2 (s.D+1) ≤ s.B 10006 := by
    have a' := s.pin_len
    rw [pinCodec,len_fin] at a'
    apply a'.trans
    (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | apply SumProductProof.Scale.Bsum | apply SumProductProof.Scale.Bprod | apply SumProductProof.Scale.Bpow | exact (SumProductProof.Scale.T_lt s).le | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | apply SumProductProof.Scale.Bsum | apply SumProductProof.Scale.Bprod | apply SumProductProof.Scale.Bpow | exact (SumProductProof.Scale.T_lt s).le | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
set_option maxHeartbeats 4000000 in
lemma fast_headerCodec : s.headerCodec.Fast w (s.B 10030) :=
  (s.fast_pidCodec.prod (fast_bool.prod s.fast_pinCodec)).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | apply SumProductProof.Scale.Bsum | apply SumProductProof.Scale.Bprod | apply SumProductProof.Scale.Bpow | exact (SumProductProof.Scale.T_lt s).le | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma fast_cablesCodec : s.cablesCodec.Fast w (s.B (peak+10002)) := by
  refine (Fast.pi (fun _ => fast_word _)).mono ?_
  simp only [Nat.card_fin]
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | apply SumProductProof.Scale.Bsum | apply SumProductProof.Scale.Bprod | apply SumProductProof.Scale.Bpow | exact (SumProductProof.Scale.T_lt s).le | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
set_option maxHeartbeats 4000000 in
lemma fast_invocCodec : s.invocCodec.Fast w (s.B (peak+10004)) :=
  (s.fast_headerCodec.prod s.fast_cablesCodec).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | apply SumProductProof.Scale.Bsum | apply SumProductProof.Scale.Bprod | apply SumProductProof.Scale.Bpow | exact (SumProductProof.Scale.T_lt s).le | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

end Scale

structure Host.Fast {s : Scale} (F : Host s) : Prop where
  bound (p b i c) : |F p b i c| ≤ 1
  digits : Digits 0 s.invocCodec.src (s.B (10^30)) F.run

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Codec

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

abbrev Signed (n : ℕ) := {z : ℤ // z.natAbs ≤ 2^n}
variable {n : ℕ}

set_option maxHeartbeats 4000000 in
private lemma unique_signed (a b : ℤ) (sign : decide (a < 0) = decide (b < 0))
    (bits : ∀ i, a.testBit i = b.testBit i) : a = b := by
  have sg := decide_eq_decide.mp sign
  cases a <;> cases b
  · exact congrArg _ (Nat.eq_of_testBit_eq bits)
  · exact False.elim (not_lt_of_ge (Int.natCast_nonneg _) (sg.mpr (Int.negSucc_lt_zero _)))
  · exact False.elim (not_lt_of_ge (Int.natCast_nonneg _) (sg.mp (Int.negSucc_lt_zero _)))
  · exact congrArg Int.negSucc (Nat.eq_of_testBit_eq (by simpa [Int.testBit] using bits))

def signed (n : ℕ) : Codec (Signed n) where
  idx := Fin (n+2)
  val a i := a.val.testBit i
  inj a b e := by
    apply Subtype.ext
    have same : a.val.testBit (n+1) = b.val.testBit (n+1) := congrFun e ⟨n+1,by omega⟩
    rw [testBit_hi a.property (by omega),testBit_hi b.property (by omega)] at same
    apply unique_signed _ _ same
    intro i
    by_cases hi : i < n+2
    · exact congrFun e ⟨i,hi⟩
    rw [testBit_hi a.property (by omega),testBit_hi b.property (by omega),same]

@[simp] lemma len_signed (n : ℕ) : (signed n).len = n+2 := Nat.card_fin _

set_option maxHeartbeats 4000000 in
lemma easy_signed_iff {u : σ → Signed n} :
    (signed n).Easy w S k u ↔ Digits w S k (fun s => (u s).val) :=
  ⟨fun h => .of_small (fun i hi => h ⟨i,hi⟩) (fun s => (u s).property),fun h i => h i.val⟩
set_option maxHeartbeats 4000000 in
lemma Easy.signed_val {u : σ → Signed n} (h : (signed n).Easy w S k u) :
    Digits w S k (fun s => (u s).val) := easy_signed_iff.mp h

set_option maxHeartbeats 4000000 in
lemma range_signed (u : Fin (n+2) → Bool) :
    u ∈ Set.range (signed n).val ↔
      Nat.ofBits u ≤ 2^n ∨ Nat.ofBits (fun i => !(u i)) < 2^n := by
  have up : (2:ℕ)^n < 2^(n+2) := Nat.pow_lt_pow_right (by decide) (by omega)
  constructor
  · rintro ⟨⟨a|a,ha⟩,rfl⟩
    · left
      change Nat.ofBits (fun i : Fin (n+2) => a.testBit i) ≤ 2^n
      rwa [Nat.ofBits_testBit,Nat.mod_eq_of_lt ((show a ≤ 2^n from ha).trans_lt up)]
    · right
      change a+1 ≤ 2^n at ha
      change Nat.ofBits (fun i : Fin (n+2) => !((Int.negSucc a).testBit i)) < 2^n
      simpa only [Int.testBit,Bool.not_not,Nat.ofBits_testBit,Nat.mod_eq_of_lt (show a < 2^(n+2) by omega)] using
        (show a < 2^n by omega)
  · rintro (h|h)
    · exact ⟨⟨Int.ofNat _,h⟩,funext (testBit_ofBits_fin u)⟩
    · refine ⟨⟨Int.negSucc _,h⟩,funext ?_⟩
      intro (i : Fin (n+2))
      exact (congrArg Bool.not (testBit_ofBits_fin (fun j => !(u j)) i)).trans (Bool.not_not _)

set_option maxHeartbeats 4000000 in
lemma fast_signed (n : ℕ) : (signed n).Fast w (7*n+37) where
  len_le := by rw [len_signed]; omega
  test := by
    have a : NDigits w (coords (Fin (n+2))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr fun i => .coord i
    have b : NDigits w (coords (Fin (n+2))) 1 (fun u => Nat.ofBits (fun i => !(u i))) :=
      NDigits.ofBits_iff.mpr fun i => (Bit.coord (k:=0) i).not
    have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show n ≤ n+2 by omega)
    exact (((a.le (.const (k:=0) (2^n)) (n+2) (fun _ => (Nat.ofBits_lt_two_pow _).le)
      (fun _ => h)).or (b.lt (.const (k:=0) (2^n)) (n+2)
      (fun _ => (Nat.ofBits_lt_two_pow _).le) (fun _ => h))).congr fun u =>
        (range_signed u).symm).mono (by omega)

end SumProductProof.Codec

end
end

section
noncomputable section
open Classical
namespace SumProductProof

def postAt {C : Type*} (c : C) (z : ℤ) : C → ℤ := fun u => if u = c then z else 0
@[simp] lemma postAt_zero {C : Type*} (c : C) : postAt c 0 = 0 := by ext; simp [postAt]

namespace Soup

variable {s : Scale} {σ : Type}

abbrev fields (s : Scale) := s.B 1000000
abbrev gates (s : Scale) := s.B 10000000
abbrev fan (s : Scale) := s.B 2500

structure Postings (A : Soup s) (charge : σ → A.Coord → ℤ) where
  dst : Fin (fields s) → σ → A.Coord
  amount : Fin (fields s) → σ → ℤ
  small : ∀ j t, (amount j t).natAbs ≤ 2^(fields s)
  spec : ∀ t, charge t = ∑ j, postAt (dst j t) (amount j t)

def Postings.outputs {A : Soup s} {q : σ → A.Coord → ℤ} (p : A.Postings q)
    (c : Codec A.Coord) : Signals σ := ⋃ j,
  c.ofFn (p.dst j) ∪ {fun t => A.threshold (p.dst j t)} ∪ lowBits (fields s + 2) (p.amount j)

abbrev inputCodec (s : Scale) := s.pidCodec.prod Codec.bool

structure BoundedData (A : Soup s) where
  row : Codec A.Row
  coord : Codec A.Coord
  row_len : row.len ≤ fields s
  coord_len : coord.len ≤ fields s
  row_fast : row.Fast (fan s) (gates s)
  exp_small : ∀ t, (A.exp t).natAbs ≤ 2^(fields s)
  ordinary : A.Postings A.charge
  outside : A.Postings (fun p : s.pid × Bool => A.extCharge p.1 p.2)
  run : Makes (fan s) row.src (gates s)
    (ordinary.outputs coord ∪ lowBits 2 A.weight ∪ lowBits (fields s + 2) A.exp)
  ext : Makes (fan s) (inputCodec s).src (gates s) (outside.outputs coord)

def Bounded (A : Soup s) := Nonempty A.BoundedData
end Soup

def HostDiagonal : Prop :=
  ∀ᶠ s in Scale.large, ∃ F : Host s, F.Fast ∧
    ∀ A : Soup s, A.SmallB → A.Bounded → ∃ x, F.val x = 1 + A.val x

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

namespace Scale
variable {s : Scale} [s.Ample]

set_option maxHeartbeats 4000000 in
lemma local_log {a n : ℕ} (h : n ≤ s.B a) (small : a ≤ 10^100) :
    Nat.clog 2 n ≤ s.B 2 := by
  have u : Nat.clog 2 n ≤ a*s.T := by
    rw [Nat.clog_le_iff_le_pow (by decide),← s.B_eq]
    exact h
  exact u.trans (Bprod (s.base_size small) s.T_lt.le)

set_option maxHeartbeats 4000000 in
lemma local_bound {a : ℕ} (small : a ≤ 10^100) : s.B a ≤ s.N :=
  (s.B_le_N (small.trans ((show 10^100 ≤ horizon from
    Nat.pow_le_pow_right (by decide) (by decide : 100 ≤ 6000)).trans Ample.far))).le

set_option maxHeartbeats 4000000 in
lemma local_small (s : Scale) [s.Ample] {a : ℕ} (small : a ≤ 10^100) :
    a*s.T ≤ s.B 2 := Bprod (s.base_size small) s.T_lt.le

set_option maxHeartbeats 4000000 in
lemma whole_poly {v : ℕ} (h : v ≤ s.B peak) :
    v * (s.L+1)^2 * 1000 + 3 + s.B 1 ≤ s.B (peak+20005) := by
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
end Scale

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Soup

variable {s : Scale} {σ : Type}

abbrev shortWidth (s : Scale) := s.B 20000
abbrev smallArity (s : Scale) := s.B 400
abbrev bitBudget (s : Scale) := s.B 60000

structure Listing (A : Soup s) (c : Codec A.Coord) (D : Signals σ) (q : σ → A.Coord → ℤ) where
  I : Type
  [finite : Fintype I]
  count : Nat.card I ≤ shortWidth s
  dst : I → σ → A.Coord
  amt : I → σ → ℤ
  small : ∀ i t, (amt i t).natAbs ≤ 2^(shortWidth s)
  spec : ∀ t, q t = ∑ j, postAt (dst j t) (amt j t)
  slot : ∀ i, c.Easy (smallArity s) D (bitBudget s) (dst i)
  bits : ∀ i, Digits (smallArity s) D (bitBudget s) (amt i)
instance instP52Listingfinite : (fun {α : Sort _} (_ : α) => α) (@Listing.finite) := @Listing.finite

structure Brief (A : Soup s) where
  row : Codec A.Row
  coord : Codec A.Coord
  label : Codec A.Key
  row_len : row.len ≤ shortWidth s
  coord_len : coord.len ≤ shortWidth s
  key_len : label.len ≤ shortWidth s
  row_fast : row.Fast (smallArity s) (s.B 952000)
  key_bits : label.Easy (smallArity s) row.src (bitBudget s) A.key
  zero : ∀ i, A.threshold i = false
  exp_small : ∀ t, (A.exp t).natAbs ≤ 2^(shortWidth s)
  exp_bits : Digits (smallArity s) row.src (bitBudget s) A.exp
  wt_bits : Digits (smallArity s) row.src (bitBudget s) A.weight
  entries : A.Listing coord row.src A.charge
  inputs : A.Listing coord (inputCodec s).src (fun p => A.extCharge p.1 p.2)

end SumProductProof.Soup

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Soup

variable {s : Scale} {σ : Type}

variable {A : Soup s} {c : Codec A.Coord} {D : Signals σ} {q : σ → A.Coord → ℤ}
variable (u : A.Listing c D q)

def signals (A : Soup s) (c : Codec A.Coord) (dst : σ → A.Coord) (z : σ → ℤ) (n : ℕ) :=
  c.ofFn dst ∪ {fun t => A.threshold (dst t)} ∪ lowBits (n+2) z

set_option maxHeartbeats 4000000 in
lemma make_slot (zero : ∀ i, A.threshold i = false) {dst : σ → A.Coord} {z : σ → ℤ}
    (a : c.Easy (smallArity s) D (bitBudget s) dst)
    (b : Digits (smallArity s) D (bitBudget s) z) (n : ℕ) :
    Makes (smallArity s) D (c.len*bitBudget s+1+(n+2)*bitBudget s)
      (signals A c dst z n) := by
  have h : Bit (smallArity s) D 1 (fun t => A.threshold (dst t)) :=
    (Bit.const false).congr (fun _ => (zero _).symm)
  exact (a.make.union h).union (b.low _)

def Listing.out := ⋃ i, signals A c (u.dst i) (u.amt i) (shortWidth s)

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma Listing.compute (zero : ∀ i, A.threshold i = false) (e : c.len ≤ shortWidth s) :
    Makes (smallArity s) D (s.B 120000) u.out := by
  refine (Makes.iUnion (fun i => make_slot zero (u.slot i) (u.bits i) (shortWidth s))).mono ?_
  have t := u.count
  unfold shortWidth bitBudget at *
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.Soup

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Soup

variable {s : Scale} {σ : Type}

namespace Brief
variable {A : Soup s} (b : A.Brief) [s.Ample]

def outputs := b.entries.out ∪ lowBits 2 A.weight ∪ lowBits (shortWidth s + 2) A.exp ∪ b.label.ofFn A.key

set_option maxHeartbeats 4000000 in
lemma row_emit : Makes (smallArity s) b.row.src (s.B 200000) b.outputs := by
  refine ((((b.entries.compute b.zero b.coord_len).union (b.wt_bits.low 2)).union
    (b.exp_bits.low (shortWidth s+2))).union b.key_bits.make).mono ?_
  have t := b.key_len
  unfold shortWidth bitBudget at *
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

def count := s.B 952000 + s.B 200000 + s.B 120000

structure Budget : Prop where
  width : shortWidth s + 2 ≤ s.B 300000
  test : b.row.Fast (smallArity s) (s.B 952000)
  inside : Makes (smallArity s) b.row.src (s.B 200000) b.outputs
  outside : Makes (smallArity s) (inputCodec s).src (s.B 120000) b.inputs.out
  total : count (s:=s) ≤ s.B 2000000

set_option maxHeartbeats 4000000 in
lemma budget : b.Budget := by
  exact ⟨by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide),b.row_fast,b.row_emit,b.inputs.compute b.zero b.coord_len,
    by unfold count; (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)⟩
end Brief

end SumProductProof.Soup

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Soup

variable {s : Scale} {σ : Type}

namespace Listing
variable {A : Soup s} {c : Codec A.Coord} {D : Signals σ} {q : σ → A.Coord → ℤ}
variable (u : A.Listing c D q)

def embed : u.I ↪ Fin (fields s) :=
  (Finite.equivFin u.I).toEmbedding.trans (Fin.castLEEmb
    (u.count.trans (s.B_mono (by decide))))

def dest : Fin (fields s) → σ → A.Coord :=
  Function.extend u.embed u.dst (fun _ _ => Classical.arbitrary A.Coord)

def value : Fin (fields s) → σ → ℤ :=
  Function.extend u.embed u.amt (fun _ _ => 0)

def pad : A.Postings q where
  dst := u.dest
  amount := u.value
  small j t := by
    by_cases e : j ∈ Set.range u.embed
    · obtain ⟨i,rfl⟩ := e
      rw [value,u.embed.injective.extend_apply]
      exact (u.small i t).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide)))
    · rw [value,Function.extend_apply' _ _ _ e]
      exact Nat.zero_le _
  spec t := by
    rw [u.spec]
    apply Fintype.sum_of_injective u.embed u.embed.injective
    · intro j e
      rw [value,Function.extend_apply' _ _ j e,postAt_zero]
    intro i
    rw [dest,value,u.embed.injective.extend_apply,u.embed.injective.extend_apply]

set_option maxHeartbeats 4000000 in
lemma fixed (j) : c.Easy (smallArity s) D (bitBudget s) (u.dest j) ∧
    Digits (smallArity s) D (bitBudget s) (u.value j) := by
  by_cases e : j ∈ Set.range u.embed
  · obtain ⟨i,rfl⟩ := e
    rw [dest,value,u.embed.injective.extend_apply,u.embed.injective.extend_apply]
    exact ⟨u.slot i,u.bits i⟩
  rw [dest,value,Function.extend_apply' _ _ _ e,Function.extend_apply' _ _ _ e]
  exact ⟨.const _,.const _⟩
end Listing

end SumProductProof.Soup

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Soup

variable {s : Scale} {σ : Type}

variable {A : Soup s} {c : Codec A.Coord} {D : Signals σ} {q : σ → A.Coord → ℤ}
variable (u : A.Listing c D q)

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma Listing.padded (zero : ∀ i, A.threshold i = false) (e : c.len ≤ shortWidth s) :
    Makes (fan s) D (s.B 3000000) (u.pad.outputs c) := by
  refine ((Makes.iUnion (fun j =>
    make_slot zero (u.fixed j).1 (u.fixed j).2 (fields s))).widen
      (s.B_mono (show 400 ≤ 2500 by decide))).mono ?_
  rw [Nat.card_fin]
  unfold shortWidth at e
  unfold bitBudget fields
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma Brief.bounded (b : A.Brief) : A.Bounded := by
  have width : shortWidth s ≤ fields s := s.B_mono (by decide)
  have ar : smallArity s ≤ fan s := s.B_mono (by decide)
  refine ⟨⟨b.row,b.coord,b.row_len.trans width,b.coord_len.trans width,
    (b.row_fast.widen ar).mono (s.B_mono (by decide)),
    fun t => (b.exp_small t).trans (Nat.pow_le_pow_right (by decide) width),
    b.entries.pad,b.inputs.pad,?_,
    (b.inputs.padded b.zero b.coord_len).mono (s.B_mono (by decide))⟩⟩
  refine (((b.entries.padded b.zero b.coord_len).union ((b.wt_bits.widen ar).low 2)).union
    ((b.exp_bits.widen ar).low (fields s+2))).mono ?_
  unfold bitBudget fields
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.Soup

end
end

section
noncomputable section
open Classical
namespace SumProductProof.CircuitBook

variable {I J σ τ : Type} {k q w : ℕ}

abbrev Link (I : Type) (k : ℕ) := I ⊕ (Fin k ⊕ Bool)
abbrev Read (q : ℕ) := Fin q → Bool

def fetch (x : I → Bool) (y : Fin k → Bool) : Link I k → Bool :=
  Sum.elim x (Sum.elim y id)

structure Book (I : Type) (k q : ℕ) where
  pred : Fin k → Fin q → Link I k
  fn : Fin k → Read q → Bool

def Book.Check (b : Book I k q) (x : I → Bool) (y : Fin k → Bool) :=
  ∀ i, b.fn i (fun j => fetch x y (b.pred i j)) = y i

def blank (I : Type) (k q : ℕ) : Book I k q where
  pred _ _ := .inr (.inr false)
  fn _ _ := false

set_option maxHeartbeats 4000000 in
lemma blank_check (x : I → Bool) (y : Fin k → Bool) :
    (blank I k q).Check x y ↔ (fun _ => false) = y :=
  ⟨fun h => funext h,by rintro rfl _; rfl⟩

def carry : Link (Option I) k → Link I (k+1)
  | .inl none => .inr (.inl 0)
  | .inl (some i) => .inl i
  | .inr (.inl i) => .inr (.inl i.succ)
  | .inr (.inr b) => .inr (.inr b)

set_option maxHeartbeats 4000000 in
lemma carry_fetch (x : I → Bool) (y : Fin (k+1) → Bool) (j : Link (Option I) k) :
    fetch x y (carry j) =
      fetch (fun i : Option I => i.elim (y 0) x) (fun t : Fin k => y t.succ) j := by
  rcases j with (_|v) | (a|b) <;> rfl

def inlet : I ⊕ Bool → Link I (k+1) := Sum.elim Sum.inl (fun b => .inr (.inr b))

def addGate (p : Fin q → I ⊕ Bool) (g : Read q → Bool) (b : Book (Option I) k q) :
    Book I (k+1) q where
  pred := Fin.cons (fun j => inlet (p j)) (fun i j => carry (b.pred i j))
  fn := Fin.cons g b.fn

set_option maxHeartbeats 4000000 in
lemma add_check (x : I → Bool) (y : Fin (k+1) → Bool)
    (p : Fin q → I ⊕ Bool) (g : Read q → Bool) (b : Book (Option I) k q) :
    (addGate p g b).Check x y ↔
      g (fun j => Sum.elim x id (p j)) = y 0 ∧
      b.Check (fun i : Option I => i.elim (y 0) x) (fun i : Fin k => y i.succ) := by
  have inp (a : I ⊕ Bool) : fetch x y (inlet a) = Sum.elim x id a := by cases a <;> rfl
  rw [Book.Check,Fin.forall_fin_succ]
  simp only [addGate,Fin.cons_zero,Fin.cons_succ,inp,carry_fetch,Book.Check]

end SumProductProof.CircuitBook

end
end

section
noncomputable section
open Classical
namespace SumProductProof.CircuitBook

variable {I J σ τ : Type} {k q w : ℕ}

variable {S D : Signals σ}

set_option maxHeartbeats 4000000 in
lemma inlet_of {a : σ → Bool} {x : σ → I → Bool}
    (s : ∀ u ∈ S, ∃ i, ∀ t, x t i = u t) (h : a ∈ available S) :
    ∃ i : I ⊕ Bool, ∀ t, Sum.elim (x t) id i = a t := by
  rcases h with e|⟨c,rfl⟩
  · obtain ⟨i,hi⟩ := s _ e
    exact ⟨.inl i,hi⟩
  · exact ⟨.inr c,fun _ => rfl⟩

set_option maxHeartbeats 4000000 in
lemma padded_gate {n : ℕ} (le : n ≤ q) (a : Fin n → σ → Bool) (g : Read n → Bool)
    (read : ∀ i, a i ∈ available S) {x : σ → I → Bool}
    (s : ∀ u ∈ S, ∃ i, ∀ t, x t i = u t) :
    ∃ (p : Fin q → I ⊕ Bool) (f : Read q → Bool),
      ∀ t, f (fun j => Sum.elim (x t) id (p j)) = g (a · t) := by
  choose u hu using fun i => inlet_of s (read i)
  let e := Fin.castLEEmb le
  let p := Function.extend e u (fun _ => .inr false)
  refine ⟨p,fun v => g (v ∘ e),fun t => congrArg g (funext fun i => ?_)⟩
  change Sum.elim (x t) id (p (e i)) = _
  rw [show p (e i) = u i from e.injective.extend_apply ..,hu]

set_option maxHeartbeats 4000000 in
lemma compile (wq : max 4 w ≤ q) (h : Makes w S k D) {x : σ → I → Bool}
    (s : ∀ u ∈ S, ∃ i, ∀ t, x t i = u t) :
    ∃ (b : Book I k q) (v : σ → Fin k → Bool),
      (∀ t y, b.Check (x t) y ↔ v t = y) ∧
      ∀ u ∈ D, ∃ i, ∀ t, fetch (x t) (v t) i = u t := by
  induction h generalizing I with
  | stop sub =>
    refine ⟨blank ..,fun _ _ => false,fun _ _ => blank_check ..,fun u hu => ?_⟩
    obtain ⟨i,a⟩ := inlet_of s (sub hu)
    cases i with
    | inl i => exact ⟨.inl i,a⟩
    | inr c => exact ⟨.inr (.inr c),a⟩
  | @step S k D n ar a read g _ ih =>
    obtain ⟨p,f,eq⟩ := padded_gate (ar.trans wq) a g read s
    let t0 (t : σ) := g (a · t)
    let z (t : σ) (j : Option I) := j.elim (t0 t) (x t)
    have fresh : ∀ u ∈ insert t0 S, ∃ i, ∀ t, z t i = u t := by
      rintro _ (rfl|hu)
      · exact ⟨none,fun _ => rfl⟩
      obtain ⟨i,hi⟩ := s _ hu
      exact ⟨some i,hi⟩
    obtain ⟨b,v,hb,hv⟩ := ih fresh
    refine ⟨addGate p f b,fun t => Fin.cons (t0 t) (v t),?_,?_⟩
    · intro t y
      rw [add_check,eq]
      change t0 t = y 0 ∧ _ ↔ _
      constructor
      · rintro ⟨e,r⟩
        rw [← e] at r
        change Fin.cons (t0 t) (v t) = y
        rw [(hb t _).mp r,e]
        exact Fin.cons_self_tail y
      · rintro rfl
        simp only [Fin.cons_zero,Fin.cons_succ,true_and]
        exact (hb t (v t)).mpr rfl
    · intro u hu
      obtain ⟨j,hj⟩ := hv u hu
      refine ⟨carry j,fun t => ?_⟩
      rw [carry_fetch]
      simp only [Fin.cons_zero,Fin.cons_succ]
      exact hj t

end SumProductProof.CircuitBook

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Codec

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

variable (c : Codec α)

def patch (e : c.idx ↪ I) (x : α) : I → Bool :=
  Function.extend e (c.val x) (fun _ => false)

set_option maxHeartbeats 4000000 in
lemma patch_apply (e : c.idx ↪ I) (x : α) (i : c.idx) : c.patch e x (e i) = c.val x i :=
  e.injective.extend_apply ..

set_option maxHeartbeats 4000000 in
lemma patch_outside (e : c.idx ↪ I) (x : α) {i : I} (h : i ∉ Set.range e) :
    c.patch e x i = false := Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using h)

variable {c}
set_option maxHeartbeats 4000000 in
lemma patch_injective (e : c.idx ↪ I) : Function.Injective (c.patch e) := by
  intro a b h
  exact c.inj (funext fun i => by rw [← patch_apply _ e,h,patch_apply])

def intoFin (c : Codec α) {n : ℕ} (h : c.len ≤ n) : c.idx ↪ Fin n :=
  (Finite.equivFin c.idx).toEmbedding.trans (Fin.castLEEmb h)

set_option maxHeartbeats 4000000 in
lemma Easy.from_input (c : Codec α) (x : σ → α) : c.Easy w (c.ofFn x) k x :=
  fun i => .input ⟨i,rfl⟩

variable [Finite I] {x : σ → α}
set_option maxHeartbeats 4000000 in
lemma Easy.patch (a : c.Easy w S k x) (e : c.idx ↪ I) :
    (word I).Easy w S k (fun t => c.patch e (x t)) := by
  intro i
  change I at i
  by_cases h : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h
    exact (a j).congr (fun t => (patch_apply _ _ _ _).symm)
  exact (Bit.const false).congr (fun _ => (patch_outside _ _ _ h).symm)
set_option maxHeartbeats 4000000 in
lemma Easy.of_patch {e : c.idx ↪ I}
    (a : (word I).Easy w S k (fun t => c.patch e (x t))) :
    c.Easy w S k x := fun i => (a (e i)).congr (fun _ => patch_apply _ _ _ _)

end SumProductProof.Codec

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

set_option maxHeartbeats 4000000 in
lemma Makes.extend {f : σ → τ} {T : Signals τ} (h : Makes w S k D)
    (read : S ⊆ T.pull f) : ∃ U, Makes w T k U ∧ D ⊆ U.pull f := by
  have ext {W : Signals σ} {V : Signals τ} (a : W ⊆ V.pull f) :
      available W ⊆ (available V).pull f := by
    rw [← Signals.available_pull]
    exact available_sup (a.trans Set.subset_union_left)
  induction h generalizing T with
  | stop e => exact ⟨available T,.stop (Set.Subset.refl _), e.trans (ext read)⟩
  | @step S _ _ _ ar a ha g _ ih =>
    choose v hv eq using fun i => ext read (ha i)
    let u (t : τ) := g (v · t)
    have r : insert (fun s => g (a · s)) S ⊆ (insert u T).pull f := by
      rw [Signals.pull,Set.image_insert_eq]
      refine Set.insert_subset ?_ (read.trans (Set.subset_insert ..))
      exact .inl (funext fun s => congrArg g (funext fun i => (congrFun (eq i) s).symm))
    obtain ⟨W,gen,sub⟩ := ih r
    exact ⟨W,step ar v hv g gen,sub⟩

set_option maxHeartbeats 4000000 in
lemma Bit.extend {f : τ → σ} {b : τ → Bool} (h : Bit w (S.pull f) k b) :
    ∃ a, Bit w S k a ∧ ∀ t, a (f t) = b t := by
  obtain ⟨_,g,u⟩ := Makes.extend h (Set.Subset.refl _)
  obtain ⟨a,ha,e⟩ := u (Set.mem_singleton b)
  exact ⟨a,g.bit ha,congrFun e⟩

set_option maxHeartbeats 4000000 in
lemma Test.extend {f : τ → σ} {P : τ → Prop} (h : Test w (S.pull f) k P) :
    ∃ Q, Test w S k Q ∧ ∀ t, Q (f t) ↔ P t := by
  obtain ⟨a,g,b⟩ := h.bit.extend
  exact ⟨_,g.test,fun t => by simp [b]⟩

set_option maxHeartbeats 4000000 in
lemma coords_pull_val (c : Codec α) : (coords c.idx).pull c.val = c.src := Signals.pull_range ..

set_option maxHeartbeats 4000000 in
lemma Bit.extend_src {c : Codec α} {b : α → Bool} (h : Bit w c.src k b) :
    ∃ a, Bit w (coords c.idx) k a ∧ ∀ t, a (c.val t) = b t :=
  Bit.extend (by rwa [coords_pull_val])

set_option maxHeartbeats 4000000 in
lemma Test.extend_src {c : Codec α} {P : α → Prop} (h : Test w c.src k P) :
    ∃ Q, Test w (coords c.idx) k Q ∧ ∀ t, Q (c.val t) ↔ P t :=
  Test.extend (by rwa [coords_pull_val])

set_option maxHeartbeats 4000000 in
lemma Codec.Easy.decoder {c : Codec α} {d : Codec β} {f : α → β}
    (h : c.Easy w (d.ofFn f) k (fun x => x)) :
    ∃ u : β → c.idx → Bool, (word _).Easy w d.src k u ∧ ∀ t, u (f t) = c.val t := by
  rw [← d.pull_src] at h
  choose a g b using fun i => (h i).extend
  exact ⟨fun t i => a i t,g,fun t => funext fun i => b i t⟩

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First

open CircuitBook
variable {α : Type} {b m q w k l j : ℕ}

structure Display (c : Codec α) (lab : α → Fin b → Bool) (wt : α → ℤ) (m q : ℕ) where
  book : Book c.idx m q
  path : (c.idx → Bool) → Fin m → Bool
  unique : ∀ x y, book.Check x y ↔ path x = y
  guard : Link c.idx m
  valid : ∀ x, fetch x (path x) guard = true ↔ x ∈ Set.range c.val
  out : Fin b → Link c.idx m
  shows : ∀ i t, fetch (c.val t) (path (c.val t)) (out i) = lab t i
  sign : Fin 2 → Link c.idx m
  gives : ∀ i t, fetch (c.val t) (path (c.val t)) (sign i) = (wt t).testBit i

set_option maxHeartbeats 4000000 in
lemma display {c : Codec α} {lab : α → Fin b → Bool} {wt : α → ℤ}
    (ok : c.Fast w k) (showLab : (Codec.word _).Easy w c.src l lab)
    (pay : Digits w c.src j wt) (cost : k + (b*l + 2*j) ≤ m) (arity : max 4 w ≤ q) :
    Nonempty (Display c lab wt m q) := by
  have length : (Codec.word (Fin b)).len = b := Nat.card_fin _
  have gen := Makes.union showLab.make (pay.low 2)
  rw [length] at gen
  obtain ⟨D,mk,sub⟩ := gen.extend (coords_pull_val c).symm.subset
  have src : ∀ u ∈ coords c.idx, ∃ i, ∀ t : c.idx → Bool, id t i = u t := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i,fun _ => rfl⟩
  obtain ⟨book,v,uniq,read⟩ := compile (x := id) arity ((Makes.union ok.test mk).mono cost) src
  obtain ⟨g,hg⟩ := read _ (.inl rfl)
  have get (a : α → Bool) (ha : a ∈ (Codec.word _).ofFn lab ∪ lowBits 2 wt) :
      ∃ r, ∀ t, fetch (c.val t) (v (c.val t)) r = a t := by
    obtain ⟨u,hu,eq⟩ := sub ha
    obtain ⟨i,hi⟩ := read u (.inr hu)
    exact ⟨i,fun t => (hi (c.val t)).trans (congrFun eq t)⟩
  choose out hout using fun i : Fin b => get _ (.inl ⟨i,rfl⟩)
  choose sign hsign using fun i : Fin 2 => get _ (.inr ⟨i,rfl⟩)
  refine ⟨book,v,uniq,g,fun x => ?_,out,hout,sign,hsign⟩
  exact (congrArg (· = true) (hg x)).to_iff.trans decide_eq_true_iff

end SumProductProof.First

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First

open CircuitBook
variable {α : Type} {b m q : ℕ}

abbrev Channel (q : ℕ) := Fin q ⊕ (Fin 2 ⊕ (Bool ⊕ Unit))
abbrev Cable (q : ℕ) := Channel q → Bool

def portBit : Channel q := .inr (.inr (.inl false))
def cert : Channel q := .inr (.inr (.inl true))
def answer : Channel q := .inr (.inr (.inr ()))

def price (v : Cable q) : ℤ :=
  if v (.inr (.inl 0)) then (if v (.inr (.inl 1)) then -1 else 1) else 0

set_option maxHeartbeats 4000000 in
lemma price_bound (v : Cable q) : |price v| ≤ 1 := by
  unfold price
  split_ifs <;> decide

set_option maxHeartbeats 4000000 in
lemma price_of {v : Cable q} {a : ℤ} (ha : |a| ≤ 1)
    (h : ∀ i : Fin 2, v (.inr (.inl i)) = a.testBit i) : price v = a := by
  rw [price,h,h]
  rw [abs_le] at ha
  rcases (show a = -1 ∨ a = 0 ∨ a = 1 by omega) with rfl|rfl|rfl <;> decide

set_option maxHeartbeats 4000000 in
lemma cables (q : ℕ) : Nat.card (Cable q) = 2^(q+5) := by
  unfold Cable Channel
  rw [Nat.card_fun]
  simp only [Nat.card_eq_fintype_card,Fintype.card_bool,
    Fintype.card_unit,Fintype.card_sum,Fintype.card_fin]

namespace Display
variable {c : Codec α} {lab : α → Fin b → Bool} {wt : α → ℤ}
    (d : Display c lab wt (m+1) q)

def query (j : Fin (m+1)) : Channel q → Link c.idx (m+1)
  | .inl i => d.book.pred j i
  | .inr (.inl i) => d.sign i
  | .inr (.inr (.inl false)) => if h : j.val < b then d.out ⟨j,h⟩ else .inr (.inr false)
  | .inr (.inr (.inl true)) => d.guard
  | .inr (.inr (.inr ())) => .inr (.inl j)

def line (a : α) : Link c.idx (m+1) → Bool := fetch (c.val a) (d.path (c.val a))
def column (a : α) (j : Fin (m+1)) : Cable q := d.line a ∘ d.query j

def cell (i : Link c.idx (m+1)) (j : Fin (m+1)) (u : Bool) (v : Cable q) : Prop :=
  (∀ z, i = .inr (.inr z) → u = z) ∧
  (∀ t, i = d.query j t → u = v t) ∧
  v cert = true ∧ d.book.fn j (fun l => v (.inl l)) = v answer

set_option maxHeartbeats 4000000 in
lemma line_inj : Function.Injective d.line :=
  fun _ _ h => c.inj (funext fun i => congrFun h (.inl i))

set_option maxHeartbeats 4000000 in
lemma valid_cell (a : α) (i) (j) : d.cell i j (d.line a i) (d.column a j) := by
  refine ⟨?_,?_,(d.valid _).mpr ⟨a,rfl⟩,(d.unique _ _ |>.mpr rfl) j⟩
  · rintro z rfl
    rfl
  · rintro t rfl
    rfl

set_option maxHeartbeats 4000000 in
lemma column_price (hu : ∀ a, |wt a| ≤ 1) (a : α) (j) : price (d.column a j) = wt a :=
  price_of (hu a) (fun i => d.gives i a)

set_option maxHeartbeats 4000000 in
lemma column_bit (hb : b ≤ m+1) (a : α) (i : Fin b) :
    d.column a (Fin.castLE hb i) portBit = lab a i := by
  simp only [column,Function.comp_apply,portBit,query,Fin.val_castLE,i.isLt,dite_eq_left]
  exact d.shows i a

end Display

end SumProductProof.First

end
end
