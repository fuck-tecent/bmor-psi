import Mathlib
import Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80.Framework

/-
A change of binary coordinates defines exit involutions and exceptional slices.
-/

section

open Finset
namespace E611
namespace Gadget

noncomputable section

abbrev width (n : ℕ) := 2*n + 1
def digits (n : ℕ) := 10*n
def sizeCheck (d n : ℕ) := 64*d + width n * (2 * digits n)
def cost (d n : ℕ) := width n + (width n * digits n + width n * sizeCheck d n)

abbrev BitIdx (n : ℕ) := Fin (width n)
abbrev Code (n : ℕ) := Bits (width n)
abbrev Table (n : ℕ) := BitIdx n → Bool → Bits (digits n)
abbrev Spare (n : ℕ) := BitIdx n → Bits (digits n)
abbrev Checks (d n : ℕ) := BitIdx n → Bits (sizeCheck d n)
abbrev Letter (d n : ℕ) := Code n × Spare n × Checks d n
abbrev Pair (d n : ℕ) := Table n × Letter d n

variable {d n : ℕ}

theorem size_letter (d n : ℕ) : Nat.card (Letter d n) = 2 ^ cost d n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod]
  simp only [Code, Spare, Checks, BitIdx, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
  simp only [cost, pow_add, pow_mul, Nat.mul_comm (width n)]

private theorem stamp_fits (d n : ℕ) :
    Fintype.card (Kind d × Table n) ≤ Fintype.card (Bits (sizeCheck d n)) := by
  have hk : Fintype.card (Kind d) ≤ 2^(64*d) := by
    simp only [Kind, Sheet, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    apply le_trans _ (Nat.lt_two_pow_self (n := 64*d)).le
    omega
  have ht : Fintype.card (Table n) = 2^(width n * (2 * digits n)) := by
    simp only [Table, BitIdx, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [Nat.mul_comm (width n), Nat.mul_comm 2 (digits n), pow_mul, pow_mul]
  rw [Fintype.card_prod, ht, card_bits, sizeCheck, pow_add]
  exact Nat.mul_le_mul_right _ hk

def stamp (d n : ℕ) : (Kind d × Table n) ↪ Bits (sizeCheck d n) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (stamp_fits d n))

def mix {k : ℕ} (a b : Bits k) : Bits k := fun i => Bool.xor (a i) (b i)

theorem mix_twice {k : ℕ} (a b : Bits k) : mix (mix a b) b = a := by
  funext i
  unfold mix
  cases a i <;> cases b i <;> rfl

theorem mix_inj {k : ℕ} (a : Bits k) : Function.Injective (mix a) := by
  intro x y h
  funext i
  have aux : ∀ a b c : Bool, Bool.xor a b = Bool.xor a c → b = c := by decide
  exact aux (a i) (x i) (y i) (congrFun h i)

private theorem code_size (n : ℕ) : Fintype.card (Fin (4 ^ n)) = Fintype.card (Bits (2*n)) := by
  rw [Fintype.card_fin, card_bits, pow_mul]
  rfl

def offset (n : ℕ) (r : Fin (4^n)) : Code n :=
  Fin.cons true (Fintype.equivOfCardEq (code_size n) r)

theorem offset_inj (n : ℕ) : Function.Injective (offset n) := by
  intro r s h
  apply (Fintype.equivOfCardEq (code_size n)).injective
  funext i
  have e := congrFun h i.succ
  simpa only [offset, Fin.cons_succ] using e

theorem mix_offset_ne (v : Code n) (r : Fin (4^n)) : mix v (offset n r) ≠ v := by
  intro h
  have e : Bool.xor (v 0) true = v 0 := congrFun h 0
  exact (show ∀ b : Bool, Bool.xor b true ≠ b by decide) (v 0) e

def tableOf (p : Pair d n) : Table n :=
  fun i b => if b = p.2.1 i then p.2.2.1 i else p.1 i b

def save (p : Pair d n) : Spare n := fun i => p.1 i (p.2.1 i)

def draw (D : Table n) (F : Spare n) (v : Code n) : Table n :=
  fun i b => if b = v i then F i else D i b

def adjust (g : Bits (sizeCheck d n)) (v : Code n) (R : Checks d n) : Checks d n :=
  fun i => if v i then mix (R i) g else R i

theorem adjust_twice (g : Bits (sizeCheck d n)) (v : Code n) (R : Checks d n) :
    adjust g v (adjust g v R) = R := by
  funext i
  simp only [adjust]
  split
  · exact mix_twice _ _
  · rfl

def pads (t : Kind d) (p : Pair d n) : Checks d n :=
  adjust (stamp d n (t,tableOf p)) p.2.1 p.2.2.2

def showAt (t : Kind d) (D : Table n) (R : Checks d n) (v : Code n) : Letter d n :=
  (v, fun i => D i (v i), adjust (stamp d n (t,D)) v R)

def move (t : Kind d) (p : Pair d n) (v : Code n) : Pair d n :=
  (draw (tableOf p) (save p) v, showAt t (tableOf p) (pads t p) v)

theorem table_move (t : Kind d) (p : Pair d n) (v : Code n) :
    tableOf (move t p v) = tableOf p := by
  funext i b
  change (if b = v i then tableOf p i (v i) else draw (tableOf p) (save p) v i b) = _
  by_cases h : b = v i <;> simp only [draw, h, ite_true, ite_false]

theorem save_move (t : Kind d) (p : Pair d n) (v : Code n) :
    save (move t p v) = save p := by
  funext i
  change draw (tableOf p) (save p) v i (v i) = _
  simp only [draw, ite_true]

theorem pads_move (t : Kind d) (p : Pair d n) (v : Code n) :
    pads t (move t p v) = pads t p := by
  unfold pads
  rw [table_move]
  exact adjust_twice (stamp d n (t,tableOf p)) v (pads t p)

theorem show_self (t : Kind d) (p : Pair d n) :
    showAt t (tableOf p) (pads t p) p.2.1 = p.2 := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    change tableOf p i (p.2.1 i) = _
    simp only [tableOf, ite_true]
  · exact adjust_twice (stamp d n (t,tableOf p)) p.2.1 p.2.2.2

theorem move_self (t : Kind d) (p : Pair d n) : move t p p.2.1 = p := by
  refine Prod.ext ?_ (show_self t p)
  funext i b
  change draw (tableOf p) (save p) p.2.1 i b = _
  by_cases h : b = p.2.1 i <;> simp only [draw, save, tableOf, h, ite_true, ite_false]

def shift (t : Kind d) (r : Fin (4^n)) (p : Pair d n) : Pair d n :=
  move t p (mix p.2.1 (offset n r))

theorem shift_twice (t : Kind d) (r : Fin (4^n)) : Function.Involutive (shift t r) := by
  intro p
  let v := mix p.2.1 (offset n r)
  change move t (move t p v) (mix (mix p.2.1 (offset n r)) (offset n r)) = _
  rw [mix_twice]
  change (draw (tableOf (move t p v)) (save (move t p v)) p.2.1,
    showAt t (tableOf (move t p v)) (pads t (move t p v)) p.2.1) = p
  rw [table_move, save_move, pads_move]
  exact move_self t p

theorem shift_ne (t : Kind d) (p : Pair d n) (r : Fin (4^n)) :
    (shift t r p).2 ≠ p.2 := fun h => mix_offset_ne p.2.1 r (congrArg Prod.fst h)

theorem shift_inj (t : Kind d) (p : Pair d n) :
    Function.Injective fun r => (shift t r p).2 := by
  intro r s h
  exact offset_inj n (mix_inj p.2.1 (congrArg Prod.fst h))

end
end Gadget
end E611

end

section

open Finset
namespace E611
namespace Gadget

noncomputable section
variable {d n : ℕ}

def offers (t : Kind d) (p : Pair d n) : Finset (Letter d n) :=
  univ.image (showAt t (tableOf p) (pads t p))

theorem offers_card (t : Kind d) (p : Pair d n) : (offers t p).card ≤ 2 * 4^n := by
  calc
    _ ≤ Fintype.card (Code n) := card_image_le.trans_eq (card_univ)
    _ = _ := by rw [card_bits, width, pow_succ, pow_mul, Nat.mul_comm]; rfl

theorem self_mem (t : Kind d) (p : Pair d n) : p.2 ∈ offers t p :=
  mem_image.mpr ⟨p.2.1, mem_univ _, show_self t p⟩

theorem offers_shift (t : Kind d) (p : Pair d n) (r : Fin (4^n)) :
    offers t (shift t r p) = offers t p := by
  unfold offers shift
  rw [table_move, pads_move]

theorem shift_mem (t : Kind d) (p : Pair d n) (r : Fin (4^n)) :
    (shift t r p).2 ∈ offers t p := by
  rw [← offers_shift t p r]
  exact self_mem _ _

private theorem distinguish {v w : Code n} (h : v ≠ w) : ∃ i, v i ≠ w i := by
  by_contra! e
  exact h (funext e)

private theorem recover {g k : Bits (sizeCheck d n)} {R S : Checks d n}
    {v w : Code n} (hne : v ≠ w)
    (hv : adjust g v R = adjust k v S) (hw : adjust g w R = adjust k w S) :
    g = k := by
  obtain ⟨i, hi⟩ := distinguish hne
  have a := congrFun hv i
  have b := congrFun hw i
  cases av : v i <;> cases aw : w i <;> simp [av, aw, adjust] at hi a b
  · rw [a] at b
    exact mix_inj _ b
  · rw [b] at a
    exact mix_inj _ a

private theorem read_offer {t : Kind d} {p : Pair d n} {a : Letter d n}
    (ha : a ∈ offers t p) : showAt t (tableOf p) (pads t p) a.1 = a := by
  obtain ⟨v, _, rfl⟩ := mem_image.mp ha
  rfl

private theorem shared {t u : Kind d} {p q : Pair d n} {a b : Letter d n}
    (ha : a ∈ offers t p) (ha' : a ∈ offers u q)
    (hb : b ∈ offers t p) (hb' : b ∈ offers u q) (hne : a ≠ b) :
    t = u ∧ tableOf p = tableOf q ∧ pads t p = pads u q := by
  have hab : a.1 ≠ b.1 := by
    intro e
    apply hne
    exact (read_offer ha).symm.trans ((congrArg (showAt t (tableOf p) (pads t p)) e).trans
      (read_offer hb))
  let g := stamp d n (t,tableOf p)
  let k := stamp d n (u,tableOf q)
  have h1 : adjust g a.1 (pads t p) = adjust k a.1 (pads u q) :=
    congrArg (fun l => l.2.2) ((read_offer ha).trans (read_offer ha').symm)
  have h2 : adjust g b.1 (pads t p) = adjust k b.1 (pads u q) :=
    congrArg (fun l => l.2.2) ((read_offer hb).trans (read_offer hb').symm)
  have e := recover hab h1 h2
  have eq := (stamp d n).injective e
  refine ⟨congrArg Prod.fst eq, congrArg Prod.snd eq, ?_⟩
  rw [e] at h1
  have h3 := congrArg (adjust k a.1) h1
  rwa [adjust_twice, adjust_twice] at h3

theorem unique_offers {t u : Kind d} {p q : Pair d n} {a b : Letter d n}
    (ha : a ∈ offers t p) (ha' : a ∈ offers u q)
    (hb : b ∈ offers t p) (hb' : b ∈ offers u q) (hne : a ≠ b) :
    offers t p = offers u q := by
  obtain ⟨e, f, g⟩ := shared ha ha' hb hb' hne
  unfold offers
  rw [g, f, e]

theorem distinct_offers {t u : Kind d} (p q : Pair d n) (h : t ≠ u) :
    offers t p ≠ offers u q := by
  intro e
  let l := showAt t (tableOf p) (pads t p)
  have hl (v : Code n) : l v ∈ offers t p := mem_image.mpr ⟨v, mem_univ _, rfl⟩
  have hr (v : Code n) : l v ∈ offers u q := e ▸ hl v
  have hne : l (fun _ => true) ≠ l (fun _ => false) := by
    intro f
    have bad : true = false := congrFun (congrArg Prod.fst f) 0
    contradiction
  exact h (shared (hl _) (hr _) (hl _) (hr _) hne).1

theorem hits_other {t : Kind d} {p : Pair d n} {a : Letter d n}
    (ha : a ∈ offers t p) (hne : a ≠ p.2) :
    ∃ i, p.1 i (a.1 i) = a.2.1 i := by
  obtain ⟨v, _, rfl⟩ := mem_image.mp ha
  have hv : v ≠ p.2.1 := by
    intro e
    apply hne
    rw [e, show_self]
  obtain ⟨i, hi⟩ := distinguish hv
  refine ⟨i, ?_⟩
  change p.1 i (v i) = tableOf p i (v i)
  rw [tableOf, ite_eq_right hi]

end
end Gadget
end E611

end

section

open Finset
namespace E611
namespace Gadget

abbrev Letters (d J m : ℕ) (i : Fin m) := Letter d (J + i.val)
abbrev Place (n : ℕ) := BitIdx n × Bool × Fin (digits n)

structure Window (n H : ℕ) where
  loc : Place n ↪ Fin H
  low : ∀ a, 4^n / 2 ≤ (loc a).val
  high : ∀ a, (loc a).val < 4^n

abbrev Layout (J m : ℕ) := ∀ i : Fin m, Window (J + i.val) (height J m)

variable {d n J m : ℕ}

private theorem power_room (hn : 20 ≤ n) : 4000 * n^4 ≤ 4^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h := Nat.pow_le_pow_left (show 4 * (n+1) ≤ 5*n by omega) 4
    rw [mul_pow, mul_pow] at h
    norm_num at h
    rw [pow_succ 4 n]
    omega

private theorem letter_room (hn : 20 ≤ n) (hd : 64*d ≤ n) {k : ℕ} (hk : k ≤ n+1) :
    cost d k ≤ 1000 * n^3 := by
  have hw : width k ≤ 4*n := by unfold width; omega
  have hb : digits k ≤ 20*n := by unfold digits; omega
  have h12 : n ≤ n^2 := by nlinarith
  have h23 : n^2 ≤ n^3 := by nlinarith [Nat.mul_le_mul_left n h12]
  have hs : sizeCheck d k ≤ 161*n^2 := by
    calc
      _ ≤ n + 4*n * (2 * (20*n)) := by unfold sizeCheck; gcongr
      _ ≤ _ := by nlinarith
  calc
    _ ≤ 4*n + (4*n * (20*n) + 4*n * (161*n^2)) := by unfold cost; gcongr
    _ ≤ _ := by nlinarith

theorem budget (hJ : 20 + 64*d ≤ J) (i : Fin m) :
    (∏ j ∈ univ.filter (fun j : Fin m => j.val ≤ i.val+1),
      Nat.card (Letters d J m j)) ≤ 2^(unitSize J i.val / 2) := by
  let S := univ.filter (fun j : Fin m => j.val ≤ i.val+1)
  let n := J + i.val
  have hn : 20 ≤ n := by dsimp [n]; omega
  have hd : 64*d ≤ n := by dsimp [n]; omega
  have hS : S.card ≤ 2*n := by
    have sub : S.image Fin.val ⊆ range (2*n) := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      have hk' := (mem_filter.mp hk).2
      rw [mem_range]
      dsimp [n]
      omega
    have h := card_le_card sub
    rwa [card_image_of_injective _ Fin.val_injective, card_range] at h
  calc
    _ ≤ ∏ _j ∈ S, 2^(1000*n^3) := by
      apply prod_le_prod
      intro j hj
      rw [size_letter]
      apply Nat.pow_le_pow_right (by decide)
      have hj' := (mem_filter.mp hj).2
      apply letter_room hn hd
      dsimp [n]
      omega
    _ = 2^(1000*n^3 * S.card) := by rw [prod_const, ← pow_mul]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      calc
        _ ≤ 1000*n^3 * (2*n) * 2 := by gcongr
        _ = 4000 * n^4 := by ring
        _ ≤ _ := power_room hn

private theorem place_fits (hn : 20 ≤ n) : Fintype.card (Place n) ≤ 4^n / 2 := by
  simp only [Place, BitIdx, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have hw : width n ≤ 4*n := by unfold width; omega
  have h24 : n^2 ≤ n^4 := Nat.pow_le_pow_right (by omega) (by decide)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  calc
    _ ≤ 4*n * (2 * (10*n)) * 2 := by unfold digits; gcongr
    _ ≤ 4000 * n^4 := by nlinarith
    _ ≤ _ := power_room hn

theorem layout_exists (hJ : 20 ≤ J) (m : ℕ) : Nonempty (Layout J m) := by
  refine ⟨fun i => ?_⟩
  let n := J + i.val
  have hn : 20 ≤ n := by dsimp [n]; omega
  have hH : 4^n ≤ height J m := by
    have h : 4^n ≤ 4^(J+m) := Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega)
    have hp : 0 < (4:ℕ)^(J+m) := by positivity
    unfold height unitSize
    omega
  let f : Place n ↪ Fin (4^n / 2) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin]
      exact place_fits hn))
  let g : Place n → Fin (height J m) :=
    fun a => ⟨4^n / 2 + (f a).val, by have := (f a).isLt; omega⟩
  have hg : Function.Injective g := by
    intro a b h
    apply f.injective
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val h)
  refine ⟨⟨g, hg⟩, ?_, ?_⟩
  · intro a
    exact Nat.le_add_right _ _
  · intro a
    change 4^n / 2 + (f a).val < 4^n
    have := (f a).isLt
    omega

end Gadget
end E611

open Finset
namespace E611
namespace Gadget

noncomputable section
variable {n d H k : ℕ}

private def writeBits {A : Type} (f : A ↪ Fin H) (x : Bits H) (v : A → Bool) :
    Bits H := by
  classical
  exact fun i => if h : ∃ a, f a = i then v h.choose else x i

private theorem write_on {A : Type} (f : A ↪ Fin H) (x : Bits H) (v : A → Bool) (a : A) :
    writeBits f x v (f a) = v a := by
  have h : ∃ b, f b = f a := ⟨a, rfl⟩
  rw [writeBits, dite_eq_left h, f.injective h.choose_spec]

private theorem write_off {A : Type} (f : A ↪ Fin H) (x : Bits H) (v : A → Bool)
    {i : Fin H} (h : ¬ ∃ a, f a = i) : writeBits f x v i = x i := by
  rw [writeBits, dite_eq_right h]

private def fiber (f : Fin k ↪ Fin H) (v : Bits k) : Finset (Bits H) :=
  univ.filter fun x => (fun j => x (f j)) = v

private theorem fiber_count (f : Fin k ↪ Fin H) (v : Bits k) :
    (fiber f v).card * 2^k ≤ 2^H := by
  let S := fiber f v
  let put : (↥S × Bits k) → Bits H := fun p => writeBits f p.1.1 p.2
  have hi : Function.Injective put := by
    rintro ⟨⟨x,hx⟩,y⟩ ⟨⟨z,hz⟩,w⟩ e
    change writeBits f x y = writeBits f z w at e
    have ex : (fun j => x (f j)) = v := (mem_filter.mp hx).2
    have ez : (fun j => z (f j)) = v := (mem_filter.mp hz).2
    refine Prod.ext (Subtype.ext ?_) ?_
    · change x = z
      funext i
      by_cases h : ∃ a, f a = i
      · obtain ⟨a,rfl⟩ := h
        exact congrFun (ex.trans ez.symm) a
      · have h' := congrFun e i
        rwa [write_off f x y h, write_off f z w h] at h'
    · change y = w
      funext a
      have h' := congrFun e (f a)
      rwa [write_on, write_on] at h'
  have h := Fintype.card_le_of_injective put hi
  rwa [Fintype.card_prod, Fintype.card_coe, card_bits, card_bits] at h

def cut (k : ℕ) (x s : Bits H) : Bits H :=
  fun i => if i.val < k then x i else s i

theorem cut_eq {x y s t : Bits H} (hxy : Agree k x y) (hst : s = t) :
    cut k x s = cut k y t := by
  subst t
  funext i
  unfold cut
  split
  · exact hxy i ‹_›
  · rfl

namespace Window

variable (W : Window n H)

def read (x : Bits H) : Table n := fun i b j => x (W.loc (i,b,j))

theorem read_eq {x y : Bits H} (h : Agree (4^n) x y) : W.read x = W.read y := by
  funext i b j
  exact h _ (W.high (i,b,j))

def write (x : Bits H) (D : Table n) : Bits H :=
  writeBits W.loc x (fun a => D a.1 a.2.1 a.2.2)

theorem read_write (x : Bits H) (D : Table n) : W.read (W.write x D) = D := by
  funext i b j
  exact write_on W.loc x (fun a => D a.1 a.2.1 a.2.2) (i,b,j)

theorem agree_write (hk : 4^n ≤ k) (x s : Bits H) (D : Table n) :
    Agree (4^n / 2) (W.write (cut k x s) D) x := by
  intro i hi
  have hout : ¬ ∃ a, W.loc a = i := by
    rintro ⟨a,rfl⟩
    exact (W.low a).not_gt hi
  rw [write, write_off _ _ _ hout, cut, ite_eq_left (by omega : i.val < k)]

theorem restore (x s : Bits H) (D : Table n) :
    W.write (cut k (W.write (cut k x s) D) (cut k s x)) (W.read x) = x := by
  funext i
  by_cases h : ∃ a, W.loc a = i
  · obtain ⟨a,rfl⟩ := h
    rw [write, write_on]
    rfl
  · rw [write, write_off _ _ _ h]
    by_cases hi : i.val < k
    · rw [cut, ite_eq_left hi, write, write_off _ _ _ h, cut, ite_eq_left hi]
    · rw [cut, ite_eq_right hi, cut, ite_eq_right hi]

theorem restore_aux (hk : 4^n ≤ k) (x s : Bits H) (D : Table n) :
    cut k (cut k s x) (W.write (cut k x s) D) = s := by
  funext i
  by_cases hi : i.val < k
  · rw [cut, ite_eq_left hi, cut, ite_eq_left hi]
  · have h : ¬ ∃ a, W.loc a = i := by
      rintro ⟨a,rfl⟩
      exact hi ((W.high a).trans_le hk)
    rw [cut, ite_eq_right hi, write, write_off _ _ _ h, cut, ite_eq_right hi]

private def digitPos (i : BitIdx n) (b : Bool) : Fin (digits n) ↪ Fin H :=
  ⟨fun j => W.loc (i,b,j), by
    intro j k e
    exact congrArg (fun a : Place n => a.2.2) (W.loc.injective e)⟩

def slice (a : Letter d n) : Finset (Bits H) :=
  univ.biUnion (fun i => fiber (W.digitPos i (a.1 i)) (a.2.1 i))

theorem mem_slice {a : Letter d n} {x : Bits H} :
    x ∈ W.slice a ↔ ∃ i, W.read x i (a.1 i) = a.2.1 i := by
  simp only [slice, mem_biUnion, mem_univ, true_and, fiber, mem_filter]
  rfl

theorem slice_count (a : Letter d n) : (W.slice a).card * 2^digits n ≤ width n * 2^H := by
  let g := fun i => fiber (W.digitPos i (a.1 i)) (a.2.1 i)
  calc
    _ ≤ (∑ i, (g i).card) * 2^digits n := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ i, (g i).card * 2^digits n := sum_mul _ _ _
    _ ≤ ∑ _i : BitIdx n, 2^H := sum_le_sum fun _ _ => fiber_count _ _
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

theorem slice_bound {J i : ℕ} (hn : n = J+i) (a : Letter d n) :
    ((W.slice a).card : ℝ) ≤ small J i * 2^H := by
  subst n
  have hc : ((W.slice a).card : ℝ) * 2^digits (J+i) ≤ (width (J+i) : ℝ) * 2^H := by
    exact_mod_cast W.slice_count a
  rw [small, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  unfold width digits at hc
  push_cast at hc
  exact hc

end Window
end
end Gadget
end E611

end

section

namespace E611
namespace Gadget

noncomputable section

abbrev Full (d J m : ℕ) := Master J (Letters d J m)

variable {d J m : ℕ}

private theorem next_le (J a : ℕ) : 4^(J+a) ≤ unitSize J (a+1) :=
  Nat.pow_le_pow_right (by decide) (by omega)

private theorem room_before (J : ℕ) {a b : ℕ} (h : a < b) :
    unitSize J a ≤ 4^(J+b) / 2 := by
  have e : 4^(J+a+1) ≤ (4:ℕ)^(J+b) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at e
  unfold unitSize
  omega

variable (A : Layout J m)

def localAt (i : Fin m) (x : Full d J m) : Pair d (J+i.val) :=
  ((A i).read x.1.1, x.1.2 i)

def act (t : Kind d) (i : Fin m) (r : Exit J i) (x : Full d J m) : Full d J m :=
  let p := shift t r (localAt A i x)
  let k := unitSize J (i.val+1)
  (((A i).write (cut k x.1.1 (x.2 i)) p.1, Function.update x.1.2 i p.2),
    Function.update x.2 i (cut k (x.2 i) x.1.1))

theorem local_act (t : Kind d) (i : Fin m) (r : Exit J i) (x : Full d J m) :
    localAt A i (act A t i r x) = shift t r (localAt A i x) := by
  let p := shift t r (localAt A i x)
  let k := unitSize J (i.val+1)
  change ((A i).read ((A i).write (cut k x.1.1 (x.2 i)) p.1),
    Function.update x.1.2 i p.2 i) = p
  rw [Window.read_write, Function.update_self]

theorem act_here (t : Kind d) (i : Fin m) (r : Exit J i) (x : Full d J m) :
    (act A t i r x).1.2 i = (shift t r (localAt A i x)).2 :=
  congrArg Prod.snd (local_act A t i r x)

theorem act_else (t : Kind d) (i : Fin m) (r : Exit J i) (x : Full d J m) (j : Fin m)
    (h : j ≠ i) : (act A t i r x).1.2 j = x.1.2 j :=
  Function.update_of_ne h _ _

theorem act_twice (t : Kind d) (i : Fin m) (r : Exit J i) : Function.Involutive (act A t i r) := by
  intro x
  let p := shift t r (localAt A i x)
  let k := unitSize J (i.val+1)
  have h : (act A t i r x).2 i = cut k (x.2 i) x.1.1 := Function.update_self _ _ _
  rw [act, local_act, shift_twice t r (localAt A i x), h]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · exact (A i).restore (k := k) x.1.1 (x.2 i) p.1
  · change Function.update (Function.update x.1.2 i p.2) i (x.1.2 i) = x.1.2
    rw [Function.update_idem, Function.update_eq_self]
  · change Function.update (Function.update x.2 i (cut k (x.2 i) x.1.1)) i
      (cut k (cut k (x.2 i) x.1.1) ((A i).write (cut k x.1.1 (x.2 i)) p.1)) = x.2
    rw [Function.update_idem, Window.restore_aux _ (next_le J i.val), Function.update_eq_self]

def turn (t : Kind d) (i : Fin m) (r : Exit J i) : Equiv.Perm (Full d J m) :=
  Function.Involutive.toPerm _ (act_twice A t i r)

theorem act_agree (t : Kind d) (i : Fin m) (r : Exit J i) (x : Full d J m) :
    Agree (4^(J+i.val) / 2) (act A t i r x).1.1 x.1.1 :=
  (A i).agree_write (next_le J i.val) x.1.1 (x.2 i) (shift t r (localAt A i x)).1

theorem act_preserve (t : Kind d) (i : Fin m) (r : Exit J i) (x : Full d J m)
    (j : Fin m) (h : j.val+2 ≤ i.val) : Earlier j (act A t i r x) x := by
  refine ⟨(act_agree A t i r x).mono (room_before J (by omega)), ?_, ?_⟩
  · intro a ha
    exact act_else A t i r x a (by omega)
  · exact Function.update_of_ne (by omega : j ≠ i) _ _

theorem act_offers (t : Kind d) (i : Fin m) (r : Exit J i) (x : Full d J m)
    (j : Fin m) (h : j ≤ i) :
    offers t (localAt A j (act A t i r x)) = offers t (localAt A j x) := by
  rcases h.eq_or_lt with e | e
  · subst j
    rw [local_act]
    exact offers_shift t (localAt A i x) r
  · have hh : Agree (4^(J+j.val)) (act A t i r x).1.1 x.1.1 :=
      (act_agree A t i r x).mono (room_before J e)
    have hl : localAt A j (act A t i r x) = localAt A j x :=
      Prod.ext ((A j).read_eq hh) (act_else A t i r x j e.ne)
    rw [hl]

theorem act_avoid (t : Kind d) (i : Fin m) (r : Exit J i) (x : Full d J m)
    (j : Fin m) (h : j ≤ i) (a : Letter d (J+j.val)) (ha : a ∈ offers t (localAt A j x))
    (hne : a ≠ (act A t i r x).1.2 j) : (act A t i r x).1.1 ∈ (A j).slice a := by
  rw [← act_offers A t i r x j h] at ha
  exact (A j).mem_slice.mpr (hits_other ha hne)

theorem act_determined (t : Kind d) (i : Fin m) (r : Exit J i)
    (x y : Full d J m) (h : Earlier i x y) :
    (act A t i r x).1.1 = (act A t i r y).1.1 ∧
    Key i (act A t i r x).1.2 (act A t i r y).1.2 := by
  have he : localAt A i x = localAt A i y :=
    Prod.ext ((A i).read_eq (h.1.mono (next_le J i.val))) (h.2.1 i (by omega))
  constructor
  · simp only [act, he, cut_eq h.1 h.2.2]
  · intro j hj
    by_cases hji : j = i
    · subst j
      rw [act_here, act_here, he]
    · rw [act_else A t i r x j hji, act_else A t i r y j hji]
      exact h.2.1 j hj

def device (d : ℕ) : Device J m d (Letters d J m) where
  turn := turn A
  slice i := (A i).slice
  block t x i := offers t (localAt A i x)
  slice_card i a := (A i).slice_bound rfl a
  slice_whole i a x y hx h := by
    rw [Window.mem_slice] at hx ⊢
    rw [← (A i).read_eq h]
    exact hx
  block_card t x i := offers_card t (localAt A i x)
  block_diff _ _ x y i h := distinct_offers (localAt A i x) (localAt A i y) h
  block_unique _ _ _ _ _ _ _ := unique_offers
  stay_mem t x i := self_mem t (localAt A i x)
  turn_mem t x i r := by
    change (act A t i r x).1.2 i ∈ _
    rw [act_here]
    exact shift_mem _ _ _
  turn_ne t x i r := by
    change (act A t i r x).1.2 i ≠ _
    rw [act_here]
    exact shift_ne t (localAt A i x) r
  turn_inj t x i := by
    intro r s e
    change (act A t i r x).1.2 i = (act A t i s x).1.2 i at e
    rw [act_here, act_here] at e
    exact shift_inj t (localAt A i x) e
  turn_else t x i r := act_else A t i r x
  avoid t x i r := act_avoid A t i r x
  preserve t x i r := act_preserve A t i r x
  determined t i r := act_determined A t i r

end
end Gadget

theorem hasDevice : HasDevice := by
  intro d
  refine ⟨20 + 64*d, ?_⟩
  intro J hJ m
  obtain ⟨A⟩ := Gadget.layout_exists (by omega : 20 ≤ J) m
  exact ⟨Gadget.Letters d J m, fun _ => inferInstance, fun _ => inferInstance,
    ⟨Gadget.device A d⟩, Gadget.budget hJ⟩

end E611

end
