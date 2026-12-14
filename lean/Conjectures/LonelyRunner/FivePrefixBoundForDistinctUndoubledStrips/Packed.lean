import Conjectures.LonelyRunner.FivePrefixBoundForDistinctUndoubledStrips.Compute
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

namespace Grid443
open Finset

abbrev F := ZMod 443
instance : Fact (Nat.Prime 443) := ⟨by decide +kernel⟩

def pack (f : F → ℕ) := ∑ x : F, 256 ^ x.val * f x

def byte (x i : ℕ) := (x >>> (8*i)) % 256

theorem byte_div (x i : ℕ) : byte x i = x / 256^i % 256 := by
  rw [byte, Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

theorem byte_add (x y i : ℕ) (h : ∀ j ≤ i, byte x j + byte y j < 256) :
    byte (x+y) i = byte x i + byte y i := by
  simp only [byte_div] at *
  have div (j : ℕ) (hj : j ≤ i) : (x+y) / 256^j = x / 256^j + y / 256^j := by
    induction j with
    | zero => simp
    | succ a ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, ih (by omega), Nat.add_div (by decide : 0 < 256),
        ite_eq_right (not_le.mpr (h a (by omega))), add_zero]
  rw [div i le_rfl, Nat.add_mod_of_add_mod_lt (h i le_rfl)]

theorem byte_sum {α : Type} (s : Finset α) (f : α → ℕ) (i : ℕ)
    (h : ∀ j ≤ i, ∑ a ∈ s, byte (f a) j < 256) :
    byte (∑ a ∈ s, f a) i = ∑ a ∈ s, byte (f a) i := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty => simp [byte]
  | @insert a s ha ih =>
    simp only [sum_insert ha] at h ⊢
    have eq (j) (hj : j ≤ i) := ih j (fun k hk =>
      (Nat.le_add_left _ _).trans_lt (h k (hk.trans hj)))
    rw [byte_add _ _ _ (fun j hj => by rw [eq j hj]; exact h j hj), eq i le_rfl]

theorem byte_pack (f : F → ℕ) (hf : ∀ x, f x < 256) (x : F) :
    byte (pack f) x.val = f x := by
  have single (y z : F) : byte (256 ^ y.val * f y) z.val = if y = z then f y else 0 := by
    rw [byte_div]
    rcases lt_trichotomy z.val y.val with h|h|h
    · rw [ite_eq_right (fun e => h.ne (congrArg ZMod.val e.symm))]
      have hd : 256^z.val * 256 ∣ 256^y.val * f y :=
        dvd_mul_of_dvd_left (by rw [← pow_succ]; exact Nat.pow_dvd_pow _ h) _
      rw [← Nat.mod_mul_right_div_self, Nat.mod_eq_zero_of_dvd hd, Nat.zero_div]
    · have e := ZMod.val_injective 443 h
      subst z
      rw [ite_eq_left rfl, Nat.mul_div_cancel_left _ (by positivity), Nat.mod_eq_of_lt (hf y)]
    · rw [ite_eq_right (fun e => h.ne (congrArg ZMod.val e))]
      have hh : 256^y.val * f y < 256^z.val :=
        (Nat.mul_lt_mul_of_pos_left (hf y) (by positivity)).trans_le
          (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) h)
      rw [Nat.div_eq_of_lt hh, Nat.zero_mod]
  unfold pack
  rw [byte_sum]
  · simp [single]
  · intro j hj
    have hh : (j : F).val = j := ZMod.val_cast_of_lt (hj.trans_lt x.val_lt)
    rw [← hh]
    simpa only [single, sum_ite_eq', mem_univ, ite_true] using hf (j : F)

theorem pack_const (m : ℕ) : pack (fun _ => m) = ones * m := by
  rw [pack, ← sum_mul]
  apply congrArg (· * m)
  have hn (n : ℕ) : 255 * (∑ i ∈ range n, (256:ℕ)^i) + 1 = 256^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, pow_succ]; nlinarith
  have eq : (∑ x : F, 256^x.val : ℕ) = ∑ i ∈ range 443, 256^i := by
    apply sum_bij (fun x _ => x.val)
    · exact fun x _ => mem_range.mpr x.val_lt
    · exact fun _ _ _ _ e => ZMod.val_injective 443 e
    · exact fun i hi => ⟨i, mem_univ _, ZMod.val_cast_of_lt (mem_range.mp hi)⟩
    · intros; rfl
  rw [eq]
  have ho : 255 * ones + 1 = 256^443 := by decide +kernel
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 255) (Nat.add_right_cancel ((hn 443).trans ho.symm))

theorem pack_lt {f : F → ℕ} (hf : ∀ i, f i ≤ 200) : pack f < bits := by
  calc
    pack f ≤ pack (fun _ => 200) := sum_le_sum fun x _ => Nat.mul_le_mul_left _ (hf x)
    _ < bits := by rw [pack_const]; decide +kernel

def mark (S : Finset F) (x : F) := if x ∈ S then 1 else 0
def code (S : Finset F) := pack (mark S)

theorem mark_le (S : Finset F) (x : F) : mark S x ≤ 1 := by
  unfold mark; split <;> decide

theorem code_lt (S : Finset F) : code S < 2^3544 :=
  by
    have h : bits < 2^3544 := by decide +kernel
    exact (pack_lt fun i => (mark_le S i).trans (by decide)).trans h

theorem byte_code (S : Finset F) (x : F) : byte (code S) x.val = mark S x :=
  byte_pack _ (fun y => (mark_le S y).trans_lt (by decide)) x

theorem above_word {x y z n k : ℕ} (hx : x < 2^n) (hy : y < 2^n) (hz : z < 2^n)
    (hk : ¬ k < n) : (x ||| y).testBit k = z.testBit k := by
  have le := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_lt hk)
  rw [Nat.testBit_lt_two_pow ((Nat.or_lt_two_pow hx hy).trans_le le),
      Nat.testBit_lt_two_pow (hz.trans_le le)]

theorem code_union (S T : Finset F) :
    Nat.lor (code S) (code T) = code (S ∪ T) := by
  rw [Nat.lor_eq]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 3544
  · let x : F := ↑(k/8)
    have hx : x.val = k/8 := ZMod.val_cast_of_lt (by omega)
    have eq : byte (code S ||| code T) x.val = byte (code (S ∪ T)) x.val := by
      have aux (a b i : ℕ) : byte (a ||| b) i = byte a i ||| byte b i := by
        unfold byte
        rw [Nat.shiftRight_or_distrib]
        exact Nat.or_mod_two_pow (n:=8)
      rw [aux, byte_code, byte_code, byte_code]
      simp only [mark, mem_union]
      split_ifs <;> first | rfl | tauto
    have e := congrArg (fun t : ℕ => t.testBit (k % 8)) eq
    have ht (n : ℕ) : (byte n x.val).testBit (k % 8) = n.testBit k := by
      change ((n >>> (8*x.val)) % 2^8).testBit (k % 8) = _
      rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega : k % 8 < 8), Bool.true_and,
          Nat.testBit_shiftRight, hx, Nat.div_add_mod]
    exact (ht _).symm.trans (e.trans (ht _))
  · exact above_word (code_lt S) (code_lt T) (code_lt (S ∪ T)) hk

theorem card_code (S : Finset F) (hs : S.card < 255) : code S % 255 = S.card := by
  have h : code S ≡ (∑ x : F, mark S x) [MOD 255] := by
    unfold code pack
    apply Nat.ModEq.sum
    intro x _
    have e := (Nat.ModEq.pow x.val (show 256 ≡ 1 [MOD 255] by decide)).mul_right (mark S x)
    simpa only [one_pow, one_mul] using e
  have eq : (∑ x : F, mark S x) = S.card := by
    simp [mark]
  rw [eq] at h
  exact Eq.trans h (Nat.mod_eq_of_lt hs)
end Grid443
