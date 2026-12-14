import Mathlib.Data.List.Basic
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Pack.Basic (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Pack

def pk (W : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => a + 2 ^ W * pk W as

def Fits (W : ℕ) (as : List ℕ) : Prop := ∀ a ∈ as, a < 2 ^ W

@[simp] lemma pk_nil (W : ℕ) : pk W [] = 0 := rfl

@[simp] lemma pk_cons (W a : ℕ) (as : List ℕ) : pk W (a :: as) = a + 2 ^ W * pk W as := rfl

lemma fits_cons {W a : ℕ} {as : List ℕ} : Fits W (a :: as) ↔ a < 2 ^ W ∧ Fits W as := by
  simp [Fits]

lemma pk_lt {W : ℕ} : ∀ {as : List ℕ}, Fits W as → pk W as < 2 ^ (W * as.length)
  | [], _ => by simp
  | a :: as, h => by
    rw [fits_cons] at h
    have ih := pk_lt h.2
    simp only [pk_cons, List.length_cons, Nat.mul_succ, pow_add]
    have : pk W as + 1 ≤ 2 ^ (W * as.length) := ih
    nlinarith [h.1, Nat.one_le_two_pow (n := W)]

def addL : List ℕ → List ℕ → List ℕ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: addL as bs

lemma pk_addL (W : ℕ) : ∀ as bs, pk W (addL as bs) = pk W as + pk W bs
  | [], bs => by simp [addL]
  | a :: as, [] => by simp [addL]
  | a :: as, b :: bs => by simp only [addL, pk_cons, pk_addL W as bs]; ring

lemma pk_smul (W c : ℕ) : ∀ as, c * pk W as = pk W (as.map (c * ·))
  | [] => by simp
  | a :: as => by simp only [pk_cons, List.map_cons, ← pk_smul W c as]; ring

lemma pk_shift (W : ℕ) (as : List ℕ) : ∀ t, 2 ^ (W * t) * pk W as = pk W (List.replicate t 0 ++ as)
  | 0 => by simp
  | t + 1 => by
    rw [List.replicate_succ, List.cons_append, pk_cons, ← pk_shift W as t, Nat.mul_succ, pow_add]
    ring

lemma mod_mul_split {a B x M : ℕ} (ha : a < B) (hM : 0 < M) :
    (a + B * x) % (B * M) = a + B * (x % M) := by
  conv_lhs => rw [← Nat.mod_add_div x M]
  rw [show a + B * (x % M + M * (x / M)) = (a + B * (x % M)) + (B * M) * (x / M) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have h1 := Nat.mod_lt x hM
  have h2 : a + B * (x % M) < B + B * (x % M) := by omega
  have h3 : B + B * (x % M) = B * (x % M + 1) := by ring
  have h4 : B * (x % M + 1) ≤ B * M := Nat.mul_le_mul_left _ h1
  omega

lemma pk_mod {W : ℕ} : ∀ {as : List ℕ}, Fits W as → ∀ n, pk W as % 2 ^ (W * n) = pk W (as.take n)
  | [], _, n => by simp
  | a :: as, h, 0 => by simp [Nat.mod_one]
  | a :: as, h, n + 1 => by
    rw [fits_cons] at h
    rw [List.take_succ_cons, pk_cons, pk_cons, ← pk_mod h.2 n, Nat.mul_succ, pow_add,
      mul_comm (2 ^ (W * n)) (2 ^ W)]
    exact mod_mul_split h.1 (Nat.two_pow_pos _)

lemma pk_div {W : ℕ} : ∀ {as : List ℕ}, Fits W as → ∀ n, pk W as / 2 ^ (W * n) = pk W (as.drop n)
  | as, _, 0 => by simp
  | [], _, n + 1 => by simp
  | a :: as, h, n + 1 => by
    rw [fits_cons] at h
    rw [List.drop_succ_cons, ← pk_div h.2 n, pk_cons, Nat.mul_succ, pow_add, mul_comm (2 ^ (W * n)),
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos W),
      Nat.div_eq_of_lt h.1, zero_add]

lemma land_split {W a b x y : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) :
    (a + 2 ^ W * x) &&& (b + 2 ^ W * y) = (a &&& b) + 2 ^ W * (x &&& y) := by
  apply Nat.eq_of_testBit_eq; intro i
  have hab : (a &&& b) < 2 ^ W := Nat.and_lt_two_pow a hb
  rw [Nat.testBit_and, add_comm a, add_comm b, add_comm (a &&& b),
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ hab]
  split_ifs <;> simp [Nat.testBit_and]

def andL : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => (a &&& b) :: andL as bs
  | _, _ => []

lemma pk_land {W : ℕ} : ∀ {as bs : List ℕ}, Fits W as → Fits W bs → as.length = bs.length →
    pk W as &&& pk W bs = pk W (andL as bs)
  | [], [], _, _, _ => by simp [andL]
  | a :: as, b :: bs, ha, hb, hl => by
    rw [fits_cons] at ha hb
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [pk_cons, pk_cons, land_split ha.1 hb.1, pk_land ha.2 hb.2 hl]
    rfl

end ChenRay.Pack
