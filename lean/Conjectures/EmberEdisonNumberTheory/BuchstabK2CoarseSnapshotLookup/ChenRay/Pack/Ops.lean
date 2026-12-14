import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseSnapshotLookup.ChenRay.Pack.Tab

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Pack.Ops (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Pack

def ceilF (q : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ := (f k + (2 ^ q - 1)) / 2 ^ q

theorem pk_tab_ceil (W q n : ℕ) (f : ℕ → ℕ) (hq : q ≤ W) (h : ∀ k < n, f k + (2 ^ q - 1) < 2 ^ W) :
    let M := pk W (tab f n) + (2 ^ q - 1) * pk W (tab (fun _ => 1) n)
    (M - (M &&& (2 ^ q - 1) * pk W (tab (fun _ => 1) n))) / 2 ^ q = pk W (tab (ceilF q f) n) := by
  intro M
  have hq' : 2 ^ q - 1 < 2 ^ W := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hq
    have := Nat.one_le_two_pow (n := q); omega
  have hM : M = pk W (tab (fun k => f k + (2 ^ q - 1)) n) := by
    simp only [M]; rw [pk_tab_add, ← pk_tab_const]
  have hL : (2 ^ q - 1) * pk W (tab (fun _ => 1) n) = pk W (tab (fun _ => 2 ^ q - 1) n) := by
    rw [← pk_tab_const]
  rw [hM, hL, pk_tab_land W _ _ n h (fun _ _ => hq')]
  simp only [Nat.and_two_pow_sub_one_eq_mod]
  rw [pk_tab_sub W _ _ n (fun k _ => Nat.mod_le _ _)]
  have e : ∀ k, f k + (2 ^ q - 1) - (f k + (2 ^ q - 1)) % 2 ^ q =
      2 ^ q * ((f k + (2 ^ q - 1)) / 2 ^ q) := by
    intro k
    have := Nat.mod_add_div (f k + (2 ^ q - 1)) (2 ^ q)
    omega
  simp only [e]
  rw [← pk_tab_smul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos q)]
  rfl

lemma lt_of_land_high {W b x : ℕ} (hb : b ≤ W) (hx : x < 2 ^ W) (h : x &&& (2 ^ W - 2 ^ b) = 0) :
    x < 2 ^ b := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases hiW : W ≤ i
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hiW))
  · have hH : (2 ^ W - 2 ^ b) = 2 ^ b * (2 ^ (W - b) - 1) + 0 := by
      rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hb, add_zero]
    have hbit : (2 ^ W - 2 ^ b).testBit i = true := by
      rw [hH, Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos b)]
      simp only [show ¬ i < b by omega, ↓reduceIte, Nat.testBit_two_pow_sub_one]
      simp; omega
    have := congrArg (fun y => y.testBit i) h
    simp only [Nat.testBit_and, hbit, Bool.and_true, Nat.zero_testBit] at this
    exact this

theorem lt_of_pk_land_high (W b n : ℕ) (f : ℕ → ℕ) (hb : b ≤ W) (hf : ∀ k < n, f k < 2 ^ W)
    (h : pk W (tab f n) &&& (2 ^ W - 2 ^ b) * pk W (tab (fun _ => 1) n) = 0) :
    ∀ k < n, f k < 2 ^ b := by
  have hH : 2 ^ W - 2 ^ b < 2 ^ W := by
    have := Nat.two_pow_pos b; have := Nat.two_pow_pos W; omega
  rw [← pk_tab_const, pk_tab_land W _ _ n hf (fun _ _ => hH)] at h
  intro k hk
  have hs := pk_tab_slot W (fun k => f k &&& (2 ^ W - 2 ^ b)) n
    (fun k hk => lt_of_le_of_lt Nat.and_le_right hH) k hk
  rw [h] at hs
  simp at hs
  exact lt_of_land_high hb (hf k hk) hs.symm

end ChenRay.Pack
