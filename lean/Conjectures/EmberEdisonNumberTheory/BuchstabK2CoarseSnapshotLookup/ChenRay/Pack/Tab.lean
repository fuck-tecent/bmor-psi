import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseSnapshotLookup.ChenRay.Pack.Basic

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Pack.Tab (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Pack

def tab (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => f 0 :: tab (fun k => f (k + 1)) n

@[simp] lemma tab_zero (f : ℕ → ℕ) : tab f 0 = [] := rfl

lemma tab_succ (f : ℕ → ℕ) (n : ℕ) : tab f (n + 1) = f 0 :: tab (fun k => f (k + 1)) n := rfl

lemma tab_length (f : ℕ → ℕ) : ∀ n, (tab f n).length = n
  | 0 => rfl
  | n + 1 => by simp [tab_succ, tab_length _ n]

lemma fits_tab {W : ℕ} : ∀ {f : ℕ → ℕ} {n : ℕ}, (∀ k < n, f k < 2 ^ W) → Fits W (tab f n)
  | f, 0, _ => by simp [Fits]
  | f, n + 1, h => by
    rw [tab_succ, fits_cons]
    exact ⟨h 0 (by omega), fits_tab fun k hk => h (k + 1) (by omega)⟩

lemma pk_tab_add (W : ℕ) : ∀ (f g : ℕ → ℕ) (n : ℕ),
    pk W (tab (fun k => f k + g k) n) = pk W (tab f n) + pk W (tab g n)
  | f, g, 0 => rfl
  | f, g, n + 1 => by
    simp only [tab_succ, pk_cons]
    rw [pk_tab_add W (fun k => f (k + 1)) (fun k => g (k + 1)) n]; ring

lemma pk_tab_smul (W c : ℕ) : ∀ (f : ℕ → ℕ) (n : ℕ), c * pk W (tab f n) = pk W (tab (fun k => c * f k) n)
  | f, 0 => by simp
  | f, n + 1 => by
    simp only [tab_succ, pk_cons]
    rw [← pk_tab_smul W c (fun k => f (k + 1)) n]; ring

lemma pk_tab_sub (W : ℕ) : ∀ (f g : ℕ → ℕ) (n : ℕ), (∀ k < n, g k ≤ f k) →
    pk W (tab f n) - pk W (tab g n) = pk W (tab (fun k => f k - g k) n)
  | f, g, 0, _ => rfl
  | f, g, n + 1, h => by
    have e := pk_tab_add W g (fun k => f k - g k) (n + 1)
    have e2 : tab (fun k => g k + (f k - g k)) (n + 1) = tab f (n + 1) := by
      clear e
      induction n generalizing f g with
      | zero => simp [tab_succ, Nat.add_sub_cancel' (h 0 (by omega))]
      | succ n ih =>
        rw [tab_succ, tab_succ f, Nat.add_sub_cancel' (h 0 (by omega))]
        congr 1
        exact ih (fun k => f (k + 1)) (fun k => g (k + 1)) fun k hk => h (k + 1) (by omega)
    rw [e2] at e
    omega

lemma tab_congr : ∀ {f g : ℕ → ℕ} {n : ℕ}, (∀ k < n, f k = g k) → tab f n = tab g n
  | f, g, 0, _ => rfl
  | f, g, n + 1, h => by
    rw [tab_succ, tab_succ g, h 0 (by omega), tab_congr fun k hk => h (k + 1) (by omega)]

lemma take_tab : ∀ (f : ℕ → ℕ) (m n : ℕ), (tab f n).take m = tab f (min m n)
  | f, 0, n => by simp
  | f, m + 1, 0 => by simp
  | f, m + 1, n + 1 => by
    rw [tab_succ, List.take_succ_cons, take_tab, show min (m + 1) (n + 1) = min m n + 1 by omega,
      tab_succ]

lemma pk_tab_zero_tail (W : ℕ) : ∀ (g : ℕ → ℕ) (m n : ℕ), (∀ k, m ≤ k → k < n → g k = 0) →
    m ≤ n → pk W (tab g n) = pk W (tab g m)
  | g, 0, 0, _, _ => rfl
  | g, 0, n + 1, h, _ => by
    rw [tab_succ, pk_cons, h 0 le_rfl (by omega),
      pk_tab_zero_tail W (fun k => g (k + 1)) 0 n (fun k _ hk => h (k + 1) (by omega) (by omega))
        (by omega)]
    simp
  | g, m + 1, 0, _, h => by omega
  | g, m + 1, n + 1, h, hmn => by
    rw [tab_succ, tab_succ, pk_cons, pk_cons,
      pk_tab_zero_tail W (fun k => g (k + 1)) m n (fun k h1 h2 => h (k + 1) (by omega) (by omega))
        (by omega)]

def shiftF (t : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ := if t ≤ k then f (k - t) else 0

lemma pk_tab_shift_full (W : ℕ) (f : ℕ → ℕ) (n : ℕ) : ∀ t,
    2 ^ (W * t) * pk W (tab f n) = pk W (tab (shiftF t f) (n + t))
  | 0 => by
    simp only [Nat.mul_zero, pow_zero, one_mul, Nat.add_zero]
    congr 1
  | t + 1 => by
    rw [Nat.mul_succ, pow_add, mul_comm (2 ^ (W * t)), mul_assoc, pk_tab_shift_full W f n t,
      show n + (t + 1) = (n + t) + 1 by omega, tab_succ, pk_cons]
    simp only [shiftF, show ¬ (t + 1 ≤ 0) by omega, ↓reduceIte, zero_add]
    congr 2; apply tab_congr; intro k _
    simp only [shiftF]
    by_cases h : t ≤ k
    · simp only [h, show t + 1 ≤ k + 1 by omega, ↓reduceIte]; congr 1; omega
    · simp only [h, show ¬ (t + 1 ≤ k + 1) by omega, ↓reduceIte]

lemma fits_shiftF {W t n : ℕ} {f : ℕ → ℕ} (h : ∀ k < n, f k < 2 ^ W) :
    ∀ k < n + t, shiftF t f k < 2 ^ W := by
  intro k hk; unfold shiftF; split_ifs with h1
  · exact h _ (by omega)
  · exact Nat.two_pow_pos W

theorem pk_tab_shift (W : ℕ) (f : ℕ → ℕ) (n t : ℕ) (h : ∀ k < n, f k < 2 ^ W) :
    2 ^ (W * t) * pk W (tab f n) % 2 ^ (W * n) = pk W (tab (shiftF t f) n) := by
  rw [pk_tab_shift_full, pk_mod (fits_tab (fits_shiftF h)), take_tab]
  congr 2; omega

theorem pk_tab_mask (W : ℕ) (f : ℕ → ℕ) (n a : ℕ) (h : ∀ k < n, f k < 2 ^ W) :
    pk W (tab f n) - pk W (tab f n) % 2 ^ (W * a) =
      pk W (tab (fun k => if a ≤ k then f k else 0) n) := by
  rw [pk_mod (fits_tab h), take_tab]
  have e : pk W (tab f (min a n)) = pk W (tab (fun k => if k < a then f k else 0) n) := by
    rw [pk_tab_zero_tail W (fun k => if k < a then f k else 0) (min a n) n
      (fun k h1 _ => by simp only [show ¬ k < a by omega, ↓reduceIte]) (by omega)]
    congr 1; apply tab_congr; intro k hk; simp only [show k < a by omega, ↓reduceIte]
  rw [e, pk_tab_sub W f _ n (fun k _ => by split_ifs <;> omega)]
  congr 1; apply tab_congr; intro k _
  by_cases hk : k < a
  · simp [hk, show ¬ a ≤ k by omega]
  · simp [hk, show a ≤ k by omega]

lemma andL_tab : ∀ (f g : ℕ → ℕ) (n : ℕ), andL (tab f n) (tab g n) = tab (fun k => f k &&& g k) n
  | f, g, 0 => rfl
  | f, g, n + 1 => by
    rw [tab_succ, tab_succ g, tab_succ (fun k => f k &&& g k)]
    simp only [andL]
    rw [andL_tab]

theorem pk_tab_land (W : ℕ) (f g : ℕ → ℕ) (n : ℕ) (hf : ∀ k < n, f k < 2 ^ W)
    (hg : ∀ k < n, g k < 2 ^ W) :
    pk W (tab f n) &&& pk W (tab g n) = pk W (tab (fun k => f k &&& g k) n) := by
  rw [pk_land (fits_tab hf) (fits_tab hg) (by simp [tab_length]), andL_tab]

theorem pk_tab_slot (W : ℕ) : ∀ (f : ℕ → ℕ) (n : ℕ), (∀ k < n, f k < 2 ^ W) →
    ∀ k < n, pk W (tab f n) / 2 ^ (W * k) % 2 ^ W = f k
  | f, 0, _, k, hk => by omega
  | f, n + 1, h, 0, _ => by
    simp only [tab_succ, pk_cons, Nat.mul_zero, pow_zero, Nat.div_one]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0 (by omega))]
  | f, n + 1, h, k + 1, hk => by
    rw [tab_succ, pk_cons, Nat.mul_succ, pow_add, mul_comm (2 ^ (W * k)), ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos W), Nat.div_eq_of_lt (h 0 (by omega)), zero_add]
    exact pk_tab_slot W (fun k => f (k + 1)) n (fun k hk => h (k + 1) (by omega)) k (by omega)

theorem pk_tab_ones (W : ℕ) : ∀ n, (2 ^ W - 1) * pk W (tab (fun _ => 1) n) = 2 ^ (W * n) - 1
  | 0 => by simp
  | n + 1 => by
    rw [tab_succ, pk_cons, mul_add, mul_one, ← mul_assoc, mul_comm (2 ^ W - 1) (2 ^ W), mul_assoc,
      pk_tab_ones W n, Nat.mul_succ, pow_add]
    have h1 : 1 ≤ 2 ^ W := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (W * n) := Nat.one_le_two_pow
    rw [Nat.mul_sub, mul_one, mul_comm (2 ^ W) (2 ^ (W * n))]
    have h3 : 2 ^ W ≤ 2 ^ (W * n) * 2 ^ W := Nat.le_mul_of_pos_left _ (by omega)
    omega

lemma pk_tab_const (W c n : ℕ) : pk W (tab (fun _ => c) n) = c * pk W (tab (fun _ => 1) n) := by
  rw [pk_tab_smul]; simp

end ChenRay.Pack
