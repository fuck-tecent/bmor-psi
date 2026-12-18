import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace A331631

def Ends (s e : ℕ) : Prop :=
  0 < e ∧ (Nat.digits 10 s).IsInfix (Nat.digits 10 (s * 3 ^ e)) ∧
  ∀ j, 0 < j → j < e → ¬ (Nat.digits 10 s).IsInfix (Nat.digits 10 (s * 3 ^ j))

theorem has_stop (s : ℕ) (hs : 0 < s) : ∃ e : ℕ, Ends s e := by
  classical
  let m := 10 ^ (Nat.digits 10 s).length
  have hm : 0 < m := Nat.pow_pos (by decide)
  let f : ℕ → Fin m := fun i => ⟨3 ^ i % m, Nat.mod_lt _ hm⟩
  have hex : ∃ i j : ℕ, i < j ∧ Nat.ModEq m (3 ^ i) (3 ^ j) := by
    obtain ⟨a, b, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a, b, hlt, congrArg Fin.val h⟩
    · exact ⟨b, a, hgt, congrArg Fin.val h.symm⟩
  obtain ⟨i, j, hij, heq⟩ := hex
  have hc : Nat.Coprime m (3 ^ i) := (show Nat.Coprime 10 3 by decide).pow _ _
  have hmod : Nat.ModEq m 1 (3 ^ (j - i)) := by
    apply Nat.ModEq.cancel_left_of_coprime hc
    rwa [Nat.mul_one, ← Nat.pow_add, Nat.add_sub_of_le hij.le]
  have hmul : Nat.ModEq m s (s * 3 ^ (j - i)) := by
    simpa only [Nat.mul_one] using hmod.mul_left s
  have hle : s ≤ s * 3 ^ (j - i) :=
    Nat.le_of_dvd (Nat.mul_pos hs (Nat.pow_pos (by decide))) (Nat.dvd_mul_right _ _)
  obtain ⟨q, hq⟩ := hmul.dvd'
  have hadd : s + m * q = s * 3 ^ (j - i) := by
    rw [← hq, Nat.add_sub_of_le hle]
  have hit : ∃ e : ℕ, 0 < e ∧ (Nat.digits 10 s).IsInfix (Nat.digits 10 (s * 3 ^ e)) := by
    refine ⟨j - i, Nat.sub_pos_of_lt hij, [], Nat.digits 10 q, ?_⟩
    rw [List.nil_append, Nat.digits_append_digits (by decide), hadd]
  refine ⟨Nat.find hit, (Nat.find_spec hit).1, (Nat.find_spec hit).2, ?_⟩
  intro k hk hlt hmem
  exact Nat.find_min hit hlt ⟨hk, hmem⟩

end A331631

namespace A331631

-- Keep a finite history only at block boundaries.
theorem unused (S : Finset ℕ) : ∃ x : ℕ, 0 < x ∧ x ∉ S := by
  refine ⟨S.sup id + 1, Nat.succ_pos _, ?_⟩
  intro hx
  have hle : S.sup id + 1 ≤ S.sup id := Finset.le_sup (f := id) hx
  exact Nat.not_succ_le_self _ hle

def firstGap (S : Finset ℕ) := Nat.find (unused S)

variable (d : ℕ → ℕ)

def history : ℕ → Finset ℕ
  | 0 => ∅
  | i + 1 =>
    let S := history i
    let s := firstGap S
    S ∪ (Finset.range (d s + 1)).image (fun j => s * 3 ^ j)

def seed (i : ℕ) := firstGap (history d i)

theorem fresh (i : ℕ) : 0 < seed d i ∧ seed d i ∉ history d i :=
  Nat.find_spec (unused (history d i))

theorem least {i k : ℕ} (hk : 0 < k) (h : k ∉ history d i) : seed d i ≤ k :=
  Nat.find_min' (unused (history d i)) ⟨hk, h⟩

theorem mem_history (i k : ℕ) :
    k ∈ history d i ↔ ∃ r < i, ∃ j ≤ d (seed d r), seed d r * 3 ^ j = k := by
  induction i with
  | zero =>
    constructor
    · intro hx
      exact False.elim (Finset.notMem_empty _ hx)
    · rintro ⟨r, hr, _⟩
      exact False.elim (Nat.not_lt_zero _ hr)
  | succ i ih =>
    change k ∈ history d i ∪ (Finset.range (d (seed d i) + 1)).image
      (fun j => seed d i * 3 ^ j) ↔ _
    rw [Finset.mem_union, ih, Finset.mem_image]
    constructor
    · rintro (⟨r, hr, hj⟩ | ⟨j, hj, he⟩)
      · exact ⟨r, Nat.lt_succ_of_lt hr, hj⟩
      · exact ⟨i, Nat.lt_succ_self _, j, Nat.le_of_lt_succ (Finset.mem_range.mp hj), he⟩
    · rintro ⟨r, hr, j, hj, he⟩
      rcases (Nat.le_of_lt_succ hr).eq_or_lt with h | h
      · subst r
        exact Or.inr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), he⟩
      · exact Or.inl ⟨r, h, j, hj, he⟩

theorem grows : StrictMono (seed d) := by
  intro r i hri
  have hnew := fresh d i
  have hmiss : seed d i ∉ history d r := by
    intro h
    obtain ⟨t, ht, he⟩ := (mem_history d r _).mp h
    exact hnew.2 ((mem_history d i _).mpr ⟨t, lt_trans ht hri, he⟩)
  apply Nat.lt_of_le_of_ne (least d hnew.1 hmiss)
  intro he
  apply hnew.2
  exact (mem_history d i _).mpr ⟨r, hri, 0, Nat.zero_le _, by rw [pow_zero, mul_one, he]⟩

end A331631

namespace A331631

theorem layOut (s e : ℕ → ℕ) :
    ∃ a b : ℕ → ℕ, b 0 = 0 ∧ (∀ i, b (i+1) = b i + e i + 1) ∧
      (∀ i j, j ≤ e i → a (b i + j) = s i * 3 ^ j) ∧
      (∀ n, ∃ i j, j ≤ e i ∧ n = b i + j) ∧ StrictMono b := by
  let b : ℕ → ℕ := Nat.rec 0 (fun i k => k + e i + 1)
  have base : b 0 = 0 := rfl
  have step (i : ℕ) : b (i+1) = b i + e i + 1 := rfl
  have mono : StrictMono b := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [step]
    omega
  have cover (n : ℕ) : ∃ i j, j ≤ e i ∧ n = b i + j := by
    induction n with
    | zero => exact ⟨0, 0, Nat.zero_le _, rfl⟩
    | succ n ih =>
      obtain ⟨i, j, hj, rfl⟩ := ih
      by_cases h : j < e i
      · exact ⟨i, j+1, h, by omega⟩
      · exact ⟨i+1, 0, Nat.zero_le _, by rw [step]; omega⟩
  let p : ℕ → ℕ := fun n => Classical.choose (cover n)
  have bound (n : ℕ) : b (p n) ≤ n ∧ n < b (p n+1) := by
    obtain ⟨j, hj, he⟩ : ∃ j, j ≤ e (p n) ∧ n = b (p n) + j :=
      Classical.choose_spec (cover n)
    rw [step]
    omega
  let a := fun n => s (p n) * 3 ^ (n - b (p n))
  refine ⟨a, b, base, step, ?_, cover, mono⟩
  intro i j hj
  have he : p (b i + j) = i := by
    obtain ⟨hl, hr⟩ := bound (b i + j)
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have hle : b (p (b i + j) + 1) ≤ b i := mono.monotone hlt
      omega
    · have hle : b (i + 1) ≤ b (p (b i + j)) := mono.monotone hgt
      have hs := step i
      omega
  dsimp only [a]
  rw [he, Nat.add_sub_cancel_left]

end A331631

namespace A331631

theorem sep {s t k j : ℕ} (hs : 0 < s) (hlt : s < t)
    (h : s * 3 ^ k = t * 3 ^ j) : ∃ i ≤ k, s * 3 ^ i = t := by
  have hj : j ≤ k := by
    by_contra! hkj
    have h₁ : s * 3 ^ k < s * 3 ^ j :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) hkj) hs
    have h₂ : s * 3 ^ j < t * 3 ^ j :=
      Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide))
    exact (Nat.ne_of_lt (Nat.lt_trans h₁ h₂)) h
  refine ⟨k - j, Nat.sub_le _ _, ?_⟩
  apply Nat.mul_right_cancel (show 0 < 3 ^ j from Nat.pow_pos (by decide))
  rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hj]
  exact h

theorem same {s k j : ℕ} (hs : 0 < s)
    (h : s * 3 ^ k = s * 3 ^ j) : k = j := by
  have he := Nat.mul_left_cancel hs h
  rcases Nat.lt_trichotomy k j with hlt | heq | hgt
  · exact False.elim (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) hlt) he)
  · exact heq
  · exact False.elim (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) hgt) he.symm)

end A331631

open A331631

theorem Conjectures.Oeis.A331631Problem : (by
  classical
  exact
    let ContainsSeed (seed value : ℕ) : Prop :=
      (Nat.digits 10 seed).IsInfix (Nat.digits 10 value)
    let StopsAt (seed exponent : ℕ) : Prop :=
      0 < exponent ∧
        ContainsSeed seed (seed * 3 ^ exponent) ∧
        ∀ j, 0 < j → j < exponent → ¬ContainsSeed seed (seed * 3 ^ j)
    let MissingBefore (a : ℕ → ℕ) (start value : ℕ) : Prop :=
      0 < value ∧ ∀ i < start, a i ≠ value
    let LeastMissingBefore (a : ℕ → ℕ) (start seed : ℕ) : Prop :=
      MissingBefore a start seed ∧
        ∀ value, MissingBefore a start value → seed ≤ value
    let FollowsRule (a : ℕ → ℕ) : Prop :=
      ∃ boundary stop : ℕ → ℕ,
        boundary 0 = 0 ∧
        ∀ blockIndex,
          let start := boundary blockIndex
          let seed := a start
          LeastMissingBefore a start seed ∧
            StopsAt seed (stop blockIndex) ∧
            (∀ j ≤ stop blockIndex, a (start + j) = seed * 3 ^ j) ∧
            boundary (blockIndex + 1) = start + stop blockIndex + 1
    ∃ a : ℕ → ℕ, FollowsRule a ∧ Function.Injective a ∧
          ∀ k > 0, ∃ n, a n = k) := by
  classical
  have hd : ∀ s : ℕ, ∃ e, 0 < s → Ends s e := by
    intro s
    by_cases hs : 0 < s
    · obtain ⟨e, he⟩ := has_stop s hs
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => False.elim (hs h)⟩
  choose d hd using hd
  let e := fun i => d (seed d i)
  obtain ⟨a, b, hb, hstep, ha, hall, hmono⟩ := layOut (seed d) e
  have start (i : ℕ) : a (b i) = seed d i := by
    simpa only [Nat.add_zero, pow_zero, mul_one] using ha i 0 (Nat.zero_le _)
  have lower (i j : ℕ) (hj : j ≤ e i) : b i + j < b (i+1) := by
    rw [hstep]
    omega
  have earlier (i k : ℕ) : k ∈ history d i ↔ ∃ n < b i, a n = k := by
    rw [mem_history]
    constructor
    · rintro ⟨r, hr, j, hj, heq⟩
      exact ⟨b r + j, lt_of_lt_of_le (lower r j hj) (hmono.monotone hr),
        (ha r j hj).trans heq⟩
    · rintro ⟨n, hn, heq⟩
      obtain ⟨r, j, hj, rfl⟩ := hall n
      have hri : r < i := hmono.lt_iff_lt.mp (lt_of_le_of_lt (Nat.le_add_right _ _) hn)
      exact ⟨r, hri, j, hj, (ha r j hj).symm.trans heq⟩
  have no_cross {r i j k : ℕ} (hri : r < i) (hj : j ≤ e r)
      (heq : seed d r * 3 ^ j = seed d i * 3 ^ k) : False := by
    obtain ⟨w, hw, hw'⟩ := sep (fresh d r).1 (grows d hri) heq
    exact (fresh d i).2 ((mem_history d i _).mpr ⟨r, hri, w, le_trans hw hj, hw'⟩)
  refine ⟨a, ⟨b, e, hb, ?_⟩, ?_, ?_⟩
  · intro i
    dsimp only
    rw [start]
    refine ⟨⟨⟨(fresh d i).1, ?_⟩, ?_⟩, hd _ (fresh d i).1, ha i, hstep i⟩
    · intro n hn heq
      exact (fresh d i).2 ((earlier i _).mpr ⟨n, hn, heq⟩)
    · rintro k ⟨hk, h⟩
      apply least d hk
      intro hmem
      obtain ⟨n, hn, heq⟩ := (earlier i _).mp hmem
      exact h n hn heq
  · intro n m hnm
    obtain ⟨r, j, hj, rfl⟩ := hall n
    obtain ⟨i, k, hk, rfl⟩ := hall m
    rw [ha r j hj, ha i k hk] at hnm
    rcases lt_trichotomy r i with h | h | h
    · exact False.elim (no_cross h hj hnm)
    · subst i
      rw [same (fresh d r).1 hnm]
    · exact False.elim (no_cross h hk hnm.symm)
  · intro k hk
    have hmem : k ∈ history d (k+1) := by
      by_contra h
      have hle := least d hk h
      have hge : k+1 ≤ seed d (k+1) := (grows d).id_le (k+1)
      omega
    obtain ⟨n, _, heq⟩ := (earlier (k+1) k).mp hmem
    exact ⟨n, heq⟩
