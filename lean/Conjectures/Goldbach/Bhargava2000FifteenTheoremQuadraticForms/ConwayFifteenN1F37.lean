import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenN1F37Small
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Ternary113

/- Copyright 2026 Kenta Kitamura. Apache License, Version 2.0.
Adapted from KitaKen1/lean-eval-conway-schneeberger-fifteen for this task. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

private theorem natRem (n k : ℕ) : Nat.mod n k = HMod.hMod n k := rfl

/-! The last determinant-41 child.  The ternary neighbour used below is
`⟨1,1,3⟩`.  Its orthogonal complement has norm `123`; denominator eight
gives enough room to choose the affine parameter without disturbing the
three-adic avoidance condition in `Ankeny113.represents_113`. -/

def q37 {R : Type*} [CommRing R] (x y z w : R) : R :=
  x ^ 2 + 2 * y ^ 2 + 2 * y * z + 4 * z ^ 2 + 4 * z * w + 7 * w ^ 2

private structure Map37 where
  A : Fin 4 → ℤ
  B : Fin 4 → ℤ
  C : Fin 4 → ℤ
  R : Fin 4 → ℤ

private def maps37 : Fin 22 → Map37 := ![
  ⟨![-8, 0, 0, 0], ![0, -5, 1, -2], ![0, -2, -6, 4], ![0, -37, 33, 14]⟩,
  ⟨![-8, 0, 0, 0], ![0, -5, 1, -2], ![0, 2, 6, -4], ![0, -37, 33, 14]⟩,
  ⟨![-5, -4, 0, -1], ![-5, 4, 0, -1], ![-1, 4, -8, 3], ![-41, -4, 8, 27]⟩,
  ⟨![-5, -4, 0, -1], ![-5, 4, 0, -1], ![1, -4, 8, -3], ![-41, -4, 8, 27]⟩,
  ⟨![-5, -4, 0, -1], ![5, -4, 0, 1], ![-1, 4, -8, 3], ![-41, -4, 8, 27]⟩,
  ⟨![-5, -4, 0, -1], ![5, -4, 0, 1], ![1, -4, 8, -3], ![-41, -4, 8, 27]⟩,
  ⟨![-2, -2, 2, 2], ![-5, -1, -3, 1], ![-8, 8, 0, 0], ![41, 37, -33, 27]⟩,
  ⟨![0, -5, 1, -2], ![-8, 0, 0, 0], ![0, -2, -6, 4], ![0, -37, 33, 14]⟩,
  ⟨![0, -5, 1, -2], ![-8, 0, 0, 0], ![0, 2, 6, -4], ![0, -37, 33, 14]⟩,
  ⟨![-5, -4, 0, 1], ![-5, 4, 0, 1], ![-1, -4, 8, -3], ![41, -4, 8, 27]⟩,
  ⟨![-8, 0, 0, 0], ![0, -4, -1, 2], ![0, -8, 6, -4], ![0, 4, 33, 14]⟩,
  ⟨![-5, -4, 0, 1], ![-5, 4, 0, 1], ![1, 4, -8, 3], ![41, -4, 8, 27]⟩,
  ⟨![-5, -4, 3, -1], ![-2, 0, -2, -2], ![-8, 8, 0, 0], ![-41, -4, -33, 27]⟩,
  ⟨![-5, -1, -3, 1], ![-2, -2, 2, 2], ![-8, 8, 0, 0], ![41, 37, -33, 27]⟩,
  ⟨![-5, -4, 3, -1], ![2, 0, 2, 2], ![-8, 8, 0, 0], ![-41, -4, -33, 27]⟩,
  ⟨![-5, -1, -3, 1], ![2, 2, -2, -2], ![-8, 8, 0, 0], ![41, 37, -33, 27]⟩,
  ⟨![-5, -4, 0, 1], ![5, -4, 0, -1], ![-1, -4, 8, -3], ![41, -4, 8, 27]⟩,
  ⟨![-4, -4, 1, -2], ![0, -4, 1, 2], ![-12, 4, -1, 2], ![0, 4, -49, 14]⟩,
  ⟨![-4, -4, 1, -2], ![0, 4, -1, -2], ![-12, 4, -1, 2], ![0, 4, -49, 14]⟩,
  ⟨![0, -4, -1, 2], ![-8, 0, 0, 0], ![0, -8, 6, -4], ![0, 4, 33, 14]⟩,
  ⟨![-5, -4, 0, 1], ![5, -4, 0, -1], ![1, 4, -8, 3], ![41, -4, 8, 27]⟩,
  ⟨![-2, 0, -2, -2], ![-5, -4, 3, -1], ![-8, 8, 0, 0], ![-41, -4, -33, 27]⟩
]

private def lin37 (i : Fin 22) (a b c t : ℤ) (j : Fin 4) : ℤ :=
  a * (maps37 i).A j + b * (maps37 i).B j +
    c * (maps37 i).C j + t * (maps37 i).R j

private def bil37 (u v : Fin 4 → ℤ) : ℤ :=
  u 0 * v 0 + 2 * u 1 * v 1 + u 1 * v 2 + u 2 * v 1 +
    4 * u 2 * v 2 + 2 * u 2 * v 3 + 2 * u 3 * v 2 + 7 * u 3 * v 3

private theorem map37_gram : ∀ i : Fin 22,
    bil37 (maps37 i).A (maps37 i).A = 64 ∧
    bil37 (maps37 i).B (maps37 i).B = 64 ∧
    bil37 (maps37 i).C (maps37 i).C = 192 ∧
    bil37 (maps37 i).R (maps37 i).R = 64 * 123 ∧
    bil37 (maps37 i).A (maps37 i).B = 0 ∧
    bil37 (maps37 i).A (maps37 i).C = 0 ∧
    bil37 (maps37 i).A (maps37 i).R = 0 ∧
    bil37 (maps37 i).B (maps37 i).C = 0 ∧
    bil37 (maps37 i).B (maps37 i).R = 0 ∧
    bil37 (maps37 i).C (maps37 i).R = 0 := by
  decide +kernel

/-- Exactly the source-value fibers covered by the selected denominator-eight
neighbours. -/
private def Valid37 (N T : ZMod 8) : Prop :=
  ((T = 0 ∨ T = 4) ∧ (N = 6 ∨ N = 7)) ∨
  ((T = 1 ∨ T = 3 ∨ T = 5 ∨ T = 7) ∧
    (N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 4 ∨ N = 5)) ∨
  ((T = 2 ∨ T = 6) ∧
    (N = 0 ∨ N = 2 ∨ N = 3 ∨ N = 5 ∨ N = 6 ∨ N = 7))

private instance (N T : ZMod 8) : Decidable (Valid37 N T) := by
  unfold Valid37
  infer_instance

private theorem cover37 : ∀ a b c t : ZMod 8,
    Valid37 (a ^ 2 + b ^ 2 + 3 * c ^ 2 + 123 * t ^ 2) t →
      ∃ i : Fin 22, ∀ j : Fin 4,
        a * ((maps37 i).A j : ZMod 8) +
          b * ((maps37 i).B j : ZMod 8) +
          c * ((maps37 i).C j : ZMod 8) +
          t * ((maps37 i).R j : ZMod 8) = 0 := by
  decide +kernel

private theorem identity37 (i : Fin 22) (a b c t : ℤ) :
    q37 (lin37 i a b c t 0) (lin37 i a b c t 1)
        (lin37 i a b c t 2) (lin37 i a b c t 3) =
      64 * (a ^ 2 + b ^ 2 + 3 * c ^ 2 + 123 * t ^ 2) := by
  obtain ⟨hAA, hBB, hCC, hRR, hAB, hAC, hAR, hBC, hBR, hCR⟩ := map37_gram i
  dsimp [bil37] at hAA hBB hCC hRR hAB hAC hAR hBC hBR hCR
  dsimp [q37, lin37]
  linear_combination a ^ 2 * hAA + b ^ 2 * hBB + c ^ 2 * hCC + t ^ 2 * hRR +
    2 * a * b * hAB + 2 * a * c * hAC + 2 * a * t * hAR +
    2 * b * c * hBC + 2 * b * t * hBR + 2 * c * t * hCR

private theorem descend8_37 (N l₀ l₁ l₂ l₃ : ℤ)
    (hfac : q37 l₀ l₁ l₂ l₃ = 64 * N)
    (h₀ : 8 ∣ l₀) (h₁ : 8 ∣ l₁) (h₂ : 8 ∣ l₂) (h₃ : 8 ∣ l₃) :
    ∃ x y z w : ℤ, q37 x y z w = N := by
  obtain ⟨x, rfl⟩ := h₀
  obtain ⟨y, rfl⟩ := h₁
  obtain ⟨z, rfl⟩ := h₂
  obtain ⟨w, rfl⟩ := h₃
  refine ⟨x, y, z, w, ?_⟩
  dsimp [q37] at hfac ⊢
  ring_nf at hfac ⊢
  linarith

private theorem dvd8_of_zmod (r : ℤ) (hr : (r : ZMod 8) = 0) : 8 ∣ r :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd r 8).mp hr

private theorem from113_shift37 {N : ℤ} (a b c t : ℤ)
    (h : a ^ 2 + b ^ 2 + 3 * c ^ 2 + 123 * t ^ 2 = N)
    (hv : Valid37 (N : ZMod 8) (t : ZMod 8)) :
    ∃ x y z w : ℤ, q37 x y z w = N := by
  have hc := congrArg (fun u : ℤ => (u : ZMod 8)) h
  push_cast at hc
  have hv' : Valid37
      ((a : ZMod 8) ^ 2 + (b : ZMod 8) ^ 2 +
        3 * (c : ZMod 8) ^ 2 + 123 * (t : ZMod 8) ^ 2) (t : ZMod 8) := by
    rw [hc]
    exact hv
  obtain ⟨i, hi⟩ := cover37 (a : ZMod 8) (b : ZMod 8) (c : ZMod 8)
    (t : ZMod 8) hv'
  have hd (j : Fin 4) : 8 ∣ lin37 i a b c t j := by
    apply dvd8_of_zmod
    simpa [lin37] using hi j
  apply descend8_37 N (lin37 i a b c t 0) (lin37 i a b c t 1)
    (lin37 i a b c t 2) (lin37 i a b c t 3)
  · rw [identity37, h]
  · exact hd 0
  · exact hd 1
  · exact hd 2
  · exact hd 3

private def Valid37Nat (N T : ℕ) : Prop :=
  ((Nat.mod T 8 = 0 ∨ Nat.mod T 8 = 4) ∧ (Nat.mod N 8 = 6 ∨ Nat.mod N 8 = 7)) ∨
  ((Nat.mod T 8 = 1 ∨ Nat.mod T 8 = 3 ∨ Nat.mod T 8 = 5 ∨ Nat.mod T 8 = 7) ∧
    (Nat.mod N 8 = 0 ∨ Nat.mod N 8 = 1 ∨ Nat.mod N 8 = 2 ∨ Nat.mod N 8 = 4 ∨ Nat.mod N 8 = 5)) ∨
  ((Nat.mod T 8 = 2 ∨ Nat.mod T 8 = 6) ∧
    (Nat.mod N 8 = 0 ∨ Nat.mod N 8 = 2 ∨ Nat.mod N 8 = 3 ∨ Nat.mod N 8 = 5 ∨
      Nat.mod N 8 = 6 ∨ Nat.mod N 8 = 7))

private theorem valid37_of_nat {N T : ℕ} (h : Valid37Nat N T) :
    Valid37 (N : ZMod 8) (T : ZMod 8) := by
  have lift (x k : ℕ) (hk : k < 8) (hx : Nat.mod x 8 = k) :
      (x : ZMod 8) = (k : ZMod 8) := by
    rw [ZMod.natCast_eq_natCast_iff']
    simpa [natRem, Nat.mod_eq_of_lt hk] using hx
  rcases h with ⟨ht, hn⟩ | ⟨ht, hn⟩ | ⟨ht, hn⟩
  · left
    constructor
    · rcases ht with ht | ht
      · left; simpa using lift T 0 (by norm_num) ht
      · right; simpa using lift T 4 (by norm_num) ht
    · rcases hn with hn | hn
      · left; simpa using lift N 6 (by norm_num) hn
      · right; simpa using lift N 7 (by norm_num) hn
  · right; left
    constructor
    · rcases ht with ht | ht | ht | ht
      · exact Or.inl (by simpa using lift T 1 (by norm_num) ht)
      · exact Or.inr (Or.inl (by simpa using lift T 3 (by norm_num) ht))
      · exact Or.inr (Or.inr (Or.inl (by simpa using lift T 5 (by norm_num) ht)))
      · exact Or.inr (Or.inr (Or.inr (by simpa using lift T 7 (by norm_num) ht)))
    · rcases hn with hn | hn | hn | hn | hn
      · exact Or.inl (by simpa using lift N 0 (by norm_num) hn)
      · exact Or.inr (Or.inl (by simpa using lift N 1 (by norm_num) hn))
      · exact Or.inr (Or.inr (Or.inl (by simpa using lift N 2 (by norm_num) hn)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (by simpa using lift N 4 (by norm_num) hn))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (by simpa using lift N 5 (by norm_num) hn))))
  · right; right
    constructor
    · rcases ht with ht | ht
      · left; simpa using lift T 2 (by norm_num) ht
      · right; simpa using lift T 6 (by norm_num) ht
    · rcases hn with hn | hn | hn | hn | hn | hn
      · exact Or.inl (by simpa using lift N 0 (by norm_num) hn)
      · exact Or.inr (Or.inl (by simpa using lift N 2 (by norm_num) hn))
      · exact Or.inr (Or.inr (Or.inl (by simpa using lift N 3 (by norm_num) hn)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (by simpa using lift N 5 (by norm_num) hn))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (by simpa using lift N 6 (by norm_num) hn)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (by simpa using lift N 7 (by norm_num) hn)))))

private theorem regular_shift37 (n : ℕ) (hn : 12300 < n)
    (h0 : Nat.mod n 9 ≠ 0) (h6 : Nat.mod n 9 ≠ 6) :
    ∃ t : ℕ, t ≤ 6 ∧ Valid37Nat n t ∧
      0 < n - 123 * t ^ 2 ∧
      Nat.mod (n - 123 * t ^ 2) 9 ≠ 0 ∧
      Nat.mod (n - 123 * t ^ 2) 9 ≠ 6 := by
  by_cases h3 : Nat.mod n 9 = 3
  · have hn8 : Nat.mod n 8 < 8 := Nat.mod_lt _ (by norm_num)
    interval_cases h8 : Nat.mod n 8 <;>
      first
      | refine ⟨0, ?_⟩ <;> norm_num [Valid37Nat, natRem] <;> simp only [natRem] at * <;> omega
      | refine ⟨3, ?_⟩ <;> norm_num [Valid37Nat, natRem] <;> simp only [natRem] at * <;> omega
      | refine ⟨6, ?_⟩ <;> norm_num [Valid37Nat, natRem] <;> simp only [natRem] at * <;> omega
  · have hn8 : Nat.mod n 8 < 8 := Nat.mod_lt _ (by norm_num)
    interval_cases h8 : Nat.mod n 8 <;>
      first
      | refine ⟨0, ?_⟩ <;> norm_num [Valid37Nat, natRem] <;> simp only [natRem] at * <;> omega
      | refine ⟨1, ?_⟩ <;> norm_num [Valid37Nat, natRem] <;> simp only [natRem] at * <;> omega
      | refine ⟨2, ?_⟩ <;> norm_num [Valid37Nat, natRem] <;> simp only [natRem] at * <;> omega

set_option maxHeartbeats 2000000 in
private theorem six_shift37 (n : ℕ) (hn : 12300 < n) (h6 : Nat.mod n 9 = 6) :
    ∃ t : ℕ, t ≤ 10 ∧ Valid37Nat n t ∧
      0 < n - 123 * t ^ 2 ∧ 9 ∣ n - 123 * t ^ 2 ∧
      Nat.mod (n - 123 * t ^ 2) 81 ≠ 0 ∧
      Nat.mod (n - 123 * t ^ 2) 81 ≠ 54 := by
  have h81 : Nat.mod n 81 = 6 ∨ Nat.mod n 81 = 15 ∨ Nat.mod n 81 = 24 ∨
      Nat.mod n 81 = 33 ∨ Nat.mod n 81 = 42 ∨ Nat.mod n 81 = 51 ∨
      Nat.mod n 81 = 60 ∨ Nat.mod n 81 = 69 ∨ Nat.mod n 81 = 78 := by
    simp only [natRem] at *
    omega
  rcases h81 with h81 | h81 | h81 | h81 | h81 | h81 | h81 | h81 | h81
  all_goals
    have hn8 : Nat.mod n 8 < 8 := Nat.mod_lt _ (by norm_num)
    interval_cases h8 : Nat.mod n 8 <;>
      first
      | refine ⟨1, ?_⟩ <;> norm_num [Valid37Nat, natRem] <;> simp only [natRem] at * <;> omega
      | refine ⟨2, ?_⟩ <;> norm_num [Valid37Nat, natRem] <;> simp only [natRem] at * <;> omega
      | refine ⟨4, ?_⟩ <;> norm_num [Valid37Nat, natRem] <;> simp only [natRem] at * <;> omega
      | refine ⟨5, ?_⟩ <;> norm_num [Valid37Nat, natRem] <;> simp only [natRem] at * <;> omega
      | refine ⟨7, ?_⟩ <;> norm_num [Valid37Nat, natRem] <;> simp only [natRem] at * <;> omega
      | refine ⟨8, ?_⟩ <;> norm_num [Valid37Nat, natRem] <;> simp only [natRem] at * <;> omega
      | refine ⟨10, ?_⟩ <;> norm_num [Valid37Nat, natRem] <;> simp only [natRem] at * <;> omega

/-! Below `12301`, the same affine descent handles all but 328 values.  Those
exceptions have direct witnesses in `ConwayFifteenN1F37Small`; every finite
check in that module is reduced by the kernel in bounded chunks. -/

private theorem represents_F3_7_small (n : ℕ) (hn : 0 < n)
    (hbound : n ≤ 12300) (h9 : ¬9 ∣ n) :
    ∃ x y z w : ℤ, q37 x y z w = (n : ℤ) := by
  let nf : Fin 12301 := ⟨n, by omega⟩
  apply smallChoiceF37_elim
    (P := ∃ x y z w : ℤ, q37 x y z w = (n : ℤ)) nf
  · intro v _hd hv
    exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2,
      by simpa [q37, qF37Small, nf] using hv⟩
  · intro hz
    dsimp [nf] at hz
    omega
  · intro hnine
    apply (h9 ?_).elim
    simpa [nf] using hnine
  · intro _h6 t ht
    rcases ht with ⟨hv, hmpos, hm0, hm6⟩
    dsimp [nf] at hv hmpos hm0 hm6
    let m := n - 123 * t.val ^ 2
    have hm : 0 < m := by dsimp [m]; exact hmpos
    have hm0' : Nat.mod m 9 ≠ 0 := by dsimp [m]; exact hm0
    have hm6' : Nat.mod m 9 ≠ 6 := by dsimp [m]; exact hm6
    obtain ⟨a, b, c, habc⟩ := Ankeny113.represents_113 m hm
      (Ankeny113.avoids113_of_mod m hm6' hm0')
    have hmn : m + 123 * t.val ^ 2 = n := by dsimp [m]; omega
    have hmnZ : (m : ℤ) + 123 * (t.val : ℤ) ^ 2 = (n : ℤ) := by
      exact_mod_cast hmn
    apply from113_shift37 (N := (n : ℤ)) a b c (t.val : ℤ)
    · calc
        a ^ 2 + b ^ 2 + 3 * c ^ 2 + 123 * (t.val : ℤ) ^ 2 =
            (m : ℤ) + 123 * (t.val : ℤ) ^ 2 := by rw [habc]
        _ = (n : ℤ) := hmnZ
    · apply valid37_of_nat
      simpa [Valid37Nat, ValidF37Nat, nf] using hv
  · intro _h6 t ht
    rcases ht with ⟨hv, hmpos, hm9, hm0, hm54⟩
    dsimp [nf] at hv hmpos hm9 hm0 hm54
    let m := n - 123 * t.val ^ 2
    let u := m / 9
    have hmu : m = 9 * u := by
      dsimp [m, u]
      omega
    have hu : 0 < u := by dsimp [u, m]; omega
    have hu0 : Nat.mod u 9 ≠ 0 := by
      intro h
      dsimp [m, u] at hmu h
      simp only [natRem] at *
      omega
    have hu6 : Nat.mod u 9 ≠ 6 := by
      intro h
      dsimp [m, u] at hmu h
      simp only [natRem] at *
      omega
    obtain ⟨a, b, c, habc⟩ := Ankeny113.represents_113 u hu
      (Ankeny113.avoids113_of_mod u hu6 hu0)
    have hmn : m + 123 * t.val ^ 2 = n := by dsimp [m]; omega
    have hmnZ : (m : ℤ) + 123 * (t.val : ℤ) ^ 2 = (n : ℤ) := by
      exact_mod_cast hmn
    have hmuZ : (m : ℤ) = 9 * (u : ℤ) := by exact_mod_cast hmu
    apply from113_shift37 (N := (n : ℤ)) (3 * a) (3 * b) (3 * c) (t.val : ℤ)
    · calc
        (3 * a) ^ 2 + (3 * b) ^ 2 + 3 * (3 * c) ^ 2 +
            123 * (t.val : ℤ) ^ 2 =
            9 * (a ^ 2 + b ^ 2 + 3 * c ^ 2) + 123 * (t.val : ℤ) ^ 2 := by ring
        _ = 9 * (u : ℤ) + 123 * (t.val : ℤ) ^ 2 := by rw [habc]
        _ = (n : ℤ) := by omega
    · apply valid37_of_nat
      simpa [Valid37Nat, ValidF37Nat, nf] using hv

theorem represents_F3_7 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, q37 x y z w = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro hn
      by_cases h9 : 9 ∣ n
      · obtain ⟨m, rfl⟩ := h9
        obtain ⟨x, y, z, w, hxyzw⟩ := ih m (by omega) (by omega)
        refine ⟨3 * x, 3 * y, 3 * z, 3 * w, ?_⟩
        push_cast at hxyzw ⊢
        dsimp [q37] at hxyzw ⊢
        linear_combination 9 * hxyzw
      · by_cases hsmall : n ≤ 12300
        · exact represents_F3_7_small n hn hsmall h9
        · have hnlarge : 12300 < n := by omega
          by_cases h6 : Nat.mod n 9 = 6
          · obtain ⟨t, ht, hv, hmpos, hm9, hm0, hm54⟩ :=
              six_shift37 n hnlarge h6
            let m := n - 123 * t ^ 2
            let u := m / 9
            have hmu : m = 9 * u := by
              dsimp [m, u]
              omega
            have hu : 0 < u := by dsimp [u, m]; omega
            have hu0 : Nat.mod u 9 ≠ 0 := by
              intro h
              dsimp [m] at hm0
              dsimp [m, u] at hmu h
              simp only [natRem] at *
              omega
            have hu6 : Nat.mod u 9 ≠ 6 := by
              intro h
              dsimp [m] at hm54
              dsimp [m, u] at hmu h
              simp only [natRem] at *
              omega
            obtain ⟨a, b, c, habc⟩ := Ankeny113.represents_113 u hu
              (Ankeny113.avoids113_of_mod u hu6 hu0)
            have hmn : m + 123 * t ^ 2 = n := by dsimp [m]; omega
            have hmnZ : (m : ℤ) + 123 * (t : ℤ) ^ 2 = (n : ℤ) := by
              exact_mod_cast hmn
            have hmuZ : (m : ℤ) = 9 * (u : ℤ) := by exact_mod_cast hmu
            apply from113_shift37 (N := (n : ℤ)) (3 * a) (3 * b) (3 * c) (t : ℤ)
            · calc
                (3 * a) ^ 2 + (3 * b) ^ 2 + 3 * (3 * c) ^ 2 +
                    123 * (t : ℤ) ^ 2 =
                    9 * (a ^ 2 + b ^ 2 + 3 * c ^ 2) + 123 * (t : ℤ) ^ 2 := by ring
                _ = 9 * (u : ℤ) + 123 * (t : ℤ) ^ 2 := by rw [habc]
                _ = (n : ℤ) := by omega
            · simpa using valid37_of_nat hv
          · have h0 : Nat.mod n 9 ≠ 0 := by simp only [natRem]; omega
            obtain ⟨t, ht, hv, hmpos, hm0, hm6⟩ :=
              regular_shift37 n hnlarge h0 h6
            let m := n - 123 * t ^ 2
            have hm : 0 < m := by dsimp [m]; exact hmpos
            have hm0' : Nat.mod m 9 ≠ 0 := by dsimp [m]; exact hm0
            have hm6' : Nat.mod m 9 ≠ 6 := by dsimp [m]; exact hm6
            obtain ⟨a, b, c, habc⟩ := Ankeny113.represents_113 m hm
              (Ankeny113.avoids113_of_mod m hm6' hm0')
            have hmn : m + 123 * t ^ 2 = n := by dsimp [m]; omega
            have hmnZ : (m : ℤ) + 123 * (t : ℤ) ^ 2 = (n : ℤ) := by
              exact_mod_cast hmn
            apply from113_shift37 (N := (n : ℤ)) a b c (t : ℤ)
            · calc
                a ^ 2 + b ^ 2 + 3 * c ^ 2 + 123 * (t : ℤ) ^ 2 =
                    (m : ℤ) + 123 * (t : ℤ) ^ 2 := by rw [habc]
                _ = (n : ℤ) := hmnZ
            · simpa using valid37_of_nat hv

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1
