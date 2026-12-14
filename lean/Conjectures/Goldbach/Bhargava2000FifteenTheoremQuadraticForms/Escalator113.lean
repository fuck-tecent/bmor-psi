import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Remainders
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Ternary113
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.CoreBase

/- Adapted from the Conway–Schneeberger fifteen theorem formalization
by Kenta Kitamura. Copyright 2026 Kenta Kitamura.
Apache License, Version 2.0. Upstream revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Ported to the Goldbach toolchain. -/

/-! Escalating from x² + y² + 3z² by a vector of norm six closes this branch. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

open Matrix

namespace Node113

open Ankeny113

theorem avoid_nine_mul {v : ℕ} (h : ∀ a b : ℕ, v ≠ 9 ^ a * (9 * b + 6)) :
    ∀ a b : ℕ, 9 * v ≠ 9 ^ a * (9 * b + 6) := by
  intro a b hab
  cases a with
  | zero =>
    rw [pow_zero, one_mul] at hab
    omega
  | succ a' =>
    refine h a' b ?_
    have h9 : (9 : ℕ) ≠ 0 := by norm_num
    have : 9 * v = 9 * (9 ^ a' * (9 * b + 6)) := by rw [hab]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) this

theorem repr_133_of_one_mod_three (N : ℕ) (hN : 0 < N) (h3 : (Nat.mod N 3) = 1) :
    ∃ Z ξ η : ℤ, Z ^ 2 + 3 * ξ ^ 2 + 3 * η ^ 2 = (N : ℤ) := by
  simp only [natRemainder_eq] at *
  have h3N : (0 : ℕ) < 3 * N := by omega
  have havoid : ∀ a b : ℕ, 3 * N ≠ 9 ^ a * (9 * b + 6) := by
    intro a b hab
    cases a with
    | zero => rw [pow_zero, one_mul] at hab; omega
    | succ a' =>
      have h9 : (9 : ℕ) ∣ 3 * N := ⟨9 ^ a' * (9 * b + 6), by rw [hab]; ring⟩
      omega
  obtain ⟨X, Y, Z, hXYZ⟩ := represents_113 (3 * N) h3N havoid
  have hdec : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  have hz3 : (3 : ZMod 3) = 0 := by decide
  have hmod : ((X : ZMod 3)) ^ 2 + ((Y : ZMod 3)) ^ 2 = 0 := by
    have hcast := congrArg (fun t : ℤ => (t : ZMod 3)) hXYZ
    push_cast at hcast
    linear_combination hcast + (-((Z : ZMod 3) ^ 2)) * hz3
      + ((N : ZMod 3)) * hz3
  obtain ⟨hX0, hY0⟩ := hdec _ _ hmod
  obtain ⟨ξ, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd X 3).mp hX0
  obtain ⟨η, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd Y 3).mp hY0
  push_cast at hXYZ
  refine ⟨Z, ξ, η, ?_⟩
  have h3ne : (3 : ℤ) ≠ 0 := by norm_num
  refine mul_left_cancel₀ h3ne ?_
  linear_combination hXYZ

theorem univ_cross113 (k : ℕ) (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
      x ^ 2 + y ^ 2 + 3 * z ^ 2 + 2 * z * w + (k : ℤ) * w ^ 2 = (n : ℤ) := by
  intro n hn
  by_cases hnk : n < k
  ·
    have hav : ∀ a b : ℕ, n ≠ 9 ^ a * (9 * b + 6) := by
      intro a b hab
      have h1 : 1 ≤ 9 ^ a := Nat.one_le_pow a 9 (by norm_num)
      have h2 : 9 * b + 6 ≤ 9 ^ a * (9 * b + 6) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    obtain ⟨x, y, z, h⟩ := represents_113 n hn hav
    exact ⟨x, y, z, 0, by linear_combination h⟩
  · have hnk' : k ≤ n := by omega
    have hN3 : (HMod.hMod (3 * (n - k) + 1) 3) = 1 := by omega
    have hN0 : 0 < 3 * (n - k) + 1 := by omega
    obtain ⟨Z, ξ, η, hZ⟩ := repr_133_of_one_mod_three _ hN0 hN3
    have hcast : ((3 * (n - k) + 1 : ℕ) : ℤ) = 3 * (n : ℤ) - 3 * (k : ℤ) + 1 := by
      push_cast
      omega
    rw [hcast] at hZ
    have h3Z : ¬ (3 : ℤ) ∣ Z := by
      rintro ⟨j, rfl⟩
      have h31 : (3 : ℤ) ∣ 3 * (n : ℤ) - 3 * (k : ℤ) + 1 := by
        refine ⟨3 * j ^ 2 + ξ ^ 2 + η ^ 2, ?_⟩
        linear_combination -hZ
      omega
    set W : ℤ := if (HMod.hMod Z 3) = 1 then Z else -Z with hWdef
    have hW2 : W ^ 2 = Z ^ 2 := by
      rw [hWdef]
      split_ifs <;> ring
    have hW3 : (HMod.hMod W 3) = 1 := by
      rw [hWdef]
      split_ifs with h
      · exact h
      · omega
    obtain ⟨z, hz⟩ : ∃ z : ℤ, W = 3 * z + 1 := ⟨(W - 1) / 3, by omega⟩
    refine ⟨ξ, η, z, 1, ?_⟩
    have h3ne : (3 : ℤ) ≠ 0 := by norm_num
    refine mul_left_cancel₀ h3ne ?_
    linear_combination hZ + hW2 - (W + 3 * z + 1) * hz

theorem univ_diag113 (c : ℕ) (hc1 : 1 ≤ c) (hc6 : c ≤ 6) :
    ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
      x ^ 2 + y ^ 2 + 3 * z ^ 2 + (c : ℤ) * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h9 : 9 ∣ n
    · obtain ⟨n', rfl⟩ := h9
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨3 * x, 3 * y, 3 * z, 3 * w, by push_cast; linear_combination (9 : ℤ) * h⟩
    · by_cases h6 : (HMod.hMod n 9) = 6
      ·
        rcases Nat.lt_or_ge c 6 with hc5 | hc6'
        ·
          have hnc0 : 0 < n - c := by omega
          have havoid := avoids113_of_mod (n - c) (by rw [natRemainder_eq]; omega) (by rw [natRemainder_eq]; omega)
          obtain ⟨x, y, z, h⟩ := represents_113 (n - c) hnc0 havoid
          refine ⟨x, y, z, 1, ?_⟩
          have hcast : ((n - c : ℕ) : ℤ) = (n : ℤ) - (c : ℤ) := by
            push_cast
            omega
          rw [hcast] at h
          linear_combination h
        ·
          have hc : c = 6 := by omega
          subst hc
          by_cases hn6 : n = 6
          · exact ⟨0, 0, 0, 1, by rw [hn6]; norm_num⟩
          · have hn15 : 15 ≤ n := by omega
            set n₀ : ℕ := (n - 6) / 9 with hn₀
            have hn₀eq : n = 9 * n₀ + 6 := by omega
            have hn₀1 : 1 ≤ n₀ := by omega
            by_cases hPex : ∃ a b : ℕ, n₀ = 9 ^ a * (9 * b + 6)
            case neg =>
              have hP : ∀ a b : ℕ, n₀ ≠ 9 ^ a * (9 * b + 6) := by
                intro a b hab
                exact hPex ⟨a, b, hab⟩
              obtain ⟨x, y, z, h⟩ := represents_113 (9 * n₀) (by omega)
                (avoid_nine_mul hP)
              refine ⟨x, y, z, 1, ?_⟩
              have hcast : ((9 * n₀ : ℕ) : ℤ) = (n : ℤ) - 6 := by
                push_cast
                omega
              rw [hcast] at h
              linear_combination h
            case pos =>
              obtain ⟨a, b, hab⟩ := hPex
              have hn₀mod : (HMod.hMod n₀ 9) = 6 ∨ (HMod.hMod n₀ 9) = 0 := by
                cases a with
                | zero =>
                  left
                  rw [pow_zero, one_mul] at hab
                  omega
                | succ a' =>
                  right
                  have h9d : (9 : ℕ) ∣ n₀ := ⟨9 ^ a' * (9 * b + 6), by rw [hab]; ring⟩
                  omega
              have hn₀6 : 6 ≤ n₀ := by
                have h1 : 1 ≤ 9 ^ a := Nat.one_le_pow a 9 (by norm_num)
                have h2 : 9 * b + 6 ≤ 9 ^ a * (9 * b + 6) :=
                  Nat.le_mul_of_pos_left _ (by omega)
                omega
              have havoid2 := avoids113_of_mod (n₀ - 2) (by rw [natRemainder_eq]; omega) (by rw [natRemainder_eq]; omega)
              obtain ⟨x, y, z, h⟩ := represents_113 (9 * (n₀ - 2)) (by omega)
                (avoid_nine_mul havoid2)
              refine ⟨x, y, z, 2, ?_⟩
              have hcast : ((9 * (n₀ - 2) : ℕ) : ℤ) = (n : ℤ) - 24 := by
                push_cast
                omega
              rw [hcast] at h
              linear_combination h
      ·
        have havoid := avoids113_of_mod n h6 (by rw [natRemainder_eq]; omega)
        obtain ⟨x, y, z, h⟩ := represents_113 n hn havoid
        exact ⟨x, y, z, 0, by linear_combination h⟩

lemma evalQ_diag113c (c : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,1,0,0;0,0,3,0;0,0,0,c] x
      = x 0 ^ 2 + x 1 ^ 2 + 3 * x 2 ^ 2 + c * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma isUniversal_diag113c (c : ℤ)
    (huniv : ∀ n : ℕ, 0 < n →
      ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 + c * w ^ 2 = (n : ℤ)) :
    IsUniversal !![1,0,0,0;0,1,0,0;0,0,3,0;0,0,0,c] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := huniv m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_diag113c]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  exact h

lemma evalQ_cross113 (k : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,1,0,0;0,0,3,1;0,0,1,k] x
      = x 0 ^ 2 + x 1 ^ 2 + 3 * x 2 ^ 2 + 2 * x 2 * x 3 + k * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma isUniversal_cross113 (k : ℕ) (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    IsUniversal !![1,0,0,0;0,1,0,0;0,0,3,1;0,0,1,(k : ℤ)] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := univ_cross113 k hk1 hk6 m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_cross113]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination h

lemma univ_1131poly : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 + (1 : ℤ) * w ^ 2 = (n : ℤ) := by
  intro n hn
  obtain ⟨x, y, z, w, h⟩ := Ternary.univ_1113 n hn
  exact ⟨x, y, w, z, by linear_combination h⟩

lemma univ_1132poly : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 + (2 : ℤ) * w ^ 2 = (n : ℤ) := by
  intro n hn
  obtain ⟨x, y, z, w, h⟩ := Ternary.univ_112_odd 3 (by norm_num) (by norm_num)
    (by norm_num) n hn
  exact ⟨x, y, w, z, by push_cast at h ⊢; linear_combination h⟩

theorem universal_of_diag113_child {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {k : ℤ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    (h : EmbedsGram !![1,0,0,0;0,1,0,0;0,0,3,0;0,0,0,k] Q) :
    IsUniversal Q := by
  interval_cases k
  · exact h.isUniversal (isUniversal_diag113c 1 univ_1131poly)
  · exact h.isUniversal (isUniversal_diag113c 2 univ_1132poly)
  · exact h.isUniversal (isUniversal_diag113c 3
      (by exact_mod_cast univ_diag113 3 (by norm_num) (by norm_num)))
  · exact h.isUniversal (isUniversal_diag113c 4
      (by exact_mod_cast univ_diag113 4 (by norm_num) (by norm_num)))
  · exact h.isUniversal (isUniversal_diag113c 5
      (by exact_mod_cast univ_diag113 5 (by norm_num) (by norm_num)))
  · exact h.isUniversal (isUniversal_diag113c 6
      (by exact_mod_cast univ_diag113 6 (by norm_num) (by norm_num)))

theorem universal_of_cross113_child {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {k : ℤ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    (h : EmbedsGram !![1,0,0,0;0,1,0,0;0,0,3,1;0,0,1,k] Q) :
    IsUniversal Q := by
  have hkN : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
  refine h.isUniversal ?_
  rw [← hkN]
  exact isUniversal_cross113 k.toNat (by omega) (by omega)

theorem embeds_quaternary_of_113 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (h : EmbedsGram !![1,0,0;0,1,0;0,0,3] Q) (h6 : Represents Q 6) :
    (∃ k : ℤ, 1 ≤ k ∧ k ≤ 6 ∧
      EmbedsGram !![1,0,0,0;0,1,0,0;0,0,3,0;0,0,0,k] Q) ∨
    (∃ k : ℤ, 1 ≤ k ∧ k ≤ 6 ∧
      EmbedsGram !![1,0,0,0;0,1,0,0;0,0,3,1;0,0,1,k] Q) := by
  obtain ⟨V, hV⟩ := h
  obtain ⟨V', hblock, hlast, hbound⟩ :=
    Fifteen.escalation_step hs hpos V (t := 6) h6
  set P' := V' * Q * V'ᵀ with hP'
  have hsymm : P'.IsSymm := Fifteen.isSymm_gram hs V'
  have h00 : P' 0 0 = 1 := by have h := hblock 0 0; rw [hV] at h; simpa using h
  have h01 : P' 0 1 = 0 := by have h := hblock 0 1; rw [hV] at h; simpa using h
  have h02 : P' 0 2 = 0 := by have h := hblock 0 2; rw [hV] at h; simpa using h
  have h11 : P' 1 1 = 1 := by have h := hblock 1 1; rw [hV] at h; simpa using h
  have h12 : P' 1 2 = 0 := by have h := hblock 1 2; rw [hV] at h; simpa using h
  have h22 : P' 2 2 = 3 := by have h := hblock 2 2; rw [hV] at h; simpa using h
  have h33 : P' 3 3 = 6 := by simpa using hlast
  have hsym : ∀ i j : Fin 4, P' j i = P' i j := by
    intro i j
    have := congrArg (fun M => M i j) hsymm.eq
    simpa [Matrix.transpose_apply] using this
  set a := P' 0 3 with hadef
  set b := P' 1 3 with hbdef
  set c := P' 2 3 with hcdef
  have hPmat : P' = !![1,0,0,a; 0,1,0,b; 0,0,3,c; a,b,c,6] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using h00
    · simpa using h01
    · simpa using h02
    · simp [hadef]
    · rw [show ((⟨1, by norm_num⟩ : Fin 4)) = (1 : Fin 4) from rfl,
        show ((⟨0, by norm_num⟩ : Fin 4)) = (0 : Fin 4) from rfl, hsym 0 1]
      simpa using h01
    · simpa using h11
    · simpa using h12
    · simp [hbdef]
    · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = (2 : Fin 4) from rfl,
        show ((⟨0, by norm_num⟩ : Fin 4)) = (0 : Fin 4) from rfl, hsym 0 2]
      simpa using h02
    · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = (2 : Fin 4) from rfl,
        show ((⟨1, by norm_num⟩ : Fin 4)) = (1 : Fin 4) from rfl, hsym 1 2]
      simpa using h12
    · simpa using h22
    · simp [hcdef]
    · rw [show ((⟨3, by norm_num⟩ : Fin 4)) = (3 : Fin 4) from rfl,
        show ((⟨0, by norm_num⟩ : Fin 4)) = (0 : Fin 4) from rfl, hsym 0 3]
      simp [hadef]
    · rw [show ((⟨3, by norm_num⟩ : Fin 4)) = (3 : Fin 4) from rfl,
        show ((⟨1, by norm_num⟩ : Fin 4)) = (1 : Fin 4) from rfl, hsym 1 3]
      simp [hbdef]
    · rw [show ((⟨3, by norm_num⟩ : Fin 4)) = (3 : Fin 4) from rfl,
        show ((⟨2, by norm_num⟩ : Fin 4)) = (2 : Fin 4) from rfl, hsym 2 3]
      simp [hcdef]
    · simpa using h33
  have hembed₀ : EmbedsGram !![1,0,0,a; 0,1,0,b; 0,0,3,c; a,b,c,6] Q :=
    ⟨V', by rw [← hPmat]⟩
  clear hPmat h00 h01 h02 h11 h12 h22 h33 hsym
  obtain ⟨a, b, c, hembed⟩ : ∃ x y z : ℤ,
      EmbedsGram !![1,0,0,x; 0,1,0,y; 0,0,3,z; x,y,z,6] Q := ⟨a, b, c, hembed₀⟩
  obtain ⟨q, r, hqr, hr⟩ : ∃ q r : ℤ, c = 3 * q + r ∧ (r = 0 ∨ r = 1 ∨ r = 2) :=
    ⟨c / 3, (HMod.hMod c 3), by omega, by omega⟩
  rw [hqr] at hembed
  rcases hr with rfl | rfl | rfl
  ·
    left
    have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-b,-q,1]
    have hUP : !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-b,-q,1]
        * !![1,0,0,a; 0,1,0,b; 0,0,3,(3*q+0); a,b,(3*q+0),6]
        * !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-b,-q,1]ᵀ
        = !![1,0,0,0; 0,1,0,0; 0,0,3,0;
            0,0,0, 6 - a^2 - b^2 - 3*q^2] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
        ring
    rw [hUP] at hconj
    have hpsd'' : ∀ v : Fin 4 → ℤ,
        0 ≤ evalQ !![1,0,0,0; 0,1,0,0; 0,0,3,0;
          0,0,0, 6 - a^2 - b^2 - 3*q^2] v := by
      obtain ⟨W, hW⟩ := hconj
      intro v
      rw [← hW, Fifteen.evalQ_pullback]
      exact Fifteen.IsPositiveQ.psd hpos _
    have hk0 : 0 ≤ 6 - a ^ 2 - b ^ 2 - 3 * q ^ 2 := by
      have hval := hpsd'' ![0, 0, 0, 1]
      have hval' : (0 : ℤ) ≤ evalQ
          ((!![1,0,0,0; 0,1,0,0; 0,0,3,0;
            0,0,0, 6 - a^2 - b^2 - 3*q^2]) :
            Matrix (Fin 4) (Fin 4) ℤ) ![0, 0, 0, 1] := hval
      simp [evalQ, Fin.sum_univ_four] at hval'
      nlinarith [hval']
    have hkne : 6 - a ^ 2 - b ^ 2 - 3 * q ^ 2 ≠ 0 := by
      intro h0
      exact Q113M_not_represents_6
        (rep113M a b q 6 (by nlinarith [h0]))
    refine ⟨6 - a ^ 2 - b ^ 2 - 3 * q ^ 2, ?_, ?_, hconj⟩
    · rcases lt_or_eq_of_le hk0 with h' | h'
      · nlinarith [Int.add_one_le_iff.mpr h']
      · exact absurd h'.symm hkne
    · nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg q]
  ·
    right
    have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-b,-q,1]
    have hUP : !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-b,-q,1]
        * !![1,0,0,a; 0,1,0,b; 0,0,3,(3*q+1); a,b,(3*q+1),6]
        * !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-b,-q,1]ᵀ
        = !![1,0,0,0; 0,1,0,0; 0,0,3,1;
            0,0,1, 6 - a^2 - b^2 - 3*q^2 - 2*q] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
        ring
    rw [hUP] at hconj
    have hpsd'' : ∀ v : Fin 4 → ℤ,
        0 ≤ evalQ !![1,0,0,0; 0,1,0,0; 0,0,3,1;
          0,0,1, 6 - a^2 - b^2 - 3*q^2 - 2*q] v := by
      obtain ⟨W, hW⟩ := hconj
      intro v
      rw [← hW, Fifteen.evalQ_pullback]
      exact Fifteen.IsPositiveQ.psd hpos _
    have hk1 : 0 ≤ 9 * (6 - a ^ 2 - b ^ 2 - 3 * q ^ 2 - 2 * q) - 3 := by
      have hval := hpsd'' ![0, 0, 1, -3]
      have hval' : (0 : ℤ) ≤ evalQ
          ((!![1,0,0,0; 0,1,0,0; 0,0,3,1;
            0,0,1, 6 - a^2 - b^2 - 3*q^2 - 2*q]) :
            Matrix (Fin 4) (Fin 4) ℤ) ![0, 0, 1, -3] := hval
      simp [evalQ, Fin.sum_univ_four] at hval'
      nlinarith [hval']
    refine ⟨6 - a ^ 2 - b ^ 2 - 3 * q ^ 2 - 2 * q, by omega, ?_, hconj⟩
    have hq32 : 0 ≤ q * (3 * q + 2) := by
      rcases lt_trichotomy q 0 with h' | h' | h'
      · nlinarith
      · nlinarith
      · nlinarith
    nlinarith [sq_nonneg a, sq_nonneg b, hq32]
  ·
    right
    have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,-1,0; -a,-b,-(q+1),1]
    have hUP : !![1,0,0,0; 0,1,0,0; 0,0,-1,0; -a,-b,-(q+1),1]
        * !![1,0,0,a; 0,1,0,b; 0,0,3,(3*q+2); a,b,(3*q+2),6]
        * !![1,0,0,0; 0,1,0,0; 0,0,-1,0; -a,-b,-(q+1),1]ᵀ
        = !![1,0,0,0; 0,1,0,0; 0,0,3,1;
            0,0,1, 6 - a^2 - b^2 - 3*q^2 - 4*q - 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
        ring
    rw [hUP] at hconj
    have hpsd'' : ∀ v : Fin 4 → ℤ,
        0 ≤ evalQ !![1,0,0,0; 0,1,0,0; 0,0,3,1;
          0,0,1, 6 - a^2 - b^2 - 3*q^2 - 4*q - 1] v := by
      obtain ⟨W, hW⟩ := hconj
      intro v
      rw [← hW, Fifteen.evalQ_pullback]
      exact Fifteen.IsPositiveQ.psd hpos _
    have hk1 : 0 ≤ 9 * (6 - a ^ 2 - b ^ 2 - 3 * q ^ 2 - 4 * q - 1) - 3 := by
      have hval := hpsd'' ![0, 0, 1, -3]
      have hval' : (0 : ℤ) ≤ evalQ
          ((!![1,0,0,0; 0,1,0,0; 0,0,3,1;
            0,0,1, 6 - a^2 - b^2 - 3*q^2 - 4*q - 1]) :
            Matrix (Fin 4) (Fin 4) ℤ) ![0, 0, 1, -3] := hval
      simp [evalQ, Fin.sum_univ_four] at hval'
      nlinarith [hval']
    refine ⟨6 - a ^ 2 - b ^ 2 - 3 * q ^ 2 - 4 * q - 1, by omega, ?_, hconj⟩
    have hq41 : 0 ≤ (q + 1) * (3 * q + 1) := by
      rcases lt_trichotomy q 0 with h' | h' | h'
      · nlinarith
      · nlinarith
      · nlinarith
    nlinarith [sq_nonneg a, sq_nonneg b, hq41]

theorem universal_of_embeds_113 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (h : EmbedsGram !![1,0,0;0,1,0;0,0,3] Q) (h6 : Represents Q 6) :
    IsUniversal Q := by
  rcases embeds_quaternary_of_113 hs hpos h h6 with
    ⟨k, hk1, hk6, hemb⟩ | ⟨k, hk1, hk6, hemb⟩
  · exact universal_of_diag113_child hk1 hk6 hemb
  · exact universal_of_cross113_child hk1 hk6 hemb

end Node113

theorem nodeClosed_113 : NodeClosed !![1,0,0;0,1,0;0,0,3] 6 :=
  fun hs hpos h h6 => Node113.universal_of_embeds_113 hs hpos h h6

theorem conway_fifteen_of_three_nodes
    (H123 : NodeClosed !![1,0,0;0,2,0;0,0,3] 10)
    (H125 : NodeClosed₂ !![1,0,0;0,2,0;0,0,5] 10 15)
    (HN1 : NodeClosed₂ !![1,0,0;0,2,1;0,1,4] 7 10)
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (hsymm : Q.IsSymm) (hpos : IsPositiveQ Q) :
    IsUniversal Q ↔ ∀ k ∈ Finset.Icc (1 : ℤ) 15, Represents Q k :=
  conway_fifteen_of_nodes nodeClosed_113 H123 H125 HN1 Q hsymm hpos

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen
