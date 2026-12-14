import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Core02

/- Adapted for the Goldbach task from Kenta Kitamura, Conway-Schneeberger Fifteen Theorem, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c. Copyright 2026 Kenta Kitamura. Apache License 2.0. -/
namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

open Matrix

lemma s3s_pair_0 (M : ℤ)
    (h : ∃ p q r : ℤ, p ^ 2 + q ^ 2 + r ^ 2 = M) :
    ∃ x A B : ℤ, x ^ 2 + A ^ 2 + B ^ 2 = M ∧ (HMod.hMod (A - B) 3) = 0 := by
  obtain ⟨p, q, r, hpqr⟩ := h
  by_cases hp : (HMod.hMod p 3) = 0
  · by_cases hq : (HMod.hMod q 3) = 0
    · exact ⟨r, p, q, by linear_combination hpqr, by omega⟩
    · by_cases hr : (HMod.hMod r 3) = 0
      · exact ⟨q, p, r, by linear_combination hpqr, by omega⟩
      · rcases (by omega : (HMod.hMod q 3) = 1 ∨ (HMod.hMod q 3) = 2) with h1 | h1 <;>
          rcases (by omega : (HMod.hMod r 3) = 1 ∨ (HMod.hMod r 3) = 2) with h2 | h2
        · exact ⟨p, q, r, by linear_combination hpqr, by omega⟩
        · exact ⟨p, q, -r, by linear_combination hpqr, by omega⟩
        · exact ⟨p, q, -r, by linear_combination hpqr, by omega⟩
        · exact ⟨p, q, r, by linear_combination hpqr, by omega⟩
  · by_cases hq : (HMod.hMod q 3) = 0
    · by_cases hr : (HMod.hMod r 3) = 0
      · exact ⟨p, q, r, by linear_combination hpqr, by omega⟩
      · rcases (by omega : (HMod.hMod p 3) = 1 ∨ (HMod.hMod p 3) = 2) with h1 | h1 <;>
          rcases (by omega : (HMod.hMod r 3) = 1 ∨ (HMod.hMod r 3) = 2) with h2 | h2
        · exact ⟨q, p, r, by linear_combination hpqr, by omega⟩
        · exact ⟨q, p, -r, by linear_combination hpqr, by omega⟩
        · exact ⟨q, p, -r, by linear_combination hpqr, by omega⟩
        · exact ⟨q, p, r, by linear_combination hpqr, by omega⟩
    · rcases (by omega : (HMod.hMod p 3) = 1 ∨ (HMod.hMod p 3) = 2) with h1 | h1 <;>
        rcases (by omega : (HMod.hMod q 3) = 1 ∨ (HMod.hMod q 3) = 2) with h2 | h2
      · exact ⟨r, p, q, by linear_combination hpqr, by omega⟩
      · exact ⟨r, p, -q, by linear_combination hpqr, by omega⟩
      · exact ⟨r, p, -q, by linear_combination hpqr, by omega⟩
      · exact ⟨r, p, q, by linear_combination hpqr, by omega⟩

lemma s3s_pair_key (M : ℤ) (d : ℤ) (hd : d = 1 ∨ d = 2)
    (u v w : ℤ) (hu : (HMod.hMod u 3) ≠ 0) (huvw : u ^ 2 + v ^ 2 + w ^ 2 = M) :
    ∃ x A B : ℤ, x ^ 2 + A ^ 2 + B ^ 2 = M ∧ (HMod.hMod (A - B) 3) = d := by
  rcases (by omega : (HMod.hMod u 3) = 1 ∨ (HMod.hMod u 3) = 2) with hu' | hu' <;>
    rcases (by omega : (HMod.hMod v 3) = 0 ∨ (HMod.hMod v 3) = 1 ∨ (HMod.hMod v 3) = 2) with hv' | hv' | hv' <;>
      rcases hd with rfl | rfl
  · exact ⟨w, u, v, by linear_combination huvw, by omega⟩
  · exact ⟨w, v, u, by linear_combination huvw, by omega⟩
  · exact ⟨w, -u, v, by linear_combination huvw, by omega⟩
  · exact ⟨w, u, -v, by linear_combination huvw, by omega⟩
  · exact ⟨w, v, u, by linear_combination huvw, by omega⟩
  · exact ⟨w, u, v, by linear_combination huvw, by omega⟩
  · exact ⟨w, v, u, by linear_combination huvw, by omega⟩
  · exact ⟨w, u, v, by linear_combination huvw, by omega⟩
  · exact ⟨w, u, v, by linear_combination huvw, by omega⟩
  · exact ⟨w, v, u, by linear_combination huvw, by omega⟩
  · exact ⟨w, u, -v, by linear_combination huvw, by omega⟩
  · exact ⟨w, -u, v, by linear_combination huvw, by omega⟩

lemma s3s_pair_diff (M : ℤ) (d : ℤ) (hd : d = 1 ∨ d = 2)
    (hM9 : (HMod.hMod M 9) ≠ 0)
    (h : ∃ p q r : ℤ, p ^ 2 + q ^ 2 + r ^ 2 = M) :
    ∃ x A B : ℤ, x ^ 2 + A ^ 2 + B ^ 2 = M ∧ (HMod.hMod (A - B) 3) = d := by
  obtain ⟨p, q, r, hpqr⟩ := h
  by_cases hp : (HMod.hMod p 3) = 0
  · by_cases hq : (HMod.hMod q 3) = 0
    · have hr : (HMod.hMod r 3) ≠ 0 := by
        intro hr
        obtain ⟨p', hp'⟩ : ∃ t, p = 3 * t := ⟨p / 3, by omega⟩
        obtain ⟨q', hq'⟩ : ∃ t, q = 3 * t := ⟨q / 3, by omega⟩
        obtain ⟨r', hr'⟩ : ∃ t, r = 3 * t := ⟨r / 3, by omega⟩
        apply hM9
        have h9 : M = 9 * (p' ^ 2 + q' ^ 2 + r' ^ 2) := by
          rw [hp', hq', hr'] at hpqr
          linear_combination -hpqr
        omega
      exact s3s_pair_key M d hd r p q hr (by linear_combination hpqr)
    · exact s3s_pair_key M d hd q p r hq (by linear_combination hpqr)
  · exact s3s_pair_key M d hd p q r hp hpqr

lemma CN1_assemble (k n : ℕ) (s x A B : ℤ)
    (h3 : (3 : ℤ) ∣ (A - B - 2 * s))
    (hAB : x ^ 2 + A ^ 2 + B ^ 2 = (n : ℤ) - (9 * (k : ℤ) - 2) * s ^ 2) :
    ∃ X Y Z W : ℤ, X ^ 2 + 2 * Y ^ 2 + 2 * Y * Z + 5 * Z ^ 2 + 2 * Z * W
      + (k : ℤ) * W ^ 2 = (n : ℤ) := by
  obtain ⟨z, hz⟩ := h3
  refine ⟨x, B + s + z, z, 3 * s, ?_⟩
  linear_combination hAB - (A + B + 2 * s + 3 * z) * hz

lemma CN2_assemble (k n : ℕ) (s x A B : ℤ)
    (h3 : (3 : ℤ) ∣ (A - B - 4 * s))
    (hAB : x ^ 2 + A ^ 2 + B ^ 2 = (n : ℤ) - (9 * (k : ℤ) - 8) * s ^ 2) :
    ∃ X Y Z W : ℤ, X ^ 2 + 2 * Y ^ 2 + 2 * Y * Z + 5 * Z ^ 2 + 4 * Z * W
      + (k : ℤ) * W ^ 2 = (n : ℤ) := by
  obtain ⟨z, hz⟩ := h3
  refine ⟨x, B + 2 * s + z, z, 3 * s, ?_⟩
  linear_combination hAB - (A + B + 4 * s + 3 * z) * hz

lemma CN3_assemble (k n : ℕ) (s x A B : ℤ)
    (h3 : (3 : ℤ) ∣ (A - B - s))
    (hAB : x ^ 2 + A ^ 2 + B ^ 2 = (n : ℤ) - (9 * (k : ℤ) - 5) * s ^ 2) :
    ∃ X Y Z W : ℤ, X ^ 2 + 2 * Y ^ 2 + 2 * Y * Z + 5 * Z ^ 2 + 2 * Y * W
      + 2 * Z * W + (k : ℤ) * W ^ 2 = (n : ℤ) := by
  obtain ⟨z, hz⟩ := h3
  refine ⟨x, B - s + z, z, 3 * s, ?_⟩
  linear_combination hAB - (A + B + s + 3 * z) * hz

lemma CN4_assemble (k n : ℕ) (t x A B : ℤ)
    (h3 : (3 : ℤ) ∣ (A - B - t))
    (hAB : x ^ 2 + A ^ 2 + B ^ 2 = (n : ℤ) - ((k : ℤ) - 1) * t ^ 2) :
    ∃ X Y Z W : ℤ, X ^ 2 + 2 * Y ^ 2 + 2 * Y * Z + 5 * Z ^ 2 + 2 * Y * W
      + 4 * Z * W + (k : ℤ) * W ^ 2 = (n : ℤ) := by
  obtain ⟨z, hz⟩ := h3
  refine ⟨x, B + z, z, t, ?_⟩
  linear_combination hAB - (A + B + t + 3 * z) * hz

lemma evalQ_CN1 (k : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,2,1,0;0,1,5,1;0,0,1,k] x
      = x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 1 * x 2 + 5 * x 2 ^ 2
        + 2 * x 2 * x 3 + k * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma evalQ_CN2 (k : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,2,1,0;0,1,5,2;0,0,2,k] x
      = x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 1 * x 2 + 5 * x 2 ^ 2
        + 4 * x 2 * x 3 + k * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma evalQ_CN3 (k : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,2,1,1;0,1,5,1;0,1,1,k] x
      = x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 1 * x 2 + 5 * x 2 ^ 2
        + 2 * x 1 * x 3 + 2 * x 2 * x 3 + k * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma evalQ_CN4 (k : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,2,1,1;0,1,5,2;0,1,2,k] x
      = x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 1 * x 2 + 5 * x 2 ^ 2
        + 2 * x 1 * x 3 + 4 * x 2 * x 3 + k * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma isUniversal_CN1 (k : ℤ)
    (huniv : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 2 * z * w
        + k * w ^ 2 = (n : ℤ)) :
    IsUniversal !![1,0,0,0;0,2,1,0;0,1,5,1;0,0,1,k] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := huniv m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_CN1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination h

lemma isUniversal_CN2 (k : ℤ)
    (huniv : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 4 * z * w
        + k * w ^ 2 = (n : ℤ)) :
    IsUniversal !![1,0,0,0;0,2,1,0;0,1,5,2;0,0,2,k] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := huniv m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_CN2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination h

lemma isUniversal_CN3 (k : ℤ)
    (huniv : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 2 * y * w + 2 * z * w
        + k * w ^ 2 = (n : ℤ)) :
    IsUniversal !![1,0,0,0;0,2,1,1;0,1,5,1;0,1,1,k] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := huniv m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_CN3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination h

lemma isUniversal_CN4 (k : ℤ)
    (huniv : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 2 * y * w + 4 * z * w
        + k * w ^ 2 = (n : ℤ)) :
    IsUniversal !![1,0,0,0;0,2,1,1;0,1,5,2;0,1,2,k] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := huniv m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_CN4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination h

lemma isUniversal_CN1_1 :
    IsUniversal !![1,0,0,0;0,2,1,0;0,1,5,1;0,0,1,1] := by
  have hemb : EmbedsGram !![1,0,0,0;0,1,0,0;0,0,2,0;0,0,0,14]
      !![1,0,0,0;0,2,1,0;0,1,5,1;0,0,1,1] :=
    ⟨!![-1,0,0,0; 0,0,0,-1; 0,-1,0,0; 0,-1,2,-2], by decide⟩
  exact hemb.isUniversal (isUniversal_diag112c 14 Ternary.univ_11214)

lemma isUniversal_CN2_1 :
    IsUniversal !![1,0,0,0;0,2,1,0;0,1,5,2;0,0,2,1] := by
  have hemb : EmbedsGram !![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,1]
      !![1,0,0,0;0,2,1,0;0,1,5,2;0,0,2,1] :=
    ⟨!![-1,0,0,0; 0,-1,1,-2; 0,0,-1,2; 0,0,0,-1], by decide⟩
  exact hemb.isUniversal (isUniversal_diag111c 1 univ_1111poly)

lemma isUniversal_CN2_2 :
    IsUniversal !![1,0,0,0;0,2,1,0;0,1,5,2;0,0,2,2] := by
  have hemb : EmbedsGram !![1,0,0,0;0,2,0,1;0,0,2,0;0,1,0,3]
      !![1,0,0,0;0,2,1,0;0,1,5,2;0,0,2,2] :=
    ⟨!![-1,0,0,0; 0,-1,0,0; 0,0,0,-1; 0,-1,1,-1], by decide⟩
  have hA : IsUniversal !![1,0,0,0;0,2,0,1;0,0,2,0;0,1,0,3] := by
    have h := isUniversal_crossA122 3 (by norm_num) (by norm_num)
    simpa using h
  exact hemb.isUniversal hA

lemma isUniversal_CN3_1 :
    IsUniversal !![1,0,0,0;0,2,1,1;0,1,5,1;0,1,1,1] := by
  have hemb : EmbedsGram !![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,4]
      !![1,0,0,0;0,2,1,1;0,1,5,1;0,1,1,1] :=
    ⟨!![-1,0,0,0; 0,-1,0,1; 0,0,0,-1; 0,0,-1,1], by decide⟩
  exact hemb.isUniversal (isUniversal_diag111c 4 Ternary.univ_1114)

lemma zmod16_kill (c d e : ℤ) (x y : ℤ)
    (hdec : ∀ a b : ZMod 16, ¬ (2 * a ^ 2 + (2 * b + (c : ZMod 16)) ^ 2
      = (e : ZMod 16)))
    (h : 2 * x ^ 2 + (2 * y + c) ^ 2 + d = 14) (hde : e = 14 - d) : False := by
  apply hdec (x : ZMod 16) (y : ZMod 16)
  have h' := congrArg (fun t : ℤ => (t : ZMod 16)) h
  push_cast at h'
  have he : (e : ZMod 16) = (14 : ZMod 16) - (d : ZMod 16) := by
    rw [hde]
    push_cast
    ring
  rw [he]
  linear_combination h'

lemma CN4_1_not_represents_7 :
    ¬ Represents !![1,0,0,0;0,2,1,1;0,1,5,2;0,1,2,1] (7 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_CN4] at hv
  have h7 : ThreeSquares.IsSum3Sq 7 :=
    ⟨v 0, v 3 + v 1 + 2 * v 2, v 1 - v 2, by linear_combination hv⟩
  have h70 := ThreeSquares.not_isSum3Sq_form 0 0
  norm_num at h70
  exact h70 h7

lemma CN1_2_not_represents_7 :
    ¬ Represents !![1,0,0,0;0,2,1,0;0,1,5,1;0,0,1,2] (7 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_CN1] at hv
  have hdbl : 2 * v 0 ^ 2 + (2 * v 1 + v 2) ^ 2 + 9 * v 2 ^ 2 + 4 * v 2 * v 3 + 4 * v 3 ^ 2 = 14 := by linear_combination 2 * hv
  have hz2 : v 2 ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + v 2), sq_nonneg (v 2 + v 3), sq_nonneg (v 3)]
  have hw2 : v 3 ^ 2 ≤ 7 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + v 2), sq_nonneg (2 * v 2 + v 3), sq_nonneg (v 2)]
  have hza : v 2 < 2 := by nlinarith
  have hzb : -2 < v 2 := by nlinarith
  have hwa : v 3 < 3 := by nlinarith
  have hwb : -3 < v 3 := by nlinarith
  have hzc : v 2 = -1 ∨ v 2 = 0 ∨ v 2 = 1 := by omega
  have hwc : v 3 = -2 ∨ v 3 = -1 ∨ v 3 = 0 ∨ v 3 = 1 ∨ v 3 = 2 := by omega
  rcases hzc with hz | hz | hz
  · rcases hwc with hw | hw | hw | hw | hw
    · rw [hz, hw] at hdbl
      nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + (-1)), hdbl]
    · rw [hz, hw] at hdbl
      nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + (-1)), hdbl]
    · rw [hz, hw] at hdbl
      exact zmod16_kill (-1) (9) (5) (v 0) (v 1) (by decide)
        (by linear_combination hdbl) (by norm_num)
    · rw [hz, hw] at hdbl
      exact zmod16_kill (-1) (9) (5) (v 0) (v 1) (by decide)
        (by linear_combination hdbl) (by norm_num)
    · rw [hz, hw] at hdbl
      nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + (-1)), hdbl]
  · rcases hwc with hw | hw | hw | hw | hw
    · rw [hz, hw] at hdbl
      nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + (0)), hdbl]
    · rw [hz, hw] at hdbl
      exact zmod16_kill (0) (4) (10) (v 0) (v 1) (by decide)
        (by linear_combination hdbl) (by norm_num)
    · rw [hz, hw] at hdbl
      exact zmod16_kill (0) (0) (14) (v 0) (v 1) (by decide)
        (by linear_combination hdbl) (by norm_num)
    · rw [hz, hw] at hdbl
      exact zmod16_kill (0) (4) (10) (v 0) (v 1) (by decide)
        (by linear_combination hdbl) (by norm_num)
    · rw [hz, hw] at hdbl
      nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + (0)), hdbl]
  · rcases hwc with hw | hw | hw | hw | hw
    · rw [hz, hw] at hdbl
      nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + (1)), hdbl]
    · rw [hz, hw] at hdbl
      exact zmod16_kill (1) (9) (5) (v 0) (v 1) (by decide)
        (by linear_combination hdbl) (by norm_num)
    · rw [hz, hw] at hdbl
      exact zmod16_kill (1) (9) (5) (v 0) (v 1) (by decide)
        (by linear_combination hdbl) (by norm_num)
    · rw [hz, hw] at hdbl
      nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + (1)), hdbl]
    · rw [hz, hw] at hdbl
      nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + (1)), hdbl]

lemma CN3_5_not_represents_7 :
    ¬ Represents !![1,0,0,0;0,2,1,1;0,1,5,1;0,1,1,5] (7 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_CN3] at hv
  have hdbl : 2 * v 0 ^ 2 + (2 * v 1 + v 2 + v 3) ^ 2 + 9 * v 2 ^ 2 + 2 * v 2 * v 3 + 9 * v 3 ^ 2 = 14 := by linear_combination 2 * hv
  have hz2 : v 2 ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + v 2 + v 3), sq_nonneg (v 2 + v 3), sq_nonneg (v 3)]
  have hw2 : v 3 ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + v 2 + v 3), sq_nonneg (v 2 + v 3), sq_nonneg (v 2)]
  have hza : v 2 < 2 := by nlinarith
  have hzb : -2 < v 2 := by nlinarith
  have hwa : v 3 < 2 := by nlinarith
  have hwb : -2 < v 3 := by nlinarith
  have hzc : v 2 = -1 ∨ v 2 = 0 ∨ v 2 = 1 := by omega
  have hwc : v 3 = -1 ∨ v 3 = 0 ∨ v 3 = 1 := by omega
  rcases hzc with hz | hz | hz
  · rcases hwc with hw | hw | hw
    · rw [hz, hw] at hdbl
      nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + (-1) + (-1)), hdbl]
    · rw [hz, hw] at hdbl
      exact zmod16_kill (-1) (9) (5) (v 0) (v 1) (by decide)
        (by linear_combination hdbl) (by norm_num)
    · rw [hz, hw] at hdbl
      nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + (-1) + (1)), hdbl]
  · rcases hwc with hw | hw | hw
    · rw [hz, hw] at hdbl
      exact zmod16_kill (-1) (9) (5) (v 0) (v 1) (by decide)
        (by linear_combination hdbl) (by norm_num)
    · rw [hz, hw] at hdbl
      exact zmod16_kill (0) (0) (14) (v 0) (v 1) (by decide)
        (by linear_combination hdbl) (by norm_num)
    · rw [hz, hw] at hdbl
      exact zmod16_kill (1) (9) (5) (v 0) (v 1) (by decide)
        (by linear_combination hdbl) (by norm_num)
  · rcases hwc with hw | hw | hw
    · rw [hz, hw] at hdbl
      nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + (1) + (-1)), hdbl]
    · rw [hz, hw] at hdbl
      exact zmod16_kill (1) (9) (5) (v 0) (v 1) (by decide)
        (by linear_combination hdbl) (by norm_num)
    · rw [hz, hw] at hdbl
      nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + (1) + (1)), hdbl]

lemma CN4_8_not_represents_7 :
    ¬ Represents !![1,0,0,0;0,2,1,1;0,1,5,2;0,1,2,8] (7 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_CN4] at hv
  have hdbl : 2 * v 0 ^ 2 + (2 * v 1 + v 2 + v 3) ^ 2 + 9 * v 2 ^ 2 + 6 * v 2 * v 3 + 15 * v 3 ^ 2 = 14 := by linear_combination 2 * hv
  have hz2 : v 2 ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + v 2 + v 3), sq_nonneg (v 2 + 3 * v 3), sq_nonneg (v 3)]
  have hw2 : v 3 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + v 2 + v 3), sq_nonneg (3 * v 2 + v 3)]
  have hza : v 2 < 2 := by nlinarith
  have hzb : -2 < v 2 := by nlinarith
  have hwa : v 3 < 2 := by nlinarith
  have hwb : -2 < v 3 := by nlinarith
  have hzc : v 2 = -1 ∨ v 2 = 0 ∨ v 2 = 1 := by omega
  have hwc : v 3 = -1 ∨ v 3 = 0 ∨ v 3 = 1 := by omega
  rcases hzc with hz | hz | hz
  · rcases hwc with hw | hw | hw
    · rw [hz, hw] at hdbl
      nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + (-1) + (-1)), hdbl]
    · rw [hz, hw] at hdbl
      exact zmod16_kill (-1) (9) (5) (v 0) (v 1) (by decide)
        (by linear_combination hdbl) (by norm_num)
    · rw [hz, hw] at hdbl
      nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + (-1) + (1)), hdbl]
  · rcases hwc with hw | hw | hw
    · rw [hz, hw] at hdbl
      nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + (0) + (-1)), hdbl]
    · rw [hz, hw] at hdbl
      exact zmod16_kill (0) (0) (14) (v 0) (v 1) (by decide)
        (by linear_combination hdbl) (by norm_num)
    · rw [hz, hw] at hdbl
      nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + (0) + (1)), hdbl]
  · rcases hwc with hw | hw | hw
    · rw [hz, hw] at hdbl
      nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + (1) + (-1)), hdbl]
    · rw [hz, hw] at hdbl
      exact zmod16_kill (1) (9) (5) (v 0) (v 1) (by decide)
        (by linear_combination hdbl) (by norm_num)
    · rw [hz, hw] at hdbl
      nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + (1) + (1)), hdbl]

lemma univ_CN1_3 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 2 * z * w + 3 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 25 + 1 ≤ n ∧ (HMod.hMod (n - 25) 9) ≠ 0
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 25 : ℕ) : ℤ) 2
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 25) (by omega)
              (Ternary.avoids_of_mod _ (by omega) (by omega)))
          have hc : ((n - 25 : ℕ) : ℤ) = (n : ℤ) - 25 := by omega
          rw [hc] at hAB
          have h := CN1_assemble 3 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 100 + 1 ≤ n ∧ (HMod.hMod (n - 100) 9) ≠ 0
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 100 : ℕ) : ℤ) 1
              (by norm_num) (by omega)
              (Ankeny.sum_three_squares (n - 100) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 100 : ℕ) : ℤ) = (n : ℤ) - 100 := by omega
            rw [hc] at hAB
            have h := CN1_assemble 3 n 2 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · have hsp : n = 7 ∨ n = 15 ∨ n = 23 ∨ n = 79 := by omega
            rcases hsp with rfl | rfl | rfl | rfl
            · exact ⟨1, 0, -1, 1, by norm_num⟩
            · exact ⟨3, 0, -1, 1, by norm_num⟩
            · exact ⟨2, 0, -2, 1, by norm_num⟩
            · exact ⟨2, 0, -4, 1, by norm_num⟩
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN1_assemble 3 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma univ_CN1_4 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 2 * z * w + 4 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 34 + 1 ≤ n ∧ (HMod.hMod (n - 34) 9) ≠ 0
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 34 : ℕ) : ℤ) 2
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 34) (by omega)
              (Ternary.avoids_of_mod _ (by omega) (by omega)))
          have hc : ((n - 34 : ℕ) : ℤ) = (n : ℤ) - 34 := by omega
          rw [hc] at hAB
          have h := CN1_assemble 4 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 306 + 1 ≤ n
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n - 306 : ℕ) : ℤ)
              (Ankeny.sum_three_squares (n - 306) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 306 : ℕ) : ℤ) = (n : ℤ) - 306 := by omega
            rw [hc] at hAB
            have h := CN1_assemble 4 n 3 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · have hsp : n = 7 ∨ n = 15 ∨ n = 23 ∨ n = 31 ∨ n = 79 ∨ n = 151 ∨ n = 223 ∨ n = 295 := by omega
            rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨0, 0, -1, 1, by norm_num⟩
            · exact ⟨2, -1, -1, 1, by norm_num⟩
            · exact ⟨2, -2, -1, 1, by norm_num⟩
            · exact ⟨0, -3, -1, 1, by norm_num⟩
            · exact ⟨3, 1, -4, 1, by norm_num⟩
            · exact ⟨2, -2, -5, 1, by norm_num⟩
            · exact ⟨0, 1, -7, 1, by norm_num⟩
            · exact ⟨1, 1, -8, 1, by norm_num⟩
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN1_assemble 4 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma univ_CN1_6 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 2 * z * w + 6 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 52 + 1 ≤ n ∧ (HMod.hMod (n - 52) 9) ≠ 0
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 52 : ℕ) : ℤ) 2
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 52) (by omega)
              (Ternary.avoids_of_mod _ (by omega) (by omega)))
          have hc : ((n - 52 : ℕ) : ℤ) = (n : ℤ) - 52 := by omega
          rw [hc] at hAB
          have h := CN1_assemble 6 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 468 + 1 ≤ n
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n - 468 : ℕ) : ℤ)
              (Ankeny.sum_three_squares (n - 468) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 468 : ℕ) : ℤ) = (n : ℤ) - 468 := by omega
            rw [hc] at hAB
            have h := CN1_assemble 6 n 3 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · have hsp : n = 7 ∨ n = 15 ∨ n = 23 ∨ n = 31 ∨ n = 39 ∨ n = 47 ∨ n = 79 ∨ n = 151 ∨ n = 223 ∨ n = 295 ∨ n = 367 ∨ n = 439 := by omega
            rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨1, 0, 0, 1, by norm_num⟩
            · exact ⟨1, -2, 0, 1, by norm_num⟩
            · exact ⟨1, 0, -2, 1, by norm_num⟩
            · exact ⟨3, 0, -2, 1, by norm_num⟩
            · exact ⟨1, -2, -2, 1, by norm_num⟩
            · exact ⟨3, -2, -2, 1, by norm_num⟩
            · exact ⟨1, 0, -4, 1, by norm_num⟩
            · exact ⟨3, -4, -4, 1, by norm_num⟩
            · exact ⟨7, 0, -6, 1, by norm_num⟩
            · exact ⟨3, 2, -8, 1, by norm_num⟩
            · exact ⟨9, 2, -8, 1, by norm_num⟩
            · exact ⟨1, 4, -10, 1, by norm_num⟩
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN1_assemble 6 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma univ_CN1_7 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 2 * z * w + 7 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 61 + 1 ≤ n ∧ (HMod.hMod (n - 61) 9) ≠ 0
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 61 : ℕ) : ℤ) 2
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 61) (by omega)
              (Ternary.avoids_of_mod _ (by omega) (by omega)))
          have hc : ((n - 61 : ℕ) : ℤ) = (n : ℤ) - 61 := by omega
          rw [hc] at hAB
          have h := CN1_assemble 7 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 244 + 1 ≤ n ∧ (HMod.hMod (n - 244) 9) ≠ 0
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 244 : ℕ) : ℤ) 1
              (by norm_num) (by omega)
              (Ankeny.sum_three_squares (n - 244) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 244 : ℕ) : ℤ) = (n : ℤ) - 244 := by omega
            rw [hc] at hAB
            have h := CN1_assemble 7 n 2 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · have hsp : n = 7 ∨ n = 15 ∨ n = 23 ∨ n = 31 ∨ n = 39 ∨ n = 47 ∨ n = 55 ∨ n = 79 ∨ n = 151 ∨ n = 223 := by omega
            rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨0, 0, 0, 1, by norm_num⟩
            · exact ⟨1, -1, -1, 1, by norm_num⟩
            · exact ⟨0, 0, -2, 1, by norm_num⟩
            · exact ⟨3, -2, -1, 1, by norm_num⟩
            · exact ⟨0, -2, -2, 1, by norm_num⟩
            · exact ⟨1, 0, -3, 1, by norm_num⟩
            · exact ⟨1, -1, -3, 1, by norm_num⟩
            · exact ⟨0, 0, -4, 1, by norm_num⟩
            · exact ⟨1, -2, -5, 1, by norm_num⟩
            · exact ⟨3, 3, -7, 1, by norm_num⟩
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN1_assemble 7 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma univ_CN2_3 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 4 * z * w + 3 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 19 + 1 ≤ n ∧ (HMod.hMod (n - 19) 9) ≠ 0 ∧ (HMod.hMod (n - 19) 32) ≠ 28
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 19 : ℕ) : ℤ) 1
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 19) (by omega)
              (by
              rw [show n - 19 = 4 * ((n - 19) / 4) by omega]
              exact Ternary.avoids_four_mul _
                (Ternary.avoids_of_mod _ (by omega) (by omega))))
          have hc : ((n - 19 : ℕ) : ℤ) = (n : ℤ) - 19 := by omega
          rw [hc] at hAB
          have h := CN2_assemble 3 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 76 + 1 ≤ n ∧ (HMod.hMod (n - 76) 9) ≠ 0
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 76 : ℕ) : ℤ) 2
              (by norm_num) (by omega)
              (Ankeny.sum_three_squares (n - 76) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 76 : ℕ) : ℤ) = (n : ℤ) - 76 := by omega
            rw [hc] at hAB
            have h := CN2_assemble 3 n 2 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · by_cases ho2 : 171 + 1 ≤ n ∧ (HMod.hMod (n - 171) 32) ≠ 28
            · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n - 171 : ℕ) : ℤ)
                (Ankeny.sum_three_squares (n - 171) (by omega)
                  (by
                  rw [show n - 171 = 4 * ((n - 171) / 4) by omega]
                  exact Ternary.avoids_four_mul _
                    (Ternary.avoids_of_mod _ (by omega) (by omega))))
              have hc : ((n - 171 : ℕ) : ℤ) = (n : ℤ) - 171 := by omega
              rw [hc] at hAB
              have h := CN2_assemble 3 n 3 x A B (by omega)
                (by push_cast; linear_combination hAB)
              simpa using h
            · have hsp : n = 7 ∨ n = 15 ∨ n = 47 ∨ n = 55 := by omega
              rcases hsp with rfl | rfl | rfl | rfl
              · exact ⟨2, 0, 0, 1, by norm_num⟩
              · exact ⟨0, 0, -2, 1, by norm_num⟩
              · exact ⟨4, -2, -2, 1, by norm_num⟩
              · exact ⟨1, 1, -4, 2, by norm_num⟩
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN2_assemble 3 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma univ_CN2_4 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 4 * z * w + 4 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 28 + 1 ≤ n ∧ (HMod.hMod (n - 28) 9) ≠ 0
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 28 : ℕ) : ℤ) 1
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 28) (by omega)
              (Ternary.avoids_of_mod _ (by omega) (by omega)))
          have hc : ((n - 28 : ℕ) : ℤ) = (n : ℤ) - 28 := by omega
          rw [hc] at hAB
          have h := CN2_assemble 4 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 252 + 1 ≤ n
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n - 252 : ℕ) : ℤ)
              (Ankeny.sum_three_squares (n - 252) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 252 : ℕ) : ℤ) = (n : ℤ) - 252 := by omega
            rw [hc] at hAB
            have h := CN2_assemble 4 n 3 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · have hsp : n = 7 ∨ n = 15 ∨ n = 23 ∨ n = 55 ∨ n = 127 ∨ n = 199 := by omega
            rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨1, -1, 0, 1, by norm_num⟩
            · exact ⟨1, 1, -2, 1, by norm_num⟩
            · exact ⟨1, -1, -2, 1, by norm_num⟩
            · exact ⟨3, -3, -2, 1, by norm_num⟩
            · exact ⟨7, -1, -4, 1, by norm_num⟩
            · exact ⟨5, -1, -6, 1, by norm_num⟩
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN2_assemble 4 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma univ_CN2_5 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 4 * z * w + 5 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 37 + 1 ≤ n ∧ (HMod.hMod (n - 37) 9) ≠ 0
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 37 : ℕ) : ℤ) 1
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 37) (by omega)
              (Ternary.avoids_of_mod _ (by omega) (by omega)))
          have hc : ((n - 37 : ℕ) : ℤ) = (n : ℤ) - 37 := by omega
          rw [hc] at hAB
          have h := CN2_assemble 5 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 148 + 1 ≤ n ∧ (HMod.hMod (n - 148) 9) ≠ 0
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 148 : ℕ) : ℤ) 2
              (by norm_num) (by omega)
              (Ankeny.sum_three_squares (n - 148) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 148 : ℕ) : ℤ) = (n : ℤ) - 148 := by omega
            rw [hc] at hAB
            have h := CN2_assemble 5 n 2 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · have hsp : n = 7 ∨ n = 15 ∨ n = 23 ∨ n = 31 ∨ n = 55 ∨ n = 127 := by omega
            rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨1, 0, -1, 1, by norm_num⟩
            · exact ⟨0, 1, -2, 1, by norm_num⟩
            · exact ⟨0, -1, -2, 1, by norm_num⟩
            · exact ⟨4, 1, -2, 1, by norm_num⟩
            · exact ⟨3, -1, -3, 1, by norm_num⟩
            · exact ⟨5, 1, -5, 1, by norm_num⟩
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN2_assemble 5 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma univ_CN2_6 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 4 * z * w + 6 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 46 + 1 ≤ n ∧ (HMod.hMod (n - 46) 9) ≠ 0
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 46 : ℕ) : ℤ) 1
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 46) (by omega)
              (Ternary.avoids_of_mod _ (by omega) (by omega)))
          have hc : ((n - 46 : ℕ) : ℤ) = (n : ℤ) - 46 := by omega
          rw [hc] at hAB
          have h := CN2_assemble 6 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 414 + 1 ≤ n
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n - 414 : ℕ) : ℤ)
              (Ankeny.sum_three_squares (n - 414) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 414 : ℕ) : ℤ) = (n : ℤ) - 414 := by omega
            rw [hc] at hAB
            have h := CN2_assemble 6 n 3 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · have hsp : n = 7 ∨ n = 15 ∨ n = 23 ∨ n = 31 ∨ n = 39 ∨ n = 55 ∨ n = 127 ∨ n = 199 ∨ n = 271 ∨ n = 343 := by omega
            rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨0, 0, -1, 1, by norm_num⟩
            · exact ⟨2, -1, -1, 1, by norm_num⟩
            · exact ⟨2, -2, -1, 1, by norm_num⟩
            · exact ⟨0, -3, -1, 1, by norm_num⟩
            · exact ⟨0, 0, -3, 1, by norm_num⟩
            · exact ⟨4, 0, -3, 1, by norm_num⟩
            · exact ⟨2, -1, -5, 1, by norm_num⟩
            · exact ⟨0, 3, -7, 1, by norm_num⟩
            · exact ⟨1, 2, -8, 1, by norm_num⟩
            · exact ⟨2, 3, -9, 1, by norm_num⟩
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN2_assemble 6 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma univ_CN2_7 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 4 * z * w + 7 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 55 + 1 ≤ n ∧ (HMod.hMod (n - 55) 9) ≠ 0 ∧ (HMod.hMod (n - 55) 16) = 8
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 55 : ℕ) : ℤ) 1
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 55) (by omega)
              (by
              rw [show n - 55 = 4 * ((n - 55) / 4) by omega]
              exact Ternary.avoids_four_mul _
                (Ternary.avoids_of_mod _ (by omega) (by omega))))
          have hc : ((n - 55 : ℕ) : ℤ) = (n : ℤ) - 55 := by omega
          rw [hc] at hAB
          have h := CN2_assemble 7 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 220 + 1 ≤ n ∧ (HMod.hMod (n - 220) 9) ≠ 0
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 220 : ℕ) : ℤ) 2
              (by norm_num) (by omega)
              (Ankeny.sum_three_squares (n - 220) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 220 : ℕ) : ℤ) = (n : ℤ) - 220 := by omega
            rw [hc] at hAB
            have h := CN2_assemble 7 n 2 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · by_cases ho2 : 495 + 1 ≤ n ∧ (HMod.hMod (n - 495) 16) = 8
            · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n - 495 : ℕ) : ℤ)
                (Ankeny.sum_three_squares (n - 495) (by omega)
                  (by
                  rw [show n - 495 = 4 * ((n - 495) / 4) by omega]
                  exact Ternary.avoids_four_mul _
                    (Ternary.avoids_of_mod _ (by omega) (by omega))))
              have hc : ((n - 495 : ℕ) : ℤ) = (n : ℤ) - 495 := by omega
              rw [hc] at hAB
              have h := CN2_assemble 7 n 3 x A B (by omega)
                (by push_cast; linear_combination hAB)
              simpa using h
            · have hsp : n = 7 ∨ n = 15 ∨ n = 23 ∨ n = 31 ∨ n = 39 ∨ n = 47 ∨ n = 55 ∨ n = 71 ∨ n = 87 ∨ n = 103 ∨ n = 119 ∨ n = 127 ∨ n = 135 ∨ n = 151 ∨ n = 167 ∨ n = 183 ∨ n = 199 ∨ n = 215 ∨ n = 247 ∨ n = 391 := by omega
              rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, 0, 0, 1, by norm_num⟩
              · exact ⟨0, -2, 0, 1, by norm_num⟩
              · exact ⟨2, 0, -2, 1, by norm_num⟩
              · exact ⟨4, -2, 0, 1, by norm_num⟩
              · exact ⟨2, -2, -2, 1, by norm_num⟩
              · exact ⟨3, -1, -2, 2, by norm_num⟩
              · exact ⟨6, 0, -2, 1, by norm_num⟩
              · exact ⟨0, 0, -4, 1, by norm_num⟩
              · exact ⟨4, 0, -4, 1, by norm_num⟩
              · exact ⟨6, -4, -2, 1, by norm_num⟩
              · exact ⟨2, -6, -2, 1, by norm_num⟩
              · exact ⟨8, 2, -4, 1, by norm_num⟩
              · exact ⟨0, -4, -4, 1, by norm_num⟩
              · exact ⟨2, 2, -6, 1, by norm_num⟩
              · exact ⟨2, 0, -6, 1, by norm_num⟩
              · exact ⟨6, 2, -6, 1, by norm_num⟩
              · exact ⟨2, -2, -6, 1, by norm_num⟩
              · exact ⟨12, 0, -4, 1, by norm_num⟩
              · exact ⟨2, -4, -6, 1, by norm_num⟩
              · exact ⟨0, -4, -8, 1, by norm_num⟩
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN2_assemble 7 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma univ_CN3_2 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 2 * y * w + 2 * z * w + 2 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 13 + 1 ≤ n ∧ (HMod.hMod (n - 13) 9) ≠ 0
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 13 : ℕ) : ℤ) 1
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 13) (by omega)
              (Ternary.avoids_of_mod _ (by omega) (by omega)))
          have hc : ((n - 13 : ℕ) : ℤ) = (n : ℤ) - 13 := by omega
          rw [hc] at hAB
          have h := CN3_assemble 2 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 52 + 1 ≤ n ∧ (HMod.hMod (n - 52) 9) ≠ 0
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 52 : ℕ) : ℤ) 2
              (by norm_num) (by omega)
              (Ankeny.sum_three_squares (n - 52) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 52 : ℕ) : ℤ) = (n : ℤ) - 52 := by omega
            rw [hc] at hAB
            have h := CN3_assemble 2 n 2 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · have hsp : n = 7 ∨ n = 31 := by omega
            rcases hsp with rfl | rfl
            · exact ⟨0, -1, -1, 1, by norm_num⟩
            · exact ⟨1, -2, -2, 1, by norm_num⟩
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN3_assemble 2 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma univ_CN3_3 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 2 * y * w + 2 * z * w + 3 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 22 + 1 ≤ n ∧ (HMod.hMod (n - 22) 9) ≠ 0
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 22 : ℕ) : ℤ) 1
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 22) (by omega)
              (Ternary.avoids_of_mod _ (by omega) (by omega)))
          have hc : ((n - 22 : ℕ) : ℤ) = (n : ℤ) - 22 := by omega
          rw [hc] at hAB
          have h := CN3_assemble 3 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 198 + 1 ≤ n
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n - 198 : ℕ) : ℤ)
              (Ankeny.sum_three_squares (n - 198) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 198 : ℕ) : ℤ) = (n : ℤ) - 198 := by omega
            rw [hc] at hAB
            have h := CN3_assemble 3 n 3 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · have hsp : n = 7 ∨ n = 15 ∨ n = 31 ∨ n = 103 ∨ n = 175 := by omega
            rcases hsp with rfl | rfl | rfl | rfl | rfl
            · exact ⟨1, 0, -1, 1, by norm_num⟩
            · exact ⟨1, -2, -1, 1, by norm_num⟩
            · exact ⟨0, -2, -2, 1, by norm_num⟩
            · exact ⟨0, -6, -2, 1, by norm_num⟩
            · exact ⟨2, 0, -6, 1, by norm_num⟩
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN3_assemble 3 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma univ_CN3_4 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 2 * y * w + 2 * z * w + 4 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 31 + 1 ≤ n ∧ (HMod.hMod (n - 31) 9) ≠ 0 ∧ (HMod.hMod (n - 31) 16) = 8
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 31 : ℕ) : ℤ) 1
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 31) (by omega)
              (by
              rw [show n - 31 = 4 * ((n - 31) / 4) by omega]
              exact Ternary.avoids_four_mul _
                (Ternary.avoids_of_mod _ (by omega) (by omega))))
          have hc : ((n - 31 : ℕ) : ℤ) = (n : ℤ) - 31 := by omega
          rw [hc] at hAB
          have h := CN3_assemble 4 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 124 + 1 ≤ n ∧ (HMod.hMod (n - 124) 9) ≠ 0
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 124 : ℕ) : ℤ) 2
              (by norm_num) (by omega)
              (Ankeny.sum_three_squares (n - 124) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 124 : ℕ) : ℤ) = (n : ℤ) - 124 := by omega
            rw [hc] at hAB
            have h := CN3_assemble 4 n 2 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · by_cases ho2 : 279 + 1 ≤ n ∧ (HMod.hMod (n - 279) 16) = 8
            · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n - 279 : ℕ) : ℤ)
                (Ankeny.sum_three_squares (n - 279) (by omega)
                  (by
                  rw [show n - 279 = 4 * ((n - 279) / 4) by omega]
                  exact Ternary.avoids_four_mul _
                    (Ternary.avoids_of_mod _ (by omega) (by omega))))
              have hc : ((n - 279 : ℕ) : ℤ) = (n : ℤ) - 279 := by omega
              rw [hc] at hAB
              have h := CN3_assemble 4 n 3 x A B (by omega)
                (by push_cast; linear_combination hAB)
              simpa using h
            · have hsp : n = 7 ∨ n = 15 ∨ n = 23 ∨ n = 31 ∨ n = 47 ∨ n = 63 ∨ n = 79 ∨ n = 95 ∨ n = 103 ∨ n = 111 ∨ n = 223 := by omega
              rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, 0, -1, 1, by norm_num⟩
              · exact ⟨0, -2, -1, 1, by norm_num⟩
              · exact ⟨4, 0, -1, 1, by norm_num⟩
              · exact ⟨4, -2, -1, 1, by norm_num⟩
              · exact ⟨2, 0, -3, 1, by norm_num⟩
              · exact ⟨2, -2, -3, 1, by norm_num⟩
              · exact ⟨6, 0, -3, 1, by norm_num⟩
              · exact ⟨2, -4, -3, 1, by norm_num⟩
              · exact ⟨8, -4, -1, 1, by norm_num⟩
              · exact ⟨0, 2, -5, 1, by norm_num⟩
              · exact ⟨2, 2, -7, 1, by norm_num⟩
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN3_assemble 4 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma univ_CN3_6 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 2 * y * w + 2 * z * w + 6 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 49 + 1 ≤ n ∧ (HMod.hMod (n - 49) 9) ≠ 0
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 49 : ℕ) : ℤ) 1
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 49) (by omega)
              (Ternary.avoids_of_mod _ (by omega) (by omega)))
          have hc : ((n - 49 : ℕ) : ℤ) = (n : ℤ) - 49 := by omega
          rw [hc] at hAB
          have h := CN3_assemble 6 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 196 + 1 ≤ n ∧ (HMod.hMod (n - 196) 9) ≠ 0
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 196 : ℕ) : ℤ) 2
              (by norm_num) (by omega)
              (Ankeny.sum_three_squares (n - 196) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 196 : ℕ) : ℤ) = (n : ℤ) - 196 := by omega
            rw [hc] at hAB
            have h := CN3_assemble 6 n 2 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · have hsp : n = 7 ∨ n = 15 ∨ n = 23 ∨ n = 31 ∨ n = 39 ∨ n = 47 ∨ n = 103 ∨ n = 175 := by omega
            rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨1, -1, 0, 1, by norm_num⟩
            · exact ⟨2, -1, -1, 1, by norm_num⟩
            · exact ⟨1, 0, -2, 1, by norm_num⟩
            · exact ⟨3, 0, -2, 1, by norm_num⟩
            · exact ⟨3, -4, 0, 1, by norm_num⟩
            · exact ⟨2, 1, -3, 1, by norm_num⟩
            · exact ⟨5, 0, -4, 1, by norm_num⟩
            · exact ⟨1, 0, -6, 1, by norm_num⟩
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN3_assemble 6 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma univ_CN3_7 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 2 * y * w + 2 * z * w + 7 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 58 + 1 ≤ n ∧ (HMod.hMod (n - 58) 9) ≠ 0
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 58 : ℕ) : ℤ) 1
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 58) (by omega)
              (Ternary.avoids_of_mod _ (by omega) (by omega)))
          have hc : ((n - 58 : ℕ) : ℤ) = (n : ℤ) - 58 := by omega
          rw [hc] at hAB
          have h := CN3_assemble 7 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 522 + 1 ≤ n
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n - 522 : ℕ) : ℤ)
              (Ankeny.sum_three_squares (n - 522) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 522 : ℕ) : ℤ) = (n : ℤ) - 522 := by omega
            rw [hc] at hAB
            have h := CN3_assemble 7 n 3 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · have hsp : n = 7 ∨ n = 15 ∨ n = 23 ∨ n = 31 ∨ n = 39 ∨ n = 47 ∨ n = 55 ∨ n = 103 ∨ n = 175 ∨ n = 247 ∨ n = 319 ∨ n = 391 ∨ n = 463 := by omega
            rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨0, -1, 0, 1, by norm_num⟩
            · exact ⟨2, -2, 0, 1, by norm_num⟩
            · exact ⟨0, 0, -2, 1, by norm_num⟩
            · exact ⟨2, -1, -2, 1, by norm_num⟩
            · exact ⟨2, -2, -2, 1, by norm_num⟩
            · exact ⟨1, 0, -3, 1, by norm_num⟩
            · exact ⟨3, 0, -3, 1, by norm_num⟩
            · exact ⟨2, -2, -4, 1, by norm_num⟩
            · exact ⟨0, 0, -6, 1, by norm_num⟩
            · exact ⟨3, 0, -7, 1, by norm_num⟩
            · exact ⟨1, -4, -7, 1, by norm_num⟩
            · exact ⟨8, -1, -8, 1, by norm_num⟩
            · exact ⟨2, 2, -10, 1, by norm_num⟩
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN3_assemble 7 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma univ_CN4_2 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 2 * y * w + 4 * z * w + 2 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 1 + 1 ≤ n ∧ (HMod.hMod (n - 1) 9) ≠ 0
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 1 : ℕ) : ℤ) 1
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 1) (by omega)
              (Ternary.avoids_of_mod _ (by omega) (by omega)))
          have hc : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
          rw [hc] at hAB
          have h := CN4_assemble 2 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 4 + 1 ≤ n ∧ (HMod.hMod (n - 4) 9) ≠ 0
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 4 : ℕ) : ℤ) 2
              (by norm_num) (by omega)
              (Ankeny.sum_three_squares (n - 4) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
            rw [hc] at hAB
            have h := CN4_assemble 2 n 2 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · omega
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN4_assemble 2 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma univ_CN4_3 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 2 * y * w + 4 * z * w + 3 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 2 + 1 ≤ n ∧ (HMod.hMod (n - 2) 9) ≠ 0
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 2 : ℕ) : ℤ) 1
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 2) (by omega)
              (Ternary.avoids_of_mod _ (by omega) (by omega)))
          have hc : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
          rw [hc] at hAB
          have h := CN4_assemble 3 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 18 + 1 ≤ n
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n - 18 : ℕ) : ℤ)
              (Ankeny.sum_three_squares (n - 18) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 18 : ℕ) : ℤ) = (n : ℤ) - 18 := by omega
            rw [hc] at hAB
            have h := CN4_assemble 3 n 3 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · omega
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN4_assemble 3 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma univ_CN4_4 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 2 * y * w + 4 * z * w + 4 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 3 + 1 ≤ n ∧ (HMod.hMod (n - 3) 9) ≠ 0 ∧ (HMod.hMod (n - 3) 32) ≠ 28
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 3 : ℕ) : ℤ) 1
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 3) (by omega)
              (by
              rw [show n - 3 = 4 * ((n - 3) / 4) by omega]
              exact Ternary.avoids_four_mul _
                (Ternary.avoids_of_mod _ (by omega) (by omega))))
          have hc : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
          rw [hc] at hAB
          have h := CN4_assemble 4 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 12 + 1 ≤ n ∧ (HMod.hMod (n - 12) 9) ≠ 0
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 12 : ℕ) : ℤ) 2
              (by norm_num) (by omega)
              (Ankeny.sum_three_squares (n - 12) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 12 : ℕ) : ℤ) = (n : ℤ) - 12 := by omega
            rw [hc] at hAB
            have h := CN4_assemble 4 n 2 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · by_cases ho2 : 27 + 1 ≤ n ∧ (HMod.hMod (n - 27) 32) ≠ 28
            · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n - 27 : ℕ) : ℤ)
                (Ankeny.sum_three_squares (n - 27) (by omega)
                  (by
                  rw [show n - 27 = 4 * ((n - 27) / 4) by omega]
                  exact Ternary.avoids_four_mul _
                    (Ternary.avoids_of_mod _ (by omega) (by omega))))
              have hc : ((n - 27 : ℕ) : ℤ) = (n : ℤ) - 27 := by omega
              rw [hc] at hAB
              have h := CN4_assemble 4 n 3 x A B (by omega)
                (by push_cast; linear_combination hAB)
              simpa using h
            · by_cases ho3 : 75 + 1 ≤ n ∧ (HMod.hMod (n - 75) 9) ≠ 0 ∧ (HMod.hMod (n - 75) 32) ≠ 28
              · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 75 : ℕ) : ℤ) 2
                  (by norm_num) (by omega)
                  (Ankeny.sum_three_squares (n - 75) (by omega)
                    (by
                    rw [show n - 75 = 4 * ((n - 75) / 4) by omega]
                    exact Ternary.avoids_four_mul _
                      (Ternary.avoids_of_mod _ (by omega) (by omega))))
                have hc : ((n - 75 : ℕ) : ℤ) = (n : ℤ) - 75 := by omega
                rw [hc] at hAB
                have h := CN4_assemble 4 n 5 x A B (by omega)
                  (by push_cast; linear_combination hAB)
                simpa using h
              · by_cases ho4 : 108 + 1 ≤ n
                · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n - 108 : ℕ) : ℤ)
                    (Ankeny.sum_three_squares (n - 108) (by omega)
                      (Ternary.avoids_of_mod _ (by omega) (by omega)))
                  have hc : ((n - 108 : ℕ) : ℤ) = (n : ℤ) - 108 := by omega
                  rw [hc] at hAB
                  have h := CN4_assemble 4 n 6 x A B (by omega)
                    (by push_cast; linear_combination hAB)
                  simpa using h
                · omega
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN4_assemble 4 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma univ_CN4_5 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 2 * y * w + 4 * z * w + 5 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 4 + 1 ≤ n ∧ (HMod.hMod (n - 4) 9) ≠ 0
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 4 : ℕ) : ℤ) 1
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 4) (by omega)
              (Ternary.avoids_of_mod _ (by omega) (by omega)))
          have hc : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
          rw [hc] at hAB
          have h := CN4_assemble 5 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 36 + 1 ≤ n
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n - 36 : ℕ) : ℤ)
              (Ankeny.sum_three_squares (n - 36) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 36 : ℕ) : ℤ) = (n : ℤ) - 36 := by omega
            rw [hc] at hAB
            have h := CN4_assemble 5 n 3 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · have hsp : n = 31 := by omega
            rcases hsp with rfl
            · exact ⟨5, 0, -1, 1, by norm_num⟩
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN4_assemble 5 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma univ_CN4_6 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 2 * y * w + 4 * z * w + 6 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 5 + 1 ≤ n ∧ (HMod.hMod (n - 5) 9) ≠ 0
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 5 : ℕ) : ℤ) 1
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 5) (by omega)
              (Ternary.avoids_of_mod _ (by omega) (by omega)))
          have hc : ((n - 5 : ℕ) : ℤ) = (n : ℤ) - 5 := by omega
          rw [hc] at hAB
          have h := CN4_assemble 6 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 20 + 1 ≤ n ∧ (HMod.hMod (n - 20) 9) ≠ 0
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 20 : ℕ) : ℤ) 2
              (by norm_num) (by omega)
              (Ankeny.sum_three_squares (n - 20) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 20 : ℕ) : ℤ) = (n : ℤ) - 20 := by omega
            rw [hc] at hAB
            have h := CN4_assemble 6 n 2 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · omega
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN4_assemble 6 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma univ_CN4_7 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 2 * y * w + 4 * z * w + 7 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 6 + 1 ≤ n ∧ (HMod.hMod (n - 6) 9) ≠ 0
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 6 : ℕ) : ℤ) 1
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 6) (by omega)
              (Ternary.avoids_of_mod _ (by omega) (by omega)))
          have hc : ((n - 6 : ℕ) : ℤ) = (n : ℤ) - 6 := by omega
          rw [hc] at hAB
          have h := CN4_assemble 7 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 54 + 1 ≤ n
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n - 54 : ℕ) : ℤ)
              (Ankeny.sum_three_squares (n - 54) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 54 : ℕ) : ℤ) = (n : ℤ) - 54 := by omega
            rw [hc] at hAB
            have h := CN4_assemble 7 n 3 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · have hsp : n = 15 := by omega
            rcases hsp with rfl
            · exact ⟨2, -2, 0, 1, by norm_num⟩
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN4_assemble 7 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma univ_CN1_5 : ∀ n : ℕ, 0 < n → n ≠ 15 → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 2 * z * w + 5 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn hne
    by_cases h4 : (HMod.hMod n 4) = 0
    · by_cases hg : n = 60
      · subst hg
        exact ⟨4, 0, -3, 1, by norm_num⟩
      · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
        obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega) (by omega)
        exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
          push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases ho0 : 43 + 1 ≤ n ∧ (HMod.hMod (n - 43) 9) ≠ 0 ∧ (HMod.hMod (n - 43) 32) ≠ 28
        · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 43 : ℕ) : ℤ) 2
            (by norm_num) (by omega)
            (Ankeny.sum_three_squares (n - 43) (by omega)
              (by
              rw [show n - 43 = 4 * ((n - 43) / 4) by omega]
              exact Ternary.avoids_four_mul _
                (Ternary.avoids_of_mod _ (by omega) (by omega))))
          have hc : ((n - 43 : ℕ) : ℤ) = (n : ℤ) - 43 := by omega
          rw [hc] at hAB
          have h := CN1_assemble 5 n 1 x A B (by omega)
            (by push_cast; linear_combination hAB)
          simpa using h
        · by_cases ho1 : 172 + 1 ≤ n ∧ (HMod.hMod (n - 172) 9) ≠ 0
          · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_diff ((n - 172 : ℕ) : ℤ) 1
              (by norm_num) (by omega)
              (Ankeny.sum_three_squares (n - 172) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            have hc : ((n - 172 : ℕ) : ℤ) = (n : ℤ) - 172 := by omega
            rw [hc] at hAB
            have h := CN1_assemble 5 n 2 x A B (by omega)
              (by push_cast; linear_combination hAB)
            simpa using h
          · by_cases ho2 : 387 + 1 ≤ n ∧ (HMod.hMod (n - 387) 32) ≠ 28
            · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n - 387 : ℕ) : ℤ)
                (Ankeny.sum_three_squares (n - 387) (by omega)
                  (by
                  rw [show n - 387 = 4 * ((n - 387) / 4) by omega]
                  exact Ternary.avoids_four_mul _
                    (Ternary.avoids_of_mod _ (by omega) (by omega))))
              have hc : ((n - 387 : ℕ) : ℤ) = (n : ℤ) - 387 := by omega
              rw [hc] at hAB
              have h := CN1_assemble 5 n 3 x A B (by omega)
                (by push_cast; linear_combination hAB)
              simpa using h
            · have hsp : n = 7 ∨ n = 23 ∨ n = 31 ∨ n = 39 ∨ n = 71 ∨ n = 79 ∨ n = 103 ∨ n = 135 ∨ n = 151 ∨ n = 167 ∨ n = 199 := by omega
              rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, -1, 0, 1, by norm_num⟩
              · exact ⟨2, 1, -2, 1, by norm_num⟩
              · exact ⟨2, -1, -2, 1, by norm_num⟩
              · exact ⟨4, -3, 0, 1, by norm_num⟩
              · exact ⟨0, 1, -4, 1, by norm_num⟩
              · exact ⟨1, 1, -4, 2, by norm_num⟩
              · exact ⟨4, -1, -4, 1, by norm_num⟩
              · exact ⟨4, -3, -4, 1, by norm_num⟩
              · exact ⟨8, -1, -4, 1, by norm_num⟩
              · exact ⟨2, 1, -6, 1, by norm_num⟩
              · exact ⟨6, 1, -6, 1, by norm_num⟩
      · obtain ⟨x, A, B, hAB, hd⟩ := s3s_pair_0 ((n : ℕ) : ℤ)
          (Ankeny.sum_three_squares n hn (Ternary.avoids_of_mod n h4 h7))
        have h := CN1_assemble 5 n 0 x A B (by omega)
          (by push_cast; linear_combination hAB)
        simpa using h

lemma represents_CN1_5 (m : ℕ) (hm : 0 < m) (hm15 : m ≠ 15) :
    Represents !![1,0,0,0;0,2,1,0;0,1,5,1;0,0,1,5] (m : ℤ) := by
  obtain ⟨x, y, z, w, h⟩ := univ_CN1_5 m hm hm15
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_CN1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination h

theorem avoids124_of_mod (u : ℕ) (h16 : (HMod.hMod u 16) ≠ 14) (h8 : (HMod.hMod u 8) ≠ 0) :
    ∀ a b : ℕ, u ≠ 2 * (4 ^ a * (8 * b + 7)) := by
  intro a b hab
  match a, hab with
  | 0, hab => rw [pow_zero, one_mul] at hab; omega
  | (a' + 1), hab =>
    rw [show (4 : ℕ) ^ (a' + 1) * (8 * b + 7)
        = 4 * (4 ^ a' * (8 * b + 7)) by ring] at hab
    omega

theorem avoids124_four_mul (v : ℕ)
    (h : ∀ a b : ℕ, v ≠ 2 * (4 ^ a * (8 * b + 7))) :
    ∀ a b : ℕ, 4 * v ≠ 2 * (4 ^ a * (8 * b + 7)) := by
  intro a b hab
  match a, hab with
  | 0, hab => rw [pow_zero, one_mul] at hab; omega
  | (a' + 1), hab =>
    refine h a' b ?_
    rw [show (4 : ℕ) ^ (a' + 1) * (8 * b + 7)
        = 4 * (4 ^ a' * (8 * b + 7)) by ring] at hab
    omega

lemma odd112_extract (M : ℕ) (hM : (HMod.hMod M 2) = 1) :
    ∃ e o y : ℤ, e ^ 2 + o ^ 2 + 2 * y ^ 2 = (M : ℤ) ∧ (HMod.hMod o 2) = 1 := by
  obtain ⟨u, v, y, huv⟩ := Ternary.repr112_odd M hM
  rcases Int.even_or_odd u with ⟨a, ha⟩ | ⟨a, ha⟩
  · rcases Int.even_or_odd v with ⟨b, hb⟩ | ⟨b, hb⟩
    · exfalso
      have h2 : (2:ℤ) * (2 * a ^ 2 + 2 * b ^ 2 + y ^ 2) = (M : ℤ) := by
        linear_combination huv - (u + a + a) * ha - (v + b + b) * hb
      omega
    · exact ⟨u, v, y, huv, by omega⟩
  · exact ⟨v, u, y, by linear_combination huv, by omega⟩

lemma repr_118_double (m : ℕ) (hm4 : (HMod.hMod m 4) = 1) (hm : 0 < m) :
    ∃ X U c : ℤ, X ^ 2 + U ^ 2 + 8 * c ^ 2 = 2 * (m : ℤ) ∧ (HMod.hMod U 2) = 1 := by
  obtain ⟨p, q, r, hpqr⟩ := Ankeny.sum_three_squares m hm
    (Ternary.avoids_of_mod m (by omega) (by omega))
  have hmod : (HMod.hMod ((m : ℤ)) 4) = 1 := by omega
  rcases Int.even_or_odd p with ⟨a, ha⟩ | ⟨a, ha⟩
  · rcases Int.even_or_odd q with ⟨b, hb⟩ | ⟨b, hb⟩
    · rcases Int.even_or_odd r with ⟨c, hc⟩ | ⟨c, hc⟩
      · exfalso
        have h4 : (m:ℤ) = 4 * (a^2 + b^2 + c^2) := by
          linear_combination -hpqr + (p + a + a) * ha + (q + b + b) * hb
            + (r + c + c) * hc
        omega
      ·
        exact ⟨r + p, r - p, b, by
          linear_combination 2 * hpqr - 2 * (q + b + b) * hb, by omega⟩
    · rcases Int.even_or_odd r with ⟨c, hc⟩ | ⟨c, hc⟩
      ·
        exact ⟨q + p, q - p, c, by
          linear_combination 2 * hpqr - 2 * (r + c + c) * hc, by omega⟩
      · exfalso
        have h4 : (m:ℤ) = 4 * (a^2 + b^2 + b + c^2 + c) + 2 := by
          linear_combination -hpqr + (p + a + a) * ha + (q + 2*b + 1) * hb
            + (r + 2*c + 1) * hc
        omega
  · rcases Int.even_or_odd q with ⟨b, hb⟩ | ⟨b, hb⟩
    · rcases Int.even_or_odd r with ⟨c, hc⟩ | ⟨c, hc⟩
      ·
        exact ⟨p + q, p - q, c, by
          linear_combination 2 * hpqr - 2 * (r + c + c) * hc, by omega⟩
      · exfalso
        have h4 : (m:ℤ) = 4 * (a^2 + a + b^2 + c^2 + c) + 2 := by
          linear_combination -hpqr + (p + 2*a + 1) * ha + (q + b + b) * hb
            + (r + 2*c + 1) * hc
        omega
    · rcases Int.even_or_odd r with ⟨c, hc⟩ | ⟨c, hc⟩
      · exfalso
        have h4 : (m:ℤ) = 4 * (a^2 + a + b^2 + b + c^2) + 2 := by
          linear_combination -hpqr + (p + 2*a + 1) * ha + (q + 2*b + 1) * hb
            + (r + c + c) * hc
        omega
      · exfalso
        have h4 : (m:ℤ) = 4 * (a^2 + a + b^2 + b + c^2 + c) + 3 := by
          linear_combination -hpqr + (p + 2*a + 1) * ha + (q + 2*b + 1) * hb
            + (r + 2*c + 1) * hc
        omega

lemma odd122_extract (V : ℕ) (hV : (HMod.hMod V 8) = 5) :
    ∃ A s B : ℤ, A ^ 2 + 2 * s ^ 2 + 2 * B ^ 2 = (V : ℤ) ∧ (HMod.hMod A 2) = 1
      ∧ (HMod.hMod B 2) = 1 := by
  obtain ⟨A, s, B, h⟩ := Ternary.represents_122 V (by omega)
    (Ternary.avoids_of_mod V (by omega) (by omega))
  rcases Int.even_or_odd A with ⟨α, hα⟩ | ⟨α, hα⟩
  · exfalso
    have h2 : (2:ℤ) * (2 * α ^ 2 + s ^ 2 + B ^ 2) = (V : ℤ) := by
      linear_combination h - (A + α + α) * hα
    omega
  · obtain ⟨e, he⟩ := Int.even_mul_succ_self α
    rcases Int.even_or_odd s with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
    · rcases Int.even_or_odd B with ⟨β, hβ⟩ | ⟨β, hβ⟩
      · exfalso
        have h8 : (V:ℤ) = 8 * (e + σ ^ 2 + β ^ 2) + 1 := by
          linear_combination -h + (A + 2 * α + 1) * hα + 4 * he
            + 2 * (s + σ + σ) * hσ + 2 * (B + β + β) * hβ
        omega
      · exfalso
        obtain ⟨f, hf⟩ := Int.even_mul_succ_self β
        have h8 : (V:ℤ) = 8 * (e + σ ^ 2 + 2 * f) + 3 := by
          linear_combination -h + (A + 2 * α + 1) * hα + 4 * he
            + 2 * (s + σ + σ) * hσ + 2 * (B + 2 * β + 1) * hβ + 8 * hf
        omega
    · rcases Int.even_or_odd B with ⟨β, hβ⟩ | ⟨β, hβ⟩
      · exfalso
        obtain ⟨f, hf⟩ := Int.even_mul_succ_self σ
        have h8 : (V:ℤ) = 8 * (e + 2 * f + β ^ 2) + 3 := by
          linear_combination -h + (A + 2 * α + 1) * hα + 4 * he
            + 2 * (s + 2 * σ + 1) * hσ + 8 * hf + 2 * (B + β + β) * hβ
        omega
      · exact ⟨A, s, B, h, by omega, by omega⟩

lemma univ_124_00_3 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 3 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 3) (by omega)
          (avoids124_of_mod _ (by omega) (by omega))
        have hc : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
        rw [hc] at hM
        exact ⟨X, Y, Z, 1, by linear_combination hM⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_00_4 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 4 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 4) (by omega)
          (avoids124_of_mod _ (by omega) (by omega))
        have hc : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
        rw [hc] at hM
        exact ⟨X, Y, Z, 1, by linear_combination hM⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_00_5 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 5 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 5) (by omega)
          (avoids124_of_mod _ (by omega) (by omega))
        have hc : ((n - 5 : ℕ) : ℤ) = (n : ℤ) - 5 := by omega
        rw [hc] at hM
        exact ⟨X, Y, Z, 1, by linear_combination hM⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_00_6 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 6 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 24 + 1 ≤ n
        · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 24) (by omega)
            (avoids124_of_mod _ (by omega) (by omega))
          have hc : ((n - 24 : ℕ) : ℤ) = (n : ℤ) - 24 := by omega
          rw [hc] at hM
          exact ⟨X, Y, Z, 2, by linear_combination hM⟩
        · have hsp : n = 14 := by omega
          rcases hsp with rfl
          exact ⟨2, 0, -1, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_00_7 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 7 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 7) (by omega)
          (avoids124_of_mod _ (by omega) (by omega))
        have hc : ((n - 7 : ℕ) : ℤ) = (n : ℤ) - 7 := by omega
        rw [hc] at hM
        exact ⟨X, Y, Z, 1, by linear_combination hM⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_00_8 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 8 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 8) (by omega)
          (avoids124_of_mod _ (by omega) (by omega))
        have hc : ((n - 8 : ℕ) : ℤ) = (n : ℤ) - 8 := by omega
        rw [hc] at hM
        exact ⟨X, Y, Z, 1, by linear_combination hM⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_00_9 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 9 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 9) (by omega)
          (avoids124_of_mod _ (by omega) (by omega))
        have hc : ((n - 9 : ℕ) : ℤ) = (n : ℤ) - 9 := by omega
        rw [hc] at hM
        exact ⟨X, Y, Z, 1, by linear_combination hM⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_00_10 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 10 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 10) (by omega)
          (avoids124_of_mod _ (by omega) (by omega))
        have hc : ((n - 10 : ℕ) : ℤ) = (n : ℤ) - 10 := by omega
        rw [hc] at hM
        exact ⟨X, Y, Z, 1, by linear_combination hM⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_00_11 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 11 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 11) (by omega)
          (avoids124_of_mod _ (by omega) (by omega))
        have hc : ((n - 11 : ℕ) : ℤ) = (n : ℤ) - 11 := by omega
        rw [hc] at hM
        exact ⟨X, Y, Z, 1, by linear_combination hM⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_00_12 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 12 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 12) (by omega)
          (avoids124_of_mod _ (by omega) (by omega))
        have hc : ((n - 12 : ℕ) : ℤ) = (n : ℤ) - 12 := by omega
        rw [hc] at hM
        exact ⟨X, Y, Z, 1, by linear_combination hM⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_00_13 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 13 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 13) (by omega)
          (avoids124_of_mod _ (by omega) (by omega))
        have hc : ((n - 13 : ℕ) : ℤ) = (n : ℤ) - 13 := by omega
        rw [hc] at hM
        exact ⟨X, Y, Z, 1, by linear_combination hM⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_00_14 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 14 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 56 + 1 ≤ n
        · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 56) (by omega)
            (avoids124_of_mod _ (by omega) (by omega))
          have hc : ((n - 56 : ℕ) : ℤ) = (n : ℤ) - 56 := by omega
          rw [hc] at hM
          exact ⟨X, Y, Z, 2, by linear_combination hM⟩
        · have hsp : n = 14 ∨ n = 30 ∨ n = 46 := by omega
          rcases hsp with rfl | rfl | rfl
          · exact ⟨0, 0, 0, 1, by norm_num⟩
          · exact ⟨0, 0, -2, 1, by norm_num⟩
          · exact ⟨4, 0, -2, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_10_2 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 2 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 24 + 1 ≤ n
        · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 24) (by omega)
            (avoids124_of_mod _ (by omega) (by omega))
          have hc : ((n - 24 : ℕ) : ℤ) = (n : ℤ) - 24 := by omega
          rw [hc] at hM
          exact ⟨X, Y - 2, Z, 4, by linear_combination hM⟩
        · have hsp : n = 14 := by omega
          rcases hsp with rfl
          exact ⟨2, -2, -1, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_10_3 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 3 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 10) (by omega)
          (avoids124_of_mod _ (by omega) (by omega))
        have hc : ((n - 10 : ℕ) : ℤ) = (n : ℤ) - 10 := by omega
        rw [hc] at hM
        exact ⟨X, Y - 1, Z, 2, by linear_combination hM⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_10_4 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 4 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 56 + 1 ≤ n
        · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 56) (by omega)
            (avoids124_of_mod _ (by omega) (by omega))
          have hc : ((n - 56 : ℕ) : ℤ) = (n : ℤ) - 56 := by omega
          rw [hc] at hM
          exact ⟨X, Y - 2, Z, 4, by linear_combination hM⟩
        · have hsp : n = 14 ∨ n = 30 ∨ n = 46 := by omega
          rcases hsp with rfl | rfl | rfl
          · exact ⟨0, -1, 0, 2, by norm_num⟩
          · exact ⟨0, -1, -2, 2, by norm_num⟩
          · exact ⟨4, -1, -2, 2, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_10_6 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 6 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 88 + 1 ≤ n
        · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 88) (by omega)
            (avoids124_of_mod _ (by omega) (by omega))
          have hc : ((n - 88 : ℕ) : ℤ) = (n : ℤ) - 88 := by omega
          rw [hc] at hM
          exact ⟨X, Y - 2, Z, 4, by linear_combination hM⟩
        · have hsp : n = 14 ∨ n = 30 ∨ n = 46 ∨ n = 62 ∨ n = 78 := by omega
          rcases hsp with rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, -2, -1, 1, by norm_num⟩
          · exact ⟨2, -2, -2, 1, by norm_num⟩
          · exact ⟨0, -2, -3, 1, by norm_num⟩
          · exact ⟨4, -2, -3, 1, by norm_num⟩
          · exact ⟨2, -2, -4, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_10_9 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 9 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 34 + 1 ≤ n
        · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 34) (by omega)
            (avoids124_of_mod _ (by omega) (by omega))
          have hc : ((n - 34 : ℕ) : ℤ) = (n : ℤ) - 34 := by omega
          rw [hc] at hM
          exact ⟨X, Y - 1, Z, 2, by linear_combination hM⟩
        · have hsp : n = 14 ∨ n = 30 := by omega
          rcases hsp with rfl | rfl
          · exact ⟨1, -1, -1, 1, by norm_num⟩
          · exact ⟨1, -2, -2, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_10_10 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 10 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 152 + 1 ≤ n
        · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 152) (by omega)
            (avoids124_of_mod _ (by omega) (by omega))
          have hc : ((n - 152 : ℕ) : ℤ) = (n : ℤ) - 152 := by omega
          rw [hc] at hM
          exact ⟨X, Y - 2, Z, 4, by linear_combination hM⟩
        · have hsp : n = 14 ∨ n = 30 ∨ n = 46 ∨ n = 62 ∨ n = 78 ∨ n = 94 ∨ n = 110 ∨ n = 126 ∨ n = 142 := by omega
          rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, -1, -1, 1, by norm_num⟩
          · exact ⟨0, -2, -2, 1, by norm_num⟩
          · exact ⟨0, -1, -3, 1, by norm_num⟩
          · exact ⟨2, -3, -3, 1, by norm_num⟩
          · exact ⟨0, -2, -4, 1, by norm_num⟩
          · exact ⟨4, -2, -4, 1, by norm_num⟩
          · exact ⟨0, -1, -5, 1, by norm_num⟩
          · exact ⟨2, -3, -5, 1, by norm_num⟩
          · exact ⟨8, -2, -4, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_10_13 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 13 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 50 + 1 ≤ n
        · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 50) (by omega)
            (avoids124_of_mod _ (by omega) (by omega))
          have hc : ((n - 50 : ℕ) : ℤ) = (n : ℤ) - 50 := by omega
          rw [hc] at hM
          exact ⟨X, Y - 1, Z, 2, by linear_combination hM⟩
        · have hsp : n = 14 ∨ n = 30 ∨ n = 46 := by omega
          rcases hsp with rfl | rfl | rfl
          · exact ⟨1, -1, 0, 1, by norm_num⟩
          · exact ⟨1, -1, -2, 1, by norm_num⟩
          · exact ⟨5, -2, -1, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_10_14 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 14 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 216 + 1 ≤ n
        · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 216) (by omega)
            (avoids124_of_mod _ (by omega) (by omega))
          have hc : ((n - 216 : ℕ) : ℤ) = (n : ℤ) - 216 := by omega
          rw [hc] at hM
          exact ⟨X, Y - 2, Z, 4, by linear_combination hM⟩
        · have hsp : n = 14 ∨ n = 30 ∨ n = 46 ∨ n = 62 ∨ n = 78 ∨ n = 94 ∨ n = 110 ∨ n = 126 ∨ n = 142 ∨ n = 158 ∨ n = 174 ∨ n = 190 ∨ n = 206 := by omega
          rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, -1, 0, 1, by norm_num⟩
          · exact ⟨0, -1, -2, 1, by norm_num⟩
          · exact ⟨2, -3, -2, 1, by norm_num⟩
          · exact ⟨0, -3, -3, 1, by norm_num⟩
          · exact ⟨0, -1, -4, 1, by norm_num⟩
          · exact ⟨2, -3, -4, 1, by norm_num⟩
          · exact ⟨0, -6, -3, 1, by norm_num⟩
          · exact ⟨0, -3, -5, 1, by norm_num⟩
          · exact ⟨2, -4, -5, 1, by norm_num⟩
          · exact ⟨0, -1, -6, 1, by norm_num⟩
          · exact ⟨2, -3, -6, 1, by norm_num⟩
          · exact ⟨4, -6, -5, 1, by norm_num⟩
          · exact ⟨6, -3, -6, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_01_3 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * z * w + 3 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 11) (by omega)
        obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
        have hc : ((n - 11 : ℕ) : ℤ) = (n : ℤ) - 11 := by omega
        rw [hc] at hM
        exact ⟨e, yv, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_01_4 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * z * w + 4 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 15 + 1 ≤ n
        · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 15) (by omega)
          obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
          have hc : ((n - 15 : ℕ) : ℤ) = (n : ℤ) - 15 := by omega
          rw [hc] at hM
          exact ⟨e, yv, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
        · have hsp : n = 14 := by omega
          rcases hsp with rfl
          exact ⟨0, -2, -1, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_01_5 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * z * w + 5 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 19 + 1 ≤ n
        · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 19) (by omega)
          obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
          have hc : ((n - 19 : ℕ) : ℤ) = (n : ℤ) - 19 := by omega
          rw [hc] at hM
          exact ⟨e, yv, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
        · have hsp : n = 14 := by omega
          rcases hsp with rfl
          exact ⟨1, -2, 0, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_01_6 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * z * w + 6 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 23 + 1 ≤ n
        · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 23) (by omega)
          obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
          have hc : ((n - 23 : ℕ) : ℤ) = (n : ℤ) - 23 := by omega
          rw [hc] at hM
          exact ⟨e, yv, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
        · have hsp : n = 14 := by omega
          rcases hsp with rfl
          exact ⟨2, -1, -1, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_01_7 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * z * w + 7 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 27 + 1 ≤ n
        · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 27) (by omega)
          obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
          have hc : ((n - 27 : ℕ) : ℤ) = (n : ℤ) - 27 := by omega
          rw [hc] at hM
          exact ⟨e, yv, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
        · have hsp : n = 14 := by omega
          rcases hsp with rfl
          exact ⟨1, 0, 1, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_01_8 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * z * w + 8 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 31 + 1 ≤ n
        · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 31) (by omega)
          obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
          have hc : ((n - 31 : ℕ) : ℤ) = (n : ℤ) - 31 := by omega
          rw [hc] at hM
          exact ⟨e, yv, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
        · have hsp : n = 14 ∨ n = 30 := by omega
          rcases hsp with rfl | rfl
          · exact ⟨2, 0, -1, 1, by norm_num⟩
          · exact ⟨2, -3, 0, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_01_9 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * z * w + 9 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 35 + 1 ≤ n
        · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 35) (by omega)
          obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
          have hc : ((n - 35 : ℕ) : ℤ) = (n : ℤ) - 35 := by omega
          rw [hc] at hM
          exact ⟨e, yv, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
        · have hsp : n = 14 ∨ n = 30 := by omega
          rcases hsp with rfl | rfl
          · exact ⟨1, -1, -1, 1, by norm_num⟩
          · exact ⟨1, -2, -2, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_01_10 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * z * w + 10 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 39 + 1 ≤ n
        · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 39) (by omega)
          obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
          have hc : ((n - 39 : ℕ) : ℤ) = (n : ℤ) - 39 := by omega
          rw [hc] at hM
          exact ⟨e, yv, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
        · have hsp : n = 14 ∨ n = 30 := by omega
          rcases hsp with rfl | rfl
          · exact ⟨0, -1, -1, 1, by norm_num⟩
          · exact ⟨0, -2, -2, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_01_11 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * z * w + 11 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 43 + 1 ≤ n
        · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 43) (by omega)
          obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
          have hc : ((n - 43 : ℕ) : ℤ) = (n : ℤ) - 43 := by omega
          rw [hc] at hM
          exact ⟨e, yv, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
        · have hsp : n = 14 ∨ n = 30 := by omega
          rcases hsp with rfl | rfl
          · exact ⟨1, 0, -1, 1, by norm_num⟩
          · exact ⟨3, -2, -1, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_01_12 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * z * w + 12 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 47 + 1 ≤ n
        · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 47) (by omega)
          obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
          have hc : ((n - 47 : ℕ) : ℤ) = (n : ℤ) - 47 := by omega
          rw [hc] at hM
          exact ⟨e, yv, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
        · have hsp : n = 14 ∨ n = 30 ∨ n = 46 := by omega
          rcases hsp with rfl | rfl | rfl
          · exact ⟨0, 0, -1, 1, by norm_num⟩
          · exact ⟨2, -1, -2, 1, by norm_num⟩
          · exact ⟨2, 0, -3, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_01_13 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * z * w + 13 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 51 + 1 ≤ n
        · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 51) (by omega)
          obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
          have hc : ((n - 51 : ℕ) : ℤ) = (n : ℤ) - 51 := by omega
          rw [hc] at hM
          exact ⟨e, yv, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
        · have hsp : n = 14 ∨ n = 30 ∨ n = 46 := by omega
          rcases hsp with rfl | rfl | rfl
          · exact ⟨1, 0, 0, 1, by norm_num⟩
          · exact ⟨3, -2, 0, 1, by norm_num⟩
          · exact ⟨1, -1, -3, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_01_14 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * z * w + 14 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 55 + 1 ≤ n
        · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 55) (by omega)
          obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
          have hc : ((n - 55 : ℕ) : ℤ) = (n : ℤ) - 55 := by omega
          rw [hc] at hM
          exact ⟨e, yv, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
        · have hsp : n = 14 ∨ n = 30 ∨ n = 46 := by omega
          rcases hsp with rfl | rfl | rfl
          · exact ⟨0, 0, 0, 1, by norm_num⟩
          · exact ⟨2, 0, -2, 1, by norm_num⟩
          · exact ⟨0, -1, -3, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen
