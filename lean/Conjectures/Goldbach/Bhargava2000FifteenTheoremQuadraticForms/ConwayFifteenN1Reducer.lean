import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenN1Certs

/- Copyright 2026 Kenta Kitamura. Apache License, Version 2.0.
Adapted from KitaKen1/lean-eval-conway-schneeberger-fifteen for this task. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

private theorem intRem (n k : ℤ) : Int.emod n k = HMod.hMod n k := rfl

/-! Normalization of the escalation above
`N₁ = ⟨1⟩ ⊥ [[2,1],[1,4]]`.

The discriminant group of the binary block is cyclic of order seven.  Up
to changing the sign of the new vector, its seven classes have the four
representatives `(0,0)`, `(1,0)`, `(0,1)`, and `(0,2)`.  This is the
classical finite reduction used in the escalator proof; the calculations
below merely record it with integral changes of basis. -/

private theorem coupling_kernel (b c tb tc : ℤ)
    (h : 7 ∣ (b - 2 * c) - (tb - 2 * tc)) :
    ∃ q r : ℤ, b = 2 * q + r + tb ∧ c = q + 4 * r + tc := by
  obtain ⟨d, hd⟩ := h
  refine ⟨(c - tc) + 4 * d, -d, ?_, ?_⟩
  · omega
  · ring

private theorem reduce_coupling (b c : ℤ) :
    (∃ q r : ℤ, b = 2*q+r ∧ c = q+4*r) ∨
    (∃ q r : ℤ, b = 2*q+r+1 ∧ c = q+4*r) ∨
    (∃ q r : ℤ, b = 2*q+r+(-1) ∧ c = q+4*r) ∨
    (∃ q r : ℤ, b = 2*q+r ∧ c = q+4*r+1) ∨
    (∃ q r : ℤ, b = 2*q+r ∧ c = q+4*r+(-1)) ∨
    (∃ q r : ℤ, b = 2*q+r ∧ c = q+4*r+2) ∨
    (∃ q r : ℤ, b = 2*q+r ∧ c = q+4*r+(-2)) := by
  rcases (by simp only [intRem]; omega : Int.emod (b - 2*c) 7 = 0 ∨ Int.emod (b - 2*c) 7 = 1 ∨
      Int.emod (b - 2*c) 7 = 2 ∨ Int.emod (b - 2*c) 7 = 3 ∨
      Int.emod (b - 2*c) 7 = 4 ∨ Int.emod (b - 2*c) 7 = 5 ∨
      Int.emod (b - 2*c) 7 = 6) with h | h | h | h | h | h | h <;> simp only [intRem] at h
  · left
    simpa using coupling_kernel b c 0 0 (by
      rw [Int.dvd_iff_emod_eq_zero]
      omega)
  · right; left
    simpa using coupling_kernel b c 1 0 (by
      rw [Int.dvd_iff_emod_eq_zero]
      omega)
  · right; right; right; right; left
    simpa using coupling_kernel b c 0 (-1) (by
      rw [Int.dvd_iff_emod_eq_zero]
      omega)
  · right; right; right; right; right; left
    simpa using coupling_kernel b c 0 2 (by
      rw [Int.dvd_iff_emod_eq_zero]
      omega)
  · right; right; right; right; right; right
    simpa using coupling_kernel b c 0 (-2) (by
      rw [Int.dvd_iff_emod_eq_zero]
      omega)
  · right; right; right; left
    simpa using coupling_kernel b c 0 1 (by
      rw [Int.dvd_iff_emod_eq_zero]
      omega)
  · right; right; left
    simpa using coupling_kernel b c (-1) 0 (by
      rw [Int.dvd_iff_emod_eq_zero]
      omega)

private def rawChild (a b c : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,0,0,a; 0,2,1,b; 0,1,4,c; a,b,c,7]

private theorem normalize_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {a b c q r tb tc : ℤ} (hemb : EmbedsGram (rawChild a b c) Q)
    (hb : b = 2*q+r+tb) (hc : c = q+4*r+tc) :
    ∃ K : ℤ,
      EmbedsGram (childMatrix tb tc K) Q ∧
      Represents (childMatrix tb tc K) (7 : ℤ) ∧
      K = 7 - a^2 -
        (2*q^2 + 2*q*r + 4*r^2 + 2*tb*q + 2*tc*r) := by
  let K : ℤ := 7 - a^2 -
    (2*q^2 + 2*q*r + 4*r^2 + 2*tb*q + 2*tc*r)
  have hconj := hemb.conj
    !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-q,-r,1]
  have hmat :
      !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-q,-r,1] *
        rawChild a b c *
        Matrix.transpose
          !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-q,-r,1] =
        childMatrix tb tc K := by
    rw [hb, hc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rawChild, childMatrix, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four, K] <;> ring
  rw [hmat] at hconj
  refine ⟨K, hconj, ?_, rfl⟩
  refine ⟨![a, q, r, 1], ?_⟩
  rw [evalQ_childMatrix]
  simp [K]
  ring

private theorem reduced_correction_nonneg
    (tb tc q r : ℤ)
    (ht : (tb = 0 ∧ tc = 0) ∨ (tb = 1 ∧ tc = 0) ∨
      (tb = 0 ∧ tc = 1) ∨ (tb = 0 ∧ tc = 2)) :
    0 ≤ 2*q^2 + 2*q*r + 4*r^2 + 2*tb*q + 2*tc*r := by
  rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · nlinarith [sq_nonneg q, sq_nonneg (q+r), sq_nonneg r]
  · let B := 2*q+r+1
    let C := q+4*r
    have hpos : 0 ≤ 4*B^2 - 2*B*C + 2*C^2 := by
      nlinarith [sq_nonneg B, sq_nonneg (B-C), sq_nonneg C]
    have hid : 4*B^2 - 2*B*C + 2*C^2 =
        7*(2*q^2 + 2*q*r + 4*r^2 + 2*q) + 4 := by
      dsimp [B, C]
      ring
    by_contra hn
    have : 2*q^2 + 2*q*r + 4*r^2 + 2*q ≤ -1 := by omega
    nlinarith
  · let B := 2*q+r
    let C := q+4*r+1
    have hpos : 0 ≤ 4*B^2 - 2*B*C + 2*C^2 := by
      nlinarith [sq_nonneg B, sq_nonneg (B-C), sq_nonneg C]
    have hid : 4*B^2 - 2*B*C + 2*C^2 =
        7*(2*q^2 + 2*q*r + 4*r^2 + 2*r) + 2 := by
      dsimp [B, C]
      ring
    by_contra hn
    have : 2*q^2 + 2*q*r + 4*r^2 + 2*r ≤ -1 := by omega
    nlinarith
  · let B := 2*q+r
    let C := q+4*r+2
    let D := 4*B^2 - 2*B*C + 2*C^2
    have hpos : 0 ≤ D := by
      dsimp [D]
      nlinarith [sq_nonneg B, sq_nonneg (B-C), sq_nonneg C]
    have hid : D = 7*(2*q^2 + 2*q*r + 4*r^2 + 4*r) + 8 := by
      dsimp [D, B, C]
      ring
    by_contra hn
    have hle : 2*q^2 + 2*q*r + 4*r^2 + 4*r ≤ -1 := by omega
    have hDle : D ≤ 1 := by nlinarith
    have hDeven : 2 ∣ D := by
      refine ⟨2*B^2 - B*C + C^2, ?_⟩
      dsimp [D]
      ring
    have hDz : D = 0 := by omega
    have hB : B = 0 := by
      dsimp [D] at hDz
      nlinarith [sq_nonneg (B-C), sq_nonneg C]
    have hC : C = 0 := by
      dsimp [D] at hDz
      nlinarith [sq_nonneg B, sq_nonneg (B-C)]
    dsimp [B, C] at hB hC
    omega

private theorem bounds_of_normalized {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hpos : IsPositiveQ Q)
    {a q r tb tc K : ℤ}
    (ht : (tb = 0 ∧ tc = 0) ∨ (tb = 1 ∧ tc = 0) ∨
      (tb = 0 ∧ tc = 1) ∨ (tb = 0 ∧ tc = 2))
    (hemb : EmbedsGram (childMatrix tb tc K) Q)
    (hK : K = 7 - a^2 -
      (2*q^2 + 2*q*r + 4*r^2 + 2*tb*q + 2*tc*r)) :
    K ≤ 7 ∧ 4*tb^2 - 2*tb*tc + 2*tc^2 ≤ 7*K := by
  have hcorr := reduced_correction_nonneg tb tc q r ht
  have hK7 : K ≤ 7 := by
    rw [hK]
    nlinarith [sq_nonneg a]
  have hpsd : ∀ v : Fin 4 → ℤ, 0 ≤ evalQ (childMatrix tb tc K) v := by
    obtain ⟨W, hW⟩ := hemb
    intro v
    rw [← hW, Fifteen.evalQ_pullback]
    exact Fifteen.IsPositiveQ.psd hpos _
  refine ⟨hK7, ?_⟩
  have hv := hpsd ![0, -(4*tb-tc), -(-tb+2*tc), 7]
  rw [evalQ_childMatrix] at hv
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at hv
  nlinarith

private theorem flip_child {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {b c K : ℤ} (h : EmbedsGram (childMatrix (-b) (-c) K) Q) :
    EmbedsGram (childMatrix b c K) Q := by
  have hc := h.conj !![1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,-1]
  have hm :
      !![1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,-1] *
        childMatrix (-b) (-c) K *
        Matrix.transpose !![1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,-1] =
        childMatrix b c K := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [childMatrix, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four]
  rwa [hm] at hc

private theorem flip_represents {b c K m : ℤ}
    (h : Represents (childMatrix (-b) (-c) K) m) :
    Represents (childMatrix b c K) m := by
  obtain ⟨v, hv⟩ := h
  refine ⟨![v 0, v 1, v 2, -v 3], ?_⟩
  rw [evalQ_childMatrix] at hv ⊢
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at hv ⊢
  linear_combination hv

set_option maxHeartbeats 12000000 in
/-- Normalize an escalation above `N₁` into one of its four reduced child
families.  The returned child still represents the truant `7`; this is
what eliminates the three phantom endpoints in the final assembly. -/
theorem reduced_child_of_N1 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (h : EmbedsGram !![1,0,0;0,2,1;0,1,4] Q)
    (h7 : Represents Q 7) :
    (∃ K : ℤ, 0 ≤ K ∧ K ≤ 7 ∧
      EmbedsGram (childMatrix 0 0 K) Q ∧
      Represents (childMatrix 0 0 K) (7 : ℤ)) ∨
    (∃ K : ℤ, 1 ≤ K ∧ K ≤ 7 ∧
      EmbedsGram (childMatrix 1 0 K) Q ∧
      Represents (childMatrix 1 0 K) (7 : ℤ)) ∨
    (∃ K : ℤ, 1 ≤ K ∧ K ≤ 7 ∧
      EmbedsGram (childMatrix 0 1 K) Q ∧
      Represents (childMatrix 0 1 K) (7 : ℤ)) ∨
    (∃ K : ℤ, 2 ≤ K ∧ K ≤ 7 ∧
      EmbedsGram (childMatrix 0 2 K) Q ∧
      Represents (childMatrix 0 2 K) (7 : ℤ)) := by
  obtain ⟨V, hV⟩ := h
  obtain ⟨V', hblock, hlast, _hbound⟩ :=
    Fifteen.escalation_step hs hpos V (t := 7) h7
  set P' := V' * Q * Matrix.transpose V'
  have hsymm : P'.IsSymm := Fifteen.isSymm_gram hs V'
  have h00 : P' 0 0 = 1 := by
    have hh := hblock 0 0
    rw [hV] at hh
    simpa using hh
  have h01 : P' 0 1 = 0 := by
    have hh := hblock 0 1
    rw [hV] at hh
    simpa using hh
  have h02 : P' 0 2 = 0 := by
    have hh := hblock 0 2
    rw [hV] at hh
    simpa using hh
  have h11 : P' 1 1 = 2 := by
    have hh := hblock 1 1
    rw [hV] at hh
    simpa using hh
  have h12 : P' 1 2 = 1 := by
    have hh := hblock 1 2
    rw [hV] at hh
    simpa using hh
  have h22 : P' 2 2 = 4 := by
    have hh := hblock 2 2
    rw [hV] at hh
    simpa using hh
  have h33 : P' 3 3 = 7 := by simpa using hlast
  have hsym : ∀ i j : Fin 4, P' j i = P' i j := by
    intro i j
    have hh := congrArg (fun M => M i j) hsymm.eq
    simpa [Matrix.transpose_apply] using hh
  set a := P' 0 3
  set b := P' 1 3
  set c := P' 2 3
  have hPmat : P' = rawChild a b c := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [rawChild] using h00
    · simpa [rawChild] using h01
    · simpa [rawChild] using h02
    · simp [rawChild, a]
    · rw [show ((⟨1, by norm_num⟩ : Fin 4)) = (1 : Fin 4) from rfl,
        show ((⟨0, by norm_num⟩ : Fin 4)) = (0 : Fin 4) from rfl, hsym 0 1]
      simpa [rawChild] using h01
    · simpa [rawChild] using h11
    · simpa [rawChild] using h12
    · simp [rawChild, b]
    · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = (2 : Fin 4) from rfl,
        show ((⟨0, by norm_num⟩ : Fin 4)) = (0 : Fin 4) from rfl, hsym 0 2]
      simpa [rawChild] using h02
    · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = (2 : Fin 4) from rfl,
        show ((⟨1, by norm_num⟩ : Fin 4)) = (1 : Fin 4) from rfl, hsym 1 2]
      simpa [rawChild] using h12
    · simpa [rawChild] using h22
    · simp [rawChild, c]
    · rw [show ((⟨3, by norm_num⟩ : Fin 4)) = (3 : Fin 4) from rfl,
        show ((⟨0, by norm_num⟩ : Fin 4)) = (0 : Fin 4) from rfl, hsym 0 3]
      simp [rawChild, a]
    · rw [show ((⟨3, by norm_num⟩ : Fin 4)) = (3 : Fin 4) from rfl,
        show ((⟨1, by norm_num⟩ : Fin 4)) = (1 : Fin 4) from rfl, hsym 1 3]
      simp [rawChild, b]
    · rw [show ((⟨3, by norm_num⟩ : Fin 4)) = (3 : Fin 4) from rfl,
        show ((⟨2, by norm_num⟩ : Fin 4)) = (2 : Fin 4) from rfl, hsym 2 3]
      simp [rawChild, c]
    · simpa [rawChild] using h33
  have hemb0 : EmbedsGram (rawChild a b c) Q := ⟨V', by rw [← hPmat]⟩
  rcases reduce_coupling b c with hbc | hbc | hbc | hbc | hbc | hbc | hbc
  · obtain ⟨q, r, hb, hc⟩ := hbc
    obtain ⟨K, he, hr, hK⟩ := normalize_one (a := a) (q := q) (r := r)
      (tb := 0) (tc := 0) hemb0 (by simpa using hb) (by simpa using hc)
    obtain ⟨hK7, hK0⟩ := bounds_of_normalized hpos
      (Or.inl ⟨rfl, rfl⟩) he hK
    exact Or.inl ⟨K, by norm_num at hK0 ⊢; omega, hK7, he, hr⟩
  · obtain ⟨q, r, hb, hc⟩ := hbc
    obtain ⟨K, he, hr, hK⟩ := normalize_one (a := a) (q := q) (r := r)
      (tb := 1) (tc := 0) hemb0 (by simpa using hb) (by simpa using hc)
    obtain ⟨hK7, hK1⟩ := bounds_of_normalized hpos
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) he hK
    exact Or.inr (Or.inl ⟨K, by norm_num at hK1 ⊢; omega, hK7, he, hr⟩)
  · obtain ⟨q, r, hb, hc⟩ := hbc
    obtain ⟨K, he, hr, hK⟩ := normalize_one (a := a) (q := q) (r := r)
      (tb := -1) (tc := 0) hemb0 (by simpa using hb) (by simpa using hc)
    have he' : EmbedsGram (childMatrix 1 0 K) Q :=
      flip_child (b := 1) (c := 0) (K := K) (by simpa using he)
    have hr' : Represents (childMatrix 1 0 K) (7 : ℤ) :=
      flip_represents (b := 1) (c := 0) (K := K) (by simpa using hr)
    have hK' : K = 7 - a^2 -
        (2*(-q)^2 + 2*(-q)*(-r) + 4*(-r)^2 + 2*1*(-q) + 2*0*(-r)) := by
      rw [hK]
      ring
    obtain ⟨hK7, hK1⟩ := bounds_of_normalized hpos
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) he' hK'
    exact Or.inr (Or.inl ⟨K, by norm_num at hK1 ⊢; omega, hK7, he', hr'⟩)
  · obtain ⟨q, r, hb, hc⟩ := hbc
    obtain ⟨K, he, hr, hK⟩ := normalize_one (a := a) (q := q) (r := r)
      (tb := 0) (tc := 1) hemb0 (by simpa using hb) (by simpa using hc)
    obtain ⟨hK7, hK1⟩ := bounds_of_normalized hpos
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) he hK
    exact Or.inr (Or.inr (Or.inl
      ⟨K, by norm_num at hK1 ⊢; omega, hK7, he, hr⟩))
  · obtain ⟨q, r, hb, hc⟩ := hbc
    obtain ⟨K, he, hr, hK⟩ := normalize_one (a := a) (q := q) (r := r)
      (tb := 0) (tc := -1) hemb0 (by simpa using hb) (by simpa using hc)
    have he' : EmbedsGram (childMatrix 0 1 K) Q :=
      flip_child (b := 0) (c := 1) (K := K) (by simpa using he)
    have hr' : Represents (childMatrix 0 1 K) (7 : ℤ) :=
      flip_represents (b := 0) (c := 1) (K := K) (by simpa using hr)
    have hK' : K = 7 - a^2 -
        (2*(-q)^2 + 2*(-q)*(-r) + 4*(-r)^2 + 2*0*(-q) + 2*1*(-r)) := by
      rw [hK]
      ring
    obtain ⟨hK7, hK1⟩ := bounds_of_normalized hpos
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) he' hK'
    exact Or.inr (Or.inr (Or.inl
      ⟨K, by norm_num at hK1 ⊢; omega, hK7, he', hr'⟩))
  · obtain ⟨q, r, hb, hc⟩ := hbc
    obtain ⟨K, he, hr, hK⟩ := normalize_one (a := a) (q := q) (r := r)
      (tb := 0) (tc := 2) hemb0 (by simpa using hb) (by simpa using hc)
    obtain ⟨hK7, hK2⟩ := bounds_of_normalized hpos
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) he hK
    exact Or.inr (Or.inr (Or.inr
      ⟨K, by norm_num at hK2 ⊢; omega, hK7, he, hr⟩))
  · obtain ⟨q, r, hb, hc⟩ := hbc
    obtain ⟨K, he, hr, hK⟩ := normalize_one (a := a) (q := q) (r := r)
      (tb := 0) (tc := -2) hemb0 (by simpa using hb) (by simpa using hc)
    have he' : EmbedsGram (childMatrix 0 2 K) Q :=
      flip_child (b := 0) (c := 2) (K := K) (by simpa using he)
    have hr' : Represents (childMatrix 0 2 K) (7 : ℤ) :=
      flip_represents (b := 0) (c := 2) (K := K) (by simpa using hr)
    have hK' : K = 7 - a^2 -
        (2*(-q)^2 + 2*(-q)*(-r) + 4*(-r)^2 + 2*0*(-q) + 2*2*(-r)) := by
      rw [hK]
      ring
    obtain ⟨hK7, hK2⟩ := bounds_of_normalized hpos
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) he' hK'
    exact Or.inr (Or.inr (Or.inr
      ⟨K, by norm_num at hK2 ⊢; omega, hK7, he', hr'⟩))

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1
