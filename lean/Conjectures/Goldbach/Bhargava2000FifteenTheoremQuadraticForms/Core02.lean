import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Core01

/- Adapted for the Goldbach task from Kenta Kitamura, Conway-Schneeberger Fifteen Theorem, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c. Copyright 2026 Kenta Kitamura. Apache License 2.0. -/
namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

open Matrix

def Q122M : Matrix (Fin 3) (Fin 3) ℤ := !![1,0,0; 0,2,0; 0,0,2]

def Q113M : Matrix (Fin 3) (Fin 3) ℤ := !![1,0,0; 0,1,0; 0,0,3]

lemma evalQ_Q122M (x : Fin 3 → ℤ) :
    evalQ Q122M x = x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 := by
  simp [evalQ, Q122M, Fin.sum_univ_three]
  ring

lemma evalQ_Q113M (x : Fin 3 → ℤ) :
    evalQ Q113M x = x 0 ^ 2 + x 1 ^ 2 + 3 * x 2 ^ 2 := by
  simp [evalQ, Q113M, Fin.sum_univ_three]
  ring

lemma rep122M (a b c k : ℤ) (h : a ^ 2 + 2 * b ^ 2 + 2 * c ^ 2 = k) :
    Represents Q122M k := by
  refine ⟨![a, b, c], ?_⟩
  rw [evalQ_Q122M]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  exact h

lemma rep113M (a b c k : ℤ) (h : a ^ 2 + b ^ 2 + 3 * c ^ 2 = k) :
    Represents Q113M k := by
  refine ⟨![a, b, c], ?_⟩
  rw [evalQ_Q113M]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  exact h

theorem Q122M_not_represents_7 : ¬ Represents Q122M (7 : ℤ) := by
  rintro ⟨x, hx⟩
  rw [evalQ_Q122M] at hx
  have hmod : ((x 0 : ZMod 8)) ^ 2 + 2 * ((x 1 : ZMod 8)) ^ 2
      + 2 * ((x 2 : ZMod 8)) ^ 2 = 7 := by
    have h := congrArg (fun t : ℤ => (t : ZMod 8)) hx
    push_cast at h
    exact h
  have hdec : ∀ a b c : ZMod 8, a ^ 2 + 2 * b ^ 2 + 2 * c ^ 2 ≠ 7 := by decide
  exact hdec _ _ _ hmod

theorem Q113M_not_represents_6 : ¬ Represents Q113M (6 : ℤ) := by
  rintro ⟨x, hx⟩
  rw [evalQ_Q113M] at hx
  have hmod : ((x 0 : ZMod 9)) ^ 2 + ((x 1 : ZMod 9)) ^ 2
      + 3 * ((x 2 : ZMod 9)) ^ 2 = 6 := by
    have h := congrArg (fun t : ℤ => (t : ZMod 9)) hx
    push_cast at h
    exact h
  have hdec : ∀ a b c : ZMod 9, a ^ 2 + b ^ 2 + 3 * c ^ 2 ≠ 6 := by decide
  exact hdec _ _ _ hmod

theorem Q122M_truant : IsTruant Q122M 7 := by
  refine ⟨by norm_num, Q122M_not_represents_7, ?_⟩
  intro k hk0 hk7
  interval_cases k
  · exact rep122M 1 0 0 _ (by norm_num)
  · exact rep122M 0 1 0 _ (by norm_num)
  · exact rep122M 1 1 0 _ (by norm_num)
  · exact rep122M 2 0 0 _ (by norm_num)
  · exact rep122M 1 1 1 _ (by norm_num)
  · exact rep122M 2 1 0 _ (by norm_num)

theorem Q113M_truant : IsTruant Q113M 6 := by
  refine ⟨by norm_num, Q113M_not_represents_6, ?_⟩
  intro k hk0 hk6
  interval_cases k
  · exact rep113M 1 0 0 _ (by norm_num)
  · exact rep113M 1 1 0 _ (by norm_num)
  · exact rep113M 0 0 1 _ (by norm_num)
  · exact rep113M 2 0 0 _ (by norm_num)
  · exact rep113M 1 1 1 _ (by norm_num)

def EmbedsGram {d n : ℕ} (P : Matrix (Fin d) (Fin d) ℤ)
    (Q : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ V : Matrix (Fin d) (Fin n) ℤ, V * Q * Vᵀ = P

theorem EmbedsGram.conj {d n : ℕ} {P : Matrix (Fin d) (Fin d) ℤ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (h : EmbedsGram P Q)
    (U : Matrix (Fin d) (Fin d) ℤ) : EmbedsGram (U * P * Uᵀ) Q := by
  obtain ⟨V, hV⟩ := h
  refine ⟨U * V, ?_⟩
  rw [Matrix.transpose_mul, ← hV]
  simp [Matrix.mul_assoc]

theorem EmbedsGram.isUniversal {d n : ℕ} {P : Matrix (Fin d) (Fin d) ℤ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (h : EmbedsGram P Q)
    (hP : IsUniversal P) : IsUniversal Q := by
  obtain ⟨V, hV⟩ := h
  exact Fifteen.isUniversal_of_gram V hV hP

theorem embeds_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (h1 : Represents Q 1) : EmbedsGram !![1] Q := by
  obtain ⟨w, hw⟩ := h1
  refine ⟨Matrix.of fun _ => w, ?_⟩
  ext i j
  fin_cases i
  fin_cases j
  rw [Fifteen.gram_entry]
  show Fifteen.bilinQ Q w w = 1
  unfold Fifteen.bilinQ
  rw [← Fifteen.evalQ_eq_dot]
  exact hw

theorem embeds_binary {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (h1 : Represents Q 1) (h2 : Represents Q 2) :
    EmbedsGram !![1,0;0,1] Q ∨ EmbedsGram !![1,0;0,2] Q := by
  obtain ⟨V, hV⟩ := embeds_one h1
  obtain ⟨V', hblock, hlast, hbound⟩ :=
    Fifteen.escalation_step hs hpos V (t := 2) h2
  set P' := V' * Q * V'ᵀ with hP'
  have hsymm : P'.IsSymm := Fifteen.isSymm_gram hs V'
  have h00 : P' 0 0 = 1 := by
    have h := hblock 0 0
    rw [hV] at h
    simpa using h
  have h11 : P' 1 1 = 2 := by
    have h := hlast
    simpa using h
  have h01bound : (P' 0 1) ^ 2 ≤ 2 := by
    have h := hbound 0
    rw [hV] at h
    simpa using h
  have h10 : P' 1 0 = P' 0 1 := by
    have := congrArg (fun M => M 0 1) hsymm.eq
    simpa [Matrix.transpose_apply] using this
  set a := P' 0 1 with ha
  obtain ⟨halo, hahi⟩ : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> nlinarith [h01bound]
  have hPmat : P' = !![1, a; a, 2] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using h00
    · simp [ha]
    · simpa using h10
    · simpa using h11
  have hembed : EmbedsGram !![1, a; a, 2] Q := ⟨V', by rw [← hPmat]⟩
  interval_cases a
  ·
    left
    have hconj := hembed.conj !![1,0;1,1]
    have hmul : !![1,0;1,1] * !![1,(-1 : ℤ);-1,2] * !![1,0;1,1]ᵀ
        = !![1,0;0,1] := by
      decide
    rwa [hmul] at hconj
  · right
    exact hembed
  ·
    left
    have hconj := hembed.conj !![1,0;-1,1]
    have hmul : !![1,0;-1,1] * !![1,(1 : ℤ);1,2] * !![1,0;-1,1]ᵀ
        = !![1,0;0,1] := by
      decide
    rwa [hmul] at hconj

theorem embeds_ternary_of_11 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (h : EmbedsGram !![1,0;0,1] Q) (h3 : Represents Q 3) :
    EmbedsGram !![1,0,0;0,1,0;0,0,1] Q ∨ EmbedsGram !![1,0,0;0,1,0;0,0,2] Q
      ∨ EmbedsGram !![1,0,0;0,1,0;0,0,3] Q := by
  obtain ⟨V, hV⟩ := h
  obtain ⟨V', hblock, hlast, hbound⟩ :=
    Fifteen.escalation_step hs hpos V (t := 3) h3
  set P' := V' * Q * V'ᵀ with hP'
  have hsymm : P'.IsSymm := Fifteen.isSymm_gram hs V'
  have h00 : P' 0 0 = 1 := by have h := hblock 0 0; rw [hV] at h; simpa using h
  have h01 : P' 0 1 = 0 := by have h := hblock 0 1; rw [hV] at h; simpa using h
  have h11 : P' 1 1 = 1 := by have h := hblock 1 1; rw [hV] at h; simpa using h
  have h22 : P' 2 2 = 3 := by simpa using hlast
  have ha2 : (P' 0 2) ^ 2 ≤ 3 := by
    have h := hbound 0; rw [hV] at h; simpa using h
  have hb2 : (P' 1 2) ^ 2 ≤ 3 := by
    have h := hbound 1; rw [hV] at h; simpa using h
  have hsym : ∀ i j : Fin 3, P' j i = P' i j := by
    intro i j
    have := congrArg (fun M => M i j) hsymm.eq
    simpa [Matrix.transpose_apply] using this
  set a := P' 0 2 with hadef
  set b := P' 1 2 with hbdef
  have hPmat : P' = !![1, 0, a; 0, 1, b; a, b, 3] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using h00
    · simpa using h01
    · simp [hadef]
    · rw [show ((⟨1, by norm_num⟩ : Fin 3)) = (1 : Fin 3) from rfl,
        show ((⟨0, by norm_num⟩ : Fin 3)) = (0 : Fin 3) from rfl, hsym 0 1]
      simpa using h01
    · simpa using h11
    · simp [hbdef]
    · rw [show ((⟨2, by norm_num⟩ : Fin 3)) = (2 : Fin 3) from rfl,
        show ((⟨0, by norm_num⟩ : Fin 3)) = (0 : Fin 3) from rfl, hsym 0 2]
      simp [hadef]
    · rw [show ((⟨2, by norm_num⟩ : Fin 3)) = (2 : Fin 3) from rfl,
        show ((⟨1, by norm_num⟩ : Fin 3)) = (1 : Fin 3) from rfl, hsym 1 2]
      simp [hbdef]
    · simpa using h22
  have hembed : EmbedsGram !![1, 0, a; 0, 1, b; a, b, 3] Q := ⟨V', by rw [← hPmat]⟩
  obtain ⟨halo, hahi⟩ : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [ha2]
  obtain ⟨hblo, hbhi⟩ : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [hb2]
  interval_cases a <;> interval_cases b
  · exact Or.inl (by
      have hc := hembed.conj !![1,0,0;0,1,0;1,1,1]
      rwa [show !![1,0,0;0,1,0;1,1,1] * !![1,0,(-1:ℤ);0,1,-1;-1,-1,3]
          * !![1,0,0;0,1,0;1,1,1]ᵀ = !![1,0,0;0,1,0;0,0,1] by decide] at hc)
  · exact Or.inr (Or.inl (by
      have hc := hembed.conj !![1,0,0;0,1,0;1,0,1]
      rwa [show !![1,0,0;0,1,0;1,0,1] * !![1,0,(-1:ℤ);0,1,0;-1,0,3]
          * !![1,0,0;0,1,0;1,0,1]ᵀ = !![1,0,0;0,1,0;0,0,2] by decide] at hc))
  · exact Or.inl (by
      have hc := hembed.conj !![1,0,0;0,1,0;1,-1,1]
      rwa [show !![1,0,0;0,1,0;1,-1,1] * !![1,0,(-1:ℤ);0,1,1;-1,1,3]
          * !![1,0,0;0,1,0;1,-1,1]ᵀ = !![1,0,0;0,1,0;0,0,1] by decide] at hc)
  · exact Or.inr (Or.inl (by
      have hc := hembed.conj !![1,0,0;0,1,0;0,1,1]
      rwa [show !![1,0,0;0,1,0;0,1,1] * !![1,0,(0:ℤ);0,1,-1;0,-1,3]
          * !![1,0,0;0,1,0;0,1,1]ᵀ = !![1,0,0;0,1,0;0,0,2] by decide] at hc))
  · exact Or.inr (Or.inr hembed)
  · exact Or.inr (Or.inl (by
      have hc := hembed.conj !![1,0,0;0,1,0;0,-1,1]
      rwa [show !![1,0,0;0,1,0;0,-1,1] * !![1,0,(0:ℤ);0,1,1;0,1,3]
          * !![1,0,0;0,1,0;0,-1,1]ᵀ = !![1,0,0;0,1,0;0,0,2] by decide] at hc))
  · exact Or.inl (by
      have hc := hembed.conj !![1,0,0;0,1,0;-1,1,1]
      rwa [show !![1,0,0;0,1,0;-1,1,1] * !![1,0,(1:ℤ);0,1,-1;1,-1,3]
          * !![1,0,0;0,1,0;-1,1,1]ᵀ = !![1,0,0;0,1,0;0,0,1] by decide] at hc)
  · exact Or.inr (Or.inl (by
      have hc := hembed.conj !![1,0,0;0,1,0;-1,0,1]
      rwa [show !![1,0,0;0,1,0;-1,0,1] * !![1,0,(1:ℤ);0,1,0;1,0,3]
          * !![1,0,0;0,1,0;-1,0,1]ᵀ = !![1,0,0;0,1,0;0,0,2] by decide] at hc))
  · exact Or.inl (by
      have hc := hembed.conj !![1,0,0;0,1,0;-1,-1,1]
      rwa [show !![1,0,0;0,1,0;-1,-1,1] * !![1,0,(1:ℤ);0,1,1;1,1,3]
          * !![1,0,0;0,1,0;-1,-1,1]ᵀ = !![1,0,0;0,1,0;0,0,1] by decide] at hc)

theorem embeds_ternary_of_12 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (h : EmbedsGram !![1,0;0,2] Q) (h5 : Represents Q 5) :
    EmbedsGram !![1,0,0;0,1,0;0,0,1] Q ∨ EmbedsGram !![1,0,0;0,1,0;0,0,2] Q
      ∨ EmbedsGram !![1,0,0;0,2,0;0,0,2] Q ∨ EmbedsGram !![1,0,0;0,2,0;0,0,3] Q
      ∨ EmbedsGram !![1,0,0;0,2,0;0,0,4] Q ∨ EmbedsGram !![1,0,0;0,2,0;0,0,5] Q
      ∨ EmbedsGram !![1,0,0;0,2,1;0,1,4] Q
      ∨ EmbedsGram !![1,0,0;0,2,1;0,1,5] Q := by
  obtain ⟨V, hV⟩ := h
  obtain ⟨V', hblock, hlast, hbound⟩ :=
    Fifteen.escalation_step hs hpos V (t := 5) h5
  set P' := V' * Q * V'ᵀ with hP'
  have hsymm : P'.IsSymm := Fifteen.isSymm_gram hs V'
  have hpsd' : ∀ c : Fin 3 → ℤ, 0 ≤ evalQ P' c := by
    intro c
    rw [hP', Fifteen.evalQ_pullback]
    exact Fifteen.IsPositiveQ.psd hpos _
  have h00 : P' 0 0 = 1 := by have h := hblock 0 0; rw [hV] at h; simpa using h
  have h01 : P' 0 1 = 0 := by have h := hblock 0 1; rw [hV] at h; simpa using h
  have h11 : P' 1 1 = 2 := by have h := hblock 1 1; rw [hV] at h; simpa using h
  have h22 : P' 2 2 = 5 := by simpa using hlast
  have ha2 : (P' 0 2) ^ 2 ≤ 5 := by
    have h := hbound 0; rw [hV] at h; simpa using h
  have hb2 : (P' 1 2) ^ 2 ≤ 10 := by
    have h := hbound 1; rw [hV] at h; simpa using h
  have hsym : ∀ i j : Fin 3, P' j i = P' i j := by
    intro i j
    have := congrArg (fun M => M i j) hsymm.eq
    simpa [Matrix.transpose_apply] using this
  set a := P' 0 2 with hadef
  set b := P' 1 2 with hbdef
  have hPmat : P' = !![1, 0, a; 0, 2, b; a, b, 5] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using h00
    · simpa using h01
    · simp [hadef]
    · rw [show ((⟨1, by norm_num⟩ : Fin 3)) = (1 : Fin 3) from rfl,
        show ((⟨0, by norm_num⟩ : Fin 3)) = (0 : Fin 3) from rfl, hsym 0 1]
      simpa using h01
    · simpa using h11
    · simp [hbdef]
    · rw [show ((⟨2, by norm_num⟩ : Fin 3)) = (2 : Fin 3) from rfl,
        show ((⟨0, by norm_num⟩ : Fin 3)) = (0 : Fin 3) from rfl, hsym 0 2]
      simp [hadef]
    · rw [show ((⟨2, by norm_num⟩ : Fin 3)) = (2 : Fin 3) from rfl,
        show ((⟨1, by norm_num⟩ : Fin 3)) = (1 : Fin 3) from rfl, hsym 1 2]
      simp [hbdef]
    · simpa using h22
  have hembed : EmbedsGram !![1, 0, a; 0, 2, b; a, b, 5] Q := ⟨V', by rw [← hPmat]⟩
  obtain ⟨halo, hahi⟩ : -2 ≤ a ∧ a ≤ 2 := by constructor <;> nlinarith [ha2]
  obtain ⟨hblo, hbhi⟩ : -3 ≤ b ∧ b ≤ 3 := by constructor <;> nlinarith [hb2]
  clear_value a b
  interval_cases a <;> interval_cases b
  · exfalso
    have hc := hpsd' ![4, 3, 2]
    rw [hPmat] at hc
    have hc' : (0 : ℤ) ≤ evalQ (!![1,0,(-2:ℤ);0,2,-3;-2,-3,5] : Matrix (Fin 3) (Fin 3) ℤ) ![4, 3, 2] := hc
    norm_num [evalQ, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hc'
  · exfalso
    have hc := hpsd' ![4, 2, 2]
    rw [hPmat] at hc
    have hc' : (0 : ℤ) ≤ evalQ (!![1,0,(-2:ℤ);0,2,-2;-2,-2,5] : Matrix (Fin 3) (Fin 3) ℤ) ![4, 2, 2] := hc
    norm_num [evalQ, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hc'
  · refine Or.inl (by
      have hc := hembed.conj !![1,0,0;2,1,1;2,0,1]
      rwa [show !![1,0,0;2,1,1;2,0,1] * !![1,0,(-2:ℤ);0,2,-1;-2,-1,5]
          * !![1,0,0;2,1,1;2,0,1]ᵀ = !![1,0,0;0,1,0;0,0,1] by decide] at hc)
  · refine Or.inr (Or.inl (by
      have hc := hembed.conj !![1,0,0;2,0,1;0,1,0]
      rwa [show !![1,0,0;2,0,1;0,1,0] * !![1,0,(-2:ℤ);0,2,0;-2,0,5]
          * !![1,0,0;2,0,1;0,1,0]ᵀ = !![1,0,0;0,1,0;0,0,2] by decide] at hc))
  · refine Or.inl (by
      have hc := hembed.conj !![1,0,0;-2,1,-1;2,0,1]
      rwa [show !![1,0,0;-2,1,-1;2,0,1] * !![1,0,(-2:ℤ);0,2,1;-2,1,5]
          * !![1,0,0;-2,1,-1;2,0,1]ᵀ = !![1,0,0;0,1,0;0,0,1] by decide] at hc)
  · exfalso
    have hc := hpsd' ![4, -2, 2]
    rw [hPmat] at hc
    have hc' : (0 : ℤ) ≤ evalQ (!![1,0,(-2:ℤ);0,2,2;-2,2,5] : Matrix (Fin 3) (Fin 3) ℤ) ![4, -2, 2] := hc
    norm_num [evalQ, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hc'
  · exfalso
    have hc := hpsd' ![4, -3, 2]
    rw [hPmat] at hc
    have hc' : (0 : ℤ) ≤ evalQ (!![1,0,(-2:ℤ);0,2,3;-2,3,5] : Matrix (Fin 3) (Fin 3) ℤ) ![4, -3, 2] := hc
    norm_num [evalQ, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hc'
  · exfalso
    have hc := hpsd' ![2, 3, 2]
    rw [hPmat] at hc
    have hc' : (0 : ℤ) ≤ evalQ (!![1,0,(-1:ℤ);0,2,-3;-1,-3,5] : Matrix (Fin 3) (Fin 3) ℤ) ![2, 3, 2] := hc
    norm_num [evalQ, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hc'
  · refine Or.inr (Or.inr (Or.inl (by
      have hc := hembed.conj !![1,0,0;0,1,0;1,1,1]
      rwa [show !![1,0,0;0,1,0;1,1,1] * !![1,0,(-1:ℤ);0,2,-2;-1,-2,5]
          * !![1,0,0;0,1,0;1,1,1]ᵀ = !![1,0,0;0,2,0;0,0,2] by decide] at hc)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
      have hc := hembed.conj !![1,0,0;0,-1,0;1,0,1]
      rwa [show !![1,0,0;0,-1,0;1,0,1] * !![1,0,(-1:ℤ);0,2,-1;-1,-1,5]
          * !![1,0,0;0,-1,0;1,0,1]ᵀ = !![1,0,0;0,2,1;0,1,4] by decide] at hc)))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
      have hc := hembed.conj !![1,0,0;0,1,0;1,0,1]
      rwa [show !![1,0,0;0,1,0;1,0,1] * !![1,0,(-1:ℤ);0,2,0;-1,0,5]
          * !![1,0,0;0,1,0;1,0,1]ᵀ = !![1,0,0;0,2,0;0,0,4] by decide] at hc)))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
      have hc := hembed.conj !![1,0,0;0,1,0;1,0,1]
      rwa [show !![1,0,0;0,1,0;1,0,1] * !![1,0,(-1:ℤ);0,2,1;-1,1,5]
          * !![1,0,0;0,1,0;1,0,1]ᵀ = !![1,0,0;0,2,1;0,1,4] by decide] at hc)))))))
  · refine Or.inr (Or.inr (Or.inl (by
      have hc := hembed.conj !![1,0,0;0,1,0;1,-1,1]
      rwa [show !![1,0,0;0,1,0;1,-1,1] * !![1,0,(-1:ℤ);0,2,2;-1,2,5]
          * !![1,0,0;0,1,0;1,-1,1]ᵀ = !![1,0,0;0,2,0;0,0,2] by decide] at hc)))
  · exfalso
    have hc := hpsd' ![2, -3, 2]
    rw [hPmat] at hc
    have hc' : (0 : ℤ) ≤ evalQ (!![1,0,(-1:ℤ);0,2,3;-1,3,5] : Matrix (Fin 3) (Fin 3) ℤ) ![2, -3, 2] := hc
    norm_num [evalQ, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hc'
  · refine Or.inl (by
      have hc := hembed.conj !![1,0,0;0,2,1;0,1,1]
      rwa [show !![1,0,0;0,2,1;0,1,1] * !![1,0,(0:ℤ);0,2,-3;0,-3,5]
          * !![1,0,0;0,2,1;0,1,1]ᵀ = !![1,0,0;0,1,0;0,0,1] by decide] at hc)
  · refine Or.inr (Or.inr (Or.inr (Or.inl (by
      have hc := hembed.conj !![1,0,0;0,1,0;0,1,1]
      rwa [show !![1,0,0;0,1,0;0,1,1] * !![1,0,(0:ℤ);0,2,-2;0,-2,5]
          * !![1,0,0;0,1,0;0,1,1]ᵀ = !![1,0,0;0,2,0;0,0,3] by decide] at hc))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
      have hc := hembed.conj !![1,0,0;0,-1,0;0,0,1]
      rwa [show !![1,0,0;0,-1,0;0,0,1] * !![1,0,(0:ℤ);0,2,-1;0,-1,5]
          * !![1,0,0;0,-1,0;0,0,1]ᵀ = !![1,0,0;0,2,1;0,1,5] by decide] at hc)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hembed)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hembed))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inl (by
      have hc := hembed.conj !![1,0,0;0,1,0;0,-1,1]
      rwa [show !![1,0,0;0,1,0;0,-1,1] * !![1,0,(0:ℤ);0,2,2;0,2,5]
          * !![1,0,0;0,1,0;0,-1,1]ᵀ = !![1,0,0;0,2,0;0,0,3] by decide] at hc))))
  · refine Or.inl (by
      have hc := hembed.conj !![1,0,0;0,-2,1;0,-1,1]
      rwa [show !![1,0,0;0,-2,1;0,-1,1] * !![1,0,(0:ℤ);0,2,3;0,3,5]
          * !![1,0,0;0,-2,1;0,-1,1]ᵀ = !![1,0,0;0,1,0;0,0,1] by decide] at hc)
  · exfalso
    have hc := hpsd' ![-2, 3, 2]
    rw [hPmat] at hc
    have hc' : (0 : ℤ) ≤ evalQ (!![1,0,(1:ℤ);0,2,-3;1,-3,5] : Matrix (Fin 3) (Fin 3) ℤ) ![-2, 3, 2] := hc
    norm_num [evalQ, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hc'
  · refine Or.inr (Or.inr (Or.inl (by
      have hc := hembed.conj !![1,0,0;0,1,0;-1,1,1]
      rwa [show !![1,0,0;0,1,0;-1,1,1] * !![1,0,(1:ℤ);0,2,-2;1,-2,5]
          * !![1,0,0;0,1,0;-1,1,1]ᵀ = !![1,0,0;0,2,0;0,0,2] by decide] at hc)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
      have hc := hembed.conj !![1,0,0;0,-1,0;-1,0,1]
      rwa [show !![1,0,0;0,-1,0;-1,0,1] * !![1,0,(1:ℤ);0,2,-1;1,-1,5]
          * !![1,0,0;0,-1,0;-1,0,1]ᵀ = !![1,0,0;0,2,1;0,1,4] by decide] at hc)))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
      have hc := hembed.conj !![1,0,0;0,1,0;-1,0,1]
      rwa [show !![1,0,0;0,1,0;-1,0,1] * !![1,0,(1:ℤ);0,2,0;1,0,5]
          * !![1,0,0;0,1,0;-1,0,1]ᵀ = !![1,0,0;0,2,0;0,0,4] by decide] at hc)))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
      have hc := hembed.conj !![1,0,0;0,1,0;-1,0,1]
      rwa [show !![1,0,0;0,1,0;-1,0,1] * !![1,0,(1:ℤ);0,2,1;1,1,5]
          * !![1,0,0;0,1,0;-1,0,1]ᵀ = !![1,0,0;0,2,1;0,1,4] by decide] at hc)))))))
  · refine Or.inr (Or.inr (Or.inl (by
      have hc := hembed.conj !![1,0,0;0,1,0;-1,-1,1]
      rwa [show !![1,0,0;0,1,0;-1,-1,1] * !![1,0,(1:ℤ);0,2,2;1,2,5]
          * !![1,0,0;0,1,0;-1,-1,1]ᵀ = !![1,0,0;0,2,0;0,0,2] by decide] at hc)))
  · exfalso
    have hc := hpsd' ![-2, -3, 2]
    rw [hPmat] at hc
    have hc' : (0 : ℤ) ≤ evalQ (!![1,0,(1:ℤ);0,2,3;1,3,5] : Matrix (Fin 3) (Fin 3) ℤ) ![-2, -3, 2] := hc
    norm_num [evalQ, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hc'
  · exfalso
    have hc := hpsd' ![-4, 3, 2]
    rw [hPmat] at hc
    have hc' : (0 : ℤ) ≤ evalQ (!![1,0,(2:ℤ);0,2,-3;2,-3,5] : Matrix (Fin 3) (Fin 3) ℤ) ![-4, 3, 2] := hc
    norm_num [evalQ, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hc'
  · exfalso
    have hc := hpsd' ![-4, 2, 2]
    rw [hPmat] at hc
    have hc' : (0 : ℤ) ≤ evalQ (!![1,0,(2:ℤ);0,2,-2;2,-2,5] : Matrix (Fin 3) (Fin 3) ℤ) ![-4, 2, 2] := hc
    norm_num [evalQ, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hc'
  · refine Or.inl (by
      have hc := hembed.conj !![1,0,0;-2,1,1;-2,0,1]
      rwa [show !![1,0,0;-2,1,1;-2,0,1] * !![1,0,(2:ℤ);0,2,-1;2,-1,5]
          * !![1,0,0;-2,1,1;-2,0,1]ᵀ = !![1,0,0;0,1,0;0,0,1] by decide] at hc)
  · refine Or.inr (Or.inl (by
      have hc := hembed.conj !![1,0,0;-2,0,1;0,1,0]
      rwa [show !![1,0,0;-2,0,1;0,1,0] * !![1,0,(2:ℤ);0,2,0;2,0,5]
          * !![1,0,0;-2,0,1;0,1,0]ᵀ = !![1,0,0;0,1,0;0,0,2] by decide] at hc))
  · refine Or.inl (by
      have hc := hembed.conj !![1,0,0;2,1,-1;-2,0,1]
      rwa [show !![1,0,0;2,1,-1;-2,0,1] * !![1,0,(2:ℤ);0,2,1;2,1,5]
          * !![1,0,0;2,1,-1;-2,0,1]ᵀ = !![1,0,0;0,1,0;0,0,1] by decide] at hc)
  · exfalso
    have hc := hpsd' ![-4, -2, 2]
    rw [hPmat] at hc
    have hc' : (0 : ℤ) ≤ evalQ (!![1,0,(2:ℤ);0,2,2;2,2,5] : Matrix (Fin 3) (Fin 3) ℤ) ![-4, -2, 2] := hc
    norm_num [evalQ, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hc'
  · exfalso
    have hc := hpsd' ![-4, -3, 2]
    rw [hPmat] at hc
    have hc' : (0 : ℤ) ≤ evalQ (!![1,0,(2:ℤ);0,2,3;2,3,5] : Matrix (Fin 3) (Fin 3) ℤ) ![-4, -3, 2] := hc
    norm_num [evalQ, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hc'

theorem embeds_ternary {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (h1 : Represents Q 1) (h2 : Represents Q 2)
    (h3 : Represents Q 3) (h5 : Represents Q 5) :
    EmbedsGram !![1,0,0;0,1,0;0,0,1] Q ∨ EmbedsGram !![1,0,0;0,1,0;0,0,2] Q
      ∨ EmbedsGram !![1,0,0;0,1,0;0,0,3] Q
      ∨ EmbedsGram !![1,0,0;0,2,0;0,0,2] Q ∨ EmbedsGram !![1,0,0;0,2,0;0,0,3] Q
      ∨ EmbedsGram !![1,0,0;0,2,0;0,0,4] Q ∨ EmbedsGram !![1,0,0;0,2,0;0,0,5] Q
      ∨ EmbedsGram !![1,0,0;0,2,1;0,1,4] Q
      ∨ EmbedsGram !![1,0,0;0,2,1;0,1,5] Q := by
  rcases embeds_binary hs hpos h1 h2 with h | h
  · rcases embeds_ternary_of_11 hs hpos h h3 with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
  · rcases embeds_ternary_of_12 hs hpos h h5 with
      h' | h' | h' | h' | h' | h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h')))))))

lemma evalQ_diag111c (c : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,c] x
      = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + c * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma isUniversal_diag111c (c : ℤ)
    (huniv : ∀ n : ℕ, 0 < n →
      ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + c * w ^ 2 = (n : ℤ)) :
    IsUniversal !![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,c] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := huniv m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_diag111c]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  exact h

lemma univ_1111poly : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + 1 * w ^ 2 = (n : ℤ) := by
  intro n hn
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  have h' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (n : ℤ) := by
    exact_mod_cast h
  exact ⟨a, b, c, d, by linear_combination h'⟩

theorem universal_of_embeds_111 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (h : EmbedsGram !![1,0,0;0,1,0;0,0,1] Q) (h7 : Represents Q 7) :
    IsUniversal Q := by
  obtain ⟨V, hV⟩ := h
  obtain ⟨V', hblock, hlast, hbound⟩ :=
    Fifteen.escalation_step hs hpos V (t := 7) h7
  set P' := V' * Q * V'ᵀ with hP'
  have hsymm : P'.IsSymm := Fifteen.isSymm_gram hs V'
  have hpsd' : ∀ c : Fin 4 → ℤ, 0 ≤ evalQ P' c := by
    intro c
    rw [hP', Fifteen.evalQ_pullback]
    exact Fifteen.IsPositiveQ.psd hpos _
  have h00 : P' 0 0 = 1 := by have h := hblock 0 0; rw [hV] at h; simpa using h
  have h01 : P' 0 1 = 0 := by have h := hblock 0 1; rw [hV] at h; simpa using h
  have h02 : P' 0 2 = 0 := by have h := hblock 0 2; rw [hV] at h; simpa using h
  have h11 : P' 1 1 = 1 := by have h := hblock 1 1; rw [hV] at h; simpa using h
  have h12 : P' 1 2 = 0 := by have h := hblock 1 2; rw [hV] at h; simpa using h
  have h22 : P' 2 2 = 1 := by have h := hblock 2 2; rw [hV] at h; simpa using h
  have h33 : P' 3 3 = 7 := by simpa using hlast
  have ha2 : (P' 0 3) ^ 2 ≤ 7 := by
    have h := hbound 0; rw [hV] at h; simpa using h
  have hb2 : (P' 1 3) ^ 2 ≤ 7 := by
    have h := hbound 1; rw [hV] at h; simpa using h
  have hc2 : (P' 2 3) ^ 2 ≤ 7 := by
    have h := hbound 2; rw [hV] at h; simpa using h
  have hsym : ∀ i j : Fin 4, P' j i = P' i j := by
    intro i j
    have := congrArg (fun M => M i j) hsymm.eq
    simpa [Matrix.transpose_apply] using this
  set a := P' 0 3 with hadef
  set b := P' 1 3 with hbdef
  set c := P' 2 3 with hcdef
  have hPmat : P' = !![1,0,0,a; 0,1,0,b; 0,0,1,c; a,b,c,7] := by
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
  have hembed : EmbedsGram !![1,0,0,a; 0,1,0,b; 0,0,1,c; a,b,c,7] Q :=
    ⟨V', by rw [← hPmat]⟩
  have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-b,-c,1]
  have hUP : !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-b,-c,1]
      * !![1,0,0,a; 0,1,0,b; 0,0,1,c; a,b,c,7]
      * !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-b,-c,1]ᵀ
      = !![1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0, 7 - a^2 - b^2 - c^2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
      ring
  rw [hUP] at hconj

  have hk0 : 0 ≤ 7 - a ^ 2 - b ^ 2 - c ^ 2 := by
    obtain ⟨W, hW⟩ := hconj
    have h33' := congrFun (congrFun hW 3) 3
    rw [Fifteen.gram_entry] at h33'
    have hpsd2 : 0 ≤ Fifteen.bilinQ Q (W 3) (W 3) := by
      unfold Fifteen.bilinQ
      rw [← Fifteen.evalQ_eq_dot]
      exact Fifteen.IsPositiveQ.psd hpos _
    rw [h33'] at hpsd2
    simpa using hpsd2
  have hane : -2 ≤ a ∧ a ≤ 2 := by constructor <;> nlinarith [ha2]
  have hbne : -2 ≤ b ∧ b ≤ 2 := by constructor <;> nlinarith [hb2]
  have hcne : -2 ≤ c ∧ c ≤ 2 := by constructor <;> nlinarith [hc2]
  have hs7 : a ^ 2 + b ^ 2 + c ^ 2 ≠ 7 := by
    obtain ⟨ha1, ha2'⟩ := hane
    obtain ⟨hb1, hb2'⟩ := hbne
    obtain ⟨hc1, hc2'⟩ := hcne
    interval_cases a <;> interval_cases b <;> interval_cases c <;> decide
  obtain ⟨k, hk1, hk7, hembed'⟩ :
      ∃ k : ℤ, 1 ≤ k ∧ k ≤ 7 ∧
        EmbedsGram !![1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,k] Q := by
    refine ⟨7 - a ^ 2 - b ^ 2 - c ^ 2, ?_, ?_, hconj⟩
    · have hs0 : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by positivity
      have hne := hs7
      omega
    · have hs0 : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by positivity
      omega
  interval_cases k
  · exact hembed'.isUniversal (isUniversal_diag111c 1 univ_1111poly)
  · exact hembed'.isUniversal (isUniversal_diag111c 2 Ternary.univ_1112)
  · exact hembed'.isUniversal (isUniversal_diag111c 3 Ternary.univ_1113)
  · exact hembed'.isUniversal (isUniversal_diag111c 4 Ternary.univ_1114)
  · exact hembed'.isUniversal (isUniversal_diag111c 5 Ternary.univ_1115)
  · exact hembed'.isUniversal (isUniversal_diag111c 6 Ternary.univ_1116)
  · exact hembed'.isUniversal (isUniversal_diag111c 7 Ternary.univ_1117)

theorem embeds_quaternary_of_112 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (h : EmbedsGram !![1,0,0;0,1,0;0,0,2] Q) (h14 : Represents Q 14) :
    (∃ k : ℤ, 1 ≤ k ∧ k ≤ 14 ∧
      EmbedsGram !![1,0,0,0;0,1,0,0;0,0,2,0;0,0,0,k] Q) ∨
    (∃ k : ℤ, 1 ≤ k ∧ k ≤ 14 ∧ (HMod.hMod k 4) ≠ 3 ∧
      EmbedsGram !![1,0,0,0;0,1,0,0;0,0,2,1;0,0,1,k] Q) := by
  obtain ⟨V, hV⟩ := h
  obtain ⟨V', hblock, hlast, hbound⟩ :=
    Fifteen.escalation_step hs hpos V (t := 14) h14
  set P' := V' * Q * V'ᵀ with hP'
  have hsymm : P'.IsSymm := Fifteen.isSymm_gram hs V'
  have h00 : P' 0 0 = 1 := by have h := hblock 0 0; rw [hV] at h; simpa using h
  have h01 : P' 0 1 = 0 := by have h := hblock 0 1; rw [hV] at h; simpa using h
  have h02 : P' 0 2 = 0 := by have h := hblock 0 2; rw [hV] at h; simpa using h
  have h11 : P' 1 1 = 1 := by have h := hblock 1 1; rw [hV] at h; simpa using h
  have h12 : P' 1 2 = 0 := by have h := hblock 1 2; rw [hV] at h; simpa using h
  have h22 : P' 2 2 = 2 := by have h := hblock 2 2; rw [hV] at h; simpa using h
  have h33 : P' 3 3 = 14 := by simpa using hlast
  have hsym : ∀ i j : Fin 4, P' j i = P' i j := by
    intro i j
    have := congrArg (fun M => M i j) hsymm.eq
    simpa [Matrix.transpose_apply] using this
  set a := P' 0 3 with hadef
  set b := P' 1 3 with hbdef
  set c := P' 2 3 with hcdef
  have hPmat : P' = !![1,0,0,a; 0,1,0,b; 0,0,2,c; a,b,c,14] := by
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
  have hembed : EmbedsGram !![1,0,0,a; 0,1,0,b; 0,0,2,c; a,b,c,14] Q :=
    ⟨V', by rw [← hPmat]⟩
  obtain ⟨q, r, hqr, hr⟩ : ∃ q r : ℤ, c = 2 * q + r ∧ (r = 0 ∨ r = 1) :=
    ⟨c / 2, (HMod.hMod c 2), by omega, by omega⟩
  rw [hqr] at hembed
  have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-b,-q,1]
  have hUP : !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-b,-q,1]
      * !![1,0,0,a; 0,1,0,b; 0,0,2,(2*q+r); a,b,(2*q+r),14]
      * !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-b,-q,1]ᵀ
      = !![1,0,0,0; 0,1,0,0; 0,0,2,r;
          0,0,r, 14 - a^2 - b^2 - 2*q^2 - 2*q*r] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
      ring
  rw [hUP] at hconj
  have hpsd'' : ∀ v : Fin 4 → ℤ,
      0 ≤ evalQ !![1,0,0,0; 0,1,0,0; 0,0,2,r;
        0,0,r, 14 - a^2 - b^2 - 2*q^2 - 2*q*r] v := by
    obtain ⟨W, hW⟩ := hconj
    intro v
    rw [← hW, Fifteen.evalQ_pullback]
    exact Fifteen.IsPositiveQ.psd hpos _
  have hq1 : 0 ≤ q * (q + 1) := by
    rcases lt_trichotomy q 0 with h' | h' | h'
    · nlinarith
    · nlinarith
    · nlinarith
  rcases hr with rfl | rfl
  ·
    left
    have hk0 : 0 ≤ 14 - a ^ 2 - b ^ 2 - 2 * q ^ 2 - 2 * q * 0 := by
      have hval := hpsd'' ![0, 0, 0, 1]
      have hval' : (0 : ℤ) ≤ evalQ
          ((!![1,0,0,0; 0,1,0,0; 0,0,2,0;
            0,0,0, 14 - a^2 - b^2 - 2*q^2 - 2*q*0]) :
            Matrix (Fin 4) (Fin 4) ℤ) ![0, 0, 0, 1] := hval
      simp [evalQ, Fin.sum_univ_four] at hval'
      nlinarith [hval']
    have hkne : 14 - a ^ 2 - b ^ 2 - 2 * q ^ 2 - 2 * q * 0 ≠ 0 := by
      intro h0
      exact Q112_not_represents_14 (rep112 a b q 14 (by nlinarith [h0]))
    refine ⟨14 - a ^ 2 - b ^ 2 - 2 * q ^ 2 - 2 * q * 0, ?_, ?_, hconj⟩
    · rcases lt_or_eq_of_le hk0 with h' | h'
      · nlinarith [Int.add_one_le_iff.mpr h']
      · exact absurd h'.symm hkne
    · nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg q]
  ·
    right
    have hk1 : 0 ≤ 4 * (14 - a ^ 2 - b ^ 2 - 2 * q ^ 2 - 2 * q * 1) - 2 := by
      have hval := hpsd'' ![0, 0, -1, 2]
      have hval' : (0 : ℤ) ≤ evalQ
          ((!![1,0,0,0; 0,1,0,0; 0,0,2,1;
            0,0,1, 14 - a^2 - b^2 - 2*q^2 - 2*q*1]) :
            Matrix (Fin 4) (Fin 4) ℤ) ![0, 0, -1, 2] := hval
      simp [evalQ, Fin.sum_univ_four] at hval'
      nlinarith [hval']
    refine ⟨14 - a ^ 2 - b ^ 2 - 2 * q ^ 2 - 2 * q * 1, ?_, ?_, ?_, hconj⟩
    · nlinarith [hk1]
    · nlinarith [sq_nonneg a, sq_nonneg b, hq1]
    ·
      obtain ⟨t, ht⟩ := Int.even_mul_succ_self q
      rcases Int.even_or_odd a with ⟨e, he⟩ | ⟨e, he⟩ <;>
        rcases Int.even_or_odd b with ⟨f, hf⟩ | ⟨f, hf⟩
      · have h1 : 14 - a ^ 2 - b ^ 2 - 2 * q ^ 2 - 2 * q * 1
            = 14 - 4 * e ^ 2 - 4 * f ^ 2 - 4 * t := by
          linear_combination (-(a + e + e)) * he + (-(b + f + f)) * hf
            + (-2) * ht
        rw [h1]; omega
      · have h1 : 14 - a ^ 2 - b ^ 2 - 2 * q ^ 2 - 2 * q * 1
            = 14 - 4 * e ^ 2 - 4 * (f ^ 2 + f) - 1 - 4 * t := by
          linear_combination (-(a + e + e)) * he + (-(b + 2 * f + 1)) * hf
            + (-2) * ht
        rw [h1]; omega
      · have h1 : 14 - a ^ 2 - b ^ 2 - 2 * q ^ 2 - 2 * q * 1
            = 14 - 4 * (e ^ 2 + e) - 1 - 4 * f ^ 2 - 4 * t := by
          linear_combination (-(a + 2 * e + 1)) * he + (-(b + f + f)) * hf
            + (-2) * ht
        rw [h1]; omega
      · have h1 : 14 - a ^ 2 - b ^ 2 - 2 * q ^ 2 - 2 * q * 1
            = 14 - 4 * (e ^ 2 + e) - 4 * (f ^ 2 + f) - 2 - 4 * t := by
          linear_combination (-(a + 2 * e + 1)) * he + (-(b + 2 * f + 1)) * hf
            + (-2) * ht
        rw [h1]; omega

lemma evalQ_diag112c (c : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,1,0,0;0,0,2,0;0,0,0,c] x
      = x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 + c * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma isUniversal_diag112c (c : ℤ)
    (huniv : ∀ n : ℕ, 0 < n →
      ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 + c * w ^ 2 = (n : ℤ)) :
    IsUniversal !![1,0,0,0;0,1,0,0;0,0,2,0;0,0,0,c] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := huniv m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_diag112c]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  exact h

lemma univ_1121poly : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 + (1 : ℤ) * w ^ 2 = (n : ℤ) := by
  intro n hn
  obtain ⟨x, y, z, w, h⟩ := Ternary.univ_1112 n hn
  exact ⟨x, y, w, z, by linear_combination h⟩

theorem universal_of_diag112_child {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {k : ℤ} (hk1 : 1 ≤ k) (hk14 : k ≤ 14)
    (h : EmbedsGram !![1,0,0,0;0,1,0,0;0,0,2,0;0,0,0,k] Q) :
    IsUniversal Q := by
  interval_cases k
  · exact h.isUniversal (isUniversal_diag112c 1 univ_1121poly)
  · exact h.isUniversal (isUniversal_diag112c 2 Ternary.univ_1122')
  · exact h.isUniversal (isUniversal_diag112c 3
      (Ternary.univ_112_odd 3 (by norm_num) (by norm_num) (by norm_num)))
  · exact h.isUniversal (isUniversal_diag112c 4 Ternary.univ_1124)
  · exact h.isUniversal (isUniversal_diag112c 5
      (Ternary.univ_112_odd 5 (by norm_num) (by norm_num) (by norm_num)))
  · exact h.isUniversal (isUniversal_diag112c 6 Ternary.univ_1126)
  · exact h.isUniversal (isUniversal_diag112c 7
      (Ternary.univ_112_odd 7 (by norm_num) (by norm_num) (by norm_num)))
  · exact h.isUniversal (isUniversal_diag112c 8 Ternary.univ_1128)
  · exact h.isUniversal (isUniversal_diag112c 9
      (Ternary.univ_112_odd 9 (by norm_num) (by norm_num) (by norm_num)))
  · exact h.isUniversal (isUniversal_diag112c 10 Ternary.univ_11210)
  · exact h.isUniversal (isUniversal_diag112c 11
      (Ternary.univ_112_odd 11 (by norm_num) (by norm_num) (by norm_num)))
  · exact h.isUniversal (isUniversal_diag112c 12 Ternary.univ_11212)
  · exact h.isUniversal (isUniversal_diag112c 13
      (Ternary.univ_112_odd 13 (by norm_num) (by norm_num) (by norm_num)))
  · exact h.isUniversal (isUniversal_diag112c 14 Ternary.univ_11214)

theorem universal_or_cross_of_112 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (h : EmbedsGram !![1,0,0;0,1,0;0,0,2] Q) (h14 : Represents Q 14) :
    IsUniversal Q ∨ ∃ k : ℤ, 1 ≤ k ∧ k ≤ 14 ∧ (Int.emod k 4) ≠ 3 ∧
      EmbedsGram !![1,0,0,0;0,1,0,0;0,0,2,1;0,0,1,k] Q := by
  rcases embeds_quaternary_of_112 hs hpos h h14 with ⟨k, hk1, hk14, hemb⟩ | hcross
  · exact Or.inl (universal_of_diag112_child hk1 hk14 hemb)
  · exact Or.inr hcross

theorem univ_cross112 (k : ℕ) (hk1 : 1 ≤ k) (hk14 : k ≤ 14) (hk3 : (HMod.hMod k 4) ≠ 3) :
    ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
      x ^ 2 + y ^ 2 + 2 * z ^ 2 + 2 * z * w + (k : ℤ) * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hodd : (HMod.hMod n 2) = 1
      · obtain ⟨x, y, z, h⟩ := Ternary.repr112_odd n hodd
        exact ⟨x, y, z, 0, by linear_combination h⟩
      · by_cases h14 : (HMod.hMod n 16) = 14
        · have hkn : k ≤ n := by omega
          obtain ⟨u, p, q', hupq⟩ := Ternary.represents_122 (2 * (n - k) + 1)
            (by omega) (Ternary.avoids_of_mod _ (by omega) (by omega))
          have hcast : ((2 * (n - k) + 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 2 * k + 1 := by
            omega
          rw [hcast] at hupq
          obtain ⟨z, hz⟩ : ∃ z : ℤ, u = 2 * z + 1 := by
            rcases Int.even_or_odd u with ⟨e, he⟩ | ⟨e, he⟩
            · exfalso
              have h2 : 2 * (2 * e ^ 2 + p ^ 2 + q' ^ 2)
                  = 2 * (n : ℤ) - 2 * (k : ℤ) + 1 := by
                linear_combination hupq + (-(u + e + e)) * he
              omega
            · exact ⟨e, he⟩
          refine ⟨p, q', z, 1, ?_⟩
          have h2 : (2 : ℤ) * (p ^ 2 + q' ^ 2 + 2 * z ^ 2 + 2 * z * 1
              + (k : ℤ) * 1 ^ 2) = 2 * (n : ℤ) := by
            linear_combination hupq + (-(u + 2 * z + 1)) * hz
          have h3 := mul_left_cancel₀ (two_ne_zero) h2
          linear_combination h3
        · obtain ⟨x, y, z, h⟩ := Ternary.repr112_two n (by omega) h14
          exact ⟨x, y, z, 0, by linear_combination h⟩

lemma evalQ_cross112 (k : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,1,0,0;0,0,2,1;0,0,1,k] x
      = x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 2 * x 3 + k * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma isUniversal_cross112 (k : ℕ) (hk1 : 1 ≤ k) (hk14 : k ≤ 14)
    (hk3 : (Nat.mod k 4) ≠ 3) :
    IsUniversal !![1,0,0,0;0,1,0,0;0,0,2,1;0,0,1,(k : ℤ)] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := univ_cross112 k hk1 hk14 hk3 m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_cross112]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination h

theorem universal_of_embeds_112 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (h : EmbedsGram !![1,0,0;0,1,0;0,0,2] Q) (h14 : Represents Q 14) :
    IsUniversal Q := by
  rcases universal_or_cross_of_112 hs hpos h h14 with
    huniv | ⟨k, hk1, hk14, hk3, hemb⟩
  · exact huniv
  · have hkN : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
    refine hemb.isUniversal ?_
    rw [← hkN]
    exact isUniversal_cross112 k.toNat (by omega) (by omega) (by
      simp only [natRemainder_eq, intRemainder_eq] at *
      omega)

lemma evalQ_diag122c (c : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,2,0,0;0,0,2,0;0,0,0,c] x
      = x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + c * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma isUniversal_diag122c (c : ℤ)
    (huniv : ∀ n : ℕ, 0 < n →
      ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 + c * w ^ 2 = (n : ℤ)) :
    IsUniversal !![1,0,0,0;0,2,0,0;0,0,2,0;0,0,0,c] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := huniv m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_diag122c]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  exact h

theorem universal_of_diag122_child {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {k : ℤ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7)
    (h : EmbedsGram !![1,0,0,0;0,2,0,0;0,0,2,0;0,0,0,k] Q) :
    IsUniversal Q := by
  interval_cases k
  ·
    have hc := h.conj !![1,0,0,0;0,0,0,1;0,1,0,0;0,0,1,0]
    rw [show !![1,0,0,0;0,0,0,1;0,1,0,0;0,0,1,0]
        * !![1,0,0,0;0,2,0,0;0,0,2,0;0,0,0,(1:ℤ)]
        * !![1,0,0,0;0,0,0,1;0,1,0,0;0,0,1,0]ᵀ
        = !![1,0,0,0;0,1,0,0;0,0,2,0;0,0,0,2] by decide] at hc
    exact hc.isUniversal (by
      have : (!![1,0,0,0;0,1,0,0;0,0,2,0;0,0,0,2] : Matrix (Fin 4) (Fin 4) ℤ)
          = Fifteen.Q1122 := by decide
      rw [this]
      exact Fifteen.Q1122_universal)
  · exact h.isUniversal (isUniversal_diag122c 2 Ternary.univ_1222)
  · exact h.isUniversal (isUniversal_diag122c 3 Ternary.univ_1223)
  · exact h.isUniversal (isUniversal_diag122c 4 Ternary.univ_1224)
  · exact h.isUniversal (isUniversal_diag122c 5 Ternary.univ_1225)
  · exact h.isUniversal (isUniversal_diag122c 6 Ternary.univ_1226)
  · exact h.isUniversal (isUniversal_diag122c 7 Ternary.univ_1227)

theorem universal_or_cross_of_122 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (h : EmbedsGram !![1,0,0;0,2,0;0,0,2] Q) (h7 : Represents Q 7) :
    IsUniversal Q
      ∨ (∃ k : ℤ, 1 ≤ k ∧ k ≤ 7 ∧
          EmbedsGram !![1,0,0,0;0,2,0,1;0,0,2,0;0,1,0,k] Q ∧
          Represents !![1,0,0,0;0,2,0,1;0,0,2,0;0,1,0,k] (7 : ℤ))
      ∨ (∃ k : ℤ, 1 ≤ k ∧ k ≤ 7 ∧
          EmbedsGram !![1,0,0,0;0,2,0,1;0,0,2,1;0,1,1,k] Q ∧
          Represents !![1,0,0,0;0,2,0,1;0,0,2,1;0,1,1,k] (7 : ℤ)) := by
  obtain ⟨V, hV⟩ := h
  obtain ⟨V', hblock, hlast, hbound⟩ :=
    Fifteen.escalation_step hs hpos V (t := 7) h7
  set P' := V' * Q * V'ᵀ with hP'
  have hsymm : P'.IsSymm := Fifteen.isSymm_gram hs V'
  have h00 : P' 0 0 = 1 := by have h := hblock 0 0; rw [hV] at h; simpa using h
  have h01 : P' 0 1 = 0 := by have h := hblock 0 1; rw [hV] at h; simpa using h
  have h02 : P' 0 2 = 0 := by have h := hblock 0 2; rw [hV] at h; simpa using h
  have h11 : P' 1 1 = 2 := by have h := hblock 1 1; rw [hV] at h; simpa using h
  have h12 : P' 1 2 = 0 := by have h := hblock 1 2; rw [hV] at h; simpa using h
  have h22 : P' 2 2 = 2 := by have h := hblock 2 2; rw [hV] at h; simpa using h
  have h33 : P' 3 3 = 7 := by simpa using hlast
  have hsym : ∀ i j : Fin 4, P' j i = P' i j := by
    intro i j
    have := congrArg (fun M => M i j) hsymm.eq
    simpa [Matrix.transpose_apply] using this
  set a := P' 0 3 with hadef
  set b := P' 1 3 with hbdef
  set c := P' 2 3 with hcdef
  have hPmat : P' = !![1,0,0,a; 0,2,0,b; 0,0,2,c; a,b,c,7] := by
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
  have hembed : EmbedsGram !![1,0,0,a; 0,2,0,b; 0,0,2,c; a,b,c,7] Q :=
    ⟨V', by rw [← hPmat]⟩
  obtain ⟨qb, rb, hqrb, hrb⟩ : ∃ qb rb : ℤ, b = 2 * qb + rb ∧ (rb = 0 ∨ rb = 1) :=
    ⟨b / 2, (HMod.hMod b 2), by omega, by omega⟩
  obtain ⟨qc, rc, hqrc, hrc⟩ : ∃ qc rc : ℤ, c = 2 * qc + rc ∧ (rc = 0 ∨ rc = 1) :=
    ⟨c / 2, (HMod.hMod c 2), by omega, by omega⟩
  rw [hqrb, hqrc] at hembed
  have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1]
  have hUP : !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1]
      * !![1,0,0,a; 0,2,0,(2*qb+rb); 0,0,2,(2*qc+rc); a,(2*qb+rb),(2*qc+rc),7]
      * !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1]ᵀ
      = !![1,0,0,0; 0,2,0,rb; 0,0,2,rc; 0,rb,rc,
          7 - a^2 - 2*qb^2 - 2*qb*rb - 2*qc^2 - 2*qc*rc] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
      ring
  rw [hUP] at hconj
  have hpsd'' : ∀ v : Fin 4 → ℤ,
      0 ≤ evalQ !![1,0,0,0; 0,2,0,rb; 0,0,2,rc; 0,rb,rc,
        7 - a^2 - 2*qb^2 - 2*qb*rb - 2*qc^2 - 2*qc*rc] v := by
    obtain ⟨W, hW⟩ := hconj
    intro v
    rw [← hW, Fifteen.evalQ_pullback]
    exact Fifteen.IsPositiveQ.psd hpos _
  have hqb1 : 0 ≤ qb * (qb + 1) := by
    rcases lt_trichotomy qb 0 with h' | h' | h' <;> nlinarith
  have hqc1 : 0 ≤ qc * (qc + 1) := by
    rcases lt_trichotomy qc 0 with h' | h' | h' <;> nlinarith
  set K : ℤ := 7 - a^2 - 2*qb^2 - 2*qb*rb - 2*qc^2 - 2*qc*rc with hKdef
  have hK7 : K ≤ 7 := by
    rcases hrb with rfl | rfl <;> rcases hrc with rfl | rfl <;>
      nlinarith [sq_nonneg a, sq_nonneg qb, sq_nonneg qc, hqb1, hqc1]
  rcases hrb with rfl | rfl <;> rcases hrc with rfl | rfl
  ·
    left
    have hK0 : 0 ≤ K := by
      have hval := hpsd'' ![0, 0, 0, 1]
      have hval' : (0 : ℤ) ≤ evalQ
          ((!![1,0,0,0; 0,2,0,0; 0,0,2,0; 0,0,0,K]) :
            Matrix (Fin 4) (Fin 4) ℤ) ![0, 0, 0, 1] := hval
      simp [evalQ, Fin.sum_univ_four] at hval'
      linarith
    have hKne : K ≠ 0 := by
      intro h0
      refine Q122M_not_represents_7 (rep122M a qb qc 7 ?_)
      have : (7 : ℤ) - a^2 - 2*qb^2 - 2*qb*0 - 2*qc^2 - 2*qc*0 = 0 := by
        rw [← hKdef]; exact h0
      linarith
    exact universal_of_diag122_child (by omega) hK7 hconj
  ·
    right; left
    have hc2 := hconj.conj !![1,0,0,0; 0,0,1,0; 0,1,0,0; 0,0,0,1]
    have hswap : !![1,0,0,0; 0,0,1,0; 0,1,0,0; 0,0,0,1]
        * !![1,0,0,0; 0,2,0,0; 0,0,2,1; 0,0,1,K]
        * !![1,0,0,0; 0,0,1,0; 0,1,0,0; 0,0,0,1]ᵀ
        = !![1,0,0,0; 0,2,0,1; 0,0,2,0; 0,1,0,K] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    rw [hswap] at hc2
    have hK1 : 1 ≤ K := by
      have hval := hpsd'' ![0, 0, -1, 2]
      have hval' : (0 : ℤ) ≤ evalQ
          ((!![1,0,0,0; 0,2,0,0; 0,0,2,1; 0,0,1,K]) :
            Matrix (Fin 4) (Fin 4) ℤ) ![0, 0, -1, 2] := hval
      simp [evalQ, Fin.sum_univ_four] at hval'
      omega
    exact ⟨K, hK1, hK7, hc2, ![a, qc, qb, 1], by
      rw [hKdef]; simp [evalQ, Fin.sum_univ_four]; ring⟩
  ·
    right; left
    have hK1 : 1 ≤ K := by
      have hval := hpsd'' ![0, -1, 0, 2]
      have hval' : (0 : ℤ) ≤ evalQ
          ((!![1,0,0,0; 0,2,0,1; 0,0,2,0; 0,1,0,K]) :
            Matrix (Fin 4) (Fin 4) ℤ) ![0, -1, 0, 2] := hval
      simp [evalQ, Fin.sum_univ_four] at hval'
      omega
    exact ⟨K, hK1, hK7, hconj, ![a, qb, qc, 1], by
      rw [hKdef]; simp [evalQ, Fin.sum_univ_four]; ring⟩
  ·
    right; right
    have hK1 : 1 ≤ K := by
      have hval := hpsd'' ![0, -1, -1, 2]
      have hval' : (0 : ℤ) ≤ evalQ
          ((!![1,0,0,0; 0,2,0,1; 0,0,2,1; 0,1,1,K]) :
            Matrix (Fin 4) (Fin 4) ℤ) ![0, -1, -1, 2] := hval
      simp [evalQ, Fin.sum_univ_four] at hval'
      omega
    exact ⟨K, hK1, hK7, hconj, ![a, qb, qc, 1], by
      rw [hKdef]; simp [evalQ, Fin.sum_univ_four]; ring⟩

namespace Ternary

theorem repr_124_odd (u : ℕ) (hu : (HMod.hMod u 2) = 1) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 = (u : ℤ) := by
  obtain ⟨x, y, z, h⟩ := repr112_odd u hu
  rcases Int.even_or_odd x with ⟨a, rfl⟩ | ⟨a, hx⟩
  · exact ⟨y, z, a, by linear_combination h⟩
  · rcases Int.even_or_odd y with ⟨b, rfl⟩ | ⟨b, hy⟩
    · exact ⟨x, z, b, by linear_combination h⟩
    · exfalso
      have h2 : (2 : ℤ) * (2 * a ^ 2 + 2 * a + 2 * b ^ 2 + 2 * b + 1 + z ^ 2)
          = (u : ℤ) := by
        linear_combination h - (x + 2 * a + 1) * hx - (y + 2 * b + 1) * hy
      omega

theorem represents_124 (n : ℕ) (hn : 0 < n)
    (h : ∀ a b : ℕ, n ≠ 2 * (4 ^ a * (8 * b + 7))) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 = (n : ℤ) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ho
  · have hm : ∀ a b : ℕ, m ≠ 4 ^ a * (8 * b + 7) := by
      intro a b hab
      exact h a b (by omega)
    obtain ⟨x, y, z, hxyz⟩ := represents_122 m (by omega) hm
    refine ⟨2 * y, x, z, ?_⟩
    push_cast
    linear_combination (2 : ℤ) * hxyz
  · exact repr_124_odd n (Nat.odd_iff.mp ho)

end Ternary

theorem univ_crossA122 (k : ℕ) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 + 2 * y * w + (k : ℤ) * w ^ 2 = (n : ℤ) := by
  intro n hn
  by_cases hkn : k ≤ n
  · obtain ⟨X, Y, Z, hX⟩ := Ternary.repr_124_odd (2 * (n - k) + 1) (by omega)
    have hcast : ((2 * (n - k) + 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 2 * k + 1 := by
      push_cast
      omega
    rw [hcast] at hX
    obtain ⟨y, hy⟩ : ∃ y : ℤ, X = 2 * y + 1 := by
      rcases Int.even_or_odd X with ⟨e, he⟩ | ⟨e, he⟩
      · exfalso
        have h2 : (2 : ℤ) * (2 * e ^ 2 + Y ^ 2 + 2 * Z ^ 2)
            = 2 * (n : ℤ) - 2 * (k : ℤ) + 1 := by
          linear_combination hX - (X + e + e) * he
        omega
      · exact ⟨e, he⟩
    refine ⟨Y, y, Z, 1, ?_⟩
    have h2 : (2 : ℤ) * (Y ^ 2 + 2 * y ^ 2 + 2 * Z ^ 2 + 2 * y * 1
        + (k : ℤ) * 1 ^ 2) = 2 * (n : ℤ) := by
      linear_combination hX - (X + 2 * y + 1) * hy
    have h3 := mul_left_cancel₀ (two_ne_zero) h2
    linear_combination h3
  · have havoid : ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7) := by
      intro a b hab
      have h1 : 1 ≤ 4 ^ a := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 1 * (8 * b + 7) ≤ 4 ^ a * (8 * b + 7) :=
        Nat.mul_le_mul_right _ h1
      omega
    obtain ⟨x, y, z, h⟩ := Ternary.represents_122 n hn havoid
    exact ⟨x, y, z, 0, by linear_combination h⟩

lemma evalQ_crossA122 (k : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,2,0,1;0,0,2,0;0,1,0,k] x
      = x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 1 * x 3 + k * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma isUniversal_crossA122 (k : ℕ) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    IsUniversal !![1,0,0,0;0,2,0,1;0,0,2,0;0,1,0,(k : ℤ)] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := univ_crossA122 k hk1 hk7 m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_crossA122]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination h

theorem universal_of_crossA122_child {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {k : ℤ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7)
    (h : EmbedsGram !![1,0,0,0;0,2,0,1;0,0,2,0;0,1,0,k] Q) :
    IsUniversal Q := by
  have hkN : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
  refine h.isUniversal ?_
  rw [← hkN]
  exact isUniversal_crossA122 k.toNat (by omega) (by omega)

lemma crossB_shift (k n : ℕ) (hk1 : 1 ≤ k) (hn4 : 4 * (k - 1) ≤ n)
    (h : ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2
      = ((n - 4 * (k - 1) : ℕ) : ℤ)) :
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 + 2 * y * w + 2 * z * w
      + (k : ℤ) * w ^ 2 = (n : ℤ) := by
  obtain ⟨x, α, β, hx⟩ := h
  have hcast : ((n - 4 * (k - 1) : ℕ) : ℤ) = (n : ℤ) - 4 * (k : ℤ) + 4 := by
    omega
  rw [hcast] at hx
  exact ⟨x, α - 1, β - 1, 2, by linear_combination hx⟩

lemma crossB_assemble (k n : ℕ) (s t x y z : ℤ)
    (hy : s + t = 2 * y + 1) (hz : s - t = 2 * z + 1)
    (hst : s ^ 2 + t ^ 2 + x ^ 2 = (n : ℤ) - (k : ℤ) + 1) :
    ∃ X Y Z W : ℤ, X ^ 2 + 2 * Y ^ 2 + 2 * Z ^ 2 + 2 * Y * W + 2 * Z * W
      + (k : ℤ) * W ^ 2 = (n : ℤ) := by
  refine ⟨x, y, z, 1, ?_⟩
  have h2 : (2 : ℤ) * (x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 + 2 * y * 1 + 2 * z * 1
      + (k : ℤ) * 1 ^ 2) = 2 * (n : ℤ) := by
    linear_combination 2 * hst - (s + t + 2 * y + 1) * hy
      - (s - t + 2 * z + 1) * hz
  have h3 := mul_left_cancel₀ (two_ne_zero) h2
  linear_combination h3

lemma crossB_w1 (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hM4 : (HMod.hMod (n + 1 - k) 4) = 1) :
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 + 2 * y * w + 2 * z * w
      + (k : ℤ) * w ^ 2 = (n : ℤ) := by
  obtain ⟨p, q, r, hpqr⟩ := Ankeny.sum_three_squares (n + 1 - k) (by omega)
    (Ternary.avoids_of_mod _ (by omega) (by omega))
  have hcast : ((n + 1 - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) + 1 := by omega
  rw [hcast] at hpqr
  have hmod : (HMod.hMod ((n : ℤ) - (k : ℤ) + 1) 4) = 1 := by omega
  rcases Int.even_or_odd p with ⟨a, rfl⟩ | ⟨a, hp⟩
  · rcases Int.even_or_odd q with ⟨b, rfl⟩ | ⟨b, hq⟩
    · rcases Int.even_or_odd r with ⟨c, rfl⟩ | ⟨c, hr⟩
      · exfalso
        have h4 : (n : ℤ) - (k : ℤ) + 1 = 4 * (a ^ 2 + b ^ 2 + c ^ 2) := by
          linear_combination -hpqr
        omega
      ·
        exact crossB_assemble k n r (a + a) (b + b) (a + c) (c - a)
          (by omega) (by omega) (by linear_combination hpqr)
    ·
      exact crossB_assemble k n q (a + a) r (a + b) (b - a)
        (by omega) (by omega) (by linear_combination hpqr)
  · rcases Int.even_or_odd q with ⟨b, rfl⟩ | ⟨b, hq⟩
    ·
      exact crossB_assemble k n p (b + b) r (a + b) (a - b)
        (by omega) (by omega) (by linear_combination hpqr)
    · rcases Int.even_or_odd r with ⟨c, rfl⟩ | ⟨c, hr⟩
      ·
        exact crossB_assemble k n p (c + c) q (a + c) (a - c)
          (by omega) (by omega) (by linear_combination hpqr)
      · exfalso
        have h4 : (n : ℤ) - (k : ℤ) + 1
            = 4 * (a ^ 2 + a + b ^ 2 + b + c ^ 2 + c) + 3 := by
          linear_combination -hpqr + (p + 2 * a + 1) * hp
            + (q + 2 * b + 1) * hq + (r + 2 * c + 1) * hr
        omega

theorem univ_crossB122_2 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 + 2 * y * w + 2 * z * w + 2 * w ^ 2
      = (n : ℤ) := by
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
      · have h := crossB_shift 2 n (by norm_num) (by omega)
          (Ternary.represents_122 (n - 4 * (2 - 1)) (by omega)
            (Ternary.avoids_of_mod _ (by omega) (by omega)))
        simpa using h
      · obtain ⟨x, y, z, h⟩ := Ternary.represents_122 n hn
          (Ternary.avoids_of_mod n h4 h7)
        exact ⟨x, y, z, 0, by linear_combination h⟩

theorem univ_crossB122_3 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 + 2 * y * w + 2 * z * w + 3 * w ^ 2
      = (n : ℤ) := by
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
      · have h := crossB_w1 3 n (by norm_num) (by omega) (by omega)
        simpa using h
      · obtain ⟨x, y, z, h⟩ := Ternary.represents_122 n hn
          (Ternary.avoids_of_mod n h4 h7)
        exact ⟨x, y, z, 0, by linear_combination h⟩

theorem univ_crossB122_6 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 + 2 * y * w + 2 * z * w + 6 * w ^ 2
      = (n : ℤ) := by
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
      · by_cases hn7 : n = 7
        · subst hn7
          exact ⟨1, 0, 0, 1, by norm_num⟩
        · by_cases hn15 : n = 15
          · subst hn15
            exact ⟨1, 1, 1, 1, by norm_num⟩
          · have h := crossB_shift 6 n (by norm_num) (by omega)
              (Ternary.represents_122 (n - 4 * (6 - 1)) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
            simpa using h
      · obtain ⟨x, y, z, h⟩ := Ternary.represents_122 n hn
          (Ternary.avoids_of_mod n h4 h7)
        exact ⟨x, y, z, 0, by linear_combination h⟩

theorem univ_crossB122_7 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 + 2 * y * w + 2 * z * w + 7 * w ^ 2
      = (n : ℤ) := by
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
      · have h := crossB_w1 7 n (by norm_num) (by omega) (by omega)
        simpa using h
      · obtain ⟨x, y, z, h⟩ := Ternary.represents_122 n hn
          (Ternary.avoids_of_mod n h4 h7)
        exact ⟨x, y, z, 0, by linear_combination h⟩

lemma evalQ_crossB122 (k : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,2,0,1;0,0,2,1;0,1,1,k] x
      = x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 1 * x 3 + 2 * x 2 * x 3
        + k * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma isUniversal_crossB122_2 :
    IsUniversal !![1,0,0,0;0,2,0,1;0,0,2,1;0,1,1,2] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := univ_crossB122_2 m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_crossB122]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination h

lemma isUniversal_crossB122_3 :
    IsUniversal !![1,0,0,0;0,2,0,1;0,0,2,1;0,1,1,3] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := univ_crossB122_3 m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_crossB122]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination h

lemma isUniversal_crossB122_6 :
    IsUniversal !![1,0,0,0;0,2,0,1;0,0,2,1;0,1,1,6] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := univ_crossB122_6 m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_crossB122]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination h

lemma isUniversal_crossB122_7 :
    IsUniversal !![1,0,0,0;0,2,0,1;0,0,2,1;0,1,1,7] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := univ_crossB122_7 m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_crossB122]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination h

lemma crossB1_not_represents_7 :
    ¬ Represents !![1,0,0,0;0,2,0,1;0,0,2,1;0,1,1,1] (7 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_crossB122] at hv
  have h7 : ThreeSquares.IsSum3Sq 7 :=
    ⟨v 0, v 1 + v 2 + v 3, v 1 - v 2, by linear_combination hv⟩
  have h70 := ThreeSquares.not_isSum3Sq_form 0 0
  norm_num at h70
  exact h70 h7

lemma crossB4_not_represents_7 :
    ¬ Represents !![1,0,0,0;0,2,0,1;0,0,2,1;0,1,1,4] (7 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_crossB122] at hv
  have hdbl : 2 * v 0 ^ 2 + (2 * v 1 + v 3) ^ 2 + (2 * v 2 + v 3) ^ 2
      + 6 * v 3 ^ 2 = 14 := by linear_combination 2 * hv
  have hsq : v 3 ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + v 3),
      sq_nonneg (2 * v 2 + v 3)]
  have hb1 : v 3 < 2 := by nlinarith
  have hb2 : -2 < v 3 := by nlinarith
  have hw : v 3 = -1 ∨ v 3 = 0 ∨ v 3 = 1 := by omega
  rcases hw with h3 | h3 | h3 <;> rw [h3] at hdbl
  · obtain ⟨e, he⟩ := Int.even_mul_succ_self (v 1 - 1)
    obtain ⟨f, hf⟩ := Int.even_mul_succ_self (v 2 - 1)
    have hy8 : (2 * v 1 + (-1)) ^ 2 = 8 * e + 1 := by linear_combination 4 * he
    have hz8 : (2 * v 2 + (-1)) ^ 2 = 8 * f + 1 := by linear_combination 4 * hf
    rcases Int.even_or_odd (v 0) with ⟨g, hg⟩ | ⟨g, hg⟩
    · have hfin : 8 * (g ^ 2 + e + f) + 8 = 14 := by
        linear_combination hdbl - hy8 - hz8 - 2 * (v 0 + g + g) * hg
      omega
    · have hfin : 8 * (g ^ 2 + g + e + f) + 10 = 14 := by
        linear_combination hdbl - hy8 - hz8 - 2 * (v 0 + 2 * g + 1) * hg
      omega
  · have h2 : (2 : ℤ) * (v 0 ^ 2 + 2 * v 1 ^ 2 + 2 * v 2 ^ 2) = 2 * 7 := by
      linear_combination hdbl
    have h7' := mul_left_cancel₀ (two_ne_zero) h2
    exact Q122M_not_represents_7 (rep122M (v 0) (v 1) (v 2) 7 h7')
  · obtain ⟨e, he⟩ := Int.even_mul_succ_self (v 1)
    obtain ⟨f, hf⟩ := Int.even_mul_succ_self (v 2)
    have hy8 : (2 * v 1 + 1) ^ 2 = 8 * e + 1 := by linear_combination 4 * he
    have hz8 : (2 * v 2 + 1) ^ 2 = 8 * f + 1 := by linear_combination 4 * hf
    rcases Int.even_or_odd (v 0) with ⟨g, hg⟩ | ⟨g, hg⟩
    · have hfin : 8 * (g ^ 2 + e + f) + 8 = 14 := by
        linear_combination hdbl - hy8 - hz8 - 2 * (v 0 + g + g) * hg
      omega
    · have hfin : 8 * (g ^ 2 + g + e + f) + 10 = 14 := by
        linear_combination hdbl - hy8 - hz8 - 2 * (v 0 + 2 * g + 1) * hg
      omega

lemma crossB5_not_represents_7 :
    ¬ Represents !![1,0,0,0;0,2,0,1;0,0,2,1;0,1,1,5] (7 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_crossB122] at hv
  have hdbl : 2 * v 0 ^ 2 + (2 * v 1 + v 3) ^ 2 + (2 * v 2 + v 3) ^ 2
      + 8 * v 3 ^ 2 = 14 := by linear_combination 2 * hv
  have hsq : v 3 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + v 3),
      sq_nonneg (2 * v 2 + v 3)]
  have hb1 : v 3 < 2 := by nlinarith
  have hb2 : -2 < v 3 := by nlinarith
  have hw : v 3 = -1 ∨ v 3 = 0 ∨ v 3 = 1 := by omega
  rcases hw with h3 | h3 | h3 <;> rw [h3] at hdbl
  · obtain ⟨e, he⟩ := Int.even_mul_succ_self (v 1 - 1)
    obtain ⟨f, hf⟩ := Int.even_mul_succ_self (v 2 - 1)
    have hy8 : (2 * v 1 + (-1)) ^ 2 = 8 * e + 1 := by linear_combination 4 * he
    have hz8 : (2 * v 2 + (-1)) ^ 2 = 8 * f + 1 := by linear_combination 4 * hf
    rcases Int.even_or_odd (v 0) with ⟨g, hg⟩ | ⟨g, hg⟩
    · have hfin : 8 * (g ^ 2 + e + f) + 10 = 14 := by
        linear_combination hdbl - hy8 - hz8 - 2 * (v 0 + g + g) * hg
      omega
    · have hfin : 8 * (g ^ 2 + g + e + f) + 12 = 14 := by
        linear_combination hdbl - hy8 - hz8 - 2 * (v 0 + 2 * g + 1) * hg
      omega
  · have h2 : (2 : ℤ) * (v 0 ^ 2 + 2 * v 1 ^ 2 + 2 * v 2 ^ 2) = 2 * 7 := by
      linear_combination hdbl
    have h7' := mul_left_cancel₀ (two_ne_zero) h2
    exact Q122M_not_represents_7 (rep122M (v 0) (v 1) (v 2) 7 h7')
  · obtain ⟨e, he⟩ := Int.even_mul_succ_self (v 1)
    obtain ⟨f, hf⟩ := Int.even_mul_succ_self (v 2)
    have hy8 : (2 * v 1 + 1) ^ 2 = 8 * e + 1 := by linear_combination 4 * he
    have hz8 : (2 * v 2 + 1) ^ 2 = 8 * f + 1 := by linear_combination 4 * hf
    rcases Int.even_or_odd (v 0) with ⟨g, hg⟩ | ⟨g, hg⟩
    · have hfin : 8 * (g ^ 2 + e + f) + 10 = 14 := by
        linear_combination hdbl - hy8 - hz8 - 2 * (v 0 + g + g) * hg
      omega
    · have hfin : 8 * (g ^ 2 + g + e + f) + 12 = 14 := by
        linear_combination hdbl - hy8 - hz8 - 2 * (v 0 + 2 * g + 1) * hg
      omega

namespace Ternary

lemma N2_of_pair (n x a b : ℤ) (h3 : (3 : ℤ) ∣ (a - b))
    (hn : x ^ 2 + a ^ 2 + b ^ 2 = n) :
    ∃ X Y Z : ℤ, X ^ 2 + 2 * Y ^ 2 + 2 * Y * Z + 5 * Z ^ 2 = n := by
  obtain ⟨z, hz⟩ := h3
  refine ⟨x, b + z, z, ?_⟩
  linear_combination hn - (a + b + 3 * z) * hz

theorem repr_N2_of_sum3sq {n : ℤ}
    (h : ∃ r s t : ℤ, r ^ 2 + s ^ 2 + t ^ 2 = n) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 = n := by
  obtain ⟨r, s, t, hrst⟩ := h
  have hpair : ∀ x y : ℤ, (HMod.hMod x 3) ≠ 0 → (HMod.hMod y 3) ≠ 0 →
      (3 : ℤ) ∣ (x - y) ∨ (3 : ℤ) ∣ (x + y) := by
    intro x y hx hy
    have hx3 : (HMod.hMod x 3) = 1 ∨ (HMod.hMod x 3) = 2 := by omega
    have hy3 : (HMod.hMod y 3) = 1 ∨ (HMod.hMod y 3) = 2 := by omega
    rcases hx3 with h | h <;> rcases hy3 with h' | h'
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  by_cases hr0 : (HMod.hMod r 3) = 0
  · by_cases hs0 : (HMod.hMod s 3) = 0
    · exact N2_of_pair n t r s (by omega) (by linear_combination hrst)
    · by_cases ht0 : (HMod.hMod t 3) = 0
      · exact N2_of_pair n s r t (by omega) (by linear_combination hrst)
      · rcases hpair s t hs0 ht0 with hd | hd
        · exact N2_of_pair n r s t hd (by linear_combination hrst)
        · exact N2_of_pair n r s (-t) (by simpa using hd)
            (by linear_combination hrst)
  · by_cases hs0 : (HMod.hMod s 3) = 0
    · by_cases ht0 : (HMod.hMod t 3) = 0
      · exact N2_of_pair n r s t (by omega) (by linear_combination hrst)
      · rcases hpair r t hr0 ht0 with hd | hd
        · exact N2_of_pair n s r t hd (by linear_combination hrst)
        · exact N2_of_pair n s r (-t) (by simpa using hd)
            (by linear_combination hrst)
    · rcases hpair r s hr0 hs0 with hd | hd
      · exact N2_of_pair n t r s hd (by linear_combination hrst)
      · exact N2_of_pair n t r (-s) (by simpa using hd)
          (by linear_combination hrst)

theorem sum3sq_of_N2 {n : ℤ}
    (h : ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 = n) :
    ∃ r s t : ℤ, r ^ 2 + s ^ 2 + t ^ 2 = n := by
  obtain ⟨x, y, z, hxyz⟩ := h
  exact ⟨x, y + 2 * z, y - z, by linear_combination hxyz⟩

theorem represents_N2 (n : ℕ) (hn : 0 < n)
    (h : ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 = (n : ℤ) :=
  repr_N2_of_sum3sq (Ankeny.sum_three_squares n hn h)

end Ternary

lemma evalQ_N2 (x : Fin 3 → ℤ) :
    evalQ !![1,0,0;0,2,1;0,1,5] x
      = x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 1 * x 2 + 5 * x 2 ^ 2 := by
  simp [evalQ, Fin.sum_univ_three]
  ring

theorem N2_not_represents_7 :
    ¬ Represents !![1,0,0;0,2,1;0,1,5] (7 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_N2] at hv
  have h7 : ThreeSquares.IsSum3Sq 7 :=
    ⟨v 0, v 1 + 2 * v 2, v 1 - v 2, by linear_combination hv⟩
  have h70 := ThreeSquares.not_isSum3Sq_form 0 0
  norm_num at h70
  exact h70 h7

lemma evalQ_N1 (x : Fin 3 → ℤ) :
    evalQ !![1,0,0;0,2,1;0,1,4] x
      = x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 1 * x 2 + 4 * x 2 ^ 2 := by
  simp [evalQ, Fin.sum_univ_three]
  ring

theorem N1_not_represents_7 :
    ¬ Represents !![1,0,0;0,2,1;0,1,4] (7 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_N1] at hv
  have hdbl : 2 * v 0 ^ 2 + (2 * v 1 + v 2) ^ 2 + 7 * v 2 ^ 2 = 14 := by
    linear_combination 2 * hv
  have hsq : v 2 ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + v 2)]
  have hb1 : v 2 < 2 := by nlinarith
  have hb2 : -2 < v 2 := by nlinarith
  have hw : v 2 = -1 ∨ v 2 = 0 ∨ v 2 = 1 := by omega
  rcases hw with h3 | h3 | h3 <;> rw [h3] at hdbl
  · obtain ⟨e, he⟩ := Int.even_mul_succ_self (v 1 - 1)
    have hy8 : (2 * v 1 + (-1)) ^ 2 = 8 * e + 1 := by linear_combination 4 * he
    rcases Int.even_or_odd (v 0) with ⟨g, hg⟩ | ⟨g, hg⟩
    · have hfin : 8 * (g ^ 2 + e) + 8 = 14 := by
        linear_combination hdbl - hy8 - 2 * (v 0 + g + g) * hg
      omega
    · have hfin : 8 * (g ^ 2 + g + e) + 10 = 14 := by
        linear_combination hdbl - hy8 - 2 * (v 0 + 2 * g + 1) * hg
      omega
  ·
    rcases Int.even_or_odd (v 0) with ⟨g, hg⟩ | ⟨g, hg⟩
    · have hfin : 8 * g ^ 2 + 4 * v 1 ^ 2 = 14 := by
        linear_combination hdbl - 2 * (v 0 + g + g) * hg
      omega
    · rcases Int.even_or_odd (v 1) with ⟨f, hf⟩ | ⟨f, hf⟩
      · have hfin : 8 * g ^ 2 + 8 * g + 16 * f ^ 2 + 2 = 14 := by
          linear_combination hdbl - 2 * (v 0 + 2 * g + 1) * hg
            - 4 * (v 1 + f + f) * hf
        omega
      · obtain ⟨e, he⟩ := Int.even_mul_succ_self g
        have hfin : 8 * g ^ 2 + 8 * g + 16 * (f ^ 2 + f) + 6 = 14 := by
          linear_combination hdbl - 2 * (v 0 + 2 * g + 1) * hg
            - 4 * (v 1 + 2 * f + 1) * hf
        have hfin2 : 8 * (e + e) + 16 * (f ^ 2 + f) + 6 = 14 := by
          linear_combination hfin - 8 * he
        omega
  · obtain ⟨e, he⟩ := Int.even_mul_succ_self (v 1)
    have hy8 : (2 * v 1 + 1) ^ 2 = 8 * e + 1 := by linear_combination 4 * he
    rcases Int.even_or_odd (v 0) with ⟨g, hg⟩ | ⟨g, hg⟩
    · have hfin : 8 * (g ^ 2 + e) + 8 = 14 := by
        linear_combination hdbl - hy8 - 2 * (v 0 + g + g) * hg
      omega
    · have hfin : 8 * (g ^ 2 + g + e) + 10 = 14 := by
        linear_combination hdbl - hy8 - 2 * (v 0 + 2 * g + 1) * hg
      omega

namespace Ternary

lemma N2_leaf (k n u : ℕ) (w : ℤ)
    (hrep : ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 = (u : ℤ))
    (heq : (n : ℤ) = (u : ℤ) + (k : ℤ) * w ^ 2) :
    ∃ x y z v : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2
      + (k : ℤ) * v ^ 2 = (n : ℤ) := by
  obtain ⟨x, y, z, h⟩ := hrep
  exact ⟨x, y, z, w, by linear_combination h - heq⟩

end Ternary

theorem univ_N2_1 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 1 * w ^ 2 = (n : ℤ) := by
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
      · have h := Ternary.N2_leaf 1 n (n - 1) 1
          (Ternary.represents_N2 (n - 1) (by omega)
            (Ternary.avoids_of_mod _ (by omega) (by omega)))
          (by
            have hc : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
            rw [hc]; ring)
        simpa using h
      · have h := Ternary.N2_leaf 1 n n 0
          (Ternary.represents_N2 n hn (Ternary.avoids_of_mod n h4 h7))
          (by ring)
        simpa using h

theorem univ_N2_2 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 2 * w ^ 2 = (n : ℤ) := by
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
      · have h := Ternary.N2_leaf 2 n (n - 2) 1
          (Ternary.represents_N2 (n - 2) (by omega)
            (Ternary.avoids_of_mod _ (by omega) (by omega)))
          (by
            have hc : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
            rw [hc]; ring)
        simpa using h
      · have h := Ternary.N2_leaf 2 n n 0
          (Ternary.represents_N2 n hn (Ternary.avoids_of_mod n h4 h7))
          (by ring)
        simpa using h

theorem univ_N2_3 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 3 * w ^ 2 = (n : ℤ) := by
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
      · by_cases h31 : (HMod.hMod n 32) = 31
        · have h := Ternary.N2_leaf 3 n (n - 12) 2
            (Ternary.represents_N2 (n - 12) (by omega)
              (Ternary.avoids_of_mod _ (by omega) (by omega)))
            (by
              have hc : ((n - 12 : ℕ) : ℤ) = (n : ℤ) - 12 := by omega
              rw [hc]; ring)
          simpa using h
        · have havoid : ∀ a b : ℕ, n - 3 ≠ 4 ^ a * (8 * b + 7) := by
            rw [show n - 3 = 4 * ((n - 3) / 4) by omega]
            exact Ternary.avoids_four_mul _
              (Ternary.avoids_of_mod _ (by omega) (by omega))
          have h := Ternary.N2_leaf 3 n (n - 3) 1
            (Ternary.represents_N2 (n - 3) (by omega) havoid)
            (by
              have hc : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
              rw [hc]; ring)
          simpa using h
      · have h := Ternary.N2_leaf 3 n n 0
          (Ternary.represents_N2 n hn (Ternary.avoids_of_mod n h4 h7))
          (by ring)
        simpa using h

theorem univ_N2_4 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 4 * w ^ 2 = (n : ℤ) := by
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
      · have h := Ternary.N2_leaf 4 n (n - 4) 1
          (Ternary.represents_N2 (n - 4) (by omega)
            (Ternary.avoids_of_mod _ (by omega) (by omega)))
          (by
            have hc : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
            rw [hc]; ring)
        simpa using h
      · have h := Ternary.N2_leaf 4 n n 0
          (Ternary.represents_N2 n hn (Ternary.avoids_of_mod n h4 h7))
          (by ring)
        simpa using h

theorem univ_N2_5 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 5 * w ^ 2 = (n : ℤ) := by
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
      · have h := Ternary.N2_leaf 5 n (n - 5) 1
          (Ternary.represents_N2 (n - 5) (by omega)
            (Ternary.avoids_of_mod _ (by omega) (by omega)))
          (by
            have hc : ((n - 5 : ℕ) : ℤ) = (n : ℤ) - 5 := by omega
            rw [hc]; ring)
        simpa using h
      · have h := Ternary.N2_leaf 5 n n 0
          (Ternary.represents_N2 n hn (Ternary.avoids_of_mod n h4 h7))
          (by ring)
        simpa using h

theorem univ_N2_6 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 6 * w ^ 2 = (n : ℤ) := by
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
      · have h := Ternary.N2_leaf 6 n (n - 6) 1
          (Ternary.represents_N2 (n - 6) (by omega)
            (Ternary.avoids_of_mod _ (by omega) (by omega)))
          (by
            have hc : ((n - 6 : ℕ) : ℤ) = (n : ℤ) - 6 := by omega
            rw [hc]; ring)
        simpa using h
      · have h := Ternary.N2_leaf 6 n n 0
          (Ternary.represents_N2 n hn (Ternary.avoids_of_mod n h4 h7))
          (by ring)
        simpa using h

theorem univ_N2_7 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + 7 * w ^ 2 = (n : ℤ) := by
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
      · by_cases hn7 : n = 7
        · subst hn7
          exact ⟨0, 0, 0, 1, by norm_num⟩
        · by_cases hav : ∃ a b : ℕ, n - 7 = 4 ^ a * (8 * b + 7)
          · obtain ⟨a, b, hab⟩ := hav
            have hbig : 119 ≤ n := by
              match a, hab with
              | 0, hab => rw [pow_zero, one_mul] at hab; omega
              | 1, hab => rw [pow_one] at hab; omega
              | (a' + 2), hab =>
                rw [show (4 : ℕ) ^ (a' + 2) * (8 * b + 7)
                    = 16 * (4 ^ a' * (8 * b + 7)) by ring] at hab
                have h1 : 1 ≤ (4 : ℕ) ^ a' := Nat.one_le_pow _ _ (by norm_num)
                have h2 : 1 * (8 * b + 7) ≤ 4 ^ a' * (8 * b + 7) :=
                  Nat.mul_le_mul_right _ h1
                omega
            have h := Ternary.N2_leaf 7 n (n - 28) 2
              (Ternary.represents_N2 (n - 28) (by omega)
                (Ternary.avoids_of_mod _ (by omega) (by omega)))
              (by
                have hc : ((n - 28 : ℕ) : ℤ) = (n : ℤ) - 28 := by omega
                rw [hc]; ring)
            simpa using h
          · have hav' : ∀ a b : ℕ, n - 7 ≠ 4 ^ a * (8 * b + 7) :=
              fun a b hab => hav ⟨a, b, hab⟩
            have h := Ternary.N2_leaf 7 n (n - 7) 1
              (Ternary.represents_N2 (n - 7) (by omega) hav')
              (by
                have hc : ((n - 7 : ℕ) : ℤ) = (n : ℤ) - 7 := by omega
                rw [hc]; ring)
            simpa using h
      · have h := Ternary.N2_leaf 7 n n 0
          (Ternary.represents_N2 n hn (Ternary.avoids_of_mod n h4 h7))
          (by ring)
        simpa using h

lemma evalQ_diagN2 (c : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,2,1,0;0,1,5,0;0,0,0,c] x
      = x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 1 * x 2 + 5 * x 2 ^ 2 + c * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma isUniversal_diagN2 (c : ℤ)
    (huniv : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 2 * y * z + 5 * z ^ 2 + c * w ^ 2 = (n : ℤ)) :
    IsUniversal !![1,0,0,0;0,2,1,0;0,1,5,0;0,0,0,c] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := huniv m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_diagN2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  exact h

lemma N2_clear (a b c qy qz : ℤ) :
    !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qy,-qz,1]
      * !![1,0,0,a; 0,2,1,b; 0,1,5,c; a,b,c,7]
      * !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qy,-qz,1]ᵀ
      = !![1,0,0,0; 0,2,1,(b-2*qy-qz); 0,1,5,(c-qy-5*qz);
          0,(b-2*qy-qz),(c-qy-5*qz),
          7 - a^2 + 2*qy^2 + 5*qz^2 + 2*qy*qz - 2*qy*b - 2*qz*c] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
    ring

lemma N2_flip_01 (k : ℤ) :
    !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1]
      * !![1,0,0,0; 0,2,1,0; 0,1,5,-1; 0,0,-1,k]
      * !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1]ᵀ
      = !![1,0,0,0; 0,2,1,0; 0,1,5,1; 0,0,1,k] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
    ring

lemma N2_flip_02 (k : ℤ) :
    !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1]
      * !![1,0,0,0; 0,2,1,0; 0,1,5,-2; 0,0,-2,k]
      * !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1]ᵀ
      = !![1,0,0,0; 0,2,1,0; 0,1,5,2; 0,0,2,k] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
    ring

lemma N2_flip_11 (k : ℤ) :
    !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1]
      * !![1,0,0,0; 0,2,1,-1; 0,1,5,-1; 0,-1,-1,k]
      * !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1]ᵀ
      = !![1,0,0,0; 0,2,1,1; 0,1,5,1; 0,1,1,k] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
    ring

lemma N2_flip_12 (k : ℤ) :
    !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1]
      * !![1,0,0,0; 0,2,1,-1; 0,1,5,-2; 0,-1,-2,k]
      * !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1]ᵀ
      = !![1,0,0,0; 0,2,1,1; 0,1,5,2; 0,1,2,k] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
    ring

theorem universal_or_cross_of_N2 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (h : EmbedsGram !![1,0,0;0,2,1;0,1,5] Q) (h7 : Represents Q 7) :
    IsUniversal Q
      ∨ (∃ k : ℤ, 1 ≤ k ∧ k ≤ 7 ∧
          EmbedsGram !![1,0,0,0;0,2,1,0;0,1,5,1;0,0,1,k] Q ∧
          Represents !![1,0,0,0;0,2,1,0;0,1,5,1;0,0,1,k] (7 : ℤ))
      ∨ (∃ k : ℤ, 1 ≤ k ∧ k ≤ 7 ∧
          EmbedsGram !![1,0,0,0;0,2,1,0;0,1,5,2;0,0,2,k] Q ∧
          Represents !![1,0,0,0;0,2,1,0;0,1,5,2;0,0,2,k] (7 : ℤ))
      ∨ (∃ k : ℤ, 1 ≤ k ∧ k ≤ 7 ∧
          EmbedsGram !![1,0,0,0;0,2,1,1;0,1,5,1;0,1,1,k] Q ∧
          Represents !![1,0,0,0;0,2,1,1;0,1,5,1;0,1,1,k] (7 : ℤ))
      ∨ (∃ k : ℤ, 1 ≤ k ∧ k ≤ 8 ∧
          EmbedsGram !![1,0,0,0;0,2,1,1;0,1,5,2;0,1,2,k] Q ∧
          Represents !![1,0,0,0;0,2,1,1;0,1,5,2;0,1,2,k] (7 : ℤ)) := by
  obtain ⟨V, hV⟩ := h
  obtain ⟨V', hblock, hlast, hbound⟩ :=
    Fifteen.escalation_step hs hpos V (t := 7) h7
  set P' := V' * Q * V'ᵀ with hP'
  have hsymm : P'.IsSymm := Fifteen.isSymm_gram hs V'
  have h00 : P' 0 0 = 1 := by have h := hblock 0 0; rw [hV] at h; simpa using h
  have h01 : P' 0 1 = 0 := by have h := hblock 0 1; rw [hV] at h; simpa using h
  have h02 : P' 0 2 = 0 := by have h := hblock 0 2; rw [hV] at h; simpa using h
  have h11 : P' 1 1 = 2 := by have h := hblock 1 1; rw [hV] at h; simpa using h
  have h12 : P' 1 2 = 1 := by have h := hblock 1 2; rw [hV] at h; simpa using h
  have h22 : P' 2 2 = 5 := by have h := hblock 2 2; rw [hV] at h; simpa using h
  have h33 : P' 3 3 = 7 := by simpa using hlast
  have hsym : ∀ i j : Fin 4, P' j i = P' i j := by
    intro i j
    have := congrArg (fun M => M i j) hsymm.eq
    simpa [Matrix.transpose_apply] using this
  set a := P' 0 3 with hadef
  set b := P' 1 3 with hbdef
  set c := P' 2 3 with hcdef
  have hPmat : P' = !![1,0,0,a; 0,2,1,b; 0,1,5,c; a,b,c,7] := by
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
  have hembed : EmbedsGram !![1,0,0,a; 0,2,1,b; 0,1,5,c; a,b,c,7] Q :=
    ⟨V', by rw [← hPmat]⟩
  clear hPmat hsym h00 h01 h02 h11 h12 h22 h33 hbound hlast hblock
  obtain ⟨a, b, c, hembed⟩ : ∃ x y z : ℤ,
      EmbedsGram !![1,0,0,x; 0,2,1,y; 0,1,5,z; x,y,z,7] Q :=
    ⟨a, b, c, hembed⟩
  have hχ : (HMod.hMod (5*b - c) 9) = 0 ∨ (HMod.hMod (5*b - c) 9) = 1 ∨ (HMod.hMod (5*b - c) 9) = 2 ∨
      (HMod.hMod (5*b - c) 9) = 3 ∨ (HMod.hMod (5*b - c) 9) = 4 ∨ (HMod.hMod (5*b - c) 9) = 5 ∨
      (HMod.hMod (5*b - c) 9) = 6 ∨ (HMod.hMod (5*b - c) 9) = 7 ∨ (HMod.hMod (5*b - c) 9) = 8 := by
    omega
  rcases hχ with hχ | hχ | hχ | hχ | hχ | hχ | hχ | hχ | hχ
  ·
    obtain ⟨m, hm⟩ : (9:ℤ) ∣ 5*b - c := by omega
    obtain ⟨m₂, hm₂⟩ : ∃ q : ℤ, q = b - 2*m := ⟨b - 2*m, rfl⟩
    have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-m,-m₂,1]
    rw [N2_clear] at hconj
    have hb0 : b - 2*m - m₂ = 0 := by omega
    have hc0 : c - m - 5*m₂ = 0 := by omega
    rw [hb0, hc0] at hconj
    set K := 7 - a^2 + 2*m^2 + 5*m₂^2 + 2*m*m₂ - 2*m*b - 2*m₂*c with hKdef
    have hKalt : K = 7 - a^2 - (2*m^2 + 2*m*m₂ + 5*m₂^2) := by
      rw [hKdef]
      linear_combination (-2*m) * hb0 + (-2*m₂) * hc0
    have hpsd'' : ∀ v : Fin 4 → ℤ,
        0 ≤ evalQ !![1,0,0,0;0,2,1,0;0,1,5,0;0,0,0,K] v := by
      obtain ⟨W, hW⟩ := hconj
      intro v
      rw [← hW, Fifteen.evalQ_pullback]
      exact Fifteen.IsPositiveQ.psd hpos _
    have hK0 : 0 ≤ K := by
      have hval := hpsd'' ![0, 0, 0, 1]
      have hval' : (0:ℤ) ≤ evalQ
          ((!![1,0,0,0;0,2,1,0;0,1,5,0;0,0,0,K]) :
            Matrix (Fin 4) (Fin 4) ℤ) ![0, 0, 0, 1] := hval
      simp [evalQ, Fin.sum_univ_four] at hval'
      omega
    have hK7 : K ≤ 7 := by
      rw [hKalt]
      nlinarith [sq_nonneg a, sq_nonneg (2*m + m₂), sq_nonneg m₂]
    have hrep7C : Represents !![1,0,0,0;0,2,1,0;0,1,5,0;0,0,0,K] (7:ℤ) := by
      refine ⟨![a, m, m₂, 1], ?_⟩
      rw [hKalt]
      simp [evalQ, Fin.sum_univ_four]
      ring
    have hKne : K ≠ 0 := by
      intro h0
      rw [h0] at hrep7C
      obtain ⟨v, hv⟩ := hrep7C
      rw [evalQ_diagN2] at hv
      refine N2_not_represents_7 ⟨![v 0, v 1, v 2], ?_⟩
      rw [evalQ_N2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      linear_combination hv
    have hK1 : 1 ≤ K := by omega
    left
    interval_cases K
    · exact hconj.isUniversal (isUniversal_diagN2 1 univ_N2_1)
    · exact hconj.isUniversal (isUniversal_diagN2 2 univ_N2_2)
    · exact hconj.isUniversal (isUniversal_diagN2 3 univ_N2_3)
    · exact hconj.isUniversal (isUniversal_diagN2 4 univ_N2_4)
    · exact hconj.isUniversal (isUniversal_diagN2 5 univ_N2_5)
    · exact hconj.isUniversal (isUniversal_diagN2 6 univ_N2_6)
    · exact hconj.isUniversal (isUniversal_diagN2 7 univ_N2_7)
  ·
    obtain ⟨m, hm⟩ : (9:ℤ) ∣ 5*b - c - 1 := by omega
    obtain ⟨m₂, hm₂⟩ : ∃ q : ℤ, q = b - 2*m := ⟨b - 2*m, rfl⟩
    have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-m,-m₂,1]
    rw [N2_clear] at hconj
    have hb0 : b - 2*m - m₂ = 0 := by omega
    have hc0 : c - m - 5*m₂ = -1 := by omega
    rw [hb0, hc0] at hconj
    set K := 7 - a^2 + 2*m^2 + 5*m₂^2 + 2*m*m₂ - 2*m*b - 2*m₂*c with hKdef
    have hconj2 := hconj.conj !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1]
    rw [N2_flip_01] at hconj2
    have hKalt : K = 7 - a^2 - (2*m^2 + 2*m*m₂ + 5*m₂^2 - 2*m₂) := by
      rw [hKdef]
      linear_combination (-2*m) * hb0 + (-2*m₂) * hc0
    have hpsd'' : ∀ v : Fin 4 → ℤ, 0 ≤ evalQ !![1,0,0,0;0,2,1,0;0,1,5,1;0,0,1,K] v := by
      obtain ⟨W, hW⟩ := hconj2
      intro v
      rw [← hW, Fifteen.evalQ_pullback]
      exact Fifteen.IsPositiveQ.psd hpos _
    have hK1 : 1 ≤ K := by
      have hval := hpsd'' ![0, 0, -1, 5]
      have hval' : (0:ℤ) ≤ evalQ ((!![1,0,0,0;0,2,1,0;0,1,5,1;0,0,1,K]) : Matrix (Fin 4) (Fin 4) ℤ) ![0, 0, -1, 5] := hval
      simp [evalQ, Fin.sum_univ_four] at hval'
      omega
    have h18 : (-4:ℤ) ≤ 18 * (2*m^2 + 2*m*m₂ + 5*m₂^2 - 2*m₂) := by
      nlinarith [sq_nonneg (2*m + m₂), sq_nonneg (9*m₂ - 2)]
    have hbr : (0:ℤ) ≤ 2*m^2 + 2*m*m₂ + 5*m₂^2 - 2*m₂ := by
      by_contra hneg
      have h1 := Int.lt_iff_add_one_le.mp (Int.not_le.mp hneg)
      linarith
    have hK7 : K ≤ 7 := by
      rw [hKalt]
      nlinarith [sq_nonneg a, hbr]
    have hrep7C : Represents !![1,0,0,0;0,2,1,0;0,1,5,1;0,0,1,K] (7:ℤ) := by
      refine ⟨![a, -m, -m₂, 1], ?_⟩
      rw [hKalt]
      simp [evalQ, Fin.sum_univ_four]
      ring
    exact Or.inr (Or.inl ⟨K, hK1, hK7, hconj2, hrep7C⟩)
  ·
    obtain ⟨m, hm⟩ : (9:ℤ) ∣ 5*b - c - 2 := by omega
    obtain ⟨m₂, hm₂⟩ : ∃ q : ℤ, q = b - 2*m := ⟨b - 2*m, rfl⟩
    have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-m,-m₂,1]
    rw [N2_clear] at hconj
    have hb0 : b - 2*m - m₂ = 0 := by omega
    have hc0 : c - m - 5*m₂ = -2 := by omega
    rw [hb0, hc0] at hconj
    set K := 7 - a^2 + 2*m^2 + 5*m₂^2 + 2*m*m₂ - 2*m*b - 2*m₂*c with hKdef
    have hconj2 := hconj.conj !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1]
    rw [N2_flip_02] at hconj2
    have hKalt : K = 7 - a^2 - (2*m^2 + 2*m*m₂ + 5*m₂^2 - 4*m₂) := by
      rw [hKdef]
      linear_combination (-2*m) * hb0 + (-2*m₂) * hc0
    have hpsd'' : ∀ v : Fin 4 → ℤ, 0 ≤ evalQ !![1,0,0,0;0,2,1,0;0,1,5,2;0,0,2,K] v := by
      obtain ⟨W, hW⟩ := hconj2
      intro v
      rw [← hW, Fifteen.evalQ_pullback]
      exact Fifteen.IsPositiveQ.psd hpos _
    have hK1 : 1 ≤ K := by
      have hval := hpsd'' ![0, 0, -2, 5]
      have hval' : (0:ℤ) ≤ evalQ ((!![1,0,0,0;0,2,1,0;0,1,5,2;0,0,2,K]) : Matrix (Fin 4) (Fin 4) ℤ) ![0, 0, -2, 5] := hval
      simp [evalQ, Fin.sum_univ_four] at hval'
      omega
    have h18 : (-16:ℤ) ≤ 18 * (2*m^2 + 2*m*m₂ + 5*m₂^2 - 4*m₂) := by
      nlinarith [sq_nonneg (2*m + m₂), sq_nonneg (9*m₂ - 4)]
    have hbr : (0:ℤ) ≤ 2*m^2 + 2*m*m₂ + 5*m₂^2 - 4*m₂ := by
      by_contra hneg
      have h1 := Int.lt_iff_add_one_le.mp (Int.not_le.mp hneg)
      linarith
    have hK7 : K ≤ 7 := by
      rw [hKalt]
      nlinarith [sq_nonneg a, hbr]
    have hrep7C : Represents !![1,0,0,0;0,2,1,0;0,1,5,2;0,0,2,K] (7:ℤ) := by
      refine ⟨![a, -m, -m₂, 1], ?_⟩
      rw [hKalt]
      simp [evalQ, Fin.sum_univ_four]
      ring
    exact Or.inr (Or.inr (Or.inl ⟨K, hK1, hK7, hconj2, hrep7C⟩))
  ·
    obtain ⟨m, hm⟩ : (9:ℤ) ∣ 5*b - c - 3 := by omega
    obtain ⟨m₂, hm₂⟩ : ∃ q : ℤ, q = b - 1 - 2*m := ⟨b - 1 - 2*m, rfl⟩
    have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-m,-m₂,1]
    rw [N2_clear] at hconj
    have hb0 : b - 2*m - m₂ = 1 := by omega
    have hc0 : c - m - 5*m₂ = 2 := by omega
    rw [hb0, hc0] at hconj
    set K := 7 - a^2 + 2*m^2 + 5*m₂^2 + 2*m*m₂ - 2*m*b - 2*m₂*c with hKdef
    have hKalt : K = 7 - a^2 - (2*m^2 + 2*m*m₂ + 5*m₂^2 + 2*m + 4*m₂) := by
      rw [hKdef]
      linear_combination (-2*m) * hb0 + (-2*m₂) * hc0
    have hpsd'' : ∀ v : Fin 4 → ℤ, 0 ≤ evalQ !![1,0,0,0;0,2,1,1;0,1,5,2;0,1,2,K] v := by
      obtain ⟨W, hW⟩ := hconj
      intro v
      rw [← hW, Fifteen.evalQ_pullback]
      exact Fifteen.IsPositiveQ.psd hpos _
    have hK1 : 1 ≤ K := by
      have hval := hpsd'' ![0, 0, -1, 2]
      have hval' : (0:ℤ) ≤ evalQ ((!![1,0,0,0;0,2,1,1;0,1,5,2;0,1,2,K]) : Matrix (Fin 4) (Fin 4) ℤ) ![0, 0, -1, 2] := hval
      simp [evalQ, Fin.sum_univ_four] at hval'
      omega
    have h18 : (-18:ℤ) ≤ 18 * (2*m^2 + 2*m*m₂ + 5*m₂^2 + 2*m + 4*m₂) := by
      nlinarith [sq_nonneg (2*m + m₂ + 1), sq_nonneg (9*m₂ + 3)]
    have hbr : (-1:ℤ) ≤ 2*m^2 + 2*m*m₂ + 5*m₂^2 + 2*m + 4*m₂ := by
      by_contra hneg
      have h1 := Int.lt_iff_add_one_le.mp (Int.not_le.mp hneg)
      linarith
    have hK7 : K ≤ 8 := by
      rw [hKalt]
      nlinarith [sq_nonneg a, hbr]
    have hrep7C : Represents !![1,0,0,0;0,2,1,1;0,1,5,2;0,1,2,K] (7:ℤ) := by
      refine ⟨![a, m, m₂, 1], ?_⟩
      rw [hKalt]
      simp [evalQ, Fin.sum_univ_four]
      ring
    exact Or.inr (Or.inr (Or.inr (Or.inr (⟨K, hK1, hK7, hconj, hrep7C⟩))))
  ·
    obtain ⟨m, hm⟩ : (9:ℤ) ∣ 5*b - c - 4 := by omega
    obtain ⟨m₂, hm₂⟩ : ∃ q : ℤ, q = b - 1 - 2*m := ⟨b - 1 - 2*m, rfl⟩
    have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-m,-m₂,1]
    rw [N2_clear] at hconj
    have hb0 : b - 2*m - m₂ = 1 := by omega
    have hc0 : c - m - 5*m₂ = 1 := by omega
    rw [hb0, hc0] at hconj
    set K := 7 - a^2 + 2*m^2 + 5*m₂^2 + 2*m*m₂ - 2*m*b - 2*m₂*c with hKdef
    have hKalt : K = 7 - a^2 - (2*m^2 + 2*m*m₂ + 5*m₂^2 + 2*m + 2*m₂) := by
      rw [hKdef]
      linear_combination (-2*m) * hb0 + (-2*m₂) * hc0
    have hpsd'' : ∀ v : Fin 4 → ℤ, 0 ≤ evalQ !![1,0,0,0;0,2,1,1;0,1,5,1;0,1,1,K] v := by
      obtain ⟨W, hW⟩ := hconj
      intro v
      rw [← hW, Fifteen.evalQ_pullback]
      exact Fifteen.IsPositiveQ.psd hpos _
    have hK1 : 1 ≤ K := by
      have hval := hpsd'' ![0, -1, 0, 2]
      have hval' : (0:ℤ) ≤ evalQ ((!![1,0,0,0;0,2,1,1;0,1,5,1;0,1,1,K]) : Matrix (Fin 4) (Fin 4) ℤ) ![0, -1, 0, 2] := hval
      simp [evalQ, Fin.sum_univ_four] at hval'
      omega
    have h18 : (-10:ℤ) ≤ 18 * (2*m^2 + 2*m*m₂ + 5*m₂^2 + 2*m + 2*m₂) := by
      nlinarith [sq_nonneg (2*m + m₂ + 1), sq_nonneg (9*m₂ + 1)]
    have hbr : (0:ℤ) ≤ 2*m^2 + 2*m*m₂ + 5*m₂^2 + 2*m + 2*m₂ := by
      by_contra hneg
      have h1 := Int.lt_iff_add_one_le.mp (Int.not_le.mp hneg)
      linarith
    have hK7 : K ≤ 7 := by
      rw [hKalt]
      nlinarith [sq_nonneg a, hbr]
    have hrep7C : Represents !![1,0,0,0;0,2,1,1;0,1,5,1;0,1,1,K] (7:ℤ) := by
      refine ⟨![a, m, m₂, 1], ?_⟩
      rw [hKalt]
      simp [evalQ, Fin.sum_univ_four]
      ring
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨K, hK1, hK7, hconj, hrep7C⟩)))
  ·
    obtain ⟨m, hm⟩ : (9:ℤ) ∣ 5*b - c + 4 := by omega
    obtain ⟨m₂, hm₂⟩ : ∃ q : ℤ, q = b + 1 - 2*m := ⟨b + 1 - 2*m, rfl⟩
    have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-m,-m₂,1]
    rw [N2_clear] at hconj
    have hb0 : b - 2*m - m₂ = -1 := by omega
    have hc0 : c - m - 5*m₂ = -1 := by omega
    rw [hb0, hc0] at hconj
    set K := 7 - a^2 + 2*m^2 + 5*m₂^2 + 2*m*m₂ - 2*m*b - 2*m₂*c with hKdef
    have hconj2 := hconj.conj !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1]
    rw [N2_flip_11] at hconj2
    have hKalt : K = 7 - a^2 - (2*m^2 + 2*m*m₂ + 5*m₂^2 - 2*m - 2*m₂) := by
      rw [hKdef]
      linear_combination (-2*m) * hb0 + (-2*m₂) * hc0
    have hpsd'' : ∀ v : Fin 4 → ℤ, 0 ≤ evalQ !![1,0,0,0;0,2,1,1;0,1,5,1;0,1,1,K] v := by
      obtain ⟨W, hW⟩ := hconj2
      intro v
      rw [← hW, Fifteen.evalQ_pullback]
      exact Fifteen.IsPositiveQ.psd hpos _
    have hK1 : 1 ≤ K := by
      have hval := hpsd'' ![0, -1, 0, 2]
      have hval' : (0:ℤ) ≤ evalQ ((!![1,0,0,0;0,2,1,1;0,1,5,1;0,1,1,K]) : Matrix (Fin 4) (Fin 4) ℤ) ![0, -1, 0, 2] := hval
      simp [evalQ, Fin.sum_univ_four] at hval'
      omega
    have h18 : (-10:ℤ) ≤ 18 * (2*m^2 + 2*m*m₂ + 5*m₂^2 - 2*m - 2*m₂) := by
      nlinarith [sq_nonneg (2*m + m₂ - 1), sq_nonneg (9*m₂ - 1)]
    have hbr : (0:ℤ) ≤ 2*m^2 + 2*m*m₂ + 5*m₂^2 - 2*m - 2*m₂ := by
      by_contra hneg
      have h1 := Int.lt_iff_add_one_le.mp (Int.not_le.mp hneg)
      linarith
    have hK7 : K ≤ 7 := by
      rw [hKalt]
      nlinarith [sq_nonneg a, hbr]
    have hrep7C : Represents !![1,0,0,0;0,2,1,1;0,1,5,1;0,1,1,K] (7:ℤ) := by
      refine ⟨![a, -m, -m₂, 1], ?_⟩
      rw [hKalt]
      simp [evalQ, Fin.sum_univ_four]
      ring
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨K, hK1, hK7, hconj2, hrep7C⟩)))
  ·
    obtain ⟨m, hm⟩ : (9:ℤ) ∣ 5*b - c + 3 := by omega
    obtain ⟨m₂, hm₂⟩ : ∃ q : ℤ, q = b + 1 - 2*m := ⟨b + 1 - 2*m, rfl⟩
    have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-m,-m₂,1]
    rw [N2_clear] at hconj
    have hb0 : b - 2*m - m₂ = -1 := by omega
    have hc0 : c - m - 5*m₂ = -2 := by omega
    rw [hb0, hc0] at hconj
    set K := 7 - a^2 + 2*m^2 + 5*m₂^2 + 2*m*m₂ - 2*m*b - 2*m₂*c with hKdef
    have hconj2 := hconj.conj !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1]
    rw [N2_flip_12] at hconj2
    have hKalt : K = 7 - a^2 - (2*m^2 + 2*m*m₂ + 5*m₂^2 - 2*m - 4*m₂) := by
      rw [hKdef]
      linear_combination (-2*m) * hb0 + (-2*m₂) * hc0
    have hpsd'' : ∀ v : Fin 4 → ℤ, 0 ≤ evalQ !![1,0,0,0;0,2,1,1;0,1,5,2;0,1,2,K] v := by
      obtain ⟨W, hW⟩ := hconj2
      intro v
      rw [← hW, Fifteen.evalQ_pullback]
      exact Fifteen.IsPositiveQ.psd hpos _
    have hK1 : 1 ≤ K := by
      have hval := hpsd'' ![0, 0, -1, 2]
      have hval' : (0:ℤ) ≤ evalQ ((!![1,0,0,0;0,2,1,1;0,1,5,2;0,1,2,K]) : Matrix (Fin 4) (Fin 4) ℤ) ![0, 0, -1, 2] := hval
      simp [evalQ, Fin.sum_univ_four] at hval'
      omega
    have h18 : (-18:ℤ) ≤ 18 * (2*m^2 + 2*m*m₂ + 5*m₂^2 - 2*m - 4*m₂) := by
      nlinarith [sq_nonneg (2*m + m₂ - 1), sq_nonneg (9*m₂ - 3)]
    have hbr : (-1:ℤ) ≤ 2*m^2 + 2*m*m₂ + 5*m₂^2 - 2*m - 4*m₂ := by
      by_contra hneg
      have h1 := Int.lt_iff_add_one_le.mp (Int.not_le.mp hneg)
      linarith
    have hK7 : K ≤ 8 := by
      rw [hKalt]
      nlinarith [sq_nonneg a, hbr]
    have hrep7C : Represents !![1,0,0,0;0,2,1,1;0,1,5,2;0,1,2,K] (7:ℤ) := by
      refine ⟨![a, -m, -m₂, 1], ?_⟩
      rw [hKalt]
      simp [evalQ, Fin.sum_univ_four]
      ring
    exact Or.inr (Or.inr (Or.inr (Or.inr (⟨K, hK1, hK7, hconj2, hrep7C⟩))))
  ·
    obtain ⟨m, hm⟩ : (9:ℤ) ∣ 5*b - c + 2 := by omega
    obtain ⟨m₂, hm₂⟩ : ∃ q : ℤ, q = b - 2*m := ⟨b - 2*m, rfl⟩
    have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-m,-m₂,1]
    rw [N2_clear] at hconj
    have hb0 : b - 2*m - m₂ = 0 := by omega
    have hc0 : c - m - 5*m₂ = 2 := by omega
    rw [hb0, hc0] at hconj
    set K := 7 - a^2 + 2*m^2 + 5*m₂^2 + 2*m*m₂ - 2*m*b - 2*m₂*c with hKdef
    have hKalt : K = 7 - a^2 - (2*m^2 + 2*m*m₂ + 5*m₂^2 + 4*m₂) := by
      rw [hKdef]
      linear_combination (-2*m) * hb0 + (-2*m₂) * hc0
    have hpsd'' : ∀ v : Fin 4 → ℤ, 0 ≤ evalQ !![1,0,0,0;0,2,1,0;0,1,5,2;0,0,2,K] v := by
      obtain ⟨W, hW⟩ := hconj
      intro v
      rw [← hW, Fifteen.evalQ_pullback]
      exact Fifteen.IsPositiveQ.psd hpos _
    have hK1 : 1 ≤ K := by
      have hval := hpsd'' ![0, 0, -2, 5]
      have hval' : (0:ℤ) ≤ evalQ ((!![1,0,0,0;0,2,1,0;0,1,5,2;0,0,2,K]) : Matrix (Fin 4) (Fin 4) ℤ) ![0, 0, -2, 5] := hval
      simp [evalQ, Fin.sum_univ_four] at hval'
      omega
    have h18 : (-16:ℤ) ≤ 18 * (2*m^2 + 2*m*m₂ + 5*m₂^2 + 4*m₂) := by
      nlinarith [sq_nonneg (2*m + m₂), sq_nonneg (9*m₂ + 4)]
    have hbr : (0:ℤ) ≤ 2*m^2 + 2*m*m₂ + 5*m₂^2 + 4*m₂ := by
      by_contra hneg
      have h1 := Int.lt_iff_add_one_le.mp (Int.not_le.mp hneg)
      linarith
    have hK7 : K ≤ 7 := by
      rw [hKalt]
      nlinarith [sq_nonneg a, hbr]
    have hrep7C : Represents !![1,0,0,0;0,2,1,0;0,1,5,2;0,0,2,K] (7:ℤ) := by
      refine ⟨![a, m, m₂, 1], ?_⟩
      rw [hKalt]
      simp [evalQ, Fin.sum_univ_four]
      ring
    exact Or.inr (Or.inr (Or.inl ⟨K, hK1, hK7, hconj, hrep7C⟩))
  ·
    obtain ⟨m, hm⟩ : (9:ℤ) ∣ 5*b - c + 1 := by omega
    obtain ⟨m₂, hm₂⟩ : ∃ q : ℤ, q = b - 2*m := ⟨b - 2*m, rfl⟩
    have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-m,-m₂,1]
    rw [N2_clear] at hconj
    have hb0 : b - 2*m - m₂ = 0 := by omega
    have hc0 : c - m - 5*m₂ = 1 := by omega
    rw [hb0, hc0] at hconj
    set K := 7 - a^2 + 2*m^2 + 5*m₂^2 + 2*m*m₂ - 2*m*b - 2*m₂*c with hKdef
    have hKalt : K = 7 - a^2 - (2*m^2 + 2*m*m₂ + 5*m₂^2 + 2*m₂) := by
      rw [hKdef]
      linear_combination (-2*m) * hb0 + (-2*m₂) * hc0
    have hpsd'' : ∀ v : Fin 4 → ℤ, 0 ≤ evalQ !![1,0,0,0;0,2,1,0;0,1,5,1;0,0,1,K] v := by
      obtain ⟨W, hW⟩ := hconj
      intro v
      rw [← hW, Fifteen.evalQ_pullback]
      exact Fifteen.IsPositiveQ.psd hpos _
    have hK1 : 1 ≤ K := by
      have hval := hpsd'' ![0, 0, -1, 5]
      have hval' : (0:ℤ) ≤ evalQ ((!![1,0,0,0;0,2,1,0;0,1,5,1;0,0,1,K]) : Matrix (Fin 4) (Fin 4) ℤ) ![0, 0, -1, 5] := hval
      simp [evalQ, Fin.sum_univ_four] at hval'
      omega
    have h18 : (-4:ℤ) ≤ 18 * (2*m^2 + 2*m*m₂ + 5*m₂^2 + 2*m₂) := by
      nlinarith [sq_nonneg (2*m + m₂), sq_nonneg (9*m₂ + 2)]
    have hbr : (0:ℤ) ≤ 2*m^2 + 2*m*m₂ + 5*m₂^2 + 2*m₂ := by
      by_contra hneg
      have h1 := Int.lt_iff_add_one_le.mp (Int.not_le.mp hneg)
      linarith
    have hK7 : K ≤ 7 := by
      rw [hKalt]
      nlinarith [sq_nonneg a, hbr]
    have hrep7C : Represents !![1,0,0,0;0,2,1,0;0,1,5,1;0,0,1,K] (7:ℤ) := by
      refine ⟨![a, m, m₂, 1], ?_⟩
      rw [hKalt]
      simp [evalQ, Fin.sum_univ_four]
      ring
    exact Or.inr (Or.inl ⟨K, hK1, hK7, hconj, hrep7C⟩)

theorem EmbedsGram.represents {d n : ℕ} {P : Matrix (Fin d) (Fin d) ℤ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (h : EmbedsGram P Q) {v : ℤ}
    (hv : Represents P v) : Represents Q v := by
  obtain ⟨V, hV⟩ := h
  exact Fifteen.represents_of_gram V hV hv

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen
