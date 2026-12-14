import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Remainders

/- Adapted for the Goldbach task from Kenta Kitamura, Conway-Schneeberger Fifteen Theorem, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c. Copyright 2026 Kenta Kitamura. Apache License 2.0. -/
/- The matrix definitions are adapted from the lean-eval benchmark, copyright 2026 LEAN FRO, LLC. Apache License 2.0. -/

namespace LeanEval
namespace NumberTheory
namespace ConwaySchneebergerFifteenProblem

def evalQ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, Q i j * x i * x j

def IsPositiveQ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ x : Fin n → ℤ, x ≠ 0 → 0 < evalQ Q x

def Represents {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (m : ℤ) : Prop :=
  ∃ x : Fin n → ℤ, evalQ Q x = m

def IsUniversal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ m : ℕ, 0 < m → Represents Q (m : ℤ)

end ConwaySchneebergerFifteenProblem
end NumberTheory
end LeanEval

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

open Matrix

theorem evalQ_eq_dot {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
    evalQ Q x = x ⬝ᵥ Q *ᵥ x := by
  simp only [evalQ, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem evalQ_pullback {d n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (V : Matrix (Fin d) (Fin n) ℤ) (c : Fin d → ℤ) :
    evalQ (V * Q * Vᵀ) c = evalQ Q (c ᵥ* V) := by
  rw [evalQ_eq_dot, evalQ_eq_dot, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_transpose, dotProduct_mulVec]

theorem represents_of_gram {d n : ℕ} {P : Matrix (Fin d) (Fin d) ℤ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (V : Matrix (Fin d) (Fin n) ℤ)
    (hV : V * Q * Vᵀ = P) {m : ℤ} (h : Represents P m) : Represents Q m := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c ᵥ* V, by rw [← evalQ_pullback Q V c, hV, hc]⟩

theorem isUniversal_of_gram {d n : ℕ} {P : Matrix (Fin d) (Fin d) ℤ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (V : Matrix (Fin d) (Fin n) ℤ)
    (hV : V * Q * Vᵀ = P) (h : IsUniversal P) : IsUniversal Q :=
  fun m hm => represents_of_gram V hV (h m hm)

theorem isSymm_gram {d n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} (hs : Q.IsSymm)
    (V : Matrix (Fin d) (Fin n) ℤ) : (V * Q * Vᵀ).IsSymm := by
  unfold Matrix.IsSymm
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hs.eq, Matrix.mul_assoc]

def bilinQ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) : ℤ :=
  x ⬝ᵥ Q *ᵥ y

theorem bilinQ_comm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} (hs : Q.IsSymm)
    (x y : Fin n → ℤ) : bilinQ Q x y = bilinQ Q y x := by
  unfold bilinQ
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hs.eq, dotProduct_comm]

theorem evalQ_combo {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} (hs : Q.IsSymm)
    (a b : ℤ) (x y : Fin n → ℤ) :
    evalQ Q (a • x + b • y)
      = a ^ 2 * evalQ Q x + 2 * (a * b) * bilinQ Q x y + b ^ 2 * evalQ Q y := by
  have h := bilinQ_comm hs x y
  unfold bilinQ at h
  simp only [evalQ_eq_dot, bilinQ, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  linear_combination (-(a * b)) * h

theorem bilinQ_sq_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} (hs : Q.IsSymm)
    (hpsd : ∀ z, 0 ≤ evalQ Q z) (x y : Fin n → ℤ) :
    bilinQ Q x y ^ 2 ≤ evalQ Q x * evalQ Q y := by
  set a := evalQ Q x with ha
  set b := bilinQ Q x y with hb
  set c := evalQ Q y with hc
  have hc0 : 0 ≤ c := hpsd y
  have ha0 : 0 ≤ a := hpsd x
  rcases eq_or_lt_of_le hc0 with hczero | hcpos
  ·
    have hb0 : b = 0 := by
      by_contra hbne
      rcases lt_or_gt_of_ne hbne with hbneg | hbpos
      · have hkey := hpsd ((1 : ℤ) • x + (a + 1) • y)
        rw [evalQ_combo hs] at hkey
        nlinarith
      · have hkey := hpsd ((1 : ℤ) • x + (-(a + 1)) • y)
        rw [evalQ_combo hs] at hkey
        nlinarith
    rw [hb0]
    nlinarith
  ·
    have hkey := hpsd (c • x + (-b) • y)
    rw [evalQ_combo hs] at hkey
    have hfact : 0 ≤ c * (c * a - b ^ 2) := by nlinarith
    nlinarith [hfact, hcpos]

def Q1111 : Matrix (Fin 4) (Fin 4) ℤ := !![1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,1]

def Q1122 : Matrix (Fin 4) (Fin 4) ℤ := !![1,0,0,0; 0,1,0,0; 0,0,2,0; 0,0,0,2]

lemma evalQ_Q1111 (x : Fin 4 → ℤ) :
    evalQ Q1111 x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  simp [evalQ, Q1111, Fin.sum_univ_four]
  ring

lemma evalQ_Q1122 (x : Fin 4 → ℤ) :
    evalQ Q1122 x = x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 := by
  simp [evalQ, Q1122, Fin.sum_univ_four]
  ring

theorem Q1111_universal : IsUniversal Q1111 := by
  intro m hm
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares m
  refine ⟨![(a : ℤ), b, c, d], ?_⟩
  rw [evalQ_Q1111]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  exact_mod_cast h

lemma pair_half (c d : ℤ) (h : Even (c + d)) :
    ∃ u v : ℤ, 2 * u ^ 2 + 2 * v ^ 2 = c ^ 2 + d ^ 2 := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, c - e, ?_⟩
  have hd : d = e + e - c := by linarith
  subst hd
  ring

lemma represents_of_split (m : ℤ) (r₁ r₂ p₁ p₂ : ℤ)
    (hpar : Even (p₁ + p₂))
    (hsum : r₁ ^ 2 + r₂ ^ 2 + p₁ ^ 2 + p₂ ^ 2 = m) :
    Represents Q1122 m := by
  obtain ⟨u, v, huv⟩ := pair_half p₁ p₂ hpar
  refine ⟨![r₁, r₂, u, v], ?_⟩
  rw [evalQ_Q1122]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linarith

theorem Q1122_universal : IsUniversal Q1122 := by
  intro m hm
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares m
  have h' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (m : ℤ) := by
    exact_mod_cast h
  rcases Int.even_or_odd (a : ℤ) with ha | ha <;>
    rcases Int.even_or_odd (b : ℤ) with hb | hb <;>
      rcases Int.even_or_odd (c : ℤ) with hc | hc
  · exact represents_of_split _ c d a b (ha.add hb) (by linarith)
  · exact represents_of_split _ c d a b (ha.add hb) (by linarith)
  · exact represents_of_split _ b d a c (ha.add hc) (by linarith)
  · exact represents_of_split _ a d b c (hb.add_odd hc) (by linarith)
  · exact represents_of_split _ a d b c (hb.add hc) (by linarith)
  · exact represents_of_split _ b d a c (ha.add_odd hc) (by linarith)
  · exact represents_of_split _ c d a b (ha.add_odd hb) (by linarith)
  · exact represents_of_split _ c d a b (ha.add_odd hb) (by linarith)

theorem forward {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (h : IsUniversal Q) :
    ∀ k ∈ Finset.Icc (1 : ℤ) 15, Represents Q k := by
  intro k hk
  obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hk
  have hk0 : 0 < k.toNat := by omega
  have := h k.toNat hk0
  rwa [Int.toNat_of_nonneg (by omega)] at this

namespace ThreeSquares

lemma exists_near (d p : ℤ) (hd : 0 < d) :
    ∃ a : ℤ, (2 * (p - d * a)) ^ 2 ≤ d ^ 2 := by
  refine ⟨(2 * p + d) / (2 * d), ?_⟩
  have h2d : (0 : ℤ) < 2 * d := by linarith
  have hdef := Int.emod_def (2 * p + d) (2 * d)
  have hmod0 : 0 ≤ (HMod.hMod (2 * p + d) (2 * d)) := Int.emod_nonneg _ (by linarith)
  have hmodlt : (HMod.hMod (2 * p + d) (2 * d)) < 2 * d := Int.emod_lt_of_pos _ h2d
  nlinarith [hdef, hmod0, hmodlt]

lemma sq_pos_of_ne {x y : ℤ} (h : x ≠ y) : 0 < (x - y) ^ 2 := by
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr h) with h' | h' <;> nlinarith

theorem descent (n : ℤ) : ∀ d : ℕ, 0 < d → ∀ p q r : ℤ,
    p ^ 2 + q ^ 2 + r ^ 2 = n * (d : ℤ) ^ 2 →
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = n := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
    intro hd p q r hpqr
    by_cases hd1 : d = 1
    · subst hd1
      exact ⟨p, q, r, by push_cast at hpqr; linarith⟩
    have hDpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
    have hDne : ((d : ℤ)) ≠ 0 := hDpos.ne'

    obtain ⟨a, hna⟩ := exists_near (d : ℤ) p hDpos
    obtain ⟨b, hnb⟩ := exists_near (d : ℤ) q hDpos
    obtain ⟨c, hnc⟩ := exists_near (d : ℤ) r hDpos
    by_cases hPA : p = (d : ℤ) * a ∧ q = (d : ℤ) * b ∧ r = (d : ℤ) * c
    ·
      obtain ⟨h1, h2, h3⟩ := hPA
      subst h1; subst h2; subst h3
      refine ⟨a, b, c, mul_left_cancel₀ (pow_ne_zero 2 hDne) ?_⟩
      linear_combination hpqr
    ·
      obtain ⟨u, hA⟩ : ∃ u : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = n + u :=
        ⟨a ^ 2 + b ^ 2 + c ^ 2 - n, by ring⟩
      obtain ⟨e, he⟩ : ∃ e : ℤ,
          (p - (d : ℤ) * a) ^ 2 + (q - (d : ℤ) * b) ^ 2 + (r - (d : ℤ) * c) ^ 2
            = (d : ℤ) * e :=
        ⟨2 * n * (d : ℤ) - 2 * (p * a + q * b + r * c) + (d : ℤ) * u, by
          linear_combination hpqr + ((d : ℤ) ^ 2) * hA⟩

      have hpos : 0 < (p - (d : ℤ) * a) ^ 2 + (q - (d : ℤ) * b) ^ 2
          + (r - (d : ℤ) * c) ^ 2 := by
        rcases not_and_or.mp hPA with h | hbc
        · nlinarith [sq_pos_of_ne h, sq_nonneg (q - (d : ℤ) * b),
            sq_nonneg (r - (d : ℤ) * c)]
        · rcases not_and_or.mp hbc with h | h
          · nlinarith [sq_pos_of_ne h, sq_nonneg (p - (d : ℤ) * a),
              sq_nonneg (r - (d : ℤ) * c)]
          · nlinarith [sq_pos_of_ne h, sq_nonneg (p - (d : ℤ) * a),
              sq_nonneg (q - (d : ℤ) * b)]
      rw [he] at hpos
      have he_pos : 0 < e := by nlinarith [hpos, hDpos]

      have h4 : 4 * ((d : ℤ) * e) ≤ 3 * (d : ℤ) ^ 2 := by
        rw [← he]; nlinarith [hna, hnb, hnc]
      have helt : e < (d : ℤ) := by
        nlinarith [h4, hDpos, mul_pos hDpos hDpos]

      have hR : 2 * (p * a + q * b + r * c)
          = 2 * n * (d : ℤ) + (d : ℤ) * u - e := by
        refine mul_left_cancel₀ hDne ?_
        linear_combination (-1 : ℤ) * he + hpqr + ((d : ℤ) ^ 2) * hA
      obtain ⟨A, B, C, hfin⟩ :=
        IH e.toNat (by omega) (by omega)
          (u * p + (e - u * (d : ℤ)) * a)
          (u * q + (e - u * (d : ℤ)) * b)
          (u * r + (e - u * (d : ℤ)) * c)
          (by
            rw [Int.toNat_of_nonneg he_pos.le]
            linear_combination (u ^ 2) * hpqr + ((e - u * (d : ℤ)) ^ 2) * hA
              + (u * (e - u * (d : ℤ))) * hR)
      exact ⟨A, B, C, hfin⟩

theorem sum_three_squares_of_mul_sq (n : ℤ) (d : ℕ) (hd : 0 < d)
    (p q r : ℤ) (h : p ^ 2 + q ^ 2 + r ^ 2 = n * (d : ℤ) ^ 2) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = n :=
  descent n d hd p q r h

def IsSum3Sq (n : ℤ) : Prop := ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n

theorem IsSum3Sq.mul_sq {n : ℤ} (k : ℤ) (h : IsSum3Sq n) :
    IsSum3Sq (k ^ 2 * n) := by
  obtain ⟨x, y, z, hxyz⟩ := h
  exact ⟨k * x, k * y, k * z, by linear_combination (k ^ 2) * hxyz⟩

theorem not_isSum3Sq_of_mod8 {n : ℤ} (hn : (HMod.hMod n 8) = 7) : ¬ IsSum3Sq n := by
  rintro ⟨x, y, z, h⟩
  obtain ⟨k, hk⟩ : ∃ k, n = 8 * k + 7 := ⟨n / 8, by omega⟩
  subst hk
  have hdec : ∀ a b c : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 ≠ 7 := by decide
  have hmod : ((x : ZMod 8)) ^ 2 + ((y : ZMod 8)) ^ 2 + ((z : ZMod 8)) ^ 2
      = 8 * (k : ZMod 8) + 7 := by
    have hcast := congrArg (fun t : ℤ => (t : ZMod 8)) h
    push_cast at hcast
    exact hcast
  have h8 : (8 : ZMod 8) = 0 := by decide
  rw [h8, zero_mul, zero_add] at hmod
  exact hdec _ _ _ hmod

lemma no_4k1 (t m : ℤ) (h : 4 * t + 1 = 4 * m) : False := by omega
lemma no_4k2 (t m : ℤ) (h : 4 * t + 2 = 4 * m) : False := by omega
lemma no_4k3 (t m : ℤ) (h : 4 * t + 3 = 4 * m) : False := by omega

lemma even_of_sum_sq_four_mul {x y z m : ℤ}
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 4 * m) : Even x ∧ Even y ∧ Even z := by
  rcases Int.even_or_odd x with hx | hx <;>
    rcases Int.even_or_odd y with hy | hy <;>
      rcases Int.even_or_odd z with hz | hz
  · exact ⟨hx, hy, hz⟩
  · obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; obtain ⟨c, rfl⟩ := hz
    exact (no_4k1 (a ^ 2 + b ^ 2 + c ^ 2 + c) m (by linear_combination h)).elim
  · obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; obtain ⟨c, rfl⟩ := hz
    exact (no_4k1 (a ^ 2 + b ^ 2 + b + c ^ 2) m (by linear_combination h)).elim
  · obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; obtain ⟨c, rfl⟩ := hz
    exact (no_4k2 (a ^ 2 + b ^ 2 + b + c ^ 2 + c) m (by linear_combination h)).elim
  · obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; obtain ⟨c, rfl⟩ := hz
    exact (no_4k1 (a ^ 2 + a + b ^ 2 + c ^ 2) m (by linear_combination h)).elim
  · obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; obtain ⟨c, rfl⟩ := hz
    exact (no_4k2 (a ^ 2 + a + b ^ 2 + c ^ 2 + c) m (by linear_combination h)).elim
  · obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; obtain ⟨c, rfl⟩ := hz
    exact (no_4k2 (a ^ 2 + a + b ^ 2 + b + c ^ 2) m (by linear_combination h)).elim
  · obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; obtain ⟨c, rfl⟩ := hz
    exact (no_4k3 (a ^ 2 + a + b ^ 2 + b + c ^ 2 + c) m
      (by linear_combination h)).elim

theorem isSum3Sq_of_four_mul {n : ℤ} (h : IsSum3Sq (4 * n)) : IsSum3Sq n := by
  obtain ⟨x, y, z, hxyz⟩ := h
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩ := even_of_sum_sq_four_mul hxyz
  refine ⟨a, b, c, mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) ?_⟩
  linear_combination hxyz

theorem not_isSum3Sq_form (a b : ℕ) :
    ¬ IsSum3Sq ((4 : ℤ) ^ a * (8 * (b : ℤ) + 7)) := by
  induction a with
  | zero =>
    intro h
    refine not_isSum3Sq_of_mod8 (n := (4 : ℤ) ^ 0 * (8 * (b : ℤ) + 7)) ?_ h
    have hb : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
    rw [pow_zero, one_mul]
    omega
  | succ k IH =>
    intro h
    apply IH
    have hrw : (4 : ℤ) ^ (k + 1) * (8 * (b : ℤ) + 7)
        = 4 * ((4 : ℤ) ^ k * (8 * (b : ℤ) + 7)) := by ring
    rw [hrw] at h
    exact isSum3Sq_of_four_mul h

lemma odd_sq_mod8 {k : ℕ} (hk : ¬ 2 ∣ k) : (HMod.hMod (k ^ 2) 8) = 1 := by
  obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, j * (j + 1) = 2 * t := (Nat.even_mul_succ_self j).exists_two_nsmul _
  have : k ^ 2 = 8 * t + 1 := by subst hj; ring_nf; nlinarith [ht]
  omega

theorem isSum3Sq_of_core
    (core : ∀ m : ℕ, Squarefree m →
      ((HMod.hMod m 8) = 1 ∨ (HMod.hMod m 8) = 2 ∨ (HMod.hMod m 8) = 3 ∨ (HMod.hMod m 8) = 5 ∨ (HMod.hMod m 8) = 6) →
      IsSum3Sq (m : ℤ)) :
    ∀ n : ℕ, 0 < n → (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      IsSum3Sq (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn hform
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      have hm : IsSum3Sq (m : ℤ) :=
        IH m (by omega) (by omega)
          (fun a b hab => hform (a + 1) b (by rw [hab]; ring))
      obtain ⟨x, y, z, hxyz⟩ := hm
      exact ⟨2 * x, 2 * y, 2 * z, by push_cast; linear_combination (4 : ℤ) * hxyz⟩
    · by_cases h8 : (HMod.hMod n 8) = 7
      · exact absurd (by omega : n = 4 ^ 0 * (8 * (n / 8) + 7))
          (hform 0 (n / 8))
      ·
        obtain ⟨m, k, hmk, hsf⟩ := Nat.sq_mul_squarefree n
        have hk2 : ¬ 2 ∣ k := by
          intro ⟨j, hj⟩
          exact h4 ⟨j ^ 2 * m, by subst hj; rw [← hmk]; ring⟩
        have hkodd : (HMod.hMod (k ^ 2) 8) = 1 := odd_sq_mod8 hk2
        have hmmod : (HMod.hMod m 8) = (HMod.hMod n 8) := by
          have h1 : (HMod.hMod n 8) = (HMod.hMod ((HMod.hMod (k ^ 2) 8) * ((HMod.hMod m 8))) 8) := by
            rw [← Nat.mul_mod, hmk]
          rw [hkodd, one_mul] at h1
          omega
        have hcore : IsSum3Sq (m : ℤ) := by
          refine core m hsf ?_
          have hmod4 : ¬ (HMod.hMod n 4) = 0 := fun hc => h4 (Nat.dvd_of_mod_eq_zero hc)
          omega
        have := hcore.mul_sq (k : ℤ)
        rwa [show ((k : ℤ)) ^ 2 * (m : ℤ) = ((n : ℕ) : ℤ) by
          rw [← hmk]; push_cast; ring] at this

theorem isSum3Sq_iff_of_core
    (core : ∀ m : ℕ, Squarefree m →
      ((Nat.mod m 8) = 1 ∨ (Nat.mod m 8) = 2 ∨ (Nat.mod m 8) = 3 ∨ (Nat.mod m 8) = 5 ∨ (Nat.mod m 8) = 6) →
      IsSum3Sq (m : ℤ))
    (n : ℕ) (hn : 0 < n) :
    IsSum3Sq (n : ℤ) ↔ ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7) := by
  constructor
  · intro h a b hab
    refine not_isSum3Sq_form a b ?_
    rwa [show ((4 : ℤ) ^ a * (8 * (b : ℤ) + 7)) = ((n : ℕ) : ℤ) by
      rw [hab]; push_cast; ring]
  · exact isSum3Sq_of_core core n hn

theorem isSum3Sq_of_rat (n : ℤ) (x y z : ℚ)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℚ)) : IsSum3Sq n := by
  have hdpos : 0 < x.den * y.den * z.den := by
    have := x.pos; have := y.pos; have := z.pos
    positivity
  have hxden : ((x.den : ℚ)) ≠ 0 := by exact_mod_cast x.den_nz
  have hyden : ((y.den : ℚ)) ≠ 0 := by exact_mod_cast y.den_nz
  have hzden : ((z.den : ℚ)) ≠ 0 := by exact_mod_cast z.den_nz
  have hx := Rat.num_div_den x
  have hy := Rat.num_div_den y
  have hz := Rat.num_div_den z
  rw [div_eq_iff hxden] at hx
  rw [div_eq_iff hyden] at hy
  rw [div_eq_iff hzden] at hz
  have key : ((x.num * (y.den * z.den) : ℤ) : ℚ) ^ 2
      + ((y.num * (x.den * z.den) : ℤ) : ℚ) ^ 2
      + ((z.num * (x.den * y.den) : ℤ) : ℚ) ^ 2
      = (n : ℚ) * ((x.den * y.den * z.den : ℕ) : ℚ) ^ 2 := by
    push_cast
    rw [hx, hy, hz]
    linear_combination
      (((x.den : ℚ)) ^ 2 * ((y.den : ℚ)) ^ 2 * ((z.den : ℚ)) ^ 2) * h
  have key' : (x.num * ((y.den : ℤ) * (z.den : ℤ))) ^ 2
      + (y.num * ((x.den : ℤ) * (z.den : ℤ))) ^ 2
      + (z.num * ((x.den : ℤ) * (y.den : ℤ))) ^ 2
      = n * (((x.den * y.den * z.den : ℕ) : ℤ)) ^ 2 := by
    exact_mod_cast key
  exact sum_three_squares_of_mul_sq n (x.den * y.den * z.den) hdpos _ _ _ key'

end ThreeSquares

def Q112 : Matrix (Fin 3) (Fin 3) ℤ := !![1,0,0; 0,1,0; 0,0,2]

lemma evalQ_Q112 (x : Fin 3 → ℤ) :
    evalQ Q112 x = x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 := by
  simp [evalQ, Q112, Fin.sum_univ_three]
  ring

theorem Q112_not_represents_14 : ¬ Represents Q112 (14 : ℤ) := by
  rintro ⟨x, hx⟩
  rw [evalQ_Q112] at hx
  have hmod : ((x 0 : ZMod 16)) ^ 2 + ((x 1 : ZMod 16)) ^ 2
      + 2 * ((x 2 : ZMod 16)) ^ 2 = 14 := by
    have h := congrArg (fun t : ℤ => (t : ZMod 16)) hx
    push_cast at h
    exact h
  have hdec : ∀ a b c : ZMod 16, ¬ (a ^ 2 + b ^ 2 + 2 * c ^ 2 = 14) := by decide
  exact hdec _ _ _ hmod

def IsTruant {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (t : ℤ) : Prop :=
  0 < t ∧ ¬ Represents Q t ∧ ∀ k : ℤ, 0 < k → k < t → Represents Q k

lemma rep112 (a b c k : ℤ) (h : a ^ 2 + b ^ 2 + 2 * c ^ 2 = k) :
    Represents Q112 k := by
  refine ⟨![a, b, c], ?_⟩
  rw [evalQ_Q112]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  exact h

theorem Q112_truant : IsTruant Q112 14 := by
  refine ⟨by norm_num, Q112_not_represents_14, ?_⟩
  intro k hk0 hk14
  interval_cases k
  · exact rep112 1 0 0 _ (by norm_num)
  · exact rep112 0 0 1 _ (by norm_num)
  · exact rep112 1 0 1 _ (by norm_num)
  · exact rep112 2 0 0 _ (by norm_num)
  · exact rep112 1 2 0 _ (by norm_num)
  · exact rep112 2 0 1 _ (by norm_num)
  · exact rep112 1 2 1 _ (by norm_num)
  · exact rep112 2 2 0 _ (by norm_num)
  · exact rep112 3 0 0 _ (by norm_num)
  · exact rep112 1 3 0 _ (by norm_num)
  · exact rep112 3 0 1 _ (by norm_num)
  · exact rep112 1 3 1 _ (by norm_num)
  · exact rep112 2 3 0 _ (by norm_num)

theorem IsPositiveQ.psd {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (h : IsPositiveQ Q) : ∀ z, 0 ≤ evalQ Q z := by
  intro z
  by_cases hz : z = 0
  · subst hz
    simp [evalQ]
  · exact (h z hz).le

theorem gram_entry {d n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (V : Matrix (Fin d) (Fin n) ℤ) (i j : Fin d) :
    (V * Q * Vᵀ) i j = bilinQ Q (V i) (V j) := by
  simp only [bilinQ, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
    Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem escalation_step {d n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (V : Matrix (Fin d) (Fin n) ℤ) {t : ℤ} (ht : Represents Q t) :
    ∃ V' : Matrix (Fin (d + 1)) (Fin n) ℤ,
      (∀ i j : Fin d,
        (V' * Q * V'ᵀ) i.castSucc j.castSucc = (V * Q * Vᵀ) i j) ∧
      (V' * Q * V'ᵀ) (Fin.last d) (Fin.last d) = t ∧
      (∀ i : Fin d,
        ((V' * Q * V'ᵀ) i.castSucc (Fin.last d)) ^ 2
          ≤ (V * Q * Vᵀ) i i * t) := by
  obtain ⟨w, hw⟩ := ht
  let G : Matrix (Fin (d + 1)) (Fin n) ℤ := Matrix.of (Fin.snoc (α := fun _ : Fin (d + 1) => Fin n → ℤ) (fun i => V i) w)
  have hcast (i : Fin d) : G i.castSucc = V i := by
    change Fin.snoc (α := fun _ : Fin (d + 1) => Fin n → ℤ) (fun j => V j) w i.castSucc = V i
    rw [Fin.snoc_castSucc]
  have hlast : G (Fin.last d) = w := by
    change Fin.snoc (α := fun _ : Fin (d + 1) => Fin n → ℤ) (fun j => V j) w (Fin.last d) = w
    rw [Fin.snoc_last]
  refine ⟨G, ?_, ?_, ?_⟩
  · intro i j
    rw [gram_entry Q G, gram_entry Q V]
    rw [hcast, hcast]
  · rw [gram_entry Q G]
    rw [hlast]
    rw [show bilinQ Q w w = evalQ Q w from (evalQ_eq_dot Q w).symm]
    exact hw
  · intro i
    rw [gram_entry Q G, gram_entry Q V]
    rw [hcast, hlast]
    have hcs := bilinQ_sq_le hs (IsPositiveQ.psd hpos) (V i) w
    rw [show evalQ Q w = t from hw] at hcs
    rw [show evalQ Q (V i) = bilinQ Q (V i) (V i) from evalQ_eq_dot Q (V i)] at hcs
    exact hcs

namespace Dirichlet

open Finset Function

theorem exists_prime_with_residues (n : ℕ) (hn : Squarefree n)
    (hodd : ¬ 2 ∣ n) (hpos : 0 < n) (c : ZMod 8) (hc : IsUnit c)
    (b : ∀ i : n.primeFactors, ZMod (i : ℕ)) (hb : ∀ i, b i ≠ 0) (N₀ : ℕ) :
    ∃ q : ℕ, q.Prime ∧ N₀ < q ∧ (q : ZMod 8) = c ∧
      ∀ i : n.primeFactors, (q : ZMod (i : ℕ)) = b i := by
  classical
  have hprime : ∀ i : n.primeFactors, Nat.Prime (i : ℕ) := fun i =>
    Nat.prime_of_mem_primeFactors i.2
  set a : n.primeFactors → ℕ := fun i => (i : ℕ) with ha
  have hprod : ∏ i, a i = n := by
    rw [ha]
    calc (∏ i : n.primeFactors, ((i : ℕ) : ℕ))
        = ∏ p ∈ n.primeFactors, p :=
          Finset.prod_coe_sort n.primeFactors (fun p => p)
      _ = n := Nat.prod_primeFactors_of_squarefree hn
  have hcop : Pairwise (Nat.Coprime on a) := by
    intro i j hij
    have hne : (i : ℕ) ≠ (j : ℕ) := fun hc' => hij (Subtype.ext hc')
    exact (Nat.coprime_primes (hprime i) (hprime j)).mpr hne
  have h8P : Nat.Coprime 8 (∏ i, a i) := by
    rw [hprod]
    have h2 : Nat.Coprime 2 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have := h2.pow_left 3
    norm_num at this
    exact this
  haveI : NeZero (8 * ∏ i, a i) :=
    ⟨by rw [hprod]; exact Nat.mul_ne_zero (by norm_num) hpos.ne'⟩
  set eP := ZMod.prodEquivPi a hcop with heP
  set e2 := ZMod.chineseRemainder h8P with he2
  set β : ZMod (∏ i, a i) := eP.symm b with hβ
  set α : ZMod (8 * ∏ i, a i) := e2.symm (c, β) with hα
  have hunitβ : IsUnit β := by
    refine IsUnit.map eP.symm ?_
    rw [Pi.isUnit_iff]
    intro i
    haveI : Fact (Nat.Prime (i : ℕ)) := ⟨hprime i⟩
    exact isUnit_iff_ne_zero.mpr (hb i)
  have hunitα : IsUnit α := by
    refine IsUnit.map e2.symm ?_
    rw [Prod.isUnit_iff]
    exact ⟨hc, hunitβ⟩
  obtain ⟨q, hqgt, hqp, hqeq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod hunitα N₀
  refine ⟨q, hqp, hqgt, ?_, ?_⟩
  all_goals
    have hsplit : ((q : ZMod 8), (q : ZMod (∏ i, a i))) = (c, β) := by
      have h1 : e2 ((q : ℕ) : ZMod (8 * ∏ i, a i)) = (c, β) := by
        rw [hqeq, hα, RingEquiv.apply_symm_apply]
      rw [map_natCast] at h1
      rw [← h1, Prod.ext_iff]
      exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  · exact (Prod.mk.injEq _ _ _ _).mp hsplit |>.1
  · intro i
    have hβq : (q : ZMod (∏ i, a i)) = β :=
      (Prod.mk.injEq _ _ _ _).mp hsplit |>.2
    have h2 : eP ((q : ℕ) : ZMod (∏ i, a i)) = b := by
      rw [hβq, hβ, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h2
    have := congrFun h2 i
    simpa using this

end Dirichlet

namespace Ankeny

def formR (m c b t x y z : ℤ) : ℤ := t * (c * x + b * y) + m * z

def formPsi (c b h' x y : ℤ) : ℤ := c * x ^ 2 + 2 * b * x * y + h' * y ^ 2

def formQ (m c b h' t x y z : ℤ) : ℤ :=
  formR m c b t x y z ^ 2 + formPsi c b h' x y

theorem c_mul_formPsi {m c b h' : ℤ} (hch : c * h' = b ^ 2 + m) (x y : ℤ) :
    c * formPsi c b h' x y = (c * x + b * y) ^ 2 + m * y ^ 2 := by
  unfold formPsi
  linear_combination y ^ 2 * hch

theorem formPsi_nonneg {m c b h' : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) (x y : ℤ) : 0 ≤ formPsi c b h' x y := by
  have h := c_mul_formPsi hch x y
  nlinarith [sq_nonneg (c * x + b * y), sq_nonneg y]

theorem formPsi_pos {m c b h' : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < formPsi c b h' x y := by
  have h := c_mul_formPsi hch x y
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by
      rcases hxy with h' | h'
      · exact h'
      · exact absurd rfl h'
    have hcx : c * x ≠ 0 := mul_ne_zero hc.ne' hx
    have h2 : 0 < (c * x) ^ 2 := by
      rcases lt_or_gt_of_ne hcx with h' | h' <;> nlinarith
    nlinarith [h]
  · have hy2 : 0 < y ^ 2 := by
      rcases lt_or_gt_of_ne hy with h' | h' <;> nlinarith
    nlinarith [h, sq_nonneg (c * x + b * y), mul_pos hm hy2]

theorem formQ_pos {m c b h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) {x y z : ℤ}
    (hxyz : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < formQ m c b h' t x y z := by
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have hz : z ≠ 0 := fun hz => hxyz ⟨rfl, rfl, hz⟩
    have hQ : formQ m c b h' t 0 0 z = (m * z) ^ 2 := by
      unfold formQ formR formPsi
      ring
    rw [hQ]
    have hmz : m * z ≠ 0 := mul_ne_zero hm.ne' hz
    rcases lt_or_gt_of_ne hmz with h' | h' <;> nlinarith
  · have hxy' : x ≠ 0 ∨ y ≠ 0 := by tauto
    have h1 := formPsi_pos hc hm hch hxy'
    have h2 := sq_nonneg (formR m c b t x y z)
    unfold formQ
    linarith

theorem m_dvd_formQ {m c b h' t : ℤ} (hch : c * h' = b ^ 2 + m)
    (hmt : m ∣ c * t ^ 2 + 1) (hcm : IsCoprime c m) (x y z : ℤ) :
    m ∣ formQ m c b h' t x y z := by
  obtain ⟨k, hk⟩ := hmt
  have hdvd : m ∣ c * formQ m c b h' t x y z := by
    refine ⟨k * (c * x + b * y) ^ 2 + 2 * c * t * (c * x + b * y) * z
      + c * m * z ^ 2 + y ^ 2, ?_⟩
    unfold formQ formR formPsi
    linear_combination ((c * x + b * y) ^ 2) * hk + y ^ 2 * hch
  exact hcm.symm.dvd_of_dvd_mul_left hdvd

theorem eq_of_dvd_of_lt_two_mul {m v : ℤ} (hm : 0 < m) (hv : m ∣ v)
    (h0 : 0 < v) (h2 : v < 2 * m) : v = m := by
  obtain ⟨k, rfl⟩ := hv
  have h1 : 1 ≤ k := by nlinarith
  have hk2 : k < 2 := by nlinarith
  have hk : k = 1 := by omega
  rw [hk, mul_one]

theorem formQ_eq_m {m c b h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) (hmt : m ∣ c * t ^ 2 + 1) (hcm : IsCoprime c m)
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : formQ m c b h' t x y z < 2 * m) :
    formQ m c b h' t x y z = m :=
  eq_of_dvd_of_lt_two_mul hm (m_dvd_formQ hch hmt hcm x y z)
    (formQ_pos hc hm hch hne) hlt

theorem even_padicValNat_of_not_isSquare {p m : ℕ} [hp : Fact p.Prime]
    (hns : ¬ IsSquare (-(m : ZMod p))) :
    ∀ N a b : ℕ, N = a ^ 2 + m * b ^ 2 → N ≠ 0 → Even (multiplicity p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro a b hN hN0
    by_cases hpN : p ∣ N
    · have hpb : p ∣ b := by
        by_contra hpb
        apply hns
        have hb0 : (b : ZMod p) ≠ 0 := fun hb0 =>
          hpb ((CharP.cast_eq_zero_iff (ZMod p) p b).mp hb0)
        have hzero : ((a : ZMod p)) ^ 2 + (m : ZMod p) * ((b : ZMod p)) ^ 2 = 0 := by
          have h1 : ((N : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff _ p N).mpr hpN
          rw [hN] at h1
          push_cast at h1
          exact h1
        refine ⟨(a : ZMod p) * ((b : ZMod p))⁻¹, ?_⟩
        field_simp
        linear_combination -hzero
      have hpa : p ∣ a := by
        have hmb : p ∣ m * b ^ 2 := Dvd.dvd.mul_left (dvd_pow hpb two_ne_zero) m
        have ha2 : p ∣ a ^ 2 := by
          have hsub := Nat.dvd_sub hpN hmb
          have heq : N - m * b ^ 2 = a ^ 2 := by omega
          rwa [heq] at hsub
        exact hp.out.dvd_of_dvd_pow ha2
      obtain ⟨a', rfl⟩ := hpa
      obtain ⟨b', rfl⟩ := hpb
      have hNfac : N = p ^ 2 * (a' ^ 2 + m * b' ^ 2) := by rw [hN]; ring
      have hN'0 : a' ^ 2 + m * b' ^ 2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hNfac
        exact hN0 hNfac
      have hplt : 2 ≤ p := hp.out.two_le
      have hlt : a' ^ 2 + m * b' ^ 2 < N := by
        have h1 : 0 < a' ^ 2 + m * b' ^ 2 := Nat.pos_of_ne_zero hN'0
        have hp4 : 4 ≤ p ^ 2 := by nlinarith
        nlinarith [hNfac, h1, hp4]
      have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.out.pos.ne'
      have hval : multiplicity p N
          = 2 + multiplicity p (a' ^ 2 + m * b' ^ 2) := by
        rw [hNfac, Nat.multiplicity_mul hp2 hN'0, Nat.multiplicity_prime_pow]
      rw [hval]
      exact Even.add ⟨1, rfl⟩ (IH _ hlt a' b' rfl hN'0)
    · rw [multiplicity_eq_zero_of_not_dvd hpN]
      exact Even.zero

theorem core_of_minkowski_point
    {m : ℕ} (hm : 0 < m) (hsf : Squarefree m)
    {q : ℕ} (hq : q.Prime) (hq4 : (HMod.hMod q 4) = 1)
    {δ c b h' t : ℤ} (hδ : δ = 1 ∨ δ = 2) (hcδ : c = δ * q)
    (hch : c * h' = b ^ 2 + (m : ℤ))
    (hmt : (m : ℤ) ∣ c * t ^ 2 + 1)
    (hcm : IsCoprime c (m : ℤ))
    (hC1 : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 2 → IsSquare ((-c : ℤ) : ZMod p))
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : formQ (m : ℤ) c b h' t x y z < 2 * m) :
    ThreeSquares.IsSum3Sq (m : ℤ) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
  have hc : 0 < c := by
    rcases hδ with h1 | h1 <;> rw [hcδ, h1] <;> linarith
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hQm := formQ_eq_m hc hmZ hch hmt hcm hne hlt
  have hcpsi := c_mul_formPsi hch x y
  have hv0 : 0 ≤ formPsi c b h' x y := formPsi_nonneg hc hmZ hch x y
  set v : ℤ := formPsi c b h' x y with hvd
  set R₁ : ℤ := formR (m : ℤ) c b t x y z with hRd
  have hv : R₁ ^ 2 + v = (m : ℤ) := by rw [hRd, hvd]; exact hQm
  have hVv : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv0
  have h2sq : ∃ X Y : ℕ, v.toNat = X ^ 2 + Y ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff]
    intro p hpmem hp43
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    haveI : Fact p.Prime := ⟨hpp⟩
    have hpV : p ∣ v.toNat := Nat.dvd_of_mem_primeFactors hpmem
    have hV0 : v.toNat ≠ 0 := (Nat.mem_primeFactors.mp hpmem).2.2
    have hp2 : p ≠ 2 := by omega
    have hpq : p ≠ q := by intro h; rw [h] at hp43; omega
    have hppZ : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have hpvZ : ((p : ℕ) : ℤ) ∣ v := by
      have h := Int.natCast_dvd_natCast.mpr hpV
      rwa [hVv] at h
    have hpc : ¬ ((p : ℕ) : ℤ) ∣ c := by
      rw [hcδ]
      intro hdvd
      rcases hppZ.dvd_mul.mp hdvd with hdδ | hdq
      · rcases hδ with h1 | h1 <;> rw [h1] at hdδ
        · exact hppZ.not_unit (isUnit_of_dvd_one hdδ)
        · have h2' : p ∣ 2 := by exact_mod_cast hdδ
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2')
      · have hq' : p ∣ q := by exact_mod_cast hdq
        exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hq')
    have hpcZ : ((c : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      exact hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
    by_cases hpm : p ∣ m
    ·
      exfalso
      have hpmZ : ((p : ℕ) : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
      have hpR : ((p : ℕ) : ℤ) ∣ R₁ := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hRe : R₁ ^ 2 = (m : ℤ) - v := by rw [← hv]; ring
        rw [hRe]
        exact dvd_sub hpmZ hpvZ
      have hpA : ((p : ℕ) : ℤ) ∣ (c * x + b * y) := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hAe : (c * x + b * y) ^ 2 = c * v - (m : ℤ) * y ^ 2 := by
          rw [hvd, hcpsi]; ring
        rw [hAe]
        exact dvd_sub (Dvd.dvd.mul_left hpvZ c) (Dvd.dvd.mul_right hpmZ (y ^ 2))
      obtain ⟨m₁, hm₁⟩ := hpm
      have hpm₁ : ¬ p ∣ m₁ := by
        rintro ⟨k, hk⟩
        have hu := Nat.isUnit_iff.mp (hsf p ⟨k, by rw [hm₁, hk]; ring⟩)
        have h2le := hpp.two_le
        omega
      obtain ⟨R', hR'⟩ := hpR
      obtain ⟨A', hA'⟩ := hpA
      have hmZcast : (m : ℤ) = ((p : ℕ) : ℤ) * ((m₁ : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm₁
      have hpne : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
      have hcancel : (c - y ^ 2) * ((m₁ : ℕ) : ℤ)
          = ((p : ℕ) : ℤ) * (c * R' ^ 2 + A' ^ 2) := by
        refine mul_left_cancel₀ hpne ?_
        linear_combination (-c) * hv + hcpsi + (c * (R₁ + ((p : ℕ) : ℤ) * R')) * hR'
          + ((c * x + b * y) + ((p : ℕ) : ℤ) * A') * hA'
          + (-(c - y ^ 2)) * hmZcast
      have hdvd2 : ((p : ℕ) : ℤ) ∣ (c - y ^ 2) := by
        rcases hppZ.dvd_mul.mp ⟨c * R' ^ 2 + A' ^ 2, hcancel⟩ with h | h
        · exact h
        · exact absurd (Int.natCast_dvd_natCast.mp h) hpm₁
      have hsqc : IsSquare ((c : ℤ) : ZMod p) := by
        have h0 : ((c - y ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd2
        push_cast at h0
        exact ⟨((y : ℤ) : ZMod p), by linear_combination h0⟩
      have hsqnc : IsSquare ((-c : ℤ) : ZMod p) := hC1 p hpp ⟨m₁, hm₁⟩ hp2
      have hsqneg : IsSquare (-1 : ZMod p) := by
        have hmul := hsqnc.mul hsqc.inv
        have he : ((-c : ℤ) : ZMod p) * ((c : ℤ) : ZMod p)⁻¹ = -1 := by
          push_cast
          field_simp
        rwa [he] at hmul
      rw [ZMod.exists_sq_eq_neg_one_iff] at hsqneg
      exact hsqneg hp43
    ·
      have hmp0 : ((m : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        exact hpm ((CharP.cast_eq_zero_iff (ZMod p) p m).mp h0)
      have hnsm : ¬ IsSquare (-((m : ℕ)) : ZMod p) := by
        intro hsq
        have hsqm : IsSquare ((m : ℕ) : ZMod p) := by
          have hveq : ((v : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpvZ
          have hcast := congrArg (fun w : ℤ => (w : ZMod p)) hv
          push_cast at hcast
          rw [hveq] at hcast
          exact ⟨((R₁ : ℤ) : ZMod p), by linear_combination -hcast⟩
        have hone : IsSquare (-1 : ZMod p) := by
          have hmul := hsq.mul hsqm.inv
          have he : (-((m : ℕ)) : ZMod p) * ((m : ℕ) : ZMod p)⁻¹ = -1 := by
            field_simp
          rwa [he] at hmul
        rw [ZMod.exists_sq_eq_neg_one_iff] at hone
        exact hone hp43

      have hcN : ((c.natAbs : ℕ) : ℤ) = c := Int.natAbs_of_nonneg hc.le
      have hEqN : c.natAbs * v.toNat
          = (c * x + b * y).natAbs ^ 2 + m * y.natAbs ^ 2 := by
        have hcast : ((c.natAbs * v.toNat : ℕ) : ℤ)
            = (((c * x + b * y).natAbs ^ 2 + m * y.natAbs ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [abs_of_nonneg hc.le, sq_abs, sq_abs, hVv]
          linarith [hcpsi]
        exact_mod_cast hcast
      have hcabs0 : c.natAbs ≠ 0 := by
        intro h0
        rw [Int.natAbs_eq_zero] at h0
        exact hc.ne' h0
      have hprod0 : c.natAbs * v.toNat ≠ 0 := Nat.mul_ne_zero hcabs0 hV0
      have heven := even_padicValNat_of_not_isSquare hnsm
        (c.natAbs * v.toNat) (c * x + b * y).natAbs y.natAbs hEqN hprod0
      have hpcabs : ¬ p ∣ c.natAbs := by
        intro hdvd
        exact hpc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd))
      rw [Nat.multiplicity_mul hcabs0 hV0,
        multiplicity_eq_zero_of_not_dvd hpcabs, zero_add] at heven
      simpa only [Nat.padicValNat_def] using heven
  obtain ⟨X, Y, hXY⟩ := h2sq
  refine ⟨R₁, X, Y, ?_⟩
  have hvXY : v = (X : ℤ) ^ 2 + (Y : ℤ) ^ 2 := by
    rw [← hVv]
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hXY
  linarith [hv, hvXY]

theorem exists_prime_delta (m₀ : ℕ) (hm₀ : 0 < m₀) (hodd : ¬ 2 ∣ m₀)
    (δ : ℕ) (hδ : δ = 1 ∨ δ = 2) (r : ℕ) (hr : r = 1 ∨ r = 5) (N₀ : ℕ) :
    ∃ q : ℕ, q.Prime ∧ N₀ < q ∧ (HMod.hMod q 8) = r ∧ (m₀ : ℤ) ∣ (δ : ℤ) * q + 1 := by
  haveI : NeZero m₀ := ⟨hm₀.ne'⟩
  haveI : NeZero (8 * m₀) := ⟨by positivity⟩
  have h8m : Nat.Coprime 8 m₀ := by
    have h2 : Nat.Coprime 2 m₀ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h8 := h2.pow_left 3
    norm_num at h8
    exact h8
  have hδu : IsUnit ((δ : ℕ) : ZMod m₀) := by
    rcases hδ with h1 | h1 <;> subst h1
    · simp
    · rw [Nat.cast_ofNat]
      refine (ZMod.isUnit_iff_coprime 2 m₀).mpr ?_
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
  have hru : IsUnit ((r : ℕ) : ZMod 8) := by
    rcases hr with h1 | h1 <;> subst h1
    · simp
    · exact ⟨⟨5, 5, by decide, by decide⟩, by rfl⟩
  set w : ZMod m₀ := -(((δ : ℕ) : ZMod m₀))⁻¹ with hw
  have hwu : IsUnit w := by
    rw [hw]
    have hmul : (-((((δ : ℕ) : ZMod m₀)))⁻¹) * (-(((δ : ℕ) : ZMod m₀))) = 1 := by
      rw [neg_mul_neg, mul_comm]
      exact ZMod.mul_inv_of_unit _ hδu
    exact ⟨⟨_, _, hmul, by rwa [mul_comm] at hmul⟩, rfl⟩
  set e2 := ZMod.chineseRemainder h8m with he2
  set α : ZMod (8 * m₀) := e2.symm (((r : ℕ) : ZMod 8), w) with hα
  have hunitα : IsUnit α := by
    refine IsUnit.map e2.symm ?_
    rw [Prod.isUnit_iff]
    exact ⟨hru, hwu⟩
  obtain ⟨q, hqgt, hqp, hqeq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunitα N₀
  have hsplit : ((q : ZMod 8), (q : ZMod m₀)) = (((r : ℕ) : ZMod 8), w) := by
    have h1 : e2 ((q : ℕ) : ZMod (8 * m₀)) = (((r : ℕ) : ZMod 8), w) := by
      rw [hqeq, hα, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h1
    rw [← h1, Prod.ext_iff]
    exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  have hq8 : (HMod.hMod q 8) = r := by
    have h1 : (q : ZMod 8) = ((r : ℕ) : ZMod 8) := (Prod.mk.injEq _ _ _ _).mp hsplit |>.1
    have h2 : (HMod.hMod q 8) = (HMod.hMod r 8) := (ZMod.natCast_eq_natCast_iff' q r 8).mp h1
    rcases hr with h3 | h3 <;> omega
  have hqm₀ : (m₀ : ℤ) ∣ (δ : ℤ) * q + 1 := by
    have h1 : (q : ZMod m₀) = w := (Prod.mk.injEq _ _ _ _).mp hsplit |>.2
    have h2 : (((δ : ℤ) * q + 1 : ℤ) : ZMod m₀) = 0 := by
      push_cast
      rw [h1, hw]
      have := ZMod.mul_inv_of_unit _ hδu
      ring_nf
      ring_nf at this
      linear_combination -this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m₀).mp h2
  exact ⟨q, hqp, hqgt, hq8, hqm₀⟩

open scoped NumberTheorySymbols in

theorem jacobi_chain_odd {m : ℕ} (hm2 : (HMod.hMod m 2) = 1)
    {δ q : ℕ} (hq4 : (HMod.hMod q 4) = 1) (hqodd : (HMod.hMod q 2) = 1)
    (hδcase : (δ = 1 ∧ (HMod.hMod m 4) = 1) ∨ (δ = 2 ∧ (HMod.hMod m 8) = 3))
    (hres : (m : ℤ) ∣ (δ : ℤ) * q + 1) :
    J((-(m : ℤ)) | q) = 1 := by
  have hoddm : Odd m := Nat.odd_iff.mpr hm2
  have hoddq : Odd q := Nat.odd_iff.mpr hqodd
  have h1 : J((-(m : ℤ)) | q) = J((-1 : ℤ) | q) * J(((m : ℕ) : ℤ) | q) := by
    rw [← jacobiSym.mul_left]
    congr 1
    ring
  have h2 : J((-1 : ℤ) | q) = 1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hqodd, hq4]
  have h3 : J(((m : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddm).symm
  have hδm : Int.gcd ((δ : ℕ) : ℤ) m = 1 := by
    rcases hδcase with ⟨h6, _⟩ | ⟨h6, _⟩ <;> subst h6
    · simp
    · have hcop : Nat.Coprime 2 m :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      simpa [Int.gcd] using hcop
  have h4 : J(((δ : ℕ) : ℤ) | m) * J(((q : ℕ) : ℤ) | m) = J((-1 : ℤ) | m) := by
    rw [← jacobiSym.mul_left]
    refine jacobiSym.mod_left' ?_
    have hmodeq : (((δ : ℕ) : ℤ) * ((q : ℕ) : ℤ)) ≡ (-1 : ℤ) [ZMOD (m : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((δ : ℕ) : ℤ) * ((q : ℕ) : ℤ)) - (-1) = (δ : ℤ) * q + 1 by ring]
        exact hres))
    exact hmodeq
  have hsq := jacobiSym.sq_one hδm
  have h5 : J(((q : ℕ) : ℤ) | m)
      = J(((δ : ℕ) : ℤ) | m) * J((-1 : ℤ) | m) := by
    calc J(((q : ℕ) : ℤ) | m)
        = J(((δ : ℕ) : ℤ) | m) ^ 2 * J(((q : ℕ) : ℤ) | m) := by rw [hsq, one_mul]
      _ = J(((δ : ℕ) : ℤ) | m)
          * (J(((δ : ℕ) : ℤ) | m) * J(((q : ℕ) : ℤ) | m)) := by ring
      _ = J(((δ : ℕ) : ℤ) | m) * J((-1 : ℤ) | m) := by rw [h4]
  rcases hδcase with ⟨h6, hm4⟩ | ⟨h6, hm8⟩ <;> subst h6
  · have e1 : J(((1 : ℕ) : ℤ) | m) = 1 := by
      norm_num [jacobiSym.one_left]
    have e2 : J((-1 : ℤ) | m) = 1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm2, hm4]
    rw [h1, h2, h3, h5, e1, e2]
    norm_num
  · have hm4 : (HMod.hMod m 4) = 3 := by omega
    have e1 : J(((2 : ℕ) : ℤ) | m) = -1 := by
      rw [show ((2 : ℕ) : ℤ) = (2 : ℤ) by norm_num,
        jacobiSym.at_two hoddm, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hm2, hm8]
    have e2 : J((-1 : ℤ) | m) = -1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm2, hm4]
    rw [h1, h2, h3, h5, e1, e2]
    norm_num

open scoped NumberTheorySymbols in

theorem jacobi_chain_even {m₀ : ℕ} (hm₀2 : (HMod.hMod (m₀) 2) = 1)
    {q : ℕ} (hqodd : (HMod.hMod q 2) = 1) (hq4 : (HMod.hMod q 4) = 1)
    (hcase : ((HMod.hMod (m₀) 4) = 1 ∧ (HMod.hMod q 8) = 1) ∨ ((HMod.hMod (m₀) 4) = 3 ∧ (HMod.hMod q 8) = 5))
    (hres : (m₀ : ℤ) ∣ (q : ℤ) + 1) :
    J((-((2 * m₀ : ℕ) : ℤ)) | q) = 1 := by
  have hoddm : Odd m₀ := Nat.odd_iff.mpr hm₀2
  have hoddq : Odd q := Nat.odd_iff.mpr hqodd
  have h1 : J((-((2 * m₀ : ℕ) : ℤ)) | q)
      = J((-1 : ℤ) | q) * (J((2 : ℤ) | q) * J(((m₀ : ℕ) : ℤ) | q)) := by
    rw [← jacobiSym.mul_left, ← jacobiSym.mul_left]
    congr 1
    push_cast
    ring
  have h2 : J((-1 : ℤ) | q) = 1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hqodd, hq4]
  have h3 : J(((m₀ : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m₀) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddm).symm
  have h4 : J(((q : ℕ) : ℤ) | m₀) = J((-1 : ℤ) | m₀) := by
    refine jacobiSym.mod_left' ?_
    have hmodeq : (((q : ℕ) : ℤ)) ≡ (-1 : ℤ) [ZMOD (m₀ : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((q : ℕ) : ℤ)) - (-1) = (q : ℤ) + 1 by ring]
        exact hres))
    exact hmodeq
  rcases hcase with ⟨hm4, hq8⟩ | ⟨hm4, hq8⟩
  · have e1 : J((2 : ℤ) | q) = 1 := by
      rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hqodd, hq8]
    have e2 : J((-1 : ℤ) | m₀) = 1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm₀2, hm4]
    rw [h1, h2, h3, h4, e1, e2]
    norm_num
  · have e1 : J((2 : ℤ) | q) = -1 := by
      rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hqodd, hq8]
    have e2 : J((-1 : ℤ) | m₀) = -1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm₀2, hm4]
    rw [h1, h2, h3, h4, e1, e2]
    norm_num

theorem exists_b_h' {m q : ℕ} [Fact q.Prime] (hqodd : (HMod.hMod q 2) = 1)
    {δ : ℕ} (hδ : δ = 1 ∨ δ = 2) (hmδ : δ = 2 → (HMod.hMod m 2) = 1)
    (hsq : IsSquare (-((m : ℕ) : ZMod q))) :
    ∃ b h' : ℤ, ((δ : ℤ) * q) * h' = b ^ 2 + (m : ℤ) := by
  obtain ⟨r, hr⟩ := hsq
  have hb₀ : (q : ℤ) ∣ ((r.val : ℤ)) ^ 2 + m := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_rightInverse r]
    linear_combination -hr
  rcases hδ with h1 | h1 <;> subst h1
  · obtain ⟨h', hh'⟩ := hb₀
    refine ⟨(r.val : ℤ), h', ?_⟩
    push_cast
    linarith [hh']
  · have hm2 := hmδ rfl
    set b : ℤ := if 2 ∣ (r.val : ℤ) then (r.val : ℤ) + q else (r.val : ℤ) with hb
    have hqb : (q : ℤ) ∣ b ^ 2 + m := by
      rw [hb]
      split_ifs with h
      · have hexp : ((r.val : ℤ) + q) ^ 2 + m
            = ((r.val : ℤ) ^ 2 + m) + (q : ℤ) * (2 * r.val + q) := by ring
        rw [hexp]
        exact dvd_add hb₀ (Dvd.intro _ rfl)
      · exact hb₀
    have hbodd : ¬ (2 : ℤ) ∣ b := by
      rw [hb]
      split_ifs with h
      · intro h2
        omega
      · exact h
    have h2b : (2 : ℤ) ∣ b ^ 2 + m := by
      obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨(b - 1) / 2, by omega⟩
      obtain ⟨j, hj⟩ : ∃ j, (m : ℤ) = 2 * j + 1 := ⟨((m : ℤ) - 1) / 2, by omega⟩
      exact ⟨2 * k ^ 2 + 2 * k + j + 1, by rw [hk, hj]; ring⟩
    have hcop : IsCoprime (2 : ℤ) (q : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hc : Nat.Coprime 2 q :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      simpa [Int.gcd] using hc
    obtain ⟨h', hh'⟩ := hcop.mul_dvd h2b hqb
    refine ⟨b, h', ?_⟩
    push_cast
    linarith [hh']

theorem exists_ankeny_data {m : ℕ} (hm : 0 < m)
    (hmod : (HMod.hMod m 8) = 1 ∨ (HMod.hMod m 8) = 2 ∨ (HMod.hMod m 8) = 3 ∨ (HMod.hMod m 8) = 5 ∨ (HMod.hMod m 8) = 6) :
    ∃ (q : ℕ) (δ c b h' t : ℤ),
      q.Prime ∧ (HMod.hMod q 4) = 1 ∧ (δ = 1 ∨ δ = 2) ∧ c = δ * q ∧
      c * h' = b ^ 2 + (m : ℤ) ∧ ((m : ℤ) ∣ c * t ^ 2 + 1) ∧
      IsCoprime c (m : ℤ) ∧
      (∀ p : ℕ, p.Prime → p ∣ m → p ≠ 2 → IsSquare ((-c : ℤ) : ZMod p)) := by
  by_cases hpar : (HMod.hMod m 2) = 1
  ·
    set δN : ℕ := if (HMod.hMod m 8) = 3 then 2 else 1 with hδN
    have hδN12 : δN = 1 ∨ δN = 2 := by rw [hδN]; split_ifs <;> simp
    obtain ⟨q, hqp, hqgt, hq8, hres⟩ :=
      exists_prime_delta m hm (by omega) δN hδN12 1 (Or.inl rfl) m
    haveI : Fact q.Prime := ⟨hqp⟩
    have hq4 : (HMod.hMod q 4) = 1 := by omega
    have hqodd : (HMod.hMod q 2) = 1 := by omega
    have hδcase : (δN = 1 ∧ (HMod.hMod m 4) = 1) ∨ (δN = 2 ∧ (HMod.hMod m 8) = 3) := by
      rw [hδN]
      split_ifs with h
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl ⟨rfl, by omega⟩
    have hJ := jacobi_chain_odd hpar hq4 hqodd hδcase hres
    have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
      have hs := ZMod.isSquare_of_jacobiSym_eq_one hJ
      push_cast at hs
      exact hs
    obtain ⟨b, h', hch⟩ := exists_b_h' hqodd hδN12 (fun _ => hpar) hsq
    have hqm : Nat.Coprime q m := by
      have hd1 : (Nat.gcd q m : ℤ) ∣ (δN : ℤ) * q + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q m)) hres
      have hd2 : (Nat.gcd q m : ℤ) ∣ (δN : ℤ) * q :=
        Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q m)) _
      have hd3 : (Nat.gcd q m : ℤ) ∣ 1 := by
        have hsub := dvd_sub hd1 hd2
        simpa using hsub
      have hd4 : (Nat.gcd q m : ℤ) = 1 :=
        Int.eq_one_of_dvd_one (by positivity) hd3
      exact_mod_cast hd4
    have hδm : Nat.Coprime δN m := by
      rcases hδN12 with h1 | h1 <;> rw [h1]
      · exact Nat.coprime_one_left m
      · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have hcm : IsCoprime ((δN : ℤ) * q) ((m : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hcast : ((δN : ℤ) * q) = (((δN * q : ℕ)) : ℤ) := by push_cast; ring
      rw [hcast, Int.gcd_natCast_natCast]
      exact Nat.Coprime.mul_left hδm hqm
    refine ⟨q, (δN : ℤ), (δN : ℤ) * q, b, h', 1, hqp, hq4, ?_, rfl, hch, ?_, hcm, ?_⟩
    · rcases hδN12 with h1 | h1
      · exact Or.inl (by rw [h1]; norm_num)
      · exact Or.inr (by rw [h1]; norm_num)
    · rw [one_pow, mul_one]
      exact hres
    · intro p hpp hpm hp2
      have hpd : ((p : ℕ) : ℤ) ∣ (δN : ℤ) * q + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hpm) hres
      have h0 : (((δN : ℤ) * q + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      refine ⟨1, ?_⟩
      push_cast at h0 ⊢
      linear_combination -h0
  ·
    have hm₀odd : (HMod.hMod (m / 2) 2) = 1 := by omega
    have hm₀pos : 0 < m / 2 := by omega
    have hm2 : m = 2 * (m / 2) := by omega
    set r : ℕ := if (HMod.hMod m 8) = 2 then 1 else 5 with hrdef
    have hr15 : r = 1 ∨ r = 5 := by rw [hrdef]; split_ifs <;> simp
    obtain ⟨q, hqp, hqgt, hq8, hres⟩ :=
      exists_prime_delta (m / 2) hm₀pos (by omega) 1 (Or.inl rfl) r hr15 m
    haveI : Fact q.Prime := ⟨hqp⟩
    have hq4 : (HMod.hMod q 4) = 1 := by rcases hr15 with h | h <;> omega
    have hqodd : (HMod.hMod q 2) = 1 := by rcases hr15 with h | h <;> omega
    have hres' : ((m / 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by
      have hres2 := hres
      rw [Nat.cast_one, one_mul] at hres2
      exact hres2
    have hcase : ((HMod.hMod (m / 2) 4) = 1 ∧ (HMod.hMod q 8) = 1) ∨ ((HMod.hMod (m / 2) 4) = 3 ∧ (HMod.hMod q 8) = 5) := by
      rw [hrdef] at hq8
      split_ifs at hq8 with h
      · exact Or.inl ⟨by omega, hq8⟩
      · exact Or.inr ⟨by omega, hq8⟩
    have hJ := jacobi_chain_even hm₀odd hqodd hq4 hcase hres'
    have hJm : jacobiSym (-(m : ℤ)) q = 1 := by
      have hmcast : ((m : ℕ) : ℤ) = ((2 * (m / 2) : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm2
      rw [hmcast]
      exact hJ
    have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
      have hs := ZMod.isSquare_of_jacobiSym_eq_one hJm
      push_cast at hs
      exact hs
    obtain ⟨b, h', hch⟩ :=
      exists_b_h' hqodd (Or.inl rfl) (fun h => absurd h (by norm_num)) hsq
    have hmdvd : (m : ℤ) ∣ (q : ℤ) + 1 := by
      have h2d : (2 : ℤ) ∣ (q : ℤ) + 1 := by omega
      have hcop2 : IsCoprime (2 : ℤ) ((m / 2 : ℕ) : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one,
          show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      have hmul := hcop2.mul_dvd h2d hres'
      have hmcast : ((m : ℕ) : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by
        push_cast
        omega
      rw [hmcast]
      exact hmul
    have hqm : Nat.Coprime q m := by
      have hd1 : (Nat.gcd q m : ℤ) ∣ (q : ℤ) + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q m)) hmdvd
      have hd2 : (Nat.gcd q m : ℤ) ∣ (q : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q m)
      have hd3 : (Nat.gcd q m : ℤ) ∣ 1 := by
        have hsub := dvd_sub hd1 hd2
        simpa using hsub
      have hd4 : (Nat.gcd q m : ℤ) = 1 :=
        Int.eq_one_of_dvd_one (by positivity) hd3
      exact_mod_cast hd4
    have hcm : IsCoprime ((1 : ℤ) * q) ((m : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, one_mul, Int.gcd_natCast_natCast]
      exact hqm
    refine ⟨q, 1, (1 : ℤ) * q, b, h', 1, hqp, hq4, Or.inl rfl, rfl, ?_, ?_, hcm, ?_⟩
    · have hch2 := hch
      rw [Nat.cast_one] at hch2
      exact hch2
    · rw [one_pow, mul_one, one_mul]
      exact hmdvd
    · intro p hpp hpm hp2
      have hpm₀ : p ∣ m / 2 := by
        rcases (Nat.Prime.dvd_mul hpp).mp (hm2 ▸ hpm) with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h) hp2
        · exact h
      have hpd : ((p : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hpm₀) hres'
      have h0 : (((q : ℤ) + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      refine ⟨1, ?_⟩
      push_cast at h0 ⊢
      linear_combination -h0

def MinkowskiPoint : Prop :=
  ∀ m c b h' t : ℤ, 0 < m → 0 < c → c * h' = b ^ 2 + m →
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ formQ m c b h' t x y z < 2 * m

theorem isSum3Sq_of_minkowskiPoint (W3 : MinkowskiPoint) :
    ∀ n : ℕ, 0 < n → (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      ThreeSquares.IsSum3Sq (n : ℤ) := by
  refine ThreeSquares.isSum3Sq_of_core ?_
  intro m hsf hmod
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  obtain ⟨q, δ, c, b, h', t, hqp, hq4, hδ, hcδ, hch, hmt, hcm, hC1⟩ :=
    exists_ankeny_data hm hmod
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
  have hc : 0 < c := by
    rcases hδ with h1 | h1 <;> rw [hcδ, h1] <;> linarith
  obtain ⟨x, y, z, hne, hlt⟩ :=
    W3 ((m : ℕ) : ℤ) c b h' t (by exact_mod_cast hm) hc hch
  exact core_of_minkowski_point hm hsf hqp hq4 hδ hcδ hch hmt hcm hC1 hne hlt

theorem isSum3Sq_iff_of_minkowskiPoint (W3 : MinkowskiPoint)
    (n : ℕ) (hn : 0 < n) :
    ThreeSquares.IsSum3Sq (n : ℤ) ↔ ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7) :=
  ThreeSquares.isSum3Sq_iff_of_core
    (fun m hsf hmod => by
      simp only [natRemainder_eq] at hmod
      have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
      obtain ⟨q, δ, c, b, h', t, hqp, hq4, hδ, hcδ, hch, hmt, hcm, hC1⟩ :=
        exists_ankeny_data hm hmod
      have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
      have hc : 0 < c := by
        rcases hδ with h1 | h1 <;> rw [hcδ, h1] <;> linarith
      obtain ⟨x, y, z, hne, hlt⟩ :=
        W3 ((m : ℕ) : ℤ) c b h' t (by exact_mod_cast hm) hc hch
      exact core_of_minkowski_point hm hsf hqp hq4 hδ hcδ hch hmt hcm hC1 hne hlt)
    n hn

lemma gamma_five_half : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
  rw [Real.Gamma_add_one (by norm_num), show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

lemma sqrt_pi_pos : 0 < Real.sqrt Real.pi :=
  Real.sqrt_pos.mpr Real.pi_pos

lemma volume_const_gt {m : ℝ} (hm : 0 < m) :
    8 * (m * Real.sqrt m)
      < Real.sqrt (2 * m) ^ 3
        * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)) := by
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsπ := sqrt_pi_pos
  have h2m : Real.sqrt (2 * m) = Real.sqrt 2 * Real.sqrt m :=
    Real.sqrt_mul (by norm_num) m
  have hmm : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hππ : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hs21 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgam : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi)
      = 4 / 3 * Real.pi := by
    rw [div_eq_iff (by positivity)]
    linear_combination Real.sqrt Real.pi * hππ
  have hcube : (Real.sqrt 2 * Real.sqrt m) ^ 3
      = 2 * Real.sqrt 2 * (m * Real.sqrt m) := by
    linear_combination (Real.sqrt 2 * Real.sqrt m ^ 3) * h22
      + (2 * Real.sqrt 2 * Real.sqrt m) * hmm
  rw [gamma_five_half, h2m, hgam, hcube,
    show 2 * Real.sqrt 2 * (m * Real.sqrt m) * (4 / 3 * Real.pi)
      = 2 * Real.sqrt 2 * (4 / 3 * Real.pi) * (m * Real.sqrt m) by ring]
  refine mul_lt_mul_of_pos_right ?_ (mul_pos hm hsm)
  nlinarith [hπ3, hs21, hs2]

private noncomputable def matM (m c b t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t * c, t * b, m;
     Real.sqrt c, b / Real.sqrt c, 0;
     0, Real.sqrt (m / c), 0]

lemma matM_entries (m c b t : ℝ) (w : Fin 3 → ℝ) :
    (matM m c b t).mulVec w 0 = t * c * w 0 + t * b * w 1 + m * w 2
    ∧ (matM m c b t).mulVec w 1
        = Real.sqrt c * w 0 + b / Real.sqrt c * w 1
    ∧ (matM m c b t).mulVec w 2 = Real.sqrt (m / c) * w 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [matM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma matM_det {m c b t : ℝ} (hc : 0 < c) :
    (matM m c b t).det = m * Real.sqrt m := by
  have h1 : Real.sqrt c * Real.sqrt (m / c) = Real.sqrt m := by
    rw [← Real.sqrt_mul hc.le, mul_div_cancel₀ _ hc.ne']
  rw [matM, Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination m * h1

lemma matM_normsq {m c b h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + m) (w : Fin 3 → ℝ) :
    ((matM m c b t).mulVec w 0) ^ 2 + ((matM m c b t).mulVec w 1) ^ 2
      + ((matM m c b t).mulVec w 2) ^ 2
      = (t * (c * w 0 + b * w 1) + m * w 2) ^ 2
        + (c * w 0 ^ 2 + 2 * b * w 0 * w 1 + h' * w 1 ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := matM_entries m c b t w
  rw [e0, e1, e2]
  set sc : ℝ := Real.sqrt c with hscdef
  set u : ℝ := Real.sqrt (m / c) with hudef
  have hscpos : 0 < sc := Real.sqrt_pos.mpr hc
  have hscne : sc ≠ 0 := hscpos.ne'
  have hsc : sc * sc = c := Real.mul_self_sqrt hc.le
  have hu : u * u * c = m := by
    rw [hudef, Real.mul_self_sqrt (by positivity)]
    exact div_mul_cancel₀ m hc.ne'
  have hbs : b / sc = b * sc / c := by
    rw [div_eq_div_iff hscne hc.ne']
    linear_combination (-b) * hsc
  rw [hbs]
  field_simp
  ring_nf
  linear_combination (w 1 ^ 2 * c) * hu + ((c * w 0 + b * w 1) ^ 2) * hsc
    + (-(c * w 1 ^ 2)) * hch

open MeasureTheory in

theorem exists_int_point {m c b h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + m) :
    ∃ n : Fin 3 → ℤ, ¬(n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∧
      (t * (c * (n 0 : ℝ) + b * (n 1 : ℝ)) + m * (n 2 : ℝ)) ^ 2
        + (c * (n 0 : ℝ) ^ 2 + 2 * b * (n 0 : ℝ) * (n 1 : ℝ)
            + h' * (n 1 : ℝ) ^ 2) < 2 * m := by
  classical
  have hsqm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have h2m : (0 : ℝ) < 2 * m := by linarith
  have hrpos : (0 : ℝ) < Real.sqrt (2 * m) := Real.sqrt_pos.mpr h2m
  have hdet : LinearMap.det (Matrix.toLin' (matM m c b t)) = m * Real.sqrt m := by
    rw [LinearMap.det_toLin']
    exact matM_det hc
  have hdetpos : (0 : ℝ) < m * Real.sqrt m := mul_pos hm hsqm
  have hdetne : LinearMap.det (Matrix.toLin' (matM m c b t)) ≠ 0 := by
    rw [hdet]
    exact hdetpos.ne'
  have hs₀ball : {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m}
      = (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
          Metric.ball 0 (Real.sqrt (2 * m)) := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    have hcoords : ∀ i : Fin 3,
        ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3)) i‖ = |v i| := fun i => rfl
    simp only [hcoords, Fin.sum_univ_three, sq_abs]
    rw [Real.sqrt_lt_sqrt_iff (by positivity)]
  have hs₀vol : volume {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m}
      = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2 * m))) := by
    rw [hs₀ball]
    exact (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet
  have hs₀conv : Convex ℝ {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m} := by
    rw [hs₀ball]
    exact Convex.linear_preimage
      (f := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap)
      (convex_ball 0 _)
  set S : Set (Fin 3 → ℝ) :=
    ⇑(Matrix.toLin' (matM m c b t)) ⁻¹'
      {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m} with hSdef
  have hSconv : Convex ℝ S :=
    Convex.linear_preimage hs₀conv (Matrix.toLin' (matM m c b t))
  have hSsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    simp only [hSdef, Set.mem_preimage, map_neg, Set.mem_setOf_eq, Pi.neg_apply,
      neg_sq] at hx ⊢
    exact hx
  have hSvol : volume S
      = ENNReal.ofReal ((m * Real.sqrt m)⁻¹)
        * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2 * m))) := by
    rw [hSdef, Measure.addHaar_preimage_linearMap volume hdetne, hdet,
      hs₀vol, abs_of_pos (inv_pos.mpr hdetpos)]
  have hfund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have hvolF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have hone : (Matrix.of ⇑(Pi.basisFun ℝ (Fin 3)))
        = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hone, Matrix.det_one]
    simp
  have hballvol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3))
        (Real.sqrt (2 * m)))
      = ENNReal.ofReal (Real.sqrt (2 * m) ^ 3
          * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1))) := by
    rw [EuclideanSpace.volume_ball]
    rw [← ENNReal.ofReal_pow hrpos.le, ← ENNReal.ofReal_mul (by positivity)]
    norm_num [Fintype.card_fin]
  have hineq : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))
      * 2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [hvolF, one_mul, hSvol, hballvol, ← ENNReal.ofReal_mul (by positivity)]
    have hrank : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
      simp
    rw [hrank, show ((2 : ENNReal) ^ 3) = ENNReal.ofReal 8 by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ENNReal.ofReal_pow (by norm_num)]
      norm_num]
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hkey := volume_const_gt hm
    rw [lt_inv_mul_iff₀ hdetpos]
    linarith
  haveI : Countable
      ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))).toAddSubgroup :=
    (inferInstance :
      Countable ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x, hx0, hxS⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hSsymm hSconv hineq
  have hxmem : (x : Fin 3 → ℝ)
      ∈ Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3))) := by
    have := x.2
    rwa [Submodule.mem_toAddSubgroup] at this
  obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hxmem
  have hxfun : ∀ j, (x : Fin 3 → ℝ) j = (n j : ℝ) := by
    intro j
    rw [← hn]
    simp [Pi.basisFun_apply, Pi.single_apply, zsmul_eq_mul]
  refine ⟨n, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    have hcoe : (x : Fin 3 → ℝ) = 0 := by
      funext j
      rw [hxfun j]
      fin_cases j <;> simp [h0, h1, h2]
    exact (ZeroMemClass.coe_eq_zero).mp hcoe
  · have hxS' := hxS
    rw [hSdef, Set.mem_preimage, Matrix.toLin'_apply, Set.mem_setOf_eq] at hxS'
    rw [matM_normsq hm hc hch] at hxS'
    rw [hxfun 0, hxfun 1, hxfun 2] at hxS'
    exact hxS'

theorem minkowskiPoint_holds : MinkowskiPoint := by
  intro m c b h' t hm hc hch
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hchR : (c : ℝ) * (h' : ℝ) = (b : ℝ) ^ 2 + (m : ℝ) := by exact_mod_cast hch
  obtain ⟨n, hn0, hnlt⟩ := exists_int_point (t := (t : ℝ)) hmR hcR hchR
  refine ⟨n 0, n 1, n 2, hn0, ?_⟩
  have hcast : ((formQ m c b h' t (n 0) (n 1) (n 2) : ℤ) : ℝ)
      < (((2 : ℤ) * m : ℤ) : ℝ) := by
    unfold formQ formR formPsi
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  exact_mod_cast hcast

theorem sum_three_squares (n : ℕ) (hn : 0 < n)
    (hform : ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) :=
  isSum3Sq_of_minkowskiPoint minkowskiPoint_holds n hn hform

theorem sum_three_squares_iff (n : ℕ) (hn : 0 < n) :
    (∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ))
      ↔ ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7) :=
  isSum3Sq_iff_of_minkowskiPoint minkowskiPoint_holds n hn

end Ankeny

namespace Ternary

lemma no_4k1_two (t n : ℤ) (h : 4 * t + 1 = 2 * n) : False := by omega
lemma no_4k3_two (t n : ℤ) (h : 4 * t + 3 = 2 * n) : False := by omega

theorem repr_122_of_sum3sq {n : ℤ} (h : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 = n := by
  obtain ⟨a, b, c, habc⟩ := h
  rcases Int.even_or_odd a with ha | ha <;>
    rcases Int.even_or_odd b with hb | hb <;>
      rcases Int.even_or_odd c with hc | hc
  · obtain ⟨u, v, huv⟩ := pair_half b c (hb.add hc)
    exact ⟨a, u, v, by linarith⟩
  · obtain ⟨u, v, huv⟩ := pair_half a b (ha.add hb)
    exact ⟨c, u, v, by linarith⟩
  · obtain ⟨u, v, huv⟩ := pair_half a c (ha.add hc)
    exact ⟨b, u, v, by linarith⟩
  · obtain ⟨u, v, huv⟩ := pair_half b c (hb.add_odd hc)
    exact ⟨a, u, v, by linarith⟩
  · obtain ⟨u, v, huv⟩ := pair_half b c (hb.add hc)
    exact ⟨a, u, v, by linarith⟩
  · obtain ⟨u, v, huv⟩ := pair_half a c (ha.add_odd hc)
    exact ⟨b, u, v, by linarith⟩
  · obtain ⟨u, v, huv⟩ := pair_half a b (ha.add_odd hb)
    exact ⟨c, u, v, by linarith⟩
  · obtain ⟨u, v, huv⟩ := pair_half b c (hb.add_odd hc)
    exact ⟨a, u, v, by linarith⟩

theorem repr_112_of_sum3sq_double {n : ℤ}
    (h : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = 2 * n) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = n := by
  obtain ⟨u, v, w, huvw⟩ := h
  rcases Int.even_or_odd u with hu | hu <;>
    rcases Int.even_or_odd v with hv | hv <;>
      rcases Int.even_or_odd w with hw | hw
  ·
    obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv; obtain ⟨c, rfl⟩ := hw
    exact ⟨a + b, a - b, c, by linarith⟩
  ·
    obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv; obtain ⟨c, rfl⟩ := hw
    exact (no_4k1_two (a ^ 2 + b ^ 2 + c ^ 2 + c) n
      (by linear_combination huvw)).elim
  · obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv; obtain ⟨c, rfl⟩ := hw
    exact (no_4k1_two (a ^ 2 + b ^ 2 + b + c ^ 2) n
      (by linear_combination huvw)).elim
  ·
    obtain ⟨a, rfl⟩ := hu; obtain ⟨p, rfl⟩ := hv; obtain ⟨q, rfl⟩ := hw
    exact ⟨p + q + 1, p - q, a, by linarith⟩
  · obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv; obtain ⟨c, rfl⟩ := hw
    exact (no_4k1_two (a ^ 2 + a + b ^ 2 + c ^ 2) n
      (by linear_combination huvw)).elim
  ·
    obtain ⟨p, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv; obtain ⟨q, rfl⟩ := hw
    exact ⟨p + q + 1, p - q, b, by linarith⟩
  ·
    obtain ⟨p, rfl⟩ := hu; obtain ⟨q, rfl⟩ := hv; obtain ⟨c, rfl⟩ := hw
    exact ⟨p + q + 1, p - q, c, by linarith⟩
  ·
    obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv; obtain ⟨c, rfl⟩ := hw
    exact (no_4k3_two (a ^ 2 + a + b ^ 2 + b + c ^ 2 + c) n
      (by linear_combination huvw)).elim

theorem represents_112 (n : ℕ) (hn : 0 < n)
    (h : ∀ a b : ℕ, 2 * n ≠ 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = (n : ℤ) := by
  have h3 := Ankeny.sum_three_squares (2 * n) (by omega) h
  refine repr_112_of_sum3sq_double ?_
  obtain ⟨x, y, z, hxyz⟩ := h3
  exact ⟨x, y, z, by push_cast at hxyz ⊢; linarith⟩

theorem represents_122 (n : ℕ) (hn : 0 < n)
    (h : ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 = (n : ℤ) :=
  repr_122_of_sum3sq (Ankeny.sum_three_squares n hn h)

theorem avoids_of_mod (u : ℕ) (h4 : (HMod.hMod u 4) ≠ 0) (h8 : (HMod.hMod u 8) ≠ 7) :
    ∀ a b : ℕ, u ≠ 4 ^ a * (8 * b + 7) := by
  intro a b hab
  cases a with
  | zero =>
    rw [pow_zero, one_mul] at hab
    omega
  | succ a' =>
    have h : u = 4 * (4 ^ a' * (8 * b + 7)) := by rw [hab]; ring
    omega

theorem avoids_four_mul (v : ℕ) (h : ∀ a b : ℕ, v ≠ 4 ^ a * (8 * b + 7)) :
    ∀ a b : ℕ, 4 * v ≠ 4 ^ a * (8 * b + 7) := by
  intro a b hab
  cases a with
  | zero =>
    rw [pow_zero, one_mul] at hab
    omega
  | succ a' =>
    have h4 : 4 * v = 4 * (4 ^ a' * (8 * b + 7)) := by rw [hab]; ring
    exact h a' b (by omega)

theorem univ_1112 (n : ℕ) (hn : 0 < n) :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + 2 * w ^ 2 = (n : ℤ) := by
  by_cases hcase : (HMod.hMod n 4) = 0 ∨ (HMod.hMod n 8) = 7
  · have hn2 : 2 ≤ n := by omega
    have hu := avoids_of_mod (n - 2) (by omega) (by omega)
    obtain ⟨x, y, z, h⟩ := Ankeny.sum_three_squares (n - 2) (by omega) hu
    refine ⟨x, y, z, 1, ?_⟩
    have hcast : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    rw [hcast] at h
    linear_combination h
  · rw [not_or] at hcase
    obtain ⟨x, y, z, h⟩ :=
      Ankeny.sum_three_squares n hn (avoids_of_mod n hcase.1 hcase.2)
    exact ⟨x, y, z, 0, by linear_combination h⟩

lemma leaf_step (c : ℤ) (n u k : ℕ) (d : ℤ) (hu : 0 < u)
    (havoid : ∀ a b : ℕ, u ≠ 4 ^ a * (8 * b + 7))
    (hcd : c * d ^ 2 = (k : ℤ)) (heq : n = u + k) :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + c * w ^ 2 = (n : ℤ) := by
  obtain ⟨x, y, z, h⟩ := Ankeny.sum_three_squares u hu havoid
  refine ⟨x, y, z, d, ?_⟩
  have hcast : (n : ℤ) = (u : ℤ) + (k : ℤ) := by exact_mod_cast heq
  rw [hcast, ← h, ← hcd]

lemma leaf_scale (c : ℤ) (k : ℕ)
    (h : ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + c * w ^ 2 = (k : ℤ)) :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + c * w ^ 2 = ((4 * k : ℕ) : ℤ) := by
  obtain ⟨x, y, z, w, hh⟩ := h
  refine ⟨2 * x, 2 * y, 2 * z, 2 * w, ?_⟩
  push_cast
  linear_combination (4 : ℤ) * hh

theorem univ_1113 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + 3 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      exact leaf_scale 3 n' (IH n' (by omega) (by omega))
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases h31 : (HMod.hMod n 32) = 31
        · exact leaf_step 3 n (n - 12) 12 2 (by omega)
            (avoids_of_mod _ (by omega) (by omega)) (by norm_num) (by omega)
        · refine leaf_step 3 n (n - 3) 3 1 (by omega) ?_ (by norm_num) (by omega)
          rw [show n - 3 = 4 * ((n - 3) / 4) by omega]
          exact avoids_four_mul _ (avoids_of_mod _ (by omega) (by omega))
      · exact leaf_step 3 n n 0 0 hn (avoids_of_mod _ h4 h7) (by norm_num)
          (by omega)

theorem univ_1114 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + 4 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      exact leaf_scale 4 n' (IH n' (by omega) (by omega))
    · by_cases h7 : (HMod.hMod n 8) = 7
      · exact leaf_step 4 n (n - 4) 4 1 (by omega)
          (avoids_of_mod _ (by omega) (by omega)) (by norm_num) (by omega)
      · exact leaf_step 4 n n 0 0 hn (avoids_of_mod _ h4 h7) (by norm_num)
          (by omega)

theorem univ_1115 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + 5 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      exact leaf_scale 5 n' (IH n' (by omega) (by omega))
    · by_cases h7 : (HMod.hMod n 8) = 7
      · exact leaf_step 5 n (n - 5) 5 1 (by omega)
          (avoids_of_mod _ (by omega) (by omega)) (by norm_num) (by omega)
      · exact leaf_step 5 n n 0 0 hn (avoids_of_mod _ h4 h7) (by norm_num)
          (by omega)

theorem univ_1116 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + 6 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      exact leaf_scale 6 n' (IH n' (by omega) (by omega))
    · by_cases h7 : (HMod.hMod n 8) = 7
      · exact leaf_step 6 n (n - 6) 6 1 (by omega)
          (avoids_of_mod _ (by omega) (by omega)) (by norm_num) (by omega)
      · exact leaf_step 6 n n 0 0 hn (avoids_of_mod _ h4 h7) (by norm_num)
          (by omega)

theorem univ_1117 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + 7 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      exact leaf_scale 7 n' (IH n' (by omega) (by omega))
    · by_cases h7 : (HMod.hMod n 8) = 7
      · by_cases hn7 : n = 7
        · subst hn7
          exact ⟨0, 0, 0, 1, by norm_num⟩
        · by_cases hn23 : n = 23
          · subst hn23
            refine leaf_step 7 23 16 7 1 (by norm_num) ?_ (by norm_num)
              (by norm_num)
            rw [show (16 : ℕ) = 4 * 4 by norm_num]
            refine avoids_four_mul _ ?_
            rw [show (4 : ℕ) = 4 * 1 by norm_num]
            exact avoids_four_mul _ (avoids_of_mod _ (by norm_num) (by norm_num))
          · by_cases h32 : (HMod.hMod n 32) = 15 ∨ (HMod.hMod n 32) = 31
            · refine leaf_step 7 n (n - 7) 7 1 (by omega) ?_ (by norm_num)
                (by omega)
              rw [show n - 7 = 4 * ((n - 7) / 4) by omega]
              exact avoids_four_mul _ (avoids_of_mod _ (by omega) (by omega))
            · exact leaf_step 7 n (n - 28) 28 2 (by omega)
                (avoids_of_mod _ (by omega) (by omega)) (by norm_num) (by omega)
      · exact leaf_step 7 n n 0 0 hn (avoids_of_mod _ h4 h7) (by norm_num)
          (by omega)

theorem repr112_odd (u : ℕ) (hu : (HMod.hMod u 2) = 1) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = (u : ℤ) :=
  represents_112 u (by omega) (avoids_of_mod (2 * u) (by omega) (by omega))

theorem repr112_two (u : ℕ) (h2 : (HMod.hMod u 4) = 2) (h14 : (HMod.hMod u 16) ≠ 14) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = (u : ℤ) := by
  refine represents_112 u (by omega) ?_
  rw [show 2 * u = 4 * (u / 2) by omega]
  exact avoids_four_mul _ (avoids_of_mod _ (by omega) (by omega))

theorem repr112_scale (u : ℕ)
    (h : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = (u : ℤ)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = ((4 * u : ℕ) : ℤ) := by
  obtain ⟨x, y, z, hh⟩ := h
  refine ⟨2 * x, 2 * y, 2 * z, ?_⟩
  push_cast
  linear_combination (4 : ℤ) * hh

lemma leaf_step2 (c : ℤ) (n u k : ℕ) (d : ℤ)
    (hrep : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = (u : ℤ))
    (hcd : c * d ^ 2 = (k : ℤ)) (heq : n = u + k) :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 + c * w ^ 2 = (n : ℤ) := by
  obtain ⟨x, y, z, h⟩ := hrep
  refine ⟨x, y, z, d, ?_⟩
  have hcast : (n : ℤ) = (u : ℤ) + (k : ℤ) := by exact_mod_cast heq
  rw [hcast, ← h, ← hcd]

lemma leaf_scale2 (c : ℤ) (k : ℕ)
    (h : ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 + c * w ^ 2 = (k : ℤ)) :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 + c * w ^ 2 = ((4 * k : ℕ) : ℤ) := by
  obtain ⟨x, y, z, w, hh⟩ := h
  refine ⟨2 * x, 2 * y, 2 * z, 2 * w, ?_⟩
  push_cast
  linear_combination (4 : ℤ) * hh

lemma univ_112c_main (c : ℕ)
    (bad : ∀ n : ℕ, 0 < n → (HMod.hMod n 16) = 14 →
      (∀ m : ℕ, 0 < m → m < n →
        ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 + (c : ℤ) * w ^ 2 = (m : ℤ)) →
      ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 + (c : ℤ) * w ^ 2 = (n : ℤ)) :
    ∀ n : ℕ, 0 < n →
      ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 + (c : ℤ) * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      exact leaf_scale2 c n' (IH n' (by omega) (by omega))
    · by_cases hodd : (HMod.hMod n 2) = 1
      · exact leaf_step2 c n n 0 0 (repr112_odd n hodd) (by norm_num) (by omega)
      · by_cases h14 : (HMod.hMod n 16) = 14
        · exact bad n hn h14 (fun m hm hmn => IH m hmn hm)
        · exact leaf_step2 c n n 0 0 (repr112_two n (by omega) h14)
            (by norm_num) (by omega)

theorem univ_112_odd (c : ℕ) (hcodd : (HMod.hMod c 2) = 1) (hc3 : 3 ≤ c) (hc13 : c ≤ 13) :
    ∀ n : ℕ, 0 < n →
      ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 + (c : ℤ) * w ^ 2 = (n : ℤ) := by
  refine univ_112c_main c ?_
  intro n hn h14 _
  refine leaf_step2 (c : ℤ) n (n - c) c 1 (repr112_odd _ (by omega)) (by push_cast; ring)
    (by omega)

theorem univ_1122' : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 + (2 : ℤ) * w ^ 2 = (n : ℤ) := by
  refine univ_112c_main 2 ?_
  intro n hn h14 _
  by_cases h32 : (HMod.hMod n 32) = 14
  · refine leaf_step2 2 n (n - 2) 2 1 ?_ (by norm_num) (by omega)
    rw [show n - 2 = 4 * ((n - 2) / 4) by omega]
    exact repr112_scale _ (repr112_odd _ (by omega))
  · exact leaf_step2 2 n (n - 8) 8 2 (repr112_two _ (by omega) (by omega))
      (by norm_num) (by omega)

theorem univ_1126 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 + (6 : ℤ) * w ^ 2 = (n : ℤ) := by
  refine univ_112c_main 6 ?_
  intro n hn h14 _
  by_cases h64 : (HMod.hMod n 64) = 62
  · exact leaf_step2 6 n (n - 24) 24 2 (repr112_two _ (by omega) (by omega))
      (by norm_num) (by omega)
  · refine leaf_step2 6 n (n - 6) 6 1 ?_ (by norm_num) (by omega)
    rw [show n - 6 = 4 * ((n - 6) / 4) by omega]
    exact repr112_scale _ (repr112_two _ (by omega) (by omega))

theorem univ_11210 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 + (10 : ℤ) * w ^ 2 = (n : ℤ) := by
  refine univ_112c_main 10 ?_
  intro n hn h14 _
  refine leaf_step2 10 n (n - 10) 10 1 ?_ (by norm_num) (by omega)
  rw [show n - 10 = 4 * ((n - 10) / 4) by omega]
  exact repr112_scale _ (repr112_odd _ (by omega))

theorem univ_11214 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 + (14 : ℤ) * w ^ 2 = (n : ℤ) := by
  refine univ_112c_main 14 ?_
  intro n hn h14 _
  by_cases hn14 : n = 14
  · subst hn14
    exact ⟨0, 0, 0, 1, by norm_num⟩
  · by_cases hn46 : n = 46
    · subst hn46
      refine leaf_step2 14 46 32 14 1 ?_ (by norm_num) (by norm_num)
      rw [show (32 : ℕ) = 4 * 8 by norm_num]
      refine repr112_scale _ ?_
      rw [show (8 : ℕ) = 4 * 2 by norm_num]
      exact repr112_scale _ ⟨0, 0, 1, by norm_num⟩
    · by_cases h64 : (HMod.hMod n 64) = 30
      · refine leaf_step2 14 n (n - 14) 14 1 ?_ (by norm_num) (by omega)
        rw [show n - 14 = 4 * ((n - 14) / 4) by omega]
        refine repr112_scale _ ?_
        rw [show (n - 14) / 4 = 4 * ((n - 14) / 16) by omega]
        exact repr112_scale _ (repr112_odd _ (by omega))
      · exact leaf_step2 14 n (n - 56) 56 2
          (repr112_two _ (by omega) (by omega)) (by norm_num) (by omega)

theorem univ_122c_of_111c (c : ℤ)
    (huniv : ∀ n : ℕ, 0 < n →
      ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + c * w ^ 2 = (n : ℤ)) :
    ∀ n : ℕ, 0 < n →
      ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 + c * w ^ 2 = (n : ℤ) := by
  intro n hn
  obtain ⟨a, b, e, w, h⟩ := huniv n hn
  obtain ⟨x, y, z, h2⟩ :=
    repr_122_of_sum3sq (n := (n : ℤ) - c * w ^ 2) ⟨a, b, e, by linarith⟩
  exact ⟨x, y, z, w, by linarith⟩

theorem univ_1222 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 + 2 * w ^ 2 = (n : ℤ) := by
  have h := univ_122c_of_111c 2 (fun n hn => by
    obtain ⟨x, y, z, w, hh⟩ := univ_1112 n hn
    exact ⟨x, y, z, w, by linarith⟩)
  exact h

theorem univ_1223 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 + 3 * w ^ 2 = (n : ℤ) :=
  univ_122c_of_111c 3 univ_1113

theorem univ_1224 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 + 4 * w ^ 2 = (n : ℤ) :=
  univ_122c_of_111c 4 univ_1114

theorem univ_1225 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 + 5 * w ^ 2 = (n : ℤ) :=
  univ_122c_of_111c 5 univ_1115

theorem univ_1226 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 + 6 * w ^ 2 = (n : ℤ) :=
  univ_122c_of_111c 6 univ_1116

theorem univ_1227 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 + 7 * w ^ 2 = (n : ℤ) :=
  univ_122c_of_111c 7 univ_1117

theorem univ_1124 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 + (4 : ℤ) * w ^ 2 = (n : ℤ) := by
  refine univ_112c_main 4 ?_
  intro n hn h14 _
  exact leaf_step2 4 n (n - 4) 4 1 (repr112_two _ (by omega) (by omega))
    (by norm_num) (by omega)

theorem univ_1128 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 + (8 : ℤ) * w ^ 2 = (n : ℤ) := by
  refine univ_112c_main 8 ?_
  intro n hn h14 _
  exact leaf_step2 8 n (n - 8) 8 1 (repr112_two _ (by omega) (by omega))
    (by norm_num) (by omega)

theorem univ_11212 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 + (12 : ℤ) * w ^ 2 = (n : ℤ) := by
  refine univ_112c_main 12 ?_
  intro n hn h14 _
  exact leaf_step2 12 n (n - 12) 12 1 (repr112_two _ (by omega) (by omega))
    (by norm_num) (by omega)

end Ternary

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen
