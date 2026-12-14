import Conjectures.PlanarJacobian.WindowBranch1Certificate.Poly4
import Conjectures.PlanarJacobian.WindowBranch1Certificate.GaussDet
import Conjectures.PlanarJacobian.WindowBranch2Certificate.ChartTransfer
import Mathlib.Tactic.ComputeDegree

noncomputable section
open Polynomial B1Poly4

namespace B1Elimination

def liftG6 {R : Type*} [Zero R] (f : G6 R) : G7 R :=
  ⟨f.c0, f.c1, f.c2, f.c3, f.c4, f.c5, f.c6, f.c7, f.c8, f.c9, f.c10, f.c11,
   f.c12, f.c13, f.c14, f.c15, f.c16, f.c17, f.c18, f.c19, f.c20, f.c21, f.c22,
   f.c23, f.c24, f.c25, f.c26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def mulRG6 {R : Type*} [Zero R] (f : G6 R) : G7 R :=
  ⟨0, f.c0, f.c1, 0, f.c2, f.c3, 0, f.c4, f.c5, 0, f.c6, 0,
   f.c7, f.c8, f.c9, f.c10, 0, f.c11, f.c12, f.c13, f.c14, 0, f.c15, f.c16,
   0, f.c17, 0, f.c18, f.c19, f.c20, f.c21, f.c22, f.c23, 0, f.c24, f.c25, f.c26, 0⟩

theorem eval_liftG6 {R : Type*} [CommRing R] (f : G6 R) (r h a1 a0 : R) :
    (liftG6 f).eval r h a1 a0 = f.eval r h a1 a0 := by
  simp only [G7.eval, G6.eval, liftG6]; ring

theorem eval_mulRG6 {R : Type*} [CommRing R] (f : G6 R) (r h a1 a0 : R) :
    (mulRG6 f).eval r h a1 a0 = r * f.eval r h a1 a0 := by
  simp only [G7.eval, G6.eval, mulRG6]; ring

theorem map_liftG6 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : G6 R) :
    (liftG6 f).map φ = liftG6 (f.map φ) := by
  simp [G7.map, G6.map, liftG6]

theorem map_mulRG6 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : G6 R) :
    (mulRG6 f).map φ = mulRG6 (f.map φ) := by
  simp [G7.map, G6.map, mulRG6]

def mkH1 {R : Type*} [CommRing R] (f2 f3 : G6 R) : G6 R :=
  (f3.sc f2.c24).sub (f2.sc f3.c24)

def mkGA {R : Type*} [CommRing R] (g1 g2 : G7 R) : G7 R :=
  (g1.sc g2.c37).sub (g2.sc g1.c37)

def mkKillA12 {R : Type*} [CommRing R] (f2 : G6 R) (g : G7 R) : G7 R :=
  ((g.sc f2.c24).sub ((mulRG6 f2).sc g.c34)).sub ((liftG6 f2).sc g.c24)

def mkH2 {R : Type*} [CommRing R] (f2 : G6 R) (g1 g2 : G7 R) : G7 R :=
  mkKillA12 f2 (mkGA g1 g2)

def mkH3 {R : Type*} [CommRing R] (f2 : G6 R) (g1 g3 : G7 R) : G7 R :=
  mkKillA12 f2 (mkGA g1 g3)

theorem eval_mkH1 {R : Type*} [CommRing R] (f2 f3 : G6 R) (r h a1 a0 : R)
    (h2 : f2.eval r h a1 a0 = 0) (h3 : f3.eval r h a1 a0 = 0) :
    (mkH1 f2 f3).eval r h a1 a0 = 0 := by
  simp [mkH1, G6.eval_sub, G6.eval_sc, h2, h3]

theorem eval_mkKillA12 {R : Type*} [CommRing R] (f2 : G6 R) (g : G7 R) (r h a1 a0 : R)
    (hf2 : f2.eval r h a1 a0 = 0) (hg : g.eval r h a1 a0 = 0) :
    (mkKillA12 f2 g).eval r h a1 a0 = 0 := by
  simp [mkKillA12, G7.eval_sub, G7.eval_sc, eval_mulRG6, eval_liftG6, hf2, hg]

theorem eval_mkGA {R : Type*} [CommRing R] (g1 g2 : G7 R) (r h a1 a0 : R)
    (h1 : g1.eval r h a1 a0 = 0) (h2 : g2.eval r h a1 a0 = 0) :
    (mkGA g1 g2).eval r h a1 a0 = 0 := by
  simp [mkGA, G7.eval_sub, G7.eval_sc, h1, h2]

theorem map_mkH1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f2 f3 : G6 R) :
    (mkH1 f2 f3).map φ = mkH1 (f2.map φ) (f3.map φ) := by
  simp only [mkH1, G6.map_sub, G6.map_sc]; rfl

theorem map_mkGA {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (g1 g2 : G7 R) :
    (mkGA g1 g2).map φ = mkGA (g1.map φ) (g2.map φ) := by
  simp only [mkGA, G7.map_sub, G7.map_sc]; rfl

theorem map_mkKillA12 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f2 : G6 R) (g : G7 R) :
    (mkKillA12 f2 g).map φ = mkKillA12 (f2.map φ) (g.map φ) := by
  simp only [mkKillA12, G7.map_sub, G7.map_sc, map_mulRG6, map_liftG6]; rfl

theorem mkH1_c24 {R : Type*} [CommRing R] (f2 f3 : G6 R) : (mkH1 f2 f3).c24 = 0 := by
  simp [mkH1, G6.sub, G6.sc]; ring

theorem mkH2_zeros {R : Type*} [CommRing R] (f2 : G6 R) (g1 g2 : G7 R) :
    (mkH2 f2 g1 g2).c37 = 0 ∧ (mkH2 f2 g1 g2).c34 = 0 ∧ (mkH2 f2 g1 g2).c24 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [mkH2, mkKillA12, mkGA, mulRG6, liftG6, G7.sub, G7.sc] <;> ring

theorem mkH3_zeros {R : Type*} [CommRing R] (f2 : G6 R) (g1 g3 : G7 R) :
    (mkH3 f2 g1 g3).c37 = 0 ∧ (mkH3 f2 g1 g3).c34 = 0 ∧ (mkH3 f2 g1 g3).c24 = 0 :=
  mkH2_zeros f2 g1 g3

-- Bivariate polynomial ring R[r][h] (outer X = h, inner X = r):
abbrev RXH (R : Type*) [CommRing R] := Polynomial (Polynomial R)

def mon2 {R : Type*} [CommRing R] (er eh : ℕ) (c : R) : RXH R :=
  C (C c * X ^ er) * X ^ eh

def mapRXH {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) : RXH R →+* RXH S :=
  Polynomial.mapRingHom (Polynomial.mapRingHom φ)

theorem mapRXH_mon2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (er eh : ℕ) (c : R) :
    mapRXH φ (mon2 er eh c) = mon2 er eh (φ c) := by
  simp [mapRXH, mon2]

def evalRXH {R : Type*} [CommRing R] (r h : R) : RXH R →+* R :=
  (Polynomial.evalRingHom h).comp (Polynomial.mapRingHom (Polynomial.evalRingHom r))

theorem evalRXH_mon2 {R : Type*} [CommRing R] (r h : R) (er eh : ℕ) (c : R) :
    evalRXH r h (mon2 er eh c) = c * r ^ er * h ^ eh := by
  simp [evalRXH, mon2]

-- Weighted degree predicate on RXH R:
def HasWDeg {R : Type*} [CommRing R] (P : RXH R) (W : ℕ) : Prop :=
  ∀ eh, (2 * eh ≤ W → (P.coeff eh).natDegree + 2 * eh ≤ W) ∧ (W < 2 * eh → P.coeff eh = 0)

theorem hasWDeg_mon2 {R : Type*} [CommRing R] (er eh W : ℕ) (c : R) (hle : er + 2 * eh ≤ W) :
    HasWDeg (mon2 er eh c) W := by
  intro k
  have hc : (mon2 er eh c).coeff k = if k = eh then C c * X ^ er else 0 := by
    rw [mon2, coeff_C_mul_X_pow]
  rw [hc]
  constructor
  · intro hk
    split_ifs with heq
    · subst heq
      have h1 : (C c * X ^ er).natDegree ≤ er := by compute_degree
      omega
    · simp; omega
  · intro hk
    split_ifs with heq
    · omega
    · rfl

theorem hasWDeg_add {R : Type*} [CommRing R] {P Q : RXH R} {W : ℕ}
    (hP : HasWDeg P W) (hQ : HasWDeg Q W) : HasWDeg (P + Q) W := by
  intro eh
  rw [coeff_add]
  constructor
  · intro hle
    have h1 := (hP eh).1 hle
    have h2 := (hQ eh).1 hle
    have h3 := natDegree_add_le (P.coeff eh) (Q.coeff eh)
    omega
  · intro hgt; rw [(hP eh).2 hgt, (hQ eh).2 hgt, add_zero]

theorem hasWDeg_sub {R : Type*} [CommRing R] {P Q : RXH R} {W : ℕ}
    (hP : HasWDeg P W) (hQ : HasWDeg Q W) : HasWDeg (P - Q) W := by
  intro eh
  rw [coeff_sub]
  constructor
  · intro hle
    have h1 := (hP eh).1 hle
    have h2 := (hQ eh).1 hle
    have h3 := natDegree_sub_le (P.coeff eh) (Q.coeff eh)
    omega
  · intro hgt; rw [(hP eh).2 hgt, (hQ eh).2 hgt, sub_zero]

theorem hasWDeg_mul {R : Type*} [CommRing R] {P Q : RXH R} {W1 W2 : ℕ}
    (hP : HasWDeg P W1) (hQ : HasWDeg Q W2) : HasWDeg (P * Q) (W1 + W2) := by
  intro eh
  rw [coeff_mul]
  constructor
  · intro hle
    have hsum : (∑ x ∈ Finset.antidiagonal eh, P.coeff x.1 * Q.coeff x.2).natDegree ≤ W1 + W2 - 2 * eh := by
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, ?_⟩
      intro x hx
      simp only [Function.comp_apply]
      have hadd := Finset.mem_antidiagonal.mp hx
      by_cases h1 : 2 * x.1 ≤ W1
      · by_cases h2 : 2 * x.2 ≤ W2
        · have d1 := (hP x.1).1 h1
          have d2 := (hQ x.2).1 h2
          have dm := natDegree_mul_le (p := P.coeff x.1) (q := Q.coeff x.2)
          omega
        · rw [(hQ x.2).2 (by omega), mul_zero, natDegree_zero]; omega
      · rw [(hP x.1).2 (by omega), zero_mul, natDegree_zero]; omega
    omega
  · intro hgt
    apply Finset.sum_eq_zero
    intro x hx
    have hadd := Finset.mem_antidiagonal.mp hx
    by_cases h1 : W1 < 2 * x.1
    · rw [(hP x.1).2 h1, zero_mul]
    · have h2 : W2 < 2 * x.2 := by omega
      rw [(hQ x.2).2 h2, mul_zero]

theorem hasWDeg_mono {R : Type*} [CommRing R] {P : RXH R} {W1 W2 : ℕ}
    (hP : HasWDeg P W1) (hle : W1 ≤ W2) : HasWDeg P W2 := by
  intro eh
  constructor
  · intro h2
    by_cases h1 : 2 * eh ≤ W1
    · have := (hP eh).1 h1; omega
    · rw [(hP eh).2 (by omega), natDegree_zero]; omega
  · intro hgt; exact (hP eh).2 (by omega)

theorem natDegree_le_of_hasWDeg {R : Type*} [CommRing R] {P : RXH R} {W d : ℕ}
    (hP : HasWDeg P W) (hd : W < 2 * (d + 1)) : P.natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  exact (hP k).2 (by omega)

-- Master Sylvester weighted-degree bound!
theorem natDegree_resultant_of_hasWDeg {R : Type*} [CommRing R] {P Q : RXH R}
    {W1 W2 d1 d2 : ℕ} (hP : HasWDeg P W1) (hQ : HasWDeg Q W2) :
    (P.resultant Q d1 d2).natDegree ≤ d2 * W1 + d1 * W2 - 2 * d1 * d2 := by
  unfold Polynomial.resultant
  rw [Matrix.det_apply]
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, ?_⟩
  intro σ _
  have hsmul : (Equiv.Perm.sign σ • ∏ j : Fin (d1 + d2),
      Polynomial.sylvester P Q d1 d2 (σ j) j).natDegree ≤
      (∏ j : Fin (d1 + d2), Polynomial.sylvester P Q d1 d2 (σ j) j).natDegree := by
    cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
    | inl h => simp [h]
    | inr h => simp [h]
  refine hsmul.trans ?_
  by_cases hz : ∃ j : Fin (d1 + d2), Polynomial.sylvester P Q d1 d2 (σ j) j = 0
  · obtain ⟨j, hj⟩ := hz
    have hp0 : ∏ i : Fin (d1 + d2), Polynomial.sylvester P Q d1 d2 (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hj
    rw [hp0, natDegree_zero]
    exact Nat.zero_le _
  push Not at hz
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hentry : ∀ j : Fin (d1 + d2),
      (Polynomial.sylvester P Q d1 d2 (σ j) j).natDegree + 2 * (σ j).val ≤
        j.addCases (fun j₁ => W2 + 2 * j₁.val) (fun j₁ => W1 + 2 * j₁.val) := by
    intro j
    have hnz := hz j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left] at hnz ⊢
      split_ifs at hnz with hmem
      · simp only [hmem, ↓reduceIte]
        have hlo : j₁.val ≤ (σ (Fin.castAdd d2 j₁)).val := hmem.1
        by_cases hw : 2 * ((σ (Fin.castAdd d2 j₁)).val - j₁.val) ≤ W2
        · have hd := (hQ _).1 hw; omega
        · exact absurd ((hQ _).2 (by omega)) hnz
      · exact absurd rfl hnz
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right] at hnz ⊢
      split_ifs at hnz with hmem
      · simp only [hmem, ↓reduceIte]
        have hlo : j₁.val ≤ (σ (Fin.natAdd d1 j₁)).val := hmem.1
        by_cases hw : 2 * ((σ (Fin.natAdd d1 j₁)).val - j₁.val) ≤ W1
        · have hd := (hP _).1 hw; omega
        · exact absurd ((hP _).2 (by omega)) hnz
      · exact absurd rfl hnz
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hentry j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
  have hperm : ∑ j : Fin (d1 + d2), (σ j).val = ∑ j : Fin (d1 + d2), j.val :=
    Equiv.sum_comp σ (fun x : Fin (d1 + d2) => x.val)
  rw [hperm] at hsum_le
  have hrhs :
      ∑ j : Fin (d1 + d2), j.addCases (fun j₁ => W2 + 2 * j₁.val) (fun j₁ => W1 + 2 * j₁.val) =
      (d1 * W2 + 2 * ∑ j₁ : Fin d1, j₁.val) + (d2 * W1 + 2 * ∑ j₁ : Fin d2, j₁.val) := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
  have hlhs_fin :
      ∑ j : Fin (d1 + d2), j.val = (∑ j₁ : Fin d1, j₁.val) + (d2 * d1 + ∑ j₁ : Fin d2, j₁.val) := by
    rw [Fin.sum_univ_add]
    simp only [Fin.val_castAdd, Fin.val_natAdd, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hrhs, hlhs_fin] at hsum_le
  have h2 : 2 * ((∑ j₁ : Fin d1, j₁.val) + (d2 * d1 + ∑ j₁ : Fin d2, j₁.val)) =
      2 * (∑ j₁ : Fin d1, j₁.val) + 2 * (∑ j₁ : Fin d2, j₁.val) + 2 * d1 * d2 := by ring
  rw [h2] at hsum_le
  omega

-- Extract coefficients of (a0, a1) from f1 (G5), f2 (G6), h1 (G6), h2/h3 (G7) as RXH R!
def p_a11 {R : Type*} [CommRing R] (f : G5 R) : RXH R :=
  mon2 0 0 f.c11 + mon2 1 0 f.c17

def p_b1 {R : Type*} [CommRing R] (f : G5 R) : RXH R :=
  mon2 0 0 f.c6 + mon2 1 0 f.c10 + mon2 2 0 f.c15 + mon2 0 1 f.c16

def p_b0 {R : Type*} [CommRing R] (f : G5 R) : RXH R :=
  mon2 0 0 f.c0 + mon2 1 0 f.c1 + mon2 2 0 f.c2 + mon2 0 1 f.c3 +
  mon2 3 0 f.c4 + mon2 1 1 f.c5 + mon2 4 0 f.c7 + mon2 2 1 f.c8 +
  mon2 0 2 f.c9 + mon2 5 0 f.c12 + mon2 3 1 f.c13 + mon2 1 2 f.c14

def p6_a1 {R : Type*} [CommRing R] (f : G6 R) : RXH R :=
  mon2 0 0 f.c11 + mon2 1 0 f.c17 + mon2 2 0 f.c25 + mon2 0 1 f.c26

def p6_q2 {R : Type*} [CommRing R] (f : G6 R) : RXH R :=
  mon2 0 0 f.c24

def p6_q1 {R : Type*} [CommRing R] (f : G6 R) : RXH R :=
  mon2 0 0 f.c6 + mon2 1 0 f.c10 + mon2 2 0 f.c15 + mon2 0 1 f.c16 +
  mon2 3 0 f.c22 + mon2 1 1 f.c23

def p6_q0 {R : Type*} [CommRing R] (f : G6 R) : RXH R :=
  mon2 0 0 f.c0 + mon2 1 0 f.c1 + mon2 2 0 f.c2 + mon2 0 1 f.c3 +
  mon2 3 0 f.c4 + mon2 1 1 f.c5 + mon2 4 0 f.c7 + mon2 2 1 f.c8 +
  mon2 0 2 f.c9 + mon2 5 0 f.c12 + mon2 3 1 f.c13 + mon2 1 2 f.c14 +
  mon2 6 0 f.c18 + mon2 4 1 f.c19 + mon2 2 2 f.c20 + mon2 0 3 f.c21

def p7_a1 {R : Type*} [CommRing R] (f : G7 R) : RXH R :=
  mon2 0 0 f.c11 + mon2 1 0 f.c17 + mon2 2 0 f.c25 + mon2 0 1 f.c26 +
  mon2 3 0 f.c35 + mon2 1 1 f.c36

def p7_d1 {R : Type*} [CommRing R] (f : G7 R) : RXH R :=
  mon2 0 0 f.c6 + mon2 1 0 f.c10 + mon2 2 0 f.c15 + mon2 0 1 f.c16 +
  mon2 3 0 f.c22 + mon2 1 1 f.c23 + mon2 4 0 f.c31 + mon2 2 1 f.c32 + mon2 0 2 f.c33

def p7_d0 {R : Type*} [CommRing R] (f : G7 R) : RXH R :=
  mon2 0 0 f.c0 + mon2 1 0 f.c1 + mon2 2 0 f.c2 + mon2 0 1 f.c3 +
  mon2 3 0 f.c4 + mon2 1 1 f.c5 + mon2 4 0 f.c7 + mon2 2 1 f.c8 +
  mon2 0 2 f.c9 + mon2 5 0 f.c12 + mon2 3 1 f.c13 + mon2 1 2 f.c14 +
  mon2 6 0 f.c18 + mon2 4 1 f.c19 + mon2 2 2 f.c20 + mon2 0 3 f.c21 +
  mon2 7 0 f.c27 + mon2 5 1 f.c28 + mon2 3 2 f.c29 + mon2 1 3 f.c30

theorem eval_f1_split {R : Type*} [CommRing R] (f : G5 R) (r h a1 a0 : R) :
    f.eval r h a1 a0 =
      evalRXH r h (p_a11 f) * a0 + evalRXH r h (p_b1 f) * a1 + evalRXH r h (p_b0 f) := by
  simp only [G5.eval, p_a11, p_b1, p_b0, map_add, evalRXH_mon2]; ring

theorem eval_f6_split {R : Type*} [CommRing R] (f : G6 R) (r h a1 a0 : R) :
    f.eval r h a1 a0 =
      evalRXH r h (p6_a1 f) * a0 + evalRXH r h (p6_q2 f) * a1 ^ 2 +
      evalRXH r h (p6_q1 f) * a1 + evalRXH r h (p6_q0 f) := by
  simp only [G6.eval, p6_a1, p6_q2, p6_q1, p6_q0, map_add, evalRXH_mon2]; ring

theorem eval_f7_split {R : Type*} [CommRing R] (f : G7 R) (r h a1 a0 : R)
    (h37 : f.c37 = 0) (h34 : f.c34 = 0) (h24 : f.c24 = 0) :
    f.eval r h a1 a0 =
      evalRXH r h (p7_a1 f) * a0 + evalRXH r h (p7_d1 f) * a1 + evalRXH r h (p7_d0 f) := by
  simp only [G7.eval, p7_a1, p7_d1, p7_d0, map_add, evalRXH_mon2, h37, h34, h24]; ring

-- Closed-form U0', U1', U2', U3' (already divided by a11(r), ZERO division!):
def mkUlin {R : Type*} [CommRing R] (a11 b1 b0 a1i di1 di0 a1j dj1 dj0 : RXH R) : RXH R :=
  a11 * (di1 * dj0 - di0 * dj1) + b1 * (a1j * di0 - a1i * dj0) + b0 * (a1i * dj1 - a1j * di1)

def mkU0 {R : Type*} [CommRing R] (f1 : G5 R) (f2 f3 : G6 R) : RXH R :=
  let h1 := mkH1 f2 f3
  let a11 := p_a11 f1; let b1 := p_b1 f1; let b0 := p_b0 f1
  let a1q := p6_a1 f2; let q2 := p6_q2 f2; let q1 := p6_q1 f2; let q0 := p6_q0 f2
  let a1h := p6_a1 h1; let d1 := p6_q1 h1; let d0 := p6_q0 h1
  let C1 := a11 * d1 - a1h * b1
  let C0 := a11 * d0 - a1h * b0
  q2 * C0 ^ 2 - q1 * C0 * C1 + q0 * C1 ^ 2 + a1q * C1 * (b1 * d0 - b0 * d1)

def mkU1 {R : Type*} [CommRing R] (f1 : G5 R) (f2 f3 : G6 R) (g1 g2 : G7 R) : RXH R :=
  let h1 := mkH1 f2 f3; let h2 := mkH2 f2 g1 g2
  mkUlin (p_a11 f1) (p_b1 f1) (p_b0 f1) (p6_a1 h1) (p6_q1 h1) (p6_q0 h1) (p7_a1 h2) (p7_d1 h2) (p7_d0 h2)

def mkU2 {R : Type*} [CommRing R] (f1 : G5 R) (f2 f3 : G6 R) (g1 g3 : G7 R) : RXH R :=
  let h1 := mkH1 f2 f3; let h3 := mkH3 f2 g1 g3
  mkUlin (p_a11 f1) (p_b1 f1) (p_b0 f1) (p6_a1 h1) (p6_q1 h1) (p6_q0 h1) (p7_a1 h3) (p7_d1 h3) (p7_d0 h3)

def mkU3 {R : Type*} [CommRing R] (f1 : G5 R) (f2 : G6 R) (g1 g2 g3 : G7 R) : RXH R :=
  let h2 := mkH2 f2 g1 g2; let h3 := mkH3 f2 g1 g3
  mkUlin (p_a11 f1) (p_b1 f1) (p_b0 f1) (p7_a1 h2) (p7_d1 h2) (p7_d0 h2) (p7_a1 h3) (p7_d1 h3) (p7_d0 h3)

-- Ring-hom functoriality of U0..U3:
theorem map_p_a11 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : G5 R) :
    mapRXH φ (p_a11 f) = p_a11 (f.map φ) := by simp [p_a11, G5.map, mapRXH_mon2]
theorem map_p_b1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : G5 R) :
    mapRXH φ (p_b1 f) = p_b1 (f.map φ) := by simp [p_b1, G5.map, mapRXH_mon2]
theorem map_p_b0 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : G5 R) :
    mapRXH φ (p_b0 f) = p_b0 (f.map φ) := by simp [p_b0, G5.map, mapRXH_mon2]
theorem map_p6_a1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : G6 R) :
    mapRXH φ (p6_a1 f) = p6_a1 (f.map φ) := by simp [p6_a1, G6.map, mapRXH_mon2]
theorem map_p6_q2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : G6 R) :
    mapRXH φ (p6_q2 f) = p6_q2 (f.map φ) := by simp [p6_q2, G6.map, mapRXH_mon2]
theorem map_p6_q1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : G6 R) :
    mapRXH φ (p6_q1 f) = p6_q1 (f.map φ) := by simp [p6_q1, G6.map, mapRXH_mon2]
theorem map_p6_q0 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : G6 R) :
    mapRXH φ (p6_q0 f) = p6_q0 (f.map φ) := by simp [p6_q0, G6.map, mapRXH_mon2]
theorem map_p7_a1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : G7 R) :
    mapRXH φ (p7_a1 f) = p7_a1 (f.map φ) := by simp [p7_a1, G7.map, mapRXH_mon2]
theorem map_p7_d1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : G7 R) :
    mapRXH φ (p7_d1 f) = p7_d1 (f.map φ) := by simp [p7_d1, G7.map, mapRXH_mon2]
theorem map_p7_d0 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : G7 R) :
    mapRXH φ (p7_d0 f) = p7_d0 (f.map φ) := by simp [p7_d0, G7.map, mapRXH_mon2]

theorem map_mkU0 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f1 : G5 R) (f2 f3 : G6 R) :
    mapRXH φ (mkU0 f1 f2 f3) = mkU0 (f1.map φ) (f2.map φ) (f3.map φ) := by
  simp only [mkU0, map_add, map_sub, map_mul, map_pow, map_p_a11, map_p_b1, map_p_b0,
    map_p6_a1, map_p6_q2, map_p6_q1, map_p6_q0, map_mkH1]

theorem map_mkU1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f1 : G5 R) (f2 f3 : G6 R) (g1 g2 : G7 R) :
    mapRXH φ (mkU1 f1 f2 f3 g1 g2) = mkU1 (f1.map φ) (f2.map φ) (f3.map φ) (g1.map φ) (g2.map φ) := by
  simp only [mkU1, mkUlin, mkH2, map_add, map_sub, map_mul, map_p_a11, map_p_b1, map_p_b0,
    map_p6_a1, map_p6_q1, map_p6_q0, map_p7_a1, map_p7_d1, map_p7_d0, map_mkH1, map_mkKillA12, map_mkGA]

theorem map_mkU2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f1 : G5 R) (f2 f3 : G6 R) (g1 g3 : G7 R) :
    mapRXH φ (mkU2 f1 f2 f3 g1 g3) = mkU2 (f1.map φ) (f2.map φ) (f3.map φ) (g1.map φ) (g3.map φ) := by
  simp only [mkU2, mkUlin, mkH3, map_add, map_sub, map_mul, map_p_a11, map_p_b1, map_p_b0,
    map_p6_a1, map_p6_q1, map_p6_q0, map_p7_a1, map_p7_d1, map_p7_d0, map_mkH1, map_mkKillA12, map_mkGA]

theorem map_mkU3 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f1 : G5 R) (f2 : G6 R) (g1 g2 g3 : G7 R) :
    mapRXH φ (mkU3 f1 f2 g1 g2 g3) = mkU3 (f1.map φ) (f2.map φ) (g1.map φ) (g2.map φ) (g3.map φ) := by
  simp only [mkU3, mkUlin, mkH2, mkH3, map_add, map_sub, map_mul, map_p_a11, map_p_b1, map_p_b0,
    map_p7_a1, map_p7_d1, map_p7_d0, map_mkKillA12, map_mkGA]

-- Weighted degree proofs for U0..U3!
private theorem wdeg_a11 {R : Type*} [CommRing R] (f : G5 R) : HasWDeg (p_a11 f) 1 :=
  hasWDeg_add (hasWDeg_mon2 0 0 1 _ (by decide)) (hasWDeg_mon2 1 0 1 _ (by decide))
private theorem wdeg_b1 {R : Type*} [CommRing R] (f : G5 R) : HasWDeg (p_b1 f) 2 :=
  hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_mon2 0 0 2 _ (by decide))
    (hasWDeg_mon2 1 0 2 _ (by decide))) (hasWDeg_mon2 2 0 2 _ (by decide)))
    (hasWDeg_mon2 0 1 2 _ (by decide))
private theorem wdeg_b0 {R : Type*} [CommRing R] (f : G5 R) : HasWDeg (p_b0 f) 5 :=
  hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add
    (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add
      (hasWDeg_mon2 0 0 5 _ (by decide)) (hasWDeg_mon2 1 0 5 _ (by decide)))
      (hasWDeg_mon2 2 0 5 _ (by decide))) (hasWDeg_mon2 0 1 5 _ (by decide)))
      (hasWDeg_mon2 3 0 5 _ (by decide))) (hasWDeg_mon2 1 1 5 _ (by decide)))
      (hasWDeg_mon2 4 0 5 _ (by decide))) (hasWDeg_mon2 2 1 5 _ (by decide)))
      (hasWDeg_mon2 0 2 5 _ (by decide))) (hasWDeg_mon2 5 0 5 _ (by decide)))
      (hasWDeg_mon2 3 1 5 _ (by decide))) (hasWDeg_mon2 1 2 5 _ (by decide))
private theorem wdeg_p6_a1 {R : Type*} [CommRing R] (f : G6 R) : HasWDeg (p6_a1 f) 2 :=
  hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_mon2 0 0 2 _ (by decide))
    (hasWDeg_mon2 1 0 2 _ (by decide))) (hasWDeg_mon2 2 0 2 _ (by decide)))
    (hasWDeg_mon2 0 1 2 _ (by decide))
private theorem wdeg_p6_q2 {R : Type*} [CommRing R] (f : G6 R) : HasWDeg (p6_q2 f) 0 :=
  hasWDeg_mon2 0 0 0 _ (by decide)
private theorem wdeg_p6_q1 {R : Type*} [CommRing R] (f : G6 R) : HasWDeg (p6_q1 f) 3 :=
  hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add
    (hasWDeg_mon2 0 0 3 _ (by decide)) (hasWDeg_mon2 1 0 3 _ (by decide)))
    (hasWDeg_mon2 2 0 3 _ (by decide))) (hasWDeg_mon2 0 1 3 _ (by decide)))
    (hasWDeg_mon2 3 0 3 _ (by decide))) (hasWDeg_mon2 1 1 3 _ (by decide))
private theorem wdeg_p6_q0 {R : Type*} [CommRing R] (f : G6 R) : HasWDeg (p6_q0 f) 6 :=
  hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add
    (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add
      (hasWDeg_add (hasWDeg_add (hasWDeg_add
        (hasWDeg_mon2 0 0 6 _ (by decide)) (hasWDeg_mon2 1 0 6 _ (by decide)))
        (hasWDeg_mon2 2 0 6 _ (by decide))) (hasWDeg_mon2 0 1 6 _ (by decide)))
        (hasWDeg_mon2 3 0 6 _ (by decide))) (hasWDeg_mon2 1 1 6 _ (by decide)))
        (hasWDeg_mon2 4 0 6 _ (by decide))) (hasWDeg_mon2 2 1 6 _ (by decide)))
        (hasWDeg_mon2 0 2 6 _ (by decide))) (hasWDeg_mon2 5 0 6 _ (by decide)))
        (hasWDeg_mon2 3 1 6 _ (by decide))) (hasWDeg_mon2 1 2 6 _ (by decide)))
        (hasWDeg_mon2 6 0 6 _ (by decide))) (hasWDeg_mon2 4 1 6 _ (by decide)))
        (hasWDeg_mon2 2 2 6 _ (by decide))) (hasWDeg_mon2 0 3 6 _ (by decide))
private theorem wdeg_p7_a1 {R : Type*} [CommRing R] (f : G7 R) : HasWDeg (p7_a1 f) 3 :=
  hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add
    (hasWDeg_mon2 0 0 3 _ (by decide)) (hasWDeg_mon2 1 0 3 _ (by decide)))
    (hasWDeg_mon2 2 0 3 _ (by decide))) (hasWDeg_mon2 0 1 3 _ (by decide)))
    (hasWDeg_mon2 3 0 3 _ (by decide))) (hasWDeg_mon2 1 1 3 _ (by decide))
private theorem wdeg_p7_d1 {R : Type*} [CommRing R] (f : G7 R) : HasWDeg (p7_d1 f) 4 :=
  hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add
    (hasWDeg_add (hasWDeg_add
      (hasWDeg_mon2 0 0 4 _ (by decide)) (hasWDeg_mon2 1 0 4 _ (by decide)))
      (hasWDeg_mon2 2 0 4 _ (by decide))) (hasWDeg_mon2 0 1 4 _ (by decide)))
      (hasWDeg_mon2 3 0 4 _ (by decide))) (hasWDeg_mon2 1 1 4 _ (by decide)))
      (hasWDeg_mon2 4 0 4 _ (by decide))) (hasWDeg_mon2 2 1 4 _ (by decide)))
      (hasWDeg_mon2 0 2 4 _ (by decide))
private theorem wdeg_p7_d0 {R : Type*} [CommRing R] (f : G7 R) : HasWDeg (p7_d0 f) 7 :=
  hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add
    (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add
      (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add (hasWDeg_add
        (hasWDeg_add
          (hasWDeg_mon2 0 0 7 _ (by decide)) (hasWDeg_mon2 1 0 7 _ (by decide)))
          (hasWDeg_mon2 2 0 7 _ (by decide))) (hasWDeg_mon2 0 1 7 _ (by decide)))
          (hasWDeg_mon2 3 0 7 _ (by decide))) (hasWDeg_mon2 1 1 7 _ (by decide)))
          (hasWDeg_mon2 4 0 7 _ (by decide))) (hasWDeg_mon2 2 1 7 _ (by decide)))
          (hasWDeg_mon2 0 2 7 _ (by decide))) (hasWDeg_mon2 5 0 7 _ (by decide)))
          (hasWDeg_mon2 3 1 7 _ (by decide))) (hasWDeg_mon2 1 2 7 _ (by decide)))
          (hasWDeg_mon2 6 0 7 _ (by decide))) (hasWDeg_mon2 4 1 7 _ (by decide)))
          (hasWDeg_mon2 2 2 7 _ (by decide))) (hasWDeg_mon2 0 3 7 _ (by decide)))
          (hasWDeg_mon2 7 0 7 _ (by decide))) (hasWDeg_mon2 5 1 7 _ (by decide)))
          (hasWDeg_mon2 3 2 7 _ (by decide))) (hasWDeg_mon2 1 3 7 _ (by decide))

theorem wdeg_U0 {R : Type*} [CommRing R] (f1 : G5 R) (f2 f3 : G6 R) :
    HasWDeg (mkU0 f1 f2 f3) 14 := by
  unfold mkU0
  set C1 := p_a11 f1 * p6_q1 (mkH1 f2 f3) - p6_a1 (mkH1 f2 f3) * p_b1 f1
  set C0 := p_a11 f1 * p6_q0 (mkH1 f2 f3) - p6_a1 (mkH1 f2 f3) * p_b0 f1
  have hC1 : HasWDeg C1 4 :=
    hasWDeg_sub (hasWDeg_mul (wdeg_a11 f1) (wdeg_p6_q1 _)) (hasWDeg_mul (wdeg_p6_a1 _) (wdeg_b1 f1))
  have hC0 : HasWDeg C0 7 :=
    hasWDeg_sub (hasWDeg_mul (wdeg_a11 f1) (wdeg_p6_q0 _)) (hasWDeg_mul (wdeg_p6_a1 _) (wdeg_b0 f1))
  have hC0sq : HasWDeg (C0 ^ 2) 14 := by rw [pow_two]; exact hasWDeg_mul hC0 hC0
  have hC1sq : HasWDeg (C1 ^ 2) 8 := by rw [pow_two]; exact hasWDeg_mul hC1 hC1
  have h1 : HasWDeg (p6_q2 f2 * C0 ^ 2) 14 :=
    hasWDeg_mono (hasWDeg_mul (wdeg_p6_q2 f2) hC0sq) (by decide)
  have h2 : HasWDeg (p6_q1 f2 * C0 * C1) 14 :=
    hasWDeg_mono (hasWDeg_mul (hasWDeg_mul (wdeg_p6_q1 f2) hC0) hC1) (by decide)
  have h3 : HasWDeg (p6_q0 f2 * C1 ^ 2) 14 :=
    hasWDeg_mono (hasWDeg_mul (wdeg_p6_q0 f2) hC1sq) (by decide)
  have hd : HasWDeg (p_b1 f1 * p6_q0 (mkH1 f2 f3) - p_b0 f1 * p6_q1 (mkH1 f2 f3)) 8 :=
    hasWDeg_sub (hasWDeg_mul (wdeg_b1 f1) (wdeg_p6_q0 _)) (hasWDeg_mul (wdeg_b0 f1) (wdeg_p6_q1 _))
  have h4 : HasWDeg (p6_a1 f2 * C1 * (p_b1 f1 * p6_q0 (mkH1 f2 f3) - p_b0 f1 * p6_q1 (mkH1 f2 f3))) 14 :=
    hasWDeg_mono (hasWDeg_mul (hasWDeg_mul (wdeg_p6_a1 f2) hC1) hd) (by decide)
  exact hasWDeg_add (hasWDeg_add (hasWDeg_sub h1 h2) h3) h4

theorem wdeg_U1 {R : Type*} [CommRing R] (f1 : G5 R) (f2 f3 : G6 R) (g1 g2 : G7 R) :
    HasWDeg (mkU1 f1 f2 f3 g1 g2) 11 := by
  unfold mkU1 mkUlin
  have t1 : HasWDeg (p_a11 f1 * (p6_q1 (mkH1 f2 f3) * p7_d0 (mkH2 f2 g1 g2) -
      p6_q0 (mkH1 f2 f3) * p7_d1 (mkH2 f2 g1 g2))) 11 :=
    hasWDeg_mono (hasWDeg_mul (wdeg_a11 f1) (hasWDeg_sub
      (hasWDeg_mono (hasWDeg_mul (wdeg_p6_q1 _) (wdeg_p7_d0 _)) (by decide : 3 + 7 ≤ 10))
      (hasWDeg_mono (hasWDeg_mul (wdeg_p6_q0 _) (wdeg_p7_d1 _)) (by decide : 6 + 4 ≤ 10)))) (by decide)
  have t2 : HasWDeg (p_b1 f1 * (p7_a1 (mkH2 f2 g1 g2) * p6_q0 (mkH1 f2 f3) -
      p6_a1 (mkH1 f2 f3) * p7_d0 (mkH2 f2 g1 g2))) 11 :=
    hasWDeg_mono (hasWDeg_mul (wdeg_b1 f1) (hasWDeg_sub
      (hasWDeg_mono (hasWDeg_mul (wdeg_p7_a1 _) (wdeg_p6_q0 _)) (by decide : 3 + 6 ≤ 9))
      (hasWDeg_mono (hasWDeg_mul (wdeg_p6_a1 _) (wdeg_p7_d0 _)) (by decide : 2 + 7 ≤ 9)))) (by decide)
  have t3 : HasWDeg (p_b0 f1 * (p6_a1 (mkH1 f2 f3) * p7_d1 (mkH2 f2 g1 g2) -
      p7_a1 (mkH2 f2 g1 g2) * p6_q1 (mkH1 f2 f3))) 11 :=
    hasWDeg_mono (hasWDeg_mul (wdeg_b0 f1) (hasWDeg_sub
      (hasWDeg_mono (hasWDeg_mul (wdeg_p6_a1 _) (wdeg_p7_d1 _)) (by decide : 2 + 4 ≤ 6))
      (hasWDeg_mono (hasWDeg_mul (wdeg_p7_a1 _) (wdeg_p6_q1 _)) (by decide : 3 + 3 ≤ 6)))) (by decide)
  exact hasWDeg_add (hasWDeg_add t1 t2) t3

theorem wdeg_U2 {R : Type*} [CommRing R] (f1 : G5 R) (f2 f3 : G6 R) (g1 g3 : G7 R) :
    HasWDeg (mkU2 f1 f2 f3 g1 g3) 11 := wdeg_U1 f1 f2 f3 g1 g3

theorem wdeg_U3 {R : Type*} [CommRing R] (f1 : G5 R) (f2 : G6 R) (g1 g2 g3 : G7 R) :
    HasWDeg (mkU3 f1 f2 g1 g2 g3) 12 := by
  unfold mkU3 mkUlin
  have t1 : HasWDeg (p_a11 f1 * (p7_d1 (mkH2 f2 g1 g2) * p7_d0 (mkH3 f2 g1 g3) -
      p7_d0 (mkH2 f2 g1 g2) * p7_d1 (mkH3 f2 g1 g3))) 12 :=
    hasWDeg_mono (hasWDeg_mul (wdeg_a11 f1) (hasWDeg_sub
      (hasWDeg_mono (hasWDeg_mul (wdeg_p7_d1 _) (wdeg_p7_d0 _)) (by decide : 4 + 7 ≤ 11))
      (hasWDeg_mono (hasWDeg_mul (wdeg_p7_d0 _) (wdeg_p7_d1 _)) (by decide : 7 + 4 ≤ 11)))) (by decide)
  have t2 : HasWDeg (p_b1 f1 * (p7_a1 (mkH3 f2 g1 g3) * p7_d0 (mkH2 f2 g1 g2) -
      p7_a1 (mkH2 f2 g1 g2) * p7_d0 (mkH3 f2 g1 g3))) 12 :=
    hasWDeg_mono (hasWDeg_mul (wdeg_b1 f1) (hasWDeg_sub
      (hasWDeg_mono (hasWDeg_mul (wdeg_p7_a1 _) (wdeg_p7_d0 _)) (by decide : 3 + 7 ≤ 10))
      (hasWDeg_mono (hasWDeg_mul (wdeg_p7_a1 _) (wdeg_p7_d0 _)) (by decide : 3 + 7 ≤ 10)))) (by decide)
  have t3 : HasWDeg (p_b0 f1 * (p7_a1 (mkH2 f2 g1 g2) * p7_d1 (mkH3 f2 g1 g3) -
      p7_a1 (mkH3 f2 g1 g3) * p7_d1 (mkH2 f2 g1 g2))) 12 :=
    hasWDeg_mono (hasWDeg_mul (wdeg_b0 f1) (hasWDeg_sub
      (hasWDeg_mono (hasWDeg_mul (wdeg_p7_a1 _) (wdeg_p7_d1 _)) (by decide : 3 + 4 ≤ 7))
      (hasWDeg_mono (hasWDeg_mul (wdeg_p7_a1 _) (wdeg_p7_d1 _)) (by decide : 3 + 4 ≤ 7)))) (by decide)
  exact hasWDeg_add (hasWDeg_add t1 t2) t3

private theorem natDegree_mkU3 {R : Type*} [CommRing R] (f1 : G5 R) (f2 : G6 R) (g1 g2 g3 : G7 R) :
    (mkU3 f1 f2 g1 g2 g3).natDegree ≤ 5 := by
  have dA11 : (p_a11 f1).natDegree ≤ 0 := natDegree_le_of_hasWDeg (wdeg_a11 f1) (by decide)
  have dB1 : (p_b1 f1).natDegree ≤ 1 := natDegree_le_of_hasWDeg (wdeg_b1 f1) (by decide)
  have dB0 : (p_b0 f1).natDegree ≤ 2 := natDegree_le_of_hasWDeg (wdeg_b0 f1) (by decide)
  have dA7 : ∀ g : G7 R, (p7_a1 g).natDegree ≤ 1 := fun g => natDegree_le_of_hasWDeg (wdeg_p7_a1 g) (by decide)
  have dD1 : ∀ g : G7 R, (p7_d1 g).natDegree ≤ 2 := fun g => natDegree_le_of_hasWDeg (wdeg_p7_d1 g) (by decide)
  have dD0 : ∀ g : G7 R, (p7_d0 g).natDegree ≤ 3 := fun g => natDegree_le_of_hasWDeg (wdeg_p7_d0 g) (by decide)
  unfold mkU3 mkUlin
  have hsub : ∀ (P Q : RXH R) (d : ℕ), P.natDegree ≤ d → Q.natDegree ≤ d → (P - Q).natDegree ≤ d :=
    fun P Q d hp hq => (natDegree_sub_le P Q).trans (max_le hp hq)
  have hadd : ∀ (P Q : RXH R) (d : ℕ), P.natDegree ≤ d → Q.natDegree ≤ d → (P + Q).natDegree ≤ d :=
    fun P Q d hp hq => (natDegree_add_le P Q).trans (max_le hp hq)
  have hmul : ∀ (P Q : RXH R) (a b : ℕ), P.natDegree ≤ a → Q.natDegree ≤ b → (P * Q).natDegree ≤ a + b :=
    fun P Q a b hp hq => (natDegree_mul_le (p := P) (q := Q)).trans (Nat.add_le_add hp hq)
  refine hadd _ _ 5 (hadd _ _ 5 ?_ ?_) ?_
  · exact (hmul _ _ 0 5 dA11 (hsub _ _ 5 (hmul _ _ 2 3 (dD1 _) (dD0 _)) (hmul _ _ 3 2 (dD0 _) (dD1 _)))).trans (by decide)
  · exact (hmul _ _ 1 4 dB1 (hsub _ _ 4 (hmul _ _ 1 3 (dA7 _) (dD0 _)) (hmul _ _ 1 3 (dA7 _) (dD0 _)))).trans (by decide)
  · exact (hmul _ _ 2 3 dB0 (hsub _ _ 3 (hmul _ _ 1 2 (dA7 _) (dD1 _)) (hmul _ _ 1 2 (dA7 _) (dD1 _)))).trans (by decide)

-- V03 and V12 (univariate in r, deg <= 84 and deg <= 60):
def mkV03 {R : Type*} [CommRing R] (f1 : G5 R) (f2 : G6 R) (f3 : G6 R) (g1 g2 g3 : G7 R) : Polynomial R :=
  (mkU0 f1 f2 f3).resultant (mkU3 f1 f2 g1 g2 g3) 7 5

def mkV12 {R : Type*} [CommRing R] (f1 : G5 R) (f2 : G6 R) (f3 : G6 R) (g1 g2 g3 : G7 R) : Polynomial R :=
  (mkU1 f1 f2 f3 g1 g2).resultant (mkU2 f1 f2 f3 g1 g3) 5 5

theorem map_mkV03 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f1 : G5 R) (f2 f3 : G6 R) (g1 g2 g3 : G7 R) :
    (mkV03 f1 f2 f3 g1 g2 g3).map φ = mkV03 (f1.map φ) (f2.map φ) (f3.map φ) (g1.map φ) (g2.map φ) (g3.map φ) := by
  unfold mkV03
  change (Polynomial.mapRingHom φ) ((mkU0 f1 f2 f3).resultant (mkU3 f1 f2 g1 g2 g3) 7 5) = _
  rw [← Polynomial.resultant_map_map]
  change (mapRXH φ (mkU0 f1 f2 f3)).resultant (mapRXH φ (mkU3 f1 f2 g1 g2 g3)) 7 5 = _
  rw [map_mkU0, map_mkU3]

theorem map_mkV12 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f1 : G5 R) (f2 f3 : G6 R) (g1 g2 g3 : G7 R) :
    (mkV12 f1 f2 f3 g1 g2 g3).map φ = mkV12 (f1.map φ) (f2.map φ) (f3.map φ) (g1.map φ) (g2.map φ) (g3.map φ) := by
  unfold mkV12
  change (Polynomial.mapRingHom φ) ((mkU1 f1 f2 f3 g1 g2).resultant (mkU2 f1 f2 f3 g1 g3) 5 5) = _
  rw [← Polynomial.resultant_map_map]
  change (mapRXH φ (mkU1 f1 f2 f3 g1 g2)).resultant (mapRXH φ (mkU2 f1 f2 f3 g1 g3)) 5 5 = _
  rw [map_mkU1, map_mkU2]

theorem natDegree_mkV03 {R : Type*} [CommRing R] (f1 : G5 R) (f2 f3 : G6 R) (g1 g2 g3 : G7 R) :
    (mkV03 f1 f2 f3 g1 g2 g3).natDegree ≤ 84 :=
  (natDegree_resultant_of_hasWDeg (d1 := 7) (d2 := 5) (wdeg_U0 f1 f2 f3) (wdeg_U3 f1 f2 g1 g2 g3)).trans (by decide)

theorem natDegree_mkV12 {R : Type*} [CommRing R] (f1 : G5 R) (f2 f3 : G6 R) (g1 g2 g3 : G7 R) :
    (mkV12 f1 f2 f3 g1 g2 g3).natDegree ≤ 60 :=
  (natDegree_resultant_of_hasWDeg (d1 := 5) (d2 := 5) (wdeg_U1 f1 f2 f3 g1 g2) (wdeg_U2 f1 f2 f3 g1 g3)).trans (by decide)

-- Generic case soundness: if f1..g3 vanish at (r, h, a1, a0) and a11(r) != 0, then V03(r) = 0 and V12(r) = 0!
theorem generic_elim {K : Type*} [Field K]
    (f1 : G5 K) (f2 f3 : G6 K) (g1 g2 g3 : G7 K) (r h a1 a0 : K)
    (hf1 : f1.eval r h a1 a0 = 0) (hf2 : f2.eval r h a1 a0 = 0) (hf3 : f3.eval r h a1 a0 = 0)
    (hg1 : g1.eval r h a1 a0 = 0) (hg2 : g2.eval r h a1 a0 = 0) (hg3 : g3.eval r h a1 a0 = 0)
    (ha11 : f1.c11 + f1.c17 * r ≠ 0) :
    (mkV03 f1 f2 f3 g1 g2 g3).eval r = 0 ∧ (mkV12 f1 f2 f3 g1 g2 g3).eval r = 0 := by
  have hh1 : (mkH1 f2 f3).eval r h a1 a0 = 0 := eval_mkH1 f2 f3 r h a1 a0 hf2 hf3
  have hh2 : (mkH2 f2 g1 g2).eval r h a1 a0 = 0 :=
    eval_mkKillA12 f2 (mkGA g1 g2) r h a1 a0 hf2 (eval_mkGA g1 g2 r h a1 a0 hg1 hg2)
  have hh3 : (mkH3 f2 g1 g3).eval r h a1 a0 = 0 :=
    eval_mkKillA12 f2 (mkGA g1 g3) r h a1 a0 hf2 (eval_mkGA g1 g3 r h a1 a0 hg1 hg3)
  have ha11' : evalRXH r h (p_a11 f1) ≠ 0 := by
    simpa [p_a11, map_add, evalRXH_mon2] using ha11
  rw [eval_f1_split] at hf1
  rw [eval_f6_split] at hf2 hh1
  have h1c := mkH1_c24 f2 f3
  have hq2h1 : evalRXH r h (p6_q2 (mkH1 f2 f3)) = 0 := by simp [p6_q2, evalRXH_mon2, h1c]
  rw [hq2h1, zero_mul, add_zero] at hh1
  obtain ⟨z2a, z2b, z2c⟩ := mkH2_zeros f2 g1 g2
  obtain ⟨z3a, z3b, z3c⟩ := mkH3_zeros f2 g1 g3
  rw [eval_f7_split _ _ _ _ _ z2a z2b z2c] at hh2
  rw [eval_f7_split _ _ _ _ _ z3a z3b z3c] at hh3
  have hU0 : evalRXH r h (mkU0 f1 f2 f3) = 0 := by
    apply mul_left_cancel₀ ha11'
    rw [mul_zero]
    simp only [mkU0, map_add, map_sub, map_mul, map_pow]
    set A := evalRXH r h (p_a11 f1)
    set B1 := evalRXH r h (p_b1 f1); set B0 := evalRXH r h (p_b0 f1)
    set Q2 := evalRXH r h (p6_q2 f2); set Q1 := evalRXH r h (p6_q1 f2); set Q0 := evalRXH r h (p6_q0 f2)
    set Aq := evalRXH r h (p6_a1 f2)
    set Ah := evalRXH r h (p6_a1 (mkH1 f2 f3)); set D1 := evalRXH r h (p6_q1 (mkH1 f2 f3))
    set D0 := evalRXH r h (p6_q0 (mkH1 f2 f3))
    have hL : (A * D1 - Ah * B1) * a1 + (A * D0 - Ah * B0) = 0 := by
      linear_combination A * hh1 - Ah * hf1
    have hQ : (A * Q2) * a1 ^ 2 + (A * Q1 - Aq * B1) * a1 + (A * Q0 - Aq * B0) = 0 := by
      linear_combination A * hf2 - Aq * hf1
    linear_combination
      (A * D1 - Ah * B1) ^ 2 * hQ -
      ((A * Q2) * (A * D1 - Ah * B1) * a1 - (A * Q2) * (A * D0 - Ah * B0) +
        (A * Q1 - Aq * B1) * (A * D1 - Ah * B1)) * hL
  have hUlin : ∀ (Ai Di1 Di0 Aj Dj1 Dj0 : RXH K),
      evalRXH r h Ai * a0 + evalRXH r h Di1 * a1 + evalRXH r h Di0 = 0 →
      evalRXH r h Aj * a0 + evalRXH r h Dj1 * a1 + evalRXH r h Dj0 = 0 →
      evalRXH r h (mkUlin (p_a11 f1) (p_b1 f1) (p_b0 f1) Ai Di1 Di0 Aj Dj1 Dj0) = 0 := by
    intro Ai Di1 Di0 Aj Dj1 Dj0 hi hj
    apply mul_left_cancel₀ ha11'
    rw [mul_zero]
    simp only [mkUlin, map_add, map_sub, map_mul]
    set A := evalRXH r h (p_a11 f1)
    set B1 := evalRXH r h (p_b1 f1); set B0 := evalRXH r h (p_b0 f1)
    set ai := evalRXH r h Ai; set di1 := evalRXH r h Di1; set di0 := evalRXH r h Di0
    set aj := evalRXH r h Aj; set dj1 := evalRXH r h Dj1; set dj0 := evalRXH r h Dj0
    have hLi : (A * di1 - ai * B1) * a1 + (A * di0 - ai * B0) = 0 := by linear_combination A * hi - ai * hf1
    have hLj : (A * dj1 - aj * B1) * a1 + (A * dj0 - aj * B0) = 0 := by linear_combination A * hj - aj * hf1
    linear_combination (A * di1 - ai * B1) * hLj - (A * dj1 - aj * B1) * hLi
  have hU1 : evalRXH r h (mkU1 f1 f2 f3 g1 g2) = 0 := hUlin _ _ _ _ _ _ hh1 hh2
  have hU2 : evalRXH r h (mkU2 f1 f2 f3 g1 g3) = 0 := hUlin _ _ _ _ _ _ hh1 hh3
  have hU3 : evalRXH r h (mkU3 f1 f2 g1 g2 g3) = 0 := hUlin _ _ _ _ _ _ hh2 hh3
  have res_zero : ∀ (P Q : RXH K) (d1 d2 : ℕ), P.natDegree ≤ d1 → Q.natDegree ≤ d2 → (d1 ≠ 0 ∨ d2 ≠ 0) →
      evalRXH r h P = 0 → evalRXH r h Q = 0 → (P.resultant Q d1 d2).eval r = 0 := by
    intro P Q d1 d2 hp hq hmn ep eq
    change Polynomial.evalRingHom r (P.resultant Q d1 d2) = 0
    rw [← Polynomial.resultant_map_map]
    have hp' : (P.map (Polynomial.evalRingHom r)).natDegree ≤ d1 := (natDegree_map_le).trans hp
    have hq' : (Q.map (Polynomial.evalRingHom r)).natDegree ≤ d2 := (natDegree_map_le).trans hq
    obtain ⟨u, v, _, _, huv⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant _ _ hp' hq' hmn
    have hv := congrArg (Polynomial.eval h) huv
    change Polynomial.eval h (P.map (Polynomial.evalRingHom r)) = 0 at ep
    change Polynomial.eval h (Q.map (Polynomial.evalRingHom r)) = 0 at eq
    simpa [Polynomial.eval_add, Polynomial.eval_mul, ep, eq, eq_comm] using hv
  exact ⟨res_zero _ _ 7 5 (natDegree_le_of_hasWDeg (wdeg_U0 f1 f2 f3) (by decide))
      (natDegree_mkU3 f1 f2 g1 g2 g3) (Or.inl (by decide)) hU0 hU3,
    res_zero _ _ 5 5 (natDegree_le_of_hasWDeg (wdeg_U1 f1 f2 f3 g1 g2) (by decide))
      (natDegree_le_of_hasWDeg (wdeg_U2 f1 f2 f3 g1 g3) (by decide)) (Or.inl (by decide)) hU1 hU2⟩

-- Degenerate case: a11(r) = c0 + c1 * r = 0 (homogenized with c1^7, ZERO division!):
def homTerm {R : Type*} [CommRing R] (c0 c1 : R) (er eh : ℕ) (v : R) : Polynomial R :=
  C (v * (-c0) ^ er * c1 ^ (7 - er)) * X ^ eh

theorem map_homTerm {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c0 c1 : R)
    (er eh : ℕ) (v : R) :
    (homTerm c0 c1 er eh v).map φ = homTerm (φ c0) (φ c1) er eh (φ v) := by
  simp [homTerm]

theorem eval_homTerm {R : Type*} [CommRing R] (c0 c1 r h : R) (er eh : ℕ) (her : er ≤ 7)
    (ha : c0 + c1 * r = 0) (v : R) :
    (homTerm c0 c1 er eh v).eval h = c1 ^ 7 * (v * r ^ er * h ^ eh) := by
  have hcr : c1 * r = -c0 := eq_neg_of_add_eq_zero_right ha
  simp only [homTerm, eval_mul, eval_C, eval_pow, eval_X]
  rw [← hcr, mul_pow]
  have hp : c1 ^ er * c1 ^ (7 - er) = c1 ^ 7 := by rw [← pow_add, Nat.add_sub_of_le her]
  calc
    v * (c1 ^ er * r ^ er) * c1 ^ (7 - er) * h ^ eh
        = (c1 ^ er * c1 ^ (7 - er)) * (v * r ^ er * h ^ eh) := by ring
    _ = c1 ^ 7 * (v * r ^ er * h ^ eh) := by rw [hp]

def h_b1 {R : Type*} [CommRing R] (f : G5 R) : Polynomial R :=
  homTerm f.c11 f.c17 0 0 f.c6 + homTerm f.c11 f.c17 1 0 f.c10 +
  homTerm f.c11 f.c17 2 0 f.c15 + homTerm f.c11 f.c17 0 1 f.c16

def h_b0 {R : Type*} [CommRing R] (f : G5 R) : Polynomial R :=
  homTerm f.c11 f.c17 0 0 f.c0 + homTerm f.c11 f.c17 1 0 f.c1 + homTerm f.c11 f.c17 2 0 f.c2 +
  homTerm f.c11 f.c17 0 1 f.c3 + homTerm f.c11 f.c17 3 0 f.c4 + homTerm f.c11 f.c17 1 1 f.c5 +
  homTerm f.c11 f.c17 4 0 f.c7 + homTerm f.c11 f.c17 2 1 f.c8 + homTerm f.c11 f.c17 0 2 f.c9 +
  homTerm f.c11 f.c17 5 0 f.c12 + homTerm f.c11 f.c17 3 1 f.c13 + homTerm f.c11 f.c17 1 2 f.c14

def h6_a1 {R : Type*} [CommRing R] (c0 c1 : R) (f : G6 R) : Polynomial R :=
  homTerm c0 c1 0 0 f.c11 + homTerm c0 c1 1 0 f.c17 +
  homTerm c0 c1 2 0 f.c25 + homTerm c0 c1 0 1 f.c26

def h6_q2 {R : Type*} [CommRing R] (c0 c1 : R) (f : G6 R) : Polynomial R :=
  homTerm c0 c1 0 0 f.c24

def h6_q1 {R : Type*} [CommRing R] (c0 c1 : R) (f : G6 R) : Polynomial R :=
  homTerm c0 c1 0 0 f.c6 + homTerm c0 c1 1 0 f.c10 + homTerm c0 c1 2 0 f.c15 +
  homTerm c0 c1 0 1 f.c16 + homTerm c0 c1 3 0 f.c22 + homTerm c0 c1 1 1 f.c23

def h6_q0 {R : Type*} [CommRing R] (c0 c1 : R) (f : G6 R) : Polynomial R :=
  homTerm c0 c1 0 0 f.c0 + homTerm c0 c1 1 0 f.c1 + homTerm c0 c1 2 0 f.c2 +
  homTerm c0 c1 0 1 f.c3 + homTerm c0 c1 3 0 f.c4 + homTerm c0 c1 1 1 f.c5 +
  homTerm c0 c1 4 0 f.c7 + homTerm c0 c1 2 1 f.c8 + homTerm c0 c1 0 2 f.c9 +
  homTerm c0 c1 5 0 f.c12 + homTerm c0 c1 3 1 f.c13 + homTerm c0 c1 1 2 f.c14 +
  homTerm c0 c1 6 0 f.c18 + homTerm c0 c1 4 1 f.c19 + homTerm c0 c1 2 2 f.c20 +
  homTerm c0 c1 0 3 f.c21

def h7_a1 {R : Type*} [CommRing R] (c0 c1 : R) (f : G7 R) : Polynomial R :=
  homTerm c0 c1 0 0 f.c11 + homTerm c0 c1 1 0 f.c17 + homTerm c0 c1 2 0 f.c25 +
  homTerm c0 c1 0 1 f.c26 + homTerm c0 c1 3 0 f.c35 + homTerm c0 c1 1 1 f.c36

def h7_d1 {R : Type*} [CommRing R] (c0 c1 : R) (f : G7 R) : Polynomial R :=
  homTerm c0 c1 0 0 f.c6 + homTerm c0 c1 1 0 f.c10 + homTerm c0 c1 2 0 f.c15 +
  homTerm c0 c1 0 1 f.c16 + homTerm c0 c1 3 0 f.c22 + homTerm c0 c1 1 1 f.c23 +
  homTerm c0 c1 4 0 f.c31 + homTerm c0 c1 2 1 f.c32 + homTerm c0 c1 0 2 f.c33

def h7_d0 {R : Type*} [CommRing R] (c0 c1 : R) (f : G7 R) : Polynomial R :=
  homTerm c0 c1 0 0 f.c0 + homTerm c0 c1 1 0 f.c1 + homTerm c0 c1 2 0 f.c2 +
  homTerm c0 c1 0 1 f.c3 + homTerm c0 c1 3 0 f.c4 + homTerm c0 c1 1 1 f.c5 +
  homTerm c0 c1 4 0 f.c7 + homTerm c0 c1 2 1 f.c8 + homTerm c0 c1 0 2 f.c9 +
  homTerm c0 c1 5 0 f.c12 + homTerm c0 c1 3 1 f.c13 + homTerm c0 c1 1 2 f.c14 +
  homTerm c0 c1 6 0 f.c18 + homTerm c0 c1 4 1 f.c19 + homTerm c0 c1 2 2 f.c20 +
  homTerm c0 c1 0 3 f.c21 + homTerm c0 c1 7 0 f.c27 + homTerm c0 c1 5 1 f.c28 +
  homTerm c0 c1 3 2 f.c29 + homTerm c0 c1 1 3 f.c30

def mkPdeg {R : Type*} [CommRing R] (f1 : G5 R) (f2 f3 : G6 R) : Polynomial R :=
  let c0 := f1.c11; let c1 := f1.c17
  let h1 := mkH1 f2 f3
  let b1 := h_b1 f1; let b0 := h_b0 f1
  let A1 := h6_a1 c0 c1 f2; let q2 := h6_q2 c0 c1 f2; let q1 := h6_q1 c0 c1 f2; let q0 := h6_q0 c0 c1 f2
  let B1 := h6_a1 c0 c1 h1; let d1 := h6_q1 c0 c1 h1; let d0 := h6_q0 c0 c1 h1
  (-B1 * q2) * b0 ^ 2 - (A1 * d1 - B1 * q1) * b0 * b1 + (A1 * d0 - B1 * q0) * b1 ^ 2

def mkQdeg {R : Type*} [CommRing R] (f1 : G5 R) (f2 : G6 R) (g1 g2 : G7 R) : Polynomial R :=
  let c0 := f1.c11; let c1 := f1.c17
  let h2 := mkH2 f2 g1 g2
  let b1 := h_b1 f1; let b0 := h_b0 f1
  let A1 := h6_a1 c0 c1 f2; let q2 := h6_q2 c0 c1 f2; let q1 := h6_q1 c0 c1 f2; let q0 := h6_q0 c0 c1 f2
  let C1 := h7_a1 c0 c1 h2; let d1 := h7_d1 c0 c1 h2; let d0 := h7_d0 c0 c1 h2
  (-C1 * q2) * b0 ^ 2 - (A1 * d1 - C1 * q1) * b0 * b1 + (A1 * d0 - C1 * q0) * b1 ^ 2

theorem map_mkPdeg {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f1 : G5 R) (f2 f3 : G6 R) :
    (mkPdeg f1 f2 f3).map φ = mkPdeg (f1.map φ) (f2.map φ) (f3.map φ) := by
  simp only [mkPdeg, h_b1, h_b0, h6_a1, h6_q2, h6_q1, h6_q0,
    Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_neg,
    Polynomial.map_pow, map_homTerm]
  have h1 := map_mkH1 φ f2 f3
  rw [← h1]
  rfl

theorem map_mkQdeg {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f1 : G5 R) (f2 : G6 R) (g1 g2 : G7 R) :
    (mkQdeg f1 f2 g1 g2).map φ = mkQdeg (f1.map φ) (f2.map φ) (g1.map φ) (g2.map φ) := by
  simp only [mkQdeg, h_b1, h_b0, h6_a1, h6_q2, h6_q1, h6_q0, h7_a1, h7_d1, h7_d0,
    Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_neg,
    Polynomial.map_pow, map_homTerm]
  have h2 : (mkH2 f2 g1 g2).map φ = mkH2 (f2.map φ) (g1.map φ) (g2.map φ) := by
    simp only [mkH2, map_mkKillA12, map_mkGA]
  rw [← h2]
  rfl

private theorem deg_homTerm {R : Type*} [CommRing R] (c0 c1 : R) (er eh d : ℕ) (v : R) (h : eh ≤ d) :
    (homTerm c0 c1 er eh v).natDegree ≤ d :=
  (natDegree_C_mul_X_pow_le _ _).trans h

private theorem deg_add_le {R : Type*} [CommRing R] {P Q : Polynomial R} {d : ℕ}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) : (P + Q).natDegree ≤ d :=
  (natDegree_add_le P Q).trans (max_le hP hQ)

private theorem deg_sub_le {R : Type*} [CommRing R] {P Q : Polynomial R} {d : ℕ}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) : (P - Q).natDegree ≤ d :=
  (natDegree_sub_le P Q).trans (max_le hP hQ)

private theorem deg_mul_le {R : Type*} [CommRing R] {P Q : Polynomial R} {d1 d2 : ℕ}
    (hP : P.natDegree ≤ d1) (hQ : Q.natDegree ≤ d2) : (P * Q).natDegree ≤ d1 + d2 :=
  (natDegree_mul_le (p := P) (q := Q)).trans (Nat.add_le_add hP hQ)

private theorem deg_h_b1 {R : Type*} [CommRing R] (f : G5 R) : (h_b1 f).natDegree ≤ 1 :=
  deg_add_le (deg_add_le (deg_add_le (deg_homTerm _ _ 0 0 1 _ (by decide))
    (deg_homTerm _ _ 1 0 1 _ (by decide))) (deg_homTerm _ _ 2 0 1 _ (by decide)))
    (deg_homTerm _ _ 0 1 1 _ (by decide))

private theorem deg_h_b0 {R : Type*} [CommRing R] (f : G5 R) : (h_b0 f).natDegree ≤ 2 :=
  deg_add_le (deg_add_le (deg_add_le (deg_add_le (deg_add_le (deg_add_le
    (deg_add_le (deg_add_le (deg_add_le (deg_add_le (deg_add_le
      (deg_homTerm _ _ 0 0 2 _ (by decide)) (deg_homTerm _ _ 1 0 2 _ (by decide)))
      (deg_homTerm _ _ 2 0 2 _ (by decide))) (deg_homTerm _ _ 0 1 2 _ (by decide)))
      (deg_homTerm _ _ 3 0 2 _ (by decide))) (deg_homTerm _ _ 1 1 2 _ (by decide)))
      (deg_homTerm _ _ 4 0 2 _ (by decide))) (deg_homTerm _ _ 2 1 2 _ (by decide)))
      (deg_homTerm _ _ 0 2 2 _ (by decide))) (deg_homTerm _ _ 5 0 2 _ (by decide)))
      (deg_homTerm _ _ 3 1 2 _ (by decide))) (deg_homTerm _ _ 1 2 2 _ (by decide))

private theorem deg_h6_a1 {R : Type*} [CommRing R] (c0 c1 : R) (f : G6 R) : (h6_a1 c0 c1 f).natDegree ≤ 1 :=
  deg_add_le (deg_add_le (deg_add_le (deg_homTerm _ _ 0 0 1 _ (by decide))
    (deg_homTerm _ _ 1 0 1 _ (by decide))) (deg_homTerm _ _ 2 0 1 _ (by decide)))
    (deg_homTerm _ _ 0 1 1 _ (by decide))

private theorem deg_h6_q2 {R : Type*} [CommRing R] (c0 c1 : R) (f : G6 R) : (h6_q2 c0 c1 f).natDegree ≤ 0 :=
  deg_homTerm _ _ 0 0 0 _ (by decide)

private theorem deg_h6_q1 {R : Type*} [CommRing R] (c0 c1 : R) (f : G6 R) : (h6_q1 c0 c1 f).natDegree ≤ 1 :=
  deg_add_le (deg_add_le (deg_add_le (deg_add_le (deg_add_le
    (deg_homTerm _ _ 0 0 1 _ (by decide)) (deg_homTerm _ _ 1 0 1 _ (by decide)))
    (deg_homTerm _ _ 2 0 1 _ (by decide))) (deg_homTerm _ _ 0 1 1 _ (by decide)))
    (deg_homTerm _ _ 3 0 1 _ (by decide))) (deg_homTerm _ _ 1 1 1 _ (by decide))

private theorem deg_h6_q0 {R : Type*} [CommRing R] (c0 c1 : R) (f : G6 R) : (h6_q0 c0 c1 f).natDegree ≤ 3 :=
  deg_add_le (deg_add_le (deg_add_le (deg_add_le (deg_add_le (deg_add_le
    (deg_add_le (deg_add_le (deg_add_le (deg_add_le (deg_add_le (deg_add_le
      (deg_add_le (deg_add_le (deg_add_le
        (deg_homTerm _ _ 0 0 3 _ (by decide)) (deg_homTerm _ _ 1 0 3 _ (by decide)))
        (deg_homTerm _ _ 2 0 3 _ (by decide))) (deg_homTerm _ _ 0 1 3 _ (by decide)))
        (deg_homTerm _ _ 3 0 3 _ (by decide))) (deg_homTerm _ _ 1 1 3 _ (by decide)))
        (deg_homTerm _ _ 4 0 3 _ (by decide))) (deg_homTerm _ _ 2 1 3 _ (by decide)))
        (deg_homTerm _ _ 0 2 3 _ (by decide))) (deg_homTerm _ _ 5 0 3 _ (by decide)))
        (deg_homTerm _ _ 3 1 3 _ (by decide))) (deg_homTerm _ _ 1 2 3 _ (by decide)))
        (deg_homTerm _ _ 6 0 3 _ (by decide))) (deg_homTerm _ _ 4 1 3 _ (by decide)))
        (deg_homTerm _ _ 2 2 3 _ (by decide))) (deg_homTerm _ _ 0 3 3 _ (by decide))

private theorem deg_h7_a1 {R : Type*} [CommRing R] (c0 c1 : R) (f : G7 R) : (h7_a1 c0 c1 f).natDegree ≤ 1 :=
  deg_add_le (deg_add_le (deg_add_le (deg_add_le (deg_add_le
    (deg_homTerm _ _ 0 0 1 _ (by decide)) (deg_homTerm _ _ 1 0 1 _ (by decide)))
    (deg_homTerm _ _ 2 0 1 _ (by decide))) (deg_homTerm _ _ 0 1 1 _ (by decide)))
    (deg_homTerm _ _ 3 0 1 _ (by decide))) (deg_homTerm _ _ 1 1 1 _ (by decide))

private theorem deg_h7_d1 {R : Type*} [CommRing R] (c0 c1 : R) (f : G7 R) : (h7_d1 c0 c1 f).natDegree ≤ 2 :=
  deg_add_le (deg_add_le (deg_add_le (deg_add_le (deg_add_le (deg_add_le
    (deg_add_le (deg_add_le
      (deg_homTerm _ _ 0 0 2 _ (by decide)) (deg_homTerm _ _ 1 0 2 _ (by decide)))
      (deg_homTerm _ _ 2 0 2 _ (by decide))) (deg_homTerm _ _ 0 1 2 _ (by decide)))
      (deg_homTerm _ _ 3 0 2 _ (by decide))) (deg_homTerm _ _ 1 1 2 _ (by decide)))
      (deg_homTerm _ _ 4 0 2 _ (by decide))) (deg_homTerm _ _ 2 1 2 _ (by decide)))
      (deg_homTerm _ _ 0 2 2 _ (by decide))

private theorem deg_h7_d0 {R : Type*} [CommRing R] (c0 c1 : R) (f : G7 R) : (h7_d0 c0 c1 f).natDegree ≤ 3 :=
  deg_add_le (deg_add_le (deg_add_le (deg_add_le (deg_add_le (deg_add_le
    (deg_add_le (deg_add_le (deg_add_le (deg_add_le (deg_add_le (deg_add_le
      (deg_add_le (deg_add_le (deg_add_le (deg_add_le (deg_add_le (deg_add_le
        (deg_add_le
          (deg_homTerm _ _ 0 0 3 _ (by decide)) (deg_homTerm _ _ 1 0 3 _ (by decide)))
          (deg_homTerm _ _ 2 0 3 _ (by decide))) (deg_homTerm _ _ 0 1 3 _ (by decide)))
          (deg_homTerm _ _ 3 0 3 _ (by decide))) (deg_homTerm _ _ 1 1 3 _ (by decide)))
          (deg_homTerm _ _ 4 0 3 _ (by decide))) (deg_homTerm _ _ 2 1 3 _ (by decide)))
          (deg_homTerm _ _ 0 2 3 _ (by decide))) (deg_homTerm _ _ 5 0 3 _ (by decide)))
          (deg_homTerm _ _ 3 1 3 _ (by decide))) (deg_homTerm _ _ 1 2 3 _ (by decide)))
          (deg_homTerm _ _ 6 0 3 _ (by decide))) (deg_homTerm _ _ 4 1 3 _ (by decide)))
          (deg_homTerm _ _ 2 2 3 _ (by decide))) (deg_homTerm _ _ 0 3 3 _ (by decide)))
          (deg_homTerm _ _ 7 0 3 _ (by decide))) (deg_homTerm _ _ 5 1 3 _ (by decide)))
          (deg_homTerm _ _ 3 2 3 _ (by decide))) (deg_homTerm _ _ 1 3 3 _ (by decide))

theorem natDegree_mkPdeg {R : Type*} [CommRing R] (f1 : G5 R) (f2 f3 : G6 R) :
    (mkPdeg f1 f2 f3).natDegree ≤ 6 := by
  unfold mkPdeg
  have h1 : (-(h6_a1 f1.c11 f1.c17 (mkH1 f2 f3)) * h6_q2 f1.c11 f1.c17 f2 * h_b0 f1 ^ 2).natDegree ≤ 6 := by
    rw [pow_two]
    have ha : (-(h6_a1 f1.c11 f1.c17 (mkH1 f2 f3))).natDegree ≤ 1 := by
      rw [natDegree_neg]; exact deg_h6_a1 _ _ _
    exact (deg_mul_le (deg_mul_le ha (deg_h6_q2 _ _ _)) (deg_mul_le (deg_h_b0 _) (deg_h_b0 _))).trans (by decide)
  have h2 : ((h6_a1 f1.c11 f1.c17 f2 * h6_q1 f1.c11 f1.c17 (mkH1 f2 f3) -
      h6_a1 f1.c11 f1.c17 (mkH1 f2 f3) * h6_q1 f1.c11 f1.c17 f2) * h_b0 f1 * h_b1 f1).natDegree ≤ 6 :=
    (deg_mul_le (deg_mul_le (deg_sub_le (deg_mul_le (deg_h6_a1 _ _ _) (deg_h6_q1 _ _ _))
      (deg_mul_le (deg_h6_a1 _ _ _) (deg_h6_q1 _ _ _))) (deg_h_b0 _)) (deg_h_b1 _)).trans (by decide)
  have h3 : ((h6_a1 f1.c11 f1.c17 f2 * h6_q0 f1.c11 f1.c17 (mkH1 f2 f3) -
      h6_a1 f1.c11 f1.c17 (mkH1 f2 f3) * h6_q0 f1.c11 f1.c17 f2) * h_b1 f1 ^ 2).natDegree ≤ 6 := by
    rw [pow_two]
    exact (deg_mul_le (deg_sub_le (deg_mul_le (deg_h6_a1 _ _ _) (deg_h6_q0 _ _ _))
      (deg_mul_le (deg_h6_a1 _ _ _) (deg_h6_q0 _ _ _))) (deg_mul_le (deg_h_b1 _) (deg_h_b1 _))).trans (by decide)
  exact deg_add_le (deg_sub_le h1 h2) h3

theorem natDegree_mkQdeg {R : Type*} [CommRing R] (f1 : G5 R) (f2 : G6 R) (g1 g2 : G7 R) :
    (mkQdeg f1 f2 g1 g2).natDegree ≤ 6 := by
  unfold mkQdeg
  have h1 : (-(h7_a1 f1.c11 f1.c17 (mkH2 f2 g1 g2)) * h6_q2 f1.c11 f1.c17 f2 * h_b0 f1 ^ 2).natDegree ≤ 6 := by
    rw [pow_two]
    have ha : (-(h7_a1 f1.c11 f1.c17 (mkH2 f2 g1 g2))).natDegree ≤ 1 := by
      rw [natDegree_neg]; exact deg_h7_a1 _ _ _
    exact (deg_mul_le (deg_mul_le ha (deg_h6_q2 _ _ _)) (deg_mul_le (deg_h_b0 _) (deg_h_b0 _))).trans (by decide)
  have h2 : ((h6_a1 f1.c11 f1.c17 f2 * h7_d1 f1.c11 f1.c17 (mkH2 f2 g1 g2) -
      h7_a1 f1.c11 f1.c17 (mkH2 f2 g1 g2) * h6_q1 f1.c11 f1.c17 f2) * h_b0 f1 * h_b1 f1).natDegree ≤ 6 :=
    (deg_mul_le (deg_mul_le (deg_sub_le (deg_mul_le (deg_h6_a1 _ _ _) (deg_h7_d1 _ _ _))
      ((deg_mul_le (deg_h7_a1 _ _ _) (deg_h6_q1 _ _ _)).trans (by decide))) (deg_h_b0 _)) (deg_h_b1 _)).trans (by decide)
  have h3 : ((h6_a1 f1.c11 f1.c17 f2 * h7_d0 f1.c11 f1.c17 (mkH2 f2 g1 g2) -
      h7_a1 f1.c11 f1.c17 (mkH2 f2 g1 g2) * h6_q0 f1.c11 f1.c17 f2) * h_b1 f1 ^ 2).natDegree ≤ 6 := by
    rw [pow_two]
    exact (deg_mul_le (deg_sub_le (deg_mul_le (deg_h6_a1 _ _ _) (deg_h7_d0 _ _ _))
      (deg_mul_le (deg_h7_a1 _ _ _) (deg_h6_q0 _ _ _))) (deg_mul_le (deg_h_b1 _) (deg_h_b1 _))).trans (by decide)
  exact deg_add_le (deg_sub_le h1 h2) h3

theorem degen_elim {K : Type*} [Field K]
    (f1 : G5 K) (f2 f3 : G6 K) (g1 g2 : G7 K) (r h a1 a0 : K)
    (hf1 : f1.eval r h a1 a0 = 0) (hf2 : f2.eval r h a1 a0 = 0) (hf3 : f3.eval r h a1 a0 = 0)
    (hg1 : g1.eval r h a1 a0 = 0) (hg2 : g2.eval r h a1 a0 = 0)
    (ha11 : f1.c11 + f1.c17 * r = 0) :
    (mkPdeg f1 f2 f3).eval h = 0 ∧ (mkQdeg f1 f2 g1 g2).eval h = 0 := by
  have hh1 : (mkH1 f2 f3).eval r h a1 a0 = 0 := eval_mkH1 f2 f3 r h a1 a0 hf2 hf3
  have hh2 : (mkH2 f2 g1 g2).eval r h a1 a0 = 0 :=
    eval_mkKillA12 f2 (mkGA g1 g2) r h a1 a0 hf2 (eval_mkGA g1 g2 r h a1 a0 hg1 hg2)
  have ht0 := eval_homTerm f1.c11 f1.c17 r h 0
  have ht1 := eval_homTerm f1.c11 f1.c17 r h 1
  have ht2 := eval_homTerm f1.c11 f1.c17 r h 2
  have ht3 := eval_homTerm f1.c11 f1.c17 r h 3
  have ht4 := eval_homTerm f1.c11 f1.c17 r h 4
  have ht5 := eval_homTerm f1.c11 f1.c17 r h 5
  have ht6 := eval_homTerm f1.c11 f1.c17 r h 6
  have ht7 := eval_homTerm f1.c11 f1.c17 r h 7
  have e1 : (h_b1 f1).eval h * a1 + (h_b0 f1).eval h = 0 := by
    have hsplit : (h_b1 f1).eval h * a1 + (h_b0 f1).eval h =
        f1.c17 ^ 7 * (f1.eval r h a1 a0 - (f1.c11 + f1.c17 * r) * a0) := by
      simp only [h_b1, h_b0, G5.eval, eval_add,
        ht0 _ (by decide) ha11, ht1 _ (by decide) ha11, ht2 _ (by decide) ha11,
        ht3 _ (by decide) ha11, ht4 _ (by decide) ha11, ht5 _ (by decide) ha11]; ring
    rw [hsplit, hf1, ha11]; ring
  have e2 : (h6_a1 f1.c11 f1.c17 f2).eval h * a0 + (h6_q2 f1.c11 f1.c17 f2).eval h * a1 ^ 2 +
      (h6_q1 f1.c11 f1.c17 f2).eval h * a1 + (h6_q0 f1.c11 f1.c17 f2).eval h = 0 := by
    have hsplit : (h6_a1 f1.c11 f1.c17 f2).eval h * a0 + (h6_q2 f1.c11 f1.c17 f2).eval h * a1 ^ 2 +
        (h6_q1 f1.c11 f1.c17 f2).eval h * a1 + (h6_q0 f1.c11 f1.c17 f2).eval h =
        f1.c17 ^ 7 * f2.eval r h a1 a0 := by
      simp only [h6_a1, h6_q2, h6_q1, h6_q0, G6.eval, eval_add,
        ht0 _ (by decide) ha11, ht1 _ (by decide) ha11, ht2 _ (by decide) ha11,
        ht3 _ (by decide) ha11, ht4 _ (by decide) ha11, ht5 _ (by decide) ha11,
        ht6 _ (by decide) ha11]; ring
    rw [hsplit, hf2, mul_zero]
  have e3 : (h6_a1 f1.c11 f1.c17 (mkH1 f2 f3)).eval h * a0 +
      (h6_q1 f1.c11 f1.c17 (mkH1 f2 f3)).eval h * a1 +
      (h6_q0 f1.c11 f1.c17 (mkH1 f2 f3)).eval h = 0 := by
    have h1c := mkH1_c24 f2 f3
    have hsplit : (h6_a1 f1.c11 f1.c17 (mkH1 f2 f3)).eval h * a0 +
        (h6_q1 f1.c11 f1.c17 (mkH1 f2 f3)).eval h * a1 +
        (h6_q0 f1.c11 f1.c17 (mkH1 f2 f3)).eval h =
        f1.c17 ^ 7 * (mkH1 f2 f3).eval r h a1 a0 := by
      simp only [h6_a1, h6_q1, h6_q0, G6.eval, h1c, eval_add,
        ht0 _ (by decide) ha11, ht1 _ (by decide) ha11, ht2 _ (by decide) ha11,
        ht3 _ (by decide) ha11, ht4 _ (by decide) ha11, ht5 _ (by decide) ha11,
        ht6 _ (by decide) ha11]; ring
    rw [hsplit, hh1, mul_zero]
  have e4 : (h7_a1 f1.c11 f1.c17 (mkH2 f2 g1 g2)).eval h * a0 +
      (h7_d1 f1.c11 f1.c17 (mkH2 f2 g1 g2)).eval h * a1 +
      (h7_d0 f1.c11 f1.c17 (mkH2 f2 g1 g2)).eval h = 0 := by
    obtain ⟨z2a, z2b, z2c⟩ := mkH2_zeros f2 g1 g2
    have hsplit : (h7_a1 f1.c11 f1.c17 (mkH2 f2 g1 g2)).eval h * a0 +
        (h7_d1 f1.c11 f1.c17 (mkH2 f2 g1 g2)).eval h * a1 +
        (h7_d0 f1.c11 f1.c17 (mkH2 f2 g1 g2)).eval h =
        f1.c17 ^ 7 * (mkH2 f2 g1 g2).eval r h a1 a0 := by
      simp only [h7_a1, h7_d1, h7_d0, G7.eval, z2a, z2b, z2c, eval_add,
        ht0 _ (by decide) ha11, ht1 _ (by decide) ha11, ht2 _ (by decide) ha11,
        ht3 _ (by decide) ha11, ht4 _ (by decide) ha11, ht5 _ (by decide) ha11,
        ht6 _ (by decide) ha11, ht7 _ (by decide) ha11]; ring
    rw [hsplit, hh2, mul_zero]
  have step : ∀ (B1 D1 D0 : K), B1 * a0 + D1 * a1 + D0 = 0 →
      (-B1 * (h6_q2 f1.c11 f1.c17 f2).eval h) * (h_b0 f1).eval h ^ 2 -
      ((h6_a1 f1.c11 f1.c17 f2).eval h * D1 - B1 * (h6_q1 f1.c11 f1.c17 f2).eval h) *
        (h_b0 f1).eval h * (h_b1 f1).eval h +
      ((h6_a1 f1.c11 f1.c17 f2).eval h * D0 - B1 * (h6_q0 f1.c11 f1.c17 f2).eval h) *
        (h_b1 f1).eval h ^ 2 = 0 := by
    intro B1 D1 D0 hB
    set A1 := (h6_a1 f1.c11 f1.c17 f2).eval h
    set q2 := (h6_q2 f1.c11 f1.c17 f2).eval h
    set q1 := (h6_q1 f1.c11 f1.c17 f2).eval h
    set q0 := (h6_q0 f1.c11 f1.c17 f2).eval h
    set b1 := (h_b1 f1).eval h; set b0 := (h_b0 f1).eval h
    have hq : (-B1 * q2) * a1 ^ 2 + (A1 * D1 - B1 * q1) * a1 + (A1 * D0 - B1 * q0) = 0 := by
      linear_combination A1 * hB - B1 * e2
    linear_combination
      b1 ^ 2 * hq - ((-B1 * q2) * b1 * a1 - (-B1 * q2) * b0 + (A1 * D1 - B1 * q1) * b1) * e1
  constructor
  · simp only [mkPdeg, eval_add, eval_sub, eval_mul, eval_neg, eval_pow]
    exact step _ _ _ e3
  · simp only [mkQdeg, eval_add, eval_sub, eval_mul, eval_neg, eval_pow]
    exact step _ _ _ e4

end B1Elimination
