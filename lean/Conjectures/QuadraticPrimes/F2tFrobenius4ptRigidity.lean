import Conjectures.QuadraticPrimes.F2tFrobenius4ptRigidity.DetMod8
import Conjectures.QuadraticPrimes.F2tFrobenius4ptRigidity.EulerTrace
import Conjectures.QuadraticPrimes.F2tFrobenius4ptRigidity.ResultantBridge
import Conjectures.QuadraticPrimes.F2tFrobenius4ptRigidity.StickelbergerMod8
import Mathlib.Tactic

/-!
Proof of `Conjectures.QuadraticPrimes.F2tFrobenius4ptRigidity`:
For every monic `F : (ZMod 2)[X]` with `1 ≤ F.natDegree`,
  `μ(F^2 + X) * μ((F+1)^2 + X) * μ((F+X)^2 + X) * μ((F+X+1)^2 + X) = (-1)^(F.natDegree)`.

Helper modules `DetMod8`, `EulerTrace`, `ResultantBridge`, and `StickelbergerMod8` are
adapted from https://github.com/CappuChira/fq-char2-full-chowla-collapse
(commit cc6df1b, MIT License, Copyright (c) 2026 CappuChira).
-/

namespace Conjectures.QuadraticPrimes.F2tFrobenius4ptRigidityAux

open Polynomial Matrix
open Conjectures.QuadraticPrimes.F2tFrobenius4ptRigidity

/-! ### Section 1: Companion matrix, `2 * e2Mat = (trace)^2 - trace(M^2)`, and polynomial helpers -/

private lemma companionMat_eq (F : ℤ[X]) :
    ResultantBridge.companionMat F = EulerTrace.companionMat F := by
  ext i j
  simp only [ResultantBridge.companionMat, ResultantBridge.companionMatAux,
    EulerTrace.companionMat, Matrix.of_apply]
  by_cases h1 : i.1 = j.1 + 1
  · have h2 : j.1 ≠ F.natDegree - 1 := by have := i.2; omega
    simp only [h1, ↓reduceIte]
    simp only [h2, ↓reduceIte]
    ring
  · by_cases h2 : j.1 = F.natDegree - 1
    · simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      ring
    · simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      ring

private lemma trace_aeval_companionMat {F : ℤ[X]} (hF : F.Monic) (h1 : 1 ≤ F.natDegree) (P : ℤ[X]) :
    Matrix.trace (Polynomial.aeval (ResultantBridge.companionMat F) P) =
      ((Polynomial.derivative F * P) %ₘ F).coeff (F.natDegree - 1) := by
  rw [companionMat_eq]
  exact EulerTrace.euler_trace_formula_companion hF h1

private lemma signedDisc13_eq_signedDisc10 {F : ℤ[X]} (hF : F.Monic) (hn : 1 ≤ F.natDegree) :
    StickelbergerMod8.signedDisc F = ResultantBridge.signedDisc F := by
  unfold StickelbergerMod8.signedDisc StickelbergerMod8.signedDiscAux ResultantBridge.signedDisc
  rw [ite_eq_right (by omega)]
  rw [ResultantBridge.polyRes_eq_resultant hF (Polynomial.derivative F)]

private lemma two_mul_e2Mat {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) :
    2 * DetMod8.e2Mat M = (Matrix.trace M) ^ 2 - Matrix.trace (M ^ 2) := by
  classical
  let f : Fin d → Fin d → ℤ := fun i j => M i i * M j j - M i j * M j i
  have hf_diag : ∀ i : Fin d, f i i = 0 := fun i => by dsimp [f]; ring
  have hf_symm : ∀ i j : Fin d, f j i = f i j := fun i j => by dsimp [f]; ring
  have htr_diff : (Matrix.trace M) ^ 2 - Matrix.trace (M ^ 2) =
      ∑ p : Fin d × Fin d, f p.1 p.2 := by
    rw [sq, Matrix.trace, Matrix.trace]
    simp only [Matrix.diag_apply, sq, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f]
    ring
  let ltPairs : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 < p.2)
  let gtPairs : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.2 < p.1)
  have hsum_all : ∑ p : Fin d × Fin d, f p.1 p.2 = 2 * ∑ p ∈ ltPairs, f p.1 p.2 := by
    have hgt : ∑ p ∈ gtPairs, f p.1 p.2 = ∑ p ∈ ltPairs, f p.1 p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [gtPairs, ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro p hp
        simp only [gtPairs, ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨(p.2, p.1), hp, rfl⟩
      · intro p _
        exact hf_symm p.2 p.1
    have hdisj : Disjoint ltPairs gtPairs := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [ltPairs, gtPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact lt_asymm hp1 hp2
    have hsplit : ∑ p : Fin d × Fin d, f p.1 p.2 =
        ∑ p ∈ ltPairs ∪ gtPairs, f p.1 p.2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro p _ hnot
      simp only [Finset.mem_union, ltPairs, gtPairs, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or] at hnot
      have heq : p.1 = p.2 := le_antisymm (not_lt.mp hnot.2) (not_lt.mp hnot.1)
      rw [heq, hf_diag]
    rw [hsplit, Finset.sum_union hdisj, hgt, two_mul]
  have hbij : DetMod8.e2Mat M = ∑ p ∈ ltPairs, f p.1 p.2 := by
    unfold DetMod8.e2Mat
    symm
    refine Finset.sum_bij (fun p _ => ({p.1, p.2} : Finset (Fin d))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hp.ne⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin d)) := by rw [← heq]; simp
      have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin d)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exact absurd (h1a.trans h2a.symm) hp₁.ne
      · exact Prod.ext h1a h2b
      · exfalso
        rw [h1b, h2a] at hp₁
        exact lt_asymm hp₁ hp₂
      · exact absurd (h1b.trans h2b.symm) hp₁.ne
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨(a, b), ?_, rfl⟩
        simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlt
      · refine ⟨(b, a), ?_, Finset.pair_comm b a⟩
        simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hgt
    · intro p hp
      simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      let s : Finset (Fin d) := {p.1, p.2}
      let e : Fin 2 ≃ s :=
        { toFun := fun i => if i = 0 then ⟨p.1, by simp [s]⟩ else ⟨p.2, by simp [s]⟩
          invFun := fun x => if x.1 = p.1 then 0 else 1
          left_inv := fun i => by
            fin_cases i
            · simp
            · simp [hp.ne.symm]
          right_inv := fun x => by
            rcases x with ⟨v, hv⟩
            simp only [s, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · simp
            · simp [hp.ne.symm] }
      have hdet :
          (M.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det =
          ((M.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).submatrix e e).det :=
        (Matrix.det_submatrix_equiv_self e _).symm
      rw [hdet, Matrix.det_fin_two]
      simp [e, f]
  rw [htr_diff, hsum_all, hbij]

private lemma coeff_mul_top {R : Type*} [Semiring R] {A B : R[X]} {a b : ℕ}
    (hA : A.natDegree ≤ a) (hB : B.natDegree ≤ b) :
    (A * B).coeff (a + b) = A.coeff a * B.coeff b := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (a, b)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    rcases lt_or_gt_of_ne (fun h : x.1 = a => hne (Prod.ext h (by omega))) with hlt | hgt
    · have hb : b < x.2 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB hb), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA hgt), zero_mul]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : a + b = a + b)) hnot

private lemma modByMonic_eq_of_sub_dvd {R : Type*} [CommRing R] [Nontrivial R] {A P r : R[X]}
    (hP : P.Monic) (hr : r.natDegree < P.natDegree) (q : R[X]) (heq : A = P * q + r) :
    A %ₘ P = r := by
  have hPq : P * q %ₘ P = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hP).mpr (dvd_mul_right P q)
  rw [heq, Polynomial.add_modByMonic, hPq, zero_add]
  have hdeg : r.degree < P.degree := by
    by_cases hr0 : r = 0
    · rw [hr0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hP.ne_zero]
      exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hP.ne_zero]
      exact WithBot.coe_lt_coe.mpr hr
  exact (Polynomial.modByMonic_eq_self_iff hP).mpr hdeg

private lemma monic_add_of_lt {R : Type*} [Semiring R] [Nontrivial R] {A B : R[X]}
    (hA : A.Monic) (hlt : B.natDegree < A.natDegree) : (A + B).Monic := by
  refine hA.add_of_left ?_
  by_cases hB : B = 0
  · rw [hB, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hA.ne_zero]
    exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree hB, Polynomial.degree_eq_natDegree hA.ne_zero]
    exact WithBot.coe_lt_coe.mpr hlt

private lemma natDegree_lt_add {R : Type*} [Semiring R] {A B : R[X]} {k : ℕ}
    (hA : A.natDegree < k) (hB : B.natDegree < k) :
    (A + B).natDegree < k :=
  lt_of_le_of_lt (Polynomial.natDegree_add_le A B) (max_lt hA hB)

private lemma natDegree_le_add {R : Type*} [Semiring R] {A B : R[X]} {k : ℕ}
    (hA : A.natDegree ≤ k) (hB : B.natDegree ≤ k) :
    (A + B).natDegree ≤ k :=
  le_trans (Polynomial.natDegree_add_le A B) (max_le hA hB)

private lemma zmod2_poly_add_self (A : (ZMod 2)[X]) : A + A = 0 := by
  ext j
  rw [Polynomial.coeff_add, Polynomial.coeff_zero]
  exact CharTwo.add_self_eq_zero _

private lemma zmod2_poly_two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  rw [show (2 : (ZMod 2)[X]) = 1 + 1 by ring]
  exact zmod2_poly_add_self 1

private lemma four_mul_neg_one_pow_zmod8 (n : ℕ) : 4 * (-1 : ZMod 8) ^ n = 4 := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih]
    decide

/-! ### Section 2: `signedDisc (G^2 + X) mod 8` for monic `G : ℤ[X]` of degree `n ≥ 2` -/

private lemma signedDisc_frobSq_mod8 {G : ℤ[X]} (hG : G.Monic) (hn : 2 ≤ G.natDegree) :
    let P := G ^ 2 + Polynomial.X
    let Q := G * Polynomial.derivative G
    let n := G.natDegree
    (StickelbergerMod8.signedDisc P : ZMod 8) =
      (-1 : ZMod 8) ^ n *
        (1 + 2 * (n : ZMod 8) + 4 * (((Q ^ 3 %ₘ P).coeff (2 * n - 1) : ℤ) : ZMod 8)) := by
  intro P Q n
  have hG2_monic : (G ^ 2).Monic := hG.pow 2
  have hG2_deg : (G ^ 2).natDegree = 2 * n := Polynomial.natDegree_pow G 2
  have hX_lt : (Polynomial.X : ℤ[X]).natDegree < (G ^ 2).natDegree := by
    rw [Polynomial.natDegree_X, hG2_deg]; omega
  have hP_monic : P.Monic := monic_add_of_lt hG2_monic hX_lt
  have hP_deg : P.natDegree = 2 * n := by
    dsimp only [P]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hX_lt, hG2_deg]
  have hderivP : Polynomial.derivative P = 1 + 2 * Q := by
    dsimp only [P, Q]
    simp only [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_X,
      Nat.cast_ofNat, map_ofNat]
    ring
  have hdG_deg : (Polynomial.derivative G).natDegree ≤ n - 1 :=
    Polynomial.natDegree_derivative_le G
  have hdG_top : (Polynomial.derivative G).coeff (n - 1) = (n : ℤ) := by
    rw [Polynomial.coeff_derivative]
    have h1 : n - 1 + 1 = n := by omega
    rw [h1, show G.coeff n = 1 from hG.coeff_natDegree, one_mul]
    exact_mod_cast h1
  have hQ_deg : Q.natDegree ≤ 2 * n - 1 := by
    calc Q.natDegree ≤ G.natDegree + (Polynomial.derivative G).natDegree := Polynomial.natDegree_mul_le
      _ ≤ n + (n - 1) := Nat.add_le_add_left hdG_deg n
      _ = 2 * n - 1 := by omega
  have hQ_top : Q.coeff (2 * n - 1) = (n : ℤ) := by
    have hsum : 2 * n - 1 = n + (n - 1) := by omega
    rw [hsum]
    dsimp only [Q]
    rw [coeff_mul_top le_rfl hdG_deg, hG.coeff_natDegree, hdG_top, one_mul]
  have hQ_mod : Q %ₘ P = Q :=
    modByMonic_eq_of_sub_dvd hP_monic (by rw [hP_deg]; omega) 0 (by simp)
  have hQ2_mod : Q ^ 2 %ₘ P = -(Polynomial.X * (Polynomial.derivative G) ^ 2) := by
    refine modByMonic_eq_of_sub_dvd hP_monic ?_ ((Polynomial.derivative G) ^ 2) ?_
    · rw [Polynomial.natDegree_neg, hP_deg]
      have h1 : (Polynomial.X * (Polynomial.derivative G) ^ 2).natDegree ≤
          1 + 2 * (n - 1) := by
        calc (Polynomial.X * (Polynomial.derivative G) ^ 2).natDegree
            ≤ (Polynomial.X : ℤ[X]).natDegree + ((Polynomial.derivative G) ^ 2).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 1 + 2 * (Polynomial.derivative G).natDegree := by
              rw [Polynomial.natDegree_X]
              exact Nat.add_le_add_left Polynomial.natDegree_pow_le 1
          _ ≤ 1 + 2 * (n - 1) := by omega
      omega
    · dsimp only [P, Q]; ring
  have hQ2_top : (Q ^ 2 %ₘ P).coeff (2 * n - 1) = -((n : ℤ) ^ 2) := by
    rw [hQ2_mod, Polynomial.coeff_neg, show 2 * n - 1 = (2 * n - 2) + 1 by omega,
      Polynomial.coeff_X_mul, sq, show 2 * n - 2 = (n - 1) + (n - 1) by omega,
      coeff_mul_top hdG_deg hdG_deg, hdG_top, ← sq]
  set M : Matrix (Fin P.natDegree) (Fin P.natDegree) ℤ :=
    Polynomial.aeval (ResultantBridge.companionMat P) Q
  have hTr1 : Matrix.trace M = (n : ℤ) - 2 * (n : ℤ) ^ 2 := by
    have h := trace_aeval_companionMat hP_monic (by omega) Q
    have hidx : (Polynomial.derivative P * Q %ₘ P).coeff (P.natDegree - 1) =
        (Polynomial.derivative P * Q %ₘ P).coeff (2 * n - 1) := by rw [hP_deg]
    rw [hidx, hderivP] at h
    have hexp : (1 + 2 * Q) * Q = Q + (Q ^ 2 + Q ^ 2) := by ring
    rw [hexp, Polynomial.add_modByMonic, Polynomial.add_modByMonic,
      Polynomial.coeff_add, Polynomial.coeff_add, hQ_mod, hQ_top, hQ2_top] at h
    linarith
  set c₃ : ℤ := (Q ^ 3 %ₘ P).coeff (2 * n - 1)
  have hTr2 : Matrix.trace (M ^ 2) = -((n : ℤ) ^ 2) + 2 * c₃ := by
    have hM2 : M ^ 2 = Polynomial.aeval (ResultantBridge.companionMat P) (Q ^ 2) :=
      (map_pow _ Q 2).symm
    rw [hM2]
    have h := trace_aeval_companionMat hP_monic (by omega) (Q ^ 2)
    have hidx : (Polynomial.derivative P * Q ^ 2 %ₘ P).coeff (P.natDegree - 1) =
        (Polynomial.derivative P * Q ^ 2 %ₘ P).coeff (2 * n - 1) := by rw [hP_deg]
    rw [hidx, hderivP] at h
    have hexp : (1 + 2 * Q) * Q ^ 2 = Q ^ 2 + (Q ^ 3 + Q ^ 3) := by ring
    rw [hexp, Polynomial.add_modByMonic, Polynomial.add_modByMonic,
      Polynomial.coeff_add, Polynomial.coeff_add, hQ2_top] at h
    linarith
  have he2 : DetMod8.e2Mat M =
      (n : ℤ) ^ 2 - 2 * (n : ℤ) ^ 3 + 2 * (n : ℤ) ^ 4 - c₃ := by
    have h2 := two_mul_e2Mat M
    rw [hTr1, hTr2] at h2
    linarith
  have hres : ResultantBridge.polyRes P (Polynomial.derivative P) =
      (1 + (2 : ℤ) • M + (4 : ℤ) • (0 : Matrix (Fin P.natDegree) (Fin P.natDegree) ℤ)).det := by
    unfold ResultantBridge.polyRes
    congr 1
    rw [hderivP, show 1 + 2 * Q = 1 + (Q + Q) by ring, map_add, map_add, map_one,
      smul_zero, add_zero, two_smul]
  have hdet8 : ((ResultantBridge.polyRes P (Polynomial.derivative P) : ℤ) : ZMod 8) =
      1 + 2 * (n : ZMod 8) + 4 * (c₃ : ZMod 8) := by
    rw [hres]
    have h8 := DetMod8.det_one_add_two_X_add_four_Y_mod8 P.natDegree M 0
    rw [h8, Matrix.trace_zero, zero_add, hTr1, he2]
    have hident :
        1 + 2 * ((n : ℤ) - 2 * (n : ℤ) ^ 2) +
          4 * ((n : ℤ) ^ 2 - 2 * (n : ℤ) ^ 3 + 2 * (n : ℤ) ^ 4 - c₃) =
        1 + 2 * (n : ℤ) + 4 * c₃ + 8 * ((n : ℤ) ^ 4 - (n : ℤ) ^ 3 - c₃) := by ring
    rw [hident]
    push_cast
    have hz8 : (8 : ZMod 8) = 0 := by decide
    rw [hz8, zero_mul, add_zero]
  have hsign : (((-1 : ℤ) ^ (P.natDegree * (P.natDegree - 1) / 2) : ℤ) : ZMod 8) = (-1 : ZMod 8) ^ n := by
    rw [hP_deg]
    have hdiv : 2 * n * (2 * n - 1) / 2 = n * (2 * n - 1) := by
      have : 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) := by ring
      omega
    rw [hdiv, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_mul]
    have hodd : ((-1 : ZMod 8) ^ n) ^ (2 * n - 1) = (-1 : ZMod 8) ^ n := by
      have h2n : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
      have hsq : ((-1 : ZMod 8) ^ n) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, show (-1 : ZMod 8) ^ 2 = 1 by decide, one_pow]
      rw [h2n, pow_succ, pow_mul, hsq, one_pow, one_mul]
    exact hodd
  rw [signedDisc13_eq_signedDisc10 hP_monic (by omega)]
  unfold ResultantBridge.signedDisc
  rw [Int.cast_mul, hsign, hdet8]

/-! ### Section 3: Reduction of `c₃ mod 2` and the 4-point cancellation over `(ZMod 2)[X]` -/

private lemma c3_mod2_eq {F : (ZMod 2)[X]} (hF : F.Monic) (hn : 2 ≤ F.natDegree) :
    let n := F.natDegree
    let P := F ^ 2 + Polynomial.X
    let Q := F * Polynomial.derivative F
    (Q ^ 3 %ₘ P).coeff (2 * n - 1) =
      ((Polynomial.X * (Polynomial.derivative F) ^ 3) %ₘ F).coeff (n - 1) + (n : ZMod 2) := by
  intro n P Q
  have hF2_monic : (F ^ 2).Monic := hF.pow 2
  have hF2_deg : (F ^ 2).natDegree = 2 * n := Polynomial.natDegree_pow F 2
  have hX_lt : (Polynomial.X : (ZMod 2)[X]).natDegree < (F ^ 2).natDegree := by
    rw [Polynomial.natDegree_X, hF2_deg]; omega
  have hP_monic : P.Monic := monic_add_of_lt hF2_monic hX_lt
  have hP_deg : P.natDegree = 2 * n := by
    dsimp only [P]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hX_lt, hF2_deg]
  have hdF_deg : (Polynomial.derivative F).natDegree ≤ n - 1 :=
    Polynomial.natDegree_derivative_le F
  have hdF_top : (Polynomial.derivative F).coeff (n - 1) = (n : ZMod 2) := by
    rw [Polynomial.coeff_derivative]
    have h1 : n - 1 + 1 = n := by omega
    rw [h1, show F.coeff n = 1 from hF.coeff_natDegree, one_mul, ← Nat.cast_add_one, h1]
  have hQ3_mod : Q ^ 3 %ₘ P = (Polynomial.X * F * (Polynomial.derivative F) ^ 3) %ₘ P := by
    have heq : Q ^ 3 = P * (F * (Polynomial.derivative F) ^ 3) +
        Polynomial.X * F * (Polynomial.derivative F) ^ 3 := by
      have h2 := zmod2_poly_two_eq_zero
      dsimp only [P, Q]
      linear_combination -(Polynomial.X * F * (Polynomial.derivative F) ^ 3) * h2
    have h0 : P * (F * (Polynomial.derivative F) ^ 3) %ₘ P = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hP_monic).mpr (dvd_mul_right _ _)
    rw [heq, Polynomial.add_modByMonic, h0, zero_add]
  set H : (ZMod 2)[X] := Polynomial.X * (Polynomial.derivative F) ^ 3
  set q : (ZMod 2)[X] := H /ₘ F
  set r : (ZMod 2)[X] := H %ₘ F
  have hdiv : r + F * q = H := Polynomial.modByMonic_add_div H F
  have hr_lt : r.natDegree < n := by
    have hlt := Polynomial.degree_modByMonic_lt H hF
    by_cases hr0 : r = 0
    · rw [hr0, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hF.ne_zero] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  have hH_deg : H.natDegree ≤ 3 * n - 2 := by
    dsimp only [H]
    calc (Polynomial.X * (Polynomial.derivative F) ^ 3).natDegree
        ≤ (Polynomial.X : (ZMod 2)[X]).natDegree + ((Polynomial.derivative F) ^ 3).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 1 + 3 * (Polynomial.derivative F).natDegree := by
          rw [Polynomial.natDegree_X]
          exact Nat.add_le_add_left Polynomial.natDegree_pow_le 1
      _ ≤ 1 + 3 * (n - 1) := by omega
      _ = 3 * n - 2 := by omega
  have hq_deg : q.natDegree ≤ 2 * n - 2 := by
    by_cases hq0 : q = 0
    · rw [hq0, Polynomial.natDegree_zero]; omega
    · have hFq : F * q = H + r := by
        have h2 := zmod2_poly_add_self r
        linear_combination hdiv - h2
      have hFq_deg : (F * q).natDegree ≤ 3 * n - 2 := by
        rw [hFq]
        exact natDegree_le_add hH_deg (by omega)
      rw [hF.natDegree_mul' hq0] at hFq_deg
      omega
  have hXF_mod : (Polynomial.X * F * (Polynomial.derivative F) ^ 3) %ₘ P =
      r * F + q * Polynomial.X := by
    refine modByMonic_eq_of_sub_dvd hP_monic ?_ q ?_
    · rw [hP_deg]
      have h1 : (r * F).natDegree < 2 * n := by
        calc (r * F).natDegree ≤ r.natDegree + F.natDegree := Polynomial.natDegree_mul_le
          _ < n + n := Nat.add_lt_add_right hr_lt n
          _ = 2 * n := by omega
      have h2 : (q * Polynomial.X).natDegree < 2 * n := by
        calc (q * Polynomial.X).natDegree ≤ q.natDegree + (Polynomial.X : (ZMod 2)[X]).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ (2 * n - 2) + 1 := by rw [Polynomial.natDegree_X]; omega
          _ < 2 * n := by omega
      exact natDegree_lt_add h1 h2
    · have h2 := zmod2_poly_two_eq_zero
      have hFH : Polynomial.X * F * (Polynomial.derivative F) ^ 3 = F * H := by ring
      rw [hFH, ← hdiv]
      dsimp only [P]
      linear_combination -(q * Polynomial.X) * h2
  have hq_top : q.coeff (2 * n - 2) = (n : ZMod 2) := by
    have hcoeff := congrArg (fun p : (ZMod 2)[X] => p.coeff (3 * n - 2)) hdiv
    rw [Polynomial.coeff_add] at hcoeff
    have hr0 : r.coeff (3 * n - 2) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hFq : (F * q).coeff (3 * n - 2) = q.coeff (2 * n - 2) := by
      rw [show 3 * n - 2 = n + (2 * n - 2) by omega, coeff_mul_top le_rfl hq_deg,
        hF.coeff_natDegree, one_mul]
    have hH_top : H.coeff (3 * n - 2) = (n : ZMod 2) := by
      dsimp only [H]
      rw [show 3 * n - 2 = (3 * n - 3) + 1 by omega, Polynomial.coeff_X_mul,
        show (Polynomial.derivative F) ^ 3 =
          (Polynomial.derivative F) * ((Polynomial.derivative F) * (Polynomial.derivative F)) by ring,
        show 3 * n - 3 = (n - 1) + ((n - 1) + (n - 1)) by omega]
      have hd2_deg : ((Polynomial.derivative F) * (Polynomial.derivative F)).natDegree ≤
          (n - 1) + (n - 1) :=
        le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hdF_deg hdF_deg)
      rw [coeff_mul_top hdF_deg hd2_deg, coeff_mul_top hdF_deg hdF_deg, hdF_top]
      have hz2 : ∀ x : ZMod 2, x * (x * x) = x := by decide
      exact hz2 (n : ZMod 2)
    rw [hr0, zero_add, hFq, hH_top] at hcoeff
    exact hcoeff
  rw [hQ3_mod, hXF_mod, Polynomial.coeff_add]
  have hrF : (r * F).coeff (2 * n - 1) = r.coeff (n - 1) := by
    rw [show 2 * n - 1 = (n - 1) + n by omega, coeff_mul_top (by omega) le_rfl,
      hF.coeff_natDegree, mul_one]
  have hqX : (q * Polynomial.X).coeff (2 * n - 1) = q.coeff (2 * n - 2) := by
    rw [mul_comm, show 2 * n - 1 = (2 * n - 2) + 1 by omega, Polynomial.coeff_X_mul]
  rw [hrF, hqX, hq_top]

private lemma pair_rem_coeff {G H : (ZMod 2)[X]} (hG : G.Monic) (hn : 2 ≤ G.natDegree) :
    let n := G.natDegree
    (H %ₘ G).coeff (n - 1) + (H %ₘ (G + 1)).coeff (n - 1) =
      (H %ₘ (G * (G + 1))).coeff (2 * n - 1) := by
  intro n
  have h1_lt : (1 : (ZMod 2)[X]).natDegree < G.natDegree := by
    rw [Polynomial.natDegree_one]; omega
  have hG1_monic : (G + 1).Monic := monic_add_of_lt hG h1_lt
  have hG1_deg : (G + 1).natDegree = n :=
    Polynomial.natDegree_add_eq_left_of_natDegree_lt h1_lt
  have hA_monic : (G * (G + 1)).Monic := hG.mul hG1_monic
  have hA_deg : (G * (G + 1)).natDegree = 2 * n := by
    rw [hG.natDegree_mul hG1_monic, hG1_deg]; ring
  set q₀ := H /ₘ G
  set r₀ := H %ₘ G
  set q₁ := H /ₘ (G + 1)
  set r₁ := H %ₘ (G + 1)
  have hd0 : r₀ + G * q₀ = H := Polynomial.modByMonic_add_div H G
  have hd1 : r₁ + (G + 1) * q₁ = H := Polynomial.modByMonic_add_div H (G + 1)
  have hr0_lt : r₀.natDegree < n := by
    have hlt := Polynomial.degree_modByMonic_lt H hG
    by_cases h0 : r₀ = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hG.ne_zero] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  have hr1_lt : r₁.natDegree < n := by
    have hlt := Polynomial.degree_modByMonic_lt H hG1_monic
    by_cases h0 : r₁ = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hG1_monic.ne_zero] at hlt
      exact hG1_deg ▸ WithBot.coe_lt_coe.mp hlt
  have hmod : H %ₘ (G * (G + 1)) = r₀ * (G + 1) + r₁ * G := by
    refine modByMonic_eq_of_sub_dvd hA_monic ?_ (q₀ + q₁) ?_
    · rw [hA_deg]
      have h1 : (r₀ * (G + 1)).natDegree < 2 * n := by
        calc (r₀ * (G + 1)).natDegree ≤ r₀.natDegree + (G + 1).natDegree := Polynomial.natDegree_mul_le
          _ < n + n := by rw [hG1_deg]; omega
          _ = 2 * n := by omega
      have h2 : (r₁ * G).natDegree < 2 * n := by
        calc (r₁ * G).natDegree ≤ r₁.natDegree + G.natDegree := Polynomial.natDegree_mul_le
          _ < n + n := by omega
          _ = 2 * n := by omega
      exact natDegree_lt_add h1 h2
    · have h2 := zmod2_poly_two_eq_zero
      calc H = H * (G + 1) + H * G - 2 * G * H := by ring
        _ = (r₀ + G * q₀) * (G + 1) + (r₁ + (G + 1) * q₁) * G - 2 * G * H := by rw [hd0, hd1]
        _ = G * (G + 1) * (q₀ + q₁) + (r₀ * (G + 1) + r₁ * G) - 2 * G * H := by ring
        _ = G * (G + 1) * (q₀ + q₁) + (r₀ * (G + 1) + r₁ * G) := by
            rw [h2, zero_mul, zero_mul, sub_zero]
  rw [hmod, Polynomial.coeff_add]
  have h1 : (r₀ * (G + 1)).coeff (2 * n - 1) = r₀.coeff (n - 1) := by
    rw [show 2 * n - 1 = (n - 1) + n by omega, coeff_mul_top (by omega) hG1_deg.le,
      show (G + 1).coeff n = 1 by rw [← hG1_deg]; exact hG1_monic.coeff_natDegree, mul_one]
  have h2 : (r₁ * G).coeff (2 * n - 1) = r₁.coeff (n - 1) := by
    rw [show 2 * n - 1 = (n - 1) + n by omega, coeff_mul_top (by omega) le_rfl,
      hG.coeff_natDegree, mul_one]
  rw [h1, h2]

private lemma four_point_rem_sum {F : (ZMod 2)[X]} (hF : F.Monic) (hn : 2 ≤ F.natDegree) :
    let n := F.natDegree
    let F₀ := F
    let F₁ := F + 1
    let F₂ := F + Polynomial.X
    let F₃ := F + Polynomial.X + 1
    ((Polynomial.X * (Polynomial.derivative F₀) ^ 3) %ₘ F₀).coeff (n - 1) +
    ((Polynomial.X * (Polynomial.derivative F₁) ^ 3) %ₘ F₁).coeff (n - 1) +
    ((Polynomial.X * (Polynomial.derivative F₂) ^ 3) %ₘ F₂).coeff (n - 1) +
    ((Polynomial.X * (Polynomial.derivative F₃) ^ 3) %ₘ F₃).coeff (n - 1) = (n : ZMod 2) := by
  intro n F₀ F₁ F₂ F₃
  have hX_lt : (Polynomial.X : (ZMod 2)[X]).natDegree < F.natDegree := by
    rw [Polynomial.natDegree_X]; omega
  have hF2_monic : F₂.Monic := monic_add_of_lt hF hX_lt
  have hF2_deg : F₂.natDegree = n :=
    Polynomial.natDegree_add_eq_left_of_natDegree_lt hX_lt
  have hd1 : Polynomial.derivative F₁ = Polynomial.derivative F := by
    simp [F₁]
  have hd2 : Polynomial.derivative F₂ = Polynomial.derivative F + 1 := by
    simp [F₂]
  have hd3 : Polynomial.derivative F₃ = Polynomial.derivative F + 1 := by
    simp [F₃]
  set D := Polynomial.derivative F
  have hD_deg : D.natDegree ≤ n - 1 := Polynomial.natDegree_derivative_le F
  have hD_top : D.coeff (n - 1) = (n : ZMod 2) := by
    rw [Polynomial.coeff_derivative]
    have h1 : n - 1 + 1 = n := by omega
    rw [h1, show F.coeff n = 1 from hF.coeff_natDegree, one_mul, ← Nat.cast_add_one, h1]
  set A := F * (F + 1)
  set B := F₂ * (F₂ + 1)
  have hB_eq : B = A + (Polynomial.X ^ 2 + Polynomial.X) := by
    have h2 := zmod2_poly_two_eq_zero
    dsimp only [A, B, F₂]
    linear_combination (F * Polynomial.X) * h2
  have h1_lt_F : (1 : (ZMod 2)[X]).natDegree < F.natDegree := by
    rw [Polynomial.natDegree_one]; omega
  have hF1_monic : (F + 1).Monic := monic_add_of_lt hF h1_lt_F
  have hF1_deg : (F + 1).natDegree = n :=
    Polynomial.natDegree_add_eq_left_of_natDegree_lt h1_lt_F
  have h1_lt_F2 : (1 : (ZMod 2)[X]).natDegree < F₂.natDegree := by
    rw [Polynomial.natDegree_one, hF2_deg]; omega
  have hF3_monic : (F₂ + 1).Monic := monic_add_of_lt hF2_monic h1_lt_F2
  have hF3_deg : (F₂ + 1).natDegree = n :=
    (Polynomial.natDegree_add_eq_left_of_natDegree_lt h1_lt_F2).trans hF2_deg
  have hA_monic : A.Monic := hF.mul hF1_monic
  have hA_deg : A.natDegree = 2 * n := by rw [hF.natDegree_mul hF1_monic, hF1_deg]; ring
  have hB_monic : B.Monic := hF2_monic.mul hF3_monic
  have hB_deg : B.natDegree = 2 * n := by rw [hF2_monic.natDegree_mul hF3_monic, hF2_deg, hF3_deg]; ring
  have hAB_monic : (A * B).Monic := hA_monic.mul hB_monic
  have hAB_deg : (A * B).natDegree = 4 * n := by rw [hA_monic.natDegree_mul hB_monic, hA_deg, hB_deg]; ring
  have hpair1 :
      ((Polynomial.X * D ^ 3) %ₘ F).coeff (n - 1) +
      ((Polynomial.X * D ^ 3) %ₘ (F + 1)).coeff (n - 1) =
      ((Polynomial.X * D ^ 3) %ₘ A).coeff (2 * n - 1) :=
    pair_rem_coeff hF hn
  have hpair2 :
      ((Polynomial.X * (D + 1) ^ 3) %ₘ F₂).coeff (n - 1) +
      ((Polynomial.X * (D + 1) ^ 3) %ₘ (F₂ + 1)).coeff (n - 1) =
      ((Polynomial.X * (D + 1) ^ 3) %ₘ B).coeff (2 * n - 1) := by
    have h := pair_rem_coeff hF2_monic (by omega) (H := Polynomial.X * (D + 1) ^ 3)
    rwa [hF2_deg] at h
  set QA := (Polynomial.X * D ^ 3) /ₘ A
  set RA := (Polynomial.X * D ^ 3) %ₘ A
  set QB := (Polynomial.X * (D + 1) ^ 3) /ₘ B
  set RB := (Polynomial.X * (D + 1) ^ 3) %ₘ B
  have hdA : RA + A * QA = Polynomial.X * D ^ 3 := Polynomial.modByMonic_add_div _ A
  have hdB : RB + B * QB = Polynomial.X * (D + 1) ^ 3 := Polynomial.modByMonic_add_div _ B
  have hRA_lt : RA.natDegree < 2 * n := by
    have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X * D ^ 3) hA_monic
    by_cases h0 : RA = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hA_monic.ne_zero] at hlt
      exact hA_deg ▸ WithBot.coe_lt_coe.mp hlt
  have hRB_lt : RB.natDegree < 2 * n := by
    have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X * (D + 1) ^ 3) hB_monic
    by_cases h0 : RB = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hB_monic.ne_zero] at hlt
      exact hB_deg ▸ WithBot.coe_lt_coe.mp hlt
  let T : (ZMod 2)[X] :=
    Polynomial.X * (D ^ 3 * (Polynomial.X ^ 2 + Polynomial.X) + A * (D ^ 2 + D + 1))
  have hT_lt : T.natDegree < 4 * n := by
    have hD3 : (Polynomial.X * (D ^ 3 * (Polynomial.X ^ 2 + Polynomial.X))).natDegree < 4 * n := by
      have h1 : (D ^ 3).natDegree ≤ 3 * (n - 1) :=
        le_trans Polynomial.natDegree_pow_le (by omega)
      have h2 : ((Polynomial.X : (ZMod 2)[X]) ^ 2 + Polynomial.X).natDegree ≤ 2 :=
        natDegree_le_add (by rw [Polynomial.natDegree_X_pow]) (by rw [Polynomial.natDegree_X]; omega)
      calc (Polynomial.X * (D ^ 3 * (Polynomial.X ^ 2 + Polynomial.X))).natDegree
          ≤ 1 + ((D ^ 3).natDegree + (Polynomial.X ^ 2 + Polynomial.X).natDegree) := by
            refine le_trans Polynomial.natDegree_mul_le ?_
            rw [Polynomial.natDegree_X]
            exact Nat.add_le_add_left Polynomial.natDegree_mul_le 1
        _ ≤ 1 + (3 * (n - 1) + 2) := by omega
        _ < 4 * n := by omega
    have hAD : (Polynomial.X * (A * (D ^ 2 + D + 1))).natDegree < 4 * n := by
      have h1 : (D ^ 2 + D + 1).natDegree ≤ 2 * (n - 1) := by
        refine natDegree_le_add (natDegree_le_add ?_ (by omega)) (by rw [Polynomial.natDegree_one]; omega)
        exact le_trans Polynomial.natDegree_pow_le (by omega)
      calc (Polynomial.X * (A * (D ^ 2 + D + 1))).natDegree
          ≤ 1 + (A.natDegree + (D ^ 2 + D + 1).natDegree) := by
            refine le_trans Polynomial.natDegree_mul_le ?_
            rw [Polynomial.natDegree_X]
            exact Nat.add_le_add_left Polynomial.natDegree_mul_le 1
        _ ≤ 1 + (2 * n + 2 * (n - 1)) := by rw [hA_deg]; omega
        _ < 4 * n := by omega
    have hsplit : T = Polynomial.X * (D ^ 3 * (Polynomial.X ^ 2 + Polynomial.X)) +
        Polynomial.X * (A * (D ^ 2 + D + 1)) := by dsimp [T]; ring
    rw [hsplit]
    exact natDegree_lt_add hD3 hAD
  have hLHS_lt : (RA * B + RB * A).natDegree < 4 * n := by
    have h1 : (RA * B).natDegree < 4 * n := by
      calc (RA * B).natDegree ≤ RA.natDegree + B.natDegree := Polynomial.natDegree_mul_le
        _ < 2 * n + 2 * n := by rw [hB_deg]; omega
        _ = 4 * n := by omega
    have h2 : (RB * A).natDegree < 4 * n := by
      calc (RB * A).natDegree ≤ RB.natDegree + A.natDegree := Polynomial.natDegree_mul_le
        _ < 2 * n + 2 * n := by rw [hA_deg]; omega
        _ = 4 * n := by omega
    exact natDegree_lt_add h1 h2
  have hident : RA * B + RB * A = A * B * (QA + QB) + T := by
    have h2 := zmod2_poly_two_eq_zero
    dsimp only [T]
    linear_combination B * hdA + A * hdB + Polynomial.X * D ^ 3 * hB_eq +
      (Polynomial.X * A * (D ^ 3 + D ^ 2 + D) - A * B * (QA + QB)) * h2
  have hEQ : RA * B + RB * A = T := by
    have h1 : (RA * B + RB * A) %ₘ (A * B) = RA * B + RB * A :=
      modByMonic_eq_of_sub_dvd hAB_monic (by rw [hAB_deg]; exact hLHS_lt) 0 (by simp)
    have h2 : (RA * B + RB * A) %ₘ (A * B) = T :=
      modByMonic_eq_of_sub_dvd hAB_monic (by rw [hAB_deg]; exact hT_lt) (QA + QB) hident
    rw [← h1, h2]
  have hLHS_top : (RA * B + RB * A).coeff (4 * n - 1) =
      RA.coeff (2 * n - 1) + RB.coeff (2 * n - 1) := by
    rw [Polynomial.coeff_add]
    have h1 : (RA * B).coeff (4 * n - 1) = RA.coeff (2 * n - 1) := by
      rw [show 4 * n - 1 = (2 * n - 1) + 2 * n by omega, coeff_mul_top (by omega) hB_deg.le,
        show B.coeff (2 * n) = 1 by rw [← hB_deg]; exact hB_monic.coeff_natDegree, mul_one]
    have h2 : (RB * A).coeff (4 * n - 1) = RB.coeff (2 * n - 1) := by
      rw [show 4 * n - 1 = (2 * n - 1) + 2 * n by omega, coeff_mul_top (by omega) hA_deg.le,
        show A.coeff (2 * n) = 1 by rw [← hA_deg]; exact hA_monic.coeff_natDegree, mul_one]
    rw [h1, h2]
  have hT_top : T.coeff (4 * n - 1) = (n : ZMod 2) := by
    have hsplit : T = Polynomial.X * (A * D ^ 2) +
        (Polynomial.X * (D ^ 3 * (Polynomial.X ^ 2 + Polynomial.X)) +
          Polynomial.X * (A * (D + 1))) := by dsimp [T]; ring
    rw [hsplit, Polynomial.coeff_add]
    have hrest_lt : (Polynomial.X * (D ^ 3 * (Polynomial.X ^ 2 + Polynomial.X)) +
        Polynomial.X * (A * (D + 1))).natDegree < 4 * n - 1 := by
      have h1 : (Polynomial.X * (D ^ 3 * (Polynomial.X ^ 2 + Polynomial.X))).natDegree < 4 * n - 1 := by
        have ha : (D ^ 3).natDegree ≤ 3 * (n - 1) := le_trans Polynomial.natDegree_pow_le (by omega)
        have hb : ((Polynomial.X : (ZMod 2)[X]) ^ 2 + Polynomial.X).natDegree ≤ 2 :=
          natDegree_le_add (by rw [Polynomial.natDegree_X_pow]) (by rw [Polynomial.natDegree_X]; omega)
        calc (Polynomial.X * (D ^ 3 * (Polynomial.X ^ 2 + Polynomial.X))).natDegree
            ≤ 1 + ((D ^ 3).natDegree + (Polynomial.X ^ 2 + Polynomial.X).natDegree) := by
              refine le_trans Polynomial.natDegree_mul_le ?_
              rw [Polynomial.natDegree_X]
              exact Nat.add_le_add_left Polynomial.natDegree_mul_le 1
          _ ≤ 1 + (3 * (n - 1) + 2) := by omega
          _ < 4 * n - 1 := by omega
      have h2 : (Polynomial.X * (A * (D + 1))).natDegree < 4 * n - 1 := by
        have hd1' : (D + 1).natDegree ≤ n - 1 :=
          natDegree_le_add hD_deg (by rw [Polynomial.natDegree_one]; omega)
        calc (Polynomial.X * (A * (D + 1))).natDegree
            ≤ 1 + (A.natDegree + (D + 1).natDegree) := by
              refine le_trans Polynomial.natDegree_mul_le ?_
              rw [Polynomial.natDegree_X]
              exact Nat.add_le_add_left Polynomial.natDegree_mul_le 1
          _ ≤ 1 + (2 * n + (n - 1)) := by rw [hA_deg]; omega
          _ < 4 * n - 1 := by omega
      exact natDegree_lt_add h1 h2
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hrest_lt, add_zero]
    rw [show 4 * n - 1 = (4 * n - 2) + 1 by omega, Polynomial.coeff_X_mul,
      show 4 * n - 2 = 2 * n + (2 * n - 2) by omega]
    have hD2_deg : (D ^ 2).natDegree ≤ 2 * n - 2 :=
      le_trans Polynomial.natDegree_pow_le (by omega)
    rw [coeff_mul_top hA_deg.le hD2_deg,
      show A.coeff (2 * n) = 1 by rw [← hA_deg]; exact hA_monic.coeff_natDegree, one_mul,
      sq, show 2 * n - 2 = (n - 1) + (n - 1) by omega, coeff_mul_top hD_deg hD_deg, hD_top]
    have hz2 : ∀ x : ZMod 2, x * x = x := by decide
    exact hz2 (n : ZMod 2)
  have hsum : RA.coeff (2 * n - 1) + RB.coeff (2 * n - 1) = (n : ZMod 2) := by
    rw [← hLHS_top, hEQ, hT_top]
  rw [hd1, hd2, hd3]
  have hreassoc :
      ((Polynomial.X * D ^ 3) %ₘ F).coeff (n - 1) +
      ((Polynomial.X * D ^ 3) %ₘ (F + 1)).coeff (n - 1) +
      ((Polynomial.X * (D + 1) ^ 3) %ₘ F₂).coeff (n - 1) +
      ((Polynomial.X * (D + 1) ^ 3) %ₘ (F₂ + 1)).coeff (n - 1) =
      (((Polynomial.X * D ^ 3) %ₘ F).coeff (n - 1) +
       ((Polynomial.X * D ^ 3) %ₘ (F + 1)).coeff (n - 1)) +
      (((Polynomial.X * (D + 1) ^ 3) %ₘ F₂).coeff (n - 1) +
       ((Polynomial.X * (D + 1) ^ 3) %ₘ (F₂ + 1)).coeff (n - 1)) := by ring
  exact hreassoc.trans (by rw [hpair1, hpair2]; exact hsum)

/-! ### Section 4: Integer lift, squarefreeness, degree-1 base case, and main assembly -/

private noncomputable def liftPoly (F : (ZMod 2)[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (F.natDegree + 1),
    Polynomial.C ((F.coeff i).val : ℤ) * Polynomial.X ^ i

private lemma liftPoly_coeff (F : (ZMod 2)[X]) (j : ℕ) :
    (liftPoly F).coeff j = if j ≤ F.natDegree then ((F.coeff j).val : ℤ) else 0 := by
  unfold liftPoly
  have hsum : (∑ i ∈ Finset.range (F.natDegree + 1),
      Polynomial.C ((F.coeff i).val : ℤ) * Polynomial.X ^ i).coeff j =
      ∑ i ∈ Finset.range (F.natDegree + 1),
        (Polynomial.C ((F.coeff i).val : ℤ) * Polynomial.X ^ i).coeff j :=
    map_sum (Polynomial.lcoeff ℤ j) _ _
  rw [hsum]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j ≤ F.natDegree
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hne : j ≠ i := by omega
    simp [hne]

private lemma liftPoly_natDegree {F : (ZMod 2)[X]} (hF : F.Monic) :
    (liftPoly F).natDegree = F.natDegree := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [liftPoly_coeff]
    have hnot : ¬ j ≤ F.natDegree := by omega
    simp [hnot]
  · rw [liftPoly_coeff]
    simp only [le_refl, ↓reduceIte, hF.coeff_natDegree]
    decide

private lemma liftPoly_monic {F : (ZMod 2)[X]} (hF : F.Monic) :
    (liftPoly F).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, liftPoly_natDegree hF, liftPoly_coeff]
  simp only [le_refl, ↓reduceIte, hF.coeff_natDegree]
  decide

private lemma liftPoly_map (F : (ZMod 2)[X]) :
    (liftPoly F).map (Int.castRingHom (ZMod 2)) = F := by
  ext j
  rw [Polynomial.coeff_map, liftPoly_coeff]
  by_cases hj : j ≤ F.natDegree
  · simp only [hj, ↓reduceIte]
    change (((F.coeff j).val : ℤ) : ZMod 2) = F.coeff j
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · simp only [hj, ↓reduceIte, map_zero]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma squarefree_frobSq (G : (ZMod 2)[X]) :
    Squarefree (G ^ 2 + Polynomial.X) := by
  have hsep : Polynomial.Separable (G ^ 2 + Polynomial.X) := by
    unfold Polynomial.Separable
    have hd : Polynomial.derivative (G ^ 2 + Polynomial.X) = 1 := by
      simp only [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_X,
        Nat.cast_ofNat, map_ofNat]
      rw [zmod2_poly_two_eq_zero, zero_mul, zero_mul, zero_add]
    rw [hd]
    exact isCoprime_one_right
  exact hsep.squarefree

private lemma deg1_case {F : (ZMod 2)[X]} (hF : F.Monic) (hdeg : F.natDegree = 1) :
    let μ : (ZMod 2)[X] → ℤ := @UniqueFactorizationMonoid.moebius (ZMod 2)[X] _ _
    μ (F ^ 2 + Polynomial.X) *
      μ ((F + 1) ^ 2 + Polynomial.X) *
      μ ((F + Polynomial.X) ^ 2 + Polynomial.X) *
      μ ((F + Polynomial.X + 1) ^ 2 + Polynomial.X) = (-1 : ℤ) ^ F.natDegree := by
  intro μ
  have hFX : F = Polynomial.X ∨ F = Polynomial.X + 1 := by
    have hcoeff0 : F.coeff 0 = 0 ∨ F.coeff 0 = 1 := by
      have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact hz (F.coeff 0)
    have hpoly : F = Polynomial.X + Polynomial.C (F.coeff 0) := by
      ext j
      match j with
      | 0 => simp
      | 1 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero]
        exact hdeg ▸ hF.coeff_natDegree
      | j + 2 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp [Polynomial.coeff_X]
    rcases hcoeff0 with h0 | h1
    · left; rw [hpoly, h0, map_zero, add_zero]
    · right; rw [hpoly, h1, map_one]
  -- Compute μ for the 4 concrete polynomials X, X+1, X^2+X, X^2+X+1 via StickelbergerMod8!
  have hmu_X : μ Polynomial.X = -1 := by
    have h := StickelbergerMod8.stickelberger_moebius_from_signedDisc_mod8
      (Polynomial.X : ℤ[X]) Polynomial.monic_X (by
        rw [Polynomial.map_X]; exact (Polynomial.prime_X).squarefree)
    rw [Polynomial.map_X, Polynomial.natDegree_X, pow_one] at h
    have hsd : StickelbergerMod8.signedDisc (Polynomial.X : ℤ[X]) = 1 := by
      rw [signedDisc13_eq_signedDisc10 Polynomial.monic_X (by simp)]
      unfold ResultantBridge.signedDisc ResultantBridge.polyRes
      simp [Polynomial.natDegree_X, Polynomial.derivative_X]
    rw [hsd] at h
    change (if ((1 : ℤ) : ZMod 8) = 1 then (1 : ℤ) else -1) = μ Polynomial.X * -1 at h
    norm_num at h
    linarith
  have hmu_X1 : μ (Polynomial.X + 1) = -1 := by
    have hm : (Polynomial.X + 1 : ℤ[X]).Monic := Polynomial.monic_X_add_C 1
    have hdeg1 : (Polynomial.X + 1 : ℤ[X]).natDegree = 1 := Polynomial.natDegree_X_add_C 1
    have hsq : Squarefree ((Polynomial.X + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2))) := by
      have heq : ((Polynomial.X + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2))) =
          (1 : (ZMod 2)[X]) ^ 2 + Polynomial.X := by simp [add_comm]
      rw [heq]; exact squarefree_frobSq 1
    have h := StickelbergerMod8.stickelberger_moebius_from_signedDisc_mod8
      (Polynomial.X + 1 : ℤ[X]) hm hsq
    have hmap : (Polynomial.X + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2)) = Polynomial.X + 1 := by simp
    rw [hmap, hdeg1, pow_one] at h
    have hsd : StickelbergerMod8.signedDisc (Polynomial.X + 1 : ℤ[X]) = 1 := by
      rw [signedDisc13_eq_signedDisc10 hm (by omega)]
      unfold ResultantBridge.signedDisc ResultantBridge.polyRes
      simp [hdeg1, Polynomial.derivative_add, Polynomial.derivative_X]
    rw [hsd] at h
    change (if ((1 : ℤ) : ZMod 8) = 1 then (1 : ℤ) else -1) = μ (Polynomial.X + 1) * -1 at h
    norm_num at h
    linarith
  have hmu_X2X : μ (Polynomial.X ^ 2 + Polynomial.X) = 1 := by
    let P : ℤ[X] := Polynomial.X ^ 2 + Polynomial.X
    have hm : P.Monic := by
      dsimp only [P]
      exact (Polynomial.monic_X_pow 2).add_of_left (by
        rw [Polynomial.degree_X, Polynomial.degree_X_pow]; decide)
    have hdeg2 : P.natDegree = 2 := by
      dsimp only [P]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 2
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
    have hmap : P.map (Int.castRingHom (ZMod 2)) = Polynomial.X ^ 2 + Polynomial.X := by
      simp [P]
    have h := StickelbergerMod8.stickelberger_moebius_from_signedDisc_mod8 P hm (by
      rw [hmap]; exact squarefree_frobSq Polynomial.X)
    rw [hmap, hdeg2] at h
    have hsd : StickelbergerMod8.signedDisc P = 1 := by
      unfold StickelbergerMod8.signedDisc StickelbergerMod8.signedDiscAux
      rw [hdeg2]
      have hdP : Polynomial.derivative P = 2 * Polynomial.X + 1 := by
        simp [P, Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_X]
      rw [hdP]
      have hres : Polynomial.resultant P (2 * Polynomial.X + 1 : ℤ[X]) 2
          (2 * Polynomial.X + 1 : ℤ[X]).natDegree = -1 := by
        rw [← hdeg2, ← ResultantBridge.polyRes_eq_resultant hm (2 * Polynomial.X + 1 : ℤ[X])]
        unfold ResultantBridge.polyRes ResultantBridge.companionMat ResultantBridge.companionMatAux
        rw [hdeg2]
        have hev : Polynomial.aeval
            (Matrix.of fun i j : Fin 2 =>
              if i.1 = j.1 + 1 then (1 : ℤ) else if j.1 = 1 then -P.coeff i.1 else 0)
            (2 * Polynomial.X + 1 : ℤ[X]) =
            (2 : ℤ) • (Matrix.of fun i j : Fin 2 =>
              if i.1 = j.1 + 1 then (1 : ℤ) else if j.1 = 1 then -P.coeff i.1 else 0) + 1 := by
          rw [show (2 * Polynomial.X + 1 : ℤ[X]) = (Polynomial.X + Polynomial.X) + 1 by ring,
            map_add, map_add, map_one, Polynomial.aeval_X, two_smul]
        rw [hev, Matrix.det_fin_two]
        simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
      rw [hres]
      norm_num
    rw [hsd] at h
    change (if ((1 : ℤ) : ZMod 8) = 1 then (1 : ℤ) else -1) = μ (Polynomial.X ^ 2 + Polynomial.X) * (-1) ^ 2 at h
    norm_num at h
    linarith
  have hmu_X2X1 : μ (Polynomial.X ^ 2 + Polynomial.X + 1) = -1 := by
    let P : ℤ[X] := Polynomial.X ^ 2 + Polynomial.X + 1
    have hm : P.Monic := by
      dsimp only [P]
      have h1 : (Polynomial.X ^ 2 + Polynomial.X : ℤ[X]).Monic :=
        (Polynomial.monic_X_pow 2).add_of_left (by
          rw [Polynomial.degree_X, Polynomial.degree_X_pow]; decide)
      refine h1.add_of_left ?_
      rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree h1.ne_zero]
      have hd : (Polynomial.X ^ 2 + Polynomial.X : ℤ[X]).natDegree = 2 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow 2
        · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
      rw [hd]; decide
    have hdeg2 : P.natDegree = 2 := by
      dsimp only [P]
      have h1 : (Polynomial.X ^ 2 + Polynomial.X : ℤ[X]).natDegree = 2 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow 2
        · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact h1
      · rw [Polynomial.natDegree_one, h1]; omega
    have hmap : P.map (Int.castRingHom (ZMod 2)) = Polynomial.X ^ 2 + Polynomial.X + 1 := by
      simp [P]
    have hsq : Squarefree (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]) := by
      have heq : (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]) =
          (Polynomial.X + 1) ^ 2 + Polynomial.X := by
        have h2 := zmod2_poly_two_eq_zero
        linear_combination -Polynomial.X * h2
      rw [heq]; exact squarefree_frobSq (Polynomial.X + 1)
    have h := StickelbergerMod8.stickelberger_moebius_from_signedDisc_mod8 P hm (by rwa [hmap])
    rw [hmap, hdeg2] at h
    have hsd : StickelbergerMod8.signedDisc P = -3 := by
      unfold StickelbergerMod8.signedDisc StickelbergerMod8.signedDiscAux
      rw [hdeg2]
      have hdP : Polynomial.derivative P = 2 * Polynomial.X + 1 := by
        simp [P, Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_X]
      rw [hdP]
      have hres : Polynomial.resultant P (2 * Polynomial.X + 1 : ℤ[X]) 2
          (2 * Polynomial.X + 1 : ℤ[X]).natDegree = 3 := by
        rw [← hdeg2, ← ResultantBridge.polyRes_eq_resultant hm (2 * Polynomial.X + 1 : ℤ[X])]
        unfold ResultantBridge.polyRes ResultantBridge.companionMat ResultantBridge.companionMatAux
        rw [hdeg2]
        have hev : Polynomial.aeval
            (Matrix.of fun i j : Fin 2 =>
              if i.1 = j.1 + 1 then (1 : ℤ) else if j.1 = 1 then -P.coeff i.1 else 0)
            (2 * Polynomial.X + 1 : ℤ[X]) =
            (2 : ℤ) • (Matrix.of fun i j : Fin 2 =>
              if i.1 = j.1 + 1 then (1 : ℤ) else if j.1 = 1 then -P.coeff i.1 else 0) + 1 := by
          rw [show (2 * Polynomial.X + 1 : ℤ[X]) = (Polynomial.X + Polynomial.X) + 1 by ring,
            map_add, map_add, map_one, Polynomial.aeval_X, two_smul]
        rw [hev, Matrix.det_fin_two]
        simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
      rw [hres]
      norm_num
    rw [hsd] at h
    have hne : ((-3 : ℤ) : ZMod 8) ≠ 1 := by decide
    change (if ((-3 : ℤ) : ZMod 8) = 1 then (1 : ℤ) else -1) =
      μ (Polynomial.X ^ 2 + Polynomial.X + 1) * (-1) ^ 2 at h
    rw [ite_eq_right hne] at h
    norm_num at h
    linarith
  have h2 := zmod2_poly_two_eq_zero
  rcases hFX with rfl | rfl
  · have e1 : (Polynomial.X + 1 : (ZMod 2)[X]) ^ 2 + Polynomial.X =
        Polynomial.X ^ 2 + Polynomial.X + 1 := by linear_combination Polynomial.X * h2
    have e2 : (Polynomial.X + Polynomial.X : (ZMod 2)[X]) ^ 2 + Polynomial.X =
        Polynomial.X := by rw [zmod2_poly_add_self, zero_pow (by norm_num), zero_add]
    have e3 : (Polynomial.X + Polynomial.X + 1 : (ZMod 2)[X]) ^ 2 + Polynomial.X =
        Polynomial.X + 1 := by
      rw [zmod2_poly_add_self, zero_add, one_pow, add_comm]
    rw [e1, e2, e3, hmu_X2X, hmu_X2X1, hmu_X, hmu_X1, Polynomial.natDegree_X]
    norm_num
  · have e0 : (Polynomial.X + 1 : (ZMod 2)[X]) ^ 2 + Polynomial.X =
        Polynomial.X ^ 2 + Polynomial.X + 1 := by linear_combination Polynomial.X * h2
    have e1 : (Polynomial.X + 1 + 1 : (ZMod 2)[X]) ^ 2 + Polynomial.X =
        Polynomial.X ^ 2 + Polynomial.X := by
      rw [add_assoc, zmod2_poly_add_self, add_zero]
    have e2 : (Polynomial.X + 1 + Polynomial.X : (ZMod 2)[X]) ^ 2 + Polynomial.X =
        Polynomial.X + 1 := by
      have h : Polynomial.X + 1 + Polynomial.X = (1 : (ZMod 2)[X]) := by
        linear_combination Polynomial.X * h2
      rw [h, one_pow, add_comm]
    have e3 : (Polynomial.X + 1 + Polynomial.X + 1 : (ZMod 2)[X]) ^ 2 + Polynomial.X =
        Polynomial.X := by
      have h : Polynomial.X + 1 + Polynomial.X + 1 = (0 : (ZMod 2)[X]) := by
        linear_combination (Polynomial.X + 1) * h2
      rw [h, zero_pow (by norm_num), zero_add]
    rw [e0, e1, e2, e3, hmu_X2X1, hmu_X2X, hmu_X1, hmu_X, hdeg]
    norm_num

private lemma mu_from_lift_frobSq {F : (ZMod 2)[X]} (hF : F.Monic) (hn : 2 ≤ F.natDegree) :
    let G := liftPoly F
    let P := G ^ 2 + Polynomial.X
    UniqueFactorizationMonoid.moebius (F ^ 2 + Polynomial.X) =
      if (StickelbergerMod8.signedDisc P : ZMod 8) = 1 then 1 else -1 := by
  intro G P
  let n := F.natDegree
  have hG : G.Monic := liftPoly_monic hF
  have hGdeg : G.natDegree = n := liftPoly_natDegree hF
  have hG2_monic : (G ^ 2).Monic := hG.pow 2
  have hG2_deg : (G ^ 2).natDegree = 2 * n := by rw [Polynomial.natDegree_pow, hGdeg]
  have hX_lt : (Polynomial.X : ℤ[X]).natDegree < (G ^ 2).natDegree := by
    rw [Polynomial.natDegree_X, hG2_deg]; omega
  have hP_monic : P.Monic := monic_add_of_lt hG2_monic hX_lt
  have hP_deg : P.natDegree = 2 * n := by
    dsimp only [P]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hX_lt, hG2_deg]
  have hP_map : P.map (Int.castRingHom (ZMod 2)) = F ^ 2 + Polynomial.X := by
    dsimp only [P, G]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, liftPoly_map]
  have h := StickelbergerMod8.stickelberger_moebius_from_signedDisc_mod8 P hP_monic (by
    rw [hP_map]; exact squarefree_frobSq F)
  rw [hP_map, hP_deg, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, mul_one] at h
  exact h.symm

private lemma zmod8_mul_sign (d₀ d₁ d₂ d₃ : ZMod 8)
    (h0 : d₀ = 1 ∨ d₀ = 5) (h1 : d₁ = 1 ∨ d₁ = 5)
    (h2 : d₂ = 1 ∨ d₂ = 5) (h3 : d₃ = 1 ∨ d₃ = 5) :
    (if d₀ = 1 then (1 : ℤ) else -1) *
    (if d₁ = 1 then (1 : ℤ) else -1) *
    (if d₂ = 1 then (1 : ℤ) else -1) *
    (if d₃ = 1 then (1 : ℤ) else -1) =
    if d₀ * d₁ * d₂ * d₃ = 1 then 1 else -1 := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> decide

private lemma zmod8_four_prod (n : ℕ) (x₀ x₁ x₂ x₃ : ℤ) :
    let a : ZMod 8 := (-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8))
    (a * (1 + 2 * (0 : ZMod 8)) + 4 * (x₀ : ZMod 8)) = a + 4 * (x₀ : ZMod 8) ∧
    (a + 4 * (x₀ : ZMod 8)) * (a + 4 * (x₁ : ZMod 8)) *
      (a + 4 * (x₂ : ZMod 8)) * (a + 4 * (x₃ : ZMod 8)) =
      1 + 4 * ((x₀ + x₁ + x₂ + x₃ : ℤ) : ZMod 8) := by
  intro a
  refine ⟨by ring, ?_⟩
  have ha_sq : a * a = 1 := by
    have hodd : ∀ m : ZMod 8, (1 + 2 * m) * (1 + 2 * m) = 1 := by decide
    have hsign : (-1 : ZMod 8) ^ n * (-1 : ZMod 8) ^ n = 1 := by
      rw [← pow_add, show n + n = 2 * n by ring, pow_mul]
      have : (-1 : ZMod 8) ^ 2 = 1 := by decide
      rw [this, one_pow]
    dsimp only [a]
    calc (-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8)) * ((-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8)))
        = ((-1 : ZMod 8) ^ n * (-1 : ZMod 8) ^ n) *
            ((1 + 2 * (n : ZMod 8)) * (1 + 2 * (n : ZMod 8))) := by ring
      _ = 1 * 1 := by rw [hsign, hodd]
      _ = 1 := one_mul 1
  have ha4 : 4 * a = 4 := by
    have h4m : ∀ m : ZMod 8, 4 * (1 + 2 * m) = 4 := by decide
    dsimp only [a]
    rw [← mul_assoc, four_mul_neg_one_pow_zmod8 n, h4m]
  have h16 : (16 : ZMod 8) = 0 := by decide
  push_cast
  calc (a + 4 * (x₀ : ZMod 8)) * (a + 4 * (x₁ : ZMod 8)) *
        (a + 4 * (x₂ : ZMod 8)) * (a + 4 * (x₃ : ZMod 8))
      = ((a * a) + (4 * a) * ((x₀ : ZMod 8) + (x₁ : ZMod 8)) + 16 * ((x₀ : ZMod 8) * (x₁ : ZMod 8))) *
        ((a * a) + (4 * a) * ((x₂ : ZMod 8) + (x₃ : ZMod 8)) + 16 * ((x₂ : ZMod 8) * (x₃ : ZMod 8))) := by ring
    _ = (1 + 4 * ((x₀ : ZMod 8) + (x₁ : ZMod 8))) *
        (1 + 4 * ((x₂ : ZMod 8) + (x₃ : ZMod 8))) := by rw [ha_sq, ha4, h16]; ring
    _ = 1 + 4 * ((x₀ : ZMod 8) + (x₁ : ZMod 8) + (x₂ : ZMod 8) + (x₃ : ZMod 8)) +
        16 * (((x₀ : ZMod 8) + (x₁ : ZMod 8)) * ((x₂ : ZMod 8) + (x₃ : ZMod 8))) := by ring
    _ = 1 + 4 * ((x₀ : ZMod 8) + (x₁ : ZMod 8) + (x₂ : ZMod 8) + (x₃ : ZMod 8)) := by
        rw [h16, zero_mul, add_zero]

private lemma c3_int_cast_zmod2 {F : (ZMod 2)[X]} (hF : F.Monic) (hn : 2 ≤ F.natDegree) :
    let G := liftPoly F
    let P := G ^ 2 + Polynomial.X
    let Q := G * Polynomial.derivative G
    let n := F.natDegree
    ((((Q ^ 3 %ₘ P).coeff (2 * n - 1) : ℤ) : ZMod 2)) =
      ((Polynomial.X * (Polynomial.derivative F) ^ 3) %ₘ F).coeff (n - 1) + (n : ZMod 2) := by
  intro G P Q n
  have hG : G.Monic := liftPoly_monic hF
  have hGdeg : G.natDegree = n := liftPoly_natDegree hF
  have hG2_monic : (G ^ 2).Monic := hG.pow 2
  have hG2_deg : (G ^ 2).natDegree = 2 * n := by rw [Polynomial.natDegree_pow, hGdeg]
  have hX_lt : (Polynomial.X : ℤ[X]).natDegree < (G ^ 2).natDegree := by
    rw [Polynomial.natDegree_X, hG2_deg]; omega
  have hP_monic : P.Monic := monic_add_of_lt hG2_monic hX_lt
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  have hmap : (((Q ^ 3 %ₘ P).coeff (2 * n - 1) : ℤ) : ZMod 2) =
      ((Q ^ 3).map φ %ₘ P.map φ).coeff (2 * n - 1) := by
    rw [← Polynomial.map_modByMonic φ hP_monic, Polynomial.coeff_map]
    rfl
  have hPmap : P.map φ = F ^ 2 + Polynomial.X := by
    dsimp only [P, G, φ]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, liftPoly_map]
  have hQmap : Q.map φ = F * Polynomial.derivative F := by
    dsimp only [Q, G, φ]
    rw [Polynomial.map_mul, ← Polynomial.derivative_map, liftPoly_map]
  rw [hmap, Polynomial.map_pow, hQmap, hPmap]
  exact c3_mod2_eq hF hn

private lemma four_mul_zmod8_of_zmod2 (s : ℤ) (n : ℕ)
    (hs : (s : ZMod 2) = (n : ZMod 2)) :
    (if (1 + 4 * (s : ZMod 8) : ZMod 8) = 1 then (1 : ℤ) else -1) = (-1 : ℤ) ^ n := by
  have hpar : s % 2 = (n : ℤ) % 2 := by
    have h1 : (s : ZMod 2) = ((n : ℤ) : ZMod 2) := by simpa using hs
    have h2 : s ≡ (n : ℤ) [ZMOD 2] := (ZMod.intCast_eq_intCast_iff s (n : ℤ) 2).mp h1
    exact h2
  have hn2 : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
  rcases hn2 with hev | hodd
  · have hs2 : s % 2 = 0 := by omega
    obtain ⟨k, hk⟩ : ∃ k : ℤ, s = 2 * k := ⟨s / 2, by omega⟩
    have h8 : (1 + 4 * (s : ZMod 8) : ZMod 8) = 1 := by
      rw [hk]; push_cast
      have : (4 : ZMod 8) * (2 * (k : ZMod 8)) = 8 * (k : ZMod 8) := by ring
      rw [this, show (8 : ZMod 8) = 0 by decide, zero_mul, add_zero]
    rw [h8, ite_eq_left rfl]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
    rw [hm, pow_mul]
    norm_num
  · have hs2 : s % 2 = 1 := by omega
    obtain ⟨k, hk⟩ : ∃ k : ℤ, s = 2 * k + 1 := ⟨s / 2, by omega⟩
    have h8 : (1 + 4 * (s : ZMod 8) : ZMod 8) = 5 := by
      rw [hk]; push_cast
      have : 1 + (4 : ZMod 8) * (2 * (k : ZMod 8) + 1) = 5 + 8 * (k : ZMod 8) := by ring
      rw [this, show (8 : ZMod 8) = 0 by decide, zero_mul, add_zero]
    have h51 : (5 : ZMod 8) ≠ 1 := by decide
    rw [h8, ite_eq_right h51]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    rw [hm, pow_succ, pow_mul]
    norm_num

theorem main_proof :
    ∀ F : Polynomial (ZMod 2), F.Monic → 1 ≤ F.natDegree →
      let μ : Polynomial (ZMod 2) → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _
      μ (F ^ 2 + Polynomial.X) *
        μ ((F + 1) ^ 2 + Polynomial.X) *
        μ ((F + Polynomial.X) ^ 2 + Polynomial.X) *
        μ ((F + Polynomial.X + 1) ^ 2 + Polynomial.X) = (-1 : ℤ) ^ F.natDegree := by
  intro F hF hdeg1
  by_cases h1 : F.natDegree = 1
  · exact deg1_case hF h1
  · have hn : 2 ≤ F.natDegree := by omega
    set n := F.natDegree
    let F₀ : (ZMod 2)[X] := F
    let F₁ : (ZMod 2)[X] := F + 1
    let F₂ : (ZMod 2)[X] := F + Polynomial.X
    let F₃ : (ZMod 2)[X] := F + Polynomial.X + 1
    have hF0 : F₀.Monic ∧ F₀.natDegree = n := ⟨hF, rfl⟩
    have hF1 : F₁.Monic ∧ F₁.natDegree = n := by
      have hlt : (1 : (ZMod 2)[X]).natDegree < F.natDegree := by
        rw [Polynomial.natDegree_one]; omega
      exact ⟨monic_add_of_lt hF hlt, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt⟩
    have hF2 : F₂.Monic ∧ F₂.natDegree = n := by
      have hlt : (Polynomial.X : (ZMod 2)[X]).natDegree < F.natDegree := by
        rw [Polynomial.natDegree_X]; omega
      exact ⟨monic_add_of_lt hF hlt, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt⟩
    have hF3 : F₃.Monic ∧ F₃.natDegree = n := by
      have hlt : (1 : (ZMod 2)[X]).natDegree < F₂.natDegree := by
        rw [Polynomial.natDegree_one, hF2.2]; omega
      exact ⟨monic_add_of_lt hF2.1 hlt,
        (Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt).trans hF2.2⟩
    let G₀ := liftPoly F₀
    let G₁ := liftPoly F₁
    let G₂ := liftPoly F₂
    let G₃ := liftPoly F₃
    let P₀ := G₀ ^ 2 + Polynomial.X
    let P₁ := G₁ ^ 2 + Polynomial.X
    let P₂ := G₂ ^ 2 + Polynomial.X
    let P₃ := G₃ ^ 2 + Polynomial.X
    let Q₀ := G₀ * Polynomial.derivative G₀
    let Q₁ := G₁ * Polynomial.derivative G₁
    let Q₂ := G₂ * Polynomial.derivative G₂
    let Q₃ := G₃ * Polynomial.derivative G₃
    have hmu0 := mu_from_lift_frobSq hF0.1 (by omega)
    have hmu1 := mu_from_lift_frobSq hF1.1 (by omega)
    have hmu2 := mu_from_lift_frobSq hF2.1 (by omega)
    have hmu3 := mu_from_lift_frobSq hF3.1 (by omega)
    have hd0 : (StickelbergerMod8.signedDisc P₀ : ZMod 8) =
        (-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8) + 4 * (((Q₀ ^ 3 %ₘ P₀).coeff (2 * n - 1) : ℤ) : ZMod 8)) := by
      have h := signedDisc_frobSq_mod8 (liftPoly_monic hF0.1) (by rw [liftPoly_natDegree hF0.1, hF0.2]; omega)
      rwa [liftPoly_natDegree hF0.1, hF0.2] at h
    have hd1 : (StickelbergerMod8.signedDisc P₁ : ZMod 8) =
        (-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8) + 4 * (((Q₁ ^ 3 %ₘ P₁).coeff (2 * n - 1) : ℤ) : ZMod 8)) := by
      have h := signedDisc_frobSq_mod8 (liftPoly_monic hF1.1) (by rw [liftPoly_natDegree hF1.1, hF1.2]; omega)
      rwa [liftPoly_natDegree hF1.1, hF1.2] at h
    have hd2 : (StickelbergerMod8.signedDisc P₂ : ZMod 8) =
        (-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8) + 4 * (((Q₂ ^ 3 %ₘ P₂).coeff (2 * n - 1) : ℤ) : ZMod 8)) := by
      have h := signedDisc_frobSq_mod8 (liftPoly_monic hF2.1) (by rw [liftPoly_natDegree hF2.1, hF2.2]; omega)
      rwa [liftPoly_natDegree hF2.1, hF2.2] at h
    have hd3 : (StickelbergerMod8.signedDisc P₃ : ZMod 8) =
        (-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8) + 4 * (((Q₃ ^ 3 %ₘ P₃).coeff (2 * n - 1) : ℤ) : ZMod 8)) := by
      have h := signedDisc_frobSq_mod8 (liftPoly_monic hF3.1) (by rw [liftPoly_natDegree hF3.1, hF3.2]; omega)
      rwa [liftPoly_natDegree hF3.1, hF3.2] at h
    -- Note (-1)^n * (1 + 2n + 4c) = a + 4c in ZMod 8 since 4 * (-1)^n = 4
    have h4sign : ∀ c : ZMod 8, (-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8) + 4 * c) =
        (-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8)) + 4 * c := by
      intro c
      have h4s : (-1 : ZMod 8) ^ n * 4 = 4 := by
        rw [mul_comm]
        exact four_mul_neg_one_pow_zmod8 n
      calc (-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8) + 4 * c)
          = (-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8)) + ((-1 : ZMod 8) ^ n * 4) * c := by ring
        _ = (-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8)) + 4 * c := by rw [h4s]
    have h15 : ∀ {H : (ZMod 2)[X]}, H.Monic → 2 ≤ H.natDegree →
        (StickelbergerMod8.signedDisc ((liftPoly H) ^ 2 + Polynomial.X) : ZMod 8) = 1 ∨
        (StickelbergerMod8.signedDisc ((liftPoly H) ^ 2 + Polynomial.X) : ZMod 8) = 5 := by
      intro H hH hHn
      have hG := liftPoly_monic hH
      have hGd := liftPoly_natDegree hH
      have hG2m : (liftPoly H ^ 2).Monic := hG.pow 2
      have hG2d : (liftPoly H ^ 2).natDegree = 2 * H.natDegree := by rw [Polynomial.natDegree_pow, hGd]
      have hX_lt' : (Polynomial.X : ℤ[X]).natDegree < (liftPoly H ^ 2).natDegree := by
        rw [Polynomial.natDegree_X, hG2d]; omega
      have hPm : (liftPoly H ^ 2 + Polynomial.X).Monic := monic_add_of_lt hG2m hX_lt'
      have hPmap : ((liftPoly H) ^ 2 + Polynomial.X).map (Int.castRingHom (ZMod 2)) =
          H ^ 2 + Polynomial.X := by
        rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, liftPoly_map]
      have hsw := StickelbergerMod8.stickelberger_swan_mod8_unconditional _ hPm (by
        rw [hPmap]; exact squarefree_frobSq H)
      rw [hsw]
      by_cases hdal : StickelbergerMod8.dalenInv (((liftPoly H) ^ 2 + Polynomial.X).map (Int.castRingHom (ZMod 2))) = 0
      · left; exact ite_eq_left hdal
      · right; exact ite_eq_right hdal
    dsimp only
    rw [show F ^ 2 + Polynomial.X = F₀ ^ 2 + Polynomial.X from rfl,
      show (F + 1) ^ 2 + Polynomial.X = F₁ ^ 2 + Polynomial.X from rfl,
      show (F + Polynomial.X) ^ 2 + Polynomial.X = F₂ ^ 2 + Polynomial.X from rfl,
      show (F + Polynomial.X + 1) ^ 2 + Polynomial.X = F₃ ^ 2 + Polynomial.X from rfl]
    rw [hmu0, hmu1, hmu2, hmu3]
    rw [zmod8_mul_sign _ _ _ _
      (h15 hF0.1 (by omega)) (h15 hF1.1 (by omega))
      (h15 hF2.1 (by omega)) (h15 hF3.1 (by omega))]
    rw [hd0, hd1, hd2, hd3, h4sign, h4sign, h4sign, h4sign]
    set x₀ : ℤ := (Q₀ ^ 3 %ₘ P₀).coeff (2 * n - 1)
    set x₁ : ℤ := (Q₁ ^ 3 %ₘ P₁).coeff (2 * n - 1)
    set x₂ : ℤ := (Q₂ ^ 3 %ₘ P₂).coeff (2 * n - 1)
    set x₃ : ℤ := (Q₃ ^ 3 %ₘ P₃).coeff (2 * n - 1)
    rw [(zmod8_four_prod n x₀ x₁ x₂ x₃).2]
    have hx_sum : ((x₀ + x₁ + x₂ + x₃ : ℤ) : ZMod 2) = (n : ZMod 2) := by
      have hc0 := c3_int_cast_zmod2 hF0.1 (by omega)
      have hc1 := c3_int_cast_zmod2 hF1.1 (by omega)
      have hc2 := c3_int_cast_zmod2 hF2.1 (by omega)
      have hc3 := c3_int_cast_zmod2 hF3.1 (by omega)
      rw [hF0.2] at hc0; rw [hF1.2] at hc1; rw [hF2.2] at hc2; rw [hF3.2] at hc3
      push_cast
      rw [hc0, hc1, hc2, hc3]
      have h4n : (n : ZMod 2) + (n : ZMod 2) + (n : ZMod 2) + (n : ZMod 2) = 0 := by
        have h : ∀ y : ZMod 2, y + y + y + y = 0 := by decide
        exact h (n : ZMod 2)
      have hrem := four_point_rem_sum hF hn
      have hre :
          (((Polynomial.X * (Polynomial.derivative F₀) ^ 3) %ₘ F₀).coeff (n - 1) + (n : ZMod 2)) +
          (((Polynomial.X * (Polynomial.derivative F₁) ^ 3) %ₘ F₁).coeff (n - 1) + (n : ZMod 2)) +
          (((Polynomial.X * (Polynomial.derivative F₂) ^ 3) %ₘ F₂).coeff (n - 1) + (n : ZMod 2)) +
          (((Polynomial.X * (Polynomial.derivative F₃) ^ 3) %ₘ F₃).coeff (n - 1) + (n : ZMod 2)) =
          (((Polynomial.X * (Polynomial.derivative F₀) ^ 3) %ₘ F₀).coeff (n - 1) +
           ((Polynomial.X * (Polynomial.derivative F₁) ^ 3) %ₘ F₁).coeff (n - 1) +
           ((Polynomial.X * (Polynomial.derivative F₂) ^ 3) %ₘ F₂).coeff (n - 1) +
           ((Polynomial.X * (Polynomial.derivative F₃) ^ 3) %ₘ F₃).coeff (n - 1)) +
          ((n : ZMod 2) + (n : ZMod 2) + (n : ZMod 2) + (n : ZMod 2)) := by ring
      rw [hre, hrem, h4n, add_zero]
    exact four_mul_zmod8_of_zmod2 (x₀ + x₁ + x₂ + x₃) n hx_sum

end Conjectures.QuadraticPrimes.F2tFrobenius4ptRigidityAux

theorem Conjectures.QuadraticPrimes.F2tFrobenius4ptRigidity : (∀ F : Polynomial (ZMod 2), F.Monic → 1 ≤ F.natDegree →
  let μ : Polynomial (ZMod 2) → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _
  μ (F ^ 2 + Polynomial.X) *
    μ ((F + 1) ^ 2 + Polynomial.X) *
    μ ((F + Polynomial.X) ^ 2 + Polynomial.X) *
    μ ((F + Polynomial.X + 1) ^ 2 + Polynomial.X) = (-1 : ℤ) ^ F.natDegree) :=
  Conjectures.QuadraticPrimes.F2tFrobenius4ptRigidityAux.main_proof
