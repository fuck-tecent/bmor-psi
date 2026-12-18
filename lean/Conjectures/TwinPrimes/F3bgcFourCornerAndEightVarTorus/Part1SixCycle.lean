import Mathlib
import Conjectures.Goldbach.TgfqtShort.ToricWeight

/-
Part 1 of F3bgcFourCornerAndEightVarTorus:
Existence of a nonzero six-variable polynomial over ZMod 3 whose nonvanishing
guarantees nonzero coordinates, pairwise distinct 6-cycle edge ratios, and
absence of critical configurations z_e^2 = x * U_e + y * V_e with
sum U_e / z_e = sum V_e / z_e = 0 over AlgebraicClosure (ZMod 3).
-/

noncomputable section

namespace F3bgcFourCorner

open Finset MvPolynomial Filter
open scoped Classical BigOperators
open TgfqtShortProof.Toric

section Defs

def edgePair {L : Type} (w : Fin 6 → L) : Fin 6 → L × L :=
  ![(w 0, w 3), (w 1, w 3), (w 1, w 4), (w 2, w 4), (w 2, w 5), (w 0, w 5)]

def Crit6 {L : Type} [Field L] (w : Fin 6 → L) : Prop :=
  ∃ (x y : L) (z : Fin 6 → L),
    (x ≠ 0 ∨ y ≠ 0) ∧
    (∀ e, z e ≠ 0 ∧ z e ^ 2 = x * (edgePair w e).1 + y * (edgePair w e).2) ∧
    (∑ e : Fin 6, (edgePair w e).1 / z e = 0) ∧
    (∑ e : Fin 6, (edgePair w e).2 / z e = 0)

def edgeUIdx : Fin 6 → Fin 6 := ![0, 1, 1, 2, 2, 0]
def edgeVIdx : Fin 6 → Fin 6 := ![3, 3, 4, 4, 5, 5]

lemma edgePair_eq {L : Type} (w : Fin 6 → L) (e : Fin 6) :
    edgePair w e = (w (edgeUIdx e), w (edgeVIdx e)) := by
  fin_cases e <;> rfl

end Defs

section BasicPoly

def ratioPoly (e₁ e₂ : Fin 6) : MvPolynomial (Fin 6) (ZMod 3) :=
  X (edgeUIdx e₁) * X (edgeVIdx e₂) - X (edgeUIdx e₂) * X (edgeVIdx e₁)

lemma ratioPoly_ne_zero {e₁ e₂ : Fin 6} (hne : e₁ ≠ e₂) : ratioPoly e₁ e₂ ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun k : Fin 6 =>
    if k = edgeUIdx e₁ ∨ k = edgeVIdx e₂ then (1 : ZMod 3) else 0)) h0
  simp only [ratioPoly, map_sub, map_mul, eval_X, map_zero] at hev
  fin_cases e₁ <;> fin_cases e₂ <;> simp_all [edgeUIdx, edgeVIdx]

def Dbasic : MvPolynomial (Fin 6) (ZMod 3) :=
  (∏ i : Fin 6, X i) *
    ∏ p ∈ (univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 ≠ p.2), ratioPoly p.1 p.2

lemma Dbasic_ne_zero : Dbasic ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · exact prod_ne_zero_iff.mpr fun i _ => X_ne_zero i
  · exact prod_ne_zero_iff.mpr fun p hp => ratioPoly_ne_zero (mem_filter.mp hp).2

lemma Dbasic_nz_coords {K : Type} [Field K] [Algebra (ZMod 3) K] {w : Fin 6 → K}
    (h : eval₂ (algebraMap (ZMod 3) K) w Dbasic ≠ 0) (i : Fin 6) : w i ≠ 0 := by
  have h' : eval₂Hom (algebraMap (ZMod 3) K) w Dbasic ≠ 0 := h
  rw [Dbasic, map_mul, map_prod, map_prod] at h'
  have h1 := left_ne_zero_of_mul h'
  have hi := prod_ne_zero_iff.mp h1 i (mem_univ i)
  simpa only [coe_eval₂Hom, eval₂_X] using hi

lemma Dbasic_distinct_ratios {K : Type} [Field K] [Algebra (ZMod 3) K] {w : Fin 6 → K}
    (h : eval₂ (algebraMap (ZMod 3) K) w Dbasic ≠ 0)
    {e₁ e₂ : Fin 6} (hne : e₁ ≠ e₂) :
    (edgePair w e₁).1 / (edgePair w e₁).2 ≠ (edgePair w e₂).1 / (edgePair w e₂).2 := by
  have hv₁ : (edgePair w e₁).2 ≠ 0 := by
    rw [edgePair_eq]; exact Dbasic_nz_coords h (edgeVIdx e₁)
  have hv₂ : (edgePair w e₂).2 ≠ 0 := by
    rw [edgePair_eq]; exact Dbasic_nz_coords h (edgeVIdx e₂)
  have h' : eval₂Hom (algebraMap (ZMod 3) K) w Dbasic ≠ 0 := h
  rw [Dbasic, map_mul, map_prod, map_prod] at h'
  have h2 := right_ne_zero_of_mul h'
  have hp := prod_ne_zero_iff.mp h2 (e₁, e₂) (mem_filter.mpr ⟨mem_univ _, hne⟩)
  intro heq
  apply hp
  rw [coe_eval₂Hom, ratioPoly, eval₂_sub, eval₂_mul, eval₂_mul, eval₂_X, eval₂_X, eval₂_X, eval₂_X]
  simp only [edgePair_eq] at heq hv₁ hv₂
  exact sub_eq_zero.mpr ((div_eq_div_iff hv₁ hv₂).mp heq)

end BasicPoly

section WitnessL0

def polyS4 : MvPolynomial (Fin 4) (ZMod 3) := X 0 + X 1 + X 2 + X 3
def polyQ4 : MvPolynomial (Fin 4) (ZMod 3) := X 0 ^ 2 - X 1 ^ 2 + X 2 ^ 2 - X 3 ^ 2
def polyN4 : MvPolynomial (Fin 4) (ZMod 3) := polyS4 ^ 2 - polyQ4
def polyN5 : MvPolynomial (Fin 4) (ZMod 3) := polyS4 ^ 2 + polyQ4

def polyL0 : MvPolynomial (Fin 4) (ZMod 3) :=
  (X 1 * X 2 * X 3 + X 0 * X 2 * X 3 + X 0 * X 1 * X 3 + X 0 * X 1 * X 2) * polyN4 * polyN5 +
    X 0 * X 1 * X 2 * X 3 * polyS4 * (polyN4 + polyN5)

lemma polyL0_ne_zero : polyL0 ≠ 0 := by
  let K := AlgebraicClosure (ZMod 3)
  have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial K).degree ≠ 0 := by
    have hd : (Polynomial.X ^ 2 + 1 : Polynomial K).natDegree = 2 := by
      compute_degree!
    rw [Polynomial.degree_eq_natDegree (by
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [hd, Polynomial.natDegree_zero] at this
      exact absurd this (by decide))]
    rw [hd]
    simp
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + 1 : Polynomial K) hdeg
  have hι2 : ι ^ 2 = -1 := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hι
    exact eq_neg_of_add_eq_zero_left hι
  have hchar3 : (3 : K) = 0 := by
    have := map_ofNat (algebraMap (ZMod 3) K) 3
    rw [show (3 : ZMod 3) = 0 from rfl, map_zero] at this
    exact this.symm
  have h2ne : (2 : K) ≠ 0 := by
    have := (map_ne_zero (algebraMap (ZMod 3) K)).mpr (by decide : (2 : ZMod 3) ≠ 0)
    simpa only [map_ofNat] using this
  have hιne1 : ι ≠ 1 := by
    intro h
    rw [h, one_pow] at hι2
    exact h2ne (by linear_combination hι2)
  let pt : Fin 4 → K := ![1, ι, ι, 1]
  have hS4 : aeval pt polyS4 = -1 - ι := by
    simp only [polyS4, map_add, aeval_X, pt, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination hchar3 * (1 + ι)
  have hQ4 : aeval pt polyQ4 = 0 := by
    simp only [polyQ4, map_sub, map_add, map_pow, aeval_X, pt, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hN4 : aeval pt polyN4 = -ι := by
    rw [polyN4, map_sub, map_pow, hS4, hQ4, sub_zero]
    linear_combination hι2 + hchar3 * ι
  have hN5 : aeval pt polyN5 = -ι := by
    rw [polyN5, map_add, map_pow, hS4, hQ4, add_zero]
    linear_combination hι2 + hchar3 * ι
  have heval : aeval pt polyL0 = 1 - ι := by
    simp only [polyL0, map_add, map_mul, aeval_X, hN4, hN5, hS4, pt,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (4 * ι ^ 2 + 4 * ι - 4) * hι2 + (1 - ι) * hchar3
  intro h0
  rw [h0, map_zero] at heval
  exact hιne1 (sub_eq_zero.mp heval.symm).symm

end WitnessL0

section IndepContradiction

variable {M : Type} [Field M] [IsAlgClosed M] [Algebra (ZMod 3) M]

private lemma char3_M : (3 : M) = 0 := by
  have := map_ofNat (algebraMap (ZMod 3) M) 3
  rw [show (3 : ZMod 3) = 0 from rfl, map_zero] at this
  exact this.symm

private lemma two_ne_zero_M : (2 : M) ≠ 0 := by
  have := (map_ne_zero (algebraMap (ZMod 3) M)).mpr (by decide : (2 : ZMod 3) ≠ 0)
  simpa only [map_ofNat] using this

private lemma exists_sqrt_M (a : M) : ∃ s : M, s ^ 2 = a := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C a : Polynomial M).degree ≠ 0 := by
    have hd : (Polynomial.X ^ 2 - Polynomial.C a : Polynomial M).natDegree = 2 := by
      compute_degree!
    rw [Polynomial.degree_eq_natDegree (by
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [hd, Polynomial.natDegree_zero] at this
      exact absurd this (by decide))]
    rw [hd]
    simp
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C a : Polynomial M) hdeg
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hs
  exact ⟨s, hs⟩

private lemma indep_ne_zero {w : Fin 6 → M} (hw : AlgebraicIndependent (ZMod 3) w) (i : Fin 6) :
    w i ≠ 0 := by
  intro h0
  have h := algebraicIndependent_iff.mp hw (X i) (by simp [h0])
  exact X_ne_zero i h

private lemma indep_ne {w : Fin 6 → M} (hw : AlgebraicIndependent (ZMod 3) w)
    {i j : Fin 6} (hij : i ≠ j) : w i ≠ w j := by
  intro heq
  have h := algebraicIndependent_iff.mp hw (X i - X j) (by simp [heq])
  have hev := congrArg (MvPolynomial.eval (fun m : Fin 6 => if m = i then (1 : ZMod 3) else 0)) h
  simp [hij.symm] at hev

private lemma indep_not_sum_sqrt_zero {w : Fin 6 → M} (hw : AlgebraicIndependent (ZMod 3) w)
    {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a b c : M} (ha : a ^ 2 = w i) (hb : b ^ 2 = w j) (hc : c ^ 2 = w k)
    (hsum : a + b + c = 0) : False := by
  have hrel : (w i + w j - w k) ^ 2 - w i * w j = 0 := by
    have h1 : a + b = -c := eq_neg_of_add_eq_zero_left hsum
    have h2 : (a + b) ^ 2 = c ^ 2 := by rw [h1, neg_sq]
    have h3 : 2 * (a * b) = w k - w i - w j := by
      linear_combination h2 - ha - hb + hc
    have h4 : (2 * (a * b)) ^ 2 = 4 * (w i * w j) := by
      linear_combination 4 * a ^ 2 * hb + 4 * w j * ha
    have h5 : (w k - w i - w j) ^ 2 = 4 * (w i * w j) := by
      rw [← h3, h4]
    linear_combination h5 + (w i * w j) * (char3_M (M := M))
  let P : MvPolynomial (Fin 6) (ZMod 3) := (X i + X j - X k) ^ 2 - X i * X j
  have hP0 : aeval w P = 0 := by
    simp only [P, map_sub, map_pow, map_add, map_mul, aeval_X]
    exact hrel
  have hP : P = 0 := algebraicIndependent_iff.mp hw P hP0
  have hev := congrArg (MvPolynomial.eval (fun m : Fin 6 => if m = k then (1 : ZMod 3) else 0)) hP
  simp [P, hik, hjk] at hev

private lemma sq_eq_iff_or {a b : M} (h : a ^ 2 = b ^ 2) : a = b ∨ a = -b := by
  have h1 : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with hsub | hadd
  · exact Or.inl (sub_eq_zero.mp hsub)
  · exact Or.inr (eq_neg_of_add_eq_zero_left hadd)

private lemma mem_acl_of_sq {I : Type} {v : I → M} {a : M}
    (h : a ^ 2 ∈ acl (ZMod 3) v) : a ∈ acl (ZMod 3) v := by
  let K0 := IntermediateField.adjoin (ZMod 3) (Set.range v)
  have h1 : IsAlgebraic K0 (a ^ 2) := (mem_acl (k := ZMod 3)).mp h
  obtain ⟨P, hP0, hPa⟩ := h1
  let Q : Polynomial K0 := P.comp (Polynomial.X ^ 2)
  have hQ0 : Q ≠ 0 := by
    intro h0
    have hdeg := Polynomial.natDegree_comp (p := P) (q := (Polynomial.X ^ 2 : Polynomial K0))
    have hq0 : (Polynomial.X ^ 2 : Polynomial K0) ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
    by_cases hPdeg : P.natDegree = 0
    · dsimp only [Q] at h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hPdeg] at hP0 h0
      rw [Polynomial.C_comp] at h0
      exact hP0 h0
    · have hQd : Q.natDegree = P.natDegree * 2 := by
        dsimp [Q]; rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
      rw [h0, Polynomial.natDegree_zero] at hQd
      omega
  have hQa : Polynomial.aeval a Q = 0 := by
    dsimp [Q]
    rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
    exact hPa
  exact (mem_acl (k := ZMod 3)).mpr ⟨Q, hQ0, hQa⟩

private lemma no_crit_y_zero {w : Fin 6 → M} (hw : AlgebraicIndependent (ZMod 3) w)
    {x : M} (hx : x ≠ 0) {z : Fin 6 → M}
    (hz : ∀ e, z e ≠ 0 ∧ z e ^ 2 = x * (edgePair w e).1)
    (heq1 : ∑ e : Fin 6, (edgePair w e).1 / z e = 0)
    (heq2 : ∑ e : Fin 6, (edgePair w e).2 / z e = 0) : False := by
  obtain ⟨rx, hrx⟩ := exists_sqrt_M x
  have hrx0 : rx ≠ 0 := fun h => hx (by rw [← hrx, h, zero_pow (by decide)])
  let t : Fin 6 → M := fun e => z e / rx
  have ht0 : ∀ e, t e ≠ 0 := fun e => div_ne_zero (hz e).1 hrx0
  have ht2 : ∀ e, t e ^ 2 = (edgePair w e).1 := fun e => by
    dsimp [t]; rw [div_pow, hrx, (hz e).2, mul_div_cancel_left₀ _ hx]
  have hsum1 : ∑ e : Fin 6, t e = 0 := by
    have h : ∑ e : Fin 6, (edgePair w e).1 / z e = rx⁻¹ * ∑ e : Fin 6, t e := by
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      have hze : z e = rx * t e := by dsimp [t]; field_simp
      rw [← ht2 e, hze]
      have hte := ht0 e
      field_simp
    rw [h] at heq1
    exact (mul_eq_zero.mp heq1).resolve_left (inv_ne_zero hrx0)
  have hsum2 : ∑ e : Fin 6, (edgePair w e).2 / t e = 0 := by
    have h : ∑ e : Fin 6, (edgePair w e).2 / z e = rx⁻¹ * ∑ e : Fin 6, (edgePair w e).2 / t e := by
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      dsimp [t]; field_simp
    rw [h] at heq2
    exact (mul_eq_zero.mp heq2).resolve_left (inv_ne_zero hrx0)
  have h05 : t 5 = t 0 ∨ t 5 = -t 0 := sq_eq_iff_or ((ht2 5).trans (ht2 0).symm)
  have h12 : t 2 = t 1 ∨ t 2 = -t 1 := sq_eq_iff_or ((ht2 2).trans (ht2 1).symm)
  have h34 : t 4 = t 3 ∨ t 4 = -t 3 := sq_eq_iff_or ((ht2 4).trans (ht2 3).symm)
  rw [Fin.sum_univ_six] at hsum1 hsum2
  simp only [edgePair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsum2
  have h2 := two_ne_zero_M (M := M)
  rcases h05 with h05 | h05 <;> rcases h12 with h12 | h12 <;> rcases h34 with h34 | h34
  · have : 2 * (t 0 + t 1 + t 3) = 0 := by linear_combination hsum1 - h05 - h12 - h34
    have hlin := (mul_eq_zero.mp this).resolve_left h2
    exact indep_not_sum_sqrt_zero hw (by decide : (0 : Fin 6) ≠ 1) (by decide : (0 : Fin 6) ≠ 2)
      (by decide : (1 : Fin 6) ≠ 2) (ht2 0) (ht2 1) (ht2 3) hlin
  · have : 2 * (t 0 + t 1) = 0 := by linear_combination hsum1 - h05 - h12 - h34
    have hlin := (mul_eq_zero.mp this).resolve_left h2
    have heq : t 0 ^ 2 = t 1 ^ 2 := by
      have : t 0 = -t 1 := eq_neg_of_add_eq_zero_left hlin
      rw [this, neg_sq]
    exact indep_ne hw (by decide : (0 : Fin 6) ≠ 1) ((ht2 0).symm.trans (heq.trans (ht2 1)))
  · have : 2 * (t 0 + t 3) = 0 := by linear_combination hsum1 - h05 - h12 - h34
    have hlin := (mul_eq_zero.mp this).resolve_left h2
    have heq : t 0 ^ 2 = t 3 ^ 2 := by
      have : t 0 = -t 3 := eq_neg_of_add_eq_zero_left hlin
      rw [this, neg_sq]
    exact indep_ne hw (by decide : (0 : Fin 6) ≠ 2) ((ht2 0).symm.trans (heq.trans (ht2 3)))
  · have : 2 * t 0 = 0 := by linear_combination hsum1 - h05 - h12 - h34
    exact ht0 0 ((mul_eq_zero.mp this).resolve_left h2)
  · have : 2 * (t 1 + t 3) = 0 := by linear_combination hsum1 - h05 - h12 - h34
    have hlin := (mul_eq_zero.mp this).resolve_left h2
    have heq : t 1 ^ 2 = t 3 ^ 2 := by
      have : t 1 = -t 3 := eq_neg_of_add_eq_zero_left hlin
      rw [this, neg_sq]
    exact indep_ne hw (by decide : (1 : Fin 6) ≠ 2) ((ht2 1).symm.trans (heq.trans (ht2 3)))
  · have : 2 * t 1 = 0 := by linear_combination hsum1 - h05 - h12 - h34
    exact ht0 1 ((mul_eq_zero.mp this).resolve_left h2)
  · have : 2 * t 3 = 0 := by linear_combination hsum1 - h05 - h12 - h34
    exact ht0 3 ((mul_eq_zero.mp this).resolve_left h2)
  · rw [h05, h12, h34] at hsum2
    have hcoef_ne : (t 0)⁻¹ + (t 1)⁻¹ ≠ 0 := by
      intro h0
      have h1 : t 1 + t 0 = 0 := by
        have ht00 := ht0 0
        have ht01 := ht0 1
        have := congrArg (fun a => t 0 * t 1 * a) h0
        field_simp at this
        linear_combination this
      have heq : t 1 ^ 2 = t 0 ^ 2 := by
        have : t 1 = -t 0 := eq_neg_of_add_eq_zero_left h1
        rw [this, neg_sq]
      exact indep_ne hw (by decide : (1 : Fin 6) ≠ 0) ((ht2 1).symm.trans (heq.trans (ht2 0)))
    have hw3 : w 3 = -(w 4 * (-(t 1)⁻¹ + (t 3)⁻¹) + w 5 * (-(t 3)⁻¹ + -(t 0)⁻¹)) /
        ((t 0)⁻¹ + (t 1)⁻¹) := by
      rw [eq_div_iff hcoef_ne]
      have ht00 := ht0 0; have ht01 := ht0 1; have ht03 := ht0 3
      have hre : w 3 * ((t 0)⁻¹ + (t 1)⁻¹) + w 4 * (-(t 1)⁻¹ + (t 3)⁻¹) +
          w 5 * (-(t 3)⁻¹ + -(t 0)⁻¹) = 0 := by
        convert hsum2 using 1
        field_simp
        ring
      linear_combination hre
    let v5 : Fin 5 → M := ![w 0, w 1, w 2, w 4, w 5]
    have hmem : ∀ i : Fin 6, w i ∈ acl (ZMod 3) v5 := by
      have hm0 : w 0 ∈ acl (ZMod 3) v5 := acl_self v5 0
      have hm1 : w 1 ∈ acl (ZMod 3) v5 := acl_self v5 1
      have hm2 : w 2 ∈ acl (ZMod 3) v5 := acl_self v5 2
      have hm4 : w 4 ∈ acl (ZMod 3) v5 := acl_self v5 3
      have hm5 : w 5 ∈ acl (ZMod 3) v5 := acl_self v5 4
      have hmt0 : t 0 ∈ acl (ZMod 3) v5 := mem_acl_of_sq (by rw [ht2 0]; exact hm0)
      have hmt1 : t 1 ∈ acl (ZMod 3) v5 := mem_acl_of_sq (by rw [ht2 1]; exact hm1)
      have hmt3 : t 3 ∈ acl (ZMod 3) v5 := mem_acl_of_sq (by rw [ht2 3]; exact hm2)
      have hm3 : w 3 ∈ acl (ZMod 3) v5 := by
        rw [hw3]
        exact (acl (ZMod 3) v5).div_mem
          ((acl (ZMod 3) v5).neg_mem ((acl (ZMod 3) v5).add_mem
            ((acl (ZMod 3) v5).mul_mem hm4 ((acl (ZMod 3) v5).add_mem
              ((acl (ZMod 3) v5).neg_mem ((acl (ZMod 3) v5).inv_mem hmt1))
              ((acl (ZMod 3) v5).inv_mem hmt3)))
            ((acl (ZMod 3) v5).mul_mem hm5 ((acl (ZMod 3) v5).add_mem
              ((acl (ZMod 3) v5).neg_mem ((acl (ZMod 3) v5).inv_mem hmt3))
              ((acl (ZMod 3) v5).neg_mem ((acl (ZMod 3) v5).inv_mem hmt0))))))
          ((acl (ZMod 3) v5).add_mem ((acl (ZMod 3) v5).inv_mem hmt0)
            ((acl (ZMod 3) v5).inv_mem hmt1))
      intro i; fin_cases i
      · exact hm0
      · exact hm1
      · exact hm2
      · exact hm3
      · exact hm4
      · exact hm5
    have hle := algebra_size hw (fun i => (mem_acl (k := ZMod 3)).mp (hmem i))
    simp only [Fintype.card_fin] at hle
    omega

private lemma no_crit_x_zero {w : Fin 6 → M} (hw : AlgebraicIndependent (ZMod 3) w)
    {y : M} (hy : y ≠ 0) {z : Fin 6 → M}
    (hz : ∀ e, z e ≠ 0 ∧ z e ^ 2 = y * (edgePair w e).2)
    (heq1 : ∑ e : Fin 6, (edgePair w e).1 / z e = 0)
    (heq2 : ∑ e : Fin 6, (edgePair w e).2 / z e = 0) : False := by
  let perm : Equiv.Perm (Fin 6) :=
    { toFun := ![3, 5, 4, 0, 2, 1]
      invFun := ![3, 5, 4, 0, 2, 1]
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  let w' : Fin 6 → M := w ∘ perm
  have hw' : AlgebraicIndependent (ZMod 3) w' := hw.comp perm perm.injective
  let ePerm : Equiv.Perm (Fin 6) :=
    { toFun := ![0, 5, 4, 3, 2, 1]
      invFun := ![0, 5, 4, 3, 2, 1]
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  have hedge : ∀ e : Fin 6, edgePair w' e = ((edgePair w (ePerm e)).2, (edgePair w (ePerm e)).1) := by
    intro e
    fin_cases e <;> simp [edgePair, w', perm, ePerm]
  refine no_crit_y_zero hw' hy (z := z ∘ ePerm) ?_ ?_ ?_
  · intro e; rw [hedge e]; exact hz (ePerm e)
  · simp_rw [hedge]
    exact (Equiv.sum_comp ePerm (fun e => (edgePair w e).2 / z e)).trans heq2
  · simp_rw [hedge]
    exact (Equiv.sum_comp ePerm (fun e => (edgePair w e).1 / z e)).trans heq1

private lemma no_crit_of_indep {w : Fin 6 → M} (hw : AlgebraicIndependent (ZMod 3) w)
    (hcrit : Crit6 w) : False := by
  obtain ⟨x, y, z, hxy, hz, heq1, heq2⟩ := hcrit
  by_cases hy0 : y = 0
  · subst hy0
    have hx0 : x ≠ 0 := hxy.resolve_right (not_not.mpr rfl)
    refine no_crit_y_zero hw hx0 (fun e => ?_) heq1 heq2
    simpa only [zero_mul, add_zero] using hz e
  by_cases hx0 : x = 0
  · subst hx0
    refine no_crit_x_zero hw hy0 (fun e => ?_) heq1 heq2
    simpa only [zero_mul, zero_add] using hz e
  obtain ⟨rx, hrx⟩ := exists_sqrt_M x
  have hrx0 : rx ≠ 0 := fun h => hx0 (by rw [← hrx, h, zero_pow (by decide)])
  let s : M := y / x
  have hs0 : s ≠ 0 := div_ne_zero hy0 hx0
  let t : Fin 6 → M := fun e => z e / rx
  have ht0 : ∀ e, t e ≠ 0 := fun e => div_ne_zero (hz e).1 hrx0
  have ht2 : ∀ e, t e ^ 2 = (edgePair w e).1 + s * (edgePair w e).2 := fun e => by
    dsimp [t, s]
    rw [div_pow, hrx, (hz e).2]
    field_simp
  have hsumU : ∑ e : Fin 6, (edgePair w e).1 / t e = 0 := by
    have h : ∑ e : Fin 6, (edgePair w e).1 / z e = rx⁻¹ * ∑ e : Fin 6, (edgePair w e).1 / t e := by
      rw [mul_sum]; refine sum_congr rfl fun e _ => ?_; dsimp [t]; field_simp
    rw [h] at heq1
    exact (mul_eq_zero.mp heq1).resolve_left (inv_ne_zero hrx0)
  have hsumV : ∑ e : Fin 6, (edgePair w e).2 / t e = 0 := by
    have h : ∑ e : Fin 6, (edgePair w e).2 / z e = rx⁻¹ * ∑ e : Fin 6, (edgePair w e).2 / t e := by
      rw [mul_sum]; refine sum_congr rfl fun e _ => ?_; dsimp [t]; field_simp
    rw [h] at heq2
    exact (mul_eq_zero.mp heq2).resolve_left (inv_ne_zero hrx0)
  have hH0 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 = 0 := by
    have hcomb : ∑ e : Fin 6, ((edgePair w e).1 + s * (edgePair w e).2) / t e = 0 := by
      have hrew : (∑ e : Fin 6, ((edgePair w e).1 + s * (edgePair w e).2) / t e) =
          (∑ e : Fin 6, (edgePair w e).1 / t e) + s * ∑ e : Fin 6, (edgePair w e).2 / t e := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun e _ => ?_
        ring
      rw [hrew, hsumU, hsumV, mul_zero, add_zero]
    have hsimp : ∑ e : Fin 6, ((edgePair w e).1 + s * (edgePair w e).2) / t e = ∑ e : Fin 6, t e := by
      refine sum_congr rfl fun e _ => ?_
      rw [← ht2 e, pow_two, mul_div_cancel_right₀ _ (ht0 e)]
    rw [hsimp, Fin.sum_univ_six] at hcomb
    exact hcomb
  have hQ0 : t 0 ^ 2 - t 1 ^ 2 + t 2 ^ 2 - t 3 ^ 2 + t 4 ^ 2 - t 5 ^ 2 = 0 := by
    have h0 := ht2 0; have h1 := ht2 1; have h2 := ht2 2
    have h3 := ht2 3; have h4 := ht2 4; have h5 := ht2 5
    simp only [edgePair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4 h5
    linear_combination h0 - h1 + h2 - h3 + h4 - h5
  let S4 : M := t 0 + t 1 + t 2 + t 3
  let q4 : M := t 0 ^ 2 - t 1 ^ 2 + t 2 ^ 2 - t 3 ^ 2
  by_cases hS4 : S4 = 0
  · have ht5 : t 5 = -t 4 := by linear_combination hH0 - hS4
    have hfac : (t 1 + t 0) * (t 1 + t 2) = 0 := by
      have ht3 : t 3 = -(t 0 + t 1 + t 2) := by linear_combination hS4
      have hq0' : q4 = 0 := by
        dsimp [q4]
        have h45 : t 4 ^ 2 - t 5 ^ 2 = 0 := by rw [ht5, neg_sq, sub_self]
        linear_combination hQ0 - h45
      dsimp [q4] at hq0'
      rw [ht3] at hq0'
      have h2f : 2 * ((t 1 + t 0) * (t 1 + t 2)) = 0 := by
        linear_combination -hq0'
      exact (mul_eq_zero.mp h2f).resolve_left (two_ne_zero_M (M := M))
    rcases mul_eq_zero.mp hfac with h01 | h12
    · have hsq : t 1 ^ 2 = t 0 ^ 2 := by
        have : t 1 = -t 0 := eq_neg_of_add_eq_zero_left h01
        rw [this, neg_sq]
      have h0 := ht2 0; have h1 := ht2 1
      simp only [edgePair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1
      exact indep_ne hw (by decide : (1 : Fin 6) ≠ 0) (by linear_combination hsq - h1 + h0)
    · have hsq : t 1 ^ 2 = t 2 ^ 2 := by
        have : t 1 = -t 2 := eq_neg_of_add_eq_zero_left h12
        rw [this, neg_sq]
      have h1 := ht2 1; have h2 := ht2 2
      simp only [edgePair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
      have hsv : s * (w 3 - w 4) = 0 := by linear_combination hsq - h1 + h2
      exact indep_ne hw (by decide : (3 : Fin 6) ≠ 4)
        (sub_eq_zero.mp ((mul_eq_zero.mp hsv).resolve_left hs0))
  · have ht4_eq : t 4 = (S4 ^ 2 - q4) / S4 := by
      rw [eq_div_iff hS4]
      have hchar := char3_M (M := M)
      have ht5 : t 5 = -(S4 + t 4) := by dsimp [S4]; linear_combination hH0
      have hQ0' : q4 + t 4 ^ 2 - (-(S4 + t 4)) ^ 2 = 0 := by
        dsimp [q4]; rw [← ht5]; exact hQ0
      linear_combination hQ0' + (S4 * t 4) * hchar
    have ht5_eq : t 5 = (S4 ^ 2 + q4) / S4 := by
      have hchar := char3_M (M := M)
      have ht5 : t 5 = -(S4 + t 4) := by dsimp [S4]; linear_combination hH0
      rw [ht5, ht4_eq]
      field_simp
      linear_combination -S4 ^ 2 * hchar
    have hw1 : w 1 = w 0 + (t 1 ^ 2 - t 0 ^ 2) := by
      have h0 := ht2 0; have h1 := ht2 1
      simp only [edgePair, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      linear_combination -h1 + h0
    have hw2 : w 2 = w 0 + (t 3 ^ 2 - t 2 ^ 2 + t 1 ^ 2 - t 0 ^ 2) := by
      have h0 := ht2 0; have h1 := ht2 1; have h2 := ht2 2; have h3 := ht2 3
      simp only [edgePair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      linear_combination -h3 + h2 - h1 + h0
    have hw3 : w 3 = (t 0 ^ 2 - w 0) / s := by
      rw [eq_div_iff hs0]
      have h0 := ht2 0
      simp only [edgePair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
      linear_combination -h0
    have hw4 : w 4 = (t 2 ^ 2 - t 1 ^ 2 + t 0 ^ 2 - w 0) / s := by
      rw [eq_div_iff hs0]
      have h0 := ht2 0; have h1 := ht2 1; have h2 := ht2 2
      simp only [edgePair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      linear_combination -h2 + h1 - h0
    have hw5 : w 5 = (t 4 ^ 2 - t 3 ^ 2 + t 2 ^ 2 - t 1 ^ 2 + t 0 ^ 2 - w 0) / s := by
      rw [eq_div_iff hs0]
      have h0 := ht2 0; have h1 := ht2 1; have h2 := ht2 2; have h3 := ht2 3; have h4 := ht2 4
      simp only [edgePair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
      linear_combination -h4 + h3 - h2 + h1 - h0
    let L0 : M := ∑ e : Fin 6, (t e)⁻¹
    by_cases hL0 : L0 = 0
    · let t4v : Fin 4 → M := ![t 0, t 1, t 2, t 3]
      have hS4_eval : aeval t4v polyS4 = S4 := by
        simp [polyS4, S4, t4v]
      have hQ4_eval : aeval t4v polyQ4 = q4 := by
        simp [polyQ4, q4, t4v]
      have hN4_eval : aeval t4v polyN4 = S4 ^ 2 - q4 := by
        rw [polyN4, map_sub, map_pow, hS4_eval, hQ4_eval]
      have hN5_eval : aeval t4v polyN5 = S4 ^ 2 + q4 := by
        rw [polyN5, map_add, map_pow, hS4_eval, hQ4_eval]
      have hPL0 : aeval t4v polyL0 = 0 := by
        simp only [polyL0, map_add, map_mul, aeval_X, hN4_eval, hN5_eval, hS4_eval, t4v,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hmul : (t 0 * t 1 * t 2 * t 3 * (S4 ^ 2 - q4) * (S4 ^ 2 + q4)) * L0 = 0 := by
          rw [hL0, mul_zero]
        dsimp [L0] at hmul
        rw [Fin.sum_univ_six, ht4_eq, ht5_eq] at hmul
        have hN4ne : S4 ^ 2 - q4 ≠ 0 := fun h => ht0 4 (by rw [ht4_eq, h, zero_div])
        have hN5ne : S4 ^ 2 + q4 ≠ 0 := fun h => ht0 5 (by rw [ht5_eq, h, zero_div])
        have ht00 := ht0 0; have ht01 := ht0 1; have ht02 := ht0 2; have ht03 := ht0 3
        convert hmul using 1
        field_simp
        ring
      have hnotind : ¬ AlgebraicIndependent (ZMod 3) t4v := fun hind =>
        polyL0_ne_zero (algebraicIndependent_iff.mp hind polyL0 hPL0)
      have hrk4 : (AlgebraicIndependent.matroid (ZMod 3) M).eRk (Set.range t4v) ≤ 3 := by
        have hle4 : (AlgebraicIndependent.matroid (ZMod 3) M).eRk (Set.range t4v) ≤ 4 :=
          (Matroid.eRk_le_encard _ _).trans (by simpa using range_rank t4v)
        have hne4 : (AlgebraicIndependent.matroid (ZMod 3) M).eRk (Set.range t4v) ≠ 4 := by
          intro heq4
          have hcard : (Set.range t4v).encard = 4 :=
            le_antisymm (by simpa using range_rank t4v) (heq4.symm.le.trans (Matroid.eRk_le_encard _ _))
          have hinj : Function.Injective t4v := by
            rw [← Set.injOn_univ]
            apply Set.injOn_of_ncard_image_eq
            · rw [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
                Set.ncard_def, hcard]
              rfl
            · exact Set.finite_univ
          have hind_set : (AlgebraicIndependent.matroid (ZMod 3) M).Indep (Set.range t4v) :=
            (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range t4v)).mpr
              (heq4.trans hcard.symm)
          exact hnotind ((algebraicIndependent_subtype_range hinj).mp hind_set)
        have hlt : (AlgebraicIndependent.matroid (ZMod 3) M).eRk (Set.range t4v) < 4 :=
          lt_of_le_of_ne hle4 hne4
        exact Order.le_of_lt_add_one hlt
      let v6 : Fin 6 → M := ![t 0, t 1, t 2, t 3, w 0, s]
      have hrange6 : Set.range v6 = insert (w 0) (insert s (Set.range t4v)) := by
        ext x
        simp only [Set.mem_range, Set.mem_insert_iff, v6, t4v]
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i
          · exact Or.inr (Or.inr ⟨0, rfl⟩)
          · exact Or.inr (Or.inr ⟨1, rfl⟩)
          · exact Or.inr (Or.inr ⟨2, rfl⟩)
          · exact Or.inr (Or.inr ⟨3, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | ⟨i, rfl⟩)
          · exact ⟨4, rfl⟩
          · exact ⟨5, rfl⟩
          · fin_cases i
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
      have hrk6 : (AlgebraicIndependent.matroid (ZMod 3) M).eRk (Set.range v6) ≤ 5 := by
        rw [hrange6]
        calc
          (AlgebraicIndependent.matroid (ZMod 3) M).eRk (insert (w 0) (insert s (Set.range t4v)))
              ≤ (AlgebraicIndependent.matroid (ZMod 3) M).eRk (insert s (Set.range t4v)) + 1 :=
            Matroid.eRk_insert_le_add_one _ _ _
          _ ≤ ((AlgebraicIndependent.matroid (ZMod 3) M).eRk (Set.range t4v) + 1) + 1 := by
            gcongr; exact Matroid.eRk_insert_le_add_one _ _ _
          _ ≤ (3 + 1) + 1 := by gcongr
          _ = 5 := by norm_num
      have hmem6 : ∀ i : Fin 6, w i ∈ IntermediateField.adjoin (ZMod 3) (Set.range v6) := by
        let K6 := IntermediateField.adjoin (ZMod 3) (Set.range v6)
        have ht0m : t 0 ∈ K6 := IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
        have ht1m : t 1 ∈ K6 := IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
        have ht2m : t 2 ∈ K6 := IntermediateField.subset_adjoin _ _ ⟨2, rfl⟩
        have ht3m : t 3 ∈ K6 := IntermediateField.subset_adjoin _ _ ⟨3, rfl⟩
        have hw0m : w 0 ∈ K6 := IntermediateField.subset_adjoin _ _ ⟨4, rfl⟩
        have hsm : s ∈ K6 := IntermediateField.subset_adjoin _ _ ⟨5, rfl⟩
        have hsq6 : ∀ x, x ∈ K6 → x ^ 2 ∈ K6 := fun x hx => by rw [sq]; exact K6.mul_mem hx hx
        have hS4m : S4 ∈ K6 := K6.add_mem (K6.add_mem (K6.add_mem ht0m ht1m) ht2m) ht3m
        have hq4m : q4 ∈ K6 :=
          K6.sub_mem (K6.add_mem (K6.sub_mem (hsq6 _ ht0m) (hsq6 _ ht1m))
            (hsq6 _ ht2m)) (hsq6 _ ht3m)
        have ht4m : t 4 ∈ K6 := by
          rw [ht4_eq]; exact K6.div_mem (K6.sub_mem (hsq6 _ hS4m) hq4m) hS4m
        intro i; fin_cases i
        · exact hw0m
        · change w 1 ∈ K6; rw [hw1]; exact K6.add_mem hw0m (K6.sub_mem (hsq6 _ ht1m) (hsq6 _ ht0m))
        · change w 2 ∈ K6; rw [hw2]
          exact K6.add_mem hw0m (K6.sub_mem (K6.add_mem (K6.sub_mem (hsq6 _ ht3m)
            (hsq6 _ ht2m)) (hsq6 _ ht1m)) (hsq6 _ ht0m))
        · change w 3 ∈ K6; rw [hw3]; exact K6.div_mem (K6.sub_mem (hsq6 _ ht0m) hw0m) hsm
        · change w 4 ∈ K6; rw [hw4]
          exact K6.div_mem (K6.sub_mem (K6.add_mem (K6.sub_mem (hsq6 _ ht2m)
            (hsq6 _ ht1m)) (hsq6 _ ht0m)) hw0m) hsm
        · change w 5 ∈ K6; rw [hw5]
          exact K6.div_mem (K6.sub_mem (K6.add_mem (K6.sub_mem (K6.add_mem
            (K6.sub_mem (hsq6 _ ht4m) (hsq6 _ ht3m)) (hsq6 _ ht2m))
            (hsq6 _ ht1m)) (hsq6 _ ht0m)) hw0m) hsm
      have hcmp := rank_compare (k := ZMod 3) (u := w) (v := v6)
        (fun i => isAlgebraic_algebraMap (⟨w i, hmem6 i⟩ : IntermediateField.adjoin (ZMod 3) (Set.range v6)))
      rw [rank_indep hw, Fintype.card_fin] at hcmp
      have h6le5 : (6 : ℕ∞) ≤ 5 := hcmp.trans hrk6
      exact absurd (by exact_mod_cast h6le5 : (6 : ℕ) ≤ 5) (by decide)
    · have hw0_eq : w 0 = -(((t 1 ^ 2 - t 0 ^ 2) * ((t 1)⁻¹ + (t 2)⁻¹) +
          (t 3 ^ 2 - t 2 ^ 2 + t 1 ^ 2 - t 0 ^ 2) * ((t 3)⁻¹ + (t 4)⁻¹)) / L0) := by
        rw [← neg_div, eq_div_iff hL0]
        rw [Fin.sum_univ_six] at hsumU
        simp only [edgePair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsumU
        rw [hw1, hw2] at hsumU
        dsimp [L0]
        rw [Fin.sum_univ_six]
        have ht00 := ht0 0; have ht01 := ht0 1; have ht02 := ht0 2
        have ht03 := ht0 3; have ht04 := ht0 4; have ht05 := ht0 5
        have hre : w 0 * ((t 0)⁻¹ + (t 1)⁻¹ + (t 2)⁻¹ + (t 3)⁻¹ + (t 4)⁻¹ + (t 5)⁻¹) +
            ((t 1 ^ 2 - t 0 ^ 2) * ((t 1)⁻¹ + (t 2)⁻¹) +
              (t 3 ^ 2 - t 2 ^ 2 + t 1 ^ 2 - t 0 ^ 2) * ((t 3)⁻¹ + (t 4)⁻¹)) = 0 := by
          convert hsumU using 1
          field_simp
          ring
        linear_combination hre
      let v5 : Fin 5 → M := ![t 0, t 1, t 2, t 3, s]
      let K5 := IntermediateField.adjoin (ZMod 3) (Set.range v5)
      have ht0m : t 0 ∈ K5 := IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
      have ht1m : t 1 ∈ K5 := IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
      have ht2m : t 2 ∈ K5 := IntermediateField.subset_adjoin _ _ ⟨2, rfl⟩
      have ht3m : t 3 ∈ K5 := IntermediateField.subset_adjoin _ _ ⟨3, rfl⟩
      have hsm : s ∈ K5 := IntermediateField.subset_adjoin _ _ ⟨4, rfl⟩
      have hsq5 : ∀ x, x ∈ K5 → x ^ 2 ∈ K5 := fun x hx => by rw [sq]; exact K5.mul_mem hx hx
      have hS4m : S4 ∈ K5 := K5.add_mem (K5.add_mem (K5.add_mem ht0m ht1m) ht2m) ht3m
      have hq4m : q4 ∈ K5 :=
        K5.sub_mem (K5.add_mem (K5.sub_mem (hsq5 _ ht0m) (hsq5 _ ht1m))
          (hsq5 _ ht2m)) (hsq5 _ ht3m)
      have ht4m : t 4 ∈ K5 := by
        rw [ht4_eq]; exact K5.div_mem (K5.sub_mem (hsq5 _ hS4m) hq4m) hS4m
      have ht5m : t 5 ∈ K5 := by
        rw [ht5_eq]; exact K5.div_mem (K5.add_mem (hsq5 _ hS4m) hq4m) hS4m
      have hL0m : L0 ∈ K5 := by
        dsimp [L0]; rw [Fin.sum_univ_six]
        exact K5.add_mem (K5.add_mem (K5.add_mem (K5.add_mem (K5.add_mem
          (K5.inv_mem ht0m) (K5.inv_mem ht1m)) (K5.inv_mem ht2m)) (K5.inv_mem ht3m))
          (K5.inv_mem ht4m)) (K5.inv_mem ht5m)
      have hw0m : w 0 ∈ K5 := by
        rw [hw0_eq]
        exact K5.neg_mem (K5.div_mem (K5.add_mem
          (K5.mul_mem (K5.sub_mem (hsq5 _ ht1m) (hsq5 _ ht0m))
            (K5.add_mem (K5.inv_mem ht1m) (K5.inv_mem ht2m)))
          (K5.mul_mem (K5.sub_mem (K5.add_mem (K5.sub_mem (hsq5 _ ht3m) (hsq5 _ ht2m))
            (hsq5 _ ht1m)) (hsq5 _ ht0m))
            (K5.add_mem (K5.inv_mem ht3m) (K5.inv_mem ht4m)))) hL0m)
      have hmem5 : ∀ i : Fin 6, w i ∈ K5 := by
        intro i; fin_cases i
        · exact hw0m
        · change w 1 ∈ K5; rw [hw1]; exact K5.add_mem hw0m (K5.sub_mem (hsq5 _ ht1m) (hsq5 _ ht0m))
        · change w 2 ∈ K5; rw [hw2]
          exact K5.add_mem hw0m (K5.sub_mem (K5.add_mem (K5.sub_mem (hsq5 _ ht3m)
            (hsq5 _ ht2m)) (hsq5 _ ht1m)) (hsq5 _ ht0m))
        · change w 3 ∈ K5; rw [hw3]; exact K5.div_mem (K5.sub_mem (hsq5 _ ht0m) hw0m) hsm
        · change w 4 ∈ K5; rw [hw4]
          exact K5.div_mem (K5.sub_mem (K5.add_mem (K5.sub_mem (hsq5 _ ht2m)
            (hsq5 _ ht1m)) (hsq5 _ ht0m)) hw0m) hsm
        · change w 5 ∈ K5; rw [hw5]
          exact K5.div_mem (K5.sub_mem (K5.add_mem (K5.sub_mem (K5.add_mem
            (K5.sub_mem (hsq5 _ ht4m) (hsq5 _ ht3m)) (hsq5 _ ht2m))
            (hsq5 _ ht1m)) (hsq5 _ ht0m)) hw0m) hsm
      have hle := algebra_size hw (fun i =>
        isAlgebraic_algebraMap (⟨w i, hmem5 i⟩ : K5))
      simp only [Fintype.card_fin] at hle
      omega

end IndepContradiction

section UltraproductBarrier

private lemma crit6_map {K L : Type} [Field K] [Field L] (f : K →+* L)
    {w : Fin 6 → K} (h : Crit6 w) : Crit6 (f ∘ w) := by
  obtain ⟨x, y, z, hxy, hz, heq1, heq2⟩ := h
  refine ⟨f x, f y, f ∘ z, ?_, fun e => ?_, ?_, ?_⟩
  · rcases hxy with hx | hy
    · exact Or.inl ((map_ne_zero f).mpr hx)
    · exact Or.inr ((map_ne_zero f).mpr hy)
  · refine ⟨(map_ne_zero f).mpr (hz e).1, ?_⟩
    rw [edgePair_eq, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      ← map_pow, (hz e).2, edgePair_eq, map_add, map_mul, map_mul]
  · simp_rw [edgePair_eq, Function.comp_apply, ← map_div₀, ← map_sum]
    have : ∑ e : Fin 6, w (edgeUIdx e) / z e = 0 := by
      simpa only [edgePair_eq] using heq1
    rw [this, map_zero]
  · simp_rw [edgePair_eq, Function.comp_apply, ← map_div₀, ← map_sum]
    have : ∑ e : Fin 6, w (edgeVIdx e) / z e = 0 := by
      simpa only [edgePair_eq] using heq2
    rw [this, map_zero]

private lemma collect_div {M K : Type} [Field K] (U : Ultrafilter M)
    {a b : M → K} (hb : ∀ m, b m ≠ 0) :
    collect U a / collect U b = collect U (fun m => a m / b m) := by
  have hbne : collect U b ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := ((collect_zero U b).mp h0).exists
    exact hb m hm
  rw [div_eq_iff hbne, ← map_mul]
  exact collect_eq_of_all U fun m => (div_mul_cancel₀ (a m) (hb m)).symm

private lemma crit6_collect {M K : Type} [Field K] (U : Ultrafilter M)
    {w : M → Fin 6 → K} (h : ∀ m, Crit6 (w m)) :
    Crit6 (fun i => collect U (fun m => w m i)) := by
  choose x y z hxy hz heq1 heq2 using h
  refine ⟨collect U x, collect U y, fun e => collect U (fun m => z m e), ?_, fun e => ?_, ?_, ?_⟩
  · by_contra hboth
    push Not at hboth
    have hx0 := (collect_zero U x).mp hboth.1
    have hy0 := (collect_zero U y).mp hboth.2
    obtain ⟨m, hxm, hym⟩ := (hx0.and hy0).exists
    exact (hxy m).elim (fun hx => hx hxm) (fun hy => hy hym)
  · constructor
    · intro h0
      obtain ⟨m, hm⟩ := ((collect_zero U _).mp h0).exists
      exact (hz m e).1 hm
    · rw [edgePair_eq, ← map_pow, ← map_mul, ← map_mul, ← map_add, collect_eq]
      exact Eventually.of_forall fun m => by
        change z m e ^ 2 = x m * w m (edgeUIdx e) + y m * w m (edgeVIdx e)
        simpa only [edgePair_eq] using (hz m e).2
  · simp_rw [edgePair_eq]
    have hdiv : ∀ e : Fin 6, collect U (fun m => w m (edgeUIdx e)) / collect U (fun m => z m e) =
        collect U (fun m => w m (edgeUIdx e) / z m e) :=
      fun e => collect_div U (fun m => (hz m e).1)
    simp_rw [hdiv]
    rw [collect_sum, collect_zero]
    exact Eventually.of_forall fun m => by
      change ∑ e : Fin 6, w m (edgeUIdx e) / z m e = 0
      simpa only [edgePair_eq] using heq1 m
  · simp_rw [edgePair_eq]
    have hdiv : ∀ e : Fin 6, collect U (fun m => w m (edgeVIdx e)) / collect U (fun m => z m e) =
        collect U (fun m => w m (edgeVIdx e) / z m e) :=
      fun e => collect_div U (fun m => (hz m e).1)
    simp_rw [hdiv]
    rw [collect_sum, collect_zero]
    exact Eventually.of_forall fun m => by
      change ∑ e : Fin 6, w m (edgeVIdx e) / z m e = 0
      simpa only [edgePair_eq] using heq2 m

private lemma collect_eval2 {M : Type} {K : Type} [Field K] (U : Ultrafilter M)
    (i : ZMod 3 →+* K) [Algebra (ZMod 3) (ultra U K)]
    (halg : algebraMap (ZMod 3) (ultra U K) = constantMap U i)
    (w : M → Fin 6 → K) (P : MvPolynomial (Fin 6) (ZMod 3)) :
    aeval (fun j => collect U (fun m => w m j)) P =
      collect U (fun m => eval₂ i (w m) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, halg, constantMap_apply]
    simp only [eval₂_C]
  | add P Q hP hQ =>
    rw [map_add, hP, hQ, ← map_add]
    exact congrArg (collect U) (funext fun m => (eval₂_add i (w m)).symm)
  | mul_X P j hP =>
    rw [map_mul, hP, aeval_X, ← map_mul]
    exact congrArg (collect U) (funext fun m => by rw [Pi.mul_apply, eval₂_mul, eval₂_X])

theorem exists_Dcrit :
    ∃ Dcrit : MvPolynomial (Fin 6) (ZMod 3), Dcrit ≠ 0 ∧
      ∀ w : Fin 6 → AlgebraicClosure (ZMod 3),
        Crit6 w → eval₂ (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) w Dcrit = 0 := by
  let K := AlgebraicClosure (ZMod 3)
  let i0 : ZMod 3 →+* K := algebraMap (ZMod 3) K
  by_contra! hn
  have hpick : ∀ t : Tests (Fin 6) (ZMod 3), ∃ w : Fin 6 → K,
      Crit6 w ∧ ∀ P ∈ t, P ≠ 0 → eval₂ i0 w P ≠ 0 := by
    intro t
    let d := t.erase 0
    have h0 : ∏ P ∈ d, P ≠ 0 := prod_ne_zero_iff.mpr fun _ hp => (mem_erase.mp hp).1
    obtain ⟨w, hcrit, hne⟩ := hn _ h0
    have hne' : eval₂Hom i0 w (∏ P ∈ d, P) ≠ 0 := hne
    rw [map_prod] at hne'
    exact ⟨w, hcrit, fun P hp hP => prod_ne_zero_iff.mp hne' P (mem_erase.mpr ⟨hP, hp⟩)⟩
  choose w hw_crit hw_nz using hpick
  let U := testFilter (Fin 6) (ZMod 3)
  let L := ultra U K
  let _ : Algebra (ZMod 3) L := (constantMap U i0).toAlgebra
  have hind : AlgebraicIndependent (ZMod 3) (fun j => collect U (fun m => w m j)) := by
    refine algebraicIndependent_iff.mpr fun P hP0 => ?_
    rw [collect_eval2 U i0 rfl, collect_zero] at hP0
    by_contra hPne
    have hev : ∀ᶠ m in (U : Filter (Tests (Fin 6) (ZMod 3))), eval₂ i0 (w m) P ≠ 0 := by
      apply Eventually.filter_mono (Ultrafilter.of_le atTop)
      filter_upwards [eventually_ge_atTop ({P} : Tests (Fin 6) (ZMod 3))] with t ht
      exact hw_nz t P (ht (mem_singleton_self _)) hPne
    obtain ⟨m, hm1, hm2⟩ := (hev.and hP0).exists
    exact hm1 hm2
  have hcritL : Crit6 (fun j => collect U (fun m => w m j)) := crit6_collect U hw_crit
  let M := AlgebraicClosure L
  let f : L →+* M := algebraMap L M
  let _ : Algebra (ZMod 3) M := (f.comp (algebraMap (ZMod 3) L)).toAlgebra
  have hindM : AlgebraicIndependent (ZMod 3) (f ∘ fun j => collect U (fun m => w m j)) := by
    refine algebraicIndependent_iff.mpr fun P hP0 => ?_
    have heq : ∀ Q : MvPolynomial (Fin 6) (ZMod 3),
        aeval (f ∘ fun j => collect U (fun m => w m j)) Q =
        f (aeval (fun j => collect U (fun m => w m j)) Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a =>
        simp only [aeval_C]
        rfl
      | add P₁ P₂ h1 h2 => simp only [map_add, h1, h2]
      | mul_X P₁ j h1 => simp only [map_mul, h1, aeval_X, Function.comp_apply]
    rw [heq P] at hP0
    exact algebraicIndependent_iff.mp hind P (f.injective (hP0.trans (map_zero f).symm))
  exact no_crit_of_indep hindM (crit6_map f hcritL)

theorem part1_six_cycle :
    ∃ (Dpoly : MvPolynomial (Fin 6) (ZMod 3)), Dpoly ≠ 0 ∧
      ∀ (u₀ u₁ u₂ v₀ v₁ v₂ : AlgebraicClosure (ZMod 3)),
        let evalD := MvPolynomial.eval₂ (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3)))
          (fun idx : Fin 6 => ![u₀, u₁, u₂, v₀, v₁, v₂] idx) Dpoly;
        evalD ≠ 0 →
        u₀ ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ v₀ ≠ 0 ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧
        let edges : Fin 6 → AlgebraicClosure (ZMod 3) × AlgebraicClosure (ZMod 3) :=
          ![(u₀, v₀), (u₁, v₀), (u₁, v₁), (u₂, v₁), (u₂, v₂), (u₀, v₂)];
        (∀ e₁ e₂ : Fin 6, e₁ ≠ e₂ → (edges e₁).1 / (edges e₁).2 ≠ (edges e₂).1 / (edges e₂).2) ∧
        (¬∃ (x y : AlgebraicClosure (ZMod 3)) (z : Fin 6 → AlgebraicClosure (ZMod 3)),
          (x ≠ 0 ∨ y ≠ 0) ∧ (∀ e, z e ≠ 0 ∧ z e ^ 2 = x * (edges e).1 + y * (edges e).2) ∧
          (∑ e : Fin 6, (edges e).1 / z e = 0) ∧ (∑ e : Fin 6, (edges e).2 / z e = 0)) := by
  obtain ⟨Dcrit, hDcrit0, hDcrit⟩ := exists_Dcrit
  refine ⟨Dbasic * Dcrit, mul_ne_zero Dbasic_ne_zero hDcrit0, ?_⟩
  intro u₀ u₁ u₂ v₀ v₁ v₂ evalD hevalD
  let w : Fin 6 → AlgebraicClosure (ZMod 3) := ![u₀, u₁, u₂, v₀, v₁, v₂]
  have hmul : eval₂ (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) w Dbasic *
      eval₂ (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) w Dcrit ≠ 0 := by
    have hrew : evalD = eval₂ (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) w Dbasic *
        eval₂ (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) w Dcrit := by
      dsimp only [evalD, w]
      exact eval₂_mul _ _
    rwa [← hrew]
  have hB : eval₂ (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) w Dbasic ≠ 0 :=
    left_ne_zero_of_mul hmul
  have hC : eval₂ (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) w Dcrit ≠ 0 :=
    right_ne_zero_of_mul hmul
  refine ⟨Dbasic_nz_coords hB 0, Dbasic_nz_coords hB 1, Dbasic_nz_coords hB 2,
    Dbasic_nz_coords hB 3, Dbasic_nz_coords hB 4, Dbasic_nz_coords hB 5, ?_, ?_⟩
  · intro e₁ e₂ hne
    exact Dbasic_distinct_ratios hB hne
  · intro hcrit
    exact hC (hDcrit w hcrit)

end UltraproductBarrier

end F3bgcFourCorner
