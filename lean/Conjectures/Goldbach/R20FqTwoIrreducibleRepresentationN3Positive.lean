import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push

namespace Conjectures.Goldbach.R20FqN3Aux

open Polynomial
open scoped Classical

private lemma irred_of_no_root_deg23 {K : Type*} [Field K] {G : Polynomial K}
    (hdeg : G.natDegree = 2 ∨ G.natDegree = 3) (hno : ∀ x : K, G.eval x ≠ 0) :
    Irreducible G := by
  have hG0 : G ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg; omega
  refine ⟨?_, ?_⟩
  · intro hU
    have := natDegree_eq_zero_of_isUnit hU
    omega
  · intro P Q hPQ
    have hP0 : P ≠ 0 := fun h => hG0 (by rw [hPQ, h, zero_mul])
    have hQ0 : Q ≠ 0 := fun h => hG0 (by rw [hPQ, h, mul_zero])
    have hsum : P.natDegree + Q.natDegree = G.natDegree := by
      rw [← natDegree_mul hP0 hQ0, ← hPQ]
    by_cases hP : P.natDegree = 0
    · left
      rw [eq_C_of_natDegree_eq_zero hP]
      have hPc : P.coeff 0 ≠ 0 := fun h0 =>
        hP0 (by rw [eq_C_of_natDegree_eq_zero hP, h0, map_zero])
      exact (Ne.isUnit hPc).map C
    · by_cases hQ : Q.natDegree = 0
      · right
        rw [eq_C_of_natDegree_eq_zero hQ]
        have hQc : Q.coeff 0 ≠ 0 := fun h0 =>
          hQ0 (by rw [eq_C_of_natDegree_eq_zero hQ, h0, map_zero])
        exact (Ne.isUnit hQc).map C
      · exfalso
        have hasDeg1 : P.natDegree = 1 ∨ Q.natDegree = 1 := by omega
        have findRoot : ∀ H : Polynomial K, H.natDegree = 1 → H ∣ G → False := by
          intro H hH1 ⟨T, hT⟩
          have hH0 : H ≠ 0 := fun h => by rw [h, natDegree_zero] at hH1; omega
          have hHeq : H = C (H.coeff 1) * X + C (H.coeff 0) :=
            eq_X_add_C_of_natDegree_le_one (by omega)
          have hlc : H.coeff 1 ≠ 0 := by
            rw [← hH1]; exact leadingCoeff_ne_zero.mpr hH0
          let r : K := -(H.coeff 0) * (H.coeff 1)⁻¹
          have hHr : H.eval r = 0 := by
            rw [hHeq]
            simp only [eval_add, eval_mul, eval_C, eval_X, r]
            field_simp [hlc]
            ring
          exact hno r (by rw [hT, eval_mul, hHr, zero_mul])
        rcases hasDeg1 with hP1 | hQ1
        · exact findRoot P hP1 ⟨Q, hPQ⟩
        · exact findRoot Q hQ1 ⟨P, by rw [mul_comm]; exact hPQ⟩

private lemma zmod_nat_ne_zero {q k : ℕ} [Fact q.Prime] (hk0 : 0 < k) (hkq : k < q) :
    (k : ZMod q) ≠ 0 := by
  intro h
  have hdvd : q ∣ k := (ZMod.natCast_eq_zero_iff k q).mp h
  have hle : q ≤ k := Nat.le_of_dvd hk0 hdvd
  omega

private lemma exists_of_depressed {q : ℕ} [Fact q.Prime] (hq : 5 ≤ q)
    (hdep : ∀ b c : ZMod q, ∃ p r : ZMod q,
      (∀ x : ZMod q, x ^ 3 + p * x + r ≠ 0) ∧
      (∀ y : ZMod q, y ^ 2 ≠ (b - p) ^ 2 - 4 * (c - r))) :
    ∀ (F : Polynomial (ZMod q)), F.Monic → F.natDegree = 3 →
      1 ≤ (Finset.univ.filter (fun c : Fin 2 → ZMod q =>
        let F1 := C (c 0) + C (c 1) * (X : Polynomial (ZMod q)) + (X : Polynomial (ZMod q)) ^ 2
        Irreducible F1 ∧ Irreducible (F - F1))).card := by
  classical
  intro F hFmon hFdeg
  have h2ne : (2 : ZMod q) ≠ 0 := by
    simpa using zmod_nat_ne_zero (q := q) (k := 2) (by decide) (by omega)
  have h3ne : (3 : ZMod q) ≠ 0 := by
    simpa using zmod_nat_ne_zero (q := q) (k := 3) (by decide) (by omega)
  have hF_expand : F = X ^ 3 + C (F.coeff 2) * X ^ 2 + C (F.coeff 1) * X + C (F.coeff 0) := by
    have hsum := hFmon.as_sum
    rw [hFdeg] at hsum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one] at hsum
    conv_lhs => rw [hsum]
    ring
  set a : ZMod q := F.coeff 2
  set s : ZMod q := (1 - a) / 3
  set b : ZMod q := 3 * s ^ 2 + 2 * a * s + F.coeff 1
  set c : ZMod q := s ^ 3 + a * s ^ 2 + F.coeff 1 * s + F.coeff 0
  have h3s : 3 * s + a = 1 := by
    dsimp only [s]
    field_simp [h3ne]
    ring
  have hshiftF : F.comp (X + C s) = X ^ 3 + X ^ 2 + C b * X + C c := by
    rw [hF_expand]
    simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp]
    have h1 : (X + C s) ^ 3 + C a * (X + C s) ^ 2 + C (F.coeff 1) * (X + C s) + C (F.coeff 0) =
        X ^ 3 + C (3 * s + a) * X ^ 2 + C b * X + C c := by
      dsimp only [b, c]
      simp only [map_add, map_mul, map_pow, map_ofNat]
      ring
    rw [h1, h3s, map_one, one_mul]
  rcases hdep b c with ⟨p, r, hGno, hF1nsq⟩
  set u : ZMod q := b - p
  set v : ZMod q := c - r
  let Q0 : Polynomial (ZMod q) := X ^ 2 + C u * X + C v
  let G0 : Polynomial (ZMod q) := X ^ 3 + C p * X + C r
  have hdecomp0 : Q0 + G0 = F.comp (X + C s) := by
    rw [hshiftF]
    dsimp only [Q0, G0, u, v]
    simp only [map_sub]
    ring
  let F1 : Polynomial (ZMod q) := Q0.comp (X - C s)
  let G1 : Polynomial (ZMod q) := G0.comp (X - C s)
  have hcomp_cancel : (F.comp (X + C s)).comp (X - C s) = F := by
    rw [comp_assoc]
    have hlin : (X + C s).comp (X - C s) = X := by
      simp only [add_comp, X_comp, C_comp]
      ring
    rw [hlin, comp_X]
  have hF1_G1 : F - F1 = G1 := by
    have hsum : F1 + G1 = F := by
      dsimp only [F1, G1]
      rw [← add_comp, hdecomp0, hcomp_cancel]
    exact (eq_sub_of_add_eq' hsum).symm
  have hF1_eq : F1 = C (v - u * s + s ^ 2) + C (u - 2 * s) * X + X ^ 2 := by
    dsimp only [F1, Q0]
    simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp, map_add, map_sub, map_mul,
      map_pow, map_ofNat]
    ring
  have hF1_deg : F1.natDegree = 2 := by
    rw [hF1_eq, add_comm]
    have hlt : (C (v - u * s + s ^ 2) + C (u - 2 * s) * X).natDegree < (X ^ 2 : Polynomial (ZMod q)).natDegree := by
      rw [natDegree_X_pow]
      have h1 : (C (v - u * s + s ^ 2) + C (u - 2 * s) * X).natDegree ≤ 1 := by
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · rw [natDegree_C]; omega
        · exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X])
      omega
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hF1_irred : Irreducible F1 := by
    refine irred_of_no_root_deg23 (Or.inl hF1_deg) (fun x hx => ?_)
    have hx0 : Q0.eval (x - s) = 0 := by
      have := hx
      dsimp only [F1] at this
      rwa [eval_comp, eval_sub, eval_X, eval_C] at this
    dsimp only [Q0] at hx0
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx0
    apply hF1nsq (2 * (x - s) + u)
    have hEq : (2 * (x - s) + u) ^ 2 - (u ^ 2 - 4 * v) =
        4 * ((x - s) ^ 2 + u * (x - s) + v) := by ring
    have hzero : (2 * (x - s) + u) ^ 2 - (u ^ 2 - 4 * v) = 0 := by
      rw [hEq, hx0, mul_zero]
    exact sub_eq_zero.mp hzero
  have hG1_eq : G1 = X ^ 3 + C (-3 * s) * X ^ 2 + C (3 * s ^ 2 + p) * X + C (-s ^ 3 - p * s + r) := by
    dsimp only [G1, G0]
    simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp, map_add, map_sub, map_mul,
      map_neg, map_pow, map_ofNat]
    ring
  have hG1_deg : G1.natDegree = 3 := by
    rw [hG1_eq]
    have h1 : (X ^ 3 + C (-3 * s) * X ^ 2 + C (3 * s ^ 2 + p) * X + C (-s ^ 3 - p * s + r) : Polynomial (ZMod q)) =
        X ^ 3 + (C (-3 * s) * X ^ 2 + C (3 * s ^ 2 + p) * X + C (-s ^ 3 - p * s + r)) := by ring
    rw [h1, natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · rw [natDegree_X_pow]
      have hle : (C (-3 * s) * X ^ 2 + C (3 * s ^ 2 + p) * X + C (-s ^ 3 - p * s + r)).natDegree ≤ 2 := by
        refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_C_mul_X_pow_le _ _).trans le_rfl
        · exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X]; omega)
      omega
  have hG1_irred : Irreducible G1 := by
    refine irred_of_no_root_deg23 (Or.inr hG1_deg) (fun x hx => ?_)
    have hx0 : G0.eval (x - s) = 0 := by
      have := hx
      dsimp only [G1] at this
      rwa [eval_comp, eval_sub, eval_X, eval_C] at this
    dsimp only [G0] at hx0
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx0
    exact hGno (x - s) hx0
  let cvec : Fin 2 → ZMod q := ![v - u * s + s ^ 2, u - 2 * s]
  refine Finset.one_le_card.mpr ⟨cvec, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · have hP : C (cvec 0) + C (cvec 1) * X + X ^ 2 = F1 := by
      simpa [cvec] using hF1_eq.symm
    rwa [hP]
  · have hP : C (cvec 0) + C (cvec 1) * X + X ^ 2 = F1 := by
      simpa [cvec] using hF1_eq.symm
    rw [hP, hF1_G1]
    exact hG1_irred

-- Part 2: Small primes q in {5, 7, 11, 13, 17, 19, 23, 29, 31}
private lemma depressed_of_fixed_p {q : ℕ} (p : ZMod q) (rs : List (ZMod q))
    (h1 : ∀ r ∈ rs, ∀ x : ZMod q, x ^ 3 + p * x + r ≠ 0)
    (h2 : ∀ d : ZMod q, ∃ r ∈ rs, ∀ y : ZMod q, y ^ 2 ≠ d + 4 * r) :
    ∀ b c : ZMod q, ∃ p' r' : ZMod q,
      (∀ x : ZMod q, x ^ 3 + p' * x + r' ≠ 0) ∧
      (∀ y : ZMod q, y ^ 2 ≠ (b - p') ^ 2 - 4 * (c - r')) := by
  intro b c
  rcases h2 ((b - p) ^ 2 - 4 * c) with ⟨r, hr, hnsq⟩
  refine ⟨p, r, h1 r hr, fun y hy => hnsq y ?_⟩
  rw [hy]
  ring

private lemma depressed_q5 :
    ∀ b c : ZMod 5, ∃ p r : ZMod 5,
      (∀ x : ZMod 5, x ^ 3 + p * x + r ≠ 0) ∧
      (∀ y : ZMod 5, y ^ 2 ≠ (b - p) ^ 2 - 4 * (c - r)) := by
  have h1 : ∀ pr ∈ ([(1, 1), (1, 4), (2, 1), (2, 4), (4, 3)] : List (ZMod 5 × ZMod 5)),
      ∀ x : ZMod 5, x ^ 3 + pr.1 * x + pr.2 ≠ 0 := by decide
  have h2 : ∀ b c : ZMod 5,
      ∃ pr ∈ ([(1, 1), (1, 4), (2, 1), (2, 4), (4, 3)] : List (ZMod 5 × ZMod 5)),
      ∀ y : ZMod 5, y ^ 2 ≠ (b - pr.1) ^ 2 - 4 * (c - pr.2) := by decide
  intro b c
  rcases h2 b c with ⟨pr, hpr, hnsq⟩
  exact ⟨pr.1, pr.2, h1 pr hpr, hnsq⟩

private lemma depressed_q7 :
    ∀ b c : ZMod 7, ∃ p r : ZMod 7,
      (∀ x : ZMod 7, x ^ 3 + p * x + r ≠ 0) ∧
      (∀ y : ZMod 7, y ^ 2 ≠ (b - p) ^ 2 - 4 * (c - r)) :=
  depressed_of_fixed_p (0 : ZMod 7) [2, 3, 4, 5] (by decide) (by decide)

private lemma depressed_q11 :
    ∀ b c : ZMod 11, ∃ p r : ZMod 11,
      (∀ x : ZMod 11, x ^ 3 + p * x + r ≠ 0) ∧
      (∀ y : ZMod 11, y ^ 2 ≠ (b - p) ^ 2 - 4 * (c - r)) :=
  depressed_of_fixed_p (1 : ZMod 11) [4, 5, 6, 7] (by decide) (by decide)

private lemma depressed_q13 :
    ∀ b c : ZMod 13, ∃ p r : ZMod 13,
      (∀ x : ZMod 13, x ^ 3 + p * x + r ≠ 0) ∧
      (∀ y : ZMod 13, y ^ 2 ≠ (b - p) ^ 2 - 4 * (c - r)) :=
  depressed_of_fixed_p (0 : ZMod 13) [2, 4, 3, 9] (by decide) (by decide)

private lemma depressed_q17 :
    ∀ b c : ZMod 17, ∃ p r : ZMod 17,
      (∀ x : ZMod 17, x ^ 3 + p * x + r ≠ 0) ∧
      (∀ y : ZMod 17, y ^ 2 ≠ (b - p) ^ 2 - 4 * (c - r)) :=
  depressed_of_fixed_p (1 : ZMod 17) [3, 8, 9, 12] (by decide) (by decide)

private lemma depressed_q19 :
    ∀ b c : ZMod 19, ∃ p r : ZMod 19,
      (∀ x : ZMod 19, x ^ 3 + p * x + r ≠ 0) ∧
      (∀ y : ZMod 19, y ^ 2 ≠ (b - p) ^ 2 - 4 * (c - r)) :=
  depressed_of_fixed_p (0 : ZMod 19) [2, 3, 10, 4] (by decide) (by decide)

private lemma depressed_q23 :
    ∀ b c : ZMod 23, ∃ p r : ZMod 23,
      (∀ x : ZMod 23, x ^ 3 + p * x + r ≠ 0) ∧
      (∀ y : ZMod 23, y ^ 2 ≠ (b - p) ^ 2 - 4 * (c - r)) :=
  depressed_of_fixed_p (1 : ZMod 23) [3, 4, 12, 17] (by decide) (by decide)

private lemma depressed_q29 :
    ∀ b c : ZMod 29, ∃ p r : ZMod 29,
      (∀ x : ZMod 29, x ^ 3 + p * x + r ≠ 0) ∧
      (∀ y : ZMod 29, y ^ 2 ≠ (b - p) ^ 2 - 4 * (c - r)) :=
  depressed_of_fixed_p (1 : ZMod 29) [4, 7, 11, 9] (by decide) (by decide)

private lemma depressed_q31 :
    ∀ b c : ZMod 31, ∃ p r : ZMod 31,
      (∀ x : ZMod 31, x ^ 3 + p * x + r ≠ 0) ∧
      (∀ y : ZMod 31, y ^ 2 ≠ (b - p) ^ 2 - 4 * (c - r)) :=
  depressed_of_fixed_p (0 : ZMod 31) [3, 5, 9, 12] (by decide) (by decide)

-- Part 3: Existence of good r0 for all primes q >= 37
private lemma exists_good_r0 {q : ℕ} [Fact q.Prime] (hq : 37 ≤ q) (b : ZMod q) :
    ∃ r0 : ZMod q, r0 ≠ 0 ∧ (∀ x : ZMod q, x ^ 3 - x + r0 ≠ 0) ∧ 2 * r0 ^ 2 ≠ b := by
  classical
  have h2ne : (2 : ZMod q) ≠ 0 := by simpa using zmod_nat_ne_zero (q := q) (k := 2) (by decide) (by omega)
  have h4ne : (4 : ZMod q) ≠ 0 := by simpa using zmod_nat_ne_zero (q := q) (k := 4) (by decide) (by omega)
  have h7ne : (7 : ZMod q) ≠ 0 := by simpa using zmod_nat_ne_zero (q := q) (k := 7) (by decide) (by omega)
  have h10ne : (10 : ZMod q) ≠ 0 := by simpa using zmod_nat_ne_zero (q := q) (k := 10) (by decide) (by omega)
  have h11ne : (11 : ZMod q) ≠ 0 := by simpa using zmod_nat_ne_zero (q := q) (k := 11) (by decide) (by omega)
  have h15ne : (15 : ZMod q) ≠ 0 := by simpa using zmod_nat_ne_zero (q := q) (k := 15) (by decide) (by omega)
  let g : ZMod q → ZMod q := fun x => -(x ^ 3 - x)
  let x0 : ZMod q := (3 : ZMod q) / 7
  let y0 : ZMod q := (-8 : ZMod q) / 7
  have hg01 : g 1 = g 0 := by simp [g]
  have hg0m1 : g (-1) = g 0 := by dsimp [g]; ring
  have hgxy : g y0 = g x0 := by
    dsimp [g, x0, y0]
    field_simp [h7ne]
    ring
  have hm1_ne_1 : (-1 : ZMod q) ≠ 1 := by
    intro h
    have : (2 : ZMod q) = 0 := by
      have := congrArg (fun z => z + 1) h
      ring_nf at this
      exact this.symm
    exact h2ne this
  have hy0_ne_1 : y0 ≠ 1 := by
    intro h
    dsimp [y0] at h
    have : (-8 : ZMod q) = 7 := by
      have := congrArg (fun z => z * 7) h
      field_simp [h7ne] at this
      exact this
    have : (15 : ZMod q) = 0 := by
      have := congrArg (fun z => z + 8) this
      ring_nf at this
      exact this.symm
    exact h15ne this
  have hy0_ne_m1 : y0 ≠ -1 := by
    intro h
    dsimp [y0] at h
    have : (-8 : ZMod q) = -7 := by
      have := congrArg (fun z => z * 7) h
      field_simp [h7ne] at this
      exact this
    have : (1 : ZMod q) = 0 := by
      have := congrArg (fun z => z + 8) this
      ring_nf at this
      exact this.symm
    exact one_ne_zero this
  have hx0_ne_1 : x0 ≠ 1 := by
    intro h
    dsimp [x0] at h
    have : (3 : ZMod q) = 7 := by
      have := congrArg (fun z => z * 7) h
      field_simp [h7ne] at this
      exact this
    have : (4 : ZMod q) = 0 := by
      have := congrArg (fun z => z - 3) this
      ring_nf at this
      exact this.symm
    exact h4ne this
  have hx0_ne_m1 : x0 ≠ -1 := by
    intro h
    dsimp [x0] at h
    have : (3 : ZMod q) = -7 := by
      have := congrArg (fun z => z * 7) h
      field_simp [h7ne] at this
      exact this
    have : (10 : ZMod q) = 0 := by
      have := congrArg (fun z => z + 7) this
      ring_nf at this
      exact this
    exact h10ne this
  have hx0_ne_y0 : x0 ≠ y0 := by
    intro h
    dsimp [x0, y0] at h
    have : (3 : ZMod q) = -8 := by
      have := congrArg (fun z => z * 7) h
      field_simp [h7ne] at this
      exact this
    have : (11 : ZMod q) = 0 := by
      have := congrArg (fun z => z + 8) this
      ring_nf at this
      exact this
    exact h11ne this
  let drop : Finset (ZMod q) := {1, -1, y0}
  have hdrop_card : drop.card = 3 := by
    have h1 : (1 : ZMod q) ∉ ({-1, y0} : Finset (ZMod q)) := by
      simp [Ne.symm hm1_ne_1, Ne.symm hy0_ne_1]
    have h2 : (-1 : ZMod q) ∉ ({y0} : Finset (ZMod q)) := by
      simp [Ne.symm hy0_ne_m1]
    simp [drop, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
  have him_sub : Finset.univ.image g ⊆ (Finset.univ \ drop).image g := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨z, _, rfl⟩
    by_cases h1 : z = 1
    · subst h1
      refine Finset.mem_image.mpr ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hg01.symm⟩
      simp only [drop, Finset.mem_insert, Finset.mem_singleton]
      push Not
      refine ⟨zero_ne_one, by intro h; exact one_ne_zero (neg_eq_zero.mp h.symm), ?_⟩
      intro h
      dsimp [y0] at h
      have h8 : (8 : ZMod q) = 0 := by
        have := congrArg (fun w => w * 7) h
        field_simp [h7ne] at this
        have := congrArg Neg.neg this
        simpa using this.symm
      have h8ne : (8 : ZMod q) ≠ 0 := by
        simpa using zmod_nat_ne_zero (q := q) (k := 8) (by decide) (by omega)
      exact h8ne h8
    · by_cases hm1 : z = -1
      · subst hm1
        refine Finset.mem_image.mpr ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hg0m1.symm⟩
        simp only [drop, Finset.mem_insert, Finset.mem_singleton]
        push Not
        refine ⟨zero_ne_one, by intro h; exact one_ne_zero (neg_eq_zero.mp h.symm), ?_⟩
        intro h
        dsimp [y0] at h
        have h8 : (8 : ZMod q) = 0 := by
          have := congrArg (fun w => w * 7) h
          field_simp [h7ne] at this
          have := congrArg Neg.neg this
          simpa using this.symm
        have h8ne : (8 : ZMod q) ≠ 0 := by
          simpa using zmod_nat_ne_zero (q := q) (k := 8) (by decide) (by omega)
        exact h8ne h8
      · by_cases hy : z = y0
        · subst hy
          refine Finset.mem_image.mpr ⟨x0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hgxy.symm⟩
          simp [drop, hx0_ne_1, hx0_ne_m1, hx0_ne_y0]
        · refine Finset.mem_image.mpr ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          simp [drop, h1, hm1, hy]
  have him_card : (Finset.univ.image g).card ≤ q - 3 := by
    have h1 := Finset.card_le_card him_sub
    have h2 := Finset.card_image_le (f := g) (s := Finset.univ \ drop)
    have h3 : (Finset.univ \ drop).card = q - 3 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card q, hdrop_card]
    omega
  let badB : Finset (ZMod q) := Finset.univ.filter (fun r => 2 * r ^ 2 = b)
  have hbadB_card : badB.card ≤ 2 := by
    by_cases hem : badB = ∅
    · simp [hem]
    · rcases Finset.nonempty_iff_ne_empty.mpr hem with ⟨r1, hr1⟩
      have hr1_eq : 2 * r1 ^ 2 = b := (Finset.mem_filter.mp hr1).2
      have hsub : badB ⊆ {r1, -r1} := by
        intro r hr
        have hr_eq : 2 * r ^ 2 = b := (Finset.mem_filter.mp hr).2
        have hsq : r ^ 2 = r1 ^ 2 := mul_left_cancel₀ h2ne (hr_eq.trans hr1_eq.symm)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      exact (Finset.card_le_card hsub).trans (by
        have := Finset.card_insert_le r1 ({-r1} : Finset (ZMod q))
        have h1 : ({-r1} : Finset (ZMod q)).card = 1 := Finset.card_singleton _
        omega)
  have hunion_lt : ((Finset.univ.image g) ∪ badB).card < (Finset.univ : Finset (ZMod q)).card := by
    have h1 := Finset.card_union_le (Finset.univ.image g) badB
    rw [Finset.card_univ, ZMod.card q]
    omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hunion_lt with ⟨r0, _, hr0⟩
  have hr0_im : r0 ∉ Finset.univ.image g := fun h => hr0 (Finset.mem_union_left _ h)
  have hr0_bad : r0 ∉ badB := fun h => hr0 (Finset.mem_union_right _ h)
  have hr0_ne : r0 ≠ 0 := by
    intro h0
    apply hr0_im
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [g, h0]⟩
  refine ⟨r0, hr0_ne, ?_, ?_⟩
  · intro x hx
    apply hr0_im
    refine Finset.mem_image.mpr ⟨x, Finset.mem_univ _, ?_⟩
    dsimp [g]
    exact eq_neg_of_add_eq_zero_right hx |>.symm
  · intro h
    exact hr0_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

-- Part 4: Non-squareness of delta1(t) = t^4 + 4*r0*t^3 + 2*b*t^2 + (b^2 - 4*c)
private noncomputable def deltaPoly {q : ℕ} (r0 b c : ZMod q) : Polynomial (ZMod q) :=
  X ^ 4 + C (4 * r0) * X ^ 3 + C (2 * b) * X ^ 2 + C (b ^ 2 - 4 * c)

private lemma deltaPoly_monic_deg4 {q : ℕ} [Fact q.Prime] (r0 b c : ZMod q) :
    (deltaPoly r0 b c).Monic ∧ (deltaPoly r0 b c).natDegree = 4 := by
  have h1 : deltaPoly r0 b c =
      X ^ 4 + (C (4 * r0) * X ^ 3 + C (2 * b) * X ^ 2 + C (b ^ 2 - 4 * c)) := by
    unfold deltaPoly; ring
  have hdeg_le : (C (4 * r0) * X ^ 3 + C (2 * b) * X ^ 2 + C (b ^ 2 - 4 * c) :
      Polynomial (ZMod q)).natDegree ≤ 3 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_X_pow_le _ _).trans le_rfl
    · exact (natDegree_C_mul_X_pow_le _ _).trans (by decide)
  have hlt : (C (4 * r0) * X ^ 3 + C (2 * b) * X ^ 2 + C (b ^ 2 - 4 * c) :
      Polynomial (ZMod q)).degree < (4 : WithBot ℕ) :=
    lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega : _ < 4))
  constructor
  · rw [h1]; exact monic_X_pow_add hlt
  · rw [h1, natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · rw [natDegree_X_pow]; omega

private lemma deltaPoly_not_sq {q : ℕ} [Fact q.Prime] (hq : 37 ≤ q)
    {r0 b c : ZMod q} (hr0 : r0 ≠ 0) (h2r0 : 2 * r0 ^ 2 ≠ b) :
    ¬ ∃ W : Polynomial (ZMod q), deltaPoly r0 b c = W ^ 2 := by
  rintro ⟨W, hW⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by simpa using zmod_nat_ne_zero (q := q) (k := 2) (by decide) (by omega)
  obtain ⟨hmon, hdeg⟩ := deltaPoly_monic_deg4 r0 b c
  have hW0 : W ≠ 0 := by
    intro h; rw [h, zero_pow (by decide)] at hW
    have := hmon.ne_zero; exact this hW
  have hWdeg : W.natDegree = 2 := by
    have hmul : (W ^ 2).natDegree = 2 * W.natDegree := by
      rw [sq, natDegree_mul hW0 hW0]; omega
    rw [← hW, hdeg] at hmul; omega
  have hWlc2 : W.leadingCoeff ^ 2 = 1 := by
    have h1 : (W ^ 2).leadingCoeff = W.leadingCoeff ^ 2 := leadingCoeff_pow W 2
    rw [← hW] at h1
    exact h1.symm.trans hmon.leadingCoeff
  rcases sq_eq_one_iff.mp hWlc2 with hlc | hlc
  · have hW_eq : W = X ^ 2 + C (W.coeff 1) * X + C (W.coeff 0) := by
      have hmW : W.Monic := hlc
      have hs := hmW.as_sum
      rw [hWdeg] at hs
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
        pow_one] at hs
      conv_lhs => rw [hs]
      ring
    set A : ZMod q := W.coeff 1
    set B : ZMod q := W.coeff 0
    have hexp : W ^ 2 = X ^ 4 + C (2 * A) * X ^ 3 + C (A ^ 2 + 2 * B) * X ^ 2 +
        C (2 * A * B) * X + C (B ^ 2) := by
      rw [hW_eq, sq]
      simp only [map_add, map_mul, map_pow, map_ofNat]
      ring
    have hc3 : 4 * r0 = 2 * A := by
      have := congrArg (fun P => P.coeff 3) (hW.trans hexp)
      simp only [deltaPoly, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C] at this
      simpa using this
    have hc2 : 2 * b = A ^ 2 + 2 * B := by
      have := congrArg (fun P => P.coeff 2) (hW.trans hexp)
      simp only [deltaPoly, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C] at this
      simpa using this
    have hc1 : 0 = 2 * A * B := by
      have := congrArg (fun P => P.coeff 1) (hW.trans hexp)
      simp only [deltaPoly, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C] at this
      simpa using this
    have hA : A = 2 * r0 := by
      apply mul_left_cancel₀ h2ne
      calc 2 * A = 4 * r0 := hc3.symm
        _ = 2 * (2 * r0) := by ring
    have hAne : A ≠ 0 := by rw [hA]; exact mul_ne_zero h2ne hr0
    have hB : B = 0 := by
      rcases mul_eq_zero.mp hc1.symm with h2A | hB
      · exact ((mul_ne_zero h2ne hAne) h2A).elim
      · exact hB
    rw [hA, hB] at hc2
    apply h2r0
    apply mul_left_cancel₀ h2ne
    calc 2 * (2 * r0 ^ 2) = (2 * r0) ^ 2 + 2 * 0 := by ring
      _ = 2 * b := hc2.symm
  · let W' : Polynomial (ZMod q) := -W
    have hW' : deltaPoly r0 b c = W' ^ 2 := by rw [hW]; dsimp [W']; ring
    have hW'deg : W'.natDegree = 2 := by dsimp [W']; rw [natDegree_neg]; exact hWdeg
    have hW'mon : W'.Monic := by
      change (-W).leadingCoeff = 1
      rw [leadingCoeff_neg, hlc, neg_neg]
    have hW'_eq : W' = X ^ 2 + C (W'.coeff 1) * X + C (W'.coeff 0) := by
      have hs := hW'mon.as_sum
      rw [hW'deg] at hs
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
        pow_one] at hs
      conv_lhs => rw [hs]
      ring
    set A : ZMod q := W'.coeff 1
    set B : ZMod q := W'.coeff 0
    have hexp : W' ^ 2 = X ^ 4 + C (2 * A) * X ^ 3 + C (A ^ 2 + 2 * B) * X ^ 2 +
        C (2 * A * B) * X + C (B ^ 2) := by
      rw [hW'_eq, sq]
      simp only [map_add, map_mul, map_pow, map_ofNat]
      ring
    have hc3 : 4 * r0 = 2 * A := by
      have := congrArg (fun P => P.coeff 3) (hW'.trans hexp)
      simp only [deltaPoly, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C] at this
      simpa using this
    have hc2 : 2 * b = A ^ 2 + 2 * B := by
      have := congrArg (fun P => P.coeff 2) (hW'.trans hexp)
      simp only [deltaPoly, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C] at this
      simpa using this
    have hc1 : 0 = 2 * A * B := by
      have := congrArg (fun P => P.coeff 1) (hW'.trans hexp)
      simp only [deltaPoly, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C] at this
      simpa using this
    have hA : A = 2 * r0 := by
      apply mul_left_cancel₀ h2ne
      calc 2 * A = 4 * r0 := hc3.symm
        _ = 2 * (2 * r0) := by ring
    have hAne : A ≠ 0 := by rw [hA]; exact mul_ne_zero h2ne hr0
    have hB : B = 0 := by
      rcases mul_eq_zero.mp hc1.symm with h2A | hB
      · exact ((mul_ne_zero h2ne hAne) h2A).elim
      · exact hB
    rw [hA, hB] at hc2
    apply h2r0
    apply mul_left_cancel₀ h2ne
    calc 2 * (2 * r0 ^ 2) = (2 * r0) ^ 2 + 2 * 0 := by ring
      _ = 2 * b := hc2.symm

-- Part 5: Stepanov elementary bound for M=3, J_S=1, J_R=3, K=16, all primes q >= 37
private lemma base_q_blocks_zero {q : ℕ} [Fact q.Prime]
    {h0 h1 h2 : Polynomial (ZMod q)}
    (hd0 : ∀ k ≥ q, h0.coeff k = 0)
    (hd1 : ∀ k ≥ q, h1.coeff k = 0)
    (hd2 : ∀ k ≥ q, h2.coeff k = 0)
    (hsum : h0 + h1 * X ^ q + h2 * X ^ (2 * q) = 0) :
    h0 = 0 ∧ h1 = 0 ∧ h2 = 0 := by
  have hqpos : 0 < q := (Fact.out : q.Prime).pos
  have hc0 : h0 = 0 := by
    ext k
    by_cases hk : k < q
    · have h := congrArg (fun P => P.coeff k) hsum
      simp only [coeff_add, coeff_mul_X_pow', coeff_zero] at h
      have h1' : ¬ (q ≤ k) := by omega
      have h2' : ¬ (2 * q ≤ k) := by omega
      simp [h1', h2'] at h
      exact h
    · exact hd0 k (by omega)
  have hc1 : h1 = 0 := by
    ext k
    by_cases hk : k < q
    · have h := congrArg (fun P => P.coeff (k + q)) hsum
      simp only [hc0, zero_add, coeff_add, coeff_mul_X_pow', coeff_zero] at h
      have h1' : q ≤ k + q := by omega
      have h2' : ¬ (2 * q ≤ k + q) := by omega
      simp [h1', h2'] at h
      exact h
    · exact hd1 k (by omega)
  have hc2 : h2 = 0 := by
    ext k
    by_cases hk : k < q
    · have h := congrArg (fun P => P.coeff (k + 2 * q)) hsum
      simp only [hc0, hc1, zero_add, zero_mul, coeff_mul_X_pow', coeff_zero] at h
      have h2' : 2 * q ≤ k + 2 * q := by omega
      simp [h2'] at h
      exact h
    · exact hd2 k (by omega)
  exact ⟨hc0, hc1, hc2⟩

private lemma natDegree_eq_zero_of_dvd_derivative {q : ℕ} [Fact q.Prime]
    {H : Polynomial (ZMod q)} (hH0 : H ≠ 0) (hHlt : H.natDegree < q)
    (hdvd : H ∣ H.derivative) : H.natDegree = 0 := by
  by_contra hpos
  have h1 : 1 ≤ H.natDegree := Nat.pos_of_ne_zero hpos
  have hne : H.derivative ≠ 0 := by
    intro h0
    have hc := congrArg (fun P => P.coeff (H.natDegree - 1)) h0
    rw [coeff_derivative, coeff_zero] at hc
    have hidx : H.natDegree - 1 + 1 = H.natDegree := by omega
    rw [hidx] at hc
    have hlc : H.coeff H.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hH0
    have hdeg_ne : (H.natDegree : ZMod q) ≠ 0 := zmod_nat_ne_zero h1 hHlt
    have hcast : ((H.natDegree - 1 : ℕ) : ZMod q) + 1 = (H.natDegree : ZMod q) := by
      rw [← Nat.cast_add_one, hidx]
    rw [hcast] at hc
    exact mul_ne_zero hlc hdeg_ne hc
  have hle : H.natDegree ≤ H.derivative.natDegree := natDegree_le_of_dvd hdvd hne
  have hlt : H.derivative.natDegree < H.natDegree := natDegree_derivative_lt hpos
  omega

private lemma eq_C_mul_of_deriv_eq {q : ℕ} [Fact q.Prime]
    {P Q : Polynomial (ZMod q)} (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    (hPlt : P.natDegree < q) (hQlt : Q.natDegree < q)
    (hEq : P.derivative * Q = P * Q.derivative) :
    ∃ c : ZMod q, c ≠ 0 ∧ P = C c * Q := by
  let g : Polynomial (ZMod q) := EuclideanDomain.gcd P Q
  have hgP : g ∣ P := EuclideanDomain.gcd_dvd_left P Q
  have hgQ : g ∣ Q := EuclideanDomain.gcd_dvd_right P Q
  rcases hgP with ⟨P0, hP⟩
  rcases hgQ with ⟨Q0, hQ⟩
  have hg0 : g ≠ 0 := fun h => hP0 (by rw [hP, h, zero_mul])
  have hP0_ne : P0 ≠ 0 := fun h => hP0 (by rw [hP, h, mul_zero])
  have hQ0_ne : Q0 ≠ 0 := fun h => hQ0 (by rw [hQ, h, mul_zero])
  have hcop : IsCoprime P0 Q0 := by
    have hbez : g = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q :=
      EuclideanDomain.gcd_eq_gcd_ab P Q
    refine ⟨EuclideanDomain.gcdA P Q, EuclideanDomain.gcdB P Q, ?_⟩
    apply mul_left_cancel₀ hg0
    calc g * (EuclideanDomain.gcdA P Q * P0 + EuclideanDomain.gcdB P Q * Q0)
        = (g * P0) * EuclideanDomain.gcdA P Q + (g * Q0) * EuclideanDomain.gcdB P Q := by ring
      _ = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q := by rw [← hP, ← hQ]
      _ = g := hbez.symm
      _ = g * 1 := (mul_one g).symm
  have hEq0 : P0.derivative * Q0 = P0 * Q0.derivative := by
    have h1 : (g * P0).derivative * (g * Q0) = (g * P0) * (g * Q0).derivative := by
      rw [← hP, ← hQ]; exact hEq
    rw [derivative_mul, derivative_mul] at h1
    have h2 : g ^ 2 * (P0.derivative * Q0) = g ^ 2 * (P0 * Q0.derivative) := by
      calc g ^ 2 * (P0.derivative * Q0)
          = (g.derivative * P0 + g * P0.derivative) * (g * Q0) -
              g.derivative * g * P0 * Q0 := by ring
        _ = (g * P0) * (g.derivative * Q0 + g * Q0.derivative) -
              g.derivative * g * P0 * Q0 := by rw [h1]
        _ = g ^ 2 * (P0 * Q0.derivative) := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hg0) h2
  have hP0_lt : P0.natDegree < q := by
    have := natDegree_le_of_dvd ⟨g, by rw [mul_comm]; exact hP⟩ hP0
    omega
  have hQ0_lt : Q0.natDegree < q := by
    have := natDegree_le_of_dvd ⟨g, by rw [mul_comm]; exact hQ⟩ hQ0
    omega
  have hP0_dvd : P0 ∣ P0.derivative := by
    have h : P0 ∣ P0.derivative * Q0 := ⟨Q0.derivative, hEq0⟩
    exact hcop.dvd_of_dvd_mul_right h
  have hQ0_dvd : Q0 ∣ Q0.derivative := by
    have h : Q0 ∣ Q0.derivative * P0 := ⟨P0.derivative, by rw [mul_comm, ← hEq0, mul_comm]⟩
    exact hcop.symm.dvd_of_dvd_mul_right h
  have hP0_deg : P0.natDegree = 0 := natDegree_eq_zero_of_dvd_derivative hP0_ne hP0_lt hP0_dvd
  have hQ0_deg : Q0.natDegree = 0 := natDegree_eq_zero_of_dvd_derivative hQ0_ne hQ0_lt hQ0_dvd
  have hP0_c : P0 = C (P0.coeff 0) := eq_C_of_natDegree_eq_zero hP0_deg
  have hQ0_c : Q0 = C (Q0.coeff 0) := eq_C_of_natDegree_eq_zero hQ0_deg
  set a0 : ZMod q := P0.coeff 0
  set b0 : ZMod q := Q0.coeff 0
  have ha : a0 ≠ 0 := fun h => hP0_ne (by rw [hP0_c, h, map_zero])
  have hb : b0 ≠ 0 := fun h => hQ0_ne (by rw [hQ0_c, h, map_zero])
  refine ⟨a0 / b0, div_ne_zero ha hb, ?_⟩
  rw [hP, hQ, hP0_c, hQ0_c]
  have : C (a0 / b0) * C b0 = C a0 := by
    rw [← map_mul, div_mul_cancel₀ _ hb]
  calc g * C a0 = g * (C (a0 / b0) * C b0) := by rw [this]
    _ = C (a0 / b0) * (g * C b0) := by ring

private lemma is_sq_of_sq_mul_eq_C_sq {q : ℕ} [Fact q.Prime]
    {r s f : Polynomial (ZMod q)} (hr : r ≠ 0) (hs : s ≠ 0) (hf : f.Monic)
    {c : ZMod q} (hEq : r ^ 2 * f = C c * s ^ 2) :
    ∃ W : Polynomial (ZMod q), f = W ^ 2 := by
  have hrlc : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hr
  have hslc : s.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hs
  have hc_eq : c = (r.leadingCoeff / s.leadingCoeff) ^ 2 := by
    have h1 := congrArg leadingCoeff hEq
    rw [leadingCoeff_mul, leadingCoeff_pow, hf.leadingCoeff, mul_one] at h1
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul] at hEq
      have hrf : r ^ 2 * f ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr) hf.ne_zero
      exact hrf hEq
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow] at h1
    have hs2 : s.leadingCoeff ^ 2 ≠ 0 := pow_ne_zero 2 hslc
    rw [div_pow, eq_div_iff hs2]
    exact h1.symm
  let lam : ZMod q := r.leadingCoeff / s.leadingCoeff
  let s' : Polynomial (ZMod q) := C lam * s
  have hs' : s' ≠ 0 := mul_ne_zero (C_ne_zero.mpr (div_ne_zero hrlc hslc)) hs
  have hEq' : r ^ 2 * f = s' ^ 2 := by
    rw [hEq, hc_eq]
    dsimp only [s', lam]
    rw [mul_pow, map_pow]
  set g : Polynomial (ZMod q) := EuclideanDomain.gcd r s'
  rcases EuclideanDomain.gcd_dvd_left r s' with ⟨u, hu⟩
  rcases EuclideanDomain.gcd_dvd_right r s' with ⟨v, hv⟩
  have hg0 : g ≠ 0 := fun h => hr (by rw [hu]; change g * u = 0; rw [h, zero_mul])
  have hcop : IsCoprime u v := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab r s'
    refine ⟨EuclideanDomain.gcdA r s', EuclideanDomain.gcdB r s', ?_⟩
    apply mul_left_cancel₀ hg0
    calc g * (EuclideanDomain.gcdA r s' * u + EuclideanDomain.gcdB r s' * v)
        = (g * u) * EuclideanDomain.gcdA r s' + (g * v) * EuclideanDomain.gcdB r s' := by ring
      _ = r * EuclideanDomain.gcdA r s' + s' * EuclideanDomain.gcdB r s' := by rw [← hu, ← hv]
      _ = g := hbez.symm
      _ = g * 1 := (mul_one g).symm
  have huv : u ^ 2 * f = v ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg0)
    calc g ^ 2 * (u ^ 2 * f) = (g * u) ^ 2 * f := by ring
      _ = r ^ 2 * f := by rw [← hu]
      _ = s' ^ 2 := hEq'
      _ = (g * v) ^ 2 := by rw [hv]
      _ = g ^ 2 * v ^ 2 := by ring
  have hcop2 : IsCoprime (u ^ 2) (v ^ 2) := (hcop.pow_left).pow_right
  have hu2_unit : IsUnit (u ^ 2) := by
    have h1 : u ^ 2 ∣ v ^ 2 := ⟨f, huv.symm⟩
    have h2 : u ^ 2 ∣ 1 := by
      rcases hcop2 with ⟨a, b, hab⟩
      rw [← hab]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right h1 b)
    exact isUnit_of_dvd_one h2
  have hu_deg : u.natDegree = 0 := by
    have := natDegree_eq_zero_of_isUnit hu2_unit
    have hu0 : u ≠ 0 := fun h => hr (by rw [hu, h, mul_zero])
    rw [sq, natDegree_mul hu0 hu0] at this
    omega
  have hu_c : u = C (u.coeff 0) := eq_C_of_natDegree_eq_zero hu_deg
  set a0 : ZMod q := u.coeff 0
  have ha0 : a0 ≠ 0 := fun h =>
    hr (by rw [hu, hu_c, h, map_zero, mul_zero])
  refine ⟨C a0⁻¹ * v, ?_⟩
  rw [mul_pow, ← map_pow]
  have hinv : C (a0⁻¹ ^ 2) * C a0 ^ 2 = 1 := by
    rw [← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ ha0, one_pow, map_one]
  calc f = 1 * f := (one_mul f).symm
    _ = C (a0⁻¹ ^ 2) * (u ^ 2 * f) := by rw [hu_c, ← mul_assoc, hinv]
    _ = C (a0⁻¹ ^ 2) * v ^ 2 := by rw [huv]

private lemma deriv_X_pow_q {q : ℕ} [Fact q.Prime] (k : ℕ) :
    ((X : Polynomial (ZMod q)) ^ (k * q)).derivative = 0 := by
  rw [derivative_X_pow]
  have h0 : ((k * q : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
  rw [h0, map_zero, zero_mul]

private lemma X_sub_C_pow3_dvd_of_deriv2 {q : ℕ} [Fact q.Prime] (hq : 37 ≤ q)
    {Φ : Polynomial (ZMod q)} {x : ZMod q}
    (h0 : Φ.eval x = 0) (h1 : Φ.derivative.eval x = 0)
    (h2 : Φ.derivative.derivative.eval x = 0) :
    (X - C x) ^ 3 ∣ Φ := by
  have h2ne : (2 : ZMod q) ≠ 0 := by simpa using zmod_nat_ne_zero (q := q) (k := 2) (by decide) (by omega)
  rcases dvd_iff_isRoot.mpr h0 with ⟨Q1, hQ1⟩
  have hQ1_0 : Q1.eval x = 0 := by
    have hd := congrArg (fun P => P.derivative.eval x) hQ1
    rw [h1, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at hd
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd
    exact hd.symm
  rcases dvd_iff_isRoot.mpr hQ1_0 with ⟨Q2, hQ2⟩
  have hΦ2 : Φ = (X - C x) ^ 2 * Q2 := by
    rw [hQ1, hQ2]; ring
  have hQ2_0 : Q2.eval x = 0 := by
    have hd := congrArg (fun P => P.derivative.derivative.eval x) hΦ2
    rw [h2] at hd
    have hd2 : ((X - C x) ^ 2 * Q2).derivative.derivative =
        2 * Q2 + 4 * (X - C x) * Q2.derivative + (X - C x) ^ 2 * Q2.derivative.derivative := by
      rw [sq]
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, derivative_add,
        derivative_one, derivative_zero]
      ring
    rw [hd2] at hd
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_ofNat,
      sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left h2ne
  rcases dvd_iff_isRoot.mpr hQ2_0 with ⟨Q3, hQ3⟩
  refine ⟨Q3, ?_⟩
  rw [hΦ2, hQ3]; ring

private noncomputable def vecToPoly {q : ℕ} (v : Fin 16 → ZMod q) : Polynomial (ZMod q) :=
  ∑ i : Fin 16, C (v i) * X ^ (i : ℕ)

private lemma vecToPoly_natDegree_le {q : ℕ} (v : Fin 16 → ZMod q) :
    (vecToPoly v).natDegree ≤ 15 := by
  refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := i.isLt; omega)

private lemma vecToPoly_coeff_eq_zero {q : ℕ} (v : Fin 16 → ZMod q) {k : ℕ} (hk : 16 ≤ k) :
    (vecToPoly v).coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (vecToPoly_natDegree_le v) (by omega))

private lemma vecToPoly_sub {q : ℕ} (v w : Fin 16 → ZMod q) :
    vecToPoly (v - w) = vecToPoly v - vecToPoly w := by
  unfold vecToPoly
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Pi.sub_apply, map_sub, sub_mul]

private lemma vecToPoly_eq_zero_iff {q : ℕ} (v : Fin 16 → ZMod q) :
    vecToPoly v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hc := congrArg (fun P => P.coeff (i : ℕ)) h
    rw [coeff_zero] at hc
    unfold vecToPoly at hc
    have hsum : (∑ j : Fin 16, C (v j) * (X : Polynomial (ZMod q)) ^ (j : ℕ)).coeff (i : ℕ) =
        ∑ j : Fin 16, (C (v j) * (X : Polynomial (ZMod q)) ^ (j : ℕ)).coeff (i : ℕ) := by
      clear hc
      induction (Finset.univ : Finset (Fin 16)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]
    rw [hsum, Finset.sum_eq_single i] at hc
    · simpa [coeff_C_mul_X_pow] using hc
    · intro j _ hji
      simp only [coeff_C_mul_X_pow]
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro h; subst h; simp [vecToPoly]

private lemma stepanov_exists_nonsquare {q : ℕ} [Fact q.Prime] (hq : 37 ≤ q)
    {f : Polynomial (ZMod q)} (hfmon : f.Monic) (hfdeg : f.natDegree = 4)
    (hfnsq : ¬ ∃ W : Polynomial (ZMod q), f = W ^ 2) :
    ∃ t : ZMod q, t ≠ 0 ∧ ∀ y : ZMod q, y ^ 2 ≠ f.eval t := by
  classical
  have hp : q.Prime := Fact.out
  have hqodd : Odd q := hp.odd_of_ne_two (by omega)
  let m : ℕ := (q - 1) / 2
  have h2m : 2 * m + 1 = q := by
    rcases hqodd with ⟨k, hk⟩
    dsimp [m]; omega
  have hm2 : 2 ≤ m := by omega
  have h2m_zmod : (2 : ZMod q) * (m : ZMod q) + 1 = 0 := by
    have : ((2 * m + 1 : ℕ) : ZMod q) = 0 := by rw [h2m, ZMod.natCast_self]
    simpa [Nat.cast_add, Nat.cast_mul] using this
  let f1 : Polynomial (ZMod q) := f.derivative
  let f2 : Polynomial (ZMod q) := f1.derivative
  have hf1_deg : f1.natDegree ≤ 3 := by
    dsimp only [f1]; have := natDegree_derivative_le f; omega
  have hf2_deg : f2.natDegree ≤ 2 := by
    dsimp only [f2]; have := natDegree_derivative_le f1; omega
  let E0 (v : Fin 4 → Fin 16 → ZMod q) : Polynomial (ZMod q) :=
    vecToPoly (v 0) + X * vecToPoly (v 1) + X ^ 2 * vecToPoly (v 2) + vecToPoly (v 3)
  let E1 (v : Fin 4 → Fin 16 → ZMod q) : Polynomial (ZMod q) :=
    -(f * (vecToPoly (v 1) + 2 * X * vecToPoly (v 2))) + C (m : ZMod q) * f1 * vecToPoly (v 3)
  let E2 (v : Fin 4 → Fin 16 → ZMod q) : Polynomial (ZMod q) :=
    -(f ^ 2 * (2 * (vecToPoly (v 1)).derivative + 4 * X * (vecToPoly (v 2)).derivative +
        2 * vecToPoly (v 2))) +
      C (2 * (m : ZMod q)) * f * f1 * (vecToPoly (v 3)).derivative +
      C (m : ZMod q) * f * f2 * vecToPoly (v 3) +
      C ((m : ZMod q) * ((m : ZMod q) - 1)) * f1 ^ 2 * vecToPoly (v 3)
  have hE0_deg : ∀ v, (E0 v).natDegree ≤ 17 := by
    intro v
    dsimp only [E0]
    have h0 := vecToPoly_natDegree_le (v 0)
    have h1 := vecToPoly_natDegree_le (v 1)
    have h2 := vecToPoly_natDegree_le (v 2)
    have h3 := vecToPoly_natDegree_le (v 3)
    refine (natDegree_add_le _ _).trans (max_le ?_ (by omega))
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le (by omega) ?_)
      exact (natDegree_mul_le).trans (by simp; omega)
    · exact (natDegree_mul_le).trans (by simp; omega)
  have hE1_deg : ∀ v, (E1 v).natDegree ≤ 20 := by
    intro v
    dsimp only [E1]
    have h1 := vecToPoly_natDegree_le (v 1)
    have h2 := vecToPoly_natDegree_le (v 2)
    have h3 := vecToPoly_natDegree_le (v 3)
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_neg]
      refine (natDegree_mul_le).trans ?_
      have hmid : (vecToPoly (v 1) + 2 * X * vecToPoly (v 2)).natDegree ≤ 16 := by
        refine (natDegree_add_le _ _).trans (max_le (by omega) ?_)
        refine (natDegree_mul_le).trans ?_
        have h2X : (2 * X : Polynomial (ZMod q)).natDegree ≤ 1 :=
          (natDegree_mul_le).trans (by simp)
        omega
      omega
    · refine (natDegree_mul_le).trans ?_
      have hmf1 : (C (m : ZMod q) * f1).natDegree ≤ 3 :=
        (natDegree_mul_le).trans (by simp; omega)
      omega
  have hE2_deg : ∀ v, (E2 v).natDegree ≤ 23 := by
    intro v
    dsimp only [E2]
    have h1 := vecToPoly_natDegree_le (v 1)
    have h2 := vecToPoly_natDegree_le (v 2)
    have h3 := vecToPoly_natDegree_le (v 3)
    have hd1 : (vecToPoly (v 1)).derivative.natDegree ≤ 14 := by
      have := natDegree_derivative_le (vecToPoly (v 1)); omega
    have hd2 : (vecToPoly (v 2)).derivative.natDegree ≤ 14 := by
      have := natDegree_derivative_le (vecToPoly (v 2)); omega
    have hd3 : (vecToPoly (v 3)).derivative.natDegree ≤ 14 := by
      have := natDegree_derivative_le (vecToPoly (v 3)); omega
    have hf2pow : (f ^ 2).natDegree ≤ 8 := by
      rw [sq]; exact natDegree_mul_le.trans (by omega)
    have hf1pow : (f1 ^ 2).natDegree ≤ 6 := by
      rw [sq]; exact natDegree_mul_le.trans (by omega)
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · rw [natDegree_neg]
          refine natDegree_mul_le.trans ?_
          have hmid : (2 * (vecToPoly (v 1)).derivative + 4 * X * (vecToPoly (v 2)).derivative +
              2 * vecToPoly (v 2)).natDegree ≤ 15 := by
            have h2d : (2 : Polynomial (ZMod q)).natDegree = 0 := by
              rw [← map_ofNat C 2, natDegree_C]
            have h4d : (4 : Polynomial (ZMod q)).natDegree = 0 := by
              rw [← map_ofNat C 4, natDegree_C]
            refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
            · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
              · exact natDegree_mul_le.trans (by rw [h2d]; omega)
              · refine natDegree_mul_le.trans ?_
                have : (4 * X : Polynomial (ZMod q)).natDegree ≤ 1 :=
                  natDegree_mul_le.trans (by rw [h4d, natDegree_X])
                omega
            · exact natDegree_mul_le.trans (by rw [h2d]; omega)
          omega
        · refine natDegree_mul_le.trans ?_
          have hff1 : (C (2 * (m : ZMod q)) * f * f1).natDegree ≤ 7 := by
            refine natDegree_mul_le.trans ?_
            have : (C (2 * (m : ZMod q)) * f).natDegree ≤ 4 :=
              natDegree_mul_le.trans (by rw [natDegree_C]; omega)
            omega
          omega
      · refine natDegree_mul_le.trans ?_
        have hff2 : (C (m : ZMod q) * f * f2).natDegree ≤ 6 := by
          refine natDegree_mul_le.trans ?_
          have : (C (m : ZMod q) * f).natDegree ≤ 4 :=
            natDegree_mul_le.trans (by rw [natDegree_C]; omega)
          omega
        omega
    · refine natDegree_mul_le.trans ?_
      have : (C ((m : ZMod q) * ((m : ZMod q) - 1)) * f1 ^ 2).natDegree ≤ 6 :=
        natDegree_mul_le.trans (by rw [natDegree_C]; omega)
      omega
  -- Map 64 unknowns to 63 equations via pigeonhole
  let L : (Fin 4 → Fin 16 → ZMod q) → (Fin 18 → ZMod q) × (Fin 21 → ZMod q) × (Fin 24 → ZMod q) :=
    fun v => (fun i => (E0 v).coeff i, fun i => (E1 v).coeff i, fun i => (E2 v).coeff i)
  have hcard_lt :
      Fintype.card ((Fin 18 → ZMod q) × (Fin 21 → ZMod q) × (Fin 24 → ZMod q)) <
      Fintype.card (Fin 4 → Fin 16 → ZMod q) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, ZMod.card q,
      Finset.prod_const, Finset.card_univ]
    have hq2 : 2 ≤ q := by omega
    calc q ^ 18 * (q ^ 21 * q ^ 24) = q ^ 63 := by ring
      _ < q ^ 64 := Nat.pow_lt_pow_right hq2 (by decide)
      _ = (q ^ 16) ^ 4 := by ring
  rcases Fintype.exists_ne_map_eq_of_card_lt L hcard_lt with ⟨v1, v2, hvne, hLeq⟩
  let v : Fin 4 → Fin 16 → ZMod q := v1 - v2
  have hv0 : v ≠ 0 := sub_ne_zero.mpr hvne
  have hE0_sub : E0 v = E0 v1 - E0 v2 := by
    dsimp only [E0, v]
    simp only [Pi.sub_apply, vecToPoly_sub]
    ring
  have hE1_sub : E1 v = E1 v1 - E1 v2 := by
    dsimp only [E1, v]
    simp only [Pi.sub_apply, vecToPoly_sub]
    ring
  have hE2_sub : E2 v = E2 v1 - E2 v2 := by
    dsimp only [E2, v]
    simp only [Pi.sub_apply, vecToPoly_sub, derivative_sub]
    ring
  have hE0_zero : E0 v = 0 := by
    ext k
    rw [coeff_zero]
    by_cases hk : k < 18
    · rw [hE0_sub, coeff_sub]
      have := congrFun (congrArg Prod.fst hLeq) ⟨k, hk⟩
      exact sub_eq_zero.mpr this
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hE0_deg v) (by omega))
  have hE1_zero : E1 v = 0 := by
    ext k
    rw [coeff_zero]
    by_cases hk : k < 21
    · rw [hE1_sub, coeff_sub]
      have := congrFun (congrArg (fun x => x.2.1) hLeq) ⟨k, hk⟩
      exact sub_eq_zero.mpr this
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hE1_deg v) (by omega))
  have hE2_zero : E2 v = 0 := by
    ext k
    rw [coeff_zero]
    by_cases hk : k < 24
    · rw [hE2_sub, coeff_sub]
      have := congrFun (congrArg (fun x => x.2.2) hLeq) ⟨k, hk⟩
      exact sub_eq_zero.mpr this
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hE2_deg v) (by omega))
  let r0 : Polynomial (ZMod q) := vecToPoly (v 0)
  let r1 : Polynomial (ZMod q) := vecToPoly (v 1)
  let r2 : Polynomial (ZMod q) := vecToPoly (v 2)
  let s : Polynomial (ZMod q) := vecToPoly (v 3)
  let Φ : Polynomial (ZMod q) := r0 + r1 * X ^ q + r2 * X ^ (2 * q) + s * f ^ m
  have hr0_deg : r0.natDegree ≤ 15 := vecToPoly_natDegree_le (v 0)
  have hr1_deg : r1.natDegree ≤ 15 := vecToPoly_natDegree_le (v 1)
  have hr2_deg : r2.natDegree ≤ 15 := vecToPoly_natDegree_le (v 2)
  have hs_deg : s.natDegree ≤ 15 := vecToPoly_natDegree_le (v 3)
  -- Derivative formulas for Φ
  have hΦ_d1 : f * Φ.derivative =
      f * (r0.derivative + r1.derivative * X ^ q + r2.derivative * X ^ (2 * q)) +
      (f * s.derivative + C (m : ZMod q) * f1 * s) * f ^ m := by
    have hxq1 : ((X : Polynomial (ZMod q)) ^ q).derivative = 0 := by
      simpa using deriv_X_pow_q (q := q) 1
    have hxq2 : ((X : Polynomial (ZMod q)) ^ (2 * q)).derivative = 0 :=
      deriv_X_pow_q (q := q) 2
    have hfm : (f ^ m).derivative = C (m : ZMod q) * f ^ (m - 1) * f1 := by
      rw [derivative_pow]
    have hpow1 : f * f ^ (m - 1) = f ^ m := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    dsimp only [Φ]
    simp only [derivative_add, derivative_mul, hxq1, hxq2, mul_zero, add_zero, hfm]
    calc f * (r0.derivative + r1.derivative * X ^ q + r2.derivative * X ^ (2 * q) +
            (s.derivative * f ^ m + s * (C (m : ZMod q) * f ^ (m - 1) * f1)))
        = f * (r0.derivative + r1.derivative * X ^ q + r2.derivative * X ^ (2 * q)) +
            f * s.derivative * f ^ m + C (m : ZMod q) * f1 * s * (f * f ^ (m - 1)) := by ring
      _ = f * (r0.derivative + r1.derivative * X ^ q + r2.derivative * X ^ (2 * q)) +
            (f * s.derivative + C (m : ZMod q) * f1 * s) * f ^ m := by rw [hpow1]; ring
  have hΦ_d2 : f ^ 2 * Φ.derivative.derivative =
      f ^ 2 * (r0.derivative.derivative + r1.derivative.derivative * X ^ q +
        r2.derivative.derivative * X ^ (2 * q)) +
      (f ^ 2 * s.derivative.derivative +
        C (2 * (m : ZMod q)) * f * f1 * s.derivative +
        C (m : ZMod q) * f * f2 * s +
        C ((m : ZMod q) * ((m : ZMod q) - 1)) * f1 ^ 2 * s) * f ^ m := by
    have hxq1 : ((X : Polynomial (ZMod q)) ^ q).derivative = 0 := by
      simpa using deriv_X_pow_q (q := q) 1
    have hxq2 : ((X : Polynomial (ZMod q)) ^ (2 * q)).derivative = 0 :=
      deriv_X_pow_q (q := q) 2
    have hfm1 : (f ^ m).derivative = C (m : ZMod q) * f ^ (m - 1) * f1 := by
      rw [derivative_pow]
    have hfm2 : (f ^ (m - 1)).derivative = C ((m - 1 : ℕ) : ZMod q) * f ^ (m - 2) * f1 := by
      rw [derivative_pow, show m - 1 - 1 = m - 2 by omega]
    have hcast_m1 : ((m - 1 : ℕ) : ZMod q) = (m : ZMod q) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hpow1 : f * f ^ (m - 1) = f ^ m := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have hpow2 : f ^ 2 * f ^ (m - 2) = f ^ m := by
      rw [← pow_add, show 2 + (m - 2) = m by omega]
    have hΦ1_raw : Φ.derivative =
        r0.derivative + r1.derivative * X ^ q + r2.derivative * X ^ (2 * q) +
        s.derivative * f ^ m + C (m : ZMod q) * f1 * s * f ^ (m - 1) := by
      dsimp only [Φ]
      simp only [derivative_add, derivative_mul, hxq1, hxq2, mul_zero, add_zero, hfm1]
      ring
    rw [hΦ1_raw]
    simp only [derivative_add, derivative_mul, derivative_C, hxq1, hxq2, zero_mul, mul_zero,
      zero_add, add_zero, hfm1, hfm2, hcast_m1]
    have h1 : f ^ 2 * f ^ (m - 1) = f * f ^ m := by
      rw [sq, mul_assoc, hpow1]
    have hC2 : C (2 * (m : ZMod q)) = 2 * C (m : ZMod q) := by rw [map_mul, map_ofNat]
    have hCm : C ((m : ZMod q) * ((m : ZMod q) - 1)) = C (m : ZMod q) * C ((m : ZMod q) - 1) := by
      rw [map_mul]
    rw [hC2, hCm]
    calc f ^ 2 * (r0.derivative.derivative + r1.derivative.derivative * X ^ q +
            r2.derivative.derivative * X ^ (2 * q) +
            (s.derivative.derivative * f ^ m + s.derivative * (C (m : ZMod q) * f ^ (m - 1) * f1)) +
            ((C (m : ZMod q) * f2 * s + C (m : ZMod q) * f1 * s.derivative) * f ^ (m - 1) +
              C (m : ZMod q) * f1 * s * (C ((m : ZMod q) - 1) * f ^ (m - 2) * f1)))
        = f ^ 2 * (r0.derivative.derivative + r1.derivative.derivative * X ^ q +
            r2.derivative.derivative * X ^ (2 * q)) +
          f ^ 2 * s.derivative.derivative * f ^ m +
          2 * C (m : ZMod q) * f1 * s.derivative * (f ^ 2 * f ^ (m - 1)) +
          C (m : ZMod q) * f2 * s * (f ^ 2 * f ^ (m - 1)) +
          C (m : ZMod q) * C ((m : ZMod q) - 1) * f1 ^ 2 * s * (f ^ 2 * f ^ (m - 2)) := by ring
      _ = _ := by rw [h1, hpow2]; ring
  -- Non-vanishing of Φ
  have hΦ_ne : Φ ≠ 0 := by
    intro hΦ0
    by_cases hs0 : s = 0
    · have hsum0 : r0 + r1 * X ^ q + r2 * X ^ (2 * q) = 0 := by
        simpa [Φ, hs0] using hΦ0
      have hblocks := base_q_blocks_zero
        (fun k hk => vecToPoly_coeff_eq_zero (v 0) (by omega))
        (fun k hk => vecToPoly_coeff_eq_zero (v 1) (by omega))
        (fun k hk => vecToPoly_coeff_eq_zero (v 2) (by omega))
        hsum0
      apply hv0
      ext i j
      fin_cases i
      · exact congrFun ((vecToPoly_eq_zero_iff (v 0)).mp hblocks.1) j
      · exact congrFun ((vecToPoly_eq_zero_iff (v 1)).mp hblocks.2.1) j
      · exact congrFun ((vecToPoly_eq_zero_iff (v 2)).mp hblocks.2.2) j
      · exact congrFun ((vecToPoly_eq_zero_iff (v 3)).mp hs0) j
    · have hR_eq : r0 + r1 * X ^ q + r2 * X ^ (2 * q) = -(s * f ^ m) :=
        eq_neg_of_add_eq_zero_left hΦ0
      have hd1_zero : f * Φ.derivative = 0 := by rw [hΦ0, derivative_zero, mul_zero]
      rw [hΦ_d1] at hd1_zero
      have helim :
          (s * f * r0.derivative - r0 * (f * s.derivative + C (m : ZMod q) * f1 * s)) +
          (s * f * r1.derivative - r1 * (f * s.derivative + C (m : ZMod q) * f1 * s)) * X ^ q +
          (s * f * r2.derivative - r2 * (f * s.derivative + C (m : ZMod q) * f1 * s)) * X ^ (2 * q) = 0 := by
        have hmul := congrArg (fun P => s * P) hd1_zero
        rw [mul_zero] at hmul
        calc _ = s * (f * (r0.derivative + r1.derivative * X ^ q + r2.derivative * X ^ (2 * q))) -
              (r0 + r1 * X ^ q + r2 * X ^ (2 * q)) * (f * s.derivative + C (m : ZMod q) * f1 * s) := by ring
          _ = s * (f * (r0.derivative + r1.derivative * X ^ q + r2.derivative * X ^ (2 * q)) +
              (f * s.derivative + C (m : ZMod q) * f1 * s) * f ^ m) := by rw [hR_eq]; ring
          _ = 0 := hmul
      have hdeg_hi : ∀ r : Polynomial (ZMod q), r.natDegree ≤ 15 →
          ∀ k ≥ q, (s * f * r.derivative - r * (f * s.derivative + C (m : ZMod q) * f1 * s)).coeff k = 0 := by
        intro r hr k hk
        refine coeff_eq_zero_of_natDegree_lt ?_
        have hrd : r.derivative.natDegree ≤ 14 := by have := natDegree_derivative_le r; omega
        have hsd : s.derivative.natDegree ≤ 14 := by have := natDegree_derivative_le s; omega
        have hlt : (s * f * r.derivative - r * (f * s.derivative + C (m : ZMod q) * f1 * s)).natDegree ≤ 34 := by
          refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · refine natDegree_mul_le.trans ?_
            have : (s * f).natDegree ≤ 19 := natDegree_mul_le.trans (by omega)
            omega
          · refine natDegree_mul_le.trans ?_
            have hmid : (f * s.derivative + C (m : ZMod q) * f1 * s).natDegree ≤ 18 := by
              refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
              · exact natDegree_mul_le.trans (by omega)
              · refine natDegree_mul_le.trans ?_
                have : (C (m : ZMod q) * f1).natDegree ≤ 3 := natDegree_mul_le.trans (by simp; omega)
                omega
            omega
        omega
      have hblocks := base_q_blocks_zero
        (hdeg_hi r0 hr0_deg) (hdeg_hi r1 hr1_deg) (hdeg_hi r2 hr2_deg) helim
      have hex_r : ∃ r : Polynomial (ZMod q), r ≠ 0 ∧ r.natDegree ≤ 15 ∧
          s * f * r.derivative = r * (f * s.derivative + C (m : ZMod q) * f1 * s) := by
        by_cases h0 : r0 ≠ 0
        · exact ⟨r0, h0, hr0_deg, sub_eq_zero.mp hblocks.1⟩
        · by_cases h1 : r1 ≠ 0
          · exact ⟨r1, h1, hr1_deg, sub_eq_zero.mp hblocks.2.1⟩
          · by_cases h2 : r2 ≠ 0
            · exact ⟨r2, h2, hr2_deg, sub_eq_zero.mp hblocks.2.2⟩
            · exfalso
              push Not at h0 h1 h2
              rw [h0, h1, h2] at hR_eq
              simp only [zero_mul, add_zero] at hR_eq
              have hsf : s * f ^ m ≠ 0 := mul_ne_zero hs0 (pow_ne_zero m hfmon.ne_zero)
              exact hsf (neg_eq_zero.mp hR_eq.symm)
      rcases hex_r with ⟨r, hr0_ne, hr_deg, hdiff⟩
      have hlogderiv : (r ^ 2 * f).derivative * s ^ 2 = (r ^ 2 * f) * (s ^ 2).derivative := by
        have hC2m : (2 : Polynomial (ZMod q)) * C (m : ZMod q) + 1 = 0 := by
          have : C ((2 : ZMod q) * (m : ZMod q) + 1) = 0 := by rw [h2m_zmod, map_zero]
          simpa [map_add, map_mul, map_ofNat] using this
        have h1 : (r ^ 2 * f).derivative = 2 * r * r.derivative * f + r ^ 2 * f1 := by
          rw [derivative_mul, derivative_pow]; simp only [Nat.cast_ofNat, map_ofNat]; ring
        have h2 : (s ^ 2).derivative = 2 * s * s.derivative := by
          rw [derivative_pow]; simp only [Nat.cast_ofNat, map_ofNat]; ring
        rw [h1, h2]
        calc (2 * r * r.derivative * f + r ^ 2 * f1) * s ^ 2
            = 2 * r * s * (s * f * r.derivative) + r ^ 2 * s ^ 2 * f1 := by ring
          _ = 2 * r * s * (r * (f * s.derivative + C (m : ZMod q) * f1 * s)) +
                r ^ 2 * s ^ 2 * f1 := by rw [hdiff]
          _ = r ^ 2 * f * (2 * s * s.derivative) +
                (2 * C (m : ZMod q) + 1) * (r ^ 2 * s ^ 2 * f1) := by ring
          _ = r ^ 2 * f * (2 * s * s.derivative) := by rw [hC2m, zero_mul, add_zero]
      have hP0 : r ^ 2 * f ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr0_ne) hfmon.ne_zero
      have hQ0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
      have hPlt : (r ^ 2 * f).natDegree < q := by
        have : (r ^ 2 * f).natDegree ≤ 34 := by
          refine natDegree_mul_le.trans ?_
          have : (r ^ 2).natDegree ≤ 30 := by rw [sq]; exact natDegree_mul_le.trans (by omega)
          omega
        omega
      have hQlt : (s ^ 2).natDegree < q := by
        have : (s ^ 2).natDegree ≤ 30 := by rw [sq]; exact natDegree_mul_le.trans (by omega)
        omega
      rcases eq_C_mul_of_deriv_eq hP0 hQ0 hPlt hQlt hlogderiv with ⟨c0, _, hc0⟩
      exact hfnsq (is_sq_of_sq_mul_eq_C_sq hr0_ne hs0 hfmon hc0)
  -- Degree upper bound on Φ
  have hΦ_deg : Φ.natDegree ≤ 2 * q + 15 := by
    dsimp only [Φ]
    have hfm_deg : (f ^ m).natDegree = 2 * q - 2 := by
      rw [hfmon.natDegree_pow, hfdeg]
      omega
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_add_le _ _).trans (max_le (by omega) ?_)
        exact natDegree_mul_le.trans (by simp; omega)
      · exact natDegree_mul_le.trans (by simp; omega)
    · exact natDegree_mul_le.trans (by omega)
  -- Vanishing to order >= 3 at every x in S_+
  let Splus : Finset (ZMod q) := Finset.univ.filter (fun x => (f.eval x) ^ m = 1)
  have hvanish : ∀ x ∈ Splus, (X - C x) ^ 3 ∣ Φ := by
    intro x hx
    have hfxm : (f.eval x) ^ m = 1 := (Finset.mem_filter.mp hx).2
    have hfx_ne : f.eval x ≠ 0 := by
      intro h0; rw [h0, zero_pow (by omega)] at hfxm; exact zero_ne_one hfxm
    have hxq : x ^ q = x := ZMod.pow_card x
    have hx2q : x ^ (2 * q) = x ^ 2 := by rw [mul_comm, pow_mul, hxq]
    have hE0_d1 : (E0 v).derivative = 0 := by rw [hE0_zero, derivative_zero]
    have hE0_d2 : (E0 v).derivative.derivative = 0 := by rw [hE0_d1, derivative_zero]
    have h0 : Φ.eval x = 0 := by
      have hEq : Φ.eval x = (E0 v).eval x := by
        dsimp only [Φ, E0, r0, r1, r2, s]
        simp only [eval_add, eval_mul, eval_pow, eval_X, hxq, hx2q, hfxm, mul_one]
        ring
      rw [hEq, hE0_zero, eval_zero]
    have h1 : Φ.derivative.eval x = 0 := by
      have hd1_eval : (f * Φ.derivative).eval x = (E1 v).eval x := by
        rw [hΦ_d1]
        have hE0d1_x : (E0 v).derivative.eval x = 0 := by rw [hE0_d1, eval_zero]
        have hE0d1_exp : (E0 v).derivative =
            r0.derivative + (r1 + X * r1.derivative) + (2 * X * r2 + X ^ 2 * r2.derivative) +
            s.derivative := by
          dsimp only [E0, r0, r1, r2, s]
          simp only [derivative_add, derivative_mul, derivative_pow, derivative_X,
            Nat.cast_ofNat, map_ofNat]
          ring
        rw [hE0d1_exp] at hE0d1_x
        simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] at hE0d1_x
        have hrel : r0.derivative.eval x + r1.derivative.eval x * x +
            r2.derivative.eval x * x ^ 2 + s.derivative.eval x =
            -(r1.eval x + 2 * x * r2.eval x) := by
          have : (r0.derivative.eval x + r1.derivative.eval x * x +
              r2.derivative.eval x * x ^ 2 + s.derivative.eval x) +
              (r1.eval x + 2 * x * r2.eval x) = 0 := by
            rw [← hE0d1_x]; ring
          exact eq_neg_of_add_eq_zero_left this
        dsimp only [E1, r0, r1, r2, s]
        simp only [eval_add, eval_mul, eval_neg, eval_pow, eval_X, eval_C, eval_ofNat,
          hxq, hx2q, hfxm, mul_one]
        calc f.eval x * (r0.derivative.eval x + r1.derivative.eval x * x +
                r2.derivative.eval x * x ^ 2) +
              (f.eval x * s.derivative.eval x + (m : ZMod q) * f1.eval x * s.eval x)
            = f.eval x * (r0.derivative.eval x + r1.derivative.eval x * x +
                r2.derivative.eval x * x ^ 2 + s.derivative.eval x) +
              (m : ZMod q) * f1.eval x * s.eval x := by ring
          _ = -(f.eval x * (r1.eval x + 2 * x * r2.eval x)) +
              (m : ZMod q) * f1.eval x * s.eval x := by rw [hrel]; ring
      rw [eval_mul, hE1_zero, eval_zero] at hd1_eval
      exact (mul_eq_zero.mp hd1_eval).resolve_left hfx_ne
    have h2 : Φ.derivative.derivative.eval x = 0 := by
      have hd2_eval : (f ^ 2 * Φ.derivative.derivative).eval x = (E2 v).eval x := by
        rw [hΦ_d2]
        have hE0d2_x : (E0 v).derivative.derivative.eval x = 0 := by rw [hE0_d2, eval_zero]
        have hE0d2_exp : (E0 v).derivative.derivative =
            r0.derivative.derivative + (2 * r1.derivative + X * r1.derivative.derivative) +
            (2 * r2 + 4 * X * r2.derivative + X ^ 2 * r2.derivative.derivative) +
            s.derivative.derivative := by
          dsimp only [E0, r0, r1, r2, s]
          rw [sq]
          simp only [derivative_add, derivative_mul, derivative_X, derivative_one]
          ring
        rw [hE0d2_exp] at hE0d2_x
        simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] at hE0d2_x
        have hrel : r0.derivative.derivative.eval x + r1.derivative.derivative.eval x * x +
            r2.derivative.derivative.eval x * x ^ 2 + s.derivative.derivative.eval x =
            -(2 * r1.derivative.eval x + 4 * x * r2.derivative.eval x + 2 * r2.eval x) := by
          have : (r0.derivative.derivative.eval x + r1.derivative.derivative.eval x * x +
              r2.derivative.derivative.eval x * x ^ 2 + s.derivative.derivative.eval x) +
              (2 * r1.derivative.eval x + 4 * x * r2.derivative.eval x + 2 * r2.eval x) = 0 := by
            rw [← hE0d2_x]; ring
          exact eq_neg_of_add_eq_zero_left this
        dsimp only [E2, r0, r1, r2, s]
        simp only [eval_add, eval_mul, eval_neg, eval_pow, eval_X, eval_C, eval_ofNat,
          hxq, hx2q, hfxm, mul_one]
        calc f.eval x ^ 2 * (r0.derivative.derivative.eval x +
                r1.derivative.derivative.eval x * x +
                r2.derivative.derivative.eval x * x ^ 2) +
              (f.eval x ^ 2 * s.derivative.derivative.eval x +
                2 * (m : ZMod q) * f.eval x * f1.eval x * s.derivative.eval x +
                (m : ZMod q) * f.eval x * f2.eval x * s.eval x +
                (m : ZMod q) * ((m : ZMod q) - 1) * f1.eval x ^ 2 * s.eval x)
            = f.eval x ^ 2 * (r0.derivative.derivative.eval x +
                r1.derivative.derivative.eval x * x +
                r2.derivative.derivative.eval x * x ^ 2 + s.derivative.derivative.eval x) +
              2 * (m : ZMod q) * f.eval x * f1.eval x * s.derivative.eval x +
              (m : ZMod q) * f.eval x * f2.eval x * s.eval x +
              (m : ZMod q) * ((m : ZMod q) - 1) * f1.eval x ^ 2 * s.eval x := by ring
          _ = -(f.eval x ^ 2 * (2 * r1.derivative.eval x + 4 * x * r2.derivative.eval x +
                2 * r2.eval x)) +
              2 * (m : ZMod q) * f.eval x * f1.eval x * s.derivative.eval x +
              (m : ZMod q) * f.eval x * f2.eval x * s.eval x +
              (m : ZMod q) * ((m : ZMod q) - 1) * f1.eval x ^ 2 * s.eval x := by
                rw [hrel]; ring
      rw [eval_mul, eval_pow, hE2_zero, eval_zero] at hd2_eval
      exact (mul_eq_zero.mp hd2_eval).resolve_left (pow_ne_zero 2 hfx_ne)
    exact X_sub_C_pow3_dvd_of_deriv2 hq h0 h1 h2
  -- Product of (X - C x)^3 divides Φ
  have hprod_dvd : (∏ x ∈ Splus, (X - C x) ^ 3) ∣ Φ := by
    refine Finset.prod_dvd_of_coprime ?_ hvanish
    intro x _ y _ hxy
    have hcop1 : IsCoprime (X - C x) (X - C y) := by
      refine ⟨C ((y - x)⁻¹), -C ((y - x)⁻¹), ?_⟩
      have hne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      calc C (y - x)⁻¹ * (X - C x) + -C (y - x)⁻¹ * (X - C y)
          = C (y - x)⁻¹ * C (y - x) := by rw [map_sub]; ring
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]
    exact (hcop1.pow_left).pow_right
  have hprod_deg : (∏ x ∈ Splus, (X - C x) ^ 3).natDegree = 3 * Splus.card := by
    have hmon : ∀ x ∈ Splus, ((X - C x) ^ 3 : Polynomial (ZMod q)).Monic :=
      fun x _ => (monic_X_sub_C x).pow 3
    rw [natDegree_prod_of_monic _ _ hmon]
    have heach : ∀ x ∈ Splus, ((X - C x) ^ 3 : Polynomial (ZMod q)).natDegree = 3 := by
      intro x _
      rw [(monic_X_sub_C x).natDegree_pow, natDegree_X_sub_C, mul_one]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
  have hSplus_le : 3 * Splus.card ≤ 2 * q + 15 := by
    rw [← hprod_deg]
    exact (natDegree_le_of_dvd hprod_dvd hΦ_ne).trans hΦ_deg
  -- Exclude 0, roots of f, and Splus
  let bad : Finset (ZMod q) := insert 0 (f.roots.toFinset ∪ Splus)
  have hroots_le : f.roots.toFinset.card ≤ 4 := by
    calc f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := card_roots' f
      _ = 4 := hfdeg
  have hbad_lt : bad.card < (Finset.univ : Finset (ZMod q)).card := by
    have h1 := Finset.card_insert_le (0 : ZMod q) (f.roots.toFinset ∪ Splus)
    have h2 := Finset.card_union_le f.roots.toFinset Splus
    dsimp only [bad]
    rw [Finset.card_univ, ZMod.card q]
    omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hbad_lt with ⟨t, _, ht⟩
  have ht0 : t ≠ 0 := fun h => ht (by simp [bad, h])
  have htroot : t ∉ f.roots.toFinset := fun h =>
    ht (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have htSplus : t ∉ Splus := fun h =>
    ht (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  have hft_ne : f.eval t ≠ 0 := by
    intro h0
    apply htroot
    rw [Multiset.mem_toFinset, mem_roots hfmon.ne_zero]
    exact h0
  refine ⟨t, ht0, fun y hy => ?_⟩
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide)] at hy; exact hft_ne hy.symm
  apply htSplus
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [← hy, ← pow_mul]
  have h2m_eq : 2 * m = q - 1 := by omega
  rw [h2m_eq]
  exact ZMod.pow_card_sub_one_eq_one hy0

private lemma depressed_large {q : ℕ} [Fact q.Prime] (hq : 37 ≤ q) :
    ∀ b c : ZMod q, ∃ p r : ZMod q,
      (∀ x : ZMod q, x ^ 3 + p * x + r ≠ 0) ∧
      (∀ y : ZMod q, y ^ 2 ≠ (b - p) ^ 2 - 4 * (c - r)) := by
  intro b c
  rcases exists_good_r0 hq b with ⟨r0, hr0_ne, hG0no, h2r0⟩
  obtain ⟨hmon, hdeg⟩ := deltaPoly_monic_deg4 r0 b c
  have hnsq := deltaPoly_not_sq hq (c := c) hr0_ne h2r0
  rcases stepanov_exists_nonsquare hq hmon hdeg hnsq with ⟨t, ht0, htnsq⟩
  refine ⟨-(t ^ 2), r0 * t ^ 3, ?_, ?_⟩
  · intro x hx
    apply hG0no (x / t)
    have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht0
    apply mul_left_cancel₀ ht3
    calc t ^ 3 * ((x / t) ^ 3 - x / t + r0)
        = x ^ 3 + -(t ^ 2) * x + r0 * t ^ 3 := by field_simp [ht0]; ring
      _ = 0 := hx
      _ = t ^ 3 * 0 := (mul_zero _).symm
  · intro y hy
    apply htnsq y
    rw [hy]
    dsimp only [deltaPoly]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    ring

end Conjectures.Goldbach.R20FqN3Aux

theorem Conjectures.Goldbach.R20FqTwoIrreducibleRepresentationN3Positive : (by
    classical
    exact ∀ (q : ℕ) [Fact (Nat.Prime q)], 5 ≤ q →
      ∀ (F : Polynomial (ZMod q)), F.Monic → F.natDegree = 3 →
        1 ≤ (Finset.univ.filter (fun c : Fin 2 → ZMod q =>
          let F1 := Polynomial.C (c 0) + Polynomial.C (c 1) *
            (Polynomial.X : Polynomial (ZMod q)) +
            (Polynomial.X : Polynomial (ZMod q)) ^ 2
          Irreducible F1 ∧ Irreducible (F - F1))).card) := by
  classical
  intro q hq h5 F hFmon hFdeg
  refine Conjectures.Goldbach.R20FqN3Aux.exists_of_depressed h5 ?_ F hFmon hFdeg
  by_cases h37 : 37 ≤ q
  · exact Conjectures.Goldbach.R20FqN3Aux.depressed_large h37
  · have hp : q.Prime := hq.out
    interval_cases q <;> first
      | exact Conjectures.Goldbach.R20FqN3Aux.depressed_q5
      | exact Conjectures.Goldbach.R20FqN3Aux.depressed_q7
      | exact Conjectures.Goldbach.R20FqN3Aux.depressed_q11
      | exact Conjectures.Goldbach.R20FqN3Aux.depressed_q13
      | exact Conjectures.Goldbach.R20FqN3Aux.depressed_q17
      | exact Conjectures.Goldbach.R20FqN3Aux.depressed_q19
      | exact Conjectures.Goldbach.R20FqN3Aux.depressed_q23
      | exact Conjectures.Goldbach.R20FqN3Aux.depressed_q29
      | exact Conjectures.Goldbach.R20FqN3Aux.depressed_q31
      | (exfalso; exact absurd hp (by decide))
