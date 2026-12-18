import Mathlib
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.Check

open Polynomial

namespace Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4

-- ============================================================
-- Part 1: Polynomial P, Q, unit-circle root alpha, IsAlgebraic
-- ============================================================

noncomputable def polyOfList (l : List ℤ) : Polynomial ℤ :=
  l.foldr (fun c acc => C c + X * acc) 0

noncomputable def P_int : Polynomial ℤ :=
  C 2 * X ^ 12 + C 2 * X ^ 11 + X ^ 10 - X ^ 9 - C 2 * X ^ 8 - X ^ 7 - X ^ 6 - X ^ 5 -
    C 2 * X ^ 4 - X ^ 3 + X ^ 2 + C 2 * X + C 2

noncomputable def Q_int : Polynomial ℤ :=
  C 2 * X ^ 6 + C 2 * X ^ 5 - C 11 * X ^ 4 - C 11 * X ^ 3 + C 12 * X ^ 2 + C 12 * X + C 1

private lemma P_int_eq_polyOfList : P_int = polyOfList P_coeffs := by
  simp only [P_int, P_coeffs, polyOfList, List.foldr, map_neg, map_one, map_ofNat]
  ring

private lemma aeval_P_eq_mul_Q (z : ℂ) (hz : z ≠ 0) :
    aeval z P_int = z ^ 6 * aeval (z + z⁻¹) Q_int := by
  simp only [P_int, Q_int, map_add, map_sub, map_mul, map_pow, map_one, aeval_X, map_ofNat]
  field_simp [hz]
  ring

private def Q_real (t : ℝ) : ℝ :=
  2 * t ^ 6 + 2 * t ^ 5 - 11 * t ^ 4 - 11 * t ^ 3 + 12 * t ^ 2 + 12 * t + 1

private lemma exists_t0 : ∃ t₀ : ℝ, t₀ ∈ Set.Icc (-1 / 2 : ℝ) 0 ∧ Q_real t₀ = 0 := by
  have hcont : Continuous Q_real := by
    unfold Q_real
    fun_prop
  have hle : (-1 / 2 : ℝ) ≤ 0 := by norm_num
  have h0 : (0 : ℝ) ∈ Set.Icc (Q_real (-1 / 2)) (Q_real 0) := by
    constructor <;> unfold Q_real <;> norm_num
  exact intermediate_value_Icc hle hcont.continuousOn h0

lemma exists_unit_root :
    ∃ α : ℂ, ∃ t₀ : ℝ, ‖α‖ = 1 ∧ α + starRingEnd ℂ α = (t₀ : ℂ) ∧
      aeval t₀ Q_int = 0 ∧ aeval α P_int = 0 := by
  rcases exists_t0 with ⟨t₀, ⟨ht_lo, ht_hi⟩, ht_zero⟩
  set u : ℝ := t₀ / 2 with hu_def
  have hu_sq : u ^ 2 ≤ 1 := by nlinarith
  set y : ℝ := Real.sqrt (1 - u ^ 2) with hy_def
  have hy_sq : y ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by linarith)
  set α : ℂ := ⟨u, y⟩
  have hnormSq : Complex.normSq α = 1 := by
    simp only [α, Complex.normSq_mk]
    linarith
  have hnorm : ‖α‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have : α.re ^ 2 + α.im ^ 2 = 1 := by
      simp only [α]
      linarith
    rw [this, Real.sqrt_one]
  have hα_ne : α ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    norm_num at hnorm
  have hmul_conj : α * starRingEnd ℂ α = 1 := by
    rw [Complex.mul_conj, hnormSq]
    norm_num
  have hinv : α⁻¹ = starRingEnd ℂ α :=
    inv_eq_of_mul_eq_one_right hmul_conj
  have hsum : α + starRingEnd ℂ α = (t₀ : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re, α, hu_def]
      ring
    · simp only [Complex.add_im, Complex.conj_im, Complex.ofReal_im, α]
      ring
  have hQ_real : aeval t₀ Q_int = 0 := by
    simp only [Q_int, map_add, map_sub, map_mul, map_pow, map_one, aeval_X, map_ofNat]
    simpa [Q_real] using ht_zero
  have hQ_C : aeval (t₀ : ℂ) Q_int = 0 := by
    have h1 : aeval (t₀ : ℂ) Q_int = ((aeval t₀ Q_int : ℝ) : ℂ) := by
      simp only [Q_int, map_add, map_sub, map_mul, map_pow, map_one, aeval_X, map_ofNat,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [h1, hQ_real, Complex.ofReal_zero]
  have hP_C : aeval α P_int = 0 := by
    rw [aeval_P_eq_mul_Q α hα_ne, hinv, hsum, hQ_C, mul_zero]
  exact ⟨α, t₀, hnorm, hsum, hQ_real, hP_C⟩

lemma isAlgebraic_of_aeval_P {α : ℂ} (hP : aeval α P_int = 0) : IsAlgebraic ℚ α := by
  refine ⟨P_int.map (algebraMap ℤ ℚ), ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun p => p.coeff 0) h0
    simp only [P_int, Polynomial.coeff_map, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow,
      coeff_X, coeff_C, coeff_zero] at hc
    norm_num at hc
  · rw [aeval_map_algebraMap]
    exact hP

-- ============================================================
-- Part 2: Irreducibility of Q mod 3 and non-integrality of alpha
-- ============================================================

private lemma Q_int_coeff0 : Q_int.coeff 0 = 1 := by
  simp only [Q_int, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

private lemma Q_int_natDegree : Q_int.natDegree = 6 := by
  have h6 : Q_int.coeff 6 = 2 := by
    simp only [Q_int, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hle : Q_int.natDegree ≤ 6 := by
    unfold Q_int
    compute_degree!
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by omega))

private lemma Q_int_leadingCoeff : Q_int.leadingCoeff = 2 := by
  rw [Polynomial.leadingCoeff, Q_int_natDegree]
  simp only [Q_int, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

private lemma Q_int_isPrimitive : Q_int.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  have h0 : r ∣ Q_int.coeff 0 := by
    rcases hr with ⟨g, hg⟩
    exact ⟨g.coeff 0, by simpa [coeff_C_mul] using congrArg (fun p => p.coeff 0) hg⟩
  rw [Q_int_coeff0] at h0
  exact isUnit_of_dvd_one h0

private noncomputable def Q_z3 : Polynomial (ZMod 3) :=
  Q_int.map (Int.castRingHom (ZMod 3))

private lemma Q_z3_eq :
    Q_z3 = C 2 * X ^ 6 + C 2 * X ^ 5 + X ^ 4 + X ^ 3 + C 1 := by
  ext i
  rw [Q_z3, Polynomial.coeff_map]
  match i with
  | 0 => simp [Q_int, coeff_X_pow, coeff_X, coeff_C]
  | 1 =>
    have h1 : Q_int.coeff 1 = 12 := by
      simp only [Q_int, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    have h2 : (C (2 : ZMod 3) * X ^ 6 + C 2 * X ^ 5 + X ^ 4 + X ^ 3 + C 1).coeff 1 = 0 := by
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; decide
    rw [h1, h2]; decide
  | 2 =>
    have h1 : Q_int.coeff 2 = 12 := by
      simp only [Q_int, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    have h2 : (C (2 : ZMod 3) * X ^ 6 + C 2 * X ^ 5 + X ^ 4 + X ^ 3 + C 1).coeff 2 = 0 := by
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; decide
    rw [h1, h2]; decide
  | 3 =>
    have h1 : Q_int.coeff 3 = -11 := by
      simp only [Q_int, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    have h2 : (C (2 : ZMod 3) * X ^ 6 + C 2 * X ^ 5 + X ^ 4 + X ^ 3 + C 1).coeff 3 = 1 := by
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; decide
    rw [h1, h2]; decide
  | 4 =>
    have h1 : Q_int.coeff 4 = -11 := by
      simp only [Q_int, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    have h2 : (C (2 : ZMod 3) * X ^ 6 + C 2 * X ^ 5 + X ^ 4 + X ^ 3 + C 1).coeff 4 = 1 := by
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; decide
    rw [h1, h2]; decide
  | 5 =>
    have h1 : Q_int.coeff 5 = 2 := by
      simp only [Q_int, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    have h2 : (C (2 : ZMod 3) * X ^ 6 + C 2 * X ^ 5 + X ^ 4 + X ^ 3 + C 1).coeff 5 = 2 := by
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; decide
    rw [h1, h2]; decide
  | 6 =>
    have h1 : Q_int.coeff 6 = 2 := by
      simp only [Q_int, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    have h2 : (C (2 : ZMod 3) * X ^ 6 + C 2 * X ^ 5 + X ^ 4 + X ^ 3 + C 1).coeff 6 = 2 := by
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; decide
    rw [h1, h2]; decide
  | k + 7 =>
    have h1 : Q_int.coeff (k + 7) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Q_int_natDegree]; omega)
    have h2 : (C (2 : ZMod 3) * X ^ 6 + C 2 * X ^ 5 + X ^ 4 + X ^ 3 + C 1).coeff (k + 7) = 0 := by
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
      simp [show k + 7 ≠ 6 by omega, show k + 7 ≠ 5 by omega, show k + 7 ≠ 4 by omega,
        show k + 7 ≠ 3 by omega]
    rw [h1, h2, map_zero]

private lemma Q_z3_natDegree : Q_z3.natDegree = 6 := by
  rw [Q_z3_eq]
  have h6 : (C (2 : ZMod 3) * X ^ 6 + C 2 * X ^ 5 + X ^ 4 + X ^ 3 + C 1).coeff 6 = 2 := by
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; decide
  have hle : (C (2 : ZMod 3) * X ^ 6 + C 2 * X ^ 5 + X ^ 4 + X ^ 3 + C 1).natDegree ≤ 6 := by
    compute_degree!
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [h6]; decide))

private def z3DivStep (r b : List (ZMod 3)) : List (ZMod 3) :=
  if r.length < b.length then r
  else
    let shift := r.length - b.length
    let top := r.getLastD 0
    (List.range (r.length - 1)).map fun i =>
      let rv := r.getD i 0
      if i ≥ shift then rv - top * b.getD (i - shift) 0 else rv

private def z3RemMonicGo (b : List (ZMod 3)) : ℕ → List (ZMod 3) → List (ZMod 3)
  | 0, r => r
  | k + 1, r => z3RemMonicGo b k (z3DivStep r b)

private def z3RemMonic (a b : List (ZMod 3)) : List (ZMod 3) :=
  z3RemMonicGo b a.length a

private def Q_z3_list : List (ZMod 3) := [1, 0, 0, 1, 1, 2, 2]

private def checkNoFactorDeg123 : Bool :=
  let el : List (ZMod 3) := [0, 1, 2]
  let d1 := el.all fun a => (z3RemMonic Q_z3_list [a, 1]).any (fun c => !decide (c = 0))
  let d2 := el.all fun a => el.all fun b =>
    (z3RemMonic Q_z3_list [a, b, 1]).any (fun c => !decide (c = 0))
  let d3 := el.all fun a => el.all fun b => el.all fun c =>
    (z3RemMonic Q_z3_list [a, b, c, 1]).any (fun x => !decide (x = 0))
  d1 && d2 && d3

private lemma checkNoFactorDeg123_true : checkNoFactorDeg123 = true := by decide

private noncomputable def z3Poly (l : List (ZMod 3)) : Polynomial (ZMod 3) :=
  l.foldr (fun c acc => C c + X * acc) 0

private lemma z3Poly_coeff (l : List (ZMod 3)) (i : ℕ) :
    (z3Poly l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [z3Poly]
  | cons a t ih =>
    cases i with
    | zero => simp [z3Poly]
    | succ k =>
      simp only [z3Poly, List.foldr_cons, coeff_add, coeff_C, coeff_X_mul, Nat.succ_ne_zero,
        ↓reduceIte, zero_add]
      simpa [z3Poly] using ih k

private lemma z3Poly_z3DivStep (r b : List (ZMod 3)) (hb : b.getLastD 0 = 1) (hbne : b ≠ []) :
    ∃ q : Polynomial (ZMod 3), z3Poly r = q * z3Poly b + z3Poly (z3DivStep r b) := by
  unfold z3DivStep
  split_ifs with hlt
  · exact ⟨0, by simp⟩
  · have hge : b.length ≤ r.length := Nat.not_lt.mp hlt
    have hbpos : 0 < b.length := List.length_pos_iff.mpr hbne
    have hrpos : 0 < r.length := Nat.lt_of_lt_of_le hbpos hge
    set shift := r.length - b.length
    set top := r.getLastD 0
    refine ⟨C top * X ^ shift, ?_⟩
    ext i
    rw [coeff_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    dsimp only
    simp only [z3Poly_coeff]
    have hcoeff_b : ∀ k, (z3Poly b).coeff k = b.getD k 0 := z3Poly_coeff b
    have hlast : ∀ (l : List (ZMod 3)), l ≠ [] → l.getD (l.length - 1) 0 = l.getLastD 0 := by
      intro l
      induction l with
      | nil => intro h; exact (h rfl).elim
      | cons x xs ih =>
        intro _
        cases xs with
        | nil => rfl
        | cons y ys =>
          have h1 : (x :: y :: ys).length - 1 = (y :: ys).length - 1 + 1 := by simp
          rw [h1]
          simpa [List.getD_cons_succ, List.getLastD_cons] using ih (by simp)
    by_cases hi : i < r.length - 1
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
        Option.map_some, Option.getD_some]
      by_cases hs : shift ≤ i
      · simp only [hs, ↓reduceIte]
        ring
      · simp only [hs, ↓reduceIte, mul_zero, zero_add]
    · simp only [List.getD_eq_getElem?_getD]
      have hge1 : r.length - 1 ≤ i := Nat.not_lt.mp hi
      have hlen : (List.range (r.length - 1)).length ≤ i := by simp [hge1]
      rw [List.getElem?_map, List.getElem?_eq_none hlen, Option.map_none, Option.getD_none, add_zero]
      by_cases heq : i = r.length - 1
      · subst heq
        have hs : shift ≤ r.length - 1 := by omega
        simp only [hs, ↓reduceIte]
        have hidx : r.length - 1 - shift = b.length - 1 := by omega
        rw [hidx]
        simp only [← List.getD_eq_getElem?_getD]
        rw [hlast b hbne, hb, hlast r (List.length_pos_iff.mp hrpos), mul_one]
      · have hgt : r.length ≤ i := by omega
        have hr0 : r[i]?.getD 0 = 0 := by rw [List.getElem?_eq_none hgt, Option.getD_none]
        rw [hr0]
        by_cases hs : shift ≤ i
        · simp only [hs, ↓reduceIte]
          have hb0 : b[i - shift]?.getD 0 = 0 := by
            rw [List.getElem?_eq_none (by omega), Option.getD_none]
          rw [hb0, mul_zero]
        · simp only [hs, ↓reduceIte, mul_zero]

private lemma z3Poly_z3RemMonic (a b : List (ZMod 3)) (hb : b.getLastD 0 = 1) (hbne : b ≠ []) :
    ∃ q : Polynomial (ZMod 3), z3Poly a = q * z3Poly b + z3Poly (z3RemMonic a b) := by
  unfold z3RemMonic
  suffices ∀ n r, ∃ q : Polynomial (ZMod 3),
      z3Poly r = q * z3Poly b + z3Poly (z3RemMonicGo b n r) from this a.length a
  intro n
  induction n with
  | zero => intro r; exact ⟨0, by simp [z3RemMonicGo]⟩
  | succ k ih =>
    intro r
    rcases z3Poly_z3DivStep r b hb hbne with ⟨q1, hq1⟩
    rcases ih (z3DivStep r b) with ⟨q2, hq2⟩
    refine ⟨q1 + q2, ?_⟩
    simp only [z3RemMonicGo]
    rw [hq1, hq2]
    ring

private lemma z3RemMonic_len (a b : List (ZMod 3)) (hbne : b ≠ []) :
    (z3RemMonic a b).length < b.length := by
  unfold z3RemMonic
  have hbpos : 0 < b.length := List.length_pos_iff.mpr hbne
  suffices ∀ n r, r.length ≤ n + b.length - 1 → (z3RemMonicGo b n r).length < b.length by
    exact this a.length a (by omega)
  intro n
  induction n with
  | zero => intro r hr; simp only [z3RemMonicGo]; omega
  | succ k ih =>
    intro r hr
    simp only [z3RemMonicGo]
    apply ih
    unfold z3DivStep
    split_ifs with hlt
    · omega
    · simp only [List.length_map, List.length_range]; omega

private lemma z3Poly_natDegree_lt_len (l : List (ZMod 3)) (hne : z3Poly l ≠ 0) :
    (z3Poly l).natDegree < l.length := by
  apply (Polynomial.natDegree_lt_iff_degree_lt hne).mpr
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [z3Poly_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none hm, Option.getD_none]

private lemma z3Poly_monic_dvd_absurd (b : List (ZMod 3)) (hb : b.getLastD 0 = 1) (hbne : b ≠ [])
    (hrem : (z3RemMonic Q_z3_list b).any (fun c => !decide (c = 0)) = true)
    (hdvd : z3Poly b ∣ Q_z3) : False := by
  have hQeq : z3Poly Q_z3_list = Q_z3 := by
    rw [Q_z3_eq]
    simp only [Q_z3_list, z3Poly, List.foldr, map_zero, map_one, zero_add, add_zero, mul_zero]
    ring
  rcases z3Poly_z3RemMonic Q_z3_list b hb hbne with ⟨q, hq⟩
  rw [hQeq] at hq
  have hdvd_rem : z3Poly b ∣ z3Poly (z3RemMonic Q_z3_list b) := by
    have : z3Poly (z3RemMonic Q_z3_list b) = Q_z3 - q * z3Poly b := by rw [hq]; ring
    rw [this]
    exact dvd_sub hdvd (dvd_mul_left _ _)
  have hrem_ne : z3Poly (z3RemMonic Q_z3_list b) ≠ 0 := by
    intro hz
    have hall : (z3RemMonic Q_z3_list b).any (fun c => !decide (c = 0)) = false := by
      rw [List.any_eq_false]
      intro x hx
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨i, hi, rfl⟩
      have hc := congrArg (fun p => p.coeff i) hz
      rw [z3Poly_coeff, coeff_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some] at hc
      simp [hc]
    rw [hall] at hrem
    exact Bool.false_ne_true hrem
  have hdeg_b : (z3Poly b).natDegree = b.length - 1 := by
    have hlast : ∀ (l : List (ZMod 3)), l ≠ [] → l.getD (l.length - 1) 0 = l.getLastD 0 := by
      intro l
      induction l with
      | nil => intro h; exact (h rfl).elim
      | cons x xs ih =>
        intro _
        cases xs with
        | nil => rfl
        | cons y ys =>
          have h1 : (x :: y :: ys).length - 1 = (y :: ys).length - 1 + 1 := by simp
          rw [h1]
          simpa [List.getD_cons_succ, List.getLastD_cons] using ih (by simp)
    have hcoeff : (z3Poly b).coeff (b.length - 1) = 1 := by rw [z3Poly_coeff, hlast b hbne, hb]
    have hne : z3Poly b ≠ 0 := by intro hz; rw [hz, coeff_zero] at hcoeff; exact zero_ne_one hcoeff
    have hlt := z3Poly_natDegree_lt_len b hne
    have hge := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
    omega
  have hdeg_rem_lt : (z3Poly (z3RemMonic Q_z3_list b)).natDegree < (z3Poly b).natDegree := by
    have h1 := z3Poly_natDegree_lt_len _ hrem_ne
    have h2 := z3RemMonic_len Q_z3_list b hbne
    omega
  have hle := Polynomial.natDegree_le_of_dvd hdvd_rem hrem_ne
  omega

private lemma Q_z3_no_monic_dvd_deg123 (g : Polynomial (ZMod 3)) (hmon : g.Monic)
    (hdeg1 : 1 ≤ g.natDegree) (hdeg3 : g.natDegree ≤ 3) (hdvd : g ∣ Q_z3) : False := by
  have hchk := checkNoFactorDeg123_true
  unfold checkNoFactorDeg123 at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨h1, h2⟩, h3⟩
  have hmem : ∀ x : ZMod 3, x ∈ ([0, 1, 2] : List (ZMod 3)) := by decide
  have hdeg_cases : g.natDegree = 1 ∨ g.natDegree = 2 ∨ g.natDegree = 3 := by omega
  rcases hdeg_cases with hd | hd | hd
  · have hg : g = z3Poly [g.coeff 0, 1] := by
      ext i; rw [z3Poly_coeff]
      match i with
      | 0 => rfl
      | 1 =>
        have hlc : g.coeff 1 = 1 := by
          have := hmon.leadingCoeff; rw [Polynomial.leadingCoeff, hd] at this; exact this
        simpa [List.getD] using hlc
      | k + 2 => rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; rfl
    rw [hg] at hdvd
    exact z3Poly_monic_dvd_absurd [g.coeff 0, 1] rfl (by simp) (h1 _ (hmem _)) hdvd
  · have hg : g = z3Poly [g.coeff 0, g.coeff 1, 1] := by
      ext i; rw [z3Poly_coeff]
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 =>
        have hlc : g.coeff 2 = 1 := by
          have := hmon.leadingCoeff; rw [Polynomial.leadingCoeff, hd] at this; exact this
        simpa [List.getD] using hlc
      | k + 3 => rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; rfl
    rw [hg] at hdvd
    exact z3Poly_monic_dvd_absurd [g.coeff 0, g.coeff 1, 1] rfl (by simp)
      (h2 _ (hmem _) _ (hmem _)) hdvd
  · have hg : g = z3Poly [g.coeff 0, g.coeff 1, g.coeff 2, 1] := by
      ext i; rw [z3Poly_coeff]
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 =>
        have hlc : g.coeff 3 = 1 := by
          have := hmon.leadingCoeff; rw [Polynomial.leadingCoeff, hd] at this; exact this
        simpa [List.getD] using hlc
      | k + 4 => rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; rfl
    rw [hg] at hdvd
    exact z3Poly_monic_dvd_absurd [g.coeff 0, g.coeff 1, g.coeff 2, 1] rfl (by simp)
      (h3 _ (hmem _) _ (hmem _) _ (hmem _)) hdvd

private lemma Q_z3_irreducible : Irreducible Q_z3 := by
  have hQ_ne : Q_z3 ≠ 0 := by
    intro h; have := Q_z3_natDegree; rw [h, natDegree_zero] at this; omega
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Q_z3_natDegree] at this; omega
  · intro a b hab
    have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; exact hQ_ne hab
    have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact hQ_ne hab
    have hdeg_sum : a.natDegree + b.natDegree = 6 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, Q_z3_natDegree]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      have hc0 : a.coeff 0 ≠ 0 := by
        intro h; apply ha0; rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h, map_zero]
      exact (isUnit_C).mpr (isUnit_iff_ne_zero.mpr hc0)
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        have hc0 : b.coeff 0 ≠ 0 := by
          intro h; apply hb0; rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h, map_zero]
        exact (isUnit_C).mpr (isUnit_iff_ne_zero.mpr hc0)
      · exfalso
        have hmin : a.natDegree ≤ 3 ∨ b.natDegree ≤ 3 := by omega
        rcases hmin with hle | hle
        · set g := C a.leadingCoeff⁻¹ * a
          have hlc : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
          have hmon : g.Monic := by
            rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
              inv_mul_cancel₀ hlc]
          have hgd : g.natDegree = a.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero hlc)
          have hdvd : g ∣ Q_z3 := by
            refine ⟨C a.leadingCoeff * b, ?_⟩
            rw [hab]; simp only [g]
            have hinv : C a.leadingCoeff⁻¹ * C a.leadingCoeff = (1 : Polynomial (ZMod 3)) := by
              rw [← C_mul, inv_mul_cancel₀ hlc, map_one]
            calc a * b = 1 * (a * b) := (one_mul _).symm
              _ = (C a.leadingCoeff⁻¹ * C a.leadingCoeff) * (a * b) := by rw [hinv]
              _ = C a.leadingCoeff⁻¹ * a * (C a.leadingCoeff * b) := by ring
          exact Q_z3_no_monic_dvd_deg123 g hmon (by omega) (by omega) hdvd
        · set g := C b.leadingCoeff⁻¹ * b
          have hlc : b.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb0
          have hmon : g.Monic := by
            rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
              inv_mul_cancel₀ hlc]
          have hgd : g.natDegree = b.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero hlc)
          have hdvd : g ∣ Q_z3 := by
            refine ⟨C b.leadingCoeff * a, ?_⟩
            rw [hab]; simp only [g]
            have hinv : C b.leadingCoeff⁻¹ * C b.leadingCoeff = (1 : Polynomial (ZMod 3)) := by
              rw [← C_mul, inv_mul_cancel₀ hlc, map_one]
            calc a * b = 1 * (a * b) := (one_mul _).symm
              _ = (C b.leadingCoeff⁻¹ * C b.leadingCoeff) * (a * b) := by rw [hinv]
              _ = C b.leadingCoeff⁻¹ * b * (C b.leadingCoeff * a) := by ring
          exact Q_z3_no_monic_dvd_deg123 g hmon (by omega) (by omega) hdvd

private lemma Q_int_irreducible : Irreducible Q_int := by
  have hQ_ne : Q_int ≠ 0 := by
    intro h; have := Q_int_natDegree; rw [h, natDegree_zero] at this; omega
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Q_int_natDegree] at this; omega
  · intro a b hab
    have hmap : Q_z3 = a.map (Int.castRingHom (ZMod 3)) * b.map (Int.castRingHom (ZMod 3)) := by
      rw [Q_z3, hab, Polynomial.map_mul]
    have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; exact hQ_ne hab
    have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact hQ_ne hab
    have hdeg_ab : a.natDegree + b.natDegree = 6 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, Q_int_natDegree]
    have hma_le : (a.map (Int.castRingHom (ZMod 3))).natDegree ≤ a.natDegree :=
      Polynomial.natDegree_map_le
    have hmb_le : (b.map (Int.castRingHom (ZMod 3))).natDegree ≤ b.natDegree :=
      Polynomial.natDegree_map_le
    have hma0 : a.map (Int.castRingHom (ZMod 3)) ≠ 0 := by
      intro h; rw [h, zero_mul] at hmap
      have := Q_z3_natDegree; rw [hmap, natDegree_zero] at this; omega
    have hmb0 : b.map (Int.castRingHom (ZMod 3)) ≠ 0 := by
      intro h; rw [h, mul_zero] at hmap
      have := Q_z3_natDegree; rw [hmap, natDegree_zero] at this; omega
    have hdeg_m : (a.map (Int.castRingHom (ZMod 3))).natDegree +
        (b.map (Int.castRingHom (ZMod 3))).natDegree = 6 := by
      rw [← Polynomial.natDegree_mul hma0 hmb0, ← hmap, Q_z3_natDegree]
    have hma_eq : (a.map (Int.castRingHom (ZMod 3))).natDegree = a.natDegree := by omega
    have hmb_eq : (b.map (Int.castRingHom (ZMod 3))).natDegree = b.natDegree := by omega
    rcases Q_z3_irreducible.isUnit_or_isUnit hmap with hua | hub
    · left
      have ha_deg : a.natDegree = 0 := by
        rw [← hma_eq]; exact Polynomial.natDegree_eq_zero_of_isUnit hua
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg] at hab ⊢
      have hprim := Q_int_isPrimitive
      rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd] at hprim
      exact isUnit_C.mpr (hprim (a.coeff 0) ⟨b, hab⟩)
    · right
      have hb_deg : b.natDegree = 0 := by
        rw [← hmb_eq]; exact Polynomial.natDegree_eq_zero_of_isUnit hub
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg] at hab ⊢
      have hprim := Q_int_isPrimitive
      rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd] at hprim
      exact isUnit_C.mpr (hprim (b.coeff 0) ⟨a, by rw [mul_comm]; exact hab⟩)

lemma not_isIntegral_root {α : ℂ} {t₀ : ℝ}
    (hsum : α + starRingEnd ℂ α = (t₀ : ℂ)) (hQ : aeval t₀ Q_int = 0) :
    ¬ IsIntegral ℤ α := by
  intro hInt
  have hInt_conj : IsIntegral ℤ (starRingEnd ℂ α) := by
    rcases hInt with ⟨p, hp_mon, hp_eval⟩
    refine ⟨p, hp_mon, ?_⟩
    rw [← Polynomial.aeval_def] at hp_eval ⊢
    have hstar : ∀ q : Polynomial ℤ, starRingEnd ℂ (aeval α q) = aeval (starRingEnd ℂ α) q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q1 q2 h1 h2 => simp [h1, h2]
      | monomial n a => simp
    rw [← hstar p, hp_eval, map_zero]
  have hInt_t0_C : IsIntegral ℤ (t₀ : ℂ) := by
    rw [← hsum]
    exact hInt.add hInt_conj
  rcases hInt_t0_C with ⟨f, hf_mon, hf_eval⟩
  rw [← Polynomial.aeval_def] at hf_eval
  have hf_real : aeval t₀ f = 0 := by
    apply Complex.ofReal_injective
    have hcomp : ∀ q : Polynomial ℤ, ((aeval t₀ q : ℝ) : ℂ) = aeval (t₀ : ℂ) q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q1 q2 h1 h2 => simp [h1, h2]
      | monomial n a => simp
    rw [hcomp f, hf_eval, Complex.ofReal_zero]
  have hQq_irr : Irreducible (Q_int.map (algebraMap ℤ ℚ)) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map Q_int_isPrimitive).mp
      Q_int_irreducible
  have ht0_int_Q : IsIntegral ℚ t₀ := by
    refine ⟨f.map (algebraMap ℤ ℚ), hf_mon.map _, ?_⟩
    rw [← Polynomial.aeval_def, aeval_map_algebraMap]
    exact hf_real
  have hmin_dvd_Q : minpoly ℚ t₀ ∣ Q_int.map (algebraMap ℤ ℚ) := by
    apply minpoly.dvd; rw [aeval_map_algebraMap]; exact hQ
  have hmin_dvd_f : minpoly ℚ t₀ ∣ f.map (algebraMap ℤ ℚ) := by
    apply minpoly.dvd; rw [aeval_map_algebraMap]; exact hf_real
  have hmin_nu : ¬ IsUnit (minpoly ℚ t₀) := by
    intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hpos := minpoly.natDegree_pos ht0_int_Q
    omega
  have hQ_dvd_f_Q : Q_int.map (algebraMap ℤ ℚ) ∣ f.map (algebraMap ℤ ℚ) := by
    rcases hmin_dvd_Q with ⟨u, hu⟩
    rcases hQq_irr.isUnit_or_isUnit hu with hmu | huu
    · exact (hmin_nu hmu).elim
    · rcases huu with ⟨v, hv⟩
      have hmin_eq : Q_int.map (algebraMap ℤ ℚ) * (v⁻¹ : (Polynomial ℚ)ˣ) = minpoly ℚ t₀ := by
        rw [hu, ← hv, mul_assoc, Units.mul_inv, mul_one]
      rw [← hmin_eq] at hmin_dvd_f
      exact dvd_trans (dvd_mul_right _ _) hmin_dvd_f
  have hQ_dvd_f : Q_int ∣ f :=
    (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map ℚ Q_int_isPrimitive).mpr hQ_dvd_f_Q
  rcases hQ_dvd_f with ⟨g, hg⟩
  have hlc : Q_int.leadingCoeff * g.leadingCoeff = f.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_mul, ← hg]
  rw [Q_int_leadingCoeff, hf_mon.leadingCoeff] at hlc
  omega

-- ============================================================
-- Part 3: Parallelogram Monodromy Lift
-- ============================================================

def letterVal (a : Fin 6) : ℤ := 6 * (a.val : ℤ) - 15

def dotListAux : List ℤ → (ℕ → ℤ) → ℕ → ℤ
  | [], _, _ => 0
  | c :: cs, f, i => c * f i + dotListAux cs f (i + 1)

def dotList (q : List ℤ) (f : ℕ → ℤ) : ℤ := dotListAux q f 0

private lemma polyOfList_addList (a b : List ℤ) :
    polyOfList (addList a b) = polyOfList a + polyOfList b := by
  induction a generalizing b with
  | nil => simp [addList, polyOfList]
  | cons x xs ih =>
    cases b with
    | nil => simp [addList, polyOfList]
    | cons y ys =>
      simp only [addList, polyOfList, List.foldr_cons, map_add]
      change C x + C y + X * polyOfList (addList xs ys) =
        C x + X * polyOfList xs + (C y + X * polyOfList ys)
      rw [ih ys]; ring

private lemma polyOfList_map_mul (c : ℤ) (p : List ℤ) :
    polyOfList (p.map (fun x => c * x)) = C c * polyOfList p := by
  induction p with
  | nil => simp [polyOfList]
  | cons x xs ih =>
    simp only [List.map_cons, polyOfList, List.foldr_cons, map_mul]
    change C c * C x + X * polyOfList (xs.map (fun x => c * x)) =
      C c * (C x + X * polyOfList xs)
    rw [ih]; ring

private lemma polyOfList_convList (a b : List ℤ) :
    polyOfList (convList a b) = polyOfList a * polyOfList b := by
  induction a with
  | nil => simp [convList, polyOfList]
  | cons c cs ih =>
    simp only [convList, polyOfList_addList, polyOfList_map_mul]
    change C c * polyOfList b + (C 0 + X * polyOfList (convList cs b)) =
      (C c + X * polyOfList cs) * polyOfList b
    rw [ih, map_zero, zero_add]; ring

private def walkPosGen {A : Type*} [AddCommGroup A] (step : A → ℕ → ℤ) (e : ℕ → A)
    (v : A) (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => walkPosGen step e v n k + step (v + (k : ℤ) • e n) n

private def walk1Gen {A : Type*} [AddCommGroup A] (step : A → ℕ → ℤ) (e : ℕ → A)
    (v : A) (n : ℕ) : ℤ → ℤ
  | Int.ofNat k => walkPosGen step e v n k
  | Int.negSucc k => -walkPosGen step e (v - ((k + 1 : ℕ) : ℤ) • e n) n (k + 1)

private noncomputable def truncP (N : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range N, C (p.coeff k) * X ^ k

private noncomputable def FauxGen {A : Type*} [AddCommGroup A] (step : A → ℕ → ℤ) (e : ℕ → A)
    (ev : Polynomial ℤ → A) : ℕ → Polynomial ℤ → ℤ
  | 0, _ => 0
  | N + 1, p => FauxGen step e ev N p + walk1Gen step e (ev (truncP N p)) N (p.coeff N)

def ValidSeq (seq : ℕ → Fin 6) : Prop :=
  ∀ (k : ℕ) (q : List ℤ),
    |dotList q (fun i => letterVal (seq (k + i)))| ≤ l1List (convList q P_coeffs)

lemma validSeq_shift {seq : ℕ → Fin 6} (h : ValidSeq seq) (d : ℕ) :
    ValidSeq (fun k => seq (k + d)) := by
  intro k q
  have h1 := h (k + d) q
  have h2 : (fun i => letterVal (seq (k + i + d))) = (fun i => letterVal (seq (k + d + i))) := by
    funext i; congr 2; omega
  simpa [h2] using h1

lemma monodromy_seq {α : ℂ} (hP : aeval α P_int = 0)
    (c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 3)
    (hc : ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ),
      (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y) :
    ∃ seq : ℕ → Fin 6, ValidSeq seq := by
  classical
  let A := Algebra.adjoin ℤ ({α} : Set ℂ)
  let αA : A := ⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩
  let ev : Polynomial ℤ →ₐ[ℤ] A := Polynomial.aeval αA
  let e : ℕ → A := fun n => αA ^ n
  have hev_val : ∀ p : Polynomial ℤ, ((ev p : A) : ℂ) = aeval α p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [ev, hp, hq]
    | monomial n a => simp [ev, αA]
  have hev_P : ev P_int = 0 := by
    apply Subtype.ext; rw [hev_val, hP, ZeroMemClass.coe_zero]
  have hstep_ne : ∀ (v : A) (n : ℕ), c (v + e n) ≠ c v := by
    intro v n; symm; apply hc v (v + e n); refine ⟨n, Or.inl ?_⟩; simp [e, αA]
  let step (v : A) (n : ℕ) : ℤ :=
    if (c (v + e n)).val = ((c v).val + 1) % 3 then 1 else -1
  have hstep_cases : ∀ v n, step v n = 1 ∨ step v n = -1 := by
    intro v n; unfold step; split_ifs <;> simp
  have hstep_mod3 : ∀ v n, ((c (v + e n)).val : ℤ) - (c v).val ≡ step v n [ZMOD 3] := by
    intro v n
    have hne : (c (v + e n)).val ≠ (c v).val := fun h => hstep_ne v n (Fin.ext h)
    have h1 := (c v).isLt
    have h2 := (c (v + e n)).isLt
    unfold step; rw [Int.ModEq]; split_ifs with h <;> omega
  have hpara : ∀ (v : A) (i j : ℕ),
      step v i + step (v + e i) j = step v j + step (v + e j) i := by
    intro v i j
    have hm1 := hstep_mod3 v i
    have hm2 := hstep_mod3 (v + e i) j
    have hm3 := hstep_mod3 v j
    have hm4 := hstep_mod3 (v + e j) i
    have hcomm : v + e i + e j = v + e j + e i := by abel
    have hmL := hm1.add hm2
    have hmR := hm3.add hm4
    rw [hcomm] at hmL
    have hmod : step v i + step (v + e i) j ≡ step v j + step (v + e j) i [ZMOD 3] := by
      have : ((c (v + e i)).val : ℤ) - (c v).val +
          ((c (v + e j + e i)).val - (c (v + e i)).val) =
          ((c (v + e j)).val : ℤ) - (c v).val +
          ((c (v + e j + e i)).val - (c (v + e j)).val) := by ring
      rw [this] at hmL; exact hmL.symm.trans hmR
    rw [Int.ModEq] at hmod
    rcases hstep_cases v i with h1 | h1 <;>
    rcases hstep_cases (v + e i) j with h2 | h2 <;>
    rcases hstep_cases v j with h3 | h3 <;>
    rcases hstep_cases (v + e j) i with h4 | h4 <;>
    omega
  have hwalkPos_add : ∀ (v : A) (n a b : ℕ),
      walkPosGen step e v n (a + b) =
        walkPosGen step e v n a + walkPosGen step e (v + (a : ℤ) • e n) n b := by
    intro v n a b
    induction b with
    | zero => simp [walkPosGen]
    | succ k ih =>
      rw [← Nat.add_assoc]; simp only [walkPosGen]; rw [ih, add_assoc]
      congr 2; rw [add_assoc, ← add_zsmul, Nat.cast_add]
  have hwalk1_succ : ∀ (v : A) (n : ℕ) (a : ℤ),
      walk1Gen step e v n (a + 1) = walk1Gen step e v n a + step (v + a • e n) n := by
    intro v n a
    cases a with
    | ofNat k => rfl
    | negSucc k =>
      cases k with
      | zero =>
        change walkPosGen step e v n 0 =
          -walkPosGen step e (v - (1 : ℤ) • e n) n 1 + step (v + (-1 : ℤ) • e n) n
        simp only [walkPosGen, zero_add]
        have h1 : v - (1 : ℤ) • e n = v + (-1 : ℤ) • e n := by abel
        rw [h1]; ring
      | succ m =>
        change -walkPosGen step e (v - ((m + 1 : ℕ) : ℤ) • e n) n (m + 1) =
          -walkPosGen step e (v - ((m + 2 : ℕ) : ℤ) • e n) n (m + 2) +
            step (v + Int.negSucc (m + 1) • e n) n
        have hsplit := hwalkPos_add (v - ((m + 2 : ℕ) : ℤ) • e n) n 1 (m + 1)
        rw [show 1 + (m + 1) = m + 2 by omega] at hsplit
        rw [hsplit]
        have hshift : v - ((m + 2 : ℕ) : ℤ) • e n + (1 : ℤ) • e n =
            v - ((m + 1 : ℕ) : ℤ) • e n := by
          have hc : -((m + 2 : ℕ) : ℤ) + 1 = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← add_zsmul, hc, neg_smul, ← sub_eq_add_neg]
        have hbase : v - ((m + 2 : ℕ) : ℤ) • e n = v + Int.negSucc (m + 1) • e n := by
          have hc : -((m + 2 : ℕ) : ℤ) = Int.negSucc (m + 1) := by
            rw [Int.negSucc_eq]; push_cast; ring
          rw [sub_eq_add_neg, ← neg_smul, hc]
        simp only [Nat.cast_one] at hsplit ⊢
        rw [hshift]; simp only [walkPosGen, zero_add, hbase]
        ring
  have hwalk1_pred : ∀ (v : A) (n : ℕ) (a : ℤ),
      walk1Gen step e v n (a - 1) = walk1Gen step e v n a - step (v + (a - 1) • e n) n := by
    intro v n a
    have h := hwalk1_succ v n (a - 1); rw [sub_add_cancel] at h; linarith
  have hwalk1_comm : ∀ (v : A) (n m : ℕ) (a : ℤ),
      walk1Gen step e v n a + step (v + a • e n) m = step v m + walk1Gen step e (v + e m) n a := by
    intro v n m a
    induction a using Int.induction_on with
    | zero => simp [walk1Gen, walkPosGen]
    | succ k ih =>
      rw [hwalk1_succ, hwalk1_succ]
      have h1 : v + ((k : ℤ) + 1) • e n = v + (k : ℤ) • e n + e n := by
        rw [add_zsmul, one_zsmul, add_assoc]
      have h2 : v + e m + (k : ℤ) • e n = v + (k : ℤ) • e n + e m := by abel
      rw [h1, h2]
      have hp := hpara (v + (k : ℤ) • e n) n m
      linarith
    | pred k ih =>
      rw [hwalk1_pred, hwalk1_pred]
      have h1 : v + (-((k : ℤ)) - 1) • e n + e n = v + (-(k : ℤ)) • e n := by
        rw [add_assoc, show (-((k : ℤ)) - 1) • e n + e n = (-((k : ℤ)) - 1) • e n + (1 : ℤ) • e n by simp,
          ← add_zsmul]; congr 2; ring
      have h2 : v + e m + (-((k : ℤ)) - 1) • e n = v + (-((k : ℤ)) - 1) • e n + e m := by abel
      rw [h2]
      have hp := hpara (v + (-((k : ℤ)) - 1) • e n) n m
      rw [h1] at hp
      linarith
  have hsum_coeff : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℤ) (k : ℕ),
      (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
    intro s f k
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]
  have htrunc_eq : ∀ N p, p.natDegree < N → truncP N p = p := by
    intro N p hp
    ext k
    simp only [truncP, hsum_coeff, coeff_C_mul_X_pow]
    by_cases hk : k < N
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact (h (Finset.mem_range.mpr hk)).elim
    · rw [Finset.sum_eq_zero]
      · symm; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · intro b hb; rw [Finset.mem_range] at hb; simp [show k ≠ b by omega]
  have hFaux_stable : ∀ N M p, p.natDegree < N → N ≤ M →
      FauxGen step e (fun q => ev q) N p = FauxGen step e (fun q => ev q) M p := by
    intro N M p hN hle
    induction hle with
    | refl => rfl
    | @step m hNm ih =>
      rw [ih]; simp only [FauxGen]
      have hc0 : p.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_lt_of_le hN hNm)
      rw [hc0]; simp [walk1Gen, walkPosGen]
  let F (p : Polynomial ℤ) : ℤ := FauxGen step e (fun q => ev q) (p.natDegree + 1) p
  have hF_eq : ∀ N p, p.natDegree < N → F p = FauxGen step e (fun q => ev q) N p := fun N p hN =>
    hFaux_stable (p.natDegree + 1) N p (Nat.lt_succ_self _) hN
  have htrunc_congr : ∀ N p q, (∀ j < N, p.coeff j = q.coeff j) → truncP N p = truncP N q := by
    intro N p q h
    apply Finset.sum_congr rfl
    intro j hj; rw [h j (Finset.mem_range.mp hj)]
  have hFaux_congr : ∀ N p q, (∀ j < N, p.coeff j = q.coeff j) →
      FauxGen step e (fun r => ev r) N p = FauxGen step e (fun r => ev r) N q := by
    intro N
    induction N with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro p q h; simp only [FauxGen]
      rw [ih p q (fun j hj => h j (Nat.lt_succ_of_lt hj)),
        htrunc_congr k p q (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]
  have hFaux_add_X : ∀ N p m, m < N →
      FauxGen step e (fun q => ev q) N (p + X ^ m) =
        FauxGen step e (fun q => ev q) N p + step (ev (truncP N p)) m := by
    intro N p m hm
    induction N with
    | zero => omega
    | succ k ih =>
      simp only [FauxGen]
      have htrunc_succ : ev (truncP (k + 1) p) = ev (truncP k p) + (p.coeff k) • e k := by
        simp [truncP, Finset.sum_range_succ, ev, e, Algebra.smul_def]
      by_cases hmk : m = k
      · subst hmk
        have hcongr : ∀ j < m, (p + X ^ m).coeff j = p.coeff j := by
          intro j hj; simp [coeff_X_pow, show j ≠ m by omega]
        rw [hFaux_congr m _ _ hcongr, htrunc_congr m _ _ hcongr]
        have hcm : (p + X ^ m).coeff m = p.coeff m + 1 := by simp [coeff_X_pow]
        rw [hcm, hwalk1_succ, htrunc_succ]; ring
      · have hlt : m < k := by omega
        have htr_add : truncP k (p + X ^ m) = truncP k p + X ^ m := by
          ext j
          simp only [truncP, coeff_add, hsum_coeff, coeff_C_mul_X_pow, coeff_X_pow]
          by_cases hj : j < k
          · rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
            · simp
            · intro b _ hb; simp [hb.symm]
            · intro h; exact (h (Finset.mem_range.mpr hj)).elim
            · intro b _ hb; simp [hb.symm]
            · intro h; exact (h (Finset.mem_range.mpr hj)).elim
          · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
            · simp [show j ≠ m by omega]
            · intro b hb; rw [Finset.mem_range] at hb; simp [show j ≠ b by omega]
            · intro b hb; rw [Finset.mem_range] at hb; simp [show j ≠ b by omega]
        have hck : (p + X ^ m).coeff k = p.coeff k := by
          simp [coeff_X_pow, show k ≠ m by omega]
        rw [ih hlt, htr_add, map_add, hck, htrunc_succ]
        have hevXm : ev (X ^ m) = e m := by simp [ev, e]
        rw [hevXm]
        have hcomm := hwalk1_comm (ev (truncP k p)) k m (p.coeff k)
        linarith
  have hF_add_X : ∀ p m, F (p + X ^ m) = F p + step (ev p) m := by
    intro p m
    set N := max p.natDegree (max (p + X ^ m).natDegree m) + 1
    rw [hF_eq N (p + X ^ m) (by omega), hF_eq N p (by omega),
      hFaux_add_X N p m (by omega), htrunc_eq N p (by omega)]
  have hF_sub_X : ∀ p m, F (p - X ^ m) = F p - step (ev (p - X ^ m)) m := by
    intro p m; have h := hF_add_X (p - X ^ m) m; rw [sub_add_cancel] at h; linarith
  have hF_zero : F 0 = 0 := by
    simp only [F, natDegree_zero, FauxGen, coeff_zero, walk1Gen, walkPosGen, add_zero]
  have hF_add_cX_bound : ∀ p m (a : ℤ), |F (p + C a * X ^ m) - F p| ≤ |a| := by
    intro p m a
    induction a using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have h1 : p + C ((k : ℤ) + 1) * X ^ m = (p + C (k : ℤ) * X ^ m) + X ^ m := by
        rw [map_add, map_one]; ring
      rw [h1, hF_add_X]
      have hle := abs_le.mp ih
      have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
      have habsk : |(k : ℤ)| = k := abs_of_nonneg hk0
      have habsk1 : |(k : ℤ) + 1| = (k : ℤ) + 1 := abs_of_nonneg (by omega)
      rw [habsk] at hle
      rw [abs_le, habsk1]
      rcases hstep_cases (ev (p + C (k : ℤ) * X ^ m)) m with hs | hs <;> rw [hs] <;> omega
    | pred k ih =>
      have h1 : p + C (-(k : ℤ) - 1) * X ^ m = (p + C (-(k : ℤ)) * X ^ m) - X ^ m := by
        rw [map_sub, map_one]; ring
      rw [h1, hF_sub_X]
      have hle := abs_le.mp ih
      have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
      have habsk : |-(k : ℤ)| = k := by rw [abs_neg, abs_of_nonneg hk0]
      have habsk1 : |-(k : ℤ) - 1| = (k : ℤ) + 1 := by
        rw [show -(k : ℤ) - 1 = -((k : ℤ) + 1) by ring, abs_neg, abs_of_nonneg (by omega)]
      rw [habsk] at hle
      rw [abs_le, habsk1]
      rcases hstep_cases (ev (p + C (-(k : ℤ)) * X ^ m - X ^ m)) m with hs | hs <;> rw [hs] <;> omega
  have hF_add_cX_mod : ∀ p m (a : ℤ),
      (F (p + C a * X ^ m) - F p ≡ ((c (ev (p + C a * X ^ m))).val : ℤ) - (c (ev p)).val [ZMOD 3]) ∧
      (F (p + C a * X ^ m) - F p ≡ a [ZMOD 2]) := by
    intro p m a
    induction a using Int.induction_on with
    | zero => simp [Int.ModEq]
    | succ k ih =>
      have h1 : p + C ((k : ℤ) + 1) * X ^ m = (p + C (k : ℤ) * X ^ m) + X ^ m := by
        rw [map_add, map_one]; ring
      rw [h1, hF_add_X]
      have hm3 := hstep_mod3 (ev (p + C (k : ℤ) * X ^ m)) m
      have hev1 : ev (p + C (k : ℤ) * X ^ m + X ^ m) = ev (p + C (k : ℤ) * X ^ m) + e m := by
        simp [ev, e]
      rw [hev1]
      constructor
      · have hsum := ih.1.add hm3.symm
        have hL : F (p + C (k : ℤ) * X ^ m) - F p + step (ev (p + C (k : ℤ) * X ^ m)) m =
            F (p + C (k : ℤ) * X ^ m) + step (ev (p + C (k : ℤ) * X ^ m)) m - F p := by ring
        have hR : ((c (ev (p + C (k : ℤ) * X ^ m))).val : ℤ) - (c (ev p)).val +
            ((c (ev (p + C (k : ℤ) * X ^ m) + e m)).val - (c (ev (p + C (k : ℤ) * X ^ m))).val) =
            ((c (ev (p + C (k : ℤ) * X ^ m) + e m)).val : ℤ) - (c (ev p)).val := by ring
        rw [hL, hR] at hsum; exact hsum
      · rcases hstep_cases (ev (p + C (k : ℤ) * X ^ m)) m with hs | hs <;>
          (have h2 := ih.2; rw [Int.ModEq] at h2 ⊢; rw [hs]; omega)
    | pred k ih =>
      have h1 : p + C (-(k : ℤ) - 1) * X ^ m = (p + C (-(k : ℤ)) * X ^ m) - X ^ m := by
        rw [map_sub, map_one]; ring
      rw [h1, hF_sub_X]
      have hm3 := hstep_mod3 (ev (p + C (-(k : ℤ)) * X ^ m - X ^ m)) m
      have hev1 : ev (p + C (-(k : ℤ)) * X ^ m - X ^ m) + e m = ev (p + C (-(k : ℤ)) * X ^ m) := by
        simp [ev, e]
      rw [hev1] at hm3
      constructor
      · have hsub := ih.1.sub hm3.symm
        have hL : F (p + C (-(k : ℤ)) * X ^ m) - F p - step (ev (p + C (-(k : ℤ)) * X ^ m - X ^ m)) m =
            F (p + C (-(k : ℤ)) * X ^ m) - step (ev (p + C (-(k : ℤ)) * X ^ m - X ^ m)) m - F p := by ring
        have hR : ((c (ev (p + C (-(k : ℤ)) * X ^ m))).val : ℤ) - (c (ev p)).val -
            (((c (ev (p + C (-(k : ℤ)) * X ^ m))).val : ℤ) - (c (ev (p + C (-(k : ℤ)) * X ^ m - X ^ m))).val) =
            ((c (ev (p + C (-(k : ℤ)) * X ^ m - X ^ m))).val : ℤ) - (c (ev p)).val := by ring
        rw [hL, hR] at hsub; exact hsub
      · rcases hstep_cases (ev (p + C (-(k : ℤ)) * X ^ m - X ^ m)) m with hs | hs <;>
          (have h2 := ih.2; rw [Int.ModEq] at h2 ⊢; rw [hs]; omega)
  have hF_ker_shift : ∀ r, ev r = 0 → ∀ p, F (p + r) - F p = F r := by
    intro r hr p
    have hstep_cX : ∀ q m (a : ℤ), F (q + C a * X ^ m + r) - F (q + C a * X ^ m) = F (q + r) - F q := by
      intro q m a
      induction a using Int.induction_on with
      | zero => simp
      | succ k ih =>
        have h1 : q + C ((k : ℤ) + 1) * X ^ m = (q + C (k : ℤ) * X ^ m) + X ^ m := by
          rw [map_add, map_one]; ring
        have h2 : q + C ((k : ℤ) + 1) * X ^ m + r = (q + C (k : ℤ) * X ^ m + r) + X ^ m := by
          rw [h1]; ring
        rw [h2, h1, hF_add_X, hF_add_X]
        have hev : ev (q + C (k : ℤ) * X ^ m + r) = ev (q + C (k : ℤ) * X ^ m) := by
          rw [map_add, hr, add_zero]
        rw [hev]; linarith
      | pred k ih =>
        have h1 : q + C (-(k : ℤ) - 1) * X ^ m = (q + C (-(k : ℤ)) * X ^ m) - X ^ m := by
          rw [map_sub, map_one]; ring
        have h2 : q + C (-(k : ℤ) - 1) * X ^ m + r = (q + C (-(k : ℤ)) * X ^ m + r) - X ^ m := by
          rw [h1]; ring
        rw [h2, h1, hF_sub_X, hF_sub_X]
        have hev : ev (q + C (-(k : ℤ)) * X ^ m + r - X ^ m) = ev (q + C (-(k : ℤ)) * X ^ m - X ^ m) := by
          simp only [map_sub, map_add, hr, add_zero]
        rw [hev]; linarith
    set N := p.natDegree + 1
    rw [← htrunc_eq N p (Nat.lt_succ_self _)]
    clear_value N
    induction N with
    | zero => simp [truncP, hF_zero]
    | succ k ih =>
      have htr : truncP (k + 1) p = truncP k p + C (p.coeff k) * X ^ k := by
        simp [truncP, Finset.sum_range_succ]
      rw [htr, hstep_cX, ih]
  have hF_ker_add : ∀ r₁ r₂, ev r₁ = 0 → ev r₂ = 0 → F (r₁ + r₂) = F r₁ + F r₂ := by
    intro r₁ r₂ _ hr₂; have h := hF_ker_shift r₂ hr₂ r₁; linarith
  have hF_ker_smul : ∀ (a : ℤ) r, ev r = 0 → F (C a * r) = a * F r := by
    intro a r hr
    induction a using Int.induction_on with
    | zero => simp [hF_zero]
    | succ k ih =>
      have h1 : C ((k : ℤ) + 1) * r = C (k : ℤ) * r + r := by rw [map_add, map_one]; ring
      rw [h1, hF_ker_add _ _ (by rw [map_mul, hr, mul_zero]) hr, ih]; ring
    | pred k ih =>
      have h1 : C (-(k : ℤ) - 1) * r + r = C (-(k : ℤ)) * r := by rw [map_sub, map_one]; ring
      have hadd := hF_ker_add (C (-(k : ℤ) - 1) * r) r (by rw [map_mul, hr, mul_zero]) hr
      rw [h1, ih] at hadd; linarith
  have hF_shift_polyOfList_bound : ∀ (l : List ℤ) (k : ℕ),
      |F (X ^ k * polyOfList l)| ≤ l1List l := by
    intro l
    induction l with
    | nil => intro k; simp [polyOfList, l1List, hF_zero]
    | cons a ls ih =>
      intro k
      have h1 : X ^ k * polyOfList (a :: ls) = X ^ (k + 1) * polyOfList ls + C a * X ^ k := by
        simp only [polyOfList, List.foldr_cons]; ring
      rw [h1]
      have h2 := hF_add_cX_bound (X ^ (k + 1) * polyOfList ls) k a
      have h3 := ih (k + 1)
      simp only [l1List, Int.natCast_natAbs]
      have htri := abs_add_le (F (X ^ (k + 1) * polyOfList ls + C a * X ^ k) -
        F (X ^ (k + 1) * polyOfList ls)) (F (X ^ (k + 1) * polyOfList ls))
      have hsimp : F (X ^ (k + 1) * polyOfList ls + C a * X ^ k) -
          F (X ^ (k + 1) * polyOfList ls) + F (X ^ (k + 1) * polyOfList ls) =
          F (X ^ (k + 1) * polyOfList ls + C a * X ^ k) := by ring
      rw [hsimp] at htri; linarith
  have hF_mod_clean : ∀ p : Polynomial ℤ,
      (F p ≡ ((c (ev p)).val : ℤ) - (c 0).val [ZMOD 3]) ∧ (F p ≡ p.eval 1 [ZMOD 2]) := by
    intro p
    set N := p.natDegree + 1
    rw [← htrunc_eq N p (Nat.lt_succ_self _)]
    clear_value N
    induction N with
    | zero => simp [truncP, hF_zero, Int.ModEq]
    | succ k ih =>
      have htr : truncP (k + 1) p = truncP k p + C (p.coeff k) * X ^ k := by
        simp [truncP, Finset.sum_range_succ]
      rw [htr]
      have hstep := hF_add_cX_mod (truncP k p) k (p.coeff k)
      constructor
      · have hs := ih.1.add hstep.1
        have hL : F (truncP k p) + (F (truncP k p + C (p.coeff k) * X ^ k) - F (truncP k p)) =
            F (truncP k p + C (p.coeff k) * X ^ k) := by ring
        have hR : ((c (ev (truncP k p))).val : ℤ) - (c 0).val +
            (((c (ev (truncP k p + C (p.coeff k) * X ^ k))).val : ℤ) - (c (ev (truncP k p))).val) =
            ((c (ev (truncP k p + C (p.coeff k) * X ^ k))).val : ℤ) - (c 0).val := by ring
        rw [hL, hR] at hs; exact hs
      · have hs := ih.2.add hstep.2
        have hL : F (truncP k p) + (F (truncP k p + C (p.coeff k) * X ^ k) - F (truncP k p)) =
            F (truncP k p + C (p.coeff k) * X ^ k) := by ring
        have hR : (truncP k p).eval 1 + p.coeff k = (truncP k p + C (p.coeff k) * X ^ k).eval 1 := by
          simp
        rw [hL, hR] at hs; exact hs
  have hP_eval1 : P_int.eval 1 = 1 := by
    simp only [P_int, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]; norm_num
  have hFk_letter : ∀ k : ℕ, ∃ a : Fin 6, letterVal a = F (X ^ k * P_int) := by
    intro k
    have hev_k : ev (X ^ k * P_int) = 0 := by rw [map_mul, hev_P, mul_zero]
    have hmod := hF_mod_clean (X ^ k * P_int)
    rw [hev_k, sub_self, eval_mul, eval_pow, eval_X, one_pow, one_mul, hP_eval1] at hmod
    have hbnd : |F (X ^ k * P_int)| ≤ 19 := by
      have h1 := hF_shift_polyOfList_bound P_coeffs k
      rw [← P_int_eq_polyOfList] at h1
      have h19 : l1List P_coeffs = 19 := by decide
      omega
    have hbnd' : -19 ≤ F (X ^ k * P_int) ∧ F (X ^ k * P_int) ≤ 19 := abs_le.mp hbnd
    rcases hmod with ⟨hm3, hm2⟩
    rw [Int.ModEq] at hm3 hm2
    have hval : F (X ^ k * P_int) = -15 ∨ F (X ^ k * P_int) = -9 ∨ F (X ^ k * P_int) = -3 ∨
        F (X ^ k * P_int) = 3 ∨ F (X ^ k * P_int) = 9 ∨ F (X ^ k * P_int) = 15 := by omega
    rcases hval with h | h | h | h | h | h
    · exact ⟨0, by simp [letterVal, h]⟩
    · exact ⟨1, by simp [letterVal, h]⟩
    · exact ⟨2, by simp [letterVal, h]⟩
    · exact ⟨3, by simp [letterVal, h]⟩
    · exact ⟨4, by simp [letterVal, h]⟩
    · exact ⟨5, by simp [letterVal, h]⟩
  let seq : ℕ → Fin 6 := fun k => Classical.choose (hFk_letter k)
  have hseq : ∀ k, letterVal (seq k) = F (X ^ k * P_int) := fun k =>
    Classical.choose_spec (hFk_letter k)
  have hdot : ∀ (q : List ℤ) (k : ℕ),
      dotListAux q (fun i => letterVal (seq (k + i))) 0 = F (X ^ k * polyOfList q * P_int) := by
    intro q
    induction q with
    | nil => intro k; simp [dotListAux, polyOfList, hF_zero]
    | cons a qs ih =>
      intro k
      have hshift : dotListAux qs (fun i => letterVal (seq (k + i))) 1 =
          dotListAux qs (fun i => letterVal (seq (k + 1 + i))) 0 := by
        suffices ∀ l m n, dotListAux l (fun i => letterVal (seq (m + i))) n =
            dotListAux l (fun i => letterVal (seq (m + n + i))) 0 from this qs k 1
        intro l
        induction l with
        | nil => intros; rfl
        | cons b bs ihb =>
          intro m n
          simp only [dotListAux, ihb m (n + 1), ihb (m + n) 1]
          congr 2
      simp only [dotListAux, add_zero, hshift, ih (k + 1), hseq k]
      have hpoly : X ^ k * polyOfList (a :: qs) * P_int =
          C a * (X ^ k * P_int) + X ^ (k + 1) * polyOfList qs * P_int := by
        simp only [polyOfList, List.foldr_cons]; ring
      rw [hpoly, hF_ker_add, hF_ker_smul]
      · rw [map_mul, hev_P, mul_zero]
      · rw [map_mul, map_mul, hev_P, mul_zero, mul_zero]
      · rw [map_mul, hev_P, mul_zero]
  refine ⟨seq, fun k q => ?_⟩
  unfold dotList
  rw [hdot q k]
  have hconv : X ^ k * polyOfList q * P_int = X ^ k * polyOfList (convList q P_coeffs) := by
    rw [polyOfList_convList, ← P_int_eq_polyOfList]; ring
  rw [hconv]
  exact hF_shift_polyOfList_bound (convList q P_coeffs) k

-- ============================================================
-- Part 4: De Bruijn Core-Peeling Stream Verifier and Soundness
-- ============================================================

def blkToList (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => (x % base) :: blkToList base n (x / base)

def streamToList (base : Nat) : PStream → List Nat
  | [] => []
  | (n, x) :: t => blkToList base n x ++ streamToList base t

lemma stPeek_eq_head? (base : Nat) (s : PStream) :
    stPeek base s = (streamToList base s).head? := by
  induction s with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨n, x⟩
    cases n with
    | zero => simpa [stPeek, streamToList, blkToList] using ih
    | succ k => simp [stPeek, streamToList, blkToList]

lemma streamToList_stPop (base : Nat) (s : PStream) :
    streamToList base (stPop base s) = (streamToList base s).tail := by
  induction s with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨n, x⟩
    cases n with
    | zero => simpa [stPop, streamToList, blkToList] using ih
    | succ k =>
      cases k with
      | zero => simp [stPop, streamToList, blkToList]
      | succ m => simp [stPop, streamToList, blkToList]

def subwordBase6 (seq : ℕ → Fin 6) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | W + 1 => subwordBase6 seq k W * 6 + (seq (k + W)).val

lemma subwordBase6_lt (seq : ℕ → Fin 6) (k W : ℕ) : subwordBase6 seq k W < 6 ^ W := by
  induction W with
  | zero => simp [subwordBase6]
  | succ n ih =>
    simp only [subwordBase6, pow_succ]
    have hlt := (seq (k + n)).isLt
    omega

lemma subwordBase6_div6 (seq : ℕ → Fin 6) (k W : ℕ) :
    subwordBase6 seq k (W + 1) / 6 = subwordBase6 seq k W := by
  simp only [subwordBase6]
  have hlt := (seq (k + W)).isLt
  omega

lemma subwordBase6_mod6 (seq : ℕ → Fin 6) (k W : ℕ) :
    subwordBase6 seq k (W + 1) % 6 = (seq (k + W)).val := by
  simp only [subwordBase6]
  have hlt := (seq (k + W)).isLt
  omega

lemma subwordBase6_shift (seq : ℕ → Fin 6) (k W : ℕ) :
    subwordBase6 seq k (W + 1) = (seq k).val * 6 ^ W + subwordBase6 seq (k + 1) W := by
  induction W with
  | zero => simp [subwordBase6]
  | succ n ih =>
    change subwordBase6 seq k (n + 1) * 6 + (seq (k + (n + 1))).val =
      (seq k).val * 6 ^ (n + 1) + (subwordBase6 seq (k + 1) n * 6 + (seq (k + 1 + n)).val)
    rw [ih, pow_succ]
    have hidx : k + (n + 1) = k + 1 + n := by omega
    rw [hidx]; ring

lemma subwordBase6_div_pow6 (seq : ℕ → Fin 6) (k W t : ℕ) (ht : t ≤ W) :
    subwordBase6 seq k W / 6 ^ t = subwordBase6 seq k (W - t) := by
  induction t generalizing W with
  | zero => simp
  | succ m ih =>
    cases W with
    | zero => omega
    | succ n =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, subwordBase6_div6, ih n (by omega)]
      congr 1; omega

private lemma dotListAux_append (q1 q2 : List ℤ) (f : ℕ → ℤ) (i : ℕ) :
    dotListAux (q1 ++ q2) f i = dotListAux q1 f i + dotListAux q2 f (i + q1.length) := by
  induction q1 generalizing i with
  | nil => simp [dotListAux]
  | cons a t ih =>
    simp only [List.cons_append, dotListAux, List.length_cons, ih (i + 1)]
    have h1 : i + 1 + t.length = i + (t.length + 1) := by omega
    rw [h1]; ring

lemma dotBase6Rev_subword (seq : ℕ → Fin 6) (k off W : ℕ) (qrev : List ℤ)
    (hlen : off + qrev.length ≤ W) :
    dotBase6Rev qrev (subwordBase6 seq k W / 6 ^ (W - off - qrev.length)) =
      dotList qrev.reverse (fun i => letterVal (seq (k + off + i))) := by
  induction qrev generalizing W with
  | nil => simp [dotBase6Rev, dotList, dotListAux]
  | cons a t ih =>
    have hle : W - off - (a :: t).length ≤ W := by omega
    rw [subwordBase6_div_pow6 seq k W _ hle]
    have hlen_eq : W - (W - off - (a :: t).length) = off + t.length + 1 := by
      simp only [List.length_cons] at hlen ⊢; omega
    rw [hlen_eq]
    simp only [dotBase6Rev, subwordBase6_mod6, subwordBase6_div6]
    have hih := ih (off + t.length) (by omega)
    have hsub0 : off + t.length - off - t.length = 0 := by omega
    rw [hsub0, pow_zero, Nat.div_one] at hih
    rw [hih]
    unfold dotList
    rw [List.reverse_cons, dotListAux_append]
    simp only [dotListAux, List.length_reverse, add_zero, zero_add, letterVal]
    have hidx : k + (off + t.length) = k + off + t.length := by omega
    rw [hidx]; ring

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
private lemma nat_pow_eq (a b : Nat) : Nat.pow a b = a ^ b := rfl
private lemma nat_beq_false_iff (a b : Nat) : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp only [true_iff]; intro heq; rw [← Nat.beq_eq] at heq; rw [heq] at h; cases h
  · simp only [Bool.true_eq_false, false_iff, not_not]; exact Nat.beq_eq.mp h

private lemma absDiff_eq (a b : Nat) : (absDiff a b : Int) = (((a : Int) - (b : Int)).natAbs : Int) := by
  unfold absDiff
  split_ifs with h
  · simp only [Nat.ble_eq] at h
    have h1 : (a : Int) - (b : Int) = -(((Nat.sub b a : Nat) : Int)) := by
      simp only [nat_sub_eq]; omega
    rw [h1, Int.natAbs_neg, Int.natAbs_natCast]
  · simp only [Nat.ble_eq] at h
    have h1 : (a : Int) - (b : Int) = ((Nat.sub a b : Nat) : Int) := by
      simp only [nat_sub_eq]; omega
    rw [h1, Int.natAbs_natCast]

private def pWinTail (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Int) : List Int → List Int
  | [] => []
  | x :: xs =>
    (2 * x + 2 * a0 + a1 - a2 - 2 * a3 - a4 - a5 - a6 - 2 * a7 - a8 + a9 + 2 * a10 + 2 * a11) ::
      pWinTail x a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 xs

private lemma convPNGo_eq
    (p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 p7 n7 p8 n8 p9 n9 p10 n10 p11 n11 acc : Nat)
    (xs : List Int) :
    (convPNGo p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 p7 n7 p8 n8 p9 n9 p10 n10 p11 n11 acc xs : Int) =
      (acc : Int) + l1List (pWinTail ((p0 : Int) - n0) ((p1 : Int) - n1) ((p2 : Int) - n2)
        ((p3 : Int) - n3) ((p4 : Int) - n4) ((p5 : Int) - n5) ((p6 : Int) - n6) ((p7 : Int) - n7)
        ((p8 : Int) - n8) ((p9 : Int) - n9) ((p10 : Int) - n10) ((p11 : Int) - n11) xs) := by
  induction xs generalizing p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 p7 n7 p8 n8 p9 n9 p10 n10 p11 n11 acc with
  | nil => simp [convPNGo, pWinTail, l1List]
  | cons x xs ih =>
    cases x with
    | ofNat px =>
      simp only [convPNGo, pWinTail, l1List]
      rw [ih]
      simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, absDiff_eq, Int.ofNat_eq_natCast,
        Nat.cast_zero, sub_zero]
      have hval :
          ((2 * (px + p0 + (p10 + p11)) + (p1 + p9 + (n2 + n4 + (n5 + (n6 + n8)) + 2 * (n3 + n7))) : Nat) : Int) -
          ((2 * (n0 + (n10 + n11)) + (n1 + n9 + (p2 + p4 + (p5 + (p6 + p8)) + 2 * (p3 + p7))) : Nat) : Int) =
          2 * (px : Int) + 2 * ((p0 : Int) - n0) + ((p1 : Int) - n1) - ((p2 : Int) - n2) -
          2 * ((p3 : Int) - n3) - ((p4 : Int) - n4) - ((p5 : Int) - n5) - ((p6 : Int) - n6) -
          2 * ((p7 : Int) - n7) - ((p8 : Int) - n8) + ((p9 : Int) - n9) +
          2 * ((p10 : Int) - n10) + 2 * ((p11 : Int) - n11) := by
        push_cast; ring
      have hval' :
          (↑(2 * (px + p0 + (p10 + p11))) +
            (↑p1 + ↑p9 + (↑n2 + ↑n4 + (↑n5 + (↑n6 + ↑n8)) + ↑(2 * (n3 + n7)))) : Int) -
          (↑(2 * (n0 + (n10 + n11))) +
            (↑n1 + ↑n9 + (↑p2 + ↑p4 + (↑p5 + (↑p6 + ↑p8)) + ↑(2 * (p3 + p7)))) : Int) =
          2 * (px : Int) + 2 * ((p0 : Int) - n0) + ((p1 : Int) - n1) - ((p2 : Int) - n2) -
          2 * ((p3 : Int) - n3) - ((p4 : Int) - n4) - ((p5 : Int) - n5) - ((p6 : Int) - n6) -
          2 * ((p7 : Int) - n7) - ((p8 : Int) - n8) + ((p9 : Int) - n9) +
          2 * ((p10 : Int) - n10) + 2 * ((p11 : Int) - n11) := by
        push_cast; ring
      rw [hval']; ring
    | negSucc k =>
      simp only [convPNGo, pWinTail, l1List]
      rw [ih]
      simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, absDiff_eq, Nat.cast_zero, zero_sub, Int.negSucc_eq]
      have hval' :
          (↑(2 * (p0 + (p10 + p11))) +
            (↑p1 + ↑p9 + (↑n2 + ↑n4 + (↑n5 + (↑n6 + ↑n8)) + ↑(2 * (n3 + n7)))) : Int) -
          (↑(2 * (k + 1 + n0 + (n10 + n11))) +
            (↑n1 + ↑n9 + (↑p2 + ↑p4 + (↑p5 + (↑p6 + ↑p8)) + ↑(2 * (p3 + p7)))) : Int) =
          2 * -((k : Int) + 1) + 2 * ((p0 : Int) - n0) + ((p1 : Int) - n1) - ((p2 : Int) - n2) -
          2 * ((p3 : Int) - n3) - ((p4 : Int) - n4) - ((p5 : Int) - n5) - ((p6 : Int) - n6) -
          2 * ((p7 : Int) - n7) - ((p8 : Int) - n8) + ((p9 : Int) - n9) +
          2 * ((p10 : Int) - n10) + 2 * ((p11 : Int) - n11) := by
        push_cast; ring
      have hsub : -(((k : Int) + (1 : Nat))) = -((k : Int) + 1) := by push_cast; ring
      rw [hval', hsub]; ring

private def winRem (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Int) : List Int :=
  [ 2 * a0 + a1 - a2 - 2 * a3 - a4 - a5 - a6 - 2 * a7 - a8 + a9 + 2 * a10 + 2 * a11,
    a0 - a1 - 2 * a2 - a3 - a4 - a5 - 2 * a6 - a7 + a8 + 2 * a9 + 2 * a10,
    -a0 - 2 * a1 - a2 - a3 - a4 - 2 * a5 - a6 + a7 + 2 * a8 + 2 * a9,
    -2 * a0 - a1 - a2 - a3 - 2 * a4 - a5 + a6 + 2 * a7 + 2 * a8,
    -a0 - a1 - a2 - 2 * a3 - a4 + a5 + 2 * a6 + 2 * a7,
    -a0 - a1 - 2 * a2 - a3 + a4 + 2 * a5 + 2 * a6,
    -a0 - 2 * a1 - a2 + a3 + 2 * a4 + 2 * a5,
    -2 * a0 - a1 + a2 + 2 * a3 + 2 * a4,
    -a0 + a1 + 2 * a2 + 2 * a3,
    a0 + 2 * a1 + 2 * a2,
    2 * a0 + 2 * a1,
    2 * a0 ]

private lemma addList_assoc (xs ys zs : List Int) :
    addList xs (addList ys zs) = addList (addList xs ys) zs := by
  induction xs generalizing ys zs with
  | nil => simp [addList]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addList]
    | cons y ys =>
      cases zs with
      | nil => simp [addList]
      | cons z zs => simp only [addList, ih, add_assoc]

private lemma pWinTail_append_zeros (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Int) (xs : List Int) :
    pWinTail a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 (xs ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) =
      addList (winRem a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) (convList xs P_coeffs) := by
  induction xs generalizing a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 with
  | nil =>
    simp only [List.nil_append, pWinTail, convList, addList, winRem, List.cons.injEq, and_true]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring,
           by ring, by ring, by ring, by ring, by ring, by ring⟩
  | cons x xs ih =>
    simp only [List.cons_append, pWinTail, convList, P_coeffs, List.map_cons, List.map_nil]
    rw [ih, addList_assoc]
    simp only [winRem, addList]
    have htail :
        [ (a0 - a1 - 2 * a2 - a3 - a4 - a5 - 2 * a6 - a7 + a8 + 2 * a9 + 2 * a10) + x * 2,
          (-a0 - 2 * a1 - a2 - a3 - a4 - 2 * a5 - a6 + a7 + 2 * a8 + 2 * a9) + x * 1,
          (-2 * a0 - a1 - a2 - a3 - 2 * a4 - a5 + a6 + 2 * a7 + 2 * a8) + x * -1,
          (-a0 - a1 - a2 - 2 * a3 - a4 + a5 + 2 * a6 + 2 * a7) + x * -2,
          (-a0 - a1 - 2 * a2 - a3 + a4 + 2 * a5 + 2 * a6) + x * -1,
          (-a0 - 2 * a1 - a2 + a3 + 2 * a4 + 2 * a5) + x * -1,
          (-2 * a0 - a1 + a2 + 2 * a3 + 2 * a4) + x * -1,
          (-a0 + a1 + 2 * a2 + 2 * a3) + x * -2,
          (a0 + 2 * a1 + 2 * a2) + x * -1,
          (2 * a0 + 2 * a1) + x * 1,
          2 * a0 + x * 2,
          x * 2 ] =
        [ 2 * x + a0 - a1 - 2 * a2 - a3 - a4 - a5 - 2 * a6 - a7 + a8 + 2 * a9 + 2 * a10,
          x - a0 - 2 * a1 - a2 - a3 - a4 - 2 * a5 - a6 + a7 + 2 * a8 + 2 * a9,
          -x - 2 * a0 - a1 - a2 - a3 - 2 * a4 - a5 + a6 + 2 * a7 + 2 * a8,
          -2 * x - a0 - a1 - a2 - 2 * a3 - a4 + a5 + 2 * a6 + 2 * a7,
          -x - a0 - a1 - 2 * a2 - a3 + a4 + 2 * a5 + 2 * a6,
          -x - a0 - 2 * a1 - a2 + a3 + 2 * a4 + 2 * a5,
          -x - 2 * a0 - a1 + a2 + 2 * a3 + 2 * a4,
          -2 * x - a0 + a1 + 2 * a2 + 2 * a3,
          -x + a0 + 2 * a1 + 2 * a2,
          x + 2 * a0 + 2 * a1,
          2 * x + 2 * a0,
          2 * x ] := by
      simp only [List.cons.injEq, and_true]
      exact ⟨by ring, by ring, by ring, by ring, by ring, by ring,
             by ring, by ring, by ring, by ring, by ring, by ring⟩
    rw [htail]
    simp only [List.cons.injEq]
    exact ⟨by ring, rfl⟩

private lemma l1List_addList_zeros (k : Nat) (ys : List Int) :
    l1List (addList (List.replicate k 0) ys) = l1List ys := by
  induction k generalizing ys with
  | zero => simp [addList]
  | succ k ih =>
    cases ys with
    | nil =>
      simp only [List.replicate_succ, addList, l1List, Int.natAbs_zero, Nat.cast_zero, zero_add]
      have h0 : addList (List.replicate k 0) [] = List.replicate k 0 := by cases k <;> rfl
      rw [← h0]; exact ih []
    | cons y ys =>
      simp only [List.replicate_succ, addList, zero_add, l1List, ih]

private lemma convPN_eq (q : List Int) :
    (convPN q : Int) = l1List (convList q.reverse P_coeffs) := by
  unfold convPN
  rw [convPNGo_eq]
  simp only [Nat.cast_zero, sub_self, zero_add]
  rw [pWinTail_append_zeros]
  have hz : winRem 0 0 0 0 0 0 0 0 0 0 0 0 = List.replicate 12 0 := by decide
  rw [hz, l1List_addList_zeros]

lemma checkQTree_sound (t : QTree) (ht : checkQTree t = true) (k : ℕ) (qrev : List ℤ)
    (ql : ℕ) (bnd : ℤ) (hf : qFind t k = some (qrev, ql, bnd)) :
    qrev.length = ql ∧ l1List (convList qrev.reverse P_coeffs) ≤ bnd := by
  induction t with
  | nil => simp [qFind] at hf
  | n tk tq tql tb l r ihl ihr =>
    cases tb with
    | negSucc _ => simp [checkQTree] at ht
    | ofNat b =>
      simp only [checkQTree, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at ht
      rcases ht with ⟨⟨⟨hlen, hbnd⟩, hl⟩, hr⟩
      simp only [qFind] at hf
      split_ifs at hf with h1 h2
      · exact ihl hl hf
      · exact ihr hr hf
      · cases hf
        refine ⟨hlen, ?_⟩
        rw [← convPN_eq]
        exact Int.ofNat_le.mpr hbnd

lemma checkStrictBlk1_sound (base divK n x prev prev' : Nat)
    (h : checkStrictBlk1 base divK n x prev = some prev') :
    (∀ e ∈ blkToList base n x, prev ≤ e / divK ∧ e / divK < prev') ∧
    (blkToList base n x).Pairwise (fun a b => a / divK < b / divK) ∧ prev ≤ prev' := by
  induction n generalizing x prev with
  | zero =>
    simp only [checkStrictBlk1, Option.some.injEq] at h
    subst h; simp [blkToList]
  | succ k ih =>
    simp only [checkStrictBlk1, nat_add_eq, nat_div_eq, nat_mod_eq] at h
    split_ifs at h with hlt
    · simp only [Nat.ble_eq] at hlt
      rcases ih (x / base) ((x % base) / divK + 1) h with ⟨hmem, hpw, hle⟩
      refine ⟨?_, ?_, by omega⟩
      · intro e he
        simp only [blkToList, List.mem_cons] at he
        rcases he with rfl | he
        · omega
        · have := hmem e he; omega
      · simp only [blkToList, List.pairwise_cons]
        refine ⟨?_, hpw⟩
        intro b hb
        have := hmem b hb; omega

lemma checkStrict1_sound (base divK : Nat) (s : PStream) (prev : Nat)
    (h : checkStrict1 base divK s prev = true) :
    (∀ e ∈ streamToList base s, prev ≤ e / divK) ∧
    (streamToList base s).Pairwise (fun a b => a / divK < b / divK) := by
  induction s generalizing prev with
  | nil => simp [streamToList]
  | cons hd tl ih =>
    rcases hd with ⟨n, x⟩
    simp only [checkStrict1] at h
    cases hblk : checkStrictBlk1 base divK n x prev with
    | none => rw [hblk] at h; simp at h
    | some prev' =>
      rw [hblk] at h
      rcases checkStrictBlk1_sound base divK n x prev prev' hblk with ⟨hbm, hbpw, hble⟩
      rcases ih prev' h with ⟨htm, htpw⟩
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [streamToList, List.mem_append] at he
        rcases he with h1 | h2
        · exact (hbm e h1).1
        · exact le_trans hble (htm e h2)
      · simp only [streamToList, List.pairwise_append]
        refine ⟨hbpw, htpw, ?_⟩
        intro a ha b hb
        have h1 := (hbm a ha).2
        have h2 := htm b hb
        omega

private lemma pow256_eq (va : Nat) (h : va < 6) : pow256 va = 256 ^ va := by
  interval_cases va <;> rfl

private lemma checkPrefSkip_sublist (bPref target fuel : Nat) (ps : PStream) :
    ∀ e ∈ streamToList bPref (checkPrefSkip bPref target fuel ps), e ∈ streamToList bPref ps := by
  induction fuel generalizing ps with
  | zero => intro e he; exact he
  | succ f ih =>
    cases ps with
    | nil => intro e he; exact he
    | cons hd tl =>
      rcases hd with ⟨k, x⟩
      cases k with
      | zero =>
        simp only [checkPrefSkip]
        intro e he
        simpa [streamToList, blkToList] using ih tl e he
      | succ k' =>
        cases k' with
        | zero =>
          change ∀ e ∈ streamToList bPref (checkPrefSkip bPref target (f + 1) ((1, x) :: tl)), _
          simp only [checkPrefSkip]
          split_ifs
          · intro e he
            have h1 := ih tl e he
            simp only [streamToList, blkToList, List.cons_append, List.nil_append, List.mem_cons]
            exact Or.inr h1
          · intro e he; exact he
        | succ m =>
          simp only [checkPrefSkip]
          split_ifs
          · intro e he
            have h1 := ih ((m + 1, Nat.div x bPref) :: tl) e he
            simp only [streamToList, blkToList, nat_div_eq, List.cons_append, List.mem_cons] at h1 ⊢
            exact Or.inr h1
          · intro e he; exact he

private lemma checkPrefBlk_sound (c pow6Wm1 bB bPref n x : Nat) (ps ps' : PStream)
    (h : checkPrefBlk c pow6Wm1 bB bPref n x ps = some ps') :
    (∀ e ∈ streamToList bPref ps', e ∈ streamToList bPref ps) ∧
    (∀ e ∈ blkToList bB n x,
      e / 256 < pow6Wm1 ∧ e % 256 < 255 ∧
      ∃ pe ∈ streamToList bPref ps,
        pe / 2 ^ 48 = (c * pow6Wm1 + e / 256) / 6 ∧
        ((pe % 2 ^ 48) / 256 ^ ((c * pow6Wm1 + e / 256) % 6)) % 256 = e % 256 + 1) := by
  induction n generalizing x ps with
  | zero =>
    simp only [checkPrefBlk, Option.some.injEq] at h; subst h; simp [blkToList]
  | succ k ih =>
    simp only [checkPrefBlk, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq] at h
    split_ifs at h with hok
    · simp only [Bool.and_eq_true, Nat.ble_eq] at hok
      set vp := (c * pow6Wm1 + x % bB / 256) / 6
      set va := (c * pow6Wm1 + x % bB / 256) % 6
      set ps1 := checkPrefSkip bPref vp 4 ps
      have hsub1 : ∀ e ∈ streamToList bPref ps1, e ∈ streamToList bPref ps :=
        checkPrefSkip_sublist bPref vp 4 ps
      cases hps1 : ps1 with
      | nil => rw [hps1] at h; simp at h
      | cons hd tl =>
        rcases hd with ⟨pk, px⟩
        cases pk with
        | zero => rw [hps1] at h; simp at h
        | succ pk' =>
          rw [hps1] at h; dsimp only at h
          split_ifs at h with hmatch
          · simp only [Bool.and_eq_true, Nat.beq_eq] at hmatch
            have hP48 : P48 = 2 ^ 48 := rfl
            have hva6 : va < 6 := Nat.mod_lt _ (by omega)
            rw [hP48, pow256_eq va hva6] at hmatch
            rcases ih (x / bB) ((pk' + 1, px) :: tl) h with ⟨hsub2, hrest⟩
            have hpe_mem : px % bPref ∈ streamToList bPref ((pk' + 1, px) :: tl) := by
              simp [streamToList, blkToList]
            refine ⟨fun e he => hsub1 e (by rw [hps1]; exact hsub2 e he), ?_⟩
            intro e he
            simp only [blkToList, List.mem_cons] at he
            rcases he with rfl | he
            · exact ⟨by omega, by omega, px % bPref, hsub1 _ (by rw [hps1]; exact hpe_mem),
                hmatch.1, hmatch.2⟩
            · rcases hrest e he with ⟨h1, h2, pe', hpe', h3, h4⟩
              exact ⟨h1, h2, pe', hsub1 pe' (by rw [hps1]; exact hpe'), h3, h4⟩

lemma checkPrefStream_sound (c pow6Wm1 bB bPref : Nat) (bs ps ps' : PStream)
    (h : checkPrefStream c pow6Wm1 bB bPref bs ps = some ps') :
    (∀ e ∈ streamToList bPref ps', e ∈ streamToList bPref ps) ∧
    (∀ e ∈ streamToList bB bs,
      e / 256 < pow6Wm1 ∧ e % 256 < 255 ∧
      ∃ pe ∈ streamToList bPref ps,
        pe / 2 ^ 48 = (c * pow6Wm1 + e / 256) / 6 ∧
        ((pe % 2 ^ 48) / 256 ^ ((c * pow6Wm1 + e / 256) % 6)) % 256 = e % 256 + 1) := by
  induction bs generalizing ps with
  | nil =>
    simp only [checkPrefStream, Option.some.injEq] at h; subst h
    exact ⟨fun e he => he, fun e he => by simp [streamToList] at he⟩
  | cons hd tl ih =>
    rcases hd with ⟨n, x⟩
    simp only [checkPrefStream] at h
    cases hblk : checkPrefBlk c pow6Wm1 bB bPref n x ps with
    | none => rw [hblk] at h; simp at h
    | some ps1 =>
      rw [hblk] at h
      rcases checkPrefBlk_sound c pow6Wm1 bB bPref n x ps ps1 hblk with ⟨hsub1, hcur⟩
      rcases ih ps1 h with ⟨hsub2, htl⟩
      refine ⟨fun e he => hsub1 e (hsub2 e he), ?_⟩
      intro e he
      simp only [streamToList, List.mem_append] at he
      rcases he with h1 | h2
      · exact hcur e h1
      · rcases htl e h2 with ⟨a1, a2, pe, hpe, a3, a4⟩
        exact ⟨a1, a2, pe, hsub1 pe hpe, a3, a4⟩

lemma checkPrefAll_sound (pow6Wm1 bB bPref : Nat) (B : Fin 6 → PStream) (ps : PStream)
    (h : checkPrefAll pow6Wm1 bB bPref B ps = true) :
    ∀ c : Fin 6, ∀ e ∈ streamToList bB (B c),
      e / 256 < pow6Wm1 ∧ e % 256 < 255 ∧
      ∃ pe ∈ streamToList bPref ps,
        pe / 2 ^ 48 = (c.val * pow6Wm1 + e / 256) / 6 ∧
        ((pe % 2 ^ 48) / 256 ^ ((c.val * pow6Wm1 + e / 256) % 6)) % 256 = e % 256 + 1 := by
  unfold checkPrefAll at h
  cases h0 : checkPrefStream 0 pow6Wm1 bB bPref (B 0) ps with
  | none => rw [h0] at h; simp at h
  | some ps1 =>
    rw [h0] at h; dsimp only at h
    cases h1 : checkPrefStream 1 pow6Wm1 bB bPref (B 1) ps1 with
    | none => rw [h1] at h; simp at h
    | some ps2 =>
      rw [h1] at h; dsimp only at h
      cases h2 : checkPrefStream 2 pow6Wm1 bB bPref (B 2) ps2 with
      | none => rw [h2] at h; simp at h
      | some ps3 =>
        rw [h2] at h; dsimp only at h
        cases h3 : checkPrefStream 3 pow6Wm1 bB bPref (B 3) ps3 with
        | none => rw [h3] at h; simp at h
        | some ps4 =>
          rw [h3] at h; dsimp only at h
          cases h4 : checkPrefStream 4 pow6Wm1 bB bPref (B 4) ps4 with
          | none => rw [h4] at h; simp at h
          | some ps5 =>
            rw [h4] at h; dsimp only at h
            cases h5 : checkPrefStream 5 pow6Wm1 bB bPref (B 5) ps5 with
            | none => rw [h5] at h; simp at h
            | some ps6 =>
              rcases checkPrefStream_sound 0 pow6Wm1 bB bPref (B 0) ps ps1 h0 with ⟨s0, p0⟩
              rcases checkPrefStream_sound 1 pow6Wm1 bB bPref (B 1) ps1 ps2 h1 with ⟨s1, p1⟩
              rcases checkPrefStream_sound 2 pow6Wm1 bB bPref (B 2) ps2 ps3 h2 with ⟨s2, p2⟩
              rcases checkPrefStream_sound 3 pow6Wm1 bB bPref (B 3) ps3 ps4 h3 with ⟨s3, p3⟩
              rcases checkPrefStream_sound 4 pow6Wm1 bB bPref (B 4) ps4 ps5 h4 with ⟨s4, p4⟩
              rcases checkPrefStream_sound 5 pow6Wm1 bB bPref (B 5) ps5 ps6 h5 with ⟨_, p5⟩
              intro c e he
              fin_cases c
              · exact p0 e he
              · rcases p1 e he with ⟨a1, a2, pe, hpe, a3, a4⟩
                exact ⟨a1, a2, pe, s0 pe hpe, a3, a4⟩
              · rcases p2 e he with ⟨a1, a2, pe, hpe, a3, a4⟩
                exact ⟨a1, a2, pe, s0 pe (s1 pe hpe), a3, a4⟩
              · rcases p3 e he with ⟨a1, a2, pe, hpe, a3, a4⟩
                exact ⟨a1, a2, pe, s0 pe (s1 pe (s2 pe hpe)), a3, a4⟩
              · rcases p4 e he with ⟨a1, a2, pe, hpe, a3, a4⟩
                exact ⟨a1, a2, pe, s0 pe (s1 pe (s2 pe (s3 pe hpe))), a3, a4⟩
              · rcases p5 e he with ⟨a1, a2, pe, hpe, a3, a4⟩
                exact ⟨a1, a2, pe, s0 pe (s1 pe (s2 pe (s3 pe (s4 pe hpe)))), a3, a4⟩

-- ============================================================
-- Soundness of checkLayer!
-- ============================================================

def inLayer (W bB : Nat) (B : Fin 6 → PStream) (u : Nat) : Prop :=
  ∃ c : Fin 6, ∃ suf pu : Nat,
    suf < 6 ^ (W - 1) ∧ pu < 256 ∧ u = c.val * 6 ^ (W - 1) + suf ∧
    suf * 256 + pu ∈ streamToList bB (B c)

private lemma dotExceedsAux_sound (p n : Nat) (cs : List Int) (m b : Nat)
    (h : dotExceedsAux p n cs m b = true) :
    (b : Int) < (p : Int) - (n : Int) + dotBase6Rev cs m ∨
    (p : Int) - (n : Int) + dotBase6Rev cs m < -(b : Int) := by
  induction cs generalizing p n m with
  | nil =>
    simp only [dotExceedsAux, Nat.ble_eq, nat_add_eq] at h
    have habs := absDiff_eq p n
    simp only [dotBase6Rev, add_zero]
    have hlt : (b : Int) < (((p : Int) - (n : Int)).natAbs : Int) := by omega
    rcases le_or_gt 0 ((p : Int) - (n : Int)) with hnn | hneg
    · left; rw [Int.natAbs_of_nonneg hnn] at hlt; omega
    · right
      have h1 : (((p : Int) - (n : Int)).natAbs : Int) = -((p : Int) - (n : Int)) := by
        have := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg); omega
      omega
  | cons c cs ih =>
    simp only [dotExceedsAux, nat_mod_eq, nat_div_eq] at h
    have hlt6 : m % 6 < 6 := Nat.mod_lt m (by omega)
    cases c with
    | ofNat k =>
      interval_cases hd : m % 6
      all_goals
        have hres := ih _ _ (m / 6) h
        simp only [dotBase6Rev, hd, Int.ofNat_eq_natCast, nat_add_eq, nat_mul_eq] at hres ⊢
        push_cast at hres ⊢
        rcases hres with h1 | h2 <;> [left; right] <;> linarith
    | negSucc k =>
      interval_cases hd : m % 6
      all_goals
        have hres := ih _ _ (m / 6) h
        simp only [dotBase6Rev, hd, Int.negSucc_eq, nat_add_eq, nat_mul_eq] at hres ⊢
        push_cast at hres ⊢
        rcases hres with h1 | h2 <;> [left; right] <;> linarith

private lemma checkDigits_sound (W c suf pu pow6W bR bN : Nat) (qTree : QTree)
    (hQ : checkQTree qTree = true)
    (rem a0 info : Nat) (rs ns rs' ns' : PStream)
    (h : checkDigits W c suf pu pow6W bR bN qTree rem a0 info rs ns = some (rs', ns')) :
    (∀ e ∈ streamToList bN ns', e ∈ streamToList bN ns) ∧
    (∀ d < rem,
      let a := a0 + d
      let code := (info / 256 ^ d) % 256
      code ≠ 0 →
      let pv := code - 1
      let w := c * pow6W + (suf * 6 + a)
      (∃ qrev qlen off bnd, qrev.length = qlen ∧ l1List (convList qrev.reverse P_coeffs) ≤ bnd ∧
        off + qlen ≤ W + 1 ∧ (bnd < dotBase6Rev qrev (w / 6 ^ (W + 1 - off - qlen)) ∨
          dotBase6Rev qrev (w / 6 ^ (W + 1 - off - qlen)) < -bnd)) ∨
      ((pu ≠ 0 ∧ pu % 2 = 1 → pv ≠ 0 ∧ (pv - 1) / 2 < (pu - 1) / 2) ∧
       (pv ≠ 0 ∧ pv % 2 = 0 → pu ≠ 0 ∧ (pu - 1) / 2 < (pv - 1) / 2) ∧
       (pu = 0 ∧ pv = 0 → ∃ nw ∈ streamToList bN ns, nw / 256 = suf * 6 + a))) := by
  induction rem generalizing a0 info rs ns with
  | zero =>
    simp only [checkDigits, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact ⟨fun e he => he, fun d hd => by omega⟩
  | succ r ih =>
    simp only [checkDigits, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, nat_pow_eq] at h
    by_cases hcode0 : info % 256 = 0
    · have hc0 : Nat.beq (info % 256) 0 = true := Nat.beq_eq.mpr hcode0
      simp only [hc0, ↓reduceIte] at h
      rcases ih (a0 + 1) (info / 256) rs ns h with ⟨hsub, hrest⟩
      refine ⟨hsub, ?_⟩
      intro d hd
      cases d with
      | zero => simp [hcode0]
      | succ d' =>
        have h1 := hrest d' (by omega)
        have hdiv : info / 256 / 256 ^ d' = info / 256 ^ (d' + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ']
        have hadd : a0 + 1 + d' = a0 + (d' + 1) := by omega
        simpa [hdiv, hadd] using h1
    · have hc0 : Nat.beq (info % 256) 0 = false := by
        cases hq : Nat.beq (info % 256) 0 with
        | false => rfl
        | true => exact (hcode0 (Nat.beq_eq.mp hq)).elim
      simp only [hc0, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i qo _
        cases hqf : qFind qTree (qo / 256) with
        | none => rw [hqf] at h; simp at h
        | some qv =>
          rcases qv with ⟨qrev, qlen, bnd⟩
          rw [hqf] at h; dsimp only at h
          split_ifs at h with hle
          · simp only [Nat.ble_eq] at hle
            cases bnd with
            | negSucc _ => simp at h
            | ofNat b =>
              dsimp only at h
              split_ifs at h with hkill
              have hdot := dotExceedsAux_sound 0 0 qrev
                ((c * pow6W + (suf * 6 + a0)) / 6 ^ (W + 1 - qo % 256 - qlen)) b hkill
              simp only [Nat.cast_zero, sub_self, zero_add] at hdot
              rcases checkQTree_sound qTree hQ _ qrev qlen (Int.ofNat b) hqf with ⟨hqlen, hqbnd⟩
              rcases ih (a0 + 1) (info / 256) _ ns h with ⟨hsub, hrest⟩
              refine ⟨hsub, ?_⟩
              intro d hd
              cases d with
              | zero =>
                dsimp only
                intro _
                left
                exact ⟨qrev, qlen, qo % 256, Int.ofNat b, hqlen, hqbnd, hle, hdot⟩
              | succ d' =>
                have h1 := hrest d' (by omega)
                have hdiv : info / 256 / 256 ^ d' = info / 256 ^ (d' + 1) := by
                  rw [Nat.div_div_eq_div_mul, pow_succ']
                have hadd : a0 + 1 + d' = a0 + (d' + 1) := by omega
                simpa [hdiv, hadd] using h1
      · set pv := info % 256 - 1
        set okSink :=
          if (!Nat.beq pu 0 && Nat.beq (pu % 2) 1) = true then
            !Nat.beq pv 0 && Nat.ble ((pv - 1) / 2 + 1) ((pu - 1) / 2)
          else true
        set okSrc :=
          if (!Nat.beq pv 0 && Nat.beq (pv % 2) 0) = true then
            !Nat.beq pu 0 && Nat.ble ((pu - 1) / 2 + 1) ((pv - 1) / 2)
          else true
        split_ifs at h with hfail hboth
        · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or] at hfail
          have hokS : okSink = true := by
            cases hc : okSink with
            | false => exact (hfail.1 hc).elim
            | true => rfl
          have hokR : okSrc = true := by
            cases hc : okSrc with
            | false => exact (hfail.2 hc).elim
            | true => rfl
          have hcondS : pu ≠ 0 ∧ pu % 2 = 1 → pv ≠ 0 ∧ (pv - 1) / 2 < (pu - 1) / 2 := by
            intro ⟨h1, h2⟩
            have hc : (!Nat.beq pu 0 && Nat.beq (pu % 2) 1) = true := by
              simp [nat_beq_false_iff, h1, h2]
            simp only [okSink, hc, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
              nat_beq_false_iff, Nat.ble_eq] at hokS
            exact ⟨hokS.1, by omega⟩
          have hcondR : pv ≠ 0 ∧ pv % 2 = 0 → pu ≠ 0 ∧ (pu - 1) / 2 < (pv - 1) / 2 := by
            intro ⟨h1, h2⟩
            have hc : (!Nat.beq pv 0 && Nat.beq (pv % 2) 0) = true := by
              simp [nat_beq_false_iff, h1, h2]
            simp only [okSrc, hc, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
              nat_beq_false_iff, Nat.ble_eq] at hokR
            exact ⟨hokR.1, by omega⟩
          cases ns with
          | nil => simp at h
          | cons nhd ntl =>
            rcases nhd with ⟨nk, nx⟩
            cases nk with
            | zero => simp at h
            | succ nk' =>
              cases nk' with
              | zero =>
                change (if Nat.beq ((nx % bN) / 256) (suf * 6 + a0) = true then
                  checkDigits W c suf pu pow6W bR bN qTree r (a0 + 1) (info / 256) rs ntl else none) = some (rs', ns') at h
                split_ifs at h with hnw
                simp only [Nat.beq_eq] at hnw
                rcases ih (a0 + 1) (info / 256) rs ntl h with ⟨hsub, hrest⟩
                have hsub' : ∀ e ∈ streamToList bN ns', e ∈ streamToList bN ((1, nx) :: ntl) := by
                  intro e he
                  simp only [streamToList, blkToList, List.cons_append, List.nil_append, List.mem_cons]
                  exact Or.inr (hsub e he)
                have hnw_mem : nx % bN ∈ streamToList bN ((1, nx) :: ntl) := by
                  simp [streamToList, blkToList]
                refine ⟨hsub', ?_⟩
                intro d hd
                cases d with
                | zero =>
                  dsimp only
                  simp only [pow_zero, Nat.div_one, add_zero]
                  intro _
                  right
                  exact ⟨hcondS, hcondR, fun _ => ⟨nx % bN, hnw_mem, hnw⟩⟩
                | succ d' =>
                  have h1 := hrest d' (by omega)
                  have hdiv : info / 256 / 256 ^ d' = info / 256 ^ (d' + 1) := by
                    rw [Nat.div_div_eq_div_mul, pow_succ']
                  have hadd : a0 + 1 + d' = a0 + (d' + 1) := by omega
                  dsimp only at h1 ⊢
                  intro hne
                  rcases h1 (by simpa [hdiv] using hne) with hleft | ⟨hs1, hs2, hs3⟩
                  · left; simpa [hadd] using hleft
                  · right
                    rw [hdiv] at hs1 hs2 hs3
                    refine ⟨hs1, hs2, ?_⟩
                    intro h0
                    rcases hs3 h0 with ⟨nw', hnw', hnw'_eq⟩
                    refine ⟨nw', ?_, by simpa [hadd] using hnw'_eq⟩
                    simp only [streamToList, blkToList, List.cons_append, List.nil_append, List.mem_cons]
                    exact Or.inr hnw'
              | succ m =>
                change (if Nat.beq ((nx % bN) / 256) (suf * 6 + a0) = true then
                  checkDigits W c suf pu pow6W bR bN qTree r (a0 + 1) (info / 256) rs ((m + 1, nx / bN) :: ntl) else none) = some (rs', ns') at h
                split_ifs at h with hnw
                simp only [Nat.beq_eq] at hnw
                rcases ih (a0 + 1) (info / 256) rs ((m + 1, nx / bN) :: ntl) h with ⟨hsub, hrest⟩
                have hsub' : ∀ e ∈ streamToList bN ns', e ∈ streamToList bN ((m + 2, nx) :: ntl) := by
                  intro e he
                  have h1 := hsub e he
                  simp only [streamToList, blkToList, List.cons_append, List.mem_cons] at h1 ⊢
                  exact Or.inr h1
                have hnw_mem : nx % bN ∈ streamToList bN ((m + 2, nx) :: ntl) := by
                  simp [streamToList, blkToList]
                refine ⟨hsub', ?_⟩
                intro d hd
                cases d with
                | zero =>
                  dsimp only
                  simp only [pow_zero, Nat.div_one, add_zero]
                  intro _
                  right
                  exact ⟨hcondS, hcondR, fun _ => ⟨nx % bN, hnw_mem, hnw⟩⟩
                | succ d' =>
                  have h1 := hrest d' (by omega)
                  have hdiv : info / 256 / 256 ^ d' = info / 256 ^ (d' + 1) := by
                    rw [Nat.div_div_eq_div_mul, pow_succ']
                  have hadd : a0 + 1 + d' = a0 + (d' + 1) := by omega
                  dsimp only at h1 ⊢
                  intro hne
                  rcases h1 (by simpa [hdiv] using hne) with hleft | ⟨hs1, hs2, hs3⟩
                  · left; simpa [hadd] using hleft
                  · right
                    rw [hdiv] at hs1 hs2 hs3
                    refine ⟨hs1, hs2, ?_⟩
                    intro h0
                    rcases hs3 h0 with ⟨nw', hnw', hnw'_eq⟩
                    refine ⟨nw', ?_, by simpa [hadd] using hnw'_eq⟩
                    simp only [streamToList, blkToList, List.cons_append, List.mem_cons] at hnw' ⊢
                    exact Or.inr hnw'
        · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or] at hfail
          simp only [Bool.and_eq_true, Nat.beq_eq] at hboth
          have hokS : okSink = true := by
            cases hc : okSink with
            | false => exact (hfail.1 hc).elim
            | true => rfl
          have hokR : okSrc = true := by
            cases hc : okSrc with
            | false => exact (hfail.2 hc).elim
            | true => rfl
          rcases ih (a0 + 1) (info / 256) rs ns h with ⟨hsub, hrest⟩
          refine ⟨hsub, ?_⟩
          intro d hd
          cases d with
          | zero =>
            dsimp only
            simp only [pow_zero, Nat.div_one, add_zero]
            intro _
            right
            refine ⟨?_, ?_, fun h0 => (hboth h0).elim⟩
            · intro ⟨h1, h2⟩
              have hc : (!Nat.beq pu 0 && Nat.beq (pu % 2) 1) = true := by
                simp [nat_beq_false_iff, h1, h2]
              simp only [okSink, hc, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
                nat_beq_false_iff, Nat.ble_eq] at hokS
              exact ⟨hokS.1, by omega⟩
            · intro ⟨h1, h2⟩
              have hc : (!Nat.beq pv 0 && Nat.beq (pv % 2) 0) = true := by
                simp [pv, nat_beq_false_iff, h1, h2]
              simp only [okSrc, hc, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
                nat_beq_false_iff, Nat.ble_eq] at hokR
              exact ⟨hokR.1, by omega⟩
          | succ d' =>
            have h1 := hrest d' (by omega)
            have hdiv : info / 256 / 256 ^ d' = info / 256 ^ (d' + 1) := by
              rw [Nat.div_div_eq_div_mul, pow_succ']
            have hadd : a0 + 1 + d' = a0 + (d' + 1) := by omega
            simpa [hdiv, hadd] using h1

-- Property of skipLtB: skips ONLY elements with e / 256 < target!
private lemma skipLtB_sound (bB target fuel : Nat) (bs : PStream) :
    (∀ e ∈ streamToList bB (skipLtB bB target fuel bs), e ∈ streamToList bB bs) ∧
    (∀ e ∈ streamToList bB bs, target ≤ e / 256 → e ∈ streamToList bB (skipLtB bB target fuel bs)) ∧
    ((streamToList bB bs).Pairwise (fun a b => a / 256 < b / 256) →
      (streamToList bB (skipLtB bB target fuel bs)).Pairwise (fun a b => a / 256 < b / 256)) := by
  induction fuel generalizing bs with
  | zero => exact ⟨fun e h => h, fun e h _ => h, fun h => h⟩
  | succ f ih =>
    cases bs with
    | nil => exact ⟨fun e h => h, fun e h _ => h, fun h => h⟩
    | cons hd tl =>
      rcases hd with ⟨k, x⟩
      cases k with
      | zero =>
        simp only [skipLtB]
        rcases ih tl with ⟨hsub, hkeep, hpw⟩
        refine ⟨?_, ?_, ?_⟩
        · intro e he; simpa [streamToList, blkToList] using hsub e he
        · intro e he hge; exact hkeep e (by simpa [streamToList, blkToList] using he) hge
        · intro h; exact hpw (by simpa [streamToList, blkToList] using h)
      | succ k' =>
        cases k' with
        | zero =>
          change (∀ e ∈ streamToList bB (skipLtB bB target (f + 1) ((1, x) :: tl)),
                   e ∈ streamToList bB ((1, x) :: tl)) ∧
                 (∀ e ∈ streamToList bB ((1, x) :: tl), target ≤ e / 256 →
                   e ∈ streamToList bB (skipLtB bB target (f + 1) ((1, x) :: tl))) ∧
                 ((streamToList bB ((1, x) :: tl)).Pairwise (fun a b => a / 256 < b / 256) →
                   (streamToList bB (skipLtB bB target (f + 1) ((1, x) :: tl))).Pairwise (fun a b => a / 256 < b / 256))
          simp only [skipLtB]
          split_ifs with hlt
          · simp only [Nat.ble_eq, nat_add_eq, nat_div_eq, nat_mod_eq] at hlt
            rcases ih tl with ⟨hsub, hkeep, hpw⟩
            refine ⟨?_, ?_, ?_⟩
            · intro e he
              simp only [streamToList, blkToList, List.cons_append, List.nil_append, List.mem_cons]
              exact Or.inr (hsub e he)
            · intro e he hge
              simp only [streamToList, blkToList, List.cons_append, List.nil_append, List.mem_cons] at he
              rcases he with rfl | htl
              · omega
              · exact hkeep e htl hge
            · intro h
              simp only [streamToList, blkToList, List.cons_append, List.nil_append] at h
              exact hpw h.tail
          · exact ⟨fun e h => h, fun e h _ => h, fun h => h⟩
        | succ m =>
          simp only [skipLtB]
          split_ifs with hlt
          · simp only [Nat.ble_eq, nat_add_eq, nat_div_eq, nat_mod_eq] at hlt
            rcases ih ((m + 1, Nat.div x bB) :: tl) with ⟨hsub, hkeep, hpw⟩
            refine ⟨?_, ?_, ?_⟩
            · intro e he
              have h1 := hsub e he
              simp only [streamToList, blkToList, nat_div_eq, List.cons_append, List.mem_cons] at h1 ⊢
              exact Or.inr h1
            · intro e he hge
              simp only [streamToList, blkToList, List.cons_append, List.mem_cons] at he
              rcases he with rfl | htl
              · omega
              · apply hkeep e
                · simpa [streamToList, blkToList, nat_div_eq] using htl
                · exact hge
            · intro h
              simp only [streamToList, blkToList, List.cons_append] at h
              apply hpw
              simpa [streamToList, blkToList, nat_div_eq] using h.tail
          · exact ⟨fun e h => h, fun e h _ => h, fun h => h⟩

-- Soundness of mergeBlk and mergeStream!
private def EdgeOK (W c pow6W bN : Nat) (Bnext_c : PStream) (suf pu info : Nat) : Prop :=
  ∀ a < 6,
    let code := (info / 256 ^ a) % 256
    code ≠ 0 →
    let pv := code - 1
    let w := c * pow6W + (suf * 6 + a)
    (∃ qrev qlen off bnd, qrev.length = qlen ∧ l1List (convList qrev.reverse P_coeffs) ≤ bnd ∧
      off + qlen ≤ W + 1 ∧ (bnd < dotBase6Rev qrev (w / 6 ^ (W + 1 - off - qlen)) ∨
        dotBase6Rev qrev (w / 6 ^ (W + 1 - off - qlen)) < -bnd)) ∨
    ((pu ≠ 0 ∧ pu % 2 = 1 → pv ≠ 0 ∧ (pv - 1) / 2 < (pu - 1) / 2) ∧
     (pv ≠ 0 ∧ pv % 2 = 0 → pu ≠ 0 ∧ (pu - 1) / 2 < (pv - 1) / 2) ∧
     (pu = 0 ∧ pv = 0 → ∃ nw ∈ streamToList bN Bnext_c, nw / 256 = suf * 6 + a))

private def popHead (bm' bx bB : Nat) (btl : PStream) : PStream :=
  match bm' with | 0 => btl | _ => (bm', bx / bB) :: btl

private lemma mergeBlk_sound (W c pow6W bPref bB bR bN : Nat) (qTree : QTree)
    (hQ : checkQTree qTree = true)
    (k px : Nat) (bs rs ns bs' rs' ns' : PStream)
    (hppw : (blkToList bPref k px).Pairwise (fun a b => a / 2 ^ 48 < b / 2 ^ 48))
    (hbpw : (streamToList bB bs).Pairwise (fun a b => a / 256 < b / 256))
    (h : mergeBlk W c pow6W bPref bB bR bN qTree k px bs rs ns = some (bs', rs', ns')) :
    (∀ e ∈ streamToList bB bs', e ∈ streamToList bB bs) ∧
    (streamToList bB bs').Pairwise (fun a b => a / 256 < b / 256) ∧
    (∀ e ∈ streamToList bN ns', e ∈ streamToList bN ns) ∧
    (∀ e ∈ streamToList bB bs,
      (∀ pe ∈ blkToList bPref k px, pe / 2 ^ 48 < e / 256) → e ∈ streamToList bB bs') ∧
    (∀ pe ∈ blkToList bPref k px, ∀ be ∈ streamToList bB bs,
      pe / 2 ^ 48 = be / 256 → EdgeOK W c pow6W bN ns (be / 256) (be % 256) (pe % 2 ^ 48)) := by
  induction k generalizing px bs rs ns with
  | zero =>
    simp only [mergeBlk, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, rfl⟩
    exact ⟨fun e h => h, hbpw, fun e h => h, fun e h _ => h, fun pe hpe => by simp [blkToList] at hpe⟩
  | succ m ih =>
    have hP48 : P48 = 2 ^ 48 := rfl
    simp only [mergeBlk, nat_add_eq, nat_div_eq, nat_mod_eq, hP48] at h
    simp only [blkToList, List.pairwise_cons] at hppw
    rcases hppw with ⟨hppw_hd, hppw_tl⟩
    set item := px % bPref
    set pref := item / 2 ^ 48
    set info := item % 2 ^ 48
    set bs1 := skipLtB bB pref 32 bs
    have hsk_all := skipLtB_sound bB pref 32 bs
    have hsk_sub : ∀ e ∈ streamToList bB bs1, e ∈ streamToList bB bs := hsk_all.1
    have hsk_keep : ∀ e ∈ streamToList bB bs, pref ≤ e / 256 → e ∈ streamToList bB bs1 := hsk_all.2.1
    have hbpw1 : (streamToList bB bs1).Pairwise (fun a b => a / 256 < b / 256) := hsk_all.2.2 hbpw
    cases hbs1 : bs1 with
    | nil =>
      rw [hbs1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _, rfl⟩
      have hbs1_nil : streamToList bB bs1 = [] := by rw [hbs1]; rfl
      refine ⟨fun e he => by simp [streamToList] at he, by simp [streamToList], fun e he => he, ?_, ?_⟩
      · intro e he hgt
        have h1 : pref < e / 256 := hgt item (by simp [blkToList, item])
        have h2 := hsk_keep e he (by omega)
        rw [hbs1_nil] at h2; simp at h2
      · intro pe hpe be hbe heq
        simp only [blkToList, List.mem_cons] at hpe
        rcases hpe with rfl | hpe
        · have h2 := hsk_keep be hbe (by omega)
          rw [hbs1_nil] at h2; simp at h2
        · have hlt_pe : pref < pe / 2 ^ 48 := hppw_hd pe hpe
          have h2 := hsk_keep be hbe (by omega)
          rw [hbs1_nil] at h2; simp at h2
    | cons bhd btl =>
      rcases bhd with ⟨bm, bx⟩
      cases bm with
      | zero => rw [hbs1] at h; simp at h
      | succ bm' =>
        rw [hbs1] at h; dsimp only at h
        set be := bx % bB
        have hbe_head : streamToList bB bs1 = be :: streamToList bB (popHead bm' bx bB btl) := by
          rw [hbs1]
          cases bm' with
          | zero => simp [popHead, streamToList, blkToList, be]
          | succ bm'' => simp [popHead, streamToList, blkToList, be]
        split_ifs at h with heq hlt
        · simp only [Nat.beq_eq] at heq
          cases hcd : checkDigits W c pref (be % 256) pow6W bR bN qTree 6 0 info rs ns with
          | none => rw [hcd] at h; simp at h
          | some rns =>
            rcases rns with ⟨rs1, ns1⟩
            rw [hcd] at h; dsimp only at h
            change mergeBlk W c pow6W bPref bB bR bN qTree m (px / bPref) (popHead bm' bx bB btl) rs1 ns1 = some (bs', rs', ns') at h
            rcases checkDigits_sound W c pref (be % 256) pow6W bR bN qTree hQ 6 0 info rs ns rs1 ns1 hcd with
              ⟨hnsub1, hedge0⟩
            have hbpw_pop : (streamToList bB (popHead bm' bx bB btl)).Pairwise (fun a b => a / 256 < b / 256) := by
              rw [hbe_head] at hbpw1; exact hbpw1.tail
            rcases ih (px / bPref) (popHead bm' bx bB btl) rs1 ns1 hppw_tl hbpw_pop h with
              ⟨hbsub2, hbpw2, hnsub2, hbkeep2, hrest⟩
            refine ⟨?_, hbpw2, ?_, ?_, ?_⟩
            · intro e he
              have h1 := hbsub2 e he
              exact hsk_sub e (by rw [hbe_head]; exact List.mem_cons_of_mem _ h1)
            · intro e he; exact hnsub1 e (hnsub2 e he)
            · intro e he hgt
              have hgt0 : pref < e / 256 := hgt item (by simp [blkToList, item])
              have h1 := hsk_keep e he (by omega)
              rw [hbe_head, List.mem_cons] at h1
              rcases h1 with rfl | htl
              · omega
              · exact hbkeep2 e htl (fun pe hpe => hgt pe (by simp [blkToList, hpe]))
            · intro pe hpe be' hbe' hpeq
              simp only [blkToList, List.mem_cons] at hpe
              rcases hpe with rfl | hpe
              · have h1 := hsk_keep be' hbe' (by omega)
                rw [hbe_head, List.mem_cons] at h1
                rcases h1 with rfl | htl
                · unfold EdgeOK
                  intro a ha
                  dsimp only
                  intro hne
                  have h2 := hedge0 a ha
                  dsimp only at h2
                  simpa [heq, zero_add, info, item] using h2 hne
                · exfalso
                  rw [hbe_head, List.pairwise_cons] at hbpw1
                  have hlt' := hbpw1.1 be' htl
                  omega
              · have hlt_pe : pref < pe / 2 ^ 48 := hppw_hd pe hpe
                have h1 := hsk_keep be' hbe' (by omega)
                rw [hbe_head, List.mem_cons] at h1
                rcases h1 with rfl | htl
                · omega
                · have h2 := hrest pe hpe be' htl hpeq
                  unfold EdgeOK at h2 ⊢
                  intro a ha
                  dsimp only
                  intro hne
                  have h2' := h2 a ha
                  dsimp only at h2'
                  rcases h2' hne with hl | ⟨hs1, hs2, hs3⟩
                  · left; exact hl
                  · right
                    refine ⟨hs1, hs2, ?_⟩
                    intro h0
                    rcases hs3 h0 with ⟨nw, hnw, hnw_eq⟩
                    exact ⟨nw, hnsub1 nw hnw, hnw_eq⟩
        · simp only [Nat.beq_eq] at heq
          simp only [Nat.ble_eq] at hlt
          have hbpw_same : (streamToList bB ((bm' + 1, bx) :: btl)).Pairwise (fun a b => a / 256 < b / 256) := by
            rwa [← hbs1]
          rcases ih (px / bPref) ((bm' + 1, bx) :: btl) rs ns hppw_tl hbpw_same h with
            ⟨hbsub2, hbpw2, hnsub2, hbkeep2, hrest⟩
          refine ⟨fun e he => hsk_sub e (by rw [hbs1]; exact hbsub2 e he), hbpw2, hnsub2, ?_, ?_⟩
          · intro e he hgt
            have hgt0 : pref < e / 256 := hgt item (by simp [blkToList, item])
            exact hbkeep2 e (by rw [← hbs1]; exact hsk_keep e he (by omega))
              (fun pe hpe => hgt pe (by simp [blkToList, hpe]))
          · intro pe hpe be' hbe' hpeq
            simp only [blkToList, List.mem_cons] at hpe
            rcases hpe with rfl | hpe
            · exfalso
              have h1 := hsk_keep be' hbe' (by omega)
              rw [hbe_head, List.mem_cons] at h1
              rcases h1 with rfl | htl
              · omega
              · rw [hbe_head, List.pairwise_cons] at hbpw1
                have hlt' := hbpw1.1 be' htl
                omega
            · have hlt_pe : pref < pe / 2 ^ 48 := hppw_hd pe hpe
              exact hrest pe hpe be' (by rw [← hbs1]; exact hsk_keep be' hbe' (by omega)) hpeq

private lemma mergeStream_sound (W c pow6W bPref bB bR bN : Nat) (qTree : QTree)
    (hQ : checkQTree qTree = true)
    (ps bs rs ns : PStream)
    (hppw : (streamToList bPref ps).Pairwise (fun a b => a / 2 ^ 48 < b / 2 ^ 48))
    (hbpw : (streamToList bB bs).Pairwise (fun a b => a / 256 < b / 256))
    (h : mergeStream W c pow6W bPref bB bR bN qTree ps bs rs ns = true) :
    ∀ pe ∈ streamToList bPref ps, ∀ be ∈ streamToList bB bs,
      pe / 2 ^ 48 = be / 256 → EdgeOK W c pow6W bN ns (be / 256) (be % 256) (pe % 2 ^ 48) := by
  induction ps generalizing bs rs ns with
  | nil => intro pe hpe; simp [streamToList] at hpe
  | cons hd tl ih =>
    rcases hd with ⟨n, px⟩
    simp only [mergeStream] at h
    simp only [streamToList, List.pairwise_append] at hppw
    rcases hppw with ⟨hppw_hd, hppw_tl, hppw_cross⟩
    cases hblk : mergeBlk W c pow6W bPref bB bR bN qTree n px bs rs ns with
    | none => rw [hblk] at h; simp at h
    | some triple =>
      rcases triple with ⟨bs', rs', ns'⟩
      rw [hblk] at h
      rcases mergeBlk_sound W c pow6W bPref bB bR bN qTree hQ n px bs rs ns bs' rs' ns'
        hppw_hd hbpw hblk with ⟨hbsub, hbpw', hnsub, hbkeep, hcur⟩
      have htl := ih bs' rs' ns' hppw_tl hbpw' h
      intro pe hpe be hbe heq
      simp only [streamToList, List.mem_append] at hpe
      rcases hpe with h1 | h2
      · exact hcur pe h1 be hbe heq
      · have hgt : ∀ pe0 ∈ blkToList bPref n px, pe0 / 2 ^ 48 < be / 256 := by
          intro pe0 hpe0; have := hppw_cross pe0 hpe0 pe h2; omega
        have hbe' := hbkeep be hbe hgt
        have h3 := htl pe h2 be hbe' heq
        unfold EdgeOK at h3 ⊢
        intro a ha
        dsimp only
        intro hne
        have h3' := h3 a ha
        dsimp only at h3'
        rcases h3' hne with hl | ⟨hs1, hs2, hs3⟩
        · left; exact hl
        · right
          refine ⟨hs1, hs2, ?_⟩
          intro h0
          rcases hs3 h0 with ⟨nw, hnw, hnw_eq⟩
          exact ⟨nw, hnsub nw hnw, hnw_eq⟩

lemma layer_step_sound (W bPref bB bR bN : Nat) (hW : 1 ≤ W) (qTree : QTree)
    (prefS : PStream) (B R Bnext : Fin 6 → PStream)
    (hcheck : checkLayer W (6 ^ (W - 1)) (6 ^ W) bPref bB bR bN qTree prefS B R Bnext = true)
    (hEx : ∃ seq : ℕ → Fin 6, ValidSeq seq ∧ ∀ k, inLayer W bB B (subwordBase6 seq k W)) :
    ∃ seq' : ℕ → Fin 6, ValidSeq seq' ∧ ∀ k, inLayer (W + 1) bN Bnext (subwordBase6 seq' k (W + 1)) := by
  rcases hEx with ⟨seq, hvalid, hin⟩
  unfold checkLayer at hcheck
  simp only [Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hQ, hstrictP⟩, hprefAll⟩,
    hs0⟩, hm0⟩, hs1⟩, hm1⟩, hs2⟩, hm2⟩, hs3⟩, hm3⟩, hs4⟩, hm4⟩, hs5⟩, hm5⟩
  have hP48 : P48 = 2 ^ 48 := rfl
  rw [hP48] at hstrictP
  have hppw : (streamToList bPref prefS).Pairwise (fun a b => a / 2 ^ 48 < b / 2 ^ 48) :=
    (checkStrict1_sound bPref (2 ^ 48) prefS 0 hstrictP).2
  have hpref_all := checkPrefAll_sound (6 ^ (W - 1)) bB bPref B prefS hprefAll
  have hmerge_all : ∀ c : Fin 6, ∀ pe ∈ streamToList bPref prefS, ∀ be ∈ streamToList bB (B c),
      pe / 2 ^ 48 = be / 256 → EdgeOK W c.val (6 ^ W) bN (Bnext c) (be / 256) (be % 256) (pe % 2 ^ 48) := by
    intro c
    fin_cases c
    · exact mergeStream_sound W 0 (6 ^ W) bPref bB bR bN qTree hQ prefS (B 0) (R 0) (Bnext 0)
        hppw (checkStrict1_sound bB 256 (B 0) 0 hs0).2 hm0
    · exact mergeStream_sound W 1 (6 ^ W) bPref bB bR bN qTree hQ prefS (B 1) (R 1) (Bnext 1)
        hppw (checkStrict1_sound bB 256 (B 1) 0 hs1).2 hm1
    · exact mergeStream_sound W 2 (6 ^ W) bPref bB bR bN qTree hQ prefS (B 2) (R 2) (Bnext 2)
        hppw (checkStrict1_sound bB 256 (B 2) 0 hs2).2 hm2
    · exact mergeStream_sound W 3 (6 ^ W) bPref bB bR bN qTree hQ prefS (B 3) (R 3) (Bnext 3)
        hppw (checkStrict1_sound bB 256 (B 3) 0 hs3).2 hm3
    · exact mergeStream_sound W 4 (6 ^ W) bPref bB bR bN qTree hQ prefS (B 4) (R 4) (Bnext 4)
        hppw (checkStrict1_sound bB 256 (B 4) 0 hs4).2 hm4
    · exact mergeStream_sound W 5 (6 ^ W) bPref bB bR bN qTree hQ prefS (B 5) (R 5) (Bnext 5)
        hppw (checkStrict1_sound bB 256 (B 5) 0 hs5).2 hm5
  -- For every k : ℕ, extract the unique (c_k, suf_k, pu_k, pe_k)!
  have hstep_k : ∀ k : ℕ, ∃ c : Fin 6, ∃ suf pu pe : Nat,
      suf < 6 ^ (W - 1) ∧ pu < 255 ∧
      subwordBase6 seq k W = c.val * 6 ^ (W - 1) + suf ∧
      suf * 256 + pu ∈ streamToList bB (B c) ∧
      pe ∈ streamToList bPref prefS ∧
      pe / 2 ^ 48 = subwordBase6 seq k W / 6 ∧
      ((pe % 2 ^ 48) / 256 ^ (subwordBase6 seq k W % 6)) % 256 = pu + 1 := by
    intro k
    rcases hin k with ⟨c, suf, pu, hsuf, hpu256, heq, hmem⟩
    rcases hpref_all c (suf * 256 + pu) hmem with ⟨hsuf', hpu', pe, hpe, hpe_div, hpe_mod⟩
    have hdiv256 : (suf * 256 + pu) / 256 = suf := by omega
    have hmod256 : (suf * 256 + pu) % 256 = pu := by omega
    rw [hdiv256] at hpe_div hpe_mod
    rw [hmod256] at hpe_mod hpu'
    rw [← heq] at hpe_div hpe_mod
    exact ⟨c, suf, pu, pe, hsuf, hpu', heq, hmem, hpe, hpe_div, hpe_mod⟩
  have hpeel_ex : ∀ k : ℕ, ∃ pu : ℕ, pu < 255 ∧
      ∃ c : Fin 6, ∃ suf pe : ℕ,
        suf < 6 ^ (W - 1) ∧
        subwordBase6 seq k W = c.val * 6 ^ (W - 1) + suf ∧
        suf * 256 + pu ∈ streamToList bB (B c) ∧
        pe ∈ streamToList bPref prefS ∧
        pe / 2 ^ 48 = subwordBase6 seq k W / 6 ∧
        ((pe % 2 ^ 48) / 256 ^ (subwordBase6 seq k W % 6)) % 256 = pu + 1 := by
    intro k
    rcases hstep_k k with ⟨c, suf, pu, pe, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨pu, h2, c, suf, pe, h1, h3, h4, h5, h6, h7⟩
  let pVal (k : ℕ) : ℕ := Classical.choose (hpeel_ex k)
  -- Transition lemma between k and k + 1!
  have htrans : ∀ k : ℕ,
      (pVal k ≠ 0 ∧ pVal k % 2 = 1 → pVal (k + 1) ≠ 0 ∧ (pVal (k + 1) - 1) / 2 < (pVal k - 1) / 2) ∧
      (pVal (k + 1) ≠ 0 ∧ pVal (k + 1) % 2 = 0 → pVal k ≠ 0 ∧ (pVal k - 1) / 2 < (pVal (k + 1) - 1) / 2) ∧
      (pVal k = 0 ∧ pVal (k + 1) = 0 → inLayer (W + 1) bN Bnext (subwordBase6 seq k (W + 1))) := by
    intro k
    rcases Classical.choose_spec (hpeel_ex k) with ⟨hpu_lt, c1, suf1, pe1, hsuf1, hsub1, hmem1, _, _, _⟩
    rcases Classical.choose_spec (hpeel_ex (k + 1)) with ⟨hpv_lt, c2, suf2, pe2, hsuf2, hsub2, hmem2, hpe2_mem, hpe2_div, hpe2_mod⟩
    -- Notice: subwordBase6 seq (k + 1) W / 6 = subwordBase6 seq (k + 1) (W - 1) = suf1!!
    have hw_shift : subwordBase6 seq k W = (seq k).val * 6 ^ (W - 1) + subwordBase6 seq (k + 1) (W - 1) := by
      have h1 := subwordBase6_shift seq k (W - 1)
      rwa [show W - 1 + 1 = W by omega] at h1
    have hlt_sub : subwordBase6 seq (k + 1) (W - 1) < 6 ^ (W - 1) := subwordBase6_lt seq (k + 1) (W - 1)
    have hsuf1_eq : suf1 = subwordBase6 seq (k + 1) (W - 1) := by
      have h1 : subwordBase6 seq k W % 6 ^ (W - 1) = suf1 := by
        rw [hsub1, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hsuf1]
      have h2 : subwordBase6 seq k W % 6 ^ (W - 1) = subwordBase6 seq (k + 1) (W - 1) := by
        rw [hw_shift, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_sub]
      omega
    have hc1_eq : c1 = seq k := by
      apply Fin.ext
      have h1 : subwordBase6 seq k W / 6 ^ (W - 1) = c1.val := by
        rw [hsub1, mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hsuf1, add_zero]
      have h2 : subwordBase6 seq k W / 6 ^ (W - 1) = (seq k).val := by
        rw [hw_shift, mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt_sub, add_zero]
      omega
    have hdiv_eq : subwordBase6 seq (k + 1) W / 6 = suf1 := by
      have h1 := subwordBase6_div6 seq (k + 1) (W - 1)
      rw [show W - 1 + 1 = W by omega] at h1
      omega
    have hmod_eq : subwordBase6 seq (k + 1) W % 6 = (seq (k + W)).val := by
      have h1 := subwordBase6_mod6 seq (k + 1) (W - 1)
      rw [show W - 1 + 1 = W by omega, show k + 1 + (W - 1) = k + W by omega] at h1
      exact h1
    change pVal k < 255 at hpu_lt
    have hbe_div : (suf1 * 256 + pVal k) / 256 = suf1 := by omega
    have hbe_mod : (suf1 * 256 + pVal k) % 256 = pVal k := by omega
    have hedge := hmerge_all c1 pe2 hpe2_mem (suf1 * 256 + pVal k) hmem1 (by rw [hpe2_div, hdiv_eq, hbe_div])
    rw [hbe_div, hbe_mod] at hedge
    have ha_lt : (seq (k + W)).val < 6 := (seq (k + W)).isLt
    have hcode_eq : (pe2 % 2 ^ 48 / 256 ^ (seq (k + W)).val) % 256 = pVal (k + 1) + 1 := by
      rw [← hmod_eq]; exact hpe2_mod
    have hres := hedge (seq (k + W)).val ha_lt (by rw [hcode_eq]; omega)
    rw [hcode_eq, show pVal (k + 1) + 1 - 1 = pVal (k + 1) by omega] at hres
    -- Eliminate left (Farkas contradiction) using ValidSeq!
    have hw_eq : c1.val * 6 ^ W + (suf1 * 6 + (seq (k + W)).val) = subwordBase6 seq k (W + 1) := by
      rw [subwordBase6_shift, hc1_eq, hsuf1_eq]
      have h1 : subwordBase6 seq (k + 1) (W - 1) * 6 + (seq (k + W)).val = subwordBase6 seq (k + 1) W := by
        have h2 : subwordBase6 seq (k + 1) (W - 1 + 1) =
            subwordBase6 seq (k + 1) (W - 1) * 6 + (seq (k + 1 + (W - 1))).val := rfl
        rw [show W - 1 + 1 = W by omega, show k + 1 + (W - 1) = k + W by omega] at h2
        exact h2.symm
      rw [h1]
    rcases hres with ⟨qrev, qlen, off, bnd, hqlen, hqbnd, hoff, hviol⟩ | ⟨hs1, hs2, hs3⟩
    · exfalso
      rw [hw_eq, ← hqlen] at hviol
      rw [dotBase6Rev_subword seq k off (W + 1) qrev (by omega)] at hviol
      have hv := hvalid (k + off) qrev.reverse
      have habs := abs_le.mp hv
      have h1 : bnd < dotList qrev.reverse (fun i => letterVal (seq (k + off + i))) ∨
          dotList qrev.reverse (fun i => letterVal (seq (k + off + i))) < -bnd := hviol
      omega
    · refine ⟨hs1, hs2, ?_⟩
      intro h0
      rcases hs3 h0 with ⟨nw, hnw_mem, hnw_div⟩
      refine ⟨c1, suf1 * 6 + (seq (k + W)).val, nw % 256, ?_, Nat.mod_lt nw (by omega), ?_, ?_⟩
      · simp only [Nat.add_sub_cancel]; rw [show 6 ^ W = 6 ^ (W - 1) * 6 by
          conv_lhs => rw [show W = W - 1 + 1 by omega, pow_succ]]
        omega
      · simp only [Nat.add_sub_cancel]; exact hw_eq.symm
      · have hnw_eq : (suf1 * 6 + (seq (k + W)).val) * 256 + nw % 256 = nw := by
          rw [← hnw_div]; omega
        rw [hnw_eq]; exact hnw_mem
  -- Peeling induction: rank k = if pVal k = 0 then 128 else (pVal k - 1) / 2!
  let rank (k : ℕ) : ℕ := if pVal k = 0 then 128 else (pVal k - 1) / 2
  have hpeel_ind : ∀ t ≤ 128, ∀ k ≥ t, rank k ≥ t := by
    intro t
    induction t with
    | zero => intro _ k _; omega
    | succ m ih =>
      intro hm k hk
      have hkm : rank k ≥ m := ih (by omega) k (by omega)
      by_cases hgt : rank k ≥ m + 1
      · exact hgt
      · exfalso
        have heq : rank k = m := by omega
        have hp_ne : pVal k ≠ 0 := by
          intro h0; simp only [rank, h0, ↓reduceIte] at heq; omega
        have hp_lt : pVal k < 255 := (Classical.choose_spec (hpeel_ex k)).1
        have hdiv_m : (pVal k - 1) / 2 = m := by
          simp only [rank, hp_ne, ↓reduceIte] at heq; exact heq
        by_cases hodd : pVal k % 2 = 1
        · have h1 := (htrans k).1 ⟨hp_ne, hodd⟩
          have h2 : rank (k + 1) ≥ m := ih (by omega) (k + 1) (by omega)
          simp only [rank, h1.1, ↓reduceIte] at h2
          omega
        · have heven : pVal k % 2 = 0 := by omega
          have h1 := (htrans (k - 1)).2.1 (by rw [show k - 1 + 1 = k by omega]; exact ⟨hp_ne, heven⟩)
          rw [show k - 1 + 1 = k by omega] at h1
          have h2 : rank (k - 1) ≥ m := ih (by omega) (k - 1) (by omega)
          simp only [rank, h1.1, ↓reduceIte] at h2
          omega
  -- Shift by 128: for all k, pVal (k + 128) = 0!
  refine ⟨fun k => seq (k + 128), validSeq_shift hvalid 128, ?_⟩
  intro k
  have hr1 : rank (k + 128) ≥ 128 := hpeel_ind 128 (le_refl _) (k + 128) (by omega)
  have hr2 : rank (k + 128 + 1) ≥ 128 := hpeel_ind 128 (le_refl _) (k + 128 + 1) (by omega)
  have hp1_lt : pVal (k + 128) < 255 := (Classical.choose_spec (hpeel_ex (k + 128))).1
  have hp2_lt : pVal (k + 128 + 1) < 255 := (Classical.choose_spec (hpeel_ex (k + 128 + 1))).1
  have hp1 : pVal (k + 128) = 0 := by
    by_contra hne; simp only [rank, hne, ↓reduceIte] at hr1; omega
  have hp2 : pVal (k + 128 + 1) = 0 := by
    by_contra hne; simp only [rank, hne, ↓reduceIte] at hr2; omega
  have hsub_sh : subwordBase6 (fun j => seq (j + 128)) k (W + 1) = subwordBase6 seq (k + 128) (W + 1) := by
    suffices ∀ m, subwordBase6 (fun j => seq (j + 128)) k m = subwordBase6 seq (k + 128) m from this (W + 1)
    intro m
    induction m with
    | zero => rfl
    | succ n ih =>
      simp only [subwordBase6, ih]
      rw [show k + n + 128 = k + 128 + n by omega]
  rw [hsub_sh]
  exact (htrans (k + 128)).2.2 ⟨hp1, hp2⟩

lemma base_layer1 (B1 : Fin 6 → PStream) (hB1 : ∀ c : Fin 6, B1 c = [(1, 0)])
    (seq : ℕ → Fin 6) : ∀ k, inLayer 1 (2 ^ 16) B1 (subwordBase6 seq k 1) := by
  intro k
  refine ⟨seq k, 0, 0, by simp, by omega, ?_, ?_⟩
  · simp [subwordBase6]
  · rw [hB1 (seq k)]
    simp [streamToList, blkToList]

lemma final_empty_false (W bB : Nat) (Bempty : Fin 6 → PStream)
    (hE : ∀ c : Fin 6, Bempty c = [])
    (hEx : ∃ seq : ℕ → Fin 6, ValidSeq seq ∧ ∀ k, inLayer W bB Bempty (subwordBase6 seq k W)) :
    False := by
  rcases hEx with ⟨seq, _, hin⟩
  rcases hin 0 with ⟨c, suf, pu, _, _, _, hmem⟩
  rw [hE c] at hmem
  simp [streamToList] at hmem

end Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4
