import Mathlib.NumberTheory.Height.NumberField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Conjectures.Erdos.Ms19ProjectiveFiber
import Conjectures.Erdos.Ms19FieldInterpolation

open scoped BigOperators

namespace Conjectures.Erdos.Ms19HighEndpointsAux

lemma linear_pow_natDegree_le {K : Type*} [Field K] (a b : K) (m : ℕ) :
    ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ m).natDegree ≤ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    omega

lemma linear_pow_coeff_top {K : Type*} [Field K] (a b : K) (m : ℕ) :
    ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ m).coeff m = a ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have h1 : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (linear_pow_natDegree_le a b k) h1, ih]
    simp

end Conjectures.Erdos.Ms19HighEndpointsAux

theorem Conjectures.Erdos.Ms19HighEndpoints : (by
  classical
  exact
  ∀ d : ℕ, 2 ≤ d →
  ∀ (K : Type) [Field K] [NumberField K],
  let C := Fin 2 × Fin (d+1) → K
  let lift : Option K → Fin 2 → K := fun x => Option.elim x ![1,0] (fun z => ![z,1])
  let proj := fun v : Fin 2 → K => if v 1 = 0 then (none : Option K) else some (v 0 / v 1)
  let eval := fun (A : C) (v : Fin 2 → K) (i : Fin 2) =>
    ∑ j : Fin (d+1), A (i,j) * v 0 ^ j.val * v 1 ^ (d-j.val)
  let good := fun A : C => ∀ x y : AlgebraicClosure K, x ≠ 0 ∨ y ≠ 0 →
    ∃ i : Fin 2, (∑ j : Fin (d+1), algebraMap K (AlgebraicClosure K) (A (i,j)) *
      x ^ j.val * y ^ (d-j.val)) ≠ 0
  let act := fun (A : C) (x : Option K) => proj (eval A (lift x))
  let h := fun x : Option K => Height.logHeight (lift x) / (Module.finrank ℚ K : ℝ)
  let ht := fun A : C => Height.logHeight A / (Module.finrank ℚ K : ℝ)
  ∀ F : C, good F →
  let f := act F
  let H := 1 + sInf {r : ℝ | ∃ G : C, good G ∧ ht G = r ∧
    ∃ M : Matrix (Fin 2) (Fin 2) K, M.det ≠ 0 ∧
    ∀ x : Option K, act G (proj (M.mulVec (lift x))) = proj (M.mulVec (lift (f x)))}
  2 * (1 + Real.log ((2*d+1).factorial : ℝ)) < H →
    ∀ S : Finset (Option K), 4*d ≤ S.card →
    let T := S ∪ S.image f
    ∀ M : Matrix (Fin 2) (Fin 2) K, M.det ≠ 0 →
    let high := T.filter fun x => H / (2 * (2*(d : ℝ)+1) * (d+1)) ≤ h (proj (M.mulVec (lift x)))
    T.card ≤ 4 * (d+1) * high.card) := by
  classical
  intro d hd K _ _ C lift proj eval good act h ht F hF f H hH S hS_card T M hM high
  let N : Matrix (Fin 2) (Fin 2) K := M⁻¹
  have hMN : M * N = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
  have hNM : N * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)
  let L0 : Polynomial K := Polynomial.C (N 0 0) * Polynomial.X + Polynomial.C (N 0 1)
  let L1 : Polynomial K := Polynomial.C (N 1 0) * Polynomial.X + Polynomial.C (N 1 1)
  let P (r : Fin 2) : Polynomial K :=
    ∑ j : Fin (d + 1), Polynomial.C (F (r, j)) * L0 ^ j.val * L1 ^ (d - j.val)
  let Q (i : Fin 2) : Polynomial K := Polynomial.C (M i 0) * P 0 + Polynomial.C (M i 1) * P 1
  let G : C := fun p => (Q p.1).coeff p.2.val
  have hP_deg : ∀ r : Fin 2, (P r).natDegree ≤ d := by
    intro r
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : (Polynomial.C (F (r, j)) * L0 ^ j.val).natDegree ≤ j.val :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        (Conjectures.Erdos.Ms19HighEndpointsAux.linear_pow_natDegree_le _ _ _)
    have h2 : (L1 ^ (d - j.val)).natDegree ≤ d - j.val :=
      Conjectures.Erdos.Ms19HighEndpointsAux.linear_pow_natDegree_le _ _ _
    have hj : j.val ≤ d := Nat.le_of_lt_succ j.isLt
    omega
  have hQ_deg : ∀ i : Fin 2, (Q i).natDegree ≤ d := by
    intro i
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (hP_deg 0)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (hP_deg 1)
  have hP_top : ∀ r : Fin 2, (P r).coeff d =
      ∑ j : Fin (d + 1), F (r, j) * N 0 0 ^ j.val * N 1 0 ^ (d - j.val) := by
    intro r
    simp only [P, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val ≤ d := Nat.le_of_lt_succ j.isLt
    have h1 : (Polynomial.C (F (r, j)) * L0 ^ j.val).natDegree ≤ j.val :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        (Conjectures.Erdos.Ms19HighEndpointsAux.linear_pow_natDegree_le _ _ _)
    have h2 : (L1 ^ (d - j.val)).natDegree ≤ d - j.val :=
      Conjectures.Erdos.Ms19HighEndpointsAux.linear_pow_natDegree_le _ _ _
    have hadd : j.val + (d - j.val) = d := Nat.add_sub_of_le hj
    have hcm := Polynomial.coeff_mul_add_eq_of_natDegree_le h1 h2
    rw [hadd] at hcm
    rw [hcm, Polynomial.coeff_C_mul,
      Conjectures.Erdos.Ms19HighEndpointsAux.linear_pow_coeff_top,
      Conjectures.Erdos.Ms19HighEndpointsAux.linear_pow_coeff_top]
  have hG_eval_hom : ∀ (L : Type) [Field L] (φ : K →+* L) (x y : L) (i : Fin 2),
      (∑ k : Fin (d + 1), φ (G (i, k)) * x ^ k.val * y ^ (d - k.val)) =
      φ (M i 0) * (∑ j : Fin (d + 1), φ (F (0, j)) *
        (φ (N 0 0) * x + φ (N 0 1) * y) ^ j.val *
        (φ (N 1 0) * x + φ (N 1 1) * y) ^ (d - j.val)) +
      φ (M i 1) * (∑ j : Fin (d + 1), φ (F (1, j)) *
        (φ (N 0 0) * x + φ (N 0 1) * y) ^ j.val *
        (φ (N 1 0) * x + φ (N 1 1) * y) ^ (d - j.val)) := by
    intro L _ φ x y i
    by_cases hy : y = 0
    · subst hy
      have hLHS : (∑ k : Fin (d + 1), φ (G (i, k)) * x ^ k.val * (0 : L) ^ (d - k.val)) =
          φ (G (i, ⟨d, Nat.lt_succ_self d⟩)) * x ^ d := by
        rw [Finset.sum_eq_single (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1))]
        · simp
        · intro k _ hk
          have hne : k.val ≠ d := fun h1 => hk (Fin.ext h1)
          have hlt := k.isLt
          rw [zero_pow (by omega : d - k.val ≠ 0), mul_zero]
        · intro h1; exact (h1 (Finset.mem_univ _)).elim
      rw [hLHS]
      have hQtop : (Q i).coeff d =
          M i 0 * (∑ j : Fin (d + 1), F (0, j) * N 0 0 ^ j.val * N 1 0 ^ (d - j.val)) +
          M i 1 * (∑ j : Fin (d + 1), F (1, j) * N 0 0 ^ j.val * N 1 0 ^ (d - j.val)) := by
        simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, hP_top]
      change φ ((Q i).coeff d) * x ^ d = _
      rw [hQtop, map_add, map_mul, map_mul, map_sum, map_sum, add_mul,
        mul_assoc, mul_assoc, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : j.val ≤ d := Nat.le_of_lt_succ j.isLt
        have hxpow : x ^ d = x ^ j.val * x ^ (d - j.val) := by
          rw [← pow_add, Nat.add_sub_of_le hj]
        simp only [map_mul, map_pow, mul_zero, add_zero, mul_pow, hxpow]
        ring
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : j.val ≤ d := Nat.le_of_lt_succ j.isLt
        have hxpow : x ^ d = x ^ j.val * x ^ (d - j.val) := by
          rw [← pow_add, Nat.add_sub_of_le hj]
        simp only [map_mul, map_pow, mul_zero, add_zero, mul_pow, hxpow]
        ring
    · have hQ_eval : (∑ k : Fin (d + 1), φ (G (i, k)) * x ^ k.val * y ^ (d - k.val)) =
          y ^ d * ((Q i).map φ).eval (x / y) := by
        rw [Polynomial.eval_eq_sum_range' (n := d + 1)
          (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans (hQ_deg i)))]
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : k.val ≤ d := Nat.le_of_lt_succ k.isLt
        have hypow : y ^ d = y ^ k.val * y ^ (d - k.val) := by
          rw [← pow_add, Nat.add_sub_of_le hk]
        rw [Polynomial.coeff_map, div_pow, hypow]
        change φ ((Q i).coeff k.val) * x ^ k.val * y ^ (d - k.val) =
          y ^ k.val * y ^ (d - k.val) * (φ ((Q i).coeff k.val) * (x ^ k.val / y ^ k.val))
        field_simp [hy]
      have hP_eval : ∀ r : Fin 2, y ^ d * ((P r).map φ).eval (x / y) =
          ∑ j : Fin (d + 1), φ (F (r, j)) *
            (φ (N 0 0) * x + φ (N 0 1) * y) ^ j.val *
            (φ (N 1 0) * x + φ (N 1 1) * y) ^ (d - j.val) := by
        intro r
        simp only [P, L0, L1, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_add,
          Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : j.val ≤ d := Nat.le_of_lt_succ j.isLt
        have hypow : y ^ d = y ^ j.val * y ^ (d - j.val) := by
          rw [← pow_add, Nat.add_sub_of_le hj]
        have hlin0 : y * (φ (N 0 0) * (x / y) + φ (N 0 1)) = φ (N 0 0) * x + φ (N 0 1) * y := by
          field_simp [hy]
        have hlin1 : y * (φ (N 1 0) * (x / y) + φ (N 1 1)) = φ (N 1 0) * x + φ (N 1 1) * y := by
          field_simp [hy]
        calc y ^ d * (φ (F (r, j)) * (φ (N 0 0) * (x / y) + φ (N 0 1)) ^ j.val *
              (φ (N 1 0) * (x / y) + φ (N 1 1)) ^ (d - j.val))
            = φ (F (r, j)) *
              (y * (φ (N 0 0) * (x / y) + φ (N 0 1))) ^ j.val *
              (y * (φ (N 1 0) * (x / y) + φ (N 1 1))) ^ (d - j.val) := by
                rw [hypow, mul_pow, mul_pow]; ring
          _ = φ (F (r, j)) * (φ (N 0 0) * x + φ (N 0 1) * y) ^ j.val *
              (φ (N 1 0) * x + φ (N 1 1) * y) ^ (d - j.val) := by
                rw [hlin0, hlin1]
      rw [hQ_eval]
      simp only [Q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      rw [mul_add, ← mul_assoc, mul_comm (y ^ d), mul_assoc, hP_eval 0,
        ← mul_assoc, mul_comm (y ^ d), mul_assoc, hP_eval 1]
  have hG_eval_K : ∀ v : Fin 2 → K, eval G v = M.mulVec (eval F (N.mulVec v)) := by
    intro v
    funext i
    have hi := hG_eval_hom K (RingHom.id K) (v 0) (v 1) i
    simp only [RingHom.id_apply] at hi
    change (∑ k : Fin (d + 1), G (i, k) * v 0 ^ k.val * v 1 ^ (d - k.val)) =
      ∑ r : Fin 2, M i r * eval F (N.mulVec v) r
    rw [Fin.sum_univ_two, hi]
    have hNv0 : N.mulVec v 0 = N 0 0 * v 0 + N 0 1 * v 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hNv1 : N.mulVec v 1 = N 1 0 * v 0 + N 1 1 * v 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [eval, hNv0, hNv1]
  have hG_good : good G := by
    intro x y hxy
    let φ := algebraMap K (AlgebraicClosure K)
    let x' : AlgebraicClosure K := φ (N 0 0) * x + φ (N 0 1) * y
    let y' : AlgebraicClosure K := φ (N 1 0) * x + φ (N 1 1) * y
    have hxy' : x' ≠ 0 ∨ y' ≠ 0 := by
      by_contra h0
      push Not at h0
      have hMN_map : M.map φ * N.map φ = 1 := by
        rw [← Matrix.map_mul, hMN, Matrix.map_one φ (map_zero φ) (map_one φ)]
      have hv0 : (N.map φ).mulVec ![x, y] = 0 := by
        funext r
        fin_cases r
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, x'] using h0.1
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, y'] using h0.2
      have hv1 : ![x, y] = (0 : Fin 2 → AlgebraicClosure K) := by
        calc ![x, y] = (1 : Matrix (Fin 2) (Fin 2) (AlgebraicClosure K)).mulVec ![x, y] :=
              (Matrix.one_mulVec _).symm
          _ = (M.map φ * N.map φ).mulVec ![x, y] := by rw [hMN_map]
          _ = (M.map φ).mulVec ((N.map φ).mulVec ![x, y]) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hv0, Matrix.mulVec_zero]
      rcases hxy with hx | hy
      · exact hx (by simpa using congrFun hv1 0)
      · exact hy (by simpa using congrFun hv1 1)
    rcases hF x' y' hxy' with ⟨r, hr⟩
    by_contra hG0
    push Not at hG0
    let w : Fin 2 → AlgebraicClosure K := fun t =>
      ∑ j : Fin (d + 1), φ (F (t, j)) * x' ^ j.val * y' ^ (d - j.val)
    have hMw : (M.map φ).mulVec w = 0 := by
      funext i
      have hi := hG0 i
      rw [hG_eval_hom (AlgebraicClosure K) φ x y i] at hi
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, w, x', y'] using hi
    have hNM_map : N.map φ * M.map φ = 1 := by
      rw [← Matrix.map_mul, hNM, Matrix.map_one φ (map_zero φ) (map_one φ)]
    have hw0 : w = 0 := by
      calc w = (1 : Matrix (Fin 2) (Fin 2) (AlgebraicClosure K)).mulVec w :=
            (Matrix.one_mulVec _).symm
        _ = (N.map φ * M.map φ).mulVec w := by rw [hNM_map]
        _ = (N.map φ).mulVec ((M.map φ).mulVec w) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hMw, Matrix.mulVec_zero]
    exact hr (congrFun hw0 r)
  have hproj_smul : ∀ (lam : K) (v : Fin 2 → K), lam ≠ 0 → proj (lam • v) = proj v := by
    intro lam v hlam
    simp only [proj, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hlam, false_or]
    split_ifs with h1
    · rfl
    · rw [mul_div_mul_left _ _ hlam]
  have heval_smul : ∀ (A : C) (lam : K) (v : Fin 2 → K),
      eval A (lam • v) = (lam ^ d) • eval A v := by
    intro A lam v
    funext i
    simp only [eval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val ≤ d := Nat.le_of_lt_succ j.isLt
    have hpow : lam ^ d = lam ^ j.val * lam ^ (d - j.val) := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    rw [mul_pow, mul_pow, hpow]
    ring
  have hlift_proj : ∀ v : Fin 2 → K, v ≠ 0 → ∃ lam : K, lam ≠ 0 ∧ lift (proj v) = lam • v := by
    intro v hv
    by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := by
        intro h0
        apply hv
        funext i
        fin_cases i
        · exact h0
        · exact h1
      refine ⟨(v 0)⁻¹, inv_ne_zero h0, ?_⟩
      funext i
      fin_cases i
      · simp [proj, h1, lift, inv_mul_cancel₀ h0]
      · simp [proj, h1, lift]
    · refine ⟨(v 1)⁻¹, inv_ne_zero h1, ?_⟩
      funext i
      fin_cases i
      · simp [proj, h1, lift, div_eq_inv_mul]
      · simp [proj, h1, lift]
  have hlift_ne : ∀ x : Option K, lift x ≠ 0 := by
    intro x h0
    cases x with
    | none =>
      have := congrFun h0 0
      simp [lift] at this
    | some z =>
      have := congrFun h0 1
      simp [lift] at this
  have hM_mulVec_ne : ∀ v : Fin 2 → K, v ≠ 0 → M.mulVec v ≠ 0 := by
    intro v hv hMv
    apply hv
    calc v = (1 : Matrix (Fin 2) (Fin 2) K).mulVec v := (Matrix.one_mulVec v).symm
      _ = (N * M).mulVec v := by rw [hNM]
      _ = N.mulVec (M.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hMv, Matrix.mulVec_zero]
  have hevalF_ne : ∀ x : Option K, eval F (lift x) ≠ 0 := by
    intro x h0
    let φ := algebraMap K (AlgebraicClosure K)
    have hxy : φ (lift x 0) ≠ 0 ∨ φ (lift x 1) ≠ 0 := by
      cases x with
      | none => left; simp [lift]
      | some z => right; simp [lift]
    rcases hF (φ (lift x 0)) (φ (lift x 1)) hxy with ⟨i, hi⟩
    apply hi
    have h0i : eval F (lift x) i = 0 := congrFun h0 i
    have hmap := congrArg φ h0i
    simpa only [eval, map_sum, map_mul, map_pow, map_zero] using hmap
  have hconj : ∀ x : Option K,
      act G (proj (M.mulVec (lift x))) = proj (M.mulVec (lift (f x))) := by
    intro x
    obtain ⟨lam, hlam, hlv⟩ := hlift_proj (M.mulVec (lift x)) (hM_mulVec_ne _ (hlift_ne x))
    obtain ⟨mu, hmu, hlf⟩ := hlift_proj (eval F (lift x)) (hevalF_ne x)
    have hev : eval G (lift (proj (M.mulVec (lift x)))) =
        (lam ^ d * mu⁻¹) • M.mulVec (lift (f x)) := by
      rw [hlv, heval_smul, hG_eval_K, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
      change (lam ^ d) • M.mulVec (eval F (lift x)) =
        (lam ^ d * mu⁻¹) • M.mulVec (lift (proj (eval F (lift x))))
      rw [hlf, Matrix.mulVec_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hmu, mul_one]
    change proj (eval G (lift (proj (M.mulVec (lift x))))) = proj (M.mulVec (lift (f x)))
    rw [hev, hproj_smul _ _ (mul_ne_zero (pow_ne_zero d hlam) (inv_ne_zero hmu))]
  let phi : Option K → Option K := fun x => proj (M.mulVec (lift x))
  have hphi_inj : Function.Injective phi := by
    intro x y hxy
    obtain ⟨lam1, hlam1, hl1⟩ := hlift_proj (M.mulVec (lift x)) (hM_mulVec_ne _ (hlift_ne x))
    obtain ⟨lam2, hlam2, hl2⟩ := hlift_proj (M.mulVec (lift y)) (hM_mulVec_ne _ (hlift_ne y))
    have hM_eq : lam1 • M.mulVec (lift x) = lam2 • M.mulVec (lift y) := by
      rw [← hl1, ← hl2]
      exact congrArg lift hxy
    have hlift_eq : lift x = (lam1⁻¹ * lam2) • lift y := by
      have h1 : N.mulVec (lam1 • M.mulVec (lift x)) = N.mulVec (lam2 • M.mulVec (lift y)) :=
        congrArg N.mulVec hM_eq
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec, Matrix.one_mulVec] at h1
      calc lift x = lam1⁻¹ • (lam1 • lift x) := by rw [smul_smul, inv_mul_cancel₀ hlam1, one_smul]
        _ = lam1⁻¹ • (lam2 • lift y) := by rw [h1]
        _ = (lam1⁻¹ * lam2) • lift y := by rw [smul_smul]
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some z =>
        have h1 := congrFun hlift_eq 1
        simp [lift] at h1
        exact (h1.elim hlam1 hlam2).elim
    | some z1 =>
      cases y with
      | none =>
        have h1 := congrFun hlift_eq 1
        simp [lift] at h1
      | some z2 =>
        have h1 := congrFun hlift_eq 1
        simp only [lift, Option.elim_some, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
          Matrix.cons_val_zero, mul_one] at h1
        have h0 := congrFun hlift_eq 0
        simp only [lift, Option.elim_some, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero] at h0
        rw [← h1, one_mul] at h0
        exact congrArg some h0
  have hG_ht : H - 1 ≤ ht G := by
    let R : Set ℝ := {r : ℝ | ∃ G' : C, good G' ∧ ht G' = r ∧
      ∃ M' : Matrix (Fin 2) (Fin 2) K, M'.det ≠ 0 ∧
      ∀ x : Option K, act G' (proj (M'.mulVec (lift x))) = proj (M'.mulVec (lift (f x)))}
    have hR_bdd : BddBelow R := by
      refine ⟨0, ?_⟩
      rintro r ⟨G', _, rfl, _⟩
      have hfin_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
        exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
      exact div_nonneg (Height.logHeight_nonneg G') hfin_pos.le
    have hG_mem : ht G ∈ R := ⟨G, hG_good, rfl, M, hM, hconj⟩
    have hle : sInf R ≤ ht G := csInf_le hR_bdd hG_mem
    dsimp only [H]
    linarith
  let tau : ℝ := H / (2 * (2 * (d : ℝ) + 1) * (d + 1))
  let low : Finset (Option K) := S.filter fun x => x ∉ high ∧ f x ∉ high
  have hlow_card : low.card ≤ 2 * d := by
    by_contra hgt
    have hge : 2 * d + 1 ≤ low.card := by omega
    obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hge
    let U' : Finset (Option K) := U.image phi
    have hU'_card : U'.card = 2 * d + 1 := by
      rw [Finset.card_image_of_injective U hphi_inj, hU_card]
    have hInterp := Conjectures.Erdos.Ms19FieldInterpolation d hd K G hG_good U' hU'_card
    have hsum_rew : (∑ y ∈ U', ((d : ℝ) * h y + h (act G y))) =
        ∑ x ∈ U, ((d : ℝ) * h (phi x) + h (phi (f x))) := by
      rw [Finset.sum_image (fun a _ b _ hab => hphi_inj hab)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hconj x]
    have hsum_le : (∑ x ∈ U, ((d : ℝ) * h (phi x) + h (phi (f x)))) ≤
        (2 * (d : ℝ) + 1) * ((d : ℝ) + 1) * tau := by
      have hterm : ∀ x ∈ U, (d : ℝ) * h (phi x) + h (phi (f x)) ≤ ((d : ℝ) + 1) * tau := by
        intro x hxU
        have hxlow : x ∈ low := hU_sub hxU
        rcases Finset.mem_filter.mp hxlow with ⟨hxS, hnx, hnfx⟩
        have hxT : x ∈ T := Finset.mem_union_left _ hxS
        have hfxT : f x ∈ T := Finset.mem_union_right _ (Finset.mem_image_of_mem f hxS)
        have hhx : h (phi x) < tau := by
          by_contra hge'
          push Not at hge'
          exact hnx (Finset.mem_filter.mpr ⟨hxT, hge'⟩)
        have hhfx : h (phi (f x)) < tau := by
          by_contra hge'
          push Not at hge'
          exact hnfx (Finset.mem_filter.mpr ⟨hfxT, hge'⟩)
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        nlinarith
      calc (∑ x ∈ U, ((d : ℝ) * h (phi x) + h (phi (f x))))
          ≤ ∑ _x ∈ U, ((d : ℝ) + 1) * tau := Finset.sum_le_sum hterm
        _ = (U.card : ℝ) * (((d : ℝ) + 1) * tau) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (2 * (d : ℝ) + 1) * ((d : ℝ) + 1) * tau := by
            rw [hU_card]; push_cast; ring
    have htau_eq : (2 * (d : ℝ) + 1) * ((d : ℝ) + 1) * tau = H / 2 := by
      dsimp only [tau]
      have hd1 : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
      have hd2 : ((d : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hd1, hd2]
    rw [hsum_rew] at hInterp
    linarith
  have hS_split : S ⊆ low ∪ (S ∩ high) ∪ (S.filter fun x => f x ∈ high) := by
    intro x hxS
    by_cases h1 : x ∈ high
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxS, h1⟩))
    · by_cases h2 : f x ∈ high
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxS, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, h1, h2⟩))
  have hIn_card : (S.filter fun x => f x ∈ high).card ≤ high.card * d := by
    have hmaps : ∀ x ∈ S.filter (fun x => f x ∈ high), f x ∈ high := fun x hx =>
      (Finset.mem_filter.mp hx).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc (∑ y ∈ high, ((S.filter fun x => f x ∈ high).filter fun x => f x = y).card)
        ≤ ∑ _y ∈ high, d := by
          refine Finset.sum_le_sum fun y _ => ?_
          exact Conjectures.Erdos.Ms19ProjectiveFiber d hd K F hF y _
            (fun x hx => (Finset.mem_filter.mp hx).2)
      _ = high.card * d := by rw [Finset.sum_const, smul_eq_mul]
  have hS_le : S.card ≤ low.card + high.card + high.card * d := by
    calc S.card
        ≤ (low ∪ (S ∩ high) ∪ (S.filter fun x => f x ∈ high)).card := Finset.card_le_card hS_split
      _ ≤ (low ∪ (S ∩ high)).card + (S.filter fun x => f x ∈ high).card := Finset.card_union_le _ _
      _ ≤ low.card + (S ∩ high).card + (S.filter fun x => f x ∈ high).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ low.card + high.card + high.card * d :=
          Nat.add_le_add (Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _) hIn_card
  have hT_le : T.card ≤ 2 * S.card := by
    calc T.card = (S ∪ S.image f).card := rfl
      _ ≤ S.card + (S.image f).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * S.card := by omega
  have hS_bound : S.card ≤ 2 * (d + 1) * high.card := by
    have hmul : (d + 1) * high.card = high.card + high.card * d := by ring
    have hmul2 : 2 * (d + 1) * high.card = 2 * ((d + 1) * high.card) := by ring
    omega
  calc T.card ≤ 2 * S.card := hT_le
    _ ≤ 2 * (2 * (d + 1) * high.card) := Nat.mul_le_mul_left 2 hS_bound
    _ = 4 * (d + 1) * high.card := by ring
