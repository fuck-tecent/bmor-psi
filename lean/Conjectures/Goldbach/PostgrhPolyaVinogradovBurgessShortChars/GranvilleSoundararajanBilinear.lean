import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.GranvilleSoundararajanSieve

/-!
# Decoupled Bilinear Exponential-Sum Bound for Granville–Soundararajan

Proves the unified bilinear bound `bilinear_exp_sum_bound` (and its sine corollary
`bilinear_sin_sum_bound`) on an interval `Finset.Ioc L H` whenever multiples of `α` in
blocks of length `B_len` are `η`-separated modulo `1`.

This single bound handles both the minor arc (`L = 0`, `B_len = r / 2`, `η = 1 / (2 r)`)
and the major-arc tail (`L = H₂`, `B_len = ⌊1 / (4 r |δ|)⌋₊`, `η = r |δ|`).
-/

namespace Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars

noncomputable section

open Complex Real BigOperators
open scoped Classical

section BilinearHelpers

lemma sum_inv_Ioc_le_log_add_one (A B : ℕ) (hAB : A < B) :
    ∑ h ∈ Finset.Ioc A B, (1 : ℝ) / (h : ℝ) ≤
      Real.log ((B : ℝ) / ((A + 1 : ℕ) : ℝ)) + 1 := by
  have hsplit : Finset.Ioc A B = insert (A + 1) (Finset.Ioc (A + 1) B) := by
    ext h; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  have hnotmem : A + 1 ∉ Finset.Ioc (A + 1) B := by simp
  rw [hsplit, Finset.sum_insert hnotmem]
  have hfirst : (1 : ℝ) / ((A + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos A
  have htail : ∑ h ∈ Finset.Ioc (A + 1) B, (1 : ℝ) / (h : ℝ) ≤
      Real.log ((B : ℝ) / ((A + 1 : ℕ) : ℝ)) := by
    have hstep : ∀ h ∈ Finset.Ioc (A + 1) B,
        (1 : ℝ) / (h : ℝ) ≤ Real.log (h : ℝ) - Real.log ((h - 1 : ℕ) : ℝ) := by
      intro h hh
      have hh2 : 2 ≤ h := by have := (Finset.mem_Ioc.mp hh).1; omega
      have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← Real.log_div hh_pos.ne' hm1_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (x := ((h - 1 : ℕ) : ℝ) / (h : ℝ)) (by positivity)
      have h1' : -Real.log ((h : ℝ) / ((h - 1 : ℕ) : ℝ)) =
          Real.log (((h - 1 : ℕ) : ℝ) / (h : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hsub : ((h - 1 : ℕ) : ℝ) / (h : ℝ) - 1 = -((1 : ℝ) / (h : ℝ)) := by
        rw [hcast]; field_simp [hh_pos.ne']; ring
      linarith
    have htele : ∀ m : ℕ, A + 1 ≤ m →
        ∑ h ∈ Finset.Ioc (A + 1) m, (Real.log (h : ℝ) - Real.log ((h - 1 : ℕ) : ℝ)) =
          Real.log (m : ℝ) - Real.log ((A + 1 : ℕ) : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le hm with h_eq | hlt
        · rw [h_eq, Finset.Ioc_self, Finset.sum_empty, sub_self]
        · have hIoc : Finset.Ioc (A + 1) (k + 1) = insert (k + 1) (Finset.Ioc (A + 1) k) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hIoc, Finset.sum_insert (by simp), ih (by omega)]
          simp only [Nat.add_sub_cancel]
          ring
    calc
      ∑ h ∈ Finset.Ioc (A + 1) B, (1 : ℝ) / (h : ℝ)
        ≤ ∑ h ∈ Finset.Ioc (A + 1) B, (Real.log (h : ℝ) - Real.log ((h - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = Real.log (B : ℝ) - Real.log ((A + 1 : ℕ) : ℝ) := htele B (by omega)
      _ = Real.log ((B : ℝ) / ((A + 1 : ℕ) : ℝ)) :=
          (Real.log_div (Nat.cast_pos.mpr (by omega)).ne' (by positivity)).symm
  linarith

private lemma sum_inv_boundary_upper (H P : ℕ) (_hP : 1 ≤ P) :
    ∑ m ∈ Finset.Ioc (H / (2 * P)) (H / P), (1 : ℝ) / (m : ℝ) ≤ 1 := by
  let A := H / (2 * P)
  let B := H / P
  have hBA : B ≤ 2 * A + 1 := by
    dsimp [A, B]
    have h1 : H / (2 * P) = (H / P) / 2 := by rw [Nat.div_div_eq_div_mul, mul_comm]
    omega
  calc
    ∑ m ∈ Finset.Ioc A B, (1 : ℝ) / (m : ℝ)
      ≤ ∑ _m ∈ Finset.Ioc A B, (1 : ℝ) / ((A + 1 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm1 : A + 1 ≤ m := (Finset.mem_Ioc.mp hm).1
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm1)
    _ = ((Finset.Ioc A B).card : ℝ) * (1 / ((A + 1 : ℕ) : ℝ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((A + 1 : ℕ) : ℝ) * (1 / ((A + 1 : ℕ) : ℝ)) := by
        gcongr
        rw [Nat.card_Ioc]
        exact_mod_cast (by omega : B - A ≤ A + 1)
    _ = 1 := by field_simp

private lemma sum_inv_boundary_lower (L P : ℕ) (_hP : 1 ≤ P) :
    ∑ m ∈ Finset.Icc (max 1 (L / (2 * P))) (L / P + 1), (1 : ℝ) / (m : ℝ) ≤ 4 := by
  let A := L / (2 * P)
  let B := L / P + 1
  have hBA : B ≤ 2 * A + 2 := by
    dsimp [A, B]
    have h1 : L / (2 * P) = (L / P) / 2 := by rw [Nat.div_div_eq_div_mul, mul_comm]
    omega
  by_cases hA0 : A = 0
  · have hB2 : B ≤ 2 := by omega
    have hmax : max 1 A = 1 := by omega
    rw [hmax]
    calc
      ∑ m ∈ Finset.Icc 1 B, (1 : ℝ) / (m : ℝ)
        ≤ ∑ _m ∈ Finset.Icc 1 B, (1 : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [div_le_one (Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1)]
          exact_mod_cast (Finset.mem_Icc.mp hm).1
      _ = ((Finset.Icc 1 B).card : ℝ) := by simp
      _ ≤ 4 := by rw [Nat.card_Icc]; exact_mod_cast (by omega : B + 1 - 1 ≤ 4)
  · have hA1 : 1 ≤ A := by omega
    have hmax : max 1 A = A := max_eq_right hA1
    rw [hmax]
    calc
      ∑ m ∈ Finset.Icc A B, (1 : ℝ) / (m : ℝ)
        ≤ ∑ _m ∈ Finset.Icc A B, (1 : ℝ) / (A : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hA1)
            (by exact_mod_cast (Finset.mem_Icc.mp hm).1)
      _ = ((Finset.Icc A B).card : ℝ) * (1 / (A : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (A : ℝ)) * (1 / (A : ℝ)) := by
          gcongr
          rw [Nat.card_Icc]
          exact_mod_cast (by omega : B + 1 - A ≤ 4 * A)
      _ = 4 := by
          have hA_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hA_ne]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg (s := t a ∩ s.biUnion t) (fun x _ => hf x)]
    linarith

/-- Expand the weighted L2 norm of the dyadic prime polynomial over `m ∈ Ioc M_lo M_hi`. -/
private lemma shell_expand_sq_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (shell : Finset ℕ) (M_lo M_hi : ℕ) (α : ℝ) :
    let F : ℕ → ℂ := fun m => ∑ p ∈ shell, (star (χ (p : ZMod q)) / (p : ℂ)) *
      Complex.exp (2 * Real.pi * ((p * m : ℕ) : ℂ) * (α : ℂ) * Complex.I)
    ∑ m ∈ Finset.Ioc M_lo M_hi, ((1 : ℝ) / (m : ℝ)) * ‖F m‖ ^ 2 ≤
      ∑ p₁ ∈ shell, ∑ p₂ ∈ shell, (1 / ((p₁ : ℝ) * (p₂ : ℝ))) *
        ‖∑ m ∈ Finset.Ioc M_lo M_hi, ((1 / (m : ℝ) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * (m : ℂ) * ((((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * α : ℂ) * Complex.I)‖ := by
  intro F
  have hC : ((∑ m ∈ Finset.Ioc M_lo M_hi, ((1 : ℝ) / (m : ℝ)) * ‖F m‖ ^ 2 : ℝ) : ℂ) =
      ∑ p₁ ∈ shell, ∑ p₂ ∈ shell,
        ((star (χ (p₁ : ZMod q)) / (p₁ : ℂ)) * star (star (χ (p₂ : ZMod q)) / (p₂ : ℂ))) *
          ∑ m ∈ Finset.Ioc M_lo M_hi, ((1 / (m : ℝ) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * (m : ℂ) * ((((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * α : ℂ) * Complex.I) := by
    have hLHS : ((∑ m ∈ Finset.Ioc M_lo M_hi, ((1 : ℝ) / (m : ℝ)) * ‖F m‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Finset.Ioc M_lo M_hi, ((1 : ℂ) / (m : ℂ)) * ((‖F m‖ : ℂ) ^ 2) := by
      push_cast; rfl
    rw [hLHS]
    have hterm : ∀ m ∈ Finset.Ioc M_lo M_hi,
        ((1 : ℂ) / (m : ℂ)) * ((‖F m‖ : ℂ) ^ 2) =
          ∑ p₁ ∈ shell, ∑ p₂ ∈ shell,
            ((star (χ (p₁ : ZMod q)) / (p₁ : ℂ)) * star (star (χ (p₂ : ZMod q)) / (p₂ : ℂ))) *
              (((1 / (m : ℝ) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * (m : ℂ) * ((((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * α : ℂ) * Complex.I)) := by
      intro m _
      have hnorm2 : ((‖F m‖ : ℂ) ^ 2) = F m * (starRingEnd ℂ) (F m) := by
        rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hnorm2]
      dsimp [F]
      rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [map_mul]
      have hconj_exp : (starRingEnd ℂ) (Complex.exp (2 * Real.pi * ((p₂ * m : ℕ) : ℂ) * (α : ℂ) * Complex.I)) =
          Complex.exp (-(2 * Real.pi * ((p₂ * m : ℕ) : ℂ) * (α : ℂ) * Complex.I)) := by
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, map_natCast, Complex.conj_I]
        ring
      rw [hconj_exp]
      have hmul_exp : Complex.exp (2 * Real.pi * ((p₁ * m : ℕ) : ℂ) * (α : ℂ) * Complex.I) *
          Complex.exp (-(2 * Real.pi * ((p₂ * m : ℕ) : ℂ) * (α : ℂ) * Complex.I)) =
          Complex.exp (2 * Real.pi * (m : ℂ) * ((((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * α : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast; ring
      have h1m : ((1 / (m : ℝ) : ℝ) : ℂ) = (1 : ℂ) / (m : ℂ) := by push_cast; rfl
      rw [h1m]
      calc
        (1 : ℂ) / (m : ℂ) * ((starRingEnd ℂ) (χ (p₁ : ZMod q)) / (p₁ : ℂ) *
            Complex.exp (2 * Real.pi * ((p₁ * m : ℕ) : ℂ) * (α : ℂ) * Complex.I) *
            ((starRingEnd ℂ) ((starRingEnd ℂ) (χ (p₂ : ZMod q)) / (p₂ : ℂ)) *
              Complex.exp (-(2 * Real.pi * ((p₂ * m : ℕ) : ℂ) * (α : ℂ) * Complex.I))))
          = (((starRingEnd ℂ) (χ (p₁ : ZMod q)) / (p₁ : ℂ)) *
              (starRingEnd ℂ) ((starRingEnd ℂ) (χ (p₂ : ZMod q)) / (p₂ : ℂ))) *
              (((1 : ℂ) / (m : ℂ)) *
                (Complex.exp (2 * Real.pi * ((p₁ * m : ℕ) : ℂ) * (α : ℂ) * Complex.I) *
                  Complex.exp (-(2 * Real.pi * ((p₂ * m : ℕ) : ℂ) * (α : ℂ) * Complex.I)))) := by ring
        _ = (((starRingEnd ℂ) (χ (p₁ : ZMod q)) / (p₁ : ℂ)) *
              (starRingEnd ℂ) ((starRingEnd ℂ) (χ (p₂ : ZMod q)) / (p₂ : ℂ))) *
              (((1 : ℂ) / (m : ℂ)) *
                Complex.exp (2 * Real.pi * (m : ℂ) * ((((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * α : ℂ) * Complex.I)) := by
            rw [hmul_exp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ => (Finset.mul_sum _ _ _).symm
  have hnn : 0 ≤ ∑ m ∈ Finset.Ioc M_lo M_hi, ((1 : ℝ) / (m : ℝ)) * ‖F m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc
    ∑ m ∈ Finset.Ioc M_lo M_hi, ((1 : ℝ) / (m : ℝ)) * ‖F m‖ ^ 2
      = ‖((∑ m ∈ Finset.Ioc M_lo M_hi, ((1 : ℝ) / (m : ℝ)) * ‖F m‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    _ = ‖∑ p₁ ∈ shell, ∑ p₂ ∈ shell,
          ((star (χ (p₁ : ZMod q)) / (p₁ : ℂ)) * star (star (χ (p₂ : ZMod q)) / (p₂ : ℂ))) *
            ∑ m ∈ Finset.Ioc M_lo M_hi, ((1 / (m : ℝ) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * (m : ℂ) * ((((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * α : ℂ) * Complex.I)‖ := by
          rw [hC]
    _ ≤ ∑ p₁ ∈ shell, ∑ p₂ ∈ shell,
          ‖((star (χ (p₁ : ZMod q)) / (p₁ : ℂ)) * star (star (χ (p₂ : ZMod q)) / (p₂ : ℂ))) *
            ∑ m ∈ Finset.Ioc M_lo M_hi, ((1 / (m : ℝ) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * (m : ℂ) * ((((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * α : ℂ) * Complex.I)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ p₁ ∈ shell, ∑ p₂ ∈ shell, (1 / ((p₁ : ℝ) * (p₂ : ℝ))) *
          ‖∑ m ∈ Finset.Ioc M_lo M_hi, ((1 / (m : ℝ) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * (m : ℂ) * ((((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * α : ℂ) * Complex.I)‖ := by
          refine Finset.sum_le_sum fun p₁ _ => Finset.sum_le_sum fun p₂ _ => ?_
          rw [norm_mul, norm_mul, norm_star, norm_div, norm_div, norm_star, norm_star,
            Complex.norm_natCast, Complex.norm_natCast]
          have h1 : ‖χ (p₁ : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
          have h2 : ‖χ (p₂ : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
          have hprod : (‖χ (p₁ : ZMod q)‖ / (p₁ : ℝ)) * (‖χ (p₂ : ZMod q)‖ / (p₂ : ℝ)) ≤
              1 / ((p₁ : ℝ) * (p₂ : ℝ)) := by
            rw [div_mul_div_comm]
            exact div_le_div_of_nonneg_right
              ((mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)) (by positivity)
          exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)

private lemma norm_sum_inv_mul_exp_neg (M_lo M_hi : ℕ) (θ : ℝ) :
    ‖∑ m ∈ Finset.Icc (M_lo + 1) M_hi, ((1 / (m : ℝ) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * (m : ℂ) * ((-θ : ℝ) : ℂ) * Complex.I)‖ =
    ‖∑ m ∈ Finset.Icc (M_lo + 1) M_hi, ((1 / (m : ℝ) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * (m : ℂ) * (θ : ℂ) * Complex.I)‖ := by
  rw [← Complex.norm_conj]
  refine congrArg norm ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  refine congrArg _ (congrArg Complex.exp ?_)
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, map_natCast, Complex.conj_I,
    Complex.ofReal_neg, map_neg]
  ring

/-- Bound the inner exponential sum over `m ∈ Ioc M_lo M_hi` by the Abel-summation weight `W`. -/
private lemma shell_inner_exp_le {H M_lo M_hi : ℕ} {α : ℝ}
    (hsum_m_inv : ∑ m ∈ Finset.Ioc M_lo M_hi, (1 : ℝ) / (m : ℝ) ≤ Real.log (H : ℝ) + 1)
    (p₁ p₂ : ℕ) :
    let W : ℕ → ℝ := fun d =>
      if distToInt ((d : ℝ) * α) = 0 then Real.log (H : ℝ) + 1
      else min (Real.log (H : ℝ) + 1) ((1 / (2 * ((M_lo + 1 : ℕ) : ℝ))) / distToInt ((d : ℝ) * α))
    ‖∑ m ∈ Finset.Ioc M_lo M_hi, ((1 / (m : ℝ) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * (m : ℂ) * ((((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * α : ℂ) * Complex.I)‖ ≤
    if p₁ = p₂ then Real.log (H : ℝ) + 1 else W (Int.natAbs ((p₁ : ℤ) - (p₂ : ℤ))) := by
  intro W
  have htriv : ‖∑ m ∈ Finset.Ioc M_lo M_hi, ((1 / (m : ℝ) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * (m : ℂ) * ((((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * α : ℂ) * Complex.I)‖ ≤
      Real.log (H : ℝ) + 1 := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ m ∈ Finset.Ioc M_lo M_hi,
        ‖((1 / (m : ℝ) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * (m : ℂ) * ((((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * α : ℂ) * Complex.I)‖ =
        (1 : ℝ) / (m : ℝ) := by
      intro m _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        show 2 * (Real.pi : ℂ) * (m : ℂ) * ((((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * α : ℂ) * Complex.I =
          ((2 * Real.pi * (m : ℝ) * ((((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * α) : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [Finset.sum_congr rfl hterm]
    exact hsum_m_inv
  split_ifs with heq
  · exact htriv
  · set d := Int.natAbs ((p₁ : ℤ) - (p₂ : ℤ))
    dsimp [W]
    split_ifs with hdist0
    · exact htriv
    · refine le_min htriv ?_
      have hdist_pos : 0 < distToInt ((d : ℝ) * α) :=
        lt_of_le_of_ne (distToInt_nonneg _) (Ne.symm hdist0)
      have hIoc_eq : Finset.Ioc M_lo M_hi = Finset.Icc (M_lo + 1) M_hi := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [hIoc_eq]
      have hnorm_abs : ‖∑ m ∈ Finset.Icc (M_lo + 1) M_hi, ((1 / (m : ℝ) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * (m : ℂ) * ((((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℂ) * (α : ℂ)) * Complex.I)‖ =
          ‖∑ m ∈ Finset.Icc (M_lo + 1) M_hi, ((1 / (m : ℝ) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * (m : ℂ) * (((d : ℝ) * α : ℝ) : ℂ) * Complex.I)‖ := by
        rcases Int.natAbs_eq ((p₁ : ℤ) - (p₂ : ℤ)) with hpos | hneg
        · have hC : ((((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℂ) * (α : ℂ)) = (((d : ℝ) * α : ℝ) : ℂ) := by
            rw [Complex.ofReal_mul, Complex.ofReal_natCast]
            have hZ : ((p₁ : ℤ) - (p₂ : ℤ) : ℤ) = (d : ℤ) := hpos
            have hC0 : (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℂ) = (d : ℂ) := by exact_mod_cast hZ
            rw [hC0]
          rw [hC]
        · have hC : ((((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℂ) * (α : ℂ)) = ((-((d : ℝ) * α) : ℝ) : ℂ) := by
            rw [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_natCast]
            have hZ : ((p₁ : ℤ) - (p₂ : ℤ) : ℤ) = -(d : ℤ) := hneg
            have hC0 : (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℂ) = -(d : ℂ) := by exact_mod_cast hZ
            rw [hC0]; ring
          rw [hC]
          exact norm_sum_inv_mul_exp_neg M_lo M_hi ((d : ℝ) * α)
      rw [hnorm_abs]
      have habel := norm_sum_inv_mul_exp_le M_lo M_hi ((d : ℝ) * α) hdist_pos
      have hrew : 1 / (2 * ((M_lo + 1 : ℕ) : ℝ) * distToInt ((d : ℝ) * α)) =
          (1 / (2 * ((M_lo + 1 : ℕ) : ℝ))) / distToInt ((d : ℝ) * α) := by ring
      rw [← hrew]
      exact habel

/-- Rectangle Cauchy–Schwarz bound for a single dyadic shell `P = 2^k`. -/
private lemma shell_rectangle_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {H P M_lo M_hi B_len : ℕ} (hH : 16 ≤ H) (hP : 2 ≤ P) (hM_hi : M_hi ≤ H) (hB : 1 ≤ B_len)
    {M_sieve : Finset ℕ} (hMsieve_sub : M_sieve ⊆ Finset.Ioc M_lo M_hi)
    {α η : ℝ} (hη0 : 0 < η) (hη12 : η ≤ 1 / 2)
    (hsep : ∀ d₁ d₂ : ℕ, d₁ ≠ d₂ → Int.natAbs ((d₁ : ℤ) - (d₂ : ℤ)) < B_len →
      η ≤ distToInt (((d₁ : ℤ) - (d₂ : ℤ) : ℝ) * α)) :
    let shell := (Finset.Ioc P (2 * P)).filter Nat.Prime
    ‖∑ m ∈ M_sieve, (star (χ (m : ZMod q)) / (m : ℂ)) *
        ∑ p ∈ shell, (star (χ (p : ZMod q)) / (p : ℂ)) *
          Complex.exp (2 * Real.pi * ((p * m : ℕ) : ℂ) * (α : ℂ) * Complex.I)‖ ≤
      Real.sqrt ((Real.log (H : ℝ) + 1) *
        ((Real.log (H : ℝ) + 1) / (P : ℝ) +
          (2 / (B_len : ℝ) + 2 / (P : ℝ)) *
            (2 * (Real.log (H : ℝ) + 1) +
              (1 / (((M_lo + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2)))) := by
  intro shell
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogH_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
  let F : ℕ → ℂ := fun m => ∑ p ∈ shell, (star (χ (p : ZMod q)) / (p : ℂ)) *
    Complex.exp (2 * Real.pi * ((p * m : ℕ) : ℂ) * (α : ℂ) * Complex.I)
  have hsum_m_inv : ∑ m ∈ Finset.Ioc M_lo M_hi, (1 : ℝ) / (m : ℝ) ≤ Real.log (H : ℝ) + 1 := by
    have hsub : Finset.Ioc M_lo M_hi ⊆ Finset.Icc 1 H := by
      intro m hm; rcases Finset.mem_Ioc.mp hm with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, h2.trans hM_hi⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (sum_inv_Icc_le_log_add_one H (by omega))
  -- Cauchy–Schwarz: `‖∑_{m ∈ M_sieve} (star (χ m)/m) * F m‖^2 ≤ (∑ 1/m) * (∑ (1/m) * ‖F m‖^2)`.
  have hcs : ‖∑ m ∈ M_sieve, (star (χ (m : ZMod q)) / (m : ℂ)) * F m‖ ^ 2 ≤
      (Real.log (H : ℝ) + 1) * ∑ m ∈ Finset.Ioc M_lo M_hi, ((1 : ℝ) / (m : ℝ)) * ‖F m‖ ^ 2 := by
    have htri : ‖∑ m ∈ M_sieve, (star (χ (m : ZMod q)) / (m : ℂ)) * F m‖ ≤
        ∑ m ∈ M_sieve, (1 / Real.sqrt (m : ℝ)) * ((1 / Real.sqrt (m : ℝ)) * ‖F m‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      have hm1 : 1 ≤ m := by
        have := (Finset.mem_Ioc.mp (hMsieve_sub hm)).1; omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      rw [norm_mul, norm_div, norm_star, Complex.norm_natCast]
      have h1 : ‖χ (m : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hsq : (1 / Real.sqrt (m : ℝ)) * ((1 / Real.sqrt (m : ℝ)) * ‖F m‖) =
          (1 / (m : ℝ)) * ‖F m‖ := by
        rw [← mul_assoc, one_div_mul_one_div, ← sq, Real.sq_sqrt hm_pos.le]
      rw [hsq]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hm_pos.le) (norm_nonneg _)
    have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq M_sieve
      (fun m => 1 / Real.sqrt (m : ℝ)) (fun m => (1 / Real.sqrt (m : ℝ)) * ‖F m‖)
    have hsq1 : ∑ m ∈ M_sieve, (1 / Real.sqrt (m : ℝ)) ^ 2 ≤ Real.log (H : ℝ) + 1 := by
      have heq : ∑ m ∈ M_sieve, (1 / Real.sqrt (m : ℝ)) ^ 2 = ∑ m ∈ M_sieve, (1 : ℝ) / (m : ℝ) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp (hMsieve_sub hm)).1; omega)
        rw [one_div, inv_pow, Real.sq_sqrt hm_pos.le, one_div]
      rw [heq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hMsieve_sub fun _ _ _ => by positivity).trans hsum_m_inv
    have hsq2 : ∑ m ∈ M_sieve, ((1 / Real.sqrt (m : ℝ)) * ‖F m‖) ^ 2 ≤
        ∑ m ∈ Finset.Ioc M_lo M_hi, ((1 : ℝ) / (m : ℝ)) * ‖F m‖ ^ 2 := by
      have heq : ∑ m ∈ M_sieve, ((1 / Real.sqrt (m : ℝ)) * ‖F m‖) ^ 2 =
          ∑ m ∈ M_sieve, ((1 : ℝ) / (m : ℝ)) * ‖F m‖ ^ 2 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp (hMsieve_sub hm)).1; omega)
        rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hm_pos.le, one_div]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hMsieve_sub fun _ _ _ => by positivity
    have hsq_tri : ‖∑ m ∈ M_sieve, (star (χ (m : ZMod q)) / (m : ℂ)) * F m‖ ^ 2 ≤
        (∑ m ∈ M_sieve, (1 / Real.sqrt (m : ℝ)) * ((1 / Real.sqrt (m : ℝ)) * ‖F m‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact (hsq_tri.trans hcs_raw).trans (mul_le_mul hsq1 hsq2
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith))
  have hexpand := shell_expand_sq_le χ shell M_lo M_hi α
  -- Split double sum into diagonal `p₁ = p₂` and off-diagonal `p₁ ≠ p₂`.
  let W : ℕ → ℝ := fun d =>
    if distToInt ((d : ℝ) * α) = 0 then Real.log (H : ℝ) + 1
    else min (Real.log (H : ℝ) + 1) ((1 / (2 * ((M_lo + 1 : ℕ) : ℝ))) / distToInt ((d : ℝ) * α))
  have hW_nn : ∀ d : ℕ, 0 ≤ W d := by
    intro d; dsimp [W]; split_ifs
    · linarith
    · exact le_min (by linarith) (div_nonneg (by positivity) (distToInt_nonneg _))
  have hinner_le : ∀ p₁ ∈ shell, ∀ p₂ ∈ shell,
      ‖∑ m ∈ Finset.Ioc M_lo M_hi, ((1 / (m : ℝ) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * (m : ℂ) * ((((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * α : ℂ) * Complex.I)‖ ≤
      if p₁ = p₂ then Real.log (H : ℝ) + 1 else W (Int.natAbs ((p₁ : ℤ) - (p₂ : ℤ))) :=
    fun p₁ _ p₂ _ => shell_inner_exp_le hsum_m_inv p₁ p₂
  have hpair_bound : ∑ p₁ ∈ shell, ∑ p₂ ∈ shell, (1 / ((p₁ : ℝ) * (p₂ : ℝ))) *
        (if p₁ = p₂ then Real.log (H : ℝ) + 1 else W (Int.natAbs ((p₁ : ℤ) - (p₂ : ℤ)))) ≤
      (Real.log (H : ℝ) + 1) / (P : ℝ) + (2 / (P : ℝ)) * ∑ d ∈ Finset.Icc 1 P, W d := by
    have hsplit_sum : ∀ p₁ ∈ shell,
        ∑ p₂ ∈ shell, (1 / ((p₁ : ℝ) * (p₂ : ℝ))) *
          (if p₁ = p₂ then Real.log (H : ℝ) + 1 else W (Int.natAbs ((p₁ : ℤ) - (p₂ : ℤ)))) =
        (1 / ((p₁ : ℝ) * (p₁ : ℝ))) * (Real.log (H : ℝ) + 1) +
        ∑ p₂ ∈ shell.erase p₁, (1 / ((p₁ : ℝ) * (p₂ : ℝ))) * W (Int.natAbs ((p₁ : ℤ) - (p₂ : ℤ))) := by
      intro p₁ hp₁
      rw [← Finset.add_sum_erase _ _ hp₁]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
      have hne : p₁ ≠ p₂ := Ne.symm (Finset.ne_of_mem_erase hp₂)
      simp only [hne, ↓reduceIte]
    rw [Finset.sum_congr rfl hsplit_sum, Finset.sum_add_distrib]
    have hcard_shell : (shell.card : ℝ) ≤ (P : ℝ) := by
      have h1 : shell.card ≤ (Finset.Ioc P (2 * P)).card := Finset.card_filter_le _ _
      rw [Nat.card_Ioc] at h1
      exact_mod_cast (by omega : shell.card ≤ P)
    have hdiag : ∑ p₁ ∈ shell, (1 / ((p₁ : ℝ) * (p₁ : ℝ))) * (Real.log (H : ℝ) + 1) ≤
        (Real.log (H : ℝ) + 1) / (P : ℝ) := by
      calc
        ∑ p₁ ∈ shell, (1 / ((p₁ : ℝ) * (p₁ : ℝ))) * (Real.log (H : ℝ) + 1)
          ≤ ∑ _p₁ ∈ shell, (1 / ((P : ℝ) * (P : ℝ))) * (Real.log (H : ℝ) + 1) := by
            refine Finset.sum_le_sum fun p₁ hp₁ => ?_
            have hp1_ge : (P : ℝ) ≤ (p₁ : ℝ) := by
              exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1).1.le
            have h1 : 1 / ((p₁ : ℝ) * (p₁ : ℝ)) ≤ 1 / ((P : ℝ) * (P : ℝ)) :=
              one_div_le_one_div_of_le (by positivity) (mul_le_mul hp1_ge hp1_ge hP_pos.le (by linarith))
            exact mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = (shell.card : ℝ) * ((1 / ((P : ℝ) * (P : ℝ))) * (Real.log (H : ℝ) + 1)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (P : ℝ) * ((1 / ((P : ℝ) * (P : ℝ))) * (Real.log (H : ℝ) + 1)) := by gcongr
        _ = (Real.log (H : ℝ) + 1) / (P : ℝ) := by field_simp [hP_pos.ne']
    have hoff : ∑ p₁ ∈ shell, ∑ p₂ ∈ shell.erase p₁,
          (1 / ((p₁ : ℝ) * (p₂ : ℝ))) * W (Int.natAbs ((p₁ : ℤ) - (p₂ : ℤ))) ≤
        (2 / (P : ℝ)) * ∑ d ∈ Finset.Icc 1 P, W d := by
      have hinner_p₁ : ∀ p₁ ∈ shell,
          ∑ p₂ ∈ shell.erase p₁,
            (1 / ((p₁ : ℝ) * (p₂ : ℝ))) * W (Int.natAbs ((p₁ : ℤ) - (p₂ : ℤ))) ≤
          (2 / ((P : ℝ) * (P : ℝ))) * ∑ d ∈ Finset.Icc 1 P, W d := by
        intro p₁ hp₁
        rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1 with ⟨hp1_lo, hp1_hi⟩
        have hle_P2 : ∑ p₂ ∈ shell.erase p₁,
              (1 / ((p₁ : ℝ) * (p₂ : ℝ))) * W (Int.natAbs ((p₁ : ℤ) - (p₂ : ℤ))) ≤
            (1 / ((P : ℝ) * (P : ℝ))) *
              ∑ p₂ ∈ shell.erase p₁, W (Int.natAbs ((p₁ : ℤ) - (p₂ : ℤ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun p₂ hp₂ => ?_
          have hp2_ge : (P : ℝ) ≤ (p₂ : ℝ) := by
            exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp₂)).1).1.le
          have hp1_ge : (P : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp1_lo.le
          have hinv : 1 / ((p₁ : ℝ) * (p₂ : ℝ)) ≤ 1 / ((P : ℝ) * (P : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul hp1_ge hp2_ge hP_pos.le (by linarith))
          exact mul_le_mul_of_nonneg_right hinv (hW_nn _)
        have hsplit_lt_gt : ∑ p₂ ∈ shell.erase p₁, W (Int.natAbs ((p₁ : ℤ) - (p₂ : ℤ))) ≤
            2 * ∑ d ∈ Finset.Icc 1 P, W d := by
          let Slt := (shell.erase p₁).filter (fun p₂ => p₂ < p₁)
          let Sgt := (shell.erase p₁).filter (fun p₂ => p₁ < p₂)
          have hdisj : Disjoint Slt Sgt := Finset.disjoint_left.mpr fun x h1 h2 => by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          have hunion : shell.erase p₁ = Slt ∪ Sgt := by
            ext p₂; simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hne, hm⟩; rcases lt_or_gt_of_ne hne with h | h
              · left; exact ⟨⟨hne, hm⟩, h⟩
              · right; exact ⟨⟨hne, hm⟩, h⟩
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          rw [hunion, Finset.sum_union hdisj]
          have hlt_le : ∑ p₂ ∈ Slt, W (Int.natAbs ((p₁ : ℤ) - (p₂ : ℤ))) ≤ ∑ d ∈ Finset.Icc 1 P, W d := by
            have h1 : ∑ p₂ ∈ Slt, W (Int.natAbs ((p₁ : ℤ) - (p₂ : ℤ))) =
                ∑ p₂ ∈ Slt, W (p₁ - p₂) := by
              refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
              have hlt : p₂ < p₁ := (Finset.mem_filter.mp hp₂).2
              congr 1; omega
            rw [h1, ← Finset.sum_image (f := W) (g := fun p₂ => p₁ - p₂) (fun a ha b hb he => by
              have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
              have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
              dsimp only at he; omega)]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => hW_nn d)
            intro d hd
            rcases Finset.mem_image.mp hd with ⟨p₂, hp₂, rfl⟩
            have hlt : p₂ < p₁ := (Finset.mem_filter.mp hp₂).2
            have hp2_lo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase
              (Finset.mem_filter.mp hp₂).1)).1).1
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hgt_le : ∑ p₂ ∈ Sgt, W (Int.natAbs ((p₁ : ℤ) - (p₂ : ℤ))) ≤ ∑ d ∈ Finset.Icc 1 P, W d := by
            have h1 : ∑ p₂ ∈ Sgt, W (Int.natAbs ((p₁ : ℤ) - (p₂ : ℤ))) =
                ∑ p₂ ∈ Sgt, W (p₂ - p₁) := by
              refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
              have hgt : p₁ < p₂ := (Finset.mem_filter.mp hp₂).2
              congr 1; omega
            rw [h1, ← Finset.sum_image (f := W) (g := fun p₂ => p₂ - p₁) (fun a ha b hb he => by
              have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
              have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
              dsimp only at he; omega)]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => hW_nn d)
            intro d hd
            rcases Finset.mem_image.mp hd with ⟨p₂, hp₂, rfl⟩
            have hgt : p₁ < p₂ := (Finset.mem_filter.mp hp₂).2
            have hp2_hi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase
              (Finset.mem_filter.mp hp₂).1)).1).2
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          linarith
        calc
          ∑ p₂ ∈ shell.erase p₁, (1 / ((p₁ : ℝ) * (p₂ : ℝ))) * W (Int.natAbs ((p₁ : ℤ) - (p₂ : ℤ)))
            ≤ (1 / ((P : ℝ) * (P : ℝ))) * (2 * ∑ d ∈ Finset.Icc 1 P, W d) :=
              hle_P2.trans (mul_le_mul_of_nonneg_left hsplit_lt_gt (by positivity))
          _ = (2 / ((P : ℝ) * (P : ℝ))) * ∑ d ∈ Finset.Icc 1 P, W d := by ring
      calc
        ∑ p₁ ∈ shell, ∑ p₂ ∈ shell.erase p₁,
            (1 / ((p₁ : ℝ) * (p₂ : ℝ))) * W (Int.natAbs ((p₁ : ℤ) - (p₂ : ℤ)))
          ≤ ∑ _p₁ ∈ shell, ((2 / ((P : ℝ) * (P : ℝ))) * ∑ d ∈ Finset.Icc 1 P, W d) :=
            Finset.sum_le_sum hinner_p₁
        _ = (shell.card : ℝ) * ((2 / ((P : ℝ) * (P : ℝ))) * ∑ d ∈ Finset.Icc 1 P, W d) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (P : ℝ) * ((2 / ((P : ℝ) * (P : ℝ))) * ∑ d ∈ Finset.Icc 1 P, W d) := by
            have hsum_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 P, W d := Finset.sum_nonneg fun d _ => hW_nn d
            gcongr
        _ = (2 / (P : ℝ)) * ∑ d ∈ Finset.Icc 1 P, W d := by field_simp [hP_pos.ne']
    linarith
  -- Bound `∑_{d ∈ Icc 1 P} W d` by covering `Icc 1 P` with `P / B_len + 1` blocks of length `B_len`.
  have hsum_W : ∑ d ∈ Finset.Icc 1 P, W d ≤
      ((P / B_len + 1 : ℕ) : ℝ) *
        (2 * (Real.log (H : ℝ) + 1) +
          (1 / (((M_lo + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2)) := by
    have hcov : Finset.Icc 1 P ⊆
        (Finset.range (P / B_len + 1)).biUnion (fun b => Finset.Icc (b * B_len + 1) (b * B_len + B_len)) := by
      intro d hd
      rcases Finset.mem_Icc.mp hd with ⟨hd1, hdP⟩
      refine Finset.mem_biUnion.mpr ⟨(d - 1) / B_len, Finset.mem_range.mpr ?_, Finset.mem_Icc.mpr ?_⟩
      · have : (d - 1) / B_len ≤ P / B_len := Nat.div_le_div_right (by omega)
        omega
      · have hmod := Nat.div_add_mod (d - 1) B_len
        have hlt := Nat.mod_lt (d - 1) hB
        have hcomm : (d - 1) / B_len * B_len = B_len * ((d - 1) / B_len) := Nat.mul_comm _ _
        omega
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun d _ _ => hW_nn d)).trans
      (sum_biUnion_le_of_nonneg _ _ W hW_nn)
    have hblock : ∀ b ∈ Finset.range (P / B_len + 1),
        ∑ d ∈ Finset.Icc (b * B_len + 1) (b * B_len + B_len), W d ≤
          2 * (Real.log (H : ℝ) + 1) +
            (1 / (((M_lo + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2) := by
      intro b _
      have hsep_b : ∀ d₁ ∈ Finset.Icc (b * B_len + 1) (b * B_len + B_len),
          ∀ d₂ ∈ Finset.Icc (b * B_len + 1) (b * B_len + B_len),
          d₁ ≠ d₂ → η ≤ distToInt (((d₁ : ℤ) - (d₂ : ℤ) : ℝ) * α) := by
        intro d₁ hd₁ d₂ hd₂ hne
        rcases Finset.mem_Icc.mp hd₁ with ⟨h1lo, h1hi⟩
        rcases Finset.mem_Icc.mp hd₂ with ⟨h2lo, h2hi⟩
        exact hsep d₁ d₂ hne (by omega)
      have hsp := sum_min_inv_dist_le_of_separated hη0 hη12 (by linarith : 0 ≤ Real.log (H : ℝ) + 1)
        (by positivity : 0 ≤ 1 / (2 * ((M_lo + 1 : ℕ) : ℝ))) hsep_b
      have hcoeff : 2 * ((1 / (2 * ((M_lo + 1 : ℕ) : ℝ))) / η) =
          1 / (((M_lo + 1 : ℕ) : ℝ) * η) := by ring
      rw [hcoeff] at hsp
      exact hsp
    calc
      ∑ d ∈ Finset.Icc 1 P, W d
        ≤ ∑ b ∈ Finset.range (P / B_len + 1),
            ∑ d ∈ Finset.Icc (b * B_len + 1) (b * B_len + B_len), W d := h1
      _ ≤ ∑ _b ∈ Finset.range (P / B_len + 1),
            (2 * (Real.log (H : ℝ) + 1) +
              (1 / (((M_lo + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2)) :=
          Finset.sum_le_sum hblock
      _ = ((P / B_len + 1 : ℕ) : ℝ) *
            (2 * (Real.log (H : ℝ) + 1) +
              (1 / (((M_lo + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hblocks_ratio : (2 / (P : ℝ)) * ((P / B_len + 1 : ℕ) : ℝ) ≤ 2 / (B_len : ℝ) + 2 / (P : ℝ) := by
    have hdiv : ((P / B_len : ℕ) : ℝ) ≤ (P : ℝ) / (B_len : ℝ) := Nat.cast_div_le
    push_cast
    have h1 : (2 / (P : ℝ)) * ((P : ℝ) / (B_len : ℝ) + 1) = 2 / (B_len : ℝ) + 2 / (P : ℝ) := by
      field_simp [hP_pos.ne']
    have h2P : (0 : ℝ) ≤ 2 / (P : ℝ) := by positivity
    nlinarith
  have hinner_all : ∑ m ∈ Finset.Ioc M_lo M_hi, ((1 : ℝ) / (m : ℝ)) * ‖F m‖ ^ 2 ≤
      (Real.log (H : ℝ) + 1) / (P : ℝ) +
        (2 / (B_len : ℝ) + 2 / (P : ℝ)) *
          (2 * (Real.log (H : ℝ) + 1) +
            (1 / (((M_lo + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2)) := by
    have h1 : ∑ p₁ ∈ shell, ∑ p₂ ∈ shell, (1 / ((p₁ : ℝ) * (p₂ : ℝ))) *
          ‖∑ m ∈ Finset.Ioc M_lo M_hi, ((1 / (m : ℝ) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * (m : ℂ) * ((((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) * α : ℂ) * Complex.I)‖ ≤
        ∑ p₁ ∈ shell, ∑ p₂ ∈ shell, (1 / ((p₁ : ℝ) * (p₂ : ℝ))) *
          (if p₁ = p₂ then Real.log (H : ℝ) + 1 else W (Int.natAbs ((p₁ : ℤ) - (p₂ : ℤ)))) :=
      Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ =>
        mul_le_mul_of_nonneg_left (hinner_le p₁ hp₁ p₂ hp₂) (by positivity)
    have hfactor_nn : 0 ≤ 2 * (Real.log (H : ℝ) + 1) +
        (1 / (((M_lo + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2) := by
      have hlog_nn : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [one_le_div hη0]; linarith)
      positivity
    calc
      ∑ m ∈ Finset.Ioc M_lo M_hi, ((1 : ℝ) / (m : ℝ)) * ‖F m‖ ^ 2
        ≤ (Real.log (H : ℝ) + 1) / (P : ℝ) + (2 / (P : ℝ)) * ∑ d ∈ Finset.Icc 1 P, W d :=
          (hexpand.trans h1).trans hpair_bound
      _ ≤ (Real.log (H : ℝ) + 1) / (P : ℝ) +
            ((2 / (P : ℝ)) * ((P / B_len + 1 : ℕ) : ℝ)) *
              (2 * (Real.log (H : ℝ) + 1) +
                (1 / (((M_lo + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2)) := by
          have := mul_le_mul_of_nonneg_left hsum_W (by positivity : (0 : ℝ) ≤ 2 / (P : ℝ))
          linarith
      _ ≤ (Real.log (H : ℝ) + 1) / (P : ℝ) +
            (2 / (B_len : ℝ) + 2 / (P : ℝ)) *
              (2 * (Real.log (H : ℝ) + 1) +
                (1 / (((M_lo + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2)) := by
          gcongr
  have hsq_fin := hcs.trans (mul_le_mul_of_nonneg_left hinner_all (by linarith))
  exact Real.le_sqrt_of_sq_le hsq_fin

end BilinearHelpers

section BilinearMainBound

/-- Unified bilinear exponential-sum bound on `Finset.Ioc L H` via Set A (sieve),
Set B overlap (two primes in the same dyadic shell), Set B boundary strips, and Set B
decoupled rectangles. -/
lemma bilinear_exp_sum_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {L H X₀ K₁ K₂ B_len : ℕ} (hH : 16 ≤ H) (hLH : L < H)
    (hK₁_ge2 : 2 ≤ K₁) (hK : K₁ < K₂) (hX₀_le : X₀ ≤ 2 ^ K₁)
    (hK2_le_log : (K₂ : ℝ) ≤ Real.log (H : ℝ) / 10) (hB : 1 ≤ B_len)
    (hdyadic : ∀ P : ℕ, X₀ ≤ P →
      (2 / 5 : ℝ) / Real.log (2 * (P : ℝ)) ≤
        ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        (3 / 2 : ℝ) / Real.log (P : ℝ))
    {α η : ℝ} (hη0 : 0 < η) (hη12 : η ≤ 1 / 2)
    (hsep : ∀ d₁ d₂ : ℕ, d₁ ≠ d₂ → Int.natAbs ((d₁ : ℤ) - (d₂ : ℤ)) < B_len →
      η ≤ distToInt (((d₁ : ℤ) - (d₂ : ℤ) : ℝ) * α)) :
    ‖∑ h ∈ Finset.Ioc L H, (star (χ (h : ZMod q)) / (h : ℂ)) *
        Complex.exp (2 * Real.pi * (h : ℂ) * (α : ℂ) * Complex.I)‖ ≤
      Real.exp 1 * (1 + Real.log (H : ℝ)) *
        Real.exp (-(2 / 5 : ℝ) * Real.log ((K₂ : ℝ) / ((K₁ : ℝ) + 1))) +
      (Real.log (H : ℝ) + 1) * (18 / (K₁ : ℝ)) +
      15 * (Real.log (K₂ : ℝ) + 1) +
      ∑ k ∈ Finset.Ico K₁ K₂,
        let P := 2 ^ k
        let M_lo := if L = 0 then 0 else L / P + 1
        Real.sqrt ((Real.log (H : ℝ) + 1) *
          ((Real.log (H : ℝ) + 1) / (P : ℝ) +
            (2 / (B_len : ℝ) + 2 / (P : ℝ)) *
              (2 * (Real.log (H : ℝ) + 1) +
                (1 / (((M_lo + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2)))) := by
  let Pset := (Finset.Ioc (2 ^ K₁) (2 ^ K₂)).filter Nat.Prime
  let shell : ℕ → Finset ℕ := fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
  let gterm : ℕ → ℂ := fun h => (star (χ (h : ZMod q)) / (h : ℂ)) *
    Complex.exp (2 * Real.pi * (h : ℂ) * (α : ℂ) * Complex.I)
  have hgterm_norm : ∀ h : ℕ, 1 ≤ h → ‖gterm h‖ ≤ (1 : ℝ) / (h : ℝ) := by
    intro h hh
    dsimp [gterm]
    rw [norm_mul, norm_div, Complex.norm_conj, Complex.norm_natCast,
      show 2 * (Real.pi : ℂ) * (h : ℂ) * (α : ℂ) * Complex.I =
        ((2 * Real.pi * (h : ℝ) * α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact div_le_div_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (by positivity)
  -- Partition `Ioc L H` into `S_A` (no prime in `Pset`), `S_ov` (two primes in some `shell k`),
  -- and `S_main` (the remaining elements).
  let hasOv : ℕ → Prop := fun h =>
    ∃ k ∈ Finset.Ico K₁ K₂, ∃ p₁ ∈ shell k, ∃ p₂ ∈ shell k, p₁ * p₂ ∣ h
  let S_A := (Finset.Ioc L H).filter (fun h => ∀ p ∈ Pset, ¬ p ∣ h)
  let S_B := (Finset.Ioc L H).filter (fun h => ∃ p ∈ Pset, p ∣ h)
  let S_ov := S_B.filter hasOv
  let S_main := S_B.filter (fun h => ¬ hasOv h)
  have hpart1 : ∑ h ∈ Finset.Ioc L H, gterm h =
      (∑ h ∈ S_A, gterm h) + (∑ h ∈ S_ov, gterm h) + ∑ h ∈ S_main, gterm h := by
    have hdisjAB : Disjoint S_A S_B := Finset.disjoint_left.mpr fun h h1 h2 => by
      rcases (Finset.mem_filter.mp h2).2 with ⟨p, hp, hpd⟩
      exact (Finset.mem_filter.mp h1).2 p hp hpd
    have hunionAB : Finset.Ioc L H = S_A ∪ S_B := by
      ext h; simp only [S_A, S_B, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hh; by_cases hex : ∃ p ∈ Pset, p ∣ h
        · right; exact ⟨hh, hex⟩
        · left; exact ⟨hh, fun p hp hpd => hex ⟨p, hp, hpd⟩⟩
      · rintro (⟨hh, _⟩ | ⟨hh, _⟩) <;> exact hh
    have hdisjOM : Disjoint S_ov S_main := Finset.disjoint_left.mpr fun h h1 h2 =>
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunionOM : S_B = S_ov ∪ S_main := by
      ext h; simp only [S_ov, S_main, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hh; by_cases ho : hasOv h
        · left; exact ⟨hh, ho⟩
        · right; exact ⟨hh, ho⟩
      · rintro (⟨hh, _⟩ | ⟨hh, _⟩) <;> exact hh
    rw [hunionAB, Finset.sum_union hdisjAB, hunionOM, Finset.sum_union hdisjOM, add_assoc]
  -- Bound 1: Set A via `sieve_no_prime_in_interval_le` + `sum_inv_primes_dyadic_range_ge`.
  have hbound_A : ‖∑ h ∈ S_A, gterm h‖ ≤
      Real.exp 1 * (1 + Real.log (H : ℝ)) *
        Real.exp (-(2 / 5 : ℝ) * Real.log ((K₂ : ℝ) / ((K₁ : ℝ) + 1))) := by
    have hsub : S_A ⊆ (Finset.Icc 1 H).filter (fun h => ∀ p ∈ Pset, ¬ p ∣ h) := by
      intro h hh
      rcases Finset.mem_filter.mp hh with ⟨hIoc, hall⟩
      rcases Finset.mem_Ioc.mp hIoc with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, hall⟩
    have htri : ‖∑ h ∈ S_A, gterm h‖ ≤
        ∑ h ∈ (Finset.Icc 1 H).filter (fun h => ∀ p ∈ Pset, ¬ p ∣ h), (1 : ℝ) / (h : ℝ) := by
      calc
        ‖∑ h ∈ S_A, gterm h‖ ≤ ∑ h ∈ S_A, ‖gterm h‖ := norm_sum_le _ _
        _ ≤ ∑ h ∈ S_A, (1 : ℝ) / (h : ℝ) :=
            Finset.sum_le_sum fun h hh => hgterm_norm h (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hh).1).1; omega)
        _ ≤ ∑ h ∈ (Finset.Icc 1 H).filter (fun h => ∀ p ∈ Pset, ¬ p ∣ h), (1 : ℝ) / (h : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hsieve := sieve_no_prime_in_interval_le hH hK hK2_le_log
    have hprime_lo := sum_inv_primes_dyadic_range_ge (fun P hP => (hdyadic P hP).1) hX₀_le hK
    have hexp_le : Real.exp (-(4 / 5 : ℝ) * ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) ≤
        Real.exp (-(2 / 5 : ℝ) * Real.log ((K₂ : ℝ) / ((K₁ : ℝ) + 1))) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (htri.trans hsieve).trans (by gcongr)
  -- Bound 2: Set B overlap `S_ov`.
  have hbound_ov : ‖∑ h ∈ S_ov, gterm h‖ ≤ (Real.log (H : ℝ) + 1) * (18 / (K₁ : ℝ)) := by
    have htri : ‖∑ h ∈ S_ov, gterm h‖ ≤ ∑ h ∈ S_ov, (1 : ℝ) / (h : ℝ) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh =>
        hgterm_norm h (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).1).1; omega))
    have hcov : S_ov ⊆ (Finset.Ico K₁ K₂).biUnion fun k =>
        (shell k).biUnion fun p₁ => (shell k).biUnion fun p₂ =>
          (Finset.Icc 1 H).image (fun m => p₁ * p₂ * m) := by
      intro h hh
      rcases Finset.mem_filter.mp hh with ⟨hB, ⟨k, hk, p₁, hp₁, p₂, hp₂, ⟨m, hm⟩⟩⟩
      rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hB).1 with ⟨hh1, hhH⟩
      have hm1 : 1 ≤ m := by
        by_contra h0; have : m = 0 := by omega
        rw [this, mul_zero] at hm; omega
      have hp1_pos : 1 ≤ p₁ := (Finset.mem_filter.mp hp₁).2.one_le
      have hp2_pos : 1 ≤ p₂ := (Finset.mem_filter.mp hp₂).2.one_le
      have hp12 : 1 ≤ p₁ * p₂ := Nat.mul_pos hp1_pos hp2_pos
      have hmH : m ≤ H := by nlinarith
      exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_biUnion.mpr ⟨p₁, hp₁,
        Finset.mem_biUnion.mpr ⟨p₂, hp₂, Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmH⟩, hm.symm⟩⟩⟩⟩
    have hsum_ov : ∑ h ∈ S_ov, (1 : ℝ) / (h : ℝ) ≤
        (∑ m ∈ Finset.Icc 1 H, (1 : ℝ) / (m : ℝ)) *
          ∑ k ∈ Finset.Ico K₁ K₂, (∑ p ∈ shell k, (1 : ℝ) / (p : ℝ)) ^ 2 := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun h : ℕ => (1 : ℝ) / (h : ℝ)) hcov
        (fun _ _ _ => by positivity)
      have h2 : ∑ h ∈ (Finset.Ico K₁ K₂).biUnion (fun k =>
            (shell k).biUnion fun p₁ => (shell k).biUnion fun p₂ =>
              (Finset.Icc 1 H).image (fun m => p₁ * p₂ * m)), (1 : ℝ) / (h : ℝ) ≤
          ∑ k ∈ Finset.Ico K₁ K₂, ∑ p₁ ∈ shell k, ∑ p₂ ∈ shell k,
            ∑ m ∈ Finset.Icc 1 H, (1 : ℝ) / ((p₁ * p₂ * m : ℕ) : ℝ) := by
        refine (sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)).trans
          (Finset.sum_le_sum fun k _ => ?_)
        refine (sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)).trans
          (Finset.sum_le_sum fun p₁ _ => ?_)
        refine (sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)).trans
          (Finset.sum_le_sum fun p₂ _ => ?_)
        exact Finset.sum_image_le_of_nonneg fun _ _ => by positivity
      have h3 : (∑ k ∈ Finset.Ico K₁ K₂, ∑ p₁ ∈ shell k, ∑ p₂ ∈ shell k,
            ∑ m ∈ Finset.Icc 1 H, (1 : ℝ) / ((p₁ * p₂ * m : ℕ) : ℝ)) =
          (∑ m ∈ Finset.Icc 1 H, (1 : ℝ) / (m : ℝ)) *
            ∑ k ∈ Finset.Ico K₁ K₂, (∑ p ∈ shell k, (1 : ℝ) / (p : ℝ)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm, sq, mul_assoc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        push_cast; ring
      exact (h1.trans h2).trans h3.le
    have hharm := sum_inv_Icc_le_log_add_one H (by omega)
    have hsq := sum_sq_dyadic_prime_inv_le (fun P hP => (hdyadic P hP).2) hX₀_le hK₁_ge2 hK.le
    exact (htri.trans hsum_ov).trans (mul_le_mul hharm hsq
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H) : (1 : ℝ) ≤ (H : ℝ))]))
  -- Bound 3: `S_main` — exact decomposition by maximum shell `k ∈ Ico K₁ K₂` and unique `p ∈ shell k`.
  let noPrimeAbove : ℕ → ℕ → Prop := fun k m =>
    ∀ p ∈ (Finset.Ioc (2 ^ k) (2 ^ K₂)).filter Nat.Prime, ¬ p ∣ m
  let S_k : ℕ → Finset ℕ := fun k =>
    S_main.filter (fun h => (∃ p ∈ shell k, p ∣ h) ∧ ∀ j ∈ Finset.Ico (k + 1) K₂, ∀ p ∈ shell j, ¬ p ∣ h)
  have hSmain_part : ∑ h ∈ S_main, gterm h = ∑ k ∈ Finset.Ico K₁ K₂, ∑ h ∈ S_k k, gterm h := by
    have hdisj : ((Finset.Ico K₁ K₂ : Finset ℕ) : Set ℕ).PairwiseDisjoint S_k := by
      intro k₁ hk₁ k₂ hk₂ hne
      change Disjoint (S_k k₁) (S_k k₂)
      rw [Finset.disjoint_left]
      intro h h1 h2
      simp only [S_k, Finset.mem_filter] at h1 h2
      rcases h1.2 with ⟨⟨p₁, hp₁, hpd₁⟩, hno₁⟩
      rcases h2.2 with ⟨⟨p₂, hp₂, hpd₂⟩, hno₂⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hno₁ k₂ (Finset.mem_Ico.mpr ⟨by omega, (Finset.mem_Ico.mp hk₂).2⟩) p₂ hp₂ hpd₂
      · exact hno₂ k₁ (Finset.mem_Ico.mpr ⟨by omega, (Finset.mem_Ico.mp hk₁).2⟩) p₁ hp₁ hpd₁
    have hunion : S_main = (Finset.Ico K₁ K₂).biUnion S_k := by
      ext h
      simp only [Finset.mem_biUnion]
      constructor
      · intro hh
        have hB := (Finset.mem_filter.mp hh).1
        rcases (Finset.mem_filter.mp hB).2 with ⟨p₀, hp₀, hp₀d⟩
        let ks := (Finset.Ico K₁ K₂).filter (fun k => ∃ p ∈ shell k, p ∣ h)
        have hks_ne : ks.Nonempty := by
          have hp₀_bi : p₀ ∈ (Finset.Ico K₁ K₂).biUnion shell := by
            rw [← dyadic_prime_shells_partition K₁ K₂ hK.le]; exact hp₀
          rcases Finset.mem_biUnion.mp hp₀_bi with ⟨k₀, hk₀, hp₀s⟩
          exact ⟨k₀, Finset.mem_filter.mpr ⟨hk₀, ⟨p₀, hp₀s, hp₀d⟩⟩⟩
        let kmax := ks.max' hks_ne
        have hkmax_mem := Finset.mem_filter.mp (Finset.max'_mem ks hks_ne)
        refine ⟨kmax, hkmax_mem.1, ?_⟩
        simp only [S_k, Finset.mem_filter]
        refine ⟨hh, hkmax_mem.2, fun j hj p hp hpd => ?_⟩
        have hj_mem : j ∈ ks := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hkmax_mem.1).1; have := (Finset.mem_Ico.mp hj).1; omega,
            (Finset.mem_Ico.mp hj).2⟩, ⟨p, hp, hpd⟩⟩
        have hle := Finset.le_max' ks j hj_mem
        have := (Finset.mem_Ico.mp hj).1
        omega
      · rintro ⟨k, _, hk⟩
        simp only [S_k, Finset.mem_filter] at hk
        exact hk.1
    conv_lhs => rw [hunion]
    rw [Finset.sum_biUnion hdisj]
  -- For each `k ∈ Ico K₁ K₂`, `S_k k` bijects with pairs `(p, m)` where `p ∈ shell k`, `noPrimeAbove k m`, `L < p * m ≤ H`.
  have hSk_bound : ∀ k ∈ Finset.Ico K₁ K₂,
      let P := 2 ^ k
      let M_lo := if L = 0 then 0 else L / P + 1
      ‖∑ h ∈ S_k k, gterm h‖ ≤
        15 / (k : ℝ) +
        Real.sqrt ((Real.log (H : ℝ) + 1) *
          ((Real.log (H : ℝ) + 1) / (P : ℝ) +
            (2 / (B_len : ℝ) + 2 / (P : ℝ)) *
              (2 * (Real.log (H : ℝ) + 1) +
                (1 / (((M_lo + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2)))) := by
    intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
    let P := 2 ^ k
    let M_lo := if L = 0 then 0 else L / P + 1
    let M_hi := H / (2 * P)
    have hP_ge2 : 2 ≤ P := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hP_ge_X0 : X₀ ≤ P := hX₀_le.trans (Nat.pow_le_pow_right (by norm_num) hk1)
    let mCond : ℕ → Prop := fun m => noPrimeAbove k m ∧ ¬ hasOv m
    let pairs_k : Finset (ℕ × ℕ) :=
      ((shell k) ×ˢ ((Finset.Icc 1 H).filter mCond)).filter (fun pm => L < pm.1 * pm.2 ∧ pm.1 * pm.2 ≤ H)
    have hbij_k : ∑ h ∈ S_k k, gterm h =
        ∑ pm ∈ pairs_k, gterm (pm.1 * pm.2) := by
      refine (Finset.sum_nbij (fun pm : ℕ × ℕ => pm.1 * pm.2) ?_ ?_ ?_ (fun _ _ => rfl)).symm
      · intro pm hpm
        rcases Finset.mem_filter.mp hpm with ⟨hprod, hlo, hhi⟩
        rcases Finset.mem_product.mp hprod with ⟨hp, hm⟩
        rcases Finset.mem_filter.mp hm with ⟨_, hno_m, hnot_ov_m⟩
        have hprime_p := (Finset.mem_filter.mp hp).2
        have hno_above : ∀ j ∈ Finset.Ico (k + 1) K₂, ∀ q' ∈ shell j, ¬ q' ∣ pm.1 * pm.2 := by
          intro j hj q' hq' hq'd
          have hq'prime := (Finset.mem_filter.mp hq').2
          rcases hq'prime.dvd_mul.mp hq'd with h1 | h2
          · have heq := (Nat.prime_dvd_prime_iff_eq hq'prime hprime_p).mp h1
            have hdisj := dyadic_prime_shells_pairwiseDisjoint K₁ K₂ hk
              (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hj).1; omega, (Finset.mem_Ico.mp hj).2⟩)
              (by have := (Finset.mem_Ico.mp hj).1; omega)
            exact Finset.disjoint_left.mp hdisj hp (heq ▸ hq')
          · have hq'_in : q' ∈ (Finset.Ioc (2 ^ k) (2 ^ K₂)).filter Nat.Prime := by
              rw [dyadic_prime_shells_partition k K₂ (by omega)]
              exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hj).1; omega, (Finset.mem_Ico.mp hj).2⟩, hq'⟩
            exact hno_m q' hq'_in h2
        have hnot_ov : ¬ hasOv (pm.1 * pm.2) := by
          rintro ⟨j, hj, q₁, hq₁, q₂, hq₂, hq12⟩
          rcases lt_trichotomy j k with hlt | hjk | hgt
          · have hq1p := (Finset.mem_filter.mp hq₁).2
            have hq2p := (Finset.mem_filter.mp hq₂).2
            have hdisj := dyadic_prime_shells_pairwiseDisjoint K₁ K₂ hj hk (by omega)
            have hne1 : q₁ ≠ pm.1 := fun h => Finset.disjoint_left.mp hdisj hq₁ (h ▸ hp)
            have hne2 : q₂ ≠ pm.1 := fun h => Finset.disjoint_left.mp hdisj hq₂ (h ▸ hp)
            have hcop12 : Nat.Coprime (q₁ * q₂) pm.1 :=
              ((hq1p.coprime_iff_not_dvd.mpr fun h =>
                hne1 ((Nat.prime_dvd_prime_iff_eq hq1p hprime_p).mp h)).mul_left
               (hq2p.coprime_iff_not_dvd.mpr fun h =>
                hne2 ((Nat.prime_dvd_prime_iff_eq hq2p hprime_p).mp h)))
            have hdvd_m : q₁ * q₂ ∣ pm.2 := hcop12.dvd_of_dvd_mul_left hq12
            exact hnot_ov_m ⟨j, hj, q₁, hq₁, q₂, hq₂, hdvd_m⟩
          · rw [hjk] at hq₁ hq₂
            have hq1p := (Finset.mem_filter.mp hq₁).2
            have hq2p := (Finset.mem_filter.mp hq₂).2
            have hq1_dvd : q₁ ∣ pm.1 * pm.2 := dvd_trans (dvd_mul_right q₁ q₂) hq12
            rcases hq1p.dvd_mul.mp hq1_dvd with h1 | h2
            · have heq1 : q₁ = pm.1 := (Nat.prime_dvd_prime_iff_eq hq1p hprime_p).mp h1
              rw [heq1] at hq12
              have hq2_m : q₂ ∣ pm.2 := (mul_dvd_mul_iff_left hprime_p.ne_zero).mp hq12
              have hq2_in : q₂ ∈ (Finset.Ioc (2 ^ k) (2 ^ K₂)).filter Nat.Prime := by
                rw [dyadic_prime_shells_partition k K₂ (by omega)]
                exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, hk2⟩, hq₂⟩
              exact hno_m q₂ hq2_in hq2_m
            · have hq1_in : q₁ ∈ (Finset.Ioc (2 ^ k) (2 ^ K₂)).filter Nat.Prime := by
                rw [dyadic_prime_shells_partition k K₂ (by omega)]
                exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, hk2⟩, hq₁⟩
              exact hno_m q₁ hq1_in h2
          · exact hno_above j (Finset.mem_Ico.mpr ⟨by omega, (Finset.mem_Ico.mp hj).2⟩) q₁ hq₁
              (dvd_trans (dvd_mul_right q₁ q₂) hq12)
        simp only [S_k, Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, ⟨pm.1, ?_, dvd_mul_right pm.1 pm.2⟩⟩, hnot_ov⟩,
          ⟨pm.1, hp, dvd_mul_right pm.1 pm.2⟩, hno_above⟩
        dsimp [Pset]
        rw [dyadic_prime_shells_partition K₁ K₂ hK.le]
        exact Finset.mem_biUnion.mpr ⟨k, hk, hp⟩
      · intro pm₁ hpm₁ pm₂ hpm₂ heq
        dsimp only at heq
        rcases Finset.mem_filter.mp hpm₁ with ⟨hprod₁, _⟩
        rcases Finset.mem_filter.mp hpm₂ with ⟨hprod₂, _⟩
        rcases Finset.mem_product.mp hprod₁ with ⟨hp₁, hm₁⟩
        rcases Finset.mem_product.mp hprod₂ with ⟨hp₂, hm₂⟩
        have hp1p := (Finset.mem_filter.mp hp₁).2
        have hp2p := (Finset.mem_filter.mp hp₂).2
        have hp1_dvd : pm₁.1 ∣ pm₂.1 * pm₂.2 := heq ▸ dvd_mul_right pm₁.1 pm₁.2
        rcases hp1p.dvd_mul.mp hp1_dvd with h1 | h2
        · have heqp : pm₁.1 = pm₂.1 := (Nat.prime_dvd_prime_iff_eq hp1p hp2p).mp h1
          have heqm : pm₁.2 = pm₂.2 := Nat.eq_of_mul_eq_mul_left hp1p.pos (heqp ▸ heq)
          exact Prod.ext heqp heqm
        · have hp1_in : pm₁.1 ∈ (Finset.Ioc (2 ^ k) (2 ^ K₂)).filter Nat.Prime := by
            rw [dyadic_prime_shells_partition k K₂ (by omega)]
            exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, hk2⟩, hp₁⟩
          exact absurd h2 ((Finset.mem_filter.mp hm₂).2.1 pm₁.1 hp1_in)
      · intro h hh
        simp only [Finset.mem_coe, S_k, Finset.mem_filter] at hh
        rcases hh with ⟨hmain, ⟨p, hp, hpd⟩, hno_above⟩
        rcases Finset.mem_filter.mp hmain with ⟨hB, hnot_ov⟩
        rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hB).1 with ⟨hhlo, hhhi⟩
        have hprime_p := (Finset.mem_filter.mp hp).2
        let m := h / p
        have hpm_eq : p * m = h := Nat.mul_div_cancel' hpd
        have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hprime_p.pos
        have hmH : m ≤ H := (Nat.div_le_self h p).trans hhhi
        have hno_m : noPrimeAbove k m := by
          intro q' hq' hq'm
          rw [dyadic_prime_shells_partition k K₂ (by omega)] at hq'
          rcases Finset.mem_biUnion.mp hq' with ⟨j, hj, hq's⟩
          rcases eq_or_lt_of_le (Finset.mem_Ico.mp hj).1 with rfl | hgt
          · exact hnot_ov ⟨k, hk, p, hp, q', hq's, hpm_eq ▸ mul_dvd_mul_left p hq'm⟩
          · exact hno_above j (Finset.mem_Ico.mpr ⟨by omega, (Finset.mem_Ico.mp hj).2⟩) q' hq's
              (hpm_eq ▸ dvd_mul_of_dvd_right hq'm p)
        have hnot_ov_m : ¬ hasOv m := fun ⟨j, hj, q₁, hq₁, q₂, hq₂, hd⟩ =>
          hnot_ov ⟨j, hj, q₁, hq₁, q₂, hq₂, hpm_eq ▸ dvd_mul_of_dvd_right hd p⟩
        exact ⟨(p, m), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmH⟩, ⟨hno_m, hnot_ov_m⟩⟩⟩,
          hpm_eq.symm ▸ hhlo, hpm_eq.symm ▸ hhhi⟩, hpm_eq⟩
    -- Now split `pairs_k` into the decoupled rectangle and the boundary strips!
    let M_sieve_k := (Finset.Ioc M_lo M_hi).filter mCond
    let rect_k := (shell k) ×ˢ M_sieve_k
    have hrect_sub : rect_k ⊆ pairs_k := by
      intro pm hpm
      rcases Finset.mem_product.mp hpm with ⟨hp, hm⟩
      rcases Finset.mem_filter.mp hm with ⟨hmIoc, hno_m⟩
      rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1 with ⟨hpP, hp2P⟩
      rcases Finset.mem_Ioc.mp hmIoc with ⟨hm_lo, hm_hi⟩
      have hhi : pm.1 * pm.2 ≤ H := by
        calc
          pm.1 * pm.2 ≤ (2 * P) * (H / (2 * P)) := Nat.mul_le_mul (by omega) hm_hi
          _ ≤ H := Nat.mul_div_le H (2 * P)
      have hlo : L < pm.1 * pm.2 := by
        have hP_lt : P < pm.1 := hpP
        by_cases hL0 : L = 0
        · subst hL0
          have hm1 : 1 ≤ pm.2 := by dsimp [M_lo] at hm_lo; omega
          exact Nat.mul_pos (by omega) hm1
        · have hMlo : M_lo = L / P + 1 := by dsimp [M_lo]; simp only [hL0, ↓reduceIte]
          rw [hMlo] at hm_lo
          have hdiv := Nat.div_add_mod L P
          have hmod := Nat.mod_lt L (by omega : 0 < P)
          nlinarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hm_hi.trans (Nat.div_le_self H (2 * P))⟩, hno_m⟩⟩,
        hlo, hhi⟩
    have hsplit_rect : ∑ pm ∈ pairs_k, gterm (pm.1 * pm.2) =
        (∑ pm ∈ rect_k, gterm (pm.1 * pm.2)) + ∑ pm ∈ pairs_k \ rect_k, gterm (pm.1 * pm.2) :=
      (Finset.sum_sdiff hrect_sub).symm.trans (add_comm _ _)
    -- Bound boundary strips `pairs_k \ rect_k`.
    have hbdry : ‖∑ pm ∈ pairs_k \ rect_k, gterm (pm.1 * pm.2)‖ ≤ 15 / (k : ℝ) := by
      have hsub_bdry : pairs_k \ rect_k ⊆
          (shell k) ×ˢ (Finset.Ioc (H / (2 * P)) (H / P) ∪
            Finset.Icc (max 1 (L / (2 * P))) (L / P + 1)) := by
        intro pm hpm
        rcases Finset.mem_sdiff.mp hpm with ⟨hpk, hnotr⟩
        rcases Finset.mem_filter.mp hpk with ⟨hprod, hlo, hhi⟩
        rcases Finset.mem_product.mp hprod with ⟨hp, hm⟩
        rcases Finset.mem_filter.mp hm with ⟨hmIcc, hno_m⟩
        rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1 with ⟨hpP, hp2P⟩
        have hm_not_Ioc : ¬ (M_lo < pm.2 ∧ pm.2 ≤ M_hi) := by
          intro h; apply hnotr
          exact Finset.mem_product.mpr ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr h, hno_m⟩⟩
        refine Finset.mem_product.mpr ⟨hp, Finset.mem_union.mpr ?_⟩
        by_cases hhi' : M_hi < pm.2
        · left
          have hP_lt : P < pm.1 := hpP
          have hm_le_HP : pm.2 ≤ H / P := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
          exact Finset.mem_Ioc.mpr ⟨hhi', hm_le_HP⟩
        · right
          have hm_le_lo : pm.2 ≤ M_lo := by omega
          have hm1 : 1 ≤ pm.2 := (Finset.mem_Icc.mp hmIcc).1
          have h2P_eq : 2 ^ (k + 1) = 2 * P := by dsimp [P]; ring
          have h2P_ge : pm.1 ≤ 2 * P := hp2P.trans_eq h2P_eq
          have hL_ge : L / (2 * P) ≤ pm.2 := by
            have : (2 * P) * (L / (2 * P)) ≤ L := Nat.mul_div_le L (2 * P)
            nlinarith
          have hlo_le : pm.2 ≤ L / P + 1 := by
            dsimp [M_lo] at hm_le_lo; split_ifs at hm_le_lo <;> omega
          exact Finset.mem_Icc.mpr ⟨max_le hm1 hL_ge, hlo_le⟩
      have htri : ‖∑ pm ∈ pairs_k \ rect_k, gterm (pm.1 * pm.2)‖ ≤
          ∑ pm ∈ (shell k) ×ˢ (Finset.Ioc (H / (2 * P)) (H / P) ∪
            Finset.Icc (max 1 (L / (2 * P))) (L / P + 1)), (1 : ℝ) / ((pm.1 * pm.2 : ℕ) : ℝ) := by
        calc
          ‖∑ pm ∈ pairs_k \ rect_k, gterm (pm.1 * pm.2)‖
            ≤ ∑ pm ∈ pairs_k \ rect_k, ‖gterm (pm.1 * pm.2)‖ := norm_sum_le _ _
          _ ≤ ∑ pm ∈ pairs_k \ rect_k, (1 : ℝ) / ((pm.1 * pm.2 : ℕ) : ℝ) :=
              Finset.sum_le_sum fun pm hpm => hgterm_norm (pm.1 * pm.2) (by
                have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hpm).1).2.1; omega)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_bdry fun _ _ _ => by positivity
      have hprod_sum : ∑ pm ∈ (shell k) ×ˢ (Finset.Ioc (H / (2 * P)) (H / P) ∪
            Finset.Icc (max 1 (L / (2 * P))) (L / P + 1)), (1 : ℝ) / ((pm.1 * pm.2 : ℕ) : ℝ) =
          (∑ p ∈ shell k, (1 : ℝ) / (p : ℝ)) *
            ∑ m ∈ Finset.Ioc (H / (2 * P)) (H / P) ∪ Finset.Icc (max 1 (L / (2 * P))) (L / P + 1),
              (1 : ℝ) / (m : ℝ) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        push_cast; ring
      have hshell_le : ∑ p ∈ shell k, (1 : ℝ) / (p : ℝ) ≤ 3 / (k : ℝ) := by
        have h1 := (hdyadic P hP_ge_X0).2
        have hpow_eq : 2 * P = 2 ^ (k + 1) := by dsimp [P]; ring
        rw [hpow_eq] at h1
        have hlogP : Real.log (P : ℝ) = (k : ℝ) * Real.log 2 := by
          dsimp [P]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        rw [hlogP] at h1
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have h2 : (3 / 2 : ℝ) / ((k : ℝ) * Real.log 2) ≤ 3 / (k : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hk_pos]; nlinarith
        exact h1.trans h2
      have hstrip_le : ∑ m ∈ Finset.Ioc (H / (2 * P)) (H / P) ∪
            Finset.Icc (max 1 (L / (2 * P))) (L / P + 1), (1 : ℝ) / (m : ℝ) ≤ 5 := by
        have hu : ∑ m ∈ Finset.Ioc (H / (2 * P)) (H / P) ∪
              Finset.Icc (max 1 (L / (2 * P))) (L / P + 1), (1 : ℝ) / (m : ℝ) ≤
            (∑ m ∈ Finset.Ioc (H / (2 * P)) (H / P), (1 : ℝ) / (m : ℝ)) +
              ∑ m ∈ Finset.Icc (max 1 (L / (2 * P))) (L / P + 1), (1 : ℝ) / (m : ℝ) := by
          rw [← Finset.sum_union_inter]
          have hnn : 0 ≤ ∑ m ∈ Finset.Ioc (H / (2 * P)) (H / P) ∩
                Finset.Icc (max 1 (L / (2 * P))) (L / P + 1), (1 : ℝ) / (m : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          linarith
        linarith [sum_inv_boundary_upper H P (by omega), sum_inv_boundary_lower L P (by omega)]
      calc
        ‖∑ pm ∈ pairs_k \ rect_k, gterm (pm.1 * pm.2)‖
          ≤ (∑ p ∈ shell k, (1 : ℝ) / (p : ℝ)) *
              ∑ m ∈ Finset.Ioc (H / (2 * P)) (H / P) ∪
                Finset.Icc (max 1 (L / (2 * P))) (L / P + 1), (1 : ℝ) / (m : ℝ) :=
            htri.trans hprod_sum.le
        _ ≤ (3 / (k : ℝ)) * 5 := mul_le_mul hshell_le hstrip_le
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 15 / (k : ℝ) := by ring
    -- Bound rectangle sum via `shell_rectangle_bound`.
    have hrect_eq : ∑ pm ∈ rect_k, gterm (pm.1 * pm.2) =
        ∑ m ∈ M_sieve_k, (star (χ (m : ZMod q)) / (m : ℂ)) *
          ∑ p ∈ shell k, (star (χ (p : ZMod q)) / (p : ℂ)) *
            Complex.exp (2 * Real.pi * ((p * m : ℕ) : ℂ) * (α : ℂ) * Complex.I) := by
      dsimp [rect_k, gterm]
      rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.cast_mul, map_mul, map_mul]
      push_cast; ring
    have hrect_le := shell_rectangle_bound χ hH hP_ge2 (Nat.div_le_self H (2 * P)) hB
      (Finset.filter_subset mCond (Finset.Ioc M_lo M_hi)) hη0 hη12 hsep
    have hpow_eq : 2 * P = 2 ^ (k + 1) := by dsimp [P]; ring
    rw [hpow_eq] at hrect_le
    rw [hbij_k, hsplit_rect, hrect_eq]
    exact (norm_add_le _ _).trans (by linarith)
  -- Sum `15 / k` over `k ∈ Ico K₁ K₂`: `≤ 15 * (log K₂ + 1)`.
  have hbdry_sum : ∑ k ∈ Finset.Ico K₁ K₂, (15 : ℝ) / (k : ℝ) ≤ 15 * (Real.log (K₂ : ℝ) + 1) := by
    have hsub : Finset.Ico K₁ K₂ ⊆ Finset.Icc 1 K₂ := by
      intro k hk; rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, h2.le⟩
    calc
      ∑ k ∈ Finset.Ico K₁ K₂, (15 : ℝ) / (k : ℝ)
        = 15 * ∑ k ∈ Finset.Ico K₁ K₂, (1 : ℝ) / (k : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 15 * ∑ k ∈ Finset.Icc 1 K₂, (1 : ℝ) / (k : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
      _ ≤ 15 * (Real.log (K₂ : ℝ) + 1) := by gcongr; exact sum_inv_Icc_le_log_add_one K₂ (by omega)
  have hbound_main : ‖∑ h ∈ S_main, gterm h‖ ≤
      15 * (Real.log (K₂ : ℝ) + 1) +
      ∑ k ∈ Finset.Ico K₁ K₂,
        let P := 2 ^ k
        let M_lo := if L = 0 then 0 else L / P + 1
        Real.sqrt ((Real.log (H : ℝ) + 1) *
          ((Real.log (H : ℝ) + 1) / (P : ℝ) +
            (2 / (B_len : ℝ) + 2 / (P : ℝ)) *
              (2 * (Real.log (H : ℝ) + 1) +
                (1 / (((M_lo + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2)))) := by
    rw [hSmain_part]
    calc
      ‖∑ k ∈ Finset.Ico K₁ K₂, ∑ h ∈ S_k k, gterm h‖
        ≤ ∑ k ∈ Finset.Ico K₁ K₂, ‖∑ h ∈ S_k k, gterm h‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico K₁ K₂,
            ((15 : ℝ) / (k : ℝ) +
              let P := 2 ^ k
              let M_lo := if L = 0 then 0 else L / P + 1
              Real.sqrt ((Real.log (H : ℝ) + 1) *
                ((Real.log (H : ℝ) + 1) / (P : ℝ) +
                  (2 / (B_len : ℝ) + 2 / (P : ℝ)) *
                    (2 * (Real.log (H : ℝ) + 1) +
                      (1 / (((M_lo + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2))))) :=
          Finset.sum_le_sum hSk_bound
      _ = (∑ k ∈ Finset.Ico K₁ K₂, (15 : ℝ) / (k : ℝ)) + _ := Finset.sum_add_distrib
      _ ≤ _ := by linarith
  rw [hpart1]
  have htri1 := norm_add_le ((∑ h ∈ S_A, gterm h) + ∑ h ∈ S_ov, gterm h) (∑ h ∈ S_main, gterm h)
  have htri2 := norm_add_le (∑ h ∈ S_A, gterm h) (∑ h ∈ S_ov, gterm h)
  linarith

/-- Sine version of `bilinear_exp_sum_bound`, deduced from `sin θ = (e^{iθ} - e^{-iθ}) / (2i)`
and invariance of `distToInt` under negation. -/
lemma bilinear_sin_sum_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {L H X₀ K₁ K₂ B_len : ℕ} (hH : 16 ≤ H) (hLH : L < H)
    (hK₁_ge2 : 2 ≤ K₁) (hK : K₁ < K₂) (hX₀_le : X₀ ≤ 2 ^ K₁)
    (hK2_le_log : (K₂ : ℝ) ≤ Real.log (H : ℝ) / 10) (hB : 1 ≤ B_len)
    (hdyadic : ∀ P : ℕ, X₀ ≤ P →
      (2 / 5 : ℝ) / Real.log (2 * (P : ℝ)) ≤
        ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        (3 / 2 : ℝ) / Real.log (P : ℝ))
    {α η : ℝ} (hη0 : 0 < η) (hη12 : η ≤ 1 / 2)
    (hsep : ∀ d₁ d₂ : ℕ, d₁ ≠ d₂ → Int.natAbs ((d₁ : ℤ) - (d₂ : ℤ)) < B_len →
      η ≤ distToInt (((d₁ : ℤ) - (d₂ : ℤ) : ℝ) * α)) :
    ‖∑ h ∈ Finset.Ioc L H, star (χ (h : ZMod q)) *
        ((Real.sin (2 * Real.pi * (h : ℝ) * α) / (h : ℝ) : ℝ) : ℂ)‖ ≤
      Real.exp 1 * (1 + Real.log (H : ℝ)) *
        Real.exp (-(2 / 5 : ℝ) * Real.log ((K₂ : ℝ) / ((K₁ : ℝ) + 1))) +
      (Real.log (H : ℝ) + 1) * (18 / (K₁ : ℝ)) +
      15 * (Real.log (K₂ : ℝ) + 1) +
      ∑ k ∈ Finset.Ico K₁ K₂,
        let P := 2 ^ k
        let M_lo := if L = 0 then 0 else L / P + 1
        Real.sqrt ((Real.log (H : ℝ) + 1) *
          ((Real.log (H : ℝ) + 1) / (P : ℝ) +
            (2 / (B_len : ℝ) + 2 / (P : ℝ)) *
              (2 * (Real.log (H : ℝ) + 1) +
                (1 / (((M_lo + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2)))) := by
  have hsep_neg : ∀ d₁ d₂ : ℕ, d₁ ≠ d₂ → Int.natAbs ((d₁ : ℤ) - (d₂ : ℤ)) < B_len →
      η ≤ distToInt (((d₁ : ℤ) - (d₂ : ℤ) : ℝ) * (-α)) := by
    intro d₁ d₂ hne hlt
    have h1 := hsep d₂ d₁ hne.symm (by omega)
    have heq : (((d₁ : ℤ) - (d₂ : ℤ) : ℝ) * (-α)) = (((d₂ : ℤ) - (d₁ : ℤ) : ℝ) * α) := by ring
    rw [heq]
    exact h1
  have hsin_decomp : ∑ h ∈ Finset.Ioc L H, star (χ (h : ZMod q)) *
        ((Real.sin (2 * Real.pi * (h : ℝ) * α) / (h : ℝ) : ℝ) : ℂ) =
      (1 / (2 * Complex.I)) *
        ((∑ h ∈ Finset.Ioc L H, (star (χ (h : ZMod q)) / (h : ℂ)) *
            Complex.exp (2 * Real.pi * (h : ℂ) * (α : ℂ) * Complex.I)) -
         (∑ h ∈ Finset.Ioc L H, (star (χ (h : ZMod q)) / (h : ℂ)) *
            Complex.exp (2 * Real.pi * (h : ℂ) * ((-α : ℝ) : ℂ) * Complex.I))) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    let θ : ℝ := 2 * Real.pi * (h : ℝ) * α
    have h1 : 2 * (Real.pi : ℂ) * (h : ℂ) * (α : ℂ) * Complex.I = (θ : ℂ) * Complex.I := by
      dsimp [θ]; push_cast; ring
    have h2 : 2 * (Real.pi : ℂ) * (h : ℂ) * ((-α : ℝ) : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by
      dsimp [θ]; push_cast; ring
    have hθ_eq : (2 * Real.pi * (h : ℝ) * α : ℝ) = θ := rfl
    rw [hθ_eq, h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_natCast]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]; ring
  rw [hsin_decomp, norm_mul]
  have hpref : ‖(1 / (2 * Complex.I))‖ = 1 / 2 := by
    rw [one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, one_div]
  rw [hpref]
  have hb1 := bilinear_exp_sum_bound χ hH hLH hK₁_ge2 hK hX₀_le hK2_le_log hB hdyadic hη0 hη12 hsep
  have hb2 := bilinear_exp_sum_bound χ hH hLH hK₁_ge2 hK hX₀_le hK2_le_log hB hdyadic hη0 hη12 hsep_neg
  have htri := norm_sub_le
    (∑ h ∈ Finset.Ioc L H, (star (χ (h : ZMod q)) / (h : ℂ)) *
      Complex.exp (2 * Real.pi * (h : ℂ) * (α : ℂ) * Complex.I))
    (∑ h ∈ Finset.Ioc L H, (star (χ (h : ZMod q)) / (h : ℂ)) *
      Complex.exp (2 * Real.pi * (h : ℂ) * ((-α : ℝ) : ℂ) * Complex.I))
  linarith

end BilinearMainBound

end

end Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
