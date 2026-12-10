import Mathlib

namespace PairedDiscrepancyBarrier

open Finset
open scoped BigOperators

/-! ### Elementary inequalities: cosh <= exp(u^2/2) and finite Hoeffding on {+-1}^K -/

private lemma sinh_le_mul_cosh {t : ℝ} (ht : 0 ≤ t) : Real.sinh t ≤ t * Real.cosh t := by
  let f : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hderiv : ∀ x : ℝ, HasDerivAt f (x * Real.sinh x) x := fun x => by
    have h1 : HasDerivAt (fun y => y * Real.cosh y) (1 * Real.cosh x + x * Real.sinh x) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
    have h2 : HasDerivAt Real.sinh (Real.cosh x) x := Real.hasDerivAt_sinh x
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Differentiable.continuous (fun x => (hderiv x).differentiableAt)).continuousOn
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x).deriv]
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      exact mul_nonneg hx0 (Real.sinh_nonneg_iff.mpr hx0)
  have h0 : f 0 ≤ f t := hmono (Set.self_mem_Ici) ht ht
  simp only [f, zero_mul, Real.sinh_zero, sub_zero] at h0
  linarith

private lemma cosh_le_exp_half_sq_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  let g : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) * Real.cosh x
  have hderiv : ∀ x : ℝ,
      HasDerivAt g (Real.exp (-(x ^ 2 / 2)) * (Real.sinh x - x * Real.cosh x)) x := fun x => by
    have hsq : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert (h1.div_const 2).neg using 1
      ring
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))
        (Real.exp (-(x ^ 2 / 2)) * (-x)) x := hsq.exp
    convert hexp.mul (Real.hasDerivAt_cosh x) using 1
    ring
  have hanti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (Differentiable.continuous (fun x => (hderiv x).differentiableAt)).continuousOn
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x).deriv]
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      have hle : Real.sinh x - x * Real.cosh x ≤ 0 := sub_nonpos.mpr (sinh_le_mul_cosh hx0)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hle
  have hgu : g u ≤ g 0 := hanti Set.self_mem_Ici hu hu
  simp only [g, zero_pow (by decide : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, Real.cosh_zero,
    mul_one] at hgu
  have hexp_pos : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
  calc
    Real.cosh u = Real.exp (u ^ 2 / 2) * (Real.exp (-(u ^ 2 / 2)) * Real.cosh u) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (u ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hgu hexp_pos.le
    _ = Real.exp (u ^ 2 / 2) := mul_one _

private lemma cosh_le_exp_half_sq (u : ℝ) : Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  by_cases hu : 0 ≤ u
  · exact cosh_le_exp_half_sq_nonneg hu
  · have hneg : 0 ≤ -u := by linarith
    have h := cosh_le_exp_half_sq_nonneg hneg
    rw [Real.cosh_neg, neg_sq] at h
    exact h

private def sgn (t : Bool) : ℝ := if t then 1 else -1

private lemma rademacher_mgf (K : ℕ) (a : Fin K → ℝ) (lam : ℝ) :
    (∑ σ : Fin K → Bool, Real.exp (lam * ∑ j : Fin K, sgn (σ j) * a j)) =
      (2 : ℝ) ^ K * ∏ j : Fin K, Real.cosh (lam * a j) := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    let e : (Bool × (Fin K → Bool)) ≃ (Fin (K + 1) → Bool) :=
      Fin.consEquiv (fun _ : Fin (K + 1) => Bool)
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type]
    have hstep : ∀ (b : Bool) (σ : Fin K → Bool),
        Real.exp (lam * ∑ j : Fin (K + 1), sgn (e (b, σ) j) * a j) =
          Real.exp (lam * (sgn b * a 0)) *
            Real.exp (lam * ∑ j : Fin K, sgn (σ j) * a j.succ) := by
      intro b σ
      rw [Fin.sum_univ_succ]
      have h0 : e (b, σ) 0 = b := by simp [e]
      have hs : ∀ j : Fin K, e (b, σ) j.succ = σ j := fun j => by simp [e]
      simp only [h0, hs, mul_add, Real.exp_add]
    simp_rw [hstep, ← Finset.mul_sum, ← Finset.sum_mul, ih]
    have hbool : (∑ b : Bool, Real.exp (lam * (sgn b * a 0))) = 2 * Real.cosh (lam * a 0) := by
      rw [Fintype.sum_bool]
      simp only [sgn, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, mul_neg, Real.cosh_eq]
      ring
    rw [hbool, Fin.prod_univ_succ, pow_succ]
    ring

private lemma rademacher_mgf_le (K : ℕ) (a : Fin K → ℝ) (lam : ℝ) :
    (∑ σ : Fin K → Bool, Real.exp (lam * ∑ j : Fin K, sgn (σ j) * a j)) ≤
      (2 : ℝ) ^ K * Real.exp (lam ^ 2 / 2 * ∑ j : Fin K, a j ^ 2) := by
  rw [rademacher_mgf]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    (∏ j : Fin K, Real.cosh (lam * a j))
      ≤ ∏ j : Fin K, Real.exp ((lam * a j) ^ 2 / 2) :=
        Finset.prod_le_prod₀ (fun j _ => (Real.cosh_pos _).le) (fun j _ => cosh_le_exp_half_sq _)
    _ = Real.exp (∑ j : Fin K, (lam * a j) ^ 2 / 2) := by rw [Real.exp_sum]
    _ = Real.exp (lam ^ 2 / 2 * ∑ j : Fin K, a j ^ 2) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

private lemma rademacher_tail_one_sided (K : ℕ) (a : Fin K → ℝ) {t V : ℝ}
    (ht : 0 < t) (hV : 0 < V) (hsum : ∑ j : Fin K, a j ^ 2 ≤ V) :
    (((Finset.univ : Finset (Fin K → Bool)).filter
      (fun σ => t < ∑ j : Fin K, sgn (σ j) * a j)).card : ℝ) ≤
      (2 : ℝ) ^ K * Real.exp (-(t ^ 2 / (2 * V))) := by
  classical
  let lam : ℝ := t / V
  have hlam : 0 < lam := div_pos ht hV
  let B := (Finset.univ : Finset (Fin K → Bool)).filter (fun σ => t < ∑ j : Fin K, sgn (σ j) * a j)
  have hmarkov : (B.card : ℝ) * Real.exp (lam * t) ≤
      ∑ σ : Fin K → Bool, Real.exp (lam * ∑ j : Fin K, sgn (σ j) * a j) := by
    calc
      (B.card : ℝ) * Real.exp (lam * t)
        = ∑ _σ ∈ B, Real.exp (lam * t) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ B, Real.exp (lam * ∑ j : Fin K, sgn (σ j) * a j) := by
          refine Finset.sum_le_sum fun σ hσ => Real.exp_le_exp.mpr ?_
          have hgt : t < ∑ j : Fin K, sgn (σ j) * a j := (Finset.mem_filter.mp hσ).2
          exact (mul_lt_mul_of_pos_left hgt hlam).le
      _ ≤ ∑ σ : Fin K → Bool, Real.exp (lam * ∑ j : Fin K, sgn (σ j) * a j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun _ _ _ => (Real.exp_pos _).le
  have hmgf : (∑ σ : Fin K → Bool, Real.exp (lam * ∑ j : Fin K, sgn (σ j) * a j)) ≤
      (2 : ℝ) ^ K * Real.exp (lam ^ 2 / 2 * V) :=
    (rademacher_mgf_le K a lam).trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (by positivity))) (by positivity))
  have hle : (B.card : ℝ) * Real.exp (lam * t) ≤ (2 : ℝ) ^ K * Real.exp (lam ^ 2 / 2 * V) :=
    hmarkov.trans hmgf
  have hexp_eq : Real.exp (lam ^ 2 / 2 * V) / Real.exp (lam * t) = Real.exp (-(t ^ 2 / (2 * V))) := by
    rw [← Real.exp_sub]
    congr 1
    dsimp only [lam]
    field_simp [hV.ne']
    ring
  rw [← le_div_iff₀ (Real.exp_pos _), mul_div_assoc, hexp_eq] at hle
  exact hle

private lemma rademacher_tail_abs (K : ℕ) (a : Fin K → ℝ) {t V : ℝ}
    (ht : 0 < t) (hV : 0 < V) (hsum : ∑ j : Fin K, a j ^ 2 ≤ V) :
    (((Finset.univ : Finset (Fin K → Bool)).filter
      (fun σ => t < |∑ j : Fin K, sgn (σ j) * a j|)).card : ℝ) ≤
      2 * (2 : ℝ) ^ K * Real.exp (-(t ^ 2 / (2 * V))) := by
  classical
  let B := (Finset.univ : Finset (Fin K → Bool)).filter (fun σ => t < |∑ j : Fin K, sgn (σ j) * a j|)
  let B₁ := (Finset.univ : Finset (Fin K → Bool)).filter (fun σ => t < ∑ j : Fin K, sgn (σ j) * a j)
  let B₂ := (Finset.univ : Finset (Fin K → Bool)).filter (fun σ => t < ∑ j : Fin K, sgn (σ j) * (-a j))
  have hsub : B ⊆ B₁ ∪ B₂ := by
    intro σ hσ
    have hgt : t < |∑ j : Fin K, sgn (σ j) * a j| := (Finset.mem_filter.mp hσ).2
    rw [Finset.mem_union]
    rcases lt_abs.mp hgt with hpos | hneg
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hpos⟩
    · right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ?_⟩
      have heq : (∑ j : Fin K, sgn (σ j) * (-a j)) = -(∑ j : Fin K, sgn (σ j) * a j) := by
        simp [mul_neg, Finset.sum_neg_distrib]
      rw [heq]
      exact hneg
  have hcard : (B.card : ℝ) ≤ (B₁.card : ℝ) + (B₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le B₁ B₂)
  have h1 : (B₁.card : ℝ) ≤ (2 : ℝ) ^ K * Real.exp (-(t ^ 2 / (2 * V))) :=
    rademacher_tail_one_sided K a ht hV hsum
  have h2 : (B₂.card : ℝ) ≤ (2 : ℝ) ^ K * Real.exp (-(t ^ 2 / (2 * V))) := by
    apply rademacher_tail_one_sided K (fun j => -a j) ht hV
    simpa [neg_sq] using hsum
  linarith

private lemma rademacher_tail_complex (K : ℕ) (c : Fin K → ℂ) {T V : ℝ}
    (hT : 0 < T) (hV : 0 < V) (hsum : ∑ j : Fin K, ‖c j‖ ^ 2 ≤ V) :
    (((Finset.univ : Finset (Fin K → Bool)).filter
      (fun σ => T < ‖∑ j : Fin K, ((sgn (σ j) : ℝ) : ℂ) * c j‖)).card : ℝ) ≤
      4 * (2 : ℝ) ^ K * Real.exp (-(T ^ 2 / (4 * V))) := by
  classical
  let t : ℝ := T / Real.sqrt 2
  have ht : 0 < t := div_pos hT (Real.sqrt_pos.mpr (by norm_num))
  let B := (Finset.univ : Finset (Fin K → Bool)).filter
    (fun σ => T < ‖∑ j : Fin K, ((sgn (σ j) : ℝ) : ℂ) * c j‖)
  let Br := (Finset.univ : Finset (Fin K → Bool)).filter
    (fun σ => t < |∑ j : Fin K, sgn (σ j) * (c j).re|)
  let Bi := (Finset.univ : Finset (Fin K → Bool)).filter
    (fun σ => t < |∑ j : Fin K, sgn (σ j) * (c j).im|)
  have hsub : B ⊆ Br ∪ Bi := by
    intro σ hσ
    have hgt : T < ‖∑ j : Fin K, ((sgn (σ j) : ℝ) : ℂ) * c j‖ := (Finset.mem_filter.mp hσ).2
    let z : ℂ := ∑ j : Fin K, ((sgn (σ j) : ℝ) : ℂ) * c j
    have hzre : z.re = ∑ j : Fin K, sgn (σ j) * (c j).re := by
      simp [z, Complex.re_sum]
    have hzim : z.im = ∑ j : Fin K, sgn (σ j) * (c j).im := by
      simp [z, Complex.im_sum]
    by_contra hnot
    rw [Finset.mem_union, not_or] at hnot
    have hrle : |z.re| ≤ t := by
      rw [hzre]
      by_contra hc
      exact hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, lt_of_not_ge hc⟩)
    have hile : |z.im| ≤ t := by
      rw [hzim]
      by_contra hc
      exact hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, lt_of_not_ge hc⟩)
    have hsq : ‖z‖ ^ 2 ≤ T ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : z.re * z.re ≤ t ^ 2 := by
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hrle 2
      have h2 : z.im * z.im ≤ t ^ 2 := by
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hile 2
      have ht2 : t ^ 2 = T ^ 2 / 2 := by
        dsimp only [t]
        rw [div_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have hgt2 : T ^ 2 < ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    linarith
  have hcard : (B.card : ℝ) ≤ (Br.card : ℝ) + (Bi.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le Br Bi)
  have hsum_re : ∑ j : Fin K, (c j).re ^ 2 ≤ V := by
    refine (Finset.sum_le_sum fun j _ => ?_).trans hsum
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (c j)) 2
  have hsum_im : ∑ j : Fin K, (c j).im ^ 2 ≤ V := by
    refine (Finset.sum_le_sum fun j _ => ?_).trans hsum
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (c j)) 2
  have ht2_eq : t ^ 2 / (2 * V) = T ^ 2 / (4 * V) := by
    dsimp only [t]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hr := rademacher_tail_abs K (fun j => (c j).re) ht hV hsum_re
  have hi := rademacher_tail_abs K (fun j => (c j).im) ht hV hsum_im
  rw [ht2_eq] at hr hi
  linarith

/-! ### Telescoping sum bound for union bound -/

private lemma sum_inv_pow_le_two (M k : ℕ) (hk : 2 ≤ k) :
    (∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ^ k) ≤ 2 := by
  have hsq : ∀ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ^ k ≤ 1 / (n : ℝ) ^ 2 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn1 hk)
  refine (Finset.sum_le_sum hsq).trans ?_
  have htele : ∀ m : ℕ, 1 ≤ m → (∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / (n : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        norm_num
      · have hm1 : 1 ≤ m := by omega
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have ih' := ih hm1
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          have h1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
          rw [div_sub_div _ _ hmpos.ne' h1.ne', div_le_div_iff₀ (sq_pos_of_pos h1) (mul_pos hmpos h1)]
          nlinarith
        linarith
  by_cases hM : M = 0
  · subst hM
    simp
  · have h := htele M (by omega)
    have hMpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith

/-! ### Paired sign assignment and main existence proof -/

private def bFun (N : ℕ) (w : ℕ → ℝ) (σ : Fin ((N - 1) / 2) → Bool) (n : ℕ) : ℝ :=
  let K := (N - 1) / 2
  if h1 : 1 ≤ n ∧ n ≤ K then
    if σ ⟨n - 1, by omega⟩ then 2 * w n else 0
  else if h2 : N - K ≤ n ∧ n < N then
    if σ ⟨N - n - 1, by omega⟩ then 0 else 2 * w n
  else if 1 ≤ n ∧ n < N then
    0
  else
    w n

private lemma bFun_outside {N : ℕ} (w : ℕ → ℝ) (σ : Fin ((N - 1) / 2) → Bool) {n : ℕ}
    (hn : n = 0 ∨ N ≤ n) : bFun N w σ n = w n := by
  dsimp only [bFun]
  split_ifs <;> try omega
  rfl

private lemma bFun_inside {N : ℕ} (w : ℕ → ℝ) (σ : Fin ((N - 1) / 2) → Bool) {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n < N) :
    (bFun N w σ n = 0 ∨ bFun N w σ n = 2 * w n) ∧ bFun N w σ n * bFun N w σ (N - n) = 0 := by
  let K := (N - 1) / 2
  have hK : 2 * K ≤ N - 1 := Nat.mul_div_le (N - 1) 2
  by_cases hc1 : n ≤ K
  · have h1 : 1 ≤ n ∧ n ≤ K := ⟨hn1, hc1⟩
    have h2 : ¬ (1 ≤ N - n ∧ N - n ≤ K) := by omega
    have h3 : N - K ≤ N - n ∧ N - n < N := by omega
    have hb1 : bFun N w σ n = if σ ⟨n - 1, by omega⟩ then 2 * w n else 0 := by
      unfold bFun
      exact dif_pos h1
    have hb2 : bFun N w σ (N - n) = if σ ⟨N - (N - n) - 1, by omega⟩ then 0 else 2 * w (N - n) := by
      unfold bFun
      rw [dif_neg h2, dif_pos h3]
    have hidx : (⟨N - (N - n) - 1, by omega⟩ : Fin ((N - 1) / 2)) = ⟨n - 1, by omega⟩ := by
      ext
      simp only
      omega
    rw [hb1, hb2, hidx]
    cases σ ⟨n - 1, by omega⟩ <;> simp
  · by_cases hc2 : N - K ≤ n
    · have h1 : ¬ (1 ≤ n ∧ n ≤ K) := by omega
      have h2 : N - K ≤ n ∧ n < N := ⟨hc2, hn2⟩
      have h3 : 1 ≤ N - n ∧ N - n ≤ K := by omega
      have hb1 : bFun N w σ n = if σ ⟨N - n - 1, by omega⟩ then 0 else 2 * w n := by
        unfold bFun
        rw [dif_neg h1, dif_pos h2]
      have hb2 : bFun N w σ (N - n) = if σ ⟨(N - n) - 1, by omega⟩ then 2 * w (N - n) else 0 := by
        unfold bFun
        exact dif_pos h3
      rw [hb1, hb2]
      cases σ ⟨N - n - 1, by omega⟩ <;> simp
    · have h1 : ¬ (1 ≤ n ∧ n ≤ K) := by omega
      have h2 : ¬ (N - K ≤ n ∧ n < N) := by omega
      have hb1 : bFun N w σ n = 0 := by
        unfold bFun
        rw [dif_neg h1, dif_neg h2, if_pos ⟨hn1, hn2⟩]
      simp [hb1]

private lemma bFun_sub_eq {N : ℕ} (w : ℕ → ℝ) (σ : Fin ((N - 1) / 2) → Bool) {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n < N) :
    let K := (N - 1) / 2
    bFun N w σ n - w n =
      if h1 : n ≤ K then sgn (σ ⟨n - 1, by omega⟩) * w n
      else if h2 : N - K ≤ n then -(sgn (σ ⟨N - n - 1, by omega⟩) * w n)
      else -w n := by
  dsimp only [bFun]
  by_cases h1 : n ≤ (N - 1) / 2
  · have h1' : 1 ≤ n ∧ n ≤ (N - 1) / 2 := ⟨hn1, h1⟩
    rw [dif_pos h1', dif_pos h1]
    cases h : σ ⟨n - 1, by omega⟩ <;> simp [sgn, h] <;> ring
  · have h1' : ¬ (1 ≤ n ∧ n ≤ (N - 1) / 2) := fun h => h1 h.2
    rw [dif_neg h1', dif_neg h1]
    by_cases h2 : N - (N - 1) / 2 ≤ n
    · have h2' : N - (N - 1) / 2 ≤ n ∧ n < N := ⟨h2, hn2⟩
      rw [dif_pos h2', dif_pos h2]
      cases h : σ ⟨N - n - 1, by omega⟩ <;> simp [sgn, h] <;> ring
    · have h2' : ¬ (N - (N - 1) / 2 ≤ n ∧ n < N) := fun h => h2 h.1
      have h3 : 1 ≤ n ∧ n < N := ⟨hn1, hn2⟩
      rw [dif_neg h2', dif_neg h2, if_pos h3]
      ring

private noncomputable def pairCoeff (N : ℕ) (w : ℕ → ℝ) {d : ℕ} (χ : DirichletCharacter ℂ d)
    (x : ℕ) (j : Fin ((N - 1) / 2)) : ℂ :=
  let m := j.val + 1
  let m' := N - m
  (if m ≤ x then ((w m : ℝ) : ℂ) * χ (m : ZMod d) else 0) -
    (if m' ≤ x then ((w m' : ℝ) : ℂ) * χ (m' : ZMod d) else 0)

private lemma char_sum_decomp {N : ℕ} (w : ℕ → ℝ) (σ : Fin ((N - 1) / 2) → Bool)
    {d : ℕ} (χ : DirichletCharacter ℂ d) {x : ℕ} (hx : x < N) :
    let K := (N - 1) / 2
    let midTerm : ℂ :=
      if Even N ∧ N / 2 ≤ x then -(((w (N / 2) : ℝ) : ℂ) * χ ((N / 2 : ℕ) : ZMod d)) else 0
    (∑ n ∈ Finset.Icc 1 x, ((bFun N w σ n - w n : ℝ) : ℂ) * χ (n : ZMod d)) =
      (∑ j : Fin K, ((sgn (σ j) : ℝ) : ℂ) * pairCoeff N w χ x j) + midTerm := by
  classical
  dsimp only
  let K := (N - 1) / 2
  have hK : 2 * K ≤ N - 1 := Nat.mul_div_le (N - 1) 2
  have hK2 : N - 1 ≤ 2 * K + 1 := by omega
  let S1 := (Finset.Icc 1 x).filter (fun n => n ≤ K)
  let S2 := (Finset.Icc 1 x).filter (fun n => N - K ≤ n)
  let S3 := (Finset.Icc 1 x).filter (fun n => ¬ n ≤ K ∧ ¬ N - K ≤ n)
  let f : ℕ → ℂ := fun n => ((bFun N w σ n - w n : ℝ) : ℂ) * χ (n : ZMod d)
  have hpart : Finset.Icc 1 x = S1 ∪ (S2 ∪ S3) := by
    ext n
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    omega
  have hd1 : Disjoint S1 (S2 ∪ S3) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn23
    have h1 := (Finset.mem_filter.mp hn1).2
    simp only [S2, S3, Finset.mem_union, Finset.mem_filter] at hn23
    omega
  have hd2 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro n hn2 hn3
    have h2 := (Finset.mem_filter.mp hn2).2
    have h3 := (Finset.mem_filter.mp hn3).2
    omega
  have hsplit : (∑ n ∈ Finset.Icc 1 x, f n) = (∑ n ∈ S1, f n) + (∑ n ∈ S2, f n) + (∑ n ∈ S3, f n) := by
    rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, add_assoc]
  have hS1 : (∑ n ∈ S1, f n) =
      ∑ j : Fin K, ((sgn (σ j) : ℝ) : ℂ) *
        (if j.val + 1 ≤ x then ((w (j.val + 1) : ℝ) : ℂ) * χ ((j.val + 1 : ℕ) : ZMod d) else 0) := by
    have hfilt : (∑ j : Fin K, ((sgn (σ j) : ℝ) : ℂ) *
        (if j.val + 1 ≤ x then ((w (j.val + 1) : ℝ) : ℂ) * χ ((j.val + 1 : ℕ) : ZMod d) else 0)) =
      ∑ j ∈ (Finset.univ : Finset (Fin K)).filter (fun j => j.val + 1 ≤ x),
        ((sgn (σ j) : ℝ) : ℂ) * (((w (j.val + 1) : ℝ) : ℂ) * χ ((j.val + 1 : ℕ) : ZMod d)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [hfilt]
    apply Finset.sum_bij (fun n hn => ⟨n - 1, by
      have h := Finset.mem_filter.mp hn
      have h1 := (Finset.mem_Icc.mp h.1).1
      omega⟩)
    · intro n hn
      have h := Finset.mem_filter.mp hn
      have h1 := Finset.mem_Icc.mp h.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      omega
    · intro a ha b hb heq
      have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hb1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      have hval : a - 1 = b - 1 := congrArg Fin.val heq
      omega
    · intro j hj
      have hjx : j.val + 1 ≤ x := (Finset.mem_filter.mp hj).2
      refine ⟨j.val + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjx⟩, by omega⟩, ?_⟩
      ext
      simp
    · intro n hn
      have h := Finset.mem_filter.mp hn
      have h1 := Finset.mem_Icc.mp h.1
      have hle : n ≤ K := h.2
      simp only [f]
      rw [bFun_sub_eq w σ h1.1 (by omega), dif_pos hle]
      have hn_eq : n - 1 + 1 = n := by omega
      simp only [hn_eq, Complex.ofReal_mul, mul_assoc]
  have hS2 : (∑ n ∈ S2, f n) =
      ∑ j : Fin K, -(((sgn (σ j) : ℝ) : ℂ) *
        (if N - (j.val + 1) ≤ x then
          ((w (N - (j.val + 1)) : ℝ) : ℂ) * χ ((N - (j.val + 1) : ℕ) : ZMod d) else 0)) := by
    have hfilt : (∑ j : Fin K, -(((sgn (σ j) : ℝ) : ℂ) *
        (if N - (j.val + 1) ≤ x then
          ((w (N - (j.val + 1)) : ℝ) : ℂ) * χ ((N - (j.val + 1) : ℕ) : ZMod d) else 0))) =
      ∑ j ∈ (Finset.univ : Finset (Fin K)).filter (fun j => N - (j.val + 1) ≤ x),
        -(((sgn (σ j) : ℝ) : ℂ) *
          (((w (N - (j.val + 1)) : ℝ) : ℂ) * χ ((N - (j.val + 1) : ℕ) : ZMod d))) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [hfilt]
    apply Finset.sum_bij (fun n hn => ⟨N - n - 1, by
      have h := Finset.mem_filter.mp hn
      have h1 := Finset.mem_Icc.mp h.1
      omega⟩)
    · intro n hn
      have h := Finset.mem_filter.mp hn
      have h1 := Finset.mem_Icc.mp h.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      omega
    · intro a ha b hb heq
      have ha1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      have hb1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
      have hval : N - a - 1 = N - b - 1 := congrArg Fin.val heq
      omega
    · intro j hj
      have hjx : N - (j.val + 1) ≤ x := (Finset.mem_filter.mp hj).2
      refine ⟨N - (j.val + 1), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjx⟩, by omega⟩, ?_⟩
      ext
      simp only
      omega
    · intro n hn
      have h := Finset.mem_filter.mp hn
      have h1 := Finset.mem_Icc.mp h.1
      have hge : N - K ≤ n := h.2
      have hnotle : ¬ n ≤ K := by omega
      simp only [f]
      rw [bFun_sub_eq w σ h1.1 (by omega), dif_neg hnotle, dif_pos hge]
      have hn_eq : N - (N - n - 1 + 1) = n := by omega
      simp only [hn_eq, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul, mul_assoc]
  have hS3 : (∑ n ∈ S3, f n) =
      if Even N ∧ N / 2 ≤ x then -(((w (N / 2) : ℝ) : ℂ) * χ ((N / 2 : ℕ) : ZMod d)) else 0 := by
    by_cases hmid : Even N ∧ N / 2 ≤ x
    · rw [if_pos hmid]
      have hS3_eq : S3 = {N / 2} := by
        ext n
        simp only [S3, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        obtain ⟨⟨t, ht⟩, htx⟩ := hmid
        omega
      rw [hS3_eq, Finset.sum_singleton]
      simp only [f]
      obtain ⟨⟨t, ht⟩, htx⟩ := hmid
      have hpos : 1 ≤ N / 2 := by omega
      have hlt : N / 2 < N := by omega
      have hn1 : ¬ N / 2 ≤ K := by omega
      have hn2 : ¬ N - K ≤ N / 2 := by omega
      rw [bFun_sub_eq w σ hpos hlt, dif_neg hn1, dif_neg hn2]
      simp
    · rw [if_neg hmid]
      have hS3_eq : S3 = ∅ := by
        ext n
        simp only [S3, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hn1, hnx⟩, hnK, hnNK⟩
        have h2n : 2 * n = N := by omega
        have heven : Even N := ⟨n, by omega⟩
        have hhalf : N / 2 = n := by omega
        exact hmid ⟨heven, by omega⟩
      rw [hS3_eq, Finset.sum_empty]
  have hpair :
      (∑ j : Fin K, ((sgn (σ j) : ℝ) : ℂ) * pairCoeff N w χ x j) =
        (∑ n ∈ S1, f n) + (∑ n ∈ S2, f n) := by
    rw [hS1, hS2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold pairCoeff
    ring
  rw [hsplit, hpair, hS3]

private lemma pairCoeff_sq_sum_le {N : ℕ} {w : ℕ → ℝ}
    (hw : ∀ n : ℕ, 1 ≤ n → 0 ≤ w n ∧ w n ≤ Real.log (2 * (n : ℝ)))
    {d : ℕ} (χ : DirichletCharacter ℂ d) {x : ℕ} (hx1 : 1 ≤ x) (hxN : x < N) :
    (∑ j : Fin ((N - 1) / 2), ‖pairCoeff N w χ x j‖ ^ 2) ≤
      2 * (x : ℝ) * (Real.log (2 * (x : ℝ))) ^ 2 := by
  classical
  let K := (N - 1) / 2
  have hterm : ∀ j : Fin K,
      ‖pairCoeff N w χ x j‖ ^ 2 ≤
        2 * (if j.val + 1 ≤ x then (w (j.val + 1)) ^ 2 else 0) +
        2 * (if N - (j.val + 1) ≤ x then (w (N - (j.val + 1))) ^ 2 else 0) := by
    intro j
    let a : ℂ := if j.val + 1 ≤ x then ((w (j.val + 1) : ℝ) : ℂ) * χ ((j.val + 1 : ℕ) : ZMod d) else 0
    let b : ℂ := if N - (j.val + 1) ≤ x then ((w (N - (j.val + 1)) : ℝ) : ℂ) * χ ((N - (j.val + 1) : ℕ) : ZMod d) else 0
    have htri : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      have h1 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
      have h2 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have ha_le : ‖a‖ ^ 2 ≤ if j.val + 1 ≤ x then (w (j.val + 1)) ^ 2 else 0 := by
      dsimp only [a]
      split_ifs with h
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _ (by omega)).1]
        have hχ : ‖χ ((j.val + 1 : ℕ) : ZMod d)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
        have hmul : w (j.val + 1) * ‖χ ((j.val + 1 : ℕ) : ZMod d)‖ ≤ w (j.val + 1) := by
          simpa using mul_le_mul_of_nonneg_left hχ (hw _ (by omega)).1
        exact pow_le_pow_left₀ (mul_nonneg (hw _ (by omega)).1 (norm_nonneg _)) hmul 2
      · simp
    have hb_le : ‖b‖ ^ 2 ≤ if N - (j.val + 1) ≤ x then (w (N - (j.val + 1))) ^ 2 else 0 := by
      dsimp only [b]
      split_ifs with h
      · have hpos : 1 ≤ N - (j.val + 1) := by omega
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _ hpos).1]
        have hχ : ‖χ ((N - (j.val + 1) : ℕ) : ZMod d)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
        have hmul : w (N - (j.val + 1)) * ‖χ ((N - (j.val + 1) : ℕ) : ZMod d)‖ ≤ w (N - (j.val + 1)) := by
          simpa using mul_le_mul_of_nonneg_left hχ (hw _ hpos).1
        exact pow_le_pow_left₀ (mul_nonneg (hw _ hpos).1 (norm_nonneg _)) hmul 2
      · simp
    change ‖a - b‖ ^ 2 ≤ _
    linarith
  have hS1 : (∑ j : Fin K, if j.val + 1 ≤ x then (w (j.val + 1)) ^ 2 else 0) =
      ∑ n ∈ (Finset.Icc 1 x).filter (fun n => n ≤ K), (w n) ^ 2 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_bij (fun j _ => j.val + 1)
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_filter.mp hj).2⟩, by omega⟩
    · intro a _ b _ h
      ext; omega
    · intro n hn
      have h := Finset.mem_filter.mp hn
      have h1 := Finset.mem_Icc.mp h.1
      refine ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
    · intro _ _; rfl
  have hS2 : (∑ j : Fin K, if N - (j.val + 1) ≤ x then (w (N - (j.val + 1))) ^ 2 else 0) =
      ∑ n ∈ (Finset.Icc 1 x).filter (fun n => N - K ≤ n), (w n) ^ 2 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_bij (fun j _ => N - (j.val + 1))
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_filter.mp hj).2⟩, by omega⟩
    · intro a _ b _ h
      ext; omega
    · intro n hn
      have h := Finset.mem_filter.mp hn
      have h1 := Finset.mem_Icc.mp h.1
      refine ⟨⟨N - n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
    · intro _ _; rfl
  have hdisj : Disjoint ((Finset.Icc 1 x).filter (fun n => n ≤ K))
      ((Finset.Icc 1 x).filter (fun n => N - K ≤ n)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    omega
  have hsub : ((Finset.Icc 1 x).filter (fun n => n ≤ K)) ∪
      ((Finset.Icc 1 x).filter (fun n => N - K ≤ n)) ⊆ Finset.Icc 1 x :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hIcc_le : (∑ n ∈ Finset.Icc 1 x, (w n) ^ 2) ≤ (x : ℝ) * (Real.log (2 * (x : ℝ))) ^ 2 := by
    have hlogx : 0 ≤ Real.log (2 * (x : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * x))
    calc
      (∑ n ∈ Finset.Icc 1 x, (w n) ^ 2)
        ≤ ∑ _n ∈ Finset.Icc 1 x, (Real.log (2 * (x : ℝ))) ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have h1 := Finset.mem_Icc.mp hn
          have hwn := hw n h1.1
          have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
          have hlog : Real.log (2 * (n : ℝ)) ≤ Real.log (2 * (x : ℝ)) :=
            Real.log_le_log h2n_pos (by exact_mod_cast (by omega : 2 * n ≤ 2 * x))
          exact pow_le_pow_left₀ hwn.1 (hwn.2.trans hlog) 2
      _ = ((Finset.Icc 1 x).card : ℝ) * (Real.log (2 * (x : ℝ))) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (x : ℝ) * (Real.log (2 * (x : ℝ))) ^ 2 := by
          rw [Nat.card_Icc]
          simp
  calc
    (∑ j : Fin K, ‖pairCoeff N w χ x j‖ ^ 2)
      ≤ ∑ j : Fin K, (2 * (if j.val + 1 ≤ x then (w (j.val + 1)) ^ 2 else 0) +
          2 * (if N - (j.val + 1) ≤ x then (w (N - (j.val + 1))) ^ 2 else 0)) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = 2 * ((∑ j : Fin K, if j.val + 1 ≤ x then (w (j.val + 1)) ^ 2 else 0) +
          (∑ j : Fin K, if N - (j.val + 1) ≤ x then (w (N - (j.val + 1))) ^ 2 else 0)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
    _ = 2 * (∑ n ∈ ((Finset.Icc 1 x).filter (fun n => n ≤ K)) ∪
          ((Finset.Icc 1 x).filter (fun n => N - K ≤ n)), (w n) ^ 2) := by
        rw [hS1, hS2, Finset.sum_union hdisj]
    _ ≤ 2 * (∑ n ∈ Finset.Icc 1 x, (w n) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) (by norm_num)
    _ ≤ 2 * ((x : ℝ) * (Real.log (2 * (x : ℝ))) ^ 2) :=
        mul_le_mul_of_nonneg_left hIcc_le (by norm_num)
    _ = 2 * (x : ℝ) * (Real.log (2 * (x : ℝ))) ^ 2 := by ring

private lemma midpoint_le_two_margin {d x : ℕ} (hd : 1 ≤ d) (hx : 1 ≤ x) :
    Real.log (2 * (x : ℝ)) ≤
      2 * Real.sqrt (x : ℝ) * Real.log (2 * (x : ℝ)) * Real.sqrt (Real.log (2 * (d : ℝ) * (x : ℝ))) := by
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hsqrtx : 1 ≤ Real.sqrt (x : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx1
  have hlog2 : (1 / 4 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hlogdx : (1 / 4 : ℝ) ≤ Real.log (2 * (d : ℝ) * (x : ℝ)) := by
    have h2le : (2 : ℝ) ≤ 2 * (d : ℝ) * (x : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    exact hlog2.trans (Real.log_le_log (by norm_num) h2le)
  have hsqrtlog : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log (2 * (d : ℝ) * (x : ℝ))) := by
    have h : Real.sqrt (1 / 4 : ℝ) ≤ Real.sqrt (Real.log (2 * (d : ℝ) * (x : ℝ))) :=
      Real.sqrt_le_sqrt hlogdx
    have hq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hlogx : 0 ≤ Real.log (2 * (x : ℝ)) := Real.log_nonneg (by linarith)
  have hfac : 1 ≤ 2 * Real.sqrt (x : ℝ) * Real.sqrt (Real.log (2 * (d : ℝ) * (x : ℝ))) := by
    nlinarith
  nlinarith

theorem main_existence (N : ℕ) (hN : 4 ≤ N) (w : ℕ → ℝ)
    (hw : ∀ n : ℕ, 1 ≤ n → 0 ≤ w n ∧ w n ≤ Real.log (2 * (n : ℝ))) :
    ∃ b : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n → n < N → (b n = 0 ∨ b n = 2 * w n) ∧ b n * b (N - n) = 0) ∧
      (∀ n : ℕ, n = 0 ∨ N ≤ n → b n = w n) ∧
      ∀ (d : ℕ) [NeZero d], d ≤ N → ∀ χ : DirichletCharacter ℂ d,
        ∀ x : ℕ, 1 ≤ x → x < N →
          ‖∑ n ∈ Finset.Icc 1 x, ((b n - w n : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
            10 * Real.sqrt (x : ℝ) * Real.log (2 * (x : ℝ)) *
              Real.sqrt (Real.log (2 * (d : ℝ) * (x : ℝ))) := by
  classical
  let K := (N - 1) / 2
  let thr : ℕ → ℕ → ℝ := fun d x =>
    8 * Real.sqrt (x : ℝ) * Real.log (2 * (x : ℝ)) * Real.sqrt (Real.log (2 * (d : ℝ) * (x : ℝ)))
  let badFor : ∀ (d : ℕ) (χ : DirichletCharacter ℂ d) (x : ℕ), Finset (Fin K → Bool) :=
    fun d χ x =>
      (Finset.univ : Finset (Fin K → Bool)).filter
        (fun σ => thr d x < ‖∑ j : Fin K, ((sgn (σ j) : ℝ) : ℂ) * pairCoeff N w χ x j‖)
  have hbad_single : ∀ (d : ℕ) [NeZero d], d ≤ N → ∀ (χ : DirichletCharacter ℂ d) (x : ℕ),
      1 ≤ x → x < N →
      ((badFor d χ x).card : ℝ) ≤ 4 * (2 : ℝ) ^ K / (2 * (d : ℝ) * (x : ℝ)) ^ 8 := by
    intro d hd _ χ x hx1 hxN
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd.out
    have hdx2 : (2 : ℝ) ≤ 2 * (d : ℝ) * (x : ℝ) := by
      have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
      nlinarith
    have hlogx_pos : 0 < Real.log (2 * (x : ℝ)) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * x))
    have hlogdx_pos : 0 < Real.log (2 * (d : ℝ) * (x : ℝ)) :=
      Real.log_pos (by linarith)
    let V : ℝ := 2 * (x : ℝ) * (Real.log (2 * (x : ℝ))) ^ 2
    have hV : 0 < V := by
      have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
      positivity
    have hT : 0 < thr d x := by
      dsimp only [thr]
      have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
      positivity
    have hsq : ∑ j : Fin K, ‖pairCoeff N w χ x j‖ ^ 2 ≤ V :=
      pairCoeff_sq_sum_le hw χ hx1 hxN
    have htail := rademacher_tail_complex K (pairCoeff N w χ x) hT hV hsq
    have hexp_eq :
        Real.exp (-((thr d x) ^ 2 / (4 * V))) = 1 / (2 * (d : ℝ) * (x : ℝ)) ^ 8 := by
      have hnum : (thr d x) ^ 2 / (4 * V) = 8 * Real.log (2 * (d : ℝ) * (x : ℝ)) := by
        dsimp only [thr, V]
        have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hxR.le, Real.sq_sqrt hlogdx_pos.le]
        have hden : 4 * (2 * (x : ℝ) * (Real.log (2 * (x : ℝ))) ^ 2) ≠ 0 := by positivity
        rw [div_eq_iff hden]
        ring
      rw [hnum, Real.exp_neg, show (8 : ℝ) * Real.log (2 * (d : ℝ) * (x : ℝ)) =
          ((8 : ℕ) : ℝ) * Real.log (2 * (d : ℝ) * (x : ℝ)) by norm_num,
        ← Real.log_pow, Real.exp_log (pow_pos (by linarith) 8), one_div]
    rw [hexp_eq] at htail
    simpa [badFor, div_eq_mul_inv] using htail
  let badAll : Finset (Fin K → Bool) :=
    (Finset.Icc 1 N).biUnion fun d =>
      if hd : d = 0 then ∅
      else
        letI : NeZero d := ⟨hd⟩
        (Finset.univ : Finset (DirichletCharacter ℂ d)).biUnion fun χ =>
          (Finset.Ico 1 N).biUnion fun x => badFor d χ x
  have hbadAll_lt : (badAll.card : ℝ) < (2 : ℝ) ^ K := by
    have h1 : (badAll.card : ℝ) ≤
        ∑ d ∈ Finset.Icc 1 N,
          ((if hd : d = 0 then (∅ : Finset (Fin K → Bool))
            else
              letI : NeZero d := ⟨hd⟩
              (Finset.univ : Finset (DirichletCharacter ℂ d)).biUnion fun χ =>
                (Finset.Ico 1 N).biUnion fun x => badFor d χ x).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hd_bound : ∀ d ∈ Finset.Icc 1 N,
        ((if hd : d = 0 then (∅ : Finset (Fin K → Bool))
          else
            letI : NeZero d := ⟨hd⟩
            (Finset.univ : Finset (DirichletCharacter ℂ d)).biUnion fun χ =>
              (Finset.Ico 1 N).biUnion fun x => badFor d χ x).card : ℝ) ≤
          ((2 : ℝ) ^ K / 64) * (1 / (d : ℝ) ^ 7) * (∑ x ∈ Finset.Ico 1 N, (1 : ℝ) / (x : ℝ) ^ 8) := by
      intro d hd_mem
      have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd_mem).1
      have hdN : d ≤ N := (Finset.mem_Icc.mp hd_mem).2
      have hd_ne : d ≠ 0 := by omega
      rw [dif_neg hd_ne]
      letI : NeZero d := ⟨hd_ne⟩
      have hcard_chi : (Fintype.card (DirichletCharacter ℂ d) : ℝ) ≤ (d : ℝ) := by
        have hc : Nat.card (DirichletCharacter ℂ d) = d.totient :=
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
        rw [Nat.card_eq_fintype_card] at hc
        rw [hc]
        exact_mod_cast Nat.totient_le d
      have h2 :
          ((((Finset.univ : Finset (DirichletCharacter ℂ d)).biUnion fun χ =>
            (Finset.Ico 1 N).biUnion fun x => badFor d χ x).card : ℕ) : ℝ) ≤
            ∑ χ : DirichletCharacter ℂ d, ∑ x ∈ Finset.Ico 1 N, ((badFor d χ x).card : ℝ) := by
        have hstep1 : (((Finset.univ : Finset (DirichletCharacter ℂ d)).biUnion fun χ =>
            (Finset.Ico 1 N).biUnion fun x => badFor d χ x).card : ℝ) ≤
            ∑ χ : DirichletCharacter ℂ d, (((Finset.Ico 1 N).biUnion fun x => badFor d χ x).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        refine hstep1.trans (Finset.sum_le_sum fun χ _ => ?_)
        exact_mod_cast Finset.card_biUnion_le
      have h3 :
          (∑ χ : DirichletCharacter ℂ d, ∑ x ∈ Finset.Ico 1 N, ((badFor d χ x).card : ℝ)) ≤
            ∑ _χ : DirichletCharacter ℂ d,
              ∑ x ∈ Finset.Ico 1 N, 4 * (2 : ℝ) ^ K / (2 * (d : ℝ) * (x : ℝ)) ^ 8 := by
        refine Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun x hx => ?_
        exact hbad_single d hdN χ x (Finset.mem_Ico.mp hx).1 (Finset.mem_Ico.mp hx).2
      have hinner :
          (∑ x ∈ Finset.Ico 1 N, 4 * (2 : ℝ) ^ K / (2 * (d : ℝ) * (x : ℝ)) ^ 8) =
            ((2 : ℝ) ^ K / 64) * (1 / (d : ℝ) ^ 8) * (∑ x ∈ Finset.Ico 1 N, (1 : ℝ) / (x : ℝ) ^ 8) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_ne
        ring
      refine h2.trans (h3.trans ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hinner]
      have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have hsumx_nn : 0 ≤ ∑ x ∈ Finset.Ico 1 N, (1 : ℝ) / (x : ℝ) ^ 8 :=
        Finset.sum_nonneg fun _ _ => by positivity
      calc
        (Fintype.card (DirichletCharacter ℂ d) : ℝ) *
            (((2 : ℝ) ^ K / 64) * (1 / (d : ℝ) ^ 8) * ∑ x ∈ Finset.Ico 1 N, (1 : ℝ) / (x : ℝ) ^ 8)
          ≤ (d : ℝ) *
              (((2 : ℝ) ^ K / 64) * (1 / (d : ℝ) ^ 8) * ∑ x ∈ Finset.Ico 1 N, (1 : ℝ) / (x : ℝ) ^ 8) :=
            mul_le_mul_of_nonneg_right hcard_chi (by positivity)
        _ = ((2 : ℝ) ^ K / 64) * (1 / (d : ℝ) ^ 7) * ∑ x ∈ Finset.Ico 1 N, (1 : ℝ) / (x : ℝ) ^ 8 := by
            field_simp [hdR_pos.ne']
    have hsum_d : (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 7) ≤ 2 :=
      sum_inv_pow_le_two N 7 (by decide)
    have hsum_x : (∑ x ∈ Finset.Ico 1 N, (1 : ℝ) / (x : ℝ) ^ 8) ≤ 2 := by
      have hsub : Finset.Ico 1 N ⊆ Finset.Icc 1 N := by
        intro x hx
        have h := Finset.mem_Ico.mp hx
        exact Finset.mem_Icc.mpr ⟨h.1, h.2.le⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (sum_inv_pow_le_two N 8 (by decide))
    have hsumx_nn : 0 ≤ ∑ x ∈ Finset.Ico 1 N, (1 : ℝ) / (x : ℝ) ^ 8 :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hsumd_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 7 :=
      Finset.sum_nonneg fun _ _ => by positivity
    have htot : (badAll.card : ℝ) ≤ (2 : ℝ) ^ K / 16 := by
      calc
        (badAll.card : ℝ)
          ≤ ∑ d ∈ Finset.Icc 1 N,
              ((2 : ℝ) ^ K / 64) * (1 / (d : ℝ) ^ 7) * (∑ x ∈ Finset.Ico 1 N, (1 : ℝ) / (x : ℝ) ^ 8) :=
            h1.trans (Finset.sum_le_sum hd_bound)
        _ = ((2 : ℝ) ^ K / 64) * (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 7) *
              (∑ x ∈ Finset.Ico 1 N, (1 : ℝ) / (x : ℝ) ^ 8) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ ((2 : ℝ) ^ K / 64) * 2 * 2 := by
            have hstep : ((2 : ℝ) ^ K / 64) * (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 7) ≤
                ((2 : ℝ) ^ K / 64) * 2 :=
              mul_le_mul_of_nonneg_left hsum_d (by positivity)
            exact mul_le_mul hstep hsum_x hsumx_nn (by positivity)
        _ = (2 : ℝ) ^ K / 16 := by ring
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    linarith
  have hcard_lt : badAll.card < (Finset.univ : Finset (Fin K → Bool)).card := by
    have hcard_univ : ((Finset.univ : Finset (Fin K → Bool)).card : ℝ) = (2 : ℝ) ^ K := by
      simp [Fintype.card_pi, Fintype.card_bool]
    exact_mod_cast (hbadAll_lt.trans_eq hcard_univ.symm)
  obtain ⟨σ, _, hσ_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  refine ⟨bFun N w σ, fun n hn1 hn2 => bFun_inside w σ hn1 hn2,
    fun n hn => bFun_outside w σ hn, ?_⟩
  intro d hd hdN χ x hx1 hxN
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd.out
  have hnot : σ ∉ badFor d χ x := by
    intro hmem
    apply hσ_not_bad
    refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd1, hdN⟩, ?_⟩
    rw [dif_neg hd.out]
    refine Finset.mem_biUnion.mpr ⟨χ, Finset.mem_univ χ, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_Ico.mpr ⟨hx1, hxN⟩, hmem⟩
  have hrand : ‖∑ j : Fin K, ((sgn (σ j) : ℝ) : ℂ) * pairCoeff N w χ x j‖ ≤ thr d x := by
    by_contra hc
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, lt_of_not_ge hc⟩)
  rw [char_sum_decomp w σ χ hxN]
  have hmid :
      ‖if Even N ∧ N / 2 ≤ x then -(((w (N / 2) : ℝ) : ℂ) * χ ((N / 2 : ℕ) : ZMod d)) else 0‖ ≤
        Real.log (2 * (x : ℝ)) := by
    split_ifs with h
    · rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hpos : 1 ≤ N / 2 := by omega
      have hwn := hw (N / 2) hpos
      rw [abs_of_nonneg hwn.1]
      have hχ : ‖χ ((N / 2 : ℕ) : ZMod d)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hlog : Real.log (2 * ((N / 2 : ℕ) : ℝ)) ≤ Real.log (2 * (x : ℝ)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 * (N / 2) ≤ 2 * x))
      calc
        w (N / 2) * ‖χ ((N / 2 : ℕ) : ZMod d)‖ ≤ w (N / 2) * 1 :=
          mul_le_mul_of_nonneg_left hχ hwn.1
        _ = w (N / 2) := mul_one _
        _ ≤ Real.log (2 * ((N / 2 : ℕ) : ℝ)) := hwn.2
        _ ≤ Real.log (2 * (x : ℝ)) := hlog
    · rw [norm_zero]
      exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * x))
  have hmid2 := hmid.trans (midpoint_le_two_margin hd1 hx1)
  have htri := norm_add_le
    (∑ j : Fin K, ((sgn (σ j) : ℝ) : ℂ) * pairCoeff N w χ x j)
    (if Even N ∧ N / 2 ≤ x then -(((w (N / 2) : ℝ) : ℂ) * χ ((N / 2 : ℕ) : ZMod d)) else 0)
  dsimp only [thr] at hrand
  linarith

end PairedDiscrepancyBarrier

theorem Conjectures.Goldbach.AlpogeRoutePairedCharacterDiscrepancyBarrier : (by
  classical
  exact
    ∀ (N : ℕ), 4 ≤ N → ∀ w : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n → 0 ≤ w n ∧ w n ≤ Real.log (2*(n : ℝ))) →
      ∃ b : ℕ → ℝ,
        (∀ n : ℕ, 1 ≤ n → n < N → (b n=0 ∨ b n=2*w n) ∧ b n*b (N-n)=0) ∧
        (∀ n : ℕ, n=0 ∨ N ≤ n → b n=w n) ∧
        ∀ (d : ℕ) [NeZero d], d ≤ N → ∀ χ : DirichletCharacter ℂ d,
          ∀ x : ℕ, 1 ≤ x → x < N →
            ‖∑ n ∈ Finset.Icc 1 x, ((b n-w n : ℝ) : ℂ)*χ (n : ZMod d)‖ ≤
              10 * Real.sqrt (x : ℝ) * Real.log (2*(x : ℝ)) *
                Real.sqrt (Real.log (2*(d : ℝ)*(x : ℝ)))) := by
  exact PairedDiscrepancyBarrier.main_existence
