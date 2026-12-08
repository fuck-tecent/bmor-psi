import Conjectures.Goldbach.DualsmaleLowDegreeHkkAndTischler.HkkDisk

open scoped BigOperators
open DualSmale Polynomial

namespace DualSmaleHkk

noncomputable def hkkCoeff (n j : ℕ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ j / (((j + 1) * (j + 2) : ℕ) : ℂ))

theorem scaled_P1Form {n : ℕ} (hn : 1 ≤ n) (z : Fin (n - 1) → ℂ) :
    ((n + 1 : ℕ) : ℂ) *
      P1Form (n + 1) (fun i => z ⟨i.val, by have := i.isLt; omega⟩) =
        symMultiaffine (n - 1) (hkkCoeff n) z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  change Fin m → ℂ at z
  unfold P1Form symMultiaffine hkkCoeff
  change ((m + 2 : ℕ) : ℂ) * (∑ j ∈ Finset.range (m + 1),
    ((-1 : ℂ) ^ j / (((j + 1) * (j + 2) : ℕ) : ℂ)) * elemSym m z j) =
      ∑ j ∈ Finset.range (m + 1), ((m + 2 : ℕ) : ℂ) *
        ((-1 : ℂ) ^ j / (((j + 1) * (j + 2) : ℕ) : ℂ)) * elemSym m z j
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem diagonal_hkk {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    symMultiaffine (n - 1) (hkkCoeff n) (fun _ => w) = g n w := by
  rw [g_eq_gn hn, GnPoly]
  exact (scaled_P1Form hn (fun _ => w)).symm

private noncomputable def gPoly (n : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range n, C (((n : ℂ) - j) / n) * (1 - X) ^ j

private theorem eval_gPoly (n : ℕ) (w : ℂ) : (gPoly n).eval w = g n w := by
  change (Polynomial.evalRingHom w) (gPoly n) = _
  simp [gPoly, g, hkkPolynomial, map_sum]

private theorem eval_derivative_gPoly {n : ℕ} (hn : 2 ≤ n) (hn6 : n ≤ 6) {b : ℂ}
    (hb : b = 1 ∨ (n = 6 ∧ b ^ 2 - b + 1 = 0)) :
    (gPoly n).derivative.eval b ≠ 0 := by
  rcases hb with rfl | ⟨rfl, hq⟩
  · interval_cases n <;>
      norm_num [gPoly, Finset.sum_range_succ, map_add, derivative_mul, derivative_pow,
        derivative_sub, derivative_X, eval_add, eval_mul, eval_pow, eval_sub, eval_X]
  · have hbne : b ≠ 0 := by intro hb; simp [hb] at hq
    have hd : (gPoly 6).derivative.eval b = 2 * b := by
      norm_num [gPoly, Finset.sum_range_succ, map_add, derivative_mul, derivative_pow,
        derivative_sub, derivative_X, eval_add, eval_mul, eval_pow, eval_sub, eval_X]
      linear_combination (-5 * b ^ 2 + 23 * b - 35) / 6 * hq
    rw [hd]
    exact mul_ne_zero (by norm_num) hbne

private noncomputable def levelCoeff (n : ℕ) (b : ℂ) (j : ℕ) : ℂ :=
  hkkCoeff n j * b ^ j - if j = 0 then g n b else 0

private theorem sym_level (n : ℕ) (b : ℂ) (z : Fin (n - 1) → ℂ) :
    symMultiaffine (n - 1) (levelCoeff n b) z =
      symMultiaffine (n - 1) (hkkCoeff n) (fun i => b * z i) - g n b := by
  unfold symMultiaffine levelCoeff
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    simp_rw [mul_comm b (z _)]
    rw [elemSym_mul_scale]
    ring
  · rw [Finset.sum_range_succ']
    have h0 : elemSym (n - 1) z 0 = 1 := by
      generalize n - 1 = m at *
      cases m <;> rfl
    simp [h0]

private theorem eval_level {n : ℕ} (hn : 1 ≤ n) (b w : ℂ) :
    (diagPoly (n - 1) (levelCoeff n b)).eval w = g n (b * w) - g n b := by
  rw [eval_diagPoly, sym_level, diagonal_hkk hn]

private theorem level_derivative {n : ℕ} (hn : 2 ≤ n) (hn6 : n ≤ 6) {b : ℂ}
    (hb : ‖b‖ = 1) (he : ‖g n b‖ = 1) :
    (diagPoly (n - 1) (levelCoeff n b)).derivative.eval 1 ≠ 0 := by
  have hp : diagPoly (n - 1) (levelCoeff n b) =
      (gPoly n).comp (C b * X) - C (g n b) := by
    apply Polynomial.funext
    intro z
    simp [eval_level (by omega : 1 ≤ n), eval_gPoly, eval_comp]
  rw [hp, derivative_sub, derivative_C, sub_zero, derivative_comp, derivative_mul,
    derivative_C, zero_mul, zero_add, derivative_X, mul_one, eval_mul, eval_C, eval_comp,
    eval_mul, eval_C, eval_X, mul_one]
  exact mul_ne_zero (by intro heq; simp [heq] at hb)
    (eval_derivative_gPoly hn hn6 (g_norm_one_cases hn hn6 hb.le he))

theorem equality_polarization {n : ℕ} (hn : 2 ≤ n) (hn6 : n ≤ 6)
    {z : Fin (n - 1) → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    {b : ℂ} (hb : ‖b‖ ≤ 1)
    (heq : symMultiaffine (n - 1) (hkkCoeff n) z = g n b) (he : ‖g n b‖ = 1) :
    ∀ i, z i = b := by
  have hb1 := g_norm_one_boundary hn hn6 hb he
  by_cases h2 : n = 2
  · subst n
    intro i
    have hzconst : z = fun _ => z i := by
      funext j
      have : j = i := Fin.ext (by have := j.isLt; have := i.isLt; omega)
      rw [this]
    have heq' := heq
    rw [hzconst, diagonal_hkk (by omega : 1 ≤ 2)] at heq'
    exact g_level_unique (by omega) (by omega) hb (hz i) he heq'
  · have hbne : b ≠ 0 := by intro h; simp [h] at hb1
    let z' : Fin (n - 1) → ℂ := fun i => z i / b
    have hz' (i) : ‖z' i - 0‖ ≤ 1 := by
      simpa [z', norm_div, hb1] using hz i
    have hscale (x : ℂ) : b * (x / b) = x := by field_simp
    have hv : symMultiaffine (n - 1) (levelCoeff n b) z' = 0 := by
      rw [sym_level, show (fun i => b * z' i) = z from funext (fun i => hscale (z i)), heq,
        sub_self]
    intro i
    by_contra hi
    refine grace_walsh_szego_closedBall_unique_boundary (m := n - 1) (by omega)
      (center := 0) (r := 1) zero_lt_one (levelCoeff n b) z' hz' ?_ ?_ ?_ ?_ hv
    · simp [eval_level (by omega : 1 ≤ n)]
    · simpa using level_derivative hn hn6 hb1 he
    · intro x hx hne hx0
      simp only [sub_zero] at hx
      have hbx : ‖b * x‖ ≤ 1 := by simpa [norm_mul, hb1] using hx
      rw [eval_level (by omega : 1 ≤ n), sub_eq_zero] at hx0
      have h := g_level_unique hn hn6 hb hbx he hx0
      apply hne
      simpa using (mul_left_cancel₀ hbne (show b * x = b * 1 by simpa using h))
    · refine ⟨i, ?_⟩
      simp only [Complex.ofReal_one, zero_add]
      intro h
      apply hi
      rw [← hscale (z i), show z i / b = 1 from h, mul_one]

end DualSmaleHkk
