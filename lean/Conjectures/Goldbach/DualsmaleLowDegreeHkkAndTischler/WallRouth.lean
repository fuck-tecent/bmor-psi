import Conjectures.Goldbach.DualsmaleLowDegreeHkkAndTischler.PolynomialReduction

/-
MIT License

Copyright (c) 2026 Ivan Besevic

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

open Complex Polynomial DualSmale
open scoped BigOperators

namespace DualSmaleHkk

/-! ### Section 2: Wall-Routh Continued Fraction Hurwitz Engine & Non-Vanishing for `2 ≤ n ≤ 7` -/

/-- Bottom-up Wall-Routh continued fraction pair `(P_k(s), P_{k-1}(s))` for a list of positive
    quotients `[c_1, ..., c_d]` (head = top quotient `c_1`, tail = bottom quotient `c_d`). -/
def wallPair : List ℝ → ℂ → ℂ × ℂ
  | [], _ => (1, 0)
  | c :: cs, s =>
    let pq := wallPair cs s
    ((c : ℂ) * s * pq.1 + pq.2, pq.1)

/-- Wall-Routh sum polynomial `W(cs, s) = P_d(s) + P_{d-1}(s)`. -/
def wallSum (cs : List ℝ) (s : ℂ) : ℂ :=
  (wallPair cs s).1 + (wallPair cs s).2

/-- For `Re(s) > 0` and any nonempty list of strictly positive quotients `cs`,
    `p = (wallPair cs s).1` and `q = (wallPair cs s).2` are nonzero and `Re(p / q) > 0`. -/
lemma wallPair_re_pos :
    ∀ (cs : List ℝ), cs ≠ [] → (∀ c ∈ cs, 0 < c) →
      ∀ s : ℂ, 0 < s.re →
        (wallPair cs s).1 ≠ 0 ∧ (wallPair cs s).2 ≠ 0 ∧
        0 < ((wallPair cs s).1 / (wallPair cs s).2).re := by
  intro cs
  induction cs with
  | nil => intro hne; exact absurd rfl hne
  | cons c cs ih =>
    intro _ hpos s hs
    have hc : 0 < c := hpos c (List.mem_cons_self)
    cases cs with
    | nil =>
      simp only [wallPair, mul_one, add_zero, div_one]
      have hre : 0 < ((c : ℂ) * s).re := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_pos hc hs
      have hne : (c : ℂ) * s ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre; linarith
      exact ⟨hne, one_ne_zero, hre⟩
    | cons c' cs' =>
      have hih := ih (List.cons_ne_nil c' cs') (fun x hx => hpos x (List.mem_cons_of_mem c hx)) s hs
      rcases hih with ⟨hp_ne, hq_ne, hratio_pos⟩
      set p := (wallPair (c' :: cs') s).1
      set q := (wallPair (c' :: cs') s).2
      have hdiv_eq : ((c : ℂ) * s * p + q) / p = (c : ℂ) * s + (p / q)⁻¹ := by
        field_simp [hp_ne, hq_ne]
      have hinv_re : 0 < ((p / q)⁻¹).re := by
        rw [Complex.inv_re]
        have hns : 0 < Complex.normSq (p / q) := Complex.normSq_pos.mpr (div_ne_zero hp_ne hq_ne)
        exact div_pos hratio_pos hns
      have hcs_re : 0 < ((c : ℂ) * s).re := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_pos hc hs
      have hnew_re : 0 < (((c : ℂ) * s * p + q) / p).re := by
        rw [hdiv_eq, Complex.add_re]; linarith
      have hnew_ne : (c : ℂ) * s * p + q ≠ 0 := by
        intro h0; rw [h0, zero_div, Complex.zero_re] at hnew_re; linarith
      exact ⟨hnew_ne, hp_ne, hnew_re⟩

/-- On the imaginary axis `Re(s) = 0`, `(wallPair cs s).1` and `(wallPair cs s).2` have opposite
    real/imaginary parity and never vanish simultaneously. -/
lemma wallPair_imag_axis :
    ∀ (cs : List ℝ) (s : ℂ), s.re = 0 →
      (((wallPair cs s).1.re = 0 ∧ (wallPair cs s).2.im = 0) ∨
       ((wallPair cs s).1.im = 0 ∧ (wallPair cs s).2.re = 0)) ∧
      ¬((wallPair cs s).1 = 0 ∧ (wallPair cs s).2 = 0) := by
  intro cs
  induction cs with
  | nil =>
    intro s _
    simp only [wallPair]
    exact ⟨Or.inr ⟨by simp, by simp⟩, fun h => one_ne_zero h.1⟩
  | cons c cs ih =>
    intro s hs
    rcases ih s hs with ⟨hpar, hnz⟩
    simp only [wallPair]
    constructor
    · rcases hpar with ⟨hpre, hqim⟩ | ⟨hpim, hqre⟩
      · right
        refine ⟨?_, hpre⟩
        simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, hs, hpre, hqim]
        ring
      · left
        refine ⟨?_, hpim⟩
        simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, hs, hpim, hqre]
        ring
    · rintro ⟨h1, h2⟩
      rw [h2, mul_zero, zero_add] at h1
      exact hnz ⟨h2, h1⟩

/-- **Wall-Routh Hurwitz Certificate Theorem**:
    For ANY nonempty list of strictly positive reals `cs` and ANY `s : ℂ` with `0 ≤ s.re`,
    `wallSum cs s ≠ 0`! -/
theorem wallSum_ne_zero_of_re_nonneg {cs : List ℝ} (hne : cs ≠ []) (hpos : ∀ c ∈ cs, 0 < c)
    {s : ℂ} (hs : 0 ≤ s.re) : wallSum cs s ≠ 0 := by
  unfold wallSum
  rcases lt_or_eq_of_le hs with hlt | heq
  · rcases wallPair_re_pos cs hne hpos s hlt with ⟨_, hq_ne, hre_pos⟩
    intro h0
    have hdiv : (wallPair cs s).1 / (wallPair cs s).2 = -1 := by
      have h1 : (wallPair cs s).1 = -(wallPair cs s).2 := by linear_combination h0
      rw [h1, neg_div, div_self hq_ne]
    rw [hdiv] at hre_pos
    simp at hre_pos
    linarith
  · rcases wallPair_imag_axis cs s heq.symm with ⟨hpar, hnz⟩
    intro h0
    have hre0 : (wallPair cs s).1.re + (wallPair cs s).2.re = 0 := by
      have := congrArg Complex.re h0; simpa using this
    have him0 : (wallPair cs s).1.im + (wallPair cs s).2.im = 0 := by
      have := congrArg Complex.im h0; simpa using this
    rcases hpar with ⟨h1re, h2im⟩ | ⟨h1im, h2re⟩
    · have h2re : (wallPair cs s).2.re = 0 := by linarith
      have h1im : (wallPair cs s).1.im = 0 := by linarith
      exact hnz ⟨Complex.ext h1re h1im, Complex.ext h2re h2im⟩
    · have h1re : (wallPair cs s).1.re = 0 := by linarith
      have h2im : (wallPair cs s).2.im = 0 := by linarith
      exact hnz ⟨Complex.ext h1re h1im, Complex.ext h2re h2im⟩

/-- Cayley transform reduction: if `H_n(s) = ∑_{j=0}^{n-2} (n-1-j) * (2s)^j * (1+s)^{n-2-j}`
    never vanishes on `0 ≤ s.re`, then `RnPoly n (1 - w) ≠ 0` for all `‖w‖ ≤ 1`! -/
lemma RnPoly_ne_zero_of_cayley {n : ℕ} (hn : 2 ≤ n)
    (hH : ∀ s : ℂ, 0 ≤ s.re →
      ∑ j ∈ Finset.range (n - 1), ((n - 1 - j : ℕ) : ℂ) * (2 * s) ^ j * (1 + s) ^ (n - 2 - j) ≠ 0) :
    ∀ w : ℂ, ‖w‖ ≤ 1 → RnPoly n (1 - w) ≠ 0 := by
  intro w hw
  by_cases hw1 : w = -1
  · subst hw1
    -- At w = -1, 1 - w = 2, and RnPoly n 2 is a sum of strictly positive real numbers!
    unfold RnPoly
    have hre_pos : 0 < (∑ j ∈ Finset.range (n - 1), ((n - 1 - j : ℕ) : ℂ) * (1 - (-1 : ℂ)) ^ j).re := by
      rw [Complex.re_sum]
      apply Finset.sum_pos
      · intro j hj
        rw [Finset.mem_range] at hj
        have h12 : (1 - (-1 : ℂ)) ^ j = ((2 ^ j : ℕ) : ℂ) := by norm_num
        rw [h12, ← Nat.cast_mul, Complex.natCast_re]
        exact_mod_cast Nat.mul_pos (by omega) (Nat.pow_pos (by norm_num))
      · exact Finset.nonempty_range_iff.mpr (by omega)
    intro h0; rw [h0, Complex.zero_re] at hre_pos; linarith
  · -- Define s = (1 - w) / (1 + w); then 0 ≤ s.re, 1 + s = 2 / (1 + w) ≠ 0, and 2s / (1 + s) = 1 - w!
    have h1w : 1 + w ≠ 0 := fun h0 => hw1 (by linear_combination h0)
    set s : ℂ := (1 - w) / (1 + w)
    have hs_re : 0 ≤ s.re := by
      dsimp [s]
      rw [Complex.div_re]
      have hnum : (1 - w).re * (1 + w).re + (1 - w).im * (1 + w).im = 1 - Complex.normSq w := by
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.one_re, Complex.one_im, Complex.normSq_apply]
        ring
      have hns1 : Complex.normSq w ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
      have hden_pos : 0 < Complex.normSq (1 + w) := Complex.normSq_pos.mpr h1w
      have hEq : (1 - w).re * (1 + w).re / Complex.normSq (1 + w) +
          (1 - w).im * (1 + w).im / Complex.normSq (1 + w) =
          ((1 - w).re * (1 + w).re + (1 - w).im * (1 + w).im) / Complex.normSq (1 + w) := by ring
      rw [hEq, hnum]
      exact div_nonneg (by linarith) (le_of_lt hden_pos)
    have h1s_ne : 1 + s ≠ 0 := by
      dsimp [s]
      have h1 : 1 + (1 - w) / (1 + w) = 2 / (1 + w) := by field_simp [h1w]; ring
      rw [h1]
      exact div_ne_zero (by norm_num) h1w
    have hrel : 2 * s / (1 + s) = 1 - w := by
      dsimp [s]; field_simp [h1w]; ring
    have hscale : (1 + s) ^ (n - 2) * RnPoly n (1 - w) =
        ∑ j ∈ Finset.range (n - 1), ((n - 1 - j : ℕ) : ℂ) * (2 * s) ^ j * (1 + s) ^ (n - 2 - j) := by
      unfold RnPoly
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
      rw [Finset.mem_range] at hj
      rw [← hrel, div_pow]
      have hpow : (1 + s) ^ (n - 2) = (1 + s) ^ (n - 2 - j) * (1 + s) ^ j := by
        rw [← pow_add, show n - 2 - j + j = n - 2 by omega]
      rw [hpow]
      have hj_ne : (1 + s) ^ j ≠ 0 := pow_ne_zero j h1s_ne
      field_simp [hj_ne]
    intro h0
    rw [h0, mul_zero] at hscale
    exact hH s hs_re hscale.symm

/-- Exact non-vanishing of `RnPoly n (1 - w)` on `‖w‖ ≤ 1` for EVERY `2 ≤ n ≤ 7`! -/
theorem RnPoly_one_sub_ne_zero_le_7 {n : ℕ} (hn2 : 2 ≤ n) (hn7 : n ≤ 7)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : RnPoly n (1 - w) ≠ 0 := by
  have hcheck : ∀ (cs : List ℝ) (scale : ℂ), cs ≠ [] → (∀ c ∈ cs, 0 < c) → scale ≠ 0 →
      (∀ s : ℂ, ∑ j ∈ Finset.range (n - 1), ((n - 1 - j : ℕ) : ℂ) * (2 * s) ^ j * (1 + s) ^ (n - 2 - j) =
        scale * wallSum cs s) → RnPoly n (1 - w) ≠ 0 := by
    intro cs scale hne hpos hsc hid
    apply RnPoly_ne_zero_of_cayley hn2 _ w hw
    intro s hs
    rw [hid s]
    exact mul_ne_zero hsc (wallSum_ne_zero_of_re_nonneg hne hpos hs)
  interval_cases n
  · -- n = 2: RnPoly 2 (1 - w) = 1
    simp [RnPoly]
  · -- n = 3
    refine hcheck [2] 2 (by simp) (by norm_num) (by norm_num) (fun s => ?_)
    simp [wallSum, wallPair, Finset.sum_range_succ]; ring
  · -- n = 4
    refine hcheck [11/10, 10/3] 3 (by simp) (by norm_num) (by norm_num) (fun s => ?_)
    simp [wallSum, wallPair, Finset.sum_range_succ]; ring
  · -- n = 5
    refine hcheck [13/16, 128/59, 59/16] 4 (by simp) (by norm_num) (by norm_num) (fun s => ?_)
    simp [wallSum, wallPair, Finset.sum_range_succ]; ring
  · -- n = 6
    refine hcheck [19/28, 84/47, 2209/896, 896/235] 5 (by simp) (by norm_num) (by norm_num) (fun s => ?_)
    simp [wallSum, wallPair, Finset.sum_range_succ]; ring
  · -- n = 7
    refine hcheck [20/33, 3267/2008, 504008/235389, 50879689/21051872, 83872/21399] 6
      (by simp) (by norm_num) (by norm_num) (fun s => ?_)
    simp [wallSum, wallPair, Finset.sum_range_succ]; ring

end DualSmaleHkk
