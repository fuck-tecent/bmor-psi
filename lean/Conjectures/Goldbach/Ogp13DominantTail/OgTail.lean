import Conjectures.Goldbach.Ogp13DominantTail.OgDefs
import Conjectures.Goldbach.Anon13Eventual.ApTorus

/-!
Adapted from Conjectures.Goldbach.Anon13Eventual.ApTail (Apache-2.0).
Polynomial factors at the smaller roots still give exponential decay after rescaling.
-/

namespace OG
open Finset Filter
open scoped Topology

variable {m d : ℕ} {ρ : ℝ} {a w : Fin m → ℂ} {b : Fin d → Polynomial ℂ} {y : Fin d → ℂ}

private theorem poly_decay (q : Polynomial ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun n : ℕ => q.eval (n : ℂ) * z ^ n) atTop (𝓝 0) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add, add_mul, add_zero] using hp.add hq
  | monomial k c =>
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Polynomial.eval_monomial, norm_mul, norm_pow, Complex.norm_natCast, mul_assoc,
      mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one k (norm_nonneg z) hz).const_mul ‖c‖

private theorem small_tail (b : Fin d → Polynomial ℂ) (hr : 0 < ρ) (hy : ∀ i, ‖y i‖ < ρ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ‖expSum y b n‖ < ε * ρ ^ n := by
  have h : Tendsto (fun n : ℕ => expSum y b n / (ρ : ℂ) ^ n) atTop (𝓝 0) := by
    have ht (i : Fin d) :
        Tendsto (fun n : ℕ => (b i).eval (n : ℂ) * (y i / (ρ : ℂ)) ^ n) atTop (𝓝 (0 : ℂ)) := by
      have hyi : ‖y i / (ρ : ℂ)‖ < 1 := by
        rw [norm_div, Complex.norm_of_nonneg hr.le, div_lt_one hr]
        exact hy i
      exact poly_decay (b i) hyi
    simpa only [expSum, Finset.sum_div, div_pow, ← mul_div_assoc, sum_const_zero] using
      (tendsto_finsetSum univ (fun i _ => ht i))
  filter_upwards [h.norm.eventually_lt_const (by simpa using he : ‖(0 : ℂ)‖ < ε)] with n hn
  rw [norm_div, norm_pow, Complex.norm_of_nonneg hr.le] at hn
  exact (div_lt_iff₀ (pow_pos hr n)).mp hn

private theorem between_roots (hr : 0 < ρ) (hy : ∀ i, ‖y i‖ < ρ) :
    ∃ γ : ℝ, 0 < γ ∧ γ < ρ ∧ ∀ i, ‖y i‖ < γ := by
  let S := insert (0 : ℝ) (univ.image (fun i => ‖y i‖))
  have hS : S.Nonempty := ⟨0, mem_insert_self _ _⟩
  have hmax : S.max' hS < ρ := by
    rcases mem_insert.mp (S.max'_mem hS) with heq | him
    · exact heq.trans_lt hr
    obtain ⟨i, _, hi⟩ := mem_image.mp him
    rw [← hi]
    exact hy i
  obtain ⟨γ, hγ, hγ'⟩ := exists_between hmax
  refine ⟨γ, (S.le_max' 0 (mem_insert_self _ _)).trans_lt hγ, hγ', fun i => ?_⟩
  exact (S.le_max' _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))).trans_lt hγ

private theorem revisit (a : Fin m → ℂ) (hm : 0 < m) (hw : ∀ i, ‖w i‖ = 1)
    (j N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, N < n ∧ ‖AP.powerSum a w n - AP.powerSum a w j‖ < ε := by
  let u := fun i => w i ^ j
  have hu : ∀ i, ‖u i‖ = 1 := by
    intro i
    dsimp [u]
    rw [norm_pow, hw, one_pow]
  have hrel : ∀ M, AP.closeRel w u M := by
    intro _ e f _ _ hef
    have hp (k : Fin m → ℕ) (i : Fin m) : u i ^ k i = (w i ^ k i) ^ j := by
      dsimp [u]
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    simp_rw [hp e, hp f]
    rw [prod_pow, prod_pow, hef]
  let F := fun v : Fin m → ℂ => ∑ i, a i * v i
  have hc : Continuous F :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := u)) ε he
  obtain ⟨n, hn, hphase⟩ := AP.torus w u hw hu hrel δ hδ (N + m)
  refine ⟨n, (Nat.lt_add_of_pos_right hm).trans_le hn, ?_⟩
  change ‖F (fun i => w i ^ n) - F u‖ < ε
  rw [← dist_eq_norm]
  apply hd
  rw [dist_pi_lt_iff hδ]
  intro i
  rw [dist_eq_norm]
  exact hphase i

private theorem re_of_dominant {u v : ℂ} (hr : (u + v).im = 0) (hu : 0 ≤ u.re)
    (hd : ‖v‖ < ‖u‖) : 0 ≤ (u + v).re := by
  rw [Complex.add_im] at hr
  rw [Complex.add_re]
  by_contra! hneg
  have hre : u.re ≤ -v.re := by linarith
  have hi : u.im = -v.im := by linarith
  have hsq := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hd
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hi] at hsq
  nlinarith only [hsq, pow_le_pow_left₀ hu hre 2]

theorem tail_iff (hr : 0 < ρ) (hm : 0 < m) (hw : ∀ i, ‖w i‖ = 1)
    (hy : ∀ i, ‖y i‖ < ρ)
    (hs : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ n : ℕ in atTop, r ^ n ≤ ‖AP.powerSum a w n‖)
    (hreal : ∀ n, ((ρ : ℂ)^n * AP.powerSum a w n + expSum y b n).im = 0) :
    (∀ᶠ n : ℕ in atTop, 0 ≤ ((ρ : ℂ)^n * AP.powerSum a w n + expSum y b n).re) ↔
      (∀ M, AP.Pass a w M) := by
  constructor
  · intro ht M j _
    by_contra! hneg
    let ε := -(AP.powerSum a w j).re / 3
    have he : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.and (small_tail b hr hy he))
    obtain ⟨n, hn, hclose⟩ := revisit a hm hw j N he
    obtain ⟨hsum, htail⟩ := hN n hn.le
    have hdiff := (Complex.re_le_norm _).trans_lt hclose
    rw [Complex.sub_re] at hdiff
    have hleft : (AP.powerSum a w n).re < -ε := by
      unfold ε at hdiff ⊢
      linarith
    have hright := (Complex.re_le_norm _).trans_lt htail
    rw [Complex.add_re, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hsum
    linarith only [hsum, hright, mul_lt_mul_of_pos_left hleft (pow_pos hr n)]
  · intro hpass
    obtain ⟨γ, hγ, hγ', hyi⟩ := between_roots hr hy
    filter_upwards [hs (γ / ρ) (div_pos hγ hr) ((div_lt_one hr).mpr hγ'),
      small_tail b hγ hyi one_pos] with n hlead htail
    rw [one_mul] at htail
    have hpos : 0 ≤ ((ρ : ℂ)^n * AP.powerSum a w n).re := by
      rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact mul_nonneg (pow_pos hr n).le (hpass n n le_rfl)
    have hd : ‖expSum y b n‖ < ‖(ρ : ℂ)^n * AP.powerSum a w n‖ := by
      rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr.le, mul_comm]
      rw [div_pow] at hlead
      exact htail.trans_le ((div_le_iff₀ (pow_pos hr n)).mp hlead)
    exact re_of_dominant (hreal n) hpos hd

end OG
