import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI2a
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIExactIntegralL2
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIJacobiFejer

/-!
# Type I Dispersion Fixed-z Separated Jacobi Cancellation: Core Tails & Regime A (`RoughFIDispersionTypeI2b`)

Proves:
1. Core counting and tail bounds for `primaryPrimitiveSet M`:
   - `card_w2_of_detIm_eq_le` and `card_box_of_detIm_eq_le`,
   - `sum_inv_totient_sqf_le`,
   - `sum_tau_detIm_gt_T_le` (Markov tail for dropping `q_odd.divisors.card ≤ T_τ`),
   - `sum_pairs_small_detIm_tau_le`, `sum_pairs_two_pow_detIm_tau_le`,
     `sum_pairs_sq_dvd_qOdd_tau_le`, and `sum_pairs_re_dvd_tau_le`,
   - `projLineKeyAny` and `dvd_detIm_iff_projLineKeyAny_eq` (arbitrary-modulus projective line),
   - `jacobiSym_canonicalLam2_sq_eq_one`.
2. Regime A (`2 ≤ d`, `d * R_cut ≤ q_odd`) cancellation bound via `direct_jacobi_line_sum_ge2_le`
   and `abs_sum_jacobi_arithProg_le` on interior non-crossing grid squares.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical

/-! ## Section 1: Core Counting Lemmas, Divisor Tails, and General Projective-Line Partition -/

/-- Upper bound on the cardinality of `primaryPrimitiveSet M` (`≤ 16 * M` for all `M ≥ 1`). -/
lemma card_primaryPrimitiveSet_le_sixteen_mul {M : ℕ} (hM : 1 ≤ M) :
    (primaryPrimitiveSet M).card ≤ 16 * M := by
  set L := Nat.sqrt (2 * M)
  have hL_sq : L * L ≤ 2 * M := Nat.sqrt_le (2 * M)
  have hsub : primaryPrimitiveSet M ⊆
      (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).image
        (fun p => (⟨p.1, p.2⟩ : GaussianInt)) := by
    intro w hw
    obtain ⟨hre1, hre2, him1, him2⟩ := primaryPrimitiveSet_coords_le hw
    refine Finset.mem_image.mpr ⟨(w.re, w.im), Finset.mem_product.mpr ⟨?_, ?_⟩, by cases w; rfl⟩
    · exact Finset.mem_Icc.mpr ⟨hre1, hre2⟩
    · exact Finset.mem_Icc.mpr ⟨him1, him2⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Int.card_Icc]
  have hspan : ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 := by omega
  rw [hspan]
  have hL_ge1 : 1 ≤ L := by
    have : 1 * 1 ≤ 2 * M := by omega
    exact Nat.le_sqrt.mpr this
  nlinarith

/-- For any primitive `w₁ ∈ primaryPrimitiveSet M`, any box radius `B ≤ Nat.sqrt (2 * M)`,
and any `m ≥ 1`, at most `18` lattice points `(a, b) ∈ [-B, B]²` satisfy
`|w₁.im * a - w₁.re * b| = m`. -/
lemma card_box_of_detIm_eq_le {M B m : ℕ} (hM : 1 ≤ M)
    {w₁ : GaussianInt} (hw₁ : w₁ ∈ primaryPrimitiveSet M)
    (hB : B ≤ Nat.sqrt (2 * M)) :
    ((Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
      (fun ab => (w₁.im * ab.1 - w₁.re * ab.2).natAbs = m)).card ≤ 18 := by
  set S := Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hprim1 : Int.gcd w₁.re w₁.im = 1 := (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.2
  have hnorm_gt : (M : ℤ) ≤ w₁.norm := (mem_primaryPrimitiveSet_iff.mp hw₁).1
  have hL_sq : Nat.sqrt (2 * M) * Nat.sqrt (2 * M) ≤ 2 * M := Nat.sqrt_le (2 * M)
  have hmax_sq : (2 * M : ℤ) ≤ 4 * (max |w₁.re| |w₁.im|) ^ 2 := by
    have h1 : w₁.re ^ 2 ≤ (max |w₁.re| |w₁.im|) ^ 2 := by
      rw [← sq_abs w₁.re]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have h2 : w₁.im ^ 2 ≤ (max |w₁.re| |w₁.im|) ^ 2 := by
      rw [← sq_abs w₁.im]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    have hn : w₁.norm = w₁.re ^ 2 + w₁.im ^ 2 := by
      unfold Zsqrtd.norm; ring
    linarith
  have hmax_ge : (B : ℤ) ≤ 2 * max |w₁.re| |w₁.im| := by
    have hB_sq : (B : ℤ) ^ 2 ≤ (2 * M : ℤ) := by
      have : B * B ≤ 2 * M := (Nat.mul_le_mul hB hB).trans hL_sq
      have : (B : ℤ) * (B : ℤ) ≤ (2 * M : ℤ) := by exact_mod_cast this
      nlinarith
    have h4 : (B : ℤ) ^ 2 ≤ (2 * max |w₁.re| |w₁.im|) ^ 2 := by nlinarith
    have hnn : 0 ≤ 2 * max |w₁.re| |w₁.im| := by
      have := le_trans (abs_nonneg w₁.re) (le_max_left |w₁.re| |w₁.im|); linarith
    nlinarith
  have hmax_pos : 0 < max |w₁.re| |w₁.im| := by
    by_contra hle; push Not at hle
    have : max |w₁.re| |w₁.im| = 0 := le_antisymm hle (le_trans (abs_nonneg w₁.re) (le_max_left _ _))
    rw [this] at hmax_sq
    have hM_pos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (by omega : 0 < M)
    linarith
  have hcard_signed : ∀ (s : ℤ),
      (S.filter (fun ab => w₁.im * ab.1 - w₁.re * ab.2 = s)).card ≤ 9 := by
    intro s
    set F := S.filter (fun ab => w₁.im * ab.1 - w₁.re * ab.2 = s)
    by_cases hne : F.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hp₀S : p₀ ∈ S := (Finset.mem_filter.mp hp₀).1
      have hp₀eq : w₁.im * p₀.1 - w₁.re * p₀.2 = s := (Finset.mem_filter.mp hp₀).2
      have hp₀_b1 : -(B : ℤ) ≤ p₀.1 ∧ p₀.1 ≤ (B : ℤ) :=
        Finset.mem_Icc.mp (Finset.mem_product.mp hp₀S).1
      have hp₀_b2 : -(B : ℤ) ≤ p₀.2 ∧ p₀.2 ≤ (B : ℤ) :=
        Finset.mem_Icc.mp (Finset.mem_product.mp hp₀S).2
      have hsub : F ⊆ (Finset.Icc (-4 : ℤ) 4).image
          (fun t => (p₀.1 + t * w₁.re, p₀.2 + t * w₁.im)) := by
        intro p hp
        have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
        have hpeq : w₁.im * p.1 - w₁.re * p.2 = s := (Finset.mem_filter.mp hp).2
        have hp_b1 : -(B : ℤ) ≤ p.1 ∧ p.1 ≤ (B : ℤ) :=
          Finset.mem_Icc.mp (Finset.mem_product.mp hpS).1
        have hp_b2 : -(B : ℤ) ≤ p.2 ∧ p.2 ≤ (B : ℤ) :=
          Finset.mem_Icc.mp (Finset.mem_product.mp hpS).2
        have hdiff : w₁.im * (p.1 - p₀.1) = w₁.re * (p.2 - p₀.2) := by linarith
        have hcop : IsCoprime w₁.re w₁.im := Int.isCoprime_iff_gcd_eq_one.mpr hprim1
        have hdvd1 : w₁.re ∣ (p.1 - p₀.1) :=
          hcop.dvd_of_dvd_mul_left ⟨p.2 - p₀.2, by linarith⟩
        rcases hdvd1 with ⟨t, ht⟩
        have hre_ne : w₁.re ≠ 0 := by
          have hpri := (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.1
          rcases hpri with ⟨h, _, _⟩; omega
        have ht2 : p.2 - p₀.2 = t * w₁.im := by
          have : w₁.re * (p.2 - p₀.2) = w₁.re * (t * w₁.im) := by
            calc w₁.re * (p.2 - p₀.2) = w₁.im * (p.1 - p₀.1) := hdiff.symm
              _ = w₁.im * (w₁.re * t) := by rw [ht]
              _ = w₁.re * (t * w₁.im) := by ring
          exact mul_left_cancel₀ hre_ne this
        have ht1 : p.1 = p₀.1 + t * w₁.re := by linarith
        have ht2' : p.2 = p₀.2 + t * w₁.im := by linarith
        have htabs_re : |t| * |w₁.re| ≤ 2 * (B : ℤ) := by
          rw [← abs_mul]
          have : t * w₁.re = p.1 - p₀.1 := by linarith
          rw [this, abs_le]; omega
        have htabs_im : |t| * |w₁.im| ≤ 2 * (B : ℤ) := by
          rw [← abs_mul]
          have : t * w₁.im = p.2 - p₀.2 := by linarith
          rw [this, abs_le]; omega
        have htabs_max : |t| * max |w₁.re| |w₁.im| ≤ 2 * (B : ℤ) := by
          rcases le_total |w₁.re| |w₁.im| with h | h
          · rw [max_eq_right h]; exact htabs_im
          · rw [max_eq_left h]; exact htabs_re
        have htabs_le4 : |t| ≤ 4 := by
          have h1 : |t| * max |w₁.re| |w₁.im| ≤ 4 * max |w₁.re| |w₁.im| := by linarith
          nlinarith
        refine Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr (abs_le.mp htabs_le4), ?_⟩
        ext <;> simp [ht1, ht2']
      refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
      rw [Int.card_Icc]; norm_num
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  have hunion : S.filter (fun ab => (w₁.im * ab.1 - w₁.re * ab.2).natAbs = m) ⊆
      S.filter (fun ab => w₁.im * ab.1 - w₁.re * ab.2 = (m : ℤ)) ∪
      S.filter (fun ab => w₁.im * ab.1 - w₁.re * ab.2 = -(m : ℤ)) := by
    intro ab hab
    rcases Finset.mem_filter.mp hab with ⟨hS, hm_eq⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases Int.natAbs_eq (w₁.im * ab.1 - w₁.re * ab.2) with hpos | hneg
    · left; exact ⟨hS, by rw [hpos, hm_eq]⟩
    · right; exact ⟨hS, by rw [hm_eq] at hneg; omega⟩
  exact (Finset.card_le_card hunion).trans
    ((Finset.card_union_le _ _).trans (by linarith [hcard_signed (m : ℤ), hcard_signed (-(m : ℤ))]))

/-- For any `w₁ ∈ primaryPrimitiveSet M` and any `m : ℕ`, at most `18` elements
`w₂ ∈ primaryPrimitiveSet M` satisfy `(detIm w₁ w₂).natAbs = m`. -/
lemma card_w2_of_detIm_eq_le {M m : ℕ} (hM : 1 ≤ M)
    {w₁ : GaussianInt} (hw₁ : w₁ ∈ primaryPrimitiveSet M) :
    ((primaryPrimitiveSet M).filter (fun w₂ => (detIm w₁ w₂).natAbs = m)).card ≤ 18 := by
  set L := Nat.sqrt (2 * M)
  have hsub : ((primaryPrimitiveSet M).filter (fun w₂ => (detIm w₁ w₂).natAbs = m)).image
      (fun w₂ => (w₂.re, w₂.im)) ⊆
      (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
        (fun ab => (w₁.im * ab.1 - w₁.re * ab.2).natAbs = m) := by
    intro ab hab
    rcases Finset.mem_image.mp hab with ⟨w₂, hw₂, rfl⟩
    rcases Finset.mem_filter.mp hw₂ with ⟨hw₂M, hdet⟩
    obtain ⟨hre1, hre2, him1, him2⟩ := primaryPrimitiveSet_coords_le hw₂M
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hre1, hre2⟩, Finset.mem_Icc.mpr ⟨him1, him2⟩⟩, ?_⟩
    simpa [detIm] using hdet
  have hinj : Set.InjOn (fun w₂ : GaussianInt => (w₂.re, w₂.im))
      ((primaryPrimitiveSet M).filter (fun w₂ => (detIm w₁ w₂).natAbs = m)) := by
    intro a _ b _ h; cases a; cases b; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans (card_box_of_detIm_eq_le hM hw₁ le_rfl)

/-- Bound on the truncated reciprocal totient sum `∑_{g ≤ G₀, sqf} 1 / φ(g) ≤ (log G₀ + 1)²`. -/
lemma sum_inv_totient_sqf_le {G₀ : ℕ} (hG₀ : 1 ≤ G₀) :
    (∑ g ∈ (Finset.Icc 1 G₀).filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ)) ≤
      (Real.log (G₀ : ℝ) + 1) ^ 2 := by
  have hterm : ∀ g ∈ (Finset.Icc 1 G₀).filter Squarefree,
      (1 : ℝ) / (Nat.totient g : ℝ) ≤ (((Nat.divisors g).card : ℝ) ^ 1) / (g : ℝ) := by
    intro g hg
    have hg1 : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
    have hφ_pos : (0 : ℝ) < (Nat.totient g : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    rw [pow_one, div_le_div_iff₀ hφ_pos hg_pos, one_mul]
    have hle := self_le_totient_mul_divisors hg1
    have hleR : (g : ℝ) ≤ (Nat.totient g : ℝ) * ((Nat.divisors g).card : ℝ) := by
      exact_mod_cast hle
    linarith
  have h1 : (∑ g ∈ (Finset.Icc 1 G₀).filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ)) ≤
      ∑ g ∈ Finset.Icc 1 G₀, (((Nat.divisors g).card : ℝ) ^ 1) / (g : ℝ) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have h2 := sum_divisors_pow_div_le 1 G₀ hG₀
  simpa using h1.trans h2

/-- Pointwise bound on the divisor-filtered reciprocal totient sum over `g ∣ q_odd, g ≤ G₀`. -/
lemma sum_divisors_inv_totient_le {q_odd G₀ : ℕ} (hG₀ : 1 ≤ G₀) :
    (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀),
      (1 : ℝ) / (Nat.totient g : ℝ)) ≤ (Real.log (G₀ : ℝ) + 1) ^ 2 := by
  have hsub : q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀) ⊆
      (Finset.Icc 1 G₀).filter Squarefree := by
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hd, hsq, hle⟩
    have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg1, hle⟩, hsq⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (sum_inv_totient_sqf_le hG₀)

/-- Helper: `∑_{m ∈ Icc 1 N} τ(m)^k ≤ N * (log N + 1)^(2^k)` via `sum_divisors_pow_div_le`. -/
lemma sum_divisors_pow_le (k N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, ((Nat.divisors n).card : ℝ) ^ k) ≤
      (N : ℝ) * (Real.log (N : ℝ) + 1) ^ (2 ^ k) := by
  have h1 : (∑ n ∈ Finset.Icc 1 N, ((Nat.divisors n).card : ℝ) ^ k) ≤
      (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, (((Nat.divisors n).card : ℝ) ^ k) / (n : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_le : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
    have hnn : (0 : ℝ) ≤ ((Nat.divisors n).card : ℝ) ^ k := by positivity
    rw [mul_div_assoc', le_div_iff₀ hn_pos, mul_comm (N : ℝ)]
    exact mul_le_mul_of_nonneg_left hn_le hnn
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  exact h1.trans (mul_le_mul_of_nonneg_left (sum_divisors_pow_div_le k N hN) hN_nn)

/-- Helper: for any `q ≥ 1`, the odd part `q_odd = q / 2^(q.factorization 2)` satisfies
`τ(q_odd) ≤ τ(q)`. -/
lemma card_divisors_oddPart_le (q : ℕ) (hq : 1 ≤ q) :
    (q / 2 ^ (q.factorization 2)).divisors.card ≤ q.divisors.card := by
  have hdvd : q / 2 ^ (q.factorization 2) ∣ q := Nat.div_dvd_of_dvd (Nat.ordProj_dvd q 2)
  exact Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hdvd)

/-- **Markov Tail for Dropping `q_odd.divisors.card ≤ T_τ`** (without `1 / q` weight):
bounds `∑_{w₁, w₂, τ(q_odd) > T_τ} τ(q_odd) ≤ 576 * M² * (log(2M) + 1)^4 / T_τ`. -/
theorem sum_tau_detIm_gt_T_le {M T_τ : ℕ} (hM : 1 ≤ M) (hT : 1 ≤ T_τ) :
    (∑ w₁ ∈ primaryPrimitiveSet M,
      ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
        if T_τ < q_odd.divisors.card then (q_odd.divisors.card : ℝ) else 0) ≤
      576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (T_τ : ℝ) := by
  have hT_pos : (0 : ℝ) < (T_τ : ℝ) := by exact_mod_cast (by omega : 0 < T_τ)
  have hmarkov : ∀ w₁ ∈ primaryPrimitiveSet M,
      (∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
        if T_τ < q_odd.divisors.card then (q_odd.divisors.card : ℝ) else 0) ≤
      (1 / (T_τ : ℝ)) * ∑ m ∈ Finset.Icc 1 (2 * M),
        (18 : ℝ) * (((Nat.divisors m).card : ℝ) ^ 2) := by
    intro w₁ hw₁
    have hstep1 :
        (∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
          if T_τ < q_odd.divisors.card then (q_odd.divisors.card : ℝ) else 0) ≤
        (1 / (T_τ : ℝ)) * ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          (((detIm w₁ w₂).natAbs.divisors.card : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w₂ hw₂ => ?_
      dsimp only
      set q := (detIm w₁ w₂).natAbs
      set q_odd := q / 2 ^ (q.factorization 2)
      have hdet : detIm w₁ w₂ ≠ 0 := (Finset.mem_filter.mp hw₂).2
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
      split_ifs with hgt
      · have hle_q : (q_odd.divisors.card : ℝ) ≤ (q.divisors.card : ℝ) := by
          exact_mod_cast card_divisors_oddPart_le q hq1
        have hT_lt : (T_τ : ℝ) ≤ (q_odd.divisors.card : ℝ) := by exact_mod_cast hgt.le
        rw [one_div_mul_eq_div, le_div_iff₀ hT_pos]
        have hnn : (0 : ℝ) ≤ (q_odd.divisors.card : ℝ) := Nat.cast_nonneg _
        nlinarith
      · positivity
    refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hmaps : ∀ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        (detIm w₁ w₂).natAbs ∈ Finset.Icc 1 (2 * M) := fun w₂ hw₂ => by
      rcases Finset.mem_filter.mp hw₂ with ⟨hw₂M, hdet⟩
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet),
        detIm_natAbs_le_two_mul hw₁ hw₂M⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.sum_congr rfl (fun w₂ hw₂ => by rw [(Finset.mem_filter.mp hw₂).2]),
      Finset.sum_const, nsmul_eq_mul]
    have hcard : (((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0)).filter
        (fun w₂ => (detIm w₁ w₂).natAbs = m)).card ≤ 18 := by
      refine (Finset.card_le_card ?_).trans (card_w2_of_detIm_eq_le hM hw₁ (m := m))
      intro w₂ hw₂
      rw [Finset.mem_filter] at hw₂ ⊢
      exact ⟨(Finset.mem_filter.mp hw₂.1).1, hw₂.2⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  refine (Finset.sum_le_sum hmarkov).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcardW : ((primaryPrimitiveSet M).card : ℝ) ≤ 16 * (M : ℝ) := by
    exact_mod_cast card_primaryPrimitiveSet_le_sixteen_mul hM
  have hsum2 : (∑ m ∈ Finset.Icc 1 (2 * M), (18 : ℝ) * (((Nat.divisors m).card : ℝ) ^ 2)) ≤
      18 * (2 * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 4 := by
    rw [← Finset.mul_sum, mul_assoc]
    have h := sum_divisors_pow_le 2 (2 * M) (by omega)
    have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [h22] at h
    have h2M : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
    rw [h2M] at h
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hsum2_nn : 0 ≤ (1 / (T_τ : ℝ)) * ∑ m ∈ Finset.Icc 1 (2 * M), (18 : ℝ) * (((Nat.divisors m).card : ℝ) ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 2)))
  calc ((primaryPrimitiveSet M).card : ℝ) *
        ((1 / (T_τ : ℝ)) * ∑ m ∈ Finset.Icc 1 (2 * M), (18 : ℝ) * (((Nat.divisors m).card : ℝ) ^ 2))
      ≤ (16 * (M : ℝ)) *
        ((1 / (T_τ : ℝ)) * (18 * (2 * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 4)) := by
        refine mul_le_mul hcardW (mul_le_mul_of_nonneg_left hsum2 (by positivity))
          hsum2_nn (by positivity)
    _ = 576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (T_τ : ℝ) := by ring

/-- **Peel 1 (Small `|detIm w₁ w₂| ≤ B`)**:
`∑_{w₁, w₂, 0 < |detIm| ≤ B} τ(q_odd) ≤ 288 * M * B * (log(2M) + 1)^2`. -/
theorem sum_pairs_small_detIm_tau_le {M B : ℕ} (hM : 1 ≤ M) (hB : 1 ≤ B) :
    (∑ w₁ ∈ primaryPrimitiveSet M,
      ∑ w₂ ∈ (primaryPrimitiveSet M).filter
        (fun w₂ => 0 < (detIm w₁ w₂).natAbs ∧ (detIm w₁ w₂).natAbs ≤ B),
        (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ)) ≤
      288 * (M : ℝ) * (B : ℝ) * (Real.log (B : ℝ) + 1) ^ 2 := by
  have hinner : ∀ w₁ ∈ primaryPrimitiveSet M,
      (∑ w₂ ∈ (primaryPrimitiveSet M).filter
        (fun w₂ => 0 < (detIm w₁ w₂).natAbs ∧ (detIm w₁ w₂).natAbs ≤ B),
        (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ)) ≤
      18 * (B : ℝ) * (Real.log (B : ℝ) + 1) ^ 2 := by
    intro w₁ hw₁
    have hle1 : ∀ w₂ ∈ (primaryPrimitiveSet M).filter
        (fun w₂ => 0 < (detIm w₁ w₂).natAbs ∧ (detIm w₁ w₂).natAbs ≤ B),
        (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) ≤
        ((detIm w₁ w₂).natAbs.divisors.card : ℝ) := fun w₂ hw₂ => by
      exact_mod_cast card_divisors_oddPart_le _ (Finset.mem_filter.mp hw₂).2.1
    refine (Finset.sum_le_sum hle1).trans ?_
    have hmaps : ∀ w₂ ∈ (primaryPrimitiveSet M).filter
        (fun w₂ => 0 < (detIm w₁ w₂).natAbs ∧ (detIm w₁ w₂).natAbs ≤ B),
        (detIm w₁ w₂).natAbs ∈ Finset.Icc 1 B := fun w₂ hw₂ => by
      rcases (Finset.mem_filter.mp hw₂).2 with ⟨hpos, hle⟩
      exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ m ∈ Finset.Icc 1 B,
        (∑ w₂ ∈ ((primaryPrimitiveSet M).filter
          (fun w₂ => 0 < (detIm w₁ w₂).natAbs ∧ (detIm w₁ w₂).natAbs ≤ B)).filter
            (fun w₂ => (detIm w₁ w₂).natAbs = m),
          ((detIm w₁ w₂).natAbs.divisors.card : ℝ)) ≤
        18 * ((Nat.divisors m).card : ℝ) ^ 1 := by
      intro m _
      rw [Finset.sum_congr rfl (fun w₂ hw₂ => by rw [(Finset.mem_filter.mp hw₂).2]),
        Finset.sum_const, nsmul_eq_mul, pow_one]
      have hcard : (((primaryPrimitiveSet M).filter
          (fun w₂ => 0 < (detIm w₁ w₂).natAbs ∧ (detIm w₁ w₂).natAbs ≤ B)).filter
            (fun w₂ => (detIm w₁ w₂).natAbs = m)).card ≤ 18 := by
        refine (Finset.card_le_card ?_).trans (card_w2_of_detIm_eq_le hM hw₁ (m := m))
        intro w₂ hw₂; rw [Finset.mem_filter] at hw₂ ⊢
        exact ⟨(Finset.mem_filter.mp hw₂.1).1, hw₂.2⟩
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum, mul_assoc]
    have h := sum_divisors_pow_le 1 B hB
    have h2 : (2 : ℕ) ^ 1 = 2 := by norm_num
    rw [h2] at h
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcardW : ((primaryPrimitiveSet M).card : ℝ) ≤ 16 * (M : ℝ) := by
    exact_mod_cast card_primaryPrimitiveSet_le_sixteen_mul hM
  calc ((primaryPrimitiveSet M).card : ℝ) * (18 * (B : ℝ) * (Real.log (B : ℝ) + 1) ^ 2)
      ≤ (16 * (M : ℝ)) * (18 * (B : ℝ) * (Real.log (B : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_right hcardW (by positivity)
    _ = 288 * (M : ℝ) * (B : ℝ) * (Real.log (B : ℝ) + 1) ^ 2 := by ring

/-- Helper: for fixed `w₁ ∈ primaryPrimitiveSet M` and fixed modulus `s ≥ 1`,
`∑_{w₂ ∈ W, detIm ≠ 0, s ∣ |detIm|} τ(|detIm| / s) ≤ 18 * (2 M / s) * (log(2M) + 1)^2`. -/
lemma sum_w2_dvd_detIm_tau_quot_le {M s : ℕ} (hM : 1 ≤ M) (hs : 1 ≤ s)
    {w₁ : GaussianInt} (hw₁ : w₁ ∈ primaryPrimitiveSet M) :
    (∑ w₂ ∈ (primaryPrimitiveSet M).filter
        (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ s ∣ (detIm w₁ w₂).natAbs),
        (((detIm w₁ w₂).natAbs / s).divisors.card : ℝ)) ≤
      36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (s : ℝ) := by
  by_cases hdiv0 : 2 * M / s = 0
  · have hemp : (primaryPrimitiveSet M).filter
        (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ s ∣ (detIm w₁ w₂).natAbs) = ∅ := by
      ext w₂
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hw₂, hdet, hdvd⟩
      have hq1 : 1 ≤ (detIm w₁ w₂).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
      have hq2 : (detIm w₁ w₂).natAbs ≤ 2 * M := detIm_natAbs_le_two_mul hw₁ hw₂
      have hs_le : s ≤ (detIm w₁ w₂).natAbs := Nat.le_of_dvd (by omega) hdvd
      have : 1 ≤ 2 * M / s := Nat.div_pos (by omega) (by omega)
      omega
    rw [hemp, Finset.sum_empty]
    have hlog : 0 ≤ Real.log (2 * (M : ℝ)) := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      exact Real.log_nonneg (by linarith)
    positivity
  · have hN1 : 1 ≤ 2 * M / s := Nat.pos_of_ne_zero hdiv0
    have hmaps : ∀ w₂ ∈ (primaryPrimitiveSet M).filter
        (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ s ∣ (detIm w₁ w₂).natAbs),
        (detIm w₁ w₂).natAbs / s ∈ Finset.Icc 1 (2 * M / s) := fun w₂ hw₂ => by
      rcases Finset.mem_filter.mp hw₂ with ⟨hw₂M, hdet, hdvd⟩
      have hq1 : 1 ≤ (detIm w₁ w₂).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
      have hq2 : (detIm w₁ w₂).natAbs ≤ 2 * M := detIm_natAbs_le_two_mul hw₁ hw₂M
      have hs_le : s ≤ (detIm w₁ w₂).natAbs := Nat.le_of_dvd (by omega) hdvd
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos hs_le (by omega), Nat.div_le_div_right hq2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ m ∈ Finset.Icc 1 (2 * M / s),
        (∑ w₂ ∈ ((primaryPrimitiveSet M).filter
          (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ s ∣ (detIm w₁ w₂).natAbs)).filter
            (fun w₂ => (detIm w₁ w₂).natAbs / s = m),
          (((detIm w₁ w₂).natAbs / s).divisors.card : ℝ)) ≤
        18 * ((Nat.divisors m).card : ℝ) ^ 1 := by
      intro m _
      rw [Finset.sum_congr rfl (fun w₂ hw₂ => by rw [(Finset.mem_filter.mp hw₂).2]),
        Finset.sum_const, nsmul_eq_mul, pow_one]
      have hcard : (((primaryPrimitiveSet M).filter
          (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ s ∣ (detIm w₁ w₂).natAbs)).filter
            (fun w₂ => (detIm w₁ w₂).natAbs / s = m)).card ≤ 18 := by
        refine (Finset.card_le_card ?_).trans (card_w2_of_detIm_eq_le hM hw₁ (m := s * m))
        intro w₂ hw₂
        rcases Finset.mem_filter.mp hw₂ with ⟨hw₂f, hqeq⟩
        rcases Finset.mem_filter.mp hw₂f with ⟨hw₂M, _, hdvd⟩
        refine Finset.mem_filter.mpr ⟨hw₂M, ?_⟩
        rw [← hqeq, Nat.mul_div_cancel' hdvd]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum]
    have hsum := sum_divisors_pow_le 1 (2 * M / s) hN1
    have h2pow : (2 : ℕ) ^ 1 = 2 := by norm_num
    rw [h2pow] at hsum
    have hN_le : ((2 * M / s : ℕ) : ℝ) ≤ 2 * (M : ℝ) / (s : ℝ) := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      rw [le_div_iff₀ hs_pos]
      exact_mod_cast Nat.div_mul_le_self (2 * M) s
    have hlog_le : Real.log ((2 * M / s : ℕ) : ℝ) ≤ Real.log (2 * (M : ℝ)) := by
      apply Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * M / s))
      have : 2 * M / s ≤ 2 * M := Nat.div_le_self _ _
      exact_mod_cast this
    have hlog_nn : 0 ≤ Real.log ((2 * M / s : ℕ) : ℝ) + 1 := by
      have h1 := Real.log_nonneg (by exact_mod_cast hN1 : (1 : ℝ) ≤ ((2 * M / s : ℕ) : ℝ))
      linarith
    have hsq_le : (Real.log ((2 * M / s : ℕ) : ℝ) + 1) ^ 2 ≤ (Real.log (2 * (M : ℝ)) + 1) ^ 2 :=
      pow_le_pow_left₀ hlog_nn (by linarith) 2
    calc (18 : ℝ) * ∑ m ∈ Finset.Icc 1 (2 * M / s), ((Nat.divisors m).card : ℝ) ^ 1
        ≤ 18 * (((2 * M / s : ℕ) : ℝ) * (Real.log ((2 * M / s : ℕ) : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ 18 * ((2 * (M : ℝ) / (s : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) := by
          gcongr
      _ = 36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (s : ℝ) := by ring

/-- **Peel 2 (Large 2-adic valuation `E_2 < 2 ^ v_2(|detIm|)`)**:
`∑_{w₁, w₂, 2^e > E_2} τ(q_odd) ≤ 1152 * M² * (log(2M) + 1)^2 / E_2`. -/
theorem sum_pairs_two_pow_detIm_tau_le {M E_2 : ℕ} (hM : 1 ≤ M) (hE : 1 ≤ E_2) :
    (∑ w₁ ∈ primaryPrimitiveSet M,
      ∑ w₂ ∈ (primaryPrimitiveSet M).filter
        (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ E_2 < 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
        (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ)) ≤
      1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (E_2 : ℝ) := by
  set e₀ := Nat.log 2 E_2 + 1
  have h2e₀_gt : E_2 < 2 ^ e₀ := Nat.lt_pow_succ_log_self (by norm_num) E_2
  have h2e₀_le : 2 ^ e₀ ≤ 2 * E_2 := by
    have h1 : 2 ^ Nat.log 2 E_2 ≤ E_2 := Nat.pow_log_le_self 2 (by omega)
    dsimp only [e₀]; rw [pow_succ]; omega
  have hinner : ∀ w₁ ∈ primaryPrimitiveSet M,
      (∑ w₂ ∈ (primaryPrimitiveSet M).filter
        (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ E_2 < 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
        (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ)) ≤
      72 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (E_2 : ℝ) := by
    intro w₁ hw₁
    have hsub : (primaryPrimitiveSet M).filter
        (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ E_2 < 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)) ⊆
        (primaryPrimitiveSet M).filter
          (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ 2 ^ e₀ ∣ (detIm w₁ w₂).natAbs) := by
      intro w₂ hw₂
      rcases Finset.mem_filter.mp hw₂ with ⟨hw₂M, hdet, hgt⟩
      refine Finset.mem_filter.mpr ⟨hw₂M, hdet, ?_⟩
      have he_ge : e₀ ≤ (detIm w₁ w₂).natAbs.factorization 2 := by
        by_contra hlt; push Not at hlt
        have hle : (detIm w₁ w₂).natAbs.factorization 2 ≤ Nat.log 2 E_2 := by omega
        have hpow : 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ 2 ^ Nat.log 2 E_2 :=
          Nat.pow_le_pow_right (by norm_num) hle
        have hpow2 : 2 ^ Nat.log 2 E_2 ≤ E_2 := Nat.pow_log_le_self 2 (by omega)
        omega
      exact dvd_trans (pow_dvd_pow 2 he_ge) (Nat.ordProj_dvd _ 2)
    have hterm : ∀ w₂ ∈ (primaryPrimitiveSet M).filter
        (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ E_2 < 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
        (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) ≤
        (((detIm w₁ w₂).natAbs / 2 ^ e₀).divisors.card : ℝ) := fun w₂ hw₂ => by
      rcases Finset.mem_filter.mp hw₂ with ⟨_, hdet, hgt⟩
      set q := (detIm w₁ w₂).natAbs
      have hq_pos : 0 < q := Int.natAbs_pos.mpr hdet
      have he_ge : e₀ ≤ q.factorization 2 := by
        by_contra hlt; push Not at hlt
        have h1 : 2 ^ (q.factorization 2) ≤ 2 ^ Nat.log 2 E_2 :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ Nat.log 2 E_2 ≤ E_2 := Nat.pow_log_le_self 2 (by omega)
        omega
      have hdvd_full : 2 ^ (q.factorization 2) ∣ q := Nat.ordProj_dvd q 2
      have hdvd_e0 : 2 ^ e₀ ∣ q := dvd_trans (pow_dvd_pow 2 he_ge) hdvd_full
      have hq_div_pos : 0 < q / 2 ^ e₀ := Nat.div_pos (Nat.le_of_dvd hq_pos hdvd_e0) (by positivity)
      have hdiv_dvd : q / 2 ^ (q.factorization 2) ∣ q / 2 ^ e₀ := by
        refine ⟨2 ^ (q.factorization 2 - e₀), ?_⟩
        have hmul : 2 ^ e₀ * (q / 2 ^ e₀) = 2 ^ e₀ * (q / 2 ^ (q.factorization 2) * 2 ^ (q.factorization 2 - e₀)) := by
          rw [Nat.mul_div_cancel' hdvd_e0]
          calc q = 2 ^ (q.factorization 2) * (q / 2 ^ (q.factorization 2)) := (Nat.mul_div_cancel' hdvd_full).symm
            _ = (2 ^ e₀ * 2 ^ (q.factorization 2 - e₀)) * (q / 2 ^ (q.factorization 2)) := by
                rw [← pow_add, Nat.add_sub_of_le he_ge]
            _ = 2 ^ e₀ * (q / 2 ^ (q.factorization 2) * 2 ^ (q.factorization 2 - e₀)) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ e₀) hmul
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hdiv_dvd)
    have h1 := (Finset.sum_le_sum hterm).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _))
    have h2 := sum_w2_dvd_detIm_tau_quot_le hM (Nat.one_le_pow _ _ (by norm_num) : 1 ≤ 2 ^ e₀) hw₁
    have hdiv_le : 36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / ((2 ^ e₀ : ℕ) : ℝ) ≤
        72 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (E_2 : ℝ) := by
      have hE_pos : (0 : ℝ) < (E_2 : ℝ) := by exact_mod_cast (by omega : 0 < E_2)
      have h2_ge : (E_2 : ℝ) ≤ ((2 ^ e₀ : ℕ) : ℝ) := by exact_mod_cast h2e₀_gt.le
      have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ)) + 1 := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (M : ℝ))
        linarith
      calc 36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / ((2 ^ e₀ : ℕ) : ℝ)
          ≤ 36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (E_2 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hE_pos h2_ge
        _ ≤ 72 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (E_2 : ℝ) := by
            gcongr; norm_num
    exact h1.trans (h2.trans hdiv_le)
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcardW : ((primaryPrimitiveSet M).card : ℝ) ≤ 16 * (M : ℝ) := by
    exact_mod_cast card_primaryPrimitiveSet_le_sixteen_mul hM
  have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ)) + 1 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (M : ℝ))
    linarith
  calc ((primaryPrimitiveSet M).card : ℝ) *
        (72 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (E_2 : ℝ))
      ≤ (16 * (M : ℝ)) * (72 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (E_2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcardW (by positivity)
    _ = 1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (E_2 : ℝ) := by ring

/-- Helper: tail of `∑_{B < s ≤ N} 1 / s² ≤ 2 / B`. -/
lemma sum_inv_sq_Icc_succ_le {B N : ℕ} (hB : 1 ≤ B) :
    (∑ s ∈ Finset.Icc (B + 1) N, (1 : ℝ) / ((s : ℝ) ^ 2)) ≤ 2 / (B : ℝ) := by
  have htele : ∀ s ∈ Finset.Icc (B + 1) N,
      (1 : ℝ) / ((s : ℝ) ^ 2) ≤ 1 / ((s - 1 : ℕ) : ℝ) - 1 / (s : ℝ) := by
    intro s hs
    have hs2 : 2 ≤ s := by have := (Finset.mem_Icc.mp hs).1; omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hsm_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - 1)
    have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      have : (s - 1) + 1 = s := by omega
      have hR : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by exact_mod_cast this
      linarith
    rw [hcast, div_sub_div _ _ (by linarith) hs_pos.ne']
    rw [div_le_div_iff₀ (by positivity) (mul_pos (by linarith) hs_pos)]
    nlinarith
  refine (Finset.sum_le_sum htele).trans ?_
  by_cases hlt : N < B + 1
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hBN : B + 1 ≤ N := by omega
    clear htele hlt
    have hsum_eq : (∑ s ∈ Finset.Icc (B + 1) N, (1 / ((s - 1 : ℕ) : ℝ) - 1 / (s : ℝ))) =
        1 / (B : ℝ) - 1 / (N : ℝ) := by
      induction N, hBN using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        simp only [Nat.add_sub_cancel]
        ring
    rw [hsum_eq]
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hN_nn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have h12 : 1 / (B : ℝ) ≤ 2 / (B : ℝ) := div_le_div_of_nonneg_right (by norm_num) hB_pos.le
    linarith

/-- **Peel 3 (Large square divisor `s > B_sq`, `s² ∣ q_odd`)**:
`∑_{w₁, w₂, ∃ s > B_sq, s² ∣ q_odd} τ(q_odd) ≤ 2304 * M² * (log(2M) + 1)^10 / B_sq`. -/
theorem sum_pairs_sq_dvd_qOdd_tau_le {M B_sq : ℕ} (hM : 1 ≤ M) (hB : 1 ≤ B_sq) :
    (∑ w₁ ∈ primaryPrimitiveSet M,
      ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ =>
        detIm w₁ w₂ ≠ 0 ∧
        ∃ s, B_sq < s ∧ s ^ 2 ∣ ((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2))),
        (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ)) ≤
      2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 10 / (B_sq : ℝ) := by
  set L := Nat.sqrt (2 * M)
  have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ)) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    exact Real.log_nonneg (by linarith)
  have hsum_s : (∑ s ∈ Finset.Icc (B_sq + 1) (2 * M),
      (((Nat.divisors s).card : ℝ) ^ 2) / ((s : ℝ) ^ 2)) ≤
      2 * (Real.log (2 * (M : ℝ)) + 1) ^ 8 / (B_sq : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (B_sq + 1) (2 * M))
      (fun s => (((Nat.divisors s).card : ℝ) ^ 2) / Real.sqrt (s : ℝ))
      (fun s => (1 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ)))
    have hlhs : (∑ s ∈ Finset.Icc (B_sq + 1) (2 * M),
        ((((Nat.divisors s).card : ℝ) ^ 2) / Real.sqrt (s : ℝ)) *
          ((1 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ)))) =
        ∑ s ∈ Finset.Icc (B_sq + 1) (2 * M),
          (((Nat.divisors s).card : ℝ) ^ 2) / ((s : ℝ) ^ 2) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs_pos : (0 : ℝ) < (s : ℝ) := by
        have := (Finset.mem_Icc.mp hs).1; exact_mod_cast (by omega : 0 < s)
      have hsq : Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) = (s : ℝ) := Real.mul_self_sqrt hs_pos.le
      field_simp [hs_pos.ne', (Real.sqrt_pos.mpr hs_pos).ne']
      nlinarith [hsq]
    rw [hlhs] at hcs
    have hF1 : (∑ s ∈ Finset.Icc (B_sq + 1) (2 * M),
        ((((Nat.divisors s).card : ℝ) ^ 2) / Real.sqrt (s : ℝ)) ^ 2) ≤
        (Real.log (2 * (M : ℝ)) + 1) ^ 16 := by
      have heq : (∑ s ∈ Finset.Icc (B_sq + 1) (2 * M),
          ((((Nat.divisors s).card : ℝ) ^ 2) / Real.sqrt (s : ℝ)) ^ 2) =
          ∑ s ∈ Finset.Icc (B_sq + 1) (2 * M), (((Nat.divisors s).card : ℝ) ^ 4) / (s : ℝ) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs_pos : (0 : ℝ) < (s : ℝ) := by
          have := (Finset.mem_Icc.mp hs).1; exact_mod_cast (by omega : 0 < s)
        rw [div_pow, Real.sq_sqrt hs_pos.le, ← pow_mul]
      rw [heq]
      have hsub : Finset.Icc (B_sq + 1) (2 * M) ⊆ Finset.Icc 1 (2 * M) :=
        Finset.Icc_subset_Icc (by omega) le_rfl
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun s : ℕ => (((Nat.divisors s).card : ℝ) ^ 4) / (s : ℝ))
        (fun _ _ _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) (Nat.cast_nonneg _))
      have h2 := sum_divisors_pow_div_le 4 (2 * M) (by omega)
      have h24 : (2 : ℕ) ^ 4 = 16 := by norm_num
      rw [h24] at h2
      have h2M : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
      rw [h2M] at h2
      exact h1.trans h2
    have hF2 : (∑ s ∈ Finset.Icc (B_sq + 1) (2 * M),
        ((1 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ))) ^ 2) ≤
        2 / ((B_sq : ℝ) ^ 2) := by
      have hterm : ∀ s ∈ Finset.Icc (B_sq + 1) (2 * M),
          ((1 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ))) ^ 2 ≤
            (1 / (B_sq : ℝ)) * ((1 : ℝ) / ((s : ℝ) ^ 2)) := by
        intro s hs
        have hs_gt : B_sq < s := by have := (Finset.mem_Icc.mp hs).1; omega
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hB_pos : (0 : ℝ) < (B_sq : ℝ) := by exact_mod_cast (by omega : 0 < B_sq)
        have hBs : (B_sq : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_gt.le
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hs_pos.le, one_div_mul_one_div]
        exact one_div_le_one_div_of_le (by positivity)
          ((mul_le_mul_of_nonneg_right hBs (by positivity)).trans_eq (by ring))
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      calc (1 / (B_sq : ℝ)) * ∑ s ∈ Finset.Icc (B_sq + 1) (2 * M), (1 : ℝ) / ((s : ℝ) ^ 2)
          ≤ (1 / (B_sq : ℝ)) * (2 / (B_sq : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_succ_le hB) (by positivity)
        _ = 2 / ((B_sq : ℝ) ^ 2) := by ring
    have hsq_le : (∑ s ∈ Finset.Icc (B_sq + 1) (2 * M),
        (((Nat.divisors s).card : ℝ) ^ 2) / ((s : ℝ) ^ 2)) ^ 2 ≤
        (2 * (Real.log (2 * (M : ℝ)) + 1) ^ 8 / (B_sq : ℝ)) ^ 2 := by
      refine hcs.trans ?_
      have hF2_nn : 0 ≤ ∑ s ∈ Finset.Icc (B_sq + 1) (2 * M),
          ((1 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ))) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      calc (∑ s ∈ Finset.Icc (B_sq + 1) (2 * M),
              ((((Nat.divisors s).card : ℝ) ^ 2) / Real.sqrt (s : ℝ)) ^ 2) *
            (∑ s ∈ Finset.Icc (B_sq + 1) (2 * M),
              ((1 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ))) ^ 2)
          ≤ (Real.log (2 * (M : ℝ)) + 1) ^ 16 * (2 / ((B_sq : ℝ) ^ 2)) :=
            mul_le_mul hF1 hF2 hF2_nn (by positivity)
        _ ≤ (Real.log (2 * (M : ℝ)) + 1) ^ 16 * (4 / ((B_sq : ℝ) ^ 2)) := by
            have : (0 : ℝ) ≤ (Real.log (2 * (M : ℝ)) + 1) ^ 16 / ((B_sq : ℝ) ^ 2) := by positivity
            have h1 : (Real.log (2 * (M : ℝ)) + 1) ^ 16 * (2 / ((B_sq : ℝ) ^ 2)) =
                2 * ((Real.log (2 * (M : ℝ)) + 1) ^ 16 / ((B_sq : ℝ) ^ 2)) := by ring
            have h2 : (Real.log (2 * (M : ℝ)) + 1) ^ 16 * (4 / ((B_sq : ℝ) ^ 2)) =
                4 * ((Real.log (2 * (M : ℝ)) + 1) ^ 16 / ((B_sq : ℝ) ^ 2)) := by ring
            linarith
        _ = (2 * (Real.log (2 * (M : ℝ)) + 1) ^ 8 / (B_sq : ℝ)) ^ 2 := by ring
    nlinarith [Finset.sum_nonneg (s := Finset.Icc (B_sq + 1) (2 * M))
      (f := fun s => (((Nat.divisors s).card : ℝ) ^ 2) / ((s : ℝ) ^ 2)) (fun _ _ => by positivity),
      show (0 : ℝ) ≤ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 8 / (B_sq : ℝ) by positivity]
  have hinner : ∀ w₁ ∈ primaryPrimitiveSet M,
      (∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ =>
        detIm w₁ w₂ ≠ 0 ∧
        ∃ s, B_sq < s ∧ s ^ 2 ∣ ((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2))),
        (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ)) ≤
      144 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 10 / (B_sq : ℝ) := by
    intro w₁ hw₁
    have hpt : ∀ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ =>
        detIm w₁ w₂ ≠ 0 ∧
        ∃ s, B_sq < s ∧ s ^ 2 ∣ ((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2))),
        (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) ≤
        ∑ s ∈ Finset.Icc (B_sq + 1) (2 * M),
          if s ^ 2 ∣ (detIm w₁ w₂).natAbs then
            (((Nat.divisors s).card : ℝ) ^ 2) * (((detIm w₁ w₂).natAbs / s ^ 2).divisors.card : ℝ)
          else 0 := by
      intro w₂ hw₂
      rcases Finset.mem_filter.mp hw₂ with ⟨hw₂M, hdet, s, hs_gt, hs_dvd⟩
      set q := (detIm w₁ w₂).natAbs
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
      have hq2 : q ≤ 2 * M := detIm_natAbs_le_two_mul hw₁ hw₂M
      have hs_dvd_q : s ^ 2 ∣ q := dvd_trans hs_dvd (Nat.div_dvd_of_dvd (Nat.ordProj_dvd q 2))
      have hs_le : s ≤ 2 * M := by
        have h1 : s ^ 2 ≤ q := Nat.le_of_dvd (by omega) hs_dvd_q
        nlinarith
      have hmem : s ∈ Finset.Icc (B_sq + 1) (2 * M) := Finset.mem_Icc.mpr ⟨by omega, hs_le⟩
      have hsingle := Finset.single_le_sum (f := fun s =>
        if s ^ 2 ∣ q then (((Nat.divisors s).card : ℝ) ^ 2) * ((q / s ^ 2).divisors.card : ℝ) else 0)
        (fun _ _ => by split_ifs; exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 2) (Nat.cast_nonneg _); exact le_refl 0) hmem
      rw [ite_eq_left hs_dvd_q] at hsingle
      refine le_trans ?_ hsingle
      have h1 : ((q / 2 ^ (q.factorization 2)).divisors.card : ℝ) ≤ (q.divisors.card : ℝ) := by
        exact_mod_cast card_divisors_oddPart_le q hq1
      have h2 : q.divisors.card ≤ (s ^ 2).divisors.card * (q / s ^ 2).divisors.card := by
        conv_lhs => rw [← Nat.mul_div_cancel' hs_dvd_q]
        exact card_divisors_mul_le (s ^ 2) (q / s ^ 2)
      have h3 : (s ^ 2).divisors.card ≤ s.divisors.card * s.divisors.card := by
        rw [sq]; exact card_divisors_mul_le s s
      have h4 : (q.divisors.card : ℝ) ≤
          (((Nat.divisors s).card : ℝ) ^ 2) * ((q / s ^ 2).divisors.card : ℝ) := by
        have hnat : q.divisors.card ≤ s.divisors.card * s.divisors.card * (q / s ^ 2).divisors.card :=
          h2.trans (Nat.mul_le_mul_right _ h3)
        have hR : (q.divisors.card : ℝ) ≤
            (s.divisors.card : ℝ) * (s.divisors.card : ℝ) * ((q / s ^ 2).divisors.card : ℝ) := by
          exact_mod_cast hnat
        linarith [sq (s.divisors.card : ℝ)]
      exact h1.trans h4
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_comm]
    have hper_s : ∀ s ∈ Finset.Icc (B_sq + 1) (2 * M),
        (∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ =>
          detIm w₁ w₂ ≠ 0 ∧
          ∃ s', B_sq < s' ∧ s' ^ 2 ∣ ((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2))),
          if s ^ 2 ∣ (detIm w₁ w₂).natAbs then
            (((Nat.divisors s).card : ℝ) ^ 2) * (((detIm w₁ w₂).natAbs / s ^ 2).divisors.card : ℝ)
          else 0) ≤
        36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 *
          ((((Nat.divisors s).card : ℝ) ^ 2) / ((s : ℝ) ^ 2)) := by
      intro s hs
      have hs1 : 1 ≤ s := by have := (Finset.mem_Icc.mp hs).1; omega
      rw [← Finset.sum_filter]
      have hsub : ((primaryPrimitiveSet M).filter (fun w₂ =>
          detIm w₁ w₂ ≠ 0 ∧
          ∃ s', B_sq < s' ∧ s' ^ 2 ∣ ((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)))).filter
          (fun w₂ => s ^ 2 ∣ (detIm w₁ w₂).natAbs) ⊆
          (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ s ^ 2 ∣ (detIm w₁ w₂).natAbs) := by
        intro w₂ hw₂
        rcases Finset.mem_filter.mp hw₂ with ⟨hw₂f, hd⟩
        rcases Finset.mem_filter.mp hw₂f with ⟨hw₂M, hdet, _⟩
        exact Finset.mem_filter.mpr ⟨hw₂M, hdet, hd⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 2) (Nat.cast_nonneg _))).trans ?_
      rw [← Finset.mul_sum]
      have hq := sum_w2_dvd_detIm_tau_quot_le hM (s := s ^ 2) (by nlinarith) hw₁
      have hcast : ((s ^ 2 : ℕ) : ℝ) = (s : ℝ) ^ 2 := by push_cast; ring
      rw [hcast] at hq
      calc (((Nat.divisors s).card : ℝ) ^ 2) *
            ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ s ^ 2 ∣ (detIm w₁ w₂).natAbs),
              (((detIm w₁ w₂).natAbs / s ^ 2).divisors.card : ℝ)
          ≤ (((Nat.divisors s).card : ℝ) ^ 2) *
              (36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / ((s : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hq (pow_nonneg (Nat.cast_nonneg _) 2)
        _ = 36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 *
              ((((Nat.divisors s).card : ℝ) ^ 2) / ((s : ℝ) ^ 2)) := by ring
    refine (Finset.sum_le_sum hper_s).trans ?_
    rw [← Finset.mul_sum]
    calc 36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 *
          ∑ s ∈ Finset.Icc (B_sq + 1) (2 * M), (((Nat.divisors s).card : ℝ) ^ 2) / ((s : ℝ) ^ 2)
        ≤ 36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 *
          (2 * (Real.log (2 * (M : ℝ)) + 1) ^ 8 / (B_sq : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_s (by positivity)
      _ ≤ 144 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 10 / (B_sq : ℝ) := by
          have : (0 : ℝ) ≤ (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 10 / (B_sq : ℝ) := by positivity
          have h1 : 36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 *
              (2 * (Real.log (2 * (M : ℝ)) + 1) ^ 8 / (B_sq : ℝ)) =
              72 * ((M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 10 / (B_sq : ℝ)) := by ring
          have h2 : 144 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 10 / (B_sq : ℝ) =
              144 * ((M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 10 / (B_sq : ℝ)) := by ring
          linarith
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcardW : ((primaryPrimitiveSet M).card : ℝ) ≤ 16 * (M : ℝ) := by
    exact_mod_cast card_primaryPrimitiveSet_le_sixteen_mul hM
  calc ((primaryPrimitiveSet M).card : ℝ) *
        (144 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 10 / (B_sq : ℝ))
      ≤ (16 * (M : ℝ)) * (144 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 10 / (B_sq : ℝ)) :=
        mul_le_mul_of_nonneg_right hcardW (by positivity)
    _ = 2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 10 / (B_sq : ℝ) := by ring

/-- Count of `w ∈ primaryPrimitiveSet M` with `d_b ∣ w.re.natAbs`: at most `16 * M / d_b`. -/
lemma card_primaryPrimitiveSet_re_dvd_le {M d_b : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d_b) :
    ((primaryPrimitiveSet M).filter (fun w => d_b ∣ w.re.natAbs)).card ≤ 16 * M / d_b := by
  set L := Nat.sqrt (2 * M)
  have hL_sq : L * L ≤ 2 * M := Nat.sqrt_le (2 * M)
  have hsub : ((primaryPrimitiveSet M).filter (fun w => d_b ∣ w.re.natAbs)).image
      (fun w => (w.re, w.im)) ⊆
      (((Finset.Icc 1 (L / d_b)).image (fun k => ((d_b * k : ℕ) : ℤ))) ∪
       ((Finset.Icc 1 (L / d_b)).image (fun k => -((d_b * k : ℕ) : ℤ)))) ×ˢ
        Finset.Icc (-(L : ℤ)) (L : ℤ) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨hwM, hdvd⟩
    obtain ⟨hre1, hre2, him1, him2⟩ := primaryPrimitiveSet_coords_le hwM
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_Icc.mpr ⟨him1, him2⟩⟩
    have hre_ne : w.re ≠ 0 := by
      rcases (mem_primaryPrimitiveSet_iff.mp hwM).2.2.1 with ⟨h, _, _⟩; omega
    have hre_abs_pos : 1 ≤ w.re.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hre_ne)
    have hre_abs_le : w.re.natAbs ≤ L := by
      have : (w.re.natAbs : ℤ) ≤ (L : ℤ) := by
        rw [Int.natCast_natAbs, abs_le]; exact ⟨hre1, hre2⟩
      exact_mod_cast this
    rcases hdvd with ⟨k, hk⟩
    have hk1 : 1 ≤ k := by
      by_contra h0; push Not at h0
      have : k = 0 := by omega
      rw [this, mul_zero] at hk; omega
    have hk_le : k ≤ L / d_b := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      rw [mul_comm, ← hk]; exact hre_abs_le
    rw [Finset.mem_union]
    rcases Int.natAbs_eq w.re with hpos | hneg
    · left; refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk_le⟩, ?_⟩
      rw [← hk, ← hpos]
    · right; refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk_le⟩, ?_⟩
      rw [← hk]; omega
  have hinj : Set.InjOn (fun w : GaussianInt => (w.re, w.im))
      ((primaryPrimitiveSet M).filter (fun w => d_b ∣ w.re.natAbs)) := by
    intro a _ b _ h; cases a; cases b; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  rw [← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product]
  have h1 : (((Finset.Icc 1 (L / d_b)).image (fun k => ((d_b * k : ℕ) : ℤ))) ∪
      ((Finset.Icc 1 (L / d_b)).image (fun k => -((d_b * k : ℕ) : ℤ)))).card ≤ 2 * (L / d_b) := by
    refine (Finset.card_union_le _ _).trans ?_
    have ha := Finset.card_image_le (s := Finset.Icc 1 (L / d_b)) (f := fun k => ((d_b * k : ℕ) : ℤ))
    have hb := Finset.card_image_le (s := Finset.Icc 1 (L / d_b)) (f := fun k => -((d_b * k : ℕ) : ℤ))
    rw [Nat.card_Icc] at ha hb; omega
  have h2 : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by
    rw [Int.card_Icc]; omega
  rw [h2]
  have hL_ge1 : 1 ≤ L := Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ 2 * M)
  have hprod : 2 * (L / d_b) * (2 * L + 1) ≤ 16 * M / d_b := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hmul : (L / d_b) * d_b ≤ L := Nat.div_mul_le_self L d_b
    calc 2 * (L / d_b) * (2 * L + 1) * d_b
        = 2 * ((L / d_b) * d_b) * (2 * L + 1) := by ring
      _ ≤ 2 * L * (2 * L + 1) := by gcongr
      _ ≤ 8 * (L * L) := by nlinarith
      _ ≤ 8 * (2 * M) := by omega
      _ = 16 * M := by ring
  exact (Nat.mul_le_mul_right _ h1).trans hprod

/-- **Peel 4 (Large shared real-part divisor `d_b > B_re`, `d_b ∣ w₁.re` and `d_b ∣ w₂.re`)**:
`∑_{w₁, w₂, ∃ d_b > B_re, d_b ∣ w₁.re ∧ d_b ∣ w₂.re} τ(q_odd) ≤ 2304 * M² * (log(2M) + 1)^4 / B_re`. -/
theorem sum_pairs_re_dvd_tau_le {M B_re : ℕ} (hM : 1 ≤ M) (hB : 1 ≤ B_re) :
    (∑ w₁ ∈ primaryPrimitiveSet M,
      ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ =>
        detIm w₁ w₂ ≠ 0 ∧ ∃ d_b, B_re < d_b ∧ d_b ∣ w₁.re.natAbs ∧ d_b ∣ w₂.re.natAbs),
        (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ)) ≤
      2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (B_re : ℝ) := by
  have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ)) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    exact Real.log_nonneg (by linarith)
  have hsum_d : (∑ d ∈ Finset.Icc (B_re + 1) (2 * M),
      ((Nat.divisors d).card : ℝ) / ((d : ℝ) ^ 2)) ≤
      2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (B_re : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (B_re + 1) (2 * M))
      (fun d => ((Nat.divisors d).card : ℝ) / Real.sqrt (d : ℝ))
      (fun d => (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)))
    have hlhs : (∑ d ∈ Finset.Icc (B_re + 1) (2 * M),
        (((Nat.divisors d).card : ℝ) / Real.sqrt (d : ℝ)) *
          ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)))) =
        ∑ d ∈ Finset.Icc (B_re + 1) (2 * M), ((Nat.divisors d).card : ℝ) / ((d : ℝ) ^ 2) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        have := (Finset.mem_Icc.mp hd).1; exact_mod_cast (by omega : 0 < d)
      have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
      field_simp [hd_pos.ne', (Real.sqrt_pos.mpr hd_pos).ne']
      nlinarith [hsq]
    rw [hlhs] at hcs
    have hF1 : (∑ d ∈ Finset.Icc (B_re + 1) (2 * M),
        (((Nat.divisors d).card : ℝ) / Real.sqrt (d : ℝ)) ^ 2) ≤
        (Real.log (2 * (M : ℝ)) + 1) ^ 4 := by
      have heq : (∑ d ∈ Finset.Icc (B_re + 1) (2 * M),
          (((Nat.divisors d).card : ℝ) / Real.sqrt (d : ℝ)) ^ 2) =
          ∑ d ∈ Finset.Icc (B_re + 1) (2 * M), (((Nat.divisors d).card : ℝ) ^ 2) / (d : ℝ) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_pos : (0 : ℝ) < (d : ℝ) := by
          have := (Finset.mem_Icc.mp hd).1; exact_mod_cast (by omega : 0 < d)
        rw [div_pow, Real.sq_sqrt hd_pos.le]
      rw [heq]
      have hsub : Finset.Icc (B_re + 1) (2 * M) ⊆ Finset.Icc 1 (2 * M) :=
        Finset.Icc_subset_Icc (by omega) le_rfl
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun d : ℕ => (((Nat.divisors d).card : ℝ) ^ 2) / (d : ℝ))
        (fun _ _ _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) 2) (Nat.cast_nonneg _))
      have h2 := sum_divisors_pow_div_le 2 (2 * M) (by omega)
      have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
      rw [h22] at h2
      have h2M : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
      rw [h2M] at h2
      exact h1.trans h2
    have hF2 : (∑ d ∈ Finset.Icc (B_re + 1) (2 * M),
        ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) ^ 2) ≤ 2 / ((B_re : ℝ) ^ 2) := by
      have hterm : ∀ d ∈ Finset.Icc (B_re + 1) (2 * M),
          ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) ^ 2 ≤
            (1 / (B_re : ℝ)) * ((1 : ℝ) / ((d : ℝ) ^ 2)) := by
        intro d hd
        have hd_gt : B_re < d := by have := (Finset.mem_Icc.mp hd).1; omega
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hB_pos : (0 : ℝ) < (B_re : ℝ) := by exact_mod_cast (by omega : 0 < B_re)
        have hBd : (B_re : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_gt.le
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hd_pos.le, one_div_mul_one_div]
        exact one_div_le_one_div_of_le (by positivity)
          ((mul_le_mul_of_nonneg_right hBd (by positivity)).trans_eq (by ring))
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      calc (1 / (B_re : ℝ)) * ∑ d ∈ Finset.Icc (B_re + 1) (2 * M), (1 : ℝ) / ((d : ℝ) ^ 2)
          ≤ (1 / (B_re : ℝ)) * (2 / (B_re : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_succ_le hB) (by positivity)
        _ = 2 / ((B_re : ℝ) ^ 2) := by ring
    have hsq_le : (∑ d ∈ Finset.Icc (B_re + 1) (2 * M),
        ((Nat.divisors d).card : ℝ) / ((d : ℝ) ^ 2)) ^ 2 ≤
        (2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (B_re : ℝ)) ^ 2 := by
      refine hcs.trans ?_
      have hF2_nn : 0 ≤ ∑ d ∈ Finset.Icc (B_re + 1) (2 * M),
          ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      calc (∑ d ∈ Finset.Icc (B_re + 1) (2 * M),
              (((Nat.divisors d).card : ℝ) / Real.sqrt (d : ℝ)) ^ 2) *
            (∑ d ∈ Finset.Icc (B_re + 1) (2 * M),
              ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) ^ 2)
          ≤ (Real.log (2 * (M : ℝ)) + 1) ^ 4 * (2 / ((B_re : ℝ) ^ 2)) :=
            mul_le_mul hF1 hF2 hF2_nn (by positivity)
        _ ≤ (Real.log (2 * (M : ℝ)) + 1) ^ 4 * (4 / ((B_re : ℝ) ^ 2)) := by
            have : (0 : ℝ) ≤ (Real.log (2 * (M : ℝ)) + 1) ^ 4 / ((B_re : ℝ) ^ 2) := by positivity
            have h1 : (Real.log (2 * (M : ℝ)) + 1) ^ 4 * (2 / ((B_re : ℝ) ^ 2)) =
                2 * ((Real.log (2 * (M : ℝ)) + 1) ^ 4 / ((B_re : ℝ) ^ 2)) := by ring
            have h2 : (Real.log (2 * (M : ℝ)) + 1) ^ 4 * (4 / ((B_re : ℝ) ^ 2)) =
                4 * ((Real.log (2 * (M : ℝ)) + 1) ^ 4 / ((B_re : ℝ) ^ 2)) := by ring
            linarith
        _ = (2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (B_re : ℝ)) ^ 2 := by ring
    nlinarith [Finset.sum_nonneg (s := Finset.Icc (B_re + 1) (2 * M))
      (f := fun d => ((Nat.divisors d).card : ℝ) / ((d : ℝ) ^ 2)) (fun _ _ => by positivity),
      show (0 : ℝ) ≤ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (B_re : ℝ) by positivity]
  have hpt : ∀ w₁ ∈ primaryPrimitiveSet M,
      (∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ =>
        detIm w₁ w₂ ≠ 0 ∧ ∃ d_b, B_re < d_b ∧ d_b ∣ w₁.re.natAbs ∧ d_b ∣ w₂.re.natAbs),
        (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ)) ≤
      ∑ d ∈ Finset.Icc (B_re + 1) (2 * M),
        if d ∣ w₁.re.natAbs then
          ((Nat.divisors d).card : ℝ) *
            ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ d ∣ (detIm w₁ w₂).natAbs),
              (((detIm w₁ w₂).natAbs / d).divisors.card : ℝ)
        else 0 := by
    intro w₁ hw₁
    have hterm : ∀ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ =>
        detIm w₁ w₂ ≠ 0 ∧ ∃ d_b, B_re < d_b ∧ d_b ∣ w₁.re.natAbs ∧ d_b ∣ w₂.re.natAbs),
        (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) ≤
        ∑ d ∈ Finset.Icc (B_re + 1) (2 * M),
          if d ∣ w₁.re.natAbs ∧ d ∣ (detIm w₁ w₂).natAbs then
            ((Nat.divisors d).card : ℝ) * (((detIm w₁ w₂).natAbs / d).divisors.card : ℝ)
          else 0 := by
      intro w₂ hw₂
      rcases Finset.mem_filter.mp hw₂ with ⟨hw₂M, hdet, d, hd_gt, hd1, hd2⟩
      set q := (detIm w₁ w₂).natAbs
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
      have hq2 : q ≤ 2 * M := detIm_natAbs_le_two_mul hw₁ hw₂M
      have hd_dvd_det : d ∣ q := by
        have h1 : (d : ℤ) ∣ w₁.re := Int.natCast_dvd.mpr hd1
        have h2 : (d : ℤ) ∣ w₂.re := Int.natCast_dvd.mpr hd2
        have h3 : (d : ℤ) ∣ detIm w₁ w₂ := by
          unfold detIm
          exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_left h1 _)
        exact Int.natCast_dvd.mp h3
      have hd_le : d ≤ 2 * M := (Nat.le_of_dvd (by omega) hd_dvd_det).trans hq2
      have hmem : d ∈ Finset.Icc (B_re + 1) (2 * M) := Finset.mem_Icc.mpr ⟨by omega, hd_le⟩
      have hsingle := Finset.single_le_sum (f := fun d =>
        if d ∣ w₁.re.natAbs ∧ d ∣ q then ((Nat.divisors d).card : ℝ) * ((q / d).divisors.card : ℝ) else 0)
        (fun _ _ => by split_ifs; exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _); exact le_refl 0) hmem
      rw [ite_eq_left ⟨hd1, hd_dvd_det⟩] at hsingle
      refine le_trans ?_ hsingle
      have h1 : ((q / 2 ^ (q.factorization 2)).divisors.card : ℝ) ≤ (q.divisors.card : ℝ) := by
        exact_mod_cast card_divisors_oddPart_le q hq1
      have h2 : q.divisors.card ≤ d.divisors.card * (q / d).divisors.card := by
        conv_lhs => rw [← Nat.mul_div_cancel' hd_dvd_det]
        exact card_divisors_mul_le d (q / d)
      exact h1.trans (by exact_mod_cast h2)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun d _ => ?_
    by_cases hd1 : d ∣ w₁.re.natAbs
    · rw [ite_eq_left hd1]
      have heq : (∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ =>
            detIm w₁ w₂ ≠ 0 ∧ ∃ d_b, B_re < d_b ∧ d_b ∣ w₁.re.natAbs ∧ d_b ∣ w₂.re.natAbs),
          if d ∣ w₁.re.natAbs ∧ d ∣ (detIm w₁ w₂).natAbs then
            ((Nat.divisors d).card : ℝ) * (((detIm w₁ w₂).natAbs / d).divisors.card : ℝ)
          else 0) =
        ((Nat.divisors d).card : ℝ) *
          ∑ w₂ ∈ ((primaryPrimitiveSet M).filter (fun w₂ =>
            detIm w₁ w₂ ≠ 0 ∧ ∃ d_b, B_re < d_b ∧ d_b ∣ w₁.re.natAbs ∧ d_b ∣ w₂.re.natAbs)).filter
            (fun w₂ => d ∣ (detIm w₁ w₂).natAbs),
            (((detIm w₁ w₂).natAbs / d).divisors.card : ℝ) := by
        conv_rhs => rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        by_cases h2 : d ∣ (detIm w₁ w₂).natAbs <;> simp [hd1, h2]
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
      intro w₂ hw₂
      rcases Finset.mem_filter.mp hw₂ with ⟨hw₂f, hdd⟩
      rcases Finset.mem_filter.mp hw₂f with ⟨hw₂M, hdet, _⟩
      exact Finset.mem_filter.mpr ⟨hw₂M, hdet, hdd⟩
    · rw [ite_eq_right hd1]
      have h0 : ∀ w₂, (if d ∣ w₁.re.natAbs ∧ d ∣ (detIm w₁ w₂).natAbs then
          ((Nat.divisors d).card : ℝ) * (((detIm w₁ w₂).natAbs / d).divisors.card : ℝ) else 0) = 0 :=
        fun _ => ite_eq_right (fun h => hd1 h.1)
      simp [h0]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  have hper_d : ∀ d ∈ Finset.Icc (B_re + 1) (2 * M),
      (∑ w₁ ∈ primaryPrimitiveSet M,
        if d ∣ w₁.re.natAbs then
          ((Nat.divisors d).card : ℝ) *
            ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ d ∣ (detIm w₁ w₂).natAbs),
              (((detIm w₁ w₂).natAbs / d).divisors.card : ℝ)
        else 0) ≤
      576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 *
        (((Nat.divisors d).card : ℝ) / ((d : ℝ) ^ 2)) := by
    intro d hd
    have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    rw [← Finset.sum_filter]
    have h1 : ∀ w₁ ∈ (primaryPrimitiveSet M).filter (fun w => d ∣ w.re.natAbs),
        ((Nat.divisors d).card : ℝ) *
          ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ d ∣ (detIm w₁ w₂).natAbs),
            (((detIm w₁ w₂).natAbs / d).divisors.card : ℝ) ≤
        ((Nat.divisors d).card : ℝ) *
          (36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (d : ℝ)) := fun w₁ hw₁ =>
      mul_le_mul_of_nonneg_left
        (sum_w2_dvd_detIm_tau_quot_le hM hd1 (Finset.mem_filter.mp hw₁).1) (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (((primaryPrimitiveSet M).filter (fun w => d ∣ w.re.natAbs)).card : ℝ) ≤
        16 * (M : ℝ) / (d : ℝ) := by
      have hc := card_primaryPrimitiveSet_re_dvd_le hM hd1
      have hle : ((16 * M / d : ℕ) : ℝ) ≤ 16 * (M : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]; exact_mod_cast Nat.div_mul_le_self (16 * M) d
      exact le_trans (by exact_mod_cast hc) hle
    have hfac_nn : 0 ≤ ((Nat.divisors d).card : ℝ) *
        (36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (d : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) (by positivity)
    calc (((primaryPrimitiveSet M).filter (fun w => d ∣ w.re.natAbs)).card : ℝ) *
          (((Nat.divisors d).card : ℝ) * (36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (d : ℝ)))
        ≤ (16 * (M : ℝ) / (d : ℝ)) *
          (((Nat.divisors d).card : ℝ) * (36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (d : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard hfac_nn
      _ = 576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 *
          (((Nat.divisors d).card : ℝ) / ((d : ℝ) ^ 2)) := by ring
  refine (Finset.sum_le_sum hper_d).trans ?_
  rw [← Finset.mul_sum]
  calc 576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 *
        ∑ d ∈ Finset.Icc (B_re + 1) (2 * M), ((Nat.divisors d).card : ℝ) / ((d : ℝ) ^ 2)
      ≤ 576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 *
        (2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (B_re : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_d (by positivity)
    _ ≤ 2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (B_re : ℝ) := by
        have : (0 : ℝ) ≤ (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (B_re : ℝ) := by positivity
        have h1 : 576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 *
            (2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (B_re : ℝ)) =
            1152 * ((M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (B_re : ℝ)) := by ring
        have h2 : 2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (B_re : ℝ) =
            2304 * ((M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (B_re : ℝ)) := by ring
        linarith

/-- Prime-power projective line key for ANY modulus `m ≥ 1` (not necessarily squarefree)
on primitive Gaussian integers: at each prime `p ∣ m` with `q_p = p ^ (m.factorization p)`,
encodes `(false, im * re⁻¹ mod q_p)` when `p ∤ re`, and `(true, re * im⁻¹ mod q_p)` when `p ∣ re`. -/
noncomputable def projLineKeyAny (m : ℕ) (w : GaussianInt) :
    (p : {p : ℕ // p ∈ m.primeFactors}) → Bool × ℕ :=
  fun p =>
    let q_p := p.1 ^ (m.factorization p.1)
    if (p.1 : ℤ) ∣ w.re then
      (true, (((w.re : ZMod q_p) * (w.im : ZMod q_p)⁻¹).val))
    else
      (false, (((w.im : ZMod q_p) * (w.re : ZMod q_p)⁻¹).val))

/-- Exact zero-loss projective-line equivalence for ANY modulus `m ≥ 1` on primitive Gaussian
integers: `(m : ℤ) ∣ detIm w₁ w₂ ↔ projLineKeyAny m w₁ = projLineKeyAny m w₂`. -/
theorem dvd_detIm_iff_projLineKeyAny_eq {m : ℕ} (hm : 1 ≤ m)
    {w₁ w₂ : GaussianInt} (hprim₁ : IsPrimitive w₁) (hprim₂ : IsPrimitive w₂) :
    (m : ℤ) ∣ detIm w₁ w₂ ↔ projLineKeyAny m w₁ = projLineKeyAny m w₂ := by
  have hm_ne : m ≠ 0 := by omega
  have hprod : m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
    have h := Nat.prod_factorization_pow_eq_self hm_ne
    simpa [Finsupp.prod, Nat.support_factorization] using h.symm
  have hpair : Set.Pairwise (m.primeFactors : Set ℕ)
      (fun p₁ p₂ => Nat.Coprime (p₁ ^ (m.factorization p₁)) (p₂ ^ (m.factorization p₂))) := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hprime1 : Nat.Prime p₁ := Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hp₁)
    have hprime2 : Nat.Prime p₂ := Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hp₂)
    exact ((Nat.coprime_primes hprime1 hprime2).mpr hne).pow _ _
  have hdvd_iff_pp : (m : ℤ) ∣ detIm w₁ w₂ ↔
      ∀ p ∈ m.primeFactors, ((p ^ (m.factorization p) : ℕ) : ℤ) ∣ detIm w₁ w₂ := by
    constructor
    · intro h p hp
      exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd m p)) h
    · intro hall
      have hprodZ : (m : ℤ) = ∏ p ∈ m.primeFactors, ((p ^ (m.factorization p) : ℕ) : ℤ) := by
        conv_lhs => rw [hprod]
        push_cast; rfl
      rw [hprodZ]
      have hpair' : Set.Pairwise (m.primeFactors : Set ℕ)
          (Function.onFun IsCoprime fun p => ((p ^ (m.factorization p) : ℕ) : ℤ)) :=
        fun p₁ hp₁ p₂ hp₂ hne => Nat.isCoprime_iff_coprime.mpr (hpair hp₁ hp₂ hne)
      exact Finset.prod_dvd_of_coprime hpair' hall
  rw [hdvd_iff_pp, funext_iff]
  constructor
  · intro hall ⟨p, hp⟩
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have he_pos : 1 ≤ m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    set q_p := p ^ (m.factorization p)
    have hqp_pos : 0 < q_p := pow_pos hprime.pos _
    have : NeZero q_p := ⟨by omega⟩
    have hdiv_qp : (q_p : ℤ) ∣ detIm w₁ w₂ := hall p hp
    have hdiv_p : (p : ℤ) ∣ detIm w₁ w₂ :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))) hdiv_qp
    have hzero_qp : (w₁.im : ZMod q_p) * (w₂.re : ZMod q_p) -
        (w₁.re : ZMod q_p) * (w₂.im : ZMod q_p) = 0 := by
      have h0 : ((detIm w₁ w₂ : ℤ) : ZMod q_p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv_qp
      simpa [detIm] using h0
    have hcop_iff : ∀ (a : ℤ), ¬ ((p : ℤ) ∣ a) → IsUnit (a : ZMod q_p) := fun a ha => by
      have hcop_p : Nat.Coprime a.natAbs p :=
        (hprime.coprime_iff_not_dvd.mpr (fun h => ha (Int.natCast_dvd.mpr h))).symm
      have hcop_qp : Nat.Coprime a.natAbs q_p := hcop_p.pow_right _
      have hu : IsUnit ((a.natAbs : ℕ) : ZMod q_p) := (ZMod.isUnit_iff_coprime _ _).mpr hcop_qp
      rcases Int.natAbs_eq a with hpos | hneg
      · rwa [hpos, Int.cast_natCast]
      · have hneg' : (a : ZMod q_p) = -((a.natAbs : ℕ) : ZMod q_p) := by
          have ha_eq : a = -(a.natAbs : ℤ) := by omega
          conv_lhs => rw [ha_eq]
          rw [Int.cast_neg, Int.cast_natCast]
        rw [hneg']; exact hu.neg
    have hnot_both : ∀ {w : GaussianInt}, IsPrimitive w → (p : ℤ) ∣ w.re → ¬ ((p : ℤ) ∣ w.im) :=
      fun {w} hprim hre him => by
        have hd : p ∣ Int.gcd w.re w.im :=
          Nat.dvd_gcd (Int.natCast_dvd.mp hre) (Int.natCast_dvd.mp him)
        rw [hprim] at hd; exact hprime.not_dvd_one hd
    have hiff_re : (p : ℤ) ∣ w₁.re ↔ (p : ℤ) ∣ w₂.re := by
      have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hprime
      constructor
      · intro h1
        have him1 : ¬ ((p : ℤ) ∣ w₁.im) := hnot_both hprim₁ h1
        have hmul : (p : ℤ) ∣ w₁.im * w₂.re := by
          have : w₁.im * w₂.re = detIm w₁ w₂ + w₁.re * w₂.im := by unfold detIm; ring
          rw [this]; exact dvd_add hdiv_p (dvd_mul_of_dvd_left h1 _)
        exact (hprimeZ.dvd_or_dvd hmul).resolve_left him1
      · intro h2
        have him2 : ¬ ((p : ℤ) ∣ w₂.im) := hnot_both hprim₂ h2
        have hmul : (p : ℤ) ∣ w₁.re * w₂.im := by
          have : w₁.re * w₂.im = w₁.im * w₂.re - detIm w₁ w₂ := by unfold detIm; ring
          rw [this]; exact dvd_sub (dvd_mul_of_dvd_right h2 _) hdiv_p
        exact (hprimeZ.dvd_or_dvd hmul).resolve_right him2
    unfold projLineKeyAny
    dsimp only
    by_cases h1 : (p : ℤ) ∣ w₁.re
    · have h2 : (p : ℤ) ∣ w₂.re := hiff_re.mp h1
      rw [ite_eq_left h1, ite_eq_left h2]
      have hu1 := hcop_iff w₁.im (hnot_both hprim₁ h1)
      have hu2 := hcop_iff w₂.im (hnot_both hprim₂ h2)
      have hinv1 : (w₁.im : ZMod q_p) * (w₁.im : ZMod q_p)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu1
      have hinv2 : (w₂.im : ZMod q_p) * (w₂.im : ZMod q_p)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu2
      have hslope : (w₁.re : ZMod q_p) * (w₁.im : ZMod q_p)⁻¹ =
          (w₂.re : ZMod q_p) * (w₂.im : ZMod q_p)⁻¹ := by
        have heq : (w₁.im : ZMod q_p) * (w₂.re : ZMod q_p) =
            (w₁.re : ZMod q_p) * (w₂.im : ZMod q_p) := sub_eq_zero.mp hzero_qp
        calc (w₁.re : ZMod q_p) * (w₁.im : ZMod q_p)⁻¹
            = ((w₁.re : ZMod q_p) * (w₂.im : ZMod q_p)) * ((w₁.im : ZMod q_p)⁻¹ * (w₂.im : ZMod q_p)⁻¹) := by
              calc (w₁.re : ZMod q_p) * (w₁.im : ZMod q_p)⁻¹
                  = (w₁.re : ZMod q_p) * (w₁.im : ZMod q_p)⁻¹ * ((w₂.im : ZMod q_p) * (w₂.im : ZMod q_p)⁻¹) := by
                    rw [hinv2, mul_one]
                _ = _ := by ring
          _ = ((w₁.im : ZMod q_p) * (w₂.re : ZMod q_p)) * ((w₁.im : ZMod q_p)⁻¹ * (w₂.im : ZMod q_p)⁻¹) := by
              rw [← heq]
          _ = ((w₁.im : ZMod q_p) * (w₁.im : ZMod q_p)⁻¹) * ((w₂.re : ZMod q_p) * (w₂.im : ZMod q_p)⁻¹) := by
              ring
          _ = (w₂.re : ZMod q_p) * (w₂.im : ZMod q_p)⁻¹ := by rw [hinv1, one_mul]
      rw [hslope]
    · have h2 : ¬ ((p : ℤ) ∣ w₂.re) := fun h => h1 (hiff_re.mpr h)
      rw [ite_eq_right h1, ite_eq_right h2]
      have hu1 := hcop_iff w₁.re h1
      have hu2 := hcop_iff w₂.re h2
      have hinv1 : (w₁.re : ZMod q_p) * (w₁.re : ZMod q_p)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu1
      have hinv2 : (w₂.re : ZMod q_p) * (w₂.re : ZMod q_p)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu2
      have hslope : (w₁.im : ZMod q_p) * (w₁.re : ZMod q_p)⁻¹ =
          (w₂.im : ZMod q_p) * (w₂.re : ZMod q_p)⁻¹ := by
        have heq : (w₁.im : ZMod q_p) * (w₂.re : ZMod q_p) =
            (w₁.re : ZMod q_p) * (w₂.im : ZMod q_p) := sub_eq_zero.mp hzero_qp
        calc (w₁.im : ZMod q_p) * (w₁.re : ZMod q_p)⁻¹
            = ((w₁.im : ZMod q_p) * (w₂.re : ZMod q_p)) * ((w₁.re : ZMod q_p)⁻¹ * (w₂.re : ZMod q_p)⁻¹) := by
              calc (w₁.im : ZMod q_p) * (w₁.re : ZMod q_p)⁻¹
                  = (w₁.im : ZMod q_p) * (w₁.re : ZMod q_p)⁻¹ * ((w₂.re : ZMod q_p) * (w₂.re : ZMod q_p)⁻¹) := by
                    rw [hinv2, mul_one]
                _ = _ := by ring
          _ = ((w₁.re : ZMod q_p) * (w₂.im : ZMod q_p)) * ((w₁.re : ZMod q_p)⁻¹ * (w₂.re : ZMod q_p)⁻¹) := by
              rw [heq]
          _ = ((w₁.re : ZMod q_p) * (w₁.re : ZMod q_p)⁻¹) * ((w₂.im : ZMod q_p) * (w₂.re : ZMod q_p)⁻¹) := by
              ring
          _ = (w₂.im : ZMod q_p) * (w₂.re : ZMod q_p)⁻¹ := by rw [hinv1, one_mul]
      rw [hslope]
  · intro hall p hp
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    set q_p := p ^ (m.factorization p)
    have hqp_pos : 0 < q_p := pow_pos hprime.pos _
    have : NeZero q_p := ⟨by omega⟩
    have hkey := hall ⟨p, hp⟩
    unfold projLineKeyAny at hkey
    dsimp only at hkey
    have hcop_iff : ∀ (a : ℤ), ¬ ((p : ℤ) ∣ a) → IsUnit (a : ZMod q_p) := fun a ha => by
      have hcop_p : Nat.Coprime a.natAbs p :=
        (hprime.coprime_iff_not_dvd.mpr (fun h => ha (Int.natCast_dvd.mpr h))).symm
      have hu : IsUnit ((a.natAbs : ℕ) : ZMod q_p) :=
        (ZMod.isUnit_iff_coprime _ _).mpr (hcop_p.pow_right _)
      rcases Int.natAbs_eq a with hpos | hneg
      · rwa [hpos, Int.cast_natCast]
      · have hneg' : (a : ZMod q_p) = -((a.natAbs : ℕ) : ZMod q_p) := by
          have ha_eq : a = -(a.natAbs : ℤ) := by omega
          conv_lhs => rw [ha_eq]
          rw [Int.cast_neg, Int.cast_natCast]
        rw [hneg']; exact hu.neg
    have hnot_both : ∀ {w : GaussianInt}, IsPrimitive w → (p : ℤ) ∣ w.re → ¬ ((p : ℤ) ∣ w.im) :=
      fun {w} hprim hre him => by
        have hd : p ∣ Int.gcd w.re w.im :=
          Nat.dvd_gcd (Int.natCast_dvd.mp hre) (Int.natCast_dvd.mp him)
        rw [hprim] at hd; exact hprime.not_dvd_one hd
    have hval_eq : ∀ x y : ZMod q_p, x.val = y.val → x = y := fun x y h => by
      rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, h]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold detIm; push_cast
    by_cases h1 : (p : ℤ) ∣ w₁.re
    · rw [ite_eq_left h1] at hkey
      by_cases h2 : (p : ℤ) ∣ w₂.re
      · rw [ite_eq_left h2] at hkey
        have hslope : (w₁.re : ZMod q_p) * (w₁.im : ZMod q_p)⁻¹ =
            (w₂.re : ZMod q_p) * (w₂.im : ZMod q_p)⁻¹ :=
          hval_eq _ _ (Prod.mk.inj hkey).2
        have hinv1 := ZMod.mul_inv_of_unit _ (hcop_iff w₁.im (hnot_both hprim₁ h1))
        have hinv2 := ZMod.mul_inv_of_unit _ (hcop_iff w₂.im (hnot_both hprim₂ h2))
        have heq : (w₁.im : ZMod q_p) * (w₂.re : ZMod q_p) =
            (w₁.re : ZMod q_p) * (w₂.im : ZMod q_p) := by
          calc (w₁.im : ZMod q_p) * (w₂.re : ZMod q_p)
              = (w₁.im : ZMod q_p) * (w₂.im : ZMod q_p) *
                  ((w₂.re : ZMod q_p) * (w₂.im : ZMod q_p)⁻¹) := by
                calc (w₁.im : ZMod q_p) * (w₂.re : ZMod q_p)
                    = (w₁.im : ZMod q_p) * (w₂.re : ZMod q_p) * ((w₂.im : ZMod q_p) * (w₂.im : ZMod q_p)⁻¹) := by
                      rw [hinv2, mul_one]
                  _ = _ := by ring
            _ = (w₁.im : ZMod q_p) * (w₂.im : ZMod q_p) *
                  ((w₁.re : ZMod q_p) * (w₁.im : ZMod q_p)⁻¹) := by rw [← hslope]
            _ = ((w₁.im : ZMod q_p) * (w₁.im : ZMod q_p)⁻¹) * ((w₁.re : ZMod q_p) * (w₂.im : ZMod q_p)) := by
                ring
            _ = (w₁.re : ZMod q_p) * (w₂.im : ZMod q_p) := by rw [hinv1, one_mul]
        exact sub_eq_zero.mpr heq
      · rw [ite_eq_right h2] at hkey; exact absurd (Prod.mk.inj hkey).1 (by decide)
    · rw [ite_eq_right h1] at hkey
      by_cases h2 : (p : ℤ) ∣ w₂.re
      · rw [ite_eq_left h2] at hkey; exact absurd (Prod.mk.inj hkey).1 (by decide)
      · rw [ite_eq_right h2] at hkey
        have hslope : (w₁.im : ZMod q_p) * (w₁.re : ZMod q_p)⁻¹ =
            (w₂.im : ZMod q_p) * (w₂.re : ZMod q_p)⁻¹ :=
          hval_eq _ _ (Prod.mk.inj hkey).2
        have hinv1 := ZMod.mul_inv_of_unit _ (hcop_iff w₁.re h1)
        have hinv2 := ZMod.mul_inv_of_unit _ (hcop_iff w₂.re h2)
        have heq : (w₁.im : ZMod q_p) * (w₂.re : ZMod q_p) =
            (w₁.re : ZMod q_p) * (w₂.im : ZMod q_p) := by
          calc (w₁.im : ZMod q_p) * (w₂.re : ZMod q_p)
              = (w₁.re : ZMod q_p) * (w₂.re : ZMod q_p) *
                  ((w₁.im : ZMod q_p) * (w₁.re : ZMod q_p)⁻¹) := by
                calc (w₁.im : ZMod q_p) * (w₂.re : ZMod q_p)
                    = (w₁.im : ZMod q_p) * (w₂.re : ZMod q_p) * ((w₁.re : ZMod q_p) * (w₁.re : ZMod q_p)⁻¹) := by
                      rw [hinv1, mul_one]
                  _ = _ := by ring
            _ = (w₁.re : ZMod q_p) * (w₂.re : ZMod q_p) *
                  ((w₂.im : ZMod q_p) * (w₂.re : ZMod q_p)⁻¹) := by rw [hslope]
            _ = ((w₂.re : ZMod q_p) * (w₂.re : ZMod q_p)⁻¹) * ((w₁.re : ZMod q_p) * (w₂.im : ZMod q_p)) := by
                ring
            _ = (w₁.re : ZMod q_p) * (w₂.im : ZMod q_p) := by rw [hinv2, one_mul]
        exact sub_eq_zero.mpr heq

/-- For any odd `s` with `s² ∣ q_odd`, `jacobiSym (canonicalLam2 w₁ w₂) (s²) = 1`. -/
lemma jacobiSym_canonicalLam2_sq_eq_one {M s : ℕ} {w₁ w₂ : GaussianInt}
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hdet : detIm w₁ w₂ ≠ 0)
    (hs_dvd : s ^ 2 ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)) :
    jacobiSym (canonicalLam2 w₁ w₂ : ℤ) (s ^ 2) = 1 := by
  have hsp := canonicalLam2_spec hw₁ hw₂ hdet
  dsimp only at hsp
  have hcop_q : Nat.Coprime (canonicalLam2 w₁ w₂) (detIm w₁ w₂).natAbs := hsp.2.2.2.1
  have hs_dvd_q : s ∣ (detIm w₁ w₂).natAbs :=
    dvd_trans (dvd_pow_self s (by norm_num))
      (dvd_trans hs_dvd (Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ 2)))
  have hcop_s : Nat.Coprime (canonicalLam2 w₁ w₂) s := hcop_q.coprime_dvd_right hs_dvd_q
  have hgcd : Int.gcd (canonicalLam2 w₁ w₂ : ℤ) s = 1 := by
    simpa [Int.gcd_natCast_natCast] using hcop_s
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, sq, zero_mul, zero_dvd_iff] at hs_dvd
    have hq_pos : 1 ≤ (detIm w₁ w₂).natAbs := hsp.1
    have hqo_pos : 1 ≤ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) :=
      Nat.ordCompl_pos 2 (by omega)
    omega
  have : NeZero s := ⟨hs_ne⟩
  rw [sq, jacobiSym.mul_right, ← sq]
  exact jacobiSym.sq_one hgcd

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
