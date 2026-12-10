import Mathlib
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff.SDEulerFactor

/-!
# Euler Product Identity for `∑' n, coeff flat b ξ n * n^{-s} = zetaPow ξ s * H_total flat b ξ s`

Proves:
1. A general multiplicative Euler product theorem on `ℕ` (absolute convergence + convergence of
   finite prime products to the Dirichlet series).
2. Absolute convergence `Summable (fun n => ‖coeff flat b ξ n * (n : ℂ) ^ (-s)‖)` for `Re s > 1`.
3. Exact Euler product identity `(∑' n, coeff flat b ξ n * (n : ℂ) ^ (-s)) = zetaPow ξ s * H_total flat b ξ s`
   for all `R > 0`, `flat : Bool`, `b ≠ 0`, `allowed R flat b`, `‖ξ‖ ≤ rad R flat`, `1 < s.re`.
-/

namespace KcOmegaSD

open Complex Real Filter MeasureTheory Set Topology
open scoped BigOperators

noncomputable section

/-! ### Section 1: General Multiplicative Euler Product Lemma -/

/-- Prime-power expansion: `∏ p ∈ P, ∑ k ∈ range M, g (p^k)` equals the sum of `g n` over
`P`-smooth numbers with all prime exponents `< M`. -/
private lemma prod_sum_range_eq_sum_image {g : ℕ → ℂ} (hg1 : g 1 = 1)
    (hg_mul : ∀ m n : ℕ, Nat.Coprime m n → g (m * n) = g m * g n)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (M : ℕ) :
    let E : Finset (∀ p : P, ℕ) := Fintype.piFinset (fun _ : P => Finset.range M)
    let val : (∀ p : P, ℕ) → ℕ := fun e => ∏ p : P, (p : ℕ) ^ (e p)
    (Set.InjOn val (E : Set (∀ p : P, ℕ))) ∧
    (∏ p ∈ P, ∑ k ∈ Finset.range M, g (p ^ k)) = ∑ n ∈ E.image val, g n := by
  intro E val
  have hinj : Set.InjOn val (E : Set (∀ p : P, ℕ)) := by
    intro e₁ _ e₂ _ heq
    funext p
    have hfac := congrArg (fun m : ℕ => m.factorization (p : ℕ)) heq
    have hval_fac : ∀ e : (∀ q : P, ℕ), (val e).factorization (p : ℕ) = e p := by
      intro e
      dsimp only [val]
      rw [Nat.factorization_prod (fun q _ => pow_ne_zero _ (hP q.1 q.2).ne_zero)]
      change (Finsupp.applyAddHom (p : ℕ)) (∑ q : P, ((q : ℕ) ^ e q).factorization) = e p
      rw [map_sum]
      simp only [Finsupp.applyAddHom_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single p]
      · rw [(hP p.1 p.2).factorization_self, mul_one]
      · intro q _ hqp
        have hne : (q : ℕ) ≠ (p : ℕ) := fun h => hqp (Subtype.ext h)
        have hnd : ¬ ((p : ℕ) ∣ (q : ℕ)) := fun h =>
          hne ((Nat.prime_dvd_prime_iff_eq (hP p.1 p.2) (hP q.1 q.2)).mp h).symm
        rw [Nat.factorization_eq_zero_of_not_dvd hnd, mul_zero]
      · intro hp_n; exact False.elim (hp_n (Finset.mem_univ p))
    rw [hval_fac e₁, hval_fac e₂] at hfac
    exact hfac
  refine ⟨hinj, ?_⟩
  rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
  -- Expand product of sums over `P.attach` via `Fintype.prod_sum`
  have h1 : (∏ p ∈ P, ∑ k ∈ Finset.range M, g (p ^ k)) =
      ∏ p : P, ∑ k ∈ Finset.range M, g ((p : ℕ) ^ k) :=
    (Finset.prod_coe_sort P (fun p => ∑ k ∈ Finset.range M, g (p ^ k))).symm
  rw [h1, Finset.prod_sum]
  -- Match `Finset.pi Finset.univ (fun _ => Finset.range M)` with `E = Fintype.piFinset ...`
  have hpi : (Finset.univ.pi (fun _ : P => Finset.range M)) =
      E.image (fun e : (∀ p : P, ℕ) => fun p (_ : p ∈ (Finset.univ : Finset P)) => e p) := by
    ext f
    simp only [Finset.mem_pi, Finset.mem_univ, forall_true_left, Finset.mem_image, E,
      Fintype.mem_piFinset]
    constructor
    · intro hf
      exact ⟨fun p => f p (Finset.mem_univ p), hf, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact he
  rw [hpi, Finset.sum_image]
  · refine Finset.sum_congr rfl fun e _ => ?_
    -- Show `∏ p : P, g (p ^ e p) = g (∏ p : P, p ^ e p)` by pairwise coprimality
    have hprod_mul : ∀ s : Finset P, ∏ p ∈ s, g ((p : ℕ) ^ e p) = g (∏ p ∈ s, (p : ℕ) ^ e p) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [hg1]
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, ← hg_mul]
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hne : (a : ℕ) ≠ (q : ℕ) := fun h => ha (Subtype.ext h ▸ hq)
        exact ((Nat.coprime_primes (hP a.1 a.2) (hP q.1 q.2)).mpr hne).pow _ _
    have hatt := Finset.prod_attach (Finset.univ : Finset P) (fun p : P => g ((p : ℕ) ^ e p))
    simpa only [hatt] using hprod_mul Finset.univ
  · intro e₁ _ e₂ _ h
    funext p
    exact congrFun (congrFun h p) (Finset.mem_univ p)

/-- Every `1 ≤ n < N` lies in `E.image val` for `P = (range N).filter Prime`, `M = N`. -/
private lemma mem_smooth_image_of_lt {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N) :
    let P : Finset ℕ := (Finset.range N).filter Nat.Prime
    let E : Finset (∀ p : P, ℕ) := Fintype.piFinset (fun _ : P => Finset.range N)
    let val : (∀ p : P, ℕ) → ℕ := fun e => ∏ p : P, (p : ℕ) ^ (e p)
    n ∈ E.image val := by
  intro P E val
  refine Finset.mem_image.mpr ⟨fun p => n.factorization (p : ℕ), ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_range]
    have hpr : Nat.Prime (p : ℕ) := (Finset.mem_filter.mp p.2).2
    have hpow_le : (p : ℕ) ^ n.factorization (p : ℕ) ≤ n :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n (p : ℕ))
    have hlt_pow : n.factorization (p : ℕ) < (p : ℕ) ^ n.factorization (p : ℕ) :=
      Nat.lt_pow_self hpr.one_lt
    omega
  · dsimp only [val]
    have hsub : n.primeFactors ⊆ P := by
      intro q hq
      have hpr := Nat.prime_of_mem_primeFactors hq
      have hle := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩
    have hfac := Nat.prod_factorization_pow_eq_self (show n ≠ 0 by omega)
    rw [Finsupp.prod] at hfac
    have hsupp : n.factorization.support = n.primeFactors := Nat.support_factorization n
    rw [hsupp] at hfac
    conv_rhs => rw [← hfac]
    rw [Finset.prod_coe_sort P (fun p => p ^ n.factorization p)]
    refine (Finset.prod_subset hsub fun q _ hq => ?_).symm
    have hz : n.factorization q = 0 := Finsupp.notMem_support_iff.mp (hsupp.symm ▸ hq)
    rw [hz, pow_zero]

/-- Absolute summability and Euler product identity for multiplicative `g : ℕ → ℂ`. -/
theorem multiplicative_euler_product {g : ℕ → ℂ} (hg0 : g 0 = 0) (hg1 : g 1 = 1)
    (hg_mul : ∀ m n : ℕ, Nat.Coprime m n → g (m * n) = g m * g n)
    (hg_prime_sum : ∀ p : ℕ, Nat.Prime p → Summable (fun k : ℕ => ‖g (p ^ k)‖))
    (hg_tail_sum : Summable (fun p : ℕ => if Nat.Prime p then ∑' k : ℕ, ‖g (p ^ (k + 1))‖ else 0)) :
    Summable (fun n : ℕ => ‖g n‖) ∧
    Filter.Tendsto
      (fun Y : ℕ => ∏ p ∈ (Finset.range Y).filter Nat.Prime, ∑' k : ℕ, g (p ^ k))
      Filter.atTop (nhds (∑' n : ℕ, g n)) := by
  -- Step 1: Absolute summability via `summable_of_sum_range_le`
  let B : ℝ := Real.exp (∑' p : ℕ, if Nat.Prime p then ∑' k : ℕ, ‖g (p ^ (k + 1))‖ else 0)
  have hsum_norm : Summable (fun n : ℕ => ‖g n‖) := by
    refine summable_of_sum_range_le (c := B) (fun _ => norm_nonneg _) fun N => ?_
    let P : Finset ℕ := (Finset.range N).filter Nat.Prime
    let E : Finset (∀ p : P, ℕ) := Fintype.piFinset (fun _ : P => Finset.range N)
    let val : (∀ p : P, ℕ) → ℕ := fun e => ∏ p : P, (p : ℕ) ^ (e p)
    have hnorm_mul : ∀ m n : ℕ, Nat.Coprime m n → (‖g (m * n)‖ : ℂ) = (‖g m‖ : ℂ) * (‖g n‖ : ℂ) := by
      intro m n hcop; rw [hg_mul m n hcop, norm_mul]; push_cast; rfl
    have hprod_eq := prod_sum_range_eq_sum_image (g := fun n => (‖g n‖ : ℂ))
      (by simp [hg1]) hnorm_mul P (fun p hp => (Finset.mem_filter.mp hp).2) N
    have hreal_eq : (∏ p ∈ P, ∑ k ∈ Finset.range N, ‖g (p ^ k)‖) = ∑ n ∈ E.image val, ‖g n‖ := by
      have h := congrArg Complex.re hprod_eq.2
      have hl : (∏ p ∈ P, ∑ k ∈ Finset.range N, (‖g (p ^ k)‖ : ℂ)).re =
          ∏ p ∈ P, ∑ k ∈ Finset.range N, ‖g (p ^ k)‖ := by
        rw [show (∏ p ∈ P, ∑ k ∈ Finset.range N, (‖g (p ^ k)‖ : ℂ)) =
          ((∏ p ∈ P, ∑ k ∈ Finset.range N, ‖g (p ^ k)‖ : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
      have hr : (∑ n ∈ E.image val, (‖g n‖ : ℂ)).re = ∑ n ∈ E.image val, ‖g n‖ := by
        rw [show (∑ n ∈ E.image val, (‖g n‖ : ℂ)) =
          ((∑ n ∈ E.image val, ‖g n‖ : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
      rwa [hl, hr] at h
    have hsub : (Finset.range N).erase 0 ⊆ E.image val := by
      intro n hn
      have h1 := Finset.mem_erase.mp hn
      exact mem_smooth_image_of_lt (by omega) (Finset.mem_range.mp h1.2)
    have hsum_le1 : ∑ n ∈ Finset.range N, ‖g n‖ ≤ ∑ n ∈ E.image val, ‖g n‖ := by
      have h0 : ∑ n ∈ Finset.range N, ‖g n‖ = ∑ n ∈ (Finset.range N).erase 0, ‖g n‖ := by
        by_cases hN0 : 0 ∈ Finset.range N
        · rw [← Finset.add_sum_erase _ _ hN0, hg0, norm_zero, zero_add]
        · rw [Finset.erase_eq_of_notMem hN0]
      rw [h0]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
    have hprod_le_exp : ∏ p ∈ P, (∑ k ∈ Finset.range N, ‖g (p ^ k)‖) ≤ B := by
      have hfac_le : ∀ p ∈ P, ∑ k ∈ Finset.range N, ‖g (p ^ k)‖ ≤
          Real.exp (∑' k : ℕ, ‖g (p ^ (k + 1))‖) := by
        intro p hp
        have hpr := (Finset.mem_filter.mp hp).2
        have hps := hg_prime_sum p hpr
        have hle_tsum : ∑ k ∈ Finset.range N, ‖g (p ^ k)‖ ≤ ∑' k : ℕ, ‖g (p ^ k)‖ :=
          hps.sum_le_tsum (Finset.range N) (fun _ _ => norm_nonneg _)
        have hsplit : ∑' k : ℕ, ‖g (p ^ k)‖ = 1 + ∑' k : ℕ, ‖g (p ^ (k + 1))‖ := by
          rw [hps.tsum_eq_zero_add, pow_zero, hg1, norm_one]
        rw [hsplit] at hle_tsum
        exact hle_tsum.trans (by linarith [Real.add_one_le_exp (∑' k : ℕ, ‖g (p ^ (k + 1))‖)])
      have hprod_le_gen : ∀ Q : Finset ℕ, (∀ p ∈ Q, Nat.Prime p) →
          ∏ p ∈ Q, ∑ k ∈ Finset.range N, ‖g (p ^ k)‖ ≤
          ∏ p ∈ Q, Real.exp (∑' k : ℕ, ‖g (p ^ (k + 1))‖) := by
        intro Q
        induction Q using Finset.induction_on with
        | empty => intro _; simp
        | @insert a t ha ih =>
          intro hQ
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have ha_le : ∑ k ∈ Finset.range N, ‖g (a ^ k)‖ ≤ Real.exp (∑' k : ℕ, ‖g (a ^ (k + 1))‖) := by
            have hps := hg_prime_sum a (hQ a (Finset.mem_insert_self a t))
            have hle_tsum := hps.sum_le_tsum (Finset.range N) (fun _ _ => norm_nonneg _)
            rw [hps.tsum_eq_zero_add, pow_zero, hg1, norm_one] at hle_tsum
            exact hle_tsum.trans (by linarith [Real.add_one_le_exp (∑' k : ℕ, ‖g (a ^ (k + 1))‖)])
          exact mul_le_mul ha_le (ih fun p hp => hQ p (Finset.mem_insert_of_mem hp))
            (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (Real.exp_pos _).le
      have hprod_le := hprod_le_gen P fun p hp => (Finset.mem_filter.mp hp).2
      rw [← Real.exp_sum] at hprod_le
      refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
      have hsum_eq : ∑ p ∈ P, ∑' k : ℕ, ‖g (p ^ (k + 1))‖ =
          ∑ p ∈ P, (if Nat.Prime p then ∑' k : ℕ, ‖g (p ^ (k + 1))‖ else 0) :=
        Finset.sum_congr rfl fun p hp => (ite_eq_left (Finset.mem_filter.mp hp).2).symm
      rw [hsum_eq]
      exact hg_tail_sum.sum_le_tsum P fun p _ => by
        split_ifs
        · exact tsum_nonneg fun _ => norm_nonneg _
        · exact le_rfl
    linarith
  refine ⟨hsum_norm, ?_⟩
  -- Step 2: Convergence of truncated Euler products to `∑' n, g n`
  have hsum_g : Summable g := Summable.of_norm hsum_norm
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose `Y₀` so the tail `∑'_{n ≥ Y₀} ‖g n‖ < ε / 2`
  have htail_lim : Filter.Tendsto (fun Y : ℕ => ∑ n ∈ Finset.range Y, ‖g n‖)
      Filter.atTop (nhds (∑' n : ℕ, ‖g n‖)) := hsum_norm.hasSum.tendsto_sum_nat
  obtain ⟨Y₀, hY₀⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 2) (by linarith)
  refine ⟨Y₀, fun Y hY => ?_⟩
  let P : Finset ℕ := (Finset.range Y).filter Nat.Prime
  have hP : ∀ p ∈ P, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  -- For `M ≥ Y`, `‖(∏ p ∈ P, ∑ k ∈ range M, g (p^k)) - ∑' n, g n‖ ≤ (∑' n, ‖g n‖) - ∑ n ∈ range Y, ‖g n‖`
  have hM_bound : ∀ M : ℕ, Y ≤ M →
      ‖(∏ p ∈ P, ∑ k ∈ Finset.range M, g (p ^ k)) - ∑' n : ℕ, g n‖ ≤
        (∑' n : ℕ, ‖g n‖) - ∑ n ∈ Finset.range Y, ‖g n‖ := by
    intro M hM
    let E : Finset (∀ p : P, ℕ) := Fintype.piFinset (fun _ : P => Finset.range M)
    let val : (∀ p : P, ℕ) → ℕ := fun e => ∏ p : P, (p : ℕ) ^ (e p)
    rw [(prod_sum_range_eq_sum_image hg1 hg_mul P hP M).2]
    let T : Finset ℕ := E.image val
    have hsubY : (Finset.range Y).erase 0 ⊆ T := by
      intro n hn
      have h1 := Finset.mem_erase.mp hn
      have hnM : n < M := (Finset.mem_range.mp h1.2).trans_le hM
      have hmem := mem_smooth_image_of_lt (N := Y) (by omega) (Finset.mem_range.mp h1.2)
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hmem
      refine Finset.mem_image.mpr ⟨e, ?_, rfl⟩
      rw [Fintype.mem_piFinset] at he ⊢
      intro p
      exact Finset.mem_range.mpr ((Finset.mem_range.mp (he p)).trans_le hM)
    -- Express `(∑ n ∈ T, g n) - ∑' n, g n = -(∑' n, if n ∈ T then 0 else g n)`
    have htsum_split : ∑' n : ℕ, g n = (∑ n ∈ T, g n) + ∑' n : ℕ, if n ∈ T then 0 else g n := by
      have h1 : Summable (fun n : ℕ => if n ∈ T then g n else 0) :=
        Summable.of_norm_bounded hsum_norm fun n => by split_ifs <;> simp [norm_nonneg]
      have h2 : Summable (fun n : ℕ => if n ∈ T then 0 else g n) :=
        Summable.of_norm_bounded hsum_norm fun n => by split_ifs <;> simp [norm_nonneg]
      have hadd : (∑' n : ℕ, if n ∈ T then g n else 0) + (∑' n : ℕ, if n ∈ T then 0 else g n) =
          ∑' n : ℕ, g n := by
        rw [← h1.tsum_add h2]
        refine tsum_congr fun n => by split_ifs <;> simp
      have hite_T : (∑' n : ℕ, if n ∈ T then g n else 0) = ∑ n ∈ T, g n := by
        rw [tsum_eq_sum (s := T) (fun n hn => ite_eq_right hn)]
        exact Finset.sum_congr rfl fun n hn => ite_eq_left hn
      rw [← hadd, hite_T]
    have hsub_eq : (∑ n ∈ T, g n) - ∑' n : ℕ, g n = -(∑' n : ℕ, if n ∈ T then 0 else g n) := by
      linear_combination -htsum_split
    rw [hsub_eq, norm_neg]
    have h2_norm : Summable (fun n : ℕ => ‖if n ∈ T then (0 : ℂ) else g n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => by split_ifs <;> simp [norm_nonneg]) hsum_norm
    have h3_norm : Summable (fun n : ℕ => if n ∈ Finset.range Y then (0 : ℝ) else ‖g n‖) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> simp [norm_nonneg])
        (fun n => by split_ifs <;> simp [norm_nonneg]) hsum_norm
    have hle_ind : ∀ n : ℕ, ‖if n ∈ T then (0 : ℂ) else g n‖ ≤
        if n ∈ Finset.range Y then 0 else ‖g n‖ := by
      intro n
      by_cases hnY : n ∈ Finset.range Y
      · rw [ite_eq_left hnY]
        by_cases hn0 : n = 0
        · subst hn0; split_ifs <;> simp [hg0]
        · rw [ite_eq_left (hsubY (Finset.mem_erase.mpr ⟨hn0, hnY⟩)), norm_zero]
      · rw [ite_eq_right hnY]
        split_ifs <;> simp [norm_nonneg]
    have htail_eq : (∑' n : ℕ, if n ∈ Finset.range Y then (0 : ℝ) else ‖g n‖) =
        (∑' n : ℕ, ‖g n‖) - ∑ n ∈ Finset.range Y, ‖g n‖ := by
      have h1 : Summable (fun n : ℕ => if n ∈ Finset.range Y then ‖g n‖ else 0) :=
        Summable.of_nonneg_of_le (fun n => by split_ifs <;> simp [norm_nonneg])
          (fun n => by split_ifs <;> simp [norm_nonneg]) hsum_norm
      have hadd := h1.tsum_add h3_norm
      have hcongr : (∑' n : ℕ, ((if n ∈ Finset.range Y then ‖g n‖ else 0) +
          (if n ∈ Finset.range Y then 0 else ‖g n‖))) = ∑' n : ℕ, ‖g n‖ :=
        tsum_congr fun n => by split_ifs <;> simp
      have hite_Y : (∑' n : ℕ, if n ∈ Finset.range Y then ‖g n‖ else 0) = ∑ n ∈ Finset.range Y, ‖g n‖ := by
        rw [tsum_eq_sum (s := Finset.range Y) (fun n hn => ite_eq_right hn)]
        exact Finset.sum_congr rfl fun n hn => ite_eq_left hn
      rw [hcongr, hite_Y] at hadd
      linarith
    calc ‖∑' n : ℕ, if n ∈ T then 0 else g n‖
        ≤ ∑' n : ℕ, ‖if n ∈ T then (0 : ℂ) else g n‖ := norm_tsum_le_tsum_norm h2_norm
      _ ≤ ∑' n : ℕ, if n ∈ Finset.range Y then (0 : ℝ) else ‖g n‖ :=
          Summable.tsum_le_tsum hle_ind h2_norm h3_norm
      _ = (∑' n : ℕ, ‖g n‖) - ∑ n ∈ Finset.range Y, ‖g n‖ := htail_eq
  -- Let `M → ∞`
  have hprod_lim : Filter.Tendsto (fun M : ℕ => ∏ p ∈ P, ∑ k ∈ Finset.range M, g (p ^ k))
      Filter.atTop (nhds (∏ p ∈ P, ∑' k : ℕ, g (p ^ k))) := by
    have hgen : ∀ Q : Finset ℕ, (∀ p ∈ Q, Nat.Prime p) →
        Filter.Tendsto (fun M : ℕ => ∏ p ∈ Q, ∑ k ∈ Finset.range M, g (p ^ k))
          Filter.atTop (nhds (∏ p ∈ Q, ∑' k : ℕ, g (p ^ k))) := by
      intro Q
      induction Q using Finset.induction_on with
      | empty => intro _; simp
      | @insert a t ha ih =>
        intro hQ
        have h1 := (Summable.of_norm (hg_prime_sum a (hQ a (Finset.mem_insert_self a t)))).hasSum.tendsto_sum_nat
        have h2 := ih fun p hp => hQ p (Finset.mem_insert_of_mem hp)
        simpa only [Finset.prod_insert ha] using h1.mul h2
    exact hgen P hP
  have hnorm_lim : Filter.Tendsto
      (fun M : ℕ => ‖(∏ p ∈ P, ∑ k ∈ Finset.range M, g (p ^ k)) - ∑' n : ℕ, g n‖)
      Filter.atTop (nhds ‖(∏ p ∈ P, ∑' k : ℕ, g (p ^ k)) - ∑' n : ℕ, g n‖) :=
    (hprod_lim.sub tendsto_const_nhds).norm
  have hbd_Y : ‖(∏ p ∈ P, ∑' k : ℕ, g (p ^ k)) - ∑' n : ℕ, g n‖ ≤
      (∑' n : ℕ, ‖g n‖) - ∑ n ∈ Finset.range Y, ‖g n‖ :=
    le_of_tendsto hnorm_lim (Filter.eventually_atTop.mpr ⟨Y, hM_bound⟩)
  have hdistY : dist (∑ n ∈ Finset.range Y, ‖g n‖) (∑' n : ℕ, ‖g n‖) < ε / 2 := hY₀ Y hY
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsum_norm.sum_le_tsum _ fun _ _ => norm_nonneg _))] at hdistY
  rw [dist_eq_norm]
  linarith

/-! ### Section 2: Application to `coeff flat b ξ n * n^{-s}` -/

/-- Auxiliary multiplicative function without the `Even (b * n)` filter (`onlyOdd` optionally forces `Odd n`). -/
private def gAux (flat : Bool) (onlyOdd : Bool) (b : ℤ) (ξ s : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else if Nat.Coprime n (Int.natAbs b) ∧ (if flat then Squarefree n else True) ∧
      (if onlyOdd then Odd n else True) then
    (rho n : ℂ) * ξ ^ (ArithmeticFunction.cardFactors n) * (n : ℂ) ^ (-s)
  else 0

private lemma rho_one : rho 1 = 1 := by simp [rho]

private lemma rho_mul_of_coprime {m n : ℕ} (_hm : m ≠ 0) (_hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    rho (m * n) = rho m * rho n := by
  unfold rho
  rw [Nat.Coprime.primeFactors_mul hcop, Finset.filter_union]
  refine Finset.prod_union ?_
  rw [Finset.disjoint_left]
  intro p hpm hpn
  have h1 := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpm).1
  have h2 := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpn).1
  have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpm).1
  exact hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)

private lemma rho_prime_pow {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    rho (p ^ k) = if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
  unfold rho
  rw [Nat.primeFactors_pow p (by omega), hp.primeFactors]
  split_ifs with hp2
  · simp only [Finset.filter_singleton, hp2, ↓reduceIte, Finset.prod_singleton]
  · simp only [Finset.filter_singleton, hp2, ↓reduceIte, Finset.prod_empty]

private lemma gAux_zero (flat onlyOdd : Bool) (b : ℤ) (ξ s : ℂ) :
    gAux flat onlyOdd b ξ s 0 = 0 := by simp [gAux]

private lemma gAux_one (flat onlyOdd : Bool) (b : ℤ) (ξ s : ℂ) :
    gAux flat onlyOdd b ξ s 1 = 1 := by
  unfold gAux
  have hodd : Odd (1 : ℕ) := odd_one
  cases flat <;> cases onlyOdd <;> simp [rho_one, hodd]

private lemma gAux_mul (flat onlyOdd : Bool) (b : ℤ) (ξ s : ℂ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    gAux flat onlyOdd b ξ s (m * n) = gAux flat onlyOdd b ξ s m * gAux flat onlyOdd b ξ s n := by
  by_cases hm : m = 0
  · subst hm; simp [gAux_zero]
  by_cases hn : n = 0
  · subst hn; simp [gAux_zero]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  unfold gAux
  rw [ite_eq_right hmn, ite_eq_right hm, ite_eq_right hn]
  have hcond_iff :
      (Nat.Coprime (m * n) (Int.natAbs b) ∧ (if flat then Squarefree (m * n) else True) ∧
        (if onlyOdd then Odd (m * n) else True)) ↔
      ((Nat.Coprime m (Int.natAbs b) ∧ (if flat then Squarefree m else True) ∧
          (if onlyOdd then Odd m else True)) ∧
       (Nat.Coprime n (Int.natAbs b) ∧ (if flat then Squarefree n else True) ∧
          (if onlyOdd then Odd n else True))) := by
    have hc1 := Nat.coprime_mul_iff_left (m := m) (n := n) (k := Int.natAbs b)
    have hc2 := Nat.squarefree_mul hcop
    have hc3 := Nat.odd_mul (m := m) (n := n)
    cases flat <;> cases onlyOdd <;> simp [hc1, hc2, hc3] <;> tauto
  by_cases hL : Nat.Coprime (m * n) (Int.natAbs b) ∧ (if flat then Squarefree (m * n) else True) ∧
      (if onlyOdd then Odd (m * n) else True)
  · obtain ⟨hM, hN⟩ := hcond_iff.mp hL
    rw [ite_eq_left hL, ite_eq_left hM, ite_eq_left hN, rho_mul_of_coprime hm hn hcop,
      ArithmeticFunction.cardFactors_mul hm hn, pow_add]
    have hcp : ((m * n : ℕ) : ℂ) ^ (-s) = (m : ℂ) ^ (-s) * (n : ℂ) ^ (-s) := by
      push_cast
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    rw [hcp]
    push_cast
    ring
  · rw [ite_eq_right hL]
    by_cases hM : Nat.Coprime m (Int.natAbs b) ∧ (if flat then Squarefree m else True) ∧
        (if onlyOdd then Odd m else True)
    · have hN : ¬ (Nat.Coprime n (Int.natAbs b) ∧ (if flat then Squarefree n else True) ∧
          (if onlyOdd then Odd n else True)) := fun hN => hL (hcond_iff.mpr ⟨hM, hN⟩)
      rw [ite_eq_left hM, ite_eq_right hN, mul_zero]
    · rw [ite_eq_right hM, zero_mul]

/-- Local Euler factor of `gAux` at a prime `p`. -/
private def gAuxEulerFac (flat onlyOdd : Bool) (b : ℤ) (ξ s : ℂ) (p : ℕ) : ℂ :=
  if Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b) then
    if p = 2 then
      if onlyOdd then 1
      else if flat then 1 + ξ * (2 : ℂ) ^ (-s)
      else (1 - ξ * (2 : ℂ) ^ (-s))⁻¹
    else
      if flat then 1 + ((p : ℂ) - 1) / ((p : ℂ) - 2) * ξ * (p : ℂ) ^ (-s)
      else 1 + ((p : ℂ) - 1) / ((p : ℂ) - 2) * (ξ * (p : ℂ) ^ (-s) / (1 - ξ * (p : ℂ) ^ (-s)))
  else 1

/-- Prime-power sum `∑'_k gAux ... (p^k) = gAuxEulerFac ... p`, plus norm summability. -/
private lemma gAux_prime_pow_sum {R : ℝ} (hR : 0 < R) (flat onlyOdd : Bool) {b : ℤ}
    (hall : allowed R flat b) {ξ s : ℂ} (hξ : ‖ξ‖ ≤ rad R flat) (hs : 1 < s.re)
    {p : ℕ} (hp : Nat.Prime p) :
    Summable (fun k : ℕ => ‖gAux flat onlyOdd b ξ s (p ^ k)‖) ∧
    (∑' k : ℕ, gAux flat onlyOdd b ξ s (p ^ k)) = gAuxEulerFac flat onlyOdd b ξ s p ∧
    (∑' k : ℕ, ‖gAux flat onlyOdd b ξ s (p ^ (k + 1))‖) ≤
      (if flat then 2 * rad R flat else 2 * rad R flat / (1 - ρR R)) * (p : ℝ) ^ (-s.re) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hu_norm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re]
  have hpow_cp : ∀ k : ℕ, ((p ^ k : ℕ) : ℂ) ^ (-s) = ((p : ℂ) ^ (-s)) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]
  have hcf_pow : ∀ k : ℕ, ArithmeticFunction.cardFactors (p ^ k) = k := by
    intro k
    rw [ArithmeticFunction.cardFactors_apply_prime_pow hp]
  have hcop_iff : ∀ k : ℕ, 1 ≤ k → (Nat.Coprime (p ^ k) (Int.natAbs b) ↔ ¬ ((p : ℤ) ∣ b)) := by
    intro k hk
    rw [Nat.coprime_pow_left_iff (by omega), hp.coprime_iff_not_dvd, Int.natCast_dvd]
  have hodd_pow : ∀ k : ℕ, 1 ≤ k → (Odd (p ^ k) ↔ p ≠ 2) := by
    intro k hk
    have hpow_odd : ∀ m : ℕ, 1 ≤ m → (Odd (p ^ m) ↔ Odd p) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ j hj ih => rw [pow_succ, Nat.odd_mul, ih, and_self]
    rw [hpow_odd k hk]
    exact ⟨fun ho h2 => by subst h2; exact Nat.not_odd_iff_even.mpr even_two ho,
      fun hne => hp.odd_of_ne_two hne⟩
  have hM_nn : 0 ≤ (if flat then 2 * rad R flat else 2 * rad R flat / (1 - ρR R)) := by
    have hrad := rad_pos hR flat
    cases flat
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact div_nonneg (by linarith) (by linarith [(ρR_bounds hR).2])
    · simp only [↓reduceIte]; linarith
  by_cases hnd : ¬ ((p : ℤ) ∣ b)
  · -- Unramified prime `p ∤ b`
    have hrho_le2 : (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ≤ 2 := by
      split_ifs with hp3
      · have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
        rw [div_le_iff₀ (by linarith)]; linarith
      · norm_num
    have hrho_nn : 0 ≤ (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
      split_ifs with hp3
      · have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
        exact div_nonneg (by linarith) (by linarith)
      · norm_num
    by_cases hodd_skip : onlyOdd = true ∧ p = 2
    · -- `onlyOdd = true, p = 2`: all `k ≥ 1` vanish!
      obtain ⟨ho, hp2_eq⟩ := hodd_skip
      subst ho; subst hp2_eq
      have hterm0 : ∀ k : ℕ, gAux flat true b ξ s (2 ^ (k + 1)) = 0 := by
        intro k
        unfold gAux
        rw [ite_eq_right (pow_ne_zero _ (by norm_num))]
        have hno : ¬ Odd (2 ^ (k + 1)) := by
          rw [hodd_pow (k + 1) (by omega)]; decide
        simp [hno]
      have hsum0 : Summable (fun k : ℕ => ‖gAux flat true b ξ s (2 ^ k)‖) := by
        rw [← summable_nat_add_iff 1]
        simp [hterm0]
      refine ⟨hsum0, ?_, ?_⟩
      · rw [(Summable.of_norm hsum0).tsum_eq_zero_add, pow_zero, gAux_one]
        simp [hterm0, gAuxEulerFac, hp]
      · simp only [hterm0, norm_zero, tsum_zero]
        exact mul_nonneg hM_nn (Real.rpow_nonneg hp_pos.le _)
    · -- Active prime (`p > 2` or `onlyOdd = false`)
      have hodd_ok : ∀ k : ℕ, 1 ≤ k → (if onlyOdd then Odd (p ^ k) else True) := by
        intro k hk
        cases onlyOdd
        · trivial
        · simp only [↓reduceIte, hodd_pow k hk]
          intro h2; exact hodd_skip ⟨rfl, h2⟩
      cases flat
      · -- `flat = false`: geometric series with ratio `q = ξ * p^{-s}`, `‖q‖ ≤ ρR R < 1`
        have hq_le : ‖ξ * (p : ℂ) ^ (-s)‖ ≤ ρR R :=
          norm_xi_mul_cpow_le_ρR hR hξ (by linarith [(σR_bounds hR false).2])
            (pR_le_of_not_dvd hall hp hnd)
        have hq_lt1 : ‖ξ * (p : ℂ) ^ (-s)‖ < 1 := hq_le.trans_lt (ρR_bounds hR).2
        have hterm : ∀ k : ℕ, gAux false onlyOdd b ξ s (p ^ (k + 1)) =
            ((if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 : ℝ) : ℂ) *
              (ξ * (p : ℂ) ^ (-s)) ^ (k + 1) := by
          intro k
          unfold gAux
          rw [ite_eq_right (pow_ne_zero _ hp.ne_zero)]
          have hc : Nat.Coprime (p ^ (k + 1)) (Int.natAbs b) ∧ (if false = true then Squarefree (p ^ (k + 1)) else True) ∧
              (if onlyOdd then Odd (p ^ (k + 1)) else True) :=
            ⟨(hcop_iff (k + 1) (by omega)).mpr hnd, by simp, hodd_ok (k + 1) (by omega)⟩
          rw [ite_eq_left hc, rho_prime_pow hp (by omega), hcf_pow, hpow_cp, mul_pow]
          ring
        have hgeom_n : Summable (fun k : ℕ => ‖ξ * (p : ℂ) ^ (-s)‖ ^ k) :=
          summable_geometric_of_lt_one (norm_nonneg _) hq_lt1
        have hsum_shift : Summable (fun k : ℕ => ‖gAux false onlyOdd b ξ s (p ^ (k + 1))‖) := by
          have h1 : Summable (fun k : ℕ => ‖ξ * (p : ℂ) ^ (-s)‖ ^ (k + 1)) :=
            (summable_nat_add_iff 1).mpr hgeom_n
          refine (h1.mul_left (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)).congr fun k => ?_
          rw [hterm k]
          conv_rhs => rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrho_nn, norm_pow]
        have hsum_all : Summable (fun k : ℕ => ‖gAux false onlyOdd b ξ s (p ^ k)‖) :=
          (summable_nat_add_iff 1).mp hsum_shift
        refine ⟨hsum_all, ?_, ?_⟩
        · rw [(Summable.of_norm hsum_all).tsum_eq_zero_add, pow_zero, gAux_one]
          have hgeom_c : (∑' k : ℕ, (ξ * (p : ℂ) ^ (-s)) ^ (k + 1)) =
              (ξ * (p : ℂ) ^ (-s)) / (1 - ξ * (p : ℂ) ^ (-s)) := by
            have h1 : (fun k : ℕ => (ξ * (p : ℂ) ^ (-s)) ^ (k + 1)) =
                fun k : ℕ => (ξ * (p : ℂ) ^ (-s)) * (ξ * (p : ℂ) ^ (-s)) ^ k := by
              ext k; rw [pow_succ']
            rw [h1, tsum_mul_left, tsum_geometric_of_norm_lt_one hq_lt1, div_eq_mul_inv]
          have htsum_eq : (∑' k : ℕ, gAux false onlyOdd b ξ s (p ^ (k + 1))) =
              ((if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 : ℝ) : ℂ) *
                ((ξ * (p : ℂ) ^ (-s)) / (1 - ξ * (p : ℂ) ^ (-s))) := by
            simp_rw [hterm]; rw [tsum_mul_left, hgeom_c]
          rw [htsum_eq]
          conv_rhs => unfold gAuxEulerFac; rw [ite_eq_left ⟨hp, hnd⟩]
          by_cases hp2_eq : p = 2
          · subst hp2_eq
            have ho : onlyOdd = false := by
              cases onlyOdd
              · rfl
              · exact False.elim (hodd_skip ⟨rfl, rfl⟩)
            subst ho
            simp only [lt_self_iff_false, ↓reduceIte, ofReal_one, one_mul, Bool.false_eq_true,
              Nat.cast_ofNat]
            have hq2 : ‖ξ * (2 : ℂ) ^ (-s)‖ < 1 := by simpa using hq_lt1
            have hden : (1 : ℂ) - ξ * (2 : ℂ) ^ (-s) ≠ 0 := by
              intro h0
              have := sub_eq_zero.mp h0
              rw [← this, norm_one] at hq2; linarith
            field_simp [hden]; ring
          · have hp_gt2 : 2 < p := by have := hp.two_le; omega
            simp only [hp2_eq, ↓reduceIte, hp_gt2, Bool.false_eq_true]
            push_cast; ring
        · have htsum_n : (∑' k : ℕ, ‖gAux false onlyOdd b ξ s (p ^ (k + 1))‖) =
              (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) *
                (‖ξ * (p : ℂ) ^ (-s)‖ / (1 - ‖ξ * (p : ℂ) ^ (-s)‖)) := by
            have hcongr : (fun k : ℕ => ‖gAux false onlyOdd b ξ s (p ^ (k + 1))‖) =
                fun k : ℕ => (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) *
                  (‖ξ * (p : ℂ) ^ (-s)‖ * ‖ξ * (p : ℂ) ^ (-s)‖ ^ k) := by
              ext k
              rw [hterm k, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrho_nn, norm_pow, pow_succ']
            rw [hcongr, tsum_mul_left, tsum_mul_left,
              tsum_geometric_of_lt_one (norm_nonneg _) hq_lt1, ← div_eq_mul_inv]
          rw [htsum_n]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hden : 1 - ρR R ≤ 1 - ‖ξ * (p : ℂ) ^ (-s)‖ := by linarith
          have hnum : ‖ξ * (p : ℂ) ^ (-s)‖ ≤ rad R false * (p : ℝ) ^ (-s.re) := by
            rw [norm_mul, hu_norm]; exact mul_le_mul_of_nonneg_right hξ (Real.rpow_nonneg hp_pos.le _)
          have hdiv : ‖ξ * (p : ℂ) ^ (-s)‖ / (1 - ‖ξ * (p : ℂ) ^ (-s)‖) ≤
              rad R false * (p : ℝ) ^ (-s.re) / (1 - ρR R) :=
            div_le_div₀ (mul_nonneg (rad_pos hR false).le (Real.rpow_nonneg hp_pos.le _))
              hnum (by linarith [(ρR_bounds hR).2]) hden
          calc _ ≤ 2 * (rad R false * (p : ℝ) ^ (-s.re) / (1 - ρR R)) :=
                mul_le_mul hrho_le2 hdiv (by positivity) (by norm_num)
            _ = 2 * rad R false / (1 - ρR R) * (p : ℝ) ^ (-s.re) := by ring
      · -- `flat = true`: only `k = 0, 1` are nonzero (`Squarefree (p^k) ↔ k ≤ 1`)
        have hterm_ge2 : ∀ k : ℕ, gAux true onlyOdd b ξ s (p ^ (k + 2)) = 0 := by
          intro k
          unfold gAux
          rw [ite_eq_right (pow_ne_zero _ hp.ne_zero)]
          have hnsq : ¬ Squarefree (p ^ (k + 2)) := by
            intro hsq
            have hdvd : p * p ∣ p ^ (k + 2) := by
              rw [← sq]; exact pow_dvd_pow p (by omega)
            exact hp.not_isUnit (hsq p hdvd)
          simp [hnsq]
        have hterm1 : gAux true onlyOdd b ξ s (p ^ 1) =
            ((if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 : ℝ) : ℂ) * (ξ * (p : ℂ) ^ (-s)) := by
          unfold gAux
          rw [ite_eq_right (pow_ne_zero _ hp.ne_zero)]
          have hc : Nat.Coprime (p ^ 1) (Int.natAbs b) ∧ (if true = true then Squarefree (p ^ 1) else True) ∧
              (if onlyOdd then Odd (p ^ 1) else True) :=
            ⟨(hcop_iff 1 le_rfl).mpr hnd, by simpa using hp.squarefree, hodd_ok 1 le_rfl⟩
          rw [ite_eq_left hc, rho_prime_pow hp le_rfl, hcf_pow, hpow_cp, pow_one, pow_one]
          ring
        have hsum_all : Summable (fun k : ℕ => ‖gAux true onlyOdd b ξ s (p ^ k)‖) := by
          rw [← summable_nat_add_iff 2]
          simp [hterm_ge2]
        refine ⟨hsum_all, ?_, ?_⟩
        · rw [(Summable.of_norm hsum_all).tsum_eq_zero_add,
            ((summable_nat_add_iff 1).mpr (Summable.of_norm hsum_all)).tsum_eq_zero_add,
            pow_zero, gAux_one]
          have htail0 : (∑' k : ℕ, gAux true onlyOdd b ξ s (p ^ (k + 1 + 1))) = 0 := by
            simp [hterm_ge2]
          rw [htail0, add_zero, hterm1]
          conv_rhs => unfold gAuxEulerFac; rw [ite_eq_left ⟨hp, hnd⟩]
          by_cases hp2_eq : p = 2
          · subst hp2_eq
            have ho : onlyOdd = false := by
              cases onlyOdd
              · rfl
              · exact False.elim (hodd_skip ⟨rfl, rfl⟩)
            subst ho
            simp only [lt_self_iff_false, ↓reduceIte, ofReal_one, one_mul, Bool.false_eq_true,
              Nat.cast_ofNat]
          · have hp_gt2 : 2 < p := by have := hp.two_le; omega
            simp only [hp2_eq, ↓reduceIte, hp_gt2]
            push_cast; ring
        · rw [((summable_nat_add_iff 1).mpr hsum_all).tsum_eq_zero_add]
          have htail0 : (∑' k : ℕ, ‖gAux true onlyOdd b ξ s (p ^ (k + 1 + 1))‖) = 0 := by
            simp [hterm_ge2]
          rw [htail0, add_zero, hterm1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrho_nn,
            norm_mul, hu_norm]
          simp only [↓reduceIte]
          calc _ ≤ 2 * (rad R true * (p : ℝ) ^ (-s.re)) :=
                mul_le_mul hrho_le2 (mul_le_mul_of_nonneg_right hξ (Real.rpow_nonneg hp_pos.le _))
                  (by positivity) (by norm_num)
            _ = 2 * rad R true * (p : ℝ) ^ (-s.re) := by ring
  · -- Ramified prime `p ∣ b`: all `k ≥ 1` vanish!
    have hdvd : (p : ℤ) ∣ b := not_not.mp hnd
    have hterm0 : ∀ k : ℕ, gAux flat onlyOdd b ξ s (p ^ (k + 1)) = 0 := by
      intro k
      unfold gAux
      rw [ite_eq_right (pow_ne_zero _ hp.ne_zero)]
      have hnc : ¬ Nat.Coprime (p ^ (k + 1)) (Int.natAbs b) := by
        rw [hcop_iff (k + 1) (by omega)]; exact not_not.mpr hdvd
      simp [hnc]
    have hsum0 : Summable (fun k : ℕ => ‖gAux flat onlyOdd b ξ s (p ^ k)‖) := by
      rw [← summable_nat_add_iff 1]
      simp [hterm0]
    refine ⟨hsum0, ?_, ?_⟩
    · rw [(Summable.of_norm hsum0).tsum_eq_zero_add, pow_zero, gAux_one]
      simp [hterm0, gAuxEulerFac, hnd]
    · simp only [hterm0, norm_zero, tsum_zero]
      exact mul_nonneg hM_nn (Real.rpow_nonneg hp_pos.le _)

/-- Absolute summability and Euler product limit for `gAux`. -/
private lemma gAux_euler_limit {R : ℝ} (hR : 0 < R) (flat onlyOdd : Bool) {b : ℤ}
    (hall : allowed R flat b) {ξ s : ℂ} (hξ : ‖ξ‖ ≤ rad R flat) (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖gAux flat onlyOdd b ξ s n‖) ∧
    Filter.Tendsto
      (fun Y : ℕ => ∏ p ∈ (Finset.range Y).filter Nat.Prime, gAuxEulerFac flat onlyOdd b ξ s p)
      Filter.atTop (nhds (∑' n : ℕ, gAux flat onlyOdd b ξ s n)) := by
  have hM_nn : 0 ≤ (if flat then 2 * rad R flat else 2 * rad R flat / (1 - ρR R)) := by
    have hrad := rad_pos hR flat
    cases flat
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact div_nonneg (by linarith) (by linarith [(ρR_bounds hR).2])
    · simp only [↓reduceIte]; linarith
  have htail_sum : Summable (fun p : ℕ =>
      if Nat.Prime p then ∑' k : ℕ, ‖gAux flat onlyOdd b ξ s (p ^ (k + 1))‖ else 0) := by
    have hmaj : Summable (fun p : ℕ =>
        (if flat then 2 * rad R flat else 2 * rad R flat / (1 - ρR R)) * (p : ℝ) ^ (-s.re)) :=
      ((Real.summable_nat_rpow_inv.mpr hs).congr fun p => by
        rw [Real.rpow_neg (Nat.cast_nonneg p), inv_eq_one_div]).mul_left _
    refine Summable.of_nonneg_of_le (fun p => by
      split_ifs
      · exact tsum_nonneg fun _ => norm_nonneg _
      · exact le_rfl) (fun p => ?_) hmaj
    by_cases hp : Nat.Prime p
    · rw [ite_eq_left hp]
      exact (gAux_prime_pow_sum hR flat onlyOdd hall hξ hs hp).2.2
    · rw [ite_eq_right hp]
      exact mul_nonneg hM_nn (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  have hmain := multiplicative_euler_product
    (gAux_zero flat onlyOdd b ξ s) (gAux_one flat onlyOdd b ξ s)
    (fun m n h => gAux_mul flat onlyOdd b ξ s h)
    (fun p hp => (gAux_prime_pow_sum hR flat onlyOdd hall hξ hs hp).1)
    htail_sum
  refine ⟨hmain.1, hmain.2.congr fun Y => Finset.prod_congr rfl fun p hp => ?_⟩
  exact (gAux_prime_pow_sum hR flat onlyOdd hall hξ hs (Finset.mem_filter.mp hp).2).2.1

/-- Absolute summability of `coeff flat b ξ n * n^{-s}` and exact Euler product identity
`(∑' n, coeff flat b ξ n * n^{-s}) = zetaPow ξ s * H_total flat b ξ s` for `Re s > 1`. -/
theorem dirichletSeries_eq_zetaPow_mul_H {R : ℝ} (hR : 0 < R) (flat : Bool) {b : ℤ} (hb : b ≠ 0)
    (hall : allowed R flat b) {ξ s : ℂ} (hξ : ‖ξ‖ ≤ rad R flat) (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖coeff flat b ξ n * (n : ℂ) ^ (-s)‖) ∧
    (∑' n : ℕ, coeff flat b ξ n * (n : ℂ) ^ (-s)) = zetaPow ξ s * H_total flat b ξ s := by
  -- Express `coeff flat b ξ n * n^{-s}` via `gAux`
  have hcoeff_even : Even b → ∀ n : ℕ, coeff flat b ξ n * (n : ℂ) ^ (-s) = gAux flat false b ξ s n := by
    intro hev n
    unfold coeff gAux rflat rfun
    by_cases hn : n = 0
    · simp [hn]
    · rw [ite_eq_right hn, ite_eq_right hn]
      have hevn : Even (b * (n : ℤ)) := hev.mul_right _
      cases flat
      · simp only [Bool.false_eq_true, ↓reduceIte, hevn, and_true]
        split_ifs <;> simp
      · simp only [↓reduceIte, hevn, and_true]
        split_ifs <;> simp_all
  have hcoeff_odd : ¬ Even b → ∀ n : ℕ,
      coeff flat b ξ n * (n : ℂ) ^ (-s) = gAux flat false b ξ s n - gAux flat true b ξ s n := by
    intro hneven n
    unfold coeff gAux rflat rfun
    by_cases hn : n = 0
    · simp [hn]
    · rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right hn]
      have hev_iff : Even (b * (n : ℤ)) ↔ Even n := by
        rw [Int.even_mul, or_iff_right hneven, Int.even_natCast]
      by_cases hodd : Odd n
      · have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
        cases flat <;> simp [hev_iff, hodd, hne]
      · have hev : Even n := Nat.not_odd_iff_even.mp hodd
        cases flat <;> simp [hev_iff, hodd, hev] <;> split_ifs <;> simp_all
  obtain ⟨hs_f, hlim_f⟩ := gAux_euler_limit hR flat false hall hξ hs
  obtain ⟨hs_t, hlim_t⟩ := gAux_euler_limit hR flat true hall hξ hs
  -- Step 1: Absolute summability
  have hsum_coeff : Summable (fun n : ℕ => ‖coeff flat b ξ n * (n : ℂ) ^ (-s)‖) := by
    by_cases hev : Even b
    · exact hs_f.congr fun n => by rw [hcoeff_even hev n]
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hs_f.add hs_t)
      rw [hcoeff_odd hev n]
      exact norm_sub_le _ _
  refine ⟨hsum_coeff, ?_⟩
  -- Step 2: Partial product limit for `zetaPow ξ s * H_total flat b ξ s`
  have hzeta_lim : Filter.Tendsto
      (fun Y : ℕ => ∏ p ∈ (Finset.range Y).filter Nat.Prime,
        Complex.exp (-ξ * Complex.log (1 - (p : ℂ) ^ (-s))))
      Filter.atTop (nhds (zetaPow ξ s)) := by
    rw [zetaPow_eq_exp_primeLogSum ξ hs]
    have hsum_z : Summable (fun p : ℕ => ξ * (if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-s)) else 0)) :=
      (summable_primeLogSum hs).mul_left ξ
    have hprod_z : HasProd (fun p : ℕ =>
        Complex.exp (ξ * (if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-s)) else 0)))
        (Complex.exp (ξ * primeLogSum s)) := by
      have h1 := hsum_z.hasSum.cexp
      have h2 : (∑' p : ℕ, ξ * (if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-s)) else 0)) =
          ξ * primeLogSum s := tsum_mul_left
      rwa [h2] at h1
    have hrange : Filter.Tendsto Finset.range Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun t =>
        ⟨t.sup id + 1, fun n hn x hx => Finset.mem_range.mpr (by
          have hle := Finset.le_sup (f := id) hx; dsimp only [id_eq] at hle; omega)⟩
    refine (hprod_z.comp hrange).congr fun Y => ?_
    dsimp only [Function.comp_def]
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range Y) Nat.Prime]
    have hnot : ∏ p ∈ (Finset.range Y).filter (fun p => ¬ Nat.Prime p),
        Complex.exp (ξ * (if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-s)) else 0)) = 1 :=
      Finset.prod_eq_one fun p hp => by simp [(Finset.mem_filter.mp hp).2]
    rw [hnot, mul_one]
    refine Finset.prod_congr rfl fun p hp => by
      simp only [(Finset.mem_filter.mp hp).2, ↓reduceIte]; congr 1; ring
  obtain ⟨_, _, hHunr⟩ := H_unr_holomorphic_and_bounded R hR flat
  have hHunr_lim : Filter.Tendsto
      (fun Y : ℕ => ∏ p ∈ (Finset.range Y).filter Nat.Prime, hFacUnr flat b ξ s p)
      Filter.atTop (nhds (H_unr flat b ξ s)) := by
    have hmult := ((hHunr b ξ hall hξ).2 s (by linarith [(σR_bounds hR flat).2])).1
    have hrange : Filter.Tendsto Finset.range Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun t =>
        ⟨t.sup id + 1, fun n hn x hx => Finset.mem_range.mpr (by
          have hle := Finset.le_sup (f := id) hx; dsimp only [id_eq] at hle; omega)⟩
    refine (hmult.hasProd.comp hrange).congr fun Y => ?_
    dsimp only [Function.comp_def]
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range Y) Nat.Prime]
    have hnot : ∏ p ∈ (Finset.range Y).filter (fun p => ¬ Nat.Prime p), hFacUnr flat b ξ s p = 1 :=
      Finset.prod_eq_one fun p hp => by
        unfold hFacUnr; exact ite_eq_right (fun h => (Finset.mem_filter.mp hp).2 h.1)
    rw [hnot, mul_one]
  -- Multiply `zetaPow` finite product by `H_total = ξ^varpi * H_unr * H_ram` finite product
  have hRHS_lim : Filter.Tendsto
      (fun Y : ℕ => (∏ p ∈ (Finset.range Y).filter Nat.Prime,
        Complex.exp (-ξ * Complex.log (1 - (p : ℂ) ^ (-s)))) *
        (ξ ^ (if Even b then 0 else 1) * ((∏ p ∈ (Finset.range Y).filter Nat.Prime, hFacUnr flat b ξ s p) * H_ram b ξ s)))
      Filter.atTop (nhds (zetaPow ξ s * H_total flat b ξ s)) :=
    hzeta_lim.mul (tendsto_const_nhds.mul (hHunr_lim.mul tendsto_const_nhds))
  -- Compare limits at `Y > max 2 b.natAbs`
  by_cases hev : Even b
  · have hLHS_eq : (∑' n : ℕ, coeff flat b ξ n * (n : ℂ) ^ (-s)) = ∑' n : ℕ, gAux flat false b ξ s n :=
      tsum_congr (hcoeff_even hev)
    rw [hLHS_eq]
    refine tendsto_nhds_unique hlim_f (hRHS_lim.congr' ?_)
    filter_upwards [Filter.eventually_gt_atTop (max 2 (Int.natAbs b))] with Y hY
    have hRam_eq : H_ram b ξ s =
        ∏ p ∈ (Finset.range Y).filter Nat.Prime,
          if (p : ℤ) ∣ b then Complex.exp (ξ * Complex.log (1 - (p : ℂ) ^ (-s))) else 1 := by
      unfold H_ram L_ram
      rw [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_filter]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors, Int.natCast_dvd]
      constructor
      · rintro ⟨hpr, hdvd, _⟩
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hdvd
        exact ⟨⟨by omega, hpr⟩, hdvd⟩
      · rintro ⟨⟨_, hpr⟩, hdvd⟩
        exact ⟨hpr, hdvd, Int.natAbs_ne_zero.mpr hb⟩
    rw [hRam_eq, ite_eq_left hev, pow_zero, one_mul, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpr := (Finset.mem_filter.mp hp).2
    by_cases hdvd : (p : ℤ) ∣ b
    · unfold hFacUnr gAuxEulerFac
      simp only [hdvd, not_true_eq_false, and_false, ↓reduceIte, one_mul]
      rw [← Complex.exp_add]
      have : -ξ * Complex.log (1 - (p : ℂ) ^ (-s)) + ξ * Complex.log (1 - (p : ℂ) ^ (-s)) = 0 := by ring
      rw [this, Complex.exp_zero]
    · have hp2_ne : p ≠ 2 := by
        intro h2; subst h2; exact hdvd (even_iff_two_dvd.mp hev)
      unfold hFacUnr gAuxEulerFac
      simp only [hpr, hdvd, not_false_eq_true, and_self, ↓reduceIte, mul_one, hp2_ne]
      rw [← mul_assoc, ← Complex.exp_add]
      have : -ξ * Complex.log (1 - (p : ℂ) ^ (-s)) + ξ * Complex.log (1 - (p : ℂ) ^ (-s)) = 0 := by ring
      rw [this, Complex.exp_zero, one_mul]
  · have hLHS_eq : (∑' n : ℕ, coeff flat b ξ n * (n : ℂ) ^ (-s)) =
        (∑' n : ℕ, gAux flat false b ξ s n) - ∑' n : ℕ, gAux flat true b ξ s n := by
      rw [← (Summable.of_norm hs_f).tsum_sub (Summable.of_norm hs_t)]
      exact tsum_congr (hcoeff_odd hev)
    rw [hLHS_eq]
    have hLHS_lim := hlim_f.sub hlim_t
    refine tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' ?_)
    filter_upwards [Filter.eventually_gt_atTop (max 2 (Int.natAbs b))] with Y hY
    have h2_mem : 2 ∈ (Finset.range Y).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
    have h2_ndvd : ¬ ((2 : ℤ) ∣ b) := fun h => hev (even_iff_two_dvd.mpr h)
    have hRam_eq : H_ram b ξ s =
        ∏ p ∈ (Finset.range Y).filter Nat.Prime,
          if (p : ℤ) ∣ b then Complex.exp (ξ * Complex.log (1 - (p : ℂ) ^ (-s))) else 1 := by
      unfold H_ram L_ram
      rw [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_filter]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors, Int.natCast_dvd]
      constructor
      · rintro ⟨hpr, hdvd, _⟩
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hdvd
        exact ⟨⟨by omega, hpr⟩, hdvd⟩
      · rintro ⟨⟨_, hpr⟩, hdvd⟩
        exact ⟨hpr, hdvd, Int.natAbs_ne_zero.mpr hb⟩
    -- Factor out `p = 2` from both sides!
    rw [hRam_eq, ite_eq_right hev, pow_one]
    have hRHS_comb :
        (∏ p ∈ (Finset.range Y).filter Nat.Prime, Complex.exp (-ξ * Complex.log (1 - (p : ℂ) ^ (-s)))) *
          (ξ * ((∏ p ∈ (Finset.range Y).filter Nat.Prime, hFacUnr flat b ξ s p) *
            ∏ p ∈ (Finset.range Y).filter Nat.Prime,
              if (p : ℤ) ∣ b then Complex.exp (ξ * Complex.log (1 - (p : ℂ) ^ (-s))) else 1)) =
        ξ * ∏ p ∈ (Finset.range Y).filter Nat.Prime,
          (Complex.exp (-ξ * Complex.log (1 - (p : ℂ) ^ (-s))) *
            (hFacUnr flat b ξ s p *
              if (p : ℤ) ∣ b then Complex.exp (ξ * Complex.log (1 - (p : ℂ) ^ (-s))) else 1)) := by
      rw [← Finset.prod_mul_distrib, mul_left_comm (∏ p ∈ (Finset.range Y).filter Nat.Prime, _),
        ← Finset.prod_mul_distrib]
    rw [hRHS_comb]
    rw [← Finset.mul_prod_erase _ _ h2_mem, ← Finset.mul_prod_erase _ _ h2_mem,
      ← Finset.mul_prod_erase _ _ h2_mem]
    -- The `erase 2` products are IDENTICAL across all three!
    have herase_ft : (∏ p ∈ ((Finset.range Y).filter Nat.Prime).erase 2, gAuxEulerFac flat true b ξ s p) =
        ∏ p ∈ ((Finset.range Y).filter Nat.Prime).erase 2, gAuxEulerFac flat false b ξ s p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
      unfold gAuxEulerFac; simp [hp2]
    have herase_rhs : (∏ p ∈ ((Finset.range Y).filter Nat.Prime).erase 2,
        (Complex.exp (-ξ * Complex.log (1 - (p : ℂ) ^ (-s))) *
          (hFacUnr flat b ξ s p *
            if (p : ℤ) ∣ b then Complex.exp (ξ * Complex.log (1 - (p : ℂ) ^ (-s))) else 1))) =
        ∏ p ∈ ((Finset.range Y).filter Nat.Prime).erase 2, gAuxEulerFac flat false b ξ s p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
      have hpr := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
      by_cases hdvd : (p : ℤ) ∣ b
      · unfold hFacUnr gAuxEulerFac
        simp only [hdvd, not_true_eq_false, and_false, ↓reduceIte, one_mul]
        rw [← Complex.exp_add]
        have : -ξ * Complex.log (1 - (p : ℂ) ^ (-s)) + ξ * Complex.log (1 - (p : ℂ) ^ (-s)) = 0 := by ring
        rw [this, Complex.exp_zero]
      · unfold hFacUnr gAuxEulerFac
        simp only [hpr, hdvd, not_false_eq_true, and_self, ↓reduceIte, mul_one, hp2]
        rw [← mul_assoc, ← Complex.exp_add]
        have : -ξ * Complex.log (1 - (p : ℂ) ^ (-s)) + ξ * Complex.log (1 - (p : ℂ) ^ (-s)) = 0 := by ring
        rw [this, Complex.exp_zero, one_mul]
    rw [herase_ft, herase_rhs, ← mul_assoc, ← sub_mul]
    congr 1
    -- Match the `p = 2` factor!
    unfold hFacUnr gAuxEulerFac
    push_cast
    simp only [Nat.prime_two, h2_ndvd, not_false_eq_true, and_self, ↓reduceIte, mul_one]
    have hexp_cancel : Complex.exp (-ξ * Complex.log (1 - (2 : ℂ) ^ (-s))) *
        Complex.exp (ξ * Complex.log (1 - (2 : ℂ) ^ (-s))) = 1 := by
      rw [← Complex.exp_add]
      have : -ξ * Complex.log (1 - (2 : ℂ) ^ (-s)) + ξ * Complex.log (1 - (2 : ℂ) ^ (-s)) = 0 := by ring
      rw [this, Complex.exp_zero]
    rw [← mul_assoc (Complex.exp (-ξ * Complex.log (1 - (2 : ℂ) ^ (-s)))), hexp_cancel, one_mul]
    cases flat
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hq_lt1 : ‖ξ * (2 : ℂ) ^ (-s)‖ < 1 := by
        have h := (norm_xi_mul_cpow_le_ρR hR hξ (by linarith [(σR_bounds hR false).2])
          (pR_le_of_not_dvd hall Nat.prime_two h2_ndvd)).trans_lt (ρR_bounds hR).2
        simpa using h
      have hden : (1 : ℂ) - ξ * (2 : ℂ) ^ (-s) ≠ 0 := by
        intro h0
        have := sub_eq_zero.mp h0
        rw [← this, norm_one] at hq_lt1; linarith
      field_simp [hden]
      ring
    · simp only [↓reduceIte]; ring

end
end KcOmegaSD
