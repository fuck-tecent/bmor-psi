import Conjectures.Goldbach.Ogp12SmallPrimes.Product

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset Filter Topology
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (dirWeight dirWeight_abel firstTerms firstTerms_range abel_limit prime_range abel_extract zetaEuler_limit log_large)
noncomputable section

lemma movingLog_error (δ : ℕ) {s : ℝ} (hs : 1 < s) (p : ℕ) :
    |movingLog δ s p - dirWeight s p * logFactor δ p| ≤ 12 * (1 / (p : ℝ) ^ 2) := by
  by_cases hp : p = 0
  · simp [hp, movingLog, logFactor, Nat.not_prime_zero]
  have hd := dirWeight_abel.1 s hs p (Nat.pos_of_ne_zero hp)
  have ht := movingLog_remainder δ le_rfl p (s := 1)
  simp only [movingLog, movingFactor_one, dirWeight, sub_self, mul_zero, Real.exp_zero, one_mul] at ht
  have h1 : |dirWeight s p * (logFactor δ p + signedRecip δ p)| ≤ 6 * (1 / (p : ℝ) ^ 2) := by
    rw [abs_mul, abs_of_nonneg hd.1]; exact (mul_le_of_le_one_left (abs_nonneg _) hd.2.1).trans ht
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_sub _ _).trans
    ((add_le_add (movingLog_remainder δ hs.le p) h1).trans_eq (by ring)))
  ring

lemma movingLog_cont (δ : ℕ) (p : ℕ) : ContinuousAt (fun s => movingLog δ s p) 1 := by
  by_cases hp : p.Prime
  · have h1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
    have h0 : (0 : ℝ) < p := by linarith
    simp only [movingLog, ite_eq_left hp]
    apply ContinuousAt.log _ (by rw [movingFactor_one]; exact (factor_pos δ hp).ne')
    have hd : 1 - 1 / (p : ℝ) ^ (1 : ℝ) ≠ 0 := by
      rw [Real.rpow_one]; exact (sub_pos.mpr ((div_lt_iff₀ h0).mpr (by linarith))).ne'
    unfold movingFactor rootEuler
    refine ContinuousAt.div (f := fun s : ℝ => 1 - (roots δ p).card / (p : ℝ) ^ s)
      (g := fun s : ℝ => 1 - 1 / (p : ℝ) ^ s) ?_ ?_ hd <;> fun_prop (disch := positivity)
  · simp [movingLog, hp, continuousAt_const]

set_option maxHeartbeats 800000 in
theorem movingLog_limit {δ : ℕ} (hδ : 0 < δ) : Tendsto (fun r : ℝ × ℕ =>
    ∏ p ∈ Nat.primesBelow (r.2 + 1), movingFactor δ r.1 p)
    ((𝓝[>] 1) ×ˢ atTop) (𝓝 (psi δ 1)) := by
  let F := fun (r : ℝ × ℕ) (p : ℕ) => if p ∈ Icc 1 r.2 then
    movingLog δ r.1 p - dirWeight r.1 p * logFactor δ p else 0
  have hfst : Tendsto (@Prod.fst ℝ ℕ) ((𝓝[>] 1) ×ˢ atTop) (𝓝[>] 1) := tendsto_fst
  have hsnd : Tendsto (@Prod.snd ℝ ℕ) ((𝓝[>] 1) ×ˢ atTop) atTop := tendsto_snd
  have hv : ∀ᶠ r : ℝ × ℕ in (𝓝[>] 1) ×ˢ atTop, 1 < r.1 := hfst.eventually self_mem_nhdsWithin
  have hb := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left 12
  have ht : Tendsto (fun r => ∑' p, F r p) ((𝓝[>] 1) ×ˢ atTop) (𝓝 0) := by
    rw [← tsum_zero (β := ℕ) (α := ℝ)]
    refine tendsto_tsum_of_dominated_convergence hb (fun p => ?_) ?_
    · by_cases hp : p = 0
      · simp [F, hp]
      have he : movingLog δ 1 p - 1 * logFactor δ p = 0 := by simp [movingLog, movingFactor_one, logFactor]
      rw [← he]
      refine (((movingLog_cont δ p).continuousWithinAt.tendsto.comp hfst).sub
        (((dirWeight_abel.2 p (Nat.pos_of_ne_zero hp)).comp hfst).mul_const (logFactor δ p))).congr' ?_
      filter_upwards [hsnd.eventually (eventually_ge_atTop p)] with r hr
      exact (ite_eq_left (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hp, hr⟩)).symm
    · filter_upwards [hv] with r hr
      intro p
      unfold F; split
      · rw [Real.norm_eq_abs]; exact movingLog_error δ hr p
      · rw [norm_zero]; positivity
  obtain ⟨b, hlim⟩ := logFactor_limit hδ
  have h0 : logFactor δ 0 = 0 := by simp [logFactor, Nat.not_prime_zero]
  have hl := abel_limit (f := logFactor δ) (hlim.congr (fun N => (firstTerms_range h0 N).symm)) dirWeight_abel
  have he (s : ℝ) (hs : 1 ≤ s) (N : ℕ) :
      Real.exp (firstTerms (movingLog δ s) N) = ∏ p ∈ Nat.primesBelow (N + 1), movingFactor δ s p := by
    rw [firstTerms_range (by simp [movingLog, Nat.not_prime_zero]), Real.exp_sum, Nat.primesBelow_eq_filter_range, prod_filter]
    refine prod_congr rfl fun p _ => ?_
    by_cases hp : p.Prime
    · simp [movingLog, hp, Real.exp_log (movingFactor_pos δ hp hs)]
    · simp [movingLog, hp]
  have hpsi : Real.exp b = psi δ 1 := by
    refine tendsto_nhds_unique hlim.rexp ((psi_one hδ).congr fun N => ?_)
    rw [← firstTerms_range h0, trunc, ← prime_range, ← Nat.primesBelow_eq_filter_range]
    have hm : movingLog δ 1 = logFactor δ := by funext p; simp [movingLog, movingFactor_one, logFactor]
    simpa only [hm, movingFactor_one] using (he 1 le_rfl N).symm
  rw [← hpsi, ← zero_add b]
  refine (ht.add hl).rexp.congr' ?_
  filter_upwards [hv] with r hr
  rw [tsum_eq_sum (s := Icc 1 r.2) (fun p hp => by simp only [F, ite_eq_right hp])]
  refine Eq.trans (congrArg Real.exp ?_) (he _ hr.le _)
  rw [firstTerms, firstTerms, ← sum_add_distrib]
  exact sum_congr rfl fun p hp => by simp only [F, ite_eq_left hp, sub_add_cancel]

lemma rootDeleted_pos (δ q : ℕ) : 0 < rootDeleted δ q 1 := by
  refine prod_pos fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have h1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp'.one_lt
  have hd : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p : ℝ))).mpr
    (by linarith))
  have ht := factor_pos δ hp'
  rw [factor, lt_div_iff₀ hd, zero_mul] at ht
  simpa [rootEuler] using ht

lemma rootDeleted_cont (δ q : ℕ) : ContinuousAt (rootDeleted δ q) 1 := by
  unfold rootDeleted
  refine tendsto_finsetProd _ fun p hp => ?_
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  change ContinuousAt (fun s => rootEuler δ s p) 1
  unfold rootEuler; fun_prop (disch := positivity)

theorem rootF_residue {δ : ℕ} (hδ : 0 < δ) {q : ℕ} (hq : 0 < q) :
    Tendsto (fun s : ℝ => rootF δ q s / (s - 1)) (𝓝[>] 1) (𝓝 (psi δ 1 / rootDeleted δ q 1)) := by
  have he : Tendsto (fun s : ℝ => rootF δ q s * rootDeleted δ q s * (∑' n : ℕ, 1 / (n : ℝ) ^ s))
      (𝓝[>] 1) (𝓝 (psi δ 1)) := by
    refine abel_extract (movingLog_limit hδ) fun s hs => ((rootEuler_limit δ hq hs).mul
      (zetaEuler_limit hs)).congr' ?_
    exact Eventually.of_forall fun N => by simp only [movingFactor, div_eq_mul_inv, prod_mul_distrib]
  have hd : Tendsto (rootDeleted δ q) (𝓝[>] 1) (𝓝 (rootDeleted δ q 1)) :=
    (rootDeleted_cont δ q).continuousWithinAt.tendsto
  have hZ := tendsto_sub_mul_tsum_nat_rpow
  have ht := (he.div (hd.mul hZ) (by simpa using (rootDeleted_pos δ q).ne'))
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [hd.eventually_ne (rootDeleted_pos δ q).ne', hZ.eventually_ne one_ne_zero] with s hq' hs
  have hz := (mul_ne_zero_iff.mp hs).2
  change rootF δ q s * rootDeleted δ q s * (∑' n : ℕ, 1 / (n : ℝ) ^ s) /
    (rootDeleted δ q s * ((s - 1) * (∑' n : ℕ, 1 / (n : ℝ) ^ s))) = _
  field_simp

theorem rootValue_zero {E : ℝ} (hE : 0 < E) (hM : MertensSaving E) {δ : ℕ} (hδ : 0 < δ) {q : ℕ} (hq : 0 < q) : rootValue δ q 0 = 0 := by
  have ht : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (1 : ℝ)) (𝓝 1)).sub_const 1
  have he := (rootF_residue hδ hq).mul ht
  rw [mul_zero] at he
  refine tendsto_nhds_unique (rootF_value hE hM hδ hq) (he.congr' ?_)
  filter_upwards [show ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s from self_mem_nhdsWithin] with s hs
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr hs.ne')

theorem rootValue_one {E : ℝ} (hE : 0 < E) (hM : MertensSaving E) {δ : ℕ} (hδ : 0 < δ) {q : ℕ} (hq : 0 < q) : -rootValue δ q 1 = psi δ 1 / rootDeleted δ q 1 := by
  have he := (rootF_slope hE hM hδ hq).neg
  simp only [rootValue_zero hE hM hδ hq, zero_sub, neg_div, neg_neg] at he
  exact tendsto_nhds_unique he (rootF_residue hδ hq)

lemma rootDeleted_totient (δ : ℕ) {q : ℕ} (hq : 0 < q) :
    rootDeleted δ q 1 = omitted δ q * (q.totient / (q : ℝ)) := by
  have ht := congrArg (fun t : ℚ => (t : ℝ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at ht
  have h0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [ht, mul_div_cancel_left₀ _ h0.ne', rootDeleted, omitted, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have h1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Nat.prime_of_mem_primeFactors hp).one_lt
  have hd : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p : ℝ))).mpr
    (by linarith))
  rw [rootEuler, Real.rpow_one, factor, ← one_div, div_mul_cancel₀ _ hd.ne']

lemma psi_formula {δ q : ℕ} (hδ : 0 < δ) (hq : 1 ≤ q) :
    psi δ q = psi δ 1 / omitted δ q := by
  have hpos : 0 < omitted δ q := prod_pos fun _ hp => factor_pos δ (Nat.prime_of_mem_primeFactors hp)
  have ht : Tendsto (trunc δ q) atTop (𝓝 (psi δ 1 / omitted δ q)) := by
    refine ((psi_one hδ).div_const _).congr' ?_
    exact (deletion δ hq).mono fun _ he => (div_eq_iff hpos.ne').mpr he.symm
  exact ht.limUnder_eq

theorem rootValue_normalizer {E : ℝ} (hE : 0 < E) (hM : MertensSaving E)
    {δ q : ℕ} (hδ : 0 < δ) (hq : 0 < q) : -rootValue δ (2 * q) 1 = normalizer δ q := by
  have he : rootDeleted δ (2 * q) 1 = rootDeleted δ q 1 / (parityScale δ q : ℝ) := by
    rw [rootDeleted, rootDeleted, Nat.primeFactors_mul (by decide : 2 ≠ 0) hq.ne',
      Nat.prime_two.primeFactors, singleton_union, parityScale]
    by_cases ho : Odd q
    · have hn : 2 ∉ q.primeFactors := fun h => Nat.prime_two.coprime_iff_not_dvd.mp
        (Nat.coprime_two_left.mpr ho) (Nat.dvd_of_mem_primeFactors h)
      rw [prod_insert hn, rootEuler, Real.rpow_one, roots_two]
      by_cases hd : Odd δ <;> simp [ho, hd]; ring
    · have hm : 2 ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
        by rw [Nat.odd_iff] at ho; omega, hq.ne'⟩
      rw [insert_eq_of_mem hm]; simp [ho]
  rw [rootValue_one hE hM hδ (by positivity), he, rootDeleted_totient δ hq, normalizer,
    psi_formula hδ hq]
  simp only [div_eq_mul_inv, inv_inv, mul_inv_rev]
  ring

lemma rootValue_range {E : ℝ} (hE : 0 ≤ E) (hM : MertensSaving (E + 1)) (J : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ δ : ℕ, 0 < δ → (δ : ℝ) ≤ Real.log X ^ E → ∀ N : ℕ, X ^ (3 / 8 : ℝ) ≤ (N : ℝ) →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ 2 * X ^ (1 / 8 : ℝ) → ∀ k : ℕ, k ≤ 1 →
    |rootSeries δ q k N - rootValue δ q k| ≤ 1 / Real.log X ^ J := by
  obtain ⟨T, ht⟩ := eventually_atTop.mp (rootValue_uniform (by linarith : 0 < E + 1) hM (J + 1))
  filter_upwards [eventually_gt_atTop 1, log_large (4 * 4 ^ J), log_large (4 * (4 : ℝ) ^ E),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).eventually (eventually_ge_atTop (T : ℝ)),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 24)).eventually (eventually_ge_atTop 2)]
    with X hx hl hE' hT h2
  intro δ hδ hδX N hn q hq hq' k hk
  have hx0 : 0 < X := by linarith
  have hL := Real.log_pos hx
  have hn' : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hn
  have hqn : (q : ℝ) ≤ (N : ℝ) ^ (4 / 9 : ℝ) := by
    refine hq'.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_)
    rw [← Real.rpow_add hx0, show (1 / 24 + 1 / 8 : ℝ) = 3 / 8 * (4 / 9) by norm_num,
      Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow (by positivity) hn (by norm_num)
  have hlog := Real.log_le_log (by positivity) hn
  rw [Real.log_rpow hx0] at hlog
  have hw : Real.log X ≤ 4 * Real.log N := by linarith
  have htN : (δ : ℝ) ≤ Real.log N ^ (E + 1) := by
    have hlN : 0 < Real.log N := by linarith
    refine hδX.trans ((Real.rpow_le_rpow hL.le hw hE).trans ?_)
    rw [Real.mul_rpow (by norm_num) hlN.le, Real.rpow_add hlN, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine (ht N (Nat.cast_le.mp (hT.trans hn)) δ hδ htN q hq hqn k hk).trans ?_
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_succ]
  have hu : 4 ^ J ≤ Real.log N := by linarith
  refine (pow_le_pow_left₀ hL.le hw J).trans ?_
  rw [mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left hu (pow_nonneg (by linarith) _)

theorem series_saving {E : ℝ} (hE : 0 ≤ E) (hM : MertensSaving (E + 1)) : SeriesSaving E := by
  have hE' : 0 < E + 1 := by linarith
  intro j
  filter_upwards [rootValue_range hE hM j] with X hx
  intro δ hδ hδX N hn q hq hqx
  specialize hx δ hδ hδX N hn q hq hqx
  refine ⟨?_, ?_⟩
  · simpa only [rootValue_zero hE' hM hδ hq, sub_zero] using hx 0 (by decide)
  · rintro r rfl
    rw [← rootValue_normalizer hE' hM hδ (by omega : 0 < r), ← sub_eq_add_neg]
    exact hx 1 le_rfl

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
