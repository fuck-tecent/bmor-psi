import Conjectures.Goldbach.Ogp12SmallPrimes.Convolution

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset Filter Topology ArithmeticFunction
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau log_large firstTerms logWeight logWeight_bounds abel_control logInv logWeight_drop tau_dirichlet firstTerms_range dirWeight dirWeight_eq abel_extract abel_limit dirWeight_abel diffWeight diffWeight_abel)
noncomputable section

def MertensSaving (E : ℝ) : Prop := ∀ J : ℕ, ∀ᶠ N : ℕ in atTop, ∀ δ : ℕ, 0 < δ →
  (δ : ℝ) ≤ Real.log N ^ E → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (N : ℝ) ^ (4 / 9 : ℝ) →
    |firstTerms (rootMu δ q) N| ≤ N / Real.log N ^ J

set_option maxHeartbeats 600000 in
lemma rootSeries_tail {E : ℝ} (hE : 0 < E) (hM : MertensSaving E) (J : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ δ : ℕ, 0 < δ → (δ : ℝ) ≤ Real.log N ^ E → ∀ q : ℕ, 0 < q →
    (q : ℝ) ≤ (N : ℝ) ^ (4 / 9 : ℝ) → ∀ k : ℕ, k ≤ 1 → ∀ M ≥ N,
      |rootSeries δ q k M - rootSeries δ q k N| ≤ 1 / Real.log N ^ J := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hM (J + 3))
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (log_large 4)] with N ht hn hl
  intro δ hδ hδN q hq hqN k hk M hm
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hL : 0 < Real.log N := by linarith
  have hbound (n : ℕ) (h : N ≤ n) : |firstTerms (rootMu δ q) n| ≤ n / Real.log n ^ (J + 3) :=
    hT n (ht.trans h) δ hδ (hδN.trans (Real.rpow_le_rpow hL.le
      (Real.log_le_log hn' (Nat.cast_le.mpr h)) hE.le)) q hq (hqN.trans (Real.rpow_le_rpow hn'.le (Nat.cast_le.mpr h) (by norm_num)))
  have hc (n : ℕ) (h : N ≤ n) := Real.log_le_log hn' (Nat.cast_le.mpr h)
  have hv (n : ℕ) (h : N ≤ n) : |logWeight k n * (firstTerms (rootMu δ q) n - 0)| ≤
      1 / Real.log N ^ (J + 1) := by
    have hln : 1 ≤ Real.log n := by linarith [hc n h]
    have hpn : 0 < (n : ℝ) := Nat.cast_pos.mpr (hn.trans h)
    have hpl : 0 < Real.log n := by linarith
    rw [sub_zero, abs_mul]
    refine (mul_le_mul (logWeight_bounds (hn.trans h) hln hk).1 (hbound n h)
      (abs_nonneg _) (by positivity)).trans ?_
    rw [pow_add, pow_succ (Real.log N)]
    field_simp
    have hc' := mul_le_mul (pow_le_pow_left₀ hL.le (hc n h) J)
      ((hc n h).trans (le_self_pow₀ hln (by decide : 2 ≠ 0))) hL.le (by positivity)
    linarith only [hc']
  let V := fun n => 2 / Real.log N ^ J * logInv n
  have he := abel_control (rootMu δ q) (logWeight k) V 0 hm (by
    intro n h
    have hln : 1 ≤ Real.log n := by linarith [hc n h]
    have hpl : 0 < Real.log n := by linarith
    rw [sub_zero, abs_mul]
    refine (mul_le_mul_of_nonneg_left (hbound n h) (abs_nonneg _)).trans
      ((logWeight_drop (J := J) (hn.trans h) hln hk).trans ?_)
    unfold V
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hL.le (hc n h) J))
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hpl (Real.log_le_log
      (Nat.cast_pos.mpr (hn.trans h)) (Nat.cast_le.mpr (Nat.le_succ n)))))
  have hV : 0 ≤ V M := by
    have : 0 < Real.log M := hL.trans_le (hc M hm)
    unfold V logInv; positivity
  have hN : V N + 1 / Real.log N ^ (J + 1) + 1 / Real.log N ^ (J + 1) ≤ 1 / Real.log N ^ J := by
    unfold V logInv
    rw [pow_succ]; field_simp; linarith
  unfold rootSeries
  rw [abs_le] at he ⊢
  have h1 := abs_le.mp (hv M hm)
  have h2 := abs_le.mp (hv N le_rfl)
  constructor <;> linarith only [he, hV, hN, h1, h2]

def rootValue (δ q k : ℕ) := limUnder atTop (rootSeries δ q k)

theorem rootValue_limit {E : ℝ} (hE : 0 < E) (hM : MertensSaving E) {δ q k : ℕ} (hδ : 0 < δ) (hq : 0 < q) (hk : k ≤ 1) :
    Tendsto (rootSeries δ q k) atTop (𝓝 (rootValue δ q k)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.2
  intro ε hε
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl : Tendsto (fun n : ℕ => 1 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hn)
  have hd : ∀ᶠ N : ℕ in atTop, (δ : ℝ) ≤ Real.log N ^ E :=
    ((tendsto_rpow_atTop hE).comp (Real.tendsto_log_atTop.comp hn)).eventually (eventually_ge_atTop _)
  obtain ⟨N, ⟨he, hδN⟩, hqN, ht⟩ := (((rootSeries_tail hE hM 1).and hd).and
    ((((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 9)).comp hn).eventually
      (eventually_ge_atTop (q : ℝ))).and (hl.eventually (gt_mem_nhds hε)))).exists
  refine ⟨N, fun M hm => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (he δ hδ hδN q hq hqN k hk M hm) (by rwa [pow_one])

theorem rootValue_uniform {E : ℝ} (hE : 0 < E) (hM : MertensSaving E) (J : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ δ : ℕ, 0 < δ → (δ : ℝ) ≤ Real.log N ^ E → ∀ q : ℕ, 0 < q →
    (q : ℝ) ≤ (N : ℝ) ^ (4 / 9 : ℝ) → ∀ k : ℕ, k ≤ 1 →
      |rootSeries δ q k N - rootValue δ q k| ≤ 1 / Real.log N ^ J := by
  filter_upwards [rootSeries_tail hE hM J] with N hn
  intro δ hδ hδN q hq hqN k hk
  rw [abs_sub_comm]
  apply le_of_tendsto (((rootValue_limit hE hM hδ hq hk).sub_const (rootSeries δ q k N)).abs)
  filter_upwards [eventually_ge_atTop N] with M hm
  exact hn δ hδ hδN q hq hqN k hk M hm

lemma rootMu_bound (δ q n : ℕ) : |rootMu δ q n| ≤ 2 * tau n := by
  by_cases h : n = 0
  · simp [h, rootMu, tau]
  unfold rootMu
  split
  · rw [abs_mul, Nat.abs_cast]
    exact (mul_le_of_le_one_left (by positivity) (by exact_mod_cast abs_moebius_le_one (n := n) :
      |(moebius n : ℝ)| ≤ 1)).trans (roots_divisor_bound δ (Nat.pos_of_ne_zero h))
  · rw [abs_zero]; unfold tau; positivity

lemma roots_one (δ : ℕ) : (roots δ 1).card = 1 := by simp [roots, Nat.mod_one]

def rootD (δ : ℕ) (q : ℕ) (s : ℝ) (n : ℕ) := rootMu δ q n / (n : ℝ) ^ s

def rootF (δ : ℕ) (q : ℕ) (s : ℝ) := ∑' n, rootD δ q s n

def rootEuler (δ : ℕ) (s : ℝ) (p : ℕ) := 1 - (roots δ p).card / (p : ℝ) ^ s

def rootDeleted (δ : ℕ) (q : ℕ) (s : ℝ) := ∏ p ∈ q.primeFactors, rootEuler δ s p

lemma rootD_sum (δ : ℕ) (q : ℕ) {s : ℝ} (hs : 1 < s) : Summable (fun n => ‖rootD δ q s n‖) := by
  refine ((tau_dirichlet hs).mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [Real.norm_eq_abs, rootD, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (rootMu_bound δ q n) (by positivity)

lemma rootD_zero (δ : ℕ) (q : ℕ) (s : ℝ) : rootD δ q s 0 = 0 := by simp [rootD, rootMu]

lemma rootD_one (δ : ℕ) (q : ℕ) (s : ℝ) : rootD δ q s 1 = 1 := by
  simp [rootD, rootMu, roots_one]

lemma rootD_mul (δ : ℕ) (q : ℕ) (s : ℝ) {a b : ℕ} (hc : a.Coprime b) :
    rootD δ q s (a * b) = rootD δ q s a * rootD δ q s b := by
  by_cases ha : a = 0
  · simp [ha, rootD_zero]
  by_cases hb : b = 0
  · simp [hb, rootD_zero]
  simp only [rootD, rootMu, Nat.coprime_mul_iff_left, isMultiplicative_moebius.map_mul_of_coprime hc,
    roots_mul δ (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) hc, Nat.cast_mul, Int.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  split_ifs <;> first | tauto | simp [div_eq_mul_inv]
  ring

lemma rootD_local (δ : ℕ) (q : ℕ) (s : ℝ) {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, rootD δ q s (p ^ e)) = if p ∣ q then 1 else rootEuler δ s p := by
  rw [tsum_eq_sum (s := range 2)]
  · rw [sum_range_succ, sum_range_one, pow_zero, pow_one, rootD_one]
    by_cases hd : p ∣ q <;> simp [rootD, rootMu, hp.coprime_iff_not_dvd, hd, moebius_apply_prime hp,
      rootEuler, sub_eq_add_neg, neg_div]
  · intro e he
    have h : ¬Squarefree (p ^ e) := fun h => he (mem_range.mpr (by
      rcases h.eq_zero_or_one_of_pow_of_not_isUnit hp.not_isUnit with he | he <;> omega))
    simp [rootD, rootMu, moebius_eq_zero_of_not_squarefree h]

theorem rootEuler_limit (δ : ℕ) {q : ℕ} (hq : 0 < q) {s : ℝ} (hs : 1 < s) :
    Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow (N + 1), rootEuler δ s p)
      atTop (𝓝 (rootF δ q s * rootDeleted δ q s)) := by
  have ht := EulerProduct.eulerProduct (rootD_one δ q s) (fun h => rootD_mul δ q s h)
    (rootD_sum δ q hs) (rootD_zero δ q s)
  refine ((ht.comp (tendsto_add_atTop_nat 1)).mul_const (rootDeleted δ q s)).congr' ?_
  filter_upwards [eventually_ge_atTop q] with N hN
  let S := Nat.primesBelow (N + 1)
  have hd : S.filter (fun p => p ∣ q) = q.primeFactors := by
    ext p
    simp only [S, Nat.primesBelow_eq_filter_range, mem_filter, mem_range, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨_, hp⟩, h⟩ => ⟨hp, h, hq.ne'⟩, fun ⟨hp, h, _⟩ =>
      ⟨⟨Nat.lt_succ_of_le ((Nat.le_of_dvd hq h).trans hN), hp⟩, h⟩⟩
  have he : (∏ p ∈ S, ∑' e, rootD δ q s (p ^ e)) = ∏ p ∈ S with ¬p ∣ q, rootEuler δ s p := by
    rw [prod_filter]
    refine prod_congr rfl fun p hp => ?_
    rw [rootD_local δ q s (Nat.prime_of_mem_primesBelow hp)]
    split_ifs <;> tauto
  simp only [Function.comp_apply]
  rw [he, rootDeleted, ← hd, mul_comm, prod_filter_mul_prod_filter_not]

lemma rootF_series (δ : ℕ) (q : ℕ) {s : ℝ} (hs : 1 < s) :
    Tendsto (firstTerms (rootD δ q s)) atTop (𝓝 (rootF δ q s)) := by
  refine ((rootD_sum δ q hs).of_norm.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)).congr'
    (Eventually.of_forall fun N => (firstTerms_range (rootD_zero δ q s) N).symm)

theorem rootF_value {E : ℝ} (hE : 0 < E) (hM : MertensSaving E) {δ : ℕ} (hδ : 0 < δ) {q : ℕ} (hq : 0 < q) : Tendsto (rootF δ q) (𝓝[>] 1) (𝓝 (rootValue δ q 0)) := by
  have ht := rootValue_limit hE hM hδ hq (by decide : 0 ≤ 1)
  unfold rootSeries at ht
  refine abel_extract (abel_limit ht dirWeight_abel) fun s hs => (rootF_series δ q hs).congr' ?_
  refine Eventually.of_forall fun N => sum_congr rfl fun n hn => ?_
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hn).1
  dsimp only
  rw [dirWeight_eq (mem_Icc.mp hn).1, logWeight, pow_zero, rootD]; field_simp

theorem rootF_slope {E : ℝ} (hE : 0 < E) (hM : MertensSaving E) {δ : ℕ} (hδ : 0 < δ) {q : ℕ} (hq : 0 < q) :
    Tendsto (fun s => (rootValue δ q 0 - rootF δ q s) / (s - 1)) (𝓝[>] 1) (𝓝 (rootValue δ q 1)) := by
  have ht := rootValue_limit hE hM hδ hq (le_refl 1)
  unfold rootSeries at ht
  refine abel_extract (abel_limit ht diffWeight_abel) fun s hs =>
    (((rootValue_limit hE hM hδ hq (by decide : 0 ≤ 1)).sub (rootF_series δ q hs)).div_const (s - 1)).congr' ?_
  refine Eventually.of_forall fun N => ?_
  simp only [rootSeries, firstTerms, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun n hn => ?_
  rcases (mem_Icc.mp hn).1.eq_or_lt with he | hlt
  · subst n; simp [logWeight, rootD]
  have hn' : (1 : ℝ) < n := Nat.one_lt_cast.mpr hlt
  have hn0 : (0 : ℝ) < n := by linarith
  have hl := Real.log_pos hn'
  have hs' : 0 < s - 1 := by linarith
  rw [diffWeight, ite_eq_right hlt.not_ge, slope_def_field, sub_zero, Real.exp_zero,
    ← dirWeight, dirWeight_eq (mem_Icc.mp hn).1, logWeight, pow_zero, logWeight,
    pow_one, rootD, show (1 : ℝ) - s = -(s - 1) by ring]
  field_simp
  ring

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
