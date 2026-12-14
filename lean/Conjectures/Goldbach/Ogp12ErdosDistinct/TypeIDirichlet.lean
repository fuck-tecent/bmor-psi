import Conjectures.Goldbach.Ogp12ErdosDistinct.TypeIAbel

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset Filter Topology ArithmeticFunction JacobiTwoSquaresPort
noncomputable section

lemma firstTerms_range {f : ℕ → ℝ} (hf : f 0 = 0) (N : ℕ) :
    firstTerms f N = ∑ n ∈ range (N + 1), f n := by
  induction N with
  | zero => simp [firstTerms, hf]
  | succ N ih => rw [firstTerms_succ, sum_range_succ, ih]

lemma rootMu_bound (q n : ℕ) : |rootMu q n| ≤ tau n := by
  unfold rootMu tau
  split
  · by_cases hs : Squarefree n
    · rw [roots_of_squarefree hs, abs_mul, Nat.abs_cast]
      have hμ : |(moebius n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := n)
      refine (mul_le_of_le_one_left (by positivity) hμ).trans ?_
      have he : (r2Pos n : ℤ) ≤ n.divisors.card := by
        rw [r2Pos_eq_sum_chi4 (Nat.pos_of_ne_zero hs.ne_zero)]
        refine (sum_le_sum (g := fun _ => (1 : ℤ)) (fun d _ => ?_)).trans_eq (by simp)
        rw [ZMod.χ₄_nat_eq_if_mod_four]; split_ifs <;> norm_num
      exact_mod_cast he
    · simp [moebius_eq_zero_of_not_squarefree hs]
  · simp

lemma tau_dirichlet {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => tau n / (n : ℝ) ^ s) := by
  let f := fun n : ℕ => 1 / (n : ℝ) ^ s
  have hf : Summable f := Real.summable_one_div_nat_rpow.mpr hs
  have hn (n : ℕ) : 0 ≤ f n := by unfold f; positivity
  have hm (a b : ℕ) : f (a * b) = f a * f b := by
    rw [show f (a * b) = 1 / ((a : ℝ) * b) ^ s by simp [f], Real.mul_rpow (by positivity) (by positivity)]
    simp [f, mul_comm]
  apply summable_of_sum_range_le (c := (∑' n, f n) * (∑' n, f n)) (fun _ => by unfold tau; positivity)
  intro N
  cases N with
  | zero => simp [mul_self_nonneg]
  | succ N =>
    rw [← firstTerms_range (f := fun n => tau n / (n : ℝ) ^ s) (by simp [tau])]
    calc
      _ = ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N with d ∣ n, f n := by
        refine sum_congr rfl fun n h => ?_
        obtain ⟨hn, hN⟩ := mem_Icc.mp h
        have hd : (Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
          ext d
          exact ⟨fun h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, by omega⟩, fun h =>
            mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,
              (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors h)).trans hN⟩, Nat.dvd_of_mem_divisors h⟩⟩
        simp [hd, f, tau, div_eq_mul_inv]
      _ ≤ (∑ d ∈ Icc 1 N, f d) * ∑' n, f n := by
        simp_rw [sum_filter]
        rw [sum_comm, sum_mul]
        refine sum_le_sum fun d hd => ?_
        rw [← sum_filter, multiple_sum N (mem_Icc.mp hd).1]
        simp_rw [hm]
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun n _ => hn n)) (hn d)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hf.sum_le_tsum _ (fun n _ => hn n)) (tsum_nonneg hn)

def rootD (q : ℕ) (s : ℝ) (n : ℕ) := rootMu q n / (n : ℝ) ^ s

def rootF (q : ℕ) (s : ℝ) := ∑' n, rootD q s n

def rootEuler (s : ℝ) (p : ℕ) := 1 - roots p / (p : ℝ) ^ s

def rootDeleted (q : ℕ) (s : ℝ) := ∏ p ∈ q.primeFactors, rootEuler s p

lemma rootD_sum (q : ℕ) {s : ℝ} (hs : 1 < s) : Summable (fun n => ‖rootD q s n‖) := by
  refine (tau_dirichlet hs).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [Real.norm_eq_abs, rootD, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact div_le_div_of_nonneg_right (rootMu_bound q n) (by positivity)

lemma rootD_zero (q : ℕ) (s : ℝ) : rootD q s 0 = 0 := by simp [rootD, rootMu]

lemma rootD_one (q : ℕ) (s : ℝ) : rootD q s 1 = 1 := by
  simp [rootD, rootMu, show roots 1 = 1 by decide]

lemma rootD_mul (q : ℕ) (s : ℝ) {a b : ℕ} (hc : a.Coprime b) :
    rootD q s (a * b) = rootD q s a * rootD q s b := by
  by_cases ha : a = 0
  · simp [ha, rootD_zero]
  by_cases hb : b = 0
  · simp [hb, rootD_zero]
  simp only [rootD, rootMu, Nat.coprime_mul_iff_left, isMultiplicative_moebius.map_mul_of_coprime hc,
    roots_mul (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) hc, Nat.cast_mul, Int.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  split_ifs <;> first | tauto | simp [div_eq_mul_inv]
  ring

lemma rootD_local (q : ℕ) (s : ℝ) {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, rootD q s (p ^ e)) = if p ∣ q then 1 else rootEuler s p := by
  rw [tsum_eq_sum (s := range 2)]
  · rw [sum_range_succ, sum_range_one, pow_zero, pow_one, rootD_one]
    by_cases hd : p ∣ q <;> simp [rootD, rootMu, hp.coprime_iff_not_dvd, hd, moebius_apply_prime hp,
      rootEuler, sub_eq_add_neg, neg_div]
  · intro e he
    have h : ¬Squarefree (p ^ e) := fun h => he (mem_range.mpr (by
      rcases h.eq_zero_or_one_of_pow_of_not_isUnit hp.not_isUnit with he | he <;> omega))
    simp [rootD, rootMu, moebius_eq_zero_of_not_squarefree h]

theorem rootEuler_limit {q : ℕ} (hq : 0 < q) {s : ℝ} (hs : 1 < s) :
    Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow (N + 1), rootEuler s p)
      atTop (𝓝 (rootF q s * rootDeleted q s)) := by
  have ht := EulerProduct.eulerProduct (rootD_one q s) (fun h => rootD_mul q s h)
    (rootD_sum q hs) (rootD_zero q s)
  refine ((ht.comp (tendsto_add_atTop_nat 1)).mul_const (rootDeleted q s)).congr' ?_
  filter_upwards [eventually_ge_atTop q] with N hN
  let S := Nat.primesBelow (N + 1)
  have hd : S.filter (fun p => p ∣ q) = q.primeFactors := by
    ext p
    simp only [S, Nat.primesBelow_eq_filter_range, mem_filter, mem_range, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨_, hp⟩, h⟩ => ⟨hp, h, hq.ne'⟩, fun ⟨hp, h, _⟩ =>
      ⟨⟨Nat.lt_succ_of_le ((Nat.le_of_dvd hq h).trans hN), hp⟩, h⟩⟩
  have he : (∏ p ∈ S, ∑' e, rootD q s (p ^ e)) = ∏ p ∈ S with ¬p ∣ q, rootEuler s p := by
    rw [prod_filter]
    refine prod_congr rfl fun p hp => ?_
    rw [rootD_local q s (Nat.prime_of_mem_primesBelow hp)]
    split_ifs <;> tauto
  simp only [Function.comp_apply]
  rw [he, rootDeleted, ← hd, mul_comm, prod_filter_mul_prod_filter_not]

lemma zetaEuler_limit {s : ℝ} (hs : 1 < s) :
    Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow (N + 1), (1 - 1 / (p : ℝ) ^ s)⁻¹)
      atTop (𝓝 (∑' n : ℕ, 1 / (n : ℝ) ^ s)) := by
  let f := fun n : ℕ => 1 / (n : ℝ) ^ s
  have hm {a b : ℕ} (_hc : a.Coprime b) : f (a * b) = f a * f b := by
    simp [f, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_comm]
  have ht := EulerProduct.eulerProduct (f := f) (by simp [f]) hm
    (Real.summable_one_div_nat_rpow.mpr hs).norm (by simp [f, Real.zero_rpow (by linarith : s ≠ 0)])
  refine (ht.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun N => ?_)
  refine prod_congr rfl fun p hp => ?_
  have hp' : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Nat.one_lt_of_mem_primesBelow hp)
  have hlt : 1 / (p : ℝ) ^ s < 1 := by
    rw [div_lt_iff₀ (by positivity), one_mul]; exact Real.one_lt_rpow hp' (by linarith)
  refine Eq.trans ?_ (tsum_geometric_of_lt_one (by positivity) hlt)
  refine tsum_congr fun n => ?_
  simp only [f, Nat.cast_pow, one_div_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg p),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg p), mul_comm (n : ℝ) s]

lemma dirWeight_eq {n : ℕ} (hn : 0 < n) (s : ℝ) : dirWeight s n = n / (n : ℝ) ^ s := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [dirWeight, ← Real.rpow_def_of_pos hn', Real.rpow_sub hn', Real.rpow_one]

lemma rootF_series (q : ℕ) {s : ℝ} (hs : 1 < s) :
    Tendsto (firstTerms (rootD q s)) atTop (𝓝 (rootF q s)) := by
  refine ((rootD_sum q hs).of_norm.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)).congr'
    (Eventually.of_forall fun N => (firstTerms_range (rootD_zero q s) N).symm)

theorem rootF_value {q : ℕ} (hq : 0 < q) : Tendsto (rootF q) (𝓝[>] 1) (𝓝 (rootValue q 0)) := by
  have ht := rootValue_limit hq (by decide : 0 ≤ 1)
  unfold rootSeries at ht
  refine abel_extract (abel_limit ht dirWeight_abel) fun s hs => (rootF_series q hs).congr' ?_
  refine Eventually.of_forall fun N => sum_congr rfl fun n hn => ?_
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hn).1
  dsimp only
  rw [dirWeight_eq (mem_Icc.mp hn).1, logWeight, pow_zero, rootD]; field_simp

theorem rootF_slope {q : ℕ} (hq : 0 < q) :
    Tendsto (fun s => (rootValue q 0 - rootF q s) / (s - 1)) (𝓝[>] 1) (𝓝 (rootValue q 1)) := by
  have ht := rootValue_limit hq (le_refl 1)
  unfold rootSeries at ht
  refine abel_extract (abel_limit ht diffWeight_abel) fun s hs =>
    (((rootValue_limit hq (by decide : 0 ≤ 1)).sub (rootF_series q hs)).div_const (s - 1)).congr' ?_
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
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
