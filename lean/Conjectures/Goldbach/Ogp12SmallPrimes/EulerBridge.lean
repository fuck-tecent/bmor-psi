import Conjectures.Goldbach.Ogp12SmallPrimes.Layers

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Filter Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardIdealAnalytic MaynardRiesz MaynardHeckeBoundary MaynardFiniteRay MaynardClassChar
open scoped Classical nonZeroDivisors
noncomputable section

private lemma mul_sum_le_euler_prod {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (hfmul : ∀ m n, m.Coprime n → f (m * n) = f m * f n) (N : ℕ) :
    ∑ n ∈ Icc 1 N, f n ≤
      ∏ p ∈ (range (N + 1)).filter Nat.Prime, ∑ e ∈ range (N + 1), f (p ^ e) := by
  let S := (range (N + 1)).filter Nat.Prime
  rw [Finset.prod_sum]
  let g : ℕ → (∀ p ∈ S, ℕ) := fun n p _ => n.factorization p
  have hmaps : ∀ n ∈ Icc 1 N, g n ∈ S.pi (fun _ => range (N + 1)) := by
    intro n hn
    rw [Finset.mem_pi]
    intro p hp
    have hpp : p.Prime := (mem_filter.mp hp).2
    rw [mem_range]
    have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
    have hle : p ^ (n.factorization p) ≤ n :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd n p)
    have hlt : n.factorization p < p ^ (n.factorization p) :=
      Nat.lt_pow_self hpp.one_lt
    have hnN : n ≤ N := (mem_Icc.mp hn).2
    exact Nat.lt_succ_of_le (hlt.le.trans (hle.trans hnN))
  have hinj : Set.InjOn g (Icc 1 N) := by
    intro a ha b hb hab
    have ha0 : a ≠ 0 := Nat.ne_of_gt (mem_Icc.mp ha).1
    have hb0 : b ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hb).1
    have hfa : a.factorization = b.factorization := by
      ext p
      by_cases hp : p ∈ S
      · exact congrFun (congrFun hab p) hp
      · have hap : a.factorization p = 0 := by
          by_contra hne
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne)
          have hple : p ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) (Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne))
          exact hp (mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp ha).2; omega), hpp⟩)
        have hbp : b.factorization p = 0 := by
          by_contra hne
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne)
          have hple : p ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) (Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne))
          exact hp (mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hb).2; omega), hpp⟩)
        rw [hap, hbp]
    exact Nat.eq_of_factorization_eq ha0 hb0 (fun p => congrArg (fun F => F p) hfa)
  have hval (n : ℕ) (hn : n ∈ Icc 1 N) :
      f n = ∏ p ∈ S.attach, f (p.1 ^ g n p.1 p.2) := by
    have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
    have hsub : n.primeFactors ⊆ S := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hple := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_primeFactors hp)
      exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hn).2; omega), hpp⟩
    have hprod_eq : ∏ p ∈ S, p ^ n.factorization p = n := by
      rw [← Finset.prod_subset hsub]
      · exact (Nat.prod_primeFactors_pow_factorization hn0).symm
      · intro p _ hp
        have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
        rw [h0, pow_zero]
    have hmul_prod : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
        f (∏ p ∈ T, p ^ n.factorization p) = ∏ p ∈ T, f (p ^ n.factorization p) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp [hf1]
      | @insert q T hq ih =>
        intro hT
        rw [prod_insert hq, prod_insert hq]
        have hqp : q.Prime := hT q (mem_insert_self q T)
        have hcop : (q ^ n.factorization q).Coprime (∏ p ∈ T, p ^ n.factorization p) := by
          refine Nat.Coprime.prod_right fun p hp => ?_
          have hpp : p.Prime := hT p (mem_insert_of_mem hp)
          have hne : q ≠ p := fun h => hq (h ▸ hp)
          exact ((Nat.coprime_primes hqp hpp).mpr hne).pow _ _
        rw [hfmul _ _ hcop, ih (fun p hp => hT p (mem_insert_of_mem hp))]
    conv_lhs => rw [← hprod_eq, hmul_prod S (fun p hp => (mem_filter.mp hp).2)]
    exact (Finset.prod_attach S (fun p => f (p ^ n.factorization p))).symm
  calc
    ∑ n ∈ Icc 1 N, f n = ∑ n ∈ Icc 1 N, ∏ p ∈ S.attach, f (p.1 ^ g n p.1 p.2) :=
      sum_congr rfl hval
    _ = ∑ x ∈ (Icc 1 N).image g, ∏ p ∈ S.attach, f (p.1 ^ x p.1 p.2) := by
      symm
      exact Finset.sum_image (f := fun x => ∏ p ∈ S.attach, f (p.1 ^ x p.1 p.2))
        (fun a ha b hb h => hinj ha hb h)
    _ ≤ ∑ x ∈ S.pi (fun _ => range (N + 1)), ∏ p ∈ S.attach, f (p.1 ^ x p.1 p.2) := by
      refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps) ?_
      intro x _ _
      exact Finset.prod_nonneg fun _ _ => hf0 _

theorem bridge_mass : ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K = 2 → ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ J, ‖ξ J‖ ≤ 1) →
      ∀ N : ℕ, ∑ k ∈ Icc 1 N, ‖qConvBridge ξ ξ k‖ * (k : ℝ) ^ (-(3 / 4 : ℝ)) ≤ C := by
  let degK : ℕ := 2
  let r : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have hr_pos : 0 < r := by unfold r; positivity
  have hr_lt : r < 1 := by
    unfold r
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hbase : Summable (fun k : ℕ => (k : ℝ) ^ degK * r ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one degK
      (by rw [Real.norm_of_nonneg hr_pos.le]; exact hr_lt)
  have hshift : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ degK * r ^ k) := by
    have h1 := (summable_nat_add_iff 1).mpr hbase
    refine (h1.mul_left r⁻¹).congr fun k => ?_
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hr_pos.ne']
  let S_tail : ℝ := 2 ^ (degK + 1) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ degK * r ^ k) * r⁻¹ ^ 2
  have hS_tail_nn : 0 ≤ S_tail := by
    unfold S_tail
    exact mul_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)) (by positivity)
  have hp_tail (p : ℕ) (hp : p.Prime) (M : ℕ) :
      ∑ k ∈ Icc 2 M, (2 : ℝ) ^ (degK + 1) * ((k + 1 : ℕ) : ℝ) ^ degK *
        ((p ^ k : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤ S_tail * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < p := by positivity
    have hterm (k : ℕ) (hk : k ∈ Icc 2 M) :
        (2 : ℝ) ^ (degK + 1) * ((k + 1 : ℕ) : ℝ) ^ degK * ((p ^ k : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          (2 : ℝ) ^ (degK + 1) * (((k + 1 : ℕ) : ℝ) ^ degK * r ^ k) * r⁻¹ ^ 2 *
            (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
      have hpk : ((p ^ k : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) =
          (p : ℝ) ^ (-(3 / 2 : ℝ)) * (p : ℝ) ^ (-(3 / 4 : ℝ) * ((k - 2 : ℕ) : ℝ)) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp0.le,
          ← Real.rpow_add hp0]
        congr 1
        have : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk2]; norm_num
        rw [this]; ring
      have hrk : (p : ℝ) ^ (-(3 / 4 : ℝ) * ((k - 2 : ℕ) : ℝ)) ≤ r ^ k * r⁻¹ ^ 2 := by
        have h1 : (p : ℝ) ^ (-(3 / 4 : ℝ) * ((k - 2 : ℕ) : ℝ)) ≤
            (2 : ℝ) ^ (-(3 / 4 : ℝ) * ((k - 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp2
            (by nlinarith [Nat.cast_nonneg (α := ℝ) (k - 2)])
        refine h1.trans_eq ?_
        have h2 : (2 : ℝ) ^ (-(3 / 4 : ℝ) * ((k - 2 : ℕ) : ℝ)) = r ^ (k - 2) := by
          unfold r; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [h2]
        have h3 : r ^ k = r ^ (k - 2) * r ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel hk2]
        rw [h3, mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, mul_one]
      rw [hpk]
      calc
        (2 : ℝ) ^ (degK + 1) * ((k + 1 : ℕ) : ℝ) ^ degK *
            ((p : ℝ) ^ (-(3 / 2 : ℝ)) * (p : ℝ) ^ (-(3 / 4 : ℝ) * ((k - 2 : ℕ) : ℝ)))
            ≤ (2 : ℝ) ^ (degK + 1) * ((k + 1 : ℕ) : ℝ) ^ degK *
              ((p : ℝ) ^ (-(3 / 2 : ℝ)) * (r ^ k * r⁻¹ ^ 2)) := by gcongr
        _ = _ := by ring
    calc
      ∑ k ∈ Icc 2 M, (2 : ℝ) ^ (degK + 1) * ((k + 1 : ℕ) : ℝ) ^ degK *
          ((p ^ k : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))
          ≤ ∑ k ∈ Icc 2 M, (2 : ℝ) ^ (degK + 1) * (((k + 1 : ℕ) : ℝ) ^ degK * r ^ k) *
            r⁻¹ ^ 2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := sum_le_sum hterm
      _ = (2 : ℝ) ^ (degK + 1) * (∑ k ∈ Icc 2 M, ((k + 1 : ℕ) : ℝ) ^ degK * r ^ k) *
            r⁻¹ ^ 2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [← sum_mul, ← sum_mul, ← mul_sum]
      _ ≤ S_tail * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
          unfold S_tail
          have hle := hshift.sum_le_tsum (Icc 2 M) (fun _ _ => by positivity)
          gcongr
  have hzeta32 : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    simpa only [Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div] using
      Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  let Z32 : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))
  refine ⟨Real.exp (S_tail * Z32), Real.exp_pos _, ?_⟩
  intro K _ _ hK ξ hξ N
  have hcoeff (p : ℕ) (hp : p.Prime) (e : ℕ) :
      ‖qDirCoeff ξ (p ^ e)‖ ≤ ((e + 1 : ℕ) : ℝ) ^ degK := by
    refine (CMGold.norm_qDirCoeff_le hξ _).trans ?_
    have hh := repCount_divisors K hK (p ^ e)
    rw [Nat.divisors_prime_pow hp, card_map, card_range] at hh
    exact_mod_cast hh
  let f : ℕ → ℝ := fun k => ‖qConvBridge ξ ξ k‖ * (k : ℝ) ^ (-(3 / 4 : ℝ))
  have hf0 : ∀ k, 0 ≤ f k := fun k => by unfold f; positivity
  have hf1 : f 1 = 1 := by simp [f, qConvBridge_one]
  have hfmul : ∀ m n, m.Coprime n → f (m * n) = f m * f n := by
    intro m n hc
    unfold f
    rw [qConvBridge_mul_coprime ξ ξ hc, norm_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring
  have heuler := mul_sum_le_euler_prod hf0 hf1 hfmul N
  let S := (range (N + 1)).filter Nat.Prime
  have hfactor (p : ℕ) (hp : p ∈ S) :
      ∑ e ∈ range (N + 1), f (p ^ e) ≤
        Real.exp (S_tail * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have hpp : p.Prime := (mem_filter.mp hp).2
    have hsplit : ∑ e ∈ range (N + 1), f (p ^ e) =
        f 1 + (if 1 ≤ N then f p else 0) + ∑ e ∈ Icc 2 N, f (p ^ e) := by
      rcases N with _ | N'
      · simp
      · rcases N' with _ | N''
        · simp [sum_range_succ]
        · have h1 : range (N'' + 2 + 1) = {0, 1} ∪ Icc 2 (N'' + 2) := by
            ext e; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Icc]; omega
          have hdisj : Disjoint ({0, 1} : Finset ℕ) (Icc 2 (N'' + 2)) := by
            rw [disjoint_left]; intro e he1 he2
            simp only [mem_insert, mem_singleton] at he1
            simp only [mem_Icc] at he2; omega
          rw [h1, sum_union hdisj, sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one,
            ite_eq_left (by omega)]
    rw [hsplit, hf1]
    have htail_f : ∑ e ∈ Icc 2 N, f (p ^ e) ≤ S_tail * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      refine (sum_le_sum fun e he => ?_).trans (hp_tail p hpp N)
      have he2 : 2 ≤ e := (mem_Icc.mp he).1
      have hcb : ‖qConvBridge ξ ξ (p ^ e)‖ ≤ (2 : ℝ) ^ (degK + 1) * ((e + 1 : ℕ) : ℝ) ^ degK := by
        rw [qConvBridge_prime_pow ξ ξ hpp he2]
        have h1 := hcoeff p hpp e
        have h2 := hcoeff p hpp 1
        rw [pow_one] at h2
        have h3 := hcoeff p hpp (e - 1)
        have heq : e - 1 + 1 = e := by omega
        rw [heq] at h3
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        have hh : (e : ℝ) ^ degK ≤ ((e + 1 : ℕ) : ℝ) ^ degK := by gcongr; omega
        have hmul := mul_le_mul h2 (h3.trans hh) (norm_nonneg _) (by positivity)
        norm_num [degK] at hmul h1 ⊢
        nlinarith
      exact mul_le_mul_of_nonneg_right hcb (by positivity)
    have hfp0 : f p = 0 := by simp [f, qConvBridge_prime _ _ hpp]
    rw [hfp0, ite_self, add_zero]
    linarith only [htail_f, Real.add_one_le_exp (S_tail * (p : ℝ) ^ (-(3 / 2 : ℝ)))]
  refine heuler.trans ?_
  refine (prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => hf0 _)) hfactor).trans ?_
  rw [← Real.exp_sum, ← mul_sum]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (hzeta32.sum_le_tsum _ (fun _ _ => by positivity)) hS_tail_nn)

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
