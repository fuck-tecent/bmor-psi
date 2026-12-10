import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared1
import Conjectures.TwinPrimes.MoebiusMoments
import Mathlib

section

namespace B33Input

namespace HalfW
open Finset Real Filter

theorem harm_Icc (Y : ℕ) : ∑ q ∈ Finset.Icc 1 Y, (q:ℝ)⁻¹ ≤ 1+Real.log (Y+1) := by
  have h : ∑ q ∈ Finset.Icc 1 Y,(q:ℝ)⁻¹ ≤ 1+Real.log Y := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      using harmonic_le_one_add_log Y
  apply h.trans
  by_cases hy : Y=0
  · simp [hy]
  · have hp : (0:ℝ)<Y := by exact_mod_cast Nat.pos_of_ne_zero hy
    have hm := Real.log_le_log hp (by norm_num : (Y:ℝ) ≤ Y+1)
    linarith

theorem divisorPower (K : ℕ) (_hK : 0 < K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ^ K ≤ C * n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) K
    (by norm_num : (1 : ℝ) < 2)).bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨E, hE⟩ := Filter.eventually_atTop.mp hl
  let c : ℝ := (2 : ℝ) ^ K * ((E : ℝ) + 1) ^ K
  have hc : 1 ≤ c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) E]))
  have small (e : ℕ) : ((e : ℝ) + 1) ^ K ≤ c * (2 : ℝ) ^ e := by
    by_cases h : e ≤ E
    · calc
        ((e : ℝ) + 1) ^ K ≤ ((E : ℝ) + 1) ^ K := pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast Nat.add_le_add_right h 1) K
        _ ≤ c := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        _ ≤ c * (2 : ℝ) ^ e := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    · have he := hE e (by omega)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at he
      have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast (by omega : 1 ≤ e)
      have h2e : (e : ℝ) + 1 ≤ 2 * (e : ℝ) := by linarith
      have hE1 : (1 : ℝ) ≤ ((E : ℝ) + 1) ^ K :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) E])
      calc
        ((e : ℝ) + 1) ^ K ≤ (2 * (e : ℝ)) ^ K := pow_le_pow_left₀ (by positivity) h2e K
        _ = (2 : ℝ) ^ K * (e : ℝ) ^ K := by rw [mul_pow]
        _ ≤ (2 : ℝ) ^ K * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_left he (by positivity)
        _ ≤ c * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) hE1) (by positivity)
  let P : ℕ := 2 ^ K
  refine ⟨c ^ P, one_le_pow₀ hc, ?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p)) = n := by
    exact_mod_cast (by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n)
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((n.factorization p : ℝ) + 1) ^ K ≤ (if p < P then c else 1) * (p : ℝ) ^ (n.factorization p) := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ, (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
        intro e
        induction e with
        | zero => norm_num
        | succ e ih =>
          push_cast
          rw [pow_succ]
          linarith [show (0 : ℝ) ≤ e by positivity]
      calc
        _ ≤ ((2 : ℝ) ^ n.factorization p) ^ K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2 : ℝ) ^ K) ^ n.factorization p := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast (show 2 ^ K ≤ p by omega)) _
  have hcount : ((n.primeFactors.filter (· < P)).card) ≤ P := by
    have : n.primeFactors.filter (· < P) ⊆ range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p < P then c else 1) ≤ c ^ P := by
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne', Nat.cast_prod, ← prod_pow]
  simp only [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < P then c else 1) * (p : ℝ) ^ (n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by
      rw [prod_mul_distrib, hprod]
      exact mul_le_mul_of_nonneg_right hfactor (by positivity)

end HalfW
section
namespace T33
open Finset ArithmeticFunction
noncomputable def mq (q Y : ℕ) : ℝ := ∑ e ∈ (Finset.Icc 1 Y).filter (fun e => e.Coprime q), ((moebius e : ℤ) : ℝ)/e
end T33
namespace T33

open Finset ArithmeticFunction

noncomputable def muR : ArithmeticFunction ℝ := ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)

theorem muR_apply (n : ℕ) : muR n = ((moebius n : ℤ) : ℝ) := rfl

noncomputable def Mert (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, muR n

noncomputable def Rpsi (N : ℕ) : ℝ := (∑ k ∈ Ioc 0 N, vonMangoldt k) - N

theorem muR_abs_le (n : ℕ) : |muR n| ≤ 1 := by
  rw [muR_apply]
  have h := ArithmeticFunction.abs_moebius_le_one (n := n)
  have h' : ((|moebius n| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h
  simpa [Int.cast_abs] using h'

theorem Mert_abs_le (N : ℕ) : |Mert N| ≤ N := by
  unfold Mert
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ n ∈ Ioc 0 N, (1:ℝ) := sum_le_sum fun n _ => muR_abs_le n
    _ = N := by simp

theorem Mert_succ (N : ℕ) : Mert (N+1) = Mert N + muR (N+1) := by
  unfold Mert
  rw [sum_Ioc_succ_top (Nat.zero_le N)]

theorem mu_mul_vonMangoldt (n : ℕ) : (muR * vonMangoldt) n = -muR n * Real.log n := by
  have hPmul : pmul muR ArithmeticFunction.log * (zeta : ArithmeticFunction ℝ) = -vonMangoldt := by
    apply ArithmeticFunction.ext
    intro m
    rw [coe_mul_zeta_apply]
    have h := sum_moebius_mul_log_eq (n := m)
    calc (∑ i ∈ m.divisors, (pmul muR ArithmeticFunction.log) i)
        = ∑ i ∈ m.divisors, ((moebius i : ℤ) : ℝ) * ArithmeticFunction.log i := by
          apply sum_congr rfl
          intro i _
          rfl
      _ = -vonMangoldt m := h
      _ = (-vonMangoldt) m := rfl
  have hQ : (muR * vonMangoldt) * (zeta : ArithmeticFunction ℝ) = vonMangoldt := by
    unfold muR
    rw [mul_assoc, vonMangoldt_mul_zeta, moebius_mul_log_eq_vonMangoldt]
  have hPQ : pmul muR ArithmeticFunction.log + muR * vonMangoldt = 0 := by
    calc pmul muR ArithmeticFunction.log + muR * vonMangoldt
        = (pmul muR ArithmeticFunction.log + muR * vonMangoldt) * 1 := (mul_one _).symm
      _ = (pmul muR ArithmeticFunction.log + muR * vonMangoldt) * ((zeta : ArithmeticFunction ℝ) * muR) := by
          unfold muR
          rw [coe_zeta_mul_coe_moebius]
      _ = ((pmul muR ArithmeticFunction.log + muR * vonMangoldt) * (zeta : ArithmeticFunction ℝ)) * muR :=
          (mul_assoc _ _ _).symm
      _ = 0 := by rw [add_mul, hPmul, hQ, neg_add_cancel, zero_mul]
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) hPQ
  have h2 : muR n * Real.log n + (muR * vonMangoldt) n = 0 := h
  linarith

noncomputable def rlo (D : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d < D ∧ d ≠ 0 then vonMangoldt d - 1 else 0, by simp⟩

noncomputable def rhi (D : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if D ≤ d ∧ d ≠ 0 then vonMangoldt d - 1 else 0, by simp⟩

theorem rlo_apply (D d : ℕ) : rlo D d = if d < D ∧ d ≠ 0 then vonMangoldt d - 1 else 0 := rfl

theorem rhi_apply (D d : ℕ) : rhi D d = if D ≤ d ∧ d ≠ 0 then vonMangoldt d - 1 else 0 := rfl

theorem vonMangoldt_split (D : ℕ) :
    (vonMangoldt : ArithmeticFunction ℝ) = (zeta : ArithmeticFunction ℝ) + rlo D + rhi D := by
  ext d
  rw [add_apply, add_apply, natCoe_apply, zeta_apply, rlo_apply, rhi_apply]
  by_cases h0 : d = 0
  · simp [h0]
  · by_cases hd : d < D
    · simp [h0, hd, not_le.mpr hd]
    · simp [h0, hd, not_lt.mp hd]

theorem sum_one_Ioc (N : ℕ) (hN : 1 ≤ N) : ∑ n ∈ Ioc 0 N, (1 : ArithmeticFunction ℝ) n = 1 := by
  rw [sum_eq_single 1]
  · simp
  · intro b _ hb
    exact one_apply_ne hb
  · intro h
    exact absurd (mem_Ioc.mpr ⟨by norm_num, hN⟩) h

theorem sum_rhi (D J : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Ioc 0 J, rhi D d = if D ≤ J then Rpsi J - Rpsi (D-1) else 0 := by
  split_ifs with h
  · have h1 : ∑ d ∈ Ioc 0 J, rhi D d = ∑ d ∈ Ioc (D-1) J, (vonMangoldt d - 1) := by
      rw [← sum_Ioc_consecutive _ (Nat.zero_le (D-1)) (by omega : D-1 ≤ J)]
      have hz : ∑ d ∈ Ioc 0 (D-1), rhi D d = 0 := by
        apply sum_eq_zero
        intro d hd
        rw [rhi_apply, if_neg]
        intro hh
        have := (mem_Ioc.mp hd).2
        omega
      rw [hz, zero_add]
      apply sum_congr rfl
      intro d hd
      rw [rhi_apply, if_pos]
      have := (mem_Ioc.mp hd).1
      constructor <;> omega
    have h2 : ∀ K : ℕ, ∑ d ∈ Ioc 0 K, (vonMangoldt d - 1) = Rpsi K := by
      intro K
      unfold Rpsi
      rw [sum_sub_distrib]
      simp
    rw [h1, ← h2 J, ← h2 (D-1), ← sum_Ioc_consecutive _ (Nat.zero_le (D-1)) (by omega : D-1 ≤ J)]
    ring
  · apply sum_eq_zero
    intro d hd
    rw [rhi_apply, if_neg]
    intro hh
    have := (mem_Ioc.mp hd).2
    omega

theorem Mert_log_abel (N : ℕ) (hN : 1 ≤ N) :
    Mert N * Real.log N = (∑ n ∈ Ioc 0 N, muR n * Real.log n) +
      ∑ n ∈ Ioc 0 (N-1), Mert n * (Real.log ((n:ℝ)+1) - Real.log n) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [Mert, Ioc_self]
  | succ N hN ih =>
    rw [Mert_succ, sum_Ioc_succ_top (Nat.zero_le N), Nat.add_sub_cancel]
    have h1 : ∑ n ∈ Ioc 0 N, Mert n * (Real.log ((n:ℝ)+1) - Real.log n) =
        (∑ n ∈ Ioc 0 (N-1), Mert n * (Real.log ((n:ℝ)+1) - Real.log n)) + Mert N * (Real.log ((N:ℝ)+1) - Real.log N) := by
      obtain ⟨M, rfl⟩ : ∃ M, N = M+1 := ⟨N-1, by omega⟩
      rw [sum_Ioc_succ_top (Nat.zero_le M), Nat.add_sub_cancel]
    rw [h1]
    push_cast
    linear_combination ih

theorem Mert_log_ineq (N D : ℕ) (hD : 1 ≤ D) (hDN : D ≤ N) :
    |Mert N| * Real.log N ≤ (∑ n ∈ Ioc 0 (N-1), |Mert n| / n) + 1
      + (∑ d ∈ Ioc 0 (D-1), (vonMangoldt d + 1) * |Mert (N/d)|)
      + ∑ k ∈ Ioc 0 (N/D), (|Rpsi (N/k)| + |Rpsi (D-1)|) := by
  have hN : 1 ≤ N := hD.trans hDN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)

  have hA : ∑ n ∈ Ioc 0 N, (muR * rlo D) n = ∑ d ∈ Ioc 0 (D-1), rlo D d * Mert (N/d) := by
    rw [mul_comm, sum_Ioc_mul_eq_sum_sum]
    have hsub : Ioc 0 (D-1) ⊆ Ioc 0 N := Ioc_subset_Ioc_right (by omega)
    rw [← sum_subset hsub]
    · apply sum_congr rfl
      intro d _
      rfl
    · intro d _ hd
      have : rlo D d = 0 := by
        rw [rlo_apply, if_neg]
        intro hh
        apply hd
        have := hh.1
        exact mem_Ioc.mpr ⟨by omega, by omega⟩
      rw [this, zero_mul]
  have hB : ∑ n ∈ Ioc 0 N, (muR * rhi D) n = ∑ k ∈ Ioc 0 (N/D), muR k * (Rpsi (N/k) - Rpsi (D-1)) := by
    rw [sum_Ioc_mul_eq_sum_sum]
    have hsub : Ioc 0 (N/D) ⊆ Ioc 0 N := Ioc_subset_Ioc_right (Nat.div_le_self N D)
    rw [← sum_subset hsub]
    · apply sum_congr rfl
      intro k hk
      rw [sum_rhi D (N/k) hD, if_pos]
      obtain ⟨hk1, hk2⟩ := mem_Ioc.mp hk
      rw [Nat.le_div_iff_mul_le hk1]
      have := (Nat.le_div_iff_mul_le (by omega : 0 < D)).mp hk2
      rw [mul_comm]; exact this
    · intro k hk hk'
      rw [sum_rhi D (N/k) hD, if_neg, mul_zero]
      intro hh
      apply hk'
      obtain ⟨hk1, _⟩ := mem_Ioc.mp hk
      have := (Nat.le_div_iff_mul_le hk1).mp hh
      exact mem_Ioc.mpr ⟨hk1, (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr (by rw [mul_comm]; exact this)⟩
  have hsum : ∑ n ∈ Ioc 0 N, muR n * Real.log n =
      -(1 + (∑ d ∈ Ioc 0 (D-1), rlo D d * Mert (N/d)) + ∑ k ∈ Ioc 0 (N/D), muR k * (Rpsi (N/k) - Rpsi (D-1))) := by
    have h1 : ∑ n ∈ Ioc 0 N, muR n * Real.log n = -∑ n ∈ Ioc 0 N, (muR * vonMangoldt) n := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro n _
      rw [mu_mul_vonMangoldt]; ring
    have h2 : muR * vonMangoldt = 1 + muR * rlo D + muR * rhi D := by
      conv_lhs => rw [vonMangoldt_split D]
      rw [mul_add, mul_add]
      unfold muR
      rw [coe_moebius_mul_coe_zeta]
    rw [h1, h2]
    simp only [add_apply]
    rw [sum_add_distrib, sum_add_distrib, sum_one_Ioc N hN, hA, hB]
  have habel := Mert_log_abel N hN
  rw [hsum] at habel
  have e : |Mert N| * Real.log N = |Mert N * Real.log N| := by rw [abs_mul, abs_of_nonneg hlogN]
  rw [e, habel]

  have b1 : |∑ n ∈ Ioc 0 (N-1), Mert n * (Real.log ((n:ℝ)+1) - Real.log n)| ≤ ∑ n ∈ Ioc 0 (N-1), |Mert n| / n := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro n hn
    have hn1 : 1 ≤ n := (mem_Ioc.mp hn).1
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    rw [abs_mul, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h1 : Real.log ((n:ℝ)+1) - Real.log n = Real.log (((n:ℝ)+1)/n) := by
      rw [Real.log_div (by positivity) hn0.ne']
    rw [h1]
    have h2 : 0 ≤ Real.log (((n:ℝ)+1)/n) := Real.log_nonneg (by rw [le_div_iff₀ hn0]; linarith)
    rw [abs_of_nonneg h2]
    have h3 := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((n:ℝ)+1)/n by positivity)
    have h4 : ((n:ℝ)+1)/n - 1 = (n:ℝ)⁻¹ := by
      field_simp
      ring
    linarith
  have b2 : |∑ d ∈ Ioc 0 (D-1), rlo D d * Mert (N/d)| ≤ ∑ d ∈ Ioc 0 (D-1), (vonMangoldt d + 1) * |Mert (N/d)| := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro d _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [rlo_apply]
    have hv : 0 ≤ vonMangoldt d := vonMangoldt_nonneg
    split_ifs
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_zero]; linarith
  have b3 : |∑ k ∈ Ioc 0 (N/D), muR k * (Rpsi (N/k) - Rpsi (D-1))| ≤ ∑ k ∈ Ioc 0 (N/D), (|Rpsi (N/k)| + |Rpsi (D-1)|) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k _
    rw [abs_mul]
    calc
      _ ≤ 1 * |Rpsi (N/k) - Rpsi (D-1)| := mul_le_mul_of_nonneg_right (muR_abs_le k) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact abs_sub _ _
  have t1 := abs_add_le (-(1 + (∑ d ∈ Ioc 0 (D-1), rlo D d * Mert (N/d)) + ∑ k ∈ Ioc 0 (N/D), muR k * (Rpsi (N/k) - Rpsi (D-1))))
    (∑ n ∈ Ioc 0 (N-1), Mert n * (Real.log ((n:ℝ)+1) - Real.log n))
  rw [abs_neg] at t1
  have t2 := abs_add_le (1 + ∑ d ∈ Ioc 0 (D-1), rlo D d * Mert (N/d)) (∑ k ∈ Ioc 0 (N/D), muR k * (Rpsi (N/k) - Rpsi (D-1)))
  have t3 := abs_add_le (1:ℝ) (∑ d ∈ Ioc 0 (D-1), rlo D d * Mert (N/d))
  rw [abs_one] at t3
  linarith

end T33

end
section

namespace T33

open Finset ArithmeticFunction Filter

theorem mb_psi (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, |Rpsi N| ≤ C * Real.sqrt N * Real.log ((N:ℝ)+3)^2 := by
  obtain ⟨C, hC, h⟩ := mm_psi_bound hRH
  refine ⟨C, hC, fun N => ?_⟩
  have h1 := h N
  have e : ∑ k ∈ Finset.range (N+1), vonMangoldt k = ∑ k ∈ Ioc 0 N, vonMangoldt k := by
    have : Finset.range (N+1) = insert 0 (Ioc 0 N) := by
      ext x; simp only [mem_range, mem_insert, mem_Ioc]; omega
    rw [this, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [e] at h1
  unfold Rpsi
  apply h1.trans
  have h2 : Real.log (2 + (N:ℝ)) ≤ Real.log ((N:ℝ)+3) := Real.log_le_log (by positivity) (by linarith)
  have h3 : 0 ≤ Real.log (2 + (N:ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have h4 := pow_le_pow_left₀ h3 h2 2
  have h5 : 0 ≤ C * Real.sqrt N := by positivity
  exact mul_le_mul_of_nonneg_left h4 h5

noncomputable def mb_l (n : ℕ) : ℝ := Real.log ((n:ℝ)+3)

noncomputable def mb_s (n : ℕ) : ℝ := Real.sqrt (mb_l n)

theorem mb_l_gt (n : ℕ) : 1 < mb_l n := by
  unfold mb_l
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have := Real.exp_one_lt_d9
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem mb_l_mono {n m : ℕ} (h : n ≤ m) : mb_l n ≤ mb_l m := by
  unfold mb_l
  apply Real.log_le_log (by positivity)
  have : (n:ℝ) ≤ m := by exact_mod_cast h
  linarith

theorem mb_s_ge (n : ℕ) : 1 ≤ mb_s n := by
  unfold mb_s
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (le_of_lt (mb_l_gt n))

theorem mb_s_sq (n : ℕ) : mb_s n ^ 2 = mb_l n := Real.sq_sqrt (by have := mb_l_gt n; linarith)

theorem mb_s_mono {n m : ℕ} (h : n ≤ m) : mb_s n ≤ mb_s m := Real.sqrt_le_sqrt (mb_l_mono h)

theorem mb_s_le_l (n : ℕ) : mb_s n ≤ mb_l n := by
  have h1 := mb_s_ge n
  have h2 := mb_s_sq n
  nlinarith

theorem mb_s_half {N m : ℕ} (h : N ≤ (m+3)^2) : mb_s N ≤ 2 * mb_s m := by
  have h1 : mb_l N ≤ 4 * mb_l m := by
    unfold mb_l
    have hm : (3:ℝ) ≤ (m:ℝ)+3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h2 : (N:ℝ)+3 ≤ ((m:ℝ)+3)^4 := by
      have h0 : (N:ℝ) ≤ ((m:ℝ)+3)^2 := by exact_mod_cast h
      have hy : (9:ℝ) ≤ ((m:ℝ)+3)^2 := by nlinarith
      have e : ((m:ℝ)+3)^4 = (((m:ℝ)+3)^2)^2 := by ring
      rw [e]
      nlinarith
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    push_cast at h3
    linarith
  unfold mb_s
  have h4 : Real.sqrt (4 * mb_l m) = 2 * Real.sqrt (mb_l m) := by
    rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h4]
  exact Real.sqrt_le_sqrt h1

theorem mb_sum_inv_sqrt (K : ℕ) : ∑ k ∈ Ioc 0 K, 1/Real.sqrt k ≤ 2*Real.sqrt K := by
  induction K with
  | zero => simp [Ioc_self]
  | succ K ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le K)]
    have h1 : (0:ℝ) < Real.sqrt ((K+1 : ℕ):ℝ) := Real.sqrt_pos.mpr (by positivity)
    have h2 : Real.sqrt (K:ℝ) ≤ Real.sqrt ((K+1 : ℕ):ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
    have h3 : Real.sqrt ((K+1 : ℕ):ℝ)^2 = (K:ℝ)+1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have h4 : Real.sqrt (K:ℝ)^2 = (K:ℝ) := Real.sq_sqrt (Nat.cast_nonneg K)
    have h5 : 1/Real.sqrt ((K+1 : ℕ):ℝ) ≤ 2*(Real.sqrt ((K+1 : ℕ):ℝ) - Real.sqrt (K:ℝ)) := by
      rw [div_le_iff₀ h1]
      nlinarith [Real.sqrt_nonneg (K:ℝ), sq_nonneg (Real.sqrt ((K+1 : ℕ):ℝ) - Real.sqrt (K:ℝ))]
    linarith

theorem mb_T1 (j : ℕ) (c : ℝ) (hc : 0 ≤ c) (hM : ∀ n : ℕ, |Mert n| ≤ c * n / mb_s n ^ j) (N : ℕ) :
    ∑ n ∈ Ioc 0 (N-1), |Mert n| / n ≤ c * Real.sqrt N + c * 2^j * N / mb_s N ^ j := by
  have hsN : 0 < mb_s N ^ j := pow_pos (lt_of_lt_of_le one_pos (mb_s_ge N)) j
  have hterm : ∀ n ∈ Ioc 0 (N-1), |Mert n| / n ≤
      c * (if (n+3)^2 < N then 1 else 0) + c * 2^j / mb_s N ^ j := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Ioc.mp hn).1
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    have hsn : 0 < mb_s n ^ j := pow_pos (lt_of_lt_of_le one_pos (mb_s_ge n)) j
    have h1 : |Mert n| / n ≤ c / mb_s n ^ j := by
      rw [div_le_iff₀ hn0]
      calc _ ≤ c * n / mb_s n ^ j := hM n
        _ = _ := by ring
    split_ifs with hlt
    · have h2 : c / mb_s n ^ j ≤ c := div_le_self hc (one_le_pow₀ (mb_s_ge n))
      have h3 : 0 ≤ c * 2^j / mb_s N ^ j := by positivity
      linarith
    · have h2 : mb_s N ≤ 2 * mb_s n := mb_s_half (not_lt.mp hlt)
      have h3 : mb_s N ^ j ≤ 2^j * mb_s n ^ j := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by linarith [mb_s_ge N]) h2 j
      have h4 : c / mb_s n ^ j ≤ c * 2^j / mb_s N ^ j := by
        rw [div_le_div_iff₀ hsn hsN]
        nlinarith
      linarith
  apply (sum_le_sum hterm).trans
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have hcount : ∑ n ∈ Ioc 0 (N-1), (if (n+3)^2 < N then (1:ℝ) else 0) ≤ Real.sqrt N := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Ioc 0 (N-1)).filter (fun n => (n+3)^2 < N) ⊆ Ioc 0 (Nat.sqrt N) := by
      intro n hn
      obtain ⟨h1, h2⟩ := mem_filter.mp hn
      refine mem_Ioc.mpr ⟨(mem_Ioc.mp h1).1, ?_⟩
      rw [Nat.le_sqrt]
      nlinarith
    have h1 := card_le_card hsub
    rw [Nat.card_Ioc, Nat.sub_zero] at h1
    calc (((Ioc 0 (N-1)).filter (fun n => (n+3)^2 < N)).card : ℝ) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast h1
      _ ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  have hcard : ((Ioc 0 (N-1)).card : ℝ) ≤ N := by
    rw [Nat.card_Ioc]
    have : N - 1 - 0 ≤ N := by omega
    exact_mod_cast this
  have h0 : 0 ≤ c * 2^j / mb_s N ^ j := by positivity
  have e : c * 2^j * N / mb_s N ^ j = N * (c * 2^j / mb_s N ^ j) := by ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hcount hc
  have := mul_le_mul_of_nonneg_right hcard h0
  linarith

theorem mb_T3 (j : ℕ) (c : ℝ) (hc : 0 ≤ c) (hM : ∀ n : ℕ, |Mert n| ≤ c * n / mb_s n ^ j) (N D : ℕ)
    (hD : 1 ≤ D) (hDN : D^2 ≤ N) :
    ∑ d ∈ Ioc 0 (D-1), (vonMangoldt d + 1) * |Mert (N/d)| ≤
      (1 + Real.log D)^2 * (c * 2^j * N / mb_s N ^ j) := by
  have hsN : 0 < mb_s N ^ j := pow_pos (lt_of_lt_of_le one_pos (mb_s_ge N)) j
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast hD)
  have hterm : ∀ d ∈ Ioc 0 (D-1), (vonMangoldt d + 1) * |Mert (N/d)| ≤
      (1 + Real.log D) * (c * 2^j * N / mb_s N ^ j) * (d:ℝ)⁻¹ := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_Ioc.mp hd
    have hd0 : (0:ℝ) < d := by exact_mod_cast hd1
    have h1 : vonMangoldt d + 1 ≤ 1 + Real.log D := by
      have h2 : vonMangoldt d ≤ Real.log d := vonMangoldt_le_log
      have h3 : Real.log d ≤ Real.log D := Real.log_le_log hd0 (by exact_mod_cast (by omega : d ≤ D))
      linarith
    have hm : N ≤ (N/d+3)^2 := by
      have h4 := Nat.lt_mul_div_succ N hd1
      have h5 : D ≤ N/d := by
        by_contra hcon
        have h6 : N/d + 1 ≤ D := by omega
        have h7 : d * (N/d + 1) ≤ (D-1) * D := Nat.mul_le_mul hd2 h6
        have h8 : (D-1) * D ≤ D * D := Nat.mul_le_mul_right D (Nat.sub_le D 1)
        have h9 : D^2 = D*D := sq D
        linarith
      have h10 : d * (N/d + 1) ≤ (N/d) * (N/d + 1) := Nat.mul_le_mul_right _ (by omega)
      have h11 : (N/d) * (N/d + 1) ≤ (N/d + 3)^2 := by
        calc (N/d) * (N/d + 1) ≤ (N/d + 3) * (N/d + 3) := Nat.mul_le_mul (by omega) (by omega)
          _ = (N/d + 3)^2 := (sq _).symm
      linarith
    have hsm : 0 < mb_s (N/d) ^ j := pow_pos (lt_of_lt_of_le one_pos (mb_s_ge _)) j
    have h6 : mb_s N ^ j ≤ 2^j * mb_s (N/d) ^ j := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith [mb_s_ge N]) (mb_s_half hm) j
    have h7 : |Mert (N/d)| ≤ c * 2^j * N / mb_s N ^ j * (d:ℝ)⁻¹ := by
      apply (hM (N/d)).trans
      have h8 : ((N/d : ℕ):ℝ) ≤ (N:ℝ)/d := Nat.cast_div_le
      have h9 : c * ((N/d : ℕ):ℝ) / mb_s (N/d) ^ j ≤ c * ((N:ℝ)/d) / mb_s (N/d) ^ j := by gcongr
      apply h9.trans
      rw [div_le_iff₀ hsm]
      have h10 : c * 2^j * N / mb_s N ^ j * (d:ℝ)⁻¹ * mb_s (N/d) ^ j =
          (c * ((N:ℝ)/d)) * ((2^j * mb_s (N/d) ^ j) / mb_s N ^ j) := by
        field_simp
      rw [h10]
      have h11 : 1 ≤ (2^j * mb_s (N/d) ^ j) / mb_s N ^ j := by
        rw [le_div_iff₀ hsN, one_mul]; exact h6
      have h12 : 0 ≤ c * ((N:ℝ)/d) := by positivity
      nlinarith
    have h13 : 0 ≤ c * 2^j * N / mb_s N ^ j * (d:ℝ)⁻¹ := by positivity
    calc
      _ ≤ (1 + Real.log D) * (c * 2^j * N / mb_s N ^ j * (d:ℝ)⁻¹) :=
        mul_le_mul h1 h7 (abs_nonneg _) (by linarith)
      _ = _ := by ring
  apply (sum_le_sum hterm).trans
  rw [← mul_sum]
  have hharm : ∑ d ∈ Ioc 0 (D-1), (d:ℝ)⁻¹ ≤ 1 + Real.log D := by
    have h1 := HalfW.harm_Icc (D-1)
    have h2 : ((D-1 : ℕ):ℝ) + 1 = D := by
      rw [Nat.cast_sub hD]; simp
    rw [h2] at h1
    exact h1
  have h0 : 0 ≤ (1 + Real.log D) * (c * 2^j * N / mb_s N ^ j) := by positivity
  calc
    _ ≤ (1 + Real.log D) * (c * 2^j * N / mb_s N ^ j) * (1 + Real.log D) := mul_le_mul_of_nonneg_left hharm h0
    _ = _ := by ring

theorem mb_T4 (C : ℝ) (hC : 0 ≤ C) (hpsi : ∀ N : ℕ, |Rpsi N| ≤ C * Real.sqrt N * mb_l N ^2) (N D : ℕ)
    (hD : 1 ≤ D) :
    ∑ k ∈ Ioc 0 (N/D), (|Rpsi (N/k)| + |Rpsi (D-1)|) ≤ 3 * C * N * mb_l N ^2 / Real.sqrt D := by
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD0
  have hl0 : 0 ≤ mb_l N := by have := mb_l_gt N; linarith
  have hterm : ∀ k ∈ Ioc 0 (N/D), |Rpsi (N/k)| + |Rpsi (D-1)| ≤
      C * mb_l N ^2 * Real.sqrt N * (1/Real.sqrt k) + C * mb_l N ^2 * Real.sqrt D := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Ioc.mp hk
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk1
    have hkD : k * D ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp hk2
    have hDN : D ≤ N := by nlinarith
    have a1 : |Rpsi (N/k)| ≤ C * mb_l N ^2 * Real.sqrt N * (1/Real.sqrt k) := by
      apply (hpsi (N/k)).trans
      have h1 : Real.sqrt ((N/k : ℕ):ℝ) ≤ Real.sqrt N * (1/Real.sqrt k) := by
        rw [mul_one_div, ← Real.sqrt_div (Nat.cast_nonneg N)]
        exact Real.sqrt_le_sqrt Nat.cast_div_le
      have h2 : mb_l (N/k) ^ 2 ≤ mb_l N ^ 2 :=
        pow_le_pow_left₀ (by have := mb_l_gt (N/k); linarith) (mb_l_mono (Nat.div_le_self N k)) 2
      calc
        _ ≤ C * (Real.sqrt N * (1/Real.sqrt k)) * mb_l N ^ 2 := by gcongr
        _ = _ := by ring
    have a2 : |Rpsi (D-1)| ≤ C * mb_l N ^2 * Real.sqrt D := by
      apply (hpsi (D-1)).trans
      have h1 : Real.sqrt ((D-1 : ℕ):ℝ) ≤ Real.sqrt D :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le D 1)
      have h2 : mb_l (D-1) ^ 2 ≤ mb_l N ^ 2 :=
        pow_le_pow_left₀ (by have := mb_l_gt (D-1); linarith) (mb_l_mono (by omega)) 2
      calc
        _ ≤ C * Real.sqrt D * mb_l N ^ 2 := by gcongr
        _ = _ := by ring
    linarith
  apply (sum_le_sum hterm).trans
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
  have h1 := mb_sum_inv_sqrt (N/D)
  have h2 : Real.sqrt ((N/D : ℕ):ℝ) ≤ Real.sqrt N / Real.sqrt D := by
    rw [← Real.sqrt_div (Nat.cast_nonneg N)]
    exact Real.sqrt_le_sqrt Nat.cast_div_le
  have h3 : ((N/D : ℕ):ℝ) ≤ (N:ℝ)/D := Nat.cast_div_le
  have h4 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  have h5 : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD0.le
  have hc0 : 0 ≤ C * mb_l N ^2 := by positivity
  have t1 : C * mb_l N ^2 * Real.sqrt N * ∑ k ∈ Ioc 0 (N/D), 1/Real.sqrt k ≤
      C * mb_l N ^2 * Real.sqrt N * (2 * (Real.sqrt N / Real.sqrt D)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have t2 : ((N/D : ℕ):ℝ) * (C * mb_l N ^2 * Real.sqrt D) ≤ (N:ℝ)/D * (C * mb_l N ^2 * Real.sqrt D) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have e1 : C * mb_l N ^2 * Real.sqrt N * (2 * (Real.sqrt N / Real.sqrt D)) = 2 * C * N * mb_l N ^2 / Real.sqrt D := by
    have e0 : C * mb_l N ^2 * Real.sqrt N * (2 * (Real.sqrt N / Real.sqrt D)) =
        2 * C * (Real.sqrt N * Real.sqrt N) * mb_l N ^2 / Real.sqrt D := by ring
    rw [e0, h4]
  have e2 : (N:ℝ)/D * (C * mb_l N ^2 * Real.sqrt D) = C * N * mb_l N ^2 / Real.sqrt D := by
    have e0 : (N:ℝ)/D * (C * mb_l N ^2 * Real.sqrt D) = C * N * mb_l N ^2 * (Real.sqrt D / D) := by ring
    have e00 : Real.sqrt D / D = 1 / Real.sqrt D := by
      rw [div_eq_div_iff hD0.ne' hsD.ne', one_mul, h5]
    rw [e0, e00]; ring
  rw [e1] at t1
  rw [e2] at t2
  have e3 : 3 * C * N * mb_l N ^2 / Real.sqrt D = 2 * C * N * mb_l N ^2 / Real.sqrt D + C * N * mb_l N ^2 / Real.sqrt D := by ring
  rw [e3]
  linarith

end T33

end
section

namespace T33

open Finset ArithmeticFunction Filter

theorem mb_ev1 (j : ℕ) : ∀ᶠ N : ℕ in atTop, 16 ≤ N ∧ 2 * mb_l N ^ (j+4) ≤ Real.sqrt N := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2*(j+4))).bound (show (0:ℝ) < 1/32 by norm_num)
  have hc : Tendsto (fun N : ℕ => (N:ℝ)+3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [hc.eventually h, eventually_ge_atTop 16] with N hN hN16
  refine ⟨hN16, ?_⟩
  have hN0 : (16:ℝ) ≤ N := by exact_mod_cast hN16
  have hl : 0 ≤ mb_l N := by have := mb_l_gt N; linarith
  have h1 : mb_l N ^ (2*(j+4)) ≤ 1/32 * ((N:ℝ)+3) := by
    have hl' : 0 ≤ Real.log ((N:ℝ)+3) := hl
    have h2 : ‖Real.log ((N:ℝ)+3) ^ (2*(j+4))‖ ≤ 1/32 * ‖(N:ℝ)+3‖ := hN
    rw [Real.norm_of_nonneg (pow_nonneg hl' _), Real.norm_of_nonneg (by positivity)] at h2
    exact h2
  have h2 : (2 * mb_l N ^ (j+4))^2 ≤ N := by
    have e : (2 * mb_l N ^ (j+4))^2 = 4 * mb_l N ^ (2*(j+4)) := by ring
    rw [e]; linarith
  exact Real.le_sqrt_of_sq_le h2

theorem mb_ev3 (j : ℕ) : ∀ᶠ N : ℕ in atTop, (2 + ((j:ℝ)+4) * Real.log (mb_l N))^2 ≤ mb_s N := by
  have key : ∀ᶠ x : ℝ in atTop, (2 + ((j:ℝ)+4) * Real.log x)^2 ≤ Real.sqrt x := by
    have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/8 by norm_num)).bound
      (show (0:ℝ) < 1/(2*((j:ℝ)+4)) by positivity)
    have h2 : ∀ᶠ x : ℝ in atTop, (4:ℝ) ≤ x^(1/8:ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
    filter_upwards [h, h2, eventually_ge_atTop 1] with x hx hx4 hx1
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hx0 : 0 < x := by linarith
    rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity)] at hx
    have h3 : ((j:ℝ)+4) * Real.log x ≤ x^(1/8:ℝ)/2 := by
      have h30 := mul_le_mul_of_nonneg_left hx (show (0:ℝ) ≤ (j:ℝ)+4 by positivity)
      have e : ((j:ℝ)+4) * (1/(2*((j:ℝ)+4)) * x^(1/8:ℝ)) = x^(1/8:ℝ)/2 := by field_simp
      linarith
    have h4 : 2 + ((j:ℝ)+4) * Real.log x ≤ x^(1/8:ℝ) := by linarith
    have h5 : 0 ≤ 2 + ((j:ℝ)+4) * Real.log x := by positivity
    have h6 := pow_le_pow_left₀ h5 h4 2
    have h7 : (x^(1/8:ℝ))^2 = x^(1/4:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    have h8 : x^(1/4:ℝ) ≤ x^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [Real.sqrt_eq_rpow]
    linarith
  have hl : Tendsto (fun N : ℕ => mb_l N) atTop atTop := by
    unfold mb_l
    exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  exact hl.eventually key

set_option maxHeartbeats 1000000 in

theorem mb_step (C : ℝ) (hC : 0 < C) (hpsi : ∀ N : ℕ, |Rpsi N| ≤ C * Real.sqrt N * mb_l N ^2) (j : ℕ) (c : ℝ)
    (hc : 1 ≤ c) (hM : ∀ n : ℕ, |Mert n| ≤ c * n / mb_s n ^ j) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ n : ℕ, |Mert n| ≤ c' * n / mb_s n ^ (j+1) := by
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp ((mb_ev1 j).and (mb_ev3 j))
  let K0 := c + 2*c*2^j + 1 + 3*C
  have hK0 : 1 ≤ K0 := by
    have : 0 ≤ 2*c*(2:ℝ)^j := by positivity
    dsimp only [K0]; linarith
  refine ⟨max (2*K0) (mb_s N1 ^ (j+1)), le_trans (by linarith) (le_max_left _ _), fun N => ?_⟩
  have hs1 : 1 ≤ mb_s N := mb_s_ge N
  have hsNpos : 0 < mb_s N ^ (j+1) := by positivity
  rcases lt_or_ge N N1 with hlt | hge
  · have h1 : mb_s N ^ (j+1) ≤ mb_s N1 ^ (j+1) := pow_le_pow_left₀ (by linarith) (mb_s_mono hlt.le) _
    rw [le_div_iff₀ hsNpos]
    calc |Mert N| * mb_s N ^ (j+1) ≤ N * mb_s N1 ^ (j+1) :=
          mul_le_mul (Mert_abs_le N) h1 (by positivity) (Nat.cast_nonneg N)
      _ ≤ max (2*K0) (mb_s N1 ^ (j+1)) * N := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg N)
  · obtain ⟨⟨hN16, hE1⟩, hE3⟩ := hN1 N hge
    have hl1 : 1 < mb_l N := mb_l_gt N
    have hs2 : mb_s N ^ 2 = mb_l N := mb_s_sq N
    have hsl : mb_s N ≤ mb_l N := mb_s_le_l N
    have hNr : (16:ℝ) ≤ N := by exact_mod_cast hN16
    have hN0 : (0:ℝ) < N := by linarith
    let D := ⌈mb_l N ^ (j+4)⌉₊
    have hlp : 1 ≤ mb_l N ^ (j+4) := one_le_pow₀ hl1.le
    have hD_ge : mb_l N ^ (j+4) ≤ D := Nat.le_ceil _
    have hD_lt : (D:ℝ) < mb_l N ^ (j+4) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hD1r : (1:ℝ) ≤ D := hlp.trans hD_ge
    have hD1 : 1 ≤ D := by exact_mod_cast hD1r
    have hD_le : (D:ℝ) ≤ Real.sqrt N := by linarith
    have hsqrtN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
    have hD2 : D^2 ≤ N := by
      have h1 : (D:ℝ)^2 ≤ N := by nlinarith [Real.sqrt_nonneg (N:ℝ)]
      exact_mod_cast h1
    have hDN : D ≤ N := by nlinarith
    have hineq := Mert_log_ineq N D hD1 hDN
    have t1 := mb_T1 j c (by linarith) hM N
    have t3 := mb_T3 j c (by linarith) hM N D hD1 hD2
    have t4 := mb_T4 C hC.le hpsi N D hD1
    have hlogN : mb_l N/2 ≤ Real.log N := by
      have h1 : (N:ℝ)+3 ≤ (N:ℝ)^2 := by nlinarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      push_cast at h2
      unfold mb_l
      linarith
    have hsj : 0 < mb_s N ^ j := by positivity
    have hsjN : mb_s N ^ j ≤ Real.sqrt N := by
      calc mb_s N ^ j ≤ mb_l N ^ j := pow_le_pow_left₀ (by linarith) hsl j
        _ ≤ mb_l N ^ (j+4) := pow_le_pow_right₀ hl1.le (by omega)
        _ ≤ Real.sqrt N := by linarith
    have hE4 : Real.sqrt N ≤ N / mb_s N ^ j := by
      rw [le_div_iff₀ hsj]
      calc Real.sqrt N * mb_s N ^ j ≤ Real.sqrt N * Real.sqrt N :=
            mul_le_mul_of_nonneg_left hsjN (Real.sqrt_nonneg _)
        _ = N := hsqrtN
    have hone : 1 ≤ N / mb_s N ^ j := by
      have : (1:ℝ) ≤ Real.sqrt N := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have hlogD : (1 + Real.log D)^2 ≤ mb_s N := by
      have h1 : Real.log D ≤ 1 + ((j:ℝ)+4) * Real.log (mb_l N) := by
        have h2 : (D:ℝ) ≤ 2 * mb_l N ^ (j+4) := by linarith
        have h3 := Real.log_le_log (by linarith) h2
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h3
        have := Real.log_two_lt_d9
        push_cast at h3
        linarith
      have h4 : 0 ≤ Real.log D := Real.log_nonneg hD1r
      have h5 : 1 + Real.log D ≤ 2 + ((j:ℝ)+4) * Real.log (mb_l N) := by linarith
      exact (pow_le_pow_left₀ (by linarith) h5 2).trans hE3
    have hsqrtD : mb_s N ^ (j+4) ≤ Real.sqrt D := by
      apply Real.le_sqrt_of_sq_le
      calc (mb_s N ^ (j+4))^2 = (mb_s N ^ 2)^(j+4) := by ring
        _ = mb_l N ^ (j+4) := by rw [hs2]
        _ ≤ D := hD_ge
    have ht4 : 3 * C * N * mb_l N ^ 2 / Real.sqrt D ≤ 3 * C * (N / mb_s N ^ j) := by
      have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by linarith)
      rw [div_le_iff₀ hsD]
      have h1 : mb_l N ^ 2 = mb_s N ^ 4 := by rw [← hs2]; ring
      have h2 : mb_s N ^ 4 * mb_s N ^ j = mb_s N ^ (j+4) := by ring
      have h3 : 3 * C * (N / mb_s N ^ j) * Real.sqrt D = 3 * C * N * (Real.sqrt D / mb_s N ^ j) := by ring
      rw [h3, h1]
      have h4 : mb_s N ^ 4 ≤ Real.sqrt D / mb_s N ^ j := by
        rw [le_div_iff₀ hsj, h2]; exact hsqrtD
      have h5 : 0 ≤ 3 * C * (N:ℝ) := by positivity
      have h6 := mul_le_mul_of_nonneg_left h4 h5
      linarith
    have htot : |Mert N| * Real.log N ≤ (N / mb_s N ^ j) * mb_s N * K0 := by
      have hX : 0 ≤ (N:ℝ) / mb_s N ^ j := by positivity
      have a1 : c * Real.sqrt N ≤ c * (N / mb_s N ^ j) := mul_le_mul_of_nonneg_left hE4 (by linarith)
      have a2 : c * 2^j * N / mb_s N ^ j = c * 2^j * (N / mb_s N ^ j) := by ring
      have a3 : (1 + Real.log D)^2 * (c * 2^j * N / mb_s N ^ j) ≤ mb_s N * (c * 2^j * (N / mb_s N ^ j)) := by
        rw [a2]; exact mul_le_mul_of_nonneg_right hlogD (by positivity)
      have b1 : c * (N / mb_s N ^ j) ≤ (N / mb_s N ^ j) * mb_s N * c := by
        have := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ c * (N / mb_s N ^ j) by positivity)
        linarith
      have b2 : c * 2^j * (N / mb_s N ^ j) ≤ (N / mb_s N ^ j) * mb_s N * (c * 2^j) := by
        have := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ c * 2^j * (N / mb_s N ^ j) by positivity)
        linarith
      have b3 : (1:ℝ) ≤ (N / mb_s N ^ j) * mb_s N * 1 := by
        have := mul_le_mul hone hs1 (by norm_num) hX
        linarith
      have b4 : 3 * C * (N / mb_s N ^ j) ≤ (N / mb_s N ^ j) * mb_s N * (3 * C) := by
        have := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ 3 * C * (N / mb_s N ^ j) by positivity)
        linarith
      rw [a2] at t1
      have e : (N / mb_s N ^ j) * mb_s N * K0 = (N / mb_s N ^ j) * mb_s N * c
          + 2 * ((N / mb_s N ^ j) * mb_s N * (c * 2^j)) + (N / mb_s N ^ j) * mb_s N * 1
          + (N / mb_s N ^ j) * mb_s N * (3 * C) := by
        dsimp only [K0]; ring
      rw [e]
      have a4 : mb_s N * (c * 2^j * (N / mb_s N ^ j)) = (N / mb_s N ^ j) * mb_s N * (c * 2^j) := by ring
      rw [a4] at a3
      linarith
    have hlogpos : 0 < Real.log N := by linarith
    rw [le_div_iff₀ hsNpos]
    have h1 : |Mert N| ≤ (N / mb_s N ^ j) * mb_s N * K0 / Real.log N := by
      rw [le_div_iff₀ hlogpos]; exact htot
    have h2 : (N / mb_s N ^ j) * mb_s N * K0 / Real.log N ≤ (N / mb_s N ^ j) * mb_s N * K0 / (mb_l N/2) := by
      apply div_le_div_of_nonneg_left _ (by linarith) hlogN
      positivity
    have h3 : (N / mb_s N ^ j) * mb_s N * K0 / (mb_l N/2) * mb_s N ^ (j+1) = 2 * K0 * N := by
      rw [← hs2]
      field_simp
      ring
    calc |Mert N| * mb_s N ^ (j+1) ≤ (N / mb_s N ^ j) * mb_s N * K0 / (mb_l N/2) * mb_s N ^ (j+1) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) hsNpos.le
      _ = 2 * K0 * N := h3
      _ ≤ max (2*K0) (mb_s N1 ^ (j+1)) * N := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg N)

theorem mb_all (hRH : RiemannHypothesis) (j : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ n : ℕ, |Mert n| ≤ c * n / mb_s n ^ j := by
  obtain ⟨C, hC, hpsi⟩ := mb_psi hRH
  induction j with
  | zero => exact ⟨1, le_refl _, fun n => by simpa using Mert_abs_le n⟩
  | succ j ih =>
    obtain ⟨c, hc, hM⟩ := ih
    exact mb_step C hC hpsi j c hc hM

end T33

end
section

namespace T33

open Finset ArithmeticFunction Filter

noncomputable def mN (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, muR n / n

theorem mb_mN_succ (N : ℕ) : mN (N+1) = mN N + muR (N+1) / ((N:ℝ)+1) := by
  unfold mN
  rw [sum_Ioc_succ_top (Nat.zero_le N)]
  push_cast
  rfl

theorem mb_mN_abel (N : ℕ) (hN : 1 ≤ N) :
    mN N = Mert N / N + ∑ n ∈ Ioc 0 (N-1), Mert n / ((n:ℝ) * ((n:ℝ)+1)) := by
  induction N, hN using Nat.le_induction with
  | base => simp [mN, Mert, Ioc_self]
  | succ N hN ih =>
    rw [mb_mN_succ, Mert_succ, Nat.add_sub_cancel]
    have h1 : ∑ n ∈ Ioc 0 N, Mert n / ((n:ℝ) * ((n:ℝ)+1)) =
        (∑ n ∈ Ioc 0 (N-1), Mert n / ((n:ℝ) * ((n:ℝ)+1))) + Mert N / ((N:ℝ) * ((N:ℝ)+1)) := by
      obtain ⟨M, rfl⟩ : ∃ M, N = M+1 := ⟨N-1, by omega⟩
      rw [sum_Ioc_succ_top (Nat.zero_le M), Nat.add_sub_cancel]
    rw [h1, ih]
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    push_cast
    field_simp
    ring

theorem mb_tele (u : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Ioc a b, (u n - u (n+1)) = u (a+1) - u (b+1) := by
  induction b, hab using Nat.le_induction with
  | base => simp [Ioc_self]
  | succ b hb ih => rw [sum_Ioc_succ_top hb, ih]; ring

theorem mb_key (n : ℕ) :
    1/(((n:ℝ)+1) * mb_l n ^2) ≤ 3 * (1/Real.log ((n:ℝ)+2) - 1/mb_l n) := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hb1 : 1 < mb_l n := mb_l_gt n
  have hb0 : 0 < mb_l n := by linarith
  have ha : 0 < Real.log ((n:ℝ)+2) := Real.log_pos (by linarith)
  have hab : Real.log ((n:ℝ)+2) ≤ mb_l n := Real.log_le_log (by linarith) (by linarith)
  have hdiff : 1/((n:ℝ)+3) ≤ mb_l n - Real.log ((n:ℝ)+2) := by
    have h1 : mb_l n - Real.log ((n:ℝ)+2) = Real.log (((n:ℝ)+3)/((n:ℝ)+2)) := by
      unfold mb_l; rw [Real.log_div (by linarith) (by linarith)]
    rw [h1]
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < ((n:ℝ)+3)/((n:ℝ)+2) by positivity)
    have h3 : 1 - (((n:ℝ)+3)/((n:ℝ)+2))⁻¹ = 1/((n:ℝ)+3) := by
      field_simp
      ring
    linarith
  have h4 : (mb_l n - Real.log ((n:ℝ)+2))/(mb_l n ^2) ≤ 1/Real.log ((n:ℝ)+2) - 1/mb_l n := by
    have e : 1/Real.log ((n:ℝ)+2) - 1/mb_l n =
        (mb_l n - Real.log ((n:ℝ)+2))/(Real.log ((n:ℝ)+2) * mb_l n) := by
      field_simp
    rw [e]
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have h5 : 1/(((n:ℝ)+1) * mb_l n ^2) ≤ 3 * ((1/((n:ℝ)+3))/(mb_l n ^2)) := by
    have e1 : 1/(((n:ℝ)+1) * mb_l n ^2) = (1/((n:ℝ)+1)) * (1/mb_l n^2) := by field_simp
    have e2 : 3 * ((1/((n:ℝ)+3))/(mb_l n ^2)) = (3/((n:ℝ)+3)) * (1/mb_l n^2) := by field_simp
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h6 : (1/((n:ℝ)+3))/(mb_l n ^2) ≤ (mb_l n - Real.log ((n:ℝ)+2))/(mb_l n ^2) :=
    div_le_div_of_nonneg_right hdiff (by positivity)
  linarith

theorem mb_mN_diff (A : ℕ) (c : ℝ) (hc : 0 ≤ c) (hM : ∀ n : ℕ, |Mert n| ≤ c * n / mb_l n ^ (A+2))
    (N' N : ℕ) (hN' : 1 ≤ N') (hNN : N' ≤ N) : |mN N - mN N'| ≤ 5 * c / mb_l N' ^ A := by
  have hN : 1 ≤ N := hN'.trans hNN
  have hl' : 1 < mb_l N' := mb_l_gt N'
  have hlA : 0 < mb_l N' ^ A := by positivity
  let u : ℕ → ℝ := fun n => 1/Real.log ((n:ℝ)+2)
  have hu1 (n : ℕ) : u (n+1) = 1/mb_l n := by
    dsimp only [u, mb_l]; push_cast; ring_nf
  have hu0 (n : ℕ) : 0 ≤ u n := by
    dsimp only [u]
    have : 0 < Real.log ((n:ℝ)+2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    positivity
  have hsplit : ∑ n ∈ Ioc 0 (N-1), Mert n / ((n:ℝ) * ((n:ℝ)+1)) =
      (∑ n ∈ Ioc 0 (N'-1), Mert n / ((n:ℝ) * ((n:ℝ)+1))) + ∑ n ∈ Ioc (N'-1) (N-1), Mert n / ((n:ℝ) * ((n:ℝ)+1)) :=
    (sum_Ioc_consecutive _ (Nat.zero_le _) (by omega)).symm
  have hdiff : mN N - mN N' = Mert N / N - Mert N' / N' + ∑ n ∈ Ioc (N'-1) (N-1), Mert n / ((n:ℝ) * ((n:ℝ)+1)) := by
    rw [mb_mN_abel N hN, mb_mN_abel N' hN', hsplit]; ring

  have hone (n : ℕ) (hn : N' ≤ n) : |Mert n| / n ≤ c / mb_l N' ^ A := by
    have hn0 : (0:ℝ) < n := by exact_mod_cast (hN'.trans hn)
    have hln : 1 < mb_l n := mb_l_gt n
    rw [div_le_iff₀ hn0]
    apply (hM n).trans
    have h1 : mb_l N' ^ A ≤ mb_l n ^ (A+2) := by
      calc mb_l N' ^ A ≤ mb_l n ^ A := pow_le_pow_left₀ (by linarith) (mb_l_mono hn) A
        _ ≤ mb_l n ^ (A+2) := pow_le_pow_right₀ hln.le (by omega)
    rw [div_mul_eq_mul_div]
    apply div_le_div₀ (by positivity) le_rfl hlA h1
  have hsum : |∑ n ∈ Ioc (N'-1) (N-1), Mert n / ((n:ℝ) * ((n:ℝ)+1))| ≤ 3 * c / mb_l N' ^ A := by
    apply (abs_sum_le_sum_abs _ _).trans
    have hterm : ∀ n ∈ Ioc (N'-1) (N-1), |Mert n / ((n:ℝ) * ((n:ℝ)+1))| ≤
        (3 * c / mb_l N' ^ A) * (u n - u (n+1)) := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
      have hnN : N' ≤ n := by omega
      have hn0 : (0:ℝ) < n := by exact_mod_cast (hN'.trans hnN)
      have hln : 1 < mb_l n := mb_l_gt n
      rw [abs_div, abs_of_pos (show (0:ℝ) < (n:ℝ) * ((n:ℝ)+1) by positivity)]
      have h1 : |Mert n| / ((n:ℝ) * ((n:ℝ)+1)) ≤ c / (((n:ℝ)+1) * mb_l n ^ (A+2)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 := hM n
        rw [le_div_iff₀ (by positivity)] at h2
        nlinarith
      have h3 : c / (((n:ℝ)+1) * mb_l n ^ (A+2)) ≤ (c / mb_l N' ^ A) * (1/(((n:ℝ)+1) * mb_l n ^2)) := by
        have h4 : mb_l N' ^ A ≤ mb_l n ^ A := pow_le_pow_left₀ (by linarith) (mb_l_mono hnN) A
        have e : (c / mb_l N' ^ A) * (1/(((n:ℝ)+1) * mb_l n ^2)) = c / (((n:ℝ)+1) * (mb_l N' ^ A * mb_l n ^2)) := by
          field_simp
        rw [e]
        apply div_le_div_of_nonneg_left hc (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right h4 (by positivity)
      have h5 := mb_key n
      rw [← hu1 n] at h5
      have h6 : 0 ≤ c / mb_l N' ^ A := by positivity
      have h7 := mul_le_mul_of_nonneg_left h5 h6
      calc
        _ ≤ (c / mb_l N' ^ A) * (1/(((n:ℝ)+1) * mb_l n ^2)) := h1.trans h3
        _ ≤ (c / mb_l N' ^ A) * (3 * (u n - u (n+1))) := h7
        _ = _ := by ring
    apply (sum_le_sum hterm).trans
    rw [← mul_sum, mb_tele u (N'-1) (N-1) (by omega)]
    have h8 : u (N'-1+1) ≤ 1 := by
      rw [hu1]
      rw [div_le_one (by linarith [mb_l_gt (N'-1)])]
      exact (mb_l_gt _).le
    have h9 := hu0 (N-1+1)
    have h10 : 0 ≤ 3 * c / mb_l N' ^ A := by positivity
    calc
      _ ≤ (3 * c / mb_l N' ^ A) * 1 := mul_le_mul_of_nonneg_left (by linarith) h10
      _ = _ := mul_one _
  rw [hdiff]
  have a1 : |Mert N / N| ≤ c / mb_l N' ^ A := by
    rw [abs_div, abs_of_nonneg (a := (N:ℝ)) (Nat.cast_nonneg N)]; exact hone N hNN
  have a2 : |Mert N' / N'| ≤ c / mb_l N' ^ A := by
    rw [abs_div, abs_of_nonneg (a := (N':ℝ)) (Nat.cast_nonneg N')]; exact hone N' le_rfl
  have t1 := abs_add_le (Mert N / N - Mert N' / N') (∑ n ∈ Ioc (N'-1) (N-1), Mert n / ((n:ℝ) * ((n:ℝ)+1)))
  have t2 := abs_sub (Mert N / N) (Mert N' / N')
  have e : 5 * c / mb_l N' ^ A = c / mb_l N' ^ A + c / mb_l N' ^ A + 3 * c / mb_l N' ^ A := by ring
  rw [e]
  linarith

theorem mb_m (hRH : RiemannHypothesis) (A : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, |mN N| ≤ C / mb_l N ^ A := by
  obtain ⟨c, hc, hM⟩ := mb_all hRH (2*(A+2))
  have hM' : ∀ n : ℕ, |Mert n| ≤ c * n / mb_l n ^ (A+2) := by
    intro n
    have := hM n
    rwa [pow_mul, mb_s_sq] at this
  have hlim : Tendsto mN atTop (nhds 0) := by
    have h := (Conjectures.TwinPrimes.MoebiusMoments hRH).1
    refine h.congr (fun N => ?_)
    rfl
  refine ⟨5*c, by positivity, fun N' => ?_⟩
  rcases Nat.eq_zero_or_pos N' with h0 | hpos
  · subst h0
    have hl : 1 < mb_l 0 := mb_l_gt 0
    have : mN 0 = 0 := by simp [mN, Ioc_self]
    rw [this, abs_zero]
    positivity
  · have hev : ∀ᶠ N in atTop, |mN N - mN N'| ≤ 5*c/mb_l N' ^ A := by
      filter_upwards [eventually_ge_atTop N'] with N hN
      exact mb_mN_diff A c (by linarith) hM' N' N hpos hN
    have ht : Tendsto (fun N => |mN N - mN N'|) atTop (nhds |0 - mN N'|) :=
      (hlim.sub tendsto_const_nhds).abs
    have := le_of_tendsto ht hev
    simpa using this

end T33

end
section

namespace T33

open Finset ArithmeticFunction Filter

noncomputable def mS (S : Finset ℕ) (Y : ℕ) : ℝ :=
  ∑ e ∈ (Ioc 0 Y).filter (fun e => ∀ p ∈ S, ¬ p ∣ e), muR e / e

theorem mb_mS_empty (Y : ℕ) : mS ∅ Y = mN Y := by
  unfold mS mN
  congr 1
  apply filter_true_of_mem
  intro e _ p hp
  exact absurd hp (notMem_empty p)

theorem mb_muR_prime_mul {p e : ℕ} (hp : p.Prime) : muR (p*e) = if p ∣ e then 0 else -muR e := by
  rw [muR_apply, muR_apply]
  split_ifs with h
  · have hns : ¬ Squarefree (p*e) := by
      intro hsq
      obtain ⟨k, rfl⟩ := h
      have h2 : p * p ∣ p * (p * k) := ⟨k, by ring⟩
      exact (Nat.prime_iff.mp hp).not_unit (hsq p h2)
    rw [moebius_eq_zero_of_not_squarefree hns]; simp
  · have hcop : Nat.Coprime p e := (Nat.Prime.coprime_iff_not_dvd hp).mpr h
    rw [IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius hcop, moebius_apply_prime hp]
    push_cast; ring

theorem mb_mS_rec (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (p : ℕ) (hp : p.Prime) (hpS : p ∉ S) (Y : ℕ) :
    mS (insert p S) Y = mS S Y + (1/(p:ℝ)) * mS (insert p S) (Y/p) := by
  have hp0 : 0 < p := hp.pos
  have hpr : (0:ℝ) < p := by exact_mod_cast hp0
  have h1 : mS S Y = mS (insert p S) Y +
      ∑ e ∈ ((Ioc 0 Y).filter (fun e => ∀ q ∈ S, ¬ q ∣ e)).filter (fun e => p ∣ e), muR e / e := by
    unfold mS
    rw [← sum_filter_add_sum_filter_not ((Ioc 0 Y).filter (fun e => ∀ q ∈ S, ¬ q ∣ e)) (fun e => p ∣ e), add_comm]
    congr 1
    apply sum_congr _ (fun _ _ => rfl)
    ext e
    simp only [mem_filter, mem_insert, forall_eq_or_imp]
    tauto
  have h2 : ∑ e ∈ ((Ioc 0 Y).filter (fun e => ∀ q ∈ S, ¬ q ∣ e)).filter (fun e => p ∣ e), muR e / e =
      ∑ e' ∈ (Ioc 0 (Y/p)).filter (fun e => ∀ q ∈ S, ¬ q ∣ e), muR (p*e') / ((p*e' : ℕ):ℝ) := by
    apply sum_nbij' (fun e => e / p) (fun e' => p * e')
    · intro e he
      simp only [mem_filter, mem_Ioc] at he ⊢
      obtain ⟨⟨⟨he1, he2⟩, heS⟩, hpe⟩ := he
      obtain ⟨k, rfl⟩ := hpe
      rw [Nat.mul_div_cancel_left k hp0]
      refine ⟨⟨Nat.pos_of_mul_pos_left he1 |> fun h => ?_, ?_⟩, fun q hq hqk => heS q hq (Dvd.dvd.mul_left hqk p)⟩
      · rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0] at he1; simp at he1
        · exact h0
      · exact (Nat.le_div_iff_mul_le hp0).mpr (by rw [mul_comm]; exact he2)
    · intro e' he'
      simp only [mem_filter, mem_Ioc] at he' ⊢
      obtain ⟨⟨he1, he2⟩, heS⟩ := he'
      refine ⟨⟨⟨Nat.mul_pos hp0 he1, ?_⟩, ?_⟩, Dvd.intro e' rfl⟩
      · have := (Nat.le_div_iff_mul_le hp0).mp he2
        rw [mul_comm]; exact this
      · intro q hq hqd
        have hqp := hS q hq
        rcases (Nat.Prime.dvd_mul hqp).mp hqd with h | h
        · have : q = p := (Nat.prime_dvd_prime_iff_eq hqp hp).mp h
          rw [this] at hq
          exact hpS hq
        · exact heS q hq h
    · intro e he
      simp only [mem_filter] at he
      exact Nat.mul_div_cancel' he.2
    · intro e' _
      exact Nat.mul_div_cancel_left e' hp0
    · intro e he
      simp only [mem_filter] at he
      rw [Nat.mul_div_cancel' he.2]
  have h3 : ∑ e' ∈ (Ioc 0 (Y/p)).filter (fun e => ∀ q ∈ S, ¬ q ∣ e), muR (p*e') / ((p*e' : ℕ):ℝ) =
      -(1/(p:ℝ)) * mS (insert p S) (Y/p) := by
    unfold mS
    have hset : (Ioc 0 (Y/p)).filter (fun e => ∀ q ∈ insert p S, ¬ q ∣ e) =
        ((Ioc 0 (Y/p)).filter (fun e => ∀ q ∈ S, ¬ q ∣ e)).filter (fun e => ¬ p ∣ e) := by
      ext e
      simp only [mem_filter, mem_insert, forall_eq_or_imp]
      tauto
    have hterm : ∀ e ∈ (Ioc 0 (Y/p)).filter (fun e => ∀ q ∈ S, ¬ q ∣ e), muR (p*e) / ((p*e : ℕ):ℝ) =
        if ¬ p ∣ e then -(1/(p:ℝ)) * (muR e / e) else 0 := by
      intro e he
      have he0 : (0:ℝ) < e := by
        have := (mem_Ioc.mp (mem_filter.mp he).1).1
        exact_mod_cast this
      rw [mb_muR_prime_mul hp]
      by_cases hpe : p ∣ e
      · simp [hpe]
      · simp only [hpe, if_false, not_false_eq_true, if_true]
        push_cast
        field_simp
    rw [mul_sum, sum_congr rfl hterm, ← sum_filter, ← hset]
  rw [h1, h2, h3]
  ring

theorem mb_fac1_pos {p : ℕ} (hp : p.Prime) : 0 < (1 - 1/(p:ℝ))⁻¹ := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h3 : 1/(p:ℝ) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  exact inv_pos.mpr (by linarith)

theorem mb_sqrt_prime {p : ℕ} (hp : p.Prime) : (4/3:ℝ) ≤ Real.sqrt p := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  apply Real.le_sqrt_of_sq_le
  norm_num
  linarith

theorem mb_fac2_pos {p : ℕ} (hp : p.Prime) : 0 < (1 - 1/Real.sqrt p)⁻¹ := by
  have h3 := mb_sqrt_prime hp
  have h4 : 1/Real.sqrt p ≤ 3/4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  exact inv_pos.mpr (by linarith)

theorem mb_mS_bound (G : ℕ → ℝ) (hG0 : ∀ w, 0 ≤ G w) (hG : ∀ w Y : ℕ, w ≤ Y → |mN Y| ≤ G w) (w : ℕ) (hw : 1 ≤ w)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (Y : ℕ) :
    |mS S Y| ≤ (∏ p ∈ S, (1 - 1/(p:ℝ))⁻¹) * G w +
      (∏ p ∈ S, (1 - 1/Real.sqrt p)⁻¹) * ((1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1))) := by
  induction S using Finset.induction_on generalizing Y with
  | empty =>
    rw [mb_mS_empty, prod_empty, prod_empty, one_mul, one_mul]
    have hY0 : (0:ℝ) ≤ Y := Nat.cast_nonneg Y
    have hlog : 0 ≤ Real.log ((Y:ℝ)+1) := Real.log_nonneg (by linarith)
    have hT : 0 ≤ (1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1)) := by positivity
    by_cases h : w ≤ Y
    · have := hG w Y h
      linarith
    · have hwY : (Y:ℝ)+1 ≤ w := by exact_mod_cast (by omega : Y+1 ≤ w)
      have h1 : |mN Y| ≤ 1 + Real.log ((Y:ℝ)+1) := by
        unfold mN
        apply (abs_sum_le_sum_abs _ _).trans
        refine le_trans ?_ (HalfW.harm_Icc Y)
        apply sum_le_sum
        intro n hn
        have hn0 : (0:ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
        rw [abs_div, abs_of_pos hn0, div_eq_mul_inv]
        have := muR_abs_le n
        have hi : 0 ≤ (n:ℝ)⁻¹ := by positivity
        nlinarith
      have h2 : 1 ≤ Real.sqrt (w/((Y:ℝ)+1)) := by
        rw [Real.one_le_sqrt, le_div_iff₀ (by linarith)]
        linarith
      have h3 : 1 + Real.log ((Y:ℝ)+1) ≤ (1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1)) := by
        have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + Real.log ((Y:ℝ)+1) by linarith)
        linarith
      have := hG0 w
      linarith
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have ih' := fun Y => ih hS' Y
    rw [prod_insert hpS, prod_insert hpS]
    have hx2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hr := mb_sqrt_prime hp
    have hr2 : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (by linarith)
    have hP1 : 0 ≤ ∏ q ∈ S, (1 - 1/(q:ℝ))⁻¹ := prod_nonneg fun q hq => (mb_fac1_pos (hS' q hq)).le
    have hP2 : 0 ≤ ∏ q ∈ S, (1 - 1/Real.sqrt q)⁻¹ := prod_nonneg fun q hq => (mb_fac2_pos (hS' q hq)).le
    have hf1 := mb_fac1_pos hp
    have hf2 := mb_fac2_pos hp
    induction Y using Nat.strong_induction_on with
    | _ Y ihY =>
      have hY0 : (0:ℝ) ≤ Y := Nat.cast_nonneg Y
      have hlog : 0 ≤ Real.log ((Y:ℝ)+1) := Real.log_nonneg (by linarith)
      have hT : 0 ≤ (1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1)) := by positivity
      have hGw := hG0 w
      rcases Nat.eq_zero_or_pos Y with h0 | hpos
      · have : mS (insert p S) Y = 0 := by rw [h0]; simp [mS, Ioc_self]
        rw [this, abs_zero]
        positivity
      · have hlt : Y/p < Y := Nat.div_lt_self hpos hp.one_lt
        have b1 := ih' Y
        have b2 := ihY (Y/p) hlt
        rw [mb_mS_rec S hS' p hp hpS Y]
        have hT2 : (1 + Real.log (((Y/p : ℕ):ℝ)+1)) * Real.sqrt (w/(((Y/p : ℕ):ℝ)+1)) ≤
            Real.sqrt p * ((1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1))) := by
          have c1 : Real.log (((Y/p : ℕ):ℝ)+1) ≤ Real.log ((Y:ℝ)+1) := by
            apply Real.log_le_log (by positivity)
            have : ((Y/p : ℕ):ℝ) ≤ Y := by exact_mod_cast Nat.div_le_self Y p
            linarith
          have c2 : Real.sqrt (w/(((Y/p : ℕ):ℝ)+1)) ≤ Real.sqrt p * Real.sqrt (w/((Y:ℝ)+1)) := by
            rw [← Real.sqrt_mul (by linarith)]
            apply Real.sqrt_le_sqrt
            have h4 : (Y:ℝ)+1 ≤ p * (((Y/p : ℕ):ℝ)+1) := by
              have := Nat.lt_mul_div_succ Y hp.pos
              have h5 : Y + 1 ≤ p * (Y/p + 1) := this
              exact_mod_cast h5
            rw [div_le_iff₀ (by positivity)]
            have h6 : (p:ℝ) * (w/((Y:ℝ)+1)) * (((Y/p : ℕ):ℝ)+1) = w * ((p * (((Y/p : ℕ):ℝ)+1))/((Y:ℝ)+1)) := by
              field_simp
            rw [h6]
            have h7 : 1 ≤ (p * (((Y/p : ℕ):ℝ)+1))/((Y:ℝ)+1) := by
              rw [le_div_iff₀ (by linarith)]; linarith
            have hw0 : (0:ℝ) ≤ w := Nat.cast_nonneg w
            nlinarith
          have c3 : 0 ≤ Real.log (((Y/p : ℕ):ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Y/p)])
          calc
            _ ≤ (1 + Real.log ((Y:ℝ)+1)) * (Real.sqrt p * Real.sqrt (w/((Y:ℝ)+1))) :=
              mul_le_mul (by linarith) c2 (Real.sqrt_nonneg _) (by linarith)
            _ = _ := by ring

        have e1 : 1 + (1/(p:ℝ)) * (1 - 1/(p:ℝ))⁻¹ = (1 - 1/(p:ℝ))⁻¹ := by
          have : (p:ℝ) - 1 ≠ 0 := by linarith
          field_simp
          ring
        have e2 : 1 + (1/(p:ℝ)) * ((1 - 1/Real.sqrt p)⁻¹ * Real.sqrt p) = (1 - 1/Real.sqrt p)⁻¹ := by
          have hgen : ∀ r : ℝ, 4/3 ≤ r → r * r = (p:ℝ) → 1 + (1/(p:ℝ)) * ((1 - 1/r)⁻¹ * r) = (1 - 1/r)⁻¹ := by
            intro r hr4 hrr
            have h8 : r - 1 ≠ 0 := by linarith
            have h9 : r ≠ 0 := by linarith
            rw [← hrr]
            field_simp
            ring
          exact hgen _ hr hr2
        have hpinv : 0 ≤ 1/(p:ℝ) := by positivity
        have t1 := abs_add_le (mS S Y) ((1/(p:ℝ)) * mS (insert p S) (Y/p))
        rw [abs_mul, abs_of_nonneg hpinv] at t1
        have t2 := mul_le_mul_of_nonneg_left b2 hpinv
        have t3 : (∏ q ∈ S, (1 - 1/Real.sqrt q)⁻¹) * ((1 - 1/Real.sqrt p)⁻¹ *
            ((1 + Real.log (((Y/p : ℕ):ℝ)+1)) * Real.sqrt (w/(((Y/p : ℕ):ℝ)+1)))) ≤
            (∏ q ∈ S, (1 - 1/Real.sqrt q)⁻¹) * ((1 - 1/Real.sqrt p)⁻¹ *
            (Real.sqrt p * ((1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT2 hf2.le) hP2
        have t4 := mul_le_mul_of_nonneg_left t3 hpinv

        have key : (∏ q ∈ S, (1 - 1/(q:ℝ))⁻¹) * G w +
            (∏ q ∈ S, (1 - 1/Real.sqrt q)⁻¹) * ((1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1))) +
            (1/(p:ℝ)) * ((1 - 1/(p:ℝ))⁻¹ * (∏ q ∈ S, (1 - 1/(q:ℝ))⁻¹) * G w +
              (∏ q ∈ S, (1 - 1/Real.sqrt q)⁻¹) * ((1 - 1/Real.sqrt p)⁻¹ *
              (Real.sqrt p * ((1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1)))))) =
            (1 - 1/(p:ℝ))⁻¹ * (∏ q ∈ S, (1 - 1/(q:ℝ))⁻¹) * G w +
            (1 - 1/Real.sqrt p)⁻¹ * (∏ q ∈ S, (1 - 1/Real.sqrt q)⁻¹) *
              ((1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1))) := by
          have k1 : (∏ q ∈ S, (1 - 1/(q:ℝ))⁻¹) * G w + (1/(p:ℝ)) * ((1 - 1/(p:ℝ))⁻¹ * (∏ q ∈ S, (1 - 1/(q:ℝ))⁻¹) * G w) =
              (1 + (1/(p:ℝ)) * (1 - 1/(p:ℝ))⁻¹) * ((∏ q ∈ S, (1 - 1/(q:ℝ))⁻¹) * G w) := by ring
          have k2 : (∏ q ∈ S, (1 - 1/Real.sqrt q)⁻¹) * ((1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1))) +
              (1/(p:ℝ)) * ((∏ q ∈ S, (1 - 1/Real.sqrt q)⁻¹) * ((1 - 1/Real.sqrt p)⁻¹ *
              (Real.sqrt p * ((1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1)))))) =
              (1 + (1/(p:ℝ)) * ((1 - 1/Real.sqrt p)⁻¹ * Real.sqrt p)) * ((∏ q ∈ S, (1 - 1/Real.sqrt q)⁻¹) *
              ((1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1)))) := by ring
          rw [e1] at k1
          rw [e2] at k2
          linear_combination k1 + k2
        have b2' : |mS (insert p S) (Y/p)| ≤ (1 - 1/(p:ℝ))⁻¹ * (∏ q ∈ S, (1 - 1/(q:ℝ))⁻¹) * G w +
            (∏ q ∈ S, (1 - 1/Real.sqrt q)⁻¹) * ((1 - 1/Real.sqrt p)⁻¹ *
            ((1 + Real.log (((Y/p : ℕ):ℝ)+1)) * Real.sqrt (w/(((Y/p : ℕ):ℝ)+1)))) := by
          refine b2.trans (le_of_eq ?_)
          ring
        have t5 := mul_le_mul_of_nonneg_left b2' hpinv
        rw [← key]
        nlinarith [t1, b1, t5, t4]

end T33

end
section

namespace T33

open Finset ArithmeticFunction Filter

theorem mb_mq_eq (q Y : ℕ) (hq : 1 ≤ q) : mq q Y = mS q.primeFactors Y := by
  unfold mq mS
  apply sum_congr
  · ext e
    simp only [mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hc⟩
      refine ⟨⟨h1, h2⟩, fun p hp hpe => ?_⟩
      have hpq := Nat.dvd_of_mem_primeFactors hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hc hpe hpq)
    · rintro ⟨⟨h1, h2⟩, hfree⟩
      exact ⟨⟨h1, h2⟩, Nat.coprime_of_dvd (fun k hk hke hkq =>
        hfree k (Nat.mem_primeFactors.mpr ⟨hk, hkq, by omega⟩) hke)⟩
  · intro e _; rfl

theorem mb_P1 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : ∏ p ∈ S, (1 - 1/(p:ℝ))⁻¹ ≤ S.card + 1 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha : a.Prime := hS a (mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hnot : a ∉ s := fun h => lt_irrefl a (hmax a h)
    rw [prod_insert hnot, card_insert_of_notMem hnot]
    have ih' := ih hs
    have hcard : s.card + 2 ≤ a := by
      have hsub : s ⊆ Ico 2 a := fun x hx => mem_Ico.mpr ⟨(hs x hx).two_le, hmax x hx⟩
      have h1 := card_le_card hsub
      rw [Nat.card_Ico] at h1
      have h2 := ha.two_le
      omega
    have hc0 : (0:ℝ) ≤ s.card := Nat.cast_nonneg _
    have ha2 : (s.card:ℝ) + 2 ≤ a := by exact_mod_cast hcard
    have hfac : (1 - 1/(a:ℝ))⁻¹ ≤ 1 + 1/((s.card:ℝ)+1) := by
      have ha0 : (0:ℝ) < a := by linarith
      have h1 : (1 - 1/(a:ℝ))⁻¹ = a/((a:ℝ)-1) := by
        have : (a:ℝ) - 1 ≠ 0 := by linarith
        field_simp
      rw [h1, div_le_iff₀ (by linarith)]
      have h2 : (1 + 1/((s.card:ℝ)+1)) * ((a:ℝ)-1) = ((a:ℝ) - 1) + ((a:ℝ)-1)/((s.card:ℝ)+1) := by ring
      rw [h2]
      have h3 : 1 ≤ ((a:ℝ)-1)/((s.card:ℝ)+1) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hprod0 : 0 ≤ ∏ p ∈ s, (1 - 1/(p:ℝ))⁻¹ := prod_nonneg fun p hp => (mb_fac1_pos (hs p hp)).le
    calc (1 - 1/(a:ℝ))⁻¹ * ∏ p ∈ s, (1 - 1/(p:ℝ))⁻¹ ≤ (1 + 1/((s.card:ℝ)+1)) * ((s.card:ℝ)+1) :=
          mul_le_mul hfac ih' hprod0 (by positivity)
      _ = ((s.card + 1 : ℕ):ℝ) + 1 := by
        push_cast
        field_simp

theorem mb_P2 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : ∏ p ∈ S, (1 - 1/Real.sqrt p)⁻¹ ≤ 4^S.card := by
  have h : ∀ p ∈ S, (1 - 1/Real.sqrt p)⁻¹ ≤ 4 := by
    intro p hp
    have h3 := mb_sqrt_prime (hS p hp)
    have h4 : 1/Real.sqrt p ≤ 3/4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc _ ≤ ∏ _p ∈ S, (4:ℝ) := Finset.prod_le_prod₀ (fun p hp => (mb_fac2_pos (hS p hp)).le) h
    _ = 4^S.card := by rw [prod_const]

theorem mb_omega_le (q : ℕ) (hq : 1 ≤ q) : 2^q.primeFactors.card ≤ q := by
  have h1 : 2^q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  exact h1.trans (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q))

theorem mb_two_pow_omega_le_divisors (q : ℕ) (hq : 1 ≤ q) : 2^q.primeFactors.card ≤ q.divisors.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun s => ∏ p ∈ s, p)
  · intro s hs
    have hs' := mem_powerset.mp (mem_coe.mp hs)
    apply mem_coe.mpr
    rw [Nat.mem_divisors]
    exact ⟨(prod_dvd_prod_of_subset _ _ _ hs').trans (Nat.prod_primeFactors_dvd q), by omega⟩
  · intro s hs t ht hst
    have hs' := mem_powerset.mp (mem_coe.mp hs)
    have ht' := mem_powerset.mp (mem_coe.mp ht)
    have e1 := Nat.primeFactors_prod (s := s) (fun p hp => Nat.prime_of_mem_primeFactors (hs' hp))
    have e2 := Nat.primeFactors_prod (s := t) (fun p hp => Nat.prime_of_mem_primeFactors (ht' hp))
    dsimp only at hst
    rw [← e1, ← e2, hst]

theorem mb_ev_log (A : ℕ) : ∀ᶠ x : ℝ in atTop, 8*(1 + Real.log x)^(A+1) ≤ x^(43/10000:ℝ) := by
  have hr : (0:ℝ) < 43/10000 := by norm_num
  have h := (Real.isLittleO_pow_log_id_atTop (n := A+1)).bound
    (show (0:ℝ) < (43/10000)^(A+1)/(8*2^(A+1)) by positivity)
  have ht : Tendsto (fun x : ℝ => x^(43/10000:ℝ)) atTop atTop := tendsto_rpow_atTop hr
  filter_upwards [ht.eventually h, eventually_ge_atTop (3:ℝ)] with x hx hx3
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    linarith [Real.exp_one_lt_d9]
  have hx' : ‖Real.log (x^(43/10000:ℝ)) ^ (A+1)‖ ≤ (43/10000)^(A+1)/(8*2^(A+1)) * ‖x^(43/10000:ℝ)‖ := hx
  rw [Real.log_rpow hx0, Real.norm_of_nonneg (pow_nonneg (mul_nonneg (by norm_num) (by linarith)) _),
    Real.norm_of_nonneg (by positivity)] at hx'
  have h1 : (43/10000:ℝ)^(A+1) * Real.log x^(A+1) ≤ (43/10000)^(A+1) * (x^(43/10000:ℝ)/(8*2^(A+1))) := by
    rw [← mul_pow]
    refine hx'.trans (le_of_eq ?_)
    ring
  have h2 : Real.log x^(A+1) ≤ x^(43/10000:ℝ)/(8*2^(A+1)) :=
    le_of_mul_le_mul_left h1 (by positivity)
  have h3 : (1 + Real.log x)^(A+1) ≤ 2^(A+1) * Real.log x^(A+1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have h4 : (2:ℝ)^(A+1) * Real.log x^(A+1) ≤ 2^(A+1) * (x^(43/10000:ℝ)/(8*2^(A+1))) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e2 : (2:ℝ)^(A+1) * (x^(43/10000:ℝ)/(8*2^(A+1))) = x^(43/10000:ℝ)/8 := by field_simp
  rw [e2] at h4
  linarith

set_option maxHeartbeats 1000000 in

theorem mob_small (hRH : RiemannHypothesis) (A : ℕ) : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ q : ℕ, 1 ≤ q →
    (q:ℝ) ≤ (n:ℝ)^(1/20:ℝ) → ∀ Y : ℕ, (n:ℝ)^(1/100:ℝ) ≤ Y → Y ≤ n → |mq q Y| ≤ 1/(1 + Real.log n)^A := by
  obtain ⟨C, hC, hm⟩ := mb_m hRH (A+2)
  obtain ⟨Cd, hCd1, hCd⟩ := HalfW.divisorPower 1000 (by norm_num)
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have ev1 : ∀ᶠ x : ℝ in atTop, Cd ≤ x^(1/20:ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev2 : ∀ᶠ x : ℝ in atTop, 4*C*2000^(A+2) ≤ 1 + Real.log x := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (4*C*2000^(A+2))] with x hx
    linarith
  have ev : ∀ᶠ x : ℝ in atTop, Cd ≤ x^(1/20:ℝ) ∧ 4*C*2000^(A+2) ≤ 1 + Real.log x ∧
      8*(1 + Real.log x)^(A+1) ≤ x^(43/10000:ℝ) ∧ 3 ≤ x :=
    ev1.and (ev2.and ((mb_ev_log A).and (eventually_ge_atTop 3)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (cast.eventually ev)
  refine ⟨N₀, fun n hn q hq hqn Y hY1 hY2 => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hN₀ n hn
  have hx0 : (0:ℝ) < n := by linarith
  have hx1 : (1:ℝ) ≤ n := by linarith
  have hp (a : ℝ) : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos hx0 a
  have hmono {a b : ℝ} (h : a ≤ b) : (n:ℝ)^a ≤ (n:ℝ)^b := Real.rpow_le_rpow_of_exponent_le hx1 h
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hx0]
    linarith [Real.exp_one_lt_d9]
  obtain ⟨LL, hLL⟩ : ∃ LL : ℝ, LL = 1 + Real.log (n:ℝ) := ⟨_, rfl⟩
  rw [← hLL] at g2 g3 ⊢
  have hLL2 : 2 ≤ LL := by rw [hLL]; linarith
  have hLL0 : 0 < LL := by linarith
  have hLLlog : LL ≤ 2 * Real.log n := by rw [hLL]; linarith

  let w := ⌊(n:ℝ)^(1/1000:ℝ)⌋₊
  have hw1 : 1 ≤ w := Nat.le_floor (by simpa using Real.one_le_rpow hx1 (by norm_num : (0:ℝ) ≤ 1/1000))
  have hw_le : (w:ℝ) ≤ (n:ℝ)^(1/1000:ℝ) := Nat.floor_le (hp _).le
  have hw_gt : (n:ℝ)^(1/1000:ℝ) < (w:ℝ) + 1 := Nat.lt_floor_add_one _
  let G : ℕ → ℝ := fun v => C / mb_l v ^ (A+2)
  have hG0 : ∀ v, 0 ≤ G v := fun v => by
    have := mb_l_gt v
    dsimp only [G]; positivity
  have hG : ∀ v Y' : ℕ, v ≤ Y' → |mN Y'| ≤ G v := by
    intro v Y' hv
    apply (hm Y').trans
    dsimp only [G]
    have h1 := mb_l_gt v
    apply div_le_div_of_nonneg_left hC.le (by positivity)
    exact pow_le_pow_left₀ (by linarith) (mb_l_mono hv) _
  have hS : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hb := mb_mS_bound G hG0 hG w hw1 q.primeFactors hS Y
  rw [← mb_mq_eq q Y hq] at hb

  have hcard : (q.primeFactors.card:ℝ) ≤ 2 * Real.log n := by
    have h1 : (2:ℝ)^q.primeFactors.card ≤ n := by
      have h2 : (2:ℝ)^q.primeFactors.card ≤ q := by exact_mod_cast mb_omega_le q hq
      have h3 : (n:ℝ)^(1/20:ℝ) ≤ (n:ℝ)^(1:ℝ) := hmono (by norm_num)
      rw [Real.rpow_one] at h3
      linarith
    have h4 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h4
    have h5 := Real.log_two_gt_d9
    have hc0 : (0:ℝ) ≤ q.primeFactors.card := Nat.cast_nonneg _
    nlinarith
  have hP1 : ∏ p ∈ q.primeFactors, (1 - 1/(p:ℝ))⁻¹ ≤ 2 * LL := by
    apply (mb_P1 _ hS).trans
    rw [hLL]; linarith

  have hlw : LL/2000 ≤ mb_l w := by
    have h1 : (n:ℝ)^(1/1000:ℝ) ≤ (w:ℝ) + 3 := by linarith
    have h2 := Real.log_le_log (hp _) h1
    rw [Real.log_rpow hx0] at h2
    unfold mb_l
    linarith
  have hGw : G w ≤ C * 2000^(A+2) / LL^(A+2) := by
    dsimp only [G]
    have hlw0 : 0 < mb_l w := by have := mb_l_gt w; linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (LL/2000)^(A+2) ≤ mb_l w ^ (A+2) := pow_le_pow_left₀ (by positivity) hlw _
    have h2 : (LL/2000)^(A+2) = LL^(A+2)/2000^(A+2) := div_pow _ _ _
    rw [h2, div_le_iff₀ (by positivity)] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hC.le
    linarith
  have hfirst : (∏ p ∈ q.primeFactors, (1 - 1/(p:ℝ))⁻¹) * G w ≤ (1/2)/LL^A := by
    have hP1' : 0 ≤ ∏ p ∈ q.primeFactors, (1 - 1/(p:ℝ))⁻¹ := prod_nonneg fun p hp => (mb_fac1_pos (hS p hp)).le
    calc
      _ ≤ (2*LL) * (C * 2000^(A+2) / LL^(A+2)) := mul_le_mul hP1 hGw (hG0 w) (by linarith)
      _ = (2 * C * 2000^(A+2)) / LL^(A+1) := by
        field_simp
        ring
      _ ≤ (1/2)/LL^A := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hA : 0 ≤ LL^A := by positivity
        have e3 : LL^(A+1) = LL^A * LL := pow_succ LL A
        rw [e3]
        have h5 := mul_le_mul_of_nonneg_left g2 hA
        linarith

  have hP2 : ∏ p ∈ q.primeFactors, (1 - 1/Real.sqrt p)⁻¹ ≤ (n:ℝ)^(1/5000:ℝ) := by
    apply (mb_P2 _ hS).trans
    have h1 : (2:ℝ)^q.primeFactors.card ≤ q.divisors.card := by
      exact_mod_cast mb_two_pow_omega_le_divisors q hq
    have h2 : (q.divisors.card:ℝ)^1000 ≤ (n:ℝ)^(1/10:ℝ) := by
      calc (q.divisors.card:ℝ)^1000 ≤ Cd * q := hCd q (by omega)
        _ ≤ (n:ℝ)^(1/20:ℝ) * (n:ℝ)^(1/20:ℝ) := mul_le_mul g1 hqn (Nat.cast_nonneg _) (hp _).le
        _ = (n:ℝ)^(1/10:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    have h3 : ((n:ℝ)^(1/10000:ℝ))^1000 = (n:ℝ)^(1/10:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    rw [← h3] at h2
    have h4 : (q.divisors.card:ℝ) ≤ (n:ℝ)^(1/10000:ℝ) :=
      (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (hp _).le (by norm_num)).mp h2
    calc (4:ℝ)^q.primeFactors.card = ((2:ℝ)^q.primeFactors.card)^2 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ ((n:ℝ)^(1/10000:ℝ))^2 := pow_le_pow_left₀ (by positivity) (h1.trans h4) 2
      _ = (n:ℝ)^(1/5000:ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hY0 : (0:ℝ) ≤ Y := Nat.cast_nonneg Y
  have hlogY : 1 + Real.log ((Y:ℝ)+1) ≤ 2 * LL := by
    have h1 : (Y:ℝ) + 1 ≤ 2 * n := by
      have : (Y:ℝ) ≤ n := by exact_mod_cast hY2
      linarith
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) hx0.ne'] at h2
    have h3 := Real.log_two_lt_d9
    rw [hLL]; linarith
  have hsq : Real.sqrt (w/((Y:ℝ)+1)) ≤ (n:ℝ)^(-(9/2000):ℝ) := by
    have h1 : (w:ℝ)/((Y:ℝ)+1) ≤ (n:ℝ)^(-(9/1000):ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      calc (w:ℝ) ≤ (n:ℝ)^(1/1000:ℝ) := hw_le
        _ = (n:ℝ)^(-(9/1000):ℝ) * (n:ℝ)^(1/100:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
        _ ≤ (n:ℝ)^(-(9/1000):ℝ) * ((Y:ℝ)+1) := mul_le_mul_of_nonneg_left (by linarith) (hp _).le
    calc Real.sqrt (w/((Y:ℝ)+1)) ≤ Real.sqrt ((n:ℝ)^(-(9/1000):ℝ)) := Real.sqrt_le_sqrt h1
      _ = (n:ℝ)^(-(9/2000):ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; norm_num
  have htail : (∏ p ∈ q.primeFactors, (1 - 1/Real.sqrt p)⁻¹) *
      ((1 + Real.log ((Y:ℝ)+1)) * Real.sqrt (w/((Y:ℝ)+1))) ≤ (1/2)/LL^A := by
    have hP2' : 0 ≤ ∏ p ∈ q.primeFactors, (1 - 1/Real.sqrt p)⁻¹ :=
      prod_nonneg fun p hp => (mb_fac2_pos (hS p hp)).le
    have hl0 : 0 ≤ 1 + Real.log ((Y:ℝ)+1) := by
      have := Real.log_nonneg (show (1:ℝ) ≤ (Y:ℝ)+1 by linarith); linarith
    have hxr := hp (43/10000)
    calc
      _ ≤ (n:ℝ)^(1/5000:ℝ) * ((2*LL) * (n:ℝ)^(-(9/2000):ℝ)) :=
        mul_le_mul hP2 (mul_le_mul hlogY hsq (Real.sqrt_nonneg _) (by linarith)) (by positivity) (hp _).le
      _ = 2 * LL * (n:ℝ)^(-(43/10000):ℝ) := by
        have e0 : (n:ℝ)^(1/5000:ℝ) * (n:ℝ)^(-(9/2000):ℝ) = (n:ℝ)^(-(43/10000):ℝ) := by
          rw [← Real.rpow_add hx0]; norm_num
        rw [← e0]; ring
      _ ≤ (1/2)/LL^A := by
        rw [Real.rpow_neg hx0.le, le_div_iff₀ (by positivity)]
        have e : 2 * LL * ((n:ℝ)^(43/10000:ℝ))⁻¹ * LL^A = (2 * LL^(A+1)) / (n:ℝ)^(43/10000:ℝ) := by
          field_simp
          ring
        rw [e, div_le_iff₀ hxr]
        have : 0 ≤ LL^(A+1) := by positivity
        linarith
  have e : 1/LL^A = (1/2)/LL^A + (1/2)/LL^A := by ring
  rw [e]
  linarith

end T33

end

end B33Input

end

section

namespace B33RHKernelMain
open Finset Filter Real B33Kernel
open scoped Topology
noncomputable section

def U (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/16:ℝ)⌋₊
def R (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/32:ℝ)⌋₊
def L (n : ℕ) : ℝ := 1+Real.log n

theorem head_uniform (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 0 < R n ∧ R n ≤ U n ∧
      ∀ r ∈ Icc 1 (R n), |cofactorMean r (U n/r)| ≤ 1/(L n)^(A+2) := by
  obtain ⟨N₀,hN₀⟩ := B33Input.T33.mob_small hRH (A+2)
  have cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have evx : ∀ᶠ x : ℝ in atTop, 4 ≤ x^(1/32:ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)).eventually_ge_atTop 4
  have evg : ∀ᶠ x : ℝ in atTop, 4 ≤ x^(17/800:ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<17/800)).eventually_ge_atTop 4
  filter_upwards [cast.eventually evx,cast.eventually evg,
    eventually_ge_atTop N₀,eventually_ge_atTop 1] with n hx hg hn₀ hn
  have hR : 0 < R n := Nat.floor_pos.mpr (by linarith)
  have hRU : R n ≤ U n := by
    apply Nat.floor_mono
    rw [← B33ScaleFacts.power_sq]
    nlinarith
  refine ⟨hn,hR,hRU,?_⟩
  intro r hr
  obtain ⟨hr1,hrR⟩ := mem_Icc.mp hr
  have hscale := B33ScaleFacts.quotient_range hn hr1 hrR hx hg
  have hm := hN₀ n hn₀ r hr1 hscale.1 (U n/r) hscale.2.1 hscale.2.2
  simpa only [cofactorMean,muWeight,B33Input.T33.mq,L] using hm

theorem divisor_growth : ∃ C : ℝ,1 ≤ C ∧ ∀ n : ℕ,0 < n →
    (n.divisors.card:ℝ) ≤ C*(n:ℝ)^(1/64:ℝ) := by
  obtain ⟨C,hC,hdiv⟩ := B33Input.HalfW.divisorPower 64 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro n hn
  have hpow : ((n:ℝ)^(1/64:ℝ))^64 = n := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hc : C ≤ C^64 := le_self_pow₀ hC (by decide)
  have hb : (n.divisors.card:ℝ)^64 ≤ (C*(n:ℝ)^(1/64:ℝ))^64 := by
    rw [mul_pow,hpow]
    exact (hdiv n hn).trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n))
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 64 ≠ 0)).mp hb

theorem log_budget (C : ℝ) (hC : 0 ≤ C) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop,8*C*(L n)^(A+2) ≤ (n:ℝ)^(1/64:ℝ) := by
  have cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have evC : ∀ᶠ x : ℝ in atTop,C ≤ x^(453/40000:ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<453/40000)).eventually_ge_atTop C
  have ev : ∀ᶠ x : ℝ in atTop,8*C*(1+Real.log x)^(A+2) ≤ x^(1/64:ℝ) := by
    filter_upwards [evC,B33Input.T33.mb_ev_log (A+1),eventually_gt_atTop 0] with x hx hl hx0
    have h := mul_le_mul_of_nonneg_left hl hC
    have h' := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le (43/10000:ℝ))
    have he : x^(453/40000:ℝ)*x^(43/10000:ℝ) = x^(1/64:ℝ) := by
      rw [← Real.rpow_add hx0]
      norm_num
    rw [he] at h'
    exact (show 8*C*(1+Real.log x)^(A+2) ≤ C*x^(43/10000:ℝ) by
      simpa only [Nat.add_assoc] using (by nlinarith only [h] :
        8*C*(1+Real.log x)^((A+1)+1) ≤ C*x^(43/10000:ℝ))).trans h'
  exact cast.eventually ev

theorem tail_uniform (C : ℝ) (hC : 1 ≤ C)
    (hdiv : ∀ n : ℕ,0 < n → (n.divisors.card:ℝ) ≤ C*(n:ℝ)^(1/64:ℝ))
    {n : ℕ} (hn : 1 ≤ n) (hx : 4 ≤ (n:ℝ)^(1/32:ℝ)) :
    2*(n.divisors.card:ℝ)/(R n:ℝ)*(1+Real.log (U n))^2 ≤
      4*C/(n:ℝ)^(1/64:ℝ)*(L n)^2 := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have ha : 0 < (n:ℝ)^(1/64:ℝ) := Real.rpow_pos_of_pos hn0 _
  have hR : 0 < R n := Nat.floor_pos.mpr (by linarith)
  have hRr : (0:ℝ)<R n := by exact_mod_cast hR
  have hhalf : (n:ℝ)^(1/32:ℝ)/2 ≤ (R n:ℝ) :=
    B33ScaleFacts.floor_ge_half (by linarith)
  have hpow : ((n:ℝ)^(1/64:ℝ))^2 = (n:ℝ)^(1/32:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hn0.le]
    norm_num
  have ht := hdiv n (by omega)
  have hratio : 2*(n.divisors.card:ℝ)/(R n:ℝ) ≤ 4*C/(n:ℝ)^(1/64:ℝ) := by
    apply (div_le_div_iff₀ hRr ha).mpr
    have h1 := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2*(n:ℝ)^(1/64:ℝ))
    have h2 := mul_le_mul_of_nonneg_left hhalf (by linarith : 0 ≤ 4*C)
    rw [← hpow] at h2
    nlinarith only [h1,h2]
  have hRU : R n ≤ U n := by
    apply Nat.floor_mono
    rw [← B33ScaleFacts.power_sq]
    nlinarith
  have hU : 0 < U n := hR.trans_le hRU
  have hUn : U n ≤ n := Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hn1 (by norm_num))
  have hlog : 1+Real.log (U n) ≤ L n := by
    have hh := Real.log_le_log (by exact_mod_cast hU : (0:ℝ)<U n)
      (by exact_mod_cast hUn : (U n:ℝ) ≤ n)
    unfold L
    linarith
  have hlog0 : 0 ≤ 1+Real.log (U n) := by
    have := Real.log_nonneg (by exact_mod_cast hU : (1:ℝ)≤U n)
    linarith
  exact mul_le_mul hratio (pow_le_pow_left₀ hlog0 hlog 2) (sq_nonneg _) (by positivity)

theorem kernel_all_log_rates (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, |quadratic muWeight (U n) n| ≤ 1/(L n)^A := by
  obtain ⟨C,hC,hdiv⟩ := divisor_growth
  have cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have evx : ∀ᶠ x : ℝ in atTop,4 ≤ x^(1/32:ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)).eventually_ge_atTop 4
  have evlog : ∀ᶠ x : ℝ in atTop,1 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 1
  filter_upwards [head_uniform hRH A,log_budget C (by linarith) A,
    cast.eventually evx,cast.eventually evlog] with n hhead hbudget hx hl
  obtain ⟨hn,hR,hRU,hm⟩ := hhead
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hL : 2 ≤ L n := by unfold L; linarith
  have hmain := moebius_quadratic_abs_bound n (U n) (R n) (by omega) hR hRU
    (1/(L n)^(A+2)) (by positivity : 0 ≤ 1/(L n)^(A+2)) hm
  have htail := tail_uniform C hC hdiv hn hx
  change |quadratic muWeight (U n) n| ≤
    2*L n*(1/(L n)^(A+2))^2+
      2*(n.divisors.card:ℝ)/(R n:ℝ)*(1+Real.log (U n))^2 at hmain
  have hb := B33KernelBudget.budget C (L n) ((n:ℝ)^(1/64:ℝ)) A hL
    (Real.rpow_pos_of_pos hn0 _) hbudget
  linarith only [hmain,htail,hb]

end
end B33RHKernelMain

end
