import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.VinogradovPolylogMinorSaving
import Conjectures.Goldbach.SingleNGallagherMajorArcGrh
import Conjectures.Goldbach.KcDeviationSquaresCount
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.FareySingularSeries
import Conjectures.Goldbach.KcDeviationSmallPrimeExistence.B

/-!
K-C Prop 3W (small prime existence) under GRH (a theorem here: LFunction_eq_zero_re from Main).

Route: smoothed circle method with the short variable as the minor-arc variable.
* kA H = sum of kw t e(t a) over t in [1, H] (H = floor N^theta), minor arcs from
  VinogradovPolylogMinorSaving at level P = (Nat.log 2 (H+2))^20.
* kY X = sum of W(n/X) kw n e(n a) over [1, X], X = 4 floor N, W a smooth bump equal to 1 on
  [11/50, 39/50]; the model kYr replaces kw by the Ramanujan truncation krho P.
* Bessel: the mean square over n of (R(n) - M(n)) is at most the integral of |kA|^2 |kY - kYr|^2,
  which is O(X H^2 / log X) (minor arcs: Vinogradov; major arcs: SingleNGallagherMajorArcGrh).
* M(n) = H * kSp P n + small (GRH progressions), and kSp P n (= truncatedSingular) is at least
  S(n)/4 outside O(N / z) even n, z = Nat.log 4 P, which is of size loglog N.
-/

open Finset

noncomputable section

namespace KcSpe

-- @@ singular

theorem singular_two_kC2 : 1 ≤ 2 * KcSq.kC2 := by
  have h := KcSq.kC2P_mul_le_kC2 10 (by norm_num)
  have h10 : KcSq.kC2P 10 = 3/4 * (15/16) * (35/36) := by
    simp only [KcSq.kC2P, Finset.prod_range_succ, Finset.prod_range_zero, KcSq.kTwin]
    norm_num
  rw [h10] at h
  norm_num at h
  linarith

theorem singular_one_le_prod (s : Finset ℕ) (f : ℕ → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  exact Finset.prod_induction f (fun x => 1 ≤ x)
    (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) (le_refl 1) h

theorem singular_ratio_ge_one (s : Finset ℕ) (hs : ∀ p ∈ s, 2 < p) :
    1 ≤ ∏ p ∈ s, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  apply singular_one_le_prod
  intro p hp
  have h2 : (2:ℝ) < p := by exact_mod_cast hs p hp
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- multiples of d in Icc (N+1) (2N+1) -/
theorem singular_mult_count (N d : ℕ) (hd : 1 ≤ d) :
    (((Icc (N + 1) (2 * N + 1)).filter (fun n => d ∣ n)).card : ℝ) ≤ 2 * ((N : ℝ) + 1) / d := by
  have hsub : (Icc (N + 1) (2 * N + 1)).filter (fun n => d ∣ n) ⊆
      (Ioc 0 (2 * N + 1)).filter (fun n => d ∣ n) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn ⊢
    omega
  have h1 := Finset.card_le_card hsub
  rw [Nat.Ioc_filter_dvd_card_eq_div] at h1
  have h2 : (((2 * N + 1) / d : ℕ) : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) / d := Nat.cast_div_le
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  calc (((Icc (N + 1) (2 * N + 1)).filter (fun n => d ∣ n)).card : ℝ)
      ≤ (((2 * N + 1) / d : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ ((2 * N + 1 : ℕ) : ℝ) / d := h2
    _ ≤ 2 * ((N : ℝ) + 1) / d := by
        apply div_le_div_of_nonneg_right _ hd'.le
        push_cast; linarith

theorem singular_tele_eq (z m : ℕ) (hz : 1 ≤ z) :
    ∑ k ∈ Ioc z (z + m), 1 / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / (z : ℝ) - 1 / ((z + m : ℕ) : ℝ) := by
  induction m with
  | zero => rw [Nat.add_zero, Finset.Ioc_self]; simp
  | succ m ih =>
    rw [show z + (m + 1) = (z + m) + 1 by ring, Finset.sum_Ioc_succ_top (by omega), ih]
    have h1 : (1:ℝ) ≤ ((z + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ z + m)
    simp only [Nat.cast_succ]
    generalize ((z + m : ℕ) : ℝ) = a at h1 ⊢
    have ha : a ≠ 0 := by positivity
    have ha1 : a + 1 ≠ 0 := by positivity
    have key : 1 / ((a + 1) * (a + 1 - 1)) = 1 / a - 1 / (a + 1) := by
      rw [add_sub_cancel_right]
      field_simp
      ring
    rw [key]
    ring

theorem singular_tele (z M : ℕ) (hz : 1 ≤ z) :
    ∑ k ∈ Ioc z M, 1 / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 / (z : ℝ) := by
  have hsub : Ioc z M ⊆ Ioc z (z + M) := by
    intro k hk; simp only [Finset.mem_Ioc] at hk ⊢; omega
  have hnn : ∀ k ∈ Ioc z (z + M), k ∉ Ioc z M → 0 ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
    intro k hk _
    simp only [Finset.mem_Ioc] at hk
    have : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    apply div_nonneg zero_le_one
    nlinarith
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub hnn) ?_
  rw [singular_tele_eq z M hz]
  have : 0 ≤ 1 / ((z + M : ℕ) : ℝ) := by positivity
  linarith

theorem singular_ratio_le_exp (s : Finset ℕ) (hs : ∀ p ∈ s, 2 < p) :
    ∏ p ∈ s, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ Real.exp (∑ p ∈ s, 1 / ((p : ℝ) - 2)) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p hp
    have h2 : (2:ℝ) < p := by exact_mod_cast hs p hp
    apply div_nonneg <;> linarith
  · intro p hp
    have h2 : (2:ℝ) < p := by exact_mod_cast hs p hp
    have e : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 / ((p : ℝ) - 2) + 1 := by
      field_simp [show (p:ℝ) - 2 ≠ 0 by linarith]
      ring
    rw [e]
    exact Real.add_one_le_exp _

/-- sum over n of the prime-reciprocal weights -/
theorem singular_weight_sum (N z : ℕ) (hz : 3 ≤ z) :
    ∑ n ∈ Icc (N + 1) (2 * N + 1),
      ∑ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z < p), 1 / ((p : ℝ) - 2)
      ≤ 4 * ((N : ℝ) + 1) / (z : ℝ) := by
  set Q := (Ioc z (2 * N + 1)).filter Nat.Prime with hQ
  have hstep1 : ∀ n ∈ Icc (N + 1) (2 * N + 1),
      ∑ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z < p), 1 / ((p : ℝ) - 2)
      ≤ ∑ p ∈ Q, (if p ∣ n then 1 / ((p : ℝ) - 2) else 0) := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Finset.mem_filter, Nat.mem_primeFactors, hQ, Finset.mem_Ioc] at hp ⊢
      obtain ⟨⟨⟨hpp, hpn, _⟩, _⟩, hzp⟩ := hp
      have := Nat.le_of_dvd (by omega) hpn
      exact ⟨⟨⟨hzp, by omega⟩, hpp⟩, hpn⟩
    · intro p hp _
      simp only [Finset.mem_filter, hQ, Finset.mem_Ioc] at hp
      have : (2:ℝ) < p := by exact_mod_cast (by omega : 2 < p)
      apply div_nonneg zero_le_one; linarith
  refine le_trans (Finset.sum_le_sum hstep1) ?_
  rw [Finset.sum_comm]
  have hstep2 : ∀ p ∈ Q, ∑ n ∈ Icc (N + 1) (2 * N + 1), (if p ∣ n then 1 / ((p : ℝ) - 2) else 0)
      ≤ 4 * ((N : ℝ) + 1) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    simp only [Finset.mem_filter, hQ, Finset.mem_Ioc] at hp
    have hp3 : (3:ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc := singular_mult_count N p (by omega)
    have hpos : (0:ℝ) < 1 / ((p : ℝ) - 2) := by apply div_pos zero_lt_one; linarith
    calc (((Icc (N + 1) (2 * N + 1)).filter (fun n => p ∣ n)).card : ℝ) * (1 / ((p : ℝ) - 2))
        ≤ 2 * ((N : ℝ) + 1) / p * (1 / ((p : ℝ) - 2)) := mul_le_mul_of_nonneg_right hc hpos.le
      _ ≤ 4 * ((N : ℝ) + 1) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        have hN : (0:ℝ) ≤ (N : ℝ) + 1 := by positivity
        rw [div_mul_div_comm, mul_one, mul_one_div, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
        have : (p:ℝ) * ((p:ℝ) - 1) ≤ 2 * ((p:ℝ) * ((p:ℝ) - 2)) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this hN]
  refine le_trans (Finset.sum_le_sum hstep2) ?_
  rw [← Finset.mul_sum]
  have hsub : Q ⊆ Ioc z (2 * N + 1) := Finset.filter_subset _ _
  have hnn : ∀ k ∈ Ioc z (2 * N + 1), k ∉ Q → 0 ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
    intro k hk _
    simp only [Finset.mem_Ioc] at hk
    have : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    apply div_nonneg zero_le_one
    nlinarith
  have h1 := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub hnn)
    (singular_tele z (2 * N + 1) (by omega))
  have hN : (0:ℝ) ≤ 4 * ((N : ℝ) + 1) := by positivity
  calc 4 * ((N : ℝ) + 1) * ∑ p ∈ Q, 1 / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ 4 * ((N : ℝ) + 1) * (1 / (z : ℝ)) := mul_le_mul_of_nonneg_left h1 hN
    _ = 4 * ((N : ℝ) + 1) / (z : ℝ) := by ring

theorem singular_abs_local_le (n p : ℕ) (hp : 2 ≤ p) :
    |GoldbachDensity.localTerm n p| ≤
      1 / ((p : ℝ) - 1) ^ 2 + (if p ∣ n then 1 / ((p : ℝ) - 1) else 0) := by
  have h1 : (1:ℝ) ≤ (p:ℝ) - 1 := by
    have : (2:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have ha : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
  have hb : 0 ≤ 1 / ((p : ℝ) - 1) := by apply div_nonneg zero_le_one; linarith
  unfold GoldbachDensity.localTerm
  split_ifs with h
  · rw [abs_of_nonneg hb]; linarith
  · rw [abs_div, abs_neg, abs_one, abs_of_nonneg (sq_nonneg _)]; linarith

theorem singular_avg_subset (N : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ∑ n ∈ Icc (N + 1) (2 * N + 1), ∏ p ∈ s, |GoldbachDensity.localTerm n p| ≤
      2 * ((N : ℝ) + 1) * ∏ p ∈ s, (1 / ((p : ℝ) - 1) / (p : ℝ) + 1 / ((p : ℝ) - 1) ^ 2) := by
  classical
  set a : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1) ^ 2 with ha
  set b : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1) with hb
  have hbnn : ∀ p ∈ s, 0 ≤ b p := by
    intro p hp
    have : (2:ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
    simp only [hb]; apply div_nonneg zero_le_one; linarith
  have hann : ∀ p, 0 ≤ a p := fun p => by simp only [ha]; positivity
  have step1 : ∀ n ∈ Icc (N + 1) (2 * N + 1), ∏ p ∈ s, |GoldbachDensity.localTerm n p| ≤
      ∑ t ∈ s.powerset, (∏ p ∈ t, (if p ∣ n then b p else 0)) * ∏ p ∈ s \ t, a p := by
    intro n _
    rw [← Finset.prod_add]
    apply Finset.prod_le_prod₀
    · intro p _; exact abs_nonneg _
    · intro p hp
      rw [add_comm]
      have := singular_abs_local_le n p (hs p hp).two_le
      split_ifs at this ⊢ <;> simpa [ha, hb] using this
  refine le_trans (Finset.sum_le_sum step1) ?_
  rw [Finset.sum_comm]
  have step2 : ∀ t ∈ s.powerset,
      ∑ n ∈ Icc (N + 1) (2 * N + 1), (∏ p ∈ t, (if p ∣ n then b p else 0)) * ∏ p ∈ s \ t, a p ≤
        2 * ((N : ℝ) + 1) * ((∏ p ∈ t, (b p / (p : ℝ))) * ∏ p ∈ s \ t, a p) := by
    intro t ht
    have hts : t ⊆ s := Finset.mem_powerset.mp ht
    have hA : 0 ≤ ∏ p ∈ s \ t, a p := Finset.prod_nonneg (fun p _ => hann p)
    have hB : 0 ≤ ∏ p ∈ t, b p := Finset.prod_nonneg (fun p hp => hbnn p (hts hp))
    simp only [Finset.prod_ite_zero]
    rw [← Finset.sum_mul]
    have hd1 : 1 ≤ ∏ p ∈ t, p := by
      apply Nat.one_le_iff_ne_zero.mpr
      rw [Finset.prod_ne_zero_iff]
      intro p hp; exact (hs p (hts hp)).ne_zero
    have hcount := singular_mult_count N (∏ p ∈ t, p) hd1
    have hsub : (Icc (N + 1) (2 * N + 1)).filter (fun n => ∀ p ∈ t, p ∣ n) ⊆
        (Icc (N + 1) (2 * N + 1)).filter (fun n => (∏ p ∈ t, p) ∣ n) := by
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, Finset.prod_primes_dvd n (fun p hp => (hs p (hts hp)).prime) hn.2⟩
    have hc2 : (((Icc (N + 1) (2 * N + 1)).filter (fun n => ∀ p ∈ t, p ∣ n)).card : ℝ) ≤
        2 * ((N : ℝ) + 1) / ((∏ p ∈ t, p : ℕ) : ℝ) :=
      le_trans (by exact_mod_cast Finset.card_le_card hsub) hcount
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Nat.cast_prod] at hc2
    have hpos : (0:ℝ) < ∏ p ∈ t, (p : ℝ) := by
      apply Finset.prod_pos; intro p hp; exact_mod_cast (hs p (hts hp)).pos
    calc (((Icc (N + 1) (2 * N + 1)).filter (fun n => ∀ p ∈ t, p ∣ n)).card : ℝ) *
          (∏ p ∈ t, b p) * ∏ p ∈ s \ t, a p
        ≤ 2 * ((N : ℝ) + 1) / (∏ p ∈ t, (p : ℝ)) * (∏ p ∈ t, b p) * ∏ p ∈ s \ t, a p := by
          apply mul_le_mul_of_nonneg_right _ hA
          exact mul_le_mul_of_nonneg_right hc2 hB
      _ = 2 * ((N : ℝ) + 1) * ((∏ p ∈ t, (b p / (p : ℝ))) * ∏ p ∈ s \ t, a p) := by
          rw [show (∏ p ∈ t, (b p / (p : ℝ))) = (∏ p ∈ t, b p) / ∏ p ∈ t, (p : ℝ) from
            Finset.prod_div_distrib _ _]
          ring
  refine le_trans (Finset.sum_le_sum step2) ?_
  rw [← Finset.mul_sum, ← Finset.prod_add]

theorem singular_diff_eq (S T : Finset ℕ) (h : T ⊆ S) (x : ℕ → ℝ) :
    ∏ p ∈ S, (1 + x p) - ∏ p ∈ T, (1 + x p) = ∑ s ∈ S.powerset \ T.powerset, ∏ p ∈ s, x p := by
  rw [Finset.prod_one_add, Finset.prod_one_add,
    ← Finset.sum_sdiff (Finset.powerset_mono.mpr h)]
  ring

theorem singular_primesThrough_mono {z P : ℕ} (h : z ≤ P) :
    GoldbachDensity.primesThrough z ⊆ GoldbachDensity.primesThrough P := by
  intro p hp
  simp only [GoldbachDensity.primesThrough, Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨by omega, hp.2⟩

theorem singular_g_le (p : ℕ) (hp : 2 ≤ p) :
    1 / ((p : ℝ) - 1) / (p : ℝ) + 1 / ((p : ℝ) - 1) ^ 2 ≤ 4 * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (0:ℝ) < (p:ℝ) - 1 := by linarith
  have h0 : (0:ℝ) < p := by linarith
  rw [div_div, div_add_div _ _ (by positivity) (by positivity), mul_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have : (0:ℝ) ≤ ((p:ℝ) - 1) * (p:ℝ) := by positivity
  nlinarith [mul_pos h1 h0, mul_pos (mul_pos h1 h0) h1]

theorem singular_g_sum (S : Finset ℕ) (a M : ℕ) (ha : 1 ≤ a) (hS : S ⊆ Ioc a M)
    (h2 : ∀ p ∈ S, 2 ≤ p) :
    ∑ p ∈ S, (1 / ((p : ℝ) - 1) / (p : ℝ) + 1 / ((p : ℝ) - 1) ^ 2) ≤ 4 / (a : ℝ) := by
  have hnn : ∀ k ∈ Ioc a M, k ∉ S → 0 ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
    intro k hk _
    simp only [Finset.mem_Ioc] at hk
    have : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    apply div_nonneg zero_le_one
    nlinarith
  have h1 := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hS hnn) (singular_tele a M ha)
  calc ∑ p ∈ S, (1 / ((p : ℝ) - 1) / (p : ℝ) + 1 / ((p : ℝ) - 1) ^ 2)
      ≤ ∑ p ∈ S, 4 * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
        Finset.sum_le_sum (fun p hp => singular_g_le p (h2 p hp))
    _ = 4 * ∑ p ∈ S, (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by rw [Finset.mul_sum]
    _ ≤ 4 * (1 / (a : ℝ)) := by linarith
    _ = 4 / (a : ℝ) := by ring

theorem singular_prod_le_exp (S : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ S, 0 ≤ g p) :
    ∏ p ∈ S, (1 + g p) ≤ Real.exp (∑ p ∈ S, g p) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p hp; linarith [hg p hp]
  · intro p _; rw [add_comm]; exact Real.add_one_le_exp _

theorem singular_coprime_prod (a : ℕ) (s : Finset ℕ) (ha : Nat.Prime a) (has : a ∉ s)
    (hs : ∀ p ∈ s, Nat.Prime p) : Nat.Coprime a (∏ p ∈ s, p) := by
  apply Nat.Coprime.prod_right
  intro i hi
  exact (Nat.coprime_primes ha (hs i hi)).mpr (fun h => has (h ▸ hi))

theorem singular_sqf_prod (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha : Nat.Prime a := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ p ∈ s, Nat.Prime p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    exact Nat.squarefree_mul_iff.mpr
      ⟨singular_coprime_prod a s ha has hs', Irreducible.squarefree ha, ih hs'⟩

theorem singular_F_mul (n a b : ℕ) (hab : Nat.Coprime a b) :
    (((ArithmeticFunction.moebius (a * b) : ℤ) : ℝ) / (Nat.totient (a * b) : ℝ)) ^ 2 *
      (((ArithmeticFunction.moebius ((a * b) / Nat.gcd (a * b) n) : ℤ) : ℝ) *
        (Nat.totient (Nat.gcd (a * b) n) : ℝ)) =
    ((((ArithmeticFunction.moebius a : ℤ) : ℝ) / (Nat.totient a : ℝ)) ^ 2 *
      (((ArithmeticFunction.moebius (a / Nat.gcd a n) : ℤ) : ℝ) * (Nat.totient (Nat.gcd a n) : ℝ))) *
    ((((ArithmeticFunction.moebius b : ℤ) : ℝ) / (Nat.totient b : ℝ)) ^ 2 *
      (((ArithmeticFunction.moebius (b / Nat.gcd b n) : ℤ) : ℝ) * (Nat.totient (Nat.gcd b n) : ℝ))) := by
  have hg : Nat.gcd (a * b) n = Nat.gcd a n * Nat.gcd b n := by
    rw [Nat.gcd_comm, Nat.Coprime.gcd_mul n hab, Nat.gcd_comm n a, Nat.gcd_comm n b]
  have hga : Nat.gcd a n ∣ a := Nat.gcd_dvd_left a n
  have hgb : Nat.gcd b n ∣ b := Nat.gcd_dvd_left b n
  have hq : (a * b) / (Nat.gcd a n * Nat.gcd b n) = (a / Nat.gcd a n) * (b / Nat.gcd b n) :=
    (Nat.div_mul_div_comm hga hgb).symm
  have hcq : Nat.Coprime (a / Nat.gcd a n) (b / Nat.gcd b n) :=
    Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hga)
      (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hgb) hab)
  have hcg : Nat.Coprime (Nat.gcd a n) (Nat.gcd b n) :=
    Nat.Coprime.coprime_dvd_left hga (Nat.Coprime.coprime_dvd_right hgb hab)
  have hm := ArithmeticFunction.isMultiplicative_moebius
  rw [hg, hq, hm.map_mul_of_coprime hab, hm.map_mul_of_coprime hcq, Nat.totient_mul hab,
    Nat.totient_mul hcg]
  push_cast
  by_cases ha0 : (Nat.totient a : ℝ) = 0
  · rw [ha0]; simp
  by_cases hb0 : (Nat.totient b : ℝ) = 0
  · rw [hb0]; simp
  field_simp

theorem singular_F_prime (n p : ℕ) (hp : Nat.Prime p) :
    (((ArithmeticFunction.moebius p : ℤ) : ℝ) / (Nat.totient p : ℝ)) ^ 2 *
      (((ArithmeticFunction.moebius (p / Nat.gcd p n) : ℤ) : ℝ) * (Nat.totient (Nat.gcd p n) : ℝ)) =
    GoldbachDensity.localTerm n p := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (p:ℝ) - 1 ≠ 0 := by linarith
  rw [ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp]
  unfold GoldbachDensity.localTerm
  by_cases hd : p ∣ n
  · simp only [hd, ↓reduceIte]
    rw [Nat.gcd_eq_left hd, Nat.div_self hp.pos, ArithmeticFunction.moebius_apply_one,
      Nat.totient_prime hp]
    push_cast [Nat.cast_sub hp.one_le]
    field_simp
  · have hc : Nat.gcd p n = 1 := (Nat.Prime.coprime_iff_not_dvd hp).mpr hd
    simp only [hd, ↓reduceIte]
    rw [hc, Nat.div_one, ArithmeticFunction.moebius_apply_prime hp, Nat.totient_one]
    push_cast [Nat.cast_sub hp.one_le]
    field_simp

theorem singular_F_prod (n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (((ArithmeticFunction.moebius (∏ p ∈ s, p) : ℤ) : ℝ) / (Nat.totient (∏ p ∈ s, p) : ℝ)) ^ 2 *
      (((ArithmeticFunction.moebius ((∏ p ∈ s, p) / Nat.gcd (∏ p ∈ s, p) n) : ℤ) : ℝ) *
        (Nat.totient (Nat.gcd (∏ p ∈ s, p) n) : ℝ)) =
    GoldbachDensity.localProduct n s := by
  induction s using Finset.induction_on with
  | empty => simp [GoldbachDensity.localProduct]
  | insert a s has ih =>
    have ha : Nat.Prime a := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ p ∈ s, Nat.Prime p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert has, singular_F_mul n a _ (singular_coprime_prod a s ha has hs'),
      ih hs', singular_F_prime n a ha]
    unfold GoldbachDensity.localProduct
    rw [Finset.prod_insert has]

theorem singular_term_re (r n : ℕ) :
    (kmf r ^ 2 * kc r n).re =
      if Squarefree r then
        (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 *
          (((ArithmeticFunction.moebius (r / Nat.gcd r n) : ℤ) : ℝ) * (Nat.totient (Nat.gcd r n) : ℝ))
      else 0 := by
  unfold kmf
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  split_ifs with h
  · have e : kc r n = SingleN2sMain.ramanujanSum r n := rfl
    rw [e, SingleN2sMain.ramanujanSum_squarefree h]
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

theorem singular_D_nonneg (n P z : ℕ) (hzP : z ≤ P) :
    0 ≤ ∏ p ∈ GoldbachDensity.primesThrough P, (1 + |GoldbachDensity.localTerm n p|) -
        ∏ p ∈ GoldbachDensity.primesThrough z, (1 + |GoldbachDensity.localTerm n p|) := by
  rw [singular_diff_eq _ _ (singular_primesThrough_mono hzP)]
  apply Finset.sum_nonneg
  intro s _
  exact Finset.prod_nonneg (fun p _ => abs_nonneg _)

theorem singular_trunc_close (n P z : ℕ) (hzP : primorial z ≤ P) (hz : z ≤ P) :
    |GoldbachDensity.truncatedSingular n P -
        ∏ p ∈ GoldbachDensity.primesThrough z, (1 + GoldbachDensity.localTerm n p)| ≤
      ∏ p ∈ GoldbachDensity.primesThrough P, (1 + |GoldbachDensity.localTerm n p|) -
        ∏ p ∈ GoldbachDensity.primesThrough z, (1 + |GoldbachDensity.localTerm n p|) := by
  have hsub := singular_primesThrough_mono hz
  rw [singular_diff_eq _ _ hsub, Finset.prod_one_add]
  unfold GoldbachDensity.truncatedSingular
  rw [← Finset.sum_sdiff (Finset.powerset_mono.mpr hsub)]
  have hin : ∀ s ∈ (GoldbachDensity.primesThrough z).powerset,
      (if GoldbachDensity.modulusOf s ≤ P then GoldbachDensity.localProduct n s else 0) =
        ∏ p ∈ s, GoldbachDensity.localTerm n p := by
    intro s hs
    have hs' := Finset.mem_powerset.mp hs
    have hm : GoldbachDensity.modulusOf s ≤ P := by
      refine le_trans ?_ hzP
      unfold GoldbachDensity.modulusOf primorial
      exact Finset.prod_le_prod_of_subset_of_one_le hs'
        (fun p hp _ => (Finset.mem_filter.mp hp).2.one_le)
    simp only [hm, ↓reduceIte]
    rfl
  rw [Finset.sum_congr rfl hin, add_sub_cancel_right]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro s _
  split_ifs
  · unfold GoldbachDensity.localProduct
    rw [Finset.abs_prod]
  · simp only [abs_zero]
    exact Finset.prod_nonneg (fun p _ => abs_nonneg _)

theorem singular_good (n P z : ℕ) (hn : 0 < n) (he : Even n) (hz : 3 ≤ z) (hzP : 4 ^ z ≤ P)
    (hD : ∏ p ∈ GoldbachDensity.primesThrough P, (1 + |GoldbachDensity.localTerm n p|) -
        ∏ p ∈ GoldbachDensity.primesThrough z, (1 + |GoldbachDensity.localTerm n p|) ≤ 1 / 4)
    (hB : ∏ p ∈ ((n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z < p) : Finset ℕ),
        (((p : ℕ) : ℝ) - 1) / (((p : ℕ) : ℝ) - 2) ≤ 2) :
    KcSq.kS n / 4 ≤ GoldbachDensity.truncatedSingular n P := by
  have hz4 : z ≤ P := le_trans (Nat.lt_pow_self (by norm_num)).le hzP
  have hclose := singular_trunc_close n P z (le_trans (primorial_le_four_pow z) hzP) hz4
  have hE := KcSq.finite_singular_identity n z hn he (by omega)
  set E := ∏ p ∈ GoldbachDensity.primesThrough z, (1 + GoldbachDensity.localTerm n p) with hEdef
  set F := n.primeFactors.filter (fun p => 2 < p) with hF
  have hF2 : ∀ p ∈ F, 2 < p := fun p hp => (Finset.mem_filter.mp hp).2
  set A := ∏ p ∈ F.filter (fun p => p ≤ z), ((p : ℝ) - 1) / ((p : ℝ) - 2) with hA
  set B := ∏ p ∈ F.filter (fun p => z < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) with hBdef
  have hA1 : 1 ≤ A := singular_ratio_ge_one _ (fun p hp => hF2 p (Finset.mem_filter.mp hp).1)
  have hB1 : 1 ≤ B := singular_ratio_ge_one _ (fun p hp => hF2 p (Finset.mem_filter.mp hp).1)
  have hS : KcSq.kS n = 2 * KcSq.kC2 * (B * A) := by
    unfold KcSq.kS
    rw [← Finset.prod_filter_mul_prod_filter_not F (fun p => z < p)]
    have hc : F.filter (fun p => ¬ z < p) = F.filter (fun p => p ≤ z) :=
      Finset.filter_congr (fun p _ => not_lt)
    rw [hc]
  have h2C := singular_two_kC2
  have hCP := KcSq.kC2_le_kC2P z
  have hCP0 := KcSq.kC2P_pos z
  have hE1 : 1 ≤ E := by
    rw [hE]
    nlinarith
  have hSE : KcSq.kS n ≤ E * B := by
    rw [hS, hE]
    have hAB : 0 ≤ B * A := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hCP hAB]
  have h1 := (abs_le.mp (le_trans hclose hD)).1
  nlinarith


/-- kSp is the truncated singular series of GrhGoldbachExceptionDensity: by
SingleN2sMain.ramanujanSum_squarefree, for squarefree r, kmf r ^ 2 * kc r n
= mu(r/g) phi(g) / phi(r)^2 (g = gcd r n) = product over p | r of localTerm n p, and squarefree
r <= P correspond to the subsets s of primesThrough P with modulusOf s <= P. -/
theorem sp_eq_truncated (P n : ℕ) (hn : 0 < n) :
    (kSp P n).re = GoldbachDensity.truncatedSingular n P := by
  have _hn := hn
  unfold kSp GoldbachDensity.truncatedSingular
  rw [Complex.re_sum]
  simp only [singular_term_re]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  apply Finset.sum_nbij' (fun s => GoldbachDensity.modulusOf s) (fun r => r.primeFactors)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_powerset] at hs
    have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hs.1 hp)).2
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, hs.2⟩, singular_sqf_prod s hpr⟩
    apply Nat.one_le_iff_ne_zero.mpr
    unfold GoldbachDensity.modulusOf
    rw [Finset.prod_ne_zero_iff]
    intro p hp; exact (hpr p hp).ne_zero
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro p hp
      have hp' := Nat.mem_primeFactors.mp hp
      simp only [GoldbachDensity.primesThrough, Finset.mem_filter, Finset.mem_range]
      have := Nat.le_of_dvd (by omega) hp'.2.1
      exact ⟨by omega, hp'.1⟩
    · unfold GoldbachDensity.modulusOf
      rw [Nat.prod_primeFactors_of_squarefree hr.2]
      exact hr.1.2
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_powerset] at hs
    exact Nat.primeFactors_prod (fun p hp => (Finset.mem_filter.mp (hs.1 hp)).2)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr
    exact Nat.prod_primeFactors_of_squarefree hr.2
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_powerset] at hs
    have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hs.1 hp)).2
    exact (singular_F_prod n s hpr).symm

/-- Average of the large-prime part.  Expand the product of (1 + |localTerm n p|) over subsets;
|localTerm n p| <= 1/(p-1)^2 + [p | n]/(p-1), and the number of n in [N+1, 2N+1] divisible
by d is at most 2(N+1)/d; so the sum is at most 2(N+1) times (prod over p <= P of (1 + g p)
minus prod over p <= z of (1 + g p)) with g p = 1/(p-1)^2 + 1/(p(p-1)) <= 4/p^2. -/
theorem trunc_tail_avg : ∃ C : ℝ, 0 < C ∧ ∀ (N P z : ℕ), 2 ≤ z → z ≤ P →
    ∑ n ∈ Icc (N + 1) (2 * N + 1),
      (∏ p ∈ GoldbachDensity.primesThrough P, (1 + |GoldbachDensity.localTerm n p|) -
        ∏ p ∈ GoldbachDensity.primesThrough z, (1 + |GoldbachDensity.localTerm n p|)) ≤
      C * ((N : ℝ) + 1) / (z : ℝ) := by
  refine ⟨8 * Real.exp 8, by positivity, ?_⟩
  intro N P z hz hzP
  set SP := GoldbachDensity.primesThrough P with hSP
  set Sz := GoldbachDensity.primesThrough z with hSz
  have hsub : Sz ⊆ SP := singular_primesThrough_mono hzP
  have hprime : ∀ p ∈ SP, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  set g : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1) / (p : ℝ) + 1 / ((p : ℝ) - 1) ^ 2 with hg
  have hgnn : ∀ p ∈ SP, 0 ≤ g p := by
    intro p hp
    have : (2:ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
    simp only [hg]
    have : (0:ℝ) < (p:ℝ) - 1 := by linarith
    positivity
  have step1 : ∑ n ∈ Icc (N + 1) (2 * N + 1),
      (∏ p ∈ SP, (1 + |GoldbachDensity.localTerm n p|) - ∏ p ∈ Sz, (1 + |GoldbachDensity.localTerm n p|))
      ≤ 2 * ((N : ℝ) + 1) * (∏ p ∈ SP, (1 + g p) - ∏ p ∈ Sz, (1 + g p)) := by
    simp only [singular_diff_eq SP Sz hsub]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    have hs' : s ⊆ SP := Finset.mem_powerset.mp (Finset.mem_sdiff.mp hs).1
    exact singular_avg_subset N s (fun p hp => hprime p (hs' hp))
  refine le_trans step1 ?_
  -- bound the product difference
  have hsplit := Finset.prod_sdiff (f := fun p => 1 + g p) hsub
  have hz1 : (1:ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
  have hEz : ∏ p ∈ Sz, (1 + g p) ≤ Real.exp 4 := by
    refine le_trans (singular_prod_le_exp Sz g (fun p hp => hgnn p (hsub hp))) ?_
    apply Real.exp_le_exp.mpr
    have := singular_g_sum Sz 1 z le_rfl (by
        intro p hp
        simp only [hSz, GoldbachDensity.primesThrough, Finset.mem_filter, Finset.mem_range,
          Finset.mem_Ioc] at hp ⊢
        have := hp.2.two_le
        omega)
      (fun p hp => (hprime p (hsub hp)).two_le)
    calc ∑ p ∈ Sz, g p ≤ 4 / ((1:ℕ):ℝ) := this
      _ = 4 := by norm_num
  have hEz0 : 0 ≤ ∏ p ∈ Sz, (1 + g p) :=
    Finset.prod_nonneg (fun p hp => by linarith [hgnn p (hsub hp)])
  have hy : ∑ p ∈ SP \ Sz, g p ≤ 4 / (z : ℝ) := by
    apply singular_g_sum (SP \ Sz) z P (by omega)
    · intro p hp
      simp only [hSz, hSP, GoldbachDensity.primesThrough, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_range, Finset.mem_Ioc] at hp ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hp
      have : ¬ p < z + 1 := fun h => h3 ⟨h, h2⟩
      omega
    · intro p hp; exact (hprime p (Finset.mem_sdiff.mp hp).1).two_le
  have hy0 : 0 ≤ ∑ p ∈ SP \ Sz, g p :=
    Finset.sum_nonneg (fun p hp => hgnn p (Finset.mem_sdiff.mp hp).1)
  have hT := singular_prod_le_exp (SP \ Sz) g (fun p hp => hgnn p (Finset.mem_sdiff.mp hp).1)
  set y := ∑ p ∈ SP \ Sz, g p with hydef
  have hy4 : y ≤ 4 := by
    refine le_trans hy ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  have hexp : Real.exp y - 1 ≤ y * Real.exp 4 := by
    have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
    have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp y ≤ Real.exp 4 := Real.exp_le_exp.mpr hy4
    have h4 : 0 < Real.exp y := Real.exp_pos y
    nlinarith [mul_le_mul_of_nonneg_left h1 h4.le, mul_le_mul_of_nonneg_left h3 hy0]
  have hdiff : ∏ p ∈ SP, (1 + g p) - ∏ p ∈ Sz, (1 + g p) ≤ Real.exp 4 * (4 / (z : ℝ) * Real.exp 4) := by
    rw [← hsplit]
    have e : (∏ p ∈ SP \ Sz, (1 + g p)) * ∏ p ∈ Sz, (1 + g p) - ∏ p ∈ Sz, (1 + g p) =
        (∏ p ∈ Sz, (1 + g p)) * ((∏ p ∈ SP \ Sz, (1 + g p)) - 1) := by ring
    rw [e]
    have hT1 : (∏ p ∈ SP \ Sz, (1 + g p)) - 1 ≤ 4 / (z : ℝ) * Real.exp 4 := by
      have := mul_le_mul_of_nonneg_right hy (Real.exp_pos 4).le
      linarith
    have hpos : 0 ≤ 4 / (z : ℝ) * Real.exp 4 := by positivity
    calc (∏ p ∈ Sz, (1 + g p)) * ((∏ p ∈ SP \ Sz, (1 + g p)) - 1)
        ≤ (∏ p ∈ Sz, (1 + g p)) * (4 / (z : ℝ) * Real.exp 4) :=
          mul_le_mul_of_nonneg_left hT1 hEz0
      _ ≤ Real.exp 4 * (4 / (z : ℝ) * Real.exp 4) := mul_le_mul_of_nonneg_right hEz hpos
  have hN : (0:ℝ) ≤ 2 * ((N : ℝ) + 1) := by positivity
  calc 2 * ((N : ℝ) + 1) * (∏ p ∈ SP, (1 + g p) - ∏ p ∈ Sz, (1 + g p))
      ≤ 2 * ((N : ℝ) + 1) * (Real.exp 4 * (4 / (z : ℝ) * Real.exp 4)) :=
        mul_le_mul_of_nonneg_left hdiff hN
    _ = 8 * Real.exp 8 * ((N : ℝ) + 1) / (z : ℝ) := by
        rw [show (8:ℝ) = 4 + 4 by norm_num, Real.exp_add]
        ring

/-- Few n have a large product over their prime factors above z: the product exceeds 2 only if
the sum over p | n, p > z of 1/(p-2) exceeds log 2 > 1/2; count by Markov with the bound
2(N+1)/p for the multiples of p in [N+1, 2N+1]. -/
theorem big_prime_count : ∃ C : ℝ, 0 < C ∧ ∀ (N z : ℕ), 3 ≤ z →
    (((Icc (N + 1) (2 * N + 1)).filter (fun n =>
      (2 : ℝ) < ∏ p ∈ ((n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z < p) : Finset ℕ),
        (((p : ℕ) : ℝ) - 1) / (((p : ℕ) : ℝ) - 2))).card : ℝ) ≤ C * ((N : ℝ) + 1) / (z : ℝ) := by
  refine ⟨8, by norm_num, ?_⟩
  intro N z hz
  set f : ℕ → ℝ := fun n =>
    ∑ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z < p), 1 / ((p : ℝ) - 2)
    with hf
  have hfnn : ∀ n, 0 ≤ f n := by
    intro n
    apply Finset.sum_nonneg
    intro p hp
    simp only [Finset.mem_filter] at hp
    have : (2:ℝ) < p := by exact_mod_cast hp.1.2
    apply div_nonneg zero_le_one; linarith
  set B := (Icc (N + 1) (2 * N + 1)).filter (fun n =>
      (2 : ℝ) < ∏ p ∈ ((n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z < p) : Finset ℕ),
        (((p : ℕ) : ℝ) - 1) / (((p : ℕ) : ℝ) - 2)) with hB
  have hbad : ∀ n ∈ B, (1:ℝ) ≤ 2 * f n := by
    intro n hn
    have h2 := (Finset.mem_filter.mp hn).2
    have h3 := singular_ratio_le_exp ((n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z < p))
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
    have h4 : (2:ℝ) < Real.exp (f n) := lt_of_lt_of_le h2 h3
    have h5 : Real.log 2 < f n := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h4
    have h6 := Real.log_two_gt_d9
    linarith
  have hcard := Finset.card_nsmul_le_sum B (fun n => 2 * f n) 1 hbad
  simp only [nsmul_eq_mul, mul_one] at hcard
  have hBsub : B ⊆ Icc (N + 1) (2 * N + 1) := Finset.filter_subset _ _
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n => 2 * f n) hBsub
    (fun n _ _ => by have := hfnn n; linarith)
  have hw := singular_weight_sum N z hz
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsub
  rw [← Finset.mul_sum] at hcard
  have hw' : ∑ i ∈ Icc (N + 1) (2 * N + 1), f i ≤ 4 * ((N : ℝ) + 1) / (z : ℝ) := hw
  calc (B.card : ℝ) ≤ 2 * (4 * ((N : ℝ) + 1) / (z : ℝ)) := by linarith
    _ = 8 * ((N : ℝ) + 1) / (z : ℝ) := by ring

/-- S(n) >= 2 C2 >= 1: KcSq.kC2P_mul_le_kC2 at P = 10 gives kC2 >= (3/4)(15/16)(35/36)(4/5)
> 1/2, and every factor (p-1)/(p-2) with p > 2 is >= 1. -/
theorem kS_ge_one (n : ℕ) : 1 ≤ KcSq.kS n := by
  have h1 := singular_two_kC2
  have h2 := singular_ratio_ge_one (n.primeFactors.filter (fun p => 2 < p))
    (fun p hp => (Finset.mem_filter.mp hp).2)
  unfold KcSq.kS
  nlinarith

/-- Combination.  Subsets of primesThrough z have modulus <= primorial z <= 4^z <= P
(primorial_le_four_pow), so truncatedSingular n P = E + T with
E = prod over p <= z of (1 + localTerm n p) = 2 kC2P z * prod over p | n, 2 < p <= z of
(p-1)/(p-2) (KcSq.finite_singular_identity) and |T| bounded by the difference in
trunc_tail_avg.  E >= 1 (as in kS_ge_one, kC2P z >= kC2), and
kS n <= E * (product over p | n, p > z) by KcSq.kC2_le_kC2P.  Outside the n with |T| > 1/4
(Markov with trunc_tail_avg) and the n of big_prime_count:
truncatedSingular >= E - 1/4 >= 3E/4 >= 3 kS n / 8. -/
theorem trunc_bad_count : ∃ C : ℝ, 0 < C ∧ ∀ (N P z : ℕ), 3 ≤ z → 4 ^ z ≤ P →
    (((Icc (N + 1) (2 * N + 1)).filter (fun n => Even n ∧
      GoldbachDensity.truncatedSingular n P < KcSq.kS n / 4)).card : ℝ) ≤
      C * ((N : ℝ) + 1) / (z : ℝ) := by
  obtain ⟨C1, hC1, hT⟩ := trunc_tail_avg
  obtain ⟨C2, hC2, hBc⟩ := big_prime_count
  refine ⟨4 * C1 + C2, by positivity, ?_⟩
  intro N P z hz hzP
  have hz4 : z ≤ P := le_trans (Nat.lt_pow_self (by norm_num)).le hzP
  set I := Icc (N + 1) (2 * N + 1) with hI
  set D : ℕ → ℝ := fun n =>
    ∏ p ∈ GoldbachDensity.primesThrough P, (1 + |GoldbachDensity.localTerm n p|) -
        ∏ p ∈ GoldbachDensity.primesThrough z, (1 + |GoldbachDensity.localTerm n p|) with hDdef
  set X1 := I.filter (fun n => 1 / 4 < D n) with hX1
  set X2 := I.filter (fun n =>
      (2 : ℝ) < ∏ p ∈ ((n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z < p) : Finset ℕ),
        (((p : ℕ) : ℝ) - 1) / (((p : ℕ) : ℝ) - 2)) with hX2
  have hsub : I.filter (fun n => Even n ∧
      GoldbachDensity.truncatedSingular n P < KcSq.kS n / 4) ⊆ X1 ∪ X2 := by
    intro n hn
    obtain ⟨hnI, hev, hlt⟩ := Finset.mem_filter.mp hn
    have hn0 : 0 < n := by
      have := (Finset.mem_Icc.mp hnI).1
      omega
    rw [Finset.mem_union]
    by_contra hc
    rw [not_or] at hc
    obtain ⟨h1, h2⟩ := hc
    have h1' : D n ≤ 1 / 4 := by
      by_contra h
      exact h1 (Finset.mem_filter.mpr ⟨hnI, lt_of_not_ge h⟩)
    have h2' : ∏ p ∈ ((n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z < p) : Finset ℕ),
        (((p : ℕ) : ℝ) - 1) / (((p : ℕ) : ℝ) - 2) ≤ 2 := by
      by_contra h
      exact h2 (Finset.mem_filter.mpr ⟨hnI, lt_of_not_ge h⟩)
    have := singular_good n P z hn0 hev hz hzP h1' h2'
    linarith
  have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_union_le X1 X2)
  have hX1bound : (X1.card : ℝ) ≤ 4 * (C1 * ((N : ℝ) + 1) / (z : ℝ)) := by
    have hm : ∀ n ∈ X1, (1:ℝ) ≤ 4 * D n := by
      intro n hn
      have := (Finset.mem_filter.mp hn).2
      linarith
    have h1 := Finset.card_nsmul_le_sum X1 (fun n => 4 * D n) 1 hm
    simp only [nsmul_eq_mul, mul_one] at h1
    rw [← Finset.mul_sum] at h1
    have hX1I : X1 ⊆ I := Finset.filter_subset _ _
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := D) hX1I
      (fun n _ _ => singular_D_nonneg n P z hz4)
    have h3 := hT N P z (by omega) hz4
    have h3' : ∑ n ∈ I, D n ≤ C1 * ((N : ℝ) + 1) / (z : ℝ) := h3
    linarith
  have hX2bound : (X2.card : ℝ) ≤ C2 * ((N : ℝ) + 1) / (z : ℝ) := hBc N z hz
  have hcard' : (((I.filter (fun n => Even n ∧
      GoldbachDensity.truncatedSingular n P < KcSq.kS n / 4)).card : ℕ) : ℝ) ≤
      (X1.card : ℝ) + (X2.card : ℝ) := by exact_mod_cast hcard
  calc _ ≤ (X1.card : ℝ) + (X2.card : ℝ) := hcard'
    _ ≤ 4 * (C1 * ((N : ℝ) + 1) / (z : ℝ)) + C2 * ((N : ℝ) + 1) / (z : ℝ) :=
        (add_le_add hX1bound hX2bound)
    _ = (4 * C1 + C2) * ((N : ℝ) + 1) / (z : ℝ) := by ring

-- @@ final

theorem final_markov (I : Finset ℕ) (f : ℕ → ℝ) (a B : ℝ) (ha : 0 < a)
    (hsum : ∑ n ∈ I, f n ^ 2 ≤ B) : ((I.filter (fun n => a < f n)).card : ℝ) * a ^ 2 ≤ B := by
  have h1 : ((I.filter (fun n => a < f n)).card : ℝ) * a ^ 2 =
      ∑ n ∈ I.filter (fun n => a < f n), a ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ n ∈ I.filter (fun n => a < f n), a ^ 2 ≤ ∑ n ∈ I.filter (fun n => a < f n), f n ^ 2 := by
    apply Finset.sum_le_sum
    intro n hn
    have := (Finset.mem_filter.1 hn).2
    exact pow_le_pow_left₀ ha.le this.le 2
  have h3 : ∑ n ∈ I.filter (fun n => a < f n), f n ^ 2 ≤ ∑ n ∈ I, f n ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n _ _ => sq_nonneg (f n))
  linarith

theorem final_kWb_one (Nn H X n t : ℕ) (hX : X = 4 * Nn) (hH : 10 * H ≤ Nn) (hN1 : 1 ≤ Nn)
    (m : ℕ) (hmlo : (n : ℝ) - (t : ℝ) ≤ (m : ℝ)) (hmhi : (m : ℝ) ≤ (n : ℝ) + (t : ℝ))
    (hn : n ∈ Icc (Nn + 1) (2 * Nn + 1)) (ht : t ∈ Icc 1 H) :
    kWb ((m : ℝ) / (X : ℝ)) = 1 := by
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.1 hn
  obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.1 ht
  have rn1 : (Nn : ℝ) + 1 ≤ n := by exact_mod_cast hn1
  have rn2 : (n : ℝ) ≤ 2 * Nn + 1 := by exact_mod_cast hn2
  have rt2 : (t : ℝ) ≤ H := by exact_mod_cast ht2
  have rH : 10 * (H : ℝ) ≤ Nn := by exact_mod_cast hH
  have rN1 : (1 : ℝ) ≤ Nn := by exact_mod_cast hN1
  have rX : (X : ℝ) = 4 * Nn := by rw [hX]; push_cast; ring
  have hXpos : (0 : ℝ) < X := by rw [rX]; linarith
  apply (kWb_props).2.2.2.2
  · rw [le_div_iff₀ hXpos, rX]; linarith
  · rw [div_le_iff₀ hXpos, rX]; linarith

theorem final_sum_minus (H X P Nn : ℕ) (hX : X = 4 * Nn) (hH : 10 * H ≤ Nn) (hN1 : 1 ≤ Nn) :
    ∑ n ∈ Icc (Nn + 1) (2 * Nn + 1), ‖(kRm H n : ℂ) - kMm P H n‖ ^ 2 ≤
      ∫ α in (0 : ℝ)..1, ‖kA H α‖ ^ 2 * ‖kY X α - kYr P X α‖ ^ 2 := by
  set v : ℕ → ℂ := fun m => ((kWb ((m : ℝ) / (X : ℝ)) * kw m : ℝ) : ℂ) -
    (kWb ((m : ℝ) / (X : ℝ)) : ℂ) * krho P m with hv
  have hI : ∀ n ∈ Icc (Nn + 1) (2 * Nn + 1), ∀ t ∈ Icc 1 H, t ≤ n ∧ n - t ∈ Icc 1 X := by
    intro n hn t ht
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.1 hn
    obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.1 ht
    refine ⟨by omega, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  have key := bessel_minus H X kw v (Icc (Nn + 1) (2 * Nn + 1)) hI
  have hL : ∀ n ∈ Icc (Nn + 1) (2 * Nn + 1), (kRm H n : ℂ) - kMm P H n =
      ∑ t ∈ Icc 1 H, (kw t : ℂ) * v (n - t) := by
    intro n hn
    unfold kRm kMm
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    have htn : t ≤ n := (hI n hn t ht).1
    have hw : kWb (((n - t : ℕ) : ℝ) / (X : ℝ)) = 1 := by
      have hc : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := by rw [Nat.cast_sub htn]
      have ht0 : (0 : ℝ) ≤ t := by positivity
      exact final_kWb_one Nn H X n t hX hH hN1 (n - t)
        (by rw [hc]) (by rw [hc]; linarith) hn ht
    simp only [hv, hw]
    push_cast
    ring
  have hR : ∀ α : ℝ, ∑ m ∈ Icc 1 X, v m * kee ((m : ℝ) * α) = kY X α - kYr P X α := by
    intro α
    unfold kY kYr
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    simp only [hv]
    ring
  calc ∑ n ∈ Icc (Nn + 1) (2 * Nn + 1), ‖(kRm H n : ℂ) - kMm P H n‖ ^ 2
      = ∑ n ∈ Icc (Nn + 1) (2 * Nn + 1), ‖∑ t ∈ Icc 1 H, (kw t : ℂ) * v (n - t)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [hL n hn]
    _ ≤ _ := key
    _ = ∫ α in (0 : ℝ)..1, ‖kA H α‖ ^ 2 * ‖kY X α - kYr P X α‖ ^ 2 := by
        congr 1
        funext α
        rw [hR α]
        rfl

theorem final_sum_plus (H X P Nn : ℕ) (hX : X = 4 * Nn) (hH : 10 * H ≤ Nn) (hN1 : 1 ≤ Nn) :
    ∑ n ∈ Icc (Nn + 1) (2 * Nn + 1), ‖(kRp H n : ℂ) - kMp P H n‖ ^ 2 ≤
      ∫ α in (0 : ℝ)..1, ‖kA H α‖ ^ 2 * ‖kY X α - kYr P X α‖ ^ 2 := by
  set v : ℕ → ℂ := fun m => ((kWb ((m : ℝ) / (X : ℝ)) * kw m : ℝ) : ℂ) -
    (kWb ((m : ℝ) / (X : ℝ)) : ℂ) * krho P m with hv
  have hI : ∀ n ∈ Icc (Nn + 1) (2 * Nn + 1), ∀ t ∈ Icc 1 H, n + t ∈ Icc 1 X := by
    intro n hn t ht
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.1 hn
    obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.1 ht
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have key := bessel_plus H X kw v (Icc (Nn + 1) (2 * Nn + 1)) hI
  have hL : ∀ n ∈ Icc (Nn + 1) (2 * Nn + 1), (kRp H n : ℂ) - kMp P H n =
      ∑ t ∈ Icc 1 H, (kw t : ℂ) * v (n + t) := by
    intro n hn
    unfold kRp kMp
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    have hw : kWb (((n + t : ℕ) : ℝ) / (X : ℝ)) = 1 := by
      have hc : ((n + t : ℕ) : ℝ) = (n : ℝ) + (t : ℝ) := by push_cast; ring
      have ht0 : (0 : ℝ) ≤ t := by positivity
      exact final_kWb_one Nn H X n t hX hH hN1 (n + t)
        (by rw [hc]; linarith) (by rw [hc]) hn ht
    simp only [hv, hw]
    push_cast
    ring
  have hR : ∀ α : ℝ, ∑ m ∈ Icc 1 X, v m * kee ((m : ℝ) * α) = kY X α - kYr P X α := by
    intro α
    unfold kY kYr
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    simp only [hv]
    ring
  calc ∑ n ∈ Icc (Nn + 1) (2 * Nn + 1), ‖(kRp H n : ℂ) - kMp P H n‖ ^ 2
      = ∑ n ∈ Icc (Nn + 1) (2 * Nn + 1), ‖∑ t ∈ Icc 1 H, (kw t : ℂ) * v (n + t)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [hL n hn]
    _ ≤ _ := key
    _ = ∫ α in (0 : ℝ)..1, ‖kA H α‖ ^ 2 * ‖kY X α - kYr P X α‖ ^ 2 := by
        congr 1
        funext α
        rw [hR α]
        rfl

theorem final_count_arith (a H Cv X N L LL : ℝ) (hH : 0 < H) (hLL : 0 < LL) (hle : LL ≤ L)
    (hX0 : 0 ≤ X) (hX : X ≤ 4 * N) (hCv : 0 < Cv)
    (h : a * (H / 16) ^ 2 ≤ Cv * X * H ^ 2 / L) : a ≤ 1024 * Cv * N / LL := by
  have hL : 0 < L := lt_of_lt_of_le hLL hle
  have h1 : a ≤ 256 * Cv * X / L := by
    rw [le_div_iff₀ hL]
    rw [le_div_iff₀ hL] at h
    have hH2 : 0 < H ^ 2 := by positivity
    by_contra hc
    replace hc := not_le.mp hc
    have := mul_pos (sub_pos.2 hc) hH2
    nlinarith
  have h2 : 256 * Cv * X / L ≤ 256 * Cv * X / LL :=
    div_le_div_of_nonneg_left (by positivity) hLL hle
  have h3 : 256 * Cv * X / LL ≤ 1024 * Cv * N / LL := by
    apply div_le_div_of_nonneg_right _ hLL.le
    nlinarith
  linarith

theorem final_lower (R : ℝ) (M Sp : ℂ) (H : ℕ) (S Nθ : ℝ)
    (hR : ‖(R : ℂ) - M‖ ≤ (H : ℝ) / 16) (hM : ‖M - (H : ℂ) * Sp‖ ≤ (H : ℝ) / 16)
    (hT : S / 4 ≤ Sp.re) (hS : 1 ≤ S) (hH : Nθ / 2 ≤ (H : ℝ)) :
    R ≥ 1 / 16 * Nθ * S := by
  have e : (R : ℂ) = (H : ℂ) * Sp + (M - (H : ℂ) * Sp) + ((R : ℂ) - M) := by ring
  have hre : R = (H : ℝ) * Sp.re + (M - (H : ℂ) * Sp).re + ((R : ℂ) - M).re := by
    have h0 := congrArg Complex.re e
    have hmul : ((H : ℂ) * Sp).re = (H : ℝ) * Sp.re := by simp
    rw [Complex.ofReal_re, Complex.add_re, Complex.add_re, hmul] at h0
    exact h0
  have b1 := neg_abs_le (M - (H : ℂ) * Sp).re
  have b2 := Complex.abs_re_le_norm (M - (H : ℂ) * Sp)
  have b3 := neg_abs_le ((R : ℂ) - M).re
  have b4 := Complex.abs_re_le_norm ((R : ℂ) - M)
  have hH0 : (0 : ℝ) ≤ H := by positivity
  have c1 : (H : ℝ) * (S / 4) ≤ (H : ℝ) * Sp.re := mul_le_mul_of_nonneg_left hT hH0
  have c2 : (H : ℝ) ≤ (H : ℝ) * S := by nlinarith
  have c3 : Nθ / 2 * S ≤ (H : ℝ) * S := mul_le_mul_of_nonneg_right hH (by linarith)
  nlinarith

/-- Assembly for large N with c = 1/16.  Let Nn = floor N, H = kH θ N, X = kX N = 4 Nn,
P = kP H, z = kz P, I = Icc (Nn+1) (2Nn+1) (contains Icc (Nn+1) (floor (2N))).
For n in I and t <= H, n -+ t lies in [11X/50, 39X/50] (params: 10 H <= Nn), so kWb = 1 there
and bessel_minus / bessel_plus with u = kw, v m = kWb(m/X) kw m - kWb(m/X) krho P m give
sum over I of |kRm H n - kMm P H n|^2 <= variance bound C X H^2 / log X (same for plus).
For even n outside {|kRm - kMm| > H/16}, {|kRp - kMp| > H/16} (Markov: <= 512 C X / log X)
and the trunc_bad_count set (with sp_eq_truncated): kRm H n >= H (kSp P n).re - H/16 - H/16
>= H kS/4 - H/8 >= H kS/8 >= (N^θ/2) kS/16 (model_pointwise, params, kS_ge_one,
H >= N^θ/2); same for kRp.  Total count <= C (N+1)/z + C' X / log X <= C'' N / loglog N
(params: loglog N <= z and loglog N <= log X). -/
theorem exceptions_core (θ : ℝ) (hθ1 : 1 / 15 < θ) (hθ2 : θ < 1) :
    ∃ c C N0 : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℝ, N0 ≤ N → 16 ≤ N →
      (((Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n ∧
        ¬ (kRm (kH θ N) n ≥ c * N ^ θ * KcSq.kS n ∧ kRp (kH θ N) n ≥ c * N ^ θ * KcSq.kS n))).card
          : ℝ) ≤ C * N / Real.log (Real.log N) := by
  classical
  obtain ⟨Cv, hCv, Nv, hvar⟩ := variance θ (by linarith) hθ2
  obtain ⟨Cm, hCm, hmod⟩ := model_pointwise
  obtain ⟨Ct, hCt, htr⟩ := trunc_bad_count
  obtain ⟨Np, hpar⟩ := params θ (by linarith) hθ2 (16 * Cm + 10) (by linarith)
  refine ⟨1 / 16, 2 * Ct + 2048 * Cv, max (max Np Nv) 16, by norm_num, by positivity, ?_⟩
  intro N hN0 hN16
  have hNp : Np ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN0
  have hNv : Nv ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN0
  obtain ⟨p1, _, p3, _, _, _, p7, p8, p9, p10⟩ := hpar N hNp
  have hV := hvar N hNv
  set Nn := Nat.floor N with hNn
  set H := kH θ N with hHdef
  set X := kX N with hXdef
  set P := kP H with hPdef
  set z := kz P with hzdef
  have hH0 : (0 : ℝ) ≤ H := by positivity
  have hK10 : (10 : ℝ) ≤ H := by linarith
  have h10H : (10 : ℝ) * H ≤ Nn := by
    have : (10 : ℝ) * H ≤ (16 * Cm + 10) * H := mul_le_mul_of_nonneg_right (by linarith) hH0
    linarith
  have h10Hn : 10 * H ≤ Nn := by exact_mod_cast h10H
  have hHn : 10 ≤ H := by exact_mod_cast hK10
  have hNn1 : 1 ≤ Nn := by omega
  have hXeq : X = 4 * Nn := by rw [hXdef]; rfl
  have hP1 : 1 ≤ P := by
    have : 0 < Nat.log 2 (H + 2) := Nat.log_pos (by norm_num) (by omega)
    rw [hPdef]
    exact Nat.one_le_pow _ _ this
  have hz3 : 3 ≤ z := by
    have : (3 : ℝ) ≤ z := by linarith
    exact_mod_cast this
  have hzP : 4 ^ z ≤ P := Nat.pow_log_le_self 4 (by omega)
  have hll : 0 < Real.log (Real.log N) := loglog_pos hN16
  have hN0' : (0 : ℝ) ≤ N := by linarith
  have hNnle : (Nn : ℝ) ≤ N := Nat.floor_le hN0'
  have hNnlt : N < (Nn : ℝ) + 1 := Nat.lt_floor_add_one N
  have hrp0 : (0 : ℝ) ≤ N ^ θ := Real.rpow_nonneg hN0' θ
  have hHle : (H : ℝ) ≤ N ^ θ := Nat.floor_le hrp0
  have hHlt : N ^ θ < (H : ℝ) + 1 := Nat.lt_floor_add_one (N ^ θ)
  have hHhalf : N ^ θ / 2 ≤ (H : ℝ) := by linarith
  have hXr : (X : ℝ) = 4 * Nn := by rw [hXeq]; push_cast; ring
  have hX0 : (0 : ℝ) ≤ X := by positivity
  have hX4 : (X : ℝ) ≤ 4 * N := by rw [hXr]; linarith
  have hHpos : (0 : ℝ) < H := by linarith
  -- model bounds
  have hMb : ∀ n : ℕ, H < n → ‖kMm P H n - (H : ℂ) * kSp P n‖ ≤ (H : ℝ) / 16 ∧
      ‖kMp P H n - (H : ℂ) * kSp P n‖ ≤ (H : ℝ) / 16 := by
    intro n hn
    obtain ⟨m1, m2⟩ := hmod P H n hP1 (by omega) hn
    have hQ : (0 : ℝ) ≤ (P : ℝ) ^ 2 * Real.sqrt (H : ℝ) *
        (Real.log (2 * (P : ℝ) * (H : ℝ))) ^ 2 := by positivity
    have : 16 * Cm * ((P : ℝ) ^ 2 * Real.sqrt (H : ℝ) * (Real.log (2 * (P : ℝ) * (H : ℝ))) ^ 2) ≤
        (16 * Cm + 10) * ((P : ℝ) ^ 2 * Real.sqrt (H : ℝ) *
          (Real.log (2 * (P : ℝ) * (H : ℝ))) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hQ
    constructor <;> linarith
  -- the sets
  set I := Icc (Nn + 1) (2 * Nn + 1) with hIdef
  set A := I.filter (fun n => (H : ℝ) / 16 < ‖(kRm H n : ℂ) - kMm P H n‖) with hAdef
  set B := I.filter (fun n => (H : ℝ) / 16 < ‖(kRp H n : ℂ) - kMp P H n‖) with hBdef
  set Cs := I.filter (fun n => Even n ∧ GoldbachDensity.truncatedSingular n P < KcSq.kS n / 4)
    with hCdef
  have hsub : (Icc (Nn + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n ∧
      ¬ (kRm H n ≥ 1 / 16 * N ^ θ * KcSq.kS n ∧ kRp H n ≥ 1 / 16 * N ^ θ * KcSq.kS n)) ⊆
      A ∪ B ∪ Cs := by
    intro n hn
    obtain ⟨hn1, heven, hneg⟩ := Finset.mem_filter.1 hn
    have hfl : Nat.floor (2 * N) ≤ 2 * Nn + 1 := by
      have a1 : ((Nat.floor (2 * N) : ℕ) : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
      have a2 : ((Nat.floor (2 * N) : ℕ) : ℝ) < 2 * Nn + 2 := by linarith
      have a3 : Nat.floor (2 * N) < 2 * Nn + 2 := by exact_mod_cast a2
      omega
    have hnI : n ∈ I := by
      obtain ⟨b1, b2⟩ := Finset.mem_Icc.1 hn1
      exact Finset.mem_Icc.2 ⟨b1, by omega⟩
    have hHn' : H < n := by
      obtain ⟨b1, _⟩ := Finset.mem_Icc.1 hn1
      omega
    by_cases c1 : (H : ℝ) / 16 < ‖(kRm H n : ℂ) - kMm P H n‖
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hnI, c1⟩))
    by_cases c2 : (H : ℝ) / 16 < ‖(kRp H n : ℂ) - kMp P H n‖
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hnI, c2⟩))
    by_cases c3 : GoldbachDensity.truncatedSingular n P < KcSq.kS n / 4
    · rw [hCdef, Finset.mem_union, Finset.mem_filter]
      exact Or.inr ⟨hnI, heven, c3⟩
    exfalso
    refine hneg ?_
    have hsp : KcSq.kS n / 4 ≤ (kSp P n).re := by
      rw [sp_eq_truncated P n (by omega)]
      exact not_lt.mp c3
    obtain ⟨mb1, mb2⟩ := hMb n hHn'
    exact ⟨final_lower (kRm H n) (kMm P H n) (kSp P n) H (KcSq.kS n) (N ^ θ)
        (not_lt.mp c1) mb1 hsp (kS_ge_one n) hHhalf,
      final_lower (kRp H n) (kMp P H n) (kSp P n) H (KcSq.kS n) (N ^ θ)
        (not_lt.mp c2) mb2 hsp (kS_ge_one n) hHhalf⟩
  have hcard : ((Icc (Nn + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n ∧
      ¬ (kRm H n ≥ 1 / 16 * N ^ θ * KcSq.kS n ∧ kRp H n ≥ 1 / 16 * N ^ θ * KcSq.kS n))).card ≤
      A.card + B.card + Cs.card := by
    refine le_trans (Finset.card_le_card hsub) ?_
    refine le_trans (Finset.card_union_le _ _) ?_
    have := Finset.card_union_le A B
    omega
  have hcardR : (((Icc (Nn + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n ∧
      ¬ (kRm H n ≥ 1 / 16 * N ^ θ * KcSq.kS n ∧ kRp H n ≥ 1 / 16 * N ^ θ * KcSq.kS n))).card : ℝ) ≤
      (A.card : ℝ) + B.card + Cs.card := by exact_mod_cast hcard
  have hLX : Real.log (Real.log N) ≤ Real.log (X : ℝ) := p10
  have hA : (A.card : ℝ) ≤ 1024 * Cv * N / Real.log (Real.log N) := by
    have m := final_markov I (fun n => ‖(kRm H n : ℂ) - kMm P H n‖) ((H : ℝ) / 16) _ (by positivity)
      (le_trans (final_sum_minus H X P Nn hXeq h10Hn hNn1) hV)
    exact final_count_arith _ _ Cv X N _ _ hHpos hll hLX hX0 hX4 hCv m
  have hB : (B.card : ℝ) ≤ 1024 * Cv * N / Real.log (Real.log N) := by
    have m := final_markov I (fun n => ‖(kRp H n : ℂ) - kMp P H n‖) ((H : ℝ) / 16) _ (by positivity)
      (le_trans (final_sum_plus H X P Nn hXeq h10Hn hNn1) hV)
    exact final_count_arith _ _ Cv X N _ _ hHpos hll hLX hX0 hX4 hCv m
  have hC : (Cs.card : ℝ) ≤ 2 * Ct * N / Real.log (Real.log N) := by
    have t1 := htr Nn P z hz3 hzP
    have hz0 : (0 : ℝ) < z := lt_of_lt_of_le hll p9
    have t2 : Ct * ((Nn : ℝ) + 1) / (z : ℝ) ≤ Ct * (2 * N) / (z : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCt.le) hz0.le
    have t3 : Ct * (2 * N) / (z : ℝ) ≤ Ct * (2 * N) / Real.log (Real.log N) :=
      div_le_div_of_nonneg_left (by positivity) hll p9
    have t4 : Ct * (2 * N) / Real.log (Real.log N) = 2 * Ct * N / Real.log (Real.log N) := by ring
    linarith
  have hsum : (2 * Ct + 2048 * Cv) * N / Real.log (Real.log N) =
      2 * Ct * N / Real.log (Real.log N) + 1024 * Cv * N / Real.log (Real.log N) +
        1024 * Cv * N / Real.log (Real.log N) := by ring
  linarith

/-- The let-form needed by reduction (proved: definitional unfolding). -/
theorem exceptions_letform : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ θ : ℝ, 1/15 < θ → θ < 1 → ∃ (cθ C N0 : ℝ), 0 < cθ ∧ 0 < C ∧ ∀ N : ℝ, N0 ≤ N → 16 ≤ N → let h := N ^ θ; (((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n ∧ ¬ ((∑ t ∈ Finset.Icc 1 (Nat.floor h), w t * w (n - t)) ≥ cθ * h * S n ∧ (∑ t ∈ Finset.Icc 1 (Nat.floor h), w t * w (n + t)) ≥ cθ * h * S n))).card : ℝ) ≤ C * N / Real.log (Real.log N)) := by
  classical
  intro w twin C2 S θ h1 h2
  obtain ⟨c, C, N0, hc, hC, hcore⟩ := exceptions_core θ h1 h2
  refine ⟨c, C, N0, hc, hC, ?_⟩
  intro N hN0 hN h
  refine le_trans (le_of_eq ?_) (hcore N hN0 hN)
  congr 2

end KcSpe

theorem Conjectures.Goldbach.KcDeviationSmallPrimeExistence : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ θ : ℝ, 1/15 < θ → θ < 1 → ∃ (cθ C : ℝ), 0 < cθ ∧ 0 < C ∧ ∀ N : ℝ, 16 ≤ N → let h := N ^ θ; (((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n ∧ ¬ ((∑ t ∈ Finset.Icc 1 (Nat.floor h), w t * w (n - t)) ≥ cθ * h * S n ∧ (∑ t ∈ Finset.Icc 1 (Nat.floor h), w t * w (n + t)) ≥ cθ * h * S n))).card : ℝ) ≤ C * N / Real.log (Real.log N)) :=
  KcSpe.reduction KcSpe.exceptions_letform
