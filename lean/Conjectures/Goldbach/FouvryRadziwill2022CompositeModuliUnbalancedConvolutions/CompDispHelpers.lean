import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.SmoothPoisson
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.PhaseTransform
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.Defs
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.LandreauShiu
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompPhaseTransform

open Finset BigOperators

namespace FouvryRadziwillComp

/-! ### Elementary Log, `compSet`, Congruence, and Bump Helpers -/

lemma comp_one_le_log_two_x {M N x : ℝ} (hN : 2 ≤ N) (hNM : N ≤ M)
    (hx : M * N / 2 ≤ x) : 1 ≤ Real.log (2 * x) := by
  have h2x : (4 : ℝ) ≤ 2 * x := by nlinarith
  have he : Real.exp 1 ≤ 2 * x := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) he

lemma comp_log_four_N_le {M N x : ℝ} (hN : 2 ≤ N) (hNM : N ≤ M)
    (hx : M * N / 2 ≤ x) : Real.log (4 * N) ≤ 2 * Real.log (2 * x) := by
  have hx2 : 2 ≤ x := by nlinarith
  have hNx : N ≤ x := by nlinarith
  have h1 : 4 * N ≤ (2 * x) ^ 2 := by nlinarith
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < 4 * N) h1
  rw [Real.log_pow] at hlog
  simpa using hlog

lemma comp_log_four_Q_le {M N x Q : ℝ} (hN : 2 ≤ N) (hNM : N ≤ M)
    (hx : M * N / 2 ≤ x) (hQ : 1 ≤ Q) (hQM : Q ≤ M) :
    Real.log (4 * Q) ≤ 2 * Real.log (2 * x) := by
  have hx2 : 2 ≤ x := by nlinarith
  have hMx : M ≤ x := by nlinarith
  have hQx : Q ≤ x := hQM.trans hMx
  have h1 : 4 * Q ≤ (2 * x) ^ 2 := by nlinarith
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < 4 * Q) h1
  rw [Real.log_pow] at hlog
  simpa using hlog

lemma comp_log_fortyTwo_x_le {M N x : ℝ} (hN : 2 ≤ N) (hNM : N ≤ M)
    (hx : M * N / 2 ≤ x) : Real.log (42 * x) ≤ 4 * Real.log (2 * x) := by
  have hx2 : 2 ≤ x := by nlinarith
  have h1 : 42 * x ≤ (2 * x) ^ 4 := by
    have hpow : (2 * x) ^ 4 = 16 * x ^ 4 := by ring
    have hx2_sq : 4 ≤ x ^ 2 := by nlinarith
    have hx3 : 8 ≤ x ^ 3 := by nlinarith
    have hx4 : 8 * x ≤ x ^ 4 := by
      have : x ^ 4 = x ^ 3 * x := by ring
      nlinarith
    linarith
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < 42 * x) h1
  rw [Real.log_pow] at hlog
  simpa using hlog

lemma comp_Q_le_M {M N x Q : ℝ} (hN : 2 ≤ N) (hNM : N ≤ M)
    (hx : M * N / 2 ≤ x) (hQ : 1 ≤ Q) (hQxM : Q * x ^ ((1 : ℝ) / 10) ≤ M) :
    Q ≤ M := by
  have hx1 : 1 ≤ x := by nlinarith
  have hrp : 1 ≤ x ^ ((1 : ℝ) / 10) := Real.one_le_rpow hx1 (by norm_num)
  nlinarith

lemma comp_norm_c_mul_conj_le_one {c : ℕ → ℂ} (hc : ∀ q, ‖c q‖ ≤ 1) (q₁ q₂ : ℕ) :
    ‖c q₁ * starRingEnd ℂ (c q₂)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_mul (hc q₁) (hc q₂) (norm_nonneg _) zero_le_one).trans (by norm_num)

lemma compSet_mem_props {Q : ℝ} (hQ : 1 ≤ Q) {a : ℤ} {q : ℕ}
    (hq : q ∈ compSet Q a) :
    1 ≤ q ∧ Nat.Coprime q a.natAbs ∧ ⌊Q⌋₊ ≤ q ∧ q ≤ ⌊2 * Q⌋₊ ∧
    Q / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q := by
  obtain ⟨hIcc, hq1, hcop⟩ := Finset.mem_filter.mp hq
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hIcc
  have hfl1 : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by norm_cast)
  have hQlt : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
  have hfl1R : (1 : ℝ) ≤ (⌊Q⌋₊ : ℝ) := by exact_mod_cast hfl1
  have hloR : (⌊Q⌋₊ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hlo
  have hhiR : (q : ℝ) ≤ 2 * Q := (Nat.le_floor_iff (by linarith)).mp hhi
  refine ⟨hq1, hcop, hlo, hhi, ?_, hhiR⟩
  linarith

lemma compSet_card_le {Q : ℝ} (hQ : 0 ≤ Q) (a : ℤ) :
    ((compSet Q a).card : ℝ) ≤ 2 * Q := by
  have hsub : compSet Q a ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := by
    intro q hq
    obtain ⟨hIcc, hq1, _⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨hq1, (Finset.mem_Icc.mp hIcc).2⟩
  have hc : (compSet Q a).card ≤ ⌊2 * Q⌋₊ := by
    calc (compSet Q a).card ≤ (Finset.Icc 1 ⌊2 * Q⌋₊).card := Finset.card_le_card hsub
      _ = ⌊2 * Q⌋₊ := by simp
  have hcR : ((compSet Q a).card : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by exact_mod_cast hc
  exact hcR.trans (Nat.floor_le (by linarith))

lemma compSet_subset_Icc_pos (Q : ℝ) (a : ℤ) :
    compSet Q a ⊆ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ => 1 ≤ q) := by
  intro q hq
  obtain ⟨hIcc, hq1, _⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hIcc, hq1⟩

lemma coprime_of_dvd_mul_sub_comp {q m n : ℕ} {a : ℤ}
    (hqa : Nat.Coprime q a.natAbs)
    (hdvd : (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) :
    Nat.Coprime m q ∧ Nat.Coprime n q := by
  have hcop_mn : Nat.Coprime (m * n) q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (m * n) q
    have hgq : g ∣ q := Nat.gcd_dvd_right (m * n) q
    have hgmn : g ∣ m * n := Nat.gcd_dvd_left (m * n) q
    have hg_sub : (g : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) := (Int.ofNat_dvd.mpr hgq).trans hdvd
    have hg_mnZ : (g : ℤ) ∣ ((m * n : ℕ) : ℤ) := Int.ofNat_dvd.mpr hgmn
    have hg_aZ : (g : ℤ) ∣ a := by
      have h := dvd_sub hg_mnZ hg_sub
      simpa using h
    have hg_a : g ∣ a.natAbs := Int.ofNat_dvd_left.mp hg_aZ
    exact Nat.eq_one_of_dvd_one (hqa.gcd_eq_one ▸ Nat.dvd_gcd hgq hg_a)
  exact Nat.coprime_mul_iff_left.mp hcop_mn

lemma mod_eq_gcd_of_dvd_mul_sub {q₁ q₂ m n₁ n₂ : ℕ} {a : ℤ}
    (hq₁a : Nat.Coprime q₁ a.natAbs)
    (hd1 : (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a))
    (hd2 : (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)) :
    n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ := by
  set δ := qGcd q₁ q₂
  have hδ1 : δ ∣ q₁ := Nat.gcd_dvd_left q₁ q₂
  have hδ2 : δ ∣ q₂ := Nat.gcd_dvd_right q₁ q₂
  have hcopm : Nat.Coprime m δ := (coprime_of_dvd_mul_sub_comp hq₁a hd1).1.coprime_dvd_right hδ1
  have h1 : (δ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) := (Int.ofNat_dvd.mpr hδ1).trans hd1
  have h2 : (δ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a) := (Int.ofNat_dvd.mpr hδ2).trans hd2
  have hsub : (δ : ℤ) ∣ (m : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ)) := by
    have h := dvd_sub h1 h2
    have heq : (((m * n₁ : ℕ) : ℤ) - a) - (((m * n₂ : ℕ) : ℤ) - a) =
        (m : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ)) := by push_cast; ring
    rwa [heq] at h
  have hndvd : (δ : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) :=
    hcopm.symm.isCoprime.dvd_of_dvd_mul_left hsub
  have hmodZ : (n₁ : ℤ) ≡ (n₂ : ℤ) [ZMOD (δ : ℤ)] := (Int.modEq_iff_dvd.mpr hndvd).symm
  exact Int.natCast_modEq_iff.mp hmodZ

lemma dvd_mul_sub_iff_modEq_comp {q m n : ℕ} {a : ℤ}
    (hq : 1 ≤ q) (hcop : Nat.Coprime n q) :
    (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) ↔
      (m : ℤ) ≡ a * (BettinChandee.invVal n q : ℤ) [ZMOD (q : ℤ)] := by
  have hinv : ((n : ℤ) * (BettinChandee.invVal n q : ℤ)) ≡ 1 [ZMOD (q : ℤ)] := by
    exact_mod_cast BettinChandee.invVal_mul_modEq hq hcop
  have h0 : (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) ↔ (m : ℤ) * (n : ℤ) ≡ a [ZMOD (q : ℤ)] := by
    rw [Nat.cast_mul]
    exact ⟨fun h => (Int.modEq_iff_dvd.mpr h).symm, fun h => Int.modEq_iff_dvd.mp h.symm⟩
  rw [h0]
  constructor
  · intro h
    have h1 := Int.ModEq.mul_right (BettinChandee.invVal n q : ℤ) h
    have h2 := Int.ModEq.mul_left (m : ℤ) hinv
    rw [mul_one] at h2
    rw [mul_assoc] at h1
    exact h2.symm.trans h1
  · intro h
    have h1 := Int.ModEq.mul_right (n : ℤ) h
    have h2 := Int.ModEq.mul_left a hinv
    rw [mul_one] at h2
    have hcomm : a * (BettinChandee.invVal n q : ℤ) * (n : ℤ) =
        a * ((n : ℤ) * (BettinChandee.invVal n q : ℤ)) := by ring
    rw [hcomm] at h1
    exact h1.trans h2

lemma psiBump_half_eq_zero {r : ℕ} (hr : 1 ≤ r) :
    FouvryRadziwill.psiBump r (1 / 2 : ℝ) = 0 := by
  have hcl : IsClosed {t : ℝ | FouvryRadziwill.psiBump r t = 0} :=
    isClosed_eq (FouvryRadziwill.psiBump_continuous hr) continuous_const
  have hsub : Set.Iio (1 / 2 : ℝ) ⊆ {t : ℝ | FouvryRadziwill.psiBump r t = 0} :=
    fun t ht => FouvryRadziwill.psiBump_eq_zero hr (Or.inl ht)
  have hmem : (1 / 2 : ℝ) ∈ closure (Set.Iio (1 / 2 : ℝ)) := by
    rw [closure_Iio (a := (1 / 2 : ℝ))]
    exact Set.mem_Iic.mpr le_rfl
  exact hcl.closure_subset_iff.mpr hsub hmem

lemma psiBump_ne_zero_mem_Ioc {r : ℕ} (hr : 1 ≤ r) {M : ℝ} (hM : 1 ≤ M) {m : ℕ}
    (hne : FouvryRadziwill.psiBump r ((m : ℝ) / M) ≠ 0) :
    m ∈ Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊ := by
  have hMpos : 0 < M := by linarith
  have hgt_half : (1 / 2 : ℝ) < (m : ℝ) / M := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hne (FouvryRadziwill.psiBump_eq_zero hr (Or.inl hlt))
    · rw [heq] at hne
      exact hne (psiBump_half_eq_zero hr)
  have hle_five : (m : ℝ) / M ≤ 5 / 2 := by
    by_contra hgt
    push Not at hgt
    exact hne (FouvryRadziwill.psiBump_eq_zero hr (Or.inr hgt))
  have hm_gt : M / 2 < (m : ℝ) := by
    have := (lt_div_iff₀ hMpos).mp hgt_half
    linarith
  have hm_le : (m : ℝ) ≤ 5 * M / 2 := by
    have := (div_le_iff₀ hMpos).mp hle_five
    linarith
  refine Finset.mem_Ioc.mpr ⟨?_, (Nat.le_floor_iff (by linarith)).mpr hm_le⟩
  have hfl : (⌊M / 2⌋₊ : ℝ) ≤ M / 2 := Nat.floor_le (by linarith)
  exact_mod_cast lt_of_le_of_lt hfl hm_gt

lemma mn_ne_a_of_mem_Ioc {M N x : ℝ} {a : ℤ} {m n : ℕ}
    (hN : 2 ≤ N) (_hNM : N ≤ M) (hx_hi : x ≤ 4 * M * N)
    (ha_le : (a.natAbs : ℝ) ≤ x / 12)
    (hm : m ∈ Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊)
    (hn : n ∈ FouvryRadziwill.dyadic2 N) :
    ((m * n : ℕ) : ℤ) ≠ a := by
  have hm_gt : M / 2 < (m : ℝ) := by
    have h1 : ⌊M / 2⌋₊ + 1 ≤ m := (Finset.mem_Ioc.mp hm).1
    have h2 : M / 2 < (⌊M / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (M / 2)
    have h3 : (⌊M / 2⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
    linarith
  have hn_gt : N < (n : ℝ) := FouvryRadziwill.dyadic2_gt (by linarith) hn
  have hmn_gt : M * N / 2 < ((m * n : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; nlinarith
  intro heq
  have hnat : m * n = a.natAbs := by
    have h := congrArg Int.natAbs heq
    rwa [Int.natAbs_natCast] at h
  have hR : ((m * n : ℕ) : ℝ) = (a.natAbs : ℝ) := by exact_mod_cast hnat
  nlinarith

lemma comp_psiBump_sum_Icc_le (r : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 ⌊3 * M⌋₊, FouvryRadziwill.psiBump r ((m : ℝ) / M) ≤ 3 * M := by
  calc
    ∑ m ∈ Finset.Icc 1 ⌊3 * M⌋₊, FouvryRadziwill.psiBump r ((m : ℝ) / M)
      ≤ ∑ _m ∈ Finset.Icc 1 ⌊3 * M⌋₊, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => FouvryRadziwill.psiBump_le_one r _
    _ = (⌊3 * M⌋₊ : ℝ) := by simp
    _ ≤ 3 * M := Nat.floor_le (by linarith)

/-! ### Divisor-Moment and Arithmetic-Progression Sum Helpers -/

lemma comp_sum_beta_norm_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N x : ℝ) (β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x →
      (∀ n ∈ FouvryRadziwill.dyadic2 N, ‖β n‖ ≤ FouvryRadziwill.tau n ^ k) →
      ∑ n ∈ FouvryRadziwill.dyadic2 N, ‖β n‖ ≤ C * N * (Real.log (2 * x)) ^ (2 ^ k) := by
  obtain ⟨C0, hC0, htau⟩ := FouvryRadziwill.sum_tau_pow_le k
  refine ⟨C0 * 2 * (2 : ℝ) ^ (2 ^ k), by positivity, fun M N x β hN hNM hx hβ => ?_⟩
  have hlog4N_nn : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
  have hlog_pow : (Real.log (4 * N)) ^ (2 ^ k) ≤
      (2 : ℝ) ^ (2 ^ k) * (Real.log (2 * x)) ^ (2 ^ k) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlog4N_nn (comp_log_four_N_le hN hNM hx) _
  calc
    ∑ n ∈ FouvryRadziwill.dyadic2 N, ‖β n‖
      ≤ ∑ n ∈ FouvryRadziwill.dyadic2 N, FouvryRadziwill.tau n ^ k :=
        Finset.sum_le_sum fun n hn => hβ n hn
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, FouvryRadziwill.tau n ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (FouvryRadziwill.dyadic2_subset_Icc (by linarith))
          fun _ _ _ => pow_nonneg (FouvryRadziwill.tau_nonneg _) k
    _ ≤ C0 * (2 * N) * (Real.log (2 * (2 * N))) ^ (2 ^ k) := htau (2 * N) (by linarith)
    _ = C0 * (2 * N) * (Real.log (4 * N)) ^ (2 ^ k) := by ring_nf
    _ ≤ C0 * (2 * N) * ((2 : ℝ) ^ (2 ^ k) * (Real.log (2 * x)) ^ (2 ^ k)) :=
        mul_le_mul_of_nonneg_left hlog_pow (by positivity)
    _ = (C0 * 2 * (2 : ℝ) ^ (2 ^ k)) * N * (Real.log (2 * x)) ^ (2 ^ k) := by ring

lemma comp_sum_biUnion_le_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, ∀ x ∈ t i, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x :=
      Finset.sum_nonneg fun x hx =>
        hf a (Finset.mem_insert_self a s) x (Finset.mem_inter.mp hx).1
    have hih := ih (fun i hi x hx => hf i (Finset.mem_insert_of_mem hi) x hx)
    linarith

lemma comp_card_dyadic2_mod_eq_le {N : ℝ} {δ r₀ : ℕ} (hN : 2 ≤ N) (hδ : 1 ≤ δ) :
    (((FouvryRadziwill.dyadic2 N).filter (fun n : ℕ => n % δ = r₀ % δ)).card : ℝ) ≤
      2 * N / (δ : ℝ) + 1 := by
  let S := (FouvryRadziwill.dyadic2 N).filter (fun n : ℕ => n % δ = r₀ % δ)
  have hcard_nat : S.card ≤ (⌊2 * N⌋₊ - ⌊N⌋₊) / δ + 1 := by
    by_cases hne : S.Nonempty
    · let m₀ : ℕ := S.min' hne
      have hm₀_mem : m₀ ∈ S := Finset.min'_mem S hne
      have hm₀_gt : ⌊N⌋₊ < m₀ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm₀_mem).1).1
      have hm₀_mod : m₀ % δ = r₀ % δ := (Finset.mem_filter.mp hm₀_mem).2
      have himg : S ⊆ (Finset.range ((⌊2 * N⌋₊ - ⌊N⌋₊) / δ + 1)).image (fun k => m₀ + δ * k) := by
        intro x hx
        have hx_le : x ≤ ⌊2 * N⌋₊ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).2
        have hx_mod : x % δ = r₀ % δ := (Finset.mem_filter.mp hx).2
        have hm₀_le_x : m₀ ≤ x := Finset.min'_le S x hx
        have hx_div := Nat.div_add_mod x δ
        have hm₀_div := Nat.div_add_mod m₀ δ
        have hq_le : m₀ / δ ≤ x / δ := Nat.div_le_div_right hm₀_le_x
        let k : ℕ := x / δ - m₀ / δ
        have hdk : δ * k = x - m₀ := by
          have h1 : δ * (m₀ / δ) + δ * k = δ * (x / δ) := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hq_le]
          omega
        have hk_le : k ≤ (⌊2 * N⌋₊ - ⌊N⌋₊) / δ :=
          (Nat.le_div_iff_mul_le hδ).mpr (by rw [mul_comm, hdk]; omega)
        refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), ?_⟩
        omega
      calc S.card ≤ ((Finset.range ((⌊2 * N⌋₊ - ⌊N⌋₊) / δ + 1)).image (fun k => m₀ + δ * k)).card :=
            Finset.card_le_card himg
        _ ≤ (Finset.range ((⌊2 * N⌋₊ - ⌊N⌋₊) / δ + 1)).card := Finset.card_image_le
        _ = (⌊2 * N⌋₊ - ⌊N⌋₊) / δ + 1 := Finset.card_range _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hfl_le : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_mono (by linarith)
  have hdiff : ((⌊2 * N⌋₊ - ⌊N⌋₊ : ℕ) : ℝ) ≤ 2 * N := by
    rw [Nat.cast_sub hfl_le]
    have h1 : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
    have h2 : (0 : ℝ) ≤ (⌊N⌋₊ : ℝ) := Nat.cast_nonneg _
    linarith
  have hcR : (S.card : ℝ) ≤ (((⌊2 * N⌋₊ - ⌊N⌋₊) / δ : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
  have hdivR : (((⌊2 * N⌋₊ - ⌊N⌋₊) / δ : ℕ) : ℝ) ≤ 2 * N / (δ : ℝ) := by
    have h1 : (((⌊2 * N⌋₊ - ⌊N⌋₊) / δ : ℕ) : ℝ) ≤ ((⌊2 * N⌋₊ - ⌊N⌋₊ : ℕ) : ℝ) / (δ : ℝ) :=
      Nat.cast_div_le
    exact h1.trans (div_le_div_of_nonneg_right hdiff (Nat.cast_nonneg δ))
  linarith

lemma comp_sum_n_pair_mod_eq_small_delta (r₁ r₂ : ℕ) (hr₂ : 1 ≤ r₂) :
    ∃ (C : ℝ) (κ B : ℕ), 0 < C ∧
    ∀ (N : ℝ) (δ : ℕ),
      2 ≤ N → 1 ≤ δ → (δ : ℝ) ≤ N ^ ((1 : ℝ) / 4) →
      ∑ n₁ ∈ FouvryRadziwill.dyadic2 N,
        ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
          FouvryRadziwill.tau n₁ ^ r₁ * FouvryRadziwill.tau n₂ ^ r₂ ≤
        C * (N ^ 2 / (δ : ℝ)) * FouvryRadziwill.tau δ ^ B * (Real.log (4 * N)) ^ κ := by
  obtain ⟨C₁, hC₁, htau₁⟩ := FouvryRadziwill.sum_tau_pow_le r₁
  obtain ⟨C₂, κ₂, B₂, hC₂, hap⟩ := sum_tau_pow_ap_simple r₂ hr₂
  refine ⟨2 * C₁ * C₂, 2 ^ r₁ + κ₂, B₂, by positivity, fun N δ hN hδ hδ_le => ?_⟩
  have hNpos : 0 < N := by linarith
  have hδpos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hlog4N_nn : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
  have hU_le : (2 * N) ^ ((1 : ℝ) / 4) ≤ N / (δ : ℝ) := by
    rw [le_div_iff₀ hδpos]
    have h2N : (2 * N) ^ ((1 : ℝ) / 4) ≤ N ^ ((1 : ℝ) / 2) := by
      have h1 : 2 * N ≤ N ^ (2 : ℕ) := by nlinarith
      calc (2 * N) ^ ((1 : ℝ) / 4)
          ≤ (N ^ (2 : ℕ)) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by linarith) h1 (by norm_num)
        _ = (N ^ (2 : ℝ)) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_natCast N 2]; rfl
        _ = N ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_mul hNpos.le]; norm_num
    calc (2 * N) ^ ((1 : ℝ) / 4) * (δ : ℝ)
        ≤ N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 4) :=
          mul_le_mul h2N hδ_le hδpos.le (by positivity)
      _ = N ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hNpos]; norm_num
      _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = N := Real.rpow_one N
  have hlog_le : Real.log (2 * N) ≤ Real.log (4 * N) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog2N_nn : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hinner : ∀ n₁ ∈ FouvryRadziwill.dyadic2 N,
      ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
        FouvryRadziwill.tau n₂ ^ r₂ ≤
      C₂ * (N / (δ : ℝ)) * FouvryRadziwill.tau δ ^ B₂ * (Real.log (4 * N)) ^ κ₂ := by
    intro n₁ _
    have hfilt : (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ) =
        (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ => n₂ % δ = n₁ % δ) := by
      ext n₂; simp only [FouvryRadziwill.dyadic2, Finset.mem_filter, eq_comm]
    rw [hfilt]
    exact (hap N δ n₁ hN hδ hU_le).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2N_nn hlog_le κ₂)
        (mul_nonneg (mul_nonneg hC₂.le (by positivity))
          (pow_nonneg (FouvryRadziwill.tau_nonneg δ) B₂)))
  have hn1_bd : ∑ n₁ ∈ FouvryRadziwill.dyadic2 N, FouvryRadziwill.tau n₁ ^ r₁ ≤
      C₁ * (2 * N) * (Real.log (4 * N)) ^ (2 ^ r₁) := by
    calc ∑ n₁ ∈ FouvryRadziwill.dyadic2 N, FouvryRadziwill.tau n₁ ^ r₁
        ≤ ∑ n₁ ∈ Finset.Icc 1 ⌊2 * N⌋₊, FouvryRadziwill.tau n₁ ^ r₁ :=
          Finset.sum_le_sum_of_subset_of_nonneg (FouvryRadziwill.dyadic2_subset_Icc (by linarith))
            fun _ _ _ => pow_nonneg (FouvryRadziwill.tau_nonneg _) r₁
      _ ≤ C₁ * (2 * N) * (Real.log (2 * (2 * N))) ^ (2 ^ r₁) := htau₁ (2 * N) (by linarith)
      _ = C₁ * (2 * N) * (Real.log (4 * N)) ^ (2 ^ r₁) := by ring_nf
  calc
    ∑ n₁ ∈ FouvryRadziwill.dyadic2 N,
        ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
          FouvryRadziwill.tau n₁ ^ r₁ * FouvryRadziwill.tau n₂ ^ r₂
      = ∑ n₁ ∈ FouvryRadziwill.dyadic2 N, FouvryRadziwill.tau n₁ ^ r₁ *
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
            FouvryRadziwill.tau n₂ ^ r₂ :=
        Finset.sum_congr rfl fun n₁ _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ n₁ ∈ FouvryRadziwill.dyadic2 N, FouvryRadziwill.tau n₁ ^ r₁ *
          (C₂ * (N / (δ : ℝ)) * FouvryRadziwill.tau δ ^ B₂ * (Real.log (4 * N)) ^ κ₂) :=
        Finset.sum_le_sum fun n₁ hn₁ =>
          mul_le_mul_of_nonneg_left (hinner n₁ hn₁) (pow_nonneg (FouvryRadziwill.tau_nonneg n₁) r₁)
    _ = (∑ n₁ ∈ FouvryRadziwill.dyadic2 N, FouvryRadziwill.tau n₁ ^ r₁) *
          (C₂ * (N / (δ : ℝ)) * FouvryRadziwill.tau δ ^ B₂ * (Real.log (4 * N)) ^ κ₂) := by
        rw [← Finset.sum_mul]
    _ ≤ (C₁ * (2 * N) * (Real.log (4 * N)) ^ (2 ^ r₁)) *
          (C₂ * (N / (δ : ℝ)) * FouvryRadziwill.tau δ ^ B₂ * (Real.log (4 * N)) ^ κ₂) :=
        mul_le_mul_of_nonneg_right hn1_bd
          (mul_nonneg (mul_nonneg (mul_nonneg hC₂.le (by positivity))
            (pow_nonneg (FouvryRadziwill.tau_nonneg δ) B₂)) (pow_nonneg hlog4N_nn κ₂))
    _ = (2 * C₁ * C₂) * (N ^ 2 / (δ : ℝ)) * FouvryRadziwill.tau δ ^ B₂ *
          (Real.log (4 * N)) ^ (2 ^ r₁ + κ₂) := by rw [pow_add]; ring

lemma comp_sum_n_pair_mod_eq_large_delta (r₁ r₂ : ℕ) (hr₂ : 1 ≤ r₂) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
    ∀ (N D : ℝ) (δ : ℕ),
      2 ≤ N → 1 ≤ D → D ^ (10 : ℕ) < N → N ^ ((1 : ℝ) / 4) < (δ : ℝ) →
      ∑ n₁ ∈ FouvryRadziwill.dyadic2 N,
        ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
          FouvryRadziwill.tau n₁ ^ r₁ * FouvryRadziwill.tau n₂ ^ r₂ ≤
        C * (N ^ 2 / Real.sqrt D) * (Real.log (4 * N)) ^ κ := by
  obtain ⟨C₁, hC₁, htau₁⟩ := FouvryRadziwill.sum_tau_pow_le r₁
  have hε : (0 : ℝ) < 1 / (20 * (r₂ : ℝ)) := by
    have : (0 : ℝ) < (r₂ : ℝ) := by exact_mod_cast hr₂
    positivity
  obtain ⟨Cε, hCε, hdiv⟩ := BettinChandee.divisor_bound (1 / (20 * (r₂ : ℝ))) hε
  refine ⟨6 * C₁ * Cε ^ r₂ * (2 : ℝ) ^ ((1 : ℝ) / 20), 2 ^ r₁, by positivity,
    fun N D δ hN hD1 hDN hδ_gt => ?_⟩
  have hNpos : 0 < N := by linarith
  have hδpos : (0 : ℝ) < (δ : ℝ) := lt_trans (Real.rpow_pos_of_pos hNpos _) hδ_gt
  have hδ1 : 1 ≤ δ := by
    by_contra h0; push Not at h0; interval_cases δ; simp at hδpos
  have htau2_bd : ∀ n₂ ∈ FouvryRadziwill.dyadic2 N,
      FouvryRadziwill.tau n₂ ^ r₂ ≤ Cε ^ r₂ * (2 : ℝ) ^ ((1 : ℝ) / 20) * N ^ ((1 : ℝ) / 20) := by
    intro n₂ hn₂
    have hn2_pos : 1 ≤ n₂ := FouvryRadziwill.dyadic2_pos (by linarith) hn₂
    have hn2_le : (n₂ : ℝ) ≤ 2 * N := FouvryRadziwill.dyadic2_le (by linarith) hn₂
    have hb1 : FouvryRadziwill.tau n₂ ≤ Cε * (n₂ : ℝ) ^ (1 / (20 * (r₂ : ℝ))) := hdiv n₂ hn2_pos
    have hb2 : (n₂ : ℝ) ^ (1 / (20 * (r₂ : ℝ))) ≤ (2 * N) ^ (1 / (20 * (r₂ : ℝ))) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n₂) hn2_le hε.le
    have hb3 : FouvryRadziwill.tau n₂ ≤ Cε * (2 * N) ^ (1 / (20 * (r₂ : ℝ))) :=
      hb1.trans (mul_le_mul_of_nonneg_left hb2 hCε.le)
    have hpow := pow_le_pow_left₀ (FouvryRadziwill.tau_nonneg n₂) hb3 r₂
    have hr2_ne : (r₂ : ℝ) ≠ 0 := by positivity
    have hrp : ((2 * N) ^ (1 / (20 * (r₂ : ℝ)))) ^ r₂ = (2 * N) ^ ((1 : ℝ) / 20) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1; field_simp [hr2_ne]
    rw [mul_pow, hrp, Real.mul_rpow (by norm_num) hNpos.le] at hpow
    linarith only [hpow]
  have hsqrtD_le : Real.sqrt D ≤ N ^ ((1 : ℝ) / 5) := by
    have hD_nn : 0 ≤ D := by linarith
    have h1 : Real.sqrt D = (D ^ (10 : ℕ)) ^ ((1 : ℝ) / 20) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hD_nn]
      congr 1; norm_num
    rw [h1]
    calc (D ^ (10 : ℕ)) ^ ((1 : ℝ) / 20)
        ≤ N ^ ((1 : ℝ) / 20) := Real.rpow_le_rpow (by positivity) hDN.le (by norm_num)
      _ ≤ N ^ ((1 : ℝ) / 5) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hN_inv : N ^ ((1 : ℝ) / 20) / (δ : ℝ) ≤ 1 / Real.sqrt D := by
    have h1 : N ^ ((1 : ℝ) / 20) / (δ : ℝ) ≤ N ^ ((1 : ℝ) / 20) / N ^ ((1 : ℝ) / 4) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hNpos _) hδ_gt.le
    have h2 : N ^ ((1 : ℝ) / 20) / N ^ ((1 : ℝ) / 4) = 1 / N ^ ((1 : ℝ) / 5) := by
      rw [div_eq_div_iff (Real.rpow_pos_of_pos hNpos _).ne' (Real.rpow_pos_of_pos hNpos _).ne',
        one_mul, ← Real.rpow_add hNpos]
      congr 1; norm_num
    have h3 : 1 / N ^ ((1 : ℝ) / 5) ≤ 1 / Real.sqrt D :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) hsqrtD_le
    linarith
  have hN_inv2 : N ^ ((1 : ℝ) / 20) ≤ N / Real.sqrt D := by
    have h1 : N ^ ((1 : ℝ) / 20) * Real.sqrt D ≤ N ^ ((1 : ℝ) / 20) * N ^ ((1 : ℝ) / 5) :=
      mul_le_mul_of_nonneg_left hsqrtD_le (by positivity)
    have h2 : N ^ ((1 : ℝ) / 20) * N ^ ((1 : ℝ) / 5) = N ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have h3 : N ^ ((1 : ℝ) / 4) ≤ N := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N)
        (by norm_num : (1 : ℝ) / 4 ≤ 1)
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
    linarith
  have hcard_mul : (2 * N / (δ : ℝ) + 1) * N ^ ((1 : ℝ) / 20) ≤ 3 * N / Real.sqrt D := by
    have h1 : (2 * N / (δ : ℝ) + 1) * N ^ ((1 : ℝ) / 20) =
        2 * N * (N ^ ((1 : ℝ) / 20) / (δ : ℝ)) + N ^ ((1 : ℝ) / 20) := by ring
    rw [h1]
    have h2 : 2 * N * (N ^ ((1 : ℝ) / 20) / (δ : ℝ)) ≤ 2 * N * (1 / Real.sqrt D) :=
      mul_le_mul_of_nonneg_left hN_inv (by linarith)
    have h3 : 2 * N * (1 / Real.sqrt D) + N / Real.sqrt D = 3 * N / Real.sqrt D := by ring
    linarith
  have hinner : ∀ n₁ ∈ FouvryRadziwill.dyadic2 N,
      ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
        FouvryRadziwill.tau n₂ ^ r₂ ≤
      3 * Cε ^ r₂ * (2 : ℝ) ^ ((1 : ℝ) / 20) * (N / Real.sqrt D) := by
    intro n₁ _
    have hfilt : (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ) =
        (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => n₂ % δ = n₁ % δ) := by
      ext n₂; simp only [Finset.mem_filter, eq_comm]
    rw [hfilt]
    calc
      ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => n₂ % δ = n₁ % δ),
          FouvryRadziwill.tau n₂ ^ r₂
        ≤ ∑ _n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => n₂ % δ = n₁ % δ),
            (Cε ^ r₂ * (2 : ℝ) ^ ((1 : ℝ) / 20) * N ^ ((1 : ℝ) / 20)) :=
          Finset.sum_le_sum fun n₂ hn₂ => htau2_bd n₂ (Finset.mem_filter.mp hn₂).1
      _ = (((FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => n₂ % δ = n₁ % δ)).card : ℝ) *
            (Cε ^ r₂ * (2 : ℝ) ^ ((1 : ℝ) / 20) * N ^ ((1 : ℝ) / 20)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * N / (δ : ℝ) + 1) * (Cε ^ r₂ * (2 : ℝ) ^ ((1 : ℝ) / 20) * N ^ ((1 : ℝ) / 20)) :=
          mul_le_mul_of_nonneg_right (comp_card_dyadic2_mod_eq_le hN hδ1) (by positivity)
      _ = Cε ^ r₂ * (2 : ℝ) ^ ((1 : ℝ) / 20) * ((2 * N / (δ : ℝ) + 1) * N ^ ((1 : ℝ) / 20)) := by
          ring
      _ ≤ Cε ^ r₂ * (2 : ℝ) ^ ((1 : ℝ) / 20) * (3 * N / Real.sqrt D) :=
          mul_le_mul_of_nonneg_left hcard_mul (by positivity)
      _ = 3 * Cε ^ r₂ * (2 : ℝ) ^ ((1 : ℝ) / 20) * (N / Real.sqrt D) := by ring
  have hn1_bd : ∑ n₁ ∈ FouvryRadziwill.dyadic2 N, FouvryRadziwill.tau n₁ ^ r₁ ≤
      C₁ * (2 * N) * (Real.log (4 * N)) ^ (2 ^ r₁) := by
    calc ∑ n₁ ∈ FouvryRadziwill.dyadic2 N, FouvryRadziwill.tau n₁ ^ r₁
        ≤ ∑ n₁ ∈ Finset.Icc 1 ⌊2 * N⌋₊, FouvryRadziwill.tau n₁ ^ r₁ :=
          Finset.sum_le_sum_of_subset_of_nonneg (FouvryRadziwill.dyadic2_subset_Icc (by linarith))
            fun _ _ _ => pow_nonneg (FouvryRadziwill.tau_nonneg _) r₁
      _ ≤ C₁ * (2 * N) * (Real.log (2 * (2 * N))) ^ (2 ^ r₁) := htau₁ (2 * N) (by linarith)
      _ = C₁ * (2 * N) * (Real.log (4 * N)) ^ (2 ^ r₁) := by ring_nf
  calc
    ∑ n₁ ∈ FouvryRadziwill.dyadic2 N,
        ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
          FouvryRadziwill.tau n₁ ^ r₁ * FouvryRadziwill.tau n₂ ^ r₂
      = ∑ n₁ ∈ FouvryRadziwill.dyadic2 N, FouvryRadziwill.tau n₁ ^ r₁ *
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
            FouvryRadziwill.tau n₂ ^ r₂ :=
        Finset.sum_congr rfl fun n₁ _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ n₁ ∈ FouvryRadziwill.dyadic2 N, FouvryRadziwill.tau n₁ ^ r₁ *
          (3 * Cε ^ r₂ * (2 : ℝ) ^ ((1 : ℝ) / 20) * (N / Real.sqrt D)) :=
        Finset.sum_le_sum fun n₁ hn₁ =>
          mul_le_mul_of_nonneg_left (hinner n₁ hn₁) (pow_nonneg (FouvryRadziwill.tau_nonneg n₁) r₁)
    _ = (∑ n₁ ∈ FouvryRadziwill.dyadic2 N, FouvryRadziwill.tau n₁ ^ r₁) *
          (3 * Cε ^ r₂ * (2 : ℝ) ^ ((1 : ℝ) / 20) * (N / Real.sqrt D)) := by rw [← Finset.sum_mul]
    _ ≤ (C₁ * (2 * N) * (Real.log (4 * N)) ^ (2 ^ r₁)) *
          (3 * Cε ^ r₂ * (2 : ℝ) ^ ((1 : ℝ) / 20) * (N / Real.sqrt D)) :=
        mul_le_mul_of_nonneg_right hn1_bd (by positivity)
    _ = (6 * C₁ * Cε ^ r₂ * (2 : ℝ) ^ ((1 : ℝ) / 20)) * (N ^ 2 / Real.sqrt D) *
          (Real.log (4 * N)) ^ (2 ^ r₁) := by ring

lemma sum_inv_k_filter_le_four {Q : ℝ} (hQ : 1 ≤ Q) {δ : ℕ} (hδ : 1 ≤ δ) :
    ∑ k ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun k : ℕ => ⌊Q⌋₊ ≤ δ * k ∧ δ * k ≤ ⌊2 * Q⌋₊),
      (1 : ℝ) / (k : ℝ) ≤ 4 := by
  let S := (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun k : ℕ => ⌊Q⌋₊ ≤ δ * k ∧ δ * k ≤ ⌊2 * Q⌋₊)
  have hQpos : (0 : ℝ) < Q := by linarith
  have hδpos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hfl1 : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by norm_cast)
  have hhalfQ : Q / 2 ≤ (⌊Q⌋₊ : ℝ) := by
    have h1 : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
    have h2 : (1 : ℝ) ≤ (⌊Q⌋₊ : ℝ) := by exact_mod_cast hfl1
    linarith
  have hsub : S ⊆ Finset.Icc 1 (⌊2 * Q⌋₊ / δ) := by
    intro k hk
    obtain ⟨hkI, _, hhi⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hkI).1, ?_⟩
    exact (Nat.le_div_iff_mul_le hδ).mpr (by rw [mul_comm]; exact hhi)
  have hcard : (S.card : ℝ) ≤ 2 * Q / (δ : ℝ) := by
    have hc : S.card ≤ ⌊2 * Q⌋₊ / δ := by
      calc S.card ≤ (Finset.Icc 1 (⌊2 * Q⌋₊ / δ)).card := Finset.card_le_card hsub
        _ = ⌊2 * Q⌋₊ / δ := by simp
    have hcR : (S.card : ℝ) ≤ ((⌊2 * Q⌋₊ / δ : ℕ) : ℝ) := by exact_mod_cast hc
    have hdiv : ((⌊2 * Q⌋₊ / δ : ℕ) : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) / (δ : ℝ) := Nat.cast_div_le
    exact hcR.trans (hdiv.trans (div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) hδpos.le))
  have hterm : ∀ k ∈ S, (1 : ℝ) / (k : ℝ) ≤ 2 * (δ : ℝ) / Q := by
    intro k hk
    obtain ⟨hkI, hlo, _⟩ := Finset.mem_filter.mp hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkI).1
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hδk : Q / 2 ≤ (δ : ℝ) * (k : ℝ) := by
      have h1 : (⌊Q⌋₊ : ℝ) ≤ ((δ * k : ℕ) : ℝ) := by exact_mod_cast hlo
      push_cast at h1; linarith
    rw [div_le_div_iff₀ hkpos hQpos]
    linarith
  calc
    ∑ k ∈ S, (1 : ℝ) / (k : ℝ)
      ≤ ∑ _k ∈ S, 2 * (δ : ℝ) / Q := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (2 * (δ : ℝ) / Q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q / (δ : ℝ)) * (2 * (δ : ℝ) / Q) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4 := by field_simp [hQpos.ne', hδpos.ne']; ring

lemma comp_norm_sum_beta_mul_bound {s₁ s₂ : Finset ℕ} {N B : ℝ}
    (hs₁ : s₁ ⊆ FouvryRadziwill.dyadic2 N) (hs₂ : s₂ ⊆ FouvryRadziwill.dyadic2 N) (hB : 0 ≤ B)
    (β : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (hF : ∀ n₁ ∈ s₁, ∀ n₂ ∈ s₂, ‖F n₁ n₂‖ ≤ B) :
    ‖∑ n₁ ∈ s₁, ∑ n₂ ∈ s₂, β n₁ * starRingEnd ℂ (β n₂) * F n₁ n₂‖ ≤
      B * (∑ n ∈ FouvryRadziwill.dyadic2 N, ‖β n‖) ^ 2 := by
  calc
    ‖∑ n₁ ∈ s₁, ∑ n₂ ∈ s₂, β n₁ * starRingEnd ℂ (β n₂) * F n₁ n₂‖
      ≤ ∑ n₁ ∈ s₁, ∑ n₂ ∈ s₂, ‖β n₁‖ * ‖β n₂‖ * B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ hn₁ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ hn₂ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_left (hF n₁ hn₁ n₂ hn₂) (by positivity)
    _ ≤ ∑ n₁ ∈ FouvryRadziwill.dyadic2 N, ∑ n₂ ∈ FouvryRadziwill.dyadic2 N, ‖β n₁‖ * ‖β n₂‖ * B := by
        refine (Finset.sum_le_sum fun n₁ _ =>
          Finset.sum_le_sum_of_subset_of_nonneg hs₂ fun _ _ _ => by positivity).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg hs₁
          fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity
    _ = B * (∑ n ∈ FouvryRadziwill.dyadic2 N, ‖β n‖) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₂ _ => by ring

/-! ### Multiplicative Identities and Composite Poisson Lemmas -/

private lemma sum_moebius_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  simpa [ArithmeticFunction.one_apply] using h

private lemma norm_moebius_le_one (d : ℕ) :
    ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
  have hsq : (ArithmeticFunction.moebius d : ℤ) ^ 2 ≤ 1 := by
    rw [ArithmeticFunction.moebius_sq]
    split_ifs <;> norm_num
  have hsqR : ((ArithmeticFunction.moebius d : ℤ) : ℝ) ^ 2 ≤ 1 := by exact_mod_cast hsq
  have habs : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; exact hsqR
  simpa [Complex.norm_intCast] using habs

private lemma moebius_eq_zero_of_not_squarefree {d : ℕ} (h : ¬ Squarefree d) :
    ArithmeticFunction.moebius d = 0 := by
  have hsq := ArithmeticFunction.moebius_sq (n := d)
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)] at hsq
  exact sq_eq_zero_iff.mp hsq

private lemma totient_div_self_eq_prod {q : ℕ} (hq : 1 ≤ q) :
    (Nat.totient q : ℝ) / (q : ℝ) = ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hq0 : q ≠ 0 := by omega
  have htot_eq_nat : q * ∏ p ∈ q.primeFactors, (p - 1) =
      q.totient * ∏ p ∈ q.primeFactors, p := by
    have hself : q = ∏ p ∈ q.primeFactors, p ^ (q.factorization p) := by
      simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hq0).symm
    have htot : q.totient = ∏ p ∈ q.primeFactors, (p ^ (q.factorization p - 1) * (p - 1)) := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.totient_eq_prod_factorization hq0
    calc
      q * ∏ p ∈ q.primeFactors, (p - 1)
        = (∏ p ∈ q.primeFactors, p ^ (q.factorization p)) * ∏ p ∈ q.primeFactors, (p - 1) :=
            congrArg (· * _) hself
      _ = ∏ p ∈ q.primeFactors, (p ^ (q.factorization p) * (p - 1)) := (Finset.prod_mul_distrib).symm
      _ = ∏ p ∈ q.primeFactors, (p ^ (q.factorization p - 1) * (p - 1) * p) := by
            refine Finset.prod_congr rfl fun p hp => ?_
            have hpos : 1 ≤ q.factorization p := Nat.Prime.factorization_pos_of_dvd
              (Nat.prime_of_mem_primeFactors hp) hq0 (Nat.dvd_of_mem_primeFactors hp)
            have hpow : p ^ q.factorization p = p ^ (q.factorization p - 1) * p := by
              conv_lhs => rw [show q.factorization p = (q.factorization p - 1) + 1 by omega, pow_succ]
            rw [hpow]; ring
      _ = (∏ p ∈ q.primeFactors, (p ^ (q.factorization p - 1) * (p - 1))) *
            ∏ p ∈ q.primeFactors, p := Finset.prod_mul_distrib
      _ = q.totient * ∏ p ∈ q.primeFactors, p := congrArg (· * _) htot.symm
  have hprod_eq : ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) =
      (∏ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ)) / (∏ p ∈ q.primeFactors, (p : ℝ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    field_simp [hp0]
  have hden_pos : (0 : ℝ) < ∏ p ∈ q.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [hprod_eq, div_eq_div_iff hq_pos.ne' hden_pos.ne']
  have hcast : ((q * ∏ p ∈ q.primeFactors, (p - 1) : ℕ) : ℝ) =
      ((q.totient * ∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast htot_eq_nat
  simpa [Nat.cast_mul, Nat.cast_prod, mul_comm] using hcast.symm

private lemma sum_moebius_div_eq_totient_div {q : ℕ} (hq : 1 ≤ q) :
    ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) =
      (Nat.totient q : ℝ) / (q : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have hint_id : ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℤ) * ((q / d : ℕ) : ℤ) =
      (Nat.totient q : ℤ) := by
    have htot : ∀ d ∈ q.divisors, ((q / d : ℕ) : ℤ) =
        ∑ e ∈ (q / d).divisors, (Nat.totient e : ℤ) := fun d _ => by
      exact_mod_cast (Nat.sum_totient (q / d)).symm
    have hstep1 : ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℤ) * ((q / d : ℕ) : ℤ) =
        ∑ d ∈ q.divisors, ∑ e ∈ q.divisors,
          if d * e ∣ q then (ArithmeticFunction.moebius d : ℤ) * (Nat.totient e : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [htot d hd, Finset.mul_sum, ← Finset.sum_filter]
      have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdq (by omega)
      have hqd_ne : q / d ≠ 0 := by
        have := Nat.mul_div_cancel' hdq
        intro h0; rw [h0, mul_zero] at this; omega
      have hfeq : (q / d).divisors = q.divisors.filter (fun e => d * e ∣ q) := by
        ext e
        simp only [Nat.mem_divisors, Finset.mem_filter]
        constructor
        · rintro ⟨he, _⟩
          have hmul : d * e ∣ q := by
            have := Nat.mul_dvd_mul_left d he
            rwa [Nat.mul_div_cancel' hdq] at this
          exact ⟨⟨(dvd_mul_left e d).trans hmul, hq0⟩, hmul⟩
        · rintro ⟨_, hmul⟩
          refine ⟨?_, hqd_ne⟩
          have h1 : d * e ∣ d * (q / d) := by rwa [Nat.mul_div_cancel' hdq]
          exact (mul_dvd_mul_iff_left hd_pos.ne').mp h1
      rw [hfeq]
    rw [hstep1, Finset.sum_comm]
    have hstep2 : ∀ e ∈ q.divisors,
        ∑ d ∈ q.divisors,
          (if d * e ∣ q then (ArithmeticFunction.moebius d : ℤ) * (Nat.totient e : ℤ) else 0) =
        (Nat.totient e : ℤ) * (if q / e = 1 then 1 else 0) := by
      intro e he
      rw [← Finset.sum_filter, ← Finset.sum_mul, mul_comm]
      have heq : e ∣ q := (Nat.mem_divisors.mp he).1
      have he_pos : 0 < e := Nat.pos_of_dvd_of_pos heq (by omega)
      have hqe_ne : q / e ≠ 0 := by
        have := Nat.mul_div_cancel' heq
        intro h0; rw [h0, mul_zero] at this; omega
      have hfeq : q.divisors.filter (fun d => d * e ∣ q) = (q / e).divisors := by
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter]
        constructor
        · rintro ⟨_, hmul⟩
          refine ⟨?_, hqe_ne⟩
          have h1 : e * d ∣ e * (q / e) := by rw [mul_comm e d, Nat.mul_div_cancel' heq]; exact hmul
          exact (mul_dvd_mul_iff_left he_pos.ne').mp h1
        · rintro ⟨hd, _⟩
          have hmul : d * e ∣ q := by
            have := Nat.mul_dvd_mul_right hd e
            rwa [Nat.div_mul_cancel heq] at this
          exact ⟨⟨(dvd_mul_right d e).trans hmul, hq0⟩, hmul⟩
      rw [hfeq, sum_moebius_divisors]
    rw [Finset.sum_congr rfl hstep2]
    have h1 : ∑ e ∈ q.divisors, (Nat.totient e : ℤ) * (if q / e = 1 then 1 else 0) =
        ∑ e ∈ q.divisors.filter (fun e => q / e = 1), (Nat.totient e : ℤ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    have h2 : q.divisors.filter (fun e => q / e = 1) = {q} := by
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨heq, _⟩, hdiv1⟩
        have hmul := Nat.mul_div_cancel' heq
        rw [hdiv1, mul_one] at hmul
        exact hmul
      · intro heq
        rw [heq]
        exact ⟨⟨dvd_refl q, hq0⟩, Nat.div_self (by omega)⟩
    rw [h1, h2, Finset.sum_singleton]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [eq_div_iff hq_pos.ne', Finset.sum_mul]
  have hlhs : ∑ d ∈ q.divisors, (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) * (q : ℝ) =
      ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((q / d : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hdq (by omega)
    have hmul : (d : ℝ) * ((q / d : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdq
    field_simp [hd_pos.ne']
    rw [← hmul]; ring
  rw [hlhs]
  have hcast : ((∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℤ) * ((q / d : ℕ) : ℤ) : ℤ) : ℝ) =
      ((Nat.totient q : ℤ) : ℝ) := by exact_mod_cast hint_id
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hcast

private lemma primeFactors_prod_primes_comp {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).primeFactors = T := by
  have hprod0 : ∏ p ∈ T, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).ne_zero
  ext r
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hr, hrdvd, _⟩
    obtain ⟨p, hpT, hrp⟩ := hr.prime.exists_mem_finset_dvd hrdvd
    exact ((Nat.prime_dvd_prime_iff_eq hr (hT p hpT)).mp hrp) ▸ hpT
  · intro hrT
    exact ⟨hT r hrT, Finset.dvd_prod_of_mem _ hrT, hprod0⟩

private lemma squarefree_eq_prod_primeFactors {d : ℕ} (hd : 1 ≤ d) (hsf : Squarefree d) :
    d = ∏ p ∈ d.primeFactors, p := by
  have hd0 : d ≠ 0 := by omega
  have hself : d = ∏ p ∈ d.primeFactors, p ^ (d.factorization p) := by
    simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hd0).symm
  conv_lhs => rw [hself]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
  have hpos : 1 ≤ d.factorization p := Nat.Prime.factorization_pos_of_dvd hp_pr hd0 hp_dvd
  have hle1 : d.factorization p ≤ 1 := by
    by_contra h2
    push Not at h2
    have hp2 : p * p ∣ d := by
      have h1 : p ^ 2 ∣ p ^ d.factorization p := pow_dvd_pow p h2
      have h2' : p ^ d.factorization p ∣ d := Nat.ordProj_dvd d p
      simpa [sq] using h1.trans h2'
    exact hp_pr.ne_one (Nat.isUnit_iff.mp (hsf p hp2))
  have heq1 : d.factorization p = 1 := by omega
  rw [heq1, pow_one]

private lemma sum_moebius_div_coprime_eq {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    ∑ d ∈ q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) =
    ∏ p ∈ q₂.primeFactors \ q₁.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hq₁0 : q₁ ≠ 0 := by omega
  have hq₂0 : q₂ ≠ 0 := by omega
  let T : Finset ℕ := q₂.primeFactors \ q₁.primeFactors
  let q₂' : ℕ := ∏ p ∈ T, p
  have hT_pr : ∀ p ∈ T, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
  have hq₂'_pos : 1 ≤ q₂' := Finset.one_le_prod fun p hp => (hT_pr p hp).pos
  have hq₂'_pf : q₂'.primeFactors = T := primeFactors_prod_primes_comp hT_pr
  have hq₂'_dvd_q₂ : q₂' ∣ q₂ := by
    have h1 : q₂' ∣ ∏ p ∈ q₂.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset T q₂.primeFactors id Finset.sdiff_subset
    have h2 : ∏ p ∈ q₂.primeFactors, p ∣ ∏ p ∈ q₂.primeFactors, p ^ (q₂.factorization p) := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      have hpos : 1 ≤ q₂.factorization p := Nat.Prime.factorization_pos_of_dvd
        (Nat.prime_of_mem_primeFactors hp) hq₂0 (Nat.dvd_of_mem_primeFactors hp)
      exact dvd_pow_self p (by omega)
    have h3 : ∏ p ∈ q₂.primeFactors, p ^ (q₂.factorization p) = q₂ := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hq₂0
    rw [h3] at h2
    exact h1.trans h2
  have hq₂'_cop : Nat.Coprime q₂' q₁ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hp1 : p ∈ q₂'.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpdvd.trans (Nat.gcd_dvd_left q₂' q₁), by omega⟩
    rw [hq₂'_pf] at hp1
    have hpq1 : p ∈ q₁.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpdvd.trans (Nat.gcd_dvd_right q₂' q₁), hq₁0⟩
    exact (Finset.mem_sdiff.mp hp1).2 hpq1
  have hsub : q₂'.divisors ⊆ q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁) := by
    intro d hd
    have hd_dvd : d ∣ q₂' := (Nat.mem_divisors.mp hd).1
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd.trans hq₂'_dvd_q₂, hq₂0⟩,
      hq₂'_cop.coprime_dvd_left hd_dvd⟩
  have hzero : ∀ d ∈ q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁), d ∉ q₂'.divisors →
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) = 0 := by
    intro d hd hnot
    by_cases hsf : Squarefree d
    · exfalso
      apply hnot
      obtain ⟨hdq2, hcop⟩ := Finset.mem_filter.mp hd
      have hd_dvd : d ∣ q₂ := (Nat.mem_divisors.mp hdq2).1
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hq₂
      have hpf_sub : d.primeFactors ⊆ T := by
        intro p hp
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hp_d := Nat.dvd_of_mem_primeFactors hp
        refine Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hp_d.trans hd_dvd, hq₂0⟩, ?_⟩
        intro hpq1
        exact hp_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_d (Nat.dvd_of_mem_primeFactors hpq1))
      have hd_eq := squarefree_eq_prod_primeFactors hd1 hsf
      have hd_dvd' : d ∣ q₂' := by
        rw [hd_eq]
        exact Finset.prod_dvd_prod_of_subset d.primeFactors T id hpf_sub
      exact Nat.mem_divisors.mpr ⟨hd_dvd', by omega⟩
    · rw [moebius_eq_zero_of_not_squarefree hsf]; simp
  rw [← Finset.sum_subset hsub hzero, sum_moebius_div_eq_totient_div hq₂'_pos,
    totient_div_self_eq_prod hq₂'_pos, hq₂'_pf]

lemma u_coeff_eq_inv_totient_lcm {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    ((1 / (Nat.totient q₁ : ℝ)) * (1 / (Nat.totient q₂ : ℝ))) *
      ((Nat.totient (q₁ * q₂) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) =
    1 / ((Nat.totient (qGcd q₁ q₂) * Nat.lcm q₁ q₂ : ℕ) : ℝ) := by
  have hq₁0 : q₁ ≠ 0 := by omega
  have hq₂0 : q₂ ≠ 0 := by omega
  set δ := qGcd q₁ q₂
  have hδ : 1 ≤ δ := Nat.gcd_pos_of_pos_left q₂ hq₁
  have hprod_id : ((Nat.totient (q₁ * q₂) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) *
      ((Nat.totient δ : ℝ) / (δ : ℝ)) =
      ((Nat.totient q₁ : ℝ) / (q₁ : ℝ)) * ((Nat.totient q₂ : ℝ) / (q₂ : ℝ)) := by
    rw [totient_div_self_eq_prod (Nat.mul_pos hq₁ hq₂), totient_div_self_eq_prod hδ,
      totient_div_self_eq_prod hq₁, totient_div_self_eq_prod hq₂,
      Nat.primeFactors_mul hq₁0 hq₂0]
    change (∏ p ∈ q₁.primeFactors ∪ q₂.primeFactors, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ (Nat.gcd q₁ q₂).primeFactors, (1 - 1 / (p : ℝ))) = _
    rw [Nat.primeFactors_gcd hq₁0 hq₂0]
    exact Finset.prod_union_inter
  have hφ1 : (Nat.totient q₁ : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq₁).ne'
  have hφ2 : (Nat.totient q₂ : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq₂).ne'
  have hφδ : (Nat.totient δ : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hδ).ne'
  have hq1R : (q₁ : ℝ) ≠ 0 := by positivity
  have hq2R : (q₂ : ℝ) ≠ 0 := by positivity
  have hδR : (δ : ℝ) ≠ 0 := by positivity
  have hlcmR : (δ : ℝ) * (Nat.lcm q₁ q₂ : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm q₁ q₂
  have hlcm0 : (Nat.lcm q₁ q₂ : ℝ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hlcmR; exact mul_ne_zero hq1R hq2R hlcmR.symm
  have hpid : (Nat.totient (q₁ * q₂) : ℝ) * (Nat.totient δ : ℝ) =
      (δ : ℝ) * (Nat.totient q₁ : ℝ) * (Nat.totient q₂ : ℝ) := by
    rw [Nat.cast_mul] at hprod_id
    field_simp [hq1R, hq2R, hδR] at hprod_id
    exact hprod_id
  rw [Nat.cast_mul, Nat.cast_mul]
  field_simp [hφ1, hφ2, hφδ, hq1R, hq2R, hlcm0]
  calc (Nat.totient (q₁ * q₂) : ℝ) * (Nat.totient δ : ℝ) * (Nat.lcm q₁ q₂ : ℝ)
      = ((δ : ℝ) * (Nat.totient q₁ : ℝ) * (Nat.totient q₂ : ℝ)) * (Nat.lcm q₁ q₂ : ℝ) := by rw [hpid]
    _ = (Nat.totient q₁ : ℝ) * (Nat.totient q₂ : ℝ) * ((δ : ℝ) * (Nat.lcm q₁ q₂ : ℝ)) := by ring
    _ = (Nat.totient q₁ : ℝ) * (Nat.totient q₂ : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) := by rw [hlcmR]
    _ = (Nat.totient q₁ : ℝ) * (Nat.totient q₂ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) := by ring

lemma v_coeff_eq_inv_totient_lcm {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    (1 / (Nat.totient q₂ : ℝ)) *
      ((1 / (q₁ : ℝ)) *
        ∑ d ∈ q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) =
    1 / ((Nat.totient (qGcd q₁ q₂) * Nat.lcm q₁ q₂ : ℕ) : ℝ) := by
  have hq₁0 : q₁ ≠ 0 := by omega
  have hq₂0 : q₂ ≠ 0 := by omega
  set δ := qGcd q₁ q₂
  have hδ : 1 ≤ δ := Nat.gcd_pos_of_pos_left q₂ hq₁
  rw [sum_moebius_div_coprime_eq hq₁ hq₂]
  set P : ℝ := ∏ p ∈ q₂.primeFactors \ q₁.primeFactors, (1 - 1 / (p : ℝ))
  have hprod_id : P * ((Nat.totient δ : ℝ) / (δ : ℝ)) = (Nat.totient q₂ : ℝ) / (q₂ : ℝ) := by
    dsimp [P]
    rw [totient_div_self_eq_prod hδ, totient_div_self_eq_prod hq₂]
    change (∏ p ∈ q₂.primeFactors \ q₁.primeFactors, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ (Nat.gcd q₁ q₂).primeFactors, (1 - 1 / (p : ℝ))) = _
    rw [Nat.primeFactors_gcd hq₁0 hq₂0]
    have hdisj : Disjoint (q₂.primeFactors \ q₁.primeFactors) (q₁.primeFactors ∩ q₂.primeFactors) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_sdiff.mp hp1).2 (Finset.mem_inter.mp hp2).1
    have hunion : (q₂.primeFactors \ q₁.primeFactors) ∪ (q₁.primeFactors ∩ q₂.primeFactors) =
        q₂.primeFactors := by
      ext p; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [← Finset.prod_union hdisj, hunion]
  have hφ2 : (Nat.totient q₂ : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq₂).ne'
  have hφδ : (Nat.totient δ : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hδ).ne'
  have hq1R : (q₁ : ℝ) ≠ 0 := by positivity
  have hq2R : (q₂ : ℝ) ≠ 0 := by positivity
  have hδR : (δ : ℝ) ≠ 0 := by positivity
  have hlcmR : (δ : ℝ) * (Nat.lcm q₁ q₂ : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm q₁ q₂
  have hlcm0 : (Nat.lcm q₁ q₂ : ℝ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hlcmR; exact mul_ne_zero hq1R hq2R hlcmR.symm
  have hpid : P * (Nat.totient δ : ℝ) * (q₂ : ℝ) = (δ : ℝ) * (Nat.totient q₂ : ℝ) := by
    field_simp [hδR, hq2R] at hprod_id
    linarith
  rw [Nat.cast_mul]
  field_simp [hφ2, hφδ, hq1R, hlcm0]
  apply mul_right_cancel₀ hq2R
  calc P * (Nat.totient δ : ℝ) * (Nat.lcm q₁ q₂ : ℝ) * (q₂ : ℝ)
      = (P * (Nat.totient δ : ℝ) * (q₂ : ℝ)) * (Nat.lcm q₁ q₂ : ℝ) := by ring
    _ = ((δ : ℝ) * (Nat.totient q₂ : ℝ)) * (Nat.lcm q₁ q₂ : ℝ) := by rw [hpid]
    _ = (Nat.totient q₂ : ℝ) * ((δ : ℝ) * (Nat.lcm q₁ q₂ : ℝ)) := by ring
    _ = (Nat.totient q₂ : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) := by rw [hlcmR]
    _ = (Nat.totient q₂ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) := by ring

lemma poisson_coprime_comp (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (M : ℝ), 1 ≤ q → 1 ≤ M →
      ‖(∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => Nat.Coprime m q),
          (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ)) -
        ((3 : ℂ) / 2) * (M : ℂ) * ((Nat.totient q : ℂ) / (q : ℂ))‖ ≤
      C * (q.divisors.card : ℝ) := by
  obtain ⟨C0, hC0, hconst⟩ := FouvryRadziwill.poisson_ap_const_err r hr
  refine ⟨C0, hC0, fun q M hq hM => ?_⟩
  have hq0 : q ≠ 0 := by omega
  let I := Finset.Icc 1 ⌊3 * M⌋₊
  let f : ℕ → ℂ := fun m => (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ)
  have hmob : ∑ m ∈ I.filter (fun m : ℕ => Nat.Coprime m q), f m =
      ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ m ∈ I.filter (fun m : ℕ => ((m : ℤ) ≡ 0 [ZMOD (d : ℤ)])), f m := by
    rw [Finset.sum_filter]
    have hm_eq : ∀ m ∈ I, (if Nat.Coprime m q then f m else 0) =
        ∑ d ∈ q.divisors,
          if ((m : ℤ) ≡ 0 [ZMOD (d : ℤ)]) then ((ArithmeticFunction.moebius d : ℤ) : ℂ) * f m else 0 := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hgcd_ne : Nat.gcd m q ≠ 0 := (Nat.gcd_pos_of_pos_left q hm1).ne'
      have hind : (if Nat.Coprime m q then (1 : ℂ) else 0) =
          ∑ d ∈ (Nat.gcd m q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
        have h := sum_moebius_divisors (Nat.gcd m q)
        have hC : ∑ d ∈ (Nat.gcd m q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) =
            if Nat.gcd m q = 1 then 1 else 0 := by
          have h1 : ((∑ d ∈ (Nat.gcd m q).divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) =
              ((if Nat.gcd m q = 1 then (1 : ℤ) else 0 : ℤ) : ℂ) := by exact_mod_cast h
          simpa [Int.cast_sum, apply_ite] using h1
        rw [hC]
      have hdiv_eq : (Nat.gcd m q).divisors =
          q.divisors.filter (fun d : ℕ => ((m : ℤ) ≡ 0 [ZMOD (d : ℤ)])) := by
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Int.modEq_zero_iff_dvd, Int.ofNat_dvd,
          Nat.dvd_gcd_iff]
        tauto
      calc
        (if Nat.Coprime m q then f m else 0)
          = (if Nat.Coprime m q then (1 : ℂ) else 0) * f m := by split_ifs <;> simp
        _ = (∑ d ∈ (Nat.gcd m q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)) * f m := by
            rw [hind]
        _ = ∑ d ∈ q.divisors.filter (fun d : ℕ => ((m : ℤ) ≡ 0 [ZMOD (d : ℤ)])),
              ((ArithmeticFunction.moebius d : ℤ) : ℂ) * f m := by
            rw [hdiv_eq, Finset.sum_mul]
        _ = _ := Finset.sum_filter _ _
    rw [Finset.sum_congr rfl hm_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by by_cases h1 : ((m : ℤ) ≡ 0 [ZMOD (d : ℤ)]) <;> simp [h1]
  have hmt : ((3 : ℂ) / 2) * (M : ℂ) * ((Nat.totient q : ℂ) / (q : ℂ)) =
      ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (((3 : ℂ) / 2) * ((M : ℂ) / (d : ℂ))) := by
    have hR := sum_moebius_div_eq_totient_div hq
    have hC : ∑ d ∈ q.divisors, (((ArithmeticFunction.moebius d : ℤ) : ℂ) / (d : ℂ)) =
        (Nat.totient q : ℂ) / (q : ℂ) := by
      have h1 : ((∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) : ℝ) : ℂ) =
          (((Nat.totient q : ℝ) / (q : ℝ) : ℝ) : ℂ) := congrArg Complex.ofReal hR
      simpa [Complex.ofReal_sum] using h1
    rw [← hC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [hmob, hmt, ← Finset.sum_sub_distrib]
  calc
    ‖∑ d ∈ q.divisors,
        (((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ m ∈ I.filter (fun m : ℕ => ((m : ℤ) ≡ 0 [ZMOD (d : ℤ)])), f m -
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (((3 : ℂ) / 2) * ((M : ℂ) / (d : ℂ))))‖
      ≤ ∑ d ∈ q.divisors,
          ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            ((∑ m ∈ I.filter (fun m : ℕ => ((m : ℤ) ≡ 0 [ZMOD (d : ℤ)])), f m) -
              ((3 : ℂ) / 2) * ((M : ℂ) / (d : ℂ)))‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun d _ => by rw [← mul_sub]))
    _ ≤ ∑ _d ∈ q.divisors, C0 := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hq
        rw [norm_mul]
        exact (mul_le_mul (norm_moebius_le_one d) (hconst d 0 M hd1 hM) (norm_nonneg _)
          zero_le_one).trans (by rw [one_mul])
    _ = C0 * (q.divisors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma poisson_ap_coprime_comp (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q₁ q₂ n₁ : ℕ) (M : ℝ) (a : ℤ),
      1 ≤ q₁ → 1 ≤ q₂ → 1 ≤ M → Nat.Coprime q₁ a.natAbs → Nat.Coprime n₁ q₁ →
      ‖(∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter
          (fun m : ℕ => (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m q₂),
          (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ)) -
        ((3 : ℂ) / 2) * ((M : ℂ) / (q₁ : ℂ)) *
          ((∑ d ∈ q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) : ℝ) : ℂ)‖ ≤
      C * (q₂.divisors.card : ℝ) := by
  obtain ⟨C0, hC0, hconst⟩ := FouvryRadziwill.poisson_ap_const_err r hr
  refine ⟨C0, hC0, fun q₁ q₂ n₁ M a hq₁ hq₂ hM hq₁a hcn1 => ?_⟩
  let I := Finset.Icc 1 ⌊3 * M⌋₊
  let f : ℕ → ℂ := fun m => (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ)
  have hmob : ∑ m ∈ I.filter (fun m : ℕ => (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m q₂), f m =
      ∑ d ∈ q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ m ∈ I.filter (fun m : ℕ => (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ d ∣ m), f m := by
    rw [Finset.sum_filter]
    have hm_eq : ∀ m ∈ I,
        (if (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m q₂ then f m else 0) =
        ∑ d ∈ q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁),
          if (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ d ∣ m
          then ((ArithmeticFunction.moebius d : ℤ) : ℂ) * f m else 0 := by
      intro m hm
      by_cases hdvd : (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)
      · have hcopm : Nat.Coprime m q₁ := (coprime_of_dvd_mul_sub_comp hq₁a hdvd).1
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hgcd_ne : Nat.gcd m q₂ ≠ 0 := (Nat.gcd_pos_of_pos_left q₂ hm1).ne'
        have hind : (if Nat.Coprime m q₂ then (1 : ℂ) else 0) =
            ∑ d ∈ (Nat.gcd m q₂).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
          have h := sum_moebius_divisors (Nat.gcd m q₂)
          have hC : ∑ d ∈ (Nat.gcd m q₂).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) =
              if Nat.gcd m q₂ = 1 then 1 else 0 := by
            have h1 : ((∑ d ∈ (Nat.gcd m q₂).divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) =
                ((if Nat.gcd m q₂ = 1 then (1 : ℤ) else 0 : ℤ) : ℂ) := by exact_mod_cast h
            simpa [Int.cast_sum, apply_ite] using h1
          rw [hC]
        have hdiv_eq : (Nat.gcd m q₂).divisors =
            (q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁)).filter (fun d : ℕ => d ∣ m) := by
          ext d
          simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
          constructor
          · rintro ⟨⟨hdm, hdq2⟩, _⟩
            exact ⟨⟨⟨hdq2, by omega⟩, hcopm.coprime_dvd_left hdm⟩, hdm⟩
          · rintro ⟨⟨⟨hdq2, _⟩, _⟩, hdm⟩
            exact ⟨⟨hdm, hdq2⟩, hgcd_ne⟩
        have hsimpL : (if (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m q₂ then f m else 0) =
            if Nat.Coprime m q₂ then f m else 0 := by
          by_cases hc : Nat.Coprime m q₂
          · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hdvd, hc⟩ h),
              ite_eq_left_iff.mpr (fun h => absurd hc h)]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h.2 hc),
              ite_eq_right_iff.mpr (fun h => absurd h hc)]
        have hsimpR : ∑ d ∈ q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁),
              (if (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ d ∣ m
               then ((ArithmeticFunction.moebius d : ℤ) : ℂ) * f m else 0) =
            ∑ d ∈ q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁),
              (if d ∣ m then ((ArithmeticFunction.moebius d : ℤ) : ℂ) * f m else 0) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hdm : d ∣ m
          · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hdvd, hdm⟩ h),
              ite_eq_left_iff.mpr (fun h => absurd hdm h)]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h.2 hdm),
              ite_eq_right_iff.mpr (fun h => absurd h hdm)]
        rw [hsimpL, hsimpR]
        calc
          (if Nat.Coprime m q₂ then f m else 0)
            = (if Nat.Coprime m q₂ then (1 : ℂ) else 0) * f m := by split_ifs <;> simp
          _ = (∑ d ∈ (Nat.gcd m q₂).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)) * f m := by
              rw [hind]
          _ = ∑ d ∈ (q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁)).filter (fun d : ℕ => d ∣ m),
                ((ArithmeticFunction.moebius d : ℤ) : ℂ) * f m := by
              rw [hdiv_eq, Finset.sum_mul]
          _ = _ := Finset.sum_filter _ _
      · rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hdvd)]
        symm
        exact Finset.sum_eq_zero fun d _ => ite_eq_right_iff.mpr (fun h => absurd h.1 hdvd)
    rw [Finset.sum_congr rfl hm_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hcond : (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ d ∣ m
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
        ite_eq_left_iff.mpr (fun h => absurd hcond h)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond),
        ite_eq_right_iff.mpr (fun h => absurd h hcond), mul_zero]
  have hmt : ((3 : ℂ) / 2) * ((M : ℂ) / (q₁ : ℂ)) *
        ((∑ d ∈ q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) : ℝ) : ℂ) =
      ∑ d ∈ q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          (((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * d : ℕ) : ℂ))) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast; ring
  rw [hmob, hmt, ← Finset.sum_sub_distrib]
  have hd_bd : ∀ d ∈ q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁),
      ‖(∑ m ∈ I.filter (fun m : ℕ => (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ d ∣ m), f m) -
        ((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * d : ℕ) : ℂ))‖ ≤ C0 := by
    intro d hd
    obtain ⟨hdq2, hcop_dq1⟩ := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdq2).1 hq₂
    let r0 : ℤ := a * (BettinChandee.invVal n₁ q₁ : ℤ)
    have hcop_q1d : Nat.Coprime q₁ d := hcop_dq1.symm
    have hbez : (1 : ℤ) = (q₁ : ℤ) * Nat.gcdA q₁ d + (d : ℤ) * Nat.gcdB q₁ d := by
      have h := Nat.gcd_eq_gcd_ab q₁ d
      rw [hcop_q1d.gcd_eq_one, Nat.cast_one] at h
      exact h
    let r1 : ℤ := r0 * ((d : ℤ) * Nat.gcdB q₁ d)
    have hr1_q1 : r1 ≡ r0 [ZMOD (q₁ : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨r0 * Nat.gcdA q₁ d, ?_⟩
      dsimp [r1]
      have hmul : r0 * (1 : ℤ) = r0 * ((q₁ : ℤ) * Nat.gcdA q₁ d + (d : ℤ) * Nat.gcdB q₁ d) :=
        congrArg (fun x => r0 * x) hbez
      linarith
    have hr1_d : (d : ℤ) ∣ r1 := ⟨r0 * Nat.gcdB q₁ d, by dsimp [r1]; ring⟩
    have hfilt : I.filter (fun m : ℕ => (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ d ∣ m) =
        I.filter (fun m : ℕ => ((m : ℤ) ≡ r1 [ZMOD ((q₁ * d : ℕ) : ℤ)])) := by
      ext m
      simp only [Finset.mem_filter, dvd_mul_sub_iff_modEq_comp hq₁ hcn1]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨hm1, hm2⟩
        have hd1' : (q₁ : ℤ) ∣ (r1 - (m : ℤ)) := Int.modEq_iff_dvd.mp (hm1.trans hr1_q1.symm)
        have hd2' : (d : ℤ) ∣ (r1 - (m : ℤ)) := dvd_sub hr1_d (Int.ofNat_dvd.mpr hm2)
        rw [Int.modEq_iff_dvd, Nat.cast_mul]
        exact hcop_q1d.isCoprime.mul_dvd hd1' hd2'
      · intro hm
        rw [Int.modEq_iff_dvd, Nat.cast_mul] at hm
        have hd1' : (q₁ : ℤ) ∣ (r1 - (m : ℤ)) := (dvd_mul_right _ _).trans hm
        have hd2' : (d : ℤ) ∣ (r1 - (m : ℤ)) := (dvd_mul_left _ _).trans hm
        refine ⟨(Int.modEq_iff_dvd.mpr hd1').trans hr1_q1, ?_⟩
        exact Int.ofNat_dvd.mp (by simpa using dvd_sub hr1_d hd2')
    rw [hfilt]
    exact hconst (q₁ * d) r1 M (Nat.mul_pos hq₁ hd1) hM
  calc
    ‖∑ d ∈ q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁), _‖
      ≤ ∑ d ∈ q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁),
          ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            ((∑ m ∈ I.filter (fun m : ℕ => (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ d ∣ m), f m) -
              ((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * d : ℕ) : ℂ)))‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun d _ => by rw [← mul_sub]))
    _ ≤ ∑ _d ∈ q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁), C0 := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [norm_mul]
        exact (mul_le_mul (norm_moebius_le_one d) (hd_bd d hd) (norm_nonneg _)
          zero_le_one).trans (by rw [one_mul])
    _ = ((q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁)).card : ℝ) * C0 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q₂.divisors.card : ℝ) * C0 := by
        refine mul_le_mul_of_nonneg_right ?_ hC0.le
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    _ = C0 * (q₂.divisors.card : ℝ) := by ring

/-! ### Composite Dispersion Definitions, Cauchy–Schwarz, and Expansions -/

noncomputable def compDispA (N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ q ∈ compSet Q a, c q *
    ∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)), β n

noncomputable def compDispB (N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ q ∈ compSet Q a, c q * (((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
    ∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n : ℕ => Nat.Coprime (m * n) q), β n

noncomputable def compDispW (r : ℕ) (M N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 ⌊3 * M⌋₊,
    (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ) *
      (compDispA N Q a c β m * starRingEnd ℂ (compDispA N Q a c β m))

noncomputable def compDispV (r : ℕ) (M N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 ⌊3 * M⌋₊,
    (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ) *
      (compDispA N Q a c β m * starRingEnd ℂ (compDispB N Q a c β m))

noncomputable def compDispU (r : ℕ) (M N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 ⌊3 * M⌋₊,
    (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ) *
      (compDispB N Q a c β m * starRingEnd ℂ (compDispB N Q a c β m))

noncomputable def compDispUVMT (M N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
    (c q₁ * starRingEnd ℂ (c q₂)) *
      (((3 : ℂ) / 2) * ((M : ℂ) / ((Nat.totient (qGcd q₁ q₂) * Nat.lcm q₁ q₂ : ℕ) : ℂ))) *
    ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
      ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
        β n₁ * starRingEnd ℂ (β n₂)

noncomputable def compDispWMT (M N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
    (c q₁ * starRingEnd ℂ (c q₂)) *
      (((3 : ℂ) / 2) * ((M : ℂ) / ((Nat.lcm q₁ q₂ : ℕ) : ℂ))) *
    ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
      ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
          (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
        β n₁ * starRingEnd ℂ (β n₂)

private lemma comp_norm_sub_sq_eq_re (z w : ℂ) :
    ‖z - w‖ ^ 2 = (z * starRingEnd ℂ z - 2 * (z * starRingEnd ℂ w) + w * starRingEnd ℂ w).re := by
  have h1 : ∀ u : ℂ, (u * starRingEnd ℂ u).re = ‖u‖ ^ 2 := fun u => by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h2 : (w * starRingEnd ℂ z).re = (z * starRingEnd ℂ w).re := by
    have : starRingEnd ℂ (z * starRingEnd ℂ w) = w * starRingEnd ℂ z := by simp [mul_comm]
    rw [← this, Complex.conj_re]
  have hexp : (z - w) * starRingEnd ℂ (z - w) =
      z * starRingEnd ℂ z - z * starRingEnd ℂ w - w * starRingEnd ℂ z + w * starRingEnd ℂ w := by
    simp only [map_sub]; ring
  have h2re : (2 * (z * starRingEnd ℂ w)).re = 2 * (z * starRingEnd ℂ w).re := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  rw [← h1 (z - w), hexp]
  simp only [Complex.add_re, Complex.sub_re, h2re]
  linarith [h2]

lemma deltaComp_sq_le_re_disp {r : ℕ} (hr : 1 ≤ r) {M N Q : ℝ}
    (hM : 1 ≤ M) (a : ℤ) (α β : ℕ → ℂ) :
    ∃ c : ℕ → ℂ, (∀ q : ℕ, ‖c q‖ ≤ 1) ∧
      (deltaComp α β M N Q a) ^ 2 ≤
        (∑ m ∈ FouvryRadziwill.dyadic2 M, ‖α m‖ ^ 2) *
          (compDispW r M N Q a c β - 2 * compDispV r M N Q a c β +
            compDispU r M N Q a c β).re := by
  let c : ℕ → ℂ := fun q =>
    if errCompUnres α β M N q a = 0 then 0
    else starRingEnd ℂ (errCompUnres α β M N q a) / (‖errCompUnres α β M N q a‖ : ℂ)
  have hc : ∀ q : ℕ, ‖c q‖ ≤ 1 := by
    intro q; dsimp [c]; split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]
  have hc_mul : ∀ q : ℕ, c q * errCompUnres α β M N q a = (‖errCompUnres α β M N q a‖ : ℂ) := by
    intro q; dsimp [c]; split_ifs with h0
    · simp [h0]
    · have hnorm_ne : (‖errCompUnres α β M N q a‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hnorm_ne]
  have hdelta_eq : (deltaComp α β M N Q a : ℂ) =
      ∑ m ∈ FouvryRadziwill.dyadic2 M, α m * (compDispA N Q a c β m - compDispB N Q a c β m) := by
    unfold deltaComp
    rw [Complex.ofReal_sum]
    have h1 : ∑ q ∈ compSet Q a, (‖errCompUnres α β M N q a‖ : ℂ) =
        ∑ q ∈ compSet Q a, c q * errCompUnres α β M N q a :=
      Finset.sum_congr rfl fun q _ => (hc_mul q).symm
    rw [h1]
    have h2 : ∀ q ∈ compSet Q a, c q * errCompUnres α β M N q a =
        ∑ m ∈ FouvryRadziwill.dyadic2 M, α m * (c q *
          (∑ n ∈ (FouvryRadziwill.dyadic2 N).filter
            (fun n : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)), β n) -
          c q * (((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
          (∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n : ℕ => Nat.Coprime (m * n) q), β n)) := by
      intro q _
      unfold errCompUnres FouvryRadziwill.dyadic2
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]; rfl
  have hdelta_nn : 0 ≤ deltaComp α β M N Q a := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hdelta_le : deltaComp α β M N Q a ≤
      ∑ m ∈ FouvryRadziwill.dyadic2 M, ‖α m‖ * ‖compDispA N Q a c β m - compDispB N Q a c β m‖ := by
    have hnorm : deltaComp α β M N Q a = ‖(deltaComp α β M N Q a : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdelta_nn]
    rw [hnorm, hdelta_eq]
    calc
      ‖∑ m ∈ FouvryRadziwill.dyadic2 M, α m * (compDispA N Q a c β m - compDispB N Q a c β m)‖
        ≤ ∑ m ∈ FouvryRadziwill.dyadic2 M, ‖α m * (compDispA N Q a c β m - compDispB N Q a c β m)‖ :=
          norm_sum_le _ _
      _ = ∑ m ∈ FouvryRadziwill.dyadic2 M, ‖α m‖ * ‖compDispA N Q a c β m - compDispB N Q a c β m‖ :=
          Finset.sum_congr rfl fun _ _ => norm_mul _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (FouvryRadziwill.dyadic2 M)
    (fun m => ‖α m‖) (fun m => ‖compDispA N Q a c β m - compDispB N Q a c β m‖)
  have hsq_le : (deltaComp α β M N Q a) ^ 2 ≤
      (∑ m ∈ FouvryRadziwill.dyadic2 M, ‖α m‖ ^ 2) *
        (∑ m ∈ FouvryRadziwill.dyadic2 M, ‖compDispA N Q a c β m - compDispB N Q a c β m‖ ^ 2) :=
    (pow_le_pow_left₀ hdelta_nn hdelta_le 2).trans hcs
  have hsubM : FouvryRadziwill.dyadic2 M ⊆ Finset.Icc 1 ⌊3 * M⌋₊ := by
    intro m hm
    exact Finset.mem_Icc.mpr ⟨FouvryRadziwill.dyadic2_pos hM hm,
      (Finset.mem_Ioc.mp hm).2.trans (Nat.floor_mono (by linarith))⟩
  have hbump_le : ∑ m ∈ FouvryRadziwill.dyadic2 M,
        ‖compDispA N Q a c β m - compDispB N Q a c β m‖ ^ 2 ≤
      ∑ m ∈ Finset.Icc 1 ⌊3 * M⌋₊,
        FouvryRadziwill.psiBump r ((m : ℝ) / M) *
          ‖compDispA N Q a c β m - compDispB N Q a c β m‖ ^ 2 := by
    have heq1 : ∑ m ∈ FouvryRadziwill.dyadic2 M,
          ‖compDispA N Q a c β m - compDispB N Q a c β m‖ ^ 2 =
        ∑ m ∈ FouvryRadziwill.dyadic2 M,
          FouvryRadziwill.psiBump r ((m : ℝ) / M) *
            ‖compDispA N Q a c β m - compDispB N Q a c β m‖ ^ 2 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hMpos : (0 : ℝ) < M := by linarith
      have ht1 : 1 ≤ (m : ℝ) / M := (one_le_div hMpos).mpr (FouvryRadziwill.dyadic2_gt (by linarith) hm).le
      have ht2 : (m : ℝ) / M ≤ 2 := (div_le_iff₀ hMpos).mpr (FouvryRadziwill.dyadic2_le (by linarith) hm)
      rw [FouvryRadziwill.psiBump_eq_one hr ht1 ht2, one_mul]
    rw [heq1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubM fun _ _ _ =>
      mul_nonneg (FouvryRadziwill.psiBump_nonneg r _) (sq_nonneg _)
  have hexp_re : ∑ m ∈ Finset.Icc 1 ⌊3 * M⌋₊,
      FouvryRadziwill.psiBump r ((m : ℝ) / M) *
        ‖compDispA N Q a c β m - compDispB N Q a c β m‖ ^ 2 =
      (compDispW r M N Q a c β - 2 * compDispV r M N Q a c β + compDispU r M N Q a c β).re := by
    unfold compDispW compDispV compDispU
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [comp_norm_sub_sq_eq_re]
    have hmul : (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ) *
          (compDispA N Q a c β m * starRingEnd ℂ (compDispA N Q a c β m)) -
        2 * ((FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ) *
          (compDispA N Q a c β m * starRingEnd ℂ (compDispB N Q a c β m))) +
        (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ) *
          (compDispB N Q a c β m * starRingEnd ℂ (compDispB N Q a c β m)) =
        (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ) *
          (compDispA N Q a c β m * starRingEnd ℂ (compDispA N Q a c β m) -
           2 * (compDispA N Q a c β m * starRingEnd ℂ (compDispB N Q a c β m)) +
           compDispB N Q a c β m * starRingEnd ℂ (compDispB N Q a c β m)) := by ring
    rw [hmul, Complex.re_ofReal_mul]
  refine ⟨c, hc, ?_⟩
  rw [← hexp_re]
  exact hsq_le.trans (mul_le_mul_of_nonneg_left hbump_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private lemma comp_psi_mul_filter_sums (z : ℂ) (s₁ s₂ : Finset ℕ) (P₁ P₂ : ℕ → Prop)
    [DecidablePred P₁] [DecidablePred P₂] (f₁ f₂ : ℕ → ℂ) :
    z * ((∑ n₁ ∈ s₁.filter P₁, f₁ n₁) * (∑ n₂ ∈ s₂.filter P₂, f₂ n₂)) =
      ∑ n₁ ∈ s₁, ∑ n₂ ∈ s₂, f₁ n₁ * f₂ n₂ * (if P₁ n₁ ∧ P₂ n₂ then z else 0) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  by_cases hp1 : P₁ n₁ <;> by_cases hp2 : P₂ n₂ <;> simp [hp1, hp2]
  ring

private lemma comp_swap_sum (I P : Finset ℕ) (S₁ : ℕ → Finset ℕ) (S₂ : ℕ → ℕ → ℕ → Finset ℕ)
    (w : ℕ → ℕ → ℂ) (f₁ f₂ : ℕ → ℂ) (g : ℕ → ℂ) (Q : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ q₁ q₂ n₁ n₂ m, Decidable (Q q₁ q₂ n₁ n₂ m)] :
    (∑ m ∈ I, ∑ q₁ ∈ P, ∑ q₂ ∈ P, w q₁ q₂ *
      ∑ n₁ ∈ S₁ q₁, ∑ n₂ ∈ S₂ q₁ q₂ n₁, f₁ n₁ * f₂ n₂ * (if Q q₁ q₂ n₁ n₂ m then g m else 0)) =
    ∑ q₁ ∈ P, ∑ q₂ ∈ P, w q₁ q₂ *
      ∑ n₁ ∈ S₁ q₁, ∑ n₂ ∈ S₂ q₁ q₂ n₁, f₁ n₁ * f₂ n₂ *
        ∑ m ∈ I.filter (fun m => Q q₁ q₂ n₁ n₂ m), g m := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₂ _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  rw [← Finset.mul_sum, Finset.sum_filter]

lemma compDispW_eq_expanded (r : ℕ) {M N Q : ℝ} (hQ : 1 ≤ Q) (a : ℤ) (c β : ℕ → ℂ) :
    compDispW r M N Q a c β =
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, (c q₁ * starRingEnd ℂ (c q₂)) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            β n₁ * starRingEnd ℂ (β n₂) *
            ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
              (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ) := by
  have hterm : ∀ m : ℕ,
      (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ) *
        (compDispA N Q a c β m * starRingEnd ℂ (compDispA N Q a c β m)) =
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, (c q₁ * starRingEnd ℂ (c q₂)) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            β n₁ * starRingEnd ℂ (β n₂) *
              (if (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)
               then (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ) else 0) := by
    intro m
    unfold compDispA
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
    rw [map_mul, map_sum]
    have hq1_cop := (compSet_mem_props hQ hq₁).2.1
    have hq2_cop := (compSet_mem_props hQ hq₂).2.1
    have hf1 : (FouvryRadziwill.dyadic2 N).filter (fun n => (q₁ : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) =
        ((FouvryRadziwill.dyadic2 N).filter (fun n => Nat.Coprime n q₁)).filter
          (fun n => (q₁ : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) := by
      ext n; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, (coprime_of_dvd_mul_sub_comp hq1_cop h2).2⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    have hf2 : (FouvryRadziwill.dyadic2 N).filter (fun n => (q₂ : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) =
        ((FouvryRadziwill.dyadic2 N).filter (fun n => Nat.Coprime n q₂)).filter
          (fun n => (q₂ : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) := by
      ext n; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, (coprime_of_dvd_mul_sub_comp hq2_cop h2).2⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    have hbase : (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ) *
        (c q₁ * (∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n => (q₁ : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)), β n) *
        (starRingEnd ℂ (c q₂) *
          ∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n => (q₂ : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)),
            starRingEnd ℂ (β n))) =
        (c q₁ * starRingEnd ℂ (c q₂)) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n => Nat.Coprime n q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n => Nat.Coprime n q₂),
            β n₁ * starRingEnd ℂ (β n₂) *
              (if (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)
               then (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ) else 0) := by
      rw [hf1, hf2, ← comp_psi_mul_filter_sums]; ring
    rw [hbase]
    congr 1
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    have hsub : (FouvryRadziwill.dyadic2 N).filter
          (fun n₂ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂) ⊆
        (FouvryRadziwill.dyadic2 N).filter (fun n₂ => Nat.Coprime n₂ q₂) := by
      intro n₂ hn₂
      obtain ⟨hD, hc2, _⟩ := Finset.mem_filter.mp hn₂
      exact Finset.mem_filter.mpr ⟨hD, hc2⟩
    refine (Finset.sum_subset hsub fun n₂ hn₂ hnot => ?_).symm
    have hnot_and : ¬ ((q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)) := by
      rintro ⟨hd1, hd2⟩
      apply hnot
      obtain ⟨hD, hc2⟩ := Finset.mem_filter.mp hn₂
      exact Finset.mem_filter.mpr ⟨hD, hc2, mod_eq_gcd_of_dvd_mul_sub hq1_cop hd1 hd2⟩
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot_and), mul_zero]
  unfold compDispW
  rw [Finset.sum_congr rfl fun m _ => hterm m]
  exact comp_swap_sum (Finset.Icc 1 ⌊3 * M⌋₊) (compSet Q a)
    (fun q => (FouvryRadziwill.dyadic2 N).filter (fun n => Nat.Coprime n q))
    (fun q₁ q₂ n₁ => (FouvryRadziwill.dyadic2 N).filter
      (fun n₂ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂))
    (fun q₁ q₂ => c q₁ * starRingEnd ℂ (c q₂)) β (fun n => starRingEnd ℂ (β n))
    (fun m => (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ))
    (fun q₁ q₂ n₁ n₂ m => (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a))

lemma compDispV_eq_expanded (r : ℕ) {M N Q : ℝ} (hQ : 1 ≤ Q) (a : ℤ) (c β : ℕ → ℂ) :
    compDispV r M N Q a c β =
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
        (c q₁ * starRingEnd ℂ (c q₂)) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            β n₁ * starRingEnd ℂ (β n₂) *
            ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m q₂),
              (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ) := by
  have hterm : ∀ m : ℕ,
      (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ) *
        (compDispA N Q a c β m * starRingEnd ℂ (compDispB N Q a c β m)) =
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
        (c q₁ * starRingEnd ℂ (c q₂)) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            β n₁ * starRingEnd ℂ (β n₂) *
              (if (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m q₂
               then (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ) else 0) := by
    intro m
    unfold compDispA compDispB
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [map_mul, map_mul, Complex.conj_ofReal, map_sum]
    have hq1_cop := (compSet_mem_props hQ hq₁).2.1
    have hf1 : (FouvryRadziwill.dyadic2 N).filter (fun n => (q₁ : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) =
        ((FouvryRadziwill.dyadic2 N).filter (fun n => Nat.Coprime n q₁)).filter
          (fun n => (q₁ : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) := by
      ext n; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, (coprime_of_dvd_mul_sub_comp hq1_cop h2).2⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    have hf2 : (FouvryRadziwill.dyadic2 N).filter (fun n => Nat.Coprime (m * n) q₂) =
        ((FouvryRadziwill.dyadic2 N).filter (fun n => Nat.Coprime n q₂)).filter
          (fun _ => Nat.Coprime m q₂) := by
      ext n; simp only [Finset.mem_filter, Nat.coprime_mul_iff_left]; tauto
    rw [hf1, hf2, ← comp_psi_mul_filter_sums]; ring
  unfold compDispV
  rw [Finset.sum_congr rfl fun m _ => hterm m]
  exact comp_swap_sum (Finset.Icc 1 ⌊3 * M⌋₊) (compSet Q a)
    (fun q => (FouvryRadziwill.dyadic2 N).filter (fun n => Nat.Coprime n q))
    (fun _ q₂ _ => (FouvryRadziwill.dyadic2 N).filter (fun n => Nat.Coprime n q₂))
    (fun q₁ q₂ => (c q₁ * starRingEnd ℂ (c q₂)) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ))
    β (fun n => starRingEnd ℂ (β n))
    (fun m => (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ))
    (fun q₁ q₂ n₁ _ m => (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m q₂)

lemma compDispU_eq_expanded (r : ℕ) (M N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ) :
    compDispU r M N Q a c β =
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
        (c q₁ * starRingEnd ℂ (c q₂)) *
          ((((1 / (Nat.totient q₁ : ℝ)) : ℝ) : ℂ) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ)) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            β n₁ * starRingEnd ℂ (β n₂) *
            ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => Nat.Coprime m (q₁ * q₂)),
              (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ) := by
  have hterm : ∀ m : ℕ,
      (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ) *
        (compDispB N Q a c β m * starRingEnd ℂ (compDispB N Q a c β m)) =
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
        (c q₁ * starRingEnd ℂ (c q₂)) *
          ((((1 / (Nat.totient q₁ : ℝ)) : ℝ) : ℂ) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ)) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            β n₁ * starRingEnd ℂ (β n₂) *
              (if Nat.Coprime m q₁ ∧ Nat.Coprime m q₂
               then (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ) else 0) := by
    intro m
    unfold compDispB
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [map_mul, map_mul, Complex.conj_ofReal, map_sum]
    have hf1 : (FouvryRadziwill.dyadic2 N).filter (fun n => Nat.Coprime (m * n) q₁) =
        ((FouvryRadziwill.dyadic2 N).filter (fun n => Nat.Coprime n q₁)).filter
          (fun _ => Nat.Coprime m q₁) := by
      ext n; simp only [Finset.mem_filter, Nat.coprime_mul_iff_left]; tauto
    have hf2 : (FouvryRadziwill.dyadic2 N).filter (fun n => Nat.Coprime (m * n) q₂) =
        ((FouvryRadziwill.dyadic2 N).filter (fun n => Nat.Coprime n q₂)).filter
          (fun _ => Nat.Coprime m q₂) := by
      ext n; simp only [Finset.mem_filter, Nat.coprime_mul_iff_left]; tauto
    rw [hf1, hf2, ← comp_psi_mul_filter_sums]; ring
  unfold compDispU
  rw [Finset.sum_congr rfl fun m _ => hterm m]
  rw [comp_swap_sum (Finset.Icc 1 ⌊3 * M⌋₊) (compSet Q a)
    (fun q => (FouvryRadziwill.dyadic2 N).filter (fun n => Nat.Coprime n q))
    (fun _ q₂ _ => (FouvryRadziwill.dyadic2 N).filter (fun n => Nat.Coprime n q₂))
    (fun q₁ q₂ => (c q₁ * starRingEnd ℂ (c q₂)) *
      ((((1 / (Nat.totient q₁ : ℝ)) : ℝ) : ℂ) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ)))
    β (fun n => starRingEnd ℂ (β n))
    (fun m => (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ))
    (fun q₁ q₂ _ _ m => Nat.Coprime m q₁ ∧ Nat.Coprime m q₂)]
  refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m; simp [Nat.coprime_mul_iff_right]

end FouvryRadziwillComp
