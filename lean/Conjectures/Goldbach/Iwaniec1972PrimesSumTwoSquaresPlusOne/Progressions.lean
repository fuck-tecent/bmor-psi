import Main
import Conjectures.Goldbach.GrhProgressionError
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset ArithmeticFunction

namespace IwaniecShift

noncomputable def primeMass (N d : ℕ) : ℝ :=
  ∑ p ∈ (Icc 2 N).filter (fun p => p.Prime ∧ p % 8 = 3 ∧ d ∣ (p - 1) / 2),
    Real.log p

private theorem crt_filter {d : ℕ} (hc : Nat.Coprime 8 d) :
    ∃ a : ℕ, Nat.Coprime a (8 * d) ∧ ∀ p : ℕ,
      (p % 8 = 3 ∧ d ∣ (p - 1) / 2) ↔ p % (8 * d) = a % (8 * d) := by
  let a := Nat.chineseRemainder hc 3 1
  have h8 : Nat.Coprime a.val 8 := by
    change Nat.gcd a.val 8 = 1
    rw [a.property.1.gcd_eq]
    decide
  have hd : Nat.Coprime a.val d := by
    change Nat.gcd a.val d = 1
    rw [a.property.2.gcd_eq, Nat.gcd_one_left]
  have hd2 : Nat.Coprime d 2 := (hc.coprime_dvd_left (by decide : 2 ∣ 8)).symm
  refine ⟨a.val, Nat.Coprime.mul_right h8 hd, ?_⟩
  intro p
  change _ ↔ p ≡ a.val [MOD 8 * d]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  have simplify_mod : p ≡ a.val [MOD 8] ↔ p % 8 = 3 :=
    ⟨fun h => h.trans a.property.1, fun h => (show p ≡ 3 [MOD 8] from h).trans a.property.1.symm⟩
  rw [simplify_mod]
  apply and_congr_right
  intro hp
  have h1 : 1 ≤ p := by omega
  have hdouble : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hcong : p ≡ a.val [MOD d] ↔ 1 ≡ p [MOD d] :=
    ⟨fun h => (h.trans a.property.2).symm, fun h => h.symm.trans a.property.2.symm⟩
  rw [hcong, Nat.modEq_iff_dvd' h1]
  constructor
  · intro h
    exact hdouble ▸ dvd_mul_of_dvd_right h 2
  · intro h
    exact hd2.dvd_of_dvd_mul_left (hdouble.symm ▸ h)

theorem primeCorrection {N q a : ℕ} (hN : 1 ≤ N) :
    |(∑ p ∈ (Icc 2 N).filter (fun p => p.Prime ∧ p % q = a % q), Real.log p) -
      ∑ k ∈ (range (N+1)).filter (fun k => k % q = a % q), vonMangoldt k| ≤
      2 * Real.sqrt N * Real.log N := by
  classical
  let S := (Ioc 0 N).filter (fun k => k % q = a % q)
  have he : range (N+1) = insert 0 (Ioc 0 N) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  have hp : (∑ k ∈ (range (N+1)).filter (fun k => k % q = a % q), vonMangoldt k) =
      ∑ k ∈ S, vonMangoldt k := by
    simp only [S, sum_filter, he, sum_insert (by simp : 0 ∉ Ioc 0 N),
      ArithmeticFunction.map_zero, ite_self, zero_add]
  have hset : (Icc 2 N).filter (fun p => p.Prime ∧ p % q = a % q) = S.filter Nat.Prime := by
    ext p
    simp only [S, mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨h2,hn⟩, hpr, hm⟩
      exact ⟨⟨⟨by omega,hn⟩,hm⟩,hpr⟩
    · rintro ⟨⟨⟨_,hn⟩,hm⟩,hpr⟩
      exact ⟨⟨hpr.two_le,hn⟩,hpr,hm⟩
  have ht : (∑ p ∈ S.filter Nat.Prime, Real.log p) =
      ∑ p ∈ S.filter Nat.Prime, vonMangoldt p :=
    sum_congr rfl fun p hp' => (vonMangoldt_apply_prime (mem_filter.mp hp').2).symm
  rw [hp, hset, ht, abs_sub_comm, ← sum_filter_add_sum_filter_not S Nat.Prime vonMangoldt, add_sub_cancel_left,
    abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
  refine le_trans ?_ (Chebyshev.psi_sub_theta_le (by exact_mod_cast hN : 1 ≤ (N : ℝ)))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hk).1).1, (mem_filter.mp hk).2⟩
  · exact fun _ _ _ => vonMangoldt_nonneg

theorem primeMass_error :
    ∃ C : ℝ, 0 < C ∧ ∀ N d : ℕ, 3 ≤ N → Nat.Coprime 8 d →
      |primeMass N d - (N : ℝ) / (4 * d.totient)| ≤
        C * Real.sqrt N * (Real.log (16 * (d : ℝ) * N)) ^ 2 := by
  obtain ⟨C,hC,HG⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨2+C, by positivity, ?_⟩
  intro N d hN hc
  obtain ⟨a,ha,hcrt⟩ := crt_filter hc
  have hd : 0 < d := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    subst d
    norm_num at hc
  have hident : primeMass N d =
      ∑ p ∈ (Icc 2 N).filter (fun p => p.Prime ∧ p % (8 * d) = a % (8 * d)), Real.log p := by
    unfold primeMass
    simp_rw [hcrt]
  have hg := HG (8*d) a N (by omega) ha (by omega)
  rw [Nat.totient_mul hc, show Nat.totient 8 = 4 by decide, Nat.cast_mul, Nat.cast_ofNat] at hg
  push_cast at hg
  rw [show 2 * (8 * (d:ℝ)) * N = 16 * (d:ℝ) * N by ring] at hg
  have hnr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnlog : 1 ≤ Real.log N := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ (N : ℝ) by linarith [Real.exp_one_lt_d9])
  have hlog : Real.log N ≤ Real.log (16 * (d : ℝ) * N) :=
    Real.log_le_log (by positivity) (le_mul_of_one_le_left (by positivity) (by linarith))
  have hs : Real.log N ≤ (Real.log (16 * (d : ℝ) * N)) ^ 2 :=
    hlog.trans (by
      rw [sq]
      exact le_mul_of_one_le_right (by linarith) (hnlog.trans hlog))
  rw [hident]
  exact (abs_sub_le _ _ _).trans ((add_le_add
    ((primeCorrection (q := 8*d) (a := a) (by omega : 1 ≤ N)).trans
      (mul_le_mul_of_nonneg_left hs (by positivity))) hg).trans_eq (by ring))

/-- Total error on any set of odd sieve moduli up to the selected level. -/
theorem total_primeMass_error :
    ∃ C : ℝ, 0 < C ∧ ∀ N D : ℕ, 3 ≤ N → ∀ S : Finset ℕ,
      S ⊆ Icc 1 D → (∀ d ∈ S, Nat.Coprime 8 d) →
      ∑ d ∈ S, |primeMass N d - (N : ℝ) / (4 * d.totient)| ≤
        (D : ℝ) * (C * Real.sqrt N * (Real.log (16 * (D : ℝ) * N)) ^ 2) := by
  obtain ⟨C,hC,h⟩ := primeMass_error
  refine ⟨C,hC,?_⟩
  intro N D hN S hS hc
  let B := C * Real.sqrt N * (Real.log (16 * (D : ℝ) * N)) ^ 2
  have HB : 0 ≤ B := by dsimp [B]; positivity
  calc
    _ ≤ ∑ _d ∈ S, B := by
      apply sum_le_sum
      intro d hd
      obtain ⟨h1,hD⟩ := mem_Icc.mp (hS hd)
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast h1
      have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      have hpos : 1 ≤ 16 * (d : ℝ) * N :=
        one_le_mul_of_one_le_of_one_le (by linarith) hn1
      have hmono : 16 * (d : ℝ) * N ≤ 16 * (D : ℝ) * N := by
        gcongr
      exact (h N d hN (hc d hd)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg hpos) (Real.log_le_log (by linarith) hmono) 2)
        (by positivity))
    _ = (S.card : ℝ) * B := by simp
    _ ≤ (D : ℝ) * B := by
      apply mul_le_mul_of_nonneg_right _ HB
      exact_mod_cast (show S.card ≤ D by simpa using card_le_card hS)

open Filter

/-- At every fixed exponent strictly below one half, the total error is
arbitrarily small on the weighted half-dimensional scale. -/
theorem remainder_at_level {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, (D : ℝ) ≤ (N : ℝ) ^ (1/2 - δ) →
      ∀ S : Finset ℕ, S ⊆ Icc 1 D → (∀ d ∈ S, Nat.Coprime 8 d) →
      ∑ d ∈ S, |primeMass N d - (N : ℝ) / (4 * d.totient)| ≤
        η * N / Real.sqrt (Real.log N) := by
  obtain ⟨C,hC,h⟩ := total_primeMass_error
  have hsmall := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop (5/2 : ℝ) hδ).bound
      (show 0 < η/(16*C) by positivity))
  filter_upwards [hsmall, eventually_ge_atTop (4 : ℕ)] with N hN h4
  have hNR : (4 : ℝ) ≤ N := by exact_mod_cast h4
  have hn : (0 : ℝ) < N := by linarith
  have hn1 : (1 : ℝ) ≤ N := by linarith
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  change ‖Real.log (N : ℝ) ^ (5/2 : ℝ)‖ ≤ η / (16*C) * ‖(N : ℝ) ^ δ‖ at hN
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)] at hN
  intro D hD S hS hc
  by_cases hzero : D = 0
  · subst D
    have hnil : S = ∅ := by simpa using hS
    simp [hnil, show 0 ≤ η * (N:ℝ) / Real.sqrt (Real.log N) by positivity]
  have hdR : (1 : ℝ) ≤ D := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hzero
  have hdN : (D : ℝ) ≤ N := hD.trans ((Real.rpow_le_rpow_of_exponent_le hn1
    (show 1/2 - δ ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  have harg : 16 * (D : ℝ) * N ≤ (N : ℝ)^4 := by
    calc 16 * (D : ℝ) * N ≤ (N : ℝ)^2 * N * N := by
          gcongr
          nlinarith
         _ = _ := by ring
  have hlog := Real.log_le_log (show 0 < 16 * (D : ℝ) * N by positivity) harg
  rw [Real.log_pow] at hlog
  have hnon : 0 ≤ Real.log (16 * (D : ℝ) * N) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (by linarith) hn1)
  have hh := h N D (by omega) S hS hc
  have hB : (D:ℝ) * (C * Real.sqrt N * Real.log (16*(D:ℝ)*N)^2) ≤
      (N:ℝ)^(1/2-δ) * (C * Real.sqrt N * (4*Real.log N)^2) := by
    exact mul_le_mul hD (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnon hlog 2) (by positivity))
      (by positivity) (by positivity)
  have hprod : (N:ℝ)^(1/2-δ) * Real.sqrt N * (N:ℝ)^δ = N := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn, ← Real.rpow_add hn]
    convert Real.rpow_one (N:ℝ) using 2; ring
  have hscale : (Real.log N)^2 * Real.sqrt (Real.log N) = (Real.log N)^(5/2 : ℝ) := by
    rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_add hl]
    norm_num
  apply hh.trans (hB.trans ?_)
  apply (le_div_iff₀ (Real.sqrt_pos.2 hl)).mpr
  calc
    _ = (16*C) * ((N:ℝ)^(1/2-δ) * Real.sqrt N) * ((Real.log N)^2 * Real.sqrt (Real.log N)) := by ring
    _ ≤ (16*C) * ((N:ℝ)^(1/2-δ) * Real.sqrt N) * (η / (16*C) * (N:ℝ)^δ) := by
      rw [hscale]; exact mul_le_mul_of_nonneg_left hN (by positivity)
    _ = η * ((N:ℝ)^(1/2-δ) * Real.sqrt N * (N:ℝ)^δ) := by field_simp
    _ = _ := by rw [hprod]

end IwaniecShift
