import Conjectures.Goldbach.OaildGoldRough.Combine

/- Prime power removal follows OaildTwinRough.Weights, by wcwishson.
   The primes dividing H are handled after obtaining an actual prime. -/
noncomputable section
namespace OaildInterior
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus Dyadic2k.RI
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

lemma bounds {H n : ℕ} (hH : 32 ≤ H) (hn : n ∈ window H) :
    3 ≤ n ∧ n < H ∧ H ≤ 3*n ∧ 3*n ≤ 2*H ∧ Odd n := by
  obtain ⟨hi,ho⟩ := mem_filter.mp hn
  simp only [mem_Ico, leftEnd, rightEnd] at hi
  exact ⟨by omega,by omega,by omega,by omega,ho⟩

lemma hit {H : ℕ} (hH : 32 ≤ H) (η : ℝ) (w : ArithmeticFunction ℝ)
    (hs : ∀ m : ℕ, m ≠ 0 → divisorSum w m ≤ sieveSetIndicator (upperP η H ∪ upperQ η H) m)
    (hw : Chebyshev.psi H - Chebyshev.theta H <
      ∑ n ∈ window H, vonMangoldt n * divisorSum w (H-n)) :
    ∃ n ∈ window H, n.Prime ∧ ∀ p ∈ upperP η H ∪ upperQ η H, ¬ p ∣ H-n := by
  by_contra h
  apply (not_le.mpr hw)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  refine le_trans (b := ∑ n ∈ (window H).filter (fun n => ¬n.Prime), vonMangoldt n) ?_ ?_
  · rw [sum_filter]
    apply sum_le_sum
    intro n hn
    have hs' := hs (H-n) (Nat.sub_pos_of_lt (bounds hH hn).2.1).ne'
    unfold sieveSetIndicator at hs'
    by_cases hp : n.Prime
    · have hbad : ¬ (∀ p ∈ upperP η H ∪ upperQ η H, ¬ p ∣ H-n) :=
        fun hgood => h ⟨n,hn,hp,hgood⟩
      rw [ite_eq_right (not_not.mpr hp)]
      rw [ite_eq_right hbad] at hs'
      exact mul_nonpos_of_nonneg_of_nonpos vonMangoldt_nonneg hs'
    · rw [ite_eq_left hp]
      exact mul_le_of_le_one_right vonMangoldt_nonneg (hs'.trans (by split <;> norm_num))
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
    intro n hn
    obtain ⟨hi,hp⟩ := mem_filter.mp hn
    obtain ⟨hl,hu,_⟩ := bounds hH hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hu.le⟩,hp⟩

lemma rough_other {H n : ℕ} (hH : 32 ≤ H) (he : Even H) (hn : n ∈ window H)
    (hpr : n.Prime) {η : ℝ} (hg : ∀ p ∈ upperP η H ∪ upperQ η H, ¬ p ∣ H-n) :
    1 < H-n ∧ ∀ p : ℕ, p.Prime → p ∣ H-n → H-n < p^4 := by
  obtain ⟨h3,hnH,hlo,hhi,ho⟩ := bounds hH hn
  refine ⟨by omega,?_⟩
  intro p hp hd
  by_cases h : p ∣ H
  · have hpn : p ∣ n := by
      have := Nat.dvd_sub h hd
      rwa [Nat.sub_sub_self hnH.le] at this
    rw [(Nat.prime_dvd_prime_iff_eq hp hpr).mp hpn]
    have hsq : 3*n ≤ n^2 := by rw [sq];exact Nat.mul_le_mul_right n h3
    exact lt_of_lt_of_le (by omega : H-n < n^2)
      (Nat.pow_le_pow_right hpr.pos (by decide : 2 ≤ 4))
  have hodd := hp.odd_of_ne_two (fun eq => h (eq.symm ▸ even_iff_two_dvd.mp he))
  have hz : upperZ H < p := by
    by_contra! hle
    apply hg p _ hd
    have hm : p ∈ oddPrimesUpTo (upperZ H) :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hodd⟩
    by_cases hs : p ∈ oddPrimesUpTo ⌊(H:ℝ)^η⌋₊
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,h⟩)
    · apply mem_union_right
      apply mem_filter.mpr
      refine ⟨?_,h⟩
      rw [largeRosserPrimes,Nat.add_sub_cancel]
      exact mem_sdiff.mpr ⟨hm,hs⟩
  have hone : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hpow : (H:ℝ) ≤ (p:ℝ)^4 := by
    calc
      _ ≤ (H:ℝ)^(2649/10000 * (4:ℕ) : ℝ) := by
        exact (Real.rpow_one (H:ℝ)).symm.le.trans
          (Real.rpow_le_rpow_of_exponent_le hone (by norm_num))
      _ = ((H:ℝ)^(2649/10000:ℝ))^4 := Real.rpow_mul_natCast (by positivity) _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity)
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr hz.le)) _
  exact (show H-n < H by omega).trans_le (by exact_mod_cast hpow)

theorem eventually_hit (hc : APCommon) (hg : Goldbach.Dyadic2k.HighModulus.DirichletGRH) :
    ∀ᶠ H : ℕ in atTop, Even H → ∃ n ∈ Icc 1 H, (H ≤ 3*n ∧ 3*n ≤ 2*H) ∧
      (1 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → n < p^4) ∧
      (1 < H-n ∧ ∀ p : ℕ, p.Prime → p ∣ H-n → H-n < p^4) := by
  filter_upwards [heavy hc hg,eventually_ge_atTop 32] with H hh hH he
  obtain ⟨η,w,hs,hw⟩ := hh he
  obtain ⟨n,hn,hp,hg'⟩ := hit hH η w hs hw
  obtain ⟨h3,hnH,hlo,hhi,_⟩ := bounds hH hn
  refine ⟨n,mem_Icc.mpr ⟨by omega,hnH.le⟩,⟨hlo,hhi⟩,⟨hp.one_lt,?_⟩,rough_other hH he hn hp hg'⟩
  intro p hpr hd
  rw [(Nat.prime_dvd_prime_iff_eq hpr hp).mp hd]
  simpa using Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 4)

end OaildInterior
