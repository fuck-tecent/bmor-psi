import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchedSieve
import Conjectures.Goldbach.KcOmegaNestedSieveBound.Definitions

namespace KcNestedSieve

open Filter Finset GoldbachRoughFifth MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple
open scoped BigOperators Topology Classical

noncomputable section

lemma rho_nonneg (n : ℕ) : 0 ≤ rho n := by
  unfold rho
  refine prod_nonneg fun p hp => ?_
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
  exact div_nonneg (by linarith) (by linarith)

lemma rho_one_le (n : ℕ) : 1 ≤ rho n := by
  unfold rho
  refine one_le_prod₀ fun p hp => ?_
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
  exact (one_le_div (by linarith)).mpr (by linarith)

lemma rho_mul {a d : ℕ} (ha : a ≠ 0) (hd : d ≠ 0) (hc : a.Coprime d) :
    rho (a * d) = rho a * rho d := by
  unfold rho
  rw [Nat.primeFactors_mul ha hd, filter_union]
  refine prod_union ?_
  refine disjoint_left.mpr fun p hp hq => ?_
  have hp' := (mem_filter.mp hp).1
  have hq' := (mem_filter.mp hq).1
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p, Nat.prime_of_mem_primeFactors hp', Nat.dvd_of_mem_primeFactors hp',
      Nat.dvd_of_mem_primeFactors hq'⟩) hc

lemma twinProduct_eq : twinProduct = pan_C2 := by
  let f (p : ℕ) : ℝ := if 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  calc
    twinProduct = ∏' p : ℕ, {p : ℕ | p.Prime}.mulIndicator f p := by
      unfold twinProduct
      apply tprod_congr
      intro p
      by_cases hp : p.Prime <;> simp [Set.mulIndicator, hp, f]
    _ = _ := (tprod_subtype ({p : ℕ | p.Prime} : Set ℕ) f).symm

theorem singular_pos (b : ℤ) : 0 < singular b := by
  have hρ : 0 < rho b.natAbs := lt_of_lt_of_le zero_lt_one (rho_one_le _)
  rw [singular, twinProduct_eq]
  exact mul_pos (mul_pos (by norm_num) pan_C2_pos) hρ

lemma switched_local_product :
    ∃ K : ℝ, 2 ≤ K ∧
      ∀ (b : ℤ) (d z : ℕ) (hd : 0 < d) (I : Finset ℕ) (w : ℕ → ℝ)
        (hw : ∀ n, 0 ≤ w n), HasDimensionOneLocalProductBound (switchedSieve b d z hd I w hw) K := by
  obtain ⟨J, _, hbound⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 J, le_max_left _ _, ?_⟩
  intro b d z hd I w hw z₁ z₂ hz₁ hz₁₂
  let B := (pan_oddProd (b.natAbs * d) z).primeFactors.filter
    (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂)
  have hprime : ∀ q ∈ B, q.Prime ∧ 2 < q := by
    intro q hq
    have hm := (mem_filter.mp hq).1
    rw [pan_oddProd_factors] at hm
    have hmem := pan_mem_oddPrimes hm
    exact ⟨hmem.1, by omega⟩
  change (∏ p ∈ B, (1 - progressionDensity p)⁻¹) ≤ _
  calc
    (∏ p ∈ B, (1 - progressionDensity p)⁻¹) =
        ∏ p ∈ B, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
      exact prod_congr rfl fun p hp => by rw [progressionDensity_prime (hprime p hp).1]
    _ ≤ Real.log z₂ / Real.log z₁ * (1 + J / Real.log z₁) :=
      hbound B hprime z₁ z₂ hz₁ hz₁₂ (fun _ hq => (mem_filter.mp hq).2)
    _ ≤ _ := by
      have hla := Real.log_pos (by linarith : 1 < z₁)
      have hlb : 0 ≤ Real.log z₂ := Real.log_nonneg (by linarith)
      gcongr
      exact le_max_right _ _

lemma switched_v_product (b : ℤ) (d z : ℕ) (hd : 0 < d)
    (I : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    suzukiVProduct (switchedSieve b d z hd I w hw) (z : ℝ) = pan_V (b.natAbs * d) z := by
  unfold suzukiVProduct
  change (∏ p ∈ (pan_oddProd (b.natAbs * d) z).primeFactors.filter
    (fun p : ℕ => (p : ℝ) < (z : ℝ)), (1 - progressionDensity p)) = _
  rw [pan_oddProd_factors,
    filter_eq_self.mpr (fun p hp => by exact_mod_cast (pan_mem_oddPrimes hp).2.2.1)]
  unfold pan_V
  exact prod_congr rfl fun p hp => by rw [progressionDensity_prime (pan_mem_oddPrimes hp).1]

theorem switched_main_bound :
    ∀ᶠ N : ℕ in atTop, ∀ (b : ℤ) (d : ℕ) (hd : 0 < d)
      (hb : b ≠ 0) (hcop : d.Coprime b.natAbs) (I : Finset ℕ)
      (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n),
      let S := switchedSieve b d (pan_z N) hd I w hw
      S.mainSum (upperRosserWeight S.prodPrimes (pan_D N)) ≤
        (41 / 10) * singular b * rho d / Real.log (N : ℝ) := by
  obtain ⟨K, hK, hlocal⟩ := switched_local_product
  let E := Real.exp Real.eulerMascheroniConstant
  have hE : 0 < E := Real.exp_pos _
  obtain ⟨D₀, hD₀⟩ :=
    Taske724d7d203de1af512de02c5_chen_A2_upper_aux.CentralUpperSieve.upper_at_two hK
      (show 0 < E / 100 by positivity)
  let c := 8 * pan_C2 / E
  have hc : 0 < c := div_pos (mul_pos (by norm_num) pan_C2_pos) hE
  have ht : Tendsto (fun N : ℕ => pan_V_full (pan_z N) * Real.log (N : ℝ)) atTop (𝓝 c) := by
    unfold c E
    simpa only [Real.exp_neg, div_eq_mul_inv] using pan_V_full_z_mul_logN_tendsto
  filter_upwards [pan_D_tendsto.eventually_ge_atTop D₀, pan_z_tendsto.eventually_ge_atTop 2,
    ht.eventually (gt_mem_nhds (show c < 101 / 100 * c by linarith)),
    eventually_ge_atTop (2 : ℕ)] with N hD hz hV hN
  intro b d hd hb hcop I w hw S
  have hzD : ∀ p ∈ S.prodPrimes.primeFactors, p < pan_z N := by
    intro p hp
    change p ∈ (pan_oddProd (b.natAbs * d) (pan_z N)).primeFactors at hp
    rw [pan_oddProd_factors] at hp
    exact (pan_mem_oddPrimes hp).2.2.1
  have hdens := hD₀ (pan_D N) hD S (hlocal b d (pan_z N) hd I w hw) hz hzD
  change S.mainSum (upperRosserWeight S.prodPrimes (pan_D N)) ≤
    (E + E / 100) * suzukiVProduct S (pan_z N : ℝ) at hdens
  rw [show suzukiVProduct S (pan_z N : ℝ) = _ from switched_v_product b d (pan_z N) hd I w hw] at hdens
  have hlog : 0 < Real.log (N : ℝ) := by
    exact Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hB : b.natAbs ≠ 0 := by simpa using hb
  have hprod := (pan_V_le_V_full_mul_N (mul_ne_zero hB hd.ne') (pan_z N)).2
  change pan_V (b.natAbs * d) (pan_z N) ≤ pan_V_full (pan_z N) * rho (b.natAbs * d) at hprod
  have hfull := (le_div_iff₀ hlog).mpr hV.le
  have hρ : 0 ≤ rho (b.natAbs * d) := rho_nonneg _
  calc
    _ ≤ (E + E / 100) * pan_V (b.natAbs * d) (pan_z N) := hdens
    _ ≤ (E + E / 100) * (pan_V_full (pan_z N) * rho (b.natAbs * d)) := by gcongr
    _ ≤ (E + E / 100) * (101 / 100 * c / Real.log (N : ℝ) * rho (b.natAbs * d)) := by gcongr
    _ = ((101 / 100 : ℝ) ^ 2 * 4) * (singular b * rho d / Real.log (N : ℝ)) := by
      rw [rho_mul hB hd.ne' hcop.symm, singular, twinProduct_eq]
      unfold c
      field_simp
      <;> ring
    _ ≤ (41 / 10) * (singular b * rho d / Real.log (N : ℝ)) := by
      have hnr : 0 ≤ singular b * rho d / Real.log (N : ℝ) :=
        div_nonneg (mul_nonneg (singular_pos b).le (rho_nonneg d)) hlog.le
      exact mul_le_mul_of_nonneg_right (by norm_num) hnr
    _ = _ := by ring

end
end KcNestedSieve

