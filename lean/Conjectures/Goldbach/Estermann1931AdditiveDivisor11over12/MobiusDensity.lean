import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

open Finset
open scoped ArithmeticFunction

namespace Estermann
noncomputable section

def densityPairs (T : ℕ) := (Icc 1 T).product (Icc 1 T)
def localDensity (f T : ℕ) : ℝ :=
  ∑ p ∈ densityPairs T, if p.1.gcd p.2 ∣ f then 1 / (p.1.lcm p.2 : ℝ) else 0
def reciprocalSum (T : ℕ) : ℝ := ∑ a ∈ Icc 1 T, 1/(a : ℝ)

private theorem pair_mem_scale {T g a b : ℕ} (hg : 0 < g) :
    (g*a, g*b) ∈ densityPairs T ↔ (a,b) ∈ densityPairs (T/g) := by
  simp only [densityPairs, Finset.product_eq_sprod, mem_product, mem_Icc, Nat.le_div_iff_mul_le hg]
  rw [Nat.mul_comm a g, Nat.mul_comm b g]
  have ha : 1 ≤ g*a ↔ 1 ≤ a := by
    change 0 < g*a ↔ 0 < a
    simp [hg]
  have hb : 1 ≤ g*b ↔ 1 ≤ b := by
    change 0 < g*b ↔ 0 < b
    simp [hg]
  tauto

private theorem scaled_common (T r : ℕ) (hr : 0 < r) (F : ℕ × ℕ → ℝ) :
    ∑ p ∈ (densityPairs T).filter (fun p => r ∣ p.1 ∧ r ∣ p.2), F p =
      ∑ p ∈ densityPairs (T/r), F (r*p.1,r*p.2) := by
  symm
  apply sum_bij (fun p _ => (r*p.1,r*p.2))
  · intro p hp
    exact mem_filter.mpr ⟨(pair_mem_scale hr).2 hp, dvd_mul_right .., dvd_mul_right ..⟩
  · intro a _ b _ h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hr (congrArg Prod.fst h))
      (Nat.eq_of_mul_eq_mul_left hr (congrArg Prod.snd h))
  · rintro ⟨a,b⟩ h
    obtain ⟨hp,⟨u,hu⟩,⟨v,hv⟩⟩ := mem_filter.mp h
    change a = r*u at hu
    change b = r*v at hv
    subst a
    subst b
    exact ⟨(u,v),(pair_mem_scale hr).1 hp,rfl⟩
  · intros; rfl

private theorem scaled_gcd (T g : ℕ) (hg : 0 < g) (F : ℕ × ℕ → ℝ) :
    ∑ p ∈ (densityPairs T).filter (fun p => p.1.gcd p.2 = g), F p =
      ∑ p ∈ (densityPairs (T/g)).filter (fun p => p.1.Coprime p.2), F (g*p.1,g*p.2) := by
  symm
  apply sum_bij (fun p _ => (g*p.1,g*p.2))
  · intro p h
    obtain ⟨hp,hc⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(pair_mem_scale hg).2 hp, by simp [Nat.gcd_mul_left,hc.gcd_eq_one]⟩
  · intro a _ b _ h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hg (congrArg Prod.fst h))
      (Nat.eq_of_mul_eq_mul_left hg (congrArg Prod.snd h))
  · rintro ⟨a,b⟩ h
    obtain ⟨hp,he⟩ := mem_filter.mp h
    change a.gcd b = g at he
    obtain ⟨u,hu⟩ := he ▸ Nat.gcd_dvd_left a b
    obtain ⟨v,hv⟩ := he ▸ Nat.gcd_dvd_right a b
    subst a
    subst b
    rw [Nat.gcd_mul_left] at he
    exact ⟨(u,v),mem_filter.mpr ⟨(pair_mem_scale hg).1 hp,
      Nat.eq_of_mul_eq_mul_left hg (he.trans (Nat.mul_one g).symm)⟩, rfl⟩
  · intros; rfl

theorem density_gcd_layers {f : ℕ} (hf : 0 < f) (T : ℕ) :
    localDensity f T = ∑ g ∈ f.divisors, (1/(g:ℝ)) *
      ∑ p ∈ (densityPairs (T/g)).filter (fun p => p.1.Coprime p.2),
        1 / ((p.1:ℝ)*p.2) := by
  unfold localDensity
  calc
    _ = ∑ p ∈ densityPairs T, ∑ g ∈ f.divisors,
        if p.1.gcd p.2 = g then 1/(p.1.lcm p.2 : ℝ) else 0 := by
      apply sum_congr rfl
      intro p _
      simp [eq_comm, Nat.mem_divisors, hf.ne']
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro g hg
      rw [← sum_filter, scaled_gcd T g (Nat.pos_of_mem_divisors hg), mul_sum]
      apply sum_congr rfl
      intro p hp
      have hc := (mem_filter.mp hp).2
      rw [Nat.lcm_mul_left, hc.lcm_eq_mul]
      push_cast
      ring

private theorem sum_moebius (k : ℕ) :
    ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) = if k = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℤ => F k) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  split_ifs with hk
  · simp [hk]
  · simp [hk] at h
    exact_mod_cast h

private theorem common_divisors {a b T : ℕ} (hp : (a,b) ∈ densityPairs T) :
    (Icc 1 T).filter (fun r => r ∣ a ∧ r ∣ b) = (a.gcd b).divisors := by
  obtain ⟨ha,_⟩ := mem_product.mp hp
  obtain ⟨ha0,haT⟩ := mem_Icc.mp ha
  have hk : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha0
  ext r
  simp only [mem_filter,mem_Icc,Nat.mem_divisors,Nat.dvd_gcd_iff]
  refine ⟨fun h => ⟨h.2,hk.ne'⟩,fun ⟨h,_⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h.1 ha0,
    (Nat.le_of_dvd ha0 h.1).trans haT⟩,h⟩⟩

theorem coprime_density_moebius (T : ℕ) :
    (∑ p ∈ (densityPairs T).filter (fun p => p.1.Coprime p.2),
      1 / ((p.1:ℝ)*p.2)) =
      ∑ r ∈ Icc 1 T, (ArithmeticFunction.moebius r:ℝ)/(r:ℝ)^2 * (reciprocalSum (T/r))^2 := by
  rw [sum_filter]
  calc
    _ = ∑ p ∈ densityPairs T, ∑ r ∈ Icc 1 T,
        if r ∣ p.1 ∧ r ∣ p.2 then (ArithmeticFunction.moebius r:ℝ)/((p.1:ℝ)*p.2) else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [← sum_filter, common_divisors hp, ← sum_div, sum_moebius]
      by_cases hc : p.1.Coprime p.2
      · simp [hc]
      · simp [hc]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r hr
      rw [← sum_filter,scaled_common T r (mem_Icc.mp hr).1]
      simp only [densityPairs, Finset.product_eq_sprod, sum_product,reciprocalSum,pow_two,sum_mul,mul_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      push_cast
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

theorem localDensity_moebius {f : ℕ} (hf : 0 < f) (T : ℕ) :
    localDensity f T = ∑ g ∈ f.divisors, 1/(g:ℝ) *
      ∑ r ∈ Icc 1 (T/g), (ArithmeticFunction.moebius r:ℝ)/(r:ℝ)^2 * (reciprocalSum (T/g/r))^2 := by
  simp_rw [density_gcd_layers hf T, coprime_density_moebius]

end
end Estermann
