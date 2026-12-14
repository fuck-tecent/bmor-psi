import Conjectures.Goldbach.OaildTwinRough.Weights

namespace Conjectures.Goldbach.OaildTwinRough_aux

open Finset Filter Topology
open scoped Classical
noncomputable section

def clean (n : ℕ) : Prop := 1 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → n < p^4

lemma clean_prime {n : ℕ} (hn : n.Prime) : clean n := by
  refine ⟨hn.one_lt, ?_⟩
  intro p hp hd
  rw [(Nat.prime_dvd_prime_iff_eq hp hn).mp hd]
  simpa using Nat.pow_lt_pow_right hn.one_lt (by decide : 1 < 4)

lemma clean_shift {N n : ℕ} (hN : 2 ≤ N) (hi : n ∈ Ioc N (2*N))
    (hn : n.Prime) (hg : (P N).Coprime (n+2)) : clean (n+2) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  refine ⟨by omega, ?_⟩
  intro p hp hd
  have hne : p ≠ 2 := by
    rintro rfl
    obtain ⟨k,hk⟩ := hn.odd_of_ne_two (by omega)
    omega
  have hs : cut N < p := by
    by_contra! he
    have hnd : ¬ p ∣ cut N ^ 5 := by
      intro h
      exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h)))
    have hp' : p ∈ (P N).primeFactors := by
      rw [P,TwinLocal.primorial_factors]
      have h5 := Nat.pow_le_pow_left he 5
      have hle : p ≤ p^5 := le_self_pow₀ hp.one_le (by decide)
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hle.trans h5)),hp,h5,hnd⟩
    exact hp.ne_one ((hg.of_dvd_left (Nat.dvd_of_mem_primeFactors hp')).eq_one_of_dvd hd)
  exact (lt_of_le_of_lt (Nat.add_le_add_right hu _) (cut_lower N)).trans_le
    (Nat.pow_le_pow_left hs.le _)

lemma W_large (hMay : MayInput) :
    ∀ᶠ N : ℕ in atTop, Chebyshev.psi (2*N:ℕ) - Chebyshev.theta (2*N:ℕ) < W N := by
  obtain ⟨k,hk,hden⟩ := density_lower
  obtain ⟨B,hB,hb⟩ := cost_bound hMay
  obtain ⟨X₀,hpp⟩ := eventually_atTop.mp (eventually_bvPrimePower_cost 2 1 (by norm_num))
  filter_upwards [hden, hb, eventually_ge_atTop X₀, eventually_ge_atTop (2:ℕ),
    log_tends.eventually (eventually_gt_atTop ((3*B + 2)/k))] with N hd hc h0 hn hL
  have hX : N ≤ 2*N := by omega
  have hx : (1:ℝ) ≤ (2*N:ℕ) := by exact_mod_cast (by omega : 1 ≤ 2*N)
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hn)
  have hm : (Real.log N)^2 ≤ Real.log (2*N:ℕ)^2 :=
    pow_le_pow_left₀ hl.le (log_nat_monotone hX) 2
  have hp := hpp (2*N) (h0.trans hX) 1 (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow hx (by norm_num))
  rw [Nat.cast_one,one_mul,one_mul,Real.rpow_two] at hp
  have hp' := hp.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hm)
  have h2 := (hc (2*N) hX).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hm)
  have h1 := hc N le_rfl
  refine lt_of_le_of_lt hp' (lt_of_lt_of_le ?_ (lower_W N))
  refine lt_of_lt_of_le ?_ (sub_le_sub (sub_le_sub
    (mul_le_mul_of_nonneg_left hd hn'.le) h2) h1)
  have hl' := (div_lt_iff₀ hk).mp hL
  push_cast
  field_simp
  linarith

lemma hit_eventually (hMay : MayInput) :
    ∀ᶠ N : ℕ in atTop, ∃ n ∈ Ioc N (2*N), clean n ∧ clean (n+2) := by
  filter_upwards [W_large hMay, cut_estimates, eventually_ge_atTop (2:ℕ)] with N hw hc hn
  obtain ⟨n,hi,hp,hg⟩ := prime_hit hc.2.1 hw
  exact ⟨n,hi,clean_prime hp,clean_shift hn hi hp hg⟩

end
end Conjectures.Goldbach.OaildTwinRough_aux
