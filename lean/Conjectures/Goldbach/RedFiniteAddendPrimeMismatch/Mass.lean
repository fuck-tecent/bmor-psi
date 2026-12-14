import Conjectures.Goldbach.RedFiniteAddendPrimeMismatch.Primes
import Conjectures.Goldbach.GrhProgressionError

namespace RedAdd

open Filter Finset

theorem mass (hgrh : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (q u : ℕ) (pq : 0 < q) (cu : u.Coprime q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
      c*(N:ℝ) ≤ Real.log N *
        ((((Finset.Ioc (N/4) (2*(N/4))).filter (fun p => Nat.Prime p ∧ p % q = u % q)).card:ℝ)) := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.GrhProgressionError hgrh
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr pq
  refine ⟨1 / (16 * q.totient), by positivity, ?_⟩
  have grow := (tendsto_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [BandMass.primes C hC h, eventually_ge_atTop q, eventually_ge_atTop 8,
    grow.eventually (eventually_ge_atTop (16 * (q.totient:ℝ)))] with N hh hq hn hb
  have pos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have small : 16 * (q.totient:ℝ) * (N:ℝ)^(3/4:ℝ) ≤ N := by
    calc
      _ ≤ (N:ℝ)^(1/4:ℝ) * (N:ℝ)^(3/4:ℝ) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by rw [← Real.rpow_add pos]; norm_num
  have floor : (N:ℝ) ≤ 8 * ((N/4:ℕ):ℝ) := by
    exact_mod_cast (show N ≤ 8 * (N/4) by omega)
  let S := (Finset.Ioc (N/4) (2*(N/4))).filter (fun p => Nat.Prime p ∧ p % q = u % q)
  have prog := hh q u pq hq cu
  dsimp only at prog
  rw [filter_filter] at prog
  have low : -((N:ℝ)^(3/4:ℝ)) ≤ (∑ p ∈ S, Real.log p) - ((N/4:ℕ):ℝ) / q.totient :=
    (abs_le.mp prog).1
  have bound : 1 / (16 * (q.totient:ℝ)) * N + (N:ℝ)^(3/4:ℝ) ≤
      ((N/4:ℕ):ℝ) / q.totient := by
    apply (le_div_iff₀ hp).mpr
    have eq : (1 / (16 * (q.totient:ℝ)) * N) * q.totient = (N:ℝ) / 16 := by
      field_simp
    rw [add_mul,eq]
    linarith only [floor,small]
  calc
    _ ≤ ∑ p ∈ S, Real.log p := by linarith only [low,bound]
    _ ≤ ∑ _p ∈ S, Real.log N := by
      apply sum_le_sum
      intro p hps
      have hp' := (mem_filter.mp hps).2.1.pos
      have hu := (mem_Ioc.mp (mem_filter.mp hps).1).2
      exact Real.log_le_log (by exact_mod_cast hp') (by exact_mod_cast (show p ≤ N by omega))
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

end RedAdd

