import Conjectures.Goldbach.Anon12Artin.SplitCounts
import Conjectures.Goldbach.Anon12Artin.Reduction

namespace Conjectures.Goldbach.Anon12Artin_aux.Selberg

open Filter

def RayFields (b : ℤ) : Prop := ∀ (q d : ℕ), q.Prime → 2*b.natAbs+3 < q →
  Squarefree d → d.Coprime q → (∀ r ∈ d.primeFactors, 3 < r) → RayRealization b q d

lemma small_error {cost : ℝ} {X q d : ℕ} (hc : 0 < cost) (hcost : 2*cost ≤ Real.log X)
    (hl : 2 ≤ Real.log X) (hle : Real.log X ≤ step X) (hp : q.Prime) (hq : (q : ℝ) ≤ cutoff X)
    (hd : d ≤ level X^32) : (q*d)^8 ≤ X/2 ∧
    cost * Real.sqrt X * (Real.log X + ((q : ℝ)*d)^8) ≤ step X^950 / q := by
  have hs : 1 ≤ step X := by linarith
  have hs0 : 0 < step X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hp.pos
  have hqhi := hq.trans (pow_le_pow_left₀ hl0.le hle 6)
  have hdhi : (d : ℝ) ≤ step X^32 := by
    refine (Nat.cast_le.mpr hd).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hs0.le) _
  have hprod : ((q : ℝ)*d)^8 ≤ step X^304 := by
    rw [show (304 : ℕ) = (6+32)*8 by rfl, pow_mul, pow_add]
    gcongr
  constructor
  · rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    have he : ((q : ℝ)*d)^8 * 2 ≤ X := by
      calc
        _ ≤ step X^304 * step X := mul_le_mul hprod (hl.trans hle) (by norm_num) (by positivity)
        _ = step X^305 := by ring
        _ ≤ step X^1000 := pow_le_pow_right₀ hs (by decide)
        _ = _ := step_pow X
    exact_mod_cast he
  · have hlog : Real.log X ≤ step X^304 := hle.trans (le_self_pow₀ hs (by decide))
    rw [le_div_iff₀ hq0, ← step_sqrt]
    calc
      _ ≤ cost * step X^500 * (step X^304 + step X^304) * step X^6 := by gcongr
      _ = 2 * cost * step X^810 := by ring
      _ ≤ step X * step X^810 := mul_le_mul_of_nonneg_right (hcost.trans hle) (by positivity)
      _ = step X^811 := by ring
      _ ≤ _ := pow_le_pow_right₀ hs (by decide)

theorem small_distribution {b : ℤ} (hray : RayFields b) : Distribution false b := by
  obtain ⟨cost,hcost,hmain⟩ := ray_counts
  obtain ⟨bound,hbound,hpi⟩ := dyadic_main
  refine ⟨bound,hbound,?_⟩
  filter_upwards [step_large,log_eventual (2*cost),eventually_ge_atTop 200,hpi] with X hs hl hx hX
  intro q hq
  obtain ⟨⟨hlo,hhi⟩,hp⟩ := (mem_band (by positivity : 0 ≤ ((2*b.natAbs+3 : ℕ) : ℝ))
    (show 0 ≤ cutoff X by unfold cutoff; positivity)).mp hq
  refine ⟨_,(hX q hp).1,(hX q hp).2,fun d hd hc hr hsize => ?_⟩
  obtain ⟨hpast,herr⟩ := small_error hcost hl hs.1 hs.2.1 hp hhi hsize
  exact (hmain b q d X hx hpast (hray q d hp (Nat.cast_lt.mp hlo) hd hc hr)).trans herr

theorem small_result {b : ℤ} (hray : RayFields b) : SmallSieve b := small_sieve (small_distribution hray)

end Conjectures.Goldbach.Anon12Artin_aux.Selberg
