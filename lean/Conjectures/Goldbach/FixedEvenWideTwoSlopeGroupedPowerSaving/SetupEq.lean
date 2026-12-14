import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.SetupDefs
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.TauBound

/-! Split the coprimality condition and write the first modulus as a multiple
of the first prime direction. -/

open Finset
namespace Slope

private theorem gcd_pair (q s : ℕ) (B : ℤ) :
    Int.gcd ((q*s : ℕ) : ℤ) B = 1 ↔ Int.gcd (q : ℤ) B = 1 ∧ Int.gcd (s : ℤ) B = 1 := by
  simp only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast,
    ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_mul_iff_left]

private theorem split_gcd_sum (Q T : Finset ℕ) (N : ℕ) (B : ℤ) (f : ℕ → ℕ → ℂ) :
    (∑ q ∈ Q, ∑ s ∈ T with s.Prime ∧ Nat.Coprime s N ∧ Int.gcd ((q*s:ℕ):ℤ) B = 1,
      f q s) =
    ∑ q ∈ Q.filter (fun q : ℕ => Int.gcd (q:ℤ) B = 1),
      ∑ s ∈ T with s.Prime ∧ Nat.Coprime s N ∧ Int.gcd (s:ℤ) B = 1, f q s := by
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : Int.gcd (q:ℤ) B = 1
  · simp only [gcd_pair, h, true_and, ite_true]
  · simp only [gcd_pair, h, false_and, and_false, filter_false, sum_empty, ite_false]

private theorem reindex_modulus {X B Q : ℝ} {a k : ℕ}
    (hx : 0 < X) (ha₀ : a ∈ dy (X^k)) (hQ : Q = X^k*B)
    (c : ℤ) (f : ℕ → ℂ) :
    (∑ q ∈ ((dy Q).filter (fun q => a ∣ q)).filter (fun q : ℕ => Int.gcd (q:ℤ) c = 1),
      f q) =
    ∑ u ∈ (Icc 1 ⌊2*B⌋₊).filter (fun u =>
      a*u ∈ dy Q ∧ Int.gcd ((a*u:ℕ):ℤ) c = 1), f (a*u) := by
  have hA := pow_pos hx k
  have ha := dy_lower ha₀
  have ha' : 0 < a := by exact_mod_cast hA.trans ha
  symm
  refine sum_bij (fun u _ => a*u) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    obtain ⟨hm,hc⟩ := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm,dvd_mul_right a u⟩,hc⟩
  · intro u _ v _ he
    exact Nat.eq_of_mul_eq_mul_left ha' he
  · intro q hq
    obtain ⟨hm,hc⟩ := mem_filter.mp hq
    obtain ⟨hdy, u, rfl⟩ := mem_filter.mp hm
    refine ⟨u,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (dy_pos hdy),?_⟩,
      hdy,hc⟩,rfl⟩
    apply Nat.le_floor
    apply le_of_mul_le_mul_left _ hA
    calc
      X^k * u ≤ (a:ℝ) * u := mul_le_mul_of_nonneg_right ha.le (Nat.cast_nonneg _)
      _ = ((a*u:ℕ):ℝ) := (Nat.cast_mul a u).symm
      _ ≤ 2*Q := dy_upper hdy
      _ = X^k * (2*B) := by rw [hQ]; ring

theorem total_eq {X M : ℝ} (hX : 1000000 ≤ X) {N a : ℕ} (ha : a ∈ dir X N)
    (b : ℕ) (Y : Finset ℕ) (g L α β : ℕ → ℂ) :
    original X M N a b Y g L α β = (setup X M N a b Y g L α β).total := by
  have hx : 0 < X := by linarith
  have hQ : X^19923 = X^9000*X^10923 := (pow_add X 9000 10923)
  unfold original
  dsimp only
  rw [split_gcd_sum, reindex_modulus (k := 9000) hx (mem_filter.mp ha).1 hQ]
  rfl

end Slope
