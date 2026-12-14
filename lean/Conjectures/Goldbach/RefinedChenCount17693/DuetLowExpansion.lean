import Conjectures.Goldbach.RefinedChenCount17693.ChenBoxExpansion
import Conjectures.Goldbach.RefinedChenCount17693.ChenBoxWeight
import Conjectures.Goldbach.RefinedChenCount17693.DuetLowPoint

/-!
Ordered prime pairs have no principal character loss. Each of the two
factors is larger than every sieve prime. Thus the centred kernel has
the full product of the two cardinalities as its main term.
-/
noncomputable section
namespace DuetBox
open Finset Filter WangSieve Goldbach.Dyadic2k.HighModulus Dyadic2k.P3star
open Dyadic2k.RI hiding DirichletGRH
open ChenBox (mods level cutoff tailMods budget radius radius_one odd_mass_mods
  divisor_sum_mods split_error)
open ChenBox.Switch (Tier W z large_prime)
open scoped Classical

variable {k L : ℕ} {w : ArithmeticFunction ℝ}

theorem weight_primes (T : Tier) {η : ℝ} {s : ArithmeticFunction ℝ}
    (hL : 1 ≤ L) (hη : η ≤ z) (hs : Seed η L s) :
    HasPrimeSupport (primeSet z L) (W T η L s) := by
  rw [← band_union hL hη]
  exact prime_support_mul (prime_support_le hs.prime subset_union_left)
    (prime_support_le (large_prime T η L) subset_union_right)

namespace Box
variable (B : Box k L)

theorem product_le {t : ℕ × ℕ} (ht : t ∈ B.pool) : t.1*t.2 ≤ B.X₂*B.X₃ := by
  obtain ⟨h₂,h₃⟩ := mem_product.mp ht
  exact Nat.mul_le_mul (mem_Ioc.mp (mem_filter.mp h₂).1).2
    (mem_Ioc.mp (mem_filter.mp h₃).1).2

def action (w : ArithmeticFunction ℝ) : ℝ :=
  ∑ t ∈ B.pool, divisorSum w (L - t.1*t.2)

theorem hits_le (hp : ∀ m : ℕ, (L:ℝ)^(19/100:ℝ) < (m:ℝ) →
    (if m.Prime then (1:ℝ) else 0) ≤ divisorSum w m) :
    (B.hits.card:ℝ) ≤ B.action w := by
  calc
    _ = ∑ t ∈ B.pool, if (L-t.1*t.2).Prime then (1:ℝ) else 0 := by
      rw [← sum_filter]
      simp [hits]
    _ ≤ _ := sum_le_sum fun t ht =>
      hp _ (B.gap.trans_le (Nat.cast_le.mpr (Nat.sub_le_sub_left (B.product_le ht) L)))

theorem action_residue (hs : Supported (level k) w)
    (hc : ∀ d, w d ≠ 0 → Nat.Coprime L d) :
    B.action w = ∑ r ∈ mods (level k) L, w r * B.residue r := by
  calc
    _ = ∑ t ∈ B.pool, ∑ r ∈ mods (level k) L,
        w r * (if t.1*t.2 % r = L % r then 1 else 0) :=
      sum_congr rfl fun _ ht => divisor_sum_mods hs hc ((B.product_le ht).trans_lt B.inside)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [← mul_sum, pool, sum_product]
      rfl

theorem avoid {q r D X : ℕ} (hw : HasPrimeSupport (primeSet z L) w) (hr : w r ≠ 0)
    (hsize : radius k ^ (333/1000:ℝ) ≤ (D:ℝ)) (hq : q ∈ primeInterval D X)
    (hu : L ≤ 2^k) : q.Coprime r := by
  obtain ⟨h,hp⟩ := mem_filter.mp hq
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hm := hw r hr (Nat.mem_primeFactors.mpr ⟨hp,hd,fun he => hr (by simp [he])⟩)
  have h₁ := (primeSet_mem.mp hm).2.2.2
  have h₂ : (L:ℝ)^z ≤ radius k ^ z :=
    Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hu) (by norm_num [z])
  have h₃ : radius k ^ z ≤ radius k ^ (333/1000:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (radius_one k) (by norm_num [z])
  exact (Nat.cast_lt (α := ℝ) |>.mpr (mem_Ioc.mp h).1).not_ge
    (h₁.trans (h₂.trans (h₃.trans hsize)))

theorem exact_residue (hw : HasPrimeSupport (primeSet z L) w) {r : ℕ} (hr : w r ≠ 0) :
    B.residue r = (B.pool.card:ℝ) / (r.totient:ℝ) + B.err r := by
  have hm (x : ℕ) : Nat.mod x r = x % r := rfl
  have h (q : ℕ) (hq : q ∈ B.Q₂) (s : ℕ) (hs : s ∈ B.Q₃) :
      hbKernel L r (q*s) = (if Nat.mod (q*s) r = Nat.mod L r then 1 else 0) - (r.totient:ℝ)⁻¹ := by
    have hc := Nat.coprime_mul_iff_left.mpr
      ⟨avoid hw hr B.size₂ hq B.upper,avoid hw hr B.size₃ hs B.upper⟩
    simp only [hbKernel, ite_eq_left hc, hm]
  have he : B.err r = ∑ q ∈ B.Q₂, ∑ s ∈ B.Q₃,
      ((if Nat.mod (q*s) r = Nat.mod L r then 1 else 0) - (r.totient:ℝ)⁻¹) :=
    sum_congr rfl fun q hq => sum_congr rfl fun s hs => h q hq s hs
  rw [he,pool,card_product]
  simp only [residue, hm, sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.cast_mul,div_eq_mul_inv]
  ring

theorem expansion (hs : Supported (level k) w)
    (hc : ∀ d, w d ≠ 0 → Nat.Coprime L d) (hw : HasPrimeSupport (primeSet z L) w) :
    B.action w = (B.pool.card:ℝ) * oddTotientMass (level k) w +
      (weightedError (mods (cutoff k) L) w B.err + weightedError (tailMods k L) w B.err) := by
  rw [← split_error, B.action_residue hs hc, odd_mass_mods k hc]
  unfold weightedError
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  by_cases h : w r = 0
  · simp [h]
  rw [B.exact_residue hw h]
  ring

theorem upper_of_weight {σ : ℕ → ℝ} (hcut : budget k 21 + budget k 21 + budget k 21 ≤ budget k 20)
    (hs : Supported (level k) w) (hc : ∀ d, w d ≠ 0 → Nat.Coprime L d)
    (hw : HasPrimeSupport (primeSet z L) w)
    (hp : ∀ m : ℕ, (L:ℝ)^(19/100:ℝ) < (m:ℝ) →
      (if m.Prime then (1:ℝ) else 0) ≤ divisorSum w m)
    (hm : oddTotientMass (level k) w ≤ B.rate * σ L / Real.log L)
    (hl : |weightedError (mods (cutoff k) L) w B.err| ≤ budget k 21)
    (hh : |weightedError (tailMods k L) w B.err| ≤ budget k 21) :
    (B.hits.card:ℝ) ≤ B.rate * σ L * (B.pool.card:ℝ) / Real.log L + budget k 20 := by
  refine (B.hits_le hp).trans ?_
  rw [B.expansion hs hc hw]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg B.pool.card)).trans_eq (by ring)
  · have hn := (abs_nonneg _).trans hl
    exact (add_le_add (abs_le.mp hl).2 (abs_le.mp hh).2).trans
      ((le_add_of_nonneg_right hn).trans hcut)

end Box
end DuetBox
end
