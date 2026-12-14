import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

namespace Fermat57.Descent

open Finset

variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation E Γ) {x t y c : E}

theorem geom_unit {n : ℕ} (hn : v (n : E) = 1) (ht : v t = 1) (h : v (x - t) < 1) :
    v (∑ i ∈ range n, x ^ i * t ^ (n - 1 - i)) = 1 := by
  have hx : v x = 1 := (v.map_eq_of_sub_lt (ht ▸ h : v (x - t) < v t)).trans ht
  have hdiff (k : ℕ) : v (x^k - t^k) < 1 := by
    rw [← geom_sum₂_mul, v.map_mul]
    have hbound : v (∑ i ∈ range k, x^i * t^(k - 1 - i)) ≤ 1 := by
      apply v.map_sum_le
      intro i _
      simp [v.map_mul, v.map_pow, hx, ht]
    exact (mul_le_of_le_one_left zero_le hbound).trans_lt h
  have hbase : v ((n:E) * t^(n-1)) = 1 := by simp [v.map_mul, v.map_pow, hn, ht]
  refine (v.map_eq_of_sub_lt ?_).trans hbase
  rw [hbase, show (n:E) * t^(n-1) = ∑ _i ∈ range n, t^(n-1) by simp,
    ← Finset.sum_sub_distrib]
  apply v.map_sum_lt one_ne_zero
  intro i hi
  have hi' := mem_range.mp hi
  have hpow : t^(n-1) = t^i * t^(n-1-i) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : i ≤ n-1)]
  rw [hpow, ← sub_mul, v.map_mul, v.map_pow, ht, one_pow, mul_one]
  exact hdiff i

theorem odd_local_parity (g : ℕ) (hn : v (↑(2*g+1 : ℕ) : E) = 1)
    (ht : v t = 1) (hc : v c = 1) (he : y ^ 2 = c * (x ^ (2*g+1) - t ^ (2*g+1))) :
    ∃ b : E, v (x - t) = v b ^ 2 := by
  have hv := congrArg v he
  rw [v.map_pow, v.map_mul, hc, one_mul] at hv
  rcases lt_trichotomy (v (x - t)) 1 with h|h|h
  · refine ⟨y, ?_⟩
    rw [hv, ← geom_sum₂_mul, v.map_mul, geom_unit v hn ht h, one_mul]
  · exact ⟨1, by simp [h]⟩
  · have hx : 1 < v x := by
      by_contra! hw
      exact h.not_ge (v.map_sub_le hw ht.le)
    have hgt : v (t^(2*g+1)) < v (x^(2*g+1)) := by
      rw [v.map_pow, v.map_pow, ht, one_pow]
      exact one_lt_pow₀ hx (by omega)
    rw [v.map_sub_eq_of_lt_left hgt, v.map_pow] at hv
    refine ⟨y / x^g, ?_⟩
    rw [v.map_sub_eq_of_lt_left (ht.trans_lt hx), v.map_div, v.map_pow, div_pow, hv,
      ← pow_mul, Nat.mul_comm g 2, pow_succ, mul_comm, mul_div_cancel_right₀]
    exact pow_ne_zero _ (zero_lt_one.trans hx).ne'

end Fermat57.Descent

namespace Fermat57.Descent
variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation E Γ) {x t y : E}

theorem root_unit (h : v (t^7) = 1) : v t = 1 := by
  rw [v.map_pow] at h
  rcases lt_trichotomy (v t) 1 with h' | h' | h'
  · exact False.elim ((pow_lt_one₀ zero_le h' (by decide : 7 ≠ 0)).ne h)
  · exact h'
  · exact False.elim ((one_lt_pow₀ h' (by decide : 7 ≠ 0)).ne h.symm)

theorem c7_parity (h2 : v (2 : E) = 1) (h5 : v (5 : E) = 1) (h7 : v (7 : E) = 1)
    (ht : 4*t^7+1 = 0) (hp : y^2 = 20*x^7+5) :
    ∃ b : E, v (5*(x-t)) = v b^2 := by
  have h4 : v (4:E) = 1 := by rw [show (4:E) = 2*2 by ring, v.map_mul, h2, one_mul]
  have h20 : v (20:E) = 1 := by rw [show (20:E) = 4*5 by ring, v.map_mul, h4, h5, one_mul]
  have hu : v (t^7) = 1 := by
    have hz := congrArg v (eq_neg_of_add_eq_zero_left ht)
    rwa [v.map_mul, h4, one_mul, v.map_neg, v.map_one] at hz
  rw [v.map_mul, h5, one_mul]
  refine odd_local_parity v (y := y) 3 (by simpa using h7) (root_unit v hu) h20 ?_
  change y^2 = 20 * (x^7 - t^7)
  rw [hp]
  calc
    _ = 20 * (x^7 - t^7) + 5 * (4*t^7+1) := by ring
    _ = _ := by rw [ht, mul_zero, add_zero]

theorem d7_parity (h2 : v (2 : E) = 1) (h5 : v (5 : E) = 1) (h7 : v (7 : E) = 1)
    (ht : 4*t^7+5^9 = 0) (hp : y^2 = 4*x^7+5^9) :
    ∃ b : E, v (x-t) = v b^2 := by
  have h4 : v (4:E) = 1 := by rw [show (4:E) = 2*2 by ring, v.map_mul, h2, one_mul]
  have hu : v (t^7) = 1 := by
    have hz := congrArg v (eq_neg_of_add_eq_zero_left ht)
    rwa [v.map_mul, h4, one_mul, v.map_neg, v.map_pow (5:E) 9, h5, one_pow] at hz
  refine odd_local_parity v (y := y) 3 (by simpa using h7) (root_unit v hu) h4 ?_
  change y^2 = 4 * (x^7 - t^7)
  rw [hp]
  calc
    _ = 4 * (x^7 - t^7) + (4*t^7+5^9) := by ring
    _ = _ := by rw [ht, add_zero]

end Fermat57.Descent

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped WithZero

namespace Fermat57.Descent

variable {E R : Type*} [Field E] [CommRing R] [IsDedekindDomain R] [Algebra R E] [IsFractionRing R E]

theorem parity_mod_two (w : HeightOneSpectrum R) (u : Eˣ)
    (h : ∃ b : E, w.valuation E (u:E) = w.valuation E b ^ 2) :
    w.valuationOfNeZeroMod 2 (u : Eˣ ⧸ (powMonoidHom (α := Eˣ) 2).range) = 1 := by
  obtain ⟨b,hb⟩ := h
  have hn := (w.valuation E).ne_zero_iff.mpr u.ne_zero
  rw [hb] at hn
  obtain ⟨a,ha⟩ := WithZero.ne_zero_iff_exists.mp (show w.valuation E b ≠ 0 from by
    intro hz
    exact hn (by rw [hz, zero_pow (by decide : 2 ≠ 0)]))
  have hsq : w.valuationOfNeZero u = a^2 := by
    apply (WithZero.coe_inj (α := Multiplicative ℤ)).mp
    rw [valuationOfNeZero_eq, WithZero.coe_pow, ha, hb]
  change Int.quotientZMultiplesNatEquivZMod 2
    (QuotientAddGroup.mk (w.valuationOfNeZero u).toAdd) = 0
  rw [hsq, Int.toAdd_pow, AddEquiv.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff,
    Int.mem_zmultiples_iff]
  exact dvd_mul_left _ _

theorem selmer70_of_parity (u : Eˣ)
    (h : ∀ w : HeightOneSpectrum R, w.valuation E 2 = 1 → w.valuation E 5 = 1 →
      w.valuation E 7 = 1 → ∃ b : E, w.valuation E (u:E) = w.valuation E b ^ 2) :
    (u : Eˣ ⧸ (powMonoidHom (α := Eˣ) 2).range) ∈
      selmerGroup (R := R) (K := E) (n := 2) (S := {w | (70:R) ∈ w.asIdeal}) := by
  intro w hw
  change (70:R) ∉ w.asIdeal at hw
  have hu (a : R) (ha : a ∣ 70) : w.valuation E (algebraMap R E a) = 1 :=
    (w.valuation_eq_one_iff_notMem).mpr (fun hh => hw (w.asIdeal.mem_of_dvd ha hh))
  apply parity_mod_two w u
  apply h w
  · simpa only [map_ofNat] using hu 2 ⟨35, by ring⟩
  · simpa only [map_ofNat] using hu 5 ⟨14, by ring⟩
  · simpa only [map_ofNat] using hu 7 ⟨10, by ring⟩

variable (R) {x y t : E}

theorem c7_selmer (u : Eˣ) (hu : (u:E) = 5*(x-t)) (ht : 4*t^7+1 = 0)
    (hp : y^2 = 20*x^7+5) :
    (u : Eˣ ⧸ (powMonoidHom (α := Eˣ) 2).range) ∈
      selmerGroup (R := R) (K := E) (n := 2) (S := {w | (70:R) ∈ w.asIdeal}) := by
  apply selmer70_of_parity
  intro w h2 h5 h7
  rw [hu]
  exact c7_parity _ h2 h5 h7 ht hp

theorem d7_selmer (u : Eˣ) (hu : (u:E) = x-t) (ht : 4*t^7+5^9 = 0)
    (hp : y^2 = 4*x^7+5^9) :
    (u : Eˣ ⧸ (powMonoidHom (α := Eˣ) 2).range) ∈
      selmerGroup (R := R) (K := E) (n := 2) (S := {w | (70:R) ∈ w.asIdeal}) := by
  apply selmer70_of_parity
  intro w h2 h5 h7
  rw [hu]
  exact d7_parity _ h2 h5 h7 ht hp
end Fermat57.Descent
