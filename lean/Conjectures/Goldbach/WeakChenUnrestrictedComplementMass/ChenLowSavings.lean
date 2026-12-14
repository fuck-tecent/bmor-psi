import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenLowGeometry

/-!
Accumulate the GRH box error up to the sub-root cutoff, and account for
the principal character on the full range of moduli. Coefficients need
only have a fixed divisor bound. Both estimates save any fixed log power.
-/
noncomputable section
namespace ChenBox
open Finset Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical
variable {k L : ℕ}

namespace Box
variable (B : Box k L)

def residue (r : ℕ) : ℝ :=
  ∑ p ∈ B.Q₁, ∑ q ∈ B.Q₂, ∑ s ∈ B.Q₃, if (p*q*s) % r = L % r then 1 else 0

def loss (r : ℕ) : ℝ :=
  B.residue r - ((B.pool.card:ℝ) / (r.totient:ℝ) + B.err r)

end Box

def SmallPoint : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∀ L : ℕ, ∀ B : Box k L,
    ∀ r : ℕ, 0 < r → r ≤ 2^k → L.Coprime r →
      |B.err r| ≤ C * radius k ^ (1/2:ℝ) * (Real.log (radius k))^6

def LossPoint : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∀ L : ℕ, ∀ B : Box k L,
    ∀ r : ℕ, 0 < r → r ≤ 2^k → L.Coprime r →
      |B.loss r| ≤ C * radius k ^ (91/100:ℝ) * Real.log (radius k) *
        (r.totient : ℝ)⁻¹

theorem low_saving (h : SmallPoint) (J A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, ∀ B : Box k L, ∀ w : ℕ → ℝ,
      (∀ r, |w r| ≤ (r.divisors.card:ℝ)^J) →
      |weightedError (mods (cutoff k) L) w B.err| ≤ budget k A := by
  obtain ⟨C,hC,hp⟩ := h
  obtain ⟨D,hD,hw⟩ := divisor_envelope J (show (0:ℝ) < 1/1000000 by norm_num)
  filter_upwards [polylog (show (49999/100000:ℝ) + 1/1000000 + 1/2 < 1 by norm_num)
    (mul_pos hD hC) 6 A, eventually_gt_atTop 0] with k hs hk L B w hb
  let S := mods (cutoff k) L
  let H := radius k
  have hH : 0 < H := radius_pos k
  have ht := (cutoff_le_level k).trans (level_le k)
  have hcard : (S.card:ℝ) ≤ H ^ (49999/100000:ℝ) := by
    have h₀ : S ⊆ Ioc 0 (cutoff k) := fun _ hm => mem_Ioc.mpr (mem_mods.mp hm).1.1
    have hc := card_le_card h₀
    rw [Nat.card_Ioc, Nat.sub_zero] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  let T := D * H ^ (1/1000000:ℝ) * (C * H ^ (1/2:ℝ) * (Real.log H)^6)
  have hT : 0 ≤ T := by unfold T; positivity
  have hh (r : ℕ) (hr : r ∈ S) : |w r * B.err r| ≤ T := by
    obtain ⟨⟨⟨hr₀,hr₁⟩,_⟩,hcop⟩ := mem_mods.mp hr
    rw [abs_mul]
    exact mul_le_mul ((hb r).trans (hw k r hr₀ (hr₁.trans ht)))
      (hp k hk L B r hr₀ (hr₁.trans ht) hcop) (abs_nonneg _) (by positivity)
  unfold weightedError
  calc
    _ ≤ ∑ r ∈ S, |w r * B.err r| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ S, T := sum_le_sum hh
    _ = (S.card:ℝ) * T := by rw [sum_const, nsmul_eq_mul]
    _ ≤ H ^ (49999/100000:ℝ) * T := mul_le_mul_of_nonneg_right hcard hT
    _ = D * C * H ^ ((49999/100000:ℝ) + 1/1000000 + 1/2) * Real.log H ^ 6 := by
      rw [Real.rpow_add hH, Real.rpow_add hH]
      unfold T
      ring
    _ ≤ _ := hs

theorem loss_saving (h : LossPoint) (J A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, ∀ B : Box k L, ∀ w : ℕ → ℝ,
      (∀ r, |w r| ≤ (r.divisors.card:ℝ)^J) →
      |weightedError (mods (level k) L) w B.loss| ≤ budget k A := by
  obtain ⟨C,hC,hp⟩ := h
  obtain ⟨D,hD,hw⟩ := divisor_envelope J (show (0:ℝ) < 1/100 by norm_num)
  filter_upwards [polylog (show (91/100:ℝ) + 1/100 < 1 by norm_num)
    (show 0 < 4*C*D by positivity) 3 A, eventually_gt_atTop 0,
    log_radius_top.eventually_ge_atTop 1] with k hs hk hl L B w hb
  let S := mods (level k) L
  let H := radius k
  have hH : 0 < H := radius_pos k
  have hL : 1 ≤ Real.log H := hl
  have hL₀ : 0 < Real.log H := zero_lt_one.trans_le hL
  let T := C * H ^ (91/100:ℝ) * Real.log H
  have hT : 0 ≤ T := by unfold T; positivity
  have hh (r : ℕ) (hr : r ∈ S) :
      |w r * B.loss r| ≤ T * (|w r| * (r.totient : ℝ)⁻¹) := by
    obtain ⟨⟨⟨hr₀,hr₁⟩,_⟩,hcop⟩ := mem_mods.mp hr
    rw [abs_mul,mul_left_comm T]
    exact mul_le_mul_of_nonneg_left
      (hp k hk L B r hr₀ (hr₁.trans (level_le k)) hcop) (abs_nonneg _)
  have hs' : (∑ r ∈ S, |w r| * (r.totient : ℝ)⁻¹) ≤
      D * H ^ (1/100:ℝ) * (2 * Real.log H)^2 := by
    refine (sum_mods_le (by positivity : 0 ≤ D * H ^ (1/100:ℝ)) (level_le k)
      (fun r hr => ?_)).trans ?_
    · have hr' := (mem_mods.mp hr).1.1
      exact (hb r).trans (hw k r hr'.1 (hr'.2.trans (level_le k)))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by change 0 ≤ 1 + Real.log H; linarith) (by change 1 + Real.log H ≤ _; linarith) 2)
        (by positivity)
  unfold weightedError
  calc
    _ ≤ ∑ r ∈ S, |w r * B.loss r| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ S, T * (|w r| * (r.totient : ℝ)⁻¹) := sum_le_sum hh
    _ = T * (∑ r ∈ S, |w r| * (r.totient : ℝ)⁻¹) := (mul_sum ..).symm
    _ ≤ T * (D * H ^ (1/100:ℝ) * (2 * Real.log H)^2) :=
      mul_le_mul_of_nonneg_left hs' hT
    _ = 4*C*D * H ^ ((91/100:ℝ) + 1/100) * Real.log H ^ 3 := by
      rw [Real.rpow_add hH]
      unfold T
      ring
    _ ≤ _ := hs

end ChenBox
end
