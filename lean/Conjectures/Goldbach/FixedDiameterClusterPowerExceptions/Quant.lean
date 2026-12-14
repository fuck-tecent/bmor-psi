import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Scales
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Euler
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.FourierPoly
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.CorrArity

/-! Sizes, error budgets and uniform Euler estimates on the interval of interest. -/

namespace FixedCluster
open Finset Filter
noncomputable section

def shortLevel (X : ℕ) := (lev X)^2
def fullLevel (X : ℕ) := shortLevel X * PrimeMid.radius X
def block (X b : ℕ) := starts X (wh X) b

theorem Poly.raise_level {D Z Y : ℕ} {A : Finset ℤ} {C ε : ℝ} {f : ℤ → ℝ}
    (hf : Poly D Z A C ε f) (hC : 0 ≤ C) (h : Z ≤ Y) : Poly D Y A C ε f := by
  obtain ⟨f₀,F,hf₀,hF,hf⟩ := hf
  have hsub : ds D Z ⊆ ds D Y := by
    intro d hd
    obtain ⟨hd',h₁,h₂⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hd').1, (mem_Icc.mp hd').2.trans h⟩,h₁,h₂⟩
  refine ⟨f₀, fun d => if d ∈ ds D Z then F d else fun _ => 0, hf₀, ?_, ?_⟩
  · intro d _
    dsimp only
    split
    · exact hF _ ‹_›
    · exact ⟨Unit, ∅, fun _ => 0, fun _ _ => 0, by simp,
        by rw [sum_empty]; positivity, by simp⟩
  · intro n
    rw [hf n]
    congr 1
    rw [← sum_subset hsub (f := fun d => (if d ∈ ds D Z then F d else fun _ => 0) n)
      (fun d _ hd => by rw [ite_eq_right hd])]
    exact sum_congr rfl (fun d hd => by rw [ite_eq_left hd])

theorem scale_le_radius_real {X : ℕ} (hX : 1 ≤ X) :
    scale X ≤ (X:ℝ)^(1/12:ℝ) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num)

theorem wh_le_radius {X : ℕ} (hX : 1 ≤ X) : wh X ≤ PrimeMid.radius X :=
  Nat.le_floor ((wh_le_scale hX).trans (scale_le_radius_real hX))

theorem short_pos {X : ℕ} (hX : 1 ≤ X) : 1 ≤ shortLevel X :=
  one_le_pow₀ ((wh_pos X).trans_le (Nat.le_floor (wh_le_scale hX)))

theorem short_le_full {X : ℕ} (hX : 1 ≤ X) : shortLevel X ≤ fullLevel X :=
  Nat.le_mul_of_pos_right _ ((wh_pos X).trans_le (wh_le_radius hX))

theorem short_size (X : ℕ) : (shortLevel X : ℝ) ≤ (scale X)^2 := by
  rw [shortLevel, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (lev_le_scale X) _

theorem full_size {X : ℕ} (hX : 1 ≤ X) : (fullLevel X : ℝ) ≤ (scale X)^86 := by
  have hY : (PrimeMid.radius X : ℝ) ≤ (scale X)^84 := by
    rw [scale_pow]
    exact (Nat.floor_le (show 0 ≤ (X:ℝ)^(1/12:ℝ) by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num))
  rw [fullLevel, Nat.cast_mul]
  exact (mul_le_mul (short_size X) hY (by positivity) (sq_nonneg _)).trans_eq
    (pow_add _ 2 84).symm

structure RangeData (X K B : ℕ) (C ε : ℝ) : Prop where
  hx : 100 ≤ X
  hs : 100 ≤ scale X
  hC : 1 ≤ C
  hD : C ≤ cut X
  he : 0 < ε
  hsml : ε ≤ 1
  hbudget : 32 ≤ ε * scale X
  fine : ∀ M V : ℕ, V ≠ 0 → V ≤ X^(20*K^2) →
    corrEuler (cut X) M V (48*C^4) ≤ 1 + ε
  rough : ∀ M : ℕ, M ≤ X →
    corrEuler (cut X) M 0 (48*C^4) ≤ (lg X : ℝ)^B

theorem range_eventually (K : ℕ) {C ε : ℝ} (hC : 1 ≤ C) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ B : ℕ, ∀ᶠ X : ℕ in atTop, RangeData X K B C ε := by
  have hc : 0 ≤ 48*C^4 := by positivity
  obtain ⟨B,-,hB⟩ := corrEuler_le_log_pow hc
  refine ⟨B, ?_⟩
  filter_upwards [eventually_ge_atTop 100,
    scale_tendsto.eventually (eventually_ge_atTop 100),
    (tendsto_natCast_atTop_atTop.comp cut_tendsto).eventually (eventually_ge_atTop C),
    scale_tendsto.eventually (eventually_ge_atTop (32 / ε)),
    corrEuler_le_one_add (20*K^2) hc he, hB] with X hx hs hd hbud hf hr
  exact ⟨hx, hs, hC, hd, he, he', (div_le_iff₀' he).mp hbud, hf,
    fun M hM => hr (cut X) M 0 hM⟩

namespace RangeData
variable {X K B b M V : ℕ} {C ε : ℝ}

theorem hx1 (r : RangeData X K B C ε) : 1 ≤ X := le_trans (by decide) r.hx

theorem hs1 (r : RangeData X K B C ε) : 1 ≤ scale X := le_trans (by norm_num) r.hs

theorem large (r : RangeData X K B C ε) (hb : b < wh X) :
    (scale X)^998 ≤ ((block X b).card : ℝ) := starts_many r.hx1 r.hs hb

theorem boundary (r : RangeData X K B C ε) (hb : b < wh X)
    (hM : (M:ℝ) ≤ (scale X)^200) :
    32 * (M:ℝ)^4 ≤ ε * (block X b).card := by
  have hs := r.hs1
  have he := r.he
  calc
    _ ≤ (ε * scale X) * ((scale X)^200)^4 := by gcongr; exact r.hbudget
    _ = ε * ((scale X)^801) := by
      rw [mul_assoc, ← pow_mul, ← pow_succ']
    _ ≤ ε * (scale X)^998 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hs (by decide)) he.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (r.large hb) he.le

theorem small (r : RangeData X K B C ε) (hb : b < wh X)
    (hM : (M:ℝ) ≤ (scale X)^200) (hv : V ≠ 0) (hv' : V ≤ X^(20*K^2)) :
    ((block X b).card : ℝ) * (16 * ε + 16 * (corrEuler (cut X) M V (48*C^4) - 1)) +
      32 * (M:ℝ)^4 ≤ 33 * ε * (block X b).card := by
  have hf := mul_le_mul_of_nonneg_left (r.fine M V hv hv')
    (Nat.cast_nonneg (α := ℝ) (block X b).card)
  linarith only [hf, r.boundary hb hM]

theorem big (r : RangeData X K B C ε) (hb : b < wh X)
    (hM : (M:ℝ) ≤ (scale X)^200) :
    ((block X b).card : ℝ) * (16 * ε + 16 * (corrEuler (cut X) M 0 (48*C^4) - 1)) +
      32 * (M:ℝ)^4 + (block X b).card ≤ 40 * (lg X : ℝ)^B * (block X b).card := by
  have ht : M ≤ X := by
    have hz := hM.trans ((pow_le_pow_right₀ r.hs1 (by decide : (200:ℕ) ≤ 1000)).trans_eq
      (scale_pow_full X))
    exact_mod_cast hz
  have h0 := Nat.cast_nonneg (α := ℝ) (block X b).card
  have hl : 1 ≤ (lg X:ℝ)^B := one_le_pow₀ (by
    exact_mod_cast (show 1 ≤ lg X from Nat.le_add_right _ _))
  have hf := mul_le_mul_of_nonneg_left (r.rough M ht) h0
  linarith only [hf, r.boundary hb hM, h0, mul_le_mul_of_nonneg_right hl h0,
    mul_le_mul_of_nonneg_right r.hsml h0]

end RangeData

end
end FixedCluster
