import Conjectures.Goldbach.BwSphereMeanSquare.Window
import Conjectures.Goldbach.BwSphereMeanSquare.Box

namespace Sphere
open Finset Real GoldbachDensity
noncomputable section
variable {b m : ℕ} {C X H : ℝ}
def obs (H : ℝ) (m : ℕ) (I J : F) :=
  |H⁻¹ * (mass m (matchP m I J) - ((matchP m I J).card:ℝ) * truncatedSingular m (SpBWA.Q H))|

lemma obs_cf {z : ℤ} (hz : 0 ≤ z) (H : ℝ) (I J : F) :
    obs H z.natAbs I J = ‖SpBox.cf (diff H I J) z‖ := by
  conv => rhs; rw [← Int.natAbs_of_nonneg hz,cf_eq,Complex.norm_real,Real.norm_eq_abs]
  rfl
lemma obs_zero {I J : F} (he : I = ∅ ∨ J = ∅) :
    obs H m I J = 0 := by
  rcases he with he|he <;> simp [he,obs,mass,matchP]

def Small (C X H : ℝ) (I : F) := I = ∅ ∨ SpBWA.OK (8*C) X H I

lemma small_clip (v : Scale b C X H) (a d : ℝ) (hw : d-a ≤ 4*C*H) :
    Small C X H (clip C X a d) := by
  have hl : 2 ≤ ⌈max 2 a⌉₊ := by
    exact_mod_cast (le_max_left (2:ℝ) a).trans (Nat.le_ceil (max 2 a))
  by_cases h : ⌈max 2 a⌉₊ ≤ ⌊min (C*X) d⌋₊
  · right
    refine ⟨_,_,rfl,hl,h,?_,?_⟩
    · have hu := (Nat.le_floor_iff' (by omega : ⌊min (C*X) d⌋₊ ≠ 0)).mp le_rfl
      linarith [(le_min_iff.mp hu).1,mul_pos v.cp v.xp]
    · exact clip_size (by have := v.hp;have := v.cp;positivity) (by nlinarith [v.h16,v.c4])
  left
  exact Icc_eq_empty_of_lt (lt_of_not_ge h)

def Fixed (b : ℕ) (C K c X H : ℝ) (n t : ℕ) (m₀ : ℤ) (u : ℕ → ℤ) :=
  ∀ I J : F, Small C X H I → Small C X H J →
    ∑ A ∈ layer n t, obs H (target b m₀ u A).natAbs I J ^ 2 ≤
      ((layer n t).card:ℝ)*(K * exp (-c*(radius n t:ℝ)*om X H))

lemma replace_c (H : ℝ) (I J : F) :
    (fun α => ((H:ℂ)⁻¹) * (SpBWA.P I α * SpBWA.P J α -
          ∑ q ∈ Icc 1 (SpBWA.Q H), (((ArithmeticFunction.moebius q : ℝ) ^ 2 /
            ((Nat.totient q : ℝ) ^ 2)) : ℂ) *
            ∑ a ∈ SpBWA.R q, SpBWA.V I (α - (a:ℝ) / q) * SpBWA.V J (α - (a:ℝ) / q))) =
            diff H I J := by
  unfold diff SpBWA.M SpBWA.c
  simp only [div_pow, Complex.ofReal_div,Complex.ofReal_pow]

set_option maxHeartbeats 1200000 in
lemma fixed (gr : SpBWA.GR) (b : ℕ) (hb : 2 ≤ b) (C : ℝ) (hc : (b:ℝ)^2 ≤ C) :
    ∃ K c X₀ : ℝ, 0 < K ∧ 0 < c ∧ 16 ≤ X₀ ∧
      ∀ X H, Scale b C X H → X₀ ≤ X → ∀ n t : ℕ, ∀ m₀ u,
      H/C ≤ (b:ℝ)^n → (b:ℝ)^n ≤ H → t ≤ n → 4 ≤ radius n t → digits b n u →
      (∀ A ∈ layer n t, Valid C X (target b m₀ u A)) → Fixed b C K c X H n t m₀ u := by
  have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hC : 4 ≤ C := by nlinarith
  obtain ⟨K,c,X₀,hK,hc',hX₀,hh⟩ := SpTarget.Box gr b hb (8*C) (by linarith)
  refine ⟨K,c,X₀,hK,hc',hX₀,?_⟩
  intro X H v hx n t m₀ u hl hu ht hr hd hv I J hi hj
  have hp := v.hp
  have cp := v.cp
  have xp := v.xp
  by_cases he : I = ∅ ∨ J = ∅
  · simp only [obs_zero he,sq,zero_mul,sum_const_zero]
    positivity
  obtain ⟨i,j,hi',hi1,hij,hi2,hI⟩ := hi.resolve_left (fun h => he (.inl h))
  obtain ⟨k,l,hj',hj1,hkl,hj2,hJ⟩ := hj.resolve_left (fun h => he (.inr h))
  subst I J
  rw [Nat.card_Icc,show j+1-i=j-i+1 by omega] at hI
  rw [Nat.card_Icc,show l+1-k=l-k+1 by omega] at hJ
  have h := hh X H n t m₀ u i j k l hx v.hH
    (v.hHX.trans (by nlinarith))
    ((div_le_div_of_nonneg_left hp.le cp (by linarith)).trans hl)
    (hu.trans (by nlinarith)) ht hr hd hi1 hij (Nat.le_floor hi2) hj1 hkl (Nat.le_floor hj2) hI hJ
  change ((n.choose t:ℝ)⁻¹) * ∑ A ∈ layer n t,
    ‖SpBox.cf _ (target b m₀ u A)‖^2 ≤ K*exp (-c * min (t:ℝ) (n-t:ℝ) * om X H) at h
  erw [replace_c H (Icc i j) (Icc k l)] at h
  rw [← Nat.cast_sub ht,← Nat.cast_min,
    inv_mul_le_iff₀ (by exact_mod_cast Nat.choose_pos ht : 0 < (n.choose t:ℝ))] at h
  rw [layer_card]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro A ha
  rw [obs_cf ((hv A ha).pos xp).le]
end
end Sphere
