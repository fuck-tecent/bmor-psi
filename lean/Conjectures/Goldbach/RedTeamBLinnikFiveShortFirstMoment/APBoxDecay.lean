import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APDefs

/-! Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms
(ShiftSumDecay), retaining the fixed progression in both frequencies. -/

noncomputable section
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap FourierTransform
namespace Five.AP

private theorem power_control (m : ℕ) (hm : (0.000001 : ℝ) * m = 3)
    {X z k : ℝ} (hX : 0 < X) (hz : 0 < z) (hk : 0 < k)
    (hmin : 1 ≤ 8 * X * z) (hmax : X^(0.000001:ℝ) ≤ k * z) :
    X * k^2 ≤ 64 * (k*z)^(m+2) := by
  have hm' : X^3 ≤ (k*z)^m := by
    have hp := pow_le_pow_left₀ (by positivity) hmax m
    rw [← Real.rpow_mul_natCast hX.le, hm,
      show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hp
    exact hp
  have hl : 1 ≤ (8*X*z)^2 := one_le_pow₀ hmin
  calc
    _ ≤ X * k^2 * (8*X*z)^2 := le_mul_of_one_le_right (by positivity) hl
    _ = 64 * (X^3 * (k*z)^2) := by ring
    _ ≤ _ := by
      rw [pow_add]
      gcongr

private theorem amp_tail (w : 𝓢(ℝ, ℂ)) (u : ℝ) (m : ℕ)
    {X z k t : ℝ} (hX : 0 < X) (hk : 0 < k)
    (hpow : X * k^2 ≤ 64 * (k*z)^(m+2)) (ht : ‖t‖ = k*z) :
    ‖amp w u t‖ ≤ 64 * SchwartzMap.seminorm ℝ (m+2) 0 (𝓕 w) / (X * k^2) := by
  rw [amp, norm_mul, Geom.norm_expo, mul_one, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖(𝓕 w) t‖ * (64 * (k*z)^(m+2)) :=
      mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = 64 * (‖t‖^(m+2) * ‖(𝓕 w) t‖) := by rw [ht]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (SchwartzMap.norm_pow_mul_le_seminorm ℝ _ _ _) (by norm_num)

private theorem wave_bound (a : ℤ) (c d k b : ℕ) : ‖wave a c d k b‖ ≤ 1 := by
  unfold wave
  split <;> simp

private theorem point_tail (M s g : ℕ) (w : 𝓢(ℝ, ℂ)) (u : ℝ) (m : ℕ)
    (hm : (0.000001 : ℝ) * m = 3) {X z : ℝ} (a : ℤ) (c d b k : ℕ)
    (hX : 0 < X) (hz : 0 < z) (hk : 0 < k)
    (hmin : 1 ≤ 8 * X * z) (hmax : X^(0.000001:ℝ) ≤ k*z) :
    ‖(z:ℂ) * both M s g w u z a c d b k‖ ≤
      (128 * SchwartzMap.seminorm ℝ (m+2) 0 (𝓕 w) * z / X) * (1 / (k:ℝ)^2) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hpow := power_control m hm hX hz hk' hmin hmax
  have ht : ‖(k:ℝ) * z‖ = (k:ℝ) * z := by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hp := amp_tail w u m hX hk' hpow ht
  have hn := amp_tail w u m hX hk' hpow ((norm_neg _).trans ht)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz, both]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hz.le).trans ?_
  simp only [norm_mul, twist]
  have hp' := (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (wave_bound s M (g*c*d) k b)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (wave_bound a (M*c) d k b)).trans hp)
  have hn' := (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (wave_bound (-(s:ℤ)) M (g*c*d) k b)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (wave_bound (-a) (M*c) d k b)).trans hn)
  refine (mul_le_mul_of_nonneg_left (add_le_add hp' hn') hz.le).trans_eq ?_
  field_simp
  ring

private theorem tail_general (w : 𝓢(ℝ, ℂ)) (m : ℕ)
    (hm : (0.000001 : ℝ) * m = 3) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X H : ℕ} {z u : ℝ} {a : ℤ} {M s g c d b : ℕ} {v : ℂ},
      1 ≤ X → 0 < z → 1 ≤ 8*(X:ℝ)*z →
      (X:ℝ)^(0.000001:ℝ) < ((H:ℝ)+1)*z →
      HasSum (fun k : ℕ => if k = 0 then (0:ℂ) else
        (z:ℂ) * both M s g w u z a c d b k) v →
      ‖v - (z:ℂ) * (∑ k ∈ Icc 1 H, both M s g w u z a c d b k)‖ ≤ C*z/X := by
  let A := SchwartzMap.seminorm ℝ (m+2) 0 (𝓕 w)
  let B := ∑' k : ℕ, 1 / (k:ℝ)^2
  have ha : 0 ≤ A :=
    (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)).trans
      (SchwartzMap.norm_pow_mul_le_seminorm ℝ (𝓕 w) (m+2) 0)
  have hB : HasSum (fun k : ℕ => 1 / (k:ℝ)^2) B :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).hasSum
  refine ⟨max 1 (128 * A * B), le_max_left _ _, ?_⟩
  intro X H z u a M s g c d b v hX hz hmin hmax hs
  have hX' : (0:ℝ) < X := by exact_mod_cast (show 0 < X from hX)
  let f (k : ℕ) := if k ∈ Icc 1 H then (z:ℂ) * both M s g w u z a c d b k else 0
  have hs' : HasSum f ((z:ℂ) * (∑ k ∈ Icc 1 H, both M s g w u z a c d b k)) := by
    rw [mul_sum, ← sum_congr (s₁ := Icc 1 H) (f := f) rfl
      (fun k hk => show f k = (z:ℂ) * both M s g w u z a c d b k from ite_eq_left hk)]
    exact hasSum_sum_of_ne_finset_zero fun _ h => ite_eq_right h
  refine le_trans ((hs.sub hs').norm_le_of_bounded
    (hB.mul_left (128 * A * z / X)) ?_) ?_
  swap
  · calc
      _ = 128 * A * B * z / X := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  intro k
  by_cases hk : k = 0
  · subst k
    simp [f]
  by_cases hle : k ≤ H
  · have hm' : k ∈ Icc 1 H := mem_Icc.mpr ⟨by omega, hle⟩
    rw [ite_eq_right hk, show f k = _ from ite_eq_left hm', sub_self, norm_zero]
    positivity
  have hn : k ∉ Icc 1 H := fun h => hle (mem_Icc.mp h).2
  rw [ite_eq_right hk, show f k = 0 from ite_eq_right hn, sub_zero]
  refine point_tail M s g w u m hm a c d b k hX' hz (Nat.pos_of_ne_zero hk) hmin ?_
  exact hmax.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast
    (show H + 1 ≤ k by omega)) hz.le)

theorem tail_bound (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X H : ℕ} {z u : ℝ} {a : ℤ} {M s g c d b : ℕ} {v : ℂ},
      1 ≤ X → 0 < z → 1 ≤ 8*(X:ℝ)*z →
      (X:ℝ)^(0.000001:ℝ) < ((H:ℝ)+1)*z →
      HasSum (fun k : ℕ => if k = 0 then (0:ℂ) else
        (z:ℂ) * both M s g w u z a c d b k) v →
      ‖v - (z:ℂ) * (∑ k ∈ Icc 1 H, both M s g w u z a c d b k)‖ ≤ C*z/X :=
  tail_general w 3000000 (by norm_num)

end Five.AP
