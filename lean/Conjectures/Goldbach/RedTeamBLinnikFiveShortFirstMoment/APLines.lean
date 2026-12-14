import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APDefs

/-! Adapted from the Goldbach-Proofs contributors' BlueLinnikSubpowerTripleVariance.ShiftedForms
(ShiftSumAbel and ShiftSumVariation). The progression twist can depend on both inner variables.
Keeping the residue of g * c * d fixed makes the row coefficients independent of c and d. -/
noncomputable section
open Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open private GBLin.ShiftSum.arg_diff GBLin.ShiftSum.wave_bound from
  Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ShiftedForms

namespace Five.AP

private def rowCoef (X g : ℕ) (γ : ℕ → ℕ → ℂ) (F : ℝ → ℂ) (m k b : ℕ) : ℂ :=
  (γ k b / b) * F (arg X g m k b)

private theorem weighted_lines_ap {a : ℤ} {Q V H U X g : ℕ} {Y C T : ℝ}
    (hg : 1 ≤ g) (hQ : 1 ≤ Q) (hV : 1 ≤ V) (hU : 1 ≤ U)
    (hT : 1 ≤ T) (hH : (H:ℝ)*X ≤ T*Q*V*U*g)
    (hy : 0 ≤ Y) (he : LinesBound a Q V H U (Y*Q*V*U))
    (γ : ℕ → ℕ → ℂ) (hγ : ∀ k b, ‖γ k b‖ ≤ 1)
    (hC : 1 ≤ C) (F : ℝ → ℂ) (hf : ∀ t, ‖F t‖ ≤ C)
    (hl : ∀ s t, ‖F s - F t‖ ≤ C * |s-t|) :
    (∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units c (V/2) V,
       ‖line a H U c d (rowCoef X g γ F (c*d))‖) ≤ 66*C*T*Y*Q*V := by
  have tpos : 0 < T := by linarith
  have cpos : 0 < C := by linarith
  have hc (k b : ℕ) (hb : U/2 < b) : ‖γ k b / b‖ ≤ 2/(U:ℝ) := by
    have hpos : 0 < b := by omega
    rw [norm_div, Complex.norm_natCast]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ 1*(U:ℝ) := by gcongr; exact hγ _ _
      _ ≤ 2*b := by rw [one_mul]; exact_mod_cast (show U ≤ 2*b by omega)
  have hh := he.abel (by positivity) (show 0 < 2/(U:ℝ) * C by positivity)
    (show 0 < 2/(U:ℝ) * (C * (32*T/(Q*V:ℝ))) by positivity) (rowCoef X g γ F)
  refine (hh ?_ ?_).trans ?_
  · intro k _ b hb
    unfold rowCoef
    rw [norm_mul]
    exact mul_le_mul (hc k b hb) (hf _) (norm_nonneg _) (by positivity)
  · intro m hm k hk b hb
    unfold rowCoef
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (hc k b hb) ((hl _ _).trans (mul_le_mul_of_nonneg_left
      (GBLin.ShiftSum.arg_diff hg hQ hV hT hH hm hk hb) cpos.le)) (norm_nonneg _) (by positivity)
  · calc
      _ = 2*C*Y*Q*V + 64*C*T*Y*Q*V := by field_simp; ring
      _ ≤ 2*C*T*Y*Q*V + 64*C*T*Y*Q*V := by
        gcongr ?_ * Y * (Q:ℝ) * (V:ℝ) + _
        exact le_mul_of_one_le_right (by positivity) hT
      _ = 66*C*T*Y*Q*V := by ring


private def tagged (M : ℕ) (s : ℤ) (γ : ℕ → ℂ) (t k b : ℕ) : ℂ :=
  γ b * wave s M t k b

private theorem tagged_bound (M : ℕ) (s : ℤ) {γ : ℕ → ℂ} (hγ : ∀ b, ‖γ b‖ ≤ 1)
    (t k b : ℕ) : ‖tagged M s γ t k b‖ ≤ 1 := by
  rw [tagged, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (GBLin.ShiftSum.wave_bound _ _ _ _ _)).trans (hγ b)

private theorem wave_mod (s : ℤ) (M t k b : ℕ) :
    wave s M (t % M) k b = wave s M t k b := by
  simp [wave, ZMod.natCast_mod]

private theorem units_mul (M c U : ℕ) :
    (Recip.units c (U/2) U).filter (fun b => b.Coprime M) = Recip.units (M*c) (U/2) U := by
  ext b
  simp only [mem_filter, Recip.mem_units, Nat.coprime_mul_iff_right]
  tauto

private theorem row_identity (M : ℕ) (s a : ℤ) (X g H U : ℕ)
    (α β γ : ℕ → ℂ) (F : ℝ → ℂ) (c d : ℕ)
    (hgc : (g*c).Coprime M) (hd : d.Coprime M) :
    (∑ b ∈ Recip.units c (U/2) U, α c * β d * γ b * tone M s a X g H F c d b) =
    (α c * β d * (X:ℂ) / (g*↑(M*c)*d:ℂ)) * line a H U (M*c) d
      (rowCoef X g (tagged M s γ ((g*c*d) % M)) F (M*c*d)) := by
  have hg := (Nat.coprime_mul_iff_left.mp hgc).1
  unfold line
  rw [sum_comm (s := Icc _ _), mul_sum, ← units_mul, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : b.Coprime M
  · have hp : (g*c).Coprime M ∧ (g*(d*b)).Coprime M :=
      ⟨hgc, Nat.coprime_mul_iff_left.mpr ⟨hg, Nat.coprime_mul_iff_left.mpr ⟨hd,hb⟩⟩⟩
    rw [tone, ite_eq_left hp, ite_eq_left hb, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have harg : arg X g (M*c*d) k b = (k:ℝ) * scale X g (M*c) d b := by
      unfold arg scale
      push_cast
      ring
    unfold rowCoef tagged twist
    rw [harg, wave_mod]
    generalize F _ = f
    unfold scale
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · simp [tone, Nat.coprime_mul_iff_left, hb]

private theorem mul_shell {M Q c : ℕ} (hM : 1 ≤ M) (hc : c ∈ Ioc (Q/2) Q) :
    M*c ∈ Ioc (M*Q/2) (M*Q) := by
  obtain ⟨hc₁,hc₂⟩ := mem_Ioc.mp hc
  refine mem_Ioc.mpr ⟨?_,Nat.mul_le_mul_left M hc₂⟩
  have h := Nat.mul_lt_mul_of_pos_left (show Q < 2*c by omega) hM
  rw [← mul_assoc, mul_comm M 2, mul_assoc] at h
  omega

private theorem prefactor {g Q V c d : ℕ} (X : ℕ) (hg : 1 ≤ g)
    (hQ : 1 ≤ Q) (hV : 1 ≤ V) (hc : c ∈ Ioc (Q/2) Q)
    (hd : d ∈ Recip.units c (V/2) V) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖z * w * (X:ℂ) / (g*c*d:ℂ)‖ ≤ 4*X/(Q*V:ℝ) := by
  have cp : 0 < c := (Nat.zero_le _).trans_lt (mem_Ioc.mp hc).1
  have dp : 0 < d := (Nat.zero_le _).trans_lt (Recip.mem_units.mp hd).1.1
  simp only [norm_div, norm_mul, Complex.norm_natCast]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hcd : (Q:ℝ)*V ≤ 4*(c*d:ℝ) := by exact_mod_cast (product_region hc hd).1
  calc
    _ ≤ 1*1*(X:ℝ)*(4*(c*d)) := by gcongr
    _ = 4*X*(1*c*d:ℝ) := by ring
    _ ≤ 4*X*(g*c*d:ℝ) := by gcongr; exact_mod_cast hg

private theorem shell_units (M : ℕ) (s a : ℤ) (Q V U X g H : ℕ)
    (α β γ : ℕ → ℂ) (F : ℝ → ℂ) :
    shell Q V U α β γ (tone M s a X g H F) =
    ∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units (M*c) (V/2) V,
      ∑ b ∈ Recip.units c (U/2) U, α c * β d * γ b * tone M s a X g H F c d b := by
  unfold shell
  refine sum_congr rfl fun c _ => ?_
  rw [← units_mul, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d.Coprime M
  · rw [ite_eq_left hd]
  · simp [tone, Nat.coprime_mul_iff_left, hd]

private theorem sum_reindexed {M Q V : ℕ} {B : ℝ} (hM : 1 ≤ M)
    (A : ℕ → ℕ → ℕ → ℝ) (hA : ∀ t c d, 0 ≤ A t c d)
    (hB : ∀ t, (∑ c ∈ Ioc (M*Q/2) (M*Q), ∑ d ∈ Recip.units c (V/2) V,
      A t c d) ≤ B) :
    (∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units (M*c) (V/2) V,
       ∑ t ∈ range M, A t (M*c) d) ≤ M * B := by
  let I := (Ioc (Q/2) Q).image (fun c => M*c)
  have hsub : I ⊆ Ioc (M*Q/2) (M*Q) := by
    intro y hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    exact mul_shell hM hc
  have hinj : Set.InjOn (fun c => M*c) (Ioc (Q/2) Q : Finset ℕ) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hM h
  calc
    _ = ∑ c ∈ I, ∑ d ∈ Recip.units c (V/2) V, ∑ t ∈ range M, A t c d := by
      unfold I; rw [sum_image hinj]
    _ ≤ ∑ c ∈ Ioc (M*Q/2) (M*Q), ∑ d ∈ Recip.units c (V/2) V,
          ∑ t ∈ range M, A t c d :=
      sum_le_sum_of_subset_of_nonneg hsub fun c _ _ =>
        sum_nonneg fun d _ => sum_nonneg fun t _ => hA t c d
    _ = ∑ t ∈ range M, ∑ c ∈ Ioc (M*Q/2) (M*Q), ∑ d ∈ Recip.units c (V/2) V,
          A t c d := by
      rw [sum_comm (s := range M)]
      refine sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _ ∈ range M, B := sum_le_sum fun t _ => hB t
    _ = _ := by simp

/-- A single residue determines the twist for an entire row. -/
theorem shell_tone_linear (M : ℕ) (s : ℤ) (hM : 1 ≤ M)
    {a : ℤ} {Q V H U X g : ℕ} {Y C T : ℝ}
    (hg : 1 ≤ g) (hQ : 1 ≤ Q) (hV : 1 ≤ V) (hU : 1 ≤ U)
    (hT : 1 ≤ T) (hH : (H:ℝ)*X ≤ T*(M*Q:ℕ)*V*U*g)
    (hy : 0 ≤ Y) (he : LinesBound a (M*Q) V H U (Y*(M*Q:ℕ)*V*U))
    (α β γ : ℕ → ℂ) (hα : ∀ c, ‖α c‖ ≤ 1) (hβ : ∀ d, ‖β d‖ ≤ 1)
    (hγ : ∀ b, ‖γ b‖ ≤ 1)
    (hC : 1 ≤ C) (F : ℝ → ℂ) (hf : ∀ t, ‖F t‖ ≤ C)
    (hl : ∀ s t, ‖F s - F t‖ ≤ C * |s-t|) :
    ‖shell Q V U α β γ (tone M s a X g H F)‖ ≤ (M:ℝ)*(264*C*T*Y*X) := by
  have hMQ : 1 ≤ M*Q := Nat.mul_pos hM hQ
  let A (t c d : ℕ) := ‖line a H U c d (rowCoef X g (tagged M s γ t) F (c*d))‖
  have hA (t c d : ℕ) : 0 ≤ A t c d := norm_nonneg _
  have hB (t : ℕ) :
      (∑ c ∈ Ioc (M*Q/2) (M*Q), ∑ d ∈ Recip.units c (V/2) V, A t c d) ≤
        66*C*T*Y*(M*Q:ℕ)*V :=
    weighted_lines_ap hg hMQ hV hU hT hH hy he (tagged M s γ t)
      (tagged_bound M s hγ t) hC F hf hl
  calc
    _ ≤ 4*X/((M*Q:ℕ)*V:ℝ) * (∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units (M*c) (V/2) V,
          ∑ t ∈ range M, A t (M*c) d) := by
      rw [shell_units, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun c hc => ?_)
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
      by_cases hgc : (g*c).Coprime M
      · have hdm : d.Coprime M :=
          (Nat.coprime_mul_iff_right.mp (Recip.mem_units.mp hd).2).1
        rw [row_identity M s a X g H U α β γ F c d hgc hdm, norm_mul]
        exact mul_le_mul (prefactor X hg hMQ hV (mul_shell hM hc) hd (hα c) (hβ d))
          (single_le_sum (fun t _ => hA t (M*c) d)
            (mem_range.mpr (Nat.mod_lt (g*c*d) hM))) (norm_nonneg _) (by positivity)
      · have hz : ∀ b, tone M s a X g H F c d b = 0 := by
          intro b
          simp [tone, hgc]
        simp only [hz, mul_zero, sum_const_zero, norm_zero]
        exact mul_nonneg (by positivity) (sum_nonneg fun t _ => hA t (M*c) d)
    _ ≤ 4*X/((M*Q:ℕ)*V:ℝ) * ((M:ℝ) * (66*C*T*Y*(M*Q:ℕ)*V)) :=
      mul_le_mul_of_nonneg_left (sum_reindexed hM A hA hB) (by positivity)
    _ = _ := by field_simp; ring

theorem shell_tone_bound (M : ℕ) (s : ℤ) (hM : 1 ≤ M)
    {a : ℤ} {Q V H U X g : ℕ} {Y C T : ℝ}
    (hg : 1 ≤ g) (hQ : 1 ≤ Q) (hV : 1 ≤ V) (hU : 1 ≤ U)
    (hT : 1 ≤ T) (hH : (H:ℝ)*X ≤ T*(M*Q:ℕ)*V*U*g)
    (hy : 0 ≤ Y) (he : LinesBound a (M*Q) V H U (Y*(M*Q:ℕ)*V*U))
    (α β γ : ℕ → ℂ) (hα : ∀ c, ‖α c‖ ≤ 1) (hβ : ∀ d, ‖β d‖ ≤ 1)
    (hγ : ∀ b, ‖γ b‖ ≤ 1)
    (hC : 1 ≤ C) (F : ℝ → ℂ) (hf : ∀ t, ‖F t‖ ≤ C)
    (hl : ∀ s t, ‖F s - F t‖ ≤ C * |s-t|) :
    ‖shell Q V U α β γ (tone M s a X g H F)‖ ≤ (M:ℝ)^2*(264*C*T*Y*X) := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  exact (shell_tone_linear M s hM hg hQ hV hU hT hH hy he α β γ hα hβ hγ hC F hf hl).trans
    (mul_le_mul_of_nonneg_right (by nlinarith only [hm]) (by positivity))

end Five.AP
