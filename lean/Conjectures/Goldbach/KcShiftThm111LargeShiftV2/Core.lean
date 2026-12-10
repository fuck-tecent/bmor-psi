import Mathlib
import Conjectures.Goldbach.KcShiftThm111LargeShiftV2.Params

namespace KcT111

open Filter Asymptotics

theorem pc_err {C₁ K₀ Scl x P Q LL S : ℝ} (hC₁ : 0 ≤ C₁) (hK₀ : 0 ≤ K₀) (hx : 0 ≤ x)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hLL : 0 ≤ LL) (hScl : Scl ≤ K₀ * LL) (hQ1 : LL ^ 2 * Q ≤ 1)
    (hs : S ≤ C₁ * (Scl * x * (P * Q) * LL + x * P)) : S ≤ C₁ * (K₀ + 1) * x * P := by
  have hxP : 0 ≤ x * P := mul_nonneg hx hP
  have hin : Scl * x * (P * Q) * LL ≤ K₀ * x * P := by
    calc Scl * x * (P * Q) * LL = Scl * (x * (P * Q) * LL) := by ring
      _ ≤ (K₀ * LL) * (x * (P * Q) * LL) :=
          mul_le_mul_of_nonneg_right hScl (mul_nonneg (mul_nonneg hx (mul_nonneg hP hQ)) hLL)
      _ = K₀ * (x * P) * (LL ^ 2 * Q) := by ring
      _ ≤ K₀ * (x * P) * 1 := mul_le_mul_of_nonneg_left hQ1 (mul_nonneg hK₀ hxP)
      _ = K₀ * x * P := by ring
  calc S ≤ C₁ * (Scl * x * (P * Q) * LL + x * P) := hs
    _ ≤ C₁ * (K₀ * x * P + x * P) := by
        apply mul_le_mul_of_nonneg_left _ hC₁
        linarith
    _ = C₁ * (K₀ + 1) * x * P := by ring

theorem pc_core_event {c : ℝ} (hc : 0 < c) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → 1 ≤ Real.log (Real.log x) ∧
      Real.log (Real.log x) ^ 2 * Real.log x ^ (-c) ≤ 1 := by
  have h1 : Tendsto (fun x => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have h2 : (fun y => Real.log y ^ (2 : ℝ)) =o[atTop] (fun y => y ^ c) :=
    isLittleO_log_rpow_rpow_atTop 2 hc
  have h3 := h2.def one_pos
  have h4 := Real.tendsto_log_atTop.eventually h3
  have h5 := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have h6 := h1.eventually_ge_atTop 1
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (h4.and (h5.and h6))
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨ha, hb, hd⟩ := hX x hx
  refine ⟨hd, ?_⟩
  have hL0 : 0 < Real.log x := by linarith
  have hr : 0 < Real.log x ^ c := Real.rpow_pos_of_pos hL0 c
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr, one_mul] at ha
  have hb2 : Real.log (Real.log x) ^ 2 ≤ Real.log x ^ c := by
    rw [← Real.rpow_two]; exact le_trans (le_abs_self _) ha
  rw [Real.rpow_neg hL0.le]
  calc Real.log (Real.log x) ^ 2 * (Real.log x ^ c)⁻¹
      ≤ Real.log x ^ c * (Real.log x ^ c)⁻¹ :=
        mul_le_mul_of_nonneg_right hb2 (inv_nonneg.mpr hr.le)
    _ = 1 := mul_inv_cancel₀ hr.ne'

theorem core (h1 : KcShiftReg.Cor132SharpStmt) (h2 : KcShiftReg.MassRStmt)
    {D γ θ : ℝ} {k : ℕ} (hD : 0 ≤ D) (hγ : 0 < γ) (hθ0 : 0 < θ) (hθh : θ < 1 / 2)
    (hk : 6 + 4 * (D + γ) < (k : ℝ)) :
    ∃ B₅ : ℝ, 36 ≤ B₅ ∧ ∃ ζ : ℝ, 99 / 100 ≤ ζ ∧ ζ < 1 ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
      ∀ B : ℝ, B₅ ≤ B → ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
        ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ →
          ¬ KcShiftReg.badShift x ζ A₀ N.natAbs →
          (∀ u v : ℕ → ℝ,
            (∀ a ∈ KcShiftReg.Aset71R N k (lam B x), 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
            ∑ a ∈ KcShiftReg.Aset71R N k (lam B x),
              |Rw x N a (u a) (v a) - KcShiftP71.Sa N a * (v a - u a) / (a : ℝ)| ≤
              C * x * (Real.log x) ^ (-D - γ)) ∧
          |∑ a ∈ KcShiftReg.Aset71R N k (lam B x), KcShiftP71.Sa N a / (a : ℝ) -
              (Real.log 2) ^ k * KcShiftP71.Ser N| ≤
            C * (Real.log 2) ^ k * KcShiftP71.Ser N / Real.log (Real.log x) := by
  obtain ⟨θ₂, ζ, ι, ϱ, C, E, t, c, hP, hζ, hc, hCE⟩ := params hD hγ hθ0 hθh hk
  have hfacts := KcShiftReg.paramHypR_facts hP
  have h36 : 36 ≤ KcShiftReg.B0R θ ι C E t k := hfacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hA1 : 1 < KcShiftReg.A0R t := hfacts.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, hθ₂0, hθ₂h, _, hζ1, _, _, _, _, _, _, _, hk1, _, _, _⟩ := id hP
  refine ⟨KcShiftReg.B0R θ ι C E t k, h36, ζ, hζ, hζ1, KcShiftReg.A0R t, by linarith, ?_⟩
  intro B hB
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨C₁, hC₁, x₁, hx₁, H1⟩ := h1 θ θ₂ ζ ι ϱ C E t k hP (D + γ) (by linarith)
  obtain ⟨C₂, hC₂, x₂, hx₂, H2⟩ :=
    h2 θ θ₂ (KcShiftReg.B0R θ ι C E t k) k hθ0 hθh hθ₂0 hθ₂h h36 hk1
  obtain ⟨x₃, hx₃, H3⟩ := fam (B₀ := KcShiftReg.B0R θ ι C E t k) (B := B) hk1
    (by linarith) hB hθ₂0
  obtain ⟨x₄, H4⟩ := pc_core_event hc
  obtain ⟨S7, hS7⟩ : ∃ S7 : ℝ, S7 = ∑ i ∈ Finset.Icc 1 k, (7 : ℝ) ^ (i - 1) := ⟨_, rfl⟩
  have hS70 : 0 ≤ S7 := by
    rw [hS7]; exact Finset.sum_nonneg fun i _ => by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = B * S7 / Real.log 2 + 3 := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by
    rw [hK₀]; have : 0 ≤ B * S7 / Real.log 2 := by positivity
    linarith
  have hCa : 0 ≤ C₁ * (K₀ + 1) := mul_nonneg hC₁.le (by linarith)
  refine ⟨C₁ * (K₀ + 1) + C₂, by linarith, max (max x₁ x₂) (max x₃ x₄),
    le_trans hx₁ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx N hN hNe hNx hreg
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : x₄ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hfam := H3 x hx3
  obtain ⟨hLL1, hQ1⟩ := H4 x hx4
  have hx0 : 0 ≤ x := by linarith
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hLL0 : 0 ≤ Real.log (Real.log x) := by linarith
  refine ⟨fun u v huv => ?_, ?_⟩
  · have hc1 : ∑ a ∈ KcShiftReg.Aset71R N k (lam B x),
        |Rw x N a (u a) (v a) - KcShiftP71.Sa N a * (v a - u a) / (a : ℝ)| ≤
        C₁ * (KcShiftP71.Scl71 k (lam B x) * x * Real.log x ^ (5 / 2 - C - E / 2) *
          Real.log (Real.log x) + x * Real.log x ^ (-(D + γ))) :=
      H1 x hx1 N hN hNe hNx hreg (lam B x) hfam u v huv
    rw [hCE, sub_eq_add_neg, Real.rpow_add hL0] at hc1
    have hScl : KcShiftP71.Scl71 k (lam B x) ≤ K₀ * Real.log (Real.log x) := by
      have hsum : ∑ i ∈ Finset.Icc 1 k, lam B x i = S7 * B * Real.log (Real.log x) := by
        simp only [lam]
        rw [hS7, Finset.sum_mul, Finset.sum_mul]
      unfold KcShiftP71.Scl71
      rw [hsum, hK₀]
      have h3 : (3 : ℝ) ≤ 3 * Real.log (Real.log x) := by linarith
      calc S7 * B * Real.log (Real.log x) / Real.log 2 + 3
          = B * S7 / Real.log 2 * Real.log (Real.log x) + 3 := by ring
        _ ≤ B * S7 / Real.log 2 * Real.log (Real.log x) + 3 * Real.log (Real.log x) := by
            linarith
        _ = (B * S7 / Real.log 2 + 3) * Real.log (Real.log x) := by ring
    have hfin := pc_err hC₁.le hK₀0 hx0 (Real.rpow_nonneg hL0.le _)
      (Real.rpow_nonneg hL0.le _) hLL0 hScl hQ1 hc1
    rw [show -D - γ = -(D + γ) by ring]
    calc _ ≤ C₁ * (K₀ + 1) * x * Real.log x ^ (-(D + γ)) := hfin
      _ = C₁ * (K₀ + 1) * (x * Real.log x ^ (-(D + γ))) := by ring
      _ ≤ (C₁ * (K₀ + 1) + C₂) * (x * Real.log x ^ (-(D + γ))) :=
          mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg hx0 (Real.rpow_nonneg hL0.le _))
      _ = (C₁ * (K₀ + 1) + C₂) * x * Real.log x ^ (-(D + γ)) := by ring
  · have hm : |∑ a ∈ KcShiftReg.Aset71R N k (lam B x), KcShiftP71.Sa N a / (a : ℝ) -
        (Real.log 2) ^ k * KcShiftP71.Ser N| ≤
        C₂ * (Real.log 2) ^ k * KcShiftP71.Ser N / Real.log (Real.log x) :=
      (H2 x hx2 N hN hNe hNx (lam B x) hfam).1
    have hnn : 0 ≤ (Real.log 2) ^ k * KcShiftP71.Ser N / Real.log (Real.log x) :=
      div_nonneg (mul_nonneg (pow_nonneg hlog2.le k) (KcShiftReg.ser_nonneg N)) hLL0
    calc _ ≤ C₂ * (Real.log 2) ^ k * KcShiftP71.Ser N / Real.log (Real.log x) := hm
      _ = C₂ * ((Real.log 2) ^ k * KcShiftP71.Ser N / Real.log (Real.log x)) := by ring
      _ ≤ (C₁ * (K₀ + 1) + C₂) * ((Real.log 2) ^ k * KcShiftP71.Ser N /
            Real.log (Real.log x)) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = (C₁ * (K₀ + 1) + C₂) * (Real.log 2) ^ k * KcShiftP71.Ser N /
            Real.log (Real.log x) := by ring

end KcT111
