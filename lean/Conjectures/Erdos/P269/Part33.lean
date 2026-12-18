import Conjectures.Erdos.P269.Part32
noncomputable section
/- Inlined local module ForcingSampleCurvatureScales. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The same scale losses fund the block sign radius and the time variation error. -/

namespace Erdos269Proof

open Set Filter

theorem forcing_curvature_scale_lower {r : ℕ} (hr : 3 ≤ r)
    {Y T w a θ ω β c cT cW : ℝ} (hY : 0 < Y)
    (hc : 0 ≤ c) (hcT : 0 ≤ cT) (hcW : 0 ≤ cW)
    (hT : cT * Y ^ (1 - θ) ≤ T) (hw : cW * Y ^ (-a - ω) ≤ w) :
    c * cW * cT ^ (r - 3) *
      Y ^ ((r : ℝ) - 3 - a - (((r : ℝ) - 3) * θ + ω + β)) ≤
        c * w * Y ^ (-β) * T ^ (r - 3) := by
  have he : ((r - 3 : ℕ) : ℝ) = (r : ℝ) - 3 := by
    have hcst : ((r - 3 : ℕ) : ℝ) + 3 = (r : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel hr : r - 3 + 3 = r)
    linarith
  have hT₀ : 0 ≤ cT * Y ^ (1 - θ) := by positivity
  have hw₀ : 0 ≤ cW * Y ^ (-a - ω) := by positivity
  have hpow : (cT * Y ^ (1 - θ)) ^ (r - 3) ≤ T ^ (r - 3) :=
    pow_le_pow_left₀ hT₀ hT _
  calc
    _ = c * (cW * Y ^ (-a - ω)) * Y ^ (-β) * (cT * Y ^ (1 - θ)) ^ (r - 3) := by
      have hpowNat : (Y ^ (1 - θ)) ^ (r - 3) = Y ^ ((1 - θ) * ((r - 3 : ℕ) : ℝ)) := by
        rw [Real.rpow_mul hY.le, Real.rpow_natCast]
      rw [mul_pow, hpowNat, he]
      have hp : (-a - ω) + (-β) + (1 - θ) * ((r : ℝ) - 3) =
          (r : ℝ) - 3 - a - (((r : ℝ) - 3) * θ + ω + β) := by ring
      rw [← hp, Real.rpow_add hY, Real.rpow_add hY]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hc)
      (Real.rpow_nonneg hY.le _)) hpow (pow_nonneg hT₀ _)
      (mul_nonneg (mul_nonneg hc (hw₀.trans hw)) (Real.rpow_nonneg hY.le _))

theorem eventually_forcing_sign_radius {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hr : 3 ≤ P.card) {U S L B a θ ω β c cT cW : ℝ}
    (hU : 1 ≤ U) (hS : 0 ≤ S) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (ha : 4 * a < 1) (hθ : 0 ≤ θ) (hω : 0 ≤ ω) (hβ : 0 ≤ β)
    (hloss : θ + ω + β < a) (hc : 0 < c) (hcT : 0 < cT) (hcW : 0 < cW) :
    ∃ cB : ℝ, 0 < cB ∧
      ∀ᶠ Y : ℝ in atTop, ∀ {D E : Type*} [Fintype D] [PseudoMetricSpace E] [Zero E]
        (shift : D → ℝ) (sign : D → ℤ) (phase : D → E → ℝ) (T w : ℝ),
        let T₀ := Y ^ (1 - 2 * a)
        let b := cB * w * Y ^ (-β)
        let q := c * w * Y ^ (-β) * T ^ (P.card - 3)
        cT * Y ^ (1 - θ) ≤ T → cW * Y ^ (-a - ω) ≤ w →
        (∑ j, |(sign j : ℝ)|) ≤ S →
        (∀ t ∈ Icc (T / 2) T, ∀ j, 1 ≤ t + shift j ∧ t + shift j ≤ U * T) →
        (∀ j x y, |phase j x - phase j y| ≤ L * dist x y) →
        (∀ j y, y ∈ Metric.closedBall 0 (2 * w) → |phase j y| ≤ B) →
        (∀ t ∈ Icc (T / 2) T, ∃ y ∈ Metric.closedBall (0 : E) w,
          3 * q ≤ |forcingProjectedCurvature P shift sign phase t y|) →
        0 < b ∧ b ≤ w ∧ 0 < q ∧
          ∃ center : Fin ⌊T / (2 * T₀)⌋₊ → E, ∀ i,
            center i ∈ Metric.closedBall (0 : E) w ∧
            ForcingBlockCurvature (forcingProjectedCurvature P shift sign phase)
              (forcingFullBlock T T₀ i) (center i) b q := by
  obtain ⟨c₀, A₃, A₄, -, hA₃, hA₄, hprincipal⟩ := forcing_principal_curvature_scales hP hr hU
  let cB := min 1 (c / (A₃ * (S * L) + 1))
  have hden : 0 < A₃ * (S * L) + 1 := by positivity
  have hcB : 0 < cB := lt_min zero_lt_one (div_pos hc hden)
  have hcB₁ : cB ≤ 1 := min_le_left _ _
  have hcBphase : A₃ * (S * L) * cB ≤ c := by
    have h := (le_div_iff₀ hden).mp (min_le_right 1 (c / (A₃ * (S * L) + 1)))
    change cB * (A₃ * (S * L) + 1) ≤ c at h
    linarith only [h, hcB.le]
  have hlarge : ∀ᶠ Y : ℝ in atTop, 2 / cT ≤ Y ^ (1 - θ) :=
    (tendsto_rpow_atTop (by linarith only [ha, hloss, hω, hβ] : 0 < 1 - θ)).eventually
      (eventually_ge_atTop _)
  have hpower : ∀ᶠ Y : ℝ in atTop, A₄ * (S * B) / 2 / cT * Y ^ (-2 * a + θ) ≤
      c * cW * Y ^ (-a - ω - β) := by
    have h := eventually_forcing_finite_powers_dominate (J := Unit)
      (fun _ => A₄ * (S * B) / 2 / cT) (fun _ => -2 * a + θ)
      (lead := c * cW) (goalPower := -a - ω - β)
      (mul_pos hc hcW) (fun _ => by positivity) (fun _ => by linarith only [hloss])
    filter_upwards [h] with Y hY using le_of_lt (by simpa using hY)
  refine ⟨cB, hcB, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlarge, hpower] with Y hY hlarge hpower
  intro D E _ _ _ shift sign phase T w
  dsimp only
  intro hT hw hmass hshift hphase hbound hpoint
  let T₀ := Y ^ (1 - 2 * a)
  let b := cB * w * Y ^ (-β)
  let q := c * w * Y ^ (-β) * T ^ (P.card - 3)
  let scale := T ^ (P.card - 3)
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hT₂ : 2 ≤ T := by
    have ht := (div_le_iff₀ hcT).mp hlarge
    exact (by simpa only [mul_comm] using ht : 2 ≤ cT * Y ^ (1 - θ)).trans hT
  have hT₀ : 0 < T₀ := Real.rpow_pos_of_pos hY₀ _
  have hT_pos : 0 < T := by linarith
  have hw₀ : 0 < w := (mul_pos hcW (Real.rpow_pos_of_pos hY₀ _)).trans_le hw
  have hscale : 0 < scale := pow_pos hT_pos _
  have hb : 0 < b := by dsimp [b]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hnegative : Y ^ (-β) ≤ 1 := by
    rw [← Real.rpow_zero Y]
    exact Real.rpow_le_rpow_of_exponent_le hY (by linarith only [hβ])
  have hbw : b ≤ w := by
    calc
      b ≤ 1 * w * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hcB₁ hw₀.le) hnegative
        (Real.rpow_nonneg hY₀.le _) (by simpa using hw₀.le)
      _ = w := by ring
  have hratio : T₀ / T ≤ Y ^ (-2 * a + θ) / cT := by
    calc
      _ ≤ T₀ / (cT * Y ^ (1 - θ)) :=
        div_le_div_of_nonneg_left hT₀.le (mul_pos hcT (Real.rpow_pos_of_pos hY₀ _)) hT
      _ = (T₀ / Y ^ (1 - θ)) / cT := by rw [div_div, mul_comm cT]
      _ = _ := by
        dsimp only [T₀]
        rw [← Real.rpow_sub hY₀, show 1 - 2 * a - (1 - θ) = -2 * a + θ by ring]
  have hvariation : A₄ * (S * B) * (T₀ / 2) / T ≤ c * w * Y ^ (-β) := by
    calc
      _ = (A₄ * (S * B) / 2) * (T₀ / T) := by ring
      _ ≤ (A₄ * (S * B) / 2) * (Y ^ (-2 * a + θ) / cT) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = A₄ * (S * B) / 2 / cT * Y ^ (-2 * a + θ) := by ring
      _ ≤ c * cW * Y ^ (-a - ω - β) := hpower
      _ = c * (cW * Y ^ (-a - ω)) * Y ^ (-β) := by
        rw [show -a - ω - β = (-a - ω) + (-β) by ring, Real.rpow_add hY₀]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hc.le)
        (Real.rpow_nonneg hY₀.le _)
  refine ⟨hb, hbw, hq, ?_⟩
  apply forcing_projectedCurvature_sign_blocks P shift sign phase hT_pos.le hT₀ hb hbw hq
    (A₃ := A₃ * scale) (A₄ := A₄ * scale / T)
    (by positivity) (by positivity) hL hB
  · intro t ht j
    exact (hprincipal (t := t) hT₂ ht.1 (hshift t ht j).1 (hshift t ht j).2).2.1
  · intro t ht j
    exact (hprincipal (t := t) hT₂ ht.1 (hshift t ht j).1 (hshift t ht j).2).2.2
  · exact hphase
  · exact hbound
  · calc
      _ ≤ A₃ * scale * (S * L) * b := by gcongr
      _ = (A₃ * (S * L) * cB) * (w * Y ^ (-β) * scale) := by dsimp only [b]; ring
      _ ≤ c * (w * Y ^ (-β) * scale) := mul_le_mul_of_nonneg_right hcBphase (by positivity)
      _ = q := by dsimp only [q, scale]; ring
  · calc
      _ ≤ A₄ * scale / T * (S * B) * (T₀ / 2) := by gcongr
      _ = (A₄ * (S * B) * (T₀ / 2) / T) * scale := by ring
      _ ≤ c * w * Y ^ (-β) * scale := mul_le_mul_of_nonneg_right hvariation hscale.le
      _ = q := rfl
  · exact hpoint

end Erdos269Proof

end

/- Inlined local module ForcingSampleActualMargin. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The analytic and digit estimates fit the exact margin in the actual state comparison. -/

namespace Erdos269Proof

open Filter

theorem eventually_forcing_actual_margin {r s : ℕ} (hr : 3 ≤ r)
    {a σ phaseSaving fiberSlack loss c : ℝ}
    (hc : 0 < c) (hphase : loss < 3 * a)
    (htaylor : 7 * a + loss < 1) (hcount : 7 * a + loss < σ)
    (hreplace : 7 * a + loss < phaseSaving)
    (hfiber : 7 * a + loss < (s : ℝ) - 1 - fiberSlack)
    {J S L C₀ C₁ C₂ Cp Cf : ℝ}
    (hJ : 1 ≤ J) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCp : 0 ≤ Cp) (hCf : 0 ≤ Cf) :
    ∀ᶠ Y : ℝ in atTop, ∀ q ε rightBudget centerBudget : ℝ,
      c * Y ^ ((r : ℝ) - 3 - a - loss) ≤ q → 0 ≤ ε → ε ≤ 1 →
      rightBudget ≤ Cf * Y ^ ((r : ℝ) - s + fiberSlack) →
      centerBudget ≤ Cf * Y ^ ((r : ℝ) - s + fiberSlack) →
      4 * rightBudget + 1 + 4 * ((J - 1) * centerBudget) +
        4 * (S * (2 * (J - 1) * (C₀ * Y ^ ((r : ℝ) - 1 - σ) +
          C₂ * Y ^ (r - 2) * ε ^ 2) +
          (C₁ * Y ^ (r - 1)) * (Cp * Y ^ (-phaseSaving) + L * Y ^ (-10 * a)))) <
        q * (Y ^ (1 - 3 * a)) ^ 2 := by
  let coefficient : Fin 6 → ℝ := ![4 * S * C₁ * L, 8 * S * (J - 1) * C₂,
    8 * S * (J - 1) * C₀, 4 * S * C₁ * Cp, 4 * J * Cf, 1]
  have hJ₀ : 0 ≤ J - 1 := sub_nonneg.mpr hJ
  have hJ₁ : 0 ≤ J := zero_le_one.trans hJ
  have hcoeff (i : Fin 6) : 0 ≤ coefficient i := by
    fin_cases i <;> simp [coefficient] <;> positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_forcing_curvature_dominates_errors coefficient hc hcoeff hr hphase htaylor hcount hreplace hfiber]
    with Y hY hmargin
  intro q ε rightBudget centerBudget hq hε₀ hε₁ hright hcenter
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  apply hmargin q (Y ^ (1 - 3 * a)) _ hq le_rfl
  have hεsq : ε ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hε₀ hε₁ 2
  have hTaylor : C₂ * Y ^ (r - 2) * ε ^ 2 ≤ C₂ * Y ^ (r - 2) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hεsq
      (mul_nonneg hC₂ (pow_nonneg hYpos.le _))
  have hright' := mul_le_mul_of_nonneg_left hright (by norm_num : (0 : ℝ) ≤ 4)
  have hcenter' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcenter hJ₀)
    (by norm_num : (0 : ℝ) ≤ 4)
  have hTaylor' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add_left hTaylor (C₀ * Y ^ ((r : ℝ) - 1 - σ)))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hJ₀)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hS)
  have hsub₁ : (1 : ℕ) ≤ r := by omega
  have hsub₂ : (2 : ℕ) ≤ r := by omega
  simp [Fin.sum_univ_succ, coefficient, forcingErrorExponents, Real.rpow_zero]
  rw [← Real.rpow_natCast Y (r - 1), ← Real.rpow_natCast Y (r - 2),
    Nat.cast_sub hsub₁, Nat.cast_sub hsub₂]
  push_cast
  rw [show (r : ℝ) - 1 - 10 * a = ((r : ℝ) - 1) + (-10 * a) by ring,
    show (r : ℝ) - 1 - phaseSaving = ((r : ℝ) - 1) + (-phaseSaving) by ring,
    Real.rpow_add hYpos, Real.rpow_add hYpos]
  rw [← Real.rpow_natCast Y (r - 2), Nat.cast_sub hsub₂] at hTaylor'
  push_cast at hTaylor'
  rw [show -(10 * a) = -10 * a by ring]
  linear_combination hright' + hcenter' + hTaylor'

end Erdos269Proof


end

/- Inlined local module ForcingSampleCurvatureWord. -/
section



/-! Freeze the four sampled phases and compare the genuine order corrections. -/

namespace Erdos269Proof

open Set

theorem forcing_horizontal_correction_of_projected_curvature {D E : Type*}
    [Fintype D] [PseudoMetricSpace E]
    (P : Finset ℕ) (shift : D → ℝ) (sign : D → ℤ) (phase : D → E → ℝ)
    (time : Fin 4 → ℝ) (y : Fin 4 → E) (truePhase actual : Fin 4 → D → ℝ)
    {A B q m ρ L K phaseError countError threshold : ℝ}
    (hbalance : time 0 + time 3 = time 1 + time 2)
    (hm : 0 ≤ m) (hq : 0 ≤ q)
    (hedge₁ : m ≤ time 1 - time 0) (hedge₂ : m ≤ time 2 - time 0)
    (hstart : A ≤ time 0) (hfinish : time 3 ≤ B)
    (hcurv : (∀ t ∈ Icc A B, q ≤ forcingProjectedCurvature P shift sign phase t (y 0)) ∨
      (∀ t ∈ Icc A B, forcingProjectedCurvature P shift sign phase t (y 0) ≤ -q))
    (hnear : ∀ i, dist (y i) (y 0) ≤ ρ)
    (hL : 0 ≤ L) (hphase : ∀ j x z, |phase j x - phase j z| ≤ L * dist x z)
    (htrue : ∀ i j, |truePhase i j - phase j (y i)| ≤ phaseError)
    (hmodel : ∀ i j,
      |actual i j - forcingPrincipal P 1 (time i + shift j) * truePhase i j| ≤ countError)
    (hprincipal : ∀ i j, |forcingPrincipal P 1 (time i + shift j)| ≤ K)
    (hmargin : threshold + 4 * ((∑ j, |(sign j : ℝ)|) *
      (countError + K * (phaseError + L * ρ))) < q * m ^ 2) :
    threshold < |∑ i, (forcingHorizontalWeight sign i : ℝ) * actual i.1 i.2| := by
  let f := forcingTimePacket P 1 shift (fun j => (sign j : ℝ) * phase j (y 0))
  let v (i : Fin 4) := forcingCopySum sign (actual i)
  let ε := (∑ j, |(sign j : ℝ)|) * (countError + K * (phaseError + L * ρ))
  let h := time 1 - time 0
  let k := time 2 - time 0
  have hh : 0 ≤ h := hm.trans hedge₁
  have hk : 0 ≤ k := hm.trans hedge₂
  have h1 : time 0 + h = time 1 := by dsimp [h]; ring
  have h2 : time 0 + k = time 2 := by dsimp [k]; ring
  have h3 : time 0 + h + k = time 3 := by dsimp [h, k]; linarith
  have herr (i : Fin 4) : |v i - f (time i)| ≤ ε := by
    have hclose j : |truePhase i j - phase j (y 0)| ≤ phaseError + L * ρ := by
      rw [show truePhase i j - phase j (y 0) =
        (truePhase i j - phase j (y i)) + (phase j (y i) - phase j (y 0)) by ring]
      exact (abs_add_le _ _).trans (add_le_add (htrue i j)
        ((hphase j _ _).trans (mul_le_mul_of_nonneg_left (hnear i) hL)))
    exact forcingTimePacket_signed_error P sign shift (truePhase i) (fun j => phase j (y 0))
      (actual i) (time i) (hmodel i) hclose (hprincipal i)
  have hcurvature : (∀ t ∈ Icc A B, q ≤ deriv (deriv f) t) ∨
      (∀ t ∈ Icc A B, deriv (deriv f) t ≤ -q) := by
    dsimp only [f]
    rw [forcing_projectedCurvature_deriv P shift sign phase (y 0)]
    exact hcurv
  have hproduct : q * m ^ 2 ≤ q * h * k := by
    rw [pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hedge₁ hedge₂ hm hh) hq
  rw [forcingHorizontalWeight_sum]
  exact forcing_correction_large_of_curvature (forcingTimePacket_differentiable P 1 shift _)
    (by rw [forcingTimePacket_deriv]; exact forcingTimePacket_differentiable P 2 shift _)
    hh hk hstart (h3.trans_le hfinish) hcurvature
    (herr 0) (by rw [h1]; exact herr 1) (by rw [h2]; exact herr 2) (by rw [h3]; exact herr 3)
    (hmargin.trans_le hproduct)

theorem forcing_actual_correction_of_projected_curvature {P : Finset ℕ} {D E : Type*}
    [Fintype D] [PseudoMetricSpace E]
    (hP : ∀ p ∈ P, p.Prime)
    (time : Fin 4 → ℝ) (shift : D → ℝ) (sign : D → ℤ) (phase : D → E → ℝ)
    (y : Fin 4 → E) (center : Fin 4 × D → P → ℤ)
    {H : ℕ} {buffer middle ε : ℝ}
    (packet : NoncentralClockPacket P (fun i : Fin 4 × D => time i.1 + shift i.2) center H buffer middle ε)
    (order : List P) (hn : order.Nodup) (hall : ∀ p, p ∈ order)
    {A B q m ρ L K phaseError countError secondBound threshold : ℝ}
    (hbalance : time 0 + time 3 = time 1 + time 2)
    (hm : 0 ≤ m) (hq : 0 ≤ q)
    (hedge₁ : m ≤ time 1 - time 0) (hedge₂ : m ≤ time 2 - time 0)
    (hstart : A ≤ time 0) (hfinish : time 3 ≤ B)
    (hcurv : (∀ t ∈ Icc A B, q ≤ forcingProjectedCurvature P shift sign phase t (y 0)) ∨
      (∀ t ∈ Icc A B, forcingProjectedCurvature P shift sign phase t (y 0) ≤ -q))
    (hnear : ∀ i, dist (y i) (y 0) ≤ ρ)
    (hL : 0 ≤ L) (hphase : ∀ j x z, |phase j x - phase j z| ≤ L * dist x z)
    (htrue : ∀ i j, |forcingCentralPhaseModel order
      (clockCopyOffset (center (i, j)) (time i + shift j)) - phase j (y i)| ≤ phaseError)
    (hcenter : ∀ i p, 0 ≤ center i p)
    (hoffset : ∀ i j p, |clockCopyOffset (center (i, j)) (time i + shift j) (p, 0)| ≤ ε)
    (hcount : ∀ i j p,
      let u := time i + shift j + clockCopyOffset (center (i, j)) (time i + shift j) (p, 0)
      |(smoothLogCount P u : ℝ) - forcingPrincipal P 0 u| ≤ countError)
    (hsecondBound : 0 ≤ secondBound)
    (hsecond : ∀ i j p,
      let u := time i + shift j + clockCopyOffset (center (i, j)) (time i + shift j) (p, 0)
      ∀ t ∈ Icc (min (time i + shift j) u) (max (time i + shift j) u),
        |forcingPrincipal P 2 t| ≤ secondBound)
    (hprincipal : ∀ i j, |forcingPrincipal P 1 (time i + shift j)| ≤ K)
    (hmargin : threshold + 4 * ((∑ j, |(sign j : ℝ)|) *
      (2 * ((∏ p : P, ((p : ℕ) : ℝ)) - 1) * (countError + secondBound * ε ^ 2) +
        K * (phaseError + L * ρ))) < q * m ^ 2) :
    threshold < |∑ i, (forcingHorizontalWeight sign i : ℝ) *
      (clockDigitSum (clockWordAtCutoffs P (time i.1 + shift i.2) (-middle) middle) -
        forcingActualReferenceDigits center order i)| := by
  apply forcing_horizontal_correction_of_projected_curvature P shift sign phase time y
    (fun i j => forcingCentralPhaseModel order
      (clockCopyOffset (center (i, j)) (time i + shift j)))
    (fun i j => clockDigitSum (clockWordAtCutoffs P (time i + shift j) (-middle) middle) -
      forcingActualReferenceDigits center order (i, j))
    hbalance hm hq hedge₁ hedge₂ hstart hfinish hcurv hnear hL hphase htrue _ hprincipal hmargin
  intro i j
  exact forcing_actual_central_principal_bound hP packet (i, j) order hn hall hsecondBound
    (hcenter (i, j)) (hoffset i j) (hcount i j) (hsecond i j)

end Erdos269Proof

end

/- Inlined local module ForcingSampleCurvatureState. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The selected time block and its genuine clock words produce a forcing sample. -/

namespace Erdos269Proof

open Set

theorem forcing_actual_prefix_sample_of_selected_corners {P : Finset ℕ} {D E Profile : Type*}
    [Fintype D] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hpP : p ∈ P)
    {Γ : Submodule ℤ E} (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1)
    (shift : D → ℝ) (sign : D → ℤ) (phase : D → t.toLinearMap.ker → ℝ)
    (bad : Finset Γ) (profile : Γ → Profile) {n : ℕ} (block : Fin n)
    {T T₀ radius q m ρ : ℝ} (phaseCenter : t.toLinearMap.ker)
    (x : Fin 4 → Γ)
    (selected : ForcingSelectedCorners t u hu bad profile (forcingFullBlock T T₀ block) phaseCenter
      (forcingProjectedCurvature P shift sign phase) T T₀
      (T / 2 + ((block.val : ℝ) + 1 / 2) * T₀) radius ρ m q x)
    (center : Fin 4 × D → P → ℤ)
    {H : ℕ} {buffer middle ε : ℝ}
    {L K phaseError countError secondBound : ℝ}
    (hm : 0 ≤ m) (hq : 0 ≤ q) (hL : 0 ≤ L)
    (hphase : ∀ j y z, |phase j y - phase j z| ≤ L * dist y z) :
    let time (i : Fin 4) := t (x i : E)
    let y (i : Fin 4) := sourceChamberPhaseCoordinate t u hu (x i : E)
    ∀ (packet : NoncentralClockPacket P (fun i : Fin 4 × D => time i.1 + shift i.2)
        center H buffer middle ε)
      (order : List P), order.Nodup → (∀ p, p ∈ order) →
    (∀ i j, |forcingCentralPhaseModel order
      (clockCopyOffset (center (i, j)) (time i + shift j)) - phase j (y i)| ≤ phaseError)
    → (∀ i p, 0 ≤ center i p)
    → (∀ i j p, |clockCopyOffset (center (i, j)) (time i + shift j) (p, 0)| ≤ ε)
    → (∀ i j p,
      let u := time i + shift j + clockCopyOffset (center (i, j)) (time i + shift j) (p, 0)
      |(smoothLogCount P u : ℝ) - forcingPrincipal P 0 u| ≤ countError)
    → 0 ≤ secondBound
    → (∀ i j p,
      let u := time i + shift j + clockCopyOffset (center (i, j)) (time i + shift j) (p, 0)
      ∀ t ∈ Icc (min (time i + shift j) u) (max (time i + shift j) u),
        |forcingPrincipal P 2 t| ≤ secondBound)
    → (∀ i j, |forcingPrincipal P 1 (time i + shift j)| ≤ K)
    → ∀ {denominator : ℤ} {rightBudget centerBudget rightError : ℝ}
        (rightDrift : P × ℤ → ℝ) (centerDrift : P → ℝ),
      0 ≤ rightBudget → 0 ≤ rightError →
    (∀ a ∈ bareClockWord P H packet.leftCut (-middle),
      (∑ i, (forcingHorizontalWeight sign i : ℝ) *
        (primeClockDigit P (clockCopyEvent (center i) a)).2) = 0) →
    |(denominator : ℝ) * (∑ i, (forcingHorizontalWeight sign i : ℝ) *
        prefixState (P : Set ℕ) (packet.precentral i))| <
      |((forcingActualLeftWord packet).map Prod.fst).prod| →
    (∀ a ∈ bareClockWord P H middle packet.rightCut, ∀ i,
      |forcingCopySum sign (fun d => (primeClockDigit P (clockCopyEvent (center (i, d)) a)).2) -
        rightDrift a| ≤ rightBudget) →
    |∑ i, (forcingHorizontalWeight sign i : ℝ) * prefixState (P : Set ℕ) (packet.finish i)| ≤
      4 * rightBudget + ((forcingActualRightWord packet).map Prod.fst).prod * rightError →
    (∀ q ∈ order, ∀ i,
      |forcingCopySum sign (fun d => (primeClockDigit P (clockCopyEvent (center (i, d)) (q, 0))).2) -
        centerDrift q| ≤ centerBudget) →
    4 * rightBudget + rightError +
      4 * (((order.map (fun q : P => ((q : ℕ) : ℝ))).prod - 1) * centerBudget) +
      4 * ((∑ j, |(sign j : ℝ)|) *
        (2 * ((∏ p : P, ((p : ℕ) : ℝ)) - 1) * (countError + secondBound * ε ^ 2) +
          K * (phaseError + L * ρ))) < q * m ^ 2 →
    Nonempty (PrefixForcingSample (P : Set ℕ) (Fin 4 × D) denominator) := by
  intro time y packet order hn hall htrue hcenter hoffset hcount hsecondBound hsecond hprincipal
    denominator rightBudget centerBudget rightError rightDrift centerDrift hR hE
    hLeftZero hLeftContract hRight hFinish hCenter hmargin
  have hbalance : time 0 + time 3 = time 1 + time 2 := by
    simpa only [time, Submodule.coe_add, map_add] using
      congrArg (fun z : Γ => t (z : E)) selected.parallelogram
  have hsigned := selected.signed_curvature
  rw [ForcingBlockCurvature, forcing_full_block_eq_Icc] at hsigned
  have htime := selected.time_mem
  simp_rw [forcing_full_block_eq_Icc] at htime
  apply forcingActualPrefixSample_with_drift hP hpP packet sign order rightDrift centerDrift
    hR hE hLeftZero hLeftContract hRight hFinish hCenter
  exact forcing_actual_correction_of_projected_curvature hP time shift sign phase y center packet order hn hall
    hbalance hm hq selected.first_edge.le selected.second_edge.le (htime 0).1 (htime 3).2
    (hsigned.imp (fun h t ht => h t ht _ (selected.phase_mem 0))
      (fun h t ht => h t ht _ (selected.phase_mem 0)))
    (fun j => by simpa only [y, dist_eq_norm] using selected.phase_diameter j 0)
    hL hphase htrue hcenter hoffset hcount hsecondBound hsecond hprincipal hmargin

end Erdos269Proof

end

/- Inlined local module ForcingSamplePacketEndgame. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The selected corners and their actual digit estimates yield a sample on a uniform tail. -/

namespace Erdos269Proof

open Filter Set

private theorem sum_abs_horizontalWeight {D : Type*} [Fintype D] (sign : D → ℤ) :
    (∑ i, |(forcingHorizontalWeight sign i : ℝ)|) = 4 * ∑ j, |(sign j : ℝ)| := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  simp [forcingHorizontalWeight, forcingCornerSign]
  ring

theorem eventually_forcing_actual_prefix_sample
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hr : 3 ≤ P.card) {p : ℕ} (hpP : p ∈ P)
    (denominator : ℤ) (order : List P) (horder : order.Nodup) (hall : ∀ q, q ∈ order)
    {s : ℕ} {a σ phaseSaving fiberSlack loss c B M U S L C₀ C₁ C₂ Cp Cf : ℝ}
    (hc : 0 < c) (hphaseLoss : loss < 3 * a) (htaylor : 7 * a + loss < 1)
    (hcount : 7 * a + loss < σ) (hreplace : 7 * a + loss < phaseSaving)
    (hfiber : 7 * a + loss < (s : ℝ) - 1 - fiberSlack)
    (hB : (P.card : ℝ) + 1 < (P.card : ℝ) * B) (hU : 1 ≤ U)
    (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCp : 0 ≤ Cp) (hCf : 0 ≤ Cf)
    (hwindow : ∀ Y : ℝ, 1 ≤ Y → ∀ t ∈ Icc (1 : ℝ) (U * Y),
      |(smoothLogCount P t : ℝ) - forcingPrincipal P 0 t| ≤
        C₀ * Y ^ ((P.card : ℝ) - 1 - σ) ∧
      |forcingPrincipal P 1 t| ≤ C₁ * Y ^ (P.card - 1) ∧
      |forcingPrincipal P 2 t| ≤ C₂ * Y ^ (P.card - 2)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ {D E Profile : Type*} [Fintype D] [Nonempty D] [NormedAddCommGroup E]
        [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        {Γ : Submodule ℤ E} (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1)
        (shift : D → ℝ) (sign : D → ℤ) (phase : D → t.toLinearMap.ker → ℝ)
        (bad : Finset Γ) (profile : Γ → Profile) {n : ℕ} (block : Fin n)
        {T T₀ radius q : ℝ} (phaseCenter : t.toLinearMap.ker) (x : Fin 4 → Γ),
        let m := Y ^ (1 - 3 * a)
        let ρ := Y ^ (-10 * a)
        let reference (i : Fin 4 × D) := t (x i.1 : E) + shift i.2
        let y (i : Fin 4) := sourceChamberPhaseCoordinate t u hu (x i : E)
        ForcingSelectedCorners t u hu bad profile (forcingFullBlock T T₀ block) phaseCenter
          (forcingProjectedCurvature P shift sign phase) T T₀
          (T / 2 + ((block.val : ℝ) + 1 / 2) * T₀) radius ρ m q x →
        c * Y ^ ((P.card : ℝ) - 3 - a - loss) ≤ q →
        (∑ j, |(sign j : ℝ)|) ≤ S →
        (∀ j x y, |phase j x - phase j y| ≤ L * dist x y) →
        ∀ (center : Fin 4 × D → P → ℤ) {H : ℕ} {A middle ε : ℝ}
          (packet : NoncentralClockPacket P reference center H A middle ε),
        1 ≤ A → B * Real.log Y ≤ A → middle ≤ M → 0 ≤ ε → ε ≤ 1 →
        (∀ i, A + 1 < reference i) → (∀ i, reference i + A + 1 ≤ U * Y) →
        (∀ i j, |forcingCentralPhaseModel order
          (clockCopyOffset (center (i, j)) (reference (i, j))) - phase j (y i)| ≤
            Cp * Y ^ (-phaseSaving)) →
        (∀ i p, 0 ≤ center i p) →
        (∀ i p, |clockCopyOffset (center i) (reference i) (p, 0)| ≤ ε) →
        (∀ a ∈ bareClockWord P H packet.leftCut (-middle),
          (∑ i, (forcingHorizontalWeight sign i : ℝ) *
            (primeClockDigit P (clockCopyEvent (center i) a)).2) = 0) →
        ∀ {rightBudget centerBudget : ℝ} (rightDrift : P × ℤ → ℝ) (centerDrift : P → ℝ),
        0 ≤ rightBudget →
        rightBudget ≤ Cf * Y ^ ((P.card : ℝ) - s + fiberSlack) →
        centerBudget ≤ Cf * Y ^ ((P.card : ℝ) - s + fiberSlack) →
        (∀ a ∈ bareClockWord P H middle packet.rightCut, ∀ i,
          |forcingCopySum sign (fun d => (primeClockDigit P (clockCopyEvent (center (i, d)) a)).2) -
            rightDrift a| ≤ rightBudget) →
        (∀ q ∈ order, ∀ i,
          |forcingCopySum sign (fun d => (primeClockDigit P (clockCopyEvent (center (i, d)) (q, 0))).2) -
            centerDrift q| ≤ centerBudget) →
        Nonempty (PrefixForcingSample (P : Set ℕ) (Fin 4 × D) denominator) := by
  classical
  let J := ∏ q : P, ((q : ℕ) : ℝ)
  have hprod (Q : Finset P) : 1 ≤ ∏ q ∈ Q, ((q : ℕ) : ℝ) := by
    induction Q using Finset.induction_on with
    | empty => simp
    | @insert q Q hq hQ =>
      rw [Finset.prod_insert hq]
      have hq' : (1 : ℝ) ≤ (q : ℕ) := by
        exact_mod_cast (hP q q.property).one_lt.le
      exact one_le_mul_of_one_le_of_one_le hq' hQ
  have hJ : 1 ≤ J := hprod Finset.univ
  have hordprod : (order.map (fun q : P => ((q : ℕ) : ℝ))).prod = J := by
    have hset : order.toFinset = Finset.univ :=
      Finset.eq_univ_of_forall (fun q => List.mem_toFinset.mpr (hall q))
    rw [← List.prod_toFinset (fun q : P => ((q : ℕ) : ℝ)) horder, hset]
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_forcing_actual_margin (r := P.card) (s := s) hr hc hphaseLoss htaylor hcount hreplace hfiber
      hJ hS hL hC₀ hC₁ hC₂ hCp hCf,
    eventually_forcing_actual_buffer_contraction hP (by omega) hpP denominator (M := M)
      hB (zero_lt_one.trans_le hU) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hS)]
    with Y hY hmargin hcontract
  intro D E Profile _ _ _ _ _ Γ t u hu shift sign phase bad profile n block T T₀ radius q phaseCenter x
  dsimp only
  intro selected hq hmass hphase center H A middle ε packet hA hbuffer hm hε₀ hε₁ hstart hfinish
    htrue hcenter hoffset hleftZero rightBudget centerBudget rightDrift centerDrift
    hright₀ hrightBudget hcenterBudget hright hcenterDigits
  let ref (i : Fin 4 × D) := t (x i.1 : E) + shift i.2
  let cutoff (i : Fin 4 × D) (p : P) :=
    ref i + clockCopyOffset (center i) (ref i) (p, 0)
  have hlo (i : Fin 4 × D) : A + 1 < ref i := hstart i
  have hhi (i : Fin 4 × D) : ref i + A + 1 ≤ U * Y := hfinish i
  have href (i : Fin 4 × D) : ref i ∈ Icc (1 : ℝ) (U * Y) :=
    ⟨by linarith only [hA, hlo i], by linarith only [hA, hhi i]⟩
  have hcutoff (i : Fin 4 × D) (p : P) : cutoff i p ∈ Icc (1 : ℝ) (U * Y) := by
    have h := abs_le.mp (hoffset i p)
    change -ε ≤ clockCopyOffset (center i) (ref i) (p, 0) ∧
      clockCopyOffset (center i) (ref i) (p, 0) ≤ ε at h
    dsimp only [cutoff]
    exact ⟨by linarith only [hlo i, hA, hε₁, h.1], by linarith only [hhi i, hA, hε₁, h.2]⟩
  have hcutoffCount (i : Fin 4 × D) (p : P) :=
    (hwindow Y hY (cutoff i p) (hcutoff i p)).1
  have hsecond (i : Fin 4 × D) (p : P) (v : ℝ)
      (hv : v ∈ Icc (min (ref i) (cutoff i p)) (max (ref i) (cutoff i p))) :
      |forcingPrincipal P 2 v| ≤ C₂ * Y ^ (P.card - 2) :=
    (hwindow Y hY v ⟨(le_min (href i).1 (hcutoff i p).1).trans hv.1,
      hv.2.trans (max_le (href i).2 (hcutoff i p).2)⟩).2.2
  have hderivative (i : Fin 4 × D) := (hwindow Y hY (ref i) (href i)).2.1
  obtain ⟨hleft, hrightContract⟩ := hcontract packet (forcingHorizontalWeight sign)
    ((sum_abs_horizontalWeight sign).trans_le
      (mul_le_mul_of_nonneg_left hmass (by norm_num))) hbuffer hm hstart hfinish
  have hrightFinish : |∑ i, (forcingHorizontalWeight sign i : ℝ) *
        prefixState (P : Set ℕ) (packet.finish i)| ≤
      4 * rightBudget + ((forcingActualRightWord packet).map Prod.fst).prod * 1 := by
    simpa only [mul_one] using hrightContract.trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) hright₀))
  have hY₀ : 0 ≤ Y := zero_le_one.trans hY
  apply forcing_actual_prefix_sample_of_selected_corners hP hpP t u hu shift sign phase bad profile
    block phaseCenter x selected center (Real.rpow_nonneg hY₀ _)
    ((mul_nonneg hc.le (Real.rpow_nonneg hY₀ _)).trans hq) hL hphase packet order horder hall htrue
    hcenter (fun i j p => hoffset (i, j) p) (fun i j p => hcutoffCount (i, j) p)
    (mul_nonneg hC₂ (pow_nonneg hY₀ _)) (fun i j p v hv => hsecond (i, j) p v hv)
    (fun i j => hderivative (i, j)) rightDrift centerDrift hright₀ zero_le_one
    hleftZero hleft hright hrightFinish hcenterDigits
  rw [hordprod]
  have hinner : 0 ≤ 2 * (J - 1) * (C₀ * Y ^ ((P.card : ℝ) - 1 - σ) +
      C₂ * Y ^ (P.card - 2) * ε ^ 2) +
      C₁ * Y ^ (P.card - 1) * (Cp * Y ^ (-phaseSaving) + L * Y ^ (-10 * a)) := by
    have hJ₀ : 0 ≤ J - 1 := sub_nonneg.mpr hJ
    positivity
  have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmass hinner)
    (by norm_num : (0 : ℝ) ≤ 4)
  exact (add_le_add (le_refl (4 * rightBudget + 1 + 4 * ((J - 1) * centerBudget))) hle).trans_lt
    (hmargin q ε rightBudget centerBudget hq hε₀ hε₁ hrightBudget hcenterBudget)

end Erdos269Proof


end

/- Inlined local module ForcingSampleRosterBudget. -/
section


/-! Bounds on the full signed roster after routing to the original crossing fibers. -/

namespace Erdos269Proof

private theorem forcing_list_weighted_error {J : Type*} (l : List J)
    (w f g : J → ℝ) {B : ℝ} (h : ∀ j ∈ l, |f j - g j| ≤ B) :
    |(l.map (fun j => w j * f j)).sum - (l.map (fun j => w j * g j)).sum| ≤
      (l.map (fun j => |w j|)).sum * B := by
  induction l with
  | nil => simp
  | cons j rest ih =>
    have htail := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons, List.sum_cons]
    have heq :
        (w j * f j + (rest.map (fun j => w j * f j)).sum) -
          (w j * g j + (rest.map (fun j => w j * g j)).sum) =
        w j * (f j - g j) +
          ((rest.map (fun j => w j * f j)).sum - (rest.map (fun j => w j * g j)).sum) := by ring
    rw [heq, add_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h j List.mem_cons_self) (abs_nonneg _)) htail

theorem forcingPacketTerms_absolute_weight {G : Type*} [AddCommGroup G] (shifts : List G) :
    ((forcingPacketTerms shifts).map (fun a => |(a.1 : ℝ)|)).sum =
      (2 : ℝ) ^ shifts.length := by
  induction shifts with
  | nil => simp [forcingPacketTerms]
  | cons e tail ih =>
    simp only [forcingPacketTerms, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      Int.cast_neg, abs_neg, ih, List.length_cons, pow_succ]
    ring

theorem forcingRosterActualTerms_absolute_weight {Clock State : Type*}
    (own : Clock → ℤ) (A : List (MainRosterTerm Clock State)) :
    ((forcingRosterActualTerms own A).map (fun a => |(a.1 : ℝ)|)).sum =
      (A.map (fun a => |(a.weight : ℝ)| * (2 : ℝ) ^ a.outerWord.length)).sum := by
  induction A with
  | nil => rfl
  | cons a rest ih =>
    unfold forcingRosterActualTerms at ih
    simp only [forcingRosterActualTerms, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, List.map_map, Function.comp_def, Int.cast_mul, abs_mul]
    rw [ih, List.sum_map_mul_left, forcingPacketTerms_absolute_weight, List.length_map]

theorem forcing_main_roster_clock_digit_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {Clock State : Type*} (p : P) (own : Clock → ℤ)
    (err : State → ℤ → ℤ → ℤ) (main : List Clock) (roster : List (MainRosterTerm Clock State))
    (m n : ℤ) (short : ℕ) (long : List ℤ)
    (termDrift : (ℤ × ℤ) → ℕ → (ℤ × State × ℤ) → ℝ) {B : ℝ}
    (hmain : mainRosterOperator own m main
      (forcingSmoothOwnCount (P.erase (p : ℕ)) (p : ℕ)) = mainRosterValue own err m roster)
    (hroot : ∀ a ∈ forcingPacketTerms long, ∀ j ∈ Finset.range short,
      ∀ b ∈ forcingRosterActualTerms own roster,
        |(err b.2.1 m (n + a.2 - (j : ℤ) + m * b.2.2) : ℝ) - termDrift a j b| ≤ B) :
    let drift : ℝ := -((forcingPacketTerms long).map (fun a => (a.1 : ℝ) *
      ∑ j ∈ Finset.range short, ((forcingRosterActualTerms own roster).map
        (fun b => (b.1 : ℝ) * termDrift a j b)).sum)).sum
    |(ownClockPacket (long ++ -(short : ℤ) :: (main.map fun a => m * own a))
      (forcingSmoothOwnCount P (p : ℕ)) n : ℝ) - drift| ≤
      ((2 : ℝ) ^ long.length * (short : ℝ)) *
        ((roster.map (fun a => |(a.weight : ℝ)| * (2 : ℝ) ^ a.outerWord.length)).sum * B) := by
  dsimp only
  rw [forcing_main_roster_clock_digit hP p own err main roster m n short long hmain]
  simp only [Int.cast_neg, Int.cast_list_sum, List.map_map, Function.comp_def,
    Int.cast_mul, Int.cast_sum]
  let terms := forcingRosterActualTerms own roster
  let source (a : ℤ × ℤ) (j : ℕ) (b : ℤ × State × ℤ) : ℝ :=
    err b.2.1 m (n + a.2 - (j : ℤ) + m * b.2.2)
  let X (a : ℤ × ℤ) (j : ℕ) := (terms.map (fun b => (b.1 : ℝ) * source a j b)).sum
  let D (a : ℤ × ℤ) (j : ℕ) := (terms.map (fun b => (b.1 : ℝ) * termDrift a j b)).sum
  let E := (terms.map (fun b => |(b.1 : ℝ)|)).sum * B
  have hshort (a : ℤ × ℤ) (ha : a ∈ forcingPacketTerms long) :
      |(∑ j ∈ Finset.range short, X a j) - ∑ j ∈ Finset.range short, D a j| ≤ (short : ℝ) * E := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j ∈ Finset.range short, E :=
        Finset.sum_le_sum (fun j hj => forcing_list_weighted_error terms
          (fun b => (b.1 : ℝ)) (source a j) (termDrift a j) (fun b hb => hroot a ha j hj b hb))
      _ = _ := by simp [nsmul_eq_mul]
  have h := forcing_list_weighted_error (forcingPacketTerms long)
    (fun a => (a.1 : ℝ)) (fun a => ∑ j ∈ Finset.range short, X a j)
    (fun a => ∑ j ∈ Finset.range short, D a j) hshort
  rw [forcingPacketTerms_absolute_weight] at h
  have hE : E = (roster.map (fun a => |(a.weight : ℝ)| * (2 : ℝ) ^ a.outerWord.length)).sum * B := by
    dsimp [E, terms]
    rw [forcingRosterActualTerms_absolute_weight]
  rw [hE, ← mul_assoc] at h
  have hneg (a b : ℝ) : |-a - -b| = |a - b| := by
    rw [show -a - -b = -(a - b) by ring, abs_neg]
  rw [hneg]
  exact h

end Erdos269Proof

end

/- Inlined local module ForcingClockWordCurvature. -/
section



/-! Pass the signed word and its actual phase error to the curvature comparison. -/

namespace Erdos269Proof

theorem forcingPacketSign_mass {G : Type*} [AddCommGroup G] (shifts : List G) :
    (∑ d, |(forcingPacketSign shifts d : ℝ)|) = (2 : ℝ) ^ shifts.length := by
  rw [← List.sum_ofFn, ← forcingPacketTerms_absolute_weight shifts]
  exact congrArg List.sum (List.ofFn_getElem_eq_map (forcingPacketTerms shifts)
    (fun a => |(a.1 : ℝ)|))

theorem forcing_clock_copy_phase_controls {P : Finset ℕ} {ι E : Type*}
    [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hP : ∀ p ∈ P, p.Prime) (order : List P) (hnOrder : order.Nodup) (ref : P)
    (value : ι → P → ℤ) {word : List ι} (hn : word.Nodup)
    (gap : ι → P → ℝ) (spread : ι → ℝ) (chart : P → E →L[ℝ] ℝ)
    {L K : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hchart : ∀ p, ‖chart p‖ ≤ L)
    (hgap : ∀ j ∈ word, ∀ p, |gap j p| ≤ spread j)
    (hcost : ((order.map (fun p => (p, (0 : ℤ)))).toFinset.prod fun a => ((a.1 : ℕ) : ℝ)) +
      (order.map fun p : P => ((p : ℕ) : ℝ)).prod - 1 ≤ K)
    (d : Fin (forcingPacketTerms (word.map value)).length) :
    let selected := (forcingClockCopyAt value word d).selected
    let f (y : E) := forcingCentralPhaseModel order
      (fun a => (∑ j ∈ selected, gap j a.1) + chart a.1 y)
    Continuous f ∧ (∀ x y, |f x - f y| ≤ (K * L) * dist x y) ∧
      ∀ y, |f y| ≤ K * ((∑ j ∈ word.toFinset, spread j) + L * ‖y‖) := by
  intro selected f
  have hsub : selected ⊆ word.toFinset := (forcingClockCopyAt_spec value hn d).1
  have hcap : ∀ p, |∑ j ∈ selected, gap j p| ≤ ∑ j ∈ word.toFinset, spread j := by
    intro p
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun j hj => hgap j (List.mem_toFinset.mp (hsub hj)) p)).trans ?_)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j hj _ => (abs_nonneg _).trans (hgap j (List.mem_toFinset.mp hj) ref))
  apply forcingCentralPhaseModel_chart_controls hP order hnOrder
    (fun p => ∑ j ∈ selected, gap j p) chart hL hK ((abs_nonneg _).trans (hcap ref)) hchart hcap
  simpa only [List.map_map, Function.comp_def] using hcost

theorem forcing_clock_copy_order_model_error {P : Finset ℕ} {ι : Type*} [DecidableEq ι]
    (hP : ∀ p ∈ P, p.Prime) (order : List P) (ref : P)
    (value : ι → P → ℤ) {word : List ι} (hn : word.Nodup)
    (gap : ι → P → ℝ) (base : P → ℤ) (model : P → ℝ) (t : ℝ) {ε₀ : ℝ}
    (error : ι → ℝ)
    (hbase : ∀ p, |(base p : ℝ) * Real.log (p : ℕ) - t - model p| ≤ ε₀)
    (hgap : ∀ j ∈ word, ∀ p, |forcingClockRelativePhase ref (value j) p - gap j p| ≤ error j)
    (d : Fin (forcingPacketTerms (word.map value)).length) :
    let shift := forcingPacketShift (word.map value) d
    let selected := (forcingClockCopyAt value word d).selected
    let K := ((order.map (fun p => (p, (0 : ℤ)))).toFinset.prod fun a => ((a.1 : ℕ) : ℝ)) +
       (order.map (fun p : P => ((p : ℕ) : ℝ))).prod - 1
    |forcingCentralPhaseModel order (clockCopyOffset (base + shift) (t + forcingClockTime ref shift)) -
      forcingCentralPhaseModel order (fun a => (∑ j ∈ selected, gap j a.1) + model a.1)| ≤
        K * (ε₀ + ∑ j ∈ word.toFinset, error j) := by
  intro shift selected K
  have hbound (p : P) := forcing_clock_copy_model_offset_error ref value hn gap base model t error
    hbase hgap d p
  have hpos := (abs_nonneg _).trans (hbound ref)
  have h := forcingCentralPhaseModel_close hP order
    (clockCopyOffset (base + shift) (t + forcingClockTime ref shift))
    (fun a => (∑ j ∈ selected, gap j a.1) + model a.1) hpos
    (fun p => by simpa only [add_comm (model p)] using hbound p)
  simpa only [K, List.map_map, Function.comp_def] using h

theorem forcing_clock_copy_reference_range {P : Finset ℕ} {ι : Type*} [DecidableEq ι]
    (ref : P) (value : ι → P → ℤ) {word : List ι} (hn : word.Nodup)
    (height spread : ι → ℝ)
    (hheight : ∀ j ∈ word, ∀ p, |(value j p : ℝ)| ≤ height j)
    (hspread : ∀ j ∈ word, ∀ p, |forcingClockRelativePhase ref (value j) p| ≤ spread j)
    (d : Fin (forcingPacketTerms (word.map value)).length) {A Y T K M t : ℝ}
    (hM : |Real.log (ref : ℕ)| ≤ M) (ht : T / 2 ≤ t ∧ t ≤ T)
    (hleft : A + 1 + M * (∑ j ∈ word.toFinset, height j) < T / 2)
    (hright : T + M * (∑ j ∈ word.toFinset, height j) ≤ K * Y - A - 1) :
    let t' := t + forcingClockTime ref (forcingPacketShift (word.map value) d)
    A + 1 < t' ∧ t' ≤ K * Y - A - 1 := by
  intro t'
  have h := (forcing_clock_copy_height_spread ref value hn height spread hheight hspread d ref).1
  have hb : |forcingClockTime ref (forcingPacketShift (word.map value) d)| ≤
      M * (∑ j ∈ word.toFinset, height j) := by
    change |((forcingPacketShift (word.map value) d ref : ℤ) : ℝ) * Real.log (ref : ℕ)| ≤ _
    rw [mul_comm, abs_mul]
    exact mul_le_mul hM h (abs_nonneg _) ((abs_nonneg _).trans hM)
  exact ⟨by dsimp [t']; linarith only [hleft, ht.1, (abs_le.mp hb).1],
    by dsimp [t']; linarith only [hright, ht.2, (abs_le.mp hb).2]⟩

theorem forcing_base_height_of_clock_reference {P : Finset ℕ}
    (base : P → ℤ) {M ε cap t : ℝ} (hcap : 0 ≤ cap)
    (hperiod : ∀ p : P, 0 ≤ Real.log (p : ℕ) ∧ Real.log (p : ℕ) ≤ M)
    (hphase : ∀ p : P, |(base p : ℝ) * Real.log (p : ℕ) - t| ≤ ε)
    (hroom : cap * M + ε < t) :
    ∀ p : P, cap < (base p : ℝ) := by
  intro p
  by_contra! hp
  have h := mul_le_mul hp (hperiod p).2 (hperiod p).1 hcap
  linarith only [h, (abs_le.mp (hphase p)).1, hroom]

end Erdos269Proof

end

/- Inlined local module ForcingClockActualPacket. -/
section



/-! Actual noncentral words, live labels, and the central clock comparison for selected corners. -/
namespace Erdos269Proof

noncomputable def forcingClockWordPhase {P : Finset ℕ} {ι E : Type*}
    [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (order : List P) (value : ι → P → ℤ) (word : List ι)
    (gap : ι → P → ℝ) (chart : P → E →L[ℝ] ℝ)
    (d : Fin (forcingPacketTerms (word.map value)).length) (y : E) : ℝ :=
  forcingCentralPhaseModel order
    (fun a => (∑ j ∈ (forcingClockCopyAt value word d).selected, gap j a.1) + chart a.1 y)

theorem forcing_actual_clock_packet_of_corners {P : Finset ℕ} {ι I E : Type*}
    [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hP : ∀ p ∈ P, p.Prime) (ref : P) (order : List P)
    {Y B ℓ D c κ M T V : ℝ} (hℓ : 0 < ℓ)
    (hperiod : ∀ p : P, ℓ ≤ Real.log (p : ℕ) ∧ Real.log (p : ℕ) ≤ M)
    (hsep : PrimeLogSeparation (fun p : P => (p : ℕ)) c κ)
    (setup : ForcingClockPreband P ref Y B ℓ D c κ)
    (value : ι → P → ℤ) (word : List ι) (hn : word.Nodup)
    (height spread error : ι → ℝ) (gap : ι → P → ℝ) (chart : P → E →L[ℝ] ℝ)
    (hheight : ∀ j ∈ word, ∀ p, |(value j p : ℝ)| ≤ height j)
    (hspread : ∀ j ∈ word, ∀ p, |forcingClockRelativePhase ref (value j) p| ≤ spread j)
    (herror : ∀ j ∈ word, ∀ p, |forcingClockRelativePhase ref (value j) p - gap j p| ≤ error j)
    (base : I → P → ℤ) (time : I → ℝ) (y : I → E)
    {εbase εchart : ℝ} (ht : ∀ i, T / 2 ≤ time i ∧ time i ≤ T)
    (hbase : ∀ i p, |(base i p : ℝ) * Real.log (p : ℕ) - time i| ≤ εbase)
    (hmodel : ∀ i p, |(base i p : ℝ) * Real.log (p : ℕ) - time i - chart p (y i)| ≤ εchart)
    (hbudget : εbase + (∑ j ∈ word.toFinset, spread j) ≤ (Real.log Y) ^ (-D))
    (hheightRoom : ((⌈(B * Real.log Y + 2) / ℓ⌉₊ : ℕ) +
      (∑ j ∈ word.toFinset, height j)) * M + εbase < T / 2)
    (hleftRoom : B * Real.log Y + 1 + M * (∑ j ∈ word.toFinset, height j) < T / 2)
    (hrightRoom : T + M * (∑ j ∈ word.toFinset, height j) ≤ V * Y - B * Real.log Y - 1)
    {phaseError : ℝ}
    (hphaseError :
      (((order.map (fun p => (p, (0 : ℤ)))).toFinset.prod fun a => ((a.1 : ℕ) : ℝ)) +
        (order.map (fun p : P => ((p : ℕ) : ℝ))).prod - 1) *
          (εchart + ∑ j ∈ word.toFinset, error j) ≤ phaseError) :
    let Copies := Fin (forcingPacketTerms (word.map value)).length
    let A := B * Real.log Y
    let ε := (Real.log Y) ^ (-D)
    let H := ⌈(A + 2) / ℓ⌉₊
    let center (i : I × Copies) := base i.1 + forcingPacketShift (word.map value) i.2
    let reference (i : I × Copies) := time i.1 +
      forcingClockTime ref (forcingPacketShift (word.map value) i.2)
    ∃ packet : NoncentralClockPacket P reference center H A (2 * ε) ε,
      packet.leftCut = setup.cuts.left ∧ packet.rightCut = setup.cuts.right ∧
      (∀ i, A + 1 < reference i) ∧ (∀ i, reference i + A + 1 ≤ V * Y) ∧
      (∀ i p, (H : ℤ) < center i p) ∧
      (∀ i p, |clockCopyOffset (center i) (reference i) (p, 0)| ≤ ε) ∧
      (∀ i d, |forcingCentralPhaseModel order (clockCopyOffset (center (i, d)) (reference (i, d))) -
        forcingClockWordPhase order value word gap chart d (y i)| ≤ phaseError) ∧
      (∀ a ∈ clockOffsetRoster P H, ∀ i, 0 ≤ center i a.1 + a.2) := by
  intro Copies A ε H center reference
  have hheight₀ : 0 ≤ ∑ j ∈ word.toFinset, height j := Finset.sum_nonneg
    (fun j hj => (abs_nonneg _).trans (hheight j (List.mem_toFinset.mp hj) ref))
  have hbaseHeight (i : I) : ∀ p, (H : ℝ) + (∑ j ∈ word.toFinset, height j) < (base i p : ℝ) :=
    forcing_base_height_of_clock_reference (base i) (add_nonneg (Nat.cast_nonneg _) hheight₀)
      (fun p => ⟨hℓ.le.trans (hperiod p).1, (hperiod p).2⟩) (hbase i) (hheightRoom.trans_le (ht i).1)
  have hrange (i : I × Copies) : A + 1 < reference i ∧ reference i ≤ V * Y - A - 1 :=
    forcing_clock_copy_reference_range ref value hn height spread hheight hspread i.2
      (by rw [abs_of_pos (hℓ.trans_le (hperiod ref).1)]; exact (hperiod ref).2)
      (ht i.1) hleftRoom hrightRoom
  have hcenter (i : I × Copies) (p : P) : (H : ℤ) < center i p := by
    have h := (forcing_clock_copy_height_spread ref value hn height spread hheight hspread i.2 p).1
    suffices (H : ℝ) < (center i p : ℝ) from by exact_mod_cast this
    simp only [center, Pi.add_apply, Int.cast_add]
    linarith only [(abs_le.mp h).1, hbaseHeight i.1 p]
  have hoffset (i : I × Copies) (p : P) : |clockCopyOffset (center i) (reference i) (p, 0)| ≤ ε := by
    change |clockCopyOffset (base i.1 + _) (time i.1 + _) (p, 0)| ≤ ε
    rw [forcing_copied_clock_offset]
    exact (abs_add_le _ _).trans ((add_le_add (hbase i.1 p)
      (forcing_clock_copy_height_spread ref value hn height spread hheight hspread i.2 p).2).trans hbudget)
  have he : 0 < ε := setup.tolerance_pos
  have hgap : 3 * ε < bareClockGap c κ H := setup.separation
  obtain ⟨packet, hl, hr⟩ := ForcingClockCuts.actual_words hP ref.property setup.cuts hsep
    setup.H_pos he.le (by linarith only [he]) (by linarith only [hgap]) setup.middle_le_buffer
    hℓ (fun p => (hperiod p).1) setup.aperture reference center hcenter
    (fun i p => by simpa only [clockCopyOffset, add_zero] using hoffset i p)
  refine ⟨packet, hl, hr, fun i => (hrange i).1, fun i => by linarith only [(hrange i).2],
    hcenter, hoffset, ?_, ?_⟩
  · intro i d
    exact (forcing_clock_copy_order_model_error hP order ref value hn gap (base i)
      (fun p => chart p (y i)) (time i) error (hmodel i) herror d).trans hphaseError
  · intro a ha i
    have habs := (abs_le.mp (mem_clockOffsetRoster.mp ha)).1
    have ha' : -(H : ℤ) ≤ a.2 := by exact_mod_cast habs
    have hi := hcenter i a.1
    omega

end Erdos269Proof

end

/- Inlined local module OrdinaryWallGraphBase. -/
section



/-! The kernel of a transverse linear form is a graph over the first factor. -/

namespace Erdos269Proof

section Graph

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def transverseWallSlope (split : P ≃L[ℝ] E × ℝ) (L : P →L[ℝ] ℝ) : ℝ :=
  L (split.symm (0, 1))

noncomputable def transverseWallOffset (split : P ≃L[ℝ] E × ℝ) (L : P →L[ℝ] ℝ) :
    E →L[ℝ] ℝ :=
  L.comp (split.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E ℝ))

theorem transverseWall_eval (split : P ≃L[ℝ] E × ℝ) (L : P →L[ℝ] ℝ)
    (y : E) (t : ℝ) :
    L (split.symm (y, t)) = transverseWallSlope split L * t + transverseWallOffset split L y := by
  have he : (y, t) = (y, (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) := by simp
  rw [he, map_add, map_smul, map_add, map_smul]
  change L (split.symm (y, 0)) + t * L (split.symm (0, 1)) =
    L (split.symm (0, 1)) * t + L (split.symm (y, 0))
  ring

noncomputable def transverseWallGraph (split : P ≃L[ℝ] E × ℝ) (L : P →L[ℝ] ℝ) :
    E →L[ℝ] ℝ :=
  (-(transverseWallSlope split L)⁻¹) • transverseWallOffset split L

theorem transverseWallGraph_sub (split : P ≃L[ℝ] E × ℝ) (L M : P →L[ℝ] ℝ) :
    transverseWallGraph split (L - M) =
      (transverseWallSlope split L - transverseWallSlope split M)⁻¹ •
        (transverseWallOffset split M - transverseWallOffset split L) := by
  ext y
  change (-((L - M) (split.symm (0, 1)))⁻¹) * (L - M) (split.symm (y, 0)) =
    (L (split.symm (0, 1)) - M (split.symm (0, 1)))⁻¹ *
      (M (split.symm (y, 0)) - L (split.symm (y, 0)))
  simp only [sub_apply]
  ring

theorem transverseWall_eq_zero_iff_graph (split : P ≃L[ℝ] E × ℝ) (L : P →L[ℝ] ℝ)
    (hL : transverseWallSlope split L ≠ 0) (y : E) (t : ℝ) :
    L (split.symm (y, t)) = 0 ↔ t = transverseWallGraph split L y := by
  rw [transverseWall_eval]
  let a := transverseWallSlope split L
  let b := transverseWallOffset split L y
  change a * t + b = 0 ↔ t = (-a⁻¹) * b
  have he : (-a⁻¹) * b = (-b) / a := by rw [div_eq_mul_inv]; ring
  rw [he, eq_div_iff hL]
  constructor <;> intro h <;> linarith only [h]

theorem transverseWall_kernel_graph (split : P ≃L[ℝ] E × ℝ) (L : P →L[ℝ] ℝ)
    (hL : transverseWallSlope split L ≠ 0) (x : L.ker) :
    (split x).2 = transverseWallGraph split L (split x).1 := by
  apply (transverseWall_eq_zero_iff_graph split L hL _ _).mp
  have h := L.mem_ker.mp x.property
  simpa using h

/-- Projection to the first coordinate identifies a transverse kernel with its graph base. -/
noncomputable def transverseWallBaseEquiv [FiniteDimensional ℝ P]
    (split : P ≃L[ℝ] E × ℝ) (L : P →L[ℝ] ℝ)
    (hL : transverseWallSlope split L ≠ 0) : L.ker ≃L[ℝ] E := by
  let f : L.ker →ₗ[ℝ] E := (LinearMap.fst ℝ E ℝ).comp
    (split.toLinearEquiv.toLinearMap.comp L.ker.subtype)
  refine (LinearEquiv.ofBijective f ⟨?_, ?_⟩).toContinuousLinearEquiv
  · intro x y h
    apply Subtype.ext
    apply split.injective
    apply Prod.ext
    · exact h
    · exact (transverseWall_kernel_graph split L hL x).trans
        ((congrArg (transverseWallGraph split L) h).trans (transverseWall_kernel_graph split L hL y).symm)
  · intro y
    let x : P := split.symm (y, transverseWallGraph split L y)
    have hx : x ∈ L.ker := LinearMap.mem_ker.mpr
      ((transverseWall_eq_zero_iff_graph split L hL _ _).mpr rfl)
    refine ⟨⟨x, hx⟩, ?_⟩
    change (split x).1 = y
    simp [x]

theorem transverseWallBaseEquiv_apply [FiniteDimensional ℝ P]
    (split : P ≃L[ℝ] E × ℝ) (L : P →L[ℝ] ℝ)
    (hL : transverseWallSlope split L ≠ 0) (x : L.ker) :
    transverseWallBaseEquiv split L hL x = (split x).1 := rfl

theorem transverseWallBaseEquiv_graph [FiniteDimensional ℝ P]
    (split : P ≃L[ℝ] E × ℝ) (L : P →L[ℝ] ℝ)
    (hL : transverseWallSlope split L ≠ 0) (x : L.ker) :
    split x = (transverseWallBaseEquiv split L hL x,
      transverseWallGraph split L (transverseWallBaseEquiv split L hL x)) := by
  exact Prod.ext rfl (transverseWall_kernel_graph split L hL x)

theorem transverseWallBaseEquiv_symm_graph [FiniteDimensional ℝ P]
    (split : P ≃L[ℝ] E × ℝ) (L : P →L[ℝ] ℝ)
    (hL : transverseWallSlope split L ≠ 0) (y : E) :
    split ((transverseWallBaseEquiv split L hL).symm y : P) =
      (y, transverseWallGraph split L y) := by
  rw [transverseWallBaseEquiv_graph split L hL, ContinuousLinearEquiv.apply_symm_apply]

end Graph

end Erdos269Proof

end

/- Inlined local module OrdinaryWallSlice. -/
section


/-! Rational coordinate slices of the equality walls in phase space. -/

namespace Erdos269Proof

noncomputable def clockWallReferenceProjection {r : ℕ}
    (u : EuclideanSpace ℝ (Fin r)) (i : Fin r) :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
  LinearMap.id - (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) i).smulRight ((u i)⁻¹ • u)

theorem clockWallReferenceProjection_apply {r : ℕ} (u x : EuclideanSpace ℝ (Fin r)) (i : Fin r) :
    clockWallReferenceProjection u i x = x - (x i / u i) • u := by
  change x - (x i) • ((u i)⁻¹ • u) = _
  rw [smul_smul, div_eq_mul_inv]

theorem clockWallReferenceProjection_direction {r : ℕ} (u : EuclideanSpace ℝ (Fin r))
    (i : Fin r) (hi : u i ≠ 0) : clockWallReferenceProjection u i u = 0 := by
  rw [clockWallReferenceProjection_apply, div_self hi, one_smul, sub_self]

theorem clockWallReferenceProjection_translate {r : ℕ} (u x : EuclideanSpace ℝ (Fin r))
    (i : Fin r) (hi : u i ≠ 0) (t : ℝ) :
    clockWallReferenceProjection u i (x + t • u) = clockWallReferenceProjection u i x := by
  rw [map_add, map_smul, clockWallReferenceProjection_direction u i hi, smul_zero, add_zero]

theorem clockWallReferenceProjection_norm {r : ℕ} (u x : EuclideanSpace ℝ (Fin r)) (i : Fin r) :
    ‖clockWallReferenceProjection u i x‖ ≤ (1 + ‖u‖ / |u i|) * ‖x‖ := by
  rw [clockWallReferenceProjection_apply]
  calc
    _ ≤ ‖x‖ + ‖(x i / u i) • u‖ := norm_sub_le _ _
    _ = ‖x‖ + (|x i| / |u i|) * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_div]
    _ ≤ ‖x‖ + (‖x‖ / |u i|) * ‖u‖ := by
      have h := PiLp.norm_apply_le x i
      rw [Real.norm_eq_abs] at h
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right h (abs_nonneg _)) (norm_nonneg _))
    _ = _ := by ring

/-- Each phase on an equality wall has one representative in the two-coordinate-zero slice. -/
theorem clock_wall_unique_slice {r : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {u x : EuclideanSpace ℝ (Fin r)} (hu : u ∈ W) (hx : x ∈ W)
    {i j : Fin r} (hi : u i ≠ 0) (hj : u j ≠ 0) (hwall : x i / u i = x j / u j) :
    ∃! y : EuclideanSpace ℝ (Fin r), y ∈ W ∧ y i = 0 ∧ y j = 0 ∧
      ∃ t : ℝ, x = y + t • u := by
  let y := clockWallReferenceProjection u i x
  have hy : y = x - (x i / u i) • u := clockWallReferenceProjection_apply u x i
  have hyW : y ∈ W := hy.symm ▸ W.sub_mem hx (W.smul_mem _ hu)
  have hyi : y i = 0 := by
    rw [hy]
    change x i - (x i / u i) * u i = 0
    rw [div_mul_cancel₀ _ hi, sub_self]
  have hyj : y j = 0 := by
    rw [hy]
    change x j - (x i / u i) * u j = 0
    rw [hwall, div_mul_cancel₀ _ hj, sub_self]
  refine ⟨y, ⟨hyW, hyi, hyj, x i / u i, ?_⟩, ?_⟩
  · rw [hy, sub_add_cancel]
  · rintro z ⟨_, hzi, _, t, ht⟩
    have hzi' : clockWallReferenceProjection u i z = z := by
      rw [clockWallReferenceProjection_apply, hzi, zero_div, zero_smul, sub_zero]
    change z = clockWallReferenceProjection u i x
    rw [ht, clockWallReferenceProjection_translate u z i hi, hzi']

theorem ordinary_wall_ray_zero_iff {r : ℕ} {p : Fin r → ℕ} {u : Fin r → ℝ}
    {c κ B δ m : ℝ} (hsep : PrimeLogSeparation p c κ) (hc : 0 < c) (hB : 1 ≤ B) (hm : 0 < m)
    (hu : ∀ i, m ≤ u i) (hv : ∀ i, m ≤ spectralReciprocals p i)
    (hnear : ∀ i, |u i - spectralReciprocals p i| ≤ δ)
    (hbudget : 2 * B * (δ / m ^ 2) ≤ c * B ^ (-κ) / 2)
    {i j : Fin r} (hij : i ≠ j) {a b : ℤ} (ha : |(a : ℝ)| ≤ B) (hb : |(b : ℝ)| ≤ B) :
    (a : ℝ) / u i - (b : ℝ) / u j = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    by_contra hne
    have hab : a ≠ 0 ∨ b ≠ 0 := by tauto
    have hlow := ordinary_wall_ray_separation hsep hB hm hu hv hnear hbudget hij hab ha hb
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, h, abs_zero] at hlow
    have hBpos : 0 < B := by linarith
    have hpos : 0 < c * B ^ (-κ) / 2 :=
      half_pos (mul_pos hc (Real.rpow_pos_of_pos hBpos _))
    exact hpos.not_ge hlow
  · rintro ⟨rfl, rfl⟩
    simp

end Erdos269Proof


end

/- Inlined local module OrdinaryWallPullingFiber. -/
section


/-! Lexicographically maximal coefficients in the compact fibers of a pointed ray family. -/

namespace Erdos269Proof

open Set

theorem exists_first_coefficient_difference {n : ℕ} {a b : Fin n → ℝ}
    (h : a ≠ b) :
    ∃ i : Fin n, a i ≠ b i ∧ ∀ j : Fin n, j < i → a j = b j := by
  classical
  let S := Finset.univ.filter (fun i : Fin n => a i ≠ b i)
  have hn : S.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by by_contra! h'; exact h (funext h')
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image Fin.val hn
  refine ⟨i, (Finset.mem_filter.mp hi).2, fun j hj => ?_⟩
  by_contra hj'
  exact (not_le_of_gt hj) (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩))

def PullingMaximal {n : ℕ} (c : Fin n → ℝ) (F : Set (Fin n → ℝ)) : Prop :=
  c ∈ F ∧ ∀ b ∈ F, ∀ i, (∀ j : Fin n, j < i → c j = b j) → b i ≤ c i

theorem PullingMaximal.eq {n : ℕ} {F : Set (Fin n → ℝ)} {a b : Fin n → ℝ}
    (ha : PullingMaximal a F) (hb : PullingMaximal b F) : a = b := by
  by_contra hne
  obtain ⟨i, hi, hprev⟩ := exists_first_coefficient_difference hne
  exact hi (le_antisymm (hb.2 a ha.1 i (fun j hj => (hprev j hj).symm))
    (ha.2 b hb.1 i hprev))

theorem exists_pullingMaximal {n : ℕ} {F : Set (Fin n → ℝ)} (hc : IsCompact F) (hn : F.Nonempty) :
    ∃ c, PullingMaximal c F := by
  have H (k : ℕ) (hk : k ≤ n) : ∃ c ∈ F, ∀ b ∈ F, ∀ i : Fin n, i.val < k →
      (∀ j : Fin n, j < i → c j = b j) → b i ≤ c i := by
    induction k with
    | zero =>
      obtain ⟨c, hmem⟩ := hn
      exact ⟨c, hmem, fun _ _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨a, ha, hmax⟩ := ih (by omega)
      let T := F ∩ ⋂ j : Fin k, {b : Fin n → ℝ | b (Fin.castLE (by omega) j) =
        a (Fin.castLE (by omega) j)}
      have hT : IsCompact T := hc.inter_right (isClosed_iInter (fun j =>
        isClosed_eq (continuous_apply (Fin.castLE (by omega) j)) continuous_const))
      have hTne : T.Nonempty := ⟨a, ha, Set.mem_iInter.mpr (fun _ => rfl)⟩
      let i₀ : Fin n := ⟨k, by omega⟩
      obtain ⟨c, hcT, hcoord⟩ := hT.exists_isMaxOn hTne (continuous_apply i₀).continuousOn
      have hcp (j : Fin n) (hj : j.val < k) : c j = a j :=
        Set.mem_iInter.mp hcT.2 ⟨j.val, hj⟩
      refine ⟨c, hcT.1, fun b hb i hi hprev => ?_⟩
      by_cases hilt : i.val < k
      · rw [hcp i hilt]
        exact hmax b hb i hilt (fun j hj => (hcp j (by omega)).symm.trans (hprev j hj))
      · have hi₀ : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
        have hbT : b ∈ T := ⟨hb, Set.mem_iInter.mpr (fun j =>
          (hprev (Fin.castLE (by omega) j) (by change j.val < i.val; omega)).symm.trans
            (hcp (Fin.castLE (by omega) j) j.isLt))⟩
        rw [hi₀]
        exact hcoord hbT
  obtain ⟨c, hmem, hmax⟩ := H n le_rfl
  exact ⟨c, hmem, fun b hb i => hmax b hb i i.isLt⟩

section Rays

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def pullingExpansion (ray : Fin n → V) (c : Fin n → ℝ) : V := ∑ i, c i • ray i

def pullingFiber (ray : Fin n → V) (x : V) : Set (Fin n → ℝ) :=
  {c | (∀ i, 0 ≤ c i) ∧ pullingExpansion ray c = x}

noncomputable def pullingSupport (c : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => 0 < c i)

theorem mem_pullingSupport (c : Fin n → ℝ) (i : Fin n) :
    i ∈ pullingSupport c ↔ 0 < c i := by simp [pullingSupport]

theorem pullingExpansion_add_smul (ray : Fin n → V) (c d : Fin n → ℝ) (ε : ℝ) :
    pullingExpansion ray (c + ε • d) =
      pullingExpansion ray c + ε • pullingExpansion ray d := by
  simp [pullingExpansion, add_smul, smul_smul, Finset.sum_add_distrib, Finset.smul_sum]

theorem pullingExpansion_sub (ray : Fin n → V) (c d : Fin n → ℝ) :
    pullingExpansion ray (c - d) = pullingExpansion ray c - pullingExpansion ray d := by
  simp [pullingExpansion, sub_smul, Finset.sum_sub_distrib]

theorem pullingFiber_isCompact (ray : Fin n → V) (ℓ : V →ₗ[ℝ] ℝ)
    (hℓ : ∀ i, 0 < ℓ (ray i)) (x : V) :
    IsCompact (pullingFiber ray x) := by
  let B : Set (Fin n → ℝ) := (Set.univ : Set (Fin n)).pi
    (fun i => Set.Icc 0 (ℓ x / ℓ (ray i)))
  have hB : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
  apply hB.of_isClosed_subset
  · have hsum : Continuous (pullingExpansion ray) := by unfold pullingExpansion; fun_prop
    have hnn : IsClosed {c : Fin n → ℝ | ∀ i, 0 ≤ c i} := by
      rw [show {c : Fin n → ℝ | ∀ i, 0 ≤ c i} = ⋂ i, {c : Fin n → ℝ | 0 ≤ c i} by
        ext c; simp]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    exact hnn.inter (isClosed_eq hsum continuous_const)
  · intro c hc i _
    have hf : ℓ x = ∑ j, c j * ℓ (ray j) := by
      rw [← hc.2, pullingExpansion, map_sum]
      simp only [map_smul, smul_eq_mul]
    have hi : c i * ℓ (ray i) ≤ ℓ x := by
      rw [hf]
      exact Finset.single_le_sum (f := fun j => c j * ℓ (ray j))
        (fun j _ => mul_nonneg (hc.1 j) (hℓ j).le) (Finset.mem_univ i)
    exact ⟨hc.1 i, (le_div_iff₀ (hℓ i)).mpr hi⟩

end Rays

end Erdos269Proof


end

/- Inlined local module OrdinaryWallPullingSupports. -/
section


/-! Independent supports and stability under shrinking a support in pulling subdivision. -/

namespace Erdos269Proof

private theorem exists_nonnegative_coefficient_step {n : ℕ} (c d : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, c i = 0 → 0 ≤ d i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, 0 ≤ c i + ε * d i := by
  by_cases hne : Nonempty (Fin n)
  · let : Nonempty (Fin n) := hne
    let f (i : Fin n) : ℝ := if c i = 0 then 1 else c i / (1 + |d i|)
    have hp (i : Fin n) : 0 < f i := by
      by_cases h : c i = 0
      · simp [f, h]
      · simpa [f, h] using (div_pos (lt_of_le_of_ne (hc i) (Ne.symm h))
          (show 0 < 1 + |d i| by positivity))
    obtain ⟨k, _, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    refine ⟨f k, hp k, fun i => ?_⟩
    by_cases h : c i = 0
    · rw [h, zero_add]
      exact mul_nonneg (hp k).le (hd i h)
    · have hk := hmin i (Finset.mem_univ i)
      have hk' : f k ≤ c i / (1 + |d i|) := by simpa [f, h] using hk
      have hh := (le_div_iff₀ (show 0 < 1 + |d i| by positivity)).mp hk'
      have hneg := mul_le_mul_of_nonneg_left (neg_abs_le (d i)) (hp k).le
      linarith [hp k]
  · exact ⟨1, zero_lt_one, fun i => (hne ⟨i⟩).elim⟩

theorem pulling_coefficients_eq_zero_outside {n : ℕ} {c : Fin n → ℝ} {S : Finset (Fin n)}
    (hc : ∀ i, 0 ≤ c i) (hS : pullingSupport c ⊆ S) {i : Fin n} (hi : i ∉ S) : c i = 0 := by
  apply le_antisymm _ (hc i)
  exact le_of_not_gt (fun h => hi (hS ((mem_pullingSupport c i).mpr h)))

theorem pulling_support_subset_of_eq_zero_outside {n : ℕ} {c : Fin n → ℝ} {S : Finset (Fin n)}
    (hc : ∀ i ∉ S, c i = 0) : pullingSupport c ⊆ S := by
  intro i hi
  by_contra h
  exact (ne_of_gt ((mem_pullingSupport c i).mp hi)) (hc i h)

section Rays

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem pullingExpansion_restrict (ray : Fin n → V) (S : Finset (Fin n)) (c : Fin n → ℝ)
    (hc : ∀ i ∉ S, c i = 0) :
    pullingExpansion ray c = ∑ i : S, c i • ray i := by
  calc
    pullingExpansion ray c = ∑ i ∈ S, c i • ray i := by
      unfold pullingExpansion
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hi
      rw [hc i hi, zero_smul]
    _ = ∑ i : S, c i • ray i :=
      Finset.sum_subtype (p := fun i : Fin n => i ∈ S) S (fun _ => Iff.rfl)
        (fun j => c j • ray j)

private theorem pullingMaximal_no_supported_relation
    (ray : Fin n → V) {x : V} {c : Fin n → ℝ}
    (hc : PullingMaximal c (pullingFiber ray x))
    (d : Fin n → ℝ) (hd : ∀ i, c i = 0 → d i = 0)
    (hz : pullingExpansion ray d = 0) : d = 0 := by
  by_contra hd0
  obtain ⟨i, hi, hpref⟩ := exists_first_coefficient_difference hd0
  let s : ℝ := if 0 < d i then 1 else -1
  let e : Fin n → ℝ := s • d
  have hei : 0 < e i := by
    change 0 < s * d i
    have hi' : d i ≠ 0 := hi
    rcases lt_or_gt_of_ne hi' with h | h
    · simp [s, h, not_lt_of_gt h]
    · simp [s, h]
  have he0 (j : Fin n) (hj : c j = 0) : 0 ≤ e j := by
    change 0 ≤ s * d j
    rw [hd j hj, mul_zero]
  have hesum : pullingExpansion ray e = 0 := by
    simp [e, pullingExpansion, Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum,
      show (∑ j, d j • ray j) = 0 from hz]
  obtain ⟨ε, hε, hnn⟩ := exists_nonnegative_coefficient_step c e hc.1.1 he0
  let b := c + ε • e
  have hb : b ∈ pullingFiber ray x := by
    refine ⟨hnn, ?_⟩
    dsimp [b]
    rw [pullingExpansion_add_smul, hesum, smul_zero, add_zero]
    exact hc.1.2
  have hprev (j : Fin n) (hj : j < i) : c j = b j := by
    change c j = c j + ε * (s * d j)
    rw [hpref j hj, Pi.zero_apply, mul_zero, mul_zero, add_zero]
  have h := hc.2 b hb i hprev
  change c i + ε * e i ≤ c i at h
  linarith [mul_pos hε hei]

theorem pullingMaximal_support_linearIndependent (ray : Fin n → V) {x : V} {c : Fin n → ℝ}
    (hc : PullingMaximal c (pullingFiber ray x)) :
    LinearIndependent ℝ (fun i : pullingSupport c => ray i) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  let S := pullingSupport c
  let d (j : Fin n) := if hj : j ∈ S then a ⟨j, hj⟩ else 0
  have hd (j : Fin n) (hj : c j = 0) : d j = 0 := by simp [d, S, mem_pullingSupport, hj]
  have hdS (j : Fin n) (hj : j ∉ S) : d j = 0 := by simp [d, hj]
  have hzero : pullingExpansion ray d = 0 := by
    rw [pullingExpansion_restrict ray S d hdS]
    simpa only [d, dite_eq_left, Subtype.property] using ha
  have hz : d = 0 := pullingMaximal_no_supported_relation ray hc d hd hzero
  have hh : d i.val = 0 := congrFun hz i.val
  have hi : i.val ∈ S := i.property
  simpa only [d, dite_eq_left hi] using hh

/-- Once a support occurs in the pulling order, all nonnegative coefficients on that support
are maximal for their own fibers. -/
theorem pullingMaximal_of_support_subset (ray : Fin n → V) {x y : V} {c b : Fin n → ℝ}
    (hc : PullingMaximal c (pullingFiber ray x))
    (hb : b ∈ pullingFiber ray y) (hs : pullingSupport b ⊆ pullingSupport c) :
    PullingMaximal b (pullingFiber ray y) := by
  refine ⟨hb, fun a ha i hprev => ?_⟩
  by_contra! hbad
  let d := a - b
  have hdz (j : Fin n) (hj : c j = 0) : 0 ≤ d j := by
    have hbz : b j = 0 := pulling_coefficients_eq_zero_outside hb.1 hs
      (fun h => by have := (mem_pullingSupport c j).mp h; linarith)
    change 0 ≤ a j - b j
    rw [hbz, sub_zero]
    exact ha.1 j
  obtain ⟨ε, hε, hnn⟩ := exists_nonnegative_coefficient_step c d hc.1.1 hdz
  let e := c + ε • d
  have he : e ∈ pullingFiber ray x := by
    refine ⟨hnn, ?_⟩
    dsimp [e, d]
    rw [pullingExpansion_add_smul, pullingExpansion_sub, ha.2, hb.2, sub_self, smul_zero, add_zero]
    exact hc.1.2
  have heb (j : Fin n) (hj : j < i) : c j = e j := by
    change c j = c j + ε * (a j - b j)
    rw [← hprev j hj, sub_self, mul_zero, add_zero]
  have ht := hc.2 e he i heb
  change c i + ε * (a i - b i) ≤ c i at ht
  linarith [mul_pos hε (sub_pos.mpr hbad)]

end Rays

end Erdos269Proof



end

/- Inlined local module OrdinaryWallPullingSubdivision. -/
section



/-! Pulling subdivision of a finite cone by the independent supports of optimal coefficients. -/

namespace Erdos269Proof

open Set

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def pullingFaceCone (ray : Fin n → V) (S : Finset (Fin n)) : PointedCone ℝ V :=
  PointedCone.hull ℝ (Set.range (fun i : S => ray i))

theorem mem_pullingFaceCone_iff (ray : Fin n → V) (S : Finset (Fin n)) (x : V) :
    x ∈ pullingFaceCone ray S ↔
      ∃ c ∈ pullingFiber ray x, pullingSupport c ⊆ S := by
  classical
  change x ∈ Submodule.span (Nonneg ℝ) (Set.range (fun i : S => ray i)) ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)]
  constructor
  · rintro ⟨a, ha⟩
    let c (i : Fin n) : ℝ := if hi : i ∈ S then (a ⟨i, hi⟩ : ℝ) else 0
    have hzero (i : Fin n) (hi : i ∉ S) : c i = 0 := by simp [c, hi]
    refine ⟨c, ⟨fun i => ?_, ?_⟩, pulling_support_subset_of_eq_zero_outside hzero⟩
    · by_cases hi : i ∈ S
      · simpa [c, hi] using (a ⟨i, hi⟩).property
      · simp [c, hi]
    · rw [pullingExpansion_restrict ray S c hzero]
      calc
        _ = ∑ i : S, a i • ray i := by
          apply Finset.sum_congr rfl
          intro i _
          have hi : i.val ∈ S := i.property
          simp only [c, dite_eq_left hi]
          rfl
        _ = x := ha
  · rintro ⟨c, hc, hs⟩
    refine ⟨fun i : S => ⟨c i, hc.1 i⟩, ?_⟩
    have hsum := pullingExpansion_restrict ray S c
      (fun i hi => pulling_coefficients_eq_zero_outside hc.1 hs hi)
    exact hsum.symm.trans hc.2

theorem pullingFaceCone_mono (ray : Fin n → V) {S T : Finset (Fin n)} (h : S ⊆ T) :
    pullingFaceCone ray S ≤ pullingFaceCone ray T := by
  intro x hx
  obtain ⟨c, hc, hs⟩ := (mem_pullingFaceCone_iff ray S x).mp hx
  exact (mem_pullingFaceCone_iff ray T x).mpr ⟨c, hc, hs.trans h⟩

open scoped Classical in
noncomputable def pullingFaces (ray : Fin n → V) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter
    (fun S => ∃ (x : V) (c : Fin n → ℝ), PullingMaximal c (pullingFiber ray x) ∧ pullingSupport c = S)

theorem mem_pullingFaces_iff (ray : Fin n → V) (S : Finset (Fin n)) :
    S ∈ pullingFaces ray ↔
      ∃ (x : V) (c : Fin n → ℝ), PullingMaximal c (pullingFiber ray x) ∧ pullingSupport c = S := by
  classical
  simp [pullingFaces]

theorem pullingFaces_card_le (ray : Fin n → V) : (pullingFaces ray).card ≤ 2 ^ n := by
  classical
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem pullingFaces_linearIndependent (ray : Fin n → V) {S : Finset (Fin n)}
    (hS : S ∈ pullingFaces ray) : LinearIndependent ℝ (fun i : S => ray i) := by
  obtain ⟨x, c, hc, rfl⟩ := (mem_pullingFaces_iff ray S).mp hS
  exact pullingMaximal_support_linearIndependent ray hc

theorem pullingFaces_fiber_maximal (ray : Fin n → V) {S : Finset (Fin n)}
    (hS : S ∈ pullingFaces ray) {x : V} {c : Fin n → ℝ}
    (hc : c ∈ pullingFiber ray x) (hs : pullingSupport c ⊆ S) :
    PullingMaximal c (pullingFiber ray x) := by
  obtain ⟨y, b, hb, hsup⟩ := (mem_pullingFaces_iff ray S).mp hS
  exact pullingMaximal_of_support_subset ray hb hc (by rwa [hsup])

theorem pullingFaces_down_closed (ray : Fin n → V) {S T : Finset (Fin n)}
    (hS : S ∈ pullingFaces ray) (hT : T ⊆ S) : T ∈ pullingFaces ray := by
  let c (i : Fin n) : ℝ := if i ∈ T then 1 else 0
  have hc : c ∈ pullingFiber ray (pullingExpansion ray c) := by
    refine ⟨fun i => ?_, rfl⟩
    simp only [c]
    split_ifs <;> norm_num
  have hs : pullingSupport c = T := by
    ext i
    rw [mem_pullingSupport]
    by_cases hi : i ∈ T <;> simp [c, hi]
  exact (mem_pullingFaces_iff ray T).mpr
    ⟨_, c, pullingFaces_fiber_maximal ray hS hc (by rwa [hs]), hs⟩

/-- The pulling cones cover the entire finitely generated cone. -/
theorem pullingFaces_cover (ray : Fin n → V) (ℓ : V →ₗ[ℝ] ℝ)
    (hℓ : ∀ i, 0 < ℓ (ray i)) :
    (PointedCone.hull ℝ (Set.range ray) : Set V) =
      ⋃ S ∈ pullingFaces ray, (pullingFaceCone ray S : Set V) := by
  classical
  have htotal : pullingFaceCone ray Finset.univ = PointedCone.hull ℝ (Set.range ray) := by
    unfold pullingFaceCone
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i, Finset.mem_univ _⟩, rfl⟩
  rw [← htotal]
  ext x
  simp only [Set.mem_iUnion, SetLike.mem_coe]
  constructor
  · intro hx
    obtain ⟨c, hc, _⟩ := (mem_pullingFaceCone_iff ray Finset.univ x).mp hx
    obtain ⟨a, ha⟩ := exists_pullingMaximal (pullingFiber_isCompact ray ℓ hℓ x) ⟨c, hc⟩
    exact ⟨pullingSupport a, (mem_pullingFaces_iff _ _).mpr ⟨x, a, ha, rfl⟩,
      (mem_pullingFaceCone_iff _ _ _).mpr ⟨a, ha.1, le_rfl⟩⟩
  · rintro ⟨S, _, hx⟩
    exact pullingFaceCone_mono ray (Finset.subset_univ S) hx

/-- Two pulling cones meet exactly in the common face, including all endpoints. -/
theorem pullingFaces_intersection (ray : Fin n → V) {S T : Finset (Fin n)}
    (hS : S ∈ pullingFaces ray) (hT : T ∈ pullingFaces ray) :
    (pullingFaceCone ray S : Set V) ∩ (pullingFaceCone ray T : Set V) =
      (pullingFaceCone ray (S ∩ T) : Set V) := by
  classical
  ext x
  change (x ∈ pullingFaceCone ray S ∧ x ∈ pullingFaceCone ray T) ↔ _
  constructor
  · rintro ⟨hxs, hxt⟩
    obtain ⟨a, ha, has⟩ := (mem_pullingFaceCone_iff _ _ _).mp hxs
    obtain ⟨b, hb, hbt⟩ := (mem_pullingFaceCone_iff _ _ _).mp hxt
    have heq : a = b := (pullingFaces_fiber_maximal ray hS ha has).eq
      (pullingFaces_fiber_maximal ray hT hb hbt)
    have hab : pullingSupport a ⊆ T := heq.symm ▸ hbt
    exact (mem_pullingFaceCone_iff _ _ _).mpr
      ⟨a, ha, fun i hi => Finset.mem_inter.mpr ⟨has hi, hab hi⟩⟩
  · intro h
    exact ⟨pullingFaceCone_mono ray Finset.inter_subset_left h,
      pullingFaceCone_mono ray Finset.inter_subset_right h⟩

end Erdos269Proof


end

/- Inlined local module OrdinaryWallPullingInterior. -/
section


/-! Relative interiors and lower-dimensional boundary faces in the pulling subdivision. -/

namespace Erdos269Proof

open Set

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def pullingFaceSpan (ray : Fin n → V) (S : Finset (Fin n)) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range (fun i : S => ray i))

noncomputable def pullingFaceRelativeInterior (ray : Fin n → V) (S : Finset (Fin n)) : Set V :=
  (pullingFaceSpan ray S).subtype ''
    interior ((pullingFaceSpan ray S).subtype ⁻¹' (pullingFaceCone ray S : Set V))

theorem pullingFaceCone_subset_span (ray : Fin n → V) (S : Finset (Fin n)) :
    (pullingFaceCone ray S : Set V) ⊆ (pullingFaceSpan ray S : Set V) :=
  PointedCone.hull_le_span ℝ _

theorem pullingFaceSpan_le (ray : Fin n → V) (S : Finset (Fin n)) {W : Submodule ℝ V}
    (hW : ∀ i ∈ S, ray i ∈ W) : pullingFaceSpan ray S ≤ W :=
  Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hW i i.property)

theorem pullingFaceSpan_finrank (ray : Fin n → V) (S : Finset (Fin n))
    (hS : LinearIndependent ℝ (fun i : S => ray i)) :
    Module.finrank ℝ (pullingFaceSpan ray S) = S.card := by
  let b : Module.Basis S ℝ (pullingFaceSpan ray S) := Module.Basis.span hS
  exact (Module.finrank_eq_card_basis b).trans (Fintype.card_coe S)

theorem pullingFaces_linearIndependent_map (ray : Fin n → V) {S : Finset (Fin n)}
    (hS : S ∈ pullingFaces ray) {F : Type*} [AddCommGroup F] [Module ℝ F] (π : V →ₗ[ℝ] F)
    {W : Submodule ℝ V} (hW : ∀ i ∈ S, ray i ∈ W) (hπ : Set.InjOn π (W : Set V)) :
    LinearIndependent ℝ (fun i : S => π (ray i)) :=
  (pullingFaces_linearIndependent ray hS).map_injOn π
    (hπ.mono (pullingFaceSpan_le ray S hW))

private theorem pullingFaceCone_restricted_coefficients (ray : Fin n → V) (S : Finset (Fin n))
    (x : V) :
    x ∈ pullingFaceCone ray S ↔ ∃ c : S → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • ray i = x := by
  change x ∈ Submodule.span (Nonneg ℝ) (Set.range (fun i : S => ray i)) ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i => (c i : ℝ), fun i => (c i).property, hc⟩
  · rintro ⟨c, hc, heq⟩
    exact ⟨fun i => ⟨c i, hc i⟩, heq⟩

/-- Relative interior in the span of an independent ray family consists precisely of points having
strictly positive coefficients on that family. -/
theorem mem_pullingFaceRelativeInterior_iff (ray : Fin n → V) (S : Finset (Fin n))
    (hS : LinearIndependent ℝ (fun i : S => ray i)) (x : V) :
    x ∈ pullingFaceRelativeInterior ray S ↔
      ∃ c ∈ pullingFiber ray x, pullingSupport c = S := by
  classical
  let W := pullingFaceSpan ray S
  let b : Module.Basis S ℝ W := Module.Basis.span hS
  have : FiniteDimensional ℝ W := Module.Finite.of_basis b
  let e := b.equivFun.symm.toContinuousLinearEquiv.toHomeomorph
  let P : Set (S → ℝ) := (Set.univ : Set S).pi (fun _ => Set.Ici 0)
  let Q : Set W := W.subtype ⁻¹' (pullingFaceCone ray S : Set V)
  have he (c : S → ℝ) : (W.subtype (e c) : V) = ∑ i : S, c i • ray i := by
    change ((b.equivFun.symm c : W) : V) = _
    rw [b.equivFun_symm_apply, Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun v : V => c i • v) (Module.Basis.coe_span_apply hS i)
  have hQ : Q = e '' P := by
    ext y
    change (W.subtype y ∈ pullingFaceCone ray S) ↔ _
    rw [pullingFaceCone_restricted_coefficients]
    constructor
    · rintro ⟨c, hn, hcy⟩
      exact ⟨c, fun i _ => hn i, Subtype.ext ((he c).trans hcy)⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c, fun i => hc i (Set.mem_univ i), (he c).symm⟩
  have hP : interior P = (Set.univ : Set S).pi (fun _ => Set.Ioi 0) := by
    rw [show P = (Set.univ : Set S).pi (fun _ => Set.Ici 0) from rfl,
      interior_pi_set Set.finite_univ]
    simp
  change x ∈ W.subtype '' interior Q ↔ _
  rw [hQ, ← e.image_interior, hP, Set.image_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    let a (i : Fin n) : ℝ := if hi : i ∈ S then c ⟨i, hi⟩ else 0
    have hpos (i : S) : 0 < c i := hc i (Set.mem_univ i)
    have hn (i : Fin n) : 0 ≤ a i := by
      by_cases hi : i ∈ S
      · simpa only [a, dite_eq_left hi] using (hpos ⟨i, hi⟩).le
      · simp [a, hi]
    have hzero (i : Fin n) (hi : i ∉ S) : a i = 0 := by simp [a, hi]
    have hsup : pullingSupport a = S := by
      ext i
      rw [mem_pullingSupport]
      by_cases hi : i ∈ S
      · simp [a, hi, hpos ⟨i, hi⟩]
      · simp [a, hi]
    refine ⟨a, ⟨hn, ?_⟩, hsup⟩
    change pullingExpansion ray a = W.subtype (e c)
    rw [pullingExpansion_restrict ray S a hzero, he]
    apply Finset.sum_congr rfl
    intro i _
    rw [show a i = c i from dite_eq_left i.property]
  · rintro ⟨c, hc, hsup⟩
    let a : S → ℝ := fun i => c i
    refine ⟨a, fun i _ => ?_, ?_⟩
    · have hp : i.val ∈ pullingSupport c := hsup.symm ▸ i.property
      exact (mem_pullingSupport c i).mp hp
    · change W.subtype (e a) = x
      rw [he]
      have hzero := fun i hi => pulling_coefficients_eq_zero_outside hc.1 hsup.le (i := i) hi
      exact (pullingExpansion_restrict ray S c hzero).symm.trans hc.2

/-- Relative interiors of distinct cones of the pulling subdivision are disjoint. -/
theorem pullingFaces_relativeInterior_disjoint (ray : Fin n → V) {S T : Finset (Fin n)}
    (hS : S ∈ pullingFaces ray) (hT : T ∈ pullingFaces ray) (hne : S ≠ T) :
    Disjoint (pullingFaceRelativeInterior ray S) (pullingFaceRelativeInterior ray T) := by
  apply Set.disjoint_left.mpr
  intro x hxS hxT
  obtain ⟨a, ha, has⟩ := (mem_pullingFaceRelativeInterior_iff ray S
    (pullingFaces_linearIndependent ray hS) x).mp hxS
  obtain ⟨b, hb, hbt⟩ := (mem_pullingFaceRelativeInterior_iff ray T
    (pullingFaces_linearIndependent ray hT) x).mp hxT
  have heq : a = b := (pullingFaces_fiber_maximal ray hS ha has.le).eq
    (pullingFaces_fiber_maximal ray hT hb hbt.le)
  exact hne (has.symm.trans (heq ▸ hbt))

/-- In an ambient slice W, the interiors of full-dimensional cones cover the hull off the finite
union of the spans of lower-dimensional cones. -/
theorem pullingFaces_interior_or_lower_span [FiniteDimensional ℝ V]
    (ray : Fin n → V) (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ∀ i, 0 < ℓ (ray i))
    {W : Submodule ℝ V} (hW : ∀ i, ray i ∈ W)
    {x : V} (hx : x ∈ PointedCone.hull ℝ (Set.range ray)) :
    (∃ S ∈ pullingFaces ray, S.card = Module.finrank ℝ W ∧
      x ∈ pullingFaceRelativeInterior ray S) ∨
    (∃ S ∈ pullingFaces ray, S.card < Module.finrank ℝ W ∧ x ∈ pullingFaceSpan ray S) := by
  have hxcover : x ∈ ⋃ S ∈ pullingFaces ray, (pullingFaceCone ray S : Set V) := by
    rwa [← pullingFaces_cover ray ℓ hℓ]
  simp only [Set.mem_iUnion, SetLike.mem_coe] at hxcover
  obtain ⟨S, hS, hxS⟩ := hxcover
  obtain ⟨c, hc, hsub⟩ := (mem_pullingFaceCone_iff ray S x).mp hxS
  have hcmax := pullingFaces_fiber_maximal ray hS hc hsub
  let T := pullingSupport c
  have hT : T ∈ pullingFaces ray := (mem_pullingFaces_iff ray T).mpr ⟨x, c, hcmax, rfl⟩
  have hli := pullingFaces_linearIndependent ray hT
  have hdim := Submodule.finrank_mono (pullingFaceSpan_le ray T (fun i _ => hW i))
  rw [pullingFaceSpan_finrank ray T hli] at hdim
  rcases lt_or_eq_of_le hdim with hlt | he
  · right
    exact ⟨T, hT, hlt, pullingFaceCone_subset_span ray T
      ((mem_pullingFaceCone_iff ray T x).mpr ⟨c, hc, le_rfl⟩)⟩
  · left
    exact ⟨T, hT, he, (mem_pullingFaceRelativeInterior_iff ray T hli x).mpr ⟨c, hc, rfl⟩⟩

end Erdos269Proof



end

/- Inlined local module OrdinaryWallCones. -/
section


/-! Pointed coordinate sign cones and the one-dimensional active spaces of their rays. -/

namespace Erdos269Proof

noncomputable def coordinateZeroSubspace {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (I : Finset (Fin r)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
  W ⊓ ⨅ i : {j : Fin r // j ∈ I},
    (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) (i : Fin r)).ker

theorem mem_coordinateZeroSubspace {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (I : Finset (Fin r))
    (x : EuclideanSpace ℝ (Fin r)) :
    x ∈ coordinateZeroSubspace W I ↔ x ∈ W ∧ ∀ i ∈ I, x i = 0 := by
  rw [coordinateZeroSubspace, Submodule.mem_inf, Submodule.mem_iInf]
  constructor
  · rintro ⟨hW, hx⟩
    exact ⟨hW, fun i hi => hx ⟨i, hi⟩⟩
  · rintro ⟨hW, hx⟩
    exact ⟨hW, fun i => hx i i.property⟩

def coordinateSignCone {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (sign : Fin r → ℝ) : Set (EuclideanSpace ℝ (Fin r)) :=
  {x | x ∈ W ∧ ∀ i, 0 ≤ sign i * x i}

theorem coordinateSignCone_smul {r : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {sign : Fin r → ℝ} {x : EuclideanSpace ℝ (Fin r)}
    (hx : x ∈ coordinateSignCone W sign) {c : ℝ} (hc : 0 ≤ c) :
    c • x ∈ coordinateSignCone W sign := by
  refine ⟨W.smul_mem _ hx.1, fun i => ?_⟩
  change 0 ≤ sign i * (c * x i)
  rw [mul_left_comm]
  exact mul_nonneg hc (hx.2 i)

theorem coordinateSignCone_no_line {r : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {sign : Fin r → ℝ} (hs : ∀ i, sign i ≠ 0) {x : EuclideanSpace ℝ (Fin r)}
    (hx : x ∈ coordinateSignCone W sign) (hn : -x ∈ coordinateSignCone W sign) : x = 0 := by
  ext i
  have hi := hx.2 i
  have hn' := hn.2 i
  change 0 ≤ sign i * (-x i) at hn'
  exact (mul_eq_zero.mp (by linarith : sign i * x i = 0)).resolve_left (hs i)

private theorem positive_minimum_of_finite {r : ℕ} (hr : 0 < r) (g : Fin r → ℝ)
    (hg : ∀ i, 0 < g i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ g i := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  exact ⟨g i, hg i, fun j => hi j (Finset.mem_univ _)⟩

/-- A nonzero point on an extreme ray has a one-dimensional active coordinate space. -/
theorem coordinateSignCone_extreme_active_span {r : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {sign : Fin r → ℝ} (hs : ∀ i, sign i ≠ 0) {x : EuclideanSpace ℝ (Fin r)}
    (hx : x ∈ coordinateSignCone W sign) (hx0 : x ≠ 0)
    (hext : ∀ a ∈ coordinateSignCone W sign, ∀ b ∈ coordinateSignCone W sign,
      a + b = x → a ∈ Submodule.span ℝ ({x} : Set _)) :
    coordinateZeroSubspace W (Finset.univ.filter (fun i => x i = 0)) =
      Submodule.span ℝ ({x} : Set _) := by
  classical
  let I : Finset (Fin r) := Finset.univ.filter (fun i => x i = 0)
  let K := coordinateZeroSubspace W I
  let L := Submodule.span ℝ ({x} : Set _)
  have hxK : x ∈ K := (mem_coordinateZeroSubspace W I x).mpr
    ⟨hx.1, fun i hi => (Finset.mem_filter.mp hi).2⟩
  have hxL : x ∈ L := Submodule.mem_span_singleton_self _
  apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem x K).mpr hxK)
  intro y hy
  obtain ⟨hyW, hyzero⟩ := (mem_coordinateZeroSubspace W I y).mp hy
  have hr : 0 < r := by
    by_contra! h
    have hr0 : r = 0 := by omega
    subst r
    exact hx0 (by ext i; exact i.elim0)
  let g (i : Fin r) : ℝ :=
    if x i = 0 then 1 else (sign i * x i) / (1 + |sign i * y i|)
  have hg (i : Fin r) : 0 < g i := by
    by_cases hi : x i = 0
    · simp [g, hi]
    · have hv := lt_of_le_of_ne (hx.2 i) (Ne.symm (mul_ne_zero (hs i) hi))
      simpa [g, hi] using (div_pos hv (show 0 < 1 + |sign i * y i| by positivity))
  obtain ⟨ε, hε, hεg⟩ := positive_minimum_of_finite hr g hg
  have hsign (i : Fin r) : |ε * (sign i * y i)| ≤ sign i * x i := by
    by_cases hi : x i = 0
    · have hyi := hyzero i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      simp [hi, hyi]
    · have h := hεg i
      rw [show g i = _ from ite_eq_right hi] at h
      have hp := (le_div_iff₀ (show 0 < 1 + |sign i * y i| by positivity)).mp h
      rw [abs_mul, abs_of_pos hε]
      linarith
  let a := (1 / 2 : ℝ) • (x + ε • y)
  let b := (1 / 2 : ℝ) • (x - ε • y)
  have ha : a ∈ coordinateSignCone W sign := by
    apply coordinateSignCone_smul _ (by norm_num)
    refine ⟨W.add_mem hx.1 (W.smul_mem _ hyW), fun i => ?_⟩
    change 0 ≤ sign i * (x i + ε * y i)
    rw [mul_add, mul_left_comm (sign i) ε]
    linarith [(abs_le.mp (hsign i)).1]
  have hb : b ∈ coordinateSignCone W sign := by
    apply coordinateSignCone_smul _ (by norm_num)
    refine ⟨W.sub_mem hx.1 (W.smul_mem _ hyW), fun i => ?_⟩
    change 0 ≤ sign i * (x i - ε * y i)
    rw [mul_sub, mul_left_comm (sign i) ε]
    exact sub_nonneg.mpr (abs_le.mp (hsign i)).2
  have hab : a + b = x := by
    dsimp [a, b]
    rw [← smul_add, show x + ε • y + (x - ε • y) = (2 : ℝ) • x by rw [two_smul]; abel, smul_smul]
    norm_num
  have haL : a ∈ L := hext a ha b hb hab
  have hyE : ε • y = (2 : ℝ) • a - x := by
    dsimp [a]
    rw [smul_smul]
    norm_num
  have hyS : ε • y ∈ L := by rw [hyE]; exact L.sub_mem (L.smul_mem _ haL) hxL
  have heq : ε⁻¹ • (ε • y) = y := by rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  exact heq ▸ L.smul_mem _ hyS

end Erdos269Proof



end

/- Inlined local module OrdinaryWallRays. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Polynomial-height integral ray data for all rational coordinate slices and sign cones. -/

namespace Erdos269Proof

open Matrix

theorem coordinateZeroSubspace_twice {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (I J : Finset (Fin r)) :
    coordinateZeroSubspace (coordinateZeroSubspace W I) J =
      coordinateZeroSubspace W (I ∪ J) := by
  ext x
  simp only [mem_coordinateZeroSubspace, Finset.mem_union]
  constructor
  · rintro ⟨⟨hW, hI⟩, hJ⟩
    exact ⟨hW, fun i hi => hi.elim (hI i) (hJ i)⟩
  · rintro ⟨hW, h⟩
    exact ⟨⟨hW, fun i hi => h i (Or.inl hi)⟩, fun i hi => h i (Or.inr hi)⟩

private def coordinateZeroModes {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℤ)
    (I : Finset (Fin r)) : Matrix (Fin (m + r)) (Fin r) ℤ :=
  fun i j => Fin.addCases (fun l => A l j) (fun l => if l ∈ I ∧ j = l then 1 else 0) i

private theorem coordinateZeroModes_bound {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℤ)
    (I : Finset (Fin r)) {B : ℝ} (hB : 1 ≤ B) (hA : ∀ i j, |(A i j : ℝ)| ≤ B) :
    ∀ i j, |(coordinateZeroModes A I i j : ℝ)| ≤ B := by
  intro i j
  refine Fin.addCases ?_ ?_ i
  · intro l
    simpa [coordinateZeroModes] using hA l j
  · intro l
    simp only [coordinateZeroModes, Fin.addCases_right]
    split_ifs
    · norm_num
      exact hB
    · norm_num
      linarith

private theorem meshModeKernel_coordinateZeroModes {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℤ)
    (I : Finset (Fin r)) :
    meshModeKernel (coordinateZeroModes A I) = coordinateZeroSubspace (meshModeKernel A) I := by
  ext x
  rw [mem_coordinateZeroSubspace, mem_meshModeKernel, mem_meshModeKernel]
  have hrow (i : Fin r) :
      (∑ j, (coordinateZeroModes A I (Fin.natAdd m i) j : ℝ) * x j) =
        if i ∈ I then x i else 0 := by
    by_cases hi : i ∈ I <;> simp [coordinateZeroModes, Fin.addCases_right, hi, apply_ite, ite_mul]
  constructor
  · intro h
    refine ⟨fun l => ?_, fun i hi => ?_⟩
    · simpa [coordinateZeroModes] using h (Fin.castAdd r l)
    · simpa [hrow i, hi] using h (Fin.natAdd m i)
  · rintro ⟨hA, hI⟩ i
    refine Fin.addCases ?_ ?_ i
    · intro l
      simpa [coordinateZeroModes] using hA l
    · intro l
      rw [hrow]
      split_ifs with hi
      · exact hI l hi
      · rfl

/-- A one-dimensional coordinate slice of an integral mode kernel has a bounded integer direction. -/
theorem bounded_integer_coordinate_line (m r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ (A : Matrix (Fin m) (Fin r) ℤ) (B : ℝ),
      1 ≤ B → (∀ i j, |(A i j : ℝ)| ≤ B) →
      ∀ I : Finset (Fin r), Module.finrank ℝ (coordinateZeroSubspace (meshModeKernel A) I) = 1 →
      ∃ z : Fin r → ℤ,
        coordinateZeroSubspace (meshModeKernel A) I =
          Submodule.span ℝ ({integerEuclideanCast r z} : Set _) ∧
        ∀ i, |(z i : ℝ)| ≤ C * (B + 1) ^ d := by
  let g (q : Fin (m + r + 1)) := meshKernelHeight (m + r) r q
  obtain ⟨C, hC, d, hc⟩ := polynomialUpperBound_finite_sup g
    (fun q => meshKernelHeight_polynomial (m + r) r q)
  refine ⟨C, hC, d, ?_⟩
  intro A B hB hA I hdim
  have hB₀ : 0 ≤ B := by linarith
  let M := coordinateZeroModes A I
  obtain ⟨q, hq, s, D, hD, hspace, _, hDheight⟩ :=
    mesh_mode_kernel_integer_columns M hB₀ (coordinateZeroModes_bound A I hB hA)
  have hspace' : integerColumnSpace D = coordinateZeroSubspace (meshModeKernel A) I :=
    hspace.trans (meshModeKernel_coordinateZeroModes A I)
  have h := integerColumnSpace_finrank D hD
  rw [hspace', hdim] at h
  have hs : s = 1 := h.symm
  subst s
  refine ⟨D.col 0, ?_, ?_⟩
  · rw [← hspace', integerColumnSpace_eq_span]
    congr 1
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      exact Set.mem_singleton _
    · rintro (rfl : x = _)
      exact ⟨0, rfl⟩
  · intro i
    let q' : Fin (m + r + 1) := ⟨q, by omega⟩
    exact (hDheight i 0).trans
      ((Finset.le_sup' (fun k => g k B) (Finset.mem_univ q')).trans (hc B hB₀).2)

/-- One finite integer pool contains a bounded representative of every extreme ray of every
coordinate sign cone in the coordinate slices of the given rational space. -/
theorem bounded_coordinate_sign_ray_pool (m r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ (A : Matrix (Fin m) (Fin r) ℤ) (B : ℝ),
      1 ≤ B → (∀ i j, |(A i j : ℝ)| ≤ B) →
      ∃ rays : Finset (Fin r → ℤ), rays.card ≤ 2 * 2 ^ r ∧
        (∀ z ∈ rays, ∀ i, |(z i : ℝ)| ≤ C * (B + 1) ^ d) ∧
        ∀ (J : Finset (Fin r)) (sign : Fin r → ℝ) (_hs : ∀ i, sign i ≠ 0)
          (x : EuclideanSpace ℝ (Fin r)),
          let K := coordinateSignCone (coordinateZeroSubspace (meshModeKernel A) J) sign
          x ∈ K → x ≠ 0 →
          (∀ a ∈ K, ∀ b ∈ K, a + b = x → a ∈ Submodule.span ℝ ({x} : Set _)) →
          ∃ z ∈ rays, ∃ t : ℝ, 0 < t ∧ x = t • integerEuclideanCast r z := by
  classical
  obtain ⟨C, hC, d, hline⟩ := bounded_integer_coordinate_line m r
  refine ⟨C, hC, d, ?_⟩
  intro A B hB hA
  let W := meshModeKernel A
  let Ipool : Finset (Finset (Fin r)) := (Finset.univ : Finset (Fin r)).powerset
  let ray (I : Finset (Fin r)) : Fin r → ℤ :=
    if h : Module.finrank ℝ (coordinateZeroSubspace W I) = 1 then
      Classical.choose (hline A B hB hA I h) else 0
  let rays := Ipool.image ray ∪ Ipool.image (fun I => -ray I)
  refine ⟨rays, ?_, ?_, ?_⟩
  · have hc : Ipool.card = 2 ^ r := by simp [Ipool]
    have hh := Finset.card_union_le (Ipool.image ray) (Ipool.image (fun I => -ray I))
    have hleft := Finset.card_image_le (s := Ipool) (f := ray)
    have hright := Finset.card_image_le (s := Ipool) (f := fun I => -ray I)
    change (Ipool.image ray ∪ Ipool.image (fun I => -ray I)).card ≤ _
    omega
  · have hheight (I : Finset (Fin r)) (i : Fin r) : |(ray I i : ℝ)| ≤ C * (B + 1) ^ d := by
      by_cases h : Module.finrank ℝ (coordinateZeroSubspace W I) = 1
      · simpa only [ray, dite_eq_left h] using (Classical.choose_spec (hline A B hB hA I h)).2 i
      · dsimp [ray]
        rw [dite_eq_right h]
        simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
        positivity
    intro z hz i
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hz
      exact hheight I i
    · obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hz
      simpa only [Pi.neg_apply, Int.cast_neg, abs_neg] using hheight I i
  · intro J sign hs x
    dsimp only
    intro hx hx0 hext
    let I := J ∪ (Finset.univ.filter (fun i => x i = 0))
    have hspace : coordinateZeroSubspace W I = Submodule.span ℝ ({x} : Set _) := by
      rw [← coordinateZeroSubspace_twice]
      exact coordinateSignCone_extreme_active_span hs hx hx0 hext
    have hdim : Module.finrank ℝ (coordinateZeroSubspace W I) = 1 := by
      rw [hspace, finrank_span_singleton hx0]
    have hray : coordinateZeroSubspace W I =
        Submodule.span ℝ ({integerEuclideanCast r (ray I)} : Set _) := by
      dsimp [ray]
      rw [dite_eq_left hdim]
      exact (Classical.choose_spec (hline A B hB hA I hdim)).1
    have hxmem : x ∈ Submodule.span ℝ ({integerEuclideanCast r (ray I)} : Set _) := by
      rw [← hray, hspace]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hxmem
    have hI : I ∈ Ipool := Finset.mem_powerset.mpr (Finset.subset_univ _)
    rcases lt_trichotomy t 0 with hneg | hzero | hpos
    · refine ⟨-ray I, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hI), -t, neg_pos.mpr hneg, ?_⟩
      rw [map_neg, neg_smul, smul_neg, neg_neg, ht]
    · exact (hx0 (by simpa [hzero] using ht.symm)).elim
    · exact ⟨ray I, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hI), t, hpos, ht.symm⟩

end Erdos269Proof



end

/- Inlined local module OrdinaryWallConeGeneration. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A bounded-coordinate argument that reduces a pointed sign cone to its extreme rays. -/

namespace Erdos269Proof

open scoped Classical

private noncomputable def wallCoordinateSupport {r : ℕ} (x : EuclideanSpace ℝ (Fin r)) : Finset (Fin r) :=
  Finset.univ.filter (fun i => x i ≠ 0)

private theorem active_coordinate_extreme {r : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {sign : Fin r → ℝ}
    (hs : ∀ i, sign i ≠ 0) {x : EuclideanSpace ℝ (Fin r)}
    (hspan : coordinateZeroSubspace W (Finset.univ.filter (fun i => x i = 0)) ≤
      Submodule.span ℝ ({x} : Set _)) :
    ∀ a ∈ coordinateSignCone W sign, ∀ b ∈ coordinateSignCone W sign,
      a + b = x → a ∈ Submodule.span ℝ ({x} : Set _) := by
  intro a ha b hb hab
  apply hspan
  apply (mem_coordinateZeroSubspace _ _ a).mpr
  refine ⟨ha.1, fun i hi => ?_⟩
  have hx := (Finset.mem_filter.mp hi).2
  have hzero : a i + b i = 0 := by
    have hh := congrArg (fun z : EuclideanSpace ℝ (Fin r) => z i) hab
    simpa only [PiLp.add_apply, hx] using hh
  have hsum : sign i * a i + sign i * b i = 0 := by rw [← mul_add, hzero, mul_zero]
  have h := ha.2 i
  have h' := hb.2 i
  exact (mul_eq_zero.mp (by linarith : sign i * a i = 0)).resolve_left (hs i)

private theorem sign_cone_two_sided_direction {r : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {sign : Fin r → ℝ}
    (hs : ∀ i, sign i ≠ 0) {x y : EuclideanSpace ℝ (Fin r)}
    (hx : x ∈ coordinateSignCone W sign) (hx0 : x ≠ 0) (hy : y ∈ W)
    (hzero : ∀ i, x i = 0 → y i = 0) (hind : y ∉ Submodule.span ℝ ({x} : Set _)) :
    ∃ v ∈ W, (∀ i, x i = 0 → v i = 0) ∧
      (∃ i, sign i * v i < 0) ∧ (∃ j, 0 < sign j * v j) := by
  have hix : ∃ i, x i ≠ 0 := by by_contra! h; exact hx0 (by ext i; exact h i)
  obtain ⟨i, hi⟩ := hix
  have hjx : ∃ j, x j ≠ 0 ∧ y j / x j ≠ y i / x i := by
    by_contra! h
    apply hind
    refine Submodule.mem_span_singleton.mpr ⟨y i / x i, ?_⟩
    ext j
    change y i / x i * x j = y j
    by_cases hj : x j = 0
    · simp [hj, hzero j hj]
    · exact ((div_eq_iff hj).mp (h j hj)).symm
  obtain ⟨j, hj, hrat⟩ := hjx
  let c := (y i / x i + y j / x j) / 2
  let v := y - c • x
  have hv (k : Fin r) (hk : x k ≠ 0) :
      sign k * v k = (sign k * x k) * (y k / x k - c) := by
    change sign k * (y k - c * x k) = _
    have h := div_mul_cancel₀ (y k) hk
    linear_combination -sign k * h
  have hpositive (k : Fin r) (hk : x k ≠ 0) : 0 < sign k * x k :=
    lt_of_le_of_ne (hx.2 k) (Ne.symm (mul_ne_zero (hs k) hk))
  refine ⟨v, W.sub_mem hy (W.smul_mem _ hx.1), fun k hk => ?_, ?_⟩
  · change y k - c * x k = 0
    simp [hk, hzero k hk]
  rcases lt_or_gt_of_ne hrat with h | h
  · refine ⟨⟨j, ?_⟩, ⟨i, ?_⟩⟩
    · rw [hv j hj]
      exact mul_neg_of_pos_of_neg (hpositive j hj) (by dsimp [c]; linarith)
    · rw [hv i hi]
      exact mul_pos (hpositive i hi) (by dsimp [c]; linarith)
  · refine ⟨⟨i, ?_⟩, ⟨j, ?_⟩⟩
    · rw [hv i hi]
      exact mul_neg_of_pos_of_neg (hpositive i hi) (by dsimp [c]; linarith)
    · rw [hv j hj]
      exact mul_pos (hpositive j hj) (by dsimp [c]; linarith)

private theorem sign_cone_step_to_boundary {r : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {sign : Fin r → ℝ}
    (hs : ∀ i, sign i ≠ 0) {x v : EuclideanSpace ℝ (Fin r)}
    (hx : x ∈ coordinateSignCone W sign) (hv : v ∈ W)
    (hzero : ∀ i, x i = 0 → v i = 0)
    (hneg : ∃ i, sign i * v i < 0) :
    ∃ t : ℝ, 0 < t ∧ x + t • v ∈ coordinateSignCone W sign ∧
      (wallCoordinateSupport (x + t • v)).card < (wallCoordinateSupport x).card := by
  let I := Finset.univ.filter (fun i => sign i * v i < 0)
  let ratio (i : Fin r) := (sign i * x i) / (-(sign i * v i))
  have hI : I.Nonempty := by
    obtain ⟨i, h⟩ := hneg
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image I ratio hI
  have hil : sign i * v i < 0 := (Finset.mem_filter.mp hi).2
  have hxi : x i ≠ 0 := by
    intro h
    simp [hzero i h] at hil
  let t := ratio i
  have ht : 0 < t :=
    div_pos (lt_of_le_of_ne (hx.2 i) (Ne.symm (mul_ne_zero (hs i) hxi))) (by linarith)
  refine ⟨t, ht, ⟨W.add_mem hx.1 (W.smul_mem _ hv), ?_⟩, ?_⟩
  · intro k
    change 0 ≤ sign k * (x k + t * v k)
    rw [mul_add, mul_left_comm (sign k) t]
    by_cases hk : sign k * v k < 0
    · have hm := hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      have h := (le_div_iff₀ (show 0 < -(sign k * v k) by linarith)).mp hm
      linarith
    · exact add_nonneg (hx.2 k) (mul_nonneg ht.le (le_of_not_gt hk))
  · have hstepzero (k : Fin r) (hk : x k = 0) : (x + t • v) k = 0 := by
      change x k + t * v k = 0
      simp [hk, hzero k hk]
    have hsubset : wallCoordinateSupport (x + t • v) ⊆ wallCoordinateSupport x := by
      intro k hk
      simp only [wallCoordinateSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact fun h => hk (hstepzero k h)
    have hzi : (x + t • v) i = 0 := by
      have he := div_mul_cancel₀ (sign i * x i) (show -(sign i * v i) ≠ 0 by linarith)
      change t * -(sign i * v i) = sign i * x i at he
      change x i + t * v i = 0
      apply (mul_eq_zero.mp ?_).resolve_left (hs i)
      linear_combination -he
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset hsubset).mpr
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩,
      fun hi' => (Finset.mem_filter.mp hi').2 hzi⟩

/-- Any cone containing the extreme rays contains the entire coordinate sign cone. -/
theorem coordinateSignCone_subset_of_extreme_mem {r : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {sign : Fin r → ℝ}
    (hs : ∀ i, sign i ≠ 0) {C : Set (EuclideanSpace ℝ (Fin r))}
    (h0 : 0 ∈ C)
    (hadd : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C)
    (hsmul : ∀ (a : ℝ), 0 ≤ a → ∀ x ∈ C, a • x ∈ C)
    (hext : ∀ x ∈ coordinateSignCone W sign, x ≠ 0 →
      (∀ a ∈ coordinateSignCone W sign, ∀ b ∈ coordinateSignCone W sign,
        a + b = x → a ∈ Submodule.span ℝ ({x} : Set _)) → x ∈ C) :
    coordinateSignCone W sign ⊆ C := by
  have main : ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin r),
      (wallCoordinateSupport x).card = n → x ∈ coordinateSignCone W sign → x ∈ C := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hcard hx
      by_cases hx0 : x = 0
      · rwa [hx0]
      let A := coordinateZeroSubspace W (Finset.univ.filter (fun i => x i = 0))
      let L := Submodule.span ℝ ({x} : Set _)
      by_cases hline : A ≤ L
      · exact hext x hx hx0 (active_coordinate_extreme hs hline)
      obtain ⟨y, hy, hnot⟩ : ∃ y ∈ A, y ∉ L := by
        by_contra! h
        exact hline h
      have hydata := (mem_coordinateZeroSubspace W _ y).mp hy
      have hzero (i : Fin r) (hi : x i = 0) : y i = 0 :=
        hydata.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      obtain ⟨v, hv, hvzero, hneg, hpos⟩ := sign_cone_two_sided_direction hs hx hx0 hydata.1 hzero hnot
      obtain ⟨a, ha, hax, hacard⟩ := sign_cone_step_to_boundary hs hx hv hvzero hneg
      have hneg' : ∃ i, sign i * (-v) i < 0 := by
        obtain ⟨i, hi⟩ := hpos
        refine ⟨i, ?_⟩
        change sign i * (-v i) < 0
        linarith
      obtain ⟨b, hb, hbx, hbcard⟩ := sign_cone_step_to_boundary hs hx (W.neg_mem hv)
        (fun i hi => by change -v i = 0; simp [hvzero i hi]) hneg'
      have hac : x + a • v ∈ C := ih _ (hacard.trans_eq hcard) _ rfl hax
      have hbc : x + b • (-v) ∈ C := ih _ (hbcard.trans_eq hcard) _ rfl hbx
      have hsum := hadd _ (hsmul _ (div_nonneg hb.le (by positivity : 0 ≤ a + b)) _ hac)
        _ (hsmul _ (div_nonneg ha.le (by positivity : 0 ≤ a + b)) _ hbc)
      have heq : (b / (a + b)) • (x + a • v) + (a / (a + b)) • (x + b • (-v)) = x := by
        have hz : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
        have hcoeff : b / (a + b) + a / (a + b) = 1 := by
          rw [← add_div, add_comm b a, div_self hz]
        have hvcoeff : b / (a + b) * a = a / (a + b) * b := by ring
        calc
          _ = (b / (a + b)) • x + (a / (a + b)) • x := by
            simp only [smul_add, smul_smul, smul_neg]
            rw [hvcoeff]
            abel
          _ = x := by rw [← add_smul, hcoeff, one_smul]
      rwa [heq] at hsum
  intro x hx
  exact main _ x rfl hx

private def coordinateSignPointedCone {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (sign : Fin r → ℝ) : PointedCone ℝ (EuclideanSpace ℝ (Fin r)) :=
  PointedCone.ofConeComb (coordinateSignCone W sign)
    ⟨0, W.zero_mem, by simp⟩ (by
      intro x hx y hy a ha b hb
      have hax := coordinateSignCone_smul hx ha
      have hby := coordinateSignCone_smul hy hb
      refine ⟨W.add_mem hax.1 hby.1, fun i => ?_⟩
      rw [PiLp.add_apply, mul_add]
      exact add_nonneg (hax.2 i) (hby.2 i))

/-- Every coordinate sign cone in each rational coordinate slice is the conic hull of the points
of the uniform polynomial-height integral ray pool that belong to it. -/
theorem bounded_integer_coordinate_sign_cone_hull (m r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ (A : Matrix (Fin m) (Fin r) ℤ) (B : ℝ),
      1 ≤ B → (∀ i j, |(A i j : ℝ)| ≤ B) →
      ∃ rays : Finset (Fin r → ℤ), rays.card ≤ 2 * 2 ^ r ∧
        (∀ z ∈ rays, ∀ i, |(z i : ℝ)| ≤ C * (B + 1) ^ d) ∧
        ∀ (J : Finset (Fin r)) (sign : Fin r → ℝ) (_hs : ∀ i, sign i ≠ 0),
          let K := coordinateSignCone (coordinateZeroSubspace (meshModeKernel A) J) sign
          K = (PointedCone.hull ℝ
            (integerEuclideanCast r '' {z | z ∈ rays ∧ integerEuclideanCast r z ∈ K}) : Set _) := by
  obtain ⟨C, hC, d, H⟩ := bounded_coordinate_sign_ray_pool m r
  refine ⟨C, hC, d, fun A B hB hA => ?_⟩
  obtain ⟨rays, hcard, hheight, hext⟩ := H A B hB hA
  refine ⟨rays, hcard, hheight, ?_⟩
  intro J sign hs
  let W := coordinateZeroSubspace (meshModeKernel A) J
  let K := coordinateSignCone W sign
  let T := PointedCone.hull ℝ
    (integerEuclideanCast r '' {z | z ∈ rays ∧ integerEuclideanCast r z ∈ K})
  change K = (T : Set _)
  apply Set.Subset.antisymm
  · apply coordinateSignCone_subset_of_extreme_mem hs T.zero_mem (fun _ hx _ hy => T.add_mem hx hy)
      (fun a ha _ hx => PointedCone.smul_mem T (r := a) ha hx)
    intro x hx hx0 hxext
    obtain ⟨z, hz, t, ht, heq⟩ := hext J sign hs x hx hx0 hxext
    have htz : t • integerEuclideanCast r z ∈ K := heq ▸ hx
    have hzk := coordinateSignCone_smul htz (inv_pos.mpr ht).le
    rw [inv_smul_smul₀ ht.ne'] at hzk
    have hzt : integerEuclideanCast r z ∈ T := PointedCone.subset_hull ⟨z, ⟨hz, hzk⟩, rfl⟩
    rw [heq]
    exact PointedCone.smul_mem T ht.le hzt
  · show T ≤ coordinateSignPointedCone W sign
    apply Submodule.span_le.mpr
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2

end Erdos269Proof



end

/- Inlined local module OrdinaryWallPullingInteger. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The pulling subdivision of a rational clock sign cone uses bounded integral rays. -/

namespace Erdos269Proof

open Matrix

noncomputable def coordinatePullingSection {r : ℕ} (sign : Fin r → ℝ) :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ :=
  ∑ i, (if 0 < sign i then (1 : ℝ) else -1) •
    PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) i

theorem coordinatePullingSection_eq_sum_abs {r : ℕ} {sign : Fin r → ℝ}
    (hs : ∀ i, sign i ≠ 0) {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {x : EuclideanSpace ℝ (Fin r)} (hx : x ∈ coordinateSignCone W sign) :
    coordinatePullingSection sign x = ∑ i, |x i| := by
  simp only [coordinatePullingSection, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (if 0 < sign i then (1 : ℝ) else -1) * x i = |x i|
  have hn := hx.2 i
  by_cases hi : 0 < sign i
  · have hxpos : 0 ≤ x i := by
      by_contra! h
      exact (mul_neg_of_pos_of_neg hi h).not_ge hn
    rw [ite_eq_left hi, one_mul, abs_of_nonneg hxpos]
  · have hi' : sign i < 0 := lt_of_le_of_ne (le_of_not_gt hi) (hs i)
    have hxneg : x i ≤ 0 := by
      by_contra! h
      exact (mul_neg_of_neg_of_pos hi' h).not_ge hn
    rw [ite_eq_right hi, neg_one_mul, abs_of_nonpos hxneg]

theorem coordinatePullingSection_pos {r : ℕ} {sign : Fin r → ℝ} (hs : ∀ i, sign i ≠ 0)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {x : EuclideanSpace ℝ (Fin r)}
    (hx : x ∈ coordinateSignCone W sign) (hne : x ≠ 0) :
    0 < coordinatePullingSection sign x := by
  rw [coordinatePullingSection_eq_sum_abs hs hx]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra! h; exact hne (by ext i; exact h i)
  exact (abs_pos.mpr hi).trans_le (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i))

theorem coordinatePullingSection_integer {r : ℕ} (sign : Fin r → ℝ) (z : Fin r → ℤ) :
    coordinatePullingSection sign (integerEuclideanCast r z) =
      ((∑ i, if 0 < sign i then z i else -z i : ℤ) : ℝ) := by
  rw [Int.cast_sum]
  simp only [coordinatePullingSection, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (if 0 < sign i then (1 : ℝ) else -1) * (z i : ℝ) =
    ((if 0 < sign i then z i else -z i : ℤ) : ℝ)
  split_ifs <;> simp

theorem integerEuclideanCast_norm_bounds {r : ℕ} (z : Fin r → ℤ) (hz : z ≠ 0)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, |(z i : ℝ)| ≤ B) :
    1 ≤ ‖integerEuclideanCast r z‖ ∧ ‖integerEuclideanCast r z‖ ≤ Real.sqrt r * B := by
  constructor
  · obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by by_contra! h; exact hz (funext h)
    have hpos : (0 : ℤ) < |z i| := abs_pos.mpr hi
    have hreal : (1 : ℝ) ≤ |(z i : ℝ)| := by exact_mod_cast (show (1 : ℤ) ≤ |z i| by omega)
    have hnorm := PiLp.norm_apply_le (integerEuclideanCast r z) i
    rw [Real.norm_eq_abs] at hnorm
    exact hreal.trans hnorm
  · rw [EuclideanSpace.norm_eq]
    have hsum : (∑ i, ‖(integerEuclideanCast r z) i‖ ^ 2) ≤ (r : ℝ) * B ^ 2 := by
      calc
        _ ≤ ∑ _i : Fin r, B ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hb i) 2
        _ = _ := by simp
    exact (Real.sqrt_le_sqrt hsum).trans_eq (by rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq hB])

noncomputable def pullingFaceRayList {n : ℕ} {V : Type*} (ray : Fin n → V)
    (S : Finset (Fin n)) : Fin S.card → V :=
  fun i => ray (S.equivFin.symm i : S)

theorem pullingFaceRayList_mem {n : ℕ} {V : Type*} (ray : Fin n → V) (S : Finset (Fin n))
    (i : Fin S.card) : ∃ j ∈ S, pullingFaceRayList ray S i = ray j :=
  ⟨_, (S.equivFin.symm i).property, rfl⟩

theorem pullingFaceRayList_linearIndependent {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (ray : Fin n → V) {S : Finset (Fin n)}
    (hS : S ∈ pullingFaces ray) : LinearIndependent ℝ (pullingFaceRayList ray S) :=
  (pullingFaces_linearIndependent ray hS).comp _ S.equivFin.symm.injective

theorem pullingFaceCone_eq_rayList_hull {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (ray : Fin n → V) (S : Finset (Fin n)) :
    pullingFaceCone ray S = PointedCone.hull ℝ (Set.range (pullingFaceRayList ray S)) := by
  unfold pullingFaceCone
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨S.equivFin i, ?_⟩
    simp [pullingFaceRayList]
  · rintro ⟨i, rfl⟩
    exact ⟨S.equivFin.symm i, rfl⟩

/-- The bounded integral rays of a coordinate sign cone have a common-face pulling subdivision.
The top-dimensional pieces cover the cone off finitely many proper linear subspaces of the slice. -/
theorem bounded_coordinate_sign_cone_pulling (m r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ (A : Matrix (Fin m) (Fin r) ℤ) (B : ℝ),
      1 ≤ B → (∀ i j, |(A i j : ℝ)| ≤ B) →
      ∀ (J : Finset (Fin r)) (sign : Fin r → ℝ) (_hs : ∀ i, sign i ≠ 0),
        ∃ n ≤ 2 * 2 ^ r, ∃ z : Fin n → Fin r → ℤ,
          let W := coordinateZeroSubspace (meshModeKernel A) J
          let K := coordinateSignCone W sign
          let ray := fun i => integerEuclideanCast r (z i)
          (∀ i, ray i ∈ K ∧ (∀ j, |(z i j : ℝ)| ≤ C * (B + 1) ^ d) ∧
            1 ≤ ‖ray i‖ ∧ ‖ray i‖ ≤ Real.sqrt r * (C * (B + 1) ^ d)) ∧
          (pullingFaces ray).card ≤ 2 ^ (2 * 2 ^ r) ∧
          K = ⋃ S ∈ pullingFaces ray, (pullingFaceCone ray S : Set _) ∧
          (∀ x ∈ K,
            (∃ S ∈ pullingFaces ray, S.card = Module.finrank ℝ W ∧
              x ∈ pullingFaceRelativeInterior ray S) ∨
            (∃ T ∈ pullingFaces ray, T.card < Module.finrank ℝ W ∧ x ∈ pullingFaceSpan ray T)) := by
  classical
  obtain ⟨C, hC, d, H⟩ := bounded_integer_coordinate_sign_cone_hull m r
  refine ⟨C, hC, d, fun A B hB hA J sign hs => ?_⟩
  obtain ⟨pool, hpCard, hpHeight, hpHull⟩ := H A B hB hA
  let W := coordinateZeroSubspace (meshModeKernel A) J
  let K := coordinateSignCone W sign
  let G := pool.filter (fun z => z ≠ 0 ∧ integerEuclideanCast r z ∈ K)
  let n := G.card
  let z (i : Fin n) : Fin r → ℤ := (G.equivFin.symm i : G)
  let ray (i : Fin n) := integerEuclideanCast r (z i)
  have hzMem (i : Fin n) : z i ∈ G := (G.equivFin.symm i).property
  have hzData (i : Fin n) : z i ∈ pool ∧ z i ≠ 0 ∧ ray i ∈ K := Finset.mem_filter.mp (hzMem i)
  have hn : n ≤ 2 * 2 ^ r := (Finset.card_filter_le _ _).trans hpCard
  have hK : K = (PointedCone.hull ℝ (Set.range ray) : Set _) := by
    calc
      K = (PointedCone.hull ℝ
          (integerEuclideanCast r '' {z | z ∈ pool ∧ integerEuclideanCast r z ∈ K}) : Set _) :=
        hpHull J sign hs
      _ = _ := by
        congr 1
        apply le_antisymm <;> apply Submodule.span_le.mpr
        · rintro _ ⟨u, hu, rfl⟩
          by_cases h0 : u = 0
          · rw [h0, map_zero]
            exact Submodule.zero_mem _
          · have hG : u ∈ G := Finset.mem_filter.mpr ⟨hu.1, h0, hu.2⟩
            apply PointedCone.subset_hull
            refine ⟨G.equivFin ⟨u, hG⟩, ?_⟩
            simp [ray, z]
        · rintro _ ⟨i, rfl⟩
          exact PointedCone.subset_hull ⟨z i, ⟨(hzData i).1, (hzData i).2.2⟩, rfl⟩
  have hEll : ∀ i, 0 < coordinatePullingSection sign (ray i) := by
    intro i
    apply coordinatePullingSection_pos hs (hzData i).2.2
    intro heq
    exact (hzData i).2.1 ((integerEuclideanCast_injective r) (heq.trans (map_zero _).symm))
  have hcount := (pullingFaces_card_le ray).trans
    (pow_le_pow_right₀ (show (1 : ℕ) ≤ 2 by decide) hn)
  refine ⟨n, hn, z, ?_, hcount, hK.trans (pullingFaces_cover ray (coordinatePullingSection sign) hEll), ?_⟩
  · intro i
    have hcoords := hpHeight (z i) (hzData i).1
    exact ⟨(hzData i).2.2, hcoords,
      integerEuclideanCast_norm_bounds (z i) (hzData i).2.1 (by positivity) hcoords⟩
  · intro x hx
    have hX : x ∈ PointedCone.hull ℝ (Set.range ray) := by
      change x ∈ (PointedCone.hull ℝ (Set.range ray) : Set _)
      rwa [← hK]
    exact pullingFaces_interior_or_lower_span ray (coordinatePullingSection sign) hEll
      (fun i => ((hzData i).2.2).1) hX

end Erdos269Proof


end

/- Inlined local module OrdinaryWallQuantitativeGap. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Wall covectors on the reference section and lower bounds for their evaluations. -/
namespace Erdos269Proof

noncomputable def clockWallCovector {r : ℕ} (u : EuclideanSpace ℝ (Fin r))
    (p q : Fin r) : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ :=
  (u p)⁻¹ • (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) p).toContinuousLinearMap -
    (u q)⁻¹ • (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) q).toContinuousLinearMap

theorem clockWallCovector_apply {r : ℕ} (u x : EuclideanSpace ℝ (Fin r)) (p q : Fin r) :
    clockWallCovector u p q x = x p / u p - x q / u q := by
  change (u p)⁻¹ * x p - (u q)⁻¹ * x q = _
  rw [div_eq_inv_mul, div_eq_inv_mul]

theorem clockWallCovector_apply_reference {r : ℕ} (u x : EuclideanSpace ℝ (Fin r))
    {p q : Fin r} (hp : u p ≠ 0) (hq : u q ≠ 0) (ref : Fin r) :
    clockWallCovector u p q (clockWallReferenceProjection u ref x) = clockWallCovector u p q x := by
  have hzero : clockWallCovector u p q u = 0 := by simp [clockWallCovector_apply, hp, hq]
  rw [clockWallReferenceProjection_apply, map_sub, map_smul, hzero, smul_zero, sub_zero]

theorem clockWallReferenceProjection_recover {r : ℕ} (u x : EuclideanSpace ℝ (Fin r))
    {p : Fin r} (hp : u p ≠ 0) (hx : x p = 0) (ref : Fin r) :
    clockWallReferenceProjection u p (clockWallReferenceProjection u ref x) = x := by
  simp only [clockWallReferenceProjection_apply u x ref, map_sub, map_smul,
    clockWallReferenceProjection_direction u p hp, smul_zero, sub_zero]
  rw [clockWallReferenceProjection_apply, hx, zero_div, zero_smul, sub_zero]

/-- A representative in the zero-coordinate slice has a bounded inverse projection. -/
theorem clockWallReferenceProjection_recover_norm {r : ℕ} (u x : EuclideanSpace ℝ (Fin r))
    {p : Fin r} (hp : u p ≠ 0) (hx : x p = 0) (ref : Fin r) :
    ‖x‖ ≤ (1 + ‖u‖ / |u p|) * ‖clockWallReferenceProjection u ref x‖ := by
  simpa only [clockWallReferenceProjection_recover u x hp hx ref] using
    clockWallReferenceProjection_norm u (clockWallReferenceProjection u ref x) p

theorem clockWallCovector_reference_integer {r : ℕ} (u : EuclideanSpace ℝ (Fin r))
    {p q : Fin r} (hp : u p ≠ 0) (hq : u q ≠ 0) (ref : Fin r) (z : Fin r → ℤ) :
    clockWallCovector u p q (clockWallReferenceProjection u ref (integerEuclideanCast r z)) =
      (z p : ℝ) / u p - (z q : ℝ) / u q := by
  rw [clockWallCovector_apply_reference u _ hp hq, clockWallCovector_apply]
  rfl

/-- One truncated positive inverse-power gap works simultaneously for all off-wall rays. -/
theorem clockWallCovector_reference_integer_quantitative {r : ℕ}
    {prime : Fin r → ℕ} (u : EuclideanSpace ℝ (Fin r))
    {c κ R b δ m : ℝ} (hsep : PrimeLogSeparation prime c κ) (hc : 0 < c)
    (hκ : 0 ≤ κ) (hR : 1 ≤ R) (hb : 0 ≤ b) (hm : 0 < m)
    (hu : ∀ i, m ≤ u i) (hv : ∀ i, m ≤ spectralReciprocals prime i)
    (hnear : ∀ i, |u i - spectralReciprocals prime i| ≤ δ)
    (hbudget : 2 * R ^ b * (δ / m ^ 2) ≤ c * (R ^ b) ^ (-κ) / 2)
    {p q : Fin r} (hpq : p ≠ q) (ref : Fin r) (z : Fin r → ℤ)
    (hp : |(z p : ℝ)| ≤ R ^ b) (hq : |(z q : ℝ)| ≤ R ^ b) :
    let g := min 1 (c / 2) * R ^ (-(b * κ))
    let a := clockWallCovector u p q (clockWallReferenceProjection u ref (integerEuclideanCast r z))
    0 < g ∧ g ≤ 1 ∧ (a = 0 ↔ z p = 0 ∧ z q = 0) ∧ (a ≠ 0 → g ≤ |a|) := by
  have hRpos : 0 < R := by linarith
  have hB := Real.one_le_rpow hR hb
  have heq : (R ^ b) ^ (-κ) = R ^ (-(b * κ)) := by
    rw [← Real.rpow_mul hRpos.le]
    congr 1
    ring
  have hpow : 0 < R ^ (-(b * κ)) := Real.rpow_pos_of_pos hRpos _
  have hg : 0 < min 1 (c / 2) * R ^ (-(b * κ)) :=
    mul_pos (lt_min (by norm_num) (half_pos hc)) hpow
  have hmin : min 1 (c / 2) * R ^ (-(b * κ)) ≤ c * (R ^ b) ^ (-κ) / 2 := by
    calc
      _ ≤ (c / 2) * R ^ (-(b * κ)) := mul_le_mul_of_nonneg_right (min_le_right _ _) hpow.le
      _ = _ := by rw [heq]; ring
  dsimp only
  rw [clockWallCovector_reference_integer u (hm.trans_le (hu p)).ne'
    (hm.trans_le (hu q)).ne']
  refine ⟨hg, ?_, ordinary_wall_ray_zero_iff hsep hc hB hm hu hv hnear hbudget hpq hp hq, ?_⟩
  · calc
      _ ≤ 1 * R ^ (-(b * κ)) := mul_le_mul_of_nonneg_right (min_le_left _ _) hpow.le
      _ ≤ 1 := by
        rw [one_mul]
        exact Real.rpow_le_one_of_one_le_of_nonpos hR (neg_nonpos.mpr (mul_nonneg hb hκ))
  · intro ha
    have hpair : z p ≠ 0 ∨ z q ≠ 0 := by
      by_contra! h
      exact ha (by simp [h.1, h.2])
    apply hmin.trans
    simpa only [div_eq_mul_inv] using
      ordinary_wall_ray_separation hsep hB hm hu hv hnear hbudget hpq hpair hp hq

/-- The restriction of the wall covector is bounded below by any certified transverse vector. -/
theorem clockWallCovector_norm_lower_of_reference_integer {r : ℕ}
    (u : EuclideanSpace ℝ (Fin r)) (p q ref : Fin r) (z : Fin r → ℤ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (hz : clockWallReferenceProjection u ref (integerEuclideanCast r z) ∈ V)
    {B g : ℝ} (hB : 0 ≤ B) (hh : ∀ i, |(z i : ℝ)| ≤ B)
    (hg : 0 < g)
    (hgap : g ≤ |clockWallCovector u p q (clockWallReferenceProjection u ref
      (integerEuclideanCast r z))|) :
    g / ((1 + ‖u‖ / |u ref|) * (Real.sqrt r * B)) ≤
      ‖(clockWallCovector u p q).comp V.subtypeL‖ := by
  let y : V := ⟨_, hz⟩
  let ℓ := (clockWallCovector u p q).comp V.subtypeL
  let M := (1 + ‖u‖ / |u ref|) * (Real.sqrt r * B)
  have hne : z ≠ 0 := by
    intro he
    simp only [he, map_zero, abs_zero] at hgap
    exact hg.not_ge hgap
  have hnorm : ‖y‖ ≤ M := by
    exact (clockWallReferenceProjection_norm u (integerEuclideanCast r z) ref).trans
      (mul_le_mul_of_nonneg_left (integerEuclideanCast_norm_bounds z hne hB hh).2 (by positivity))
  have hnormEval : |ℓ y| ≤ ‖ℓ‖ * ‖y‖ := by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm y
  have hbound : g ≤ ‖ℓ‖ * M :=
    hgap.trans (hnormEval.trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg ℓ)))
  have hM : 0 < M := by
    by_contra! h
    exact hg.not_ge (hbound.trans (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg ℓ) h))
  exact (div_le_iff₀ hM).mpr hbound

section Normal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

open scoped RealInnerProductSpace

/-- The positively oriented unit normal attains the dual norm of the wall covector. -/
theorem exists_wall_unit_normal (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) :
    ∃ e : E, ‖e‖ = 1 ∧ ℓ e = ‖ℓ‖ ∧ ∀ x, ℓ x = 0 → ⟪e, x⟫ = 0 := by
  let v := (InnerProductSpace.toDual ℝ E).symm ℓ
  have hnorm : ‖v‖ = ‖ℓ‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map ℓ
  have hv : 0 < ‖v‖ := hnorm ▸ norm_pos_iff.mpr hℓ
  have happly (x : E) : ⟪v, x⟫ = ℓ x := InnerProductSpace.toDual_symm_apply
  have hs : ℓ v = ‖v‖ ^ 2 := (happly v).symm.trans (real_inner_self_eq_norm_sq v)
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']
  · rw [map_smul, smul_eq_mul, hs, ← hnorm, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hv.ne', one_mul]
  · intro x hx
    rw [real_inner_smul_left, happly, hx, mul_zero]

/-- The common prime factor in the ordinary jump preserves a positive bound for the unit normal. -/
theorem exists_wall_unit_normal_jump (ℓ : E →L[ℝ] ℝ) {p q g : ℝ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hg : 0 < g) (hℓ : g ≤ ‖ℓ‖) :
    ∃ e : E, ‖e‖ = 1 ∧ (∀ x, ℓ x = 0 → ⟪e, x⟫ = 0) ∧
      g ≤ (p - 1) * (q - 1) * |ℓ e| := by
  have hpos := hg.trans_le hℓ
  obtain ⟨e, he, hval, hortho⟩ := exists_wall_unit_normal ℓ (norm_pos_iff.mp hpos)
  refine ⟨e, he, hortho, hℓ.trans ?_⟩
  rw [hval, abs_of_nonneg (norm_nonneg _)]
  have hp' : 1 ≤ p - 1 := by linarith
  have hq' : 1 ≤ q - 1 := by linarith
  have hprod : 1 ≤ (p - 1) * (q - 1) := by nlinarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod (norm_nonneg ℓ)

end Normal
end Erdos269Proof

end
