import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.SmoothSlice
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.Sides

/- LongPower -/
section SourceLongPower

namespace WangWide

theorem pointwise_constant {X K D t : ℝ} (hX : 1 ≤ X) (hK : 0 < K)
    (hD : 0 < D) (he : ell X ≤ X^t) :
    20736*K*(D*X^t)*X^t*(ell X)^3 ≤ (20736*K*D)*X^(5*t) := by
  have he0 : 0 ≤ ell X := le_trans zero_le_one (one_le_ell hX)
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  calc
    _ ≤ 20736*K*(D*X^t)*X^t*(X^t)^3 := by gcongr
    _ = _ := by
      rw [show 5*t = t+t+(t+t+t) by ring,Real.rpow_add hX0,Real.rpow_add hX0,
        Real.rpow_add hX0, Real.rpow_add hX0]
      ring

set_option maxHeartbeats 850000 in
theorem envelope_constant {X a r ρ t A η B L : ℝ}
    (hx : 1 ≤ X) (hra : 2*r ≤ a) (hrρ : 2*r ≤ ρ)
    (ht : 0 ≤ t) (htr : 13*t ≤ r) (hA : X^a ≤ A) (hη : 0 < η)
    (hL0 : 0 ≤ L) (hL : L ≤ X^t) :
    2*(B*X^(5*t))^2 * ((X^((1+a)/2-r))^2*((η^2)⁻¹*A⁻¹) +
       16*L^2*(η^2)⁻¹*X*(A⁻¹+X^t/X^ρ)) ≤ (66*B^2)/η^2*X^(1-r) := by
  have hx0 : 0 < X := zero_lt_one.trans_le hx
  have hA0 : 0 < A := (Real.rpow_pos_of_pos hx0 a).trans_le hA
  have hi : A⁻¹ ≤ X^(-a) := by
    rw [Real.rpow_neg hx0.le]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < X^a) hA
  have hi' : A⁻¹ ≤ X^(t-2*r) :=
    hi.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
  have hj : X^t/X^ρ ≤ X^(t-2*r) := by
    rw [← Real.rpow_sub hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hu : (X^((1+a)/2-r))^2*((η^2)⁻¹*A⁻¹) ≤ (η^2)⁻¹*X^(1-2*r+3*t) := by
    calc
      _ ≤ (X^((1+a)/2-r))^2*((η^2)⁻¹*X^(-a)) := by gcongr
      _ = (η^2)⁻¹*((X^((1+a)/2-r))^2*X^(-a)) := by ring
      _ = (η^2)⁻¹*X^(1-2*r) := by
        rw [sq (X^_), ← Real.rpow_add hx0, ← Real.rpow_add hx0,
          show (1+a)/2-r+((1+a)/2-r)+ -a=1-2*r by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by positivity)
  have hv : 16*L^2*(η^2)⁻¹*X*(A⁻¹+X^t/X^ρ) ≤ 32*((η^2)⁻¹*X^(1-2*r+3*t)) := by
    calc
      _ ≤ 16*(X^t)^2*(η^2)⁻¹*X*(X^(t-2*r)+X^(t-2*r)) := by gcongr
      _ = 32*((η^2)⁻¹*(X^t*X^t*X^(1:ℝ)*X^(t-2*r))) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0,
        show t+t+1+(t-2*r) = 1-2*r+3*t by ring]
  calc
    _ ≤ 2*(B*X^(5*t))^2*((η^2)⁻¹*X^(1-2*r+3*t)+32*((η^2)⁻¹*X^(1-2*r+3*t))) :=
      mul_le_mul_of_nonneg_left (add_le_add hu hv) (by positivity)
    _ = (66*B^2)/η^2*(X^(5*t)*X^(5*t)*X^(1-2*r+3*t)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hx0,← Real.rpow_add hx0]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by positivity)

end WangWide

end SourceLongPower

/- LongSide -/
section SourceLongSide

namespace WangBoxBudget

open WangWide GoldbachT12 Filter Finset

set_option maxHeartbeats 1700000 in
theorem long_side {a b ρ y r : ℝ} (hr : 0 < r) (hra : 2*r ≤ a) (hrρ : 2*r ≤ ρ) :
    longSide a b ρ y r := by
  unfold longSide
  intro T indices phase twistBound
  let t := r/16
  have ht : 0 < t := by unfold t; linarith
  have hz : 1/2 ≤ (1+a)/2-r := by linarith
  have hρ : 0 < ρ := by linarith
  refine ⟨r,hr,?_⟩
  intro K₀ Kspan hK₀ _ D hD
  have hk0 : 0 < K₀ := zero_lt_one.trans_le hK₀
  have hd := hD t ht
  let B : ℝ := 20736*K₀*D t
  refine ⟨66*B^2,by unfold B; positivity,?_⟩
  have hkX : ∀ᶠ X : ℕ in atTop, K₀ ≤ (X:ℝ) := tendsto_atTop.mp tendsto_natCast_atTop_atTop K₀
  filter_upwards [eventually_ge_atTop (64:ℕ),hkX,eventually_pow_ge hρ 8,
    eventually_divisors ht,eventually_logs ht] with X hx hKX hxρ hdiv hel
  have hx64 : 64 ≤ (X:ℝ) := by exact_mod_cast hx
  have hx1 : 1 ≤ (X:ℝ) := by linarith only [hx64]
  have hx0 : 0 < (X:ℝ) := zero_lt_one.trans_le hx1
  intro A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' _ hη _
          hk hq hβ hchart hc hY hd₁ hd₂ _ hprod' _ hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
          hlo hluo _ hord hlarge
  let ch : WideFareyChart X :=
    ⟨⟨k,q,β,hk,hq,hβ,fun α => (hchart α).1,fun α => (hchart α).2.1,
    fun α => (hchart α).2.2.1,fun α => (hchart α).2.2.2.1⟩,fun α => (hchart α).2.2.2.2⟩
  have hA0 : 0 < (A.card:ℝ) := (Real.rpow_pos_of_pos hx0 a).trans_le hA'
  have hdivX : ∀ m ∈ Icc 1 X, (m.divisors.card:ℝ) ≤ (X:ℝ)^t := by
    intro m hm
    obtain ⟨hm1,hmx⟩ := mem_Icc.mp hm
    exact hdiv _ hm1 ((Nat.cast_le.mpr hmx).trans
      (le_mul_of_one_le_left hx0.le (by linarith only [hx1])))
  have hdivY : ∀ m ∈ Icc 1 ⌊4*Y*D₁⌋₊, (m.divisors.card:ℝ) ≤ (X:ℝ)^t := by
    intro m hm
    obtain ⟨hm1,hmx⟩ := mem_Icc.mp hm
    have hY0 : 0 < Y := zero_lt_one.trans_le hY
    have hd₁0 : 0 < D₁ := zero_lt_one.trans_le hd₁
    have hu' := (le_mul_of_one_le_right (by positivity : 0 ≤ Y*D₁) hd₂).trans
      (hprod'.trans (mul_le_mul_of_nonneg_right hKX hx0.le))
    refine hdiv _ hm1 ((Nat.cast_le.mpr hmx).trans ((Nat.floor_le (by positivity)).trans ?_))
    linarith only [hu']
  have hil : (X:ℝ)^(1-((1+a)/2-r)) ≤ D₂ := by
    rw [show 1-((1+a)/2-r) = (1-a)/2+r by ring]
    exact hlarge
  let F := box c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂
  have hbound : ∀ α, (X:ℝ)^ρ ≤ ch.toFareyChart.height α →
      ‖F α‖ ≤ (B*(X:ℝ)^(5*t))*((X:ℝ)^((1+a)/2-r)+(X:ℝ)/ch.toFareyChart.height α) := by
    intro α hα
    have hh := hxρ.trans hα
    have hhp : 0 < ch.toFareyChart.height α := (Real.rpow_pos_of_pos hx0 ρ).trans_le hα
    refine (pointwise_long (L := L) (L₁ := L₁) ch α hh b₁ b₂ hx64 hK₀ hKX hz hil hY hd₁
      hord hprod' (by linarith only [hY,hl,hlu]) hu (by linarith only [hd₁,hl₁,hlu₁]) hu₁
      (by linarith only [hd₂,hl₂]) (by linarith only [hd₂,hl₂,hlu₂]) hu₂
      (by linarith only [hlo,hx64]) (by linarith only [hlo,hx64,hluo])
      (by positivity) (by positivity) (hc.2 t ht).1 hdivY).trans ?_
    exact mul_le_mul_of_nonneg_right (pointwise_constant hx1 hk0 hd hel.1) (by positivity)
  have hh := finite_envelope (by omega : 1 ≤ X) ch hA0 hA hη (by positivity)
    hdivX F (box_continuous ..) hbound
  exact hh.trans (envelope_constant hx1 hra hrρ ht.le (by unfold t; linarith only [hr])
    hA' hη (by positivity) hel.2)

theorem short_coefficient_range {a b ρ y : ℝ} (hρ : 0 < ρ) (hρa : ρ ≤ a) (hy : y < a) :
    fixedTarget a b ρ y :=
  fixed_of_y_lt hρ hy fun _ hr hr' => long_side hr (by linarith) (by linarith)

theorem target_iff_remaining :
    Target ↔
    ∀ a b ρ y : ℝ, 1/30 < a → a < 1/6 → 0 ≤ b → b ≤ 1-a →
      0 < ρ → ρ < min (a/2) (1/30) →
      a ≤ y → y < 1/4+min (3*(a+b)/38) (9*a/50) →
      core a b ρ y (ρ/2) (a/200) := by
  rw [target_iff_long_and_core]
  constructor
  · intro hp a b ρ y ha ha' hb hb' hρ hρ' hy hy'
    exact (hp a b ρ y ha ha' hb hb' hρ hρ' (by linarith) hy').2
  intro hp a b ρ y ha ha' hb hb' hρ hρ' hy hy'
  have hρa := (lt_min_iff.mp hρ').1
  refine ⟨long_side (by linarith) (by linarith) (by linarith),?_⟩
  rcases le_or_gt a y with h | h
  · exact hp a b ρ y ha ha' hb hb' hρ hρ' h hy'
  have hh : y < 1/4 + 9*a/50 := hy'.trans_le (add_le_add_right (min_le_right _ _) _)
  exact ((fixed_iff_long_and_core ha ha' (by linarith : 0 < ρ/2) (by linarith)
    (by linarith : 0 < a/200) le_rfl hh).mp
      (short_coefficient_range hρ (by linarith) h)).2

end WangBoxBudget

end SourceLongSide
