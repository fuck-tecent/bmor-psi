import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.OuterBand

/-!
Reduction to the three short integer frequency intervals. The accumulated
Fourier tail uses the exponent 2(522/1000) - 3/10 + 3/100 = 387/500,
strictly below the power required in the final discrepancy.
-/

noncomputable section
open Finset Filter Dwork.Tau

namespace Dwork.FKM

theorem eventually_freqScale :
    ∀ᶠ X : ℕ in atTop, ∀ {p U : ℕ}, 0 < p → (X:ℝ)^(216/1000:ℝ) ≤ U →
      0 < freqScale X p U ∧ 4 * freqScale X p U < p := by
  have ht : Tendsto (fun X : ℕ => (X:ℝ)^(1/10:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_gt_atTop 4)]
    with X hx h p U hp hU
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hx0 : 0 < (X:ℝ) := by linarith
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp
  have hU0 : 0 < (U:ℝ) := lt_of_lt_of_le (by positivity) hU
  have hineq : 4 * (X:ℝ)^(4/10000:ℝ) < U := by
    calc
      _ < (X:ℝ)^(1/10:ℝ) * (X:ℝ)^(4/10000:ℝ) :=
        mul_lt_mul_of_pos_right h (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add hx0]
        exact (Real.rpow_le_rpow_of_exponent_le hx' (by norm_num :
          (1/10:ℝ) + 4/10000 ≤ 216/1000)).trans hU
  refine ⟨by unfold freqScale; positivity, ?_⟩
  rw [freqScale, show 4 * ((p:ℝ) / U * (X:ℝ)^(4/10000:ℝ)) =
    p * (4 * (X:ℝ)^(4/10000:ℝ)) / U by ring, div_lt_iff₀ hU0]
  exact mul_lt_mul_of_pos_left hineq hp0

private lemma taper_cost {X p U V W : ℕ} (hr : HardRange X p U V W) :
    8 * ((U:ℝ)*V*W) * ((p:ℝ)^2 * (X:ℝ)^(-(1/1000:ℝ))) ≤
      8 * ((p:ℝ)^2 * ((X:ℝ) * (X:ℝ)^(-(1/100000:ℝ)))) := by
  have hX := hr.x
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hv : (U:ℝ)*V*W ≤ X := by exact_mod_cast hr.vol
  calc
    _ ≤ 8 * (X:ℝ) * ((p:ℝ)^2 * (X:ℝ)^(-(1/100000:ℝ))) := by
      gcongr
      norm_num
    _ = _ := by ring

private def tailConst (C : ℝ) := 9 * (2:ℝ)^1000 * C^3

private lemma tail_rpow {X p : ℕ} (hx : (1:ℝ) ≤ X)
    (hp : (p:ℝ) ≤ (X:ℝ)^(522/1000:ℝ)) :
    (p:ℝ)^2 * ((X:ℝ)^(-(3/10:ℝ)) * ((X:ℝ)^(1/100:ℝ))^3) ≤
      (X:ℝ) * (X:ℝ)^(-(1/100000:ℝ)) := by
    have hx0 : 0 < (X:ℝ) := by linarith
    calc
      _ ≤ ((X:ℝ)^(522/1000:ℝ))^2 *
          ((X:ℝ)^(-(3/10:ℝ)) * ((X:ℝ)^(1/100:ℝ))^3) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp 2) (by positivity)
      _ = (X:ℝ)^(387/500:ℝ) := by
        rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_mul_natCast hx0.le,
          ← Real.rpow_add hx0, ← Real.rpow_add hx0]
        apply congrArg (fun t : ℝ => (X:ℝ)^t)
        norm_num
      _ ≤ (X:ℝ)^(1 + -(1/100000:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = _ := by rw [Real.rpow_add hx0, Real.rpow_one]

private lemma tail_algebra (c p t x y : ℝ) :
    9 * p * (t*x) * (c*y*p)^3 =
      (9 * t * c^3) * (p^2 * (p^2 * (x*y^3))) := by ring

private lemma tail_cost {X p U V W : ℕ} (hr : HardRange X p U V W)
    {C : ℝ} (hC : 1 ≤ C) :
    9 * (p:ℝ) * decay X * (C * (X:ℝ)^(1/100:ℝ) * p)^3 ≤
      tailConst C * ((p:ℝ)^2 * ((X:ℝ) * (X:ℝ)^(-(1/100000:ℝ)))) := by
  have hX := hr.x
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hc0 : 0 < C := by linarith
  have he := tail_rpow hx hr.qhi
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ (p:ℝ)^2)) (show 0 ≤ tailConst C by unfold tailConst; positivity))
  exact tail_algebra C p ((2:ℝ)^1000) ((X:ℝ)^(-(3/10:ℝ))) ((X:ℝ)^(1/100:ℝ))

private lemma final_dual_bound {C : ℝ} (hC : 1 ≤ C)
    {X p U V W : ℕ} [NeZero p] (hr : HardRange X p U V W)
    (hm : ∀ L : ℕ, fMass (p := p) (coef (Ioc 0 L)) ≤ C * (X:ℝ)^(1/100:ℝ) * p)
    (hu : WindowSize X p U) (hv : WindowSize X p V) (hw : WindowSize X p W)
    (hs : ∀ {L : ℕ}, (X:ℝ)^(216/1000:ℝ) ≤ L →
      0 < freqScale X p L ∧ 4 * freqScale X p L < p)
    {f g h : ZMod p → ℝ} (hf : IsWindow X U f) (hg : IsWindow X V g) (hh : IsWindow X W h)
    {a : ZMod p} (ha : IsUnit a)
    (H : ∀ x y z : ℤ, |x| ≤ 5 * (U:ℤ) → |y| ≤ 5 * (V:ℤ) → |z| ≤ 5 * (W:ℤ) →
        ‖tapered3 a (freqScale X p U) (freqScale X p V) (freqScale X p W) x y z‖ ≤
          (p:ℝ)^2 * (X:ℝ)^(-(1/1000:ℝ))) :
    ‖dual3 a (smoothCoef f) (smoothCoef g) (smoothCoef h)‖ ≤
      (tailConst C + 8) * ((p:ℝ)^2 * ((X:ℝ) * (X:ℝ)^(-(1/100000:ℝ)))) := by
  have hX : 0 < X := lt_of_lt_of_le (by decide) hr.x
  have hup : 0 < U := hr.upos
  have hvp : 0 < V := hup.trans_le hr.uv
  have hwp : 0 < W := hvp.trans_le hr.vw
  have hvlo := hr.ulo.trans (Nat.cast_le.mpr hr.uv)
  have hwlo := hvlo.trans (Nat.cast_le.mpr hr.vw)
  obtain ⟨p₁,p₂⟩ := hs hr.ulo
  obtain ⟨r₁,r₂⟩ := hs hvlo
  obtain ⟨t₁,t₂⟩ := hs hwlo
  have ht := dual3_tail hr.prime ha (cutMass_window hX hup hu hf hm)
    (cutMass_window hX hvp hv hg hm) (cutMass_window hX hwp hw hh hm)
  have hl := norm_dual3_cut (by positivity) hf hg hh hu hv hw p₁ r₁ t₁ p₂ r₂ t₂ H
  rw [add_mul]
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add (ht.trans (tail_cost hr hC)) (hl.trans (taper_cost hr)))

private lemma normalize_cost {p : ℕ} [NeZero p] (x c t : ℝ) :
    ((p:ℝ)^3)⁻¹ * (c * ((p:ℝ)^2 * (x*t)) + c * ((p:ℝ)^2 * (x*t))) =
      2*c * (x / p) * t := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp
  ring

theorem smoothBox_of_tapered (h : TaperedBound) : SmoothBox := by
  obtain ⟨C,hC,ht⟩ := total_bound (1/100) (by norm_num)
  refine ⟨2 * (tailConst C + 8), by unfold tailConst; positivity, ?_⟩
  filter_upwards [h,eventually_windowSizes,eventually_freqScale] with X hp hw hs
  intro p U V W _ hr f g j hf hg hj a b ha hb
  obtain ⟨hu,hv,hw⟩ := hw hr
  have hX : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X from le_trans (by decide) hr.x)
  have hpx : p ≤ X := by
    have h₁ := hr.qhi.trans (Real.rpow_le_rpow_of_exponent_le hX
      (by norm_num : (522:ℝ)/1000 ≤ 1))
    rw [Real.rpow_one] at h₁
    exact_mod_cast h₁
  have hm (L : ℕ) := ht X p 0 L hr.x hr.prime.two_le hpx
  have hbnd (a : ℕ) (ha : a.Coprime p) :=
    final_dual_bound hC hr hm hu hv hw (fun hL => hs hr.prime.pos hL)
      hf hg hj ((ZMod.isUnit_iff_coprime _ _).mpr ha)
      (hp p U V W hr a ((ZMod.isUnit_iff_coprime _ _).mpr ha))
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
    smoothN_diff hr.prime ha hb, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (hbnd a ha) (hbnd b hb))) (by positivity)).trans_eq
    (normalize_cost (p := p) _ _ _)

end Dwork.FKM
