import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomAlgebra

/-!
Positivity by counting visits to the support. Dividing its indicator by
the number of visits gives a partition of unity on every orbit that
contributes to the pairing. No fundamental domain is required.
-/

noncomputable section
namespace Dwork.Tau.Mean.Geom
open MeasureTheory
open scoped ComplexConjugate

def hit (F : Point → ℂ) : Point → ℂ :=
  (Function.support F).indicator (fun _ => 1)

variable {F G : Point → ℂ} {w : Point}

theorem hit_of_ne (hw : F w ≠ 0) : hit F w = 1 :=
  Set.indicator_of_mem (show w ∈ Function.support F from hw) _

theorem hit_of_eq (hw : F w = 0) : hit F w = 0 :=
  Set.indicator_of_notMem (show w ∉ Function.support F from fun h => h hw) _

theorem MatTest.hit_test (hF : MatTest F) : MatTest (hit F) := by
  refine hF.of_support (stronglyMeasurable_const.indicator
    (measurableSet_support hF.measurable.measurable)) (fun w h h' => h (hit_of_eq h')) 1 ?_
  intro w h
  rw [hit_of_ne (show F w ≠ 0 from fun h' => h (hit_of_eq h')),norm_one]

variable (r : ℕ)

theorem MatTest.orbit_hit_ge (hF : MatTest F) (hw : F w ≠ 0) :
    1 ≤ (orbit r (hit F) w).re := by
  obtain ⟨s,hs⟩ := hF.overlap r hF.hit_test
  have he : orbit r (hit F) w = ∑ γ ∈ s, hit F (act (realSL γ) w) :=
    tsum_eq_sum fun γ hγ => by_contra fun hn => hγ (hs w hw γ hn)
  have hone : hit F (act (realSL ((1 : Γ r).val)) w) = 1 := by
    change hit F (act (realSL 1) w) = 1
    rw [map_one,act_one,hit_of_ne hw]
  have hm : (1 : Γ r) ∈ s := hs w hw _ (hone.symm ▸ one_ne_zero)
  rw [he,Complex.re_sum]
  apply le_trans _ (Finset.single_le_sum _ hm)
  · rw [hone,Complex.one_re]
  · intro γ _
    by_cases h : F (act (realSL γ) w) = 0
    · rw [hit_of_eq h,Complex.zero_re]
    · rw [hit_of_ne h,Complex.one_re]
      exact zero_le_one

private def weight (F : Point → ℂ) (w : Point) : ℂ := hit F w / orbit r (hit F) w

private theorem weight_eq_zero (hw : F w = 0) : weight r F w = 0 := by
  rw [weight,hit_of_eq hw,zero_div]

private theorem MatTest.weight_test (hF : MatTest F) : MatTest (weight r F) := by
  obtain ⟨s,hs⟩ := hF.overlap r hF.hit_test
  have he : weight r F =
      fun w => hit F w / (∑ γ ∈ s, hit F (act (realSL γ) w)) := by
    funext w
    by_cases hw : F w = 0
    · rw [weight_eq_zero r hw, hit_of_eq hw, zero_div]
    · have hi : orbit r (hit F) w = ∑ γ ∈ s, hit F (act (realSL γ) w) :=
        tsum_eq_sum fun γ hγ => by_contra fun hn => hγ (hs w hw γ hn)
      rw [weight,hi]
  refine hF.of_support ?_ (fun w h h' => h (weight_eq_zero r h')) 1 ?_
  · rw [he]
    exact hF.hit_test.measurable.div (s.stronglyMeasurable_fun_sum fun γ _ =>
      hF.hit_test.measurable.comp_measurable (measurable_act (realSL γ)))
  · intro w h
    have hw : F w ≠ 0 := fun h' => h (weight_eq_zero r h')
    have hh := (hF.orbit_hit_ge r hw).trans (Complex.re_le_norm _)
    rw [weight,hit_of_ne hw,norm_div,norm_one]
    exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hh)).mpr (by simpa using hh)

private theorem MatTest.weight_re (hF : MatTest F) (w : Point) : 0 ≤ (weight r F w).re := by
  by_cases hw : F w = 0
  · rw [weight_eq_zero r hw,Complex.zero_re]
  · rw [weight,hit_of_ne hw,Complex.div_re,Complex.one_im,Complex.one_re,zero_mul,zero_div,add_zero,
      one_mul]
    exact div_nonneg (zero_le_one.trans (hF.orbit_hit_ge r hw)) (Complex.normSq_nonneg _)

private theorem MatTest.orbit_weight (hF : MatTest F) :
    ∀ᵐ w ∂μ, F w ≠ 0 → orbit r (weight r F) w = 1 := by
  have hh := ae_all_iff.mpr (orbit_act_ae r (hit F))
  filter_upwards [hh] with w hw
  intro hf
  have hn : orbit r (hit F) w ≠ 0 := by
    intro h
    have hk := hF.orbit_hit_ge r hf
    rw [h,Complex.zero_re] at hk
    exact one_ne_zero (le_antisymm hk zero_le_one)
  calc
    orbit r (weight r F) w =
        ∑' γ : Γ r, hit F (act (realSL γ) w) / orbit r (hit F) w :=
      tsum_congr fun γ => congrArg (hit F (act (realSL γ) w) / ·) (hw γ)
    _ = 1 := by rw [tsum_div_const]; exact div_self hn

theorem orbit_mul_orbit_ae (F G : Point → ℂ) :
    ∀ᵐ w ∂μ, orbit r (fun z => F z * conj (orbit r G z)) w =
      orbit r F w * conj (orbit r G w) := by
  have hh := ae_all_iff.mpr (orbit_act_ae r G)
  filter_upwards [hh] with w hw
  unfold orbit
  rw [← tsum_mul_right]
  exact tsum_congr fun γ => congrArg (fun z => F (act (realSL γ) w) * conj z) (hw γ)

theorem MatTest.dot_nonneg (hF : MatTest F) : 0 ≤ (dot r F F).re := by
  let H (w : Point) := F w * conj (orbit r F w)
  have hH : MatTest H := hF.mul_orbit r hF
  have hW := hF.weight_test r
  have he : dot r F F = dot r H (weight r F) := by
    apply integral_congr_ae
    filter_upwards [hF.orbit_weight r] with w hw
    by_cases hf : F w = 0
    · simp [H,hf]
    · rw [hw hf,map_one,mul_one]
  rw [he,hH.dot_conj r hW,Complex.conj_re]
  have hi := hW.integrable_dot r hH
  change 0 ≤ RCLike.re (∫ w, weight r F w * conj (orbit r H w) ∂μ)
  rw [← integral_re hi]
  apply integral_nonneg_of_ae
  filter_upwards [orbit_mul_orbit_ae r F F] with w hw
  change 0 ≤ (weight r F w * conj (orbit r (fun z => F z * conj (orbit r F z)) w)).re
  rw [hw,Complex.mul_conj,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonneg (hF.weight_re r w) (Complex.normSq_nonneg _)

private theorem quadratic_bound {a b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (h : ∀ x : ℝ, 0 ≤ a - 2 * x * t + x ^ 2 * t * b) : t ≤ a * b := by
  rcases ht.eq_or_lt with he|hp
  · have h' : 0 ≤ a := by simpa using h 0
    exact he.symm.le.trans (mul_nonneg h' hb)
  have hd : discrim (t * b) (-2 * t) a ≤ 0 := by
    apply discrim_le_zero
    intro x
    linarith [h x]
  unfold discrim at hd
  exact le_of_mul_le_mul_left (a := 4 * t) (by linarith) (by positivity)

theorem MatTest.norm_dot_sq_le (hF : MatTest F) (hG : MatTest G) :
    ‖dot r F G‖ ^ 2 ≤ (dot r F F).re * (dot r G G).re := by
  let c := dot r F G
  have hswap : dot r G F = conj c := hG.dot_conj r hF
  refine quadratic_bound (hG.dot_nonneg r) (sq_nonneg _) (fun x => ?_)
  let z := (x : ℂ) * c
  let H (w : Point) := F w - z * G w
  have hH : MatTest H := hF.sub_mul hG z
  have h := hH.dot_nonneg r
  have he : dot r H H = dot r F F - z * conj c - conj z * (c - z * dot r G G) := by
    rw [hH.dot_conj r hH]
    rw [show dot r H H = dot r F H - z * dot r G H from hF.dot_sub_mul r hG hH z,
      hF.dot_conj r hH,hG.dot_conj r hH]
    rw [map_sub,map_mul,starRingEnd_self_apply,starRingEnd_self_apply]
    rw [show dot r H F = dot r F F - z * dot r G F from hF.dot_sub_mul r hG hF z,
      show dot r H G = dot r F G - z * dot r G G from hF.dot_sub_mul r hG hG z, hswap]
  have hk : dot r H H =
      dot r F F - 2 * x * (Complex.normSq c : ℂ) +
        (x : ℂ) ^ 2 * (Complex.normSq c : ℂ) * dot r G G := by
    rw [he,← Complex.mul_conj]
    dsimp [z]
    rw [map_mul,Complex.conj_ofReal]
    ring
  rw [hk] at h
  rw [← Complex.normSq_eq_norm_sq]
  change 0 ≤ (dot r F F).re - 2 * x * Complex.normSq c +
    x ^ 2 * Complex.normSq c * (dot r G G).re
  rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_pow,← Complex.ofReal_mul, Complex.add_re, Complex.sub_re,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at h
  exact h

theorem dot_nonneg (hF : ChartTest F) : 0 ≤ (dot r F F).re :=
  hF.mat.dot_nonneg r

theorem norm_dot_sq_le (hF : ChartTest F) (hG : ChartTest G) :
    ‖dot r F G‖ ^ 2 ≤ (dot r F F).re * (dot r G G).re :=
  hF.mat.norm_dot_sq_le r hG.mat

theorem fricke_norm_dot_sq_le (hF : ChartTest F) (hG : ChartTest G) :
    ‖dot r F (G ∘ act (τ r))‖ ^ 2 ≤ (dot r F F).re * (dot r G G).re := by
  have h := hF.mat.norm_dot_sq_le r (hG.mat.translate (τ r))
  rwa [hG.mat.dot_fricke r hG.mat] at h

end Dwork.Tau.Mean.Geom
