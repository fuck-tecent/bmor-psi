import Conjectures.Goldbach.Anon05Sign.AsPLarge
import Conjectures.Goldbach.Anon05Sign.AsLoss
import Conjectures.Goldbach.Anon05Sign.AsTwist

open GaussDisk GaussianChen Finset Filter Real
open scoped Classical
noncomputable section
namespace As05

def AsMiddleAt (Y : ℝ) : Prop :=
  ∀ (q : G) (χ : Fn) (m : ℤ) (t : ℝ), Twist q χ m → N q ≤ log Y ^ 2 →
    ‖freq m t‖ ≤ Y^(1/4:ℝ) → (m ≠ 0 ∨ log Y ^ 8 ≤ |t|) →
    ‖∑ z ∈ (disk Y).erase 0, wave χ m t z‖ < Y / log Y ^ 4

def AsHighAt (Y : ℝ) : Prop :=
  ∀ (q : G) (χ : Fn) (m : ℤ) (t : ℝ), Twist q χ m → N q ≤ log Y ^ 2 →
    Y^(1/4:ℝ) ≤ ‖freq m t‖ → ‖freq m t‖ ≤ exp ((log Y)^(1.005:ℝ)) →
    ‖∑ z ∈ (disk Y).erase 0, wave χ m t z‖ < Y / log Y ^ 4

theorem range_comp {X Y : ℝ} (hx : 6 ≤ X) (hl : 1 ≤ log X)
    (he : 2 ≤ log X ^ (0.003995:ℝ))
    (hy : exp (log X ^ (1-0.001:ℝ)) ≤ Y) (hy' : Y ≤ X) :
    log X ≤ log Y ^ 2 ∧ 6*X ≤ exp ((log Y)^(1.005:ℝ)) ∧
    log Y ^ 8 ≤ log X ^ 10 ∧ Y / log Y ^ 4 ≤ Y / log X ^ 2 := by
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < log X := by linarith
  have hy0 := (exp_pos _).trans_le hy
  have hl' := log_le_log (exp_pos _) hy
  rw [log_exp] at hl'
  have hp : 1 ≤ log Y := (Real.one_le_rpow hl (by norm_num)).trans hl'
  have hq := log_le_log hy0 hy'
  have h₂ : log X ≤ log Y ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hl' 2)
    rw [← Real.rpow_mul_natCast hl0.le]
    exact Real.self_le_rpow_of_one_le hl (by norm_num)
  refine ⟨h₂,?_,?_,?_⟩
  · have h₁ : 2 * log X ≤ (log Y)^(1.005:ℝ) := by
      refine (mul_le_mul_of_nonneg_right he hl0.le).trans ?_
      refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hl' (by norm_num : (0:ℝ) ≤ 1.005))
      rw [← Real.rpow_mul hl0.le,show (1-0.001:ℝ)*1.005 = 0.003995+1 by norm_num,
        Real.rpow_add hl0,Real.rpow_one]
    refine le_trans ?_ (exp_le_exp.mpr h₁)
    rw [two_mul,exp_add,exp_log hx0]
    nlinarith
  · exact (pow_le_pow_left₀ (by linarith) hq 8).trans
      (pow_le_pow_right₀ hl (by decide))
  · exact div_le_div_of_nonneg_left hy0.le (by positivity)
      ((pow_le_pow_left₀ hl0.le h₂ 2).trans_eq (by ring))

theorem freq_range {X : ℝ} (m : ℤ) (t : ℝ) (hm : (|m|:ℝ) ≤ X) (ht : |t| ≤ X) :
    ‖freq (2*m) (2*t)‖ ≤ 6*X := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_intCast, Complex.norm_I, mul_one,abs_mul,Int.cast_mul,Int.cast_ofNat,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  norm_num
  linarith

theorem dist_shift {q : G} {χ : Fn} {m : ℤ} {t X Y : ℝ}
    (h : Twist q χ m) (hq : N q ≤ log X) (hm : (|m|:ℝ) ≤ X) (ht : |t| ≤ X)
    (ht' : ¬ (m = 0 ∧ |t| ≤ log X ^ 10))
    (hx : 6 ≤ X) (hl : 1 ≤ log X) (he : 2 ≤ log X ^ (0.003995:ℝ))
    (hy : exp (log X ^ (1-0.001:ℝ)) ≤ Y) (hy' : Y ≤ X)
    (hM : AsMiddleAt Y) (hH : AsHighAt Y) :
    ‖∑ z ∈ (disk Y).erase 0, wave (fun z => χ z ^ 2) (2*m) (2*t) z‖ <
      Y / log X ^ 2 := by
  obtain ⟨ha,hb,hc,hd⟩ := range_comp hx hl he hy hy'
  refine lt_of_lt_of_le ?_ hd
  rcases le_total ‖freq (2*m) (2*t)‖ (Y^(1/4:ℝ)) with hm'|hm'
  · refine hM q _ _ _ h.sq (hq.trans ha) hm' ?_
    by_cases h0 : m = 0
    · right
      have hg : log X^10 < |t| := lt_of_not_ge (fun hle => ht' ⟨h0,hle⟩)
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [abs_nonneg t]
    · exact Or.inl (mul_ne_zero (by norm_num) h0)
  · exact hH q _ _ _ h.sq (hq.trans ha) hm' ((freq_range m t hm ht).trans hb)

theorem distinct_bound
    (lowRadial : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ (q : G) (χ : Fn) (t : ℝ),
      Twist q χ 0 → N q ≤ log X → |t| ≤ log X ^ 10 →
      c * log (log X) ≤ B2.twistLoss X Lf 0 χ 0 t)
    (medium : ∀ᶠ Y : ℝ in atTop, AsMiddleAt Y)
    (high : ∀ᶠ Y : ℝ in atTop, AsHighAt Y) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      c * log (log X) ≤ GaussDisk.D X (log X) X X Lf 0 := by
  obtain ⟨c,hc,low⟩ := lowRadial
  let δ := (0.001/100:ℝ)^2 / 16
  refine ⟨min c δ,lt_min hc (by dsimp [δ]; norm_num),?_⟩
  obtain ⟨T,hT⟩ := eventually_atTop.mp (medium.and high)
  have hh := asLarge (by norm_num : (0:ℝ) < 0.001) (by norm_num)
  have ht := tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1-0.001)).comp tendsto_log_atTop)
  have he := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.003995)).comp tendsto_log_atTop
  filter_upwards [low,hh,ht.eventually (eventually_ge_atTop T),
    he.eventually (eventually_ge_atTop 2),eventually_ge_atTop (6:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hlo hh' hT' he' hx hl
  have hx0 : 0 ≤ X := by linarith
  have hlog := log_nonneg hl
  apply le_csInf
  · refine ⟨_,1,(fun _ => 1),0,0,by simp,by simpa,by simp [hx0],by simp [hx0],
      fun _ _ _ => rfl,fun _ _ => by simp,fun z hz => ?_,fun u _ => by simp,rfl⟩
    exact (hz isCoprime_one_right).elim
  rintro _ ⟨q,χ,m,t,hq₁,hq₂,hm,ht,hper,hmul,hvan,hunit,rfl⟩
  have htq : Twist q χ m := ⟨fun h => by norm_num [h] at hq₁,hper,hmul,hvan,hunit⟩
  by_cases hs : m = 0 ∧ |t| ≤ log X ^ 10
  · obtain ⟨rfl,hsmall⟩ := hs
    exact (mul_le_mul_of_nonneg_right (min_le_left c δ) hlog).trans (hlo q χ t htq hq₂ hsmall)
  by_contra! hbad
  have hcost := (square_loss X hx0 htq t).trans
    (show 16 * B2.twistLoss X Lf 0 χ m t ≤ (0.001/100:ℝ)^2 * log (log X) from by
      have hb := hbad.trans_le (mul_le_mul_of_nonneg_right (min_le_right c δ) hlog)
      dsimp only [δ] at hb
      linarith only [hb])
  obtain ⟨Y,hy,hy',hY⟩ := hh' _ (wave_bound htq.sq (2*t)) (wave_mul htq.sq (2*t))
    (fun _ hu => wave_units htq.sq (2*t) hu) hcost
  obtain ⟨hM,hH⟩ := hT Y (le_trans hT' hy)
  exact hY.not_gt (dist_shift htq hq₂ hm ht hs hx hl he' hy hy' hM hH)

end As05
