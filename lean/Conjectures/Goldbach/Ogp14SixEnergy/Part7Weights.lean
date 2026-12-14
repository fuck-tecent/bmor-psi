import Conjectures.Goldbach.Ogp14SixEnergy.Part1Base

open Real Finset Filter Topology FiniteLevel AnalyticNumberTheory.PrimeDistribution
open scoped Classical
noncomputable section
namespace SixShift

lemma band_mass_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b - a - 2 * mertensOneBound ≤ ∑ l ∈ band a b, log l / (l:ℝ) := by
  have hl := abs_le.mp (abs_mertens_one_sub_log_le (one_le_exp ha))
  have hr := abs_le.mp (abs_mertens_one_sub_log_le (one_le_exp (ha.trans hab)))
  rw [log_exp] at hl hr
  have hs := sum_sdiff (f := fun l : ℕ => log l / (l:ℝ))
    (Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr hab)))
  unfold band
  linarith only [hs,hl.2,hr.1]

lemma decreasing {x y : ℝ} (hx : exp 1 ≤ x) (hy : x ≤ y) :
    log y / y ≤ log x / x := by
  have hx' := (exp_pos 1).trans_le hx
  have he := log_le_sub_one_of_pos (div_pos (hx'.trans_le hy) hx')
  rw [log_div (hx'.trans_le hy).ne' hx'.ne'] at he
  have he' := mul_le_mul_of_nonneg_right he hx'.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hx'.ne', one_mul] at he'
  have hlog : 1 ≤ log x := (le_log_iff_exp_le hx').mpr hx
  rw [div_le_div_iff₀ (hx'.trans_le hy) hx']
  nlinarith only [he',mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hlog)]

lemma abel (g w : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hg : ∀ n ≥ a, 0 ≤ ∑ p ∈ Nat.primesLE n, g p)
    (hw : ∀ n ≥ a, w (n+1) ≤ w n) :
    w b * (∑ p ∈ Nat.primesLE b, g p) - w a * (∑ p ∈ Nat.primesLE a, g p) ≤
      (∑ p ∈ Nat.primesLE b, w p * g p) - (∑ p ∈ Nat.primesLE a, w p * g p) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have step := mul_le_mul_of_nonneg_right (hw n hn) (hg n hn)
    rw [Nat.primesLE_succ]
    split
    · have hn' : n+1 ∉ Nat.primesLE n := by simp [Nat.mem_primesLE]
      rw [sum_insert hn', sum_insert hn']
      linarith only [step,ih]
    · linarith only [step,ih]

lemma count_eq (P : ℕ → Prop) (d : ℝ) (n : ℕ) :
    (∑ p ∈ Nat.primesLE n, ((if P p then 1 else 0) - d)) =
      ((primesTo n).filter P).card - d * (primesTo n).card := by
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    Nat.primesLE_eq_filter_Icc_two, mul_one, mul_comm _ d]
  rfl

lemma count_cap :
    ∀ᶠ n : ℕ in atTop, log n / (n:ℝ) * (primesTo n).card ≤ log 4 + 1 := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1)),
    eventually_gt_atTop (1:ℕ)] with n hn hn'
  have h1 : 1 < (n:ℝ) := by exact_mod_cast hn'
  have hl := log_pos h1
  have hp : 0 < (n:ℝ) := by linarith
  rw [Nat.floor_natCast, ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_two] at hn
  refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ log n / (n:ℝ))).trans ?_
  exact le_of_eq (by field_simp)

end SixShift

namespace SixEnergy

open SixShift

lemma weigh_comparison (P : ℕ → Prop) {c : ℝ} (hc : 0 ≤ c) {a b : ℕ}
    (ha : exp 1 ≤ (a:ℝ)) (hab : a ≤ b)
    (hcap : w a * (primesTo a).card ≤ log 4 + 1)
    (h : ∀ n ≥ a, c < ratio P n) :
    c * (∑ p ∈ Nat.primesLE b \ Nat.primesLE a, w p) - (log 4 + 1) ≤
      ∑ p ∈ (Nat.primesLE b \ Nat.primesLE a).filter P, w p := by
  let g : ℕ → ℝ := fun p => (if P p then 1 else 0) - c
  have hg (n : ℕ) (hn : a ≤ n) : 0 ≤ ∑ p ∈ Nat.primesLE n, g p := by
    unfold g
    rw [count_eq]
    by_cases he : (primesTo n).card = 0
    · rw [he, Nat.cast_zero, mul_zero, sub_zero]
      positivity
    exact sub_nonneg.mpr ((lt_div_iff₀ (by positivity : (0:ℝ) < (primesTo n).card)).mp (h n hn)).le
  have hw (n : ℕ) (hn : a ≤ n) : 0 ≤ w n :=
    div_nonneg (log_nonneg ((one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans
      (ha.trans (Nat.cast_le.mpr hn)))) (by positivity)
  have hstep (n : ℕ) (hn : a ≤ n) : w (n+1) ≤ w n :=
    decreasing (ha.trans (Nat.cast_le.mpr hn)) (Nat.cast_le.mpr (Nat.le_succ n))
  have hsum := SixShift.abel g w hab hg hstep
  rw [← sum_sdiff_eq_sub (Nat.primesLE_mono hab)] at hsum
  have hup : w a * (∑ p ∈ Nat.primesLE a, g p) ≤ log 4 + 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (hw a le_rfl)) hcap
    unfold g
    rw [count_eq]
    exact (sub_le_self _ (mul_nonneg hc (Nat.cast_nonneg _))).trans
      (Nat.cast_le.mpr (card_filter_le ..))
  have hlow := mul_nonneg (hw b hab) (hg b hab)
  have hs : ∀ p, w p * g p = (if P p then w p else 0) - c * w p := by
    intro p
    unfold g
    rw [mul_sub, mul_ite, mul_one, mul_zero, mul_comm _ c]
  simp_rw [hs] at hsum
  conv_rhs at hsum => rw [sum_sub_distrib, ← sum_filter, ← mul_sum]
  linarith only [hlow,hup,hsum]

theorem weights (P : ℕ → Prop) {d ε : ℝ} (hd : Tendsto (ratio P) atTop (𝓝 d)) (he : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ᶠ x : ℝ in atTop,
      (d-ε)*H ≤ ∑ p ∈ (SixShift.band (x-H) x).filter P, w p := by
  let c := d - ε/2
  have he' := half_pos he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.eventually (lt_mem_nhds (sub_lt_self d he')))
  filter_upwards [eventually_ge_atTop (0:ℝ),
    eventually_ge_atTop ((c*(2*mertensOneBound)+(log 4+1))/(ε/2))] with H hH hB
  have ht : Tendsto (fun x : ℝ => ⌊exp (x-H)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp (show Tendsto (fun x : ℝ => x-H) atTop atTop from by
      refine tendsto_atTop.2 fun y => ?_
      filter_upwards [eventually_ge_atTop (y+H)] with x hx
      linarith))
  have hf : Tendsto (fun x : ℝ => (⌊exp (x-H)⌋₊:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  filter_upwards [eventually_ge_atTop H, ht.eventually count_cap,
    ht.eventually (eventually_ge_atTop N), hf.eventually (eventually_ge_atTop (exp 1))] with x hx hcap hn ha
  by_cases hc : 0 ≤ c
  · have hab : x-H ≤ x := sub_le_self _ hH
    have hcomp := weigh_comparison P hc ha (Nat.floor_mono (exp_le_exp.mpr hab)) hcap
      (fun n h => hN n (hn.trans h))
    change c * (∑ p ∈ band (x-H) x, w p) - (log 4 + 1) ≤ _ at hcomp
    apply le_trans _ hcomp
    have hmass := mul_le_mul_of_nonneg_left (band_mass_lower (sub_nonneg.mpr hx) hab) hc
    rw [div_le_iff₀ he'] at hB
    unfold w c at *
    linarith only [hmass,hB]
  · refine le_trans (mul_nonpos_of_nonpos_of_nonneg (by unfold c at hc; linarith) hH) ?_
    exact sum_nonneg fun p hp => div_nonneg (log_nonneg (by
      exact_mod_cast (mem_band.mp (mem_filter.mp hp).1).1.one_le)) (by positivity)

end SixEnergy

namespace SixEnergy
open SixShift

theorem band_cap : ∀ᶠ H : ℝ in atTop, ∀ᶠ x : ℝ in atTop,
    (∑ p ∈ SixShift.band (x-H) x, w p) ≤ 2*H := by
  filter_upwards [eventually_ge_atTop (2*mertensOneBound),
    eventually_ge_atTop (0:ℝ)] with H hH h0
  filter_upwards [eventually_ge_atTop H] with x hx
  exact (band_mass (sub_nonneg.mpr hx) (sub_le_self _ h0)).trans (by linarith only [hH])

lemma point_cap {X p : ℕ} {H : ℝ} (hX : 0 < (X:ℝ))
    (hp : p ∈ band (log X-H) (log X)) :
    p ∈ primesTo X ∧ w p ≤ exp H * w X := by
  obtain ⟨hpr,hlo,hhi⟩ := mem_band.mp hp
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
  have hx : (p:ℝ) ≤ X := (log_le_log_iff hpos hX).mp hhi
  have hl : (X:ℝ) ≤ exp H * p := by
    rw [← log_le_log_iff hX (by positivity), log_mul (exp_pos _).ne' hpos.ne', log_exp]
    linarith
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, Nat.cast_le.mp hx⟩,hpr⟩,?_⟩
  have hp0 := log_nonneg (by exact_mod_cast hpr.one_le : 1 ≤ (p:ℝ))
  unfold w
  rw [← mul_div_assoc, div_le_div_iff₀ hpos hX]
  calc
    log p * X ≤ log p * (exp H * p) := mul_le_mul_of_nonneg_left hl hp0
    _ ≤ log X * (exp H * p) := mul_le_mul_of_nonneg_right hhi (by positivity)
    _ = _ := by ring

theorem natural (P : ℕ → Prop) {H δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ x : ℝ in atTop, δ ≤ ∑ p ∈ (SixShift.band (x-H) x).filter P, w p) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      c * ((primesTo X).card : ℝ) ≤ (((primesTo X).filter P).card : ℝ) := by
  have hC : 0 < exp H * (log 4 + 1) := by positivity
  refine ⟨δ/(exp H*(log 4+1)), div_pos hδ hC, eventually_atTop.mp ?_⟩
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually h, count_cap, eventually_gt_atTop (1:ℕ)] with X hδX hc hx
  have hX : 0 < (X:ℝ) := by exact_mod_cast zero_lt_one.trans hx
  let U := (band (log X-H) (log X)).filter P
  have hu : U ⊆ (primesTo X).filter P := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(point_cap hX h₁).1,h₂⟩
  have hsum : δ ≤ (((primesTo X).filter P).card : ℝ) * (exp H * w X) := by
    refine hδX.trans ?_
    calc
      (∑ p ∈ U, w p) ≤ ∑ _p ∈ U, exp H * w X :=
        sum_le_sum fun _ hp => (point_cap hX (mem_filter.mp hp).1).2
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have h1 := log_nonneg (by exact_mod_cast hx.le : 1 ≤ (X:ℝ))
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hu))
          (by unfold w; positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  refine (mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (exp_pos _).le) (Nat.cast_nonneg _)

end SixEnergy
