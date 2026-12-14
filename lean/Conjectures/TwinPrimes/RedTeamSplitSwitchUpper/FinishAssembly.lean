import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.FinishShape
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveNumbers
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DensityBound

section PartFinishPrime

open Finset Real Filter TwinSwitch.Sieve
open scoped Topology

namespace TwinSwitch.Finish

theorem ordinary_union {U V W : ℕ} (h : U ≤ V) (h' : V ≤ W) :
    ordinary U V ∪ ordinary V W = ordinary U W := by
  unfold ordinary
  rw [← filter_union, Ioc_union_Ioc_eq_Ioc h h']

theorem ordinary_card {U V W : ℕ} (h : U ≤ V) (h' : V ≤ W) :
    ((ordinary U W).card : ℝ) = (ordinary U V).card + (ordinary V W).card := by
  have hd : Disjoint (ordinary U V) (ordinary V W) := by
    apply disjoint_filter_filter
    exact Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
  rw [← ordinary_union h h', card_union_of_disjoint hd, Nat.cast_add]

private theorem prime_limit :
    Tendsto (fun x : ℝ => (ordinary 0 ⌊x⌋₊).card * log x / x) atTop (𝓝 1) := by
  simpa [ordinary, Nat.modEq_one] using
    (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (a := 1) (q := 1) (by decide))

private theorem prime_scaled {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => (ordinary 0 ⌊c*x⌋₊).card * log x / x) atTop (𝓝 c) := by
  have hcx := tendsto_id.const_mul_atTop hc
  have ht : Tendsto (fun x : ℝ => log (c*x)) atTop atTop := tendsto_log_atTop.comp hcx
  have hr : Tendsto (fun x : ℝ => log x / log (c*x)) atTop (𝓝 1) := by
    have h := (ht.const_div_atTop (log c)).const_sub 1
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      ht.eventually (eventually_gt_atTop 0)] with x hx hp
    rw [log_mul hc.ne' hx.ne'] at hp ⊢
    field_simp
    ring
  have h := ((prime_limit.comp hcx).mul hr).mul_const c
  rw [one_mul, one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    ht.eventually (eventually_gt_atTop 0)] with x hx hp
  dsimp
  field_simp

theorem prime_interval_limit {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    Tendsto (fun x : ℝ => (ordinary ⌊c*x⌋₊ ⌊x⌋₊).card * log x / x) atTop (𝓝 (1-c)) := by
  apply (prime_limit.sub (prime_scaled hc)).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hle := Nat.floor_mono (mul_le_of_le_one_left hx hc')
  rw [ordinary_card (Nat.zero_le _) hle]
  ring

noncomputable def ratio (ρ : ℝ) := 1/(2*ρ)

theorem ratio_bounds {ρ : ℝ} (hρ : 1 < ρ) (hρ' : ρ ≤ 101/100) :
    49/100 ≤ ratio ρ ∧ ratio ρ ≤ 1/2 := by
  have h : 0 < 2*ρ := by linarith
  unfold ratio
  exact ⟨(le_div_iff₀ h).mpr (by linarith), (div_le_iff₀ h).mpr (by linarith)⟩

theorem prime_upper {ρ η : ℝ} (hρ : 1 < ρ) (hρ' : ρ ≤ 101/100) (hη : 0 < η) :
    ∀ᶠ y : ℝ in atTop, (ordinary ⌊ratio ρ*y⌋₊ ⌊y⌋₊).card * log y ≤
      (1 - ratio ρ + η) * y := by
  obtain ⟨ha,hb⟩ := ratio_bounds hρ hρ'
  have h := prime_interval_limit (show 0 < ratio ρ by linarith) (by linarith)
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_of_pos_right (1-ratio ρ) hη)),
    eventually_gt_atTop (0 : ℝ)] with y hy hy'
  exact ((div_lt_iff₀ hy').mp hy).le

end TwinSwitch.Finish

end PartFinishPrime

section PartFinishRectangle

open Finset Real Filter ChenCore TwinSwitch.Sieve
open scoped Topology

namespace TwinSwitch.Finish

noncomputable def price (i : Fin 160) (η : ℝ) (X : ℕ) :=
  (rate i + η) * twinConst / log X

noncomputable def err (X : ℕ) := (X : ℝ) / (log X)^4

def RectAt (i : Fin 160) (η : ℝ) (X : ℕ) : Prop :=
  ∀ (t : ℝ) (N U V : ℕ) (I : Finset ℕ),
    binLo i ≤ t → t ≤ binHi i →
    (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
    X ≤ 3*(N*U) → N*U ≤ 2*X → U ≤ V → 2*(V-U) ≤ U →
    (∀ r ∈ I, r.Prime ∧ N < r ∧ r ≤ 2*N) →
    ((selected I (ordinary U V)).card : ℝ) ≤
      (I.card : ℝ) * (ordinary U V).card * price i η X + err X

lemma rect_at (h : RectUpper) (i : Fin 160) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, RectAt i η X := by
  filter_upwards [h i η hη] with X hX
  intro t N U V I ht ht' hN hN' hX' hX'' huv hwidth hI
  simpa only [card_product, Nat.cast_mul, price, err] using
    hX t N U V I ht ht' hN hN' hX' hX'' huv hwidth hI

private theorem selected_le (I : Finset ℕ) {U V W : ℕ} (hU : U ≤ V) (hV : V ≤ W) :
    (selected I (ordinary U W)).card ≤
    (selected I (ordinary U V)).card + (selected I (ordinary V W)).card := by
  rw [← ordinary_union hU hV]
  unfold selected
  rw [product_union, filter_union]
  exact card_union_le _ _

private theorem three {I : Finset ℕ} {A B C D : ℕ} {p e : ℝ}
    (hab : A ≤ B) (hbc : B ≤ C) (hcd : C ≤ D)
    (h₁ : ((selected I (ordinary A B)).card : ℝ) ≤ I.card * (ordinary A B).card * p + e)
    (h₂ : ((selected I (ordinary B C)).card : ℝ) ≤ I.card * (ordinary B C).card * p + e)
    (h₃ : ((selected I (ordinary C D)).card : ℝ) ≤ I.card * (ordinary C D).card * p + e) :
    ((selected I (ordinary A D)).card : ℝ) ≤ I.card * (ordinary A D).card * p + 3*e := by
  have hs : ((selected I (ordinary A D)).card : ℝ) ≤
      (selected I (ordinary A B)).card + (selected I (ordinary B C)).card +
      (selected I (ordinary C D)).card := by
    exact_mod_cast (selected_le I (hab.trans hbc) hcd).trans
      (Nat.add_le_add_right (selected_le I hab hbc) _)
  rw [ordinary_card (hab.trans hbc) hcd, ordinary_card hab hbc]
  linarith

private theorem fit_nat {R y ρ : ℝ} {X : ℕ} (hR : 100 ≤ R) (hy : 100 ≤ y)
    (hρ : 1 < ρ) (hρ' : ρ ≤ 101/100) (he : R*y = X)
    {U V : ℝ} (hu : ratio ρ*y ≤ U) (hu' : U ≤ y) (hv : U ≤ V) (hv' : 10*V ≤ 14*U) :
    X ≤ 3*(⌊9*R/10⌋₊ * ⌊U⌋₊) ∧ ⌊9*R/10⌋₊ * ⌊U⌋₊ ≤ 2*X ∧
      ⌊U⌋₊ ≤ ⌊V⌋₊ ∧ 2*(⌊V⌋₊-⌊U⌋₊) ≤ ⌊U⌋₊ := by
  have hlo : 49/100*y ≤ U :=
    (mul_le_mul_of_nonneg_right (ratio_bounds hρ hρ').1 (by linarith)).trans hu
  have h₁ : 8*R/10 ≤ (⌊9*R/10⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (9*R/10)]
  have h₂ : 48/100*y ≤ (⌊U⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one U]
  have h₃ := Nat.floor_le (show 0 ≤ 9*R/10 by linarith)
  have h₄ := Nat.floor_le (show 0 ≤ U by linarith)
  have h₅ := Nat.floor_le (show 0 ≤ V by linarith)
  refine ⟨?_, ?_, Nat.floor_mono hv, ?_⟩
  · have h := mul_le_mul h₁ h₂ (by linarith) (by positivity)
    have h' : (X : ℝ) ≤ 3*((⌊9*R/10⌋₊ : ℝ) * ⌊U⌋₊) := by linarith
    exact_mod_cast h'
  · have h := mul_le_mul h₃ (h₄.trans hu') (by positivity) (by linarith)
    have h' : (⌊9*R/10⌋₊ : ℝ) * ⌊U⌋₊ ≤ 2 * X := by linarith
    exact_mod_cast h'
  · have hh : 2 * ⌊V⌋₊ ≤ 3 * ⌊U⌋₊ := by
      have : 2 * (⌊V⌋₊ : ℝ) ≤ 3 * ⌊U⌋₊ := by linarith [Nat.lt_floor_add_one U]
      exact_mod_cast this
    omega

theorem rectangle {X : ℕ} {i : Fin 160} {η ρ R y t : ℝ}
    (h : RectAt i η X) (ht : binLo i ≤ t) (ht' : t ≤ binHi i)
    (hρ : 1 < ρ) (hρ' : ρ ≤ 101/100) (hR : 100 ≤ R) (hy : 100 ≤ y)
    (he : R*y = X) (hlo : R ≤ (X : ℝ)^t) (hhi : (X : ℝ)^t ≤ ρ*R)
    {I : Finset ℕ} (hI : ∀ r ∈ I, r.Prime ∧ R ≤ r ∧ (r : ℝ) ≤ ρ*R) :
    ((selected I (ordinary ⌊ratio ρ*y⌋₊ ⌊y⌋₊)).card : ℝ) ≤
      I.card * (ordinary ⌊ratio ρ*y⌋₊ ⌊y⌋₊).card * price i η X + 3*err X := by
  let N := ⌊9*R/10⌋₊
  have hN₁ : 8*R/10 ≤ (N : ℝ) := by unfold N; linarith [Nat.lt_floor_add_one (9*R/10)]
  have hN₂ : (N : ℝ) ≤ 9*R/10 := Nat.floor_le (by linarith)
  have hg := mul_le_mul_of_nonneg_right hρ' (by linarith : 0 ≤ R)
  have hs (r : ℕ) (hr : r ∈ I) : r.Prime ∧ N < r ∧ r ≤ 2*N := by
    obtain ⟨hpr,hl,hu⟩ := hI r hr
    have h₁ : (N : ℝ) < r := by linarith
    have h₂ : (r : ℝ) ≤ 2*N := by linarith
    exact ⟨hpr, by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  have hup (U V : ℝ) (hu : ratio ρ*y ≤ U) (hu' : U ≤ y) (hv : U ≤ V) (hv' : 10*V ≤ 14*U) :=
    let hh := fit_nat hR hy hρ hρ' he hu hu' hv hv'
    h t N ⌊U⌋₊ ⌊V⌋₊ I ht ht' (by linarith) (by linarith) hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 hs
  obtain ⟨ha,hb⟩ := ratio_bounds hρ hρ'
  have h₁ := mul_le_mul_of_nonneg_right ha (show 0 ≤ y by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hb (show 0 ≤ y by linarith)
  exact three (Nat.floor_mono (by linarith)) (Nat.floor_mono (by linarith))
    (Nat.floor_mono (by linarith))
    (hup (ratio ρ*y) (5*y/8) le_rfl (by linarith) (by linarith) (by linarith))
    (hup (5*y/8) (3*y/4) (by linarith) (by linarith) (by linarith) (by linarith))
    (hup (3*y/4) y (by linarith) (by linarith) (by linarith) (by linarith))

end TwinSwitch.Finish

end PartFinishRectangle

section PartFinishIntegral

open Polynomial MeasureTheory Real Filter Set TwinSwitch.Density
open scoped Topology

namespace TwinSwitch.Finish

noncomputable def phase (u v : ℝ) := log (v * (1-u) / (u * (1-v)))

noncomputable def kernel (x : ℝ) := (1-x)⁻¹

theorem phase_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    phase a b = log (b/a) + log ((1-a)/(1-b)) := by
  have hb₀ := ha.trans_le hab
  have ha₁ := hab.trans_lt hb
  have ha' := sub_pos.mpr ha₁
  have hb' := sub_pos.mpr hb
  rw [← log_mul (div_pos hb₀ ha).ne' (div_pos ha' hb').ne', div_mul_div_comm]
  rfl

theorem phase_nonneg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    0 ≤ phase a b := by
  rw [phase_eq ha hab hb]
  exact add_nonneg (log_nonneg ((one_le_div ha).mpr hab))
    (log_nonneg ((one_le_div (sub_pos.mpr hb)).mpr (sub_le_sub_left hab _)))

theorem integrated {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (Q : ℝ[X]) (hQ : ∀ t ∈ Icc a b, test Q (exp (-t)) ≤ kernel t) :
    (∫ t in a..b, integrand Q t) ≤ phase a b := by
  have hp (x : ℝ) (hx : x ∈ uIcc a b) : 0 < x ∧ 0 < 1-x := by
    rw [uIcc_of_le hab] at hx
    exact ⟨ha.trans_le hx.1, sub_pos.mpr (hx.2.trans_lt hb)⟩
  have h₁ : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a b :=
    ContinuousOn.intervalIntegrable (continuousOn_id.inv₀ fun x hx => (hp x hx).1.ne')
  have h₂ : IntervalIntegrable (fun t : ℝ => (1-t)⁻¹) volume a b :=
    ContinuousOn.intervalIntegrable ((continuousOn_const.sub continuousOn_id).inv₀
      fun x hx => (hp x hx).2.ne')
  have he : (∫ t in a..b, t⁻¹ + (1-t)⁻¹) = phase a b := by
    rw [intervalIntegral.integral_add h₁ h₂,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => t⁻¹),
      integral_inv (fun h => (hp 0 h).1.false)]
    have hne : (0 : ℝ) ∉ uIcc (1-b) (1-a) := by
      rw [uIcc_of_le (sub_le_sub_left hab _)]
      exact fun h => (sub_pos.mpr hb).not_ge h.1
    rw [integral_inv hne, phase_eq ha hab hb]
  rw [← he]
  refine intervalIntegral.integral_mono_on hab (Density.integrable Q ha (ha.trans_le hab))
    (h₁.add h₂) ?_
  intro t ht
  have ht₀ := ha.trans_le ht.1
  have ht₁ := sub_pos.mpr (ht.2.trans_lt hb)
  refine (mul_le_mul_of_nonneg_left (hQ t ht) (inv_nonneg.mpr ht₀.le)).trans_eq ?_
  unfold kernel
  field_simp
  ring

theorem margin {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hε : 0 < ε) :
    ∃ A B η : ℝ, 0 < A ∧ A < a ∧ b < B ∧ B < 1 ∧ 0 < η ∧
      phase A B + 2*η*log 2 < phase a b + ε := by
  have ha' := sub_pos.mpr (hab.trans_lt hb)
  have hb' := sub_pos.mpr hb
  have hb₀ := ha.trans_le hab
  have hc : ContinuousAt (fun x : ℝ => phase (a-x) (b+x) + 2*x*log 2) 0 := by
    unfold phase
    fun_prop (disch := simp [ha.ne',hb₀.ne',ha'.ne',hb'.ne'])
  have ht : ∀ᶠ x : ℝ in 𝓝[>] 0,
      phase (a-x) (b+x) + 2*x*log 2 < phase a b + ε :=
    hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨x, hx, hx', ht⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (lt_min ha hb'))).and ht)).exists
  change 0 < x at hx
  obtain ⟨hx₁,hx₂⟩ := lt_min_iff.mp hx'
  exact ⟨a-x, b+x, x, by linarith, by linarith, by linarith, by linarith, hx, ht⟩

end TwinSwitch.Finish

end PartFinishIntegral

section PartFinishApprox

open Polynomial Set Filter Real TwinSwitch.Density
open scoped Topology

namespace TwinSwitch.Finish

private theorem approx {A a b B η : ℝ} (hA : 0 < A) (hAa : A < a)
    (hab : a ≤ b) (hbB : b < B) (hB : B < 1) (hη : 0 < η) :
    ∃ Q : ℝ[X], (∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ test Q y) ∧
      (∀ x ∈ Icc a b, kernel x ≤ test Q (exp (-x))) ∧
      moment Q ≤ phase A B + 2*η*log 2 := by
  obtain ⟨f,hf,hf₁,hf₀⟩ := bump hAa hbB
  let d := exp (-B) * (1 - exp (-A))
  have hd : 0 < d := mul_pos (exp_pos _) (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hA)))
  let D := fun y : ℝ => max d (y*(1-y))
  have hD (y : ℝ) : 0 < D y := hd.trans_le (le_max_left _ _)
  let F := fun y : ℝ => f y / (1 + log (max (exp (-B)) y))
  have hpos (y : ℝ) : 0 < 1 + log (max (exp (-B)) y) := by
    have hle := log_le_log (exp_pos (-B)) (le_max_left _ y)
    rw [log_exp] at hle
    linarith
  have hF (y : ℝ) : 0 ≤ F y := div_nonneg (hf y).1 (hpos y).le
  have he (x : ℝ) (hx : x ≤ B) : F (exp (-x)) = f (exp (-x)) * kernel x := by
    simp only [F, max_eq_right (exp_le_exp.mpr (neg_le_neg hx)), log_exp, kernel,
      ← sub_eq_add_neg, div_eq_mul_inv]
  have hcont : Continuous F := by
    have hp (y : ℝ) : 0 < max (exp (-B)) y := (exp_pos _).trans_le (le_max_left _ _)
    exact f.continuous.div (continuous_const.add
      ((continuous_const.max continuous_id).log (fun y => (hp y).ne'))) fun y => (hpos y).ne'
  let H := fun y : ℝ => F y / D y
  have hc : Continuous H := by
    apply hcont.div
    · unfold D
      fun_prop
    · exact fun y => (hD y).ne'
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn 0 1 H hc.continuousOn η hη
  let Q := P - C η
  have hupper (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : test Q y ≤ F y := by
    have hp : Q.eval y ≤ H y := by
      simp only [Q, eval_sub, eval_C]
      linarith [(abs_lt.mp (hP y hy)).2]
    have hn : 0 ≤ H y := div_nonneg (hF y) (hD y).le
    calc
      test Q y ≤ y*(1-y)*H y := mul_le_mul_of_nonneg_left hp
        (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))
      _ ≤ D y * H y := mul_le_mul_of_nonneg_right (le_max_right _ _) hn
      _ = F y := mul_div_cancel₀ _ (hD y).ne'
  have hlower (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      y*(1-y)*H y ≤ test (Q + C (2*η)) y := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))
    simp only [Q, eval_sub, eval_C, eval_add]
    linarith [(abs_lt.mp (hP y hy)).1]
  have hy (x : ℝ) (hx : 0 < x) : exp (-x) ∈ Icc (0 : ℝ) 1 :=
    ⟨(exp_pos _).le, (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)).le⟩
  refine ⟨Q + C (2*η), ?_, ?_, ?_⟩
  · intro y hy
    exact (mul_nonneg (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))
      (div_nonneg (hF y) (hD y).le)).trans (hlower y hy)
  · intro x hx
    have hxA := hAa.trans_le hx.1
    have hxB := hx.2.trans_lt hbB
    refine le_trans ?_ (hlower _ (hy x (hA.trans hxA)))
    have hde : D (exp (-x)) = exp (-x) * (1 - exp (-x)) := by
      apply max_eq_right
      exact mul_le_mul (exp_le_exp.mpr (neg_le_neg hxB.le))
        (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hxA.le)) 1)
        (sub_nonneg.mpr (hy A hA).2) (exp_pos _).le
    have hone := hf₁ _ ⟨exp_le_exp.mpr (neg_le_neg hx.2), exp_le_exp.mpr (neg_le_neg hx.1)⟩
    unfold H
    rw [← hde, mul_div_cancel₀ _ (hD _).ne', he x hxB.le, hone, one_mul]
  · rw [moment_add_C]
    have hm : A ≤ B := (hAa.le.trans hab).trans hbB.le
    refine add_le_add_left (moment_bound_general hA hm Q (integrated hA hm hB Q ?_) ?_) _
    · intro x hx
      refine (hupper _ (hy x (hA.trans_le hx.1))).trans ?_
      rw [he x hx.2]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_nonneg.mpr (hx.2.trans hB.le))) (hf _).2
    · intro x hx hx'
      refine (hupper _ (hy x hx)).trans_eq ?_
      simp [F, hf₀ x hx']

noncomputable def mass (X p : ℕ) :=
  (p : ℝ)⁻¹ * kernel (log p / log X)

theorem harmonic_weighted {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ TwinSwitch.split p ∧
        a*log X ≤ log p ∧ log p ≤ b*log X) →
      (∑ p ∈ S, mass X p) ≤ phase a b/6 + ε := by
  obtain ⟨A,B,η,hA,hAa,hbB,hB,hη,hcost⟩ := margin ha hab hb hε
  obtain ⟨Q,hQ,hQ₁,hm⟩ := approx hA hAa hab hbB hB hη
  have hx : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := (total_limit Q).comp hx
  filter_upwards [hx.eventually (eventually_gt_atTop 0),
    (hx.const_mul_atTop ha).eventually (eventually_gt_atTop (log ((θ.exponent : ℝ) + 4))),
    hu.eventually (gt_mem_nhds (hm.trans_lt hcost))] with X hX hlarge htotal
  intro S hS
  have h := sum_le_total hX hlarge Q hQ kernel hQ₁ S hS
  change total Q (log X) < phase a b + ε at htotal
  unfold mass
  linarith

end TwinSwitch.Finish

end PartFinishApprox

section PartFinishPrice

open Finset Real Filter ChenCore TwinSwitch.Sieve
open scoped Topology

namespace TwinSwitch.Finish

noncomputable def scale (X : ℕ) := twinConst * X / (log X)^2

noncomputable def coef (i : Fin 160) (η : ℝ) :=
  (rate i + η) * (1 - ratio (1+η) + η) * (1+η)

theorem coef_pos (i : Fin 160) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/100) :
    0 < coef i η := by
  have h := bin_geometry i
  have hrate : 0 < rate i := by unfold rate; positivity [h.theta_pos, h.charge_nonneg]
  have hb := (ratio_bounds (show 1 < 1+η by linarith) (by linarith)).2
  unfold coef
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem scale_pos {X : ℕ} (hX : 1 < (X : ℝ)) : 0 < scale X := by
  have ht := twinConst_pos
  have hl := log_pos hX
  unfold scale
  positivity

private theorem single_price {i : Fin 160} {X r : ℕ} {R y η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1/100) (hX : 1 < (X : ℝ))
    (hR : 0 < R) (hy : 0 < y) (he : R*y = X)
    (hl : R ≤ r) (hu : (r : ℝ) ≤ (1+η)*R) (hr : log r < log X)
    (hj : (ordinary ⌊ratio (1+η)*y⌋₊ ⌊y⌋₊).card * log y ≤
      (1-ratio (1+η)+η) * y) :
    (ordinary ⌊ratio (1+η)*y⌋₊ ⌊y⌋₊).card * price i η X ≤
      coef i η * mass X r * scale X := by
  let m : ℝ := (ordinary ⌊ratio (1+η)*y⌋₊ ⌊y⌋₊).card
  let c := 1-ratio (1+η)+η
  have hc : 0 < c := by
    have hb := (ratio_bounds (show 1 < 1+η by linarith) (by linarith)).2
    unfold c
    linarith
  have hlx := log_pos hX
  have hdiff := sub_pos.mpr hr
  have hr' := hR.trans_le hl
  have hlog : log X - log r ≤ log y := by
    rw [← he, log_mul hR.ne' hy.ne']
    linarith [log_le_log hR hl]
  have h₁ : m * (log X - log r) ≤ c * y :=
    (mul_le_mul_of_nonneg_left hlog (by unfold m; positivity)).trans hj
  have h₂ : m ≤ c * (1+η) * X / (r * (log X-log r)) := by
    rw [le_div_iff₀ (mul_pos hr' hdiff)]
    calc
      m * (r * (log X - log r)) = (m * (log X - log r)) * r := by ring
      _ ≤ c*y*((1+η)*R) := mul_le_mul h₁ hu hr'.le (mul_pos hc hy).le
      _ = _ := by rw [← he]; ring
  have h := bin_geometry i
  have hprice : 0 < price i η X := by
    unfold price rate
    positivity [h.charge_nonneg, h.theta_pos, twinConst_pos]
  refine (mul_le_mul_of_nonneg_right h₂ hprice.le).trans_eq ?_
  have hker : 1 - log r / log X = (log X-log r)/log X := by field_simp
  unfold price coef mass kernel scale c
  rw [hker]
  field_simp

theorem rectangle_price {i : Fin 160} {X : ℕ} {R y η : ℝ} {I : Finset ℕ}
    (hη : 0 < η) (hη' : η ≤ 1/100) (hX : 1 < (X : ℝ))
    (hR : 0 < R) (hy : 0 < y) (he : R*y = X)
    (hI : ∀ r ∈ I, R ≤ r ∧ (r : ℝ) ≤ (1+η)*R ∧ log r < log X)
    (hj : (ordinary ⌊ratio (1+η)*y⌋₊ ⌊y⌋₊).card * log y ≤
      (1-ratio (1+η)+η) * y) :
    I.card * (ordinary ⌊ratio (1+η)*y⌋₊ ⌊y⌋₊).card * price i η X ≤
      coef i η * (∑ r ∈ I, mass X r) * scale X := by
  rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro r hr
  obtain ⟨h₁,h₂,h₃⟩ := hI r hr
  exact single_price hη hη' hX hR hy he h₁ h₂ h₃ hj

end TwinSwitch.Finish

end PartFinishPrice

section PartFinishMesh

open Real Finset Filter ChenCore TwinSwitch.Sieve
open scoped Topology

namespace TwinSwitch.Finish

noncomputable def key (ρ : ℝ) (r : ℕ) := ⌊log r / log ρ⌋₊

noncomputable def steps (X : ℕ) (η : ℝ) := key (1+η) X + 1

def Short (X : ℕ) (i : Fin 160) (r : ℕ) : Prop :=
  r.Prime ∧
    binLo i * log X ≤ log r ∧ log r ≤ binHi i * log X

def Pair (X : ℕ) (z : ℕ × ℕ) : Prop :=
  z.2.Prime ∧ (z.1 * z.2 - 2).Prime ∧ X < 2*(z.1*z.2) ∧ z.1*z.2 ≤ X

theorem key_spec {ρ : ℝ} (hρ : 1 < ρ) {r : ℕ} (hr : r.Prime) :
    ρ^(key ρ r) ≤ (r : ℝ) ∧ (r : ℝ) ≤ ρ * ρ^(key ρ r) := by
  have hp : (1 : ℝ) < r := by exact_mod_cast hr.one_lt
  have hp' : (0 : ℝ) < r := by linarith
  have hρ' : 0 < ρ := by linarith
  have h := log_pos hρ
  have h₀ : 0 < log r / log ρ := div_pos (log_pos hp) h
  constructor
  · rw [← log_le_log_iff (by positivity) hp', log_pow]
    exact (le_div_iff₀ h).mp (Nat.floor_le h₀.le)
  · rw [← log_le_log_iff hp' (by positivity), log_mul hρ'.ne' (by positivity), log_pow]
    have h₁ := (div_lt_iff₀ h).mp (Nat.lt_floor_add_one (log r / log ρ))
    unfold key
    linarith

theorem Short.log_lt {X r : ℕ} {i : Fin 160} (h : Short X i r)
    (hX : 1 < (X : ℝ)) : log r < log X := by
  have hb : binHi i < 1 := (bin_geometry i).hi_le.trans_lt (by norm_num)
  exact h.2.2.trans_lt (mul_lt_of_lt_one_left (log_pos hX) hb)

theorem Short.in_steps {X r : ℕ} {i : Fin 160} {η : ℝ} (h : Short X i r)
    (hX : 1 < (X : ℝ)) (hη : 0 < η) : key (1+η) r ∈ range (steps X η) := by
  rw [mem_range, steps, Nat.lt_succ_iff]
  exact Nat.floor_mono (div_le_div_of_nonneg_right (h.log_lt hX).le
    (log_nonneg (by linarith)))

theorem Short.exponent {X r : ℕ} {i : Fin 160} (h : Short X i r)
    (hX : 1 < (X : ℝ)) :
    ∃ t : ℝ, binLo i ≤ t ∧ t ≤ binHi i ∧ (X : ℝ)^t = r := by
  have hx := log_pos hX
  refine ⟨log r / log X, (le_div_iff₀ hx).mpr h.2.1, (div_le_iff₀ hx).mpr h.2.2, ?_⟩
  rw [rpow_def_of_pos (by linarith : (0 : ℝ) < X), mul_div_cancel₀ _ hx.ne',
    exp_log (Nat.cast_pos.mpr h.1.pos)]

theorem Short.long {X r : ℕ} {i : Fin 160} {R y : ℝ} (h : Short X i r)
    (hX : 1 < (X : ℝ)) (hR : 0 < R) (hy : 0 < y) (he : R*y = X) (hr : R ≤ r) :
    log X/2 ≤ log y := by
  have h₁ := log_le_log hR hr
  have h₂ : log X = log R + log y := by rw [← he, log_mul hR.ne' hy.ne']
  have h₃ := h.2.2.trans (mul_le_mul_of_nonneg_right (bin_geometry i).hi_le (log_pos hX).le)
  linarith [log_pos hX]

theorem pair_in {X r q : ℕ} {η R y : ℝ} (hη : 0 < η) (hR : 0 < R)
    (he : R*y = X) (hr : R ≤ r) (hr' : (r : ℝ) ≤ (1+η)*R) (hp : Pair X (r,q)) :
    q ∈ ordinary ⌊ratio (1+η)*y⌋₊ ⌊y⌋₊ := by
  obtain ⟨hq,_,hl,hu⟩ := hp
  have hl' : (X : ℝ) < 2*(r*q : ℝ) := by exact_mod_cast hl
  have hu' : (r : ℝ)*q ≤ X := by exact_mod_cast hu
  have h₁ : y < 2*(1+η)*q := by
    rw [← mul_lt_mul_iff_right₀ hR, he]
    exact hl'.trans_le (by linarith [mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α := ℝ) q)])
  have hlow : ratio (1+η)*y < q := by
    rw [ratio, div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by linarith : 0 < 2*(1+η))]
    linarith
  have hhigh : (q : ℝ) ≤ y := by
    rw [← mul_le_mul_iff_right₀ hR, he]
    exact (mul_le_mul_of_nonneg_right hr (by positivity)).trans hu'
  apply mem_filter.mpr
  refine ⟨mem_Ioc.mpr ⟨?_, Nat.le_floor hhigh⟩, hq⟩
  have hy : 0 ≤ y := (Nat.cast_nonneg q).trans hhigh
  exact (Nat.floor_lt (show 0 ≤ ratio (1+η)*y by unfold ratio; positivity)).mpr hlow

def Threshold (X : ℕ) (η : ℝ) : Prop :=
  1 < (X : ℝ) ∧ log 101 ≤ 9/20 * log X ∧
  ∀ y : ℝ, 0 < y → log X/2 ≤ log y → 100 ≤ y ∧
    (ordinary ⌊ratio (1+η)*y⌋₊ ⌊y⌋₊).card * log y ≤
      (1 - ratio (1+η) + η) * y

theorem thresholds {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/100) :
    ∀ᶠ X : ℕ in atTop, Threshold X η := by
  have hρ : 1 < 1+η := by linarith
  obtain ⟨m,hm⟩ := eventually_atTop.1 (prime_upper hρ (by linarith) hη)
  have hx : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hx.eventually (eventually_ge_atTop (3 * log 101)),
    hx.eventually (eventually_ge_atTop (2*log (max 100 m))), eventually_ge_atTop 2]
    with X h₁ h₂ h₃
  refine ⟨by exact_mod_cast (show 1 < X by omega), by linarith [log_pos (show (1 : ℝ) < 101 by norm_num)], ?_⟩
  intro y hy hl
  have hmax : max 100 m ≤ y :=
    (log_le_log_iff (by have : (100 : ℝ) ≤ max 100 m := le_max_left _ _; linarith) hy).mp
      (by linarith)
  exact ⟨(le_max_left _ _).trans hmax, hm _ ((le_max_right _ _).trans hmax)⟩

end TwinSwitch.Finish

end PartFinishMesh

section PartFinishBand

open Finset Real Filter ChenCore TwinSwitch.Sieve
open scoped Topology

namespace TwinSwitch.Finish

private theorem one_cell {i : Fin 160} {η : ℝ} {X : ℕ}
    (hη : 0 < η) (hη' : η ≤ 1/100) (hX : Threshold X η)
    (h : RectAt i η X) (j : ℕ) (I : Finset ℕ) (T : Finset (ℕ × ℕ))
    (hI : ∀ r ∈ I, Short X i r ∧ key (1+η) r = j)
    (hT : ∀ z ∈ T, z.1 ∈ I ∧ Pair X z) :
    (T.card : ℝ) ≤ coef i η * (∑ r ∈ I, mass X r) * scale X + 3 * err X := by
  rcases I.eq_empty_or_nonempty with he | ⟨r₀,hr₀⟩
  · have ht : T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have := (hT z hz).1
      simp [he] at this
    rw [ht, he, sum_empty, card_empty, Nat.cast_zero, mul_zero, zero_mul, zero_add]
    unfold err
    positivity
  let R := (1+η)^j
  let y := (X : ℝ)/R
  have hR : 0 < R := by unfold R; positivity
  have hρ : 1 < 1+η := by linarith
  have hρ' : 1+η ≤ 101/100 := by linarith
  have hcell (r : ℕ) (hr : r ∈ I) : R ≤ r ∧ (r : ℝ) ≤ (1+η)*R := by
    obtain ⟨hs,hk⟩ := hI r hr
    simpa only [hk] using key_spec hρ hs.1
  have hX' := hX.1
  have hy : 0 < y := div_pos (by linarith) hR
  have he : R*y = X := mul_div_cancel₀ _ hR.ne'
  have hs := (hI r₀ hr₀).1
  have h₁ := hcell r₀ hr₀
  have hbig : 100 ≤ R := by
    have hp : log 101 ≤ log r₀ :=
      (hX.2.1.trans (mul_le_mul_of_nonneg_right (bin_geometry i).lo_ge (log_pos hX').le)).trans
        hs.2.1
    have hr : 101 ≤ (r₀ : ℝ) :=
      (log_le_log_iff (by norm_num) (Nat.cast_pos.mpr hs.1.pos)).mp hp
    linarith [h₁.2, mul_le_mul_of_nonneg_right hρ' hR.le]
  obtain ⟨hybig,hj⟩ := hX.2.2 y hy (hs.long hX' hR hy he h₁.1)
  obtain ⟨t,ht,ht',hrt⟩ := hs.exponent hX'
  let J := ordinary ⌊ratio (1+η)*y⌋₊ ⌊y⌋₊
  have hsub : T ⊆ selected I J := by
    rintro ⟨r,q⟩ hz
    obtain ⟨hr,hp⟩ := hT _ hz
    have hq := pair_in hη hR he (hcell r hr).1 (hcell r hr).2 hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hr,hq⟩,hp.2.1⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  have hrect := rectangle h ht ht' hρ hρ' hbig hybig he (hrt ▸ h₁.1) (hrt ▸ h₁.2)
    (I := I) (fun r hr => ⟨(hI r hr).1.1, hcell r hr⟩)
  exact hrect.trans (add_le_add_left (rectangle_price hη hη' hX' hR hy he
    (fun r hr => ⟨(hcell r hr).1, (hcell r hr).2, (hI r hr).1.log_lt hX'⟩) hj) _)

theorem many_cells {i : Fin 160} {η : ℝ} {X : ℕ}
    (hη : 0 < η) (hη' : η ≤ 1/100) (hX : Threshold X η)
    (h : RectAt i η X) (T : Finset (ℕ × ℕ))
    (hT : ∀ z ∈ T, Short X i z.1 ∧ Pair X z) :
    (T.card : ℝ) ≤ coef i η * (∑ r ∈ T.image Prod.fst, mass X r) * scale X +
      (steps X η : ℝ) * (3 * err X) := by
  let I := T.image Prod.fst
  let f := key (1+η)
  let S := range (steps X η)
  have hI (r : ℕ) (hr : r ∈ I) : Short X i r := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    exact (hT z hz).1
  have ht : ∀ z ∈ T, f z.1 ∈ S := fun z hz => (hT z hz).1.in_steps hX.1 hη
  have hi : ∀ r ∈ I, f r ∈ S := fun r hr => (hI r hr).in_steps hX.1 hη
  have hcard : (T.card : ℝ) = ∑ j ∈ S, ((T.filter fun z => f z.1 = j).card : ℝ) := by
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter T S (fun z => f z.1),
      filter_true_of_mem ht]
  change (T.card : ℝ) ≤ coef i η * (∑ r ∈ I, mass X r) * scale X + _
  rw [hcard, ← sum_fiberwise_of_maps_to hi (mass X), mul_sum, sum_mul]
  have he : (steps X η : ℝ) * (3 * err X) = ∑ _j ∈ S, 3 * err X := by
    rw [sum_const, nsmul_eq_mul, show S.card = steps X η from card_range _]
  rw [he, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro j _
  apply one_cell hη hη' hX h j
  · intro r hr
    exact ⟨hI _ (mem_filter.mp hr).1, (mem_filter.mp hr).2⟩
  · intro z hz
    obtain ⟨hz,hj⟩ := mem_filter.mp hz
    exact ⟨mem_filter.mpr ⟨mem_image_of_mem _ hz,hj⟩, (hT _ hz).2⟩

noncomputable def amount (i : Fin 160) (η : ℝ) :=
  coef i η * (phase (binLo i) (binHi i)/6 + η)

theorem band_count (h : RectUpper) (i : Fin 160) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/100) :
    ∀ᶠ X : ℕ in atTop, ∀ T : Finset (ℕ × ℕ),
      (∀ z ∈ T, Short X i z.1 ∧ TwinSwitch.split z.1 ∧ Pair X z) →
      (T.card : ℝ) ≤ amount i η * scale X + (steps X η : ℝ) * (3 * err X) := by
  have hg := bin_geometry i
  have hu := harmonic_weighted (a := binLo i) (b := binHi i)
    (by linarith [hg.lo_ge]) hg.lo_lt_hi.le (by linarith [hg.hi_le]) hη
  filter_upwards [thresholds hη hη', rect_at h i hη, hu] with X hX hrect hupper
  intro T hT
  refine (many_cells hη hη' hX hrect T (fun z hz => ⟨(hT z hz).1,(hT z hz).2.2⟩)).trans ?_
  refine add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hupper _ ?_) (coef_pos i hη hη').le)
    (scale_pos hX.1).le) _
  intro r hr
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
  exact ⟨(hT z hz).1.1,(hT z hz).2.1,(hT z hz).1.2⟩

end TwinSwitch.Finish

end PartFinishBand

section PartFinishTotal

open Finset Real Filter ChenCore TwinSwitch.Sieve
open scoped Topology

namespace TwinSwitch.Finish

private theorem amount_zero (i : Fin 160) :
    amount i 0 = (1 + charge i) / (3 * Sieve.theta i) *
      log (binHi i * (1-binLo i) / (binLo i * (1-binHi i))) := by
  unfold amount coef rate phase ratio
  ring

set_option maxRecDepth 4000 in
private theorem amount_choice :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/100 ∧ (∑ i : Fin 160, amount i η) < 9099/100000 := by
  have hc (i : Fin 160) : ContinuousAt (amount i) 0 := by
    unfold amount coef ratio
    fun_prop (disch := norm_num)
  have hs : ContinuousAt (fun η => ∑ i : Fin 160, amount i η) 0 :=
    tendsto_finsetSum (f := amount) _ (fun i _ => hc i)
  have h₀ : (∑ i : Fin 160, amount i 0) < 9099/100000 := by
    simp_rw [amount_zero]
    refine coefficient_bound.trans_lt ?_
    norm_num
  have hh : ∀ᶠ η : ℝ in 𝓝[>] 0, (∑ i : Fin 160, amount i η) < 9099/100000 :=
    hs.continuousWithinAt.eventually (gt_mem_nhds h₀)
  exact (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds
      (by norm_num : (0 : ℝ) < 1/100))).and hh)).exists

theorem overhead {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, (160 : ℝ) * (steps X η * (3 * err X)) ≤ scale X / 100000 := by
  have hlog : 0 < log (1+η) := log_pos (by linarith)
  have hx : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hx.eventually (eventually_ge_atTop 1),
    hx.eventually (eventually_ge_atTop (96000000 * ((log (1+η))⁻¹ + 1)))] with X h₁ h₂
  have hl : 0 < log X := by linarith
  have hk : (steps X η : ℝ) ≤ ((log (1+η))⁻¹ + 1)*log X := by
    unfold steps key
    rw [Nat.cast_add, Nat.cast_one]
    have hm := Nat.floor_le (div_pos hl hlog).le
    simp only [div_eq_mul_inv] at hm ⊢
    linarith
  have hmain : 48000000 * (steps X η : ℝ) ≤ twinConst * (log X)^2 := by
    have ht := mul_le_mul_of_nonneg_right twinConst_ge_half (sq_nonneg (log X))
    linarith [mul_le_mul_of_nonneg_right h₂ hl.le]
  unfold err scale
  field_simp
  linarith [mul_le_mul_of_nonneg_right hmain (Nat.cast_nonneg (α := ℝ) X)]

private theorem bins {x : ℝ} (hx : 9/20 ≤ x) (hx' : x ≤ 49/100) :
    ∃ i : Fin 160, binLo i ≤ x ∧ x ≤ binHi i := by
  let n := ⌊4000*(x - 9/20)⌋₊
  have hn : (n : ℝ) ≤ 4000*(x - 9/20) := Nat.floor_le (by linarith)
  by_cases h : n < 160
  · refine ⟨⟨n,h⟩, ?_, ?_⟩
    · unfold binLo
      dsimp
      linarith
    · have hm : 4000*(x-9/20) < (n : ℝ)+1 := Nat.lt_floor_add_one _
      unfold binHi binLo
      dsimp
      linarith
  · have h' : (160 : ℝ) ≤ n := by exact_mod_cast Nat.le_of_not_lt h
    refine ⟨⟨159,by decide⟩, ?_, ?_⟩ <;> norm_num [binHi, binLo] <;> linarith

set_option maxRecDepth 4000 in
theorem total_bound (h : RectUpper) :
    ∀ᶠ X : ℕ in atTop, ∀ T : Finset (ℕ × ℕ),
      (∀ z ∈ T, z.1.Prime ∧ TwinSwitch.split z.1 ∧
        9/20 * log X ≤ log z.1 ∧ log z.1 ≤ 49/100 * log X ∧ Pair X z) →
      (T.card : ℝ) ≤ 91/1000 * scale X := by
  classical
  obtain ⟨η,hη,hη',hs⟩ := amount_choice
  have hu := eventually_all.mpr fun i => band_count h i hη hη'
  filter_upwards [hu, overhead hη, eventually_ge_atTop 2] with X hX herr h₂
  intro T hT
  have hx : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlx := log_pos hx
  let U := fun i : Fin 160 => T.filter (fun z => Short X i z.1)
  have hc : T ⊆ univ.biUnion U := by
    intro z hz
    obtain ⟨hp,_,hlo,hhi,_⟩ := hT z hz
    obtain ⟨i,hi,hi'⟩ := bins ((le_div_iff₀ hlx).mpr hlo) ((div_le_iff₀ hlx).mpr hhi)
    exact mem_biUnion.mpr ⟨i,mem_univ i,mem_filter.mpr
      ⟨hz,hp,(le_div_iff₀ hlx).mp hi,(div_le_iff₀ hlx).mp hi'⟩⟩
  have hsub : (T.card : ℝ) ≤ ∑ i, ((U i).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((card_le_card hc).trans card_biUnion_le)
  calc
    _ ≤ ∑ i, (amount i η * scale X + steps X η * (3 * err X)) := by
      refine hsub.trans (Finset.sum_le_sum (fun i _ => hX i (U i) ?_))
      intro z hz
      obtain ⟨hz,hi⟩ := mem_filter.mp hz
      exact ⟨hi,(hT _ hz).2.1,(hT _ hz).2.2.2.2⟩
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, card_univ,
        Fintype.card_fin, Nat.cast_ofNat]
      have hi := mul_lt_mul_of_pos_right hs (scale_pos hx)
      linarith only [hi,herr]

end TwinSwitch.Finish

end PartFinishTotal

section PartFinishAssembly

open Real Filter Finset TwinSwitch.Finish ChenCore

set_option maxRecDepth 4000 in
theorem TwinSwitch.finish (h : TwinSwitch.Sieve.RectUpper) : (by
  classical
  exact
    let split : ℕ → Prop := fun p =>
      ((Finset.range p).filter (fun a => (a^3+1) % p = (4*a) % p)).card = 3
    let C₂ : ℝ := ∏' l : Nat.Primes, if 2 < l.1 then 1 - 1 / ((l.1 : ℝ) - 1)^2 else 1
    let M : ℕ → ℝ := fun X => 2 * C₂ * (X : ℝ) / (Real.log (X : ℝ))^2
    let pairs : ℕ → Finset (ℕ × ℕ) := fun X =>
      ((Finset.range (X + 1)).product (Finset.range (X + 1))).filter fun rq =>
        let r := rq.1
        let q := rq.2
        r.Prime ∧ q.Prime ∧ r < q ∧ (r*q-2).Prime ∧
          X < 2*(r*q) ∧ r*q ≤ X ∧ X^9 ≤ r^20 ∧ r^100 ≤ X^49
    let _all : ℕ → ℝ := fun X => (pairs X).card
    let marked : ℕ → ℝ := fun X => ((pairs X).filter (fun rq => rq.1 ≠ 229 ∧ split rq.1)).card
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      marked X ≤ ((91 : ℝ)/1000 + ε) * M X / 2) := by
  classical
  dsimp only
  intro ε hε
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp (total_bound h)
  refine ⟨max X₀ 3, le_max_right _ _, ?_⟩
  intro X hX
  have hx : (1 : ℝ) < X := by
    exact_mod_cast (show 1 < X by omega)
  have hx' : (0 : ℝ) < X := by linarith
  have hs := scale_pos hx
  refine le_trans (hX₀ X (by omega) _ ?_) ?_
  · intro z hz
    obtain ⟨hz, hspl⟩ := mem_filter.mp hz
    obtain ⟨_, hz⟩ := mem_filter.mp hz
    obtain ⟨hr,hq,_,hprime,hl,hu,ha,hb⟩ := hz
    have hr' : (0 : ℝ) < z.1 := Nat.cast_pos.mpr hr.pos
    have h₁ := log_le_log (pow_pos hx' 9)
      (show (X : ℝ)^9 ≤ (z.1 : ℝ)^20 by exact_mod_cast ha)
    have h₂ := log_le_log (pow_pos hr' 100)
      (show (z.1 : ℝ)^100 ≤ (X : ℝ)^49 by exact_mod_cast hb)
    simp only [log_pow, Nat.cast_ofNat] at h₁ h₂
    exact ⟨hr,hspl.2,by linarith only [h₁],by linarith only [h₂],hq,hprime,hl,hu⟩
  · change 91/1000 * scale X ≤ (91/1000 + ε) * (2*twinConst*X/(log X)^2) / 2
    rw [show (91/1000 + ε) * (2*twinConst*X/(log X)^2) / 2 =
      (91/1000 + ε) * scale X by unfold scale; ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) hs.le

end PartFinishAssembly
