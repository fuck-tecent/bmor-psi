import Conjectures.Goldbach.Ogp02OneModel.Difference
import Conjectures.Goldbach.Ogp02GowersShort.Major
import Conjectures.Goldbach.Ogp02GowersShort.Anchor
import Conjectures.Goldbach.Ogp02GowersShort.Threshold
import Conjectures.Goldbach.Ogp02OneModel.Raise

/- Adapt the verified Ogp02GowersShort descent and Fourier detection
   to a normalized difference. The AP conclusion retains the difference. -/
noncomputable section
namespace SingleApprox
open Finset OGPWindow OGPWindow.High
open scoped BigOperators Classical

def Test (s : ℕ) (E : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (X : ℕ) (f : ℕ → ℂ), 16 ≤ X → Pair f →
    ∀ η : ℝ, 0 < η → η ≤ U s X f →
      Real.log (Real.log X) ≤ K * height η ^ E ∨
        LargeAP X f (Real.exp (K * height η ^ E))

theorem linear_inverse {X : ℕ} {f : ℕ → ℂ} (hx : 16 ≤ X) (hf : Pair f) {η : ℝ}
    (hη : 0 < η) (h1 : η ≤ 1) (α : ℝ) (hlarge : η^2 * X / 16 ≤ ‖Arc.linearSum X f α‖) :
    Real.log (Real.log X) ≤ 100000000 * height η ∨
      LargeAP X f (Real.exp (100000000 * height η)) := by
  let Z := 1000000 / η^2
  let R := Z^2
  have hx' : (16:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0:ℝ) < X := by linarith
  have hz0 : 0 < Z := by unfold Z; positivity
  have hz : 1000000 ≤ Z := by
    unfold Z
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hη.le h1 2]
  have hr : 10000 ≤ R := by unfold R; nlinarith
  have hr0 : 0 < R := by linarith
  have he : η^2 * Z = 1000000 := by unfold Z; field_simp
  have hzlog : Real.log Z ≤ 1000000 - 2 * Real.log η := by
    unfold Z
    rw [Real.log_div (by norm_num) (by positivity),Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000000)]
  have hrlog : Real.log R ≤ 2000000 - 4 * Real.log η := by
    unfold R
    rw [Real.log_pow]
    norm_num
    linarith
  have heta := Real.log_nonpos hη.le h1
  rcases le_or_gt (Real.log X) (2 * R) with hl | hl
  · left
    have h := Real.log_le_log (by linarith [log_one hx'] : 0 < Real.log X) hl
    rw [Real.log_mul (by norm_num) hr0.ne'] at h
    unfold height
    linarith [Real.log_two_lt_d9]
  have hlog : Real.log R ≤ 2 * Z := by
    unfold R
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos hz0]
  have hid : η^2 * R = 1000000 * Z := by
    calc
      _ = η^2 * Z * Z := by unfold R; ring
      _ = _ := by rw [he]
  have hsave : 10000 * X * (Real.log R / R) < η^2 * X / 16 := by
    rw [← mul_div_assoc,div_lt_div_iff₀ hr0 (by norm_num)]
    have h : 10000 * Real.log R * 16 < η^2 * R := by linarith
    linarith only [mul_lt_mul_of_pos_right h hx0]
  have hbig : 17 * X / R < ‖Arc.linearSum X f α‖ := by
    apply lt_of_lt_of_le _ hlarge
    rw [div_lt_div_iff₀ hr0 (by norm_num)]
    have h : 17 * 16 < η^2 * R := by linarith
    linarith only [mul_lt_mul_of_pos_right h hx0]
  have hmajor : ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ R^5 ∧ ∃ a : ℤ,
      |α - (a:ℝ)/q| ≤ R^5 / ((X:ℝ)/R) := by
    by_contra hn
    push Not at hn
    obtain ⟨a,ha,hsel⟩ := hf.select (Icc 1 X) (fun n => Arc.addPhase (α*n))
    exact hsave.not_ge (hlarge.trans (hsel.trans (Arc.phase_minor X a ha α R hr hx hl.le hn)))
  obtain ⟨q,hq,hqR,a,ha⟩ := hmajor
  right
  refine (Arc.major_at_scale hx hr hbig hq hqR a ha).mono (by positivity) ?_
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  unfold height
  norm_num
  linarith

theorem detect_two : Test 2 1 := by
  refine ⟨100000000, by norm_num, ?_⟩
  intro X f hx hf η hp hη
  have hx1 : 1 ≤ X := by omega
  have : NeZero (5*X) := ⟨by omega⟩
  obtain ⟨α,ha⟩ := fourier_extract hx1 hf hp hη (transfer le_rfl hx1 (by omega) f)
  rw [Real.rpow_one]
  exact linear_inverse hx hf hp (hη.trans (U_le_one hx1 hf)) α ha

theorem drop_degree (s : ℕ) (hs : 2 ≤ s) :
    ∃ (d : ℝ) (L : ℕ), 128 ≤ d ∧ ∀ {X : ℕ} [NeZero (5 * X)] {f : ℕ → ℂ} {D : ℝ},
      1 ≤ X → Pair f → d ≤ D → D ^ 50 ≤ Real.log X →
      1 / D ≤ ‖cube (s + 1) (zeroMod (R := 5 * X) X f)‖ →
      1 / D ^ L ≤ U s X f := by
  obtain ⟨K, hk, hK⟩ := bilinear_lower s hs
  obtain ⟨d, hd, ht⟩ := threshold hk
  refine ⟨d, 70 * (2 * K), hd, ?_⟩
  intro X _ f D hx hf hD hl hc
  have hd' := hd.trans hD
  have hp : 0 < D := by linarith
  have hR : 4 * X < 5 * X := by omega
  let g := zeroMod (R := 5 * X) X f
  have hg : ∀ x, ‖g x‖ ≤ 1 := zeroMod_bound hf
  obtain ⟨hkD, hm, he14, he⟩ := ht D hD
  have hv := cube_sum (by omega : X < 5 * X) hp hc
  obtain ⟨a,ha,hsel⟩ := hf.ext.select (Ioc 0 X) (sampled (s + 1) g)
  have hext : B (extZero a) := ⟨fun n _ => ha.ext_bound n, fun i j _ _ => ha.ext_mul i j⟩
  have hv' : (X:ℝ)/D ≤ ‖∑ n ∈ Ioc 0 X, extZero a n * sampled (s+1) g n‖ := by
    have he : ∑ n ∈ Ioc 0 X, extZero a n * sampled (s+1) g n =
        ∑ n ∈ Ioc 0 X, a n * sampled (s+1) g n :=
      sum_congr rfl fun n hn => by rw [ext_pos (mem_Ioc.mp hn).1]
    rw [he]
    exact hv.trans hsel
  obtain ⟨A, M, γ, hM, hAM, ha, hu, hγ, hbi⟩ :=
    anchored hd' hx hl he14 hm (s + 1) hg hext ha.ext_bound hv'
  obtain ⟨hn, hr, hl'⟩ := shape hd' hx hl hkD he hAM ha hu
  have h70 : 16 ≤ D ^ 70 := by
    have h1 : 1 ≤ D := by linarith
    exact (by linarith : 16 ≤ D).trans (le_self_pow₀ h1 (by decide : (70 : ℕ) ≠ 0))
  have hlow := hK h70 hM hn hr hl' g γ hg hγ hbi
  rw [pow_mul]
  exact hlow.trans (cube_small hs hx hR hf)

theorem eta_step (s : ℕ) (hs : 2 ≤ s) :
    ∃ (d : ℝ) (L : ℕ), 128 ≤ d ∧ ∀ {X : ℕ} {f : ℕ → ℂ} {η : ℝ},
      1 ≤ X → Pair f → 0 < η → η ≤ U (s + 1) X f →
      let D := d / η ^ (2 ^ (s + 1) : ℕ)
      128 ≤ D ∧ (Real.log X ≤ D ^ 50 ∨ 1 / D ^ L ≤ U s X f) := by
  obtain ⟨d, L, hd, h⟩ := drop_degree s hs
  let a : ℝ := (5 * (((s + 1 : ℕ) : ℝ) + 1)) ^ (s + 1 + 1)
  refine ⟨max d a, L, hd.trans (le_max_left _ _), ?_⟩
  intro X f η hx hf hp hh D
  have : NeZero (5 * X) := ⟨by omega⟩
  have hη := hh.trans (U_le_one hx hf)
  have hD : d ≤ D := by
    apply (le_div_iff₀ (by positivity : 0 < η ^ (2 ^ (s + 1) : ℕ))).mpr
    exact (mul_le_of_le_one_right (by linarith : 0 ≤ d)
      (pow_le_one₀ hp.le hη)).trans (le_max_left _ _)
  refine ⟨hd.trans hD, ?_⟩
  rcases le_total (Real.log X) (D ^ 50) with hL | hL
  · exact Or.inl hL
  · exact Or.inr (h hx hf hD hL (cube_large (by omega) hx hp hh (le_max_right d a)))

theorem log_budget {d η : ℝ} (hd : 128 ≤ d) (hp : 0 < η) (hu : η ≤ 1) (n : ℕ) :
    Real.log (d / η ^ n) ≤ (Real.log d + (n : ℝ)) * height η := by
  have hd' : 1 ≤ d := by linarith
  have hh := mul_le_mul_of_nonneg_left (height_one hp hu) (Real.log_nonneg hd')
  rw [Real.log_div (by linarith) (by positivity), Real.log_pow]
  unfold height at *
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem height_budget {D H c : ℝ} (hp : 0 < D) (hH : 1 ≤ H) (hc : Real.log D ≤ c * H)
    (L : ℕ) : height (1 / D ^ L) ≤ (1 + (L : ℝ) * c) * H := by
  rw [height, Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow]
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) L)]

theorem detect_next (s : ℕ) (hs : 2 ≤ s) (h : Test s 1) : Test (s + 1) 1 := by
  obtain ⟨d, L, hd, hstep⟩ := eta_step s hs
  obtain ⟨K, hk, hdet⟩ := h
  let n := (2 ^ (s + 1) : ℕ)
  let c := Real.log d + (n : ℝ)
  have hc : 0 ≤ c := add_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  let T := max (50 * c) (K * (1 + (L : ℝ) * c))
  have hT : 0 < T := lt_of_lt_of_le (by positivity : 0 < K * (1 + (L : ℝ) * c))
    (le_max_right _ _)
  refine ⟨T, hT, ?_⟩
  intro X f hx hf η hp hu
  rw [Real.rpow_one]
  have hx' : 1 ≤ X := by omega
  have hxR : (16 : ℝ) ≤ X := by exact_mod_cast hx
  have hη := hu.trans (U_le_one hx' hf)
  have hh := height_one hp hη
  have hh0 : 0 ≤ height η := by linarith
  let D := d / η ^ n
  have hlog : Real.log D ≤ c * height η := log_budget hd hp hη n
  obtain ⟨hD, hor⟩ := hstep hx' hf hp hu
  change 128 ≤ D at hD
  have hD' : 0 < D := by linarith
  rcases hor with hsmall | hlarge
  · left
    have hll := Real.log_le_log (by linarith [log_one hxR] : 0 < Real.log X)
      (show Real.log X ≤ D ^ 50 from hsmall)
    rw [Real.log_pow] at hll
    push_cast at hll
    have ht : 50 * c ≤ T := le_max_left _ _
    linarith only [hll, hlog, mul_le_mul_of_nonneg_right ht hh0]
  have hxη := height_budget hD' hh hlog L
  have ht : K * (1 + (L : ℝ) * c) ≤ T := le_max_right _ _
  have hK : K * height (1 / D ^ L) ≤ T * height η := by
    linarith only [mul_le_mul_of_nonneg_left hxη hk.le, mul_le_mul_of_nonneg_right ht hh0]
  have prev := hdet X f hx hf (1 / D ^ L) (by positivity) hlarge
  rw [Real.rpow_one] at prev
  exact prev.imp (fun h' => h'.trans hK) (fun h' => h'.mono (Real.exp_pos _) (Real.exp_le_exp.mpr hK))

theorem detect (s : ℕ) (hs : 2 ≤ s) : Test s 1 := by
  induction s, hs using Nat.le_induction with
  | base => exact detect_two
  | succ s hs ih => exact detect_next s hs ih

end SingleApprox
