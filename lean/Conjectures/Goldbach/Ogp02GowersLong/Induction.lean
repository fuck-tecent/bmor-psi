import Conjectures.Goldbach.Ogp02GowersLong.Bilinear
import Conjectures.Goldbach.Ogp02GowersLong.Window
import Conjectures.Goldbach.Ogp02GowersLong.Sifting
import Conjectures.Goldbach.Ogp02GowersLong.Linear

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

theorem sum_zero {X N : ℕ} [NeZero N] (hx : X < N) (f : ℕ → ℂ) (F : ZMod N → ℂ) :
    ∑ x : ZMod N, zeroMod X f x * F x =
      ∑ n ∈ Ioc 0 X, extZero f n * F (n : ZMod N) := by
  let S := (univ : Finset (ZMod N)).filter (fun x => 1 ≤ x.val ∧ x.val ≤ X)
  have hs : ∀ x : ZMod N, x ∈ S ↔ 1 ≤ x.val ∧ x.val ≤ X :=
    fun x => mem_filter.trans (and_iff_right (mem_univ _))
  rw [← sum_subset (subset_univ S) (f := fun x => zeroMod X f x * F x) (by
    intro x _ hh
    rw [hs] at hh
    rw [zeroMod, ite_eq_right hh, zero_mul])]
  refine sum_nbij' ZMod.val (fun n => (n : ZMod N))
    (fun x h => mem_Ioc.mpr ((hs x).mp h)) ?_ (fun _ _ => ZMod.natCast_zmod_val _)
    (fun n h => ZMod.val_natCast_of_lt ((mem_Ioc.mp h).2.trans_lt hx)) ?_
  · intro n hn
    rw [hs, ZMod.val_natCast_of_lt ((mem_Ioc.mp hn).2.trans_lt hx)]
    exact mem_Ioc.mp hn
  · intro x hh
    have hv := (hs x).mp hh
    rw [zeroMod, ite_eq_left hv, ext_pos hv.1, ZMod.natCast_zmod_val]

theorem cube_sum {s X N : ℕ} [NeZero N] (hx : X < N) {D : ℝ} (hd : 0 < D)
    {f : ℕ → ℂ} (hn : 1 / D ≤ ‖cube s (zeroMod (R := N) X f)‖) :
    (X : ℝ) / D ≤ ‖∑ n ∈ Ioc 0 X, extZero f n *
      dual s (zeroMod (R := N) X f) (n : ZMod N)‖ := by
  rw [cube_dual, expect_eq_sum_div_card, card_univ, ZMod.card, sum_zero hx, norm_div,
    Complex.norm_natCast] at hn
  have hn' := (le_div_iff₀ (by exact_mod_cast NeZero.pos N : (0 : ℝ) < N)).mp hn
  rw [one_div, inv_mul_eq_div] at hn'
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hx.le) hd.le).trans hn'

theorem cube_small {s X N : ℕ} [NeZero N] (hs : 2 ≤ s) (hx : 1 ≤ X) (hn : 4 * X < N)
    {f : ℕ → ℂ} (hf : B f) :
    ‖cube s (zeroMod (R := N) X f)‖ ≤ U s X f := by
  have hcard : ((cubes s X).card : ℝ) ≤ (N : ℝ) ^ (s + 1) := by
    have h1 : B (fun _ => 1) := by constructor <;> simp
    have hw : ‖cube s (zeroMod (R := N) X (fun _ => 1))‖ ≤ 1 :=
      av_one (fun _ _ => av_one (fun _ _ => full_one (zeroMod_bound h1) _ _ _))
    rw [cube_ratio, ← transfer_card hs hx hn, norm_div, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast] at hw
    have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    exact (div_le_one (by positivity)).mp hw
  rw [cube_ratio, ← transfer hs hx hn, norm_div, norm_pow, Complex.norm_natCast]
  have hpos : (0 : ℝ) < (cubes s X).card := by exact_mod_cast card_pos.mpr (cubes_nonempty s hx)
  have hw := div_le_div_of_nonneg_left (norm_nonneg (total s X f)) hpos hcard
  rw [← U_pow] at hw
  exact hw.trans (pow_le_of_le_one (U_nonneg _ _ _) (U_le_one hx hf) (by positivity))

theorem cube_large {s X : ℕ} [NeZero (5 * X)] (hs : 2 ≤ s) (hx : 1 ≤ X)
    {f : ℕ → ℂ} {η d : ℝ} (hp : 0 < η) (hh : η ≤ U s X f)
    (hd : (5 * ((s : ℝ) + 1)) ^ (s + 1) ≤ d) :
    1 / (d / η ^ (2 ^ s : ℕ)) ≤ ‖cube s (zeroMod (R := 5 * X) X f)‖ := by
  have hx' : (0 : ℝ) < X := by exact_mod_cast hx
  have hpos : 0 < (5 * ((s : ℝ) + 1)) ^ (s + 1) := by positivity
  rw [cube_ratio, ← transfer hs hx (by omega : 4 * X < 5 * X), norm_div, norm_pow,
    Complex.norm_natCast, Nat.cast_mul, Nat.cast_ofNat]
  refine (one_div_le_one_div_of_le (by positivity)
    (div_le_div_of_nonneg_right hd (by positivity))).trans ?_
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (large_total hx hp.le hh)
  rw [mul_pow, mul_pow, div_pow]
  field_simp

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

/- Each step replaces the lower bound by a fixed power. -/
theorem drop_degree (s : ℕ) (hs : 2 ≤ s) :
    ∃ (d : ℝ) (L : ℕ), 128 ≤ d ∧ ∀ {X : ℕ} [NeZero (5 * X)] {f : ℕ → ℂ} {D : ℝ},
      1 ≤ X → B f → d ≤ D → D ^ 50 ≤ Real.log X →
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
  have hext : B (extZero f) := ⟨fun n _ => hf.ext_bound n, fun a b _ _ => hf.ext_mul a b⟩
  obtain ⟨hkD, hm, he14, he⟩ := ht D hD
  have hv := cube_sum (by omega : X < 5 * X) hp hc
  obtain ⟨A, M, γ, hM, hAM, ha, hu, hγ, hbi⟩ :=
    anchored hd' hx hl he14 hm (s + 1) hg hext hf.ext_bound hv
  obtain ⟨hn, hr, hl'⟩ := shape hd' hx hl hkD he hAM ha hu
  have h70 : 16 ≤ D ^ 70 := by
    have h1 : 1 ≤ D := by linarith
    exact (by linarith : 16 ≤ D).trans (le_self_pow₀ h1 (by decide : (70 : ℕ) ≠ 0))
  have hlow := hK h70 hM hn hr hl' g γ hg hγ hbi
  rw [pow_mul]
  exact hlow.trans (cube_small hs hx hR hf)

theorem eta_step (s : ℕ) (hs : 2 ≤ s) :
    ∃ (d : ℝ) (L : ℕ), 128 ≤ d ∧ ∀ {X : ℕ} {f : ℕ → ℂ} {η : ℝ},
      1 ≤ X → B f → 0 < η → η ≤ U (s + 1) X f →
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

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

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

theorem detect_next (s : ℕ) (hs : 2 ≤ s) (h : Detection s 1) : Detection (s + 1) 1 := by
  obtain ⟨d, L, hd, hstep⟩ := eta_step s hs
  obtain ⟨K, hk, hdet⟩ := h
  let n := (2 ^ (s + 1) : ℕ)
  let c := Real.log d + (n : ℝ)
  have hc : 0 ≤ c := add_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  let T := max (50 * c) (K * (1 + (L : ℝ) * c))
  have hT : 0 < T := lt_of_lt_of_le (by positivity : 0 < K * (1 + (L : ℝ) * c))
    (le_max_right _ _)
  refine ⟨T, hT, ?_⟩
  intro X f hx hf hf1 η hp hu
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
  have prev := hdet X f hx hf hf1 (1 / D ^ L) (by positivity) hlarge
  rw [Real.rpow_one] at prev
  exact prev.imp (fun h' => h'.trans hK) (fun h' => h'.mono (Real.exp_pos _) (Real.exp_le_exp.mpr hK))

theorem detect (s : ℕ) (hs : 2 ≤ s) : Detection s 1 := by
  induction s, hs using Nat.le_induction with
  | base => exact detect_two
  | succ s hs ih => exact detect_next s hs ih

theorem all_orders (s : ℕ) (hs : 2 ≤ s) : Bound s 1 :=
  (detect s hs).bound le_rfl

end OGPLongProof.High

end
