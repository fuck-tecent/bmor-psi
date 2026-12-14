import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGeomBase
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomPositive

/-!
The finite-overlap and positivity arguments below are adapted from
Goldbach-Proofs contributors, #2711, GeomFinite, GeomAlgebra and GeomPositive
(Apache-2.0). Here the summation group is any subgroup of SL₂(ℤ).
-/

noncomputable section
namespace TDAP.Geo
open Dwork.Tau.Mean.Geom MeasureTheory
open scoped ComplexConjugate Classical

variable (K : Subgroup SLZ) {F G H : Point → ℂ} {w : Point}

private def intoOne (γ : K) : Γ 1 :=
  ⟨γ.val, mem_Γ.mpr (by simp)⟩

private theorem intoOne_inj : Function.Injective (intoOne K) :=
  fun _ _ h => Subtype.ext (congrArg (fun g : Γ 1 => g.val) h)

local instance : Countable K := (intoOne_inj K).countable

private def orbitG (G : Point → ℂ) (w : Point) := ∑' γ : K, G (act (realSL γ.val) w)
private def dotG (F G : Point → ℂ) := ∫ w, F w * conj (orbitG K G w) ∂μ

private theorem overlap (hF : MatTest F) (hG : MatTest G) :
    ∃ s : Finset K, ∀ (w : Point), F w ≠ 0 →
      ∀ γ : K, G (act (realSL γ.val) w) ≠ 0 → γ ∈ s := by
  obtain ⟨s,hs⟩ := hF.overlap 1 hG
  have hf := s.finite_toSet.preimage (intoOne_inj K).injOn
  exact ⟨hf.toFinset, fun w hw γ hγ => hf.mem_toFinset.mpr (hs w hw (intoOne K γ) hγ)⟩

private theorem orbit_act_ae (G : Point → ℂ) (γ : K) :
    ∀ᵐ w ∂μ, orbitG K G (act (realSL γ) w) = orbitG K G w := by
  have hall : ∀ᵐ w ∂μ, ∀ δ : K, act (realSL δ * realSL γ) w =
      act (realSL δ) (act (realSL γ) w) :=
    ae_all_iff.mpr fun δ => act_mul_ae _ _
  filter_upwards [hall] with w hw
  unfold orbitG
  rw [← (Equiv.mulRight γ).tsum_eq (fun δ : K => G (act (realSL δ) w))]
  apply tsum_congr
  intro δ
  change G _ = G (act (realSL (δ.val * γ.val)) w)
  rw [map_mul,hw]

private theorem orbit_sum (hF : MatTest F) (hG : MatTest G) :
    ∃ s : Finset (K),
      (∀ γ ∉ s, ∀ w, F w * conj (G (act (realSL γ) w)) = 0) ∧
      (∀ w, F w * conj (orbitG K G w) =
        ∑ γ ∈ s, F w * conj (G (act (realSL γ) w))) := by
  obtain ⟨s,h⟩ := (overlap K hF) hG
  refine ⟨s, ?_, ?_⟩
  · intro γ hγ w
    by_cases hF' : F w = 0
    · rw [hF',zero_mul]
    · have hg : G (act (realSL γ) w) = 0 := by_contra fun hg => hγ (h w hF' γ hg)
      rw [hg,map_zero,mul_zero]
  · intro w
    by_cases hF' : F w = 0
    · simp [hF']
    · have he : orbitG K G w = ∑ γ ∈ s, G (act (realSL γ) w) :=
        tsum_eq_sum fun γ hγ => by_contra fun hg => hγ (h w hF' γ hg)
      rw [he,map_sum,Finset.mul_sum]

private theorem integrable_dot (hF : MatTest F) (hG : MatTest G) :
    Integrable (fun w => F w * conj (orbitG K G w)) μ := by
  obtain ⟨s,_,hs⟩ := (orbit_sum K hF) hG
  simp_rw [hs]
  exact integrable_finsetSum _ fun γ _ => hF.integrable_orbital hG _

private theorem dot_eq_tsum (hF : MatTest F) (hG : MatTest G) :
    dotG K F G = ∑' γ : K, ∫ w, F w * conj (G (act (realSL γ) w)) ∂μ := by
  obtain ⟨s,h,hs⟩ := (orbit_sum K hF) hG
  unfold dotG
  simp_rw [hs]
  rw [integral_finsetSum s fun γ _ => hF.integrable_orbital hG (realSL γ)]
  exact (tsum_eq_sum (s := s) (fun γ hγ => by simp_rw [h γ hγ]; exact integral_zero _ _)).symm

private theorem distribute_sub (a b c : ℂ) : (a - b) * c = a * c - b * c := sub_mul a b c

private theorem dot_conj (hF : MatTest F) (hG : MatTest G) :
    dotG K F G = conj (dotG K G F) := by
  rw [(dot_eq_tsum K hF) hG,(dot_eq_tsum K hG) hF,Complex.conj_tsum,
    ← (Equiv.inv (K)).tsum_eq
      (fun γ : K => conj (∫ w, G w * conj (F (act (realSL γ) w)) ∂μ))]
  apply tsum_congr
  intro γ
  change _ = conj (∫ w, G w * conj (F (act (realSL (γ.val)⁻¹) w)) ∂μ)
  rw [map_inv]
  exact hF.orbital_conj hG _

private theorem dot_sub_mul (hF : MatTest F) (hG : MatTest G) (hH : MatTest H)
    (c : ℂ) : dotG K (fun w => F w - c * G w) H = dotG K F H - c * dotG K G H := by
  unfold dotG
  simp_rw [distribute_sub,mul_assoc c]
  rw [integral_sub ((integrable_dot K hF) hH) (((integrable_dot K hG) hH).const_mul c),
    integral_const_mul]

private theorem mul_orbit (hF : MatTest F) (hG : MatTest G) :
    MatTest (fun w => F w * conj (orbitG K G w)) := by
  obtain ⟨s,_,he⟩ := (orbit_sum K hF) hG
  obtain ⟨C,_,hc⟩ := hF.uniform
  obtain ⟨D,_,hd⟩ := hG.uniform
  refine hF.of_support ?_ (fun _ hw => left_ne_zero_of_mul hw) (∑ _γ ∈ s, C * D) ?_
  · simp_rw [he]
    exact s.stronglyMeasurable_fun_sum fun γ _ => hF.measurable.mul
      ((hG.measurable.comp_measurable (measurable_act (realSL γ))).star)
  · intro w _
    rw [he]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun γ _ => ?_
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hc w) (hd _) (norm_nonneg _) ((norm_nonneg _).trans (hc w))

private theorem orbit_hit_ge (hF : MatTest F) (hw : F w ≠ 0) :
    1 ≤ (orbitG K (hit F) w).re := by
  obtain ⟨s,hs⟩ := (overlap K hF) hF.hit_test
  have he : orbitG K (hit F) w = ∑ γ ∈ s, hit F (act (realSL γ) w) :=
    tsum_eq_sum fun γ hγ => by_contra fun hn => hγ (hs w hw γ hn)
  have hone : hit F (act (realSL ((1 : K).val)) w) = 1 := by
    change hit F (act (realSL 1) w) = 1
    rw [map_one,act_one,hit_of_ne hw]
  have hm : (1 : K) ∈ s := hs w hw _ (hone.symm ▸ one_ne_zero)
  rw [he,Complex.re_sum]
  apply le_trans _ (Finset.single_le_sum _ hm)
  · rw [hone,Complex.one_re]
  · intro γ _
    by_cases h : F (act (realSL γ) w) = 0
    · rw [hit_of_eq h,Complex.zero_re]
    · rw [hit_of_ne h,Complex.one_re]
      exact zero_le_one

private def weight (F : Point → ℂ) (w : Point) : ℂ := hit F w / orbitG K (hit F) w

private theorem weight_eq_zero (hw : F w = 0) : weight K F w = 0 := by
  rw [weight,hit_of_eq hw,zero_div]

private theorem weight_test (hF : MatTest F) : MatTest (weight K F) := by
  obtain ⟨s,hs⟩ := (overlap K hF) hF.hit_test
  have he : weight K F =
      fun w => hit F w / (∑ γ ∈ s, hit F (act (realSL γ) w)) := by
    funext w
    by_cases hw : F w = 0
    · rw [weight_eq_zero K hw, hit_of_eq hw, zero_div]
    · have hi : orbitG K (hit F) w = ∑ γ ∈ s, hit F (act (realSL γ) w) :=
        tsum_eq_sum fun γ hγ => by_contra fun hn => hγ (hs w hw γ hn)
      rw [weight,hi]
  refine hF.of_support ?_ (fun w h h' => h (weight_eq_zero K h')) 1 ?_
  · rw [he]
    exact hF.hit_test.measurable.div (s.stronglyMeasurable_fun_sum fun γ _ =>
      hF.hit_test.measurable.comp_measurable (measurable_act (realSL γ)))
  · intro w h
    have hw : F w ≠ 0 := fun h' => h (weight_eq_zero K h')
    have hh := ((orbit_hit_ge K hF) hw).trans (Complex.re_le_norm _)
    rw [weight,hit_of_ne hw,norm_div,norm_one]
    exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hh)).mpr (by simpa using hh)

private theorem weight_re (hF : MatTest F) (w : Point) : 0 ≤ (weight K F w).re := by
  by_cases hw : F w = 0
  · rw [weight_eq_zero K hw,Complex.zero_re]
  · rw [weight,hit_of_ne hw,Complex.div_re,Complex.one_im,Complex.one_re,zero_mul,zero_div,add_zero,
      one_mul]
    exact div_nonneg (zero_le_one.trans ((orbit_hit_ge K hF) hw)) (Complex.normSq_nonneg _)

private theorem orbit_weight (hF : MatTest F) :
    ∀ᵐ w ∂μ, F w ≠ 0 → orbitG K (weight K F) w = 1 := by
  have hh := ae_all_iff.mpr (orbit_act_ae K (hit F))
  filter_upwards [hh] with w hw
  intro hf
  have hn : orbitG K (hit F) w ≠ 0 := by
    intro h
    have hk := (orbit_hit_ge K hF) hf
    rw [h,Complex.zero_re] at hk
    exact one_ne_zero (le_antisymm hk zero_le_one)
  calc
    orbitG K (weight K F) w =
        ∑' γ : K, hit F (act (realSL γ) w) / orbitG K (hit F) w :=
      tsum_congr fun γ => congrArg (hit F (act (realSL γ) w) / ·) (hw γ)
    _ = 1 := by rw [tsum_div_const]; exact div_self hn

private theorem orbit_mul_orbit_ae (F G : Point → ℂ) :
    ∀ᵐ w ∂μ, orbitG K (fun z => F z * conj (orbitG K G z)) w =
      orbitG K F w * conj (orbitG K G w) := by
  have hh := ae_all_iff.mpr (orbit_act_ae K G)
  filter_upwards [hh] with w hw
  unfold orbitG
  rw [← tsum_mul_right]
  exact tsum_congr fun γ => congrArg (fun z => F (act (realSL γ) w) * conj z) (hw γ)

private theorem dot_nonneg (hF : MatTest F) : 0 ≤ (dotG K F F).re := by
  let H (w : Point) := F w * conj (orbitG K F w)
  have hH : MatTest H := (mul_orbit K hF) hF
  have hW := (weight_test K hF)
  have he : dotG K F F = dotG K H (weight K F) := by
    apply integral_congr_ae
    filter_upwards [(orbit_weight K hF)] with w hw
    by_cases hf : F w = 0
    · simp [H,hf]
    · rw [hw hf,map_one,mul_one]
  rw [he,(dot_conj K hH) hW,Complex.conj_re]
  have hi := (integrable_dot K hW) hH
  change 0 ≤ RCLike.re (∫ w, weight K F w * conj (orbitG K H w) ∂μ)
  rw [← integral_re hi]
  apply integral_nonneg_of_ae
  filter_upwards [orbit_mul_orbit_ae K F F] with w hw
  change 0 ≤ (weight K F w * conj (orbitG K (fun z => F z * conj (orbitG K F z)) w)).re
  rw [hw,Complex.mul_conj,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonneg ((weight_re K hF) w) (Complex.normSq_nonneg _)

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

private theorem norm_dot_sq_le (hF : MatTest F) (hG : MatTest G) :
    ‖dotG K F G‖ ^ 2 ≤ (dotG K F F).re * (dotG K G G).re := by
  let c := dotG K F G
  have hswap : dotG K G F = conj c := (dot_conj K hG) hF
  refine quadratic_bound ((dot_nonneg K hG)) (sq_nonneg _) (fun x => ?_)
  let z := (x : ℂ) * c
  let H (w : Point) := F w - z * G w
  have hH : MatTest H := hF.sub_mul hG z
  have h := (dot_nonneg K hH)
  have he : dotG K H H = dotG K F F - z * conj c - conj z * (c - z * dotG K G G) := by
    rw [(dot_conj K hH) hH]
    rw [show dotG K H H = dotG K F H - z * dotG K G H from (dot_sub_mul K hF) hG hH z,
      (dot_conj K hF) hH,(dot_conj K hG) hH]
    rw [map_sub,map_mul,starRingEnd_self_apply,starRingEnd_self_apply]
    rw [show dotG K H F = dotG K F F - z * dotG K G F from (dot_sub_mul K hF) hG hF z,
      show dotG K H G = dotG K F G - z * dotG K G G from (dot_sub_mul K hF) hG hG z, hswap]
  have hk : dotG K H H =
      dotG K F F - 2 * x * (Complex.normSq c : ℂ) +
        (x : ℂ) ^ 2 * (Complex.normSq c : ℂ) * dotG K G G := by
    rw [he,← Complex.mul_conj]
    dsimp [z]
    rw [map_mul,Complex.conj_ofReal]
    ring
  rw [hk] at h
  rw [← Complex.normSq_eq_norm_sq]
  change 0 ≤ (dotG K F F).re - 2 * x * Complex.normSq c +
    x ^ 2 * Complex.normSq c * (dotG K G G).re
  rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_pow,← Complex.ofReal_mul, Complex.add_re, Complex.sub_re,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at h
  exact h

theorem subgroup_summable (hF : MatTest F) (hG : MatTest G) :
    Summable (fun γ : K => corr F G (realSL γ.val)) := by
  obtain ⟨s,h,_⟩ := orbit_sum K hF hG
  refine summable_of_ne_finset_zero (s := s) ?_
  intro γ hγ
  unfold corr
  simp_rw [h γ hγ]
  exact integral_zero _ _

theorem subgroup_cs (hF : MatTest F) (hG : MatTest G) :
    ‖∑' γ : K, corr F G (realSL γ.val)‖ ^ 2 ≤
      (∑' γ : K, corr F F (realSL γ.val)).re *
      (∑' γ : K, corr G G (realSL γ.val)).re := by
  have h := norm_dot_sq_le K hF hG
  rw [dot_eq_tsum K hF hG, dot_eq_tsum K hF hF, dot_eq_tsum K hG hG] at h
  exact h

end TDAP.Geo
