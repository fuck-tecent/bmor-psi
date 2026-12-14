import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Gaussian.Real
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior015
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior022
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior005

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
private theorem product_image_245 {I K L F : Type*} [CommMonoid K] [CommMonoid L]
    [FunLike F K L] [MonoidHomClass F K L] (f : F) (g : I → K) (s : Finset I) :
    f (∏ i ∈ s, g i) = ∏ i ∈ s, f (g i) := map_prod f g s


-- OpenAI math · OAI.NumberTheory.Transcendence.Shared.GaussianAbsolute
section
section

namespace OAI.NumberTheory.Transcendence

open MeasureTheory ProbabilityTheory Real Set

section

theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos : (∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull : (∫ x : ℝ, |x| * exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := fun x : ℝ ↦ x * exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, hpos, mul_one] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert hfull using 1
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  congr 2
  ring

end

end OAI.NumberTheory.Transcendence
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical

namespace Cap

abbrev μ := stdGaussian Plane

lemma integ (x : Plane) : Integrable (fun g => ⟪x, g⟫) μ :=
  IsGaussian.integrable_dual μ (InnerProductSpace.toDual ℝ _ x)

lemma marginal (x : Plane) :
    μ.map (fun g => ⟪x, g⟫) = gaussianReal 0 (‖x‖^2).toNNReal := by
  simpa only [LinearIsometryEquiv.norm_map, variance_dual_stdGaussian, integral_strongDual_stdGaussian] using!
    (IsGaussian.map_eq_gaussianReal (μ := stdGaussian Plane)
      (InnerProductSpace.toDual ℝ _ x))

lemma abs_projection (x : Plane) :
    √(2 * Real.pi) * (∫ g, |⟪x, g⟫| ∂μ) = 2 * ‖x‖ := by
  have h : μ.map (fun g => ⟪x, g⟫) = (gaussianReal 0 1).map (fun t => ‖x‖ * t) := by
    rw [marginal, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.coe_toNNReal _ (by positivity)
  rw [← integral_map (φ := fun g => ⟪x, g⟫) (f := fun t => |t|) (by fun_prop) (by fun_prop), h,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_mul, abs_norm, integral_const_mul]
  rw [mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]

lemma projection_ae {x : Plane} (hx : x ≠ 0) : ∀ᵐ g ∂μ, ⟪x, g⟫ ≠ 0 := by
  have h : (‖x‖^2).toNNReal ≠ 0 := by positivity
  have := nullSingletonClass_gaussianReal (μ := 0) h
  refine (ae_map_iff (f := fun g => ⟪x, g⟫) (p := (· ≠ 0))
    (by fun_prop) (measurableSet_singleton _).compl).mp ?_
  rw [marginal, ae_iff]
  simp

variable {s : Finset Plane}

def support (s : Finset Plane) (g : Plane) :=
  if h : s.Nonempty then s.sup' h (fun x => ⟪x, g⟫) else 0

lemma width_eq (s : Finset Plane) :
    width s = √(2 * Real.pi) * ∫ g, support s g ∂μ := by
  by_cases h : s.Nonempty
  · simp only [width, support, dite_eq_left h]
    exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun g =>
      congrArg _ (funext (fun x => real_inner_comm ..))))
  · simp [width, support, h]

lemma support_one (x g : Plane) : support {x} g = ⟪x, g⟫ := by simp [support]

lemma ins (hs : s.Nonempty) (x g : Plane) :
    support (insert x s) g = max ⟪x, g⟫ (support s g) := by
  rw [support, dite_eq_left (Finset.insert_nonempty ..), Finset.sup'_insert hs,
    support, dite_eq_left hs]

lemma le_support {x : Plane} (hx : x ∈ s) (g : Plane) : ⟪x, g⟫ ≤ support s g := by
  rw [support, dite_eq_left ⟨x, hx⟩]
  exact Finset.le_sup' (fun x => ⟪x, g⟫) hx

lemma integrable (s : Finset Plane) : Integrable (support s) μ := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [show support ∅ = (fun _ => 0) from funext (fun _ => by simp [support])]
    exact integrable_zero ..
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simp_rw [show support {x} = _ from funext (support_one x)]; exact integ x
  | cons x s h hs ih =>
    rw [Finset.cons_eq_insert, funext (ins hs x)]
    exact (integ x).sup ih

lemma range_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) =
      (|a-b|+|b-c|+|c-a|) / 2 := by
  grind [abs_eq_max_neg]

lemma width_triangle (a b c : Plane) :
    width {a, b, c} = perim3 a b c := by
  let s : Finset Plane := {a, b, c}
  have eq (g : Plane) : support s g + support s (-g) =
      (|⟪a-b, g⟫| + |⟪b-c, g⟫| + |⟪c-a, g⟫|) / 2 := by
    simp [s, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
      support_one, inner_sub_left, range_three]
  have hμ : MeasurePreserving (fun g => -g) μ μ :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hi := (integrable s).aestronglyMeasurable
  have hn : Integrable (fun g => support s (-g)) μ :=
    (hμ.integrable_comp hi).mpr (integrable s)
  have hm : (∫ g, support s (-g) ∂μ) = ∫ g, support s g ∂μ := by
    rw [← integral_map hμ.measurable.aemeasurable (f := support s)
      (by rwa [hμ.map_eq]), hμ.map_eq]
  have heq := integral_congr_ae (μ := μ) (.of_forall eq)
  have hab : Integrable (fun g => |⟪a-b, g⟫| + |⟪b-c, g⟫|) μ :=
    (integ _).abs.add (integ _).abs
  rw [integral_add (integrable _) hn, hm, integral_div,
    integral_add hab (integ _).abs,
    integral_add (integ _).abs (integ _).abs] at heq

  have hlin := congrArg (√(2 * Real.pi) * ·) heq
  change width s = _
  rw [width_eq, perim3, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith only [hlin, abs_projection (a-b), abs_projection (b-c), abs_projection (c-a)]

lemma width_pair (a b : Plane) : width {a, b} = dist a b := by
  simpa [perim3, dist_comm b a] using width_triangle a b b

lemma far (hs : s.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ z : Plane, (∀ x ∈ s, ‖x‖ < ‖z‖) ∧
      width (insert (-z) (insert z s)) ≤ dist (-z) z + ε := by
  obtain ⟨u, hu⟩ := exists_ne (0 : Plane)
  let z (r : ℝ) := r • u
  let D (r : ℝ) (g : Plane) :=
    support (insert (-(z r)) (insert (z r) s)) g - support {-(z r), z r} g
  have hd (r : ℝ) (g : Plane) :
      D r g = max 0 (support s g - |r * ⟪u, g⟫|) := by
    unfold D
    rw [ins (Finset.insert_nonempty ..), ins hs, ins (Finset.singleton_nonempty _),
      support_one, inner_neg_left, real_inner_smul_left]
    grind [abs_eq_max_neg]
  have lim : Tendsto (fun r => ∫ g, D r g ∂μ) atTop (𝓝 0) := by
    rw [← show (∫ _g : Plane, (0:ℝ) ∂μ) = 0 from integral_zero ..]
    refine tendsto_integral_filter_of_dominated_convergence (fun g => |support s g|) ?_ ?_
      (integrable s).abs ?_
    · exact .of_forall (fun _ => ((integrable _).sub (integrable _)).aestronglyMeasurable)
    · refine .of_forall fun r => .of_forall fun g => ?_
      rw [hd, Real.norm_eq_abs, abs_of_nonneg (le_max_left ..)]
      exact max_le (abs_nonneg _) ((sub_le_self _ (abs_nonneg _)).trans (le_abs_self _))

    · filter_upwards [projection_ae hu] with g hg
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (support s g / |⟪u, g⟫|)] with r hr
      rw [hd, abs_mul, max_eq_left]
      exact sub_nonpos.mpr ((div_le_iff₀ (abs_pos.mpr hg)).mp (hr.trans (le_abs_self _)))
  have ev := lim.const_mul (√(2 * Real.pi))
  rw [mul_zero] at ev
  obtain ⟨r, hsmall, hr⟩ := ((ev.eventually (ge_mem_nhds he)).and
    (eventually_gt_atTop (s.sup' hs norm / ‖u‖))).exists
  refine ⟨z r, fun x hx => (Finset.le_sup' norm hx).trans_lt ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hu)).mp (hr.trans_le (le_abs_self _))
  rw [← width_pair, width_eq, width_eq, ← sub_le_iff_le_add', ← mul_sub,
    ← integral_sub (integrable _) (integrable _)]
  exact hsmall

structure Frame (s : Finset Plane) where
  h : Plane → ℝ
  y : Plane → ℝ
  repr (g : Plane) : ∃ r q k : ℝ, ∀ v : Plane, ⟪v, g⟫ = r * h v + q * y v + k
  x : ℝ → Plane
  hx (t) : h (x t) = t
  yx (t) : y (x t) = 0
  start : ℝ
  contact : x start ∈ s
  above (v) : v ∈ s → 0 ≤ y v
  nearest (v) : v ∈ s → y v = 0 → h v ≤ start

def orth (z : Plane) : Plane := !₂[-(z 1), z 0]

lemma projection (v g z : Plane) :
    ⟪v, g⟫ * ‖z‖^2 = ⟪z, g⟫ * ⟪v, z⟫ + ⟪orth z, g⟫ * ⟪v, orth z⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, orth, Fin.sum_univ_two, Real.inner_apply]
  simp
  ring

lemma frame {z : Plane} (hs : s.Nonempty) (hz : z ∉ s)
    (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) : ∃ k : Frame s, k.start < 0 ∧ k.x 0 = z := by
  let h (v : Plane) := ⟪v-z, z⟫
  let j (v : Plane) := ⟪v-z, orth z⟫
  have hn (v) (hv : v ∈ s) : h v < 0 := by
    have hne : v-z ≠ 0 := fun g => hz (sub_eq_zero.mp g ▸ hv)
    have hpos : 0 < ‖v-z‖^2 := by positivity
    unfold h
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    rw [norm_sub_sq_real] at hpos
    linarith only [hpos, pow_le_pow_left₀ (norm_nonneg v) (hm _ hv) 2]
  obtain ⟨u, hu, hslope⟩ := Finset.exists_min_image s (fun v => j v / -h v) hs
  let m := j u / -h u
  let y (v) := j v - m * (-h v)
  have hu0 : y u = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (neg_ne_zero.mpr (hn u hu).ne)).symm
  obtain ⟨a, ha, ha'⟩ := Finset.exists_max_image (s.filter (fun v => y v = 0)) h
    ⟨u, Finset.mem_filter.mpr ⟨hu, hu0⟩⟩
  obtain ⟨has, hya⟩ := Finset.mem_filter.mp ha

  have nz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (by intro e; simpa [h, e] using hn a has)
  let x (t : ℝ) := (t / h a) • (a-z) + z
  have hx (t) : h (x t) = t := by
    unfold h x
    rw [add_sub_cancel_right, real_inner_smul_left]
    exact div_mul_cancel₀ _ (hn a has).ne
  have x0 : x 0 = z := by simp [x]
  refine ⟨⟨h, y, ?_, x, hx, ?_, h a, ?_, ?_, ?_⟩, hn a has, x0⟩
  · intro g
    refine ⟨(⟪z, g⟫ - m * ⟪orth z, g⟫) / ‖z‖^2, ⟪orth z, g⟫ / ‖z‖^2, ⟪z, g⟫, fun v => ?_⟩
    unfold y j h
    have e := projection (v-z) g z
    rw [inner_sub_left] at e
    field_simp
    linarith only [e]
  · intro t
    have eq : y (x t) = t / h a * y a := by
      unfold y j h x
      rw [add_sub_cancel_right, real_inner_smul_left, real_inner_smul_left]
      ring
    rw [eq, hya, mul_zero]
  · simpa [x, (hn a has).ne]
  · exact fun v hv => sub_nonneg.mpr ((le_div_iff₀ (neg_pos.mpr (hn _ hv))).mp (hslope _ hv))
  · exact fun v hv e => ha' v (Finset.mem_filter.mpr ⟨hv, e⟩)

namespace Frame

variable (k : Frame s)

def slope (b : Plane) (t : ℝ) := (k.h b - t) / k.y b

def win (b : Plane) : Set ℝ :=
  {t | ∀ c ∈ s, 0 < k.y c → 0 < k.y b ∧ k.slope c t ≤ k.slope b t}

lemma closed_win (b : Plane) : IsClosed (k.win b) := by
  unfold win
  simp only [Set.ofPred_forall]
  refine isClosed_iInter (fun c => isClosed_iInter (fun _ => isClosed_iInter (fun _ => ?_)))
  by_cases h : 0 < k.y b
  · simp only [h, true_and]
    unfold slope
    exact isClosed_le (by fun_prop) (by fun_prop)
  · simp [h]

lemma cover (t : ℝ) : ∃ b ∈ s, t ∈ k.win b := by
  by_cases h : (s.filter (fun b => 0 < k.y b)).Nonempty
  · obtain ⟨b, hb, hw⟩ := Finset.exists_max_image _ (fun b => k.slope b t) h
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hb
    exact ⟨b, hs, fun c hc hg => ⟨hp, hw _ (Finset.mem_filter.mpr ⟨hc, hg⟩)⟩⟩
  · exact ⟨_, k.contact, fun c hc hg => (h ⟨c, Finset.mem_filter.mpr ⟨hc, hg⟩⟩).elim⟩

lemma max_diff {a b c m : ℝ} (hm : b ≤ m) (hc : a ≤ max c m)
    (h : a < c → b < c → m ≤ max a b) :
    max c m - max a m = max a (max b c) - max a b := by grind

lemma increment {t u : ℝ} (ht : k.start ≤ t) (hu : t < u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) (g : Plane) :
    support (insert (k.x u) s) g - support (insert (k.x t) s) g =
      support {k.x t, b, k.x u} g - support {k.x t, b} g := by
  have hs : s.Nonempty := ⟨_, hb⟩
  obtain ⟨r, q, p, hg⟩ := k.repr g
  have he (z) : ⟪k.x z, g⟫ = r * z + p := by rw [hg, k.hx, k.yx, mul_zero, add_zero]
  simp only [ins hs, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
    support_one]
  refine max_diff (le_support hb g) ?_ ?_
  · rcases le_total 0 r with hr|hr
    · rw [he, he]
      exact le_max_of_le_left (by gcongr)
    · refine le_max_of_le_right (le_trans ?_ (le_support k.contact g))
      rw [he, he]
      linarith only [mul_le_mul_of_nonpos_left ht hr]
  intro htu hbu
  have hr : 0 ≤ r := by
    rw [he, he] at htu
    by_contra! hr
    linarith only [htu, mul_le_mul_of_nonpos_left hu.le hr.le]
  rw [support, dite_eq_left hs]
  refine Finset.sup'_le _ _ (fun c hc => ?_)

  rcases (k.above c hc).eq_or_lt with hz|hp
  · refine le_max_of_le_left ?_
    rw [he, hg, ← hz]
    linarith only [mul_le_mul_of_nonneg_left ((k.nearest _ hc hz.symm).trans ht) hr]
  have hb' := (htb _ hc hp).1
  have proj {z : ℝ} (hz : z ∈ k.win b) :
      (⟪c, g⟫ - ⟪k.x z, g⟫) * k.y b ≤ (⟪b, g⟫ - ⟪k.x z, g⟫) * k.y c := by
    rw [he, hg, hg]
    linarith only [mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ hp hb').mp (hz _ hc hp).2) hr]
  rcases le_total ⟪b, g⟫ ⟪k.x t, g⟫ with h|h
  · refine le_max_of_le_left ((mul_le_mul_iff_left₀ hb').mp ?_)
    linarith only [proj htb, mul_le_mul_of_nonneg_right h hp.le]
  · refine le_max_of_le_right ((mul_le_mul_iff_left₀ hb').mp ?_)
    rcases le_total (k.y b) (k.y c) with h'|h'
    · linarith only [proj hub, mul_le_mul_of_nonpos_left h' (sub_nonpos.mpr hbu.le)]
    · linarith only [proj htb, mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr h)]

end Frame

structure Step (s t : Finset Plane) (a b c : Plane) : Prop where
  left : a ∈ s
  right : b ∈ s
  fresh : c ∉ s
  ne : t.Nonempty
  sub : t ⊆ insert c s
  exact_gain : width t - width s = perim3 a b c - dist a b

inductive Chain : Finset Plane → Finset Plane → ℕ → Prop where
  | refl (s n) : Chain s s n
  | cons {s t u a b c n} : Step s t a b c → Chain t u n → Chain s u (n + 1)

namespace Frame

variable (k : Frame s)

def stage (t : ℝ) := insert (k.x t) s

lemma step {t u : ℝ} (ht : k.start ≤ t) (hu : t < u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) :
    Step (k.stage t) (k.stage u) (k.x t) b (k.x u) where
  left := Finset.mem_insert_self ..
  right := Finset.mem_insert_of_mem hb
  fresh := by
    intro h
    rcases Finset.mem_insert.mp h with he|hm
    · exact hu.ne' (by simpa only [k.hx] using congrArg k.h he)
    · have hn := k.nearest _ hm (k.yx _)
      rw [k.hx] at hn
      exact hu.not_ge (hn.trans ht)
  ne := Finset.insert_nonempty ..
  sub := Finset.insert_subset_insert _ (Finset.subset_insert ..)
  exact_gain := by
    rw [← width_triangle, ← width_pair]
    simp only [width_eq, ← mul_sub, ← integral_sub (integrable _) (integrable _)]
    exact congrArg _ (integral_congr_ae (.of_forall (k.increment ht hu hb htb hub)))

lemma chain {t r : ℝ} (ht : k.start ≤ t) (hr : t ≤ r)
    {F : Finset Plane} (hf : F ⊆ s)
    (hc : ∀ z ∈ Set.Ioc t r, ∃ b ∈ F, z ∈ k.win b) :
    Chain (k.stage t) (k.stage r) F.card := by
  induction F using Finset.strongInductionOn generalizing t with
  | _ F ih =>
    rcases hr.eq_or_lt with rfl|hlt
    · exact .refl ..
    have hfreq : ∃ᶠ z in 𝓝[>] t, ∃ b : F, z ∈ k.win b :=
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt)).frequently.mono fun z hz => by
        obtain ⟨b, hb, hz⟩ := hc z hz
        exact ⟨⟨b, hb⟩, hz⟩
    obtain ⟨⟨b, hb⟩, hfreq'⟩ := frequently_exists.mp hfreq
    have htb : t ∈ k.win b :=
      (k.closed_win b).mem_of_frequently_of_tendsto (f := id) hfreq'
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    obtain ⟨u, ⟨hu, hub⟩, hmax⟩ := (isCompact_Icc.inter_right (k.closed_win b)).exists_isGreatest
      ⟨t, ⟨le_rfl, hr⟩, htb⟩
    obtain ⟨z, hz, hzr⟩ := (hfreq'.and_eventually
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt))).exists
    have htu := hzr.1.trans_le (hmax ⟨⟨hzr.1.le, hzr.2⟩, hz⟩)

    rw [← Finset.card_erase_add_one hb]
    refine .cons (k.step ht htu (hf hb) htb hub)
      (ih _ (Finset.erase_ssubset hb) (ht.trans hu.1) hu.2
        ((Finset.erase_subset ..).trans hf) ?_)
    rintro y ⟨hy, hy'⟩
    obtain ⟨c, hc, hcy⟩ := hc y ⟨htu.trans hy, hy'⟩
    refine ⟨c, Finset.mem_erase.mpr ⟨?_, hc⟩, hcy⟩
    rintro rfl
    exact hy.not_ge (hmax ⟨⟨(htu.trans hy).le, hy'⟩, hcy⟩)

end Frame

theorem chain {z : Plane} (hs : s.Nonempty) (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) :
    Chain s (insert z s) s.card := by
  by_cases hz : z ∈ s
  · rw [Finset.insert_eq_of_mem hz]
    exact .refl ..
  obtain ⟨k, hk, e⟩ := frame hs hz hm
  simpa only [Frame.stage, Finset.insert_eq_of_mem k.contact, e] using
    k.chain le_rfl hk.le (F := s) (by rfl) (fun u _ => k.cover u)

end Cap

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Cost.Geometry
section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost.Scene

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Flat Cap
open scoped RealInnerProductSpace

variable (s : Scene)

private lemma support_identity (v : Plane) :
    Cap.support s.sites v + Cap.support {s.A, s.M} v =
    Cap.support {s.A, s.M, s.T} v + Cap.support {s.A, s.M, s.L} v := by
  rw [show s.sites = {s.L, s.T, s.A, s.M} by ext; simp [sites]; tauto]
  rw [show ({s.A, s.M, s.T} : Finset Plane) = {s.T, s.A, s.M} by ext; simp; tauto]
  rw [show ({s.A, s.M, s.L} : Finset Plane) = {s.L, s.A, s.M} by ext; simp; tauto]
  rw [ins (Finset.insert_nonempty ..), ins (Finset.insert_nonempty ..),
      ins (Finset.insert_nonempty ..)]
  rcases le_total 0 (v 0) with hv|hv
  · have hl : ⟪s.L, v⟫ ≤ Cap.support {s.A, s.M} v := by
      refine le_trans ?_ (le_support (show s.M ∈ ({s.A, s.M} : Finset Plane) by simp) v)
      simp [L, M, pt, PiLp.inner_apply, Fin.sum_univ_two, hv]
    rw [max_eq_right (hl.trans (le_max_right ..)), max_eq_right hl]
  · have ht : ⟪s.T, v⟫ ≤ Cap.support {s.A, s.M} v := by
      refine le_trans ?_ (le_support (show s.A ∈ ({s.A, s.M} : Finset Plane) by simp) v)
      simp [T, A, pt, PiLp.inner_apply, Fin.sum_univ_two]
      linarith only [hv, mul_nonpos_of_nonpos_of_nonneg hv (zero_le_one.trans s.gone)]
    rw [max_eq_right ht, add_comm]

private lemma width_identity :
    width s.sites + dist s.A s.M =
    width {s.A, s.M, s.T} + width {s.A, s.M, s.L} := by
  rw [← width_pair, width_eq, width_eq, width_eq, width_eq, ← mul_add, ← mul_add,
      ← integral_add (Cap.integrable _) (Cap.integrable _),
      ← integral_add (Cap.integrable _) (Cap.integrable _)]
  exact congrArg _ (integral_congr_ae (.of_forall (support_identity s)))

lemma width_increment :
    width s.sites = width {s.A, s.M, s.T} +
      (dist s.A s.L + dist s.M s.L - dist s.A s.M) / 2 := by
  linarith only [s.width_identity, dist_comm s.L s.A,
    show width {s.A, s.M, s.L} = (dist s.A s.M + dist s.M s.L + dist s.L s.A) / 2
      from width_triangle ..]

lemma width_eq_perimeter :
    width s.sites = (dist s.A s.L + 1 + dist s.M s.T + dist s.A s.T) / 2 := by
  rw [width_increment, width_triangle, perim3, dist_comm s.M s.L,
      dist_comm s.T s.A, dist_LM]
  ring

lemma width_upper : width s.sites ≤ dist s.A s.T + s.t ^ 2 := by
  rw [width_eq_perimeter, dist_AT]
  linarith only [s.al.2, s.mt', sq_nonneg s.t,
    mul_le_mul_of_nonneg_left s.gone s.mt.1]

lemma width_lower :
    dist s.A s.T + s.t ^ 2 / 10 ≤ width {s.A, s.M, s.T} := by
  rw [width_triangle, perim3, dist_comm s.T s.A, dist_AT]
  linarith only [s.mt.1, s.am]

end OAI.NumberTheory.ABC.Cost.Scene
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}

section Monoid
variable [CommMonoid K]

theorem Pure.congr (h : L.Pure T) (e : ∀ x, T x = T' x) : L.Pure T' :=
  funext e ▸ h

theorem pure_const (L : Layout S X) (c : K) : L.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ _ _ _ => rfl, by simp⟩

theorem At.pure {s : S} (h : L.At s T) : L.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h x y e
  · rfl

theorem Pure.mul (h : L.Pure T) (k : L.Pure T') : L.Pure (fun x => T x * T' x) := by
  classical
  obtain ⟨s,c,f,hf,he⟩ := h
  obtain ⟨t,d,g,hg,he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i x y e, hg i x y e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp

theorem pure_prod {J : Type*} {s : Finset J} {T : J → X → K}
    (h : ∀ i ∈ s, L.Pure (T i)) : L.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Pure.pull {f : Y → X} (h : L.Pure T) (hf : M.Local L f) :
    M.Pure (fun y => T (f y)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s,c, fun i y => g i (f y), fun i => (hg i).pull hf, fun y => e (f y)⟩

theorem Pure.tmul (h : L.Pure T) (k : M.Pure U) :
    (L.prod M).Pure (tmul T U) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))

theorem pure_tpi {A : I → Type} [Fintype I] {D : ∀ i, Layout S (A i)}
    {T : ∀ i, A i → K} (h : ∀ i, (D i).Pure (T i)) : (pi D).Pure (tpi T) :=
  pure_prod (fun i _ => (h i).pull (local_eval D i))

theorem Pure.map (h : L.Pure T) (f : S → S') : (L.map f).Pure T := by
  obtain ⟨s,c,g,hg,e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map f).pure)

theorem Pure.hom [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h : L.Pure T) (f : F) :
    L.Pure (fun x => f (T x)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s, f c, fun i x => f (g i x), fun i => (hg i).then_apply f,
    fun x => by simp only [e, map_mul, product_image_245]⟩

theorem Pure.factor (h : L.Pure T) (s : Finset S) (hs : L.supp ⊆ s) :
    ∃ (c : K) (f : S → X → K),
      (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x := by
  classical
  obtain ⟨t,c,f,hf,e⟩ := h
  rcases isEmpty_or_nonempty X with hem | ⟨⟨a⟩⟩
  · exact ⟨c, f, hf, fun x => isEmptyElim x⟩
  let v := t \ (s ∩ t)
  refine ⟨c * ∏ i ∈ v, f i a, fun i x => if i ∈ t then f i x else 1, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    have hv : ∏ i ∈ v, f i a = ∏ i ∈ v, f i x := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hi, his⟩ := Finset.mem_sdiff.mp hi
      apply hf i
      exact L.rel_of_notMem (fun hj => his (Finset.mem_inter.mpr ⟨hs hj, hi⟩)) a x
    dsimp only
    rw [e, hv, Finset.prod_ite_mem, mul_assoc,
        Finset.prod_sdiff Finset.inter_subset_right]

theorem Pure.factor_nonempty (h : L.Pure T) (s : Finset S) (hne : s.Nonempty)
    (hs : L.supp ⊆ s) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i ∈ s, f i x := by
  classical
  obtain ⟨c,f,hf,e⟩ := h.factor s hs
  obtain ⟨a,ha⟩ := hne
  refine ⟨fun i x => (if i = a then c else 1) * f i x, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    simp only [e, Finset.prod_mul_distrib]
    simp [ha]

theorem Pure.factor_all [Fintype S] [Nonempty S] (h : L.Pure T) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i, f i x :=
  h.factor_nonempty _ Finset.univ_nonempty (by simp)

end Monoid

theorem pure_eq [CommMonoidWithZero K] [Finite Y] [DecidableEq Y]
    {f g : X → Y} (hf : L.Local M f) (hg : L.Local M g) :
    L.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := M.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if M.coord i (f x) = M.coord i (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [(M.coord_eq_iff i ..).mpr (hf i e), (M.coord_eq_iff i ..).mpr (hg i e)]
  · intro x
    have he : (∀ i ∈ s, M.coord i (f x) = M.coord i (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply M.separate
        intro i
        by_cases hi : i ∈ M.supp
        · exact (M.coord_eq_iff i ..).mp (h i (by simpa [s]))
        · exact M.rel_of_notMem hi _ _
      · intro h i _
        rw [h]
    simp only [one_mul, Finset.prod_boole, he]

variable [CommSemiring K]

theorem sum_factor [Fintype X] [Nonempty X] (s : Finset S) (hs : L.supp ⊆ s)
    (f : S → X → K) (hf : ∀ i, L.At i (f i)) :
    ∑ x, ∏ i ∈ s, f i x = ∏ i ∈ s, ∑ᶠ y : L.Leg i, f i y.out := by
  classical
  let (i : S) := Fintype.ofFinite (L.Leg i)
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl), Fintype.prod_sum]
  apply Fintype.sum_equiv (L.legEquivOn s hs)
  intro x
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
  apply Finset.prod_congr rfl
  intro i _
  exact hf i _ _ ((L.coord_eq_iff i ..).mp (L.coord_out i _).symm)

theorem Pure.contract [Fintype Y] {T : X × Y → K} (h : (L.prod M).Pure T) :
    L.Pure (fun x => ∑ y, T (x,y)) := by
  classical
  rcases isEmpty_or_nonempty Y with hem | hn
  · simpa using L.pure_const (0 : K)
  obtain ⟨s,c,f,hf,e⟩ := h
  let s' := s ∪ M.finite_supp.toFinset
  let g (x : X) (i : S) (y : Y) := if i ∈ s then f i (x,y) else (1 : K)
  refine ⟨s', c, fun i x => ∑ᶠ z : M.Leg i, g x i z.out, ?_, ?_⟩
  · intro i x x' he
    apply finsum_congr
    intro z
    simp only [g, hf i (x,z.out) (x',z.out) ⟨he, M.refl ..⟩]
  · intro x
    have hs' : M.supp ⊆ s' := by
      intro i hi
      exact Finset.mem_union_right _ (by simpa)
    have hg : ∀ i, M.At i (g x i) := by
      intro i y y' he
      simp only [g, hf i (x,y) (x,y') ⟨L.refl .., he⟩]
    dsimp only
    rw [← M.sum_factor s' hs' (g x) hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [g, e, Finset.prod_ite_mem]
    simp [s']

theorem res_kernel [Fintype X] (T : X → K) {f : X × Y → K} (hf : (L.prod M).Pure f) :
    L.Res T M (fun y => ∑ x, T x * f (x,y)) :=
  (L.res_iff M ..).mpr ⟨f, hf, fun _ => rfl⟩

theorem Res.trans [Finite X] [Finite Y] (h : L.Res T M U) (k : M.Res U N V) :
    L.Res T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [res_iff] at h k ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2,h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem res_pull_contract [Finite X] [Fintype Z] (T : X → K)
    {f : Y × Z → X} {g : Y × Z → K}
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) :
    L.Res T M (fun y => ∑ z, T (f (y,z)) * g (y,z)) := by
  classical
  let := Fintype.ofFinite X
  rw [res_iff]
  let a (p : (X × Y) × Z) := p.1.1
  let b (p : (X × Y) × Z) := (p.1.2, p.2)
  have ha : ((L.prod M).prod N).Local L a := fun _ _ _ h => h.1.1
  have hb : ((L.prod M).prod N).Local (M.prod N) b := fun _ _ _ h => ⟨h.1.2,h.2⟩
  refine ⟨_, ((hg.pull hb).mul (pure_eq ha (hf.comp hb))).contract, ?_⟩
  intro y
  simp only [a, b, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x z => T x * _)]
  simp

theorem res_pull_mul [Finite X] (T : X → K) {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) :
    L.Res T M (fun y => T (f y) * g y) := by
  have h := M.local_fst (subsingle S Unit)
  simpa using res_pull_contract T (hf.comp h) (hg.pull h)

theorem res_pull [Finite X] (T : X → K) {f : Y → X} (hf : M.Local L f) :
    L.Res T M (fun y => T (f y)) := by
  simpa using res_pull_mul T hf (M.pure_const (1 : K))

theorem res_refl [Finite X] (L : Layout S X) (T : X → K) :
    L.Res T L T := res_pull T L.local_id

theorem res_contract [Finite X] [Fintype Y] (L : Layout S X) (M : Layout S Y)
    (T : X × Y → K) :
    (L.prod M).Res T L (fun x => ∑ y, T (x,y)) := by
  simpa using res_pull_contract T (L.prod M).local_id ((L.prod M).pure_const (1 : K))

theorem res_mul [Finite X] (T : X → K) (h : L.Pure T') :
    L.Res T L (fun x => T x * T' x) :=
  res_pull_mul T L.local_id h

theorem Res.map (h : L.Res T M U) (f : S → S') :
    (L.map f).Res T (M.map f) U := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g, by rw [← map_prod]; exact hg.map f, e⟩

theorem Res.hom [Finite X] [CommSemiring K'] {F : Type*}
    [FunLike F K K'] [RingHomClass F K K'] (h : L.Res T M U) (f : F) :
    L.Res (fun x => f (T x)) M (fun y => f (U y)) := by
  let := Fintype.ofFinite X
  rw [res_iff] at h ⊢
  obtain ⟨g,hg,e⟩ := h
  exact ⟨_, hg.hom f, fun y => by simp only [e, map_sum, map_mul]⟩

theorem Res.tmul [Finite X] [Finite X']
    {L' : Layout S X'} {M' : Layout S Y'} {T' : X' → K} {U' : Y' → K}
    (h : L.Res T M U) (h' : L'.Res T' M' U') :
    (L.prod L').Res (tmul T T') (M.prod M') (tmul U U') := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  rw [res_iff] at h h' ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := h'
  let D := (L.prod L').prod (M.prod M')
  let a (p : (X × X') × (Y × Y')) := (p.1.1, p.2.1)
  let b (p : (X × X') × (Y × Y')) := (p.1.2, p.2.2)
  have ha : D.Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have hb : D.Local (L'.prod M') b := fun _ _ _ h => ⟨h.1.2,h.2.2⟩
  refine ⟨_, (hf.pull ha).mul (hg.pull hb), ?_⟩
  intro y
  rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, tmul_apply, a, b]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

theorem res_tpi [Fintype I] {X Y : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {M : ∀ i, Layout S (Y i)}
    {T : ∀ i, X i → K} {U : ∀ i, Y i → K}
    (h : ∀ i, (L i).Res (T i) (M i) (U i)) :
    (pi L).Res (tpi T) (pi M) (tpi U) := by
  classical
  let (i : I) := Fintype.ofFinite (X i)
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i : I) (p : (∀ j, X j) × (∀ j, Y j)) := (p.1 i, p.2 i)
  have ha (i : I) : ((pi L).prod (pi M)).Local ((L i).prod (M i)) (a i) :=
    fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  refine ⟨fun p => ∏ i, f i (a i p), pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro y
  simp only [tpi_apply, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a]

theorem Res.tpow [Finite X] (h : L.Res T M U) (n : ℕ) :
    (L.pow n).Res (tpow T n) (M.pow n) (tpow U n) :=
  res_tpi (fun _ => h)

theorem Pure.res [Finite X] (h : L.Pure T) (k : L.Res T M U) : M.Pure U := by
  let := Fintype.ofFinite X
  rw [res_iff] at k
  obtain ⟨f,hf,e⟩ := k
  rw [funext e]
  have hs : (M.prod L).Local (L.prod M) Prod.swap := fun _ _ _ h => ⟨h.2,h.1⟩
  exact ((h.pull (M.local_snd L)).mul (hf.pull hs)).contract

theorem sum_shared_mul [Nonempty I] [Fintype X] [Fintype (I → X)]
    (g : (I → X) → K) :
    ∑ x, Tensor.shared I X K x * g x = ∑ a, g (fun _ => a) := by
  classical
  let i := Classical.arbitrary I
  let f (a : X) (_ : I) := a
  have h (x : I → X) :
      Tensor.shared I X K x * g x = ∑ a, if x = f a then g x else 0 := by
    rw [Finset.sum_eq_single (x i)]
    · have hx : (∀ i j, x i = x j) ↔ x = f (x i) :=
        ⟨fun e => funext (fun _ => e _ _),
          fun e i j => (congrFun e i).trans (congrFun e j).symm⟩
      simp [Tensor.shared, hx]
    · intro b _ hb
      exact ite_eq_right (fun e => hb (congrFun e i).symm)
    · simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [f]

theorem res_sum_shared [Finite X] [Fintype I] {U : I → Y → K} (s : Finset S)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s) (h : ∀ i, L.Res T M (U i)) :
    (L.prod (shared (fun a : s => (a:S)) I)).Res (tmul T (Tensor.shared s I K)) M
      (fun y => ∑ i, U i y) := by
  classical
  let := Fintype.ofFinite X
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  have hs : (L.prod M).supp ⊆ s :=
    (L.supp_prod M).trans (Set.union_subset hL hM)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · 
    have hc (i : I) : ∃ c : K, ∀ p, f i p = c := by
      obtain ⟨c,g,_,e⟩ := (hf i).1.factor ∅ hs
      exact ⟨c, by simpa using e⟩
    obtain ⟨c,hc⟩ := Classical.axiomOfChoice hc
    refine ⟨_, pure_const _ (∑ i, c i), ?_⟩
    intro y
    simp [Fintype.sum_prod_type, fun i => (hf i).2, hc, Tensor.shared, Finset.mul_sum]
    rw [Finset.sum_comm]
  · have : Nonempty (↥s) := hne.to_subtype
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice fun i => (hf i).1.factor_nonempty s hne hs
    let k (a : s) (p : (X × (s → I)) × Y) := g (p.1.2 a) a (p.1.1,p.2)
    refine ⟨fun p => ∏ a, k a p, pure_prod (fun a _ => At.pure (s := a.val) ?_), ?_⟩
    · intro p q e
      dsimp only [k]
      rw [e.1.2 a rfl]
      exact (hg _).1 _ _ _ ⟨e.1.1,e.2⟩
    · intro y
      simp only [Fintype.sum_prod_type, tmul_apply, fun i => (hf i).2,
        mul_assoc, ← Finset.mul_sum, sum_shared_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hg i).2, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
section
section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ}

lemma trivAV_apply (x : K) : trivAV K x = if x = 0 then 0 else 1 := rfl

lemma trivAV_eq_one {x : K} (hx : x ≠ 0) : trivAV K x = 1 := ite_eq_right hx

lemma trivAV_le_one (x : K) : trivAV K x ≤ 1 := by
  simp only [trivAV_apply]; split <;> simp

lemma trivAV_ultra (K : Type) [Field K] : IsNonarchimedean (trivAV K) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  exact (trivAV_le_one _).trans ((trivAV_eq_one hx).symm.le.trans (le_max_left ..))

namespace FlexPrice

variable (P : FlexPrice S v)

section

variable [Finite X] [Finite Y]

@[simp]
lemma val_zero (L : Layout S X) : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl

@[simp]
lemma real_zero (L : Layout S X) : P.real L 0 = 0 := by simp [real]

lemma val_eq_real (L : Layout S X) {T : X → K} (hT : T ≠ 0) :
    P.val L T = ↑(P.real L T) := by
  unfold real
  have h : P.val L T ≠ ⊥ := P.val_eq_bot.not.mpr hT
  cases e : P.val L T
  · exact (h e).elim
  · rfl

lemma val_le_real (L : Layout S X) (T) : P.val L T ≤ ↑(P.real L T) := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  rw [P.val_eq_real L h]

lemma val_le_of_pull_mul {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) (hi : ∀ y, v (g y) ≤ 1)
    (h : ∀ y, U y = T (f y) * g y) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  refine P.mono_kernel ((hg.pull (L.local_snd M)).mul
    (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))) ?_ ?_
  · intro ⟨x,y⟩
    by_cases hxy : x = f y <;> simp [hxy, hi]
  · intro y
    simp [h]

lemma val_le_of_pull {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X}
    (hf : M.Local L f)
    (h : ∀ y, U y = T (f y)) : P.val M U ≤ P.val L T :=
  P.val_le_of_pull_mul hf (M.pure_const 1) (by simp) (by simpa)

lemma val_pull_le {L : Layout S X} {M : Layout S Y} (T : X → K)
    {f : Y → X} (hf : M.Local L f) :
    P.val M (T ∘ f) ≤ P.val L T :=
  P.val_le_of_pull hf fun _ => rfl

lemma val_equiv {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} (e : X ≃ Y)
    (he : L.Local M e) (h : ∀ x, T x = U (e x)) :
    P.val L T = P.val M U :=
  le_antisymm (P.val_le_of_pull he h)
    (P.val_le_of_pull he.symm fun y => by rw [h, e.apply_symm_apply])

lemma val_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.val (L.comap e) (T ∘ e) = P.val L T :=
  P.val_equiv e (L.local_comap e) (fun _ => rfl)

lemma real_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.real (L.comap e) (T ∘ e) = P.real L T := by rw [real, val_comap]; rfl

lemma val_le_of_res (P : FlexPrice S (trivAV K)) {L : Layout S X} {M : Layout S Y}
    {T : X → K} {U : Y → K} (h : L.Res T M U) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at h
  obtain ⟨_,hf,h⟩ := h
  exact P.mono_kernel hf (fun _ => trivAV_le_one _) h

end

lemma val_le_of_push [Fintype X] [Finite Y] [DecidableEq Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} {f : X → Y}
    (hf : L.Local M f) (h : ∀ y, U y = ∑ x, if f x = y then T x else 0) :
    P.val M U ≤ P.val L T :=
  P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    (by intro; split <;> simp) (by simp [h])

lemma val_contract_le [Finite X] [Fintype Y]
    (L : Layout S X) (M : Layout S Y) (T : X × Y → K) :
    P.val L (fun x => ∑ y, T (x,y)) ≤ P.val (L.prod M) T := by
  let := Fintype.ofFinite X
  refine P.val_le_of_push (L.local_fst M) (fun x => ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm
    (s := Finset.univ (α := X))]
  simp

lemma val_le_of_pull_contract [Finite X] [Finite Y] [Fintype Z]
    {L : Layout S X} {M : Layout S Y} (N : Layout S Z) {T : X → K} {U : Y → K}
    (f : Y × Z → X) (g : Y × Z → K)
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) (hi : ∀ i, v (g i) ≤ 1)
    (h : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    P.val M U ≤ P.val L T := by
  rw [funext h]
  exact (P.val_contract_le M N (fun i => T (f i) * g i)).trans
    (P.val_le_of_pull_mul hf hg hi fun _ => rfl)

section
variable [Finite X]

lemma val_one (L : Layout S X) [Nonempty X] :
    P.val L (fun _ => 1) = 0 := by
  let T : X → K := fun _ => 1
  change P.val L T = 0
  have hT : T ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary X))
  have h : P.val (L.prod L) (tmul T T) = P.val L T :=
    le_antisymm
      (P.val_le_of_pull (L.local_fst L) fun _ => mul_one _)
      (P.val_le_of_pull (L.local_id.prod L.local_id) fun _ => (mul_one _).symm)
  rw [P.val_tmul, P.val_eq_real L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  rw [P.val_eq_real L hT, add_eq_left.mp h]
  rfl

lemma val_const (L : Layout S X) (c : K) [Nonempty X] :
    P.val L (fun _ => c) = logBot (v c) := by
  rw [show (fun _ : X => c) = c • fun _ => (1:K) from funext fun _ => (mul_one _).symm,
    P.val_smul, P.val_one, add_zero]

lemma entry_le_val (L : Layout S X) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ P.val L T := by
  have : Nonempty X := ⟨x⟩
  rw [← P.val_const L]
  exact P.val_pull_le T (L.local_const L x)

lemma val_pure_le_zero {L : Layout S X} {T : X → K}
    (hT : L.Pure T) (hi : ∀ x, v (T x) ≤ 1) :
    P.val L T ≤ 0 := by
  rw [← P.val_one (.subsingle S Unit)]
  exact P.val_le_of_pull_mul (L.local_const _ ()) hT hi (by simp)

lemma val_pure {L : Layout S X} {T : X → K} (hT : L.Pure T)
    (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val L T = logBot (v (T x)) := by
  refine le_antisymm ?_ (P.entry_le_val ..)
  have : Nonempty X := ⟨x⟩
  by_cases hz : T x = 0
  · have he : T = 0 := funext fun y =>
      v.eq_zero.mp (le_antisymm (by simpa [hz] using hx y) (v.nonneg _))
    exact (P.val_eq_bot.mpr he).le.trans bot_le
  rw [← P.val_const L]
  refine P.val_le_of_pull_mul L.local_id ((L.pure_const (T x)⁻¹).mul hT) ?_ ?_
  · intro y
    rw [map_mul, map_inv₀]
    exact (inv_mul_le_iff₀ (v.pos hz)).mpr (by simpa using hx y)
  · intro y
    exact (mul_inv_cancel_left₀ hz _).symm

lemma val_delta [DecidableEq X] (L : Layout S X) (x : X) :
    P.val L (fun y => if y = x then 1 else 0) = 0 := by
  refine (P.val_pure (Layout.pure_eq L.local_id (L.local_const L x)) x ?_).trans ?_
  · intro y; by_cases h : y = x <;> simp [h]
  · simp [logBot]

lemma val_atom (a : S) (T : X → K) (x : X)
    (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val (Layout.atom a X) T = logBot (v (T x)) :=
  P.val_pure (Layout.at_atom a T).pure x hx

lemma val_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) {T}
    (hT : T ≠ 0) :
    0 ≤ P.val L T := by
  obtain ⟨x,hx⟩ : ∃ x, T x ≠ 0 := Function.ne_iff.mp hT
  apply le_trans _ (P.entry_le_val L T x)
  simp [trivAV_eq_one hx, logBot]

lemma real_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) (T) :
    0 ≤ P.real L T := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  exact WithBot.coe_le_coe.mp (show ((0 : ℝ) : WithBot ℝ) ≤ _ from
    (P.val_nonneg L h).trans (P.val_le_real L T))

end

lemma val_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) (T) :
    P.val (Layout.pi L) (tpi T) = ∑ i, P.val (L i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [Fintype.sum_empty]
    rw [show tpi T = fun _ => 1 from funext (fun x => Fintype.prod_empty _)]
    exact P.val_one _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← val_tpi (fun j : {j // j ≠ i} => L j) (fun j => T j),
    ← P.val_tmul]
  refine P.val_equiv (Equiv.piSplitAt i A)
    (fun _ _ _ h => ⟨h i, fun j => h j⟩)
    (fun x => Fintype.prod_eq_mul_prod_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

lemma val_tpow [Finite X] (L : Layout S X) (T) (n : ℕ) :
    P.val (L.pow n) (tpow T n) = n • P.val L T := by
  simp [Layout.pow, tpow, val_tpi]

end FlexPrice

lemma tmul_ne_zero {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    tmul T U ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hU
  exact Function.ne_iff.mpr ⟨(x,y), mul_ne_zero hx hy⟩

lemma tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → K}
    (h : ∀ i, T i ≠ 0) : tpi T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.mp (h i)
  exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)⟩

lemma tpow_ne_zero {T : X → K} (hT : T ≠ 0) (n : ℕ) : tpow T n ≠ 0 :=
  tpi_ne_zero (fun _ => hT)

namespace FlexPrice

variable (P : FlexPrice S v)

lemma real_tmul [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T U} (hT : T ≠ 0) (hU : U ≠ 0) :
    P.real (L.prod M) (tmul T U) = P.real L T + P.real M U := by
  have h := P.val_tmul L M T U
  rwa [P.val_eq_real _ (tmul_ne_zero hT hU), P.val_eq_real _ hT, P.val_eq_real _ hU,
    ← WithBot.coe_add, WithBot.coe_eq_coe] at h

lemma real_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) {T : ∀ i, A i → K} (hT : ∀ i, T i ≠ 0) :
    P.real (Layout.pi L) (tpi T) = ∑ i, P.real (L i) (T i) := by
  apply WithBot.coe_eq_coe.mp
  rw [← P.val_eq_real _ (tpi_ne_zero hT), P.val_tpi, WithBot.coe_sum]
  exact Finset.sum_congr rfl (fun i _ => P.val_eq_real _ (hT i))

end FlexPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Cost.MarkedTools
section
namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Finset
open Real (exp)

lemma markedTensor_pigeonhole {x : ℝ} {N : ℕ}
    (hx : 1 ≤ x) (hN : exp (1000*x) ≤ N)
    (f : ℕ → ℝ) (hf : f N - f 1 ≤ 100*x) :
    ∃ i : Fin N, 1 ≤ i.val ∧
      ∀ k : ℝ, 0 ≤ k → k ≤ 2 * exp (100*x) →
      k * f (i.val+1) ≤ k * f i.val + 1 := by
  have hnx : (1 : ℝ) < N := lt_of_lt_of_le
    ((lt_add_of_pos_left _ (by linarith : 0 < 1000*x)).trans_le (Real.add_one_le_exp _))
    hN
  have hn : 1 < N := by exact_mod_cast hnx
  have hxp : 1 ≤ exp (100*x) := Real.one_le_exp (by linarith)
  have h : (∑ i ∈ Ico 1 N, 2 * exp (100*x) * (f (i+1) - f i)) ≤
      ∑ _i ∈ Ico 1 N, (1 : ℝ) := by
    rw [← mul_sum, sum_Ico_sub _ hn.le, sum_const, Nat.card_Ico, nsmul_eq_mul,
      mul_one, Nat.cast_sub hn.le, Nat.cast_one]
    calc
      _ ≤ 2 * exp (100*x) * (100*x) := by gcongr
      _ = (200*x + 1) * exp (100*x) - exp (100*x) := by ring
      _ ≤ exp (900*x) * exp (100*x) - 1 := by
        gcongr
        exact le_trans (by linarith) (Real.add_one_le_exp _)
      _ ≤ _ := by
        rw [← Real.exp_add, show 900*x + 100*x = 1000*x by ring]
        gcongr
  obtain ⟨i,hi,hstep⟩ := exists_le_of_sum_le (nonempty_Ico.mpr hn) h
  obtain ⟨hip,hin⟩ := mem_Ico.mp hi
  refine ⟨⟨i,hin⟩,hip,fun k hk hku => ?_⟩
  rw [← sub_le_iff_le_add', ← mul_sub]
  rcases le_total 0 (f (i+1) - f i) with hpos|hneg
  · exact (mul_le_mul_of_nonneg_right hku hpos).trans hstep
  · exact (mul_nonpos_of_nonneg_of_nonpos hk hneg).trans zero_le_one

variable {K X : Type} [Field K]

lemma markedTensor_abv {v : AbsoluteValue K ℝ} (m : ℕ) {U C : X → K} {e c : ℝ}
    (he : 0 ≤ e) (hU : ∀ x, v (U x) ≤ exp e)
    (hC : ∀ x, v (C x) ≤ exp c) (z : Fin m × (Fin m → X)) :
    v (markedTensor m U C z) ≤ exp (c + m * e) := by
  rcases z with ⟨k,x⟩
  rw [markedTensor_eq_mul_prod_erase, map_mul, map_prod, Real.exp_add]
  refine mul_le_mul (hC _) ?_ (prod_nonneg fun _ _ => v.nonneg _) (Real.exp_pos _).le
  calc
    _ ≤ ∏ _j ∈ univ.erase k, exp e :=
      prod_le_prod₀ (fun _ _ => v.nonneg _) (fun _ _ => hU _)
    _ = exp ((univ.erase k).card * e) := by rw [prod_const, Real.exp_nat_mul]
    _ ≤ _ := by
      gcongr
      exact (card_erase_le ..).trans_eq (by simp)

lemma markedTensor_price_le [Finite X]
    (H : ColdPrice K) (m : ℕ) (L : Layout Plane X) (M : Plane)
    (T U C : X → K) (f : Bool × X → X)
    (hf : ((Layout.atom M Bool).prod L).Local L f)
    (hU : ∀ x, U x = T (f (false,x)))
    (hC : ∀ x, C x = T (f (true,x))) :
    H.val (wave L M m) (markedTensor m U C) ≤ ↑((m : ℝ) * H.real L T) := by
  calc
    _ ≤ H.val (L.pow m) (tpow T m) := by
      refine H.val_le_of_pull (f := fun (k,x) j => f (decide (j = k), x j)) ?_ ?_
      · rintro a ⟨k,x⟩ ⟨k',x'⟩ ⟨hk,hx⟩ j
        exact hf a ⟨fun e => congrArg (fun i => decide (j = i)) (hk e), hx j⟩
      · rintro ⟨k,x⟩
        exact prod_congr rfl (fun j _ => by
          by_cases hj : j = k <;> simp [hj, hU, hC])
    _ = m • H.val L T := H.val_tpow L T m
    _ ≤ _ := by
      rw [← nsmul_eq_mul, WithBot.coe_nsmul]
      exact nsmul_le_nsmul_right (H.val_le_real L T) m

end OAI.NumberTheory.ABC.Cost
end

-- OpenAI math · OAI.NumberTheory.ABC.ScaleLogs
section
namespace OAI.NumberTheory.ABC.Scale

open Real (exp log)

private lemma ceil_exp_le {x : ℝ} (hx : 0 ≤ x) :
    (⌈exp x⌉₊ : ℝ) ≤ 2 * exp x :=
  Nat.ceil_le_two_mul (le_trans (by norm_num) (Real.one_le_exp hx))

private lemma log_ceil_exp_le {x : ℝ} (hx : 0 ≤ x) :
    log ⌈exp x⌉₊ ≤ 1 + x := by
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (Real.exp_pos x))),
    Real.exp_add]
  refine (ceil_exp_le hx).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos x).le)
  exact le_trans (by norm_num) (Real.add_one_le_exp 1)

section

variable (σ : Scale)

lemma one_le_S : 1 ≤ σ.S := σ.S_gt_one.le
lemma one_le_B : 1 ≤ σ.B := one_le_pow₀ σ.one_le_S
lemma one_le_nB : 1 ≤ σ.n * σ.B :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast σ.hn) σ.one_le_B

set_option maxRecDepth 4000 in
lemma mstar_le : σ.mstar ≤ 2 * exp (100 * σ.n * σ.B) :=
  ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)

set_option maxRecDepth 4000 in
lemma le_log_mstar : 100 * σ.n * σ.B ≤ log σ.mstar :=
  (Real.le_log_iff_exp_le (Nat.cast_pos.mpr σ.mstar_pos)).mpr (Nat.le_ceil _)

set_option maxRecDepth 4000 in
lemma log_mstar_le : log σ.mstar ≤ 101 * σ.n * σ.B := by
  refine (log_ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)).trans ?_
  linarith only [σ.one_le_nB]

set_option maxRecDepth 4000 in
lemma log_N_le : log σ.N ≤ 1001 * σ.n * σ.B := by
  refine (log_ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)).trans ?_
  linarith only [σ.one_le_nB]

end

end OAI.NumberTheory.ABC.Scale
end

-- OpenAI math · OAI.NumberTheory.ABC.Cost.FinalNumbers
section
namespace OAI.NumberTheory.ABC.Cost.Final

open OAI.NumberTheory.Transcendence.Tensor Real

variable (σ : Scale)





set_option maxRecDepth 4000 in
private lemma one : 1 ≤ ((σ.n : ℝ) * σ.S ^ 120) :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast σ.hn) (one_le_pow₀ σ.one_le_S)

set_option maxRecDepth 4000 in
private lemma span : (dist σ.scene.A σ.scene.T) + 2 ≤ σ.S ^ 21 := by
  rw [Scene.dist_AT]
  calc
    _ ≤ 5 * σ.scene.g := by linarith only [σ.scene.gone]
    _ ≤ _ := σ.mul_power_le (by norm_num) (by decide)

set_option maxRecDepth 4000 in
lemma width : (Flat.width σ.scene.sites) + 1 ≤ σ.S ^ 21 := by
  have : σ.scene.t ^ 2 ≤ 1 := by
    nlinarith only [σ.scene.th.1, σ.scene.th.2]
  linear_combination σ.scene.width_upper + this + span σ

set_option maxRecDepth 4000 in
private lemma fee : markingCost σ ≤ 2 * ((σ.n : ℝ) * σ.S ^ 120) := by
  have := σ.one_le_S
  rw [markingCost, Scale.zeta, one_div, div_inv_eq_mul, two_mul]
  refine add_le_add (one σ) ?_
  calc
    _ ≤ σ.S ^ 21 * 300 * σ.S := by gcongr; exact width σ
    _ = 300 * σ.S ^ 22 := by ring
    _ ≤ σ.S ^ 120 := σ.mul_power_le (by norm_num) (by decide)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast σ.hn)

set_option maxRecDepth 4000 in
private lemma bit : (Flat.width σ.scene.sites) * log 2 ≤ ((σ.n : ℝ) * σ.S ^ 120) := by
  have := σ.one_le_S
  calc
    _ ≤ σ.S ^ 21 * 1 := mul_le_mul
      (by linarith only [width σ])
      (by linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)])
      (log_nonneg (by norm_num)) (by positivity)
    _ ≤ σ.S ^ 120 := by rw [mul_one]; gcongr; decide
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast σ.hn)

set_option maxRecDepth 4000 in
private lemma premium : (dist σ.scene.A σ.scene.T) * (σ.n * σ.S ^ 5) ≤ ((σ.n : ℝ) * σ.S ^ 120) := by
  have := σ.one_le_S
  calc
    _ ≤ σ.S ^ 21 * (σ.n * σ.S ^ 5) := by gcongr; linarith only [span σ]
    _ = σ.n * σ.S ^ 26 := by ring
    _ ≤ ((σ.n : ℝ) * σ.S ^ 120) := by gcongr; decide

set_option maxRecDepth 4000 in
private lemma rate : σ.scene.t ^ 2 * σ.B = σ.S ^ 120 := by
  have := σ.S_pos
  change (1 / σ.S ^ 40) ^ 2 * σ.S ^ 200 = _
  field_simp

set_option maxRecDepth 4000 in
private lemma gain :
    (dist σ.scene.A σ.scene.T) * log σ.mstar + 10 * (((σ.n : ℝ) * σ.S ^ 120)) ≤ Flat.width {σ.scene.A, σ.scene.M, σ.scene.T} * log σ.mstar := by
  have : 0 ≤ log σ.mstar := log_natCast_nonneg _
  linear_combination
    log σ.mstar * σ.scene.width_lower +
    (σ.scene.t ^ 2 / 10) * σ.le_log_mstar -
    10 * (σ.n : ℝ) * rate σ

set_option maxRecDepth 4000 in
private lemma full : (Flat.width σ.scene.sites) * log σ.mstar ≤ (dist σ.scene.A σ.scene.T) * log σ.mstar + σ.n * σ.S ^ 180 := by
  have : 0 ≤ log σ.mstar := log_natCast_nonneg _
  have small : 101 * σ.S ^ 120 ≤ σ.S ^ 180 := σ.mul_power_le (by norm_num) (by decide)
  linear_combination
    log σ.mstar * σ.scene.width_upper +
    σ.scene.t ^ 2 * σ.log_mstar_le +
    101 * (σ.n : ℝ) * rate σ + (σ.n : ℝ) * small

set_option maxRecDepth 4000 in
theorem mismatch {u P v b : ℝ} (hu : u ≤ P) (hv : v ≤ σ.n * σ.S ^ 5 + b) :
    markingCost σ +
        max
          (u + (dist σ.scene.A σ.scene.T) * log σ.mstar + (dist σ.scene.A σ.scene.T) * v)
          (P + (dist σ.scene.A σ.scene.T) * b - σ.n * σ.S ^ 180 + (Flat.width σ.scene.sites) * (log σ.mstar + log 2)) +
        2 * (Flat.width σ.scene.sites) * log 2 + 1 <
      P - 3 * σ.n * σ.S ^ 120 +
        Flat.width {σ.scene.A, σ.scene.M, σ.scene.T} * log σ.mstar + (dist σ.scene.A σ.scene.T) * b := by
  have upper :
      max
        (u + (dist σ.scene.A σ.scene.T) * log σ.mstar + (dist σ.scene.A σ.scene.T) * v)
        (P + (dist σ.scene.A σ.scene.T) * b - σ.n * σ.S ^ 180 + (Flat.width σ.scene.sites) * (log σ.mstar + log 2)) ≤
      P + (dist σ.scene.A σ.scene.T) * b + (dist σ.scene.A σ.scene.T) * log σ.mstar + ((σ.n : ℝ) * σ.S ^ 120) :=
    max_le
      (by linear_combination hu + (dist σ.scene.A σ.scene.T) * hv + premium σ)
      (by linear_combination full σ + bit σ)
  have gap : 0 < ((σ.n : ℝ) * σ.S ^ 120) := zero_lt_one.trans_le (one σ)
  linear_combination fee σ + upper + 2 * bit σ + one σ + gap + gain σ

end OAI.NumberTheory.ABC.Cost.Final

namespace OAI.NumberTheory.ABC.Cost

set_option maxRecDepth 4000 in
lemma small_step {σ : Scale} (f : ℕ → ℝ)
    (bd : f σ.N - f 1 ≤ 3 * σ.n * σ.S ^ 120) :
    ∃ i : Fin σ.N, 1 ≤ i.val ∧ f (i.val + 1) ≤ f i.val + 1 / (2 * σ.mstar) := by
  have hs := σ.one_le_S
  have hm : (0 : ℝ) < σ.mstar := Nat.cast_pos.mpr σ.mstar_pos
  obtain ⟨i, hi, step⟩ := markedTensor_pigeonhole (N := σ.N) σ.one_le_nB
    (by rw [← mul_assoc]; exact Nat.le_ceil _) (fun j => 2 * f j) (by
      calc
        _ ≤ 6 * σ.n * σ.S ^ 120 := by linear_combination 2 * bd
        _ ≤ 100 * (σ.n * σ.B) := by rw [← mul_assoc]; unfold Scale.B; gcongr <;> norm_num)
  specialize step σ.mstar hm.le (by rw [← mul_assoc]; exact σ.mstar_le)
  refine ⟨i, hi, ?_⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linear_combination step

end OAI.NumberTheory.ABC.Cost
end
