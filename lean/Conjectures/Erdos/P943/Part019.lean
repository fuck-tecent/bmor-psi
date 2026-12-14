import Conjectures.Erdos.P943.Part018

-- Arithmetic work from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Adapted to 4.36.0, using parts of the port at goldbach-proofs 4c30c74f242f249bc362662202547678ec81e5d3.
-- Short intervals application by Peilin Liu with OpenAI Codex.
-- Apache License, Version 2.0. Full sources and credits appear in P943.

-- From the 4.36.0 mathematical port, Part031Geometry.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.Transcendence.Shared.GaussianAbsolute
section

/-!
# Absolute first moment of the standard Gaussian

Port of `OAI/LinearAlgebra/SpectralBooks/GaussianAbsolute.lean` (November
release of OpenAI; Apache License 2.0; see LICENSE). Changed for this
library including module mode and namespace.
-/

section

namespace OAI.NumberTheory.Transcendence

open MeasureTheory ProbabilityTheory Real Set

section

/-  The Gaussian normalization used for the mean width gives a segment of length two
when its endpoints are the two unit vectors on the real line. -/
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

-- OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
section

/-!
# Width geometry for the polygon argument

We use cap steps (adapt the Euclidean tensor references, in particular
Spectral Books). At such a step we add one point `c` to a finite set,
optionally throw away some points, and achieve a width increment
exactly that for a single triangle over a pair `a,b`.

Here: to add a new point of maximal norm we can always do this,
in a controlled number of steps. Argue by a supporting line through
the new point; move along that line from first contact with the
existing hull to the new point, tracking which off-line neighbor works.
-/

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

/-! ### Cap construction -/

/-  Coordinates adapted to an outside point and a supporting tangent.
The tangent axis runs from first contact towards the outside point
as parameter goes from left to right. -/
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

/-  A single cap, exact for the width increment. -/
structure Step (s t : Finset Plane) (a b c : Plane) : Prop where
  left : a ∈ s
  right : b ∈ s
  fresh : c ∉ s
  ne : t.Nonempty
  sub : t ⊆ insert c s
  exact_gain : width t - width s = perim3 a b c - dist a b

/-  Chain with a length budget. -/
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

/-  Add an exposed point in at most one step per old point. -/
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
end

-- From the 4.36.0 mathematical port, Part045Movement.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
section

/-!
# Elementary price operations

Basic reasoning with prices that does not need the direct sum law.
In particular, variable reindexing and n-ary tensor products.
-/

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

/-  A general contraction principle. Pull back along a local map `f`,
multiply pointwise by an integral pure tensor `g`, sum out `Z`. -/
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

/-  Equality in the entry bound for simple tensors, at any maximizing entry. -/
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

/-  Price at total collapse. -/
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

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
section

/-!
# Soft maximum API

Elementary arithmetic and finite-sum rules, for use with tensor prices.
`soft w c` is the log-sum-exp at width `w`, on the extended half-line
`WithBot ℝ`. For strictly positive width, the transform
`expBot (scaleBot w⁻¹ x)` takes soft maximum to plain sum
(`expBot_soft`).

We use natural logarithms. At width zero the soft maximum agrees with
the ordinary maximum. Most bounds include this endpoint. The width should be nonnegative; some identities are
stated generally where they do hold without this assumption.

Highlights:
* `soft_const`, `soft_le_add_log_card`, `le_soft`: basic bounds.
* `soft_fiberwise`: associativity.
* `sum_soft`, `nsmul_soft`: sums/cartesian products, like
  `Fintype.prod_sum` for ordinary products and sums.
* `continuous_soft`: continuity in the entries at fixed width.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Function

/-! ## Exponential -/

@[simp] lemma expBot_bot : expBot ⊥ = 0 := rfl

@[simp] lemma expBot_coe (x : ℝ) : expBot x = Real.exp x := rfl

@[simp] lemma expBot_zero : expBot 0 = 1 := Real.exp_zero

lemma expBot_add (x y : WithBot ℝ) : expBot (x + y) = expBot x * expBot y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, Real.exp_add]

lemma expBot_sum {ι : Type*} (s : Finset ι) (f : ι → WithBot ℝ) :
    expBot (∑ i ∈ s, f i) = ∏ i ∈ s, expBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [expBot_add]

lemma expBot_strictMono : StrictMono expBot := by
  intro x y
  induction x <;> induction y <;> simp [Real.exp_pos]

lemma expBot_injective : Injective expBot := expBot_strictMono.injective

variable {x y : WithBot ℝ}

@[simp] lemma expBot_le_expBot : expBot x ≤ expBot y ↔ x ≤ y := expBot_strictMono.le_iff_le

@[simp] lemma expBot_lt_expBot : expBot x < expBot y ↔ x < y := expBot_strictMono.lt_iff_lt

@[simp] lemma expBot_eq_expBot : expBot x = expBot y ↔ x = y := expBot_injective.eq_iff

@[simp] lemma expBot_nonneg (x) : 0 ≤ expBot x := expBot_le_expBot.mpr (show ⊥ ≤ x from bot_le)

@[simp] lemma expBot_pos : 0 < expBot x ↔ x ≠ ⊥ := by
  rw [← expBot_bot, expBot_lt_expBot, bot_lt_iff_ne_bot]

@[simp] lemma expBot_eq_zero : expBot x = 0 ↔ x = ⊥ := by rw [← expBot_bot, expBot_eq_expBot]

/-! ## Logarithm -/

variable {a b : ℝ}

@[simp] lemma logBot_zero : logBot 0 = ⊥ := by simp [logBot]

lemma logBot_of_ne_zero (ha : a ≠ 0) : logBot a = Real.log a := ite_eq_right ha

@[simp] lemma logBot_eq_bot : logBot a = ⊥ ↔ a = 0 := by simp [logBot]

@[simp] lemma logBot_one : logBot 1 = 0 := by simp [logBot]

@[simp] lemma logBot_exp (a : ℝ) : logBot (Real.exp a) = a := by simp [logBot]

@[simp] lemma logBot_expBot (x) : logBot (expBot x) = x := by induction x <;> simp

lemma expBot_logBot (ha : 0 ≤ a) : expBot (logBot a) = a := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  rw [logBot_of_ne_zero h.ne', expBot_coe, Real.exp_log h]

lemma logBot_le_logBot (ha : 0 ≤ a) (hb : 0 ≤ b) : logBot a ≤ logBot b ↔ a ≤ b := by
  rw [← expBot_le_expBot, expBot_logBot ha, expBot_logBot hb]

lemma logBot_mono (ha : 0 ≤ a) (hab : a ≤ b) : logBot a ≤ logBot b :=
  (logBot_le_logBot ha (ha.trans hab)).mpr hab

lemma logBot_mul (a b : ℝ) : logBot (a * b) = logBot a + logBot b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  simp [logBot, ha, hb, Real.log_mul ha hb]

lemma logBot_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    logBot (∏ i ∈ s, f i) = ∑ i ∈ s, logBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [logBot_mul]

/-! ## Scaling -/

@[simp] lemma scaleBot_bot (a) : scaleBot a ⊥ = ⊥ := rfl

/-  Not simp, to avoid introducing multiplication on `WithBot ℝ` via `WithBot.coe_mul`. -/
lemma scaleBot_coe (a b : ℝ) : scaleBot a b = ↑(a * b) := rfl

@[simp] lemma scaleBot_eq_bot : scaleBot a x = ⊥ ↔ x = ⊥ := by
  induction x <;> simp [scaleBot_coe, -WithBot.coe_mul]

@[simp] lemma scaleBot_one (x) : scaleBot 1 x = x := by induction x <;> simp [scaleBot_coe]

@[simp] lemma scaleBot_zero (a) : scaleBot a 0 = 0 := by simpa using scaleBot_coe a 0

lemma scaleBot_add (a x y) : scaleBot a (x + y) = scaleBot a x + scaleBot a y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, scaleBot_coe, -WithBot.coe_mul, mul_add]

lemma scaleBot_scaleBot (a b x) : scaleBot a (scaleBot b x) = scaleBot (a * b) x := by
  induction x <;> simp [scaleBot_coe, -WithBot.coe_mul, mul_assoc]

lemma scaleBot_sum {ι : Type*} (s : Finset ι) (a) (f : ι → WithBot ℝ) :
    scaleBot a (∑ i ∈ s, f i) = ∑ i ∈ s, scaleBot a (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [scaleBot_add]

lemma scaleBot_injective (ha : a ≠ 0) : Injective (scaleBot a) :=
  WithBot.map_injective (mul_right_injective₀ ha)

lemma scaleBot_mono (ha : 0 ≤ a) : Monotone (scaleBot a) := by
  intro x y
  induction x <;> induction y <;> simp [scaleBot_coe, -WithBot.coe_mul]
  exact fun h => mul_le_mul_of_nonneg_left h ha

lemma scaleBot_strictMono (ha : 0 < a) : StrictMono (scaleBot a) :=
  (scaleBot_mono ha.le).strictMono_of_injective (scaleBot_injective ha.ne')

lemma scaleBot_le_scaleBot (ha : 0 < a) : scaleBot a x ≤ scaleBot a y ↔ x ≤ y :=
  (scaleBot_strictMono ha).le_iff_le

/-! ## Basic soft maximum identities -/

variable {I J : Type*} [Fintype I] [Fintype J] {w : ℝ}

lemma soft_zero (c : I → WithBot ℝ) : soft 0 c = Finset.univ.sup c := ite_eq_left rfl

/-  Exponential transform of a soft maximum at nonzero width. -/
lemma expBot_soft (hw : w ≠ 0) (c : I → WithBot ℝ) :
    expBot (scaleBot w⁻¹ (soft w c)) = ∑ i, expBot (scaleBot w⁻¹ (c i)) := by
  rw [soft, ite_eq_right hw, scaleBot_scaleBot, inv_mul_cancel₀ hw, scaleBot_one, expBot_logBot]
  exact Finset.sum_nonneg (fun _ _ => expBot_nonneg _)

@[simp] lemma soft_eq_bot {c : I → WithBot ℝ} : soft w c = ⊥ ↔ ∀ i, c i = ⊥ := by
  by_cases h : w = 0
  · simp [h, soft_zero, Finset.sup_eq_bot_iff]
  rw [soft, ite_eq_right h, scaleBot_eq_bot, logBot_eq_bot,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => expBot_nonneg _)]
  simp

@[simp] lemma soft_bot (w : ℝ) : soft w (fun _ : I => ⊥) = ⊥ := by simp

@[simp] lemma soft_empty [IsEmpty I] (w : ℝ) (c : I → WithBot ℝ) : soft w c = ⊥ := by simp

lemma soft_equiv (w : ℝ) (e : I ≃ J) (c : J → WithBot ℝ) :
    soft w (fun i => c (e i)) = soft w c := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    simpa [Function.comp_def] using (Finset.sup_map Finset.univ e.toEmbedding c).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, expBot_soft h]
  exact e.sum_comp (fun i => expBot (scaleBot w⁻¹ (c i)))

lemma soft_add_const (w : ℝ) (c : I → WithBot ℝ) (x : WithBot ℝ) :
    soft w (fun i => c i + x) = soft w c + x := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    exact (Finset.apply_sup_eq_sup_comp (· + x)
      (show Monotone (· + x) from fun _ _ h => add_le_add_left h x).map_sup (by simp)).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, scaleBot_add, expBot_add, expBot_soft h]
  simp_rw [scaleBot_add, expBot_add, Finset.sum_mul]

/-  Cost of soft maximum on identical entries. -/
lemma soft_const [Nonempty I] (w : ℝ) (x : WithBot ℝ) :
    soft w (fun _ : I => x) = x + ↑(w * Real.log (Fintype.card I)) := by
  by_cases h : w = 0
  · rw [h, soft_zero, Finset.sup_const Finset.univ_nonempty, zero_mul, WithBot.coe_zero, add_zero]
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, Finset.sum_const, Finset.card_univ, scaleBot_add, expBot_add,
      scaleBot_coe, inv_mul_cancel_left₀ h, expBot_coe, Real.exp_log (by positivity),
      nsmul_eq_mul, mul_comm]

lemma soft_mono (hw : 0 ≤ w) {c d : I → WithBot ℝ} (h : ∀ i, c i ≤ d i) :
    soft w c ≤ soft w d := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero, soft_zero]
    exact Finset.sup_mono_fun (fun i _ => h i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne',
      expBot_soft hp.ne']
  exact Finset.sum_le_sum (fun i _ =>
    expBot_le_expBot.mpr (scaleBot_mono (inv_nonneg.mpr hw) (h i)))

lemma le_soft (hw : 0 ≤ w) (c : I → WithBot ℝ) (i : I) : c i ≤ soft w c := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero]
    exact Finset.le_sup (Finset.mem_univ i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne']
  exact Finset.single_le_sum (f := fun j => expBot (scaleBot w⁻¹ (c j)))
    (fun j _ => expBot_nonneg _) (Finset.mem_univ i)

lemma soft_le_add_log_card (hw : 0 ≤ w) {c : I → WithBot ℝ} (h : ∀ i, c i ≤ x) :
    soft w c ≤ x + ↑(w * Real.log (Fintype.card I)) := by
  cases isEmpty_or_nonempty I
  · simp
  rw [← soft_const]
  exact soft_mono hw h

/-! ## Iterated soft maximum -/

variable {K : I → Type*} [∀ i, Fintype (K i)]

lemma soft_sigma (w : ℝ) (c : (Σ i, K i) → WithBot ℝ) :
    soft w c = soft w (fun i => soft w (fun j => c ⟨i, j⟩)) := by
  by_cases h : w = 0
  · simp only [h, soft_zero]
    simpa using Finset.sup_sigma Finset.univ (fun _ => Finset.univ) c
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h]
  exact Fintype.sum_sigma _

/-  Grouping law. -/
lemma soft_fiberwise [DecidableEq J] (w : ℝ) (f : I → J) (c : I → WithBot ℝ) :
    soft w c = soft w (fun j => soft w (fun i : {i // f i = j} => c i)) := by
  rw [← soft_equiv w (Equiv.sigmaFiberEquiv f) c, soft_sigma]
  rfl

/-  Like `Fintype.prod_sum`. -/
lemma sum_soft [DecidableEq I] (w : ℝ) (c : ∀ i : I, K i → WithBot ℝ) :
    ∑ i, soft w (c i) = soft w (fun f : ∀ i, K i => ∑ i, c i (f i)) := by
  by_cases h : w = 0
  · -- Independent maxima can be taken simultaneously.
    simp only [h, soft_zero]
    apply le_antisymm
    · by_cases hn : ∀ i, Nonempty (K i)
      · choose f _ hf using fun i => Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (c i)
        simp_rw [hf]
        exact Finset.le_sup (f := fun f : ∀ i, K i => ∑ i, c i (f i)) (Finset.mem_univ f)
      · obtain ⟨i, hi⟩ := not_forall.mp hn
        have := not_nonempty_iff.mp hi
        exact le_trans (le_of_eq (WithBot.sum_eq_bot_iff.mpr ⟨i, Finset.mem_univ _, by simp⟩))
          bot_le
    · exact Finset.sup_le fun f _ =>
        Finset.sum_le_sum fun i _ => Finset.le_sup (Finset.mem_univ (f i))
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h, scaleBot_sum, expBot_sum, expBot_soft h]
  exact Fintype.prod_sum _

lemma nsmul_soft (n : ℕ) (w : ℝ) (c : I → WithBot ℝ) :
    n • soft w c = soft w (fun f : Fin n → I => ∑ i, c (f i)) := by
  simpa using sum_soft w (fun _ : Fin n => c)

/-! ## Continuity -/

private noncomputable def expIso : WithBot ℝ ≃o NNReal where
  toFun x := ⟨expBot x, expBot_nonneg x⟩
  invFun a := logBot a
  left_inv x := logBot_expBot x
  right_inv a := NNReal.eq (expBot_logBot a.2)
  map_rel_iff' := expBot_le_expBot

lemma continuous_expBot : Continuous expBot :=
  NNReal.continuous_coe.comp expIso.continuous

lemma continuous_logBot : Continuous logBot := by
  have habs : Continuous (fun x : ℝ => (⟨|x|, abs_nonneg _⟩ : NNReal)) :=
    continuous_id.abs.subtype_mk _
  refine (expIso.symm.continuous.comp habs).congr (fun x => ?_)
  change logBot |x| = logBot x
  simp [logBot]

lemma continuous_scaleBot (ha : 0 < a) : Continuous (scaleBot a) := by
  let e : WithBot ℝ ≃o WithBot ℝ :=
    { toFun := scaleBot a
      invFun := scaleBot a⁻¹
      left_inv := by
        intro x
        rw [scaleBot_scaleBot, inv_mul_cancel₀ ha.ne', scaleBot_one]
      right_inv := by
        intro x
        rw [scaleBot_scaleBot, mul_inv_cancel₀ ha.ne', scaleBot_one]
      map_rel_iff' := scaleBot_le_scaleBot ha }
  exact e.continuous

scoped instance : ContinuousAdd (WithBot ℝ) where
  continuous_add := by
    have h : Continuous (fun p : WithBot ℝ × WithBot ℝ => logBot (expBot p.1 * expBot p.2)) := by
      exact continuous_logBot.comp ((continuous_expBot.comp continuous_fst).mul (continuous_expBot.comp continuous_snd))
    simpa [← expBot_add] using h

/-  Continuity of the soft maximum in all entries, at fixed nonnegative width. -/
lemma continuous_soft (hw : 0 ≤ w) : Continuous (soft (I := I) w) := by
  rcases hw.eq_or_lt with hz | hp
  · subst w
    unfold soft
    simp only [↓reduceIte]
    exact Continuous.finset_sup_apply fun i _ => continuous_apply i
  unfold soft
  simp only [ite_eq_right hp.ne']
  exact (continuous_scaleBot hp).comp (continuous_logBot.comp (continuous_finsetSum _ fun i _ =>
    continuous_expBot.comp ((continuous_scaleBot (inv_pos.mpr hp)).comp (continuous_apply i))))

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
section

/-!
# Sum rules and labels

`val_sum_le_soft` is the sum bound (r:fold). The more convenient form
`exists_term` extracts a summand losing at most width × log-count.
Also `val_shared` and `val_wire`, the prices of diagonal labels,
equalities that work for thermal as well as cold prices.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S K X Y I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Finite Y] [Fintype I] (P : Price W v)
    {L : Layout S X} {s : Finset S}

/-  Tag each summand with an explicit basis vector, distinguishable
at every site in s. -/
lemma direct_tags [DecidableEq Y] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {M : Layout S Y} (hM : M.supp ⊆ s)
    {f : I → Y} (hf : ∀ a ∈ s, ∀ i j, M.rel a (f i) (f j) → i = j)
    (T : I → X → K) :
    P.val (L.prod M) (∑ i, tmul (T i) (fun y => if y = f i then 1 else 0)) =
      soft (W s) (fun i => P.val L (T i)) := by
  rw [P.direct hs ((L.supp_prod M).trans (Set.union_subset hL hM))]
  · simp [P.val_tmul, P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rw [← hx.1, ← hy.1]
    exact h.2

/-  Folding: the sum bound in soft-max form. -/
lemma val_sum_le_soft (hs : s.Nonempty) (hL : L.supp ⊆ s) (T : I → X → K) :
    P.val L (∑ i, T i) ≤ soft (W s) (fun i => P.val L (T i)) := by
  let M := Layout.shared (Subtype.val : s → S) I
  let f (i : I) : s → I := fun _ => i
  have hM : M.supp ⊆ s :=
    (Layout.supp_pi _).trans (Set.iUnion_subset fun a =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr a.property))
  rw [← P.direct_tags hs hL hM (f := f) (fun a ha i j h => h ⟨a,ha⟩ rfl) T]
  refine (P.val_contract_le L M _).trans_eq' ?_
  congr 1
  funext x
  simp only [Finset.sum_apply, tmul_apply]
  rw [Finset.sum_comm]
  simp

/-  Price of distinguishable basis vectors summed together. -/
lemma val_label_soft [DecidableEq X] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {f : I → X} (hf : ∀ a ∈ s, ∀ i j, L.rel a (f i) (f j) → i = j) :
    P.val L (∑ i, fun x => if x = f i then 1 else 0) =
      soft (W s) (fun _ : I => 0) := by
  rw [P.direct hs hL]
  · simp [P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rwa [← hx, ← hy]

lemma val_shared_soft [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Fintype X] :
    P.val (Layout.shared f X) (shared I X K) =
      soft (W (Finset.univ.image f)) (fun _ : X => 0) := by
  let g (x : X) : I → X := fun _ => x
  have hd : shared I X K = ∑ x, fun y => if y = g x then 1 else 0 := by
    funext y
    rw [Finset.sum_apply]
    let i : I := Classical.arbitrary I
    rw [Finset.sum_eq_single (y i)]
    · unfold shared
      have : (∀ i j, y i = y j) ↔ y = g (y i) :=
        ⟨fun h => funext (fun _ => h ..),
         fun h i j => (congrFun h i).trans (congrFun h j).symm⟩
      simp only [this]
    · exact fun x _ hx => ite_eq_right (fun h => hx (congrFun h i).symm)
    · simp
  rw [hd]
  apply P.val_label_soft (Finset.univ_nonempty.image f)
  · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact fun _ _ h => h i rfl

lemma val_wire_soft [DecidableEq S] (a b : S) (X : Type) [Fintype X] :
    P.val (Layout.wire a b X) (wire X K) =
      soft (W {a,b}) (fun _ : X => 0) := by
  have hd : wire X K = ∑ x, fun y => if y = (x,x) then 1 else 0 := by
    funext ⟨y,z⟩
    simp [wire, ite_and, eq_comm]
  rw [hd]
  apply P.val_label_soft (by simp)
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_atom _ _).trans (by simp)))
  · intro c hc x y h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    exact hc.elim h.1 h.2

/-  Price of a shared label. -/
lemma val_shared [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.shared f X) (shared I X K) =
      ↑(W (Finset.univ.image f) * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_shared_soft, soft_const, zero_add, Nat.card_eq_fintype_card]

lemma val_wire [DecidableEq S] (a b : S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X K) =
      ↑(W {a,b} * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_wire_soft, soft_const, zero_add, Nat.card_eq_fintype_card]

lemma val_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, P.val L (T i) ≤ b) :
    P.val L (∑ i, T i) ≤ b + ↑(W s * Real.log (Fintype.card I)) :=
  (P.val_sum_le_soft hs hL T).trans (soft_le_add_log_card (P.width_nonneg _ hs) h)

lemma exists_term [Nonempty I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : I → X → K) :
    ∃ i, P.val L (∑ j, T j) ≤ P.val L (T i) + ↑(W s * Real.log (Fintype.card I)) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => P.val L (T j)) Finset.univ_nonempty
  exact ⟨i,P.val_sum_le hs hL (fun j => hi j (Finset.mem_univ _))⟩

lemma exists_term_real (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : I → X → K} (hT : ∑ i, T i ≠ 0) :
    ∃ i, T i ≠ 0 ∧ P.real L (∑ j, T j) ≤ P.real L (T i) + W s * Real.log (Fintype.card I) := by
  have : Nonempty I := not_isEmpty_iff.mp fun _ => hT (by simp)
  obtain ⟨i, hi⟩ := P.exists_term hs hL T
  rw [P.val_eq_real _ hT] at hi
  have hn : T i ≠ 0 := fun h => by simp [h] at hi
  exact ⟨i, hn, by rwa [P.val_eq_real _ hn, ← WithBot.coe_add, WithBot.coe_le_coe] at hi⟩

lemma val_add_le (hs : s.Nonempty) (hL : L.supp ⊆ s) (T U : X → K) :
    P.val L (T + U) ≤ max (P.val L T) (P.val L U) + ↑(W s * Real.log 2) := by
  simpa [Fin.sum_univ_succ] using
    P.val_sum_le hs hL (T := ![T,U]) (b := max (P.val L T) (P.val L U))
      (by intro i; fin_cases i <;> simp)

/-  Entry upper bound extends to price with overhead width × log-dimension. -/
lemma val_le_of_entry_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {b : WithBot ℝ} (h : ∀ x, logBot (v (T x)) ≤ b) :
    P.val L T ≤ b + ↑(W s * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  let E (x : X) := T x • fun y => if y = x then (1 : K) else 0
  have hsum : T = ∑ x, E x := funext fun y => by simp [E]
  rw [hsum, Nat.card_eq_fintype_card]
  refine P.val_sum_le hs hL (fun x => ?_)
  simpa [E, P.val_smul, P.val_delta] using h x

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

end
end
end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement
section

section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

/-  Present a finite, nonempty layout splitting off the leg at `i`. -/
lemma exists_split {S X : Type} [Finite X] [Nonempty X] (L : Layout S X) (i : S) :
    ∃ (A Y : Type) (_ : Finite A) (_ : Finite Y) (_ : Nonempty A)
      (R : Layout S Y) (e : X ≃ A × Y), Nat.card (L.Leg i) = Nat.card A ∧ i ∉ R.supp ∧
      L = ((atom i A).prod R).comap e := by
  classical
  let R := pi fun j : {j // j ≠ i} => atom j.val (L.Leg j)
  let e := L.legEquiv.trans (Equiv.piSplitAt i _)
  refine ⟨_, _, inferInstance, ?_, inferInstance, R, e, rfl, ?_, ?_⟩
  · exact Finite.of_surjective (Prod.snd ∘ e) (Prod.snd_surjective.comp e.surjective)
  · rintro ⟨x,y,h⟩
    exact h fun j hij => (j.property hij.symm).elim
  · apply (local_equiv_iff _).mp
    exact Local.prod (L.at_coord i).local_atom (local_pi fun j => (L.at_coord j).local_atom)

lemma sum_log_card_leg {S X : Type} [Finite X] (L : Layout S X) :
    ∑ i ∈ L.finite_supp.toFinset, Real.log (Nat.card (L.Leg i)) = Real.log (Nat.card X) := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    have : L.finite_supp.toFinset = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      let ⟨x, _⟩ := L.finite_supp.mem_toFinset.mp hi; isEmptyElim x
    simp [this]
  | inr h =>
    let e := L.legEquivOn L.finite_supp.toFinset (by simp)
    rw [← Finset.sum_attach, Finset.attach_eq_univ, Nat.card_congr e,
      Nat.card_pi, Nat.cast_prod, Real.log_prod]
    · rfl
    intro i _
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

/-  Collapse all legs. -/
lemma map_const {S I X : Type} (L : Layout S X) (a : I) :
    L.map (fun _ => a) = atom a X := by
  apply Layout.ext; intro b x y
  exact ⟨fun h e => L.separate fun s => h s e.symm,
    fun h _ e => by rw [h e.symm]; exact L.refl ..⟩

end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor
open Layout (atom)

variable {S I K X Y : Type} [Field K] [Finite X] [Finite Y]
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v)

private lemma via_wire (L : Layout S Y) (T : X × Y → K) (a b : S) :
    p.val ((atom b X).prod L) T ≤
      p.val ((atom a X).prod L) T + p.val (Layout.wire a b X) (wire X K) := by
  classical
  cases nonempty_fintype X
  rw [← p.val_tmul]
  exact p.val_le_of_pull_contract (atom a X)
    (fun q => ((q.2,q.1.2),(q.2,q.1.1))) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.2,h.1.2⟩,h.2,h.1.1⟩) (Layout.pure_const ..) (by simp)
    (fun _ => by simp [wire])

lemma real_on_comap (L : Layout S X) (e : Y ≃ X) (T : Y → K) :
    p.real (L.comap e) T = p.real L (T ∘ e.symm) := by
  simpa [Function.comp_def] using p.real_comap L (T ∘ e.symm) e

private lemma log_card_nonneg (X : Type) : 0 ≤ Real.log (Nat.card X) := by
  by_cases h : Nat.card X = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

section general

variable [DecidableEq S]

lemma move_leg_left (L : Layout S Y) (T : X × Y → K) (a b : S) :
    |p.real ((atom a X).prod L) T - p.real ((atom b X).prod L) T| ≤
      W {a,b} * Real.log (Nat.card X) := by
  by_cases hT : T = 0
  · rw [hT, p.real_zero, p.real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
  have : Nonempty X := ⟨(Function.ne_iff.mp hT).choose.1⟩
  have h (c d : S) :
      p.real ((atom d X).prod L) T - p.real ((atom c X).prod L) T ≤
      W {c,d} * Real.log (Nat.card X) := by
    rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hT,
      ← p.val_eq_real _ hT, ← p.val_wire]
    exact p.via_wire L T c d
  exact abs_sub_le_iff.mpr ⟨by rw [Finset.pair_comm]; exact h .., h ..⟩

lemma move_leg (L : Layout S X) (T : X × Y → K) (a b : S) :
    |p.real (L.prod (atom a Y)) T - p.real (L.prod (atom b Y)) T| ≤
      W {a,b} * Real.log (Nat.card Y) := by
  have h c : L.prod (atom c Y) = ((atom c Y).prod L).comap (Equiv.prodComm ..) := by
    apply Layout.ext; intros; exact and_comm
  rw [h, p.real_on_comap, h, p.real_on_comap]
  exact p.move_leg_left ..

lemma move_one (L : Layout I X) (T : X → K) (f g : I → S) (i : I)
    (h : ∀ j ≠ i, f j = g j) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      W {f i,g i} * Real.log (Nat.card (L.Leg i)) := by
  cases isEmpty_or_nonempty X with
  | inl hX =>
    rw [show T = 0 from funext fun x => isEmptyElim x, p.real_zero, p.real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
  | inr hX =>
    obtain ⟨A,Y,_,_,_,R,e,hA,hR,hL⟩ := L.exists_split i
    rw [hA, hL]
    have hfg : R.map f = R.map g :=
      R.map_congr fun j hj => h j (ne_of_mem_of_not_mem hj hR)
    simp only [Layout.map_comap, Layout.map_prod, Layout.map_atom, p.real_on_comap, hfg]
    exact p.move_leg_left ..

lemma move_on (L : Layout I X) (T : X → K) (f g : I → S) (s : Finset I)
    (h : ∀ i ∈ L.supp, i ∉ s → f i = g i) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ s, W {f i,g i} * Real.log (Nat.card (L.Leg i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [L.map_congr (fun i hi => h i hi (by simp)), sub_self, abs_zero, Finset.sum_empty]
  | @insert i s hi ih =>
    let k := Function.update f i (g i)
    have ki : k i = g i := Function.update_self ..
    have ko : ∀ j ≠ i, f j = k j := fun _ h => (Function.update_of_ne h ..).symm
    have h' : ∀ j ∈ L.supp, j ∉ s → k j = g j := by
      intro j hj hn
      obtain rfl|hne := eq_or_ne j i
      · exact ki
      rw [← ko _ hne]
      exact h _ hj (by simpa [hne])
    rw [Finset.sum_insert hi]
    refine (abs_sub_le _ (p.real (L.map k) T) _).trans (add_le_add ?_ ?_)
    · rw [← ki]; exact p.move_one L T f k i ko
    · exact (ih k h').trans_eq (Finset.sum_congr rfl fun j hj =>
        by rw [← ko _ (ne_of_mem_of_not_mem hj hi)])

/-  Movement cost over all legs. -/
lemma move (L : Layout I X) (T : X → K) (f g : I → S) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ L.finite_supp.toFinset, W {f i,g i} * Real.log (Nat.card (L.Leg i)) :=
  p.move_on L T f g _ fun _ hi hn =>
    (hn (L.finite_supp.mem_toFinset.mpr hi)).elim

/-  Uniform movement cost. -/
lemma move_le (L : Layout I X) (T : X → K) (f g : I → S)
    {d : ℝ} (hd : ∀ i ∈ L.supp, W {f i,g i} ≤ d) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤ d * Real.log (Nat.card X) := by
  rw [← L.sum_log_card_leg, Finset.mul_sum]
  exact (p.move ..).trans <| Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hd i (by simpa using hi)) (log_card_nonneg _)

end general

/-  Continuity as placement varies. -/
lemma continuous_real_map (p : PlanePrice v) (L : Layout I X) (T : X → K) :
    Continuous fun f => p.real (L.map f) T := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro g
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun f => p.move L T f g) ?_
  simp only [Flat.Cap.width_pair]
  have h : Continuous fun f : I → Plane =>
      ∑ i ∈ L.finite_supp.toFinset, dist (f i) (g i) * Real.log (Nat.card (L.Leg i)) := by
    fun_prop
  simpa using h.tendsto g

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

end
end
end

-- From the 4.36.0 mathematical port, Part087Descent.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula
section

/-!
# Arithmetic price interface

## Main definitions

* `ColdPrice.ProductFormula` is the product formula property for one cold price
  over the algebraic closure. The main existence theorem of this
  chapter produces such a price.
* `Price.LocalProductFormula` is an intermediate existence statement for finite
  number fields inside `ℂ` containing `i`.

## Comparison to the TeX

See r:input. As in the TeX the cold price is chosen once for all tensors.
Here the product formula property is stated in a *strengthened* form: the thermal
samples too are over the algebraic closure, and the estimate directly
references samples rather than a supremum. Samples can depend on every
parameter of the estimate, in particular the test tensor; but then
satisfy a uniform condition (upper bound by the cold price on every
locally integral tensor).

Two presentational differences:

* Explicit field embeddings into the algebraic closure, rather than
  working with literal subfields;
* Only **integral** test tensors, truncated to **finite** sums.

This suffices. Indeed, the form with genuinely infinite sums and arbitrary
tensors reduces to it by monotone convergence and clearing denominators.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField

variable {K : Type} [Field K] [NumberField K]

namespace Price

/-  Euclidean magnitude at an infinite place. -/
def archEu {X : Type} (v : InfinitePlace K) (T : X → K) : ℝ :=
  Real.sqrt (∑ᶠ x, v (T x) ^ 2)

/-  The archimedean contribution to the product formula inequality (before
multiplication by the thermal parameter). -/
def arch {X : Type} (T : X → K) : ℝ :=
  ∑ v, (Place.inf v).weight * Real.log (archEu v T)

end Price

variable {A : Type} [Field A]

namespace ColdPrice

/-  A thermal sample above a fixed place of K.
`av` is the valuation *with* the parameter included. -/
structure Sample (H : ColdPrice A) (i : K →+* A) (t : ℝ) (v : FinPlace K) where
  av : AbsoluteValue A ℝ
  price : PlanePrice av
  av_map (x : K) : av (i x) = v.abv x ^ t
  upper {X : Type} [Finite X] (L : Layout Plane X) {T : X → A} (h : ∀ x, av (T x) ≤ 1) :
    price.val L T ≤ H.val L T

/-  Product formula for one number field. -/
def ProductFormulaAt (H : ColdPrice A) (i : K →+* A) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) {t : ℝ}, 0 < t →
    ∃ P : ∀ v : s, Sample H i t v,
      0 ≤ (∑ v : s, v.val.place.weight * ((P v).price.real L (i ∘ T) - H.real L (i ∘ T))) +
        t * Price.arch T

/-  Product formula for every number field. -/
def ProductFormula (H : ColdPrice A) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (i : F →+* A), ProductFormulaAt H i

end ColdPrice

def Price.LocalProductFormula : Prop :=
  ∀ (F : Subfield ℂ) [NumberField F], Complex.I ∈ F →
    ∃ H : ColdPrice F, H.ProductFormulaAt (RingHom.id F)

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end
end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
section

/-!
# Euclidean magnitude at infinity

Basic API, in particular multiplicativity under tensor products.
Compare the corresponding complex Euclidean lemmas in OpenAI's
`OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Operator`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence Tensor
open NumberField

variable {K X Y I : Type} [Field K]

section

variable (v : InfinitePlace K)

lemma archEu_nonneg (T : X → K) : 0 ≤ archEu v T := Real.sqrt_nonneg _

@[simp] lemma archEu_zero : archEu v (0 : X → K) = 0 := by simp [archEu]

@[simp] lemma archEu_neg (T : X → K) : archEu v (-T) = archEu v T := by
  simp [archEu, InfinitePlace.coe_apply]

lemma archEu_unit [Unique X] : archEu v (1 : X → K) = 1 := by
  simp [archEu, finsum_eq_sum_of_fintype]

lemma archEu_mk [Fintype X] (σ : K →+* ℂ) (T : X → K) :
    archEu (.mk σ) T = ‖WithLp.toLp 2 (σ ∘ T)‖ := by
  rw [archEu, finsum_eq_sum_of_fintype, EuclideanSpace.norm_eq]
  rfl

lemma archEu_pos [Finite X] {T : X → K} (h : T ≠ 0) : 0 < archEu v T := by
  let := Fintype.ofFinite X
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  rw [archEu, finsum_eq_sum_of_fintype, Real.sqrt_pos]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨x, Finset.mem_univ _, pow_pos (InfinitePlace.pos_iff.mpr hx) _⟩

lemma archEu_sum_le [Finite X] (s : Finset I) (T : I → X → K) :
    archEu v (∑ i ∈ s, T i) ≤ ∑ i ∈ s, archEu v (T i) := by
  let := Fintype.ofFinite X
  have eq : v.embedding ∘ (∑ i ∈ s, T i) = ∑ i ∈ s, (v.embedding ∘ T i) := by
    ext; simp [Finset.sum_apply]
  rw [← v.mk_embedding]
  simp_rw [archEu_mk, eq, WithLp.toLp_sum]
  exact norm_sum_le _ _

lemma archEu_smul [Finite X] (c : K) (T : X → K) :
    archEu v (c • T) = v c * archEu v T := by
  let := Fintype.ofFinite X
  simp only [archEu, finsum_eq_sum_of_fintype, Pi.smul_apply, smul_eq_mul, map_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq]
  exact v.val.nonneg _

lemma archEu_tmul [Finite X] [Finite Y] (T : X → K) (U : Y → K) :
    archEu v (tmul T U) = archEu v T * archEu v U := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [archEu, finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    tmul, map_mul, mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, Real.sqrt_mul (by positivity)]

lemma archEu_tpi [Fintype I] {A : I → Type} [∀ i, Finite (A i)] (T : ∀ i, A i → K) :
    archEu v (tpi T) = ∏ i, archEu v (T i) := by
  classical
  let := fun i => Fintype.ofFinite (A i)
  simp only [archEu, finsum_eq_sum_of_fintype, tpi, map_prod]
  rw [← Real.sqrt_prod _ (fun _ _ => by positivity), Fintype.prod_sum]
  simp only [Finset.prod_pow]

lemma archEu_tpow [Finite X] (T : X → K) (n : ℕ) :
    archEu v (tpow T n) = archEu v T ^ n := by simp [tpow, archEu_tpi]

end

variable [NumberField K]

lemma arch_unit [Unique X] : arch (1 : X → K) = 0 := by simp [arch, archEu_unit]

lemma arch_tmul [Finite X] [Finite Y] {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    arch (tmul T U) = arch T + arch U := by
  unfold arch
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [archEu_tmul, Real.log_mul (archEu_pos v hT).ne' (archEu_pos v hU).ne', mul_add]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

end
end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Limit
section

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {A : Type} [Field A] {I : Type*} {F : I → Type} [∀ i, Field (F i)]

/-  The ring laws hold eventually for each pair of elements. -/
structure Model (l : Filter I) (φ : ∀ i, A → F i) : Prop where
  zero : ∀ᶠ i in l, φ i 0 = 0
  one : ∀ᶠ i in l, φ i 1 = 1
  add (x y : A) : ∀ᶠ i in l, φ i (x + y) = φ i x + φ i y
  mul (x y : A) : ∀ᶠ i in l, φ i (x * y) = φ i x * φ i y

variable {l : Filter I} {φ : ∀ i, A → F i}
variable {S X Y : Type} {W : Finset S → ℝ}

namespace Model

variable (m : Model l φ)
include m

lemma sum {J : Type*} (s : Finset J) (f : J → A) :
    ∀ᶠ i in l, φ i (∑ j ∈ s, f j) = ∑ j ∈ s, φ i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.zero
  | insert a s ha ih =>
    filter_upwards [ih, m.add (f a) (∑ j ∈ s, f j)] with i hi h
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h, hi]

lemma prod {J : Type*} (s : Finset J) (f : J → A) :
    ∀ᶠ i in l, φ i (∏ j ∈ s, f j) = ∏ j ∈ s, φ i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.one
  | insert a s ha ih =>
    filter_upwards [ih, m.mul (f a) (∏ j ∈ s, f j)] with i hi h
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h, hi]

lemma eq_zero (x : A) : ∀ᶠ i in l, φ i x = 0 ↔ x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using m.zero
  filter_upwards [m.mul x x⁻¹, m.one] with i h h1
  rw [mul_inv_cancel₀ hx, h1] at h
  exact iff_of_false (left_ne_zero_of_mul_eq_one h.symm) hx

lemma comp_zero : ∀ᶠ i in l, φ i ∘ (0 : X → A) = 0 :=
  m.zero.mono fun _ h => funext fun _ => h

lemma pure [Finite X] {L : Layout S X} {T : X → A} (h : L.Pure T) :
    ∀ᶠ i in l, L.Pure (φ i ∘ T) := by
  obtain ⟨s, c, f, hf, h⟩ := h
  have eqn (x : X) : ∀ᶠ i in l, φ i (T x) = φ i c * ∏ a ∈ s, φ i (f a x) := by
    filter_upwards [m.mul c (∏ a ∈ s, f a x), m.prod s (fun a => f a x)] with i h₁ h₂
    rw [h, h₁, h₂]
  filter_upwards [eventually_all.mpr eqn] with i hi
  exact ⟨s, φ i c, fun a x => φ i (f a x),
    fun a x y e => congrArg (φ i) (hf a x y e), hi⟩

lemma transfer [Fintype X] [Finite Y] {T : X → A} {U : Y → A} {f : X × Y → A}
    (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    ∀ᶠ i in l, ∀ y, φ i (U y) = ∑ x, φ i (T x) * φ i (f (x, y)) := by
  rw [eventually_all]
  intro y
  filter_upwards [m.sum Finset.univ (fun x => T x * f (x, y)),
    eventually_all.mpr fun x => m.mul (T x) (f (x, y))] with i h₁ h₂
  simp only [h, h₁, h₂]

end Model

/-  The limiting absolute value is correct eventually, on each element. -/
def Tracks (l : Filter I) (φ : ∀ i, A → F i)
    (w : ∀ i, AbsoluteValue (F i) ℝ) (v : AbsoluteValue A ℝ) : Prop :=
  ∀ x, ∀ᶠ i in l, w i (φ i x) = v x

variable {v : AbsoluteValue A ℝ} {w : ∀ i, AbsoluteValue (F i) ℝ}

lemma Tracks.all (h : Tracks l φ w v) [Finite X] (T : X → A) :
    ∀ᶠ i in l, ∀ x, w i (φ i (T x)) = v (T x) :=
  eventually_all.mpr fun x => h (T x)

namespace Model

lemma tracks_triv (m : Model l φ) :
    Tracks l φ (fun _ => trivAV _) (trivAV A) := by
  intro x
  filter_upwards [m.eq_zero x] with i h
  rw [trivAV_apply, trivAV_apply]
  classical
  exact if_congr h rfl rfl

lemma track_of_stable [l.NeBot] (m : Model l φ)
    (h : ∀ x, ∃ a, ∀ᶠ i in l, w i (φ i x) = a) :
    ∃ v, Tracks l φ w v := by
  choose f hf using h
  refine ⟨⟨⟨f, ?_⟩, ?_, ?_, ?_⟩, hf⟩
  · intro x y
    obtain ⟨i, hx, hy, hxy, e⟩ := ((hf x).and ((hf y).and ((hf (x*y)).and (m.mul x y)))).exists
    rw [← hxy, ← hx, ← hy, e, map_mul]
  · intro x
    obtain ⟨i, hi⟩ := (hf x).exists
    change 0 ≤ f x
    rw [← hi]
    exact (w i).nonneg _
  · intro x
    obtain ⟨i, hi, e⟩ := ((hf x).and (m.eq_zero x)).exists
    change f x = 0 ↔ _
    rw [← hi, (w i).eq_zero, e]
  · intro x y
    obtain ⟨i, hx, hy, hxy, e⟩ := ((hf x).and ((hf y).and ((hf (x+y)).and (m.add x y)))).exists
    change f (x + y) ≤ f x + f y
    rw [← hxy, ← hx, ← hy, e]
    exact (w i).add_le _ _

/-  Flex prices are closed under pointwise limits along a model. -/
def flexPrice [l.NeBot] (m : Model l φ) (tr : Tracks l φ w v)
    (P : ∀ i, FlexPrice S (w i))
    (p : ∀ {X : Type} [Finite X], Layout S X → (X → A) → WithBot ℝ)
    (hp : ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → A),
      Tendsto (fun i => (P i).val L (φ i ∘ T)) l (𝓝 (p L T))) :
    FlexPrice S v where
  val := p
  ultra x y := by
    obtain ⟨i, hx, hy, hxy, e⟩ := ((tr x).and ((tr y).and ((tr (x+y)).and (m.add x y)))).exists
    rw [← hxy, ← hx, ← hy, e]
    exact (P i).ultra _ _
  val_eq_bot := by
    intro X _ L T
    constructor
    · intro hb
      funext x
      have h : logBot (v (T x)) ≤ p L T := by
        refine ge_of_tendsto (hp L T) ?_
        filter_upwards [tr (T x)] with i hi
        rw [← hi]
        exact (P i).entry_le_val L (φ i ∘ T) x
      simpa [hb, logBot] using h
    · rintro rfl
      exact tendsto_nhds_unique_of_eventuallyEq (hp L 0) tendsto_const_nhds
        (m.comp_zero.mono fun i hi => (P i).val_eq_bot.mpr hi)
  val_tmul := by
    intro X Y _ _ L M T U
    refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).add (hp M U)) ?_
    filter_upwards [eventually_all.mpr fun z : X × Y => m.mul (T z.1) (U z.2)] with i hi
    have he : φ i ∘ tmul T U = tmul (φ i ∘ T) (φ i ∘ U) := funext hi
    rw [he, (P i).val_tmul]
  val_smul L c T := by
    refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).const_add _) ?_
    filter_upwards [tr c, eventually_all.mpr fun x => m.mul c (T x)] with i hi h
    have he : φ i ∘ (c • T) = φ i c • (φ i ∘ T) := funext h
    rw [he, (P i).val_smul, hi]
  mono_kernel := by
    intro X Y _ _ L M T U f hf hv h
    refine le_of_tendsto_of_tendsto (hp M U) (hp L T) ?_
    filter_upwards [m.pure hf, tr.all f, m.transfer h] with i hi htr h'
    exact (P i).mono_kernel hi (fun z => (htr z).le.trans (hv z)) h'

end Model

/-  Pointwise convergence of prices, via a family of coefficient maps. -/
def Converges (l : Filter I) (φ : ∀ i, A → F i)
    (P : ∀ i, FlexPrice S (w i)) (Q : FlexPrice S v) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → A),
    Tendsto (fun i => (P i).val L (φ i ∘ T)) l (𝓝 (Q.val L T))

lemma Converges.real {P : ∀ i, FlexPrice S (w i)} {Q : FlexPrice S v}
    (h : Converges l φ P Q) (m : Model l φ)
    [Finite X] (L : Layout S X) (T : X → A) :
    Tendsto (fun i => (P i).real L (φ i ∘ T)) l (𝓝 (Q.real L T)) := by
  rcases eq_or_ne T 0 with rfl | hn
  · refine tendsto_const_nhds.congr' ((m.comp_zero (X := X)).mono fun i hi => ?_)
    simp [hi]
  rw [WithBot.isEmbedding_coe.tendsto_nhds_iff, ← Q.val_eq_real _ hn]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  refine (h L T).congr' ((m.eq_zero (T x)).mono fun i hi => (P i).val_eq_real _ ?_)
  exact Function.ne_iff.mpr ⟨x, hi.not.mpr hx⟩

namespace Model

/-  Pointwise compactness (for nonempty site space). -/
theorem price_limit [Nonempty S] {u : Ultrafilter I} (m : Model u φ)
    (tr : Tracks u φ w v) (P : ∀ i, Price W (w i)) :
    ∃ Q : Price W v, Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice := by
  classical
  let p {X : Type} [Finite X] (L : Layout S X) (T : X → A) :=
    limUnder u fun i => (P i).val L (φ i ∘ T)
  have hp {X : Type} [Finite X] (L : Layout S X) (T : X → A) :
      Tendsto (fun i => (P i).val L (φ i ∘ T)) u (𝓝 (p L T)) := by
    apply tendsto_nhds_limUnder
    let s := insert (Classical.arbitrary S) L.finite_supp.toFinset
    have hs : s.Nonempty := Finset.insert_nonempty ..
    have hL : L.supp ⊆ s := by simp [s]
    obtain ⟨b, hb⟩ := (Set.finite_range (fun x => logBot (v (T x)))).bddAbove
    let B := b + ↑(W s * Real.log (Nat.card X))
    let g i := (P i).val L (φ i ∘ T)
    have he : ∀ᶠ i in u, g i ∈ Set.Icc ⊥ B := by
      filter_upwards [tr.all T] with i hi
      exact ⟨bot_le, (P i).val_le_of_entry_le hs hL (fun x =>
        hb ⟨x, congrArg logBot (hi x).symm⟩)⟩
    obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map g)
      (le_principal_iff.mpr he)
    exact ⟨a, ha⟩
  obtain ⟨i₀, _⟩ := (u : Filter I).eventually_true.exists
  refine ⟨{
    toFlexPrice := m.flexPrice tr (fun i => (P i).toFlexPrice) p hp
    width_nonneg := (P i₀).width_nonneg
    width_singleton := (P i₀).width_singleton
    direct := ?_
  }, hp⟩
  intro X J _ _ s L T hs hL hT
  have hc := continuous_soft (I := J) ((P i₀).width_nonneg _ hs)
  refine tendsto_nhds_unique_of_eventuallyEq (hp L (∑ j, T j))
    ((hc.tendsto _).comp (tendsto_pi_nhds.mpr fun j => hp L (T j))) ?_
  filter_upwards [m.zero, eventually_all.mpr fun x => m.sum Finset.univ (fun j => T j x)]
    with i hi hsum
  have he : φ i ∘ (∑ j, T j) = ∑ j, φ i ∘ T j := funext fun x => by simp [hsum]
  rw [he]
  exact (P i).direct hs hL (fun a ha j k x y h hx hy =>
    hT a ha j k x y h (fun e => hx (by simp [e, hi])) (fun e => hy (by simp [e, hi])))

theorem cold_limit {u : Ultrafilter I} (m : Model u φ) (P : ∀ i, ColdPrice (F i)) :
    ∃ Q : ColdPrice A, Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice := by
  obtain ⟨Q, hQ⟩ := m.price_limit m.tracks_triv fun i => (P i).toPrice
  refine ⟨⟨Q, ?_⟩, hQ⟩
  intro X _ L T a ha
  exact tendsto_nhds_unique_of_eventuallyEq (hQ _ T)
    (((continuous_scaleBot ha).tendsto _).comp (hQ L T))
    (.of_forall fun i => (P i).hom _ _ ha)

end Model
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

end
end
end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.FlexTopology
section

/-!
# Pointwise topology for flexible prices

Here the field and absolute value are fixed. The object `TensorPrice.Raw` is
used just as an index set of placed tensors.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Set Topology

variable {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}

/-  A flexible price viewed as a function on placed tensors. -/
def pointwise (P : FlexPrice S v) (T : Raw K S) : WithBot ℝ := P.val T.lay T.val

instance : TopologicalSpace (FlexPrice S v) :=
  .induced pointwise inferInstance

lemma isEmbedding_pointwise : IsEmbedding (pointwise (S := S) (v := v)) :=
  ⟨⟨rfl⟩, by
    rintro ⟨f, _⟩ ⟨g, _⟩ h
    suffices @f = @g by cases this; rfl
    funext X _ L T
    exact congrFun h (.of L T)⟩

instance : T2Space (FlexPrice S v) :=
  isEmbedding_pointwise.t2Space

lemma continuous_val [Finite X] (L : Layout S X) (T : X → K) :
    Continuous (fun P : FlexPrice S v => P.val L T) :=
  (continuous_apply (.of L T)).comp isEmbedding_pointwise.continuous

lemma continuous_of_val {Y : Type*} [TopologicalSpace Y] {p : Y → FlexPrice S v}
    (h : ∀ {X : Type} [Finite X] (L : Layout S X) T, Continuous fun y => (p y).val L T) :
    Continuous p :=
  isEmbedding_pointwise.continuous_iff.2 (continuous_pi fun _ => h _ _)

lemma continuous_real [Finite X] (L : Layout S X) (T : X → K) :
    Continuous (fun P : FlexPrice S v => P.real L T) := by
  by_cases h : T = 0
  · exact continuous_const.congr (f := fun _ => (⊥ : WithBot ℝ).unbotD 0)
      (fun P => congrArg (WithBot.unbotD 0) (P.val_eq_bot.2 h).symm)
  exact (WithBot.continuousOn_unbotD 0).comp_continuous
    (continuous_val L T) fun P => mt P.val_eq_bot.1 h

open Filter

lemma isClosedEmbedding_pointwise :
    IsClosedEmbedding (pointwise (S := S) (v := v)) where
  toIsEmbedding := isEmbedding_pointwise
  isClosed_range := by
    refine isClosed_iff_frequently.mpr fun y hy => ?_
    let l := comap (pointwise (v := v)) (𝓝 y)
    have : l.NeBot := comap_neBot_iff_frequently.2 hy
    have t : Tendsto pointwise l (𝓝 y) := tendsto_comap
    have m : Price.Model l (fun _ => @id K) := by constructor <;> simp
    exact ⟨m.flexPrice (w := fun _ => v) (fun _ => .of_forall fun _ => rfl) id
      (fun L T => y (.of L T))
      (fun L T => tendsto_pi_nhds.mp t (.of L T)), rfl⟩

/-  A closed set of flexible prices that is bounded above at each tensor is compact. -/
lemma isCompact_of_bddAbove {C : Set (FlexPrice S v)} (hc : IsClosed C)
    (h : ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → K),
      ∃ z, ∀ p ∈ C, p.val L T ≤ z) :
    IsCompact C := by
  choose hi bdd using fun T : Raw K S => h T.lay T.val
  exact (isClosedEmbedding_pointwise.isCompact_preimage
    (isCompact_univ_pi fun T => isCompact_Icc (a := ⊥) (b := hi T))).of_isClosed_subset hc
      (fun p hp T _ => ⟨bot_le, bdd T p hp⟩)

end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice

end
end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling
section

/-!
# Interface lemmas for the product formula
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice

open OAI.NumberTheory.Transcendence Tensor Arith

variable {K A X : Type} [Field K] [NumberField K] [Field A] [Finite X]

/-  For any place, regardless of test, there exist samples. -/
lemma ProductFormulaAt.sample_nonempty {H : ColdPrice A} {i : K →+* A}
    (h : H.ProductFormulaAt i) {t : ℝ} (ht : 0 < t) (v : FinPlace K) :
    Nonempty (H.Sample i t v) := by
  classical
  obtain ⟨P, _⟩ := h (Layout.atom 0 Unit) (T := fun _ => 1)
    (fun e => one_ne_zero (congrFun e ())) (fun _ => isIntegral_one) {v} ht
  exact ⟨P ⟨v, Finset.mem_singleton_self v⟩⟩

/-  Product formula indexed by any finite type of distinct places. -/
lemma ProductFormulaAt.query {H : ColdPrice A} {i : K →+* A}
    (h : H.ProductFormulaAt i) (L : Layout Plane X) {T : X → K}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {I : Type} [Fintype I]
    {v : I → FinPlace K} (hv : Function.Injective v) {t : ℝ} (ht : 0 < t) :
    ∃ P : ∀ j, Sample H i t (v j),
      0 ≤ (∑ j, (v j).place.weight * ((P j).price.real L (i ∘ T) - H.real L (i ∘ T))) +
        t * Price.arch T := by
  classical
  let s := Finset.univ.image v
  obtain ⟨P, hP⟩ := h L hn hi s ht
  let e : I ≃ s := .ofBijective (fun j => ⟨v j, by simp [s]⟩) ⟨
    fun _ _ h => hv (congrArg Subtype.val h),
    by
      rintro ⟨_, hx⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨j, rfl⟩⟩
  rw [← e.sum_comp] at hP
  exact ⟨fun j => P (e j), hP⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice

end
end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Descent
section

/-!
# Global price, conditionally on the AH input

This is the ultralimit step of r:input. Choose price data over
successively larger totally imaginary number fields. Instead of an
enumeration we index by a directed set of fields; Stage construction
adapted with modifications from `OAI.NumberTheory.Transcendence.Arith.Adelic.Defs`
(its private `Stage`).

At each sufficiently large stage, test a fixed tensor over a fixed
number field, and choose samples for places **above** that field by
the finite descent theorem. Their valuations on the algebraic
closure, pointwise, make sense eventually and even stabilize along
the ultrafilter (only finitely many possible values for each field
element). This lets us get samples in the limit valued on all of the
algebraic closure. We get the inequality by just passing to the
limit, all sums being finite.

`Price.LocalProductFormula.global` is the resulting existence theorem.
-/

noncomputable section

/-!
## Finite descent of the product formula property

If the product formula holds over a number field, then we can also test it on tensors
over any subfield at finite places *downstairs*: we get thermal samples
on the original field extending each base place and satisfying the
estimate with the weights for the subfield.

This is the descent step of r:input. Weight compatibility and
normalizations are from the Place library. The archimedean term is
exactly invariant (also for real places becoming complex). For finite
places we keep, on each fiber, the sample with largest price for the
test tensor.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Tensor Arith NumberField

variable {K F X : Type} [Field K] [NumberField K] [Field F] [NumberField F]

namespace Price

private def logArch (T : X → K) : Place K → ℝ
  | .inf v => Real.log (archEu v T)
  | .fin _ => 0

private lemma finite_arch (T : X → K) : Function.HasFiniteSupport (logArch T) :=
  (Set.finite_range Place.inf).subset (by
    rintro (_ | _) h
    · exact ⟨_, rfl⟩
    · exact (h rfl).elim)

private lemma arch_eq (T : X → K) :
    arch T = ∑ᶠ v, v.weight * logArch T v := by
  have hf : Function.HasFiniteSupport (fun v => v.weight * logArch T v) :=
    (finite_arch T).mul_right Place.weight
  rw [Place.finsum_split hf]
  simp [logArch, arch]

/-  The archimedean term in product formula is invariant under field extension. -/
lemma arch_map (i : K →+* F) (T : X → K) : arch (i ∘ T) = arch T := by
  rw [arch_eq, arch_eq, ← Place.weighted_comap i (finite_arch T)]
  exact finsum_congr fun w => by cases w <;> rfl

end Price

namespace ColdPrice

variable [Finite X] {A : Type} [Field A]

private lemma weight_above (i : K →+* F) (v : FinPlace K) :
    ∑ w : FinPlace.Above i v, w.val.place.weight = v.place.weight := by
  rw [← Place.sum_weight_above i v.place, ← (FinPlace.aboveEquiv i v).sum_comp]
  rfl

/-  Product formula test on a subfield, retaining samples above it. -/
theorem ProductFormulaAt.from_subfield {H : ColdPrice A} {j : F →+* A}
    (h : H.ProductFormulaAt j) (i : K →+* F) (L : Layout Plane X) {T : X → K}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (s : Finset (FinPlace K)) {t : ℝ} (ht : 0 < t) :
    ∃ P : s → (Σ w, Sample H j t w),
      (∀ v : s, ∀ x : K, (P v).2.av (j (i x)) = v.val.abv x ^ t) ∧
      0 ≤ (∑ v : s, v.val.place.weight *
        ((P v).2.price.real L (j ∘ i ∘ T) - H.real L (j ∘ i ∘ T))) + t * Price.arch T := by
  have hinj : Function.Injective
      (fun k : (Σ v : s, FinPlace.Above i v) => k.2.val) := by
    rintro ⟨v, w⟩ ⟨v', w'⟩ (e : w.val = w'.val)
    have ev : v = v' := Subtype.ext (by rw [← w.property, ← w'.property, e])
    subst v'
    cases Subtype.ext e
    rfl
  have hn' : i ∘ T ≠ 0 := by simpa [funext_iff] using hn
  have hi' : ∀ x, IsIntegral ℤ ((i ∘ T) x) := fun x =>
    (hi x).map_of_comp_eq (.id ℤ) i (Subsingleton.elim ..)
  obtain ⟨P, hP⟩ := h.query L hn' hi' hinj ht
  rw [Price.arch_map, Fintype.sum_sigma] at hP
  choose w hw using fun v : s => Finite.exists_max (fun w =>
    (P ⟨v, w⟩).price.real L (j ∘ i ∘ T))
  refine ⟨fun v => ⟨_, P ⟨v, w v⟩⟩, fun v x => ?_, ?_⟩
  · refine ((P ⟨v, w v⟩).av_map _).trans ?_
    change (w v).val.abv (i x) ^ t = _
    rw [← FinPlace.abv_comap, (w v).property]
  · refine hP.trans (add_le_add (Finset.sum_le_sum fun v _ => ?_) le_rfl)
    rw [← weight_above i v, Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (sub_le_sub (hw v z) le_rfl) z.val.place.weight_pos.le

end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis

/-! ## Global model -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence Tensor Arith Filter Topology IntermediateField

variable {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]

namespace Tower

variable {I : Type} {F : I → Type} [∀ i, Field (F i)]

/-  Every number field in A embeds eventually. -/
def Grows (u : Ultrafilter I) (φ : ∀ i, A → F i) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (j : K →+* A),
    ∀ᶠ i in u, ∃ e : K →+* F i, φ i ∘ j = e

variable {u : Ultrafilter I} {φ : ∀ i, A → F i}

lemma in_number_field (x y : A) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* A) (a b : K),
      x = j a ∧ y = j b := by
  let K := adjoin ℚ ({x, y} : Set A)
  have : FiniteDimensional ℚ K :=
    finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  exact ⟨K, inferInstance, .mk, K.val.toRingHom,
    ⟨x, subset_adjoin _ _ (by simp)⟩, ⟨y, subset_adjoin _ _ (by simp)⟩, rfl, rfl⟩

lemma Grows.model (g : Grows u φ) : Model u φ := by
  have aux (x y : A) : ∀ᶠ i in u,
      φ i 0 = 0 ∧ φ i 1 = 1 ∧
      φ i (x+y) = φ i x + φ i y ∧ φ i (x*y) = φ i x * φ i y := by
    obtain ⟨K, _, _, j, a, b, rfl, rfl⟩ := in_number_field x y
    filter_upwards [g j] with i ⟨e, h⟩
    have h' (z : K) : φ i (j z) = e z := congrFun h z
    rw [← map_zero j, ← map_one j, ← map_add j, ← map_mul j]
    simp only [h']
    simp
  exact ⟨(aux 0 0).mono fun _ => And.left,
    (aux 0 0).mono fun _ h => h.2.1,
    fun x y => (aux x y).mono fun _ h => h.2.2.1,
    fun x y => (aux x y).mono fun _ h => h.2.2.2⟩

variable {K : Type} [Field K] [NumberField K]

lemma finite_range (x : K) :
    (Set.range (fun v : Place K => v.abv x)).Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact (Set.finite_singleton 0).subset (by rintro _ ⟨v, rfl⟩; simp)
  have hs := eventually_cofinite.mp (Place.eventually_one hx)
  apply ((hs.image (fun v => v.abv x)).insert 1).subset
  rintro _ ⟨v, rfl⟩
  exact (eq_or_ne (v.abv x) 1).imp id (fun h => ⟨v, h, rfl⟩)

variable [∀ i, NumberField (F i)]

lemma Grows.stable (g : Grows u φ) (w : ∀ i, FinPlace (F i)) (x : A) :
    ∃ b, ∀ᶠ i in u, (w i).abv (φ i x) = b := by
  obtain ⟨E, _, _, j, a, _, rfl, _⟩ := in_number_field x 0
  let s := Set.range (fun v : Place E => v.abv a)
  have : Finite s := (finite_range a).to_subtype
  have h : ∀ᶠ i in u, ∃ b : s, (w i).abv (φ i (j a)) = b := by
    filter_upwards [g j] with i ⟨e, h⟩
    rw [show φ i (j a) = e a from congrFun h a, ← FinPlace.abv_comap]
    exact ⟨⟨_, Place.fin _, rfl⟩, rfl⟩
  obtain ⟨b, hb⟩ := frequently_exists.mp h.frequently
  exact ⟨b, Ultrafilter.frequently_iff_eventually.mp hb⟩

/-  Stagewise thermal sample, place included. -/
abbrev Local (p : ColdPrice K) (t : ℝ) :=
  Σ w, p.Sample (.id K) t w

lemma local_nonempty (p : ColdPrice K) (hp : p.ProductFormulaAt (.id K)) {t : ℝ} (ht : 0 < t) :
    Nonempty (Local p t) := by
  obtain ⟨w, h⟩ := Place.base_surjective (K := K) (some ⟨2, Nat.prime_two⟩)
  cases w with
  | inf => cases h
  | fin w => exact ⟨⟨w, (hp.sample_nonempty ht w).some⟩⟩

variable {p : ∀ i, ColdPrice (F i)} {H : ColdPrice A} {j : K →+* A} {t : ℝ}

lemma Grows.sample (g : Grows u φ)
    (hH : Converges u φ (fun i => (p i).toFlexPrice) H.toFlexPrice)
    (P : ∀ i, Local (p i) t) {v : FinPlace K}
    (hv : ∀ᶠ i in u, ∀ x : K, (P i).2.av (φ i (j x)) = v.abv x ^ t) :
    ∃ Q : H.Sample j t v,
      Converges u φ (fun i => (P i).2.price.toFlexPrice) Q.price.toFlexPrice := by
  obtain ⟨av, tr⟩ : ∃ av, Tracks u φ (fun i => (P i).2.av) av := by
    apply g.model.track_of_stable
    intro x
    obtain ⟨b, hb⟩ := g.stable (fun i => (P i).1) x
    refine ⟨b ^ t, hb.mono fun i hi => ?_⟩
    exact ((P i).2.av_map _).trans (congrArg (· ^ t) hi)
  obtain ⟨Q, hQ⟩ := g.model.price_limit tr fun i => (P i).2.price
  refine ⟨⟨av, Q, ?_, ?_⟩, hQ⟩
  · intro x
    obtain ⟨i, hi, h⟩ := (hv.and (tr (j x))).exists
    exact h.symm.trans (hi x)
  · intro X _ L T h
    refine le_of_tendsto_of_tendsto (hQ L T) (hH L T) ?_
    filter_upwards [tr.all T] with i hi
    exact (P i).2.upper L fun x => (hi x).le.trans (h x)

/-  Abstract tower limit, assuming the fields grow sufficiently. -/
lemma Grows.pf (g : Grows u φ)
    (h : ∀ i, ∃ q : ColdPrice (F i), q.ProductFormulaAt (.id _)) :
    ∃ q : ColdPrice A, q.ProductFormula := by
  choose p hp using h
  obtain ⟨H, hH⟩ := g.model.cold_limit p
  refine ⟨H, ?_⟩
  intro K _ _ j X _ L T hn hi s t ht
  -- Test at each sufficiently large stage.
  have stage : ∀ᶠ i in u, ∃ P : s → Local (p i) t,
      (∀ v : s, ∀ x, (P v).2.av ((φ i ∘ j) x) = v.val.abv x ^ t) ∧
      0 ≤ (∑ v : s, v.val.place.weight *
        ((P v).2.price.real L (φ i ∘ j ∘ T) - (p i).real L (φ i ∘ j ∘ T))) + t * arch T := by
    filter_upwards [g j] with i ⟨e, he⟩
    rw [← Function.comp_assoc, he]
    exact ColdPrice.ProductFormulaAt.from_subfield (hp i) e L hn hi s ht
  -- Choose samples `P i v` over the tower (dummy samples outside `B`).
  obtain ⟨B, hB, h⟩ := eventually_iff_exists_mem.mp stage
  have : ∀ i, Nonempty (Local (p i) t) := fun i => local_nonempty (p i) (hp i) ht
  choose! P hP using h
  -- For each v take a limit of samples.
  choose Q hQ using fun v : s =>
    g.sample hH (fun i => P i v) (v := v.val) (j := j)
      (mem_of_superset hB fun i hi => (hP i hi).1 v)
  -- Pass the estimate itself through the limit.
  exact ⟨Q, ge_of_tendsto ((tendsto_finsetSum _ fun v _ =>
    ((Converges.real (hQ v) g.model L _).sub (hH.real g.model L _)).const_mul _).add_const _)
    (mem_of_superset hB fun i hi => (hP i hi).2)⟩

end Tower

namespace Tower

open scoped Classical

/-  Similar to `Stage` in `OAI.NumberTheory.Transcendence.Arith.Adelic.Defs`, also keeping i. -/
structure Stage where
  field : IntermediateField ℚ ℂ
  [fd : FiniteDimensional ℚ field]
  mem : Complex.I ∈ field

local instance (s : Stage) : FiniteDimensional ℚ s.field := s.fd

instance : Nonempty Stage := by
  have := adjoin.finiteDimensional (Complex.isIntegral_I ℚ)
  exact ⟨⟨ℚ⟮Complex.I⟯, mem_adjoin_simple_self _ _⟩⟩

instance : Preorder Stage := Preorder.lift Stage.field

def Stage.enlarge (s : Stage) (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] : Stage :=
  ⟨s.field ⊔ E, (le_sup_left : s.field ≤ s.field ⊔ E) s.mem⟩

instance : IsDirectedOrder Stage :=
  ⟨fun s t => ⟨s.enlarge t.field,
    (le_sup_left : s.field ≤ s.field ⊔ t.field),
    (le_sup_right : t.field ≤ s.field ⊔ t.field)⟩⟩

def project (σ : A →+* ℂ) (s : Stage) (x : A) : s.field.toSubfield :=
  if h : σ x ∈ s.field then ⟨σ x, h⟩ else 0

omit [CharZero A] [Algebra.IsAlgebraic ℚ A] in
lemma grows_project (σ : A →+* ℂ) : Grows (Ultrafilter.of atTop) (project σ) := by
  intro K _ _ j
  let f := (σ.comp j).toRatAlgHom
  have := f.equivFieldRange.toLinearEquiv.finiteDimensional
  let s₀ := (Classical.arbitrary Stage).enlarge f.fieldRange
  filter_upwards [(eventually_ge_atTop s₀).filter_mono (Ultrafilter.of_le _)] with s hs
  have hr : f.fieldRange ≤ s₀.field := le_sup_right
  have h (x : K) : σ (j x) ∈ s.field :=
    (hr.trans hs) (show f x ∈ f.fieldRange from ⟨x, rfl⟩)
  exact ⟨(σ.comp j).codRestrict _ h, funext fun x => dite_eq_left (h x)⟩

instance (s : Stage) : NumberField s.field.toSubfield :=
  @NumberField.mk _ _ _ s.fd

end Tower

open Tower

/-  Existence of an arithmetic price satisfying the product formula. -/
theorem LocalProductFormula.global (h : LocalProductFormula) : ∃ H : ColdPrice A, H.ProductFormula := by
  let σ : A →ₐ[ℚ] ℂ := IsAlgClosed.lift
  exact Grows.pf (grows_project σ.toRingHom) fun s => h _ s.mem

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

end
end
end

