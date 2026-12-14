import Conjectures.Goldbach.ZwsSharp.IsometrySymmetry
import Conjectures.Goldbach.ZwsSharp.Regularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: IsometryProfile, IsometryCutoff, Budget. Grouped and scoped for this proof. -/
/- IsometryProfile.lean -/
section
noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal
namespace SpectralChen.Shape
open Wave

def wave (F : List ℝ → ℝ) (w : Sample) :=
  F (lengths w.1 w.2 1) / Real.sqrt (residual w.1 w.2 1)

theorem wave_product (F G : List ℝ → ℝ) :
    (fun w => wave F w * wave G w) = liftShape 1 (fun l => F l * G l) := by
  ext w
  rw [wave, wave, div_mul_div_comm, ← sq, Real.sq_sqrt (residual_nonneg zero_lt_one w),
    liftShape, div_eq_mul_inv, mul_comm]

theorem wave_X (t d : ℝ) (ht : 0 ≤ t) (w : Sample) :
    wave (fun l => X l t / Real.sqrt d) w =
      observe 1 w (stepClass 1 t) / Real.sqrt d := by
  rw [step_observation zero_lt_one ht, wave]
  ring

theorem divisor {f : Sample → ℝ} (hf : MemLp f 2 law) (u : ℝ) :
    MemLp (fun w => f w / u) 2 law := by
  simpa only [div_eq_inv_mul] using hf.const_mul u⁻¹

theorem mem_A : MemLp (wave A) 2 law := by
  unfold A
  exact (divisor (observation_mem zero_lt_one (stepClass 1 a)) (Real.sqrt a)).ae_eq
    (Eventually.of_forall fun w => (wave_X a a a_pos.le w).symm)

theorem mem_B : MemLp (wave B) 2 law := by
  unfold B
  exact (divisor (observation_mem zero_lt_one (stepClass 1 b)) (Real.sqrt a)).ae_eq
    (Eventually.of_forall fun w => (wave_X b a b_pos.le w).symm)

theorem mem_U : MemLp (wave U) 2 law := by
  unfold U
  exact (divisor (observation_mem zero_lt_one (stepClass 1 c)) (Real.sqrt c)).ae_eq
    (Eventually.of_forall fun w => (wave_X c c c_pos.le w).symm)

theorem norm_X {t d : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hd : 0 < d) :
    (∫ w, wave (fun l => X l t / Real.sqrt d) w ^ 2 ∂law) = t / d := by
  simp only [wave_X t d ht, div_pow, Real.sq_sqrt hd.le]
  rw [integral_div]
  simp only [sq, step_gram zero_lt_one ht ht, min_eq_right ht', min_self]

theorem norm_B : (∫ w, wave B w ^ 2 ∂law) = b/a :=
  norm_X b_pos.le (b_le.trans (by norm_num)) a_pos

theorem norm_A : (∫ w, wave A w ^ 2 ∂law) = 1 := by
  unfold A
  rw [norm_X a_pos.le (by norm_num [a]) a_pos, div_self a_pos.ne']

theorem norm_U : (∫ w, wave U w ^ 2 ∂law) = 1 := by
  unfold U
  rw [norm_X c_pos.le (by norm_num [c]) c_pos, div_self c_pos.ne']

theorem norm_AB : (∫ w, wave A w * wave B w ∂law) = 1 := by
  unfold A B
  simp only [wave_X a a a_pos.le, wave_X b a b_pos.le, div_mul_div_comm,
    Real.mul_self_sqrt a_pos.le]
  rw [integral_div, step_gram zero_lt_one a_pos.le b_pos.le, min_eq_right (show a ≤ 1 by norm_num [a]),
    min_eq_left (by norm_num [a,b,gap]), div_self a_pos.ne']

def longProfileAt (e t : ℝ) :=
  (Iic e).indicator (fun t => alpha - beta*t) t - j * step c t

theorem mem_long (e : ℝ) : MemLp (longProfileAt e) 2 (seg 1) := by
  have hm : MemLp (fun t => alpha - beta*t) 2 (seg 1) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    exact (show Continuous (fun t : ℝ => (alpha - beta*t)^2) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  exact (hm.indicator measurableSet_Iic.nullMeasurableSet).sub
    ((step_mem 1 c).const_mul j)

private theorem affine_integral {u p q : ℝ} (hu : 0 ≤ u) :
    (∫ t, p - q*t ∂seg u) = p*u - q*u^2/2 := by
  rw [seg, ← intervalIntegral.integral_of_le hu, intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _) ((show Continuous (fun t => q*t) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

def longRampAt (e u : ℝ) := (alpha-beta*e) * ramp (u+e) + beta/2 * ramp (u+e)^2 - j * ramp (u+c)

theorem primitive_long {e : ℝ} (he : 0 < e) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ⟪stepClass 1 t, (mem_long e).toLp _⟫ = -longRampAt e (-t) + (alpha*e-beta*e^2/2-j*c) := by
  rw [step_inner, min_eq_right ht.2]
  have hi : Integrable (fun u => alpha - beta*u) (seg t) :=
    (show Continuous (fun u : ℝ => alpha - beta*u) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hj := ((step_mem t c).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).const_mul j
  unfold longProfileAt
  rw [integral_sub (hi.indicator measurableSet_Iic) hj, integral_const_mul, step, seg,
    setIntegral_indicator measurableSet_Iic, setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, Ioc_inter_Iic, setIntegral_const, Real.volume_real_Ioc]
  change (∫ u, alpha-beta*u ∂seg (min t e)) - j * (max (min t c - 0) 0 • (1:ℝ)) = _
  rw [affine_integral (le_min ht.1 he.le), sub_zero, max_eq_left (le_min ht.1 c_pos.le),
    smul_eq_mul, mul_one]
  have hr (u : ℝ) : ramp (-t+u) = u - min t u := by
    simp only [ramp, min_def, max_def]
    split_ifs <;> linarith
  rw [longRampAt, hr, hr]
  ring

def numeratorAt (e : ℝ) (l : List ℝ) :=
  (alpha-beta*e)*X l e + beta/2*Y l e - j*X l c

def columnAt (e : ℝ) (l : List ℝ) := numeratorAt e l / Real.sqrt c

theorem wave_long {e : ℝ} (he₀ : 0 < e) (w : Sample) :
    wave (numeratorAt e) w = observe 1 w ((mem_long e).toLp _) := by
  rw [observe_apply]
  have he : stopped w.1 w.2 1 (fun t => ⟪stepClass 1 t, (mem_long e).toLp _⟫) =
      stopped w.1 w.2 1 (fun t => -longRampAt e (0-t)) := by
    apply stopped_congr _ _ zero_le_one (c := alpha*e-beta*e^2/2-j*c)
    intro t ht
    rw [zero_sub, primitive_long he₀ t ht]
  rw [he, stopped_difference, wave]
  have hd (φ ψ : ℝ → ℝ) (l : List ℝ) :
      diff (fun u => φ u - ψ u) l 0 = diff φ l 0 - diff ψ l 0 := by
    simp_rw [show (fun u => φ u - ψ u) = fun u => φ u + (-1)*ψ u by ext; ring,
      diff_add, diff_smul]
    ring
  unfold longRampAt
  simp only [hd, diff_add, diff_smul, numeratorAt, X, Y]
  rw [diff_shift ramp, diff_shift ramp, diff_shift (fun t => ramp t ^ 2)]
  simp

theorem column_observation {e : ℝ} (he : 0 < e) (w : Sample) :
    wave (columnAt e) w = observe 1 w ((mem_long e).toLp _) / Real.sqrt c := by
  rw [← wave_long he]
  unfold wave columnAt
  ring

theorem mem_column {e : ℝ} (he : 0 < e) : MemLp (wave (columnAt e)) 2 law :=
  (divisor (observation_mem zero_lt_one ((mem_long e).toLp _)) (Real.sqrt c)).ae_eq
    (Eventually.of_forall fun w => (column_observation he w).symm)

theorem mem_V : MemLp (wave V) 2 law := mem_column (c_pos.trans_le c_le_e)

def longProfile := longProfileAt e
def longRamp := longRampAt e

def normAt (e : ℝ) := (alpha^2*e - alpha*beta*e^2 + beta^2*e^3/3 -
  2*j*alpha*c + j*beta*c^2 + j^2*c) / c

private theorem integral_quad {e : ℝ} (he : 0 ≤ e) :
    (∫ t, (alpha-beta*t)^2 ∂seg e) = alpha^2*e-alpha*beta*e^2+beta^2*e^3/3 := by
  have hi (f : ℝ → ℝ) (h : Continuous f) : Integrable f (seg e) :=
    h.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hp (x : ℝ) : (alpha-beta*x)^2 = (alpha^2 - (2*alpha*beta)*x) + beta^2*x^2 := by ring
  simp_rw [hp]
  rw [integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)), affine_integral he,
    integral_const_mul, seg, ← intervalIntegral.integral_of_le he, integral_pow]
  norm_num
  ring

theorem norm_column {e : ℝ} (hc : c ≤ e) (he : e ≤ 1) :
    (∫ w, wave (columnAt e) w ^ 2 ∂law) = normAt e := by
  simp_rw [column_observation (c_pos.trans_le hc), div_pow, Real.sq_sqrt c_pos.le]
  rw [integral_div]
  have h := gram zero_lt_one (mem_long e) (mem_long e)
  simp only [← sq] at h
  rw [h, normAt]
  congr 1
  let P := fun t : ℝ => (alpha-beta*t)^2
  let Q := fun t : ℝ => (j^2-2*j*alpha) - (-2*j*beta)*t
  have hsplit (t : ℝ) : longProfileAt e t ^ 2 =
      (Iic e).indicator P t + (Iic c).indicator Q t := by
    by_cases ht : t ≤ c
    · simp [longProfileAt, step, P, Q, ht, ht.trans hc]; ring
    · by_cases ht' : t ≤ e <;> simp [longProfileAt, step, P, Q, ht, ht']
  have hp : Integrable P (seg 1) := (show Continuous P by unfold P; fun_prop).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  have hq : Integrable Q (seg 1) := (show Continuous Q by unfold Q; fun_prop).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  simp_rw [hsplit]
  rw [integral_add (hp.indicator measurableSet_Iic) (hq.indicator measurableSet_Iic),
    seg, setIntegral_indicator measurableSet_Iic, setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, Ioc_inter_Iic, inf_eq_right.mpr he,
    inf_eq_right.mpr (show c ≤ 1 by norm_num [c])]
  change (∫ t, (alpha-beta*t)^2 ∂seg e) +
    (∫ t, (j^2-2*j*alpha) - (-2*j*beta)*t ∂seg c) = _
  rw [integral_quad (c_pos.le.trans hc), affine_integral c_pos.le]
  ring

def K := normAt e

theorem norm_V : (∫ w, wave V w ^ 2 ∂law) = K :=
  norm_column c_le_e (by norm_num [e,gap])

theorem norm_UV : (∫ w, wave U w * wave V w ∂law) = 1 := by
  change (∫ w, wave U w * wave (columnAt e) w ∂law) = 1
  unfold U
  have he := c_pos.trans_le c_le_e
  simp_rw [column_observation he, wave_X c c c_pos.le, div_mul_div_comm, Real.mul_self_sqrt c_pos.le]
  rw [integral_div, isometry zero_lt_one, primitive_long he c ⟨c_pos.le, by norm_num [c]⟩]
  norm_num [longRampAt, ramp, alpha, beta, e, gap, c, j]

end SpectralChen.Shape
end
end


/- IsometryCutoff.lean -/
section
noncomputable section
open MeasureTheory Set Filter Topology
namespace SpectralChen.Shape

variable {α : Type} [MeasurableSpace α] {L : α → List ℝ}

private theorem coords_all (hl : Coordinates L) {p : ℝ → Prop} (hp : MeasurableSet {x | p x}) :
    MeasurableSet {a | ∀ x ∈ L a, p x} := by
  induction hl with
  | nil => simp
  | cons hx _ ih =>
    simp only [List.forall_mem_cons]
    exact (hx hp).inter ih

private theorem coords_notmem (hl : Coordinates L) {y : α → ℝ} (hy : Measurable y) :
    MeasurableSet {a | y a ∉ L a} := by
  induction hl with
  | nil => simp
  | cons hx _ ih =>
    simp only [List.mem_cons, not_or]
    exact (measurableSet_eq_fun hy hx).compl.inter ih

private theorem coords_nodup (hl : Coordinates L) : MeasurableSet {a | (L a).Nodup} := by
  induction hl with
  | nil => simp
  | cons hx hl ih =>
    simp only [List.nodup_cons]
    exact (coords_notmem hl hx).inter ih

private theorem layer_coords (n : ℕ) (z : ℝ) :
    Coordinates (fun r : Stream => lengths n r z) :=
  lengths_coords n measurable_const measurable_id

private theorem next_ae {z : ℝ} {p : List ℝ → Prop} (n : ℕ)
    (hm : MeasurableSet {r : Stream | p (lengths (n+1) r z)})
    (ha : ∀ᵐ u ∂seg 1, ∀ᵐ r ∂cube n, p (z*u :: lengths n r (z-z*u))) :
    ∀ᵐ r ∂cube (n+1), p (lengths (n+1) r z) := by
  rw [cube, ae_map_iff measurable_push.aemeasurable hm, Measure.ae_prod_iff_ae_ae (p := fun x => p (lengths (n+1) (push x) z)) (measurable_push hm)]
  filter_upwards [ha, ae_interior 1] with u hu hv
  simpa only [lengths, push, clip, max_eq_left hv.1.le, min_eq_left hv.2.le] using hu

private theorem ae_not (x : ℝ) : ∀ᵐ u ∂seg 1, u ≠ x := by rw [ae_iff]; simp

theorem avoid (n : ℕ) {z : ℝ} (hz : 0 < z) (a : ℝ) (ha : n = 0 → a ≠ z) :
    ∀ᵐ r ∂cube n, a ∉ lengths n r z := by
  induction n generalizing a z with
  | zero => simp [lengths, ha rfl]
  | succ n ih =>
    apply next_ae (p := fun l => a ∉ l) n (coords_notmem (layer_coords _ _) measurable_const)
    filter_upwards [ae_interior 1, ae_not (a/z), ae_not ((z-a)/z)] with u hu h₁ h₂
    have h : 0 < z-z*u := sub_pos.mpr (mul_lt_of_lt_one_right hz hu.2)
    have h' : a ≠ z-z*u := fun he => h₂ ((eq_div_iff hz.ne').mpr (by linarith))
    filter_upwards [ih h a (fun _ => h')] with r hr
    simpa [hr] using (show a ≠ z*u from fun he => h₁ ((eq_div_iff hz.ne').mpr (by linarith)))

theorem ae_good (n : ℕ) {z : ℝ} (hz : 0 < z) :
    ∀ᵐ r ∂cube n, (lengths n r z).Nodup ∧ ∀ x ∈ lengths n r z, 0 < x := by
  induction n generalizing z with
  | zero => simp [lengths, hz]
  | succ n ih =>
    apply next_ae (p := fun l => l.Nodup ∧ ∀ x ∈ l, 0 < x) n
      ((coords_nodup (layer_coords _ _)).inter (coords_all (layer_coords _ _) measurableSet_Ioi))
    filter_upwards [ae_interior 1, ae_not (1/2)] with u hu hn
    have h : 0 < z-z*u := sub_pos.mpr (mul_lt_of_lt_one_right hz hu.2)
    have h' : z*u ≠ z-z*u := by
      intro he
      apply hn
      apply mul_left_cancel₀ hz.ne'
      linarith
    filter_upwards [ih h, avoid n h (z*u) (fun _ => h')] with r hr hnr
    exact ⟨List.nodup_cons.mpr ⟨hnr,hr.1⟩, List.forall_mem_cons.mpr ⟨mul_pos hz hu.1,hr.2⟩⟩

def compactSet (j : ℕ) := {w : Sample | (lengths w.1 w.2 1).Nodup ∧ w.1 ≤ j ∧
  ∀ x ∈ lengths w.1 w.2 1, 1 / ((j:ℝ)+2) ≤ x}

theorem compactSet_mono : Monotone compactSet := by
  intro i j hij w hw
  refine ⟨hw.1,hw.2.1.trans hij, fun x hx => le_trans ?_ (hw.2.2 x hx)⟩
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

private theorem measurable_parts {S : Set Sample}
    (h : ∀ n : ℕ, MeasurableSet {r : Stream | (n,r) ∈ S}) : MeasurableSet S := by
  have he : S = ⋃ n : ℕ, ({n} : Set ℕ) ×ˢ {r : Stream | (n,r) ∈ S} := by
    ext ⟨n,r⟩
    simp
  rw [he]
  exact MeasurableSet.iUnion fun n => (measurableSet_singleton n).prod (h n)

theorem measurable_compactSet (j : ℕ) : MeasurableSet (compactSet j) := by
  apply measurable_parts
  intro n
  exact (coords_nodup (layer_coords n 1)).inter ((measurableSet_le (measurable_const (a := n))
    (measurable_const (a := j))).inter (coords_all (layer_coords n 1) (measurableSet_Ici
      (a := 1 / ((j:ℝ)+2)))))

private theorem minimum_bound (l : List ℝ) (hl : ∀ x ∈ l, 0 < x) :
    ∃ j : ℕ, ∀ x ∈ l, 1 / ((j:ℝ)+2) ≤ x := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons y l ih =>
    obtain ⟨hy,hl⟩ := List.forall_mem_cons.mp hl
    obtain ⟨j,hj⟩ := ih hl
    obtain ⟨k,hk⟩ := exists_nat_gt (1/y)
    refine ⟨max j k, List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
    · rw [div_le_iff₀ (by positivity), ← div_le_iff₀' hy]
      have h : (k:ℝ) ≤ (max j k : ℕ) := by exact_mod_cast le_max_right j k
      linarith
    · intro x hx
      exact (one_div_le_one_div_of_le (by positivity)
        (add_le_add_left (Nat.cast_le.mpr (le_max_left j k)) _)).trans (hj x hx)

theorem compact_exhaustion : ∀ᵐ w ∂law, w ∈ ⋃ j, compactSet j := by
  rw [law, Measure.ae_sum_iff]
  intro n
  have hm : Measurable (Prod.mk n : Stream → Sample) := measurable_const.prodMk measurable_id
  rw [ae_map_iff (p := fun w => w ∈ ⋃ j, compactSet j) hm.aemeasurable (MeasurableSet.iUnion measurable_compactSet)]
  filter_upwards [ae_good n zero_lt_one] with r hr
  obtain ⟨j,hj⟩ := minimum_bound _ hr.2
  apply mem_iUnion.mpr
  refine ⟨max j n, hr.1, le_max_right j n, ?_⟩
  intro x hx
  exact (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr (le_max_left j n)) _)).trans (hj x hx)

def sectionMean (j : ℕ) (f : Sample → ℝ) := ∫ w in compactSet j, f w ∂law

theorem sectionMean_tendsto {f : Sample → ℝ} (hf : Integrable f law) :
    Tendsto (fun j => sectionMean j f) atTop (𝓝 (∫ w, f w ∂law)) := by
  have he : (⋃ j, compactSet j) =ᵐ[law] univ := by
    filter_upwards [compact_exhaustion] with w hw
    exact ⟨fun _ => trivial, fun _ => hw⟩
  have h := tendsto_setIntegral_of_monotone measurable_compactSet compactSet_mono hf.integrableOn
  rw [setIntegral_congr_set he, setIntegral_univ] at h
  exact h

theorem sectionMean_mono {f : Sample → ℝ} (hf : Integrable f law) (hnonneg : ∀ w, 0 ≤ f w) :
    Monotone (fun j => sectionMean j f) := by
  intro i j hij
  exact setIntegral_mono_set hf.integrableOn (Eventually.of_forall hnonneg)
    (Eventually.of_forall fun _ => @compactSet_mono i j hij _)
theorem section_product {f g : Sample → ℝ} (hf : MemLp f 2 law) (hg : MemLp g 2 law) :
    Tendsto (fun j => sectionMean j (fun w => f w * g w)) atTop (𝓝 (∫ w, f w * g w ∂law)) :=
  sectionMean_tendsto (hf.integrable_mul hg)

theorem section_square {f : Sample → ℝ} (hf : MemLp f 2 law) :
    Tendsto (fun j => sectionMean j (fun w => f w ^ 2)) atTop (𝓝 (∫ w, f w ^ 2 ∂law)) :=
  sectionMean_tendsto ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf)

theorem section_square_mono {f : Sample → ℝ} (hf : MemLp f 2 law) :
    Monotone (fun j => sectionMean j (fun w => f w ^ 2)) :=
  sectionMean_mono ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf)
    (fun _ => sq_nonneg _)

theorem measurable_wave {F : List ℝ → ℝ} (h : regularReal F) : Measurable (wave F) := by
  apply measurable_from_prod_countable_right
  intro n
  exact (h (layer_coords n 1)).div (residual_measurable n measurable_const measurable_id).sqrt

theorem measurable_A : Measurable (wave Wave.A) :=
  measurable_wave fun {_} _ {_} h => (regular_wave h measurable_const).div_const _

theorem measurable_B : Measurable (wave Wave.B) :=
  measurable_wave fun {_} _ {_} h => (regular_wave h measurable_const).div_const _

def rowCost (w : Sample) :=
  if 2 ≤ w.1 then charge Wave.ratio (wave Wave.A w) (wave Wave.B w) else 0

def longCost (w : Sample) :=
  if 3 ≤ w.1 then wave Wave.V w ^ 2 else 0

private theorem integrate_tail (n : ℕ) {f : Sample → ℝ} (hf : Integrable f law) :
    Integrable (fun w => if n ≤ w.1 then f w else 0) law := by
  have hm : MeasurableSet {w : Sample | n ≤ w.1} :=
    measurableSet_le measurable_const measurable_fst
  apply (hf.indicator hm).congr
  filter_upwards with w
  by_cases hw : n ≤ w.1 <;> simp [Set.indicator, hw]

theorem rowCost_integrable : Integrable rowCost law := by
  have hc := charge_integrable (μ := law) Wave.ratio_ge measurable_A measurable_B
    ((memLp_two_iff_integrable_sq mem_A.aestronglyMeasurable).mp mem_A)
    ((memLp_two_iff_integrable_sq mem_B.aestronglyMeasurable).mp mem_B)
  exact integrate_tail 2 hc

theorem longCost_integrable : Integrable longCost law :=
  integrate_tail 3 ((memLp_two_iff_integrable_sq mem_V.aestronglyMeasurable).mp mem_V)

theorem rowCost_nonneg (w : Sample) : 0 ≤ rowCost w := by
  unfold rowCost
  split
  · have h := masses_bound Wave.ratio_ge (wave Wave.A w) (wave Wave.B w)
    rw [charge_eq]
    exact add_nonneg h.1 h.2.1
  · exact le_rfl

theorem longCost_nonneg (w : Sample) : 0 ≤ longCost w := by
  unfold longCost
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem rowCost_mono : Monotone (fun j => sectionMean j rowCost) :=
  sectionMean_mono rowCost_integrable rowCost_nonneg

theorem longCost_mono : Monotone (fun j => sectionMean j longCost) :=
  sectionMean_mono longCost_integrable longCost_nonneg

theorem rowCost_tendsto :
    Tendsto (fun j => sectionMean j rowCost) atTop (𝓝 (∫ w, rowCost w ∂law)) :=
  sectionMean_tendsto rowCost_integrable

theorem longCost_tendsto :
    Tendsto (fun j => sectionMean j longCost) atTop (𝓝 (∫ w, longCost w ∂law)) :=
  sectionMean_tendsto longCost_integrable

theorem lengths_count (n : ℕ) (r : Stream) (s : ℝ) : (lengths n r s).length = n+1 := by
  induction n generalizing r s with
  | zero => simp [lengths]
  | succ n ih => simp [lengths, ih]

def rowShape (l : List ℝ) :=
  if 3 ≤ l.length then charge Wave.ratio (Wave.A l) (Wave.B l) else 0

def longShape (l : List ℝ) :=
  if 4 ≤ l.length then Wave.V l ^ 2 else 0

theorem charge_scale (s x y d : ℝ) :
    charge s (x/d) (y/d) = (d^2)⁻¹ * charge s x y := by
  by_cases hd : d = 0
  · simp [hd, charge]
  rw [charge, div_div_div_cancel_right₀ hd, div_pow, charge, div_eq_mul_inv]
  ring

theorem rowCost_eq : rowCost = liftShape 1 rowShape := by
  ext w
  rw [rowCost, liftShape, rowShape, lengths_count]
  have he : 3 ≤ w.1+1 ↔ 2 ≤ w.1 := by omega
  simp only [he]
  split
  · rw [wave, wave, charge_scale, Real.sq_sqrt (residual_nonneg zero_lt_one w)]
  · rw [mul_zero]

theorem longCost_eq : longCost = liftShape 1 longShape := by
  ext w
  rw [longCost, liftShape, longShape, lengths_count]
  have he : 4 ≤ w.1+1 ↔ 3 ≤ w.1 := by omega
  simp only [he]
  split
  · rw [wave, div_pow, Real.sq_sqrt (residual_nonneg zero_lt_one w), div_eq_inv_mul]
  · rw [mul_zero]

private theorem length_measurable (hl : Coordinates L) : Measurable (fun a => (L a).length) := by
  induction hl with
  | nil => exact measurable_const
  | cons _ _ ih => exact ih.add_const 1

theorem regular_Y (hl : Coordinates L) {u : α → ℝ} (hu : Measurable u) :
    Measurable fun a => Wave.Y (L a) (u a) := by
  unfold Wave.Y
  induction hl generalizing u with
  | nil => exact (hu.max measurable_const).pow_const 2
  | cons hx _ ih =>
    simp only [Wave.diff]
    exact (ih hu).sub (ih (hu.sub hx))

theorem regular_V : regularReal Wave.V := by
  intro α _ L hl
  exact (((measurable_const.mul (regular_wave hl measurable_const)).add
    (measurable_const.mul (regular_Y hl measurable_const))).sub
      (measurable_const.mul (regular_wave hl measurable_const))).div_const _

private theorem regular_cut (n : ℕ) {F : List ℝ → ℝ} (hf : regularReal F) :
    regularReal (fun l => if n ≤ l.length then F l else 0) := by
  intro β _ L hL
  exact Measurable.ite (measurableSet_le (measurable_const (a := n)) (length_measurable hL))
    (hf hL) measurable_const

theorem measurable_charge_fn {s : ℝ} (hs : 1 ≤ s) {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => charge s (f x) (g x)) := by
  have hc : Continuous fun p : ℝ × ℝ => charge s p.1 p.2 := by
    simp_rw [charge_eq]
    exact (firstMass_continuous hs continuous_fst continuous_snd).add
      (secondMass_continuous hs continuous_fst continuous_snd)
  have hm := hc.measurable.comp (hf.prodMk hg)
  simp only [Function.comp_def] at hm
  exact hm

theorem row_shape_integral : shapeIntegral 1 rowShape = ∫ w, rowCost w ∂law := by
  have hr : regularReal rowShape := by
    apply regular_cut 3 (F := fun l => charge Wave.ratio (Wave.A l) (Wave.B l))
    intro α _ L hl
    have hA : Measurable fun x => Wave.A (L x) := (regular_wave hl measurable_const).div_const _
    have hB : Measurable fun x => Wave.B (L x) := (regular_wave hl measurable_const).div_const _
    exact measurable_charge_fn Wave.ratio_ge hA hB
  have hp : symmetricReal rowShape := by
    intro l k h
    simp only [rowShape, h.length_eq, Wave.A, Wave.B, Wave.X, Wave.diff_perm _ h]
  rw [rowCost_eq]
  exact (symmetrization_signed zero_lt_one hr hp (rowCost_eq ▸ rowCost_integrable)).2

theorem long_shape_integral : shapeIntegral 1 longShape = ∫ w, longCost w ∂law := by
  have hr : regularReal longShape :=
    regular_cut 4 (F := fun l => Wave.V l ^ 2) fun {_} _ {_} hl => (regular_V hl).pow_const 2
  have hp : symmetricReal longShape := by
    intro l k h
    simp only [longShape, h.length_eq, Wave.V, Wave.rawV, Wave.X, Wave.Y, Wave.diff_perm _ h]
  rw [longCost_eq]
  exact (symmetrization_signed zero_lt_one hr hp (longCost_eq ▸ longCost_integrable)).2

end SpectralChen.Shape
end
end


/- Budget.lean -/
section
noncomputable section
namespace SpectralChen.Wave
open MeasureTheory

section Displacement

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem shifted_charge {u v v' : X → ℝ}
    (hu : Integrable (fun x => u x ^ 2) μ) (hv : Integrable (fun x => v x ^ 2) μ)
    (hd : Integrable (fun x => (v' x - v x) ^ 2) μ)
    (hp : Integrable (fun x => charge limitRatio (u x) (v x)) μ)
    (hp' : Integrable (fun x => charge ratio (u x) (v' x)) μ)
    (hA : (∫ x, u x ^ 2 ∂μ) ≤ 1) (hB : (∫ x, v x ^ 2 ∂μ) ≤ 4)
    (hdiff : (∫ x, (v' x - v x) ^ 2 ∂μ) ≤ gap / a)
    (hcert : (∫ x, charge limitRatio (u x) (v x) ∂μ) ≤ 0.08449 + 0.04312) :
    (∫ x, charge ratio (u x) (v' x) ∂μ) < 0.12762 := by
  have h₁ := hu.const_mul (0.000000021 : ℝ)
  have h₂ := hv.const_mul (0.000000001 : ℝ)
  have h₃ := hd.const_mul (12500000 : ℝ)
  have h := integral_mono hp' (hp.add ((h₁.add h₂).add h₃))
    (fun x => charge_upper (u x) (v x) (v' x))
  simp only [Pi.add_apply] at h
  erw [integral_add hp ((h₁.add h₂).add h₃), integral_add (h₁.add h₂) h₃,
    integral_add h₁ h₂, integral_const_mul, integral_const_mul, integral_const_mul] at h
  norm_num [gap, a] at hdiff
  linarith only [hA, hB, hdiff, hcert, h]

theorem shifted_square {z z' : X → ℝ}
    (hz : Integrable (fun x => z x ^ 2) μ) (hz' : Integrable (fun x => z' x ^ 2) μ)
    (hd : Integrable (fun x => (z' x - z x) ^ 2) μ)
    (hdiff : (∫ x, (z' x - z x) ^ 2 ∂μ) ≤ alpha ^ 2 * gap / c)
    (hcert : (∫ x, z x ^ 2 ∂μ) ≤ 0.06925284) :
    (∫ x, z' x ^ 2 ∂μ) < 0.06926 := by
  have h₁ := hz.const_mul (0.00000002 : ℝ)
  have h₂ := hd.const_mul (50000001 : ℝ)
  have h := integral_mono hz' (hz.add (h₁.add h₂)) (fun x => square_upper (z x) (z' x))
  simp only [Pi.add_apply] at h
  erw [integral_add hz (h₁.add h₂), integral_add h₁ h₂, integral_const_mul,
    integral_const_mul] at h
  norm_num [alpha, j, beta, gap, c] at hdiff
  linarith only [hdiff, hcert, h]

end Displacement

def secondDensity (x : ℝ) : ℝ := a * penalty ratio (x/a) / (x * (1-x))

lemma ab_le : a ≤ b := by norm_num [a, b, gap]

lemma secondDomain {x : ℝ} (hx : x ∈ Set.Icc a b) : 0 < x ∧ 0 < 1-x ∧ b ≤ 1-x := by
  have hx' := hx.2
  exact ⟨a_pos.trans_le hx.1, by linarith [b_le], by linarith [b_le]⟩

theorem secondDensity_eq {x : ℝ} (hx : x ∈ Set.Icc a b) :
    secondDensity x =
      charge ratio (A [x,1-x]) (B [x,1-x]) / (x * (1-x)) := by
  obtain ⟨h₁, h₂⟩ := two_factor_reading hx.1 hx.2 (secondDomain hx).2.2
  have h₃ : A [x,1-x] ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at h₁
    exact a_pos.ne h₁
  have h₄ : B [x,1-x] / A [x,1-x] = x / a := by
    conv_rhs => rw [← h₂, ← h₁]
    field_simp
  unfold secondDensity charge
  rw [h₄, h₁, max_eq_left (div_nonneg (secondDomain hx).1.le a_pos.le)]

theorem secondDensity_lower {x : ℝ} (hx : x ∈ Set.Icc a b) :
    c / d₀ ≤ secondDensity x := by
  obtain ⟨hx₀, hx₁, _⟩ := secondDomain hx
  have hs : 0 < ratio := lt_of_lt_of_le zero_lt_one ratio_ge
  have hp : x/a/ratio ≤ penalty ratio (x/a) :=
    (response_cost ratio_ge (div_nonneg hx₀.le a_pos.le)).1
  have he : c / d₀ = 1 / ratio := by simp [ratio]
  rw [secondDensity, he, le_div_iff₀ (mul_pos hx₀ hx₁)]
  calc
    _ ≤ 1 / ratio * x := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [sq_nonneg x]
    _ = a * (x/a/ratio) := by
      have ha := a_pos.ne'
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hp a_pos.le

theorem secondDensity_continuous : ContinuousOn secondDensity (Set.Icc a b) := by
  have hs : 0 < ratio := lt_of_lt_of_le zero_lt_one ratio_ge
  have hh : Continuous (fun x : ℝ => response ratio (x/a)) := by
    unfold response
    have hx : Continuous (fun x : ℝ => x/a) := continuous_id.div_const _
    exact (continuous_const.mul hx).div
      ((continuous_const.add ((continuous_const.mul hx).div_const _)).sqrt.add continuous_const)
      (fun _ => (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hs).ne')
  have hp : Continuous (fun x : ℝ => penalty ratio (x/a)) := by
    unfold penalty
    exact hh.add ((hh.pow 2).mul continuous_const)
  unfold secondDensity
  apply ContinuousOn.div (continuous_const.mul hp).continuousOn
    (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  intro x hx
  exact (mul_pos (secondDomain hx).1 (secondDomain hx).2.1).ne'

theorem second_integral_exceeds : c < ∫ x in a..b, secondDensity x := by
  have hint : IntervalIntegrable secondDensity volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc ab_le secondDensity_continuous
  have hm := intervalIntegral.integral_mono_on ab_le
    (intervalIntegrable_const (c := c/d₀)) hint (fun _ hx => secondDensity_lower hx)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hm
  exact second_layer_exceeds.trans_le hm

end SpectralChen.Wave
end
end
