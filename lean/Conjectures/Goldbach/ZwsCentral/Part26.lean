import Conjectures.Goldbach.ZwsCentral.Part20
import Conjectures.Goldbach.ZwsCentral.Part21

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, chen-spectral/lean/SpectralChen.

-- CubatureTriangle.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature
open Shape

abbrev Corner := Fin 3

def multiplicity (i j k : Corner) : ℝ :=
  (1 + (if i = j then 1 else 0) + (if i = k then 1 else 0)) *
    (1 + if j = k then 1 else 0)

def cubeP (i j k q : Corner) := pairP j k q + if q = i then 1 else 0

theorem cube_prod (i j k : Corner) :
    (∏ q, ((cubeP i j k q).factorial : ℝ)) = multiplicity i j k := by
  have he (q : Corner) : ((cubeP i j k q).factorial : ℝ) =
      (if q = i then (1 + (pairP j k i : ℝ)) else 1) * ((pairP j k q).factorial : ℝ) := by
    unfold cubeP
    by_cases hq : q = i
    · subst q
      rw [ite_eq_left (Eq.refl i), Nat.factorial_succ]
      simp [add_comm]
    · simp [hq]
  simp_rw [he]
  rw [Finset.prod_mul_distrib, pair_product]
  simp [pairP,multiplicity,add_assoc]

theorem cube_eq (i j k : Corner) :
    (fun r => coord 2 r i * (coord 2 r j * coord 2 r k)) = monomial (cubeP i j k) := by
  have he := pair_eq j k
  ext r
  rw [show coord 2 r j * coord 2 r k = _ from congrFun he r]
  simp only [monomial, cubeP, pow_add, Finset.prod_mul_distrib]
  simp [coord,mul_comm]

theorem triangle_cube (i j k : Corner) :
    Integrable (fun r => coord 2 r i * (coord 2 r j * coord 2 r k)) (uniform 2) ∧
    (∫ r, coord 2 r i * (coord 2 r j * coord 2 r k) ∂uniform 2) = multiplicity i j k / 60 := by
  have hp : (∑ q, cubeP i j k q) = 3 := by simp [cubeP,pairP,Finset.sum_add_distrib]
  rw [cube_eq,uniform_monomial,cube_prod,hp]
  exact ⟨uniform_monomial_integrable _,by norm_num [Nat.factorial]; ring⟩

def bilinear (i : Corner) (g h : Corner → ℝ) :=
  (((∑ j, g j) + g i) * ((∑ j, h j) + h i) + (∑ j, g j * h j) + g i * h i) / 60

theorem multiplicity_sum (i : Corner) (g h : Corner → ℝ) :
    (∑ j, ∑ k, (g j*h k) * (multiplicity i j k / 60)) = bilinear i g h := by
  have he (j) : (∑ k, (g j*h k) * (multiplicity i j k / 60)) =
      (g j * (∑ k, h k) + g j * h i + g j * h j +
        (if i = j then g j * (∑ k, h k) + 2 * g j * h j else 0)) / 60 := by
    have hr (k) : g j*h k * (multiplicity i j k / 60) =
        (g j*h k * (1 + if i = j then 1 else 0) + (if i = k then g j*h k else 0) +
          (if j = k then g j*h k * (1 + 2 * if i = j then 1 else 0) else 0)) / 60 := by
      unfold multiplicity
      by_cases hj : j = k
      · subst k
        split_ifs <;> ring
      · simp only [hj,ite_false]
        split_ifs <;> ring
    simp_rw [hr]
    simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    simp
    split_ifs <;> ring
  simp_rw [he]
  simp only [bilinear, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul]
  simp
  ring

theorem triangle_one (i : Corner) (g h : Corner → ℝ) :
    Integrable (fun r => coord 2 r i * (blend (coord 2 r) g * blend (coord 2 r) h)) (uniform 2) ∧
    (∫ r, coord 2 r i * (blend (coord 2 r) g * blend (coord 2 r) h) ∂uniform 2) = bilinear i g h := by
  let F := fun j k r => (g j*h k) * (coord 2 r i * (coord 2 r j * coord 2 r k))
  have hf (j k) : Integrable (F j k) (uniform 2) := (triangle_cube i j k).1.const_mul _
  have hg (j) : Integrable (fun r => ∑ k, F j k r) (uniform 2) :=
    integrable_finsetSum _ fun k _ => hf j k
  have he (r) : coord 2 r i * (blend (coord 2 r) g * blend (coord 2 r) h) =
      ∑ j, ∑ k, F j k r := by
    rw [blend,blend,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by unfold F; ring
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => hg j),?_⟩
  rw [integral_finsetSum _ (fun j _ => hg j), ← multiplicity_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [integral_finsetSum _ (fun k _ => hf j k)]
    exact Finset.sum_congr rfl fun k _ => by
      unfold F
      rw [integral_const_mul,(triangle_cube i j k).2]

theorem triangle_weighted (w g h : Corner → ℝ) :
    Integrable (fun r => blend (coord 2 r) w *
      (blend (coord 2 r) g * blend (coord 2 r) h)) (uniform 2) ∧
    (∫ r, blend (coord 2 r) w * (blend (coord 2 r) g * blend (coord 2 r) h) ∂uniform 2) =
      blend w (fun i => bilinear i g h) := by
  have he (r) : blend (coord 2 r) w * (blend (coord 2 r) g * blend (coord 2 r) h) =
      ∑ i, w i * (coord 2 r i * (blend (coord 2 r) g * blend (coord 2 r) h)) := by
    rw [blend,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hi (i) := (triangle_one i g h).1.const_mul (w i)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,(triangle_one i g h).2]

end SpectralChen.Cubature

namespace SpectralChen.Endpoint
open Cubature Wave

def tangentData (t : ℝ) (g h : Corner → ℝ) (i : Corner) :=
  tangentU limitRatio t * g i + h i

def triangleCap (t : ℝ) (w g h : Corner → ℝ) :=
  tangentH limitRatio t * blend w (fun i =>
    bilinear i (tangentData t g h) (tangentData t g h))

theorem tangent_blend (t : ℝ) (g h l : Corner → ℝ) :
    blend l (tangentData t g h) =
      tangentU limitRatio t * blend l g + blend l h := by
  simp only [blend,tangentData,Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

def triangleCost (p : Corner → Corner → ℝ) (g h l : Corner → ℝ) :=
  1 / (∏ j, blend l (p j)) * charge limitRatio (blend l g) (blend l h)

theorem triangle_upper (p : Corner → Corner → ℝ) (g h w : Corner → ℝ)
    (hp : ∀ i j, 0 < p j i) (hw : ∀ i, 1 / (∏ j, p j i) ≤ w i) {t : ℝ} (ht : 0 < t) :
    0 ≤ triangleCap t w g h ∧
    (∫⁻ r, ENNReal.ofReal (triangleCost p g h (coord 2 r)) ∂uniform 2) ≤
      ENNReal.ofReal (triangleCap t w g h) := by
  let d := tangentData t g h
  let F := fun r => tangentH limitRatio t *
    (blend (coord 2 r) w * (blend (coord 2 r) d * blend (coord 2 r) d))
  obtain ⟨hi,he⟩ := triangle_weighted w d d
  have hi' : Integrable F (uniform 2) := hi.const_mul _
  have he' : (∫ r, F r ∂uniform 2) = triangleCap t w g h := by
    unfold F
    rw [integral_const_mul,he]
    rfl
  have hmain : ∀ᵐ r ∂uniform 2, 0 ≤ F r ∧ triangleCost p g h (coord 2 r) ≤ F r := by
    filter_upwards [coord_barycentric 2] with r hr
    have hu : 0 < (1 : ℝ) / ∏ j, blend (coord 2 r) (p j) :=
      one_div_pos.mpr (Finset.prod_pos (fun j _ => hr.pos (fun i => hp i j)))
    have hb : 1 / (∏ j, blend (coord 2 r) (p j)) ≤ blend (coord 2 r) w :=
      (reciprocal_product hr p (fun j i => hp i j)).trans
        (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (hr.nonneg i))
    have hq : triangleCost p g h (coord 2 r) ≤ F r := by
      refine (mul_le_mul hb (tangent_charge limitRatio_ge ht _ _)
        (charge_pos _ _) (hu.le.trans hb)).trans_eq ?_
      unfold F d
      rw [tangent_blend]
      ring
    exact ⟨(mul_nonneg hu.le (charge_pos _ _)).trans hq,hq⟩
  have hn : 0 ≤ᵐ[uniform 2] F := hmain.mono fun _ hh => hh.1
  rw [← he',ofReal_integral_eq_lintegral_ofReal hi' hn]
  exact ⟨integral_nonneg_of_ae hn,lintegral_mono_ae
    (hmain.mono fun _ hh => ENNReal.ofReal_le_ofReal hh.2)⟩

end SpectralChen.Endpoint
end
end

-- CubatureLower.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem minorant {f : Ω → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have hn : 0 ≤ᵐ[μ] (fun x => max (f x) 0) := Eventually.of_forall fun _ => le_max_right _ _
  have he := integral_mono hf hf.pos_part (fun x => le_max_left _ _)
  refine (ENNReal.ofReal_le_ofReal he).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hf.pos_part hn]
  exact lintegral_congr fun x => by simp

theorem lower_cell {f q : Ω → ℝ} (hf : Integrable f μ) (hq : Integrable q μ)
    (hp : ∀ᵐ x ∂μ, 0 < q x) :
    ENNReal.ofReal ((∫ x, f x ∂μ)^2 / ∫ x, q x ∂μ) ≤
    ∫⁻ x, ENNReal.ofReal ((f x)^2 / q x) ∂μ := by
  let k := (∫ x, f x ∂μ) / ∫ x, q x ∂μ
  let F := fun x => (2*k)*f x - k^2*q x
  have h₁ := hf.const_mul (2*k)
  have h₂ := hq.const_mul (k^2)
  have hi : Integrable F μ := h₁.sub h₂
  have he : (∫ x, F x ∂μ) = (∫ x, f x ∂μ)^2 / ∫ x, q x ∂μ := by
    unfold F
    rw [integral_sub h₁ h₂, integral_const_mul, integral_const_mul]
    have hx := plane_exact 0 (∫ x, f x ∂μ) (∫ x, q x ∂μ)
    unfold plane gram at hx
    unfold k
    linarith only [hx]
  rw [← he]
  refine (minorant hi).trans (lintegral_mono_ae ?_)
  filter_upwards [hp] with x hx
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hx]
  unfold F
  nlinarith only [sq_nonneg (f x - k * q x)]

end SpectralChen.Cubature

namespace SpectralChen.Endpoint
open Shape Wave Cubature

def columnDensity (l : List ℝ) := weighted (fun q => ENNReal.ofReal (V₀ q ^ 2)) l

theorem weighted_eq {l : List ℝ} (h : ∀ x ∈ l, 0 < x) (f : ℝ) :
    (l.map (fun x => (ENNReal.ofReal x)⁻¹)).prod * ENNReal.ofReal f =
      ENNReal.ofReal (f/l.prod) := by
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    have hp : 0 < x := h _ (by simp)
    rw [List.map_cons,List.prod_cons,List.prod_cons,mul_assoc,
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht)), ← ENNReal.ofReal_inv_of_pos hp,
      ← ENNReal.ofReal_mul (inv_pos.mpr hp).le]
    congr 1
    ring

theorem column_eq {l : List ℝ} (h : ∀ x ∈ l, 0 < x) :
    columnDensity l = ENNReal.ofReal ((V₀ l)^2 / l.prod) :=
  weighted_eq h _

theorem column_cell {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {L : Ω → List ℝ}
    (hp : ∀ᵐ x ∂μ, ∀ t ∈ L x, 0 < t)
    (hf : Integrable (fun x => V₀ (L x)) μ) (hq : Integrable (fun x => (L x).prod) μ) :
    ENNReal.ofReal ((∫ x, V₀ (L x) ∂μ)^2 / ∫ x, (L x).prod ∂μ) ≤
      ∫⁻ x, columnDensity (L x) ∂μ := by
  refine (lower_cell hf hq (hp.mono fun _ h => List.prod_pos h)).trans_eq ?_
  exact lintegral_congr_ae (hp.mono fun _ h => (column_eq h).symm)

end SpectralChen.Endpoint
end
end

-- CubatureLowMesh.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature
open Shape

def listing : ℕ → Shape.Stream → List ℝ
  | 0, _ => []
  | n+1, r => r 0 :: listing n (fun i => r (i+1))

theorem listing_coords (n : ℕ) {α : Type} [MeasurableSpace α] {r : α → Shape.Stream}
    (hr : Measurable r) : Coordinates (fun a => listing n (r a)) := by
  induction n generalizing r with
  | zero => exact .nil
  | succ n ih =>
    exact .cons ((measurable_pi_apply _).comp hr)
      (ih (r := fun a i => r a (i+1)) (Measurable.of_eval fun i => (measurable_pi_apply _).comp hr))

theorem listing_pad (l : List ℝ) : listing l.length (pad l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change x :: listing l.length (pad l) = x :: l
    rw [ih]

theorem simplex_congr (n : ℕ) (z : ℝ) {F G : List ℝ → ℝ≥0∞}
    (h : ∀ l, l.length = n+1 → F l = G l) :
    simplex n z F = simplex n z G := by
  induction n generalizing z F G with
  | zero => exact h [z] rfl
  | succ n ih =>
    rw [simplex,simplex]
    refine lintegral_congr fun x => ih _ ?_
    exact fun l hl => h _ (by simp [hl])

theorem flat_listing (n : ℕ) {F : List ℝ → ℝ≥0∞} (h : Regular F) :
    (∫⁻ r, F (listing (n+1) r) ∂flat n 1) = simplex n 1 F := by
  have hm : Measurable (fun r => F (listing (n+1) r)) := h (listing_coords _ measurable_id)
  rw [flat_eq _ _ hm]
  refine simplex_congr _ _ fun l hl => ?_
  rw [← hl,listing_pad]

theorem finite_layer (n : ℕ) {F : List ℝ → ℝ}
    (hm : regularReal F) (hs : symmetricReal F) (hn : ∀ l, 0 ≤ F l)
    (hi : Integrable (liftShape 1 F) law) :
    unordered n 1 (fun l => ENNReal.ofReal (F l)) < ∞ := by
  have ht := (symmetrization_signed zero_lt_one hm hs hi).1
  simp only [fun l => abs_of_nonneg (hn l)] at ht
  unfold allLayers at ht
  have he := (sum_le_tsum ({n} : Finset ℕ)).trans_lt ht
  simpa using he

def LowCover {ι : Type} [Fintype ι] (n : ℕ) (T : ι → Shape.Stream → Shape.Stream) (vol : ι → ℝ) :=
  flat n 1 = ∑ i, ENNReal.ofReal (vol i) • (uniform n).map (T i)

theorem LowCover.expand {ι : Type} [Fintype ι] {n : ℕ} {T : ι → Shape.Stream → Shape.Stream}
    {vol : ι → ℝ} (hc : LowCover n T vol) (ht : ∀ i, Measurable (T i))
    {F : List ℝ → ℝ≥0∞} (h : Regular F) :
    simplex n 1 F =
    ∑ i, ENNReal.ofReal (vol i) * ∫⁻ r, F (listing (n+1) (T i r)) ∂uniform n := by
  have hm : Measurable (fun r => F (listing (n+1) r)) := h (listing_coords _ measurable_id)
  rw [← flat_listing n h, show flat n 1 = _ from hc, lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_smul_measure, smul_eq_mul,lintegral_map hm (ht i)]

end SpectralChen.Cubature

namespace SpectralChen.Endpoint
open Shape Wave Cubature

theorem regular_V₀ : regularReal V₀ := by
  intro α _ L hl
  exact (((measurable_const.mul (regular_wave hl measurable_const)).add
    (measurable_const.mul (regular_Y hl measurable_const))).sub
    (measurable_const.mul (regular_wave hl measurable_const))).div_const _

theorem regular_column : Regular columnDensity :=
  regular_weighted (fun {_} _ {_} hl => ((regular_V₀ hl).pow_const 2).ennreal_ofReal)

theorem massV_finite (n : ℕ) :
    unordered n 1 (fun l => ENNReal.ofReal (V₀ l ^ 2)) < ∞ := by
  have hs : symmetricReal (fun l => V₀ l ^ 2) := by
    intro l k h
    simp only [V₀,columnAt,numeratorAt,X,Y,diff_perm _ h]
  have hi := (memLp_two_iff_integrable_sq mem_V₀.aestronglyMeasurable).mp mem_V₀
  have he : (fun w => wave V₀ w ^ 2) = liftShape 1 (fun l => V₀ l ^ 2) := by
    simp only [sq,wave_product]
  rw [he] at hi
  exact finite_layer n (fun {_} _ {_} hl => (regular_V₀ hl).pow_const 2)
    hs (fun _ => sq_nonneg _) hi

def rowDensity := weighted (fun l => ENNReal.ofReal (endpointDensity l))

theorem regular_row : Regular rowDensity := by
  apply regular_weighted
  intro α _ L hl
  have ha : Measurable fun x => A (L x) := (regular_wave hl measurable_const).div_const _
  have hb : Measurable fun x => B₀ (L x) := (regular_wave hl measurable_const).div_const _
  exact (measurable_charge_fn limitRatio_ge ha hb).ennreal_ofReal

variable {ι : Type} [Fintype ι] {n : ℕ} {T : ι → Shape.Stream → Shape.Stream}
  {vol b : ι → ℝ}

theorem column_mesh (hm : LowCover n T vol) (ht : ∀ i, Measurable (T i))
    (hv : ∀ i, 0 ≤ vol i) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ i, ENNReal.ofReal (b i) ≤
      ∫⁻ r, columnDensity (listing (n+1) (T i r)) ∂uniform n) :
    (∑ i, vol i * b i) / (n+1).factorial ≤ massV n := by
  have hn (i) : 0 ≤ vol i * b i := mul_nonneg (hv i) (hb i)
  have hs : ENNReal.ofReal (∑ i, vol i * b i) ≤ simplex n 1 columnDensity := by
    rw [hm.expand ht regular_column, ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i)]
    apply Finset.sum_le_sum
    intro i _
    rw [ENNReal.ofReal_mul (hv i)]
    exact mul_le_mul_of_nonneg_left (hc i) bot_le
  have he := ENNReal.toReal_mono (massV_finite n).ne
    (ENNReal.div_le_div_right hs ((n+1).factorial : ℝ≥0∞))
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => hn i)),
    ENNReal.toReal_natCast] at he
  exact he

theorem third_mesh (hm : LowCover 2 T vol) (ht : ∀ i, Measurable (T i))
    (hv : ∀ i, 0 ≤ vol i) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ i, (∫⁻ r, rowDensity (listing 3 (T i r)) ∂uniform 2) ≤ ENNReal.ofReal (b i)) :
    third ≤ (∑ i, vol i * b i) / 6 := by
  have hn (i) : 0 ≤ vol i * b i := mul_nonneg (hv i) (hb i)
  have hs : simplex 2 1 rowDensity ≤ ENNReal.ofReal (∑ i, vol i * b i) := by
    rw [hm.expand ht regular_row, ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i)]
    apply Finset.sum_le_sum
    intro i _
    rw [ENNReal.ofReal_mul (hv i)]
    exact mul_le_mul_of_nonneg_left (hc i) bot_le
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => hn i))] at he
  rw [third,simplexMass,unordered,ENNReal.toReal_div,ENNReal.toReal_natCast]
  norm_num [Nat.factorial]
  exact div_le_div_of_nonneg_right he (by norm_num)

end SpectralChen.Endpoint
end
end

-- CubatureGrid.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature.Grid
open Shape

theorem segment_add {G : ℝ → ℝ≥0∞} (h : Measurable G) (a b : ℝ) :
    (∫⁻ y in Ioc a (a+b), G y) = ∫⁻ y, G (a+y) ∂seg b := by
  have hp := measurePreserving_add_left (volume : Measure ℝ) a
  have he := Measure.restrict_map (μ := (volume : Measure ℝ)) hp.measurable
    (measurableSet_Ioc (a := a) (b := a+b))
  have hm : (fun y => a+y) ⁻¹' Ioc a (a+b) = Ioc 0 b := by
    ext y
    simp only [mem_preimage,mem_Ioc]
    constructor <;> intro hy <;> constructor <;> linarith
  rw [hm,hp.map_eq] at he
  rw [he,lintegral_map h hp.measurable]

theorem segment_reverse {G : ℝ → ℝ≥0∞} (h : Measurable G) (x : ℝ) :
    (∫⁻ y in Ioc (1-x) 1, G y) = ∫⁻ y, G (1-y) ∂seg x := by
  have hp := (volume : Measure ℝ).measurePreserving_sub_left 1
  have he := Measure.restrict_map (μ := (volume : Measure ℝ)) hp.measurable
    (measurableSet_Ioc (a := 1-x) (b := 1))
  have hm : (fun y => 1-y) ⁻¹' Ioc (1-x) 1 = Ico 0 x := by
    ext y
    simp only [mem_preimage,mem_Ioc,mem_Ico]
    constructor <;> intro hy <;> constructor <;> linarith
  rw [hm,hp.map_eq,restrict_Ico_eq_restrict_Ioc] at he
  rw [he,lintegral_map h hp.measurable]

theorem split_at {G : ℝ → ℝ≥0∞} (h : Measurable G) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫⁻ y, G y ∂seg (a+b)) = (∫⁻ y, G y ∂seg a) + ∫⁻ y, G (a+y) ∂seg b := by
  rw [← segment_add h, seg, ← Ioc_union_Ioc_eq_Ioc ha (le_add_of_nonneg_right hb),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

theorem segment_units {G : ℝ → ℝ≥0∞} (h : Measurable G) (n : ℕ) :
    (∫⁻ y, G y ∂seg n) = ∑ j : Fin n, ∫⁻ y, G (j.val+y) ∂seg 1 := by
  induction n with
  | zero => simp [seg]
  | succ n ih =>
    rw [Nat.cast_succ,split_at h (by positivity) zero_le_one,ih,Fin.sum_univ_castSucc]
    simp

theorem square_slice {G : ℝ → ℝ≥0∞} (h : Measurable G) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (∫⁻ y, G y ∂seg 1) =
      (∫⁻ y, G y ∂seg (1-x)) + ∫⁻ y, G (1-y) ∂seg x := by
  rw [← segment_reverse h, seg, ← Ioc_union_Ioc_eq_Ioc (sub_nonneg.mpr hx.2.le)
    (sub_le_self _ hx.1.le),lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

theorem row_slice {G : ℝ → ℝ≥0∞} (h : Measurable G) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo 0 1) :
    (∫⁻ y, G y ∂seg (n + (1-x))) =
      (∑ j : Fin (n+1), ∫⁻ y, G (j.val + y) ∂seg (1-x)) +
      (∑ j : Fin n, ∫⁻ y, G (j.val + (1-y)) ∂seg x) := by
  rw [split_at h (by positivity) (sub_nonneg.mpr hx.2.le), segment_units h n]
  have he (j : Fin n) : (∫⁻ y, G (j.val + y) ∂seg 1) =
      (∫⁻ y, G (j.val+y) ∂seg (1-x)) + ∫⁻ y, G (j.val+(1-y)) ∂seg x :=
    square_slice (h.comp (measurable_const.add measurable_id)) hx
  simp_rw [he]
  rw [Finset.sum_add_distrib, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last]
  ac_rfl

def tri (z : ℝ) (F : ℝ × ℝ → ℝ≥0∞) := ∫⁻ x, ∫⁻ y, F (x,y) ∂seg (z-x) ∂seg z

theorem section_measurable {F : ℝ × ℝ → ℝ≥0∞} (h : Measurable F)
    {s : ℝ → ℝ} (hs : Measurable s) :
    Measurable (fun x => ∫⁻ y, F (x,y) ∂seg (s x)) := by
  let S := {p : ℝ × ℝ | p.2 ∈ Ioc 0 (s p.1)}
  have hm : MeasurableSet S :=
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd).inter
      (measurableSet_le measurable_snd (hs.comp measurable_fst))
  have he (x : ℝ) : (∫⁻ y, F (x,y) ∂seg (s x)) =
      ∫⁻ y, S.indicator F (x,y) := by
    change _ = ∫⁻ y, (Ioc 0 (s x)).indicator (fun t => F (x,t)) y
    rw [lintegral_indicator measurableSet_Ioc]
  simp_rw [he]
  exact (h.indicator hm).lintegral_prod_right'

def plus (i j : ℕ) (p : ℝ × ℝ) := (i + p.1,j + p.2)
def minus (i j : ℕ) (p : ℝ × ℝ) := (i + (1-p.1),j + (1-p.2))

theorem row {F : ℝ × ℝ → ℝ≥0∞} (h : Measurable F) (i n : ℕ) :
    (∫⁻ x, ∫⁻ y, F (i+x,y) ∂seg (n + (1-x)) ∂seg 1) =
      (∑ j : Fin (n+1), tri 1 (F ∘ plus i j.val)) +
      (∑ j : Fin n, tri 1 (F ∘ minus i j.val)) := by
  let A := fun (j : Fin (n+1)) x => ∫⁻ y, F (i+x,j.val+y) ∂seg (1-x)
  let B := fun (j : Fin n) x => ∫⁻ y, F (i+x,j.val+(1-y)) ∂seg x
  have ha (j) : Measurable (A j) :=
    section_measurable (F := F ∘ plus i j.val) (h.comp (by unfold plus; fun_prop))
      (measurable_const.sub measurable_id)
  have hb (j) : Measurable (B j) :=
    section_measurable (F := fun p => F (i+p.1,j.val+(1-p.2))) (by fun_prop) measurable_id
  trans ∫⁻ x, (∑ j, A j x) + ∑ j, B j x ∂seg 1
  · apply lintegral_congr_ae
    filter_upwards [ae_interior 1] with x hx
    exact row_slice (G := fun y => F (i+x,y)) (by fun_prop) n hx
  rw [lintegral_add_left (by fun_prop), lintegral_finsetSum _ (fun j _ => ha j),
    lintegral_finsetSum _ (fun j _ => hb j)]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (reversing 1).lintegral_comp (hb j)]
    unfold tri B minus
    simp only [Function.comp_apply]

abbrev Tile (d : ℕ) := Σ i : Fin d, Fin (d - i.val - 1 + 1) ⊕ Fin (d - i.val - 1)

def placement {d : ℕ} (k : Tile d) : ℝ × ℝ → ℝ × ℝ :=
  Sum.elim (fun j => plus k.1.val j.val) (fun j => minus k.1.val j.val) k.2

theorem tiling {F : ℝ × ℝ → ℝ≥0∞} (h : Measurable F) (d : ℕ) :
    tri d F = ∑ k : Tile d, tri 1 (F ∘ placement k) := by
  rw [tri, segment_units (section_measurable (s := fun x => d-x) h (by fun_prop)) d,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sum_type]
  have he (x : ℝ) : (d : ℝ) - (i.val+x) = ((d - i.val - 1 : ℕ) : ℝ) + (1-x) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d-i.val), Nat.cast_sub i.isLt.le]
    push_cast
    ring
  simp_rw [he]
  exact row h i.val (d-i.val-1)

theorem dilate {G : ℝ → ℝ≥0∞} (h : Measurable G) (s : ℝ) {d : ℝ} (hd : 0 < d) :
    (∫⁻ x, G x ∂seg s) =
      (ENNReal.ofReal d)⁻¹ * ∫⁻ y, G (y/d) ∂seg (d*s) := by
  have hm : Measurable (fun x => d*x) := by fun_prop
  have he : (fun x => d*x) ⁻¹' Ioc 0 (d*s) = Ioc 0 s := by
    ext x
    simp only [mem_preimage,mem_Ioc,mul_pos_iff_of_pos_left hd,
      mul_le_mul_iff_right₀ hd]
  have hp := Measure.restrict_map (μ := (volume : Measure ℝ)) hm
    (measurableSet_Ioc (a := 0) (b := d*s))
  rw [he, Real.map_volume_mul_left hd.ne', Measure.restrict_smul, abs_of_pos (inv_pos.mpr hd),
    ENNReal.ofReal_inv_of_pos hd] at hp
  have hs : Measurable (fun y => G (y/d)) := by fun_prop
  have ha := lintegral_map (μ := seg s) hs hm
  rw [seg,← hp,lintegral_smul_measure,smul_eq_mul] at ha
  simp only [mul_div_cancel_left₀ _ hd.ne'] at ha
  exact ha.symm

def scaled (d : ℝ) (p : ℝ × ℝ) := (p.1/d,p.2/d)

theorem scaled_tri {F : ℝ × ℝ → ℝ≥0∞} (h : Measurable F) {d : ℝ} (hd : 0 < d) :
    tri 1 F = ((ENNReal.ofReal d)⁻¹)^2 * tri d (F ∘ scaled d) := by
  have hm := section_measurable (s := fun x => 1-x) h (by fun_prop)
  rw [tri, dilate hm 1 hd, mul_one, sq,mul_assoc]
  congr 1
  rw [tri, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hd).ne')]
  apply lintegral_congr
  intro x
  rw [dilate (G := fun y => F (x/d,y)) (by fun_prop) _ hd, mul_sub, mul_one,
    mul_div_cancel₀ _ hd.ne']
  rfl

def lengths (p : ℝ × ℝ) := pad [p.1,p.2,1-p.1-p.2]

def transform {d : ℕ} (k : Tile d) (r : Shape.Stream) :=
  lengths (scaled d (placement k (r 0,r 1)))

theorem measurable_lengths : Measurable lengths :=
  measurable_pad (.cons measurable_fst (.cons measurable_snd
    (.cons ((measurable_const.sub measurable_fst).sub measurable_snd) .nil)))

theorem measurable_placement {d : ℕ} (k : Tile d) : Measurable (placement k) := by
  rcases k with ⟨i,j|j⟩
  · change Measurable (plus i.val j.val)
    unfold plus
    fun_prop
  · change Measurable (minus i.val j.val)
    unfold minus
    fun_prop

theorem measurable_transform {d : ℕ} (k : Tile d) : Measurable (transform k) := by
  have h : Measurable (scaled d) := by unfold scaled; fun_prop
  exact measurable_lengths.comp (h.comp ((measurable_placement k).comp
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))))

theorem tri_flat {G : Shape.Stream → ℝ≥0∞} (h : Measurable G) :
    (∫⁻ r, G r ∂flat 2 1) = tri 1 (G ∘ lengths) := by
  rw [flat_eq _ _ h]
  simp only [simplex,tri,lengths,Function.comp_apply]

def area (d : ℕ) := 1 / (2*(d:ℝ)^2)

theorem area_nonneg (d : ℕ) : 0 ≤ area d := by unfold area; positivity

theorem area_scale {d : ℕ} (hd : 0 < d) :
    ENNReal.ofReal (area d) * (Nat.factorial 2 : ℝ≥0∞) =
      ((ENNReal.ofReal (d:ℝ))⁻¹)^2 := by
  have he : area d * ((Nat.factorial 2 : ℕ) : ℝ) = ((d:ℝ)⁻¹)^2 := by
    norm_num [area,Nat.factorial]
    field_simp
  rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < (d:ℝ)),
    ← ENNReal.ofReal_pow (by positivity),← he,
    ENNReal.ofReal_mul (area_nonneg d),ENNReal.ofReal_natCast]

theorem cover {d : ℕ} (hd : 0 < d) : LowCover 2 (@transform d) (fun _ => area d) := by
  have hm : Measurable (scaled d) := by unfold scaled; fun_prop
  ext S hs
  let F := S.indicator (1 : Shape.Stream → ℝ≥0∞)
  have hf : Measurable F := measurable_one.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
  change (∫⁻ r, F r ∂flat 2 1) = _
  rw [tri_flat hf,scaled_tri (hf.comp measurable_lengths) (by positivity : 0 < (d:ℝ)),
    tiling ((hf.comp measurable_lengths).comp hm) d, Finset.mul_sum, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : Measurable (fun r => F (transform k r)) := hf.comp (measurable_transform k)
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map (measurable_one.indicator hs)
    (measurable_transform k),uniform,lintegral_smul_measure,smul_eq_mul,← mul_assoc,area_scale hd]
  congr 1
  exact (tri_flat hk).symm

end SpectralChen.Cubature.Grid
end
end

-- CubatureForms.lean
section
namespace SpectralChen.Endpoint.Upper

structure Lin where
  x : ℤ
  y : ℤ
  z : ℤ

def Lin.nn (p : Lin) := 0 ≤ p.x ∧ 0 ≤ p.y ∧ 0 ≤ p.z

def Lin.zero (p : Lin) := p.x = 0 ∧ p.y = 0 ∧ p.z = 0

def unity : Lin := ⟨1,1,1⟩

abbrev Form := ℕ → ℕ → ℤ

def step (n : ℕ) (p : Lin) (R : Form) : Form := fun i j =>
  (if i = 0 then 0 else p.x * R (i-1) j) +
  (if j = 0 then 0 else p.y * R i (j-1)) +
  (if i+j ≤ n then p.z * R i j else 0)

def full (c : ℤ) : Form := fun _ _ => c

def add (f g : Form) : Form := fun i j => f i j + g i j

def power (p : Lin) (n : ℕ) (c : ℤ) : Form :=
  match n with
  | 0 => full c
  | k+1 => step k p (power p k c)

def right (A B : Lin) : Form :=
  let L₁ := add (power A 1 (-26302249)) (power B 1 3809835)
  let L₂ := add (power A 2 96901298) (step 1 B L₁)
  let L₃ := add (power A 3 515544464) (step 2 B L₂)
  step 7 unity (step 6 unity (step 5 unity (step 4 unity (step 3 B L₃))))

structure Cell where
  x : ℤ
  y : ℤ
  z : ℤ
  s : ℤ

def up (i j : ℕ) : Cell := ⟨i,j,9-(i:ℤ)-j,1⟩
def down (i j : ℕ) : Cell := ⟨(i:ℤ)+1,(j:ℤ)+1,9-(i:ℤ)-j,-1⟩

def Cell.X (c : Cell) : Lin := ⟨c.x+c.s,c.x,c.x⟩
def Cell.Y (c : Cell) : Lin := ⟨c.y,c.y+c.s,c.y⟩
def Cell.Z (c : Cell) : Lin := ⟨c.z,c.z,c.z+c.s⟩

def ramp (t x : ℤ) := max (t-x) 0 - max (t-(10-x)) 0

def read (t x y z : ℤ) := t - ramp t x - ramp t y - ramp t z

def Cell.signal (c : Cell) (t : ℤ) : Lin :=
  ⟨read t (c.x+c.s) c.y c.z,read t c.x (c.y+c.s) c.z,read t c.x c.y (c.z+c.s)⟩

def left (c : Cell) (A : Lin) (p : Form) : Form :=
  step 7 A (step 6 A (step 5 c.Z (step 4 c.Y (step 3 c.X p))))

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  i : ℤ
  j : ℤ

def Cubic.form (q : Cubic) : Form
  | 0, 0 => q.a
  | 0, 1 => q.b
  | 0, 2 => q.c
  | 0, _ => q.d
  | 1, 0 => q.e
  | 1, 1 => q.f
  | 1, _ => q.g
  | 2, 0 => q.h
  | 2, _ => q.i
  | _, _ => q.j

def Cubic.score (q : Cubic) : ℤ :=
  6*(q.a+q.d+q.j) + 2*(q.b+q.c+q.e+q.g+q.h+q.i) + q.f

def test (c : Cell) (q : Cubic) :=
  let A := c.signal 1
  let B := c.signal 4
  A.nn ∧ B.nn ∧
  (∀ i j : Fin 4, 0 ≤ q.form i.val j.val) ∧
  (B.zero ∨ ∀ i j : Fin 9, i.val+j.val ≤ 8 →
    right A B i.val j.val ≤ left c A q.form i.val j.val)

instance (p : Lin) : Decidable p.nn := by unfold Lin.nn; infer_instance
instance (p : Lin) : Decidable p.zero := by unfold Lin.zero; infer_instance
instance (c : Cell) (q : Cubic) : Decidable (test c q) := by unfold test; dsimp only; infer_instance

end SpectralChen.Endpoint.Upper
end

-- EndpointQuartic.lean
section
noncomputable section
namespace SpectralChen.Endpoint.Upper
open Wave

def hermite (r : ℝ) :=
  247662914519497612175/480390988603711731909*r +
  1692002418820250442550000/17461091523438179460851029*r^2 -
  1377797981604410000000000/52383274570314538382553087*r^3 +
  199571592500000000000000/52383274570314538382553087*r^4

def factor (z : ℝ) :=
  169092407599375000000/1441172965811135195727 +
  12868193323152109375000000/157149823710943615147659261*z +
  29218528464453125000000000/1414348413398492536328933349*z^2 +
  7795765332031250000000000/4243045240195477608986800047*z^3

theorem contact (z : ℝ) :
    hermite (limitRatio*z + z^2*(5/6)) - (z + z^2*(5/6)) =
    z * (z-1/4)^2 * (z-7/10)^2 * factor z := by
  unfold hermite factor limitRatio c
  ring

def quartic (A B : ℝ) :=
  B * (515544464 * A^3 + B * (96901298 * A^2 + B * (-26302249 * A + 3809835 * B)))

theorem majorant {r : ℝ} (hr : 0 ≤ r) :
    1000000000 * penalty limitRatio r ≤ quartic 1 r := by
  have h₁ : penalty limitRatio r ≤ hermite r := by
    apply sub_nonneg.mp
    have he := contact (response limitRatio r)
    rw [response_eq limitRatio_ge hr] at he
    have hp := response_nonneg limitRatio_ge hr
    rw [penalty,he]
    unfold factor
    positivity
  refine (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 1000000000)).trans ?_
  unfold hermite quartic
  linarith only [hr,sq_nonneg r,pow_nonneg hr 3,pow_nonneg hr 4]

theorem charge_bound {A B : ℝ} (ha : 0 < A) (hb : 0 ≤ B) :
    1000000000 * charge limitRatio A B * A^2 ≤ quartic A B := by
  have he := mul_le_mul_of_nonneg_right (majorant (div_nonneg hb ha.le)) (pow_nonneg ha.le 4)
  rw [charge,max_eq_left (div_nonneg hb ha.le)]
  refine le_trans (le_of_eq ?_) (he.trans_eq ?_)
  · ring
  · unfold quartic
    field_simp

end SpectralChen.Endpoint.Upper
end
end
