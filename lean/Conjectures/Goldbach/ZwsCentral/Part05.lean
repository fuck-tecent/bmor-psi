import Conjectures.Goldbach.ZwsCentral.Part03
import Conjectures.Goldbach.ZwsCentral.Part04
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, chen-spectral/lean/SpectralChen.

-- IsometryReflection.lean
section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace SpectralChen.Shape

variable {z : ℝ}

theorem reversing (z : ℝ) : MeasurePreserving (fun t => z-t) (seg z) (seg z) := by
  have hp := (volume : Measure ℝ).measurePreserving_sub_left z
  refine ⟨hp.measurable, ?_⟩
  have h := Measure.restrict_map (μ := (volume : Measure ℝ)) hp.measurable
    (measurableSet_Ioc (a := 0) (b := z))
  have he : (fun t => z-t) ⁻¹' Ioc 0 z = Ico 0 z := by
    ext t
    simp only [mem_preimage, mem_Ioc, mem_Ico]
    constructor <;> intro h' <;> constructor <;> linarith
  rw [hp.map_eq, he, restrict_Ico_eq_restrict_Ioc] at h
  exact h.symm


def reflect (z : ℝ) : Profile z →ₗᵢ[ℝ] Profile z :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (reversing z)

theorem reflect_twice (f : Profile z) : reflect z (reflect z f) = f := by
  change Lp.compMeasurePreserving _ (reversing z) (Lp.compMeasurePreserving _ (reversing z) f) = f
  rw [← Lp.compMeasurePreserving_comp_apply]
  have he : (fun t => z-t) ∘ (fun t => z-t) = id := by ext; simp
  simp only [he, Lp.compMeasurePreserving_id_apply]

theorem reflect_step (z t : ℝ) :
    reflect z (stepClass z t) = stepClass z z - stepClass z (z-t) := by
  apply Lp.ext
  have h₀ : ∀ᵐ u ∂seg z, u ≠ z-t := by rw [ae_iff]; simp
  have h₁ : ⇑(reflect z (stepClass z t)) =ᵐ[seg z] step t ∘ (fun u => z-u) :=
    (Lp.toLp_compMeasurePreserving (step_mem z t) (reversing z)).symm ▸
      ((step_mem z t).comp_measurePreserving (reversing z)).coeFn_toLp
  filter_upwards [h₀, h₁, Lp.coeFn_sub (stepClass z z) (stepClass z (z-t)),
    (step_mem z z).coeFn_toLp, (step_mem z (z-t)).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioc] with u hu h1 h2 h3 h4 h5
  unfold stepClass at *
  rw [h1, h2, Pi.sub_apply, h3, h4]
  simp only [Function.comp_apply, step, Set.indicator, mem_Iic, ite_eq_left h5.2]
  split_ifs <;> first | linarith | exfalso; apply hu; linarith

theorem reflected_primitive (t : ℝ) (f : Profile z) :
    ⟪stepClass z t, reflect z f⟫ =
      ⟪stepClass z z, f⟫ - ⟪stepClass z (z-t), f⟫ := by
  rw [← (reflect z).inner_map_map (stepClass z t) (reflect z f), reflect_twice,
    reflect_step, inner_sub_left]

private theorem stopped_reverse (n : ℕ) (r : Stream) {s : ℝ} (hs : 0 ≤ s)
    {A B : ℝ → ℝ} {c e : ℝ} (h : ∀ t ∈ Icc 0 s, B t = c + e * A (s-t)) :
    stopped n r s B = (-e) * (-1 : ℝ)^n * stopped n r s A := by
  induction n generalizing r s A B c e with
  | zero =>
    rw [stopped, stopped, h s ⟨hs,le_rfl⟩, h 0 ⟨le_rfl,hs⟩, sub_self, sub_zero]
    simp only [smul_eq_mul]
    ring
  | succ n ih =>
    let x := s * clip (r 0)
    have hx : 0 ≤ x := mul_nonneg hs (le_min (le_max_right _ _) zero_le_one)
    have hx' : x ≤ s := mul_le_of_le_one_right hs (min_le_right _ _)
    have hd : ∀ t ∈ Icc 0 (s-x), B t - B (t+x) =
        0 + (-e) * (A (s-x-t) - A (s-x-t+x)) := by
      intro t ht
      rw [h t ⟨ht.1, ht.2.trans (sub_le_self _ hx)⟩,
        h (t+x) ⟨add_nonneg ht.1 hx, le_sub_iff_add_le.mp ht.2⟩,
        show s-x-t+x = s-t by ring, show s-(t+x) = s-x-t by ring]
      ring
    rw [stopped, stopped, ih _ (sub_nonneg.mpr hx') (A := fun t => A t - A (t+x))
      (B := fun t => B t - B (t+x)) hd, pow_succ]
    unfold x
    ring

theorem observe_reflect (hz : 0 < z) (w : Sample) (f : Profile z) :
    observe z w (reflect z f) = (-1 : ℝ)^w.1 * observe z w f := by
  rw [observe_apply, observe_apply]
  have h := stopped_reverse w.1 w.2 hz.le (A := fun t => ⟪stepClass z t, f⟫)
    (B := fun t => ⟪stepClass z t, reflect z f⟫) (c := ⟪stepClass z z, f⟫) (e := -1)
    (fun t _ => by rw [reflected_primitive]; ring)
  simpa only [neg_neg, one_mul] using h


def mass (f : Profile z) := ⟪stepClass z z, f⟫

theorem terminal_inner (hz : 0 < z) (f : Profile z) :
    observe z (0,0) f = mass f / Real.sqrt z := by
  have he : stepClass z 0 = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq,
      ← isometry hz, step_gram hz le_rfl le_rfl, min_eq_right hz.le, min_self]
  simp only [observe_apply, stopped, he, inner_zero_left, sub_zero,
    smul_eq_mul, mass, div_eq_mul_inv, mul_comm]


def positiveParity := {w : Sample | Even w.1}
def negativeParity := positiveParityᶜ
def positiveTail := positiveParity \ {w : Sample | w.1 = 0}

theorem measurable_positive : MeasurableSet positiveParity :=
  measurable_fst (to_countable {n : ℕ | Even n}).measurableSet

theorem projection_pos (hz : 0 < z) (f g : Profile z) :
    (∫ w in positiveParity, observe z w f * observe z w g ∂law) =
    (⟪f,g⟫ + ⟪f,reflect z g⟫) / 2 := by
  have h (v : Profile z) : Integrable (fun w => observe z w f * observe z w v) law :=
    (observation_mem hz f).integrable_mul (observation_mem hz v)
  rw [← integral_indicator measurable_positive, ← isometry hz, ← isometry hz f (reflect z g),
    ← integral_add (h g) (h _), ← integral_div]
  apply integral_congr_ae
  filter_upwards with w
  simp only [Set.indicator, positiveParity, mem_ofPred_eq, observe_reflect hz,
    neg_one_pow_eq_ite]
  by_cases hw : Even w.1 <;> simp [hw]


theorem projection_even (hz : 0 < z) (f g : Profile z) :
    (∫ w in negativeParity, observe z w f * observe z w g ∂law) =
    (⟪f,g⟫ - ⟪f,reflect z g⟫) / 2 := by
  have hi : Integrable (fun w => observe z w f * observe z w g) law :=
    (observation_mem hz f).integrable_mul (observation_mem hz g)
  have h := integral_add_compl measurable_positive hi
  rw [projection_pos hz, isometry hz] at h
  unfold negativeParity
  linarith only [h]


theorem projection_odd (hz : 0 < z) (f g : Profile z) :
    (∫ w in positiveTail, observe z w f * observe z w g ∂law) =
    (⟪f,g⟫ + ⟪f,reflect z g⟫) / 2 - mass f * mass g / z := by
  have hm : MeasurableSet {w : Sample | w.1 = 0} := measurable_fst (measurableSet_singleton 0)
  have hi : Integrable (fun w => observe z w f * observe z w g) law :=
    (observation_mem hz f).integrable_mul (observation_mem hz g)
  have hs : {w : Sample | w.1 = 0} ⊆ positiveParity := by
    intro w hw
    change Even w.1
    rw [show w.1 = 0 from hw]
    exact Even.zero
  rw [positiveTail, setIntegral_sdiff hm hi.integrableOn hs, projection_pos hz, singleton_mass,
    integral_dirac, terminal_inner hz, terminal_inner hz, div_mul_div_comm, ← sq, Real.sq_sqrt hz.le]

end SpectralChen.Shape
end
end

-- IsometrySimplex.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Shape

inductive Coordinates {α : Type} [MeasurableSpace α] : (α → List ℝ) → Prop
  | nil : Coordinates (fun _ => [])
  | cons {x : α → ℝ} {L : α → List ℝ} (hx : Measurable x) (hL : Coordinates L) :
    Coordinates (fun a => x a :: L a)

def Regular (H : List ℝ → ℝ≥0∞) : Prop :=
  ∀ {α : Type} [MeasurableSpace α] {L : α → List ℝ}, Coordinates L →
    Measurable fun a => H (L a)

def Symmetric (H : List ℝ → ℝ≥0∞) : Prop :=
  ∀ {l k : List ℝ}, l.Perm k → H l = H k

variable {H : List ℝ → ℝ≥0∞}

theorem Regular.cons (h : Regular H) (x : ℝ) : Regular (fun l => H (x::l)) :=
  fun {_} _ {_} hl => h (.cons measurable_const hl)

theorem Symmetric.cons (h : Symmetric H) (x : ℝ) : Symmetric (fun l => H (x::l)) :=
  fun hl => h (List.Perm.cons x hl)


def simplex : ℕ → ℝ → (List ℝ → ℝ≥0∞) → ℝ≥0∞
  | 0, z, H => H [z]
  | n+1, z, H => ∫⁻ x, simplex n (z-x) (fun l => H (x::l)) ∂seg z

theorem ae_interior (z : ℝ) : ∀ᵐ x ∂seg z, x ∈ Ioo 0 z := by
  rw [seg, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

theorem simplex_measurable (n : ℕ) {α : Type} [MeasurableSpace α]
    {z : α → ℝ} (hz : Measurable z) {F : α → List ℝ → ℝ≥0∞}
    (hf : ∀ {β : Type} [MeasurableSpace β] {g : β → α} {L : β → List ℝ},
      Measurable g → Coordinates L → Measurable fun b => F (g b) (L b)) :
    Measurable fun a => simplex n (z a) (F a) := by
  induction n generalizing α with
  | zero => exact hf measurable_id (.cons hz .nil)
  | succ n ih =>
    have hg : Measurable (fun p : α × ℝ =>
        simplex n (z p.1-p.2) (fun l => F p.1 (p.2::l))) := by
      refine ih (F := fun p l => F p.1 (p.2::l)) ((hz.comp measurable_fst).sub measurable_snd) ?_
      exact fun {_} _ {_} {_} hm hl =>
        hf (measurable_fst.comp hm) (.cons (measurable_snd.comp hm) hl)
    have hs : MeasurableSet {p : α × ℝ | p.2 ∈ Ioc 0 (z p.1)} :=
      (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd).inter
        (measurableSet_le measurable_snd (hz.comp measurable_fst))
    have he (a : α) : simplex (n+1) (z a) (F a) =
        ∫⁻ x, (Ioc 0 (z a)).indicator
          (fun x => simplex n (z a-x) (fun l => F a (x::l))) x := by
      rw [lintegral_indicator measurableSet_Ioc]; rfl
    simp_rw [he]
    exact (hg.indicator hs).lintegral_prod_right'

theorem sections (n : ℕ) (z : ℝ) (h : Regular H) :
    Measurable fun x => simplex n (z-x) (fun l => H (x::l)) :=
  simplex_measurable n (F := fun x l => H (x::l)) (measurable_const.sub measurable_id)
    fun {_} _ {_} {_} hm hl => h (.cons hm hl)

theorem simplex_mul (n : ℕ) (s : ℝ) {c : ℝ≥0∞} (hc : c ≠ ∞) (F : List ℝ → ℝ≥0∞) :
    simplex n s (fun l => c * F l) = c * simplex n s F := by
  induction n generalizing s F with
  | zero => rfl
  | succ n ih =>
    rw [simplex, simplex]
    simp_rw [ih]
    rw [lintegral_const_mul' c _ hc]

private theorem triangle {s : ℝ} {F : ℝ → ℝ → ℝ≥0∞}
    (h : Measurable (Function.uncurry F)) :
    (∫⁻ x, ∫⁻ y, F x y ∂seg (s-x) ∂seg s) =
    ∫⁻ y, ∫⁻ x, F x y ∂seg (s-y) ∂seg s := by
  let G := fun x y => if x+y ≤ s then F x y else 0
  have hg : Measurable (Function.uncurry G) :=
    h.indicator (s := {p : ℝ × ℝ | p.1+p.2 ≤ s})
      (measurableSet_le (by fun_prop) measurable_const)
  calc
    _ = ∫⁻ x, ∫⁻ y, G x y ∂seg s ∂seg s := by
      apply lintegral_congr_ae
      filter_upwards [ae_interior s] with x hx
      have he : G x = (Iic (s-x)).indicator (F x) := by
        ext y; simp [G, Set.indicator, le_sub_iff_add_le']
      rw [he, lintegral_indicator measurableSet_Iic, seg, seg,
        Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioc_inter_Iic,
        inf_eq_right.mpr (sub_le_self _ hx.1.le)]
    _ = ∫⁻ y, ∫⁻ x, G x y ∂seg s ∂seg s := lintegral_lintegral_swap hg.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_interior s] with y hy
      have he : (fun x => G x y) = (Iic (s-y)).indicator (fun x => F x y) := by
        ext x; simp [G, Set.indicator, le_sub_iff_add_le]
      rw [he, lintegral_indicator measurableSet_Iic, seg, seg,
        Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioc_inter_Iic,
        inf_eq_right.mpr (sub_le_self _ hy.1.le)]

def swapFirst : List ℝ → List ℝ
  | x::y::l => y::x::l
  | l => l


theorem simplex_swap (n : ℕ) (s : ℝ) (h : Regular H) :
    simplex (n+1) s H = simplex (n+1) s (fun l => H (swapFirst l)) := by
  cases n with
  | zero =>
    have hm : Measurable fun x => H [x,s-x] :=
      h (.cons measurable_id (.cons (measurable_const.sub measurable_id) .nil))
    simpa only [simplex, swapFirst, sub_sub_cancel] using
      ((reversing s).lintegral_comp hm).symm
  | succ n =>
    let F := fun x y => simplex n (s-x-y) (fun l => H (x::y::l))
    have hf : Measurable (Function.uncurry F) :=
      simplex_measurable n (F := fun p : ℝ × ℝ => fun l => H (p.1::p.2::l))
        ((measurable_const.sub measurable_fst).sub measurable_snd)
        fun {_} _ {_} {_} hm hl => h (.cons (measurable_fst.comp hm)
          (.cons (measurable_snd.comp hm) hl))
    refine (triangle (s := s) (F := F) hf).trans ?_
    rw [simplex]
    apply lintegral_congr
    intro y
    rw [simplex]
    apply lintegral_congr
    intro x
    unfold F
    rw [show s-x-y = s-y-x by ring]
    rfl


def swapAt : ℕ → List ℝ → List ℝ
  | 0, l => swapFirst l
  | _+1, [] => []
  | i+1, x::l => x :: swapAt i l

theorem simplex_adjacent (n i : ℕ) (s : ℝ) (h : Regular H) :
    simplex n s H = simplex n s (fun l => H (swapAt i l)) := by
  induction n generalizing H s i with
  | zero =>
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
  | succ n ih =>
    cases i with
    | zero => exact simplex_swap n s h
    | succ i =>
      rw [simplex, simplex]
      exact lintegral_congr fun x => ih i (s-x) (h.cons x)


def firstMoment (n : ℕ) (s : ℝ) (H : List ℝ → ℝ≥0∞) :=
  simplex n s (fun l => ENNReal.ofReal (l.headD 0) * H l)

theorem first_succ (n : ℕ) (s : ℝ) (H : List ℝ → ℝ≥0∞) :
    firstMoment (n+1) s H =
      ∫⁻ x, ENNReal.ofReal x * simplex n (s-x) (fun l => H (x::l)) ∂seg s := by
  rw [firstMoment, simplex]
  exact lintegral_congr fun x => simplex_mul n (s-x) ENNReal.ofReal_ne_top
    (fun l => H (x::l))

private theorem first_descend (n : ℕ) (s : ℝ) (h : Regular H) (hs : Symmetric H) :
    firstMoment (n+1) s H =
      ∫⁻ x, firstMoment n (s-x) (fun l => H (x::l)) ∂seg s := by
  have hf : Regular (fun l => ENNReal.ofReal (l.headD 0) * H l) := by
    intro α _ L hl
    cases hl with
    | nil => exact measurable_const
    | cons hx hl => exact hx.ennreal_ofReal.mul (h (.cons hx hl))
  rw [firstMoment, simplex_swap n s hf, simplex]
  apply lintegral_congr
  intro x
  cases n with
  | zero =>
    rw [simplex, firstMoment, simplex, swapFirst, hs (List.Perm.swap x (s-x) [])]
    rfl
  | succ n =>
    rw [simplex, firstMoment, simplex]
    apply lintegral_congr
    intro y
    simp only [swapFirst, List.headD_cons, hs (List.Perm.swap x y _)]

theorem uniform_moment (n : ℕ) (s : ℝ) (h : Regular H) (hs : Symmetric H) :
    ENNReal.ofReal s * simplex n s H = ((n+1 : ℕ) : ℝ≥0∞) * firstMoment n s H := by
  induction n generalizing s H with
  | zero => simp [simplex, firstMoment]
  | succ n ih =>
    let B := fun x => simplex n (s-x) (fun l => H (x::l))
    have hB : Measurable B := sections n s h
    have he : ENNReal.ofReal s * simplex (n+1) s H =
        firstMoment (n+1) s H + ((n+1 : ℕ) : ℝ≥0∞) * firstMoment (n+1) s H := by
      conv_rhs => lhs; rw [first_succ]
      conv_rhs => rhs; rw [first_descend n s h hs]
      rw [simplex, ← lintegral_const_mul _ hB,
        ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
        ← lintegral_add_left (show Measurable (fun x => ENNReal.ofReal x *
          simplex n (s-x) (fun l => H (x::l))) from measurable_id.ennreal_ofReal.mul hB)]
      apply lintegral_congr_ae
      filter_upwards [ae_interior s] with x hx
      rw [← ih (s-x) (h.cons x) (hs.cons x)]
      change ENNReal.ofReal s * B x =
        ENNReal.ofReal x * B x + ENNReal.ofReal (s-x) * B x
      rw [← add_mul, ← ENNReal.ofReal_add hx.1.le (sub_nonneg.mpr hx.2.le), add_sub_cancel]
    rw [he, Nat.cast_add (n+1) 1, Nat.cast_one, add_mul, one_mul, add_comm]

end SpectralChen.Shape
end
end

-- IsometrySymmetry.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Shape

variable {H : List ℝ → ℝ≥0∞} {s : ℝ}


def weighted (H : List ℝ → ℝ≥0∞) (l : List ℝ) :=
  (l.map (fun x => (ENNReal.ofReal x)⁻¹)).prod * H l

theorem regular_weighted (h : Regular H) : Regular (weighted H) := by
  intro α _ L hl
  have hm : Measurable (fun a => ((L a).map (fun x => (ENNReal.ofReal x)⁻¹)).prod) := by
    induction hl with
    | nil => exact measurable_const
    | cons hx _ ih =>
      simp only [List.map_cons, List.prod_cons]
      exact hx.ennreal_ofReal.inv.mul ih
  exact hm.mul (h hl)

theorem symmetric_weighted (h : Symmetric H) : Symmetric (weighted H) := by
  intro l k hp
  unfold weighted
  rw [(hp.map _).prod_eq, h hp]

def unordered (n : ℕ) (s : ℝ) (H : List ℝ → ℝ≥0∞) :=
  simplex n s (weighted H) / ((n+1).factorial : ℝ≥0∞)

def ordered (n : ℕ) (s : ℝ) (H : List ℝ → ℝ≥0∞) :=
  ∫⁻ r, ENNReal.ofReal (residual n r s)⁻¹ * H (lengths n r s) ∂cube n

theorem lengths_coords (n : ℕ) {α : Type} [MeasurableSpace α]
    {z : α → ℝ} {r : α → Stream} (hz : Measurable z) (hr : Measurable r) :
    Coordinates (fun a => lengths n (r a) (z a)) := by
  induction n generalizing z r with
  | zero => exact .cons hz .nil
  | succ n ih =>
    have hx : Measurable (fun a => z a * clip (r a 0)) := by unfold clip; fun_prop
    exact .cons hx (ih (hz.sub hx) (r := fun a i => r a (i+1)) (by fun_prop))

theorem residual_measurable (n : ℕ) {α : Type} [MeasurableSpace α]
    {z : α → ℝ} {r : α → Stream} (hz : Measurable z) (hr : Measurable r) :
    Measurable (fun a => residual n (r a) (z a)) := by
  induction n generalizing z r with
  | zero => exact hz
  | succ n ih =>
    have hx : Measurable (fun a => z a * clip (r a 0)) := by unfold clip; fun_prop
    exact ih (hz.sub hx) (r := fun a i => r a (i+1)) (by fun_prop)

theorem ordered_measurable (n : ℕ) (s : ℝ) (h : Regular H) :
    Measurable fun r => ENNReal.ofReal (residual n r s)⁻¹ * H (lengths n r s) :=
  (residual_measurable n (measurable_const (a := s)) measurable_id).inv.ennreal_ofReal.mul
    (h (lengths_coords n measurable_const measurable_id))

theorem scale_positive {G : ℝ → ℝ≥0∞} (hs : 0 < s) (hG : Measurable G) :
    (∫⁻ u, G (s*u) ∂seg 1) =
      (ENNReal.ofReal s)⁻¹ * ∫⁻ x, G x ∂seg s := by
  have hm : Measurable (fun x => s*x) := by fun_prop
  have he : (fun x => s*x) ⁻¹' Ioc 0 s = Ioc 0 1 := by
    ext x
    simp only [mem_preimage, mem_Ioc, mul_pos_iff_of_pos_left hs,
      mul_le_iff_le_one_right hs]
  have h := Measure.restrict_map (μ := (volume : Measure ℝ)) hm
    (measurableSet_Ioc (a := 0) (b := s))
  rw [he, Real.map_volume_mul_left hs.ne', Measure.restrict_smul, abs_of_pos (inv_pos.mpr hs),
    ENNReal.ofReal_inv_of_pos hs] at h
  rw [← lintegral_map hG hm, seg, ← h, lintegral_smul_measure]
  rfl
theorem ordered_succ (n : ℕ) (s : ℝ) (h : Regular H) :
    ordered (n+1) s H =
    ∫⁻ u, ordered n (s-s*u) (fun l => H (s*u :: l)) ∂seg 1 := by
  have hm := ordered_measurable (n+1) s h
  rw [ordered, cube, lintegral_map hm measurable_push]
  refine (lintegral_prod _ (hm.comp measurable_push).aemeasurable).trans ?_
  apply lintegral_congr_ae
  filter_upwards [ae_interior 1] with u hu
  simp only [Function.comp_apply, ordered, residual, lengths, push, clip, max_eq_left hu.1.le, min_eq_left hu.2.le]

theorem cancel_head (n : ℕ) (s : ℝ) (H : List ℝ → ℝ≥0∞) {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal x * simplex n s (fun l => weighted H (x::l)) =
      simplex n s (weighted (fun l => H (x::l))) := by
  rw [← simplex_mul n s ENNReal.ofReal_ne_top]
  have h : ENNReal.ofReal x ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hx
  simp only [weighted, List.map_cons, List.prod_cons, mul_assoc,
    ENNReal.mul_inv_cancel_left h ENNReal.ofReal_ne_top]
  rfl


theorem factorial_ordered (n : ℕ) (hs : 0 < s) (h : Regular H) (hp : Symmetric H) :
    ((n+1).factorial : ℝ≥0∞) * ordered n s H = simplex n s (weighted H) := by
  induction n generalizing s H with
  | zero => simp [ordered, cube, simplex, weighted, residual, lengths, ENNReal.ofReal_inv_of_pos hs]
  | succ n ih =>
    let G := fun x => ENNReal.ofReal x * simplex n (s-x) (fun l => weighted H (x::l))
    have hm : Measurable G := measurable_id.ennreal_ofReal.mul
      (sections n s (regular_weighted h))
    have he : ((n+1).factorial : ℝ≥0∞) * ordered (n+1) s H =
        (ENNReal.ofReal s)⁻¹ * firstMoment (n+1) s (weighted H) := by
      rw [ordered_succ n s h, first_succ, ← scale_positive hs hm, ← lintegral_const_mul' _ _
        (ENNReal.natCast_ne_top _)]
      apply lintegral_congr_ae
      filter_upwards [ae_interior 1] with u hu
      rw [ih (sub_pos.mpr (mul_lt_of_lt_one_right hs hu.2)) (h.cons _) (hp.cons _)]
      exact (cancel_head n _ H (mul_pos hs hu.1)).symm
    rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, he, mul_left_comm,
      ← uniform_moment (n+1) s (regular_weighted h) (symmetric_weighted hp),
      ENNReal.inv_mul_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr hs) ENNReal.ofReal_ne_top]

theorem symmetrization (n : ℕ) (hs : 0 < s) (h : Regular H) (hp : Symmetric H) :
    ordered n s H = unordered n s H := by
  have hc : ((n+1).factorial : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n+1)
  rw [unordered, ← factorial_ordered n hs h hp, ENNReal.div_eq_inv_mul,
    ENNReal.inv_mul_cancel_left hc (ENNReal.natCast_ne_top _)]


def allLayers (s : ℝ) (H : List ℝ → ℝ≥0∞) := ∑' n, unordered n s H

theorem symmetrization_all (hs : 0 < s) (h : Regular H) (hp : Symmetric H) :
    (∫⁻ w : Sample, ENNReal.ofReal (residual w.1 w.2 s)⁻¹ *
      H (lengths w.1 w.2 s) ∂law) = allLayers s H := by
  have hm : Measurable (fun w : Sample => ENNReal.ofReal (residual w.1 w.2 s)⁻¹ *
      H (lengths w.1 w.2 s)) :=
    measurable_from_prod_countable_right fun n => ordered_measurable n s h
  rw [law, lintegral_sum_measure, allLayers]
  refine tsum_congr fun n => ?_
  rw [lintegral_map hm (show Measurable (Prod.mk n : Stream → Sample) from
    measurable_const.prodMk measurable_id)]
  exact symmetrization n hs h hp

theorem residual_nonneg (hs : 0 < s) (w : Sample) : 0 ≤ residual w.1 w.2 s := by
  suffices h : ∀ n r z, 0 ≤ z → 0 ≤ residual n r z from h _ _ _ hs.le
  intro n
  induction n with
  | zero => exact fun _ _ hz => hz
  | succ n ih =>
    exact fun _ _ hz => ih _ _ (sub_nonneg.mpr (mul_le_of_le_one_right hz (min_le_right _ _)))

def liftShape (s : ℝ) (F : List ℝ → ℝ) (w : Sample) :=
  (residual w.1 w.2 s)⁻¹ * F (lengths w.1 w.2 s)

def regularReal (F : List ℝ → ℝ) : Prop :=
  ∀ {α : Type} [MeasurableSpace α] {L : α → List ℝ}, Coordinates L →
    Measurable fun a => F (L a)

def symmetricReal (F : List ℝ → ℝ) : Prop :=
  ∀ {l k : List ℝ}, l.Perm k → F l = F k


def shapeIntegral (s : ℝ) (F : List ℝ → ℝ) :=
  (allLayers s (fun l => ENNReal.ofReal (F l))).toReal -
    (allLayers s (fun l => ENNReal.ofReal (- F l))).toReal

theorem signed_positive {F : List ℝ → ℝ} (hs : 0 < s) (h : regularReal F) (hp : symmetricReal F) :
    (∫⁻ w, ENNReal.ofReal (liftShape s F w) ∂law) =
      allLayers s (fun l => ENNReal.ofReal (F l)) := by
  rw [← symmetrization_all hs (fun {_} _ {_} hl => (h hl).ennreal_ofReal)
    (fun {l k} hj => congrArg ENNReal.ofReal (hp hj))]
  exact lintegral_congr fun w => ENNReal.ofReal_mul (inv_nonneg.mpr (residual_nonneg hs w))

theorem symmetrization_signed {F : List ℝ → ℝ} (hs : 0 < s) (h : regularReal F)
    (hp : symmetricReal F) (hi : Integrable (liftShape s F) law) :
    allLayers s (fun l => ENNReal.ofReal |F l|) < ∞ ∧
    shapeIntegral s F = ∫ w, liftShape s F w ∂law := by
  constructor
  · have he : liftShape s (fun l => |F l|) = fun w => |liftShape s F w| := by
      ext w
      simp only [liftShape, abs_mul, abs_of_nonneg (inv_nonneg.mpr (residual_nonneg hs w))]
    rw [← signed_positive (F := fun l => |F l|) hs (fun {_} _ {_} hl => continuous_abs.measurable.comp (h hl))
      (fun hj => congrArg abs (hp hj)), he]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => abs_nonneg _)).mp
      hi.abs.hasFiniteIntegral
  · have he : liftShape s (fun l => - F l) = fun w => - liftShape s F w := by
      ext w; simp [liftShape]
    rw [shapeIntegral, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
      signed_positive hs h hp, ← signed_positive (F := fun l => - F l) hs
        (fun {_} _ {_} hl => (h hl).neg) (fun hj => congrArg Neg.neg (hp hj)), he]

theorem regular_wave {α : Type} [MeasurableSpace α] {L : α → List ℝ} (hl : Coordinates L)
    {u : α → ℝ} (hu : Measurable u) : Measurable fun a => Wave.X (L a) (u a) := by
  unfold Wave.X
  induction hl generalizing u with
  | nil => exact hu.max measurable_const
  | cons hx _ ih =>
    simp only [Wave.diff]
    exact (ih hu).sub (ih (hu.sub hx))

theorem wave_lift {a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    liftShape s (fun l => Wave.X l a * Wave.X l b) =
      fun w => observe s w (stepClass s a) * observe s w (stepClass s b) := by
  ext w
  rw [step_observation hs ha, step_observation hs hb, div_mul_div_comm,
    ← sq, Real.sq_sqrt (residual_nonneg hs w), liftShape, div_eq_mul_inv, mul_comm]


theorem unordered_ramp_gram {a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    allLayers s (fun l => ENNReal.ofReal |Wave.X l a * Wave.X l b|) < ∞ ∧
    shapeIntegral s (fun l => Wave.X l a * Wave.X l b) = min (min s a) b := by
  have hi : Integrable (liftShape s (fun l => Wave.X l a * Wave.X l b)) law := by
    rw [wave_lift hs ha hb]
    exact (observation_mem hs _).integrable_mul (observation_mem hs _)
  have hm : regularReal (fun l => Wave.X l a * Wave.X l b) :=
    fun {_} _ {_} hl => (regular_wave hl measurable_const).mul (regular_wave hl measurable_const)
  have hp : symmetricReal (fun l => Wave.X l a * Wave.X l b) :=
    fun h => congrArg₂ (· * ·) (Wave.diff_perm Wave.ramp h a) (Wave.diff_perm Wave.ramp h b)
  have he := symmetrization_signed hs hm hp hi
  rw [wave_lift hs ha hb, step_gram hs ha hb] at he
  exact he

end SpectralChen.Shape
end
end

-- Energy.lean
section
noncomputable section
namespace SpectralChen


def response (s r : ℝ) : ℝ := 2 * r / (Real.sqrt (s ^ 2 + 10*r/3) + s)

theorem response_nonneg {s r : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r) :
    0 ≤ response s r := by
  have hs' : 0 < s := by linarith
  unfold response
  positivity

theorem response_eq {s r : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r) :
    s * response s r + response s r ^ 2 * (5/6) = r := by
  have hs' : 0 < s := by linarith
  have hsq := Real.sq_sqrt (show 0 ≤ s ^ 2 + 10*r/3 by positivity)
  have he : response s r = 2 * (3/10) * (Real.sqrt (s ^ 2 + 10*r/3) - s) := by
    unfold response
    apply (div_eq_iff (by positivity)).mpr
    linarith
  rw [he]
  linarith

theorem response_cost {s r : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r) :
    r / s ≤ response s r + response s r ^ 2 * (5/6) ∧
    response s r + response s r ^ 2 * (5/6) ≤ r := by
  have he := response_eq hs hr
  constructor
  · apply (div_le_iff₀ (show 0 < s by linarith)).mpr
    linarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (response s r))]
  · linarith [mul_nonneg (sub_nonneg.mpr hs) (response_nonneg hs hr)]

namespace WaveData

def F (w : WaveData) (m : ℕ) := w.A m * w.B m


def ratio (w : WaveData) (m : ℕ) :=
  if 3 ≤ m.primeFactorsList.length then max (w.B m / w.A m) 0 else 0

def h (w : WaveData) (m : ℕ) := response w.s (w.ratio m)
def G (w : WaveData) (m : ℕ) := w.A m ^ 2 * w.h m
def G₂ (w : WaveData) (m : ℕ) := w.A m ^ 2 * w.h m ^ 2 * (5/6)
def excess (w : WaveData) (m : ℕ) :=
  if 3 ≤ m.primeFactorsList.length then max (w.F m) 0 else 0

variable (w : WaveData) (m : ℕ)

theorem ratio_nonneg : 0 ≤ w.ratio m := by
  unfold ratio
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem scaled_ratio : w.A m ^ 2 * w.ratio m = w.excess m := by
  unfold ratio excess F
  split
  · rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero]
    by_cases hA : w.A m = 0
    · simp [hA]
    · congr 1
      field_simp
  · exact mul_zero _

theorem calibrated (hs : 1 ≤ w.s) : w.s * w.G m + w.G₂ m = w.excess m := by
  rw [← w.scaled_ratio m]
  unfold G G₂ h
  linarith only [congrArg (fun t => w.A m ^ 2 * t) (response_eq hs (w.ratio_nonneg m))]

theorem G_nonneg (hs : 1 ≤ w.s) : 0 ≤ w.G m :=
  mul_nonneg (sq_nonneg _) (response_nonneg hs (w.ratio_nonneg m))

theorem G₂_nonneg : 0 ≤ w.G₂ m := by
  unfold G₂
  positivity

theorem cost_le (hs : 1 ≤ w.s) : w.G m + w.G₂ m ≤ |w.F m| := by
  calc
    _ ≤ w.excess m := by
      rw [← w.calibrated m hs]
      exact add_le_add_left (le_mul_of_one_le_left (w.G_nonneg m hs) hs) _
    _ ≤ _ := by
      unfold excess
      split
      · exact max_le (le_abs_self _) (abs_nonneg _)
      · exact abs_nonneg _

end WaveData

open scoped Classical

def primeWeight (n : ℕ) : ℝ := if n.Prime then 1 else 0
def partnerWeight (n : ℕ) : ℝ := if Partner n then 1 else 0

namespace WaveData

def J (w : WaveData) (m : ℕ) :=
  if Partner m then w.b - w.F m else max (-w.F m) 0

theorem left_identity {m : ℕ} (w : WaveData) (hm : 1 < m) :
    w.b * partnerWeight m = w.F m - w.excess m + w.J m := by
  unfold excess J partnerWeight
  by_cases hp : Partner m
  · have hl : ¬3 ≤ m.primeFactorsList.length := by
      have := (partner_iff_length hm).mp hp
      omega
    rw [ite_eq_left hp, ite_eq_left hp, ite_eq_right hl]
    ring
  · have hl : 3 ≤ m.primeFactorsList.length := by
      have := mt (partner_iff_length hm).mpr hp
      omega
    rw [ite_eq_right hp, ite_eq_right hp, ite_eq_left hl]
    rcases le_total (w.F m) 0 with hf | hf
    · rw [max_eq_right hf, max_eq_left (neg_nonneg.mpr hf)]
      ring
    · rw [max_eq_left hf, max_eq_right (neg_nonpos.mpr hf)]
      ring

def energy (w : WaveData) (m y : ℕ) :=
  w.G m * (w.U y * w.V y) + w.G₂ m * w.U y ^ 2

def defect (w : WaveData) (m y : ℕ) := w.G m * (w.U y * (w.V y - w.U y))

def highCost (w : WaveData) (m y : ℕ) :=
  if 4 ≤ y.primeFactorsList.length then w.A m ^ 2 * w.V y ^ 2 else 0

def layer (w : WaveData) (i m y : ℕ) :=
  if y.primeFactorsList.length = i then w.energy m y else 0


def highSquare (w : WaveData) (m y : ℕ) :=
  if 4 ≤ y.primeFactorsList.length then
    (w.A m * w.h m * w.U y + 2 * (3/10) * (w.A m * w.V y)) ^ 2 * (5/6)
  else 0

theorem energy_split (w : WaveData) (m y : ℕ) :
    w.energy m y = (w.G m + w.G₂ m) * w.U y ^ 2 + w.defect m y := by
  unfold energy defect
  ring

theorem high_square (w : WaveData) (m y : ℕ) :
    w.highSquare m y = (if 4 ≤ y.primeFactorsList.length then w.energy m y else 0) +
      (3/10) * w.highCost m y := by
  unfold highSquare highCost energy G G₂
  split <;> ring

theorem high_nonneg (w : WaveData) (m y : ℕ) : 0 ≤ w.highSquare m y := by
  unfold highSquare
  split
  · positivity
  · exact le_rfl

end WaveData
namespace LocalBounds

variable {N : ℕ} {w : WaveData}

theorem prime_layer (hw : LocalBounds N w) (m : ℕ) {y : ℕ} (hy : y ∈ center N) :
    w.layer 1 m y = (3/20) * w.excess m * primeWeight y := by
  unfold WaveData.layer primeWeight
  simp only [← prime_iff_length]
  split
  · next hp =>
      rw [WaveData.energy, hw.primeV y hy hp, hw.primeU y hy hp, ← w.calibrated m hw.s_ge]
      ring
  · ring

theorem small_layer_nonneg (hw : LocalBounds N w) {i : ℕ} (hi : i ≤ 3)
    (m : ℕ) {y : ℕ} (hy : y ∈ center N) : 0 ≤ w.layer i m y := by
  unfold WaveData.layer
  split
  · next he =>
      exact add_nonneg
        (mul_nonneg (w.G_nonneg m hw.s_ge) (hw.low y hy (he.le.trans hi)))
        (mul_nonneg (w.G₂_nonneg m) (sq_nonneg _))
  · exact le_rfl

theorem left_nonneg (hw : LocalBounds N w) {m : ℕ} (hm : m ∈ center N) :
    0 ≤ w.J m * primeWeight (N-m) := by
  apply mul_nonneg
  · unfold WaveData.J
    split
    · next hp => exact sub_nonneg.mpr (hw.left m hm hp)
    · exact le_max_right _ _
  · unfold primeWeight
    split <;> norm_num

theorem projection (hw : LocalBounds N w) (hN : 5 ≤ N)
    (m : ℕ) {y : ℕ} (hy : y ∈ center N) :
    (3/20) * w.excess m * primeWeight y + w.layer 2 m y + w.layer 3 m y +
      w.highSquare m y = w.energy m y + (3/10) * w.highCost m y := by
  rw [← hw.prime_layer m hy, w.high_square]
  have hpos := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil y).mpr
    (center_gt_one hN hy))
  unfold WaveData.layer
  by_cases h : 4 ≤ y.primeFactorsList.length
  · simp [h, show y.primeFactorsList.length ≠ 1 by omega,
      show y.primeFactorsList.length ≠ 2 by omega, show y.primeFactorsList.length ≠ 3 by omega]
  · have h' : y.primeFactorsList.length = 1 ∨ y.primeFactorsList.length = 2 ∨
        y.primeFactorsList.length = 3 := by omega
    rcases h' with e | e | e <;> norm_num [e]

theorem pointwise_energy (hw : LocalBounds N w) (hN : 5 ≤ N)
    (m : ℕ) {y : ℕ} (hy : y ∈ center N) :
    (3/20) * w.excess m * primeWeight y ≤
      (w.G m + w.G₂ m) * w.U y ^ 2 + w.defect m y + (3/10) * w.highCost m y := by
  rw [← w.energy_split, ← hw.projection hN m hy]
  exact le_trans (le_trans (le_add_of_nonneg_right
    (hw.small_layer_nonneg (i := 2) (by decide) m hy))
    (le_add_of_nonneg_right (hw.small_layer_nonneg (i := 3) (by decide) m hy)))
    (le_add_of_nonneg_right (w.high_nonneg m y))

theorem pointwise_returns (hw : LocalBounds N w) (hN : 5 ≤ N) {m : ℕ}
    (hm : m ∈ center N) :
    w.b * (3/20) * (partnerWeight m * primeWeight (N-m)) =
      (3/20) * (w.F m * primeWeight (N-m)) -
      (w.G m + w.G₂ m) * w.U (N-m) ^ 2 - w.defect m (N-m) -
      (3/10) * w.highCost m (N-m) + w.layer 2 m (N-m) + w.layer 3 m (N-m) +
      w.highSquare m (N-m) + (3/20) * (w.J m * primeWeight (N-m)) := by
  have he := hw.projection hN m (reflect_center hm)
  rw [w.energy_split] at he
  have hl := congrArg (fun x => x * primeWeight (N-m))
    (w.left_identity (center_gt_one hN hm))
  linarith only [he, hl]

end LocalBounds
end SpectralChen
end
end
