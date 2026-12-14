import Conjectures.Goldbach.ZwsSpectral.EnergyGroup
import Conjectures.Goldbach.ZwsSpectral.ReflectedSumsGroup
import Conjectures.Goldbach.ZwsSpectral.DispersionScaleGroup
import Conjectures.Goldbach.ZwsSpectral.FixedMeshGroup
import Conjectures.Goldbach.ZwsSpectral.LargeSieveCharactersGroup
import Conjectures.Goldbach.ZwsSpectral.MellinExpansionGroup

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- IsometryCutoff.lean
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

-- ProofLink.lean
section
noncomputable section
namespace SpectralChen
open MeasureTheory
open Shape

def shapeSections : Sections where
  bSq j := sectionMean j (fun w => wave Wave.B w ^ 2)
  vSq j := sectionMean j (fun w => wave Wave.V w ^ 2)
  paid j := sectionMean j rowCost
  high j := sectionMean j longCost

def rowIntegral : ℝ := shapeIntegral 1 rowShape
def columnIntegral : ℝ := shapeIntegral 1 longShape

theorem shape_limits : ShapeLimits shapeSections Shape.K rowIntegral columnIntegral := by
  have hb := section_square mem_B
  rw [norm_B] at hb
  have hv := section_square mem_V
  rw [norm_V] at hv
  unfold rowIntegral columnIntegral
  rw [row_shape_integral,long_shape_integral]
  exact ⟨hb,hv,rowCost_tendsto,longCost_tendsto⟩

theorem transfer (h : CompactMoments shapeSections Shape.K) :
    FourLimits singularSeries reflectedWaves rowIntegral columnIntegral :=
  h.four shape_limits

theorem quantitative_of_compact (h : CompactMoments shapeSections Shape.K)
    (hB : rowIntegral ≤ 0.12762) (hM : columnIntegral ≤ 0.06926) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    (ROut N : ℝ) + singularSeries N * N / (90 * Real.log N ^ 2) <
      (R₁ N : ℝ) + R₂ N :=
  h.quantitative shape_limits hB hM

theorem ordinary_of_compact (h : CompactMoments shapeSections Shape.K)
    (hB : rowIntegral ≤ 0.12762) (hM : columnIntegral ≤ 0.06926) :
    EventuallyChen :=
  h.ordinary shape_limits hB hM

end SpectralChen
end
end

-- GraphTransfer.lean
section
noncomputable section
namespace SpectralChen.Matrix
open Wave Band Filter
open scoped Topology Classical

def restrictTo (i : ℕ) (f : Sample) : Sample :=
  fun N m => if compactRow i N m then f N m else 0

def primes : Sample := fun _ m => primeWeight m
def bTest (i : ℕ) := restrictTo i (fun N m => (reflectedWaves N).B m ^ 2)
def vTest (i : ℕ) := restrictTo i (fun N m => (reflectedWaves N).V m ^ 2)
def costTest (i : ℕ) := restrictTo i (fun N m =>
  (reflectedWaves N).G m + (reflectedWaves N).G₂ m)
def gTest (i : ℕ) := restrictTo i (fun N m => (reflectedWaves N).G m)
def highTest (i : ℕ) := restrictTo i (fun N m =>
  if 4 ≤ m.primeFactorsList.length then (reflectedWaves N).V m ^ 2 else 0)

lemma pair_eq {N : ℕ} {f g : ℕ → ℕ → ℝ}
    (h : ∀ m ∈ center N, ∀ y ∈ center N, f m y = g m y) :
    pairMean N (H N) f = pairMean N (H N) g := by
  unfold pairMean
  exact congrArg (· / H N) (Finset.sum_congr rfl fun m hm => h m hm _ (reflect_center hm))

theorem prime_eq :
    (fun N => (reflectedWaves N).crossPrime N (H N)) = bracket primes AB.weight := by
  funext N
  rw [bracket_swap]
  apply pair_eq
  intro m hm y _
  rw [(actual hm).1]
  rfl

theorem BU_eq : total WaveData.BU = bracket BB.weight UU.weight := by
  funext N
  apply pair_eq
  intro m hm y hy
  rw [(actual hm).2.2.2.2.1,(actual hy).2.2.1]
  rfl

theorem AU_eq : total WaveData.AU = bracket AA.weight UU.weight := by
  funext N
  apply pair_eq
  intro m hm y hy
  rw [(actual hm).2.2.2.1,(actual hy).2.2.1]
  rfl

theorem AV_eq : total WaveData.AV = bracket VV.weight AA.weight := by
  funext N
  rw [bracket_swap]
  apply pair_eq
  intro m hm y hy
  rw [(actual hm).2.2.2.1,(actual hy).2.2.2.2.2]
  rfl

theorem rowB_eq (i : ℕ) : rowMean WaveData.BU i = bracket (bTest i) UU.weight := by
  funext N
  apply pair_eq
  intro m _ y hy
  rw [(actual hy).2.2.1]
  simp [onRows,bTest,restrictTo,WaveData.BU,ite_mul]

theorem colV_eq (i : ℕ) : colMean WaveData.AV i = bracket (vTest i) AA.weight := by
  funext N
  rw [bracket_swap]
  apply pair_eq
  intro m hm y _
  rw [(actual hm).2.2.2.1]
  simp [onCols,vTest,restrictTo,WaveData.AV,mul_ite]

theorem rowCost_eq (i : ℕ) : rowMean WaveData.paid i = bracket (costTest i) UU.weight := by
  funext N
  apply pair_eq
  intro m _ y hy
  rw [(actual hy).2.2.1]
  simp [onRows,costTest,restrictTo,WaveData.paid,ite_mul]

theorem rowDefect_eq (i : ℕ) : rowMean WaveData.defect i =
    fun N => bracket (gTest i) UV.weight N - bracket (gTest i) UU.weight N := by
  funext N
  unfold bracket
  rw [← mean_sub]
  apply pair_eq
  intro m _ y hy
  simp only [onRows,gTest,restrictTo,WaveData.defect,(actual hy).2.1,(actual hy).2.2.1]
  split <;> ring

theorem colHigh_eq (i : ℕ) : colMean WaveData.highCost i = bracket (highTest i) AA.weight := by
  funext N
  rw [bracket_swap]
  apply pair_eq
  intro m hm y _
  rw [(actual hm).2.2.2.1]
  simp [onCols,highTest,restrictTo,WaveData.highCost,mul_ite]

structure KernelEstimates : Prop where
  ab : Mellin AB 1
  uv : Mellin UV 1
  uu : Mellin UU 1
  aa : Mellin AA 1
  bbuu : Tendsto (doubleKernel BB UU) evenInfinity (𝓝 (b/a))
  aauu : Tendsto (doubleKernel AA UU) evenInfinity (𝓝 1)
  vvaa : Tendsto (doubleKernel VV AA) evenInfinity (𝓝 Shape.K)

structure ProgressionEstimates : Prop where
  prime : Distribution primes 1
  bSq : ∀ i, Distribution (bTest i) (shapeSections.bSq i)
  vSq : ∀ i, Distribution (vTest i) (shapeSections.vSq i)
  cost : ∀ i, Distribution (costTest i) (shapeSections.paid i)
  high : ∀ i, Distribution (highTest i) (shapeSections.high i)
  linear : ∀ i, ∃ x, Distribution (gTest i) x

theorem compact (hk : KernelEstimates) (hd : ProgressionEstimates) :
    CompactMoments shapeSections Shape.K := by
  obtain ⟨hab,huv,huu,haa,_⟩ := sizes
  constructor
  · rw [prime_eq]
    simpa only [one_mul] using hd.prime.pair hab.le hk.ab
  · rw [BU_eq]
    exact (dispersion_of_size BB (by norm_num [size,BB,Cut.pB,Cut.linear,b,gap])).pair huu hk.bbuu
  · rw [AU_eq]
    exact (dispersion_of_size AA (by norm_num [size,AA,Cut.pA,Cut.linear,a])).pair huu hk.aauu
  · rw [AV_eq]
    exact (dispersion_of_size VV (by norm_num [size,VV,Cut.pV,e,gap])).pair haa hk.vvaa
  · intro i
    rw [rowB_eq]
    simpa only [mul_one] using (hd.bSq i).pair huu hk.uu
  · intro i
    rw [colV_eq]
    simpa only [mul_one] using (hd.vSq i).pair haa hk.aa
  · intro i
    rw [rowCost_eq]
    simpa only [mul_one] using (hd.cost i).pair huu hk.uu
  · intro i
    obtain ⟨x,hx⟩ := hd.linear i
    rw [rowDefect_eq]
    simpa only [sub_self] using (hx.pair huv.le hk.uv).sub (hx.pair huu hk.uu)
  · intro i
    rw [colHigh_eq]
    simpa only [mul_one] using (hd.high i).pair haa hk.aa

end SpectralChen.Matrix
end
end

-- SingleMeans.lean
section
noncomputable section
namespace SpectralChen.Matrix
open Filter Wave Band
open scoped Topology Classical

structure SingleKernels : Prop where
  aa : Tendsto (oneKernel AA) evenInfinity (𝓝 1)
  bb : Tendsto (oneKernel BB) evenInfinity (𝓝 (b/a))
  ab : Tendsto (oneKernel AB) evenInfinity (𝓝 1)
  uu : Tendsto (oneKernel UU) evenInfinity (𝓝 1)
  uv : Tendsto (oneKernel UV) evenInfinity (𝓝 1)
  vv : Tendsto (oneKernel VV) evenInfinity (𝓝 Shape.K)

def linearRow : Sample := fun N m => (reflectedWaves N).G m
def squareRow : Sample := fun N m => (reflectedWaves N).G₂ m
def paidRow : Sample := fun N m => linearRow N m + squareRow N m
def highColumn : Sample := fun N m => (reflectedWaves N).longColumn m

lemma mass_congr {f g : Sample} {N : ℕ}
    (h : ∀ m ∈ center N, f N m = g N m) : mass f N = mass g N := by
  rw [mass,mass,Finset.sum_congr rfl h]

lemma mass_monotone {N : ℕ} (hN : 1 < N) {f g : Sample}
    (h : ∀ m ∈ center N, f N m ≤ g N m) : mass f N ≤ mass g N :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (volume_pos hN).le

lemma mass_abs {N : ℕ} (hN : 1 < N) {f g : Sample}
    (h : ∀ m ∈ center N, |f N m| ≤ g N m) : |mass f N| ≤ mass g N := by
  rw [mass,mass,abs_div,abs_of_pos (volume_pos hN)]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum h)) (volume_pos hN).le

lemma mass_sub (f g : Sample) (N : ℕ) :
    mass (fun k m => f k m - g k m) N = mass f N - mass g N := by
  simp only [mass,Finset.sum_sub_distrib,sub_div]

lemma mass_add (f g : Sample) (N : ℕ) :
    mass (fun k m => f k m + g k m) N = mass f N + mass g N := by
  simp only [mass,Finset.sum_add_distrib,add_div]

lemma mass_mul (x : ℝ) (f : Sample) (N : ℕ) :
    mass (fun k m => x * f k m) N = x * mass f N := by
  simp only [mass,← Finset.mul_sum,mul_div_assoc]

lemma paid_pos (N m : ℕ) : 0 ≤ paidRow N m := add_nonneg ((reflectedWaves N).G_nonneg m ratio_ge) ((reflectedWaves N).G₂_nonneg m)

lemma paid_tail {N : ℕ} (hN : 1 < N) (i : ℕ) {t : ℝ} (ht : 0 < t) :
    2*t*|mass paidRow N - mass (costTest i) N| ≤
      mass BB.weight N - mass (bTest i) N + t^2 * mass AA.weight N := by
  rw [← mass_sub, ← abs_of_pos (show 0 < 2*t by positivity),← abs_mul,
    ← mass_mul,← mass_sub,← mass_mul,← mass_add]
  apply mass_abs hN
  intro m hm
  have ha := (actual hm).2.2.2.1
  have hb := (actual hm).2.2.2.2.1
  have he : costTest i N m = if compactRow i N m then paidRow N m else 0 := rfl
  by_cases hi : compactRow i N m
  · simp only [he,hi,ite_true,sub_self,mul_zero,abs_zero,ha,hb,bTest,restrictTo,zero_add]
    positivity
  · simp only [he,hi,ite_false,sub_zero,ha,hb,bTest,restrictTo,abs_mul,
      abs_of_nonneg (paid_pos N m),abs_of_pos (show 0 < 2*t by positivity)]
    let w := reflectedWaves N
    have hu : paidRow N m ≤ |w.A m| * |w.B m| := by
      rw [← abs_mul]
      exact w.cost_le m ratio_ge
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*t)).trans ?_
    have hx := sq_nonneg (|w.B m| - t*|w.A m|)
    rw [sub_sq, mul_pow, sq_abs, sq_abs] at hx
    change 2*t*(|w.A m| * |w.B m|) ≤ w.B m ^ 2 + t ^ 2 * w.A m ^ 2
    linarith only [hx]

lemma high_tail {N : ℕ} (hN : 1 < N) (i : ℕ) :
    |mass highColumn N - mass (highTest i) N| ≤ mass VV.weight N - mass (vTest i) N := by
  rw [← mass_sub,← mass_sub]
  apply mass_abs hN
  intro m hm
  simp only [highColumn,WaveData.longColumn,highTest,vTest,restrictTo,(actual hm).2.2.2.2.2]
  by_cases hi : compactRow i N m
  · simp [hi]
  · simp only [hi,ite_false,sub_zero]
    split
    · exact (abs_of_nonneg (sq_nonneg _)).le
    · rw [abs_zero]
      exact sq_nonneg _

theorem SingleKernels.massA (h : SingleKernels) :
    Tendsto (mass AA.weight) evenInfinity (𝓝 1) :=
  mass_of_kernel (by norm_num [size,AA,Cut.pA,Cut.linear,a]) h.aa

theorem SingleKernels.massF (h : SingleKernels) :
    Tendsto (mass AB.weight) evenInfinity (𝓝 1) :=
  mass_of_kernel (by rw [sizes.1]; norm_num [gap]) h.ab

theorem SingleKernels.massU (h : SingleKernels) :
    Tendsto (mass UU.weight) evenInfinity (𝓝 1) :=
  mass_of_kernel (sizes.2.2.1.trans (by norm_num [gap])) h.uu

theorem SingleKernels.massUV (h : SingleKernels) :
    Tendsto (mass UV.weight) evenInfinity (𝓝 1) :=
  mass_of_kernel (by rw [sizes.2.1]; norm_num [gap]) h.uv

theorem SingleKernels.paid (h : SingleKernels) (hd : ProgressionEstimates) :
    Tendsto (mass paidRow) evenInfinity (𝓝 rowIntegral) := by
  have hb := mass_of_kernel (b := BB)
    (by norm_num [size,BB,Cut.pB,Cut.linear,b,gap]) h.bb
  refine exhaust_tendsto hb h.massA (fun i => (hd.bSq i).principal)
    shape_limits.bSq (fun i => (hd.cost i).principal) shape_limits.paid ?_
  intro t ht
  refine ⟨1,fun i => ?_⟩
  filter_upwards [eventually_even_ge 2] with N hN
  rw [one_mul]
  exact paid_tail hN i ht

theorem SingleKernels.high (h : SingleKernels) (hd : ProgressionEstimates) :
    Tendsto (mass highColumn) evenInfinity (𝓝 columnIntegral) := by
  have hv := mass_of_kernel (b := VV) (by norm_num [size,VV,Cut.pV,e,gap]) h.vv
  refine exhaust_nonneg hv (fun i => (hd.vSq i).principal)
    shape_limits.vSq (fun i => (hd.high i).principal) shape_limits.high ?_
  intro i
  exact (eventually_even_ge 2).mono fun N hN => high_tail hN i

def margin := 3/20 - rowIntegral - 3/10 * columnIntegral

def independent (N : ℕ) :=
  3/20 * mass AB.weight N * mass primes N -
   mass linearRow N * mass UV.weight N -
   mass squareRow N * mass UU.weight N -
   3/10 * mass AA.weight N * mass highColumn N

theorem SingleKernels.independent_limit (h : SingleKernels) (hd : ProgressionEstimates) :
    Tendsto independent evenInfinity (𝓝 margin) := by
  have hpu := h.paid hd
  have hpr := hd.prime.principal
  have he : Tendsto (fun N => mass linearRow N *
      (mass UV.weight N - mass UU.weight N)) evenInfinity (𝓝 0) := by
    refine bounded_zero (v := fun N => mass paidRow N *
        |mass UV.weight N - mass UU.weight N|)
      (by simpa using hpu.mul (h.massUV.sub h.massU).abs) ?_
    filter_upwards [eventually_even_ge 2] with N hN
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply mass_abs hN
    intro m _
    rw [linearRow,abs_of_nonneg ((reflectedWaves N).G_nonneg m ratio_ge)]
    exact le_add_of_nonneg_right ((reflectedWaves N).G₂_nonneg m)
  have ht := ((((h.massF.const_mul (3/20)).mul hpr).sub
    (hpu.mul h.massU)).sub he).sub ((h.massA.const_mul (3/10)).mul (h.high hd))
  simp only [mul_one,sub_zero] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro N
  have hp : mass paidRow N = mass linearRow N + mass squareRow N := mass_add _ _ _
  simp only [independent,hp]
  ring

end SpectralChen.Matrix
end
end

-- MellinBridge.lean
section
noncomputable section
namespace SpectralChen.Mellin
open SpectralChen.Matrix Filter
open scoped Topology

variable {b c : Band} {f g u v : ℝ → ℂ} {N : ℕ} {m k : ℝ}

lemma Realizes.kernel_eq (h : Realizes b f g) (hn : 1 < N) :
    (kernel b N:ℂ) = (Real.log N:ℂ) * I₁ f g N / singularSeries N := by
  rw [h.I₁_eq hn,kernel,density,Complex.ofReal_div,Complex.ofReal_div]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

lemma Realizes.slice_eq (h : Realizes b f g) (r : ℕ → ℕ) (hn : 1 < N) (he : 2 ∣ N)
    (hr : Squarefree (r N)) (hc : (r N).Coprime N) :
    (slice b r N:ℂ) = (Real.log N:ℂ) * IStar f g N (r N) / singularSeries N := by
  rw [h.IStar_eq hn he hr hc,slice,density,Complex.ofReal_div,Complex.ofReal_div]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

lemma Realizes.one_eq (h : Realizes b f g) (hn : 1 < N) :
    (oneKernel b N:ℂ) = (Real.log N:ℂ) * I₀ f g N := by
  rw [h.I₀_eq hn,oneKernel,volume]
  push_cast
  simp only [Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

lemma Realizes.double_eq (h : Realizes b f g) (j : Realizes c u v) (hn : 1 < N) :
    (doubleKernel b c N:ℂ) = (Real.log N:ℂ)^2 * I₂ f g u v N / singularSeries N := by
  rw [h.I₂_eq j hn,doubleKernel,Matrix.response,H,scale]
  unfold longPrincipal expected
  push_cast
  simp only [Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun d _ => ?_
  split
  · push_cast
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  · simp

private lemma even_top : Tendsto (fun N : ℕ => N) evenInfinity atTop :=
  tendsto_id.mono_left inf_le_left

private lemma even_two : ∀ᶠ N in evenInfinity, 2 ∣ N :=
  eventually_even_iff.mpr ⟨0,fun _ _ h => even_iff_two_dvd.mp h⟩

local instance : evenInfinity.IsCountablyGenerated := by unfold evenInfinity; infer_instance

theorem Realizes.single (h : Realizes b f g) (hp : Pair f g (m:ℂ)) :
    Tendsto (oneKernel b) evenInfinity (𝓝 m) := by
  rcases eq_or_neBot evenInfinity with he|he
  · rw [he]; exact tendsto_bot
  apply tendsto_ofReal_iff.mp
  apply (I₀_limit h.first.toDecay h.second.toDecay hp even_top).congr'
  filter_upwards [eventually_even_ge 2] with N hn
  exact (h.one_eq hn).symm

theorem Realizes.double (h : Realizes b f g) (j : Realizes c u v) (hp : Pair f g (m:ℂ))
    (hq : Pair u v (k:ℂ)) :
    Tendsto (doubleKernel b c) evenInfinity (𝓝 (m*k)) := by
  rcases eq_or_neBot evenInfinity with he|he
  · rw [he]; exact tendsto_bot
  apply tendsto_ofReal_iff.mp
  rw [Complex.ofReal_mul]
  apply (I₂_limit h.first.toDecay h.second.toDecay j.first.toDecay j.second.toDecay
    hp hq even_top even_two).congr'
  filter_upwards [eventually_even_ge 2] with N hn
  exact (h.double_eq j hn).symm

theorem Realizes.mellin (h : Realizes b f g) (hp : Pair f g (m:ℂ)) :
    Matrix.Mellin b m := by
  constructor
  · rcases eq_or_neBot evenInfinity with he|he
    · rw [he]; exact tendsto_bot
    apply tendsto_ofReal_iff.mp
    apply (I₁_limit h.first.toDecay h.second.toDecay hp even_top even_two).congr'
    filter_upwards [eventually_even_ge 2] with N hn
    exact (h.kernel_eq hn).symm
  intro r hr
  let S : Set ℕ := {N | Squarefree (r N) ∧ (r N).Coprime N}
  let l := evenInfinity ⊓ principal S
  have ht : Tendsto (slice b r) l (𝓝 0) := by
    rcases eq_or_neBot l with he|he
    · rw [he]; exact tendsto_bot
    have hl : l ≤ evenInfinity := inf_le_left
    have hs : ∀ᶠ i in l, 2 ∣ i ∧ Squarefree (r i) ∧ (r i).Coprime i :=
      (even_two.filter_mono hl).and (eventually_inf_principal.mpr
        (Eventually.of_forall fun _ hi => hi))
    apply tendsto_ofReal_iff.mp
    rw [Complex.ofReal_zero]
    apply (IStar_limit h.first.toDecay h.second.toDecay (even_top.mono_left hl)
      (hr.mono_left hl) hs).congr'
    filter_upwards [(eventually_even_ge 2).filter_mono hl,hs] with N hn he'
    exact (h.slice_eq r hn he'.1 he'.2.1 he'.2.2).symm
  intro U hU
  have hv : ∀ᶠ N in evenInfinity, N ∈ S → slice b r N ∈ U :=
    eventually_inf_principal.mp (ht.eventually hU)
  change ∀ᶠ N in evenInfinity, slice b r N ∈ U
  filter_upwards [hv] with N hh
  by_cases hS : N ∈ S
  · exact hh hS
  have hz : slice b r N = 0 := by
    unfold slice
    rw [Finset.sum_eq_zero,zero_div]
    intro q hq
    obtain ⟨_,hs,hc,_⟩ := Band.mem.mp hq
    split
    · next hd => exact (hS ⟨hs.squarefree_of_dvd hd,hc.of_dvd_left hd⟩).elim
    · rfl
  change slice b r N ∈ U
  rw [hz]
  exact mem_of_mem_nhds hU

open Band

theorem realizesAA : Realizes AA hatA hatA :=
  ⟨transformA,transformA,by have := sizes; linarith⟩
theorem realizesAB : Realizes AB hatA hatB :=
  ⟨transformA,transformB,by have := sizes; linarith⟩
theorem realizesBB : Realizes BB hatB hatB :=
  ⟨transformB,transformB,by have := sizes; linarith⟩
theorem realizesUU : Realizes UU hatU hatU :=
  ⟨transformU,transformU,by have := sizes; linarith⟩
theorem realizesUV : Realizes UV hatU hatV :=
  ⟨transformU,transformV,by have := sizes; linarith⟩
theorem realizesVV : Realizes VV hatV hatV :=
  ⟨transformV,transformV,by have := sizes; linarith⟩

theorem singleKernels : SingleKernels :=
  ⟨realizesAA.single (by simpa using pairAA),realizesBB.single pairBB,
   realizesAB.single (by simpa using pairAB),realizesUU.single (by simpa using pairUU),
   realizesUV.single (by simpa using pairUV),realizesVV.single pairVV⟩

theorem kernelEstimates : KernelEstimates := by
  have aa : Pair hatA hatA ((1:ℝ):ℂ) := by simpa using pairAA
  have uu : Pair hatU hatU ((1:ℝ):ℂ) := by simpa using pairUU
  exact ⟨realizesAB.mellin (by simpa using pairAB),realizesUV.mellin (by simpa using pairUV),
    realizesUU.mellin uu,realizesAA.mellin aa,
    by simpa using realizesBB.double realizesUU pairBB uu,
    by simpa using realizesAA.double realizesUU aa uu,
    by simpa using realizesVV.double realizesAA pairVV aa⟩

end SpectralChen.Mellin
end
end
