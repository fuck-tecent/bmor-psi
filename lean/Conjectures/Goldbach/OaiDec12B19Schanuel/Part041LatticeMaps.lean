import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part036Transfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part038Existence

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.DimensionRatio
section

/-!
# Comparable scales

Cell-level volume and call quantities are normalized by register dimension.
`ComparableDims` will ensure that the two dimension normalizations along an arrow are
compatible; knowing this in both directions allows us to reflect as well
as preserve equality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Filter Topology

variable {ι : Type}

/-- Growth parameter underlying the thermal data. -/
abbrev ThermalScale.pace (w : ThermalScale ι) : Pace ι := ⟨w.U, w.eps, w.eps_pos, w.eps_lim⟩

/-- Mutual comparability of register sizes in the ultrafilter. -/
structure ComparableDims (w : ThermalScale ι) (X Y : Reg ι) : Prop where
  fits : w.pace.Fits X.bulk Y.bulk
  back : w.pace.Fits Y.bulk X.bulk

namespace ComparableDims

variable {w : ThermalScale ι} {X Y Z T : Reg ι}

lemma refl (X : Reg ι) : ComparableDims w X X := ⟨Pace.fits_refl .., Pace.fits_refl ..⟩

lemma symm (h : ComparableDims w X Y) : ComparableDims w Y X := ⟨h.back, h.fits⟩

lemma trans (h : ComparableDims w X Y) (k : ComparableDims w Y Z) : ComparableDims w X Z :=
  ⟨h.fits.trans k.fits, k.back.trans h.back⟩

lemma of_tendsto {r : ℝ} (hr : 0 < r)
    (h : Tendsto (fun i => X.dim i / Y.dim i) w.U (𝓝 r)) : ComparableDims w X Y := by
  refine ⟨⟨_, h⟩, r⁻¹, ?_⟩
  simpa using h.inv₀ hr.ne'

lemma of_mul {r : ℝ} (hr : 0 < r)
    (h : ∀ i, X.dim i = r * Y.dim i) : ComparableDims w X Y :=
  of_tendsto hr <| tendsto_const_nhds.congr fun i => ((div_eq_iff (Y.dim_pos i).ne').mpr (h i)).symm

lemma of_dim (h : ∀ i, X.dim i = Y.dim i) : ComparableDims w X Y :=
  of_mul one_pos fun i => by rw [h, one_mul]

lemma of_equiv (e : ∀ i, X i ≃ Y i) : ComparableDims w X Y :=
  of_dim fun i => congrArg _ (Fintype.card_congr (e i))

lemma limit (h : ComparableDims w X Y) :
    Tendsto (fun i => X.dim i / Y.dim i) w.U (𝓝 (w.pace.ratio X.bulk Y.bulk)) :=
  h.fits.limit

lemma ratio_pos (h : ComparableDims w X Y) : 0 < w.pace.ratio X.bulk Y.bulk :=
  h.fits.ratio_pos h.back

lemma prod (h : ComparableDims w X Y) (k : ComparableDims w Z T) : ComparableDims w (X.prod Z) (Y.prod T) := by
  constructor <;> rw [Reg.bulk_prod, Reg.bulk_prod]
  · exact h.fits.mul k.fits
  · exact h.back.mul k.back

lemma const_left (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (X : Reg ι) :
    ComparableDims w ((Reg.const _ A).prod X) X :=
  of_mul (Nat.cast_pos.mpr (Fintype.card_pos (α := A))) fun _ => Frame.dim_prod ..

lemma const_right (X : Reg ι) (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] :
    ComparableDims w (X.prod (.const _ A)) X :=
  (of_equiv (fun _ => Equiv.prodComm _ A)).trans (const_left A X)

lemma sums (h : ComparableDims w X Z) (k : ComparableDims w Y Z) : ComparableDims w (X.sum Y) Z :=
  of_tendsto (add_pos h.ratio_pos k.ratio_pos) <| (h.limit.add k.limit).congr fun _ => by
    simp only [Frame.dim_sum, add_div]

lemma left (h : ComparableDims w X Y) : ComparableDims w X (X.sum Y) :=
  ((refl _).sums h.symm).symm

lemma right (h : ComparableDims w X Y) : ComparableDims w Y (X.sum Y) :=
  (h.sums (refl _)).symm

private lemma fits_sum (h : ComparableDims w X Y) (k : ComparableDims w Z T) :
    w.pace.Fits (X.sum Z).bulk (Y.sum T).bulk := by
  let r := max (w.pace.ratio X.bulk Y.bulk) (w.pace.ratio Z.bulk T.bulk) + 1
  have hr := lt_add_one (max (w.pace.ratio X.bulk Y.bulk) (w.pace.ratio Z.bulk T.bulk))
  apply Pace.fits_of_bound (C := r)
  filter_upwards [h.limit.eventually (ge_mem_nhds ((le_max_left ..).trans_lt hr)),
    k.limit.eventually (ge_mem_nhds ((le_max_right ..).trans_lt hr))] with i hi hi'
  rw [div_le_iff₀ ((Y.sum T).bulk.pos i)]
  simp only [Reg.bulk_apply, Reg.sum, Frame.dim_sum, mul_add]
  exact add_le_add ((div_le_iff₀ (Y.dim_pos i)).mp hi) ((div_le_iff₀ (T.dim_pos i)).mp hi')

lemma sum (h : ComparableDims w X Y) (k : ComparableDims w Z T) : ComparableDims w (X.sum Z) (Y.sum T) :=
  ⟨fits_sum h k, fits_sum h.symm k.symm⟩

end ComparableDims

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.NormBound
section

/-!
# Asymptotic bound on matrix norm

`Fare w M r`: the matrix family M costs at most r at temperature of w.
This concerns **only** operator norm: we are measuring here what happens
at the hub/origin. In particular this is unrelated to any complexity
cost needed to implement M across sites.

`Fare w M 0` is definitionally `MatrixIso.Tight w.U w.temp M`.
Cf. also `MovingFlags.Germ` for growth regimes on scalar germs.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Filter Topology Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type}

/-- Scalar version; one-sided! -/
def Toll (w : ThermalScale ι) (f : ι → ℝ) (r : ℝ) : Prop :=
  ∀ s : ℝ, r < s → ∀ᶠ i in w.U, f i ≤ Real.exp (s / w.temp i)

/-- A bound on cost in operator norm. -/
def Fare (w : ThermalScale ι) {X Y : ι → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)]
    (M : ∀ i, Matrix (Y i) (X i) ℂ) (r : ℝ) : Prop :=
  Toll w (fun i => ‖M i‖) r

variable {w : ThermalScale ι} {r s : ℝ}

namespace Toll

variable {f g : ι → ℝ}

lemma mono (h : Toll w f r) (e : r ≤ s) : Toll w f s :=
  fun _ ht => h _ (e.trans_lt ht)

lemma of_gt (h : ∀ s : ℝ, r < s → Toll w f s) : Toll w f r := by
  intro t ht
  obtain ⟨s,hs,hst⟩ := exists_between ht
  exact h s hs t hst

lemma of_eventually_le (h : Toll w f r) (e : ∀ᶠ i in w.U, g i ≤ f i) : Toll w g r := by
  intro s hs
  filter_upwards [h s hs, e] with i hi hi'
  exact hi'.trans hi

lemma of_le (h : Toll w f r) (e : ∀ i, g i ≤ f i) : Toll w g r :=
  h.of_eventually_le (.of_forall e)

lemma of_bound (h : ∀ᶠ i in w.U, f i ≤ Real.exp (r / w.temp i)) : Toll w f r := by
  intro s hs
  filter_upwards [h] with i hi
  exact hi.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hs.le (w.temp_pos i).le))

lemma exp (r : ℝ) : Toll w (fun i => Real.exp (r / w.temp i)) r :=
  of_bound (.of_forall fun _ => le_rfl)

lemma zero : Toll w (fun _ => 0) r :=
  (exp r).of_le fun _ => (Real.exp_pos _).le

lemma const (c : ℝ) : Toll w (fun _ => c) 0 := by
  intro s hs
  have ht : Tendsto w.temp w.U (𝓝 0) :=
    squeeze_zero (fun i => (w.temp_pos i).le) w.temp_le w.eps_lim
  have hc := ht.const_mul c
  rw [mul_zero] at hc
  filter_upwards [hc.eventually (ge_mem_nhds hs)] with i hi
  exact ((le_div_iff₀ (w.temp_pos i)).mpr hi).trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _))

lemma mul (h : Toll w f r) (k : Toll w g s) (hg : ∀ i, 0 ≤ g i) :
    Toll w (fun i => f i * g i) (r+s) := by
  intro t ht
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_sub_iff_add_lt.mpr ht)
  filter_upwards [h x hx, k (t - x) (by linarith)] with i hi hj
  exact (mul_le_mul hi hj (hg i) (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add, ← add_div, add_sub_cancel])

lemma max (h : Toll w f r) (k : Toll w g r) :
    Toll w (fun i => max (f i) (g i)) r := by
  intro s hs
  filter_upwards [h s hs, k s hs] with i hi hj
  exact max_le hi hj

lemma add (h : Toll w f r) (k : Toll w g r) : Toll w (fun i => f i + g i) r := by
  have h' := (h.max k).mul (const 2) fun _ => zero_le_two
  rw [add_zero] at h'
  apply h'.of_le
  intro i
  rw [mul_two]
  exact add_le_add (le_max_left ..) (le_max_right ..)

lemma of_mild_log (h : w.pace.Mild (fun i => Real.log (f i))) : Toll w f 0 := by
  intro s hs
  have h' : ∀ᶠ i in w.U, w.eps i * Real.log (f i) ≤ s := by
    simpa using h 1 one_pos s hs
  filter_upwards [h'] with i hi
  rcases le_or_gt (f i) 0 with hi'|hi'
  · exact hi'.trans (Real.exp_pos _).le
  rw [← Real.log_le_iff_le_exp hi']
  rw [mul_comm] at hi
  exact ((le_div_iff₀ (w.eps_pos i)).mpr hi).trans
    (div_le_div_of_nonneg_left hs.le (w.temp_pos i) (w.temp_le i))

lemma nonneg (h : Toll w (fun _ => 1) r) : 0 ≤ r := by
  by_contra! hr
  obtain ⟨s,hs,hs'⟩ := exists_between hr
  obtain ⟨i,hi⟩ := (h _ hs).exists
  exact (div_neg_of_neg_of_pos hs' (w.temp_pos i)).not_ge (Real.one_le_exp_iff.mp hi)

end Toll

lemma fare_zero_iff {X Y : Frame ι} (M : Mats Y X) :
    Fare w M 0 ↔ MatrixIso.Tight w.U w.temp M :=
  Iff.rfl

namespace Fare

variable {X Y Z T : ι → Type}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, Fintype (Z i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (X i)]
  {M N : ∀ i, Matrix (Y i) (X i) ℂ}

lemma toll (h : Fare w M r) : Toll w (fun i => ‖M i‖) r := h

lemma of_toll (h : Toll w (fun i => ‖M i‖) r) : Fare w M r := h

lemma mono (h : Fare w M r) (e : r ≤ s) : Fare w M s := h.toll.mono e

lemma of_gt (h : ∀ s : ℝ, r < s → Fare w M s) : Fare w M r := Toll.of_gt h

lemma congr (h : Fare w M r) (e : ∀ᶠ i in w.U, M i = N i) : Fare w N r :=
  h.toll.of_eventually_le (e.mono fun _ hi => by rw [hi])

lemma of_bound (h : ∀ᶠ i in w.U, ‖M i‖ ≤ Real.exp (r / w.temp i)) : Fare w M r :=
  Toll.of_bound h

lemma of_bdd {C : ℝ} (h : ∀ᶠ i in w.U, ‖M i‖ ≤ C) : Fare w M 0 :=
  (Toll.const C).of_eventually_le h

lemma zero : Fare w (fun i => (0 : Matrix (Y i) (X i) ℂ)) r :=
  of_bound (.of_forall fun _ => by rw [norm_zero]; exact (Real.exp_pos _).le)

lemma one : Fare w (fun i => (1 : Matrix (X i) (X i) ℂ)) 0 :=
  of_bdd (.of_forall fun _ => l2_opNorm_one_le)

lemma one_nonneg [∀ i, Nonempty (X i)] (h : Fare w (fun i => (1 : Matrix (X i) (X i) ℂ)) r) :
    0 ≤ r :=
  Toll.nonneg (w := w) (h.toll.of_le fun _ => norm_one.ge)

lemma add (h : Fare w M r) (k : Fare w N r) : Fare w (fun i => M i + N i) r :=
  (h.toll.add k.toll).of_le fun _ => norm_add_le ..

lemma neg (h : Fare w M r) : Fare w (fun i => -M i) r :=
  h.toll.of_le fun _ => (norm_neg _).le

lemma sub (h : Fare w M r) (k : Fare w N r) : Fare w (fun i => M i - N i) r := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma smul (h : Fare w M r) {c : ι → ℂ} (k : Toll w (fun i => ‖c i‖) s) :
    Fare w (fun i => c i • M i) (s+r) :=
  (k.mul h.toll (fun _ => norm_nonneg _)).of_le fun _ => norm_smul_le ..

lemma fromRows (h : Fare w M r)
    {P : ∀ i, Matrix (Z i) (X i) ℂ} (k : Fare w P r) :
    Fare w (fun i => fromRows (M i) (P i)) r :=
  (h.toll.add k.toll).of_le fun _ => l2_opNorm_fromRows ..

section
variable [∀ i, DecidableEq (Z i)]

lemma mul (h : Fare w M r) {P : ∀ i, Matrix (X i) (Z i) ℂ} (k : Fare w P s) :
    Fare w (fun i => M i * P i) (r+s) :=
  (h.toll.mul k.toll (fun _ => norm_nonneg _)).of_le fun _ => l2_opNorm_mul ..

lemma kron (h : Fare w M r) {P : ∀ i, Matrix (T i) (Z i) ℂ} (k : Fare w P s) :
    Fare w (fun i => M i ⊗ₖ P i) (r+s) :=
  (h.toll.mul k.toll (fun _ => norm_nonneg _)).of_le fun _ => l2_opNorm_kronecker_le ..

lemma fromCols (h : Fare w M r) {P : ∀ i, Matrix (Y i) (Z i) ℂ} (k : Fare w P r) :
    Fare w (fun i => fromCols (M i) (P i)) r :=
  (h.toll.add k.toll).of_le fun _ => l2_opNorm_fromCols ..

lemma fromBlocks {B : ∀ i, Matrix (Y i) (Z i) ℂ}
    {C : ∀ i, Matrix (T i) (X i) ℂ} {D : ∀ i, Matrix (T i) (Z i) ℂ}
    (h : Fare w M r) (k : Fare w B r) (l : Fare w C r) (m : Fare w D r) :
    Fare w (fun i => fromBlocks (M i) (B i) (C i) (D i)) r :=
  ((h.toll.add k.toll).add (l.toll.add m.toll)).of_le fun _ => l2_opNorm_fromBlocks ..

lemma submatrix {f : ∀ i, T i → Y i} {g : ∀ i, Z i → X i}
    (h : Fare w M r) (hf : ∀ i, Function.Injective (f i))
    (hg : ∀ i, Function.Injective (g i)) :
    Fare w (fun i => (M i).submatrix (f i) (g i)) r :=
  h.toll.of_le fun i => l2_opNorm_submatrix_le (hf i) (hg i) _

lemma reindex (h : Fare w M r) (e : ∀ i, Y i ≃ T i) (f : ∀ i, X i ≃ Z i) :
    Fare w (fun i => Matrix.reindex (e i) (f i) (M i)) r :=
  h.toll.of_le fun _ => (l2_opNorm_reindex ..).le

end

lemma isometry (h : ∀ i, (M i)ᴴ * M i = 1) : Fare w M 0 :=
  of_bdd (C := 1) (.of_forall fun i => by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, sq, ← l2_opNorm_conjTranspose_mul_self,
      h, one_pow]
    exact l2_opNorm_one_le)

variable [∀ i, DecidableEq (Y i)]

lemma conjTranspose (h : Fare w M r) : Fare w (fun i => (M i)ᴴ) r :=
  h.toll.of_le fun _ => (l2_opNorm_conjTranspose _).le

lemma orth (h : ∀ i, M i * (M i)ᴴ = 1) : Fare w M 0 := by
  have k : Fare w (fun i => (M i)ᴴ) 0 := isometry fun i => by simpa using h i
  simpa using k.conjTranspose

end Fare

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.ThermalScale
section

/-!
# Temperature and growth scales
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type}

/-- Temperature and growth scales of a presentation. -/
abbrev Env.thermalScale (W : Env ι) : ThermalScale ι where
  U := W.U
  temp := W.t
  eps := W.eps
  eps_pos := W.eps_pos
  eps_lim := W.eps_zero
  temp_le := W.t_le
  temp_pos := W.t_pos

instance : CoeOut (Env ι) (ThermalScale ι) := ⟨Env.thermalScale⟩

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Lattice
section

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

variable {ι : Type}

/-- The price, temperature and hub direction of a presentation, at index i. -/
abbrev Env.bell (W : Env ι) (i : ι) : VolumeData := ⟨W.t i, W.price i, W.side i⟩

/-- Total volume of a single presentation. -/
def PP.total {X : Type} [Fintype X] (p : PP X) (b : VolumeData) :=
  p.gen.total b - p.cond.total b

/-- Intensive volume, normalized per coordinate (0 on empty registers). -/
def PP.vol {X : Type} [Fintype X] (p : PP X) (b : VolumeData) :=
  p.total b / Fintype.card X

/-- Finite volume laws. -/
class Totals : Prop where
  pp (b : VolumeData) {X : Type} [Fintype X] (g : Gen X) :
    g.pp.total b = g.total b
  empty (b : VolumeData) {X : Type} [Fintype X] [IsEmpty X] (p : PP X) :
    p.total b = 0
  wire (b : VolumeData) (y : ℝ) (X : Type) [Fintype X] [Nonempty X] :
    (PP.wire y X).total b = 0
  reindex (b : VolumeData) {X Y : Type} [Fintype X] [Fintype Y] (p : PP X) (e : X ≃ Y) :
    (p.reindex e).total b = p.total b
  gl (b : VolumeData) {X : Type} [Fintype X] [DecidableEq X]
    (p : PP X) (M : Matrix X X ℂ) (h : Surj M) :
    (p.push M h).total b = p.total b + b.t * Real.log ‖M.det‖
  shift (b : VolumeData) {X : Type} [Fintype X] [DecidableEq X] (p : PP X) (s : ℝ) :
    (p.shift b.t s).total b = p.total b + s * Fintype.card X
  fiber (b : VolumeData) {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (p : PP (X ⊕ Y)) :
    (p.push _ (Surj.fst X Y)).total b + p.fiber.total b = p.total b
  sigma (b : VolumeData) {I : Type} [Fintype I] [Nonempty I] {A : I → Type}
    [∀ i, Fintype (A i)] (p : ∀ i, PP (A i))
    {r : ℝ} (hr : ∀ i, (p i).portLayout.rad ≤ r) :
    |(PP.sigma p).total b - ∑ i, (p i).total b| ≤
      (∑ i, (p i).size) * r * Real.log (Fintype.card I)
  mono (b : VolumeData) {X : Type} [Fintype X] [DecidableEq X]
    {p q : PP X} {E : Matrix q.portLayout.port p.portLayout.port ℂ} {a : ℝ}
    (hc : Cost b.t p.portLayout q.portLayout E a) (h : p.Action q 1 E) :
    p.total b ≤ q.total b + (p.size + q.size) *
      (100 * (p.portLayout.rad + q.portLayout.rad + b.t + a))

open Filter

variable {W : Env ι} {d : Bulk ι} {X Y Z : Frame ι}

/-- Trimmed total volume (scaled by d). -/
def Rep.vol (p : Rep W d X) : RealGerm W.U :=
  trim W.U (fun i => (p.pp i).total (W.bell i) / d i)

/-- Adjoining M(p) to q costs nothing at scale d. -/
def Rep.Arrow (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) : Prop :=
  (p.merge q M).vol = q.vol

/-- Laws of volume needed for localization. -/
structure SoundAt (W : Env ι) (d : Bulk ι) : Prop where
  sum {X Y : Frame ι} (p : Rep W d X) (q : Rep W d Y) :
    (p.sum q).vol = p.vol + q.vol
  mono {X : Frame ι} {p q : Rep W d X} :
    p.Lit q 1 → p.vol ≤ q.vol
  defect {X Y : Frame ι} (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) :
    (p.merge q M).vol + (p.guardAlong q M).vol = p.vol + q.vol

/-- Assembly interface: literal calculus and volume laws. -/
class Sound : Prop extends Kit, Totals where
  valid {ι : Type} {W : Env ι} {d : Bulk ι} : SoundAt W d

namespace Rep

variable [Sound] {p p' : Rep W d X} {q q' : Rep W d Y}
  {r : Rep W d Z} {M : Mats Y X} {N : Mats Z Y}

lemma Lit.vol_le (h : p.Lit p' 1) : p.vol ≤ p'.vol :=
  Sound.valid.mono h

lemma arrow_guard_iff : p.Arrow q M ↔ (p.guardAlong q M).vol = p.vol := by
  unfold Arrow
  constructor <;> intro h <;> linarith only [h, Sound.valid.defect p q M]

lemma Arrow.extend (h : p.Arrow q M) :
    ∃ r, p.Lit r M ∧ q.Lit r 1 ∧ r.vol = q.vol :=
  ⟨_, lit_merge_left .., lit_merge_right .., h⟩

lemma Arrow.shrink (h : p.Arrow q M) :
    ∃ s : Rep W d X, s.Lit p 1 ∧ s.Lit q M ∧ s.vol = p.vol :=
  ⟨p.guardAlong q M, guardAlong_lit_left .., guardAlong_lit_right ..,
    arrow_guard_iff.mp h⟩

lemma Arrow.of_extend (hm : p.Lit q' M) (i : q.Lit q' 1) (hv : q'.vol ≤ q.vol) :
    p.Arrow q M :=
  le_antisymm ((merge_lit.mpr ⟨by simpa using hm, i⟩).vol_le.trans hv)
    (lit_merge_right p q M).vol_le

lemma Arrow.of_shrink (i : p'.Lit p 1) (hm : p'.Lit q M) (hv : p.vol ≤ p'.vol) :
    p.Arrow q M :=
  arrow_guard_iff.mpr (le_antisymm (guardAlong_lit_left p q M).vol_le
    (hv.trans (lit_guardAlong.mpr ⟨i,by simpa using hm⟩).vol_le))

lemma Lit.arrow (hm : p.Lit q M) : p.Arrow q M :=
  Arrow.of_extend hm (lit_one q) le_rfl

lemma Arrow.comp (hn : q.Arrow r N) (hm : p.Arrow q M) :
    p.Arrow r (fun i => N i * M i) := by
  obtain ⟨t,hn,j,vj⟩ := hn.extend
  obtain ⟨s,i,hm,vi⟩ := hm.shrink
  obtain ⟨s',i',l,vi'⟩ := (of_extend (hn.comp hm) j vj.le).shrink
  exact of_shrink (i'.post i) l (vi' ▸ vi.ge)

lemma arrow_one (p : Rep W d X) : p.Arrow p 1 :=
  (lit_one p).arrow

lemma Arrow.pre (h : p.Arrow q M) (i : p'.Arrow p 1) : p'.Arrow q M := by
  simpa using h.comp i

lemma Arrow.post (h : p.Arrow q M) (j : q.Arrow q' 1) : p.Arrow q' M := by
  simpa using j.comp h

lemma Arrow.vol_le (h : p.Arrow p' 1) : p.vol ≤ p'.vol := by
  obtain ⟨_,i,_,e⟩ := h.extend
  exact i.vol_le.trans e.le

lemma Arrow.symm (h : p.Arrow p' 1) (e : p'.vol ≤ p.vol) : p'.Arrow p 1 := by
  obtain ⟨_,i,j,v⟩ := h.extend
  exact of_extend j i (v.le.trans e)

lemma Arrow.cols {T : Mats Z X} (h : p.Arrow r T) (k : q.Arrow r N) :
    (p.sum q).Arrow r (fun i => fromCols (T i) (N i)) := by
  obtain ⟨_,h,i,v⟩ := h.extend
  obtain ⟨_,k,j,w⟩ := (k.post i.arrow).extend
  exact of_extend (lit_cols.mpr ⟨h.post j,k⟩) (i.post j) (w.trans v).le

lemma Arrow.rows {T : Mats Z X} (h : p.Arrow q M) (k : p.Arrow r T) :
    p.Arrow (q.sum r) (fun i => fromRows (M i) (T i)) := by
  obtain ⟨_,i,h,v⟩ := h.shrink
  obtain ⟨_,j,k,w⟩ := (k.pre i.arrow).shrink
  exact of_shrink (j.post i) (lit_rows.mpr ⟨h.pre j,k⟩) (w.trans v).ge

lemma arrow_rows {T : Mats Z X} :
    p.Arrow (q.sum r) (fun i => fromRows (M i) (T i)) ↔ p.Arrow q M ∧ p.Arrow r T := by
  refine ⟨fun h => ?_, fun h => h.1.rows h.2⟩
  obtain ⟨_,i,h,v⟩ := h.shrink
  obtain ⟨a,b⟩ := lit_rows.mp h
  exact ⟨.of_shrink i a v.ge, .of_shrink i b v.ge⟩

lemma arrow_cols {T : Mats Z X} :
    (p.sum q).Arrow r (fun i => fromCols (T i) (N i)) ↔ p.Arrow r T ∧ q.Arrow r N := by
  refine ⟨fun h => ?_, fun h => h.1.cols h.2⟩
  obtain ⟨_,h,i,v⟩ := h.extend
  obtain ⟨a,b⟩ := lit_cols.mp h
  exact ⟨.of_extend a i v.le, .of_extend b i v.le⟩

lemma push_arrow {hm : ∀ i, Surj (M i)} :
    (p.push Y M hm).Arrow r N ↔ p.Arrow r (fun i => N i * M i) := by
  refine ⟨fun h => h.comp (lit_push ..).arrow, fun h => ?_⟩
  obtain ⟨_,h,i,v⟩ := h.extend
  exact .of_extend (push_lit.mpr h) i v.le

lemma arrow_pull {hn : ∀ i, Inj (N i)} :
    p.Arrow (r.pull Y N hn) M ↔ p.Arrow r (fun i => N i * M i) := by
  refine ⟨fun h => (pull_lit ..).arrow.comp h, fun h => ?_⟩
  obtain ⟨_,i,h,v⟩ := h.shrink
  exact .of_shrink i (lit_pull.mpr h) v.ge

omit [Sound] in
lemma Arrow.rescale {e : Bulk ι} (h : p.Arrow q M) (s : W.Fits d e) :
    (p.rescale s).Arrow (q.rescale s) M :=
  s.trim_rescale (f := fun i => ((p.merge q M).pp i).total (W.bell i))
    (g := fun i => (q.pp i).total (W.bell i)) h

end Rep

/-! ## Localization -/

/-- Presented lattices, i.e. representatives modulo zero gap both ways. -/
def Lat (W : Env ι) (d : Bulk ι) (X : Frame ι) :=
  Quot (fun p q : Rep W d X => p.Arrow q 1 ∧ q.Arrow p 1)

/-- The lattice presented by a representative. -/
def Rep.lat (p : Rep W d X) : Lat W d X := Quot.mk _ p

namespace Lat

lemma exists_rep (x : Lat W d X) : ∃ p : Rep W d X, p.lat = x :=
  Quot.exists_rep x

/-- A representative, chosen arbitrarily. -/
def rep (x : Lat W d X) : Rep W d X := x.exists_rep.choose

@[simp] lemma rep_lat (x : Lat W d X) : x.rep.lat = x :=
  x.exists_rep.choose_spec

/-- The arrow relation. -/
def Arrow (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) : Prop :=
  x.rep.Arrow y.rep M

instance : LE (Lat W d X) := ⟨fun x y => x.Arrow y 1⟩

@[simp] lemma arrow_one_iff (x y : Lat W d X) : x.Arrow y 1 ↔ x ≤ y := Iff.rfl

/-- Direct sum. -/
def sum (x : Lat W d X) (y : Lat W d Y) : Lat W d (X.sum Y) :=
  (x.rep.sum y.rep).lat

/-- Pushforward along a surjection. -/
def push (x : Lat W d X) (Y : Frame ι) (M : Mats Y X) (h : ∀ i, Surj (M i)) : Lat W d Y :=
  (x.rep.push Y M h).lat

/-- Pullback along an injection. -/
def pull (y : Lat W d Y) (X : Frame ι) (M : Mats Y X) (h : ∀ i, Inj (M i)) : Lat W d X :=
  (y.rep.pull X M h).lat

def rescale {e : Bulk ι} (x : Lat W d X) (s : W.Fits d e) : Lat W e X :=
  (x.rep.rescale s).lat

/-- Adjoin the image of x to y. -/
def merge (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) : Lat W d Y :=
  (x.sum y).push Y _ (fun i => Surj.codiag (M i))

/-- Restrict x to those mapping to y. -/
def guardAlong (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) : Lat W d X :=
  (x.sum y).pull X _ (fun i => Inj.graph (M i))

end Lat

variable [Sound]
  {M M' : Mats Y X} {N : Mats Z Y} {T : Mats Z X}
  {p p' : Rep W d X} {q : Rep W d Y} {r : Rep W d Z}
  {x x' : Lat W d X} {y y' : Lat W d Y} {z : Lat W d Z}

namespace Rep

lemma lat_eq : p.lat = p'.lat ↔ p.Arrow p' 1 ∧ p'.Arrow p 1 := by
  let s : Setoid (Rep W d X) :=
    ⟨fun a b => a.Arrow b 1 ∧ b.Arrow a 1, fun a => ⟨a.arrow_one,a.arrow_one⟩,
      And.symm, fun i j => ⟨i.1.post j.1,j.2.post i.2⟩⟩
  exact ⟨Quotient.exact (s := s) (a := p) (b := p'), Quotient.sound (s := s)⟩

lemma lat_arrow : p.lat.Arrow q.lat M ↔ p.Arrow q M := by
  obtain ⟨a,b⟩ := lat_eq.mp p.lat.rep_lat
  obtain ⟨c,d⟩ := lat_eq.mp q.lat.rep_lat
  unfold Lat.Arrow
  exact ⟨fun h => (h.pre b).post c, fun h => (h.pre a).post d⟩

lemma lat_le : p.lat ≤ p'.lat ↔ p.Arrow p' 1 := lat_arrow

lemma Lit.lat_arrow (h : p.Lit q M) : p.lat.Arrow q.lat M := Rep.lat_arrow.mpr h.arrow

lemma Lit.lat_le (h : p.Lit p' 1) : p.lat ≤ p'.lat := h.lat_arrow

end Rep

namespace Lat

instance : PartialOrder (Lat W d X) where
  le_refl x := x.rep.arrow_one
  le_trans _ _ _ := Rep.Arrow.post
  le_antisymm x y h k := by
    simpa using (Rep.lat_eq (p := x.rep) (p' := y.rep)).mpr ⟨h,k⟩

lemma Arrow.pre (h : x.Arrow y M) (i : x' ≤ x) : x'.Arrow y M :=
  Rep.Arrow.pre h i

lemma Arrow.post (h : x.Arrow y M) (j : y ≤ y') : x.Arrow y' M :=
  Rep.Arrow.post h j

lemma arrow_one (x : Lat W d X) : x.Arrow x 1 := x.rep.arrow_one
lemma arrow_zero (x : Lat W d X) (y : Lat W d Y) : x.Arrow y 0 :=
  (x.rep.lit_zero y.rep).arrow

lemma Arrow.comp (h : y.Arrow z N) (k : x.Arrow y M) :
    x.Arrow z (fun i => N i * M i) := Rep.Arrow.comp h k

lemma push_arrow {hm : ∀ i, Surj (M i)} :
    (x.push Y M hm).Arrow z N ↔ x.Arrow z (fun i => N i * M i) := by
  nth_rw 1 [← z.rep_lat]
  rw [push, Rep.lat_arrow, Rep.push_arrow]
  rfl

lemma arrow_pull {hn : ∀ i, Inj (N i)} :
    x.Arrow (z.pull Y N hn) M ↔ x.Arrow z (fun i => N i * M i) := by
  nth_rw 1 [← x.rep_lat]
  rw [pull, Rep.lat_arrow, Rep.arrow_pull]
  rfl

lemma arrow_rows :
    x.Arrow (y.sum z) (fun i => fromRows (M i) (T i)) ↔ x.Arrow y M ∧ x.Arrow z T := by
  nth_rw 1 [← x.rep_lat]
  rw [sum, Rep.lat_arrow, Rep.arrow_rows]
  rfl

lemma arrow_cols :
    (x.sum y).Arrow z (fun i => fromCols (T i) (N i)) ↔ x.Arrow z T ∧ y.Arrow z N := by
  nth_rw 1 [← z.rep_lat]
  rw [sum, Rep.lat_arrow, Rep.arrow_cols]
  rfl

lemma push_le {hm : ∀ i, Surj (M i)} : x.push Y M hm ≤ y ↔ x.Arrow y M := by
  rw [← arrow_one_iff, push_arrow]
  simp

lemma le_pull {hm : ∀ i, Inj (M i)} : x ≤ y.pull X M hm ↔ x.Arrow y M := by
  rw [← arrow_one_iff, arrow_pull]
  simp

lemma arrow_push (x : Lat W d X) (Y : Frame ι) (M : Mats Y X) (hm : ∀ i, Surj (M i)) :
    x.Arrow (x.push Y M hm) M := (push_le (hm := hm)).mp le_rfl

lemma pull_arrow (y : Lat W d Y) (X : Frame ι) (M : Mats Y X) (hm : ∀ i, Inj (M i)) :
    (y.pull X M hm).Arrow y M := (le_pull (hm := hm)).mp le_rfl

lemma Arrow.rows (h : x.Arrow y M) (k : x.Arrow z T) :
    x.Arrow (y.sum z) (fun i => fromRows (M i) (T i)) :=
  arrow_rows.mpr ⟨h,k⟩

lemma Arrow.cols (h : x.Arrow z T) (k : y.Arrow z N) :
    (x.sum y).Arrow z (fun i => fromCols (T i) (N i)) :=
  arrow_cols.mpr ⟨h,k⟩

lemma Arrow.add (h : x.Arrow y M) (k : x.Arrow y M') : x.Arrow y (M + M') := by
  simpa [fromCols_mul_fromRows] using!
    (h.cols k).comp (x.arrow_one.rows x.arrow_one)

lemma Arrow.neg (h : x.Arrow y M) : x.Arrow y (-M) := by
  have e : x.Arrow x (-1) := x.rep.lit_one.neg.arrow
  simpa using! h.comp e

lemma Arrow.congr (h : x.Arrow y M) (e : ∀ᶠ i in W.U, M i = M' i) : x.Arrow y M' := by
  obtain ⟨_,h,k,v⟩ := Rep.Arrow.extend h
  exact Rep.Arrow.of_extend (h.congr e) k v.le

lemma sum_le {z : Lat W d (X.sum Y)} :
    x.sum y ≤ z ↔ x.Arrow z (fun _ => fromRows 1 0) ∧ y.Arrow z (fun _ => fromRows 0 1) := by
  rw [← arrow_one_iff, ← arrow_cols]
  simp only [fromCols_fromRows_eq_fromBlocks, fromBlocks_one]
  rfl

lemma merge_arrow :
    (x.merge y M).Arrow z N ↔ x.Arrow z (fun i => N i * M i) ∧ y.Arrow z N := by
  simp only [merge, push_arrow, mul_fromCols, Matrix.mul_one, arrow_cols]

lemma arrow_guardAlong :
    x.Arrow (y.guardAlong z N) M ↔ x.Arrow y M ∧ x.Arrow z (fun i => N i * M i) := by
  simp only [guardAlong, arrow_pull, fromRows_mul, Matrix.one_mul, arrow_rows]

lemma merge_le : x.merge y M ≤ y' ↔ x.Arrow y' M ∧ y ≤ y' := by
  rw [← arrow_one_iff, merge_arrow]
  simp

lemma le_guardAlong : x' ≤ x.guardAlong y M ↔ x' ≤ x ∧ x'.Arrow y M := by
  rw [← arrow_one_iff, arrow_guardAlong]
  simp

instance : Lattice (Lat W d X) where
  sup x y := x.merge y 1
  inf x y := x.guardAlong y 1
  le_sup_left x y := ((merge_le (M := 1) (x := x) (y := y)).mp le_rfl).1
  le_sup_right x y := ((merge_le (M := 1) (x := x) (y := y)).mp le_rfl).2
  sup_le _ _ _ h k := merge_le.mpr ⟨h,k⟩
  inf_le_left x y := ((le_guardAlong (M := 1) (x := x) (y := y)).mp le_rfl).1
  inf_le_right x y := ((le_guardAlong (M := 1) (x := x) (y := y)).mp le_rfl).2
  le_inf _ _ _ h k := le_guardAlong.mpr ⟨h,k⟩

lemma merge_one (x x' : Lat W d X) : x.merge x' 1 = x ⊔ x' := rfl
lemma guardAlong_one (x x' : Lat W d X) : x.guardAlong x' 1 = x ⊓ x' := rfl

lemma sup_arrow : (x ⊔ x').Arrow y M ↔ x.Arrow y M ∧ x'.Arrow y M := by
  simp [← merge_one, merge_arrow]

lemma arrow_inf : x.Arrow (y ⊓ y') M ↔ x.Arrow y M ∧ x.Arrow y' M := by
  simp [← guardAlong_one, arrow_guardAlong]

lemma push_mono (h : x ≤ x') (Y : Frame ι) (M : Mats Y X) (hm : ∀ i, Surj (M i)) :
    x.push Y M hm ≤ x'.push Y M hm :=
  push_le.mpr ((x'.arrow_push ..).pre h)

lemma pull_mono (h : y ≤ y') (X : Frame ι) (M : Mats Y X) (hm : ∀ i, Inj (M i)) :
    y.pull X M hm ≤ y'.pull X M hm :=
  le_pull.mpr ((y.pull_arrow ..).post h)

lemma push_one (x : Lat W d X) :
    x.push X 1 (fun _ => Surj.one) = x :=
  eq_of_forall_ge_iff fun _ => push_le

lemma push_push (x : Lat W d X) (Y Z : Frame ι) (M : Mats Y X) (N : Mats Z Y)
    (hm : ∀ i, Surj (M i)) (hn : ∀ i, Surj (N i)) :
    (x.push Y M hm).push Z N hn =
      x.push Z _ (fun i => (hn i).mul (hm i)) :=
  eq_of_forall_ge_iff fun _ => by rw [push_le, push_arrow, push_le]

lemma push_congr {hm : ∀ i, Surj (M i)} {hm' : ∀ i, Surj (M' i)}
    (x : Lat W d X) (e : ∀ᶠ i in W.U, M i = M' i) :
    x.push Y M hm = x.push Y M' hm' :=
  eq_of_forall_ge_iff fun _ => by
    rw [push_le, push_le]
    exact ⟨fun h => h.congr e, fun h => h.congr (e.mono fun _ => Eq.symm)⟩

end Lat

namespace Rep

lemma push_lat (p : Rep W d X) (Y : Frame ι) (M : Mats Y X) (hm : ∀ i, Surj (M i)) :
    (p.push Y M hm).lat = p.lat.push Y M hm := by
  apply eq_of_forall_ge_iff
  rintro y
  obtain ⟨q,rfl⟩ := y.exists_rep
  rw [lat_le, push_arrow, Lat.push_le, lat_arrow]
  simp

lemma pull_lat (q : Rep W d Y) (X : Frame ι) (M : Mats Y X) (hm : ∀ i, Inj (M i)) :
    (q.pull X M hm).lat = q.lat.pull X M hm := by
  apply eq_of_forall_le_iff
  rintro x
  obtain ⟨p,rfl⟩ := x.exists_rep
  rw [lat_le, arrow_pull, Lat.le_pull, lat_arrow]
  simp

lemma sum_lat (p : Rep W d X) (q : Rep W d Y) :
    (p.sum q).lat = p.lat.sum q.lat := by
  apply eq_of_forall_ge_iff
  rintro z
  obtain ⟨r,rfl⟩ := z.exists_rep
  rw [Lat.sum_le, lat_arrow, lat_arrow, ← arrow_cols]
  simp only [fromCols_fromRows_eq_fromBlocks, fromBlocks_one, lat_le]
  rfl

lemma merge_lat (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) :
    (p.merge q M).lat = p.lat.merge q.lat M := by
  rw [merge, push_lat, sum_lat]
  rfl

lemma guardAlong_lat (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) :
    (p.guardAlong q M).lat = p.lat.guardAlong q.lat M := by
  rw [guardAlong, pull_lat, sum_lat]
  rfl

lemma rescale_lat {e : Bulk ι} (p : Rep W d X) (s : W.Fits d e) :
    (p.rescale s).lat = p.lat.rescale s := by
  obtain ⟨h,k⟩ := lat_eq.mp p.lat.rep_lat.symm
  exact lat_eq.mpr ⟨h.rescale s,k.rescale s⟩

lemma vol_lat_rep (p : Rep W d X) : p.lat.rep.vol = p.vol := by
  obtain ⟨h,k⟩ := lat_eq.mp p.lat.rep_lat
  exact le_antisymm h.vol_le k.vol_le

lemma vol_shift (p : Rep W d X) (s : ℝ) :
    (p.shift s).vol = p.vol + trim W.U (fun i => (s * X.dim i) / d i) := by
  rw [vol, vol, ← trim_add]
  congr 1
  ext i
  rw [shift_pp]
  exact (congrArg (· / d i) (Totals.shift (W.bell i) (p.pp i) s)).trans (add_div ..)

end Rep

namespace Lat

omit [Sound] in
def translate (x : Lat W d X) (s : ℝ) : Lat W d X :=
  x.push X _ (fun i => Surj.dilation (W.t i) s (X i))

theorem translate_lat (p : Rep W d X) (s : ℝ) :
    translate p.lat s = (p.shift s).lat :=
  (p.push_lat ..).symm

lemma translate_vol (x : Lat W d X) (s : ℝ) :
    (translate x s).rep.vol = x.rep.vol + trim W.U (fun i => (s * X.dim i) / d i) := by
  obtain ⟨p,rfl⟩ := x.exists_rep
  rw [translate_lat, Rep.vol_lat_rep, Rep.vol_lat_rep, Rep.vol_shift]

lemma defect_aux (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) :
    (x.merge y M).rep.vol + (x.guardAlong y M).rep.vol = x.rep.vol + y.rep.vol := by
  obtain ⟨p,rfl⟩ := x.exists_rep
  obtain ⟨q,rfl⟩ := y.exists_rep
  simp only [← Rep.merge_lat, ← Rep.guardAlong_lat, Rep.vol_lat_rep]
  exact Sound.valid.defect ..

instance : ShiftedLattice.Ledger (Lat W d X) (RealGerm W.U) where
  vol x := x.rep.vol
  vol_strictMono := fun _ _ h =>
    lt_of_not_ge fun k => h.not_ge (Rep.Arrow.symm h.le k)
  vol_sup_add_vol_inf x y := defect_aux x y 1
  shift := translate
  shift_zero x := by
    rw [translate]
    exact (push_congr (hm' := fun _ => Surj.one) (M' := 1) x
      (.of_forall fun _ => dilation_zero ..)).trans (push_one x)
  shift_shift x s t := by
    unfold translate
    rw [push_push]
    exact push_congr x (.of_forall fun _ => dilation_comp ..)
  shift_mono_left _ := fun _ _ h => push_mono h ..
  shift_mono_right x := by
    obtain ⟨p,rfl⟩ := x.exists_rep
    intro s t h
    rw [translate_lat, translate_lat]
    exact (p.lit_shift h).lat_le
  vol_shift_sub x y s := by rw [translate_vol, translate_vol, add_sub_add_right_eq_sub]

open ShiftedLattice

lemma vol_shift (x : Lat W d X) (s : ℝ) :
    vol (shift x s) = vol x + trim W.U (fun i => (s * X.dim i) / d i) :=
  translate_vol ..

lemma shift_eq (x : Lat W d X) (s : ℝ) :
    shift x s = x.push X _ (fun i => Surj.dilation (W.t i) s (X i)) :=
  rfl

lemma defect (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) :
    vol (x.merge y M) + vol (x.guardAlong y M) = vol x + vol y :=
  defect_aux ..

lemma arrow_iff_merge_vol :
    x.Arrow y M ↔ vol (x.merge y M) = vol y := by
  have h : y ≤ x.merge y M := (merge_le.mp le_rfl).2
  constructor
  · intro ha
    rw [le_antisymm (merge_le.mpr ⟨ha,le_rfl⟩) h]
  · intro hv
    exact (merge_le.mp (eq_of_le_of_vol h hv.le).ge).1

end Lat

lemma Rep.shift_lat (p : Rep W d X) (s : ℝ) :
    (p.shift s).lat = ShiftedLattice.shift p.lat s :=
  (Lat.translate_lat ..).symm

lemma Rep.vol_lat (p : Rep W d X) : ShiftedLattice.vol p.lat = p.vol :=
  p.vol_lat_rep

namespace Lat

open ShiftedLattice

lemma vol_sum (x : Lat W d X) (y : Lat W d Y) :
    vol (x.sum y) = vol x + vol y := by
  obtain ⟨p,rfl⟩ := x.exists_rep
  obtain ⟨q,rfl⟩ := y.exists_rep
  simp only [← Rep.sum_lat, Rep.vol_lat]
  exact Sound.valid.sum ..

/-- Determinant rule. -/
lemma vol_gl (x : Lat W d X) (M : Mats X X) (h : ∀ i, Surj (M i)) :
    vol (x.push X M h) = vol x +
      trim W.U (fun i => (W.t i * Real.log ‖(M i).det‖) / d i) := by
  obtain ⟨p,rfl⟩ := x.exists_rep
  rw [← Rep.push_lat, Rep.vol_lat, Rep.vol_lat, Rep.vol, Rep.vol, ← trim_add]
  simp only [Rep.push_pp, Totals.gl, add_div]


end Lat

/-- Lattices on a register, at the dimension scale of the register. -/
abbrev Floor (W : Env ι) (R : Reg ι) := Lat W R.bulk R

/-- Origin, the wire at vertical position zero. -/
def origin (W : Env ι) (R : Reg ι) : Floor W R :=
  (Rep.origin W R).lat

open ShiftedLattice
variable {R : Reg ι}

lemma Floor.vol_shift (x : Floor W R) (s : ℝ) :
    vol (shift x s) = vol x + algebraMap ℝ _ s := by
  rw [Lat.vol_shift]
  simp [mul_div_assoc, div_self (R.dim_pos _).ne']

lemma vol_floor_lat (p : Rep W R.bulk R) :
    vol p.lat = trim W.U (fun i => (p.pp i).vol (W.bell i)) :=
  p.vol_lat

lemma vol_origin (W : Env ι) (R : Reg ι) : vol (origin W R) = 0 := by
  rw [origin, Rep.vol_lat, Rep.vol]
  simp [Totals.wire]

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Fiber
section

/-!
# Further API on the presentation lattice

* Lattice/calculus: arrow rules, push and pull, direct sums;
  shift and call;
  push and pull contraction via defect.
* Changing scale in the above operations.
* Permutations and splitting: volume addition for complementary push/pull.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice Filter Topology Matrix

section

variable {A B C : Type} [Fintype A]

lemma Inj.one [DecidableEq A] : Inj (1 : Matrix A A ℂ) := by
  intro x y
  rw [one_mulVec, one_mulVec]
  exact id

lemma Inj.mul [Fintype B] {M : Matrix C B ℂ} {N : Matrix B A ℂ}
    (h : Inj M) (k : Inj N) : Inj (M * N) := by
  intro x y e
  exact k (h (by rw [mulVec_mulVec, mulVec_mulVec]; exact e))

lemma Surj.pmat [DecidableEq A] (e : A ≃ B) : Surj (e.pmat ℂ) := fun y =>
  ⟨y ∘ e, by rw [Equiv.pmat_mulVec]; funext b; simp⟩

lemma Inj.pmat [DecidableEq A] (e : A ≃ B) : Inj (e.pmat ℂ) := by
  intro x y h
  rw [Equiv.pmat_mulVec, Equiv.pmat_mulVec] at h
  funext a
  simpa using congrFun h (e a)

lemma Surj.right [Fintype B] [DecidableEq B] {M : Matrix B A ℂ} (h : Surj M) :
    ∃ N : Matrix A B ℂ, M * N = 1 :=
  mulVec_surjective_iff_exists_right_inverse.mp h

lemma Surj.of_right [Fintype B] [DecidableEq B] {M : Matrix B A ℂ} {N : Matrix A B ℂ}
    (h : M * N = 1) : Surj M :=
  mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, h⟩

lemma Inj.of_left [Fintype B] [DecidableEq A] {M : Matrix B A ℂ} {N : Matrix A B ℂ}
    (h : N * M = 1) : Inj M :=
  Function.LeftInverse.injective (g := N.mulVec) fun _ => by rw [mulVec_mulVec, h, one_mulVec]

end

variable {ι : Type} {W : Env ι} {d e : Bulk ι} {X Y Z T : Frame ι}
    {x x' : Lat W d X} {y y' : Lat W d Y} {M : Mats Y X}

namespace Lat

variable [Sound]

lemma pull_one (x : Lat W d X) :
    x.pull X 1 (fun _ => Inj.one) = x :=
  eq_of_forall_le_iff fun _ => le_pull

lemma pull_pull (z : Lat W d Z) (Y X : Frame ι) (N : Mats Z Y) (M : Mats Y X)
    (hn : ∀ i, Inj (N i)) (hm : ∀ i, Inj (M i)) :
    (z.pull Y N hn).pull X M hm =
      z.pull X _ (fun i => (hn i).mul (hm i)) :=
  eq_of_forall_le_iff fun _ => by rw [le_pull, arrow_pull, le_pull]

lemma pull_congr {hm : ∀ i, Inj (M i)} {M' : Mats Y X} {hm' : ∀ i, Inj (M' i)}
    (y : Lat W d Y) (e : ∀ᶠ i in W.U, M i = M' i) :
    y.pull X M hm = y.pull X M' hm' :=
  eq_of_forall_le_iff fun _ => by
    rw [le_pull, le_pull]
    exact ⟨fun h => h.congr e, fun h => h.congr (e.mono fun _ => Eq.symm)⟩

lemma push_sup (x x' : Lat W d X) (Y : Frame ι) (M : Mats Y X)
    (h : ∀ i, Surj (M i)) :
    (x ⊔ x').push Y M h = x.push Y M h ⊔ x'.push Y M h :=
  eq_of_forall_ge_iff fun _ => by rw [sup_le_iff, push_le, sup_arrow, push_le, push_le]

lemma pull_inf (y y' : Lat W d Y) (X : Frame ι) (M : Mats Y X)
    (h : ∀ i, Inj (M i)) :
    (y ⊓ y').pull X M h = y.pull X M h ⊓ y'.pull X M h :=
  eq_of_forall_le_iff fun _ => by rw [le_inf_iff, le_pull, arrow_inf, le_pull, le_pull]

lemma merge_eq_sup (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X)
    (h : ∀ i, Surj (M i)) :
    x.merge y M = x.push Y M h ⊔ y :=
  eq_of_forall_ge_iff fun _ => by rw [merge_le, sup_le_iff, push_le]

lemma guardAlong_eq_inf (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X)
    (h : ∀ i, Inj (M i)) :
    x.guardAlong y M = x ⊓ y.pull X M h :=
  eq_of_forall_le_iff fun _ => by rw [le_guardAlong, le_inf_iff, le_pull]

lemma merge_pull (x : Lat W d X) (Y : Frame ι) (M : Mats Y X) (N : Mats X Y)
    (h : ∀ i, Surj (M i)) (k : ∀ i, Inj (N i)) (hmn : ∀ i, M i * N i = 1) :
    x.merge (x.pull Y N k) M = x.push Y M h := by
  rw [merge_eq_sup _ _ _ h, sup_eq_left]
  have t := (x.arrow_push Y M h).comp (x.pull_arrow Y N k)
  simpa [hmn] using! t

lemma le_sum {z : Lat W d (X.sum Y)} :
    z ≤ x.sum y ↔ z.Arrow x (fun _ => fromCols 1 0) ∧ z.Arrow y (fun _ => fromCols 0 1) := by
  rw [← arrow_one_iff, ← arrow_rows]
  simp only [fromRows_fromCols_eq_fromBlocks, fromBlocks_one]
  rfl

lemma sum_mono (h : x ≤ x') (k : y ≤ y') : x.sum y ≤ x'.sum y' := by
  obtain ⟨a,b⟩ := le_sum.mp (le_refl (x.sum y))
  exact le_sum.mpr ⟨a.post h, b.post k⟩

lemma sup_sum (x x' : Lat W d X) (y y' : Lat W d Y) :
    x.sum y ⊔ x'.sum y' = (x ⊔ x').sum (y ⊔ y') :=
  eq_of_forall_ge_iff fun _ => by
    simp only [sup_le_iff, sum_le, sup_arrow]
    exact and_and_and_comm

lemma inf_sum (x x' : Lat W d X) (y y' : Lat W d Y) :
    x.sum y ⊓ x'.sum y' = (x ⊓ x').sum (y ⊓ y') :=
  eq_of_forall_le_iff fun _ => by
    simp only [le_inf_iff, le_sum, arrow_inf]
    exact and_and_and_comm

lemma blocks_arrow {z : Lat W d Z} {t : Lat W d T} {N : Mats T Z} :
    (x.sum z).Arrow (y.sum t) (fun i => fromBlocks (M i) 0 0 (N i)) ↔
      x.Arrow y M ∧ z.Arrow t N := by
  simp only [← fromRows_fromCols_eq_fromBlocks, arrow_rows, arrow_cols]
  rw [and_iff_left_of_imp (b := (z.Arrow y (fun _ => 0))) (fun _ => arrow_zero ..)]
  rw [and_iff_right_of_imp (a := (x.Arrow t (fun _ => 0))) (fun _ => arrow_zero ..)]

lemma Arrow.shift (h : x.Arrow y M) (s : ℝ) :
    (ShiftedLattice.shift x s).Arrow (ShiftedLattice.shift y s) M := by
  rw [shift_eq, push_arrow]
  simp_rw [← dilation_mul]
  exact (y.arrow_push ..).comp h

lemma shift_arrow {s : ℝ} : (shift x s).Arrow y M ↔ x.Arrow (shift y (-s)) M :=
  ⟨fun h => by simpa using h.shift (-s), fun h => by simpa using h.shift s⟩

lemma arrow_shift {s : ℝ} : x.Arrow (shift y s) M ↔ (shift x (-s)).Arrow y M :=
  ⟨fun h => by simpa using h.shift (-s), fun h => by simpa using h.shift s⟩

lemma push_shift (x : Lat W d X) (Y : Frame ι) (M : Mats Y X)
    (h : ∀ i, Surj (M i)) (s : ℝ) :
    (shift x s).push Y M h = shift (x.push Y M h) s :=
  eq_of_forall_ge_iff fun _ => by rw [push_le, shift_arrow, ← push_le (hm := h), le_shift_neg_iff]

lemma pull_shift (y : Lat W d Y) (X : Frame ι) (M : Mats Y X)
    (h : ∀ i, Inj (M i)) (s : ℝ) :
    (shift y s).pull X M h = shift (y.pull X M h) s :=
  eq_of_forall_le_iff fun _ => by rw [le_pull, arrow_shift, ← le_pull (hm := h), shift_neg_le_iff]

lemma shift_sum (x : Lat W d X) (y : Lat W d Y) (s : ℝ) :
    shift (x.sum y) s = (shift x s).sum (shift y s) :=
  eq_of_forall_ge_iff fun _ => by
    rw [← le_shift_neg_iff, sum_le, sum_le, shift_arrow, shift_arrow]

lemma gap_sum (x x' : Lat W d X) (y y' : Lat W d Y) :
    gap (x.sum y) (x'.sum y') = gap x x' + gap y y' := by
  rw [gap, sup_sum, vol_sum, vol_sum, add_sub_add_comm]; rfl

lemma call_sum (x x' : Lat W d X) (y y' : Lat W d Y) (s : ℝ) :
    call (x.sum y) (x'.sum y') s = call x x' s + call y y' s := by
  rw [call, shift_sum, gap_sum]; rfl

lemma gap_push (x x' : Lat W d X) (Y : Frame ι) (M : Mats Y X)
    (h : ∀ i, Surj (M i)) :
    gap (x.push Y M h) (x'.push Y M h) ≤ gap x x' := by
  let z := x'.push Y M h
  have e : x ⊓ x' ≤ x.guardAlong z M :=
    le_guardAlong.mpr ⟨inf_le_left, (x'.arrow_push ..).pre inf_le_right⟩
  have m := vol_mono e
  rw [gap, ← merge_eq_sup, gap_eq_inf]
  change vol (x.merge z M) - vol z ≤ _
  linarith only [defect x z M, m]

lemma gap_pull (y y' : Lat W d Y) (X : Frame ι) (M : Mats Y X)
    (h : ∀ i, Inj (M i)) :
    gap (y.pull X M h) (y'.pull X M h) ≤ gap y y' := by
  let z := y.pull X M h
  have e : z.merge y' M ≤ y ⊔ y' :=
    merge_le.mpr ⟨(y.pull_arrow ..).post le_sup_left, le_sup_right⟩
  have m := vol_mono e
  rw [gap_eq_inf, ← guardAlong_eq_inf, gap]
  change vol z - vol (z.guardAlong y' M) ≤ _
  linarith only [defect z y' M, m]

lemma call_push (x x' : Lat W d X) (Y : Frame ι) (M : Mats Y X)
    (h : ∀ i, Surj (M i)) (s : ℝ) :
    call (x.push Y M h) (x'.push Y M h) s ≤ call x x' s := by
  rw [call, ← push_shift]
  exact gap_push ..

lemma call_pull (y y' : Lat W d Y) (X : Frame ι) (M : Mats Y X)
    (h : ∀ i, Inj (M i)) (s : ℝ) :
    call (y.pull X M h) (y'.pull X M h) s ≤ call y y' s := by
  rw [call, ← pull_shift]
  exact gap_pull ..

lemma Arrow.rescale (h : x.Arrow y M) (p : W.Fits d e) :
    (x.rescale p).Arrow (y.rescale p) M :=
  Rep.lat_arrow.mpr (Rep.Arrow.rescale h p)

lemma rescale_mono (h : x ≤ x') (p : W.Fits d e) :
    x.rescale p ≤ x'.rescale p :=
  Arrow.rescale h p

omit [Sound] in
@[simp] lemma rescale_self (x : Lat W d X) (p : W.Fits d d) : x.rescale p = x :=
  x.rep_lat

@[simp] lemma rescale_rescale {f : Bulk ι} (x : Lat W d X)
    (p : W.Fits d e) (q : W.Fits e f) :
    (x.rescale p).rescale q = x.rescale (p.trans q) :=
  (Rep.rescale_lat (x.rep.rescale p) q).symm

lemma rescale_arrow (p : W.Fits d e) (q : W.Fits e d) :
    (x.rescale p).Arrow (y.rescale p) M ↔ x.Arrow y M :=
  ⟨fun h => by simpa using h.rescale q, fun h => h.rescale p⟩

lemma rescale_le (p : W.Fits d e) (q : W.Fits e d) :
    x.rescale p ≤ x'.rescale p ↔ x ≤ x' := rescale_arrow p q

lemma rescale_injective (p : W.Fits d e) (q : W.Fits e d) :
    Function.Injective (fun x : Lat W d X => x.rescale p) :=
  Function.LeftInverse.injective (g := fun y => y.rescale q) fun x => by simp

lemma rescale_push (x : Lat W d X) (p : W.Fits d e) (Y : Frame ι) (M : Mats Y X)
    (h : ∀ i, Surj (M i)) :
    (x.push Y M h).rescale p = (x.rescale p).push Y M h := by
  rw [push, ← Rep.rescale_lat]
  exact (x.rep.rescale p).push_lat Y M h

lemma rescale_pull (y : Lat W d Y) (p : W.Fits d e) (X : Frame ι) (M : Mats Y X)
    (h : ∀ i, Inj (M i)) :
    (y.pull X M h).rescale p = (y.rescale p).pull X M h := by
  rw [pull, ← Rep.rescale_lat]
  exact (y.rep.rescale p).pull_lat X M h

lemma rescale_sum (x : Lat W d X) (y : Lat W d Y) (p : W.Fits d e) :
    (x.sum y).rescale p = (x.rescale p).sum (y.rescale p) := by
  rw [sum, ← Rep.rescale_lat]
  exact Rep.sum_lat (x.rep.rescale p) (y.rep.rescale p)

lemma rescale_merge (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) (p : W.Fits d e) :
    (x.merge y M).rescale p = (x.rescale p).merge (y.rescale p) M := by
  rw [merge, rescale_push, rescale_sum]
  rfl

lemma rescale_guardAlong (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) (p : W.Fits d e) :
    (x.guardAlong y M).rescale p = (x.rescale p).guardAlong (y.rescale p) M := by
  rw [guardAlong, rescale_pull, rescale_sum]
  rfl

lemma rescale_sup (x x' : Lat W d X) (p : W.Fits d e) :
    (x ⊔ x').rescale p = x.rescale p ⊔ x'.rescale p :=
  rescale_merge ..

lemma rescale_inf (x x' : Lat W d X) (p : W.Fits d e) :
    (x ⊓ x').rescale p = x.rescale p ⊓ x'.rescale p :=
  rescale_guardAlong ..

lemma rescale_shift (x : Lat W d X) (r : ℝ) (p : W.Fits d e) :
    (shift x r).rescale p = shift (x.rescale p) r :=
  rescale_push ..

lemma vol_rescale (p : W.Fits d e) {r : ℝ} (h : vol x = algebraMap ℝ _ r) :
    vol (x.rescale p) = algebraMap ℝ _ (r * W.ratio d e) := by
  rw [rescale, Rep.vol_lat]
  exact trim_tendsto_iff.mpr (p.tendsto_rescale (trim_tendsto_iff.mp h))

lemma vol_sub_rescale {z : Lat W d Y} (p : W.Fits d e) {r : ℝ}
    (h : vol x - vol z = algebraMap ℝ _ r) :
    vol (x.rescale p) - vol (z.rescale p) = algebraMap ℝ _ (r * W.ratio d e) := by
  rw [rescale, rescale, Rep.vol_lat, Rep.vol_lat]
  change x.rep.vol - z.rep.vol = _ at h
  simp only [Rep.vol, ← trim_sub, Rep.rescale_pp, ← sub_div, trim_tendsto_iff] at h ⊢
  exact p.tendsto_rescale h

lemma gap_rescale (p : W.Fits d e) {r : ℝ} (h : gap x x' = algebraMap ℝ _ r) :
    gap (x.rescale p) (x'.rescale p) = algebraMap ℝ _ (r * W.ratio d e) := by
  rw [gap, ← rescale_sup]
  exact vol_sub_rescale p h

lemma call_rescale (p : W.Fits d e) {s r : ℝ} (h : call x x' s = algebraMap ℝ _ r) :
    call (x.rescale p) (x'.rescale p) s = algebraMap ℝ _ (r * W.ratio d e) := by
  rw [call, ← rescale_shift]
  exact gap_rescale p h

lemma gap_rescale_le (p : W.Fits d e) {r : ℝ} (h : gap x x' ≤ algebraMap ℝ _ r) :
    gap (x.rescale p) (x'.rescale p) ≤ algebraMap ℝ _ (r * W.ratio d e) := by
  have H : gap x x' = algebraMap ℝ _ ((gap x x').toReal) := by
    have h₀ : algebraMap ℝ _ 0 ≤ gap x x' := (map_zero _).le.trans (gap_nonneg ..)
    change _ ≤ (x ⊔ x').rep.vol - x'.rep.vol at h₀
    rw [gap] at h ⊢
    simp only [show vol = fun z : Lat W d X => z.rep.vol from rfl, Rep.vol, ← trim_sub] at h h₀ ⊢
    exact trim_bounded h₀ h
  rw [gap_rescale p H]
  rw [H] at h
  rw [(algebraMap_strictMono _).le_iff_le] at h ⊢
  exact mul_le_mul_of_nonneg_right h p.ratio_nonneg

lemma call_rescale_le (p : W.Fits d e) {s r : ℝ} (h : call x x' s ≤ algebraMap ℝ _ r) :
    call (x.rescale p) (x'.rescale p) s ≤ algebraMap ℝ _ (r * W.ratio d e) := by
  rw [call, ← rescale_shift]
  exact gap_rescale_le p h

end Lat

lemma Lat.Arrow.smul [Sound] (h : x.Arrow y M) {N : Mats Y X} {r : ℝ}
    (hn : ∀ᶠ i in W.U, ∃ c : ℂ, ‖c‖ ≤ Real.exp (r / W.t i) ∧ N i = c • M i) :
    x.Arrow (ShiftedLattice.shift y r) N := by
  classical
  let P i := ∃ c : ℂ, ‖c‖ ≤ Real.exp (r / W.t i) ∧ N i = c • M i
  let a : ι → ℂ := fun i =>
    if ha : P i then ha.choose / (Real.exp (r / W.t i) : ℂ) else 0
  have ha (i) : ‖a i‖ ≤ 1 := by
    unfold a
    split
    · rename_i hc
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (div_le_one (Real.exp_pos _)).mpr hc.choose_spec.1
    · simp
  have s : y.Arrow y (fun i => a i • 1) := (Kit.laws.scalar y.rep a ha).arrow
  rw [Lat.shift_eq]
  refine ((y.arrow_push ..).comp (s.comp h)).congr ?_
  filter_upwards [hn] with i hi
  rw [hi.choose_spec.2]
  simp [dilation, a, dite_eq_left (show P i from hi), smul_smul]

lemma Lat.Arrow.of_shift [Sound] {R : Reg ι} {x : Lat W R.bulk X}
    {y : Floor W R} {M : Mats R.toFrame X}
    (h : ∀ r : ℝ, 0 < r → x.Arrow (ShiftedLattice.shift y r) M) : x.Arrow y M := by
  have hlo : y ≤ x.merge y M := (Lat.merge_le.mp le_rfl).2
  rw [Lat.arrow_iff_merge_vol]
  refine le_antisymm ?_ (vol_mono hlo)
  apply trim_gap
  intro r hr
  change vol (x.merge y M) ≤ vol y + _
  rw [← Floor.vol_shift]
  exact vol_mono (Lat.merge_le.mpr ⟨h _ hr, le_shift y hr.le⟩)

/-! ## Reindexing and volume splitting -/

namespace Rep

variable {p : Rep W d X}

lemma lit_reindex [Kit] (p : Rep W d X) (Y : Frame ι) (s : ∀ i, X i ≃ Y i) :
    p.Lit (p.reindex Y s) (fun i => (s i).pmat ℂ) := by
  classical
  apply lit_of_cost_zero
  intro i
  refine ⟨_, Kit.identity (p.pp i).portLayout, fun v x hx => ?_⟩
  apply (PP.sol_reindex (p.pp i) (s i) ..).mpr
  rw [Equiv.pmat_mulVec, one_mulVec]
  simpa [Function.comp_def] using hx

lemma reindex_lit [Kit] (p : Rep W d X) (Y : Frame ι) (s : ∀ i, X i ≃ Y i) :
    (p.reindex Y s).Lit p (fun i => (s i).symm.pmat ℂ) := by
  classical
  apply lit_of_cost_zero
  intro i
  refine ⟨_, Kit.identity (p.pp i).portLayout, fun v y hy => ?_⟩
  rw [Equiv.pmat_mulVec, one_mulVec]
  exact (PP.sol_reindex (p.pp i) (s i) ..).mp hy

end Rep

/-- Reindexing at fixed scale. -/
def Lat.reindex (x : Lat W d X) (Y : Frame ι) (s : ∀ i, X i ≃ Y i) : Lat W d Y :=
  x.push Y _ (fun i => .pmat (s i))

namespace Lat
variable [Sound]

lemma push_eq_of_inverse {N : Mats X Y} {hm : ∀ i, Surj (M i)}
    (hmn : ∀ i, M i * N i = 1) (h : x.Arrow y M) (k : y.Arrow x N) :
    x.push Y M hm = y := by
  refine le_antisymm (push_le.mpr h) ?_
  simpa [hmn] using! (x.arrow_push Y M hm).comp k

lemma pull_eq_of_inverse {N : Mats X Y} {hm : ∀ i, Inj (M i)}
    (hnm : ∀ i, N i * M i = 1) (h : x.Arrow y M) (k : y.Arrow x N) :
    y.pull X M hm = x := by
  refine le_antisymm ?_ (le_pull.mpr h)
  simpa [hnm] using! k.comp (y.pull_arrow X M hm)

end Lat

lemma Rep.reindex_lat [Sound] (p : Rep W d X) (Y : Frame ι) (s : ∀ i, X i ≃ Y i) :
    (p.reindex Y s).lat = p.lat.reindex Y s :=
  (Lat.push_eq_of_inverse (fun _ => Equiv.pmat_mul_symm _) (p.lit_reindex Y s).lat_arrow
    (p.reindex_lit Y s).lat_arrow).symm

lemma Lat.vol_reindex [Sound] (x : Lat W d X) (Y : Frame ι) (s : ∀ i, X i ≃ Y i) :
    vol (x.reindex Y s) = vol x := by
  obtain ⟨p,rfl⟩ := x.exists_rep
  rw [← Rep.reindex_lat, Rep.vol_lat, Rep.vol_lat]
  simp only [Rep.vol, Rep.reindex_pp, Totals.reindex]

namespace Rep

/-- Condition at zero in first block. -/
abbrev fiber (p : Rep W d (X.sum Y)) : Rep W d Y where
  pp i := (p.pp i).fiber
  size := by simpa only [PP.size_fiber] using p.size
  rad := p.rad

@[simp] lemma fiber_pp (p : Rep W d (X.sum Y)) (i : ι) :
    p.fiber.pp i = (p.pp i).fiber := rfl

lemma lit_fiber {p : Rep W d (X.sum Y)} {q : Rep W d Z} {N : Mats Y Z} :
    q.Lit p.fiber N ↔ q.Lit p (fun i => fromRows 0 (N i)) := by
  simp only [Lit, fiber_pp, PP.Action, PP.sol_fiber, fromRows_mulVec, zero_mulVec]
  rfl

lemma fiber_lat [Sound] (p : Rep W d (X.sum Y)) :
    p.fiber.lat = p.lat.pull Y _ (fun _ => .inr _ _) := by
  let q := p.pull Y _ (fun _ => .inr _ _)
  rw [← pull_lat]
  change _ = q.lat
  have h (r : Rep W d Y) : r.Lit p.fiber 1 ↔ r.Lit q 1 := by
    simp [lit_fiber, q, lit_pull]
  exact le_antisymm ((h _).mp (lit_one _)).lat_le ((h _).mpr (lit_one _)).lat_le

end Rep

lemma Lat.vol_split [Sound] (z : Lat W d (X.sum Y)) :
    vol (z.push X _ (fun _ => .fst _ _)) +
      vol (z.pull Y _ (fun _ => .inr _ _)) = vol z := by
  obtain ⟨p,rfl⟩ := z.exists_rep
  rw [← Rep.push_lat, ← Rep.fiber_lat, Rep.vol_lat, Rep.vol_lat, Rep.vol_lat]
  simp only [Rep.vol, Rep.push_pp, Rep.fiber_pp, ← trim_add, ← add_div, Totals.fiber]

namespace Lat

variable [Sound]

lemma push_eq_pull (x : Lat W d X) (Y : Frame ι) (M : Mats Y X) (N : Mats X Y)
    (hm : ∀ i, Surj (M i)) (hn : ∀ i, Inj (N i))
    (hmn : ∀ i, M i * N i = 1) (hnm : ∀ i, N i * M i = 1) :
    x.push Y M hm = x.pull Y N hn :=
  push_eq_of_inverse hmn (arrow_pull.mpr (by simpa only [hnm] using! x.arrow_one)) (x.pull_arrow ..)

/-- Rectangular unitary change of frame. -/
lemma vol_push_unitary (x : Lat W d X) (Y : Frame ι) (M : Mats Y X)
    (hm : ∀ i, Surj (M i)) (h : ∀ i, M i * (M i)ᴴ = 1)
    (k : ∀ i, (M i)ᴴ * M i = 1) :
    vol (x.push Y M hm) = vol x := by
  let s : ∀ i, Y i ≃ X i := fun i =>
    Fintype.equivOfCardEq (le_antisymm (hm i).card_le (Inj.of_left (k i)).card_le)
  rw [← vol_reindex _ X s, reindex, push_push, vol_gl]
  have d1 (i) : ‖((s i).pmat ℂ * M i).det‖ = 1 := by
    apply CStarRing.norm_of_mem_unitary
    apply Matrix.det_of_mem_unitary
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (M i), h]
    simp
  simp [d1]

lemma vol_pull_unitary (x : Lat W d X) (Y : Frame ι) (M : Mats X Y)
    (hm : ∀ i, Inj (M i)) (h : ∀ i, M i * (M i)ᴴ = 1)
    (k : ∀ i, (M i)ᴴ * M i = 1) :
    vol (x.pull Y M hm) = vol x := by
  rw [← push_eq_pull x Y (fun i => (M i)ᴴ) M (fun i => Surj.of_right (k i)) hm k h]
  apply vol_push_unitary <;> simpa

/-- Volume splitting using arbitrary orthogonal blocks. -/
lemma vol_split_unitary (z : Lat W d Z) (X Y : Frame ι)
    (P : Mats X Z) (Q : Mats Z Y)
    (hp : ∀ i, Surj (P i)) (hq : ∀ i, Inj (Q i))
    (h : ∀ i, let U := fromRows (P i) (Q i)ᴴ; U * Uᴴ = 1)
    (k : ∀ i, let U := fromRows (P i) (Q i)ᴴ; Uᴴ * U = 1) :
    vol (z.push X P hp) + vol (z.pull Y Q hq) = vol z := by
  let U : Mats (X.sum Y) Z := fun i => fromRows (P i) (Q i)ᴴ
  have hu (i) : Surj (U i) := Surj.of_right (h i)
  rw [← vol_push_unitary z _ U hu h k, ← vol_split]
  congr 1
  · rw [push_push]
    simp [U, fromCols_mul_fromRows]
  · rw [push_eq_pull z _ U (fun i => (U i)ᴴ) hu (fun i => Inj.of_left (h i)) h k, pull_pull]
    simp [U, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

lemma sum_push (x : Lat W d X) (z : Lat W d Z) (Y T : Frame ι)
    (M : Mats Y X) (N : Mats T Z)
    (h : ∀ i, Surj (M i)) (k : ∀ i, Surj (N i)) :
    (x.push Y M h).sum (z.push T N k) =
      (x.sum z).push (Y.sum T) _ (fun i => (h i).blocks (k i)) := by
  apply eq_of_forall_ge_iff
  intro w
  rw [sum_le, push_arrow, push_arrow, push_le]
  simp only [fromRows_mul, Matrix.one_mul, Matrix.zero_mul,
    ← arrow_cols, fromCols_fromRows_eq_fromBlocks]

lemma sum_pull (y : Lat W d Y) (t : Lat W d T) (X Z : Frame ι)
    (M : Mats Y X) (N : Mats T Z)
    (h : ∀ i, Inj (M i)) (k : ∀ i, Inj (N i))
    (h' : ∀ i, Inj (fromBlocks (M i) 0 0 (N i))) :
    (y.pull X M h).sum (t.pull Z N k) = (y.sum t).pull (X.sum Z) _ h' := by
  apply eq_of_forall_le_iff
  intro w
  rw [le_sum, arrow_pull, arrow_pull, le_pull]
  simp only [mul_fromCols, Matrix.mul_one, Matrix.mul_zero,
    ← arrow_rows, fromRows_fromCols_eq_fromBlocks]

end Lat

lemma Inj.blocks {A B C D : Type} [Fintype A] [Fintype C]
    {M : Matrix B A ℂ} {N : Matrix D C ℂ} (h : Inj M) (k : Inj N) :
    Inj (fromBlocks M 0 0 N) := by
  intro x y e
  simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add] at e
  have u : x ∘ Sum.inl = y ∘ Sum.inl := h (funext fun b => congrFun e (.inl b))
  have v : x ∘ Sum.inr = y ∘ Sum.inr := k (funext fun d => congrFun e (.inr d))
  ext (a|c)
  · exact congrFun u a
  · exact congrFun v c

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.LatticeLaws
section

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Matrix Classical Filter Topology

variable {ι : Type}

/-- Error vanishes (one-sided) when bounded by ε times a mild term. -/
lemma Pace.Mild.trim_le {P : Pace ι} {f g k : ι → ℝ} (hk : P.Mild k)
    (h : ∀ᶠ i in P.U, f i ≤ g i + P.eps i * k i) :
    trim P.U f ≤ trim P.U g :=
  trim_le_iff.mpr fun c hc => by
    filter_upwards [h, hk 1 one_pos _ (half_pos hc)] with i h hi
    rw [Real.rpow_one] at hi
    exact h.trans_lt (add_lt_add_right (hi.trans_lt (half_lt_self hc)) _)

lemma PP.total_sum_est [Totals] (b : VolumeData) {X Y : Type} [Fintype X] [Fintype Y]
    (p : PP X) (q : PP Y) {r : ℝ}
    (hp : p.portLayout.rad ≤ r) (hq : q.portLayout.rad ≤ r) :
    |(p.sum q).total b - (p.total b + q.total b)| ≤
      (p.size + q.size) * r * Real.log 2 := by
  let : ∀ i : Bool, Fintype (bif i then Y else X)
    | false => ‹Fintype X›
    | true => ‹Fintype Y›
  have h := Totals.sigma b (p.sides q) (r := r) (by rintro (_|_); exact hp; exact hq)
  rw [sum, Totals.reindex, add_comm, add_comm p.size]
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat] at h
  exact h

private lemma rad_mild {W : Env ι} {d : Bulk ι} {X Y : Frame ι}
    (p : Rep W d X) (q : Rep W d Y) :
    W.Mild (fun i => ((p.pp i).portLayout.rad + (q.pp i).portLayout.rad) / W.eps i) := by
  simpa only [add_div] using p.rad.add q.rad

variable {W : Env ι} {d : Bulk ι} {X Y Z : Frame ι}

/-- Passing to intensive scale: drop error size times distance in comparisons. -/
lemma Pace.trim_ratio_le {P : Pace ι} {u v a r : ι → ℝ}
    (ha : P.Mild (fun i => a i / d i)) (hna : ∀ i, 0 ≤ a i)
    (hr : P.Mild (fun i => r i / P.eps i))
    (h : ∀ᶠ i in P.U, u i ≤ v i + a i * r i) :
    trim P.U (fun i => u i / d i) ≤ trim P.U (fun i => v i / d i) := by
  apply (hr.mul ha (fun i => div_nonneg (hna i) (d.pos i).le)).trim_le
  filter_upwards [h] with i hi
  rw [← mul_assoc, mul_div_cancel₀ _ (P.eps_pos i).ne',
    ← mul_div_assoc, mul_comm (r i), ← add_div]
  exact div_le_div_of_nonneg_right hi (d.pos i).le

lemma Pace.trim_ratio_eq {P : Pace ι} {u v a r : ι → ℝ}
    (ha : P.Mild (fun i => a i / d i)) (hna : ∀ i, 0 ≤ a i)
    (hr : P.Mild (fun i => r i / P.eps i))
    (h : ∀ᶠ i in P.U, |u i - v i| ≤ a i * r i) :
    trim P.U (fun i => u i / d i) = trim P.U (fun i => v i / d i) :=
  le_antisymm
    (trim_ratio_le ha hna hr (h.mono fun _ hi => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp hi).1))
    (trim_ratio_le ha hna hr (h.mono fun _ hi => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp hi).2))

namespace SoundProof

private lemma sizes (p : Rep W d X) (q : Rep W d Y) :
    W.Mild (fun i => ((p.pp i).size + (q.pp i).size) / d i) := by
  simpa only [add_div] using p.size.add q.size

private lemma vol_sum [Totals] (p : Rep W d X) (q : Rep W d Y) :
    (p.sum q).vol = p.vol + q.vol := by
  let r i := Real.log 2 * ((p.pp i).portLayout.rad + (q.pp i).portLayout.rad)
  have hr : W.Mild (fun i => r i / W.eps i) := by
    simpa only [r,mul_div_assoc] using
      (rad_mild p q).const_mul (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  simp only [Rep.vol,Rep.sum_pp,← trim_add,← add_div]
  apply Pace.trim_ratio_eq (sizes p q)
    (fun _ => add_nonneg (PP.size_nonneg _) (PP.size_nonneg _)) hr
  exact .of_forall fun i => by
    dsimp only [r]
    rw [mul_comm (Real.log 2), ← mul_assoc]
    exact PP.total_sum_est _ _ _ (le_add_of_nonneg_right (PortLayout.rad_nonneg _))
      (le_add_of_nonneg_left (PortLayout.rad_nonneg _))

private lemma vol_le [Totals] {p q : Rep W d X} (l : p.Lit q 1) :
    p.vol ≤ q.vol := by
  obtain ⟨a,ha,h⟩ := l
  let r i := 100 * ((p.pp i).portLayout.rad + (q.pp i).portLayout.rad + W.t i + a i)
  have hr : W.Mild (fun i => r i / W.eps i) := by
    simpa only [r,mul_div_assoc,add_div] using
      (((rad_mild p q).add W.mild_t).add ha).const_mul (by norm_num : (0:ℝ) ≤ 100)
  apply Pace.trim_ratio_le (sizes p q)
    (fun _ => add_nonneg (PP.size_nonneg _) (PP.size_nonneg _)) hr
  refine h.mono ?_
  rintro i ⟨E,hc,hl⟩
  exact Totals.mono (W.bell i) hc hl

/-! Defect identity.

Apply a determinant-one shear to q ⊕ p, with rows acting by
(y,x) ↦ (y-Mx, x). Then take first projection and fiber over zero.
Their volumes add to the original volume. The two terms are the
merge and guard up to literal equivalence.
-/

private def fiber (p : Rep W d (X.sum Y)) : Rep W d Y where
  pp i := (p.pp i).fiber
  size := by simpa using p.size
  rad := p.rad

private def first (p : Rep W d (X.sum Y)) : Rep W d X :=
  p.push X _ (fun _ => Surj.fst _ _)

private lemma vol_flag [Totals] (p : Rep W d (X.sum Y)) :
    (first p).vol + (fiber p).vol = p.vol := by
  simp only [Rep.vol, ← trim_add, ← add_div, first, fiber, Rep.push_pp, Totals.fiber]

section
variable {A B : Type} [DecidableEq A] [DecidableEq B] (M : Matrix B A ℂ)

private def shear : Matrix (B ⊕ A) (B ⊕ A) ℂ := fromBlocks 1 (-M) 0 1

variable [Fintype A] [Fintype B]

private lemma det_shear : (shear M).det = 1 := by
  simp [shear]

private lemma unit_shear : IsUnit (shear M) :=
  (isUnit_iff_isUnit_det _).mpr (by simp only [det_shear, isUnit_one])

private lemma surj_shear : Surj (shear M) :=
  mulVec_surjective_iff_isUnit.mpr (unit_shear M)

private lemma sol_fiber_shear (p : PP (B ⊕ A)) (v : p.portLayout.port → ℂ) (x : A → ℂ) :
    (p.push _ (surj_shear M)).fiber.Sol v x ↔ p.Sol v (fromRows M 1 *ᵥ x) := by
  have e : shear M *ᵥ fromRows M 1 *ᵥ x = PP.pad B x := by
    rw [mulVec_mulVec]
    simp [shear, fromBlocks_mul_fromRows, fromRows_mulVec, PP.pad]
  rw [PP.sol_fiber, PP.sol_push, ← e]
  simp [(mulVec_injective_iff_isUnit.mpr (unit_shear M)).eq_iff]

end

variable (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X)

/-- Sheared representative. -/

private def pair : Rep W d (Y.sum X) :=
  (q.sum p).push (Y.sum X) _ (fun i => surj_shear (M i))

private lemma vol_pair [Totals] :
    (pair p q M).vol = p.vol + q.vol := by
  rw [add_comm, ← vol_sum]
  simp only [pair, Rep.vol, Rep.push_pp, Totals.gl, det_shear, norm_one,
    Real.log_one, mul_zero, add_zero]

variable [Kit]

private lemma into_fiber (r : Rep W d X) :
    r.Lit (fiber (pair p q M)) 1 ↔ r.Lit (p.guardAlong q M) 1 := by
  rw [Rep.lit_guardAlong, and_comm, ← Rep.lit_rows]
  simp only [Rep.Lit, fiber, pair, Rep.push_pp, PP.Action, sol_fiber_shear, Pi.one_apply,
    Matrix.mul_one, one_mulVec]


private lemma out_first (r : Rep W d Y) :
    (first (pair p q M)).Lit r 1 ↔ (p.merge q M).Lit r 1 := by
  simp only [first, pair, Rep.push_lit, Pi.one_apply, Matrix.one_mul, shear,
    fromCols_mul_fromBlocks, Matrix.zero_mul, add_zero, Rep.lit_cols, Rep.merge_lit]
  change (q.Lit r 1 ∧ p.Lit r (-M)) ↔ (p.Lit r M ∧ q.Lit r 1)
  exact ⟨fun h => ⟨by simpa using h.2.neg,h.1⟩, fun h => ⟨h.2,h.1.neg⟩⟩

private lemma defect [Totals] :
    (p.merge q M).vol + (p.guardAlong q M).vol = p.vol + q.vol := by
  rw [← vol_pair p q M, ← vol_flag]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact le_antisymm
      (vol_le ((out_first ..).mp (Rep.lit_one _)))
      (vol_le ((out_first ..).mpr (Rep.lit_one _)))
  · exact le_antisymm
      (vol_le ((into_fiber ..).mpr (Rep.lit_one _)))
      (vol_le ((into_fiber ..).mp (Rep.lit_one _)))

end SoundProof

theorem Sound.of_estimates [Kit] [Totals] : Sound where
  valid := {
    sum := SoundProof.vol_sum
    mono := SoundProof.vol_le
    defect p q M := SoundProof.defect p q M
  }

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.LatticeMaps
section

/-!
# Elementary arrows at floor level
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice Filter Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Sound] {W : Env ι}

section

variable {X : Frame ι} {Y : Reg ι} {x : Lat W Y.bulk X}
    {y : Floor W Y} {M : Mats Y.toFrame X} {r : ℝ}

lemma Lat.Arrow.of_shift_gt (h : ∀ s, r < s → x.Arrow (ShiftedLattice.shift y s) M) :
    x.Arrow (ShiftedLattice.shift y r) M :=
  of_shift fun s hs => by
    simpa only [shift_shift] using h (r + s) (lt_add_of_pos_right r hs)

lemma Lat.Arrow.scaled (h : x.Arrow y M) {N : Mats Y.toFrame X}
    (hn : ∀ s, r < s → ∀ᶠ i in W.U, ∃ c : ℂ, ‖c‖ ≤ Real.exp (s / W.t i) ∧ N i = c • M i) :
    x.Arrow (ShiftedLattice.shift y r) N :=
  of_shift_gt fun _ hs => h.smul (hn _ hs)

lemma Lat.Arrow.of_toll (h : x.Arrow y M) {c : ι → ℂ} (hn : Toll W (fun i => ‖c i‖) r) :
    x.Arrow (ShiftedLattice.shift y r) (fun i => c i • M i) :=
  h.scaled fun _ hs => (hn _ hs).mono fun _ hi => ⟨_, hi, rfl⟩

end

section

variable (X Y : Reg ι) {M : Mats Y.toFrame X} {z : ι → ℝ}

omit [Sound] in
lemma Rep.wire_contraction (hz : W.Mild (fun i => |z i| / W.eps i))
    (p : W.Fits X.bulk Y.bulk) (h : ∀ᶠ i in W.U, ‖M i‖ ≤ 1) :
    ((wire W X z hz).rescale p).Lit (wire W Y z hz) M := by
  refine ⟨fun _ => 0, by simpa using W.mild_const 0, ?_⟩
  filter_upwards [h] with i hi
  exact ⟨M i, Cost.atom _ _ hi, PP.wire_action ..⟩

lemma Floor.wire_arrow (hz : W.Mild (fun i => |z i| / W.eps i)) {r : ℝ}
    (p : W.Fits X.bulk Y.bulk) (h : Fare W M r) :
    ((Rep.wire W X z hz).lat.rescale p).Arrow (shift (Rep.wire W Y z hz).lat r) M := by
  rw [← Rep.rescale_lat]
  apply Lat.Arrow.of_shift_gt
  intro s hs
  let c : ι → ℂ := fun i => Real.exp (s / W.t i)
  let N : Mats Y.toFrame X := fun i => (c i)⁻¹ • M i
  have norm_c (i) : ‖c i‖ = Real.exp (s / W.t i) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hn : ∀ᶠ i in W.U, ‖N i‖ ≤ 1 := by
    filter_upwards [h s hs] with i hi
    rw [norm_smul, norm_inv, norm_c, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    exact hi
  apply (Rep.wire_contraction X Y hz p hn).lat_arrow.smul
  refine .of_forall fun i => ⟨c i, (norm_c i).le, (smul_inv_smul₀ ?_ _).symm⟩
  simp [c]

lemma Floor.arrow_origin {r : ℝ} (p : W.Fits X.bulk Y.bulk) (h : Fare W M r) :
    ((origin W X).rescale p).Arrow (shift (origin W Y) r) M :=
  wire_arrow X Y _ p h

end

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
end
