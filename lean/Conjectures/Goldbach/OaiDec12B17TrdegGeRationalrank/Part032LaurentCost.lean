import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part002ConcentrationSpec
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part008LocalInterpolation
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part009FinitePlace
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part023ShearDiskBound

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.LaurentRows
section

/-!
# Laurent-polynomial row tests

A row test is a matrix over a Laurent ring with columns on a port layout.
Surjectivity of its matrix-vector map ensures full row rank after every
specialization. Validity controls dimension, height and error for
comparison.

Adapts the complex presentation and row-height arguments.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open OAI.NumberTheory.Transcendence.Schanuel
open Presentation ModeTests Matrix Classical
open scoped Kronecker

variable {I J X Y Z T : Type}

section
variable {R : Type} [Semiring R]

/-- Surjective as column-vector operator. -/
def Onto [Fintype X] (A : Matrix Y X R) : Prop := Function.Surjective A.mulVec

namespace Onto

private lemma kron_mulVec [Fintype X] [Fintype Z] (A : Matrix Y X R) (B : Matrix T Z R)
    (v : X × Z → R) (y : Y) (t : T) :
    ((A ⊗ₖ B) *ᵥ v) (y,t) = (A *ᵥ (fun x => (B *ᵥ (fun z => v (x,z))) t)) y := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, mul_assoc, Finset.mul_sum]

variable [Fintype X] {A : Matrix Y X R}

lemma one [DecidableEq X] : Onto (1 : Matrix X X R) :=
  fun v => ⟨v, one_mulVec v⟩

lemma mul [Fintype Y] {B : Matrix Z Y R} (hB : Onto B) (hA : Onto A) :
    Onto (B * A) := fun z => by
  obtain ⟨y,rfl⟩ := hB z
  obtain ⟨x,rfl⟩ := hA y
  exact ⟨x, (mulVec_mulVec ..).symm⟩

lemma rows (hA : Onto A) {f : Z → Y} (hf : Function.Injective f) :
    Onto (A.submatrix f id) := fun v => by
  obtain ⟨u,hu⟩ := hA (Function.extend f v 0)
  exact ⟨u, funext fun z => (congrFun hu (f z)).trans (hf.extend_apply ..)⟩

lemma exists_inverse [Finite Y] [DecidableEq Y] (h : Onto A) :
    ∃ B : Matrix X Y R, A * B = 1 :=
  mulVec_surjective_iff_exists_right_inverse.mp h

lemma of_inverse [Finite Y] [DecidableEq Y] (B : Matrix X Y R) (h : A * B = 1) :
    Onto A :=
  mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, h⟩

lemma map [Finite Y] {S : Type} [Semiring S] (h : Onto A) (f : R →+* S) :
    Onto (A.map f) := by
  obtain ⟨B, e⟩ := h.exists_inverse
  apply of_inverse (B.map f)
  rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]

variable [Fintype Z] {B : Matrix T Z R}

lemma kron (hA : Onto A) (hB : Onto B) : Onto (A ⊗ₖ B) := fun v => by
  choose u hu using fun t => hA (fun y => v (y,t))
  choose w hw using fun x => hB (fun t => u t x)
  refine ⟨Function.uncurry w, ?_⟩
  ext ⟨y,t⟩
  rw [kron_mulVec]
  simp [Function.uncurry, hw, hu]

lemma blocks (hA : Onto A) (hB : Onto B) : Onto (fromBlocks A 0 0 B) := fun v => by
  obtain ⟨a,ha⟩ := hA (v ∘ Sum.inl)
  obtain ⟨b,hb⟩ := hB (v ∘ Sum.inr)
  refine ⟨Sum.elim a b, ?_⟩
  simp [fromBlocks_mulVec, ha, hb]

end Onto
end

lemma Onto.run [Fintype X] [Finite Y] [Fintype J] {A : Matrix Y X (Laurent J)}
    (h : Onto A) (σ : ℂ →+* ℂ) (z : J → ℂˣ) : Surj (Laurent.run σ z A) :=
  h.map (Laurent.eval σ z)

/-- A row test; full rank everywhere on the torus. -/
structure Row (J X : Type) where
  portLayout : PortLayout
  mat : Matrix X portLayout.port (Laurent J)
  surj : Onto mat

namespace Row

section data

abbrev prod (g : Row J X) (h : Row J Y) : Row J (X × Y) where
  portLayout := g.portLayout.prod h.portLayout
  mat := g.mat ⊗ₖ h.mat
  surj := g.surj.kron h.surj

abbrev push (g : Row J X) [Fintype X] (M : Matrix Y X (Laurent J)) (h : Onto M) : Row J Y where
  portLayout := g.portLayout
  mat := M * g.mat
  surj := h.mul g.surj

abbrev rows (g : Row J X) (f : Y → X) (hf : Function.Injective f) : Row J Y where
  portLayout := g.portLayout
  mat := g.mat.submatrix f id
  surj := g.surj.rows hf

variable [Fintype I] [Nonempty I] {A : I → Type} (g : ∀ i, Row J (A i))

def sigmaMat : Matrix (Sigma A) (PortLayout.sigma (fun i => (g i).portLayout)).port (Laurent J) :=
  Matrix.of fun z => Function.extend (PortLayout.tag _ z.1) ((g z.1).mat z.2) 0

theorem sigmaMat_mulVec (v : (PortLayout.sigma (fun i => (g i).portLayout)).port → (Laurent J))
    (i : I) (x : A i) :
    ((sigmaMat g) *ᵥ v) ⟨i,x⟩ = ((g i).mat *ᵥ (v ∘ PortLayout.tag (fun i => (g i).portLayout) i)) x := by
  unfold sigmaMat mulVec dotProduct
  dsimp
  symm
  apply Fintype.sum_of_injective _ (PortLayout.tag_injective (fun i => (g i).portLayout) i)
  · intro p hp
    rw [Function.extend_apply' _ _ _ hp, Pi.zero_apply, zero_mul]
  · intro p
    rw [(PortLayout.tag_injective ..).extend_apply]

/-- Tagged direct sum. -/
abbrev sigma : Row J (Sigma A) where
  portLayout := PortLayout.sigma (fun i => (g i).portLayout)
  mat := sigmaMat g
  surj u := by
    let m := fun i => (g i).portLayout
    choose v hv using fun i => (g i).surj (fun x => u ⟨i,x⟩)
    let w := Function.extend (fun z : Σ i, (m i).port => PortLayout.tag m z.1 z.2)
      (fun z => v z.1 z.2) 0
    refine ⟨w,?_⟩
    ext ⟨i,x⟩
    have e : w ∘ PortLayout.tag m i = v i :=
      funext fun p => (PortLayout.tag_sigma_injective m).extend_apply (fun z => v z.1 z.2) 0 ⟨i,p⟩
    rw [sigmaMat_mulVec, e, hv]

theorem sigma_mat_tag (i : I) (x : A i) (p : (g i).portLayout.port) :
    (sigma g).mat ⟨i,x⟩ (PortLayout.tag (fun i => (g i).portLayout) i p) = (g i).mat x p :=
  (PortLayout.tag_injective (fun i => (g i).portLayout) i).extend_apply ((g i).mat x) 0 p

theorem sigma_mat_eq_zero (i : I) (x : A i) (q : (sigma g).portLayout.port)
    (hq : q ∉ Set.range (PortLayout.tag (fun i => (g i).portLayout) i)) :
    (sigma g).mat ⟨i,x⟩ q = 0 :=
  Function.extend_apply' (f := PortLayout.tag (fun i => (g i).portLayout) i) ((g i).mat x) 0 q hq

end data

variable (t : Row J X)

/-- Volume bridge room certificate. -/
def HasRoom (d : ℝ) : Prop :=
  Room t.portLayout.net d (fun j => ∃ i, t.mat i j ≠ 0)

theorem hasRoom_mono {d e : ℝ} (h : t.HasRoom d) (hle : d ≤ e) : t.HasRoom e :=
  Room.mono h hle (fun _ => id)

theorem hasRoom_port : t.HasRoom (Fintype.card t.portLayout.port) :=
  Room.full _ _

theorem hasRoom_rows (r : Y → X) (hr : Function.Injective r)
    {d : ℝ} (h : t.HasRoom d) : (t.rows r hr).HasRoom d :=
  Room.mono h le_rfl (fun _ ⟨i,hi⟩ => ⟨r i,hi⟩)

section
variable [Fintype X] (M : Matrix Y X (Laurent J)) (hM : Onto M)

theorem hasRoom_push {d : ℝ} (h : t.HasRoom d) :
    (t.push M hM).HasRoom d := by
  apply Room.mono h le_rfl
  rintro j ⟨i,hi⟩
  by_contra! h
  exact hi (show (M * t.mat) i j = 0 by rw [Matrix.mul_apply]; simp [h])

end

section

variable [Fintype I] [Nonempty I] {A : I → Type} (ts : ∀ i, Row J (A i))

private theorem slice (i : I) {d : ℝ} (hd : 0 ≤ d) (h : (ts i).HasRoom d) :
    Room (sigma ts).portLayout.net d (fun q => ∃ x, (sigma ts).mat ⟨i,x⟩ q ≠ 0) := by
  refine Room.push h hd (f := PortLayout.tag (fun i => (ts i).portLayout) i)
    (fun _ _ _ => (PortLayout.tag_rel (fun i => (ts i).portLayout) i _ _ _).mpr) ?_
  rintro q ⟨x,hx⟩
  have hq : q ∈ Set.range (PortLayout.tag (fun i => (ts i).portLayout) i) := by
    by_contra h
    exact hx (sigma_mat_eq_zero ts i x q h)
  obtain ⟨p,rfl⟩ := hq
  exact ⟨p, ⟨x, fun he => hx ((sigma_mat_tag ts i x p).trans he)⟩, rfl⟩

end

local instance (priority := 2000) (m : Bool → PortLayout) :
    Fintype (PortLayout.sigma m).port := (PortLayout.sigma m).fintype

theorem hasRoom_sigma_bool {A : Bool → Type} (ts : ∀ i, Row J (A i))
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, (ts i).HasRoom d) :
    (sigma ts).HasRoom (d * 2 ^ (sigma ts).portLayout.sites.card) := by
  apply Room.mono (Room.merge _ (fun _ ha => (PortLayout.mem_sites ..).mpr (.inr ha)) hd
    (slice ts false hd (h _)) (slice ts true hd (h _))) le_rfl
  rintro q ⟨⟨i,x⟩,hx⟩
  cases i
  · exact Or.inl ⟨x,hx⟩
  exact Or.inr ⟨x,hx⟩

open Tensor in
theorem hasRoom_prod (u : Row J Y) {d e : ℝ} (h : t.HasRoom d) (k : u.HasRoom e) :
    (t.prod u).HasRoom (d*e) := by
  obtain ⟨p,hp,hp0,hp1,hpm⟩ := h
  obtain ⟨q,hq,hq0,hq1,hqm⟩ := k
  refine ⟨_, hp.tmul hq, fun _ => mul_nonneg (hp0 _) (hq0 _), ?_, ?_⟩
  · change ∑ x : t.portLayout.port × u.portLayout.port, p x.1 * q x.2 = 1
    simp [Fintype.sum_prod_type, ← Finset.mul_sum, hp1, hq1]
  · rintro ⟨a,b⟩ ⟨⟨i,j⟩,hn⟩
    change t.mat i a * u.mat j b ≠ 0 at hn
    change 1 ≤ d*e*(p a * q b)
    rw [mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le (hpm a ⟨i,left_ne_zero_of_mul hn⟩)
      (hqm b ⟨j,right_ne_zero_of_mul hn⟩)

private theorem gen_congr {m : PortLayout} {A B : Matrix X m.port ℂ}
    {ha : Surj A} {hb : Surj B} (h : ∀ i j, A i j = B i j) :
    Gen.mk m A ha = Gen.mk m B hb := by
  cases Matrix.ext h
  rfl

variable [Fintype J] [Fintype X] [Fintype Y]

/-- Apply σ to the coefficients, then evaluate variables. -/
abbrev eval (σ : ℂ →+* ℂ) (z : J → ℂˣ) : Gen X where
  portLayout := t.portLayout
  mat := Laurent.run σ z t.mat
  surj := t.surj.run σ z

theorem eval_mat (σ : ℂ →+* ℂ) (z : J → ℂˣ) :
    (t.eval σ z).mat = Laurent.run σ z t.mat := rfl

theorem eval_rows (r : Y → X) (hr : Function.Injective r) (σ : ℂ →+* ℂ) (z : J → ℂˣ) :
    (t.rows r hr).eval σ z = (t.eval σ z).rows r hr := rfl

theorem eval_prod (s : Row J Y) (σ : ℂ →+* ℂ) (z : J → ℂˣ) :
    (t.prod s).eval σ z = (t.eval σ z).prod (s.eval σ z) := by
  apply gen_congr
  rintro ⟨i,j⟩ ⟨a,b⟩
  exact map_mul (Laurent.eval σ z) (t.mat i a) (s.mat j b)

theorem eval_push (M : Matrix Y X (Laurent J)) (h : Onto M) (σ : ℂ →+* ℂ) (z : J → ℂˣ) :
    (t.push M h).eval σ z = (t.eval σ z).push (Laurent.run σ z M) (h.run σ z) := by
  apply gen_congr
  intro i j
  exact congrFun (congrFun (Laurent.run_mul σ z M t.mat) i) j

theorem eval_sigma [Fintype I] [Nonempty I] {A : I → Type} [∀ i, Fintype (A i)]
    (ts : ∀ i, Row J (A i)) (σ : ℂ →+* ℂ) (z : J → ℂˣ) :
    (sigma ts).eval σ z = Gen.sigma (fun i => (ts i).eval σ z) := by
  apply gen_congr
  rintro ⟨i,x⟩ q
  change Laurent.eval σ z ((sigma ts).mat ⟨i,x⟩ q) =
      (Gen.sigma (fun i => (ts i).eval σ z)).mat ⟨i,x⟩ q
  by_cases hq : q ∈ Set.range (PortLayout.tag (fun i => (ts i).portLayout) i)
  · obtain ⟨p,rfl⟩ := hq
    rw [sigma_mat_tag]
    exact (Gen.sigma_mat_tag (fun i => (ts i).eval σ z) i x p).symm
  rw [sigma_mat_eq_zero _ _ _ _ hq,
      Gen.sigma_mat_eq_zero (fun i => (ts i).eval σ z) _ _ _ hq, map_zero]

/-- Validity of a test with room bound d, price error e and cost c.
Height uses classical decidable equality on the portLayout port. -/
structure Valid (r : Row J X) (μ : Places.Law) (d e c : ℝ) : Prop where
  one : 1 ≤ d
  rad : r.portLayout.rad ≤ e
  room : r.HasRoom d
  paid : Laurent.Paid μ c r.mat
  small (σ z) : (r.eval σ z).Small e d

end Row

end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.LocalCoupling
section

/-!
# Couplings for p-adic places

A positive mean on pairs of embeddings and local prices projects to the
p-adic marginal of a product-formula law. A bridge inequality compares
two layouts, charging the places away from p by their norms.

The setup adapts the complex coupling in `Schanuel.Places.ConicProfile`.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence

open Tensor Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue Places

variable {p : ℕ} [Fact p.Prime] [UltrametricAbsoluteValue ℂ] {X : Type}

namespace PadicSchanuel.LocalWeights.LocalPriceExtension

open OAI.NumberTheory.Transcendence.PadicSchanuel

/-- Arithmetic field represented in the cloud field (via C_p). -/
def emb (u : LocalPriceExtension p) (σ : ProductFormula.PadicAlgEquiv p) : ℂ →+* ℂ :=
  u.ι.comp σ.toAlgHom.toRingHom

variable (u : LocalPriceExtension p) (σ : ProductFormula.PadicAlgEquiv p)

lemma emb_apply (x) : u.emb σ x = u.ι (σ x) := rfl

lemma norm_emb (x) : ν (u.emb σ x) = ‖σ x‖ := u.norm _

lemma eu_up [Fintype X] (x : X → ℂ_[p]) :
    vectorSupNorm (u.ι ∘ x) = vectorSupNorm x := by
  apply le_antisymm
  · exact vectorSupNorm_le (vectorSupNorm_nonneg _) (fun i => (u.norm _).le.trans (norm_le_vectorSupNorm x i))
  · exact vectorSupNorm_le (vectorSupNorm_nonneg _) (fun i => (u.norm _).ge.trans (norm_le_vectorSupNorm (u.ι ∘ x) i))

lemma lmax_eq [Fintype X] [Nonempty X] (x : X → ℂ) :
    (ProductFormula.padicPlace σ).lmax x = Real.log (vectorSupNorm (u.emb σ ∘ x)) := by
  refine congrArg Real.log (show (⨆ i, (ProductFormula.padicPlace σ).abv (x i)) = _ from ?_)
  apply le_antisymm
  · exact ciSup_le fun i => (u.norm_emb σ _).ge.trans (norm_le_vectorSupNorm (u.emb σ ∘ x) i)
  · obtain ⟨i, hi⟩ := exists_norm_eq_vectorSupNorm (u.emb σ ∘ x)
    rw [hi, Function.comp_apply, u.norm_emb]
    exact le_ciSup (f := fun i => (ProductFormula.padicPlace σ).abv (x i)) (Set.finite_range _).bddAbove i

end PadicSchanuel.LocalWeights.LocalPriceExtension

namespace PadicSchanuel.PlaceComparison

structure PadicSample (u : LocalPriceExtension p) (v : Profile) (t : ℝ) where
  σ : ProductFormula.PadicAlgEquiv p
  P : NonarchimedeanPrice ℂ t
  friendly : LocalProfileBound P v (u.emb σ) ⊤

variable {u : LocalPriceExtension p} {v : Profile} {t : ℝ}

instance [Small.{0} (NonarchimedeanPrice ℂ t)] : Small.{0} (PadicSample u v t) :=
  small_of_injective (f := fun s => (s.σ, s.P))
    (fun a b h => by cases a; cases b; cases Prod.mk.inj h; congr)

abbrev PadicSample.π (s : PadicSample u v t) : ℂ →+* ℂ :=
  u.emb s.σ

abbrev PadicSampleLogBounded : (PadicSample u v t → ℝ) → Prop :=
  LogBoundedOn (fun s => ProductFormula.padicPlace s.σ)

structure PadicJointMean (μ : ProductFormula.Law p) (u : LocalPriceExtension p) (v : Profile) (t : ℝ) where
  paid : (PadicSample u v t → ℝ) →ₗ[ℝ] ℝ
  nonneg : ∀ {f}, PadicSampleLogBounded f → (∀ s, 0 ≤ f s) → 0 ≤ paid f
  project (f : ProductFormula.PadicAlgEquiv p → ℝ) : paid (fun s => f s.σ) = μ.paid f
  bridge {X : Type} [Fintype X] [Nonempty X] {L L' : Layout Plane X} {r : ℝ}
    (h : Move t L L' r) (x : X → ℂ) (hx : x ≠ 0) :
    2 * ice v L' x - ice v L x + r ≤
      paid (fun s => s.P.log L (s.π ∘ x)) +
        t * (μ.arch (fun σ => Real.log (eu (σ ∘ x))) +
          μ.unpaid (fun w => (ProductFormula.awayPlace w).lmax x))

def HasLocalCouplings (u : LocalPriceExtension p) (v : Profile) (μ : ProductFormula.Law p) : Prop :=
  Places.Source v μ.toLaw ∧ ∀ t : ℝ, 0 < t → Nonempty (PadicJointMean μ u v t)

lemma PadicSampleLogBounded.const (c : ℝ) :
    PadicSampleLogBounded (fun _ : PadicSample u v t => c) :=
  (ProductFormula.PadicLogBounded.const c).comp _

lemma PadicSampleLogBounded.bdd {f : PadicSample u v t → ℝ} (c : ℝ) (h : ∀ s, |f s| ≤ c) :
    PadicSampleLogBounded f :=
  (PadicSampleLogBounded.const c).mono_abs h

namespace PadicJointMean

variable {μ : ProductFormula.Law p} (ℬ : PadicJointMean μ u v t)

@[simp] lemma const (c : ℝ) : ℬ.paid (fun _ => c) = c :=
  (ℬ.project (fun _ => c)).trans (μ.paid_const c)

lemma mono {f g} (hf : PadicSampleLogBounded f) (hg : PadicSampleLogBounded g) (h : ∀ s, f s ≤ g s) :
    ℬ.paid f ≤ ℬ.paid g := by
  rw [← sub_nonneg, ← mean_sub]
  exact ℬ.nonneg (hg.sub hf) (fun s => sub_nonneg.mpr (h s))

include ℬ

lemma nonempty : Nonempty (PadicSample u v t) := by
  by_contra! he
  have e : (fun _ : PadicSample u v t => (1:ℝ)) = (fun _ => 0) := Subsingleton.elim ..
  exact one_ne_zero ((ℬ.const 1).symm.trans ((congrArg ℬ.paid e).trans (ℬ.const 0)))

lemma tpos : 0 < t := ℬ.nonempty.some.P.tpos

end PadicJointMean

namespace PadicSample

variable (s : PadicSample u v t)

lemma π_apply (x : ℂ) : s.π x = u.ι (s.σ x) := rfl
lemma norm_π (x : ℂ) : ν (s.π x) = ‖s.σ x‖ := u.norm _

lemma conjugated_ne {x : X → ℂ} (hx : x ≠ 0) : s.π ∘ x ≠ 0 :=
  fun h => hx (funext fun i => s.π.injective ((congrFun h i).trans (map_zero s.π).symm))

variable [Finite X] [Nonempty X]

lemma upper (L : Layout Plane X) (x : X → ℂ) :
    s.P.log L (s.π ∘ x) ≤ ice v L x + t * (ProductFormula.padicPlace s.σ).lmax x := by
  let := Fintype.ofFinite X
  by_cases hx : x = 0
  · simp [hx, show s.π ∘ 0 = (0 : X → ℂ) from funext fun _ => map_zero _,
      NonarchimedeanPrice.log, s.P.zero, ice, v.zero]
  have hp := zero_lt_one.trans_le (v.one_le L hx)
  have hx' := s.conjugated_ne hx
  have he := vectorSupNorm_pos hx'
  rw [u.lmax_eq, ice, ← Real.log_rpow he, ← Real.log_mul hp.ne' (Real.rpow_pos_of_pos he _).ne']
  exact Real.log_le_log (s.P.pos L hx') (s.friendly.upper L (by simp))

lemma lower (L : Layout Plane X) (x : X → ℂ) :
    t * (ProductFormula.padicPlace s.σ).lmax x ≤ s.P.log L (s.π ∘ x) := by
  let := Fintype.ofFinite X
  by_cases hx : x = 0
  · simp [hx, show s.π ∘ 0 = (0 : X → ℂ) from funext fun _ => map_zero _,
      NonarchimedeanPrice.log, s.P.zero]
  have he := vectorSupNorm_pos (s.conjugated_ne hx)
  rw [u.lmax_eq, ← Real.log_rpow he]
  exact Real.log_le_log (Real.rpow_pos_of_pos he _) (s.P.eu_le L _)

end PadicSample

lemma PadicSampleLogBounded.price [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → ℂ) :
    PadicSampleLogBounded (fun s : PadicSample u v t => s.P.log L (s.π ∘ x)) :=
  ((LogBoundedOn.lmax x).const_mul t).sandwich
    ((PadicSampleLogBounded.const (ice v L x)).add ((LogBoundedOn.lmax x).const_mul t))
    (fun s => s.lower L x) (fun s => s.upper L x)

end PadicSchanuel.PlaceComparison
end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

open Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

/-- Both thermal bridges within reach (after adjusting any split law). -/
def GlobalCouplingExistence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ (_ : HasFullValueGroup) (u : LocalPriceExtension p) (v : Profile),
    v.Tight ∧ Score.Conic v ∧ ProductFormula.Adjustable (HasLocalCouplings u v)

end OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.LaurentCost
section

/-!
# Common cost of a Laurent matrix test

Both places use the same logarithmic radii multiplied by their
respective charges. At a fixed comparison radius, bound the local cost
by the common cost plus a matrix height term. Conversely, bound the common
cost by expected local costs optimized over phases. Additivity under
tensor products permits simultaneous lower bounds for different tests.

These estimates adapt the complex volume comparison to Laurent
polynomials.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open PeriodRelations Schanuel Presentation ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue Places PlaceComparison
open Tensor Tensor.Flat
open scoped Classical

variable {p : ℕ} [Fact p.Prime] [HasFullValueGroup]

namespace Power

/-- Temperature/height and move-rate penalty, at step-size `g`. -/
def penalty (t g c d N : ℝ) : ℝ :=
  t * c + 4*g * (Real.log d - Real.log N) + t^2/g * Real.log d

variable {J X : Type} {u : LocalPriceExtension p} {v : Profile} {t : ℝ}

def Radius (r : J → ℝ) (t : ℝ) (z : J → ℂˣ) : Prop :=
  ∀ j, ‖(z j : ℂ)‖ = Real.exp (r j / t)

def Radiusₚ (r : J → ℝ) (t : ℝ) (z : J → ℂˣ) : Prop :=
  ∀ j, ν (z j : ℂ) = Real.exp (r j / t)

def Realize (u : LocalPriceExtension p) (r : J → ℝ) (t : ℝ) (z : J → ℂˣ) : Prop :=
  ∀ j, (∃ x : ℂ_[p], ‖x‖ = Real.exp (r j / t)) → (z j : ℂ) ∈ Set.range u.ι

variable [Fintype J] [Fintype X]

def warm (A : Row J X) (h : ℝ) (s : Sample v t) (z : J → ℂˣ) : ℝ :=
  (A.eval s.σ.toAlgHom.toRingHom z).fee ⟨t, s.P, .east⟩ h

def warmₚ (A : Row J X) (h : ℝ) (s : PadicSample u v t) (z : J → ℂˣ) : ℝ :=
  Real.log (if _ : Nonempty X then
    s.P.ρ (A.portLayout.scene (Side.east.hub h) X) (vec (A.eval s.π z).mat)
  else 0) - h * Real.log (Fintype.card X)

end Power

open Power

structure Power (μ : ProductFormula.Law p) (u : LocalPriceExtension p) (v : Profile)
    (J : Type) [Fintype J] (r : J → ℝ) where
  fee : ∀ {X : Type} [Fintype X], Row J X → ℝ → ℝ
  anti {X : Type} [Fintype X] (A : Row J X) : Antitone (fee A)
  bdd {X : Type} [Fintype X] (A : Row J X) : BddBelow (Set.range (fee A))
  empty {X : Type} [Fintype X] [IsEmpty X] (A : Row J X) (h : ℝ) : fee A h = 0
  prod {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      (A : Row J X) (B : Row J Y) (h : ℝ) :
    fee (A.prod B) h = fee A h + fee B h
  upper {X : Type} [Fintype X] [Nonempty X]
      (A : Row J X) (h : ℝ) {t : ℝ} (s : Sample v t)
      {z : J → ℂˣ} (hz : Radius r t z)
      {c : ℝ} (hc : Laurent.Pays (.arch s.σ) c A.mat) :
    warm A h s z ≤ fee A h + t*c
  lower {X : Type} [Fintype X] [Nonempty X]
      (A : Row J X) (h : ℝ) {t : ℝ} (b : JointMean μ.toLaw v t)
      {g d c : ℝ} (hg : 0 < g)
      (hx : Fintype.card X ≤ d)
      (hr : A.HasRoom d) (hc : Laurent.Paid μ.toLaw c A.mat)
      {f} (hf : SampleLogBounded f)
      (hf' : ∀ s z, Radius r t z → warm A h s z ≤ f s) :
    2 * fee A (h+2*g) - fee A h - penalty t g c d (Fintype.card X) ≤ b.arch f
  upperₚ {X : Type} [Fintype X] [Nonempty X]
      (A : Row J X) (h : ℝ) {t : ℝ} (s : PadicSample u v t)
      {z : J → ℂˣ} (hz : Radiusₚ r t z)
      {c : ℝ} (hc : Laurent.Pays (ProductFormula.padicPlace s.σ) c A.mat) :
    warmₚ A h s z ≤ fee A h + t*c
  lowerₚ {X : Type} [Fintype X] [Nonempty X]
      (A : Row J X) (h : ℝ) {t : ℝ} (b : PadicJointMean μ u v t)
      {g d c : ℝ} (hg : 0 < g)
      (hx : Fintype.card X ≤ d)
      (hr : A.HasRoom d) (hc : Laurent.Paid μ.toLaw c A.mat)
      {f} (hf : PadicSampleLogBounded f)
      (hf' : ∀ s z, Radiusₚ r t z → Realize u r t z → warmₚ A h s z ≤ f s) :
    2 * fee A (h+2*g) - fee A h - penalty t g c d (Fintype.card X) ≤ b.paid f

/-- Common-price theorem. -/
def HasCommonLaurentCost : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [HasFullValueGroup] (μ : ProductFormula.Law p) (u : LocalPriceExtension p) (v : Profile),
    v.Tight → Score.Conic v → PlaceComparison.HasLocalCouplings u v μ →
    ∀ (J : Type) [Fintype J] (r : J → ℝ), Nonempty (Power μ u v J r)

end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

end
end
