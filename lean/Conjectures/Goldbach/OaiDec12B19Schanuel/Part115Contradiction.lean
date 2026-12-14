import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part073Phase
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part035Reindex
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.Matrix
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part000Arcs
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part049Disc
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part057Measurement
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part058DiskProducts
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part062Length
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part066Transport
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part077Rigidity
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part084Generation
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part089Path
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part111Synchronization

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

private lemma invProdEq115 {G : Type*} [Group G] (x y : G) : (x*y)⁻¹ = y⁻¹*x⁻¹ := mul_inv_rev _ _

-- OAI.NumberTheory.Transcendence.Shared.Matrix.ShiftMore
section

/-! # More lemmas for matrices on ℤ-graded groups -/

section
namespace OAI.NumberTheory.Transcendence
open Matrix

variable {m n l R S : Type*} {d : m → ℤ} {e : n → ℤ} {f : l → ℤ} {a b : ℤ}
variable {M : Matrix m n R} {N : Matrix n l R}

theorem shiftPart_zero [Zero R] : shiftPart d e a (0 : Matrix m n R) = 0 :=
  ShiftHomog.zero.part_eq

theorem shiftPart_add [AddZeroClass R] (M M' : Matrix m n R) :
    shiftPart d e a (M+M') = shiftPart d e a M + shiftPart d e a M' := by
  ext i j
  simp only [shiftPart_apply, Matrix.add_apply]
  split
  · rfl
  · exact (add_zero _).symm

theorem shiftPart_sub [AddGroup R] (M M' : Matrix m n R) :
    shiftPart d e a (M-M') = shiftPart d e a M - shiftPart d e a M' := by
  ext i j
  simp only [shiftPart_apply, Matrix.sub_apply]
  split
  · rfl
  · exact (sub_self _).symm

section
variable [Zero R] [Zero S]

theorem shiftPart_map' (M : Matrix m n R) (g : R → S) (hg : g 0 = 0) :
    shiftPart d e a (M.map g) = (shiftPart d e a M).map g := by
  ext i j
  simp only [shiftPart_apply, map_apply, apply_ite g, hg]

variable {F : Type*} [FunLike F R S] [ZeroHomClass F R S]

theorem shiftPart_map (M : Matrix m n R) (g : F) :
    shiftPart d e a (M.map g) = (shiftPart d e a M).map g :=
  shiftPart_map' M g (map_zero g)

theorem ShiftGE.map (h : ShiftGE d e a M) (g : F) :
    ShiftGE d e a (M.map g) :=
  h.map' g (map_zero g)

theorem ShiftHomog.map (h : ShiftHomog d e a M) (g : F) :
    ShiftHomog d e a (M.map g) :=
  h.map' g (map_zero g)

end

theorem shiftPart_smul [Zero R] [SMulZeroClass S R] (s : S) (M : Matrix m n R) :
    shiftPart d e a (s • M) = s • shiftPart d e a M :=
  shiftPart_map' M (s • ·) (smul_zero s)

theorem continuous_shiftPart [Zero R] [TopologicalSpace R] :
    Continuous (shiftPart (R := R) d e a) := by
  refine continuous_matrix fun i j => ?_
  simp only [shiftPart_apply]
  by_cases h : d i - e j = a
  · simpa only [ite_eq_left h] using (continuous_id' (X := Matrix m n R)).matrix_elem i j
  · simp only [ite_eq_right h]; exact continuous_const

section
variable [Fintype n] [NonUnitalNonAssocSemiring R]

theorem ShiftGE.part_mul_zero (h : ShiftGE d e a M) (h' : ShiftGE e f 0 N) :
    shiftPart d f a (M*N) = shiftPart d e a M * shiftPart e f 0 N := by
  have := h.part_mul h'
  rwa [add_zero] at this

theorem ShiftGE.part_zero_mul (h : ShiftGE d e 0 M) (h' : ShiftGE e f b N) :
    shiftPart d f b (M*N) = shiftPart d e 0 M * shiftPart e f b N := by
  have := h.part_mul h'
  rwa [zero_add] at this

theorem ShiftHomog.part_mul_left (h : ShiftHomog d e 0 M) (N : Matrix n l R) :
    shiftPart d f b (M*N) = M * shiftPart e f b N := by
  ext i j
  simp only [shiftPart_apply, Matrix.mul_apply, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases heq : d i = e k
  · rw [heq, mul_ite_zero]
  · rw [h (sub_ne_zero.mpr heq)]
    simp

theorem ShiftHomog.part_mul_right (h : ShiftHomog e f 0 N) (M : Matrix m n R) :
    shiftPart d f a (M*N) = shiftPart d e a M * N := by
  ext i j
  simp only [shiftPart_apply, Matrix.mul_apply, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases heq : e k = f j
  · rw [heq, ite_zero_mul]
  · rw [h (sub_ne_zero.mpr heq)]
    simp

end

variable [Fintype m] [DecidableEq m] [CommRing R] {P : Matrix m m R}

theorem ShiftGE.unit_grade (h : ShiftGE d d 0 P) (hP : IsUnit P) :
    IsUnit (shiftPart d d 0 P) := by
  obtain ⟨u, rfl⟩ := hP
  refine .of_mul_eq_one (shiftPart d d 0 u⁻¹.val) ?_
  rw [← h.part_mul_zero h.inv, Units.mul_inv, shiftPart_zero_one]

theorem ShiftGE.unit_of_unip (h : ShiftGE d d 0 P) (he : shiftPart d d 0 P = 1) :
    IsUnit P := by
  have := h.sub_part
  rw [he, zero_add] at this
  simpa using this.isNilpotent.isUnit_one_add

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Specialization.Triangular
section

/-!
# Triangular normalization of a transverse arc

In the basis at the center, a holomorphic upper block-triangular change of frame gives a lower
block-unitriangular representative of the flag. The defining linear system is invertible near
the center because its operator there is the identity. Griffiths transversality then confines
the logarithmic derivative to the first block subdiagonal.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.Arc

open Matrix Filter Topology
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma Hol.coor {A : Arc ι} (h : A.Hol) : AnalyticAt ℂ A.coor 0 := by
  have han : AnalyticAt ℂ Ring.inverse (A.mat 0) :=
    analyticAt_inverse (A.basis 0)
  exact (han.comp h).congr (Eventually.of_forall fun z => Ring.inverse_unit (A.basis z))

/-- Invert an analytic family of endomorphisms through the identity
and evaluate on a fixed vector. -/
private lemma analytic_solve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {L : ℂ → E →L[ℂ] E} (han : AnalyticAt ℂ L 0) (hL : L 0 = 1) (v : E) :
    ∃ X : ℂ → E, AnalyticAt ℂ X 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), L z (X z) = v := by
  have hu0 : IsUnit (L 0) := hL ▸ isUnit_one
  have hi : AnalyticAt ℂ Ring.inverse (L 0) := analyticAt_inverse hu0.unit
  refine ⟨fun z => Ring.inverse (L z) v, ?_, ?_⟩
  · exact ((ContinuousLinearMap.apply ℂ E v).analyticAt _).comp (hi.comp han)
  · filter_upwards [han.continuousAt (Units.isOpen.mem_nhds hu0)] with z hz
    have hu : IsUnit (L z) := hz
    exact congrArg (fun l : E →L[ℂ] E => l v) (Ring.mul_inverse_cancel _ hu)

private def up (d : ι → ℤ) : (Matrix ι ι ℂ) →L[ℂ] (Matrix ι ι ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Matrix.of fun i j => if d i ≤ d j then x i j else 0
      map_add' := by
        intro x y
        ext i j
        simp only [Matrix.of_apply, Matrix.add_apply]
        split
        · rfl
        · rw [zero_add]
      map_smul' := by
        intro s x
        ext i j
        simp only [Matrix.of_apply, Matrix.smul_apply]
        split
        · rfl
        · rw [smul_zero] }

private theorem fac_eq (d : ι → ℤ) {u b : (Matrix ι ι ℂ)}
    (h : b + up d ((u - 1)*b) = 1) :
    ShiftGE (fun i => -d i) (fun i => -d i) 0 b ∧ ShiftGE d d 1 (u*b - 1) := by
  have he (i j) :
      b i j + (if d i ≤ d j then (u*b - b) i j else 0) = (1 : (Matrix ι ι ℂ)) i j := by
    rw [Matrix.sub_mul, Matrix.one_mul] at h
    exact congrArg (fun x => x i j) h
  constructor
  · intro i j hij
    dsimp only at hij
    specialize he i j
    rw [ite_eq_right (by omega), add_zero,
      Matrix.one_apply_ne (by rintro rfl; omega)] at he
    exact he
  · intro i j hij
    specialize he i j
    rw [ite_eq_left (by omega), Matrix.sub_apply, add_sub_cancel] at he
    rw [Matrix.sub_apply, he, sub_self]

private lemma analytic_solve_mul {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    [CompleteSpace E] (P : E →L[ℂ] E) {u : ℂ → E} (han : AnalyticAt ℂ u 0) (h0 : u 0 = 1) :
    ∃ c : ℂ → E, AnalyticAt ℂ c 0 ∧ c 0 = 1 ∧ ∀ᶠ z in 𝓝 (0 : ℂ),
      c z + P ((u z - 1) * c z) = 1 := by
  let A := (ContinuousLinearMap.compL ℂ E E E P).comp (ContinuousLinearMap.mul ℂ E)
  let L (z : ℂ) := 1 + A (u z - 1)
  have hL : AnalyticAt ℂ L 0 :=
    analyticAt_const.add ((A.analyticAt _).comp (han.sub analyticAt_const))
  have hL0 : L 0 = 1 := by simp [L, h0]
  obtain ⟨c, hc, he⟩ := analytic_solve hL hL0 1
  have hc0 := he.self_of_nhds
  rw [hL0] at hc0
  exact ⟨c, hc, hc0, he⟩

/-- Local analytic LU factorization. `b` is upper triangular;
`u * b` is lower block-unitriangular. -/
lemma analytic_fac (d : ι → ℤ) {u : ℂ → (Matrix ι ι ℂ)}
    (han : AnalyticAt ℂ u 0) (h0 : u 0 = 1) :
    ∃ b : ℂ → GL ι ℂ, b 0 = 1 ∧ AnalyticAt ℂ (fun z => (b z).val) 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ),
        ShiftGE (fun i => -d i) (fun i => -d i) 0 (b z).val ∧
        ShiftGE d d 1 (u z * (b z).val - 1) := by
  obtain ⟨c, hc, hc0, he⟩ := analytic_solve_mul (up d) han h0
  classical
  let b : ℂ → GL ι ℂ := fun z => if hz : IsUnit (c z) then hz.unit else 1
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), (b z).val = c z := by
    have hun : IsUnit (c 0) := hc0 ▸ isUnit_one
    filter_upwards [hc.continuousAt (Units.isOpen.mem_nhds hun)] with z hz
    change IsUnit (c z) at hz
    dsimp only [b]
    rw [dite_eq_left hz]
    rfl
  refine ⟨b, Units.ext (hb.self_of_nhds.trans hc0),
    hc.congr (hb.mono fun _ h => h.symm), ?_⟩
  filter_upwards [he, hb] with z hez hbz
  rw [hbz]
  exact fac_eq _ hez

omit [DecidableEq ι] in
private theorem deriv_support (d : ι → ℤ) (k : ℤ) {f : ℂ → (Matrix ι ι ℂ)} {z : ℂ} {c : (Matrix ι ι ℂ)}
    (hf : DifferentiableAt ℂ f z)
    (h : ∀ᶠ y in 𝓝 z, ShiftGE d d k (f y - c)) :
    ShiftGE d d k (deriv f z) := by
  intro i j hij
  let e := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  have hd := e.hasFDerivAt.comp_hasDerivAt z hf.hasDerivAt
  have hg : e ∘ f =ᶠ[𝓝 z] fun _ => c i j :=
    h.mono fun _ hy => sub_eq_zero.mp (hy hij)
  exact hd.unique ((hasDerivAt_const z (c i j)).congr_of_eventuallyEq hg)

private theorem gauge (d : ι → ℤ) {a b : ℂ → GL ι ℂ} {z : ℂ}
    (ha : DifferentiableAt ℂ (fun w => (a w).val) z)
    (hb : DifferentiableAt ℂ (fun w => (b w).val) z)
    (ht : ShiftGE d d (-1) ((a z)⁻¹.val * deriv (fun w => (a w).val) z))
    (hu : ∀ᶠ w in 𝓝 z, ShiftGE d d 0 (b w).val)
    (C : GL ι ℂ) :
    ShiftGE d d (-1) ((C * (a z * b z))⁻¹.val *
      deriv (fun w => C.val * ((a w).val * (b w).val)) z) := by
  erw [deriv_const_mul C.val (ha.fun_mul hb), deriv_fun_mul ha hb]
  rw [invProdEq115,
    GeneralLinearGroup.coe_mul, Matrix.mul_assoc, ← Matrix.mul_assoc C⁻¹.val,
    Units.inv_mul, Matrix.one_mul]
  rw [invProdEq115, GeneralLinearGroup.coe_mul, Matrix.mul_assoc,
    Matrix.mul_add (a z)⁻¹.val,
    ← Matrix.mul_assoc (a z)⁻¹.val (a z).val, Units.inv_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (a z)⁻¹.val]
  have huz := hu.self_of_nhds
  refine huz.inv.zero_mul ((ht.mul_zero huz).add ?_)
  exact (deriv_support d 0 (c := 0) hb (by simpa only [sub_zero])).down (by decide)

private theorem subdiag (d : ι → ℤ) {g : ℂ → GL ι ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ (fun w => (g w).val) z)
    (hl : ∀ᶠ w in 𝓝 z, ShiftGE d d 1 ((g w).val - 1))
    (ht : ShiftGE (fun i => -d i) (fun i => -d i) (-1)
      ((g z)⁻¹.val * deriv (fun w => (g w).val) z)) :
    ShiftHomog d d 1 ((g z)⁻¹.val * deriv (fun w => (g w).val) z) := by
  have hw : ShiftGE d d 0 (g z).val := by
    rw [← sub_add_cancel (g z).val 1]
    exact (hl.self_of_nhds.down (by decide)).add .one
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact hw.inv.zero_mul (deriv_support _ _ hg hl) h
  · apply ht
    dsimp only
    omega

/-- Present a transverse arc in central coordinates as a horizontal
lower block-unitriangular arc, i.e., `g`, based at `1`, and with the
same flag steps after returning to ambient coordinates. -/
theorem Transverse.flatten {A : Arc ι} (h : A.Transverse) :
    ∃ g : ℂ → GL ι ℂ, g 0 = 1 ∧ AnalyticAt ℂ (fun z => (g z).val) 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ),
        ShiftGE (fun i => (A.degree i : ℤ)) (fun i => (A.degree i : ℤ)) 1 ((g z).val - 1) ∧
        ShiftHomog (fun i => (A.degree i : ℤ)) (fun i => (A.degree i : ℤ)) 1
          ((g z)⁻¹.val * deriv (fun w => (g w).val) z) ∧
        PreservesFlag A.degree A.degree (A.coor z * (A.mat 0 * (g z).val)) := by
  let C := (A.basis 0)⁻¹
  have ha : AnalyticAt ℂ A.mat 0 := h.1
  let d (i : ι) := (A.degree i : ℤ)
  obtain ⟨b, hb0, hb, hfac⟩ := analytic_fac d (u := fun z => C.val * A.mat z)
    (analyticAt_const.mul ha) (Units.inv_mul _)
  let g (z : ℂ) := C * (A.basis z * b z)
  have hg : AnalyticAt ℂ (fun z => (g z).val) 0 := analyticAt_const.mul (ha.mul hb)
  have hlo : ∀ᶠ z in 𝓝 (0 : ℂ), ShiftGE d d 1 ((g z).val - 1) := by
    filter_upwards [hfac] with z hz
    have hh := hz.2
    rw [Matrix.mul_assoc] at hh
    exact hh
  refine ⟨g, by simp [g, hb0, C], hg, ?_⟩
  filter_upwards [ha.eventually_analyticAt, hb.eventually_analyticAt, hg.eventually_analyticAt,
    hfac.eventually_nhds, hlo.eventually_nhds, h.2] with z haz hbz hgz hu hl ht
  refine ⟨hl.self_of_nhds, subdiag d hgz.differentiableAt hl ?_, ?_⟩
  · exact gauge _ (a := A.basis) (b := b) haz.differentiableAt hbz.differentiableAt ht
      (hu.mono fun _ hh => hh.1) C
  · have he : ((A.basis z)⁻¹ * (A.basis 0 * g z)) = b z := by simp [g, C]
    have hup := hu.self_of_nhds.1
    rw [← he] at hup
    exact hup

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.Arc

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.Frame

/-! ## Central frames -/

open Matrix

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]
    {F : Frame ι R} {G : Frame κ R} {M : Matrix κ ι R}

lemma twist_inj (F : Frame ι R) (G : Frame κ R) : Function.Injective (Twist F G) :=
  Function.LeftInverse.injective (g := fun X => G.mat * X * F.coor) (untwist F G)

lemma Central.toArrow (h : Central F G M) : Arrow F G M := by
  intro i j hij
  apply h
  dsimp only at hij ⊢
  omega

lemma Central.toWeight (h : Central F G M) (hf : F.SplitsWeights) (hg : G.SplitsWeights) :
    PreservesWeights F.degree G.degree M := by
  rw [← untwist F G M]
  exact (hg.mul_zero h.ge).mul_zero hf.coor

/-- A central map, split epimorphic as a matrix map, has a central section. -/
lemma Central.exists_right (h : Central F G M) {N : Matrix ι κ R} (hN : M * N = 1) :
    ∃ P, Central G F P ∧ M * P = 1 := by
  let f (i : ι) := (F.degree i : ℤ)
  let g (i : κ) := (G.degree i : ℤ)
  refine ⟨F.mat * shiftPart f g 0 (Twist G F N) * G.coor, ?_, twist_inj G G ?_⟩
  · unfold Central
    rw [twist_untwist]
    exact shiftHomog_shiftPart
  · rw [twist_mul G F G, twist_untwist, ← h.part_mul_left, ← twist_mul, hN,
      twist_one, shiftPart_zero_one]

/-- A central map, split monomorphic as a matrix map, has a central retraction. -/
lemma Central.exists_left (h : Central F G M) {N : Matrix ι κ R} (hN : N * M = 1) :
    ∃ P, Central G F P ∧ P * M = 1 := by
  let f (i : ι) := (F.degree i : ℤ)
  let g (i : κ) := (G.degree i : ℤ)
  refine ⟨F.mat * shiftPart f g 0 (Twist G F N) * G.coor, ?_, twist_inj F F ?_⟩
  · unfold Central
    rw [twist_untwist]
    exact shiftHomog_shiftPart
  · rw [twist_mul F G F, twist_untwist, ← h.part_mul_right, ← twist_mul, hN,
      twist_one, shiftPart_zero_one]

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.Frame

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Specialization.Profiles
section

/-!
# Profiles of fixed frames and arcs

Fix the dormant frame and use its degrees as weights. The active frame is either fixed or
evaluated along an arc. Strict integral maps in the active coordinates induce strict maps of
profiles when they preserve degree in the dormant coordinates. For the arc estimates the
parameters approach zero with radii bounded below by `exp (-S)`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.Variation

open Filter Topology MovingFlags Matrix
open scoped Matrix.Norms.Operator

variable {ι I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {u : Ultrafilter ι} {K S : LogScale u}

/-- LimitEmbedding an active flag with fixed weight/dormant frame. -/
def ofFrames (u : Ultrafilter ι) (G : Frame I ℂ) (F : Frame I (UltraGerm u ℂ)) : Profile u I :=
  ⟨G.degree, F, G.map (constGerm u)⟩

def still (u : Ultrafilter ι) (G F : Frame I ℂ) : Profile u I :=
  ofFrames u G (F.map (constGerm u))

def alongArc (u : Ultrafilter ι) (G : Frame I ℂ) (A : Arc I) (z : ι → ℂ) : Profile u I :=
  ofFrames u G (trail u A z)

lemma alongArc_const (G : Frame I ℂ) (A : Arc I) (z : ℂ) :
    alongArc u G A (fun _ => z) = still u G (A.atPt z) := rfl

variable {G : Frame I ℂ} {H : Frame J ℂ}
variable {M : Matrix J I ℤ}

section

variable {F : Frame I (UltraGerm u ℂ)} {F' : Frame J (UltraGerm u ℂ)}

lemma tame_ofFrames {N} (hg : G.SplitsWeights) (hG : ∀ i, G.degree i ≤ N) (hF : ∀ i, F.degree i ≤ N)
    (hm : S.All .mild F.mat) (hc : S.All .mild F.coor) :
    (ofFrames u G F).Tame K S N where
  wt_le := hG
  act_le := hF
  dorm_le := hG
  act_mat := hm
  act_coor := hc
  dorm_mat := LogScale.All.constGerm G.mat
  dorm_coor := LogScale.All.constGerm G.coor
  dorm_gate := hg.map _

private lemma dormant_arrow {Q : Matrix J I ℂ} (hq : G.Central H Q) :
    (G.map (constGerm u)).Arrow (H.map (constGerm u)) (Q.map (constGerm u)) := by
  unfold Frame.Arrow
  rw [← Frame.map_twist]
  exact hq.toArrow.map _

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
private lemma constGerm_glow (u : Ultrafilter ι) (M : Matrix J I ℤ) :
    (M.map (constGerm u)).map (glow u) = (M.map Int.cast).map (constGerm u) :=
  Matrix.ext fun i j => germMap_constGerm u _ (M i j)

private lemma arrow (hg : G.SplitsWeights) (hh : H.SplitsWeights)
    (hd : G.Central H (M.map Int.cast))
    (ha : F.Arrow F' ((M.map Int.cast).map (constGerm u))) :
    (ofFrames u G F).Arrow K S (ofFrames u H F') (M.map (constGerm u)) := by
  have hw : PreservesWeights G.degree H.degree M := by
    intro i j hij
    exact_mod_cast (show (M i j : ℂ) = 0 from hd.toWeight hg hh hij)
  refine Profile.Arrow.strict (LogScale.All.constGerm _) (hw.map _) ?_ ?_
  · rw [constGerm_glow]
    exact ha
  · rw [constGerm_glow]
    exact dormant_arrow hd

end

omit [DecidableEq I] [DecidableEq J] in
lemma ramp_matrixGerm {r : LogScale u} {q : Regime} {B : ι → Matrix I J ℂ}
    (h : r.Good q (seqGerm u B)) : r.All q (matrixGerm u B) :=
  fun i j => h.map (fun m => m i j) (fun m => m.entry_le_opNorm i j)

omit [DecidableEq I] [DecidableEq J] in
lemma sub_matrixGerm_of_tendsto {r : LogScale u} {B : ι → Matrix I J ℂ} {B₀}
    (h : Tendsto B u (𝓝 B₀)) : r.All .sub (matrixGerm u B) := by
  obtain ⟨c, hc⟩ := h.norm.isBoundedUnder_le
  exact ramp_matrixGerm (r.sub_of_bounded c hc)

lemma tame_still {F : Frame I ℂ} {N} (hg : G.SplitsWeights)
    (hG : ∀ i, G.degree i ≤ N) (hF : ∀ i, F.degree i ≤ N) :
    (still u G F).Tame K S N :=
  tame_ofFrames hg hG hF
    (LogScale.All.constGerm F.mat).toMild (LogScale.All.constGerm F.coor).toMild

lemma tame_alongArc {A : Arc I} {N} {z : ι → ℂ} (hg : G.SplitsWeights) (h : A.Hol)
    (hG : ∀ i, G.degree i ≤ N) (hA : ∀ i, A.degree i ≤ N)
    (hz : Tendsto z u (𝓝 0)) : (alongArc u G A z).Tame K S N :=
  tame_ofFrames hg hG hA
    (sub_matrixGerm_of_tendsto (h.continuousAt.tendsto.comp hz)).toMild
    (sub_matrixGerm_of_tendsto (h.coor.continuousAt.tendsto.comp hz)).toMild

private lemma pick_local {B : Type*} [Nonempty B] {p : ι → B → Prop}
    (h : ∀ᶠ i in u, ∃ b, p i b) : ∃ f : ι → B, ∀ᶠ i in u, p i (f i) :=
  ⟨fun i => Classical.epsilon (p i), h.mono fun _ => Classical.epsilon_spec⟩

/-- An assertion `R` on a lift of an arrow which transfers by sampling
on a sequence at the ultrafilter. The assertion will be either the
right-inverse or left-inverse equation. -/
private lemma sections
    (d : I → ℕ) (f : ι → GL I ℂ) (e : J → ℕ) (g : ι → GL J ℂ)
    (R : Matrix I J ℂ → Prop) (R' : Matrix I J (UltraGerm u ℂ) → Prop)
    (r_matrixGerm : ∀ P : ι → Matrix I J ℂ, (∀ᶠ i in u, R (P i)) → R' (matrixGerm u P))
    (r_center : ∀ P, R P → ∃ P', H.Central G P' ∧ R P')
    (hg : G.SplitsWeights) (hh : H.SplitsWeights) (hd : G.Central H (M.map Int.cast))
    {C : ℝ} (hC : 0 < C)
    (ha : ∀ᶠ i in u, Frame.Arrow ⟨d, f i⟩ ⟨e, g i⟩ (M.map Int.cast) ∧
      ∃ P, Frame.Arrow ⟨e, g i⟩ ⟨d, f i⟩ P ∧ R P ∧
        ‖P‖ ≤ Real.exp (C * S.height i)) :
    let X := ofFrames u G (sampleFrame u d f)
    let Y := ofFrames u H (sampleFrame u e g)
    X.Arrow K S Y (M.map (constGerm u)) ∧
      (∃ P, R' P ∧ S.All .mild P ∧ Y.act.Arrow X.act P) ∧
      (∃ P, R' P ∧ K.log.All .sub P ∧ PreservesWeights Y.wt X.wt P ∧ Y.dorm.Arrow X.dorm P) := by
  refine ⟨arrow hg hh hd ?_, ?_, ?_⟩
  · exact arrow_sampleFrame d f e g (fun _ => M.map Int.cast) (ha.mono fun _ h => h.1)
  · obtain ⟨P, hP⟩ := pick_local (ha.mono fun _ h => h.2)
    exact ⟨matrixGerm u P, r_matrixGerm _ (hP.mono fun _ h => h.2.1),
      ramp_matrixGerm ((S.mild_seqGerm _).mpr ⟨C, hC, hP.mono fun _ h => h.2.2⟩),
      arrow_sampleFrame _ _ _ _ _ (hP.mono fun _ h => h.1)⟩
  · obtain ⟨_, _, P₀, _, hP₀, _⟩ := ha.exists
    obtain ⟨P, hc, hP⟩ := r_center _ hP₀
    exact ⟨P.map (constGerm u), r_matrixGerm (fun _ => P) (.of_forall fun _ => hP),
      LogScale.All.constGerm _, (hc.toWeight hh hg).map _, dormant_arrow hc⟩

private lemma sample_surj
    (d : I → ℕ) (f : ι → GL I ℂ) (e : J → ℕ) (g : ι → GL J ℂ)
    (hg : G.SplitsWeights) (hh : H.SplitsWeights) (hd : G.Central H (M.map Int.cast))
    {C : ℝ} (hC : 0 < C)
    (ha : ∀ᶠ i in u, Frame.Arrow ⟨d, f i⟩ ⟨e, g i⟩ (M.map Int.cast) ∧
      ∃ P, Frame.Arrow ⟨e, g i⟩ ⟨d, f i⟩ P ∧ M.map (Int.cast (R := ℂ)) * P = 1 ∧
        ‖P‖ ≤ Real.exp (C * S.height i)) :
    (ofFrames u G (sampleFrame u d f)).Surj K S
      (ofFrames u H (sampleFrame u e g)) (M.map (constGerm u)) := by
  obtain ⟨h₁, h₂, h₃⟩ := sections (K := K) d f e g
    (fun P => M.map (Int.cast (R := ℂ)) * P = 1)
    (fun P => (M.map (constGerm u)).map (glow u) * P = 1)
    (fun P hP => by
      rw [constGerm_glow, ← matrixGerm_const, ← matrixGerm_mul, ← matrixGerm_one]
      exact matrixGerm_congr hP)
    (fun _ hp => hd.exists_right hp) hg hh hd hC ha
  exact ⟨h₁, h₂, h₃⟩

private lemma sample_inj
    (d : I → ℕ) (f : ι → GL I ℂ) (e : J → ℕ) (g : ι → GL J ℂ)
    (hg : G.SplitsWeights) (hh : H.SplitsWeights) (hd : G.Central H (M.map Int.cast))
    {C : ℝ} (hC : 0 < C)
    (ha : ∀ᶠ i in u, Frame.Arrow ⟨d, f i⟩ ⟨e, g i⟩ (M.map Int.cast) ∧
      ∃ P, Frame.Arrow ⟨e, g i⟩ ⟨d, f i⟩ P ∧ P * M.map (Int.cast (R := ℂ)) = 1 ∧
        ‖P‖ ≤ Real.exp (C * S.height i)) :
    (ofFrames u G (sampleFrame u d f)).Inj K S
      (ofFrames u H (sampleFrame u e g)) (M.map (constGerm u)) := by
  obtain ⟨h₁, h₂, h₃⟩ := sections (K := K) d f e g
    (fun P => P * M.map (Int.cast (R := ℂ)) = 1)
    (fun P => P * (M.map (constGerm u)).map (glow u) = 1)
    (fun P hP => by
      rw [constGerm_glow, ← matrixGerm_const, ← matrixGerm_mul, ← matrixGerm_one]
      exact matrixGerm_congr hP)
    (fun _ hp => hd.exists_left hp) hg hh hd hC ha
  exact ⟨h₁, h₂, h₃⟩

lemma surj_still {F : Frame I ℂ} {F' : Frame J ℂ}
    (hg : G.SplitsWeights) (hh : H.SplitsWeights) (hd : G.Central H (M.map Int.cast))
    (ha : F.Surj F' (M.map Int.cast)) :
    (still u G F).Surj K S (still u H F') (M.map (constGerm u)) := by
  obtain ⟨ha, P, hP, hR⟩ := ha
  refine sample_surj F.degree (fun _ => F.basis) F'.degree (fun _ => F'.basis)
    hg hh hd (C := 1) one_pos ?_
  filter_upwards [(S.grows_exp one_pos).eventually_ge_atTop ‖P‖] with i hi
  exact ⟨ha, P, hP, hR, hi⟩

/-- A usable punctured-disk trajectory. -/
structure Punct (S : LogScale u) (z : ι → ℂ) : Prop where
  tends : Tendsto z u (𝓝 0)
  radius : ∀ᶠ i in u, Real.exp (-S.height i) ≤ ‖z i‖

variable {z : ι → ℂ} {A : Arc I} {B : Arc J}

lemma Punct.through (hz : Punct S z) : Tendsto z u (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨hz.tends, ?_⟩
  exact hz.radius.mono fun _ h => norm_pos_iff.mp ((Real.exp_pos _).trans_le h)

lemma Punct.growth (hz : Punct S z) (n : ℕ) :
    ∀ᶠ i in u, (‖z i‖ ^ n)⁻¹ ≤ Real.exp (((n : ℝ) + 1) * S.height i) := by
  filter_upwards [hz.radius, S.grows.eventually_ge_atTop 0] with i hi hi0
  rw [← inv_pow]
  calc
    _ ≤ Real.exp (S.height i) ^ n := by
      apply pow_le_pow_left₀ (by positivity)
      nth_rw 1 [← neg_neg (S.height i)]
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hi
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hi0)

lemma inj_alongArc
    (hg : G.SplitsWeights) (hh : H.SplitsWeights) (hd : G.Central H (M.map Int.cast))
    (ha : A.Inj B (M.map Int.cast)) (hz : Punct S z) :
    (alongArc u G A z).Inj K S (alongArc u H B z) (M.map (constGerm u)) := by
  obtain ⟨n, hn⟩ := ha
  refine sample_inj A.degree (fun i => A.basis (z i)) B.degree (fun i => B.basis (z i))
    hg hh hd (C := (n : ℝ) + 1) (by positivity) ?_
  filter_upwards [hz.through.eventually hn, hz.growth n] with i hi h
  obtain ⟨ha, P, hP, hR, hPn⟩ := hi
  exact ⟨ha, P, hP, hR, hPn.trans h⟩

lemma surj_alongArc
    (hg : G.SplitsWeights) (hh : H.SplitsWeights) (hd : G.Central H (M.map Int.cast))
    (ha : A.Surj B (M.map Int.cast)) (hz : Punct S z) :
    (alongArc u G A z).Surj K S (alongArc u H B z) (M.map (constGerm u)) := by
  obtain ⟨n, hn⟩ := ha
  refine sample_surj A.degree (fun i => A.basis (z i)) B.degree (fun i => B.basis (z i))
    hg hh hd (C := (n : ℝ) + 1) (by positivity) ?_
  filter_upwards [hz.through.eventually hn, hz.growth n] with i hi h
  obtain ⟨ha, P, hP, hR, hPn⟩ := hi
  exact ⟨ha, P, hP, hR, hPn.trans h⟩

lemma good_of_isBigO {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {x : ι → E} {y : ι → F} {q : Regime} {r : LogScale u}
    (h : x =O[u] y) (hy : r.Good q (seqGerm u y)) :
    r.Good q (seqGerm u x) := by
  have hy' : r.Good q (seqGerm u (fun i => ‖y i‖)) :=
    hy.map _ (fun _ => (Real.norm_of_nonneg (norm_nonneg _)).le)
  obtain ⟨c, hc⟩ := h.bound
  have hm : r.Good q (seqGerm u (fun i => c * ‖y i‖)) := by
    cases q
    · exact (r.sub_const c).toMild.mul hy'
    · exact (r.sub_const c).mul hy'
    · exact (r.sub_const c).mul_low hy'
    · exact (r.sub_const c).toMild.mul_tiny hy'
  apply hm.mono
  exact Germ.coe_le.mpr (hc.mono fun _ h => h.trans (Real.le_norm_self _))

lemma trail_near (h : A.Hol) {q : Regime} {r : LogScale u}
    (hz : Tendsto z u (𝓝 0)) (hgz : r.Good q (seqGerm u z)) :
    r.All q ((trail u A z).mat - (trail u A (fun _ => 0)).mat) := by
  rw [trail_mat, trail_mat, ← matrixGerm_sub]
  apply ramp_matrixGerm
  refine good_of_isBigO ?_ hgz
  have hb := h.differentiableAt.isBigO_sub
  simp only [sub_zero] at hb
  exact hb.comp_tendsto hz

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.Variation

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Specialization.Blocks
section

/-!
# Block inclusions and projections for framed filtrations

The block matrices for a direct sum commute with transport. The frame conditions on each
summand give the corresponding maps of profiles along inclusions and projections.
-/

section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.Slices

open Matrix MovingFlags

variable {I D : Type} [DecidableEq I] [DecidableEq D]
variable {R S : Type*} [CommRing R] [CommRing S]

def inject (I : Type) [DecidableEq I] (d : D) : Matrix (I × D) I R :=
  of fun x i => if x = (i, d) then 1 else 0

def project (I : Type) [DecidableEq I] (d : D) : Matrix I (I × D) R :=
  (inject I d)ᵀ

lemma map_inject (f : R →+* S) (d : D) :
    (inject I d).map f = inject I d := by
  ext x i
  simp [inject, apply_ite f]

lemma map_project (f : R →+* S) (d : D) :
    (project I d).map f = project I d :=
  congrArg transpose (map_inject f d)

lemma cast_inject (d : D) :
    (inject I d).map (Int.cast (R := R)) = inject I d := map_inject (Int.castRingHom R) d

lemma cast_project (d : D) :
    (project I d).map (Int.cast (R := R)) = project I d := map_project (Int.castRingHom R) d

variable [Fintype I] [Fintype D]

lemma total :
    ∑ d : D, inject I d * project I d = (1 : Matrix (I × D) _ R) := by
  ext ⟨i, d⟩ ⟨j, e⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, project, inject, ite_and]

lemma with_inject (A : D → Matrix I I R) (d) :
    blockDiagonal A * inject I d = inject I d * A d := by
  ext ⟨i, e⟩ j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp [inject, blockDiagonal_apply, ite_and]
  by_cases h : e = d <;> simp only [h, ↓reduceIte]

lemma with_project (A : D → Matrix I I R) (d) :
    A d * project I d = project I d * blockDiagonal A := by
  apply transpose_injective
  rw [transpose_mul, transpose_mul, project, transpose_transpose, blockDiagonal_transpose]
  exact (with_inject (fun i => (A i)ᵀ) d).symm

lemma tx_inject (A : D → GL I R) (d) :
    (glBlockDiagonal A).val * (inject I d).map Int.cast =
      (inject I d).map Int.cast * (A d).val := by
  rw [cast_inject]
  exact with_inject (fun i => (A i).val) d

lemma tx_project (A : D → GL I R) (d) :
    (A d).val * (project I d).map Int.cast =
      (project I d).map Int.cast * (glBlockDiagonal A).val := by
  rw [cast_project]
  exact with_project (fun i => (A i).val) d

section frame

/-- The frame `H` slices into frames `F d`. -/
structure Pieces (H : Frame (I × D) R) (F : D → Frame I R) : Prop where
  degree (i d) : H.degree (i, d) = (F d).degree i
  mat : H.mat = blockDiagonal fun d => (F d).mat

variable {H : Frame (I × D) R} {F : D → Frame I R}

lemma Pieces.inject_arrow (h : Pieces H F) (d : D) :
    (F d).Arrow H (inject I d) := by
  have he : H.mat * inject I d = inject I d * (F d).mat :=
    h.mat.symm ▸ with_inject (fun i => (F i).mat) d
  unfold Frame.Arrow Frame.Twist
  rw [Matrix.mul_assoc, ← he, ← Matrix.mul_assoc, Frame.coor_mul_mat, Matrix.one_mul]
  intro x i hxi
  apply ite_eq_right
  rintro rfl
  simp only [h.degree] at hxi
  omega

lemma Pieces.project_arrow (h : Pieces H F) (d : D) :
    H.Arrow (F d) (project I d) := by
  have he : (F d).mat * project I d = project I d * H.mat :=
    h.mat.symm ▸ with_project (fun i => (F i).mat) d
  unfold Frame.Arrow Frame.Twist
  rw [Matrix.mul_assoc, ← he, ← Matrix.mul_assoc, Frame.coor_mul_mat, Matrix.one_mul]
  intro i x hix
  apply ite_eq_right
  rintro rfl
  simp only [h.degree] at hix
  omega

end frame

variable {ι : Type} {u : Ultrafilter ι} {K T : LogScale u}
variable {H : Frame (I × D) ℂ} {F : D → Frame I ℂ}
variable {B : Arc (I × D)} {A : D → Arc I}

open Variation

private lemma alongArc_arrow {J : Type} [Fintype J] [DecidableEq J]
    {F : Frame I ℂ} {G : Frame J ℂ} {A : Arc I} {B : Arc J} {M : Matrix J I ℤ}
    {z : ι → ℂ}
    (hw : PreservesWeights F.degree G.degree M)
    (hd : F.Arrow G (M.map Int.cast))
    (ha : ∀ v, (A.atPt v).Arrow (B.atPt v) (M.map Int.cast)) :
    (alongArc u F A z).Arrow K T (alongArc u G B z) (M.map (constGerm u)) := by
  have he : (M.map (constGerm u)).map (glow u) =
      (M.map Int.cast).map (constGerm u) :=
    Matrix.ext fun i j => germMap_constGerm u _ (M i j)
  refine Profile.Arrow.strict (LogScale.All.constGerm _) (hw.map _) ?_ ?_
  · rw [he]
    exact arrow_trail A B z (fun _ => M.map Int.cast) (.of_forall fun i => ha _)
  · simp only [he, alongArc, ofFrames, Frame.Arrow, ← Frame.map_twist]
    exact hd.map _

lemma inject_alongArc (h : Pieces H F) (g : ∀ z, Pieces (B.atPt z) (fun d => (A d).atPt z))
    (z : ι → ℂ) (d : D) :
    (alongArc u (F d) (A d) z).Arrow K T (alongArc u H B z)
      ((inject (R := ℤ) I d).map (constGerm u)) := by
  apply alongArc_arrow
  · intro a b hab
    apply ite_eq_right
    rintro rfl
    simp [h.degree] at hab
  · rw [cast_inject]
    exact h.inject_arrow d
  · intro v
    rw [cast_inject]
    exact (g v).inject_arrow d

lemma project_alongArc (h : Pieces H F) (g : ∀ z, Pieces (B.atPt z) (fun d => (A d).atPt z))
    (z : ι → ℂ) (d : D) :
    (alongArc u H B z).Arrow K T (alongArc u (F d) (A d) z)
      ((project (R := ℤ) I d).map (constGerm u)) := by
  apply alongArc_arrow
  · intro a b hab
    apply ite_eq_right
    rintro rfl
    simp [h.degree] at hab
  · rw [cast_project]
    exact h.project_arrow d
  · intro v
    rw [cast_project]
    exact (g v).project_arrow d

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.Slices

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Specialization.ShrinkingDisc
section

/-!
# Transverse arcs on shrinking discs

Triangular factorization near the center gives a horizontal family of automorphisms tending to
the identity. This family presents the active flags of the arc on shrinking discs and verifies
the interpolation criterion with the dormant flag fixed.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.Variation

open Matrix Filter Topology Metric MovingFlags
open scoped Matrix.Norms.Operator

variable {ι I : Type} {u : Ultrafilter ι}
variable [Fintype I] [DecidableEq I]
variable {r : ι → ℂ}
variable {K S : LogScale u}

private lemma zoom (hr : Tendsto r u (𝓝 0)) {p : ℂ → Prop}
    (h : ∀ᶠ z in 𝓝 0, p z) :
    ∀ᶠ i in u, ∀ z ∈ closedBall (0 : ℂ) 1, p (r i * z) := by
  obtain ⟨ε, he, h⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [hr.eventually (Metric.ball_mem_nhds _ he)] with i hi
  intro z hz
  apply h
  rw [dist_zero_right, norm_mul]
  rw [dist_zero_right] at hi
  rw [mem_closedBall, dist_zero_right] at hz
  exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hi

lemma tends_zoom (hr : Tendsto r u (𝓝 0)) (z : DiscPoints ι) :
    Tendsto (fun i => r i * z i) u (𝓝 0) :=
  tendsto_def.mpr fun _ h => (zoom hr h).mono fun i hi => hi _ (z i).property

private lemma tiny_zoom (d : I → ℤ)
    (g : ℂ → Matrix I I ℂ) (hr : Tendsto r u (𝓝 0))
    (h₀ : g 0 = 1) (h : AnalyticAt ℂ g 0)
    (hs : ∀ᶠ z in 𝓝 0, ShiftHomog d d 1 ((g z)⁻¹ * deriv g z)) :
    Interpolation.ShrinkingDisk u d (fun i z => g (r i * z)) where
  horiz := by
    filter_upwards [zoom hr (h.eventually_analyticAt.and hs)] with i hi
    have hm (z : ℂ) : AnalyticAt ℂ (fun w => r i * w) z :=
      analyticAt_const.mul analyticAt_id
    refine ⟨fun z hz => (hi z hz).1.comp (hm z), ?_⟩
    intro z hz
    obtain ⟨ha, hs⟩ := hi z hz
    have he : deriv (fun w => g (r i * w)) z =
        deriv (fun w => r i * w) z • deriv g (r i * z) :=
      deriv.scomp z ha.differentiableAt (hm z).differentiableAt
    erw [he, Matrix.mul_smul]
    exact hs.smul _
  small ε he := by
    apply zoom hr (p := fun z => ‖g z - 1‖ ≤ ε)
    have hc : Tendsto g (𝓝 0) (𝓝 1) := h₀ ▸ h.continuousAt
    filter_upwards [(Metric.tendsto_nhds.mp hc) ε he] with z hz
    rw [← dist_eq_norm]
    exact hz.le

variable {A : Arc I} {G : Frame I ℂ}

lemma lit_alongArc {N : ℕ} (d : WeightScale K)
    (hg : G.SplitsWeights) (ha : A.Transverse)
    (hG : ∀ i, G.degree i ≤ N) (hA : ∀ i, A.degree i ≤ N)
    (hr : Tendsto r u (𝓝 0)) :
    Interpolable d S N (fun z => alongArc u G A (fun i => r i * z i)) := by
  obtain ⟨g, h₀, h, hs⟩ := ha.flatten
  have tiny : Interpolation.ShrinkingDisk u (fun i => (A.degree i : ℤ)) (fun i z => (g (r i * z)).val) :=
    tiny_zoom _ _ hr (congrArg Units.val h₀) h (hs.mono fun z hz => by
      rw [← Matrix.coe_units_inv]
      exact hz.2.1)
  let b : HorizontalDisc u I := ⟨A.degree, fun i z => g (r i * z), tiny⟩
  let C := ((A.atPt 0).map (constGerm u)).basis
  have hm : S.Guard .sub C := ⟨LogScale.All.constGerm (A.mat 0), LogScale.All.constGerm (A.coor 0)⟩
  refine Interpolable.stationaryDorm ?_ (fun _ _ => rfl) (fun _ _ => rfl) b C hm.toMild ?_
  · intro z
    exact (tame_alongArc hg ha.1 hG hA (tends_zoom hr z)).dial d
  · refine ⟨fun _ => rfl, fun z => ?_⟩
    rw [Units.val_mul, HorizontalDisc.see_val]
    let s (i) := r i * z i
    change PreservesFlag A.degree A.degree ((trail u A s).coor *
      ((A.mat 0).map (constGerm u) * matrixGerm u (fun i => (g (s i)).val)))
    rw [trail_coor, ← matrixGerm_const, ← matrixGerm_mul, ← matrixGerm_mul]
    intro i j hij
    exact Germ.coe_eq.mpr (((tends_zoom hr z).eventually hs).mono fun k h => h.2.2 hij)

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.Variation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Specialization.Stability
section

/-!
# Stability of profiles near the center

At rapidly decaying parameters, identity maps in both directions identify the varying profile
with its central value. If both frames come from one holomorphic family preserving weights,
the dormant frame may be fixed at the center on discs of radius `exp (-c * S)` for `c > 0`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.Variation

open Filter Topology MovingFlags Matrix
open scoped Matrix.Norms.Operator

variable {ι I D : Type} [Fintype I] [DecidableEq I]
variable {N : ℕ} {u : Ultrafilter ι} {K S : LogScale u}

/-- Ready for still. -/
structure SetUp (N : ℕ) (G F : Frame I ℂ) : Prop where
  weighs : G.SplitsWeights
  boundG : ∀ i, G.degree i ≤ N
  boundF : ∀ i, F.degree i ≤ N

/-- Ready for alongArc. -/
structure Ready (N : ℕ) (G : Frame I ℂ) (A : Arc I) : Prop
    extends SetUp N G (A.atPt 0) where
  hol : A.Hol

variable {G F : Frame I ℂ} {A : Arc I}

omit [DecidableEq I] in
private lemma bounds (f : I → ℕ) : ∀ᶠ N in atTop, ∀ i, f i ≤ N :=
  eventually_all.mpr fun _ => eventually_ge_atTop _

lemma eventually_setUp (F : Frame I ℂ) (h : G.SplitsWeights) :
    ∀ᶠ N in atTop, SetUp N G F :=
  ((bounds G.degree).and (bounds F.degree)).mono fun _ h' => ⟨h, h'.1, h'.2⟩

lemma eventually_ready (hg : G.SplitsWeights) (ha : A.Hol) :
    ∀ᶠ N in atTop, Ready N G A :=
  (eventually_setUp (A.atPt 0) hg).mono fun _ hs => ⟨hs, ha⟩

lemma SetUp.tame (h : SetUp N G F) :
    (still u G F).Tame K S N :=
  tame_still h.weighs h.boundG h.boundF

variable {z : ι → ℂ}

lemma Ready.tame (h : Ready N G A) (hz : Tendsto z u (𝓝 0)) :
    (alongArc u G A z).Tame K S N :=
  tame_alongArc h.weighs h.hol h.boundG h.boundF hz

section Stability

structure Stable (K S : LogScale u) (N : ℕ) (X Y : Profile u I) : Prop where
  tame : X.Tame K S N
  tame' : Y.Tame K S N
  arrow : X.Arrow K S Y 1
  arrow' : Y.Arrow K S X 1

private lemma stable_near {X Y : Profile u I} (hs : IntermediateScale K S)
    (hX : X.Tame K S N) (hY : Y.Tame K S N)
    (hw : X.wt = Y.wt) (ha : X.act.degree = Y.act.degree) (hd : X.dorm.degree = Y.dorm.degree)
    (ha' : K.All .tiny (X.act.mat - Y.act.mat))
    (hd' : S.All .low (X.dorm.mat - Y.dorm.mat)) :
    Stable K S N X Y where
  tame := hX
  tame' := hY
  arrow := .of_near hs hY hw ha hd ha' hd'
  arrow' := .of_near hs hX hw.symm ha.symm hd.symm
    (by simpa only [neg_sub] using ha'.neg)
    (by simpa only [neg_sub] using hd'.neg)

lemma Ready.still (h : Ready N G A) (hs : IntermediateScale K S)
    (hz : Tendsto z u (𝓝 0)) (ht : K.Tiny (seqGerm u z)) :
    Stable K S N (alongArc u G A z) (Variation.still u G (A.atPt 0)) := by
  refine stable_near hs (h.tame hz) h.toSetUp.tame rfl rfl rfl (trail_near h.hol hz ht) ?_
  erw [sub_self]
  exact LogScale.All.zero

lemma Ready.freeze (h : Ready N (A.atPt 0) A) (hw : ∀ x, (A.atPt x).SplitsWeights)
    (hs : IntermediateScale K S) (hz : Tendsto z u (𝓝 0)) (ht : S.Low (seqGerm u z)) :
    Stable K S N (paired A.degree (trail u A z).basis) (alongArc u (A.atPt 0) A z) := by
  have hz' := h.tame (K := K) (S := S) hz
  refine stable_near hs ?_ hz' rfl rfl rfl ?_ (trail_near h.hol hz ht)
  · refine ⟨h.boundF, h.boundF, h.boundF, hz'.act_mat, hz'.act_coor,
      sub_matrixGerm_of_tendsto (h.hol.continuousAt.tendsto.comp hz),
      sub_matrixGerm_of_tendsto (h.hol.coor.continuousAt.tendsto.comp hz), ?_⟩
    intro i j hij
    exact Germ.coe_eq.mpr (.of_forall fun _ => hw _ hij)
  · erw [sub_self]
    exact LogScale.All.zero

end Stability

section Slice

open Slices

variable [Fintype D] [DecidableEq D]
variable {H : Frame (I × D) ℂ} {F : D → Frame I ℂ}
variable {B : Arc (I × D)} {A : D → Arc I}

lemma Ready.slice (h : Ready N H B)
    (hg : Pieces H F) (ha : ∀ z, Pieces (B.atPt z) (fun d => (A d).atPt z)) (d : D) :
    Ready N (F d) (A d) where
  weighs := by
    intro i j hij
    have hz : H.mat (i, d) (j, d) = 0 :=
      h.weighs (by beta_reduce; rwa [hg.degree, hg.degree])
    simpa only [hg.mat, blockDiagonal_apply_eq] using hz
  boundG i := hg.degree i d ▸ h.boundG (i, d)
  boundF i := (ha 0).degree i d ▸ h.boundF (i, d)
  hol := by
    let L : Matrix (I × D) (I × D) ℂ →ₗ[ℂ] Matrix I I ℂ :=
      { toFun := fun M => of fun i j => M (i, d) (j, d), map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have he : (A d).mat = L ∘ B.mat := by
      ext x i j
      change _ = (B.atPt x).mat _ _
      rw [(ha x).mat, blockDiagonal_apply_eq]
    unfold Arc.Hol
    rw [he]
    exact (L.toContinuousLinearMap.analyticAt _).comp h.hol

end Slice

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.Variation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Specialization.Paths
section

/-!
# Central paths and arithmetic samples

Choose a puncture and paths realizing the prescribed endpoints and logarithms. The height and
approximation estimates in `ArithmeticPlane.ApproxData` control the sampled endpoints and
their conjugates.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Holonomy ArithmeticPlane Filter Places

open scoped Topology

variable {ι J : Type} [Fintype ι] [Fintype J]
variable {K : IntermediateField ℚ ℂ}
  {y z : Option ι → K} {U : Ultrafilter ℕ}

/-- Reference center (main slots). -/
structure Center (y z : Option ι → K) where
  pole : Pole
  t : Option ι → Dot pole
  points (i) : (t i).z = K.val (y i)
  logs (i) : (t i).log = K.val (z i)

theorem Center.exists (h : Counterexample y z K.val.toRingHom) :
    Nonempty (Center y z) := by
  have hf := (((Set.finite_range (K.val ∘ y)).preimage
    (Rat.cast_injective (α := ℂ)).injOn).insert (0 : ℚ)).insert 1
  obtain ⟨a, h1⟩ := hf.exists_notMem
  rw [Set.mem_insert_iff, not_or, Set.mem_insert_iff, not_or] at h1
  let p : Pole := ⟨a, h1.2.1, h1.1⟩
  have ex (i) : ∃ d : Dot p, d.log = K.val (z i) := by
    apply Dot.exists_log
    refine ⟨Complex.exp_ne_zero _, fun he => h1.2.2 ⟨i, ?_⟩⟩
    exact (h.exp i).symm.trans he
  choose d hd using ex
  refine ⟨⟨p, d, fun i => ?_, hd⟩⟩
  exact (Dot.exp_log (d i)).symm.trans ((congrArg Complex.exp (hd i)).trans (h.exp i))

variable (P : ApproxData J y z U)

lemma eval_one (n : ℕ) : P.eval 1 n = 1 := by
  have h := P.exp (P.center n) none
  rw [P.period (P.center n), Complex.exp_two_pi_mul_I, P.adv.y_none] at h
  exact h.symm

lemma epsUpdate (C : ℝ) :
    ∀ᶠ n in U, Real.exp (-((P.k n : ℝ) ^ (1 + P.η))) ≤ Real.exp (-C * P.k n) := by
  have kh := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp P.k_grows
  have hh := ((tendsto_rpow_atTop P.margin.1).comp kh).eventually (eventually_ge_atTop C)
  filter_upwards [hh, kh.eventually (eventually_gt_atTop 0)] with n hn hn0
  simp only [Function.comp_apply] at hn hn0
  rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff, Real.rpow_add hn0, Real.rpow_one,
    mul_comm C]
  exact mul_le_mul_of_nonneg_left hn hn0.le

private lemma epsSmall {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ n in U, Real.exp (-((P.k n : ℝ) ^ (1 + P.η))) < δ := by
  have kh := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp P.k_grows
  have mh := (tendsto_rpow_atTop (add_pos zero_lt_one P.margin.1)).comp kh
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp mh).eventually (gt_mem_nhds h)

variable {I : Type}

/-- Evaluate the tuple at the sampled point or one of its conjugates. -/
def echo (x : I → K) (n : ℕ) (σ : Arch) (i : I) : ℂ :=
  σ (P.eval (x i) n)

section
variable [Fintype I]

lemma height_echo (x : I → K) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n in U, ∀ i, (P.μ n).h (echo P x n 1 i) ≤ (P.k n : ℝ) ^ c :=
  eventually_all.mpr fun i => P.height (x i) c hc

lemma close_echo_raw (x : I → K) :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u →
      dist (echo P x n σ) (K.val ∘ x) ≤ Real.exp (-((P.k n : ℝ) ^ (1 + P.η))) := by
  filter_upwards [eventually_all.mpr (fun i => P.close (x i))] with n hn
  intro u σ h
  exact (dist_pi_le_iff (Real.exp_pos _).le).mpr fun i => hn i u σ h

lemma close_echo (x : I → K) (C : ℝ) :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u →
      dist (echo P x n σ) (K.val ∘ x) ≤ Real.exp (-C * P.k n) := by
  filter_upwards [close_echo_raw P x, epsUpdate P C] with n hn hm
  exact fun u σ h => (hn u σ h).trans hm

lemma echo_eventually (x : I → K) {q : (I → ℂ) → Prop}
    (hq : ∀ᶠ a in 𝓝 (K.val ∘ x), q a) :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u → q (echo P x n σ) := by
  obtain ⟨δ, h, hg⟩ := Metric.eventually_nhds_iff.mp hq
  filter_upwards [close_echo_raw P x, epsSmall P h] with n hn hm
  exact fun u σ hs => hg ((hn u σ hs).trans_lt hm)
end

variable {p : Pole}

/-- Echo on endpoint coordinates and lift by straight movement. -/
noncomputable def snap (t : Holonomy.Site p I) (x : Coord I → K)
    (n : ℕ) (σ : Arch) : Holonomy.Site p I :=
  t.go (echo P x n σ)

section
variable [Fintype I] (t : Holonomy.Site p I) (x : Coord I → K)

lemma sees_echo (h : t.z = K.val ∘ x) :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u → t.Sees (echo P x n σ) :=
  echo_eventually P x (by rw [← h]; exact t.eventually_sees)

lemma snap_z (h : t.z = K.val ∘ x) :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u →
      (snap P t x n σ).z = echo P x n σ :=
  (sees_echo P t x h).mono fun _ hn u σ hs => Holonomy.Site.z_go (hn u σ hs)

lemma snap_eventually (h : t.z = K.val ∘ x) {q : Holonomy.Site p I → Prop}
    (hq : ∀ᶠ s in 𝓝 t, q s) :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u → q (snap P t x n σ) := by
  have ht : Tendsto t.go (𝓝 t.z) (𝓝 t) := by
    have hd := Holonomy.Site.continuousAt_go t.sees_self
    have he : Tendsto t.go (𝓝 t.z) (𝓝 (t.go t.z)) :=
      hd.tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
    rwa [t.go_self] at he
  apply echo_eventually P x (q := q ∘ t.go)
  rw [← h]
  exact ht.eventually hq
end

namespace Center

-- We need only target endpoints in main slots.
variable (c : Center y z)

noncomputable def shadow (n : ℕ) (σ : Arch) (i : Option ι) : Dot c.pole :=
  (c.t i).go (echo P y n σ i)

lemma shadow_truth (hc : Continuous (Dot.log (p := c.pole))) :
    ∀ᶠ n in U, ∀ i u σ, σ ∈ P.packet n u →
      (shadow P c n σ i).z = echo P y n σ i ∧
      (shadow P c n σ i).log = P.L n σ i := by
  apply eventually_all.mpr
  intro i
  obtain ⟨s, hs, hz, hinj⟩ :=
    Complex.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective (K.val (z i))
  have hx : Tendsto (· i) (𝓝 (K.val ∘ y)) (𝓝 (c.t i).z) := by
    rw [c.points]
    exact (continuous_apply i).continuousAt
  have hgo : Tendsto (fun x : Option ι → ℂ => ((c.t i).go (x i)).log)
      (𝓝 (K.val ∘ y)) (𝓝 (K.val (z i))) := by
    have hg : Tendsto (fun x => (c.t i).go (x i)) (𝓝 (K.val ∘ y))
        (𝓝 ((c.t i).go (c.t i).z)) :=
      (Dot.continuousAt_go (c.t i).sees_self).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds hx)
    rw [Dot.go_self] at hg
    rw [← c.logs]
    exact (hc.tendsto _).comp hg
  have hg := echo_eventually P y
    ((hx.eventually (c.t i).eventually_sees).and (hgo.eventually (hs.mem_nhds hz)))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hz)
  filter_upwards [hg, epsSmall P hδ] with n hn he
  intro u σ hσ
  obtain ⟨hse, hm⟩ := hn u σ hσ
  have heq : (shadow P c n σ i).z = echo P y n σ i := Dot.z_go hse
  refine ⟨heq, hinj hm (hsub ((P.L_close hσ i).trans_lt he)) (Subtype.ext ?_)⟩
  change Complex.exp (shadow P c n σ i).log = _
  exact Dot.exp_log _ |>.trans (heq.trans (P.exp hσ i).symm)

end Center

end OAI.NumberTheory.Transcendence.Schanuel.Specialization

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Specialization.Diagram
section

/-!
# A path diagram at the center

Choose paths, slopes and a diagram from the generation theorem. A common degree bound makes
all the frames and arcs in the diagram admissible for specialization.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Filter Holonomy Flags Variation Slices ArithmeticPlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {K : IntermediateField ℚ ℂ} {y z : Option ι → K}

structure PathDiagram (y z : Option ι → K) (d m : ℕ) where
  c : Center y z
  n : ℕ
  hd : d ≤ n
  hm : m < n
  g : Diagram (Option ι) n m d
  gen : Generated y z c.t g
  slope : g.D → Coord (Slots (Option ι) m) → K
  seed : g.F₀ = Flags.seed n (bigSite m c.t) slope
  N : ℕ
  large : (m+1) + d ≤ N
  r₀ : Ready N g.G₀ g.F₀
  r₁ : Ready N g.G₁ g.F₁
  r₂ : Ready N g.G₂ g.F₂
  r₃ : SetUp N g.G₃ g.F₃

namespace PathDiagram

lemma available [Generation] (h : Counterexample y z K.val.toRingHom) (d m : ℕ) :
    Nonempty (PathDiagram y z d m) := by
  obtain ⟨c⟩ := Center.exists h
  let n := m+1+d
  have hd : d ≤ n := Nat.le_add_left _ _
  have hm : m < n := by omega
  have ht : Algebra.trdeg ℚ K < Cardinal.aleph0 := by simp [h.trdeg]
  obtain ⟨g, hg⟩ := Generation.produce ht y z c.t c.points c.logs hm hd
  obtain ⟨s, hs⟩ := hg.seeded
  have a := eventually_ready hg.weight₀ hg.trans₀.1
  have b := eventually_ready hg.weight₁ hg.trans₁.1
  have e := eventually_ready hg.weight₂ hg.trans₂.1
  have f := eventually_setUp g.F₃ hg.weight₃
  have h₀ := eventually_ge_atTop (m+1+d)
  obtain ⟨N, r₀, r₁, r₂, r₃, hl⟩ := (a.and (b.and (e.and (f.and h₀)))).exists
  exact ⟨⟨c, n, hd, hm, g, hg, s, hs, N, hl, r₀, r₁, r₂, r₃⟩⟩

variable {d m : ℕ} (e : PathDiagram y z d m)

abbrev base : Holonomy.Site e.c.pole (Slots (Option ι) m) := bigSite m e.c.t

def solo (j : e.g.D) : Arc (Big e.n (Option ι) m) where
  degree := deg
  basis u := (Holonomy.cmp e.n (e.base.ray (algebraMap K ℂ ∘ e.slope j) u))⁻¹

lemma solo_weighs (j : e.g.D) (u : ℂ) : ((e.solo j).atPt u).SplitsWeights :=
  (gradedScaling_cmp _ _).ge.inv

lemma pieces (u : ℂ) :
    Pieces (e.g.F₀.atPt u) (fun j => (e.solo j).atPt u) := by
  rw [e.seed]
  exact ⟨fun _ _ => rfl, Matrix.glBlockDiagonal_inv_val _⟩

lemma pieces₀ :
    Pieces e.g.G₀ (fun j => (e.solo j).atPt 0) :=
  e.gen.center.symm ▸ e.pieces 0

lemma ready (j : e.g.D) :
    Ready e.N ((e.solo j).atPt 0) (e.solo j) :=
  e.r₀.slice e.pieces₀ e.pieces j

lemma deg_le : ∀ i : Big e.n (Option ι) m, deg i ≤ e.N :=
  (e.ready (Classical.arbitrary _)).boundF

end PathDiagram

end OAI.NumberTheory.Transcendence.Schanuel.Specialization

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Specialization.GaloisAction
section

/-!
# Galois transport at sampled vertices

Each slope in the path diagram determines a vertex. Evaluating at the samples and their
conjugates gives the required height and approximation bounds. The Galois action on labels
commutes with the diagram maps and induces the prescribed action on moments.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.PathDiagram

open Holonomy Flags PathTransport ArithmeticPlane MomentPacking Kummer Places Filter

open scoped Topology

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
variable {K : IntermediateField ℚ ℂ} {y z : Option ι → K} {U : Ultrafilter ℕ}
variable {d m : ℕ} (e : PathDiagram y z d m) (P : ApproxData J y z U)

/-- Main vertex, one per slope. -/
def target (j : e.g.D) : Vertex e.c.pole (Slots (Option ι) m) :=
  ⟨e.base, algebraMap K ℂ ∘ e.slope j⟩

/-- Site at a sampled conjugate. -/
def test (n : ℕ) (σ : Arch) :=
  bigSite m (Center.shadow P e.c n σ)

def trial (j : e.g.D) (n : ℕ) (σ : Arch) : Vertex e.c.pole (Slots (Option ι) m) :=
  ⟨e.test P n σ, echo P (e.slope j) n σ⟩

private abbrev coords (y : Option ι → K) (m) : Coord (Slots (Option ι) m) → K :=
  stem (Sum.elim y 1)

private lemma base_z : e.base.z = K.val ∘ coords y m := by
  funext ⟨i, b⟩
  cases b
  · simp [base, bigSite, Holonomy.Site.z, coords]
  · cases i <;> simp [base, bigSite, Holonomy.Site.z, coords, e.c.points]

private lemma test_snap (n) (σ) :
    e.test P n σ = snap P e.base (coords y m) n σ := by
  have h : (1 : Dot e.c.pole) = (1 : Dot e.c.pole).go (σ (P.eval 1 n)) := by
    simpa [eval_one] using (Dot.go_self (1 : Dot e.c.pole)).symm
  funext ⟨i, b⟩
  cases b
  · exact h
  · cases i
    · rfl
    · exact h

private lemma test_z :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u →
      (e.test P n σ).z = echo P (coords y m) n σ := by
  simp only [e.test_snap]
  exact snap_z P _ _ e.base_z

lemma test_rel :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u →
      Holonomy.Site.Rel σ (e.test P n 1) (e.test P n σ) := by
  filter_upwards [e.test_z P] with n h
  intro u σ hσ i
  change σ ((e.test P n 1).z i) = (e.test P n σ).z i
  rw [h 0 1 (P.center n), h u σ hσ]
  rfl

lemma trial_rel (j) :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u →
      Vertex.Rel σ (e.trial P j n 1) (e.trial P j n σ) :=
  (e.test_rel P).mono fun _ h u σ hσ => ⟨h u σ hσ, fun _ => rfl⟩

lemma trial_eventually (j) {q : Vertex e.c.pole (Slots (Option ι) m) → Prop}
    (hq : ∀ᶠ x in 𝓝 (e.target j), q x) :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u →
      q (e.trial P j n σ) := by
  change ∀ᶠ x in 𝓝 (e.base, K.val ∘ e.slope j), q x at hq
  rw [nhds_prod_eq] at hq
  obtain ⟨a, ha, b, hb, hab⟩ := mem_prod_iff.mp hq
  filter_upwards [snap_eventually P _ _ e.base_z ha, echo_eventually P _ hb]
    with n h g
  intro u σ hσ
  rw [trial, e.test_snap]
  exact hab ⟨h u σ hσ, g u σ hσ⟩

lemma trial_close (j) (C : ℝ) :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u →
      dist (e.trial P j n σ).state (e.target j).state ≤ Real.exp (-C * P.k n) := by
  filter_upwards [close_echo P (coords y m) C, close_echo P (e.slope j) C,
    e.test_z P] with n h g he
  intro u σ hσ
  refine max_le ?_ (g u σ hσ)
  change dist (e.test P n σ).z e.base.z ≤ _
  rw [he u σ hσ, e.base_z]
  exact h u σ hσ

lemma trial_height (j) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n in U, ∀ i,
      (P.μ n).h ((e.trial P j n 1).z i) ≤ (P.k n : ℝ) ^ c ∧
      (P.μ n).h ((e.trial P j n 1).slope i) ≤ (P.k n : ℝ) ^ c := by
  filter_upwards [height_echo P (coords y m) c hc, height_echo P (e.slope j) c hc,
    e.test_z P] with n h g he
  intro i
  refine ⟨?_, g i⟩
  change (P.μ n).h ((e.test P n 1).z i) ≤ _
  rw [he 0 1 (P.center n)]
  exact h i

/-- Transport on the solo seed, common to all the vertices. -/
def route (n : ℕ) (σ : Arch) :=
  gal e.n σ (e.test P n 1) (e.test P n σ)

private abbrev main (n : ℕ) (σ : Arch) :=
  site (Center.shadow P e.c n σ)

private lemma main_log :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u →
      (e.main P n σ).log = P.L n σ := by
  filter_upwards [Center.shadow_truth P e.c Dot.continuous_log] with n h
  intro u σ hσ
  funext i
  simp only [main, Holonomy.Site.log, site, stem_tgt, stem_src, Dot.log_one, sub_zero]
  exact (h i u σ hσ).2

lemma links [Curves.ProGalois] :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u →
      e.g.Links (e.route P n σ)
        (momentTransport d (χ σ) ((χ σ) ^ (m+1)) (P.b n σ)).val := by
  have hn : 1 ≤ e.n := Nat.one_le_iff_ne_zero.mpr (Nat.ne_zero_of_lt e.hm)
  filter_upwards [e.test_rel P, e.main_log P] with n h g
  intro u σ hσ
  specialize h u σ hσ
  rw [momentTransport_val, Units.val_pow_eq_pow_val]
  unfold route gal
  apply e.gen.arithmetic hn e.hd
  · intro i
    exact gradedScaling_gal1 _ (h _) (h _)
  · intro j
    rw [gal1_short_empty (h _) (h _)]
    simp [test, bigSite]
  · have hm : Holonomy.Site.Rel σ (e.main P n 1) (e.main P n σ) :=
      fun ⟨i, b⟩ => by cases b <;> exact h (.inl i, _)
    have eq := bettiMoment_gal hm e.hd
    rw [g 0 1 (P.center n), g u σ hσ] at eq
    exact eq.symm

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.PathDiagram

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Specialization.IntegerMaps
section

/-!
# Integral maps and arithmetic transport

An integral matrix induces a map of labels in the reverse direction. If the matrix respects
transport, the map commutes with relabeling on a set in the ultrafilter. This gives image and
preimage formulas for the measured profiles in reference coordinates.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.MeasurementSystem

open Calibration MovingFlags DiskDiagram Growth Filter Matrix

variable [StateSpace.Facts]
variable {p : Plan} {N : ℕ} {δ : ℝ} (s : MeasurementSystem p N δ)
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev dualMap (M : Matrix J I ℤ) (k) : s.wire J k →+ s.wire I k :=
  ComplexDigits.iAct _ Mᵀ

abbrev send (M : Matrix J I ℤ) (i) : (s.wire J).lab i → (s.wire I).lab i :=
  s.dualMap M (s.f.n i)

def Compatible (A : s.Transport I) (B : s.Transport J) (M : Matrix J I ℤ) : Prop :=
  ∀ v, ∀ᶠ i in s.f.V, (B v i).val * M.map Int.cast = M.map Int.cast * (A v i).val

variable (v : p.P)

lemma route_iso (A : s.Transport I) : (s.batch v).QuasiAdditiveEquiv (s.route v A) :=
  .addEquiv (fun i => returning _ (A v i))

omit [DecidableEq I] [DecidableEq J] in
lemma quasi (M : Matrix J I ℤ) : (s.batch v).QuasiAdditive (s.send M) :=
  .of_additive (fun _ => map_add (s.dualMap M _))

variable {A : s.Transport I} {B : s.Transport J} {M : Matrix J I ℤ}

lemma square (hc : s.Compatible A B M) :
    (s.batch v).Near (fun i x => s.route v A i (s.send M i x))
      (fun i x => s.send M i (s.route v B i x)) :=
  .of_eventually ((hc v).mono fun _ hi x => returning_iAct _ hi x)

variable {X : Profile s.f.V I} {Y : Profile s.f.V J}

lemma band_display (A : s.Transport I) (hX : X.Tame s.K s.S N) :
    (s.display v A X).Band 0 1 :=
  ((s.m v).band hX).relabel (s.route_iso v A)

lemma arrow (hc : s.Compatible A B M)
    (hX : X.Tame s.K s.S N) (hY : Y.Tame s.K s.S N)
    (h : X.Arrow s.K s.S Y (M.map (constGerm s.f.V))) :
    LimitState.Map (s.send M) (s.display v B Y) (s.display v A X) := by
  refine (LimitState.map_from_relabel (s.route_iso v B)).mpr ?_
  exact ((LimitState.map_relabel (s.route_iso v A) _).comp
    ((s.m v).arrow (M := fun _ => M) hX hY h)).of_near (s.square v hc)

lemma push (hc : s.Compatible A B M)
    (hX : X.Tame s.K s.S N) (hY : Y.Tame s.K s.S N)
    (h : X.Surj s.K s.S Y (M.map (constGerm s.f.V))) :
    LimitState.back (s.send M) 0 (s.display v A X) = s.display v B Y :=
  (LimitState.back_relabel_square (s.quasi v M) (s.route_iso v B) (s.route_iso v A)
    (s.square v hc) 0 _).trans <| congrArg _ ((s.m v).back (M := fun _ => M) hX hY h)

lemma pull (hc : s.Compatible A B M)
    (hX : X.Tame s.K s.S N) (hY : Y.Tame s.K s.S N)
    (h : X.Inj s.K s.S Y (M.map (constGerm s.f.V))) :
    LimitState.forward (s.send M) 1 (s.display v B Y) = s.display v A X :=
  (LimitState.forward_relabel_square (s.quasi v M) (s.route_iso v B) (s.route_iso v A)
    (s.square v hc) 1 _).trans <| congrArg _ ((s.m v).forward (M := fun _ => M) hX hY h)

variable {P : Type} {slot : P → p.P} (g : PP s.venue P slot)
    {x : P → Profile s.f.V I} {y : P → Profile s.f.V J}

def Eligible (A : s.Transport I) (x : P → Profile s.f.V I) : Prop :=
  g.Related (s.wire I) (fun z => s.display (slot z) A (x z))

lemma eligible_push (hc : s.Compatible A B M)
    (hx : ∀ z, (x z).Tame s.K s.S N) (hy : ∀ z, (y z).Tame s.K s.S N)
    (h : ∀ z, (x z).Surj s.K s.S (y z) (M.map (constGerm s.f.V)))
    (ha : s.Eligible g A x) : s.Eligible g B y :=
  Eq.mp (congrArg (g.Related _) (funext fun z => s.push (slot z) hc (hx z) (hy z) (h z))) <|
    g.back ha (s.wire J) (s.dualMap M) 0

lemma eligible_pull (hc : s.Compatible A B M)
    (hx : ∀ z, (x z).Tame s.K s.S N) (hy : ∀ z, (y z).Tame s.K s.S N)
    (h : ∀ z, (x z).Inj s.K s.S (y z) (M.map (constGerm s.f.V)))
    (hb : s.Eligible g B y) : s.Eligible g A x :=
  Eq.mp (congrArg (g.Related _) (funext fun z => s.pull (slot z) hc (hx z) (hy z) (h z))) <|
    g.forward hb (s.wire I) (s.dualMap M) 1

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.MeasurementSystem

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Specialization.Transport
section

/-!
# Transport of relations along framed arcs

The boundary relation `Early` is preserved by strict images and preimages. The center relation
`Late` is preserved by strict images. For a transverse arc, disc interpolation passes from
`Early` to `Late` at the center.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.MeasurementSystem

open Calibration MovingFlags DiskDiagram Growth Variation Filter Topology

variable [StateSpace.Facts]
variable {p : Plan} {N : ℕ} {δ : ℝ} (s : MeasurementSystem p N δ)
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev path (x : s.Tests) (i : s.f.I) : ℂ :=
  Phase.z (s.S.height i) (x.2 i)

lemma punct (x : s.Tests) : Punct s.S (s.path x) where
  tends := PathTransport.tendsto_phase s.f.tendsto _ _
  radius := .of_forall fun _ => Phase.le_norm_z (s.w.S_pos _).le _

lemma low (x : s.Tests) : s.S.Low (seqGerm s.f.V (s.path x)) := by
  refine (s.S.low_seqGerm _).mpr ⟨4 / 5, by norm_num, .of_forall fun i => ?_⟩
  rw [show -(4 / 5) * s.S.height i = -(4 * s.S.height i / 5) by ring]
  exact Phase.norm_z_le (s.w.S_pos _).le _

def Early (A : s.Transport I) (G : Frame I ℂ) (a : Arc I) : Prop :=
  s.Eligible s.pp.boundary A (fun x => alongArc s.f.V G a (s.path x))

def Late (A : s.Transport I) (G F : Frame I ℂ) : Prop :=
  s.Eligible s.pp.center.toPP A (fun _ => still s.f.V G F)

variable {A : s.Transport I} {B : s.Transport J} {M : Matrix J I ℤ}
variable {G : Frame I ℂ} {H : Frame J ℂ}
variable {a : Arc I} {b : Arc J}

lemma early_push (hc : s.Compatible A B M)
    (ra : Ready N G a) (rb : Ready N H b)
    (hd : G.Central H (M.map Int.cast)) (hs : a.Surj b (M.map Int.cast))
    (ha : s.Early A G a) : s.Early B H b :=
  s.eligible_push s.pp.boundary hc
    (fun x => ra.tame (s.punct x).tends) (fun x => rb.tame (s.punct x).tends)
    (fun x => surj_alongArc ra.weighs rb.weighs hd hs (s.punct x)) ha

lemma early_pull (hc : s.Compatible A B M)
    (ra : Ready N G a) (rb : Ready N H b)
    (hd : G.Central H (M.map Int.cast)) (hs : a.Inj b (M.map Int.cast))
    (hb : s.Early B H b) : s.Early A G a :=
  s.eligible_pull s.pp.boundary hc
    (fun x => ra.tame (s.punct x).tends) (fun x => rb.tame (s.punct x).tends)
    (fun x => inj_alongArc ra.weighs rb.weighs hd hs (s.punct x)) hb

lemma late_push {a : Frame I ℂ} {b : Frame J ℂ}
    (hc : s.Compatible A B M)
    (ra : SetUp N G a) (rb : SetUp N H b)
    (hd : G.Central H (M.map Int.cast)) (hs : a.Surj b (M.map Int.cast))
    (ha : s.Late A G a) : s.Late B H b :=
  s.eligible_push s.pp.center.toPP hc
    (fun _ => ra.tame) (fun _ => rb.tame)
    (fun _ => surj_still ra.weighs rb.weighs hd hs) ha

lemma stable (v : p.P) {x y : Profile s.f.V I} (h : Stable s.K s.S N x y) :
    s.display v A x = s.display v A y := by
  unfold display
  apply congrArg
  exact le_antisymm ((s.m v).le h.tame h.tame' h.arrow)
    ((s.m v).le h.tame' h.tame h.arrow')

lemma specialize_arc (ra : Ready N G a) (ht : a.Transverse)
    (ha : s.Early A G a) : s.Late A G (a.atPt 0) := by
  let r (i) : ℂ := outer (s.S.height i)
  have hr : Tendsto r s.f.V (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using!
      (PathTransport.tendsto_outer.comp s.S.grows).ofReal
  let slideDisc (z : DiscPoints s.f.I) := alongArc s.f.V G a (fun i => r i * z i)
  have he : slideDisc 0 = still s.f.V G (a.atPt 0) := by
    simp [slideDisc, alongArc_const]
  unfold Late Eligible
  rw [← he]
  refine specialize_discs ⟨_, p.k_grows.comp s.f.tendsto⟩ s.pp (s.wire I)
    (fun v z => s.display v A (slideDisc z)) ?_ ?_ ha
  · intro v
    exact ((s.m v).disc
      (lit_alongArc s.K.dial ra.weighs ht ra.boundG ra.boundF hr)).relabel (s.route_iso v A)
  · intro v z hz
    rw [he]
    refine s.stable v (ra.still (s.m v).midscale (tends_zoom hr z) ?_)
    refine (s.K.tiny_seqGerm _).mpr fun c _ => ?_
    filter_upwards [hz c, (Metric.tendsto_nhds.mp hr) 1 one_pos] with i hi hri
    rw [dist_zero_right] at hri
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hri.le).trans hi

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.MeasurementSystem

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Specialization.DirectSum
section

/-!
# Direct sums of measured arcs

The sum of the composites of block projections with their inclusions is the identity. Applying
the gluing lemma to the induced maps on labels transfers the boundary relation from the
individual arcs to their direct sum.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.MeasurementSystem

open Calibration MovingFlags DiskDiagram Growth Variation Slices Matrix

variable [StateSpace.Facts]
variable {p : Plan} {N : ℕ} {δ : ℝ} (s : MeasurementSystem p N δ)
variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

private lemma resolve (k : ℕ) (t : s.wire (I × D) k) :
    ∑ d : D, s.dualMap (project I d) k (s.dualMap (Slices.inject I d) k t) = t := by
  let f : Matrix (I × D) (I × D) ℤ →+ s.wire _ k := {
    toFun := fun M => s.dualMap M k t
    map_zero' := ComplexDigits.iAct_zero ..
    map_add' := fun _ _ => ComplexDigits.iAct_add .. }
  calc
    _ = f (∑ d : D, Slices.inject I d * project I d) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      exact ((congrArg (fun M => ComplexDigits.iAct _ M t) (transpose_mul ..)).trans
        (ComplexDigits.iAct_mul ..)).symm
    _ = t := by
      rw [Slices.total]
      exact (congrArg (fun M => ComplexDigits.iAct _ M t) transpose_one).trans (ComplexDigits.iAct_one ..)

abbrev stack (A : D → s.Transport I) : s.Transport (I × D) :=
  fun v i => glBlockDiagonal (fun d => A d v i)

lemma early_stack {G : D → Frame I ℂ} {a : D → Arc I}
    {H : Frame (I × D) ℂ} {b : Arc (I × D)} {A : D → s.Transport I}
    (r : Ready N H b)
    (hg : Pieces H G)
    (ha : ∀ z, Pieces (b.atPt z) (fun d => (a d).atPt z))
    (he : ∀ d, s.Early (A d) (G d) (a d)) :
    s.Early (s.stack A) H b := by
  have rt (x) := r.tame (K := s.K) (S := s.S) (s.punct x).tends
  have rg (d x) := (r.slice hg ha d).tame (K := s.K) (S := s.S) (s.punct x).tends
  refine reassemble s.pp.boundary _ _ 0 ?_
    (fun _ => s.wire I) _ he
    (fun d => s.dualMap (Slices.inject I d)) ?_
    (fun d => s.dualMap (project I d)) ?_ s.resolve
  · exact fun x => (s.band_display _ _ (rt x)).lower
  · exact fun d x => s.arrow _
      (fun v => .of_forall fun i => tx_inject (fun j => A j v i) d)
      (rg d x) (rt x) (inject_alongArc hg ha _ d)
  · exact fun d x => s.arrow _
      (fun v => .of_forall fun i => tx_project (fun j => A j v i) d)
      (rt x) (rg d x) (project_alongArc hg ha _ d)

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.MeasurementSystem

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Specialization.Boundary
section

/-!
# Specialization of the moment diagram

Choose permutations of the initial labels that stabilize along the inner ultrafilter. The
sampled vertices then satisfy the boundary condition. Holding the dormant frame fixed,
transfer the relation through the path diagram to the moment frame. A single field
automorphism for each sample and index determines the required transport.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Calibration Places MomentPacking PolyAction ArithmeticPlane Kummer Flags PathTransport Variation Filter

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
variable {K : IntermediateField ℚ ℂ} {y z : Option ι → K} {U : Ultrafilter ℕ}

abbrev plan (P : ApproxData J y z U) (d : ℕ) : Plan where
  U := U
  k := P.k
  k_large := P.k_large
  k_grows := P.k_grows
  η := P.η
  margin := P.margin
  μ := P.μ
  P := Mon J d
  packet n v := P.packet n (samplePoints J d v)
  mass n v := P.mass n (samplePoints J d v)

namespace PathDiagram

variable [StateSpace.Facts] {d m : ℕ} {δ : ℝ} (e : PathDiagram y z d m)

section generic

variable {p : Plan} (s : MeasurementSystem p e.N δ)
variable (A : s.Transport (Big e.n (Option ι) m))
variable (B : s.Transport (Mon (Option ι) d))

/-- Bring in the seed; then freeze the dormant flag. -/
private lemma begin_solo (hs : s.Prime) (j : e.g.D)
    (hd : Seed s.f e.n s.b (e.target j) (s.twist A)) :
    s.Early A ((e.solo j).atPt 0) (e.solo j) := by
  have he := hs (e.target j) _ e.deg_le A hd
  unfold MeasurementSystem.Early MeasurementSystem.Eligible
  refine (congrArg (s.pp.boundary.Related _) (funext fun x => ?_)).mp he
  exact s.stable x.1 <| (e.ready j).freeze (e.solo_weighs j) (s.m x.1).midscale
    (s.punct x).tends (s.low x)

/-- Move through the diagram, using intertwining squares. -/
private lemma through (hs : s.Prime)
    (hd : ∀ j, Seed s.f e.n s.b (e.target j) (s.twist A))
    (hl : ∀ v, ∀ᶠ i in s.f.V, e.g.Links (A v i) (B v i).val) :
    s.Late B e.g.G₃ e.g.F₃ := by
  let T₀ := s.stack (D := e.g.D) (fun _ => A)
  obtain ⟨T₁, T₂, hX, hY, hZ⟩ :
      ∃ T₁ T₂, s.Compatible T₀ T₁ e.g.X ∧
        s.Compatible T₂ T₁ e.g.Y ∧ s.Compatible T₂ B e.g.Z := by
    unfold Flags.Diagram.Links at hl
    choose T₁ h using (fun v => (hl v).choice)
    choose T₂ h using (fun v => (h v).choice)
    exact ⟨T₁, T₂,
      fun v => (h v).mono fun _ hi => hi.1,
      fun v => (h v).mono fun _ hi => hi.2.1,
      fun v => (h v).mono fun _ hi => hi.2.2⟩
  have h₀ : s.Early T₀ e.g.G₀ e.g.F₀ :=
    s.early_stack e.r₀ e.pieces₀ e.pieces fun j => e.begin_solo s A hs j (hd j)
  have h₁ := s.early_push hX e.r₀ e.r₁ e.gen.centralX e.gen.activeX h₀
  have h₂ := s.early_pull hY e.r₂ e.r₁ e.gen.centralY e.gen.activeY h₁
  have h₂' := s.specialize_arc e.r₂ e.gen.trans₂ h₂
  exact s.late_push hZ e.r₂.toSetUp e.r₃ e.gen.centralZ e.gen.activeZ h₂'

end generic

variable (P : ApproxData J y z U) (s : MeasurementSystem (plan P d) e.N δ)

abbrev seedTransport (σ : Mon J d → s.f.I → Arch) :
    s.Transport (Big e.n (Option ι) m) :=
  fun v i => e.route P (s.f.n i) (σ v i)

abbrev momentTransport (σ : Mon J d → s.f.I → Arch) :
    s.Transport (Mon (Option ι) d) :=
  fun v i => MomentPacking.momentTransport d (χ (σ v i)) ((χ (σ v i)) ^ (m+1)) (P.b (s.f.n i) (σ v i))

private def stamp (i : s.f.I) (σ : Arch) :=
  ComplexDigits.pDual (s.b (s.f.n i)) (e.route P (s.f.n i) σ)

omit [StateSpace.Facts] in
private lemma settle {X : Type} [Finite X] (a : ℕ → X) :
    ∃ k, ∀ᶠ b in cloud, a b = a k := by
  obtain ⟨x, hx⟩ := Ultrafilter.eventually_exists_iff.mp
    (show ∀ᶠ b in cloud, ∃ x, a b = x from .of_forall fun _ => ⟨_, rfl⟩)
  obtain ⟨k, hk⟩ := hx.exists
  exact ⟨k, hx.mono fun _ h => h.trans hk.symm⟩

private lemma seeded (σ : Mon J d → s.f.I → Arch)
    (h : ∀ v i, ∀ᶠ b in cloud, e.stamp P s i (s.f.σ i v b) = e.stamp P s i (σ v i))
    (j : e.g.D) :
    Seed s.f e.n s.b (e.target j) (s.twist (e.seedTransport P s σ)) := by
  refine ⟨fun n => e.trial P j n 1,
    fun i v b => e.trial P j (s.f.n i) (s.f.σ i v b), ?_⟩
  constructor
  · exact e.trial_height P j _ (plan P d).a_pos
  · intro v
    refine tendsto_def.mpr fun w hw => ?_
    change ∀ᶠ i in s.f.V, ∀ᶠ b in cloud, e.trial P j (s.f.n i) (s.f.σ i v b) ∈ w
    exact (s.f.eventually (e.trial_eventually P j hw)).mono fun i hi =>
      .of_forall fun b => hi _ _ (s.f.mem i v b)
  · intro v c _
    exact (s.f.eventually (e.trial_close P j c)).mono fun i hi =>
      .of_forall fun b => hi _ _ (s.f.mem i v b)
  · intro v
    exact (s.f.eventually (e.trial_rel P j)).mono fun i hi =>
      (h v i).mono fun b hb => ⟨P.fixes (s.f.mem i v b), hi _ _ (s.f.mem i v b), hb⟩

lemma execute [Curves.ProGalois] (hs : s.Prime) :
    ∃ σ : Mon J d → s.f.I → Arch,
      (∀ v i, σ v i ∈ P.packet (s.f.n i) (samplePoints J d v)) ∧
      s.Late (e.momentTransport P s σ) e.g.G₃ e.g.F₃ := by
  choose k hk using (fun v i => settle (fun b => e.stamp P s i (s.f.σ i v b)))
  let σ v i := s.f.σ i v (k v i)
  have h v i : σ v i ∈ P.packet (s.f.n i) (samplePoints J d v) := s.f.mem _ _ _
  refine ⟨σ, h, e.through s (e.seedTransport P s σ) _ hs (e.seeded P s σ hk) ?_⟩
  exact fun v => (s.f.eventually (e.links P)).mono fun i hi => hi _ _ (h v i)

end PathDiagram

end OAI.NumberTheory.Transcendence.Schanuel.Specialization

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Specialization.Contradiction
section

/-!
# Incompatibility of the jet and moment bounds

The positive lower bound in `SystemExistence` allows `JetBound.Certificates` to select two
degrees with a strict length gap. Specializing the path diagram gives related moment
measurements with this gap at every sample. The arithmetic packing bound rules out that
family, proving `ArithmeticPlane.NoApproxData`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open ArithmeticPlane DiskDiagram Filter JetBound PolyAction Kummer

variable [StateSpace.Facts]

private lemma bandwidth {p : Calibration.Plan} {N : ℕ} {δ : ℝ}
    (s : MeasurementSystem p N δ) : Bandwidth s.venue s.b := by
  obtain ⟨c, h⟩ := fitsBand p s.R
  exact ⟨c, (s.f.eventually h).mono fun _ hi =>
    (inv_mul_le_iff₀' (p.log_K_pos _)).mpr hi⟩

section

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
variable {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
variable {U : Ultrafilter ℕ} {d m : ℕ} {δ : ℝ}

omit [StateSpace.Facts] in
private lemma poised {D : Type} (u : Ultrafilter D) (e : PathDiagram y z d m) :
    JetProfile y z m (m+1) (Variation.still u e.g.G₃ e.g.F₃) := by
  have h (j) : e.g.G₃.degree j ∈ Set.Icc (m+1) (m+1+d) := by
    rw [e.gen.degree]
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left j.le _⟩
  exact ⟨h, h, e.g.F₃, rfl, e.gen.top, e.gen.contain⟩

private lemma impossible [DecidableEq J] [Curves.ProGalois] [MomentPacking.PackingBound]
    (P : ApproxData J y z U) (gap : Gap P δ d m)
    (e : PathDiagram y z d m)
    (s : MeasurementSystem (plan P d) e.N δ) (hs : s.Prime) : False := by
  let t : Focus P s.f.V := ⟨_, s.f.tendsto⟩
  have fit : t.Fits s.K s.S := by
    refine ⟨fun _ => rfl, .of_forall fun i => ?_⟩
    suffices 1 - P.η ≤ s.w.β from
      Real.rpow_le_rpow_of_exponent_le ((plan P d).one_lt_K _).le this
    refine le_trans ?_ s.w.lower.le
    change _ ≤ 1 - P.η / 16
    linarith [P.margin.1]
  obtain ⟨σ, mem, late⟩ := e.execute P s hs
  refine MomentPacking.PackingBound.clash P d s.f.tendsto (.of_forall fun _ => rfl) (bandwidth s)
    s.pp.center σ (fun v => .of_forall (mem v)) (fun v i => (χ (σ v i)) ^ (m+1))
    (fun v => (s.m v).x (Variation.still s.f.V e.g.G₃ e.g.F₃))
    (fun v => (s.m v).band e.r₃.tame) late ?_
  have mn : m ≤ e.N := by have := e.large; omega
  intro v
  have h := gap.length_lt t (s.m v) fit mn e.large e.r₃.tame (poised _ e)
  -- Align the reference indices explicitly; direct defeq here can be expensive.
  rw [show t.a = s.venue.k from rfl] at h
  exact h

end

theorem no_premise
    [Flags.Generation] [Curves.ProGalois] [MomentPacking.PackingBound]
    (power : SystemExistence) (cert : JetBound.Certificates) :
    ArithmeticPlane.NoApproxData := by
  classical
  obtain ⟨good, adj, floor⟩ := power
  refine ⟨good, adj, ?_⟩
  intro ι _ J _ K y z U P hp
  obtain ⟨β, lo, hi⟩ := exists_between (show 1 - P.η / 16 < 1 by linarith [P.margin.1])
  obtain ⟨δ, pos, sched⟩ := floor β ⟨by linarith [P.margin.2], hi⟩
  obtain ⟨d, m, gap⟩ := cert.gap P pos
  obtain ⟨e⟩ := PathDiagram.available P.adv d m
  obtain ⟨s, hs⟩ := sched (plan P d) lo hp e.N
  exact impossible P gap e s hs

end OAI.NumberTheory.Transcendence.Schanuel.Specialization

end
end
