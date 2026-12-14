import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part022Barrier
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part066Transport

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Shared.IsPoly
section

/-!
# Continuous polynomial functions

`IsPoly` abbreviates Mathlib's `CPolynomialOn` on the whole space. This file
registers it with `fun_prop` and supplies basic API, including matrix expressions
(`Matrix.Norms.Elementwise`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

variable (𝕜) in
/-- Everywhere polynomial locally. -/
def IsPoly (f : E → F) : Prop := CPolynomialOn 𝕜 f Set.univ

namespace IsPoly

variable {f : E → F}

lemma cpolynomialAt (hf : IsPoly 𝕜 f) (x : E) : CPolynomialAt 𝕜 f x :=
  hf x (Set.mem_univ x)

lemma analyticAt (hf : IsPoly 𝕜 f) (x : E) : AnalyticAt 𝕜 f x :=
  (hf.cpolynomialAt x).analyticAt

lemma continuous (hf : IsPoly 𝕜 f) : Continuous f := CPolynomialOn.continuous hf

lemma differentiable (hf : IsPoly 𝕜 f) : Differentiable 𝕜 f :=
  fun x => (hf.analyticAt x).differentiableAt

lemma fderiv (hf : IsPoly 𝕜 f) : IsPoly 𝕜 (fderiv 𝕜 f) :=
  CPolynomialOn.fderiv hf

lemma congr {g : E → F} (hf : IsPoly 𝕜 f) (h : ∀ x, f x = g x) : IsPoly 𝕜 g :=
  funext h ▸ hf

lemma const {c : F} : IsPoly 𝕜 (fun _ : E => c) := CPolynomialOn_const

lemma clm (L : E →L[𝕜] F) : IsPoly 𝕜 L := L.cpolynomialOn _

lemma id : IsPoly 𝕜 (fun x : E => x) := clm (.id 𝕜 E)

lemma comp {f : F → G} {g : E → F} (hf : IsPoly 𝕜 f) (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x => f (g x)) :=
  CPolynomialOn.comp hf hg fun _ _ => Set.mem_univ _

lemma add {g : E → F} (hf : IsPoly 𝕜 f) (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x => f x + g x) := CPolynomialOn.add hf hg

lemma sub {g : E → F} (hf : IsPoly 𝕜 f) (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x => f x - g x) := CPolynomialOn.sub hf hg

lemma neg (hf : IsPoly 𝕜 f) : IsPoly 𝕜 (fun x => -f x) :=
  (const.sub hf).congr fun _ => zero_sub _

lemma sum {ι : Type*} {s : Finset ι} {f : ι → E → F} (hf : ∀ i ∈ s, IsPoly 𝕜 (f i)) :
    IsPoly 𝕜 (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

lemma fst {f : E → F × G} (hf : IsPoly 𝕜 f) : IsPoly 𝕜 (fun x => (f x).1) :=
  (clm (.fst 𝕜 F G)).comp hf

lemma snd {f : E → F × G} (hf : IsPoly 𝕜 f) : IsPoly 𝕜 (fun x => (f x).2) :=
  (clm (.snd 𝕜 F G)).comp hf

lemma prodMk {g : E → G} (hf : IsPoly 𝕜 f) (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x => (f x, g x)) := by
  refine (((clm (.inl 𝕜 F G)).comp hf).add ((clm (.inr 𝕜 F G)).comp hg)).congr ?_
  intro x
  exact Prod.ext (add_zero _) (zero_add _)

section

variable {ι : Type*} [Fintype ι] {G : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]

lemma eval (i : ι) : IsPoly 𝕜 (fun x : ∀ i, G i => x i) :=
  clm (𝕜 := 𝕜) (.proj (φ := G) i)

lemma apply {f : E → ∀ i, G i} (hf : IsPoly 𝕜 f) (i : ι) :
    IsPoly 𝕜 (fun x => f x i) := (eval i).comp hf

lemma pi {f : E → ∀ i, G i} (hf : ∀ i, IsPoly 𝕜 (fun x => f x i)) :
    IsPoly 𝕜 (fun x i => f x i) := by
  classical
  refine (sum (s := Finset.univ) (fun i _ => (clm (.single 𝕜 G i)).comp (hf i))).congr ?_
  intro x
  ext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Ne.symm hji]
  · simp

lemma pi_iff {f : E → ∀ i, G i} : IsPoly 𝕜 f ↔ ∀ i, IsPoly 𝕜 (fun x => f x i) :=
  ⟨apply, pi⟩

end

lemma bilin_map (L : E →L[𝕜] F →L[𝕜] G) :
    IsPoly 𝕜 (fun x : E × F => L x.1 x.2) := by
  intro x hx
  refine ⟨_, 3, _, L.hasFPowerSeriesOnBall_bilinear x, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, (Nat.sub_add_cancel hn).symm⟩
  exact L.fpowerSeriesBilinear_apply_add_three x k

lemma bilin (L : F →L[𝕜] G →L[𝕜] H) {g : E → G} (hf : IsPoly 𝕜 f) (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x => L (f x) (g x)) :=
  (bilin_map L).comp (hf.prodMk hg)

lemma clm_apply {g : E → F →L[𝕜] G} (hg : IsPoly 𝕜 g) (hf : IsPoly 𝕜 f) :
    IsPoly 𝕜 (fun x => g x (f x)) :=
  bilin (ContinuousLinearMap.id 𝕜 (F →L[𝕜] G)) hg hf

lemma cmm {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace 𝕜 (A i)]
    (L : ContinuousMultilinearMap 𝕜 A F) :
    IsPoly 𝕜 L := L.cpolynomialOn

lemma cle (L : E ≃L[𝕜] F) : IsPoly 𝕜 L :=
  clm L.toContinuousLinearMap

lemma linearMap [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] (L : E →ₗ[𝕜] F) :
    IsPoly 𝕜 L := clm L.toContinuousLinearMap

lemma linearEquiv [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] (L : E ≃ₗ[𝕜] F) :
    IsPoly 𝕜 L := linearMap L.toLinearMap

lemma smul {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    [Module A F] [IsBoundedSMul A F] [IsScalarTower 𝕜 A F]
    {s : E → A} (hs : IsPoly 𝕜 s) (hf : IsPoly 𝕜 f) :
    IsPoly 𝕜 (fun x => s x • f x) :=
  bilin (ContinuousLinearMap.lsmul 𝕜 A (E := F)) hs hf

lemma star [StarRing 𝕜] [TrivialStar 𝕜]
    [StarAddMonoid F] [StarModule 𝕜 F] [ContinuousStar F] (hf : IsPoly 𝕜 f) :
    IsPoly 𝕜 (fun x => star (f x)) :=
  (cle (starL' 𝕜)).comp hf

lemma mul {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    {f g : E → A} (hf : IsPoly 𝕜 f) (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x => f x * g x) :=
  bilin (ContinuousLinearMap.mul 𝕜 A) hf hg

lemma pow {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    {f : E → A} (hf : IsPoly 𝕜 f) (n : ℕ) :
    IsPoly 𝕜 (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

lemma prod {ι A : Type*} [NormedCommRing A] [NormedAlgebra 𝕜 A]
    {s : Finset ι} {f : ι → E → A} (hf : ∀ i ∈ s, IsPoly 𝕜 (f i)) :
    IsPoly 𝕜 (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact mul (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

lemma div_const {A : Type*} [NormedField A] [NormedAlgebra 𝕜 A]
    {f : E → A} (hf : IsPoly 𝕜 f) (c : A) :
    IsPoly 𝕜 (fun x => f x / c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul const

lemma complex_re : IsPoly ℝ Complex.re := clm Complex.reCLM

lemma complex_im : IsPoly ℝ Complex.im := clm Complex.imCLM

lemma complex_ofReal : IsPoly ℝ Complex.ofReal := clm Complex.ofRealCLM

lemma complex_conj : IsPoly ℝ (starRingEnd ℂ) := star id

section Matrix

open Matrix
open scoped Matrix.Norms.Elementwise

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

lemma matrix_iff {f : E → Matrix m n F} :
    IsPoly 𝕜 f ↔ ∀ i j, IsPoly 𝕜 (fun x => f x i j) :=
  (pi_iff (f := f)).trans (forall_congr' fun _ => pi_iff)

lemma entry {f : E → Matrix m n F} (hf : IsPoly 𝕜 f) (i : m) (j : n) :
    IsPoly 𝕜 (fun x => f x i j) := matrix_iff.mp hf i j

lemma matrix_of : IsPoly 𝕜 (fun x : m → n → F => Matrix.of x) :=
  id

lemma transpose : IsPoly 𝕜 (fun x : Matrix m n F => xᵀ) :=
  matrix_iff.mpr fun i j => entry id j i

lemma submatrix {q : Type*} [Fintype q] (i : p → m) (j : q → n) :
    IsPoly 𝕜 (fun x : Matrix m n F => x.submatrix i j) :=
  matrix_iff.mpr fun a b => entry id (i a) (j b)

lemma matrix_map {g : F → G} (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x : Matrix m n F => x.map g) :=
  matrix_iff.mpr fun i j => hg.comp (entry id i j)

lemma trace : IsPoly 𝕜 (fun x : Matrix n n F => x.trace) :=
  sum fun i _ => entry id i i

lemma conjTranspose [StarRing 𝕜] [TrivialStar 𝕜]
    [StarAddMonoid F] [StarModule 𝕜 F] [ContinuousStar F] :
    IsPoly 𝕜 (fun x : Matrix m n F => xᴴ) :=
  matrix_iff.mpr fun i j => star (entry id j i)

lemma diagonal [DecidableEq n] : IsPoly 𝕜 (fun x : n → F => diagonal x) := by
  refine matrix_iff.mpr fun i j => ?_
  simp only [diagonal_apply]
  by_cases h : i = j
  · simp only [ite_eq_left h]
    exact eval i
  · simp only [ite_eq_right h]
    exact const

variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]

lemma dotProduct {u v : E → n → A} (hu : IsPoly 𝕜 u) (hv : IsPoly 𝕜 v) :
    IsPoly 𝕜 (fun x => u x ⬝ᵥ v x) :=
  sum fun i _ => mul (hu.apply i) (hv.apply i)

lemma matrix_mul {f : E → Matrix m n A} {g : E → Matrix n p A}
    (hf : IsPoly 𝕜 f) (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x => f x * g x) :=
  matrix_iff.mpr fun i j => sum fun k _ => mul (hf.entry i k) (hg.entry k j)

lemma matrix_pow [DecidableEq n] {f : E → Matrix n n A} (hf : IsPoly 𝕜 f)
    (k : ℕ) : IsPoly 𝕜 (fun x => f x ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const
  | succ k ih => simp only [pow_succ]; exact matrix_mul ih hf

lemma mulVec {f : E → Matrix m n A} {u : E → n → A}
    (hf : IsPoly 𝕜 f) (hu : IsPoly 𝕜 u) :
    IsPoly 𝕜 (fun x => f x *ᵥ u x) :=
  pi_iff.mpr fun i => sum fun k _ => mul (hf.entry i k) (hu.apply k)

lemma vecMul {u : E → m → A} {f : E → Matrix m n A}
    (hu : IsPoly 𝕜 u) (hf : IsPoly 𝕜 f) :
    IsPoly 𝕜 (fun x => u x ᵥ* f x) :=
  pi_iff.mpr fun i => sum fun k _ => mul (hu.apply k) (hf.entry k i)

lemma vecMulVec {u : E → m → A} {v : E → n → A}
    (hu : IsPoly 𝕜 u) (hv : IsPoly 𝕜 v) :
    IsPoly 𝕜 (fun x => vecMulVec (u x) (v x)) :=
  matrix_iff.mpr fun i j => mul (hu.apply i) (hv.apply j)

lemma det [DecidableEq n] {B : Type*} [NormedCommRing B] [NormedAlgebra 𝕜 B] :
    IsPoly 𝕜 (fun x : Matrix n n B => x.det) := by
  simp only [det_apply']
  exact sum fun σ _ => mul const (prod fun i _ => entry id (σ i) i)

end Matrix

lemma sub_val {S : Submodule 𝕜 F} : IsPoly 𝕜 (fun x : S => (x : F)) :=
  clm S.subtypeL

lemma sub_mk [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] {S : Submodule 𝕜 F}
    (hf : IsPoly 𝕜 f) (hf' : ∀ x, f x ∈ S) :
    IsPoly 𝕜 (fun x => (⟨f x, hf' x⟩ : S)) := by
  obtain ⟨P, hP⟩ := (LinearMap.id (M := S) (R := 𝕜)).exists_extend
  exact ((linearMap P).comp hf).congr fun x => DFunLike.congr_fun hP ⟨_, hf' x⟩

lemma of_linearMap_comp [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    (h : ∀ L : F →ₗ[𝕜] 𝕜, IsPoly 𝕜 (fun x => L (f x))) :
    IsPoly 𝕜 f := by
  let b := Module.finBasis 𝕜 F
  refine (sum (s := Finset.univ)
    (fun i _ => smul (h (b.coord i)) (const (c := b i)))).congr ?_
  exact fun x => b.sum_repr (f x)

lemma partialSum (p : FormalMultilinearSeries 𝕜 E F) (n : ℕ) :
    IsPoly 𝕜 (p.partialSum n) :=
  sum fun i _ => (cmm (p i)).comp (pi fun _ => id)

variable [PreconnectedSpace E]

open Filter Topology

lemma eq_partialSum (hf : IsPoly 𝕜 f) :
    ∃ (p : FormalMultilinearSeries 𝕜 E F) (n : ℕ), f = p.partialSum n := by
  obtain ⟨p, n, r, h⟩ := hf.cpolynomialAt 0
  refine ⟨p, n, AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := 𝕜) (z₀ := 0)
    (fun x _ => hf.analyticAt x) (fun x _ => (partialSum p n).analyticAt x) ?_⟩
  filter_upwards [Metric.eball_mem_nhds (0 : E) h.r_pos] with x hx
  simpa using h.eq_partialSum x hx n le_rfl

lemma induction_on [FiniteDimensional 𝕜 E] {P : (E → F) → Prop} (hf : IsPoly 𝕜 f)
    (c : ∀ a, P (fun _ => a))
    (add : ∀ g h, P g → P h → P (fun x => g x + h x))
    (smul : ∀ (L : E →ₗ[𝕜] 𝕜) g, P g → P (fun x => L x • g x)) : P f := by
  classical
  obtain ⟨p, n, rfl⟩ := hf.eq_partialSum
  have sum {ι : Type} {f : ι → E → F} (h : ∀ i, P (f i)) (s : Finset ι) :
      P (fun x => ∑ i ∈ s, f i x) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact c _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact add _ _ (h i) ih
  unfold FormalMultilinearSeries.partialSum
  refine sum (fun i => ?_) _
  let b := Module.finBasis 𝕜 E
  have eq (x : E) : p i (fun _ => x) =
      ∑ j : Fin i → Fin (Module.finrank 𝕜 E),
        (∏ k, b.coord (j k) x) • p i (fun k => b (j k)) := by
    conv => lhs; rw [← b.sum_repr x]
    rw [(p i).map_sum]
    congr 1
    ext j
    exact (p i).map_smul_univ _ _
  simp_rw [eq]
  refine sum (fun j => ?_) _
  induction (Finset.univ : Finset (Fin i)) using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_smul]; exact c _
  | @insert k s hk ih =>
    simp only [Finset.prod_insert hk, mul_smul]
    exact smul _ _ ih

lemma restrictScalars (K : Type*) [NontriviallyNormedField K] [NormedAlgebra K 𝕜]
    [NormedSpace K E] [NormedSpace K F] [IsScalarTower K 𝕜 E] [IsScalarTower K 𝕜 F]
    (hf : IsPoly 𝕜 f) : IsPoly K f := by
  obtain ⟨p, n, rfl⟩ := hf.eq_partialSum
  exact partialSum (fun i => (p i).restrictScalars K) n

/-- Homogenize a polynomial map after choosing some total degree. -/
lemma homogenize (hf : IsPoly 𝕜 f) :
    ∃ (d : ℕ) (g : 𝕜 × E → F), IsPoly 𝕜 g ∧
      ∀ (t : 𝕜) x, g (t, t • x) = (t ^ d) • f x := by
  obtain ⟨p, n, rfl⟩ := hf.eq_partialSum
  refine ⟨n, fun x => ∑ i ∈ Finset.range n,
    x.1 ^ (n-i) • p i (fun _ => x.2), ?_, ?_⟩
  · exact sum fun i _ => smul (id.fst.pow _) ((cmm (p i)).comp (pi fun _ => id.snd))
  intro t x
  unfold FormalMultilinearSeries.partialSum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(p i).map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← mul_smul, ← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hi).le]

open MvPolynomial

lemma mvPolynomial {ι A : Type*} [Fintype ι] [NormedCommRing A] [NormedAlgebra 𝕜 A]
    (p : MvPolynomial ι A) : IsPoly 𝕜 (fun x => p.eval x) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (eval i)

lemma mvPolynomial_iff {ι : Type*} [Fintype ι] [PreconnectedSpace 𝕜]
    {f : (ι → 𝕜) → 𝕜} :
    IsPoly 𝕜 f ↔ ∃ p : MvPolynomial ι 𝕜, ∀ x, p.eval x = f x := by
  refine ⟨?_, fun ⟨p,h⟩ => (mvPolynomial p).congr h⟩
  intro hf
  refine induction_on (P := fun f : (ι → 𝕜) → 𝕜 =>
    ∃ p : MvPolynomial ι 𝕜, ∀ x, p.eval x = f x) hf (fun a => ⟨C a, fun _ => eval_C _⟩) ?_ ?_
  · intro g h ig ih
    rcases ig with ⟨p,hp⟩
    rcases ih with ⟨q,hq⟩
    exact ⟨p+q, fun x => by rw [map_add, hp, hq]⟩
  · intro L g ig
    rcases ig with ⟨p,hp⟩
    refine ⟨(∑ i, X i * C (L (Pi.basisFun 𝕜 ι i))) * p, fun x => ?_⟩
    dsimp only
    rw [map_mul, hp, map_sum, smul_eq_mul]
    congr 1
    conv_rhs => rw [← (Pi.basisFun 𝕜 ι).sum_repr x]
    simp

end IsPoly

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.Laplacian
section

/-!
# The Laplacian and subharmonic maximum principle

Further Laplacian API (composition, bilinear, sum).
For C² functions with nonnegative Laplacian we prove the maximum principle, the
three-circles bound and a punctured disc maximum principle.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Lap

open Filter Topology InnerProductSpace Laplacian

variable {E : Type*} [NormedAddCommGroup E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {x : E}

lemma fderiv_fderiv_comp [NormedSpace ℝ E] {f : F → G} {g : E → F}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) x v w =
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x v w) +
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
  have eq : fderiv ℝ (f ∘ g) =ᶠ[𝓝 x] fun y => (fderiv ℝ f ∘ g) y ∘L fderiv ℝ g y := by
    filter_upwards [hg.continuousAt.eventually (hf.eventually (by simp)), hg.eventually (by simp)]
      with y hf hg using fderiv_comp y (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide))
  have hf₂ := (hf.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
  have hg₂ := (hg.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
  rw [eq.fderiv_eq, ((hf₂.hasFDerivAt.comp x (hg.differentiableAt (by decide)).hasFDerivAt).clm_comp
      hg₂.hasFDerivAt).fderiv]
  rfl

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]

lemma coord (b : OrthonormalBasis ι ℝ E) (f : E → F) :
    Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i) := by
  simp [laplacian_eq_iteratedFDeriv_orthonormalBasis f b, iteratedFDeriv_two_apply]

lemma comp (b : OrthonormalBasis ι ℝ E) {f : F → G} {g : E → F}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) :
    Δ (f ∘ g) x = fderiv ℝ f (g x) (Δ g x) +
      ∑ i, fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x (b i)) (fderiv ℝ g x (b i)) := by
  simp only [coord b, fderiv_fderiv_comp hf hg, Finset.sum_add_distrib, map_sum]

lemma prodMk {f : E → F} {g : E → G} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y => (f y, g y)) x = (Δ f x, Δ g x) :=
  Prod.ext
    ((hf.prodMk hg).laplacian_CLM_comp_left (l := ContinuousLinearMap.fst ℝ F G)).symm
    ((hf.prodMk hg).laplacian_CLM_comp_left (l := ContinuousLinearMap.snd ℝ F G)).symm

lemma bilin (b : OrthonormalBasis ι ℝ E) (B : F →L[ℝ] G →L[ℝ] H)
    {f : E → F} {g : E → G} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y => B (f y) (g y)) x =
      B (f x) (Δ g x) + B (Δ f x) (g x) +
      (2 : ℝ) • ∑ i, B (fderiv ℝ f x (b i)) (fderiv ℝ g x (b i)) := by
  have hB := B.isBoundedBilinearMap
  have dB : fderiv ℝ (fun z : F × G => B z.1 z.2) = ⇑B.deriv₂ := by
    funext z
    rw [hB.fderiv]
    rfl
  refine (comp b hB.contDiff.contDiffAt (hf.prodMk hg)).trans ?_
  have dfg := ((hf.differentiableAt (by decide)).hasFDerivAt.prodMk
    (hg.differentiableAt (by decide)).hasFDerivAt).fderiv
  simp only [prodMk hf hg, dB, B.deriv₂.fderiv, dfg, ContinuousLinearMap.coe_deriv₂,
    ContinuousLinearMap.prod_apply, Finset.sum_add_distrib, two_smul]

lemma scalar_comp {f : ℝ → F} {g : E → ℝ}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) :
    Δ (f ∘ g) x = Δ g x • deriv f (g x) + ‖fderiv ℝ g x‖ ^ 2 • deriv (deriv f) (g x) := by
  let b := stdOrthonormalBasis ℝ E
  have := FiniteDimensional.complete ℝ E
  have d2 (y : ℝ) : fderiv ℝ (fderiv ℝ f) (g x) y y = y^2 • deriv (deriv f) (g x) := by
    simpa [iteratedFDeriv_two_apply, Fin.prod_univ_two, sq, iteratedDeriv_succ] using
      (iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod (f := f) (x := g x) (m := ![y,y]))
  have e : ∑ i, (fderiv ℝ g x (b i))^2 = ‖fderiv ℝ g x‖^2 := by
    simpa only [toDual_symm_apply, LinearIsometryEquiv.norm_map] using
      b.sum_sq_inner_left ((toDual ℝ E).symm (fderiv ℝ g x))
  rw [comp b hf hg, fderiv_eq_smul_deriv]
  simp_rw [d2, ← Finset.sum_smul, e]

lemma sum {α : Type*} {s : Finset α} {f : α → E → F} (h : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    Δ (fun x => ∑ i ∈ s, f i x) x = ∑ i ∈ s, Δ (f i) x := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    iteratedFDeriv_fun_sum_apply (n := 2) h, sum_apply]
  rw [Finset.sum_comm]

/-! ## Maximum principle -/

lemma deriv_deriv_nonpos {f : ℝ → ℝ} {a : ℝ} (h : IsLocalMax f a) (hc : ContinuousAt f a) :
    deriv (deriv f) a ≤ 0 := by
  by_contra! hp
  have lo := isLocalMin_of_deriv_deriv_pos hp h.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 a] fun _ => f a := by
    filter_upwards [h, lo] with y hy hy' using le_antisymm hy hy'
  simp [he.deriv.deriv_eq] at hp

lemma hessian_nonpos {f : G → ℝ} {x : G}
    (h : IsLocalMax f x) (hc : ContDiffAt ℝ 2 f x) (v : G) :
    fderiv ℝ (fderiv ℝ f) x v v ≤ 0 := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  let g : ℝ → G := fun t => x + L t
  have gx : g 0 = x := by simp [g]
  rw [← gx] at h hc ⊢
  have hg : ContDiffAt ℝ 2 g 0 := by fun_prop
  have hn : iteratedDeriv 2 (f ∘ g) 0 ≤ 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact deriv_deriv_nonpos (h.comp_continuous hg.continuousAt) (hc.comp _ hg).continuousAt
  have dg : fderiv ℝ g = fun _ => L := by ext; simp [g]
  have Lv : L 1 = v := by simp [L]
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_two_apply, fderiv_fderiv_comp hc hg, dg, Lv] at hn
  simpa using hn

variable {f : E → ℝ}

lemma nonpos (h : IsLocalMax f x) (hc : ContDiffAt ℝ 2 f x) : Δ f x ≤ 0 := by
  rw [coord (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_nonpos fun _ _ => hessian_nonpos h hc _

lemma norm_sq (x : E) : Δ (fun y : E => ‖y‖ ^ 2) x = 2 * Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have hid : Δ (id : E → E) x = 0 := by simp [coord b, funext fun x : E => fderiv_id (𝕜 := ℝ) (x := x)]
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have BB (y) : B y y = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
  simpa [BB, hid, b.orthonormal.norm_eq_one] using
    bilin (x := x) b B contDiffAt_id contDiffAt_id

/-- C² at the point and Laplacian nonnegative there. -/
structure Good (f : E → ℝ) (x : E) : Prop where
  smooth : ContDiffAt ℝ 2 f x
  nonneg : 0 ≤ Δ f x

lemma Good.continuousAt (h : Good f x) : ContinuousAt f x := h.smooth.continuousAt

lemma Good.sub {g : E → ℝ} (h : Good f x) (hg : HarmonicAt g x) : Good (f - g) x := by
  refine ⟨h.smooth.sub hg.1, ?_⟩
  simpa [h.smooth.laplacian_sub hg.1, hg.2.self_of_nhds] using h.nonneg

lemma maximum [Nontrivial E] {K : Set E} (hk : IsCompact K) (hc : ContinuousOn f K)
    (hf : ∀ x ∈ interior K, Good f x) {M : ℝ} (hm : ∀ x ∈ frontier K, f x ≤ M)
    (hx : x ∈ K) : f x ≤ M := by
  let q := fun y : E => ‖y‖ ^ 2
  have cq : ContDiff ℝ 2 q := by
    let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
    have : q = fun y => B y y := funext fun y => (real_inner_self_eq_norm_sq y).symm
    rw [this]; fun_prop
  obtain ⟨C,hC⟩ := hk.bddAbove_image cq.continuous.continuousOn
  have lim : Tendsto (fun ε => M + ε * C) (𝓝[>] (0 : ℝ)) (𝓝 M) := by
    simpa using tendsto_const_nhds (x := M) |>.add
      ((tendsto_nhdsWithin_of_tendsto_nhds (show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id)).mul_const C)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  have cg : ContinuousOn (f + ε • q) K :=
    hc.add (continuousOn_const.smul cq.continuous.continuousOn)
  obtain ⟨y,hy,hymax⟩ := hk.exists_isMaxOn ⟨x,hx⟩ cg
  have hni : y ∉ interior K := by
    intro hi
    have c1 := (hf y hi).smooth
    have c2 : ContDiffAt ℝ 2 (ε • q) y := contDiffAt_const.smul cq.contDiffAt
    apply not_lt_of_ge (nonpos (hymax.isLocalMax (mem_interior_iff_mem_nhds.mp hi)) (c1.add c2))
    rw [c1.laplacian_add c2, laplacian_smul ε cq.contDiffAt, norm_sq, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (hf y hi).nonneg
      (mul_pos hε <| mul_pos (by norm_num) <| Nat.cast_pos.mpr Module.finrank_pos)
  calc f x
      ≤ f x + ε * q x := le_add_of_nonneg_right (mul_nonneg hε.le (sq_nonneg _))
    _ ≤ f y + ε * q y := hymax hx
    _ ≤ M + ε * C := add_le_add (hm y ⟨subset_closure hy,hni⟩)
      (mul_le_mul_of_nonneg_left (hC (Set.mem_image_of_mem _ hy)) hε.le)

open Real Metric

variable {u : ℂ → ℝ} {r R M B : ℝ} {z : ℂ}

/-- Three circles, logarithmic majorant form. -/
lemma three_circles (a b c : ℝ) (hr : 0 < r)
    (h : ∀ z, r ≤ ‖z‖ → ‖z‖ ≤ R → Good u z)
    (small : ∀ z, ‖z‖ = r → u z ≤ a + b * (log r - c))
    (big : ∀ z, ‖z‖ = R → u z ≤ a + b * (log R - c))
    (hz : r ≤ ‖z‖) (hz' : ‖z‖ ≤ R) : u z ≤ a + b * (log ‖z‖ - c) := by
  let v := fun z : ℂ => u z - (a + b * (log ‖z‖ - c))
  let K := closedBall (0 : ℂ) R \ ball 0 r
  have hk : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have km (x : ℂ) : x ∈ K ↔ ‖x‖ ≤ R ∧ r ≤ ‖x‖ := by simp [K]
  have hv : ∀ x ∈ K, Good v x := by
    intro x hx
    obtain ⟨hR,hs⟩ := (km x).mp hx
    have hlog := analyticAt_id.harmonicAt_log_norm (z := x) (norm_pos_iff.mp (hr.trans_le hs))
    exact (h x hs hR).sub ((harmonicAt_const a).add
      ((hlog.sub (harmonicAt_const c)).const_smul (c := b)))
  refine sub_nonpos.mp (maximum (f := v) hk (fun x hx => (hv x hx).continuousAt.continuousWithinAt)
    (fun x hx => hv x (interior_subset hx)) ?_ ((km z).mpr ⟨hz',hz⟩))
  intro x hx
  unfold v
  apply sub_nonpos.mpr
  have hh := frontier_inter_subset (closedBall 0 R) (ball 0 r)ᶜ hx
  rw [frontier_compl] at hh
  rcases hh with hi|hi
  · have he : ‖x‖ = R := by simpa using frontier_closedBall_subset_sphere hi.1
    rw [he]; exact big x he
  · have he : ‖x‖ = r := by simpa using frontier_ball_subset_sphere hi.2
    rw [he]; exact small x he

lemma punct_max (h : ∀ z, z ≠ 0 → ‖z‖ ≤ R → Good u z ∧ u z ≤ B)
    (big : ∀ z, ‖z‖ = R → u z ≤ M) (hz : z ≠ 0) (hz' : ‖z‖ ≤ R) : u z ≤ M := by
  have lim : Tendsto (fun b => M + b * (log ‖z‖ - log R)) (𝓝[<] 0) (𝓝 M) := by
    simpa using (show Continuous (fun b => M + b * (log ‖z‖ - log R)) by fun_prop)
      |>.continuousWithinAt (x := 0) (s := Set.Iio 0)
      |>.tendsto
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with b hb
  obtain ⟨r,hr,hr0,hrz⟩ := ((tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg (show b < 0 from hb)
    |>.eventually (eventually_ge_atTop (B - M + b * log R))).and
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT (norm_pos_iff.mpr hz)))).exists
  refine three_circles _ _ _ hr0 (fun w hw hw' =>
    (h w (norm_pos_iff.mp (hr0.trans_le hw)) hw').1) ?_ (by simpa using big) hrz hz'
  intro w hw
  apply (h w (norm_pos_iff.mp (hw.symm ▸ hr0)) (hw.trans_le (hrz.trans hz'))).2.trans
  linarith

/-- Given a fixed upper bound B on a fixed disc and a bound A on a tiny inner circle,
one has (A+o(1)) on a fixed-factor enlargement of that circle. -/
lemma tiny {A ρ : ℝ} (B : ℝ) (hA : A < M) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hR : 0 < R) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ u : ℂ → ℝ,
      (∀ z, ‖z‖ ≤ R → Good u z ∧ u z ≤ B) →
      (∀ z, ‖z‖ = ρ * d → u z ≤ A) →
      (∀ z, ‖z‖ = d → u z < M) := by
  obtain ⟨b,hb,hb0⟩ : ∃ b, A - b * log ρ < M ∧ 0 < b := by
    have he : ∀ᶠ b in 𝓝[>] (0 : ℝ), A - b * log ρ < M :=
      (show Continuous (fun b => A - b * log ρ) from by fun_prop).continuousWithinAt.eventually
        (gt_mem_nhds (by simpa))
    exact (he.and self_mem_nhdsWithin).exists
  filter_upwards [Ioc_mem_nhdsGT hR, (tendsto_log_nhdsGT_zero.const_mul_atBot hb0).eventually
    (eventually_le_atBot (A - B + b * (log R - log ρ)))] with d hd hd'
  intro u hub hua z hz
  refine (three_circles A b (log (ρ * d)) (mul_pos hρ hd.1)
    (fun w _ hw => (hub w hw).1) (by simpa using hua) ?_
    (by rw [hz]; exact mul_le_of_le_one_left hd.1.le hρ') (hz.trans_le hd.2)).trans_lt ?_
  · intro w hw
    apply (hub w hw.le).2.trans
    rw [log_mul hρ.ne' hd.1.ne']
    linarith only [hd']
  · rw [hz, log_mul hρ.ne' hd.1.ne']
    linarith only [hb]

/-! ## A negative power criterion -/

lemma rpow (h : ContDiffAt ℝ 2 f x) (hx : f x ≠ 0) (p : ℝ) :
    Δ (fun y => (f y) ^ p) x =
      p * f x ^ (p - 1 - 1) * (f x * Δ f x + (p - 1) * ‖fderiv ℝ f x‖ ^ 2) := by
  refine (scalar_comp (Real.contDiffAt_rpow_const_of_ne hx) h).trans ?_
  rw [Real.deriv_rpow_const', deriv_const_mul_field, Real.deriv_rpow_const,
    Real.rpow_sub_one hx (p - 1), smul_eq_mul, smul_eq_mul]
  field_simp

private lemma unit_test [Nontrivial E] (L : E →L[ℝ] ℝ) : ∃ e, ‖e‖ = 1 ∧ L e = ‖L‖ := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨x,rfl⟩ := (toDual ℝ E).surjective L
  by_cases hx : x = 0
  · obtain ⟨e,he⟩ := exists_norm_eq E zero_le_one
    exact ⟨e, he, by simp [hx]⟩
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx'], ?_⟩
  rw [map_smul, toDual_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul,
    LinearIsometryEquiv.norm_map]
  field_simp

lemma good_neg_rpow [Nontrivial E] {δ : ℝ} (hδ : 0 ≤ δ) (h : ContDiffAt ℝ 2 f x)
    (hx : 0 < f x)
    (bound : ∀ (c : ℝ) (e : E), ‖e‖ = 1 →
      4 * c * fderiv ℝ f x e ≤ c^2 * ((4 / (1 + δ)) * f x) + Δ f x) :
    Good (fun y => -(f y ^ (-δ))) x := by
  refine ⟨(h.rpow_const_of_ne hx.ne').neg, ?_⟩
  change 0 ≤ Δ (-(fun y => f y ^ (-δ))) x
  rw [laplacian_neg, Pi.neg_apply, rpow h hx.ne', neg_mul, neg_mul, neg_neg]
  apply mul_nonneg (mul_nonneg hδ (Real.rpow_nonneg hx.le _))
  obtain ⟨e,he,ee⟩ := unit_test (fderiv ℝ f x)
  specialize bound ((1 + δ) * ‖fderiv ℝ f x‖ / (2 * f x)) e he
  rw [ee] at bound
  field_simp at bound
  linarith only [bound]

end OAI.NumberTheory.Transcendence.Lap

end
end

-- OAI.NumberTheory.Transcendence.Shared.LinearNormalization
section

/-
Ported and combined from
* OAI/Computability/VPVNP/LinearNormalization{Line,Root,Tower,Direction}.lean
* OAI/Computability/BorderVNP/GeneratorNormalization.lean
at openai/math 231fff3d84657fd4e36282e32c099d048bbe6b68, under the Apache License
2.0 (see LICENSE). Modified for OAI.NumberTheory.Transcendence namespaces and active toolchain;
unused parts omitted.
-/

/-!
# Linear normalization over a prescribed infinite subfield

The main theorem is `normalize_over_base`. The coefficients for the linear forms
in a Noether normalization can lie in a prescribed infinite subfield.
-/

section
namespace OAI.NumberTheory.Transcendence.Shared.LinearNormalization

section

variable {I E A : Type*} [CommSemiring E] [CommSemiring A] [Algebra E A]

/-- Restriction to the affine line through `h` with direction `v`. -/
noncomputable def line (p : MvPolynomial I E) (h : I → A) (v : I → E) : Polynomial A :=
  MvPolynomial.aeval (fun i => Polynomial.C (h i) + Polynomial.C (algebraMap E A (v i)) * Polynomial.X) p

private theorem top_product (s : Finset I) (f : I → Polynomial A) (d : I → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hds, hcs⟩ := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    have hdi := hd i (Finset.mem_insert_self i s)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdi hds),
      (Polynomial.coeff_mul_add_eq_of_natDegree_le hdi hds).trans (congrArg (_ * ·) hcs)⟩

private theorem line_monomial (e : I →₀ ℕ) (r : E) (h : I → A) (v : I → E) :
    (line (MvPolynomial.monomial e r) h v).natDegree ≤ e.degree ∧
    (line (MvPolynomial.monomial e r) h v).coeff e.degree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.monomial e r)) := by
  let f (i : I) := Polynomial.C (h i) + Polynomial.C (algebraMap E A (v i)) * Polynomial.X
  have hf (i : I) : (f i).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hc (i : I) : (f i).coeff 1 = algebraMap E A (v i) := by simp [f]
  have hfd (i : I) : (f i ^ e i).natDegree ≤ e i := by
    simpa using Polynomial.natDegree_pow_le_of_le (e i) (hf i)
  have hfc (i : I) : (f i ^ e i).coeff (e i) = algebraMap E A (v i) ^ e i := by
    simpa [hc] using Polynomial.coeff_pow_of_natDegree_le (m := e i) (hf i)
  obtain ⟨hdeg, hcoeff⟩ := top_product e.support (fun i => f i ^ e i) e (fun i _ => hfd i)
  simp only [line, MvPolynomial.aeval_monomial, Polynomial.algebraMap_apply, Finsupp.prod,
    Finsupp.degree_apply, MvPolynomial.eval_monomial, map_mul, map_prod, map_pow]
  exact ⟨(Polynomial.natDegree_C_mul_le _ _).trans hdeg,
    by rw [Polynomial.coeff_C_mul, hcoeff]; simp_rw [hfc]⟩

private theorem line_eq_sum (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    line p h v = ∑ e ∈ p.support, line (MvPolynomial.monomial e (p.coeff e)) h v := by
  unfold line
  conv_lhs => rw [p.as_sum, map_sum]

/-- Restriction to an affine line cannot increase the total degree. -/
theorem natDegree_line_le (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).natDegree ≤ p.totalDegree := by
  rw [line_eq_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he =>
    (line_monomial e _ h v).1.trans (MvPolynomial.le_totalDegree he)

/-- Only the top homogeneous component contributes to the coefficient of the
highest possible power of the line parameter. -/
theorem coeff_line_totalDegree (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).coeff p.totalDegree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p)) := by
  classical
  rw [line_eq_sum, Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply,
    map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases hd : e.degree = p.totalDegree
  · simpa only [hd, ite_true] using (line_monomial e (p.coeff e) h v).2
  · rw [ite_eq_right hd]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((line_monomial e _ h v).1.trans_lt
      (lt_of_le_of_ne (MvPolynomial.le_totalDegree he) hd))

end

section

variable {K B A I : Type*} [Field K] [CommRing B] [Nontrivial B] [Algebra K B]
    [CommRing A] [Algebra B A]

theorem isIntegral_of_line_root (p : MvPolynomial I K) (h : I → B) (v : I → K) (x : A)
    (ht : MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p) ≠ 0)
    (hx : Polynomial.aeval x (line p h v) = 0) : IsIntegral B x := by
  have htop : IsUnit ((line p h v).coeff p.totalDegree) := by
    rw [coeff_line_totalDegree]
    exact ht.isUnit.map (algebraMap K B)
  have hdegree := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_line_le p h v) htop.ne_zero
  have hu : IsUnit (line p h v).leadingCoeff := by simpa [Polynomial.leadingCoeff, hdegree] using htop
  refine ⟨hu.unit⁻¹.val • line p h v, Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hu, ?_⟩
  change Polynomial.aeval x (hu.unit⁻¹.val • line p h v) = 0
  rw [map_smul, hx, smul_zero]

end

section

variable {K A I : Type*} [CommRing K] [CommRing A] [Algebra K A]

theorem integral_over_new_generators (B : Subalgebra K A) (g : I → A)
    (hgen : ∀ i, IsIntegral B (g i)) (a : A)
    (ha : IsIntegral (Algebra.adjoin K (Set.range g)) a) : IsIntegral B a := by
  let T := integralClosure B A
  have hle : Algebra.adjoin K (Set.range g) ≤ T.restrictScalars K :=
    Algebra.adjoin_le (by rintro x ⟨i, rfl⟩; exact hgen i)
  let f := Subalgebra.inclusion hle
  have h : IsIntegral T a :=
    RingHom.IsIntegralElem.of_comp (f := f.toRingHom) (g := algebraMap T A) ha
  exact isIntegral_trans (A := T) a h

end

section

open MvPolynomial

/-- A monomial of maximal degree survives in the top homogeneous component. -/
theorem topComponent_ne_zero {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    (hp : p ≠ 0) : homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨d, hd, hdeg⟩ :=
    p.support.exists_mem_eq_sup (support_nonempty.mpr hp) (fun d => d.degree)
  change p.totalDegree = d.degree at hdeg
  intro h
  apply mem_support_iff.mp hd
  simpa [coeff_homogeneousComponent, hdeg.symm] using
    congrArg (fun q : MvPolynomial σ R => q.coeff d) h

end

section

open MvPolynomial

/-- The affine grid over an infinite subfield detects polynomials over the extension field. -/
theorem exists_base_nonzero (K : Type*) [Field K] [Infinite K] {E ι : Type*} [Field E]
    [Algebra K E] {p : MvPolynomial ι E} (hp : p ≠ 0) :
    ∃ a : ι → K, eval (algebraMap K E ∘ a) p ≠ 0 := by
  by_contra! he
  apply hp
  apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap K E))
    (fun _ => Set.infinite_range_of_injective (algebraMap K E).injective)
  intro x hx
  choose a ha using fun i => hx i (Set.mem_univ i)
  have h : x = algebraMap K E ∘ a := by
    funext i
    exact (ha i).symm
  simp [h, he]

variable {K E A : Type*} [Field K] [Infinite K] [Field E] [Algebra K E]
  [CommRing A] [Nontrivial A] [Algebra E A] [Algebra K A] [IsScalarTower K E A]

private theorem base_shear {n : ℕ} (g : Fin (n+1) → A)
    (dep : ¬ Function.Injective (aeval g : MvPolynomial (Fin (n+1)) E →ₐ[E] A)) :
    ∃ v : Fin n → K, ∀ i : Fin (n+1),
      IsIntegral (Algebra.adjoin E (Set.range (fun j : Fin n => g j.succ - v j • g 0))) (g i) := by
  classical
  rw [injective_iff_map_eq_zero] at dep
  push Not at dep
  obtain ⟨p, hp, hne⟩ := dep
  obtain ⟨w, hw⟩ := exists_base_nonzero K (mul_ne_zero (X_ne_zero (R := E) (0 : Fin (n+1)))
    (topComponent_ne_zero hne))
  rw [map_mul, mul_ne_zero_iff, eval_X] at hw
  let v := algebraMap K E ∘ w
  let slopes (j : Fin n) := w j.succ * (w 0)⁻¹
  let sh (j : Fin n) := g j.succ - slopes j • g 0
  let B := Algebra.adjoin E (Set.range sh)
  let h : Fin (n+1) → B := Fin.cons 0 (fun j => ⟨sh j, Algebra.subset_adjoin ⟨j, rfl⟩⟩)
  let x := (v 0)⁻¹ • g 0
  have coords (i : Fin (n+1)) : algebraMap B A (h i) + v i • x = g i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change (0 : A) + v 0 • ((v 0)⁻¹ • g 0) = _
      simp [smul_smul, show v 0 ≠ 0 from hw.1]
    · change (g j.succ - slopes j • g 0) + v j.succ • ((v 0)⁻¹ • g 0) = _
      rw [smul_smul, ← algebraMap_smul E (slopes j) (g 0)]
      simp [v, slopes]
  have root : Polynomial.aeval x (line p h v) = 0 := by
    let f : Polynomial B →ₐ[E] A := (Polynomial.aeval x).restrictScalars E
    change f (aeval _ p) = 0
    rw [MvPolynomial.comp_aeval_apply]
    have hsub : (fun i => f (Polynomial.C (h i) + Polynomial.C (algebraMap E B (v i)) *
        Polynomial.X)) = g := by
      funext i
      simpa [f, Algebra.smul_def, ← IsScalarTower.algebraMap_apply E B A] using coords i
    change aeval _ p = 0
    rw [show (fun i => f ((Polynomial.C (h i) + Polynomial.C (algebraMap E B (v i)) *
      Polynomial.X))) = g from hsub]
    exact hp
  have hx := isIntegral_of_line_root p h v x hw.2 root
  refine ⟨slopes, fun i => ?_⟩
  change IsIntegral B (g i)
  rw [← coords i]
  exact isIntegral_algebraMap.add (hx.smul (v i))

/-- Normalize an integral tuple over `E` with linear forms from the subfield `K`.
The number of surviving forms is at most the input dimension. -/
theorem normalize_over_base {n : ℕ} (g : Fin n → A)
    (hg : ∀ a : A, IsIntegral (Algebra.adjoin E (Set.range g)) a) :
    ∃ r ≤ n, ∃ Q : Fin r → A,
      (∀ j, Q j ∈ Submodule.span K (Set.range g)) ∧
      Function.Injective (aeval Q : MvPolynomial (Fin r) E →ₐ[E] A) ∧
      ∀ a : A, IsIntegral (Algebra.adjoin E (Set.range Q)) a := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, g, fun j => j.elim0, ?_, hg⟩
    intro p q eq
    rw [eq_C_of_isEmpty p, eq_C_of_isEmpty q] at eq ⊢
    exact congrArg C ((algebraMap E A).injective (by simpa only [aeval_C] using eq))
  | succ n ih =>
    by_cases hi : Function.Injective (aeval g : MvPolynomial (Fin (n+1)) E →ₐ[E] A)
    · exact ⟨_, le_rfl, g, fun j => Submodule.subset_span ⟨j, rfl⟩, hi, hg⟩
    obtain ⟨v, hv⟩ := base_shear (K := K) g hi
    let g' (j : Fin n) := g j.succ - v j • g 0
    obtain ⟨r, hr, Q, hQ, hinj, hint⟩ := ih g' (fun a =>
      integral_over_new_generators (Algebra.adjoin E (Set.range g')) g hv a (hg a))
    have hs : Submodule.span K (Set.range g') ≤ Submodule.span K (Set.range g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.succ, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    exact ⟨r, hr.trans (Nat.le_succ _), Q, fun j => hs (hQ j), hinj, hint⟩

end

end OAI.NumberTheory.Transcendence.Shared.LinearNormalization

end
end

-- OAI.NumberTheory.Transcendence.Shared.TensorWedge
section

/-!
# Alternating tensors

The array of maximal minors, as an alternating tensor. `twedge` variant takes
a family of tensors as inputs, and flattens the output. Includes tests for a
subspace to be preserved, via an exterior line.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TPower

open Matrix Function MatrixApprox Submodule

variable {R S β ι κ d : Type*} [Fintype β] [DecidableEq β]

/-- Array of maximal minors. -/
def wedge [CommRing R] (v : β → ι → R) (i : β → ι) : R :=
  (Matrix.of fun k l => v k (i l)).det

/-- Flattened wedge of tensors. -/
def twedge [CommRing R] (v : β → (d → ι) → R) :
    (β × d → ι) → R := flatten (wedge v)

section
variable [CommRing R]

theorem wedge_apply (v : β → ι → R) (i : β → ι) :
    wedge v i = (Matrix.of fun k l => v k (i l)).det := rfl

theorem twedge_apply (v : β → (d → ι) → R) (i : β × d → ι) :
    twedge v i = wedge v (curry i) := rfl

theorem wedge_eq_sum (v : β → ι → R) :
    wedge v = ∑ σ : Equiv.Perm β, ((σ.sign : ℤ) : R) • piKVec (v ∘ σ) := by
  ext
  simp [wedge_apply, det_apply', piKVec_apply]

/-- Bundled alternating map. -/
def wedgeAlt : (ι → R) [⋀^β]→ₗ[R] ((β → ι) → R) :=
  MultilinearMap.alternatization piKVecMulti

theorem wedgeAlt_apply (v : β → ι → R) : wedgeAlt v = wedge v := by
  rw [wedgeAlt, MultilinearMap.alternatization_apply, wedge_eq_sum]
  simp only [Units.smul_def, Int.cast_smul_eq_zsmul]
  rfl

theorem wedge_map [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (v : β → ι → R) (f : F) :
    wedge (fun k => f ∘ v k) = f ∘ wedge v := by
  ext
  exact ((RingHomClass.toRingHom f).map_det _).symm

theorem wedge_combination (v : β → ι → R) (C : Matrix β β R) :
    wedge (fun k => ∑ l, C k l • v l) = C.det • wedge v := by
  ext i
  simp only [wedge_apply, Pi.smul_apply, smul_eq_mul, ← det_mul]
  congr 1
  ext
  simp [Matrix.mul_apply]

theorem wedge_mem_span {v w : β → ι → R}
    (h : ∀ k, v k ∈ span R (Set.range w)) :
    wedge v ∈ R ∙ wedge w := by
  choose C hC using fun k => (mem_span_range_iff_exists_fun R).mp (h k)
  rw [← funext hC, mem_span_singleton]
  exact ⟨_, (wedge_combination w (Matrix.of C)).symm⟩

theorem wedge_mem {v : β → ι → R} {V : Submodule R (ι → R)} (hv : ∀ k, v k ∈ V) :
    wedge v ∈ tspace β V := by
  rw [wedge_eq_sum]
  exact Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (piKVec_mem fun k => hv (σ k))

theorem tmat_mulVec_wedge [Fintype ι] (A : Matrix κ ι R) (v : β → ι → R) :
    tmat β A *ᵥ wedge v = wedge (fun k => A *ᵥ v k) := by
  simp only [wedge_eq_sum, mulVec_sum, mulVec_smul, tmat_mulVec_piKVec]
  rfl

theorem tLie_mulVec_wedge [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (v : β → ι → R) :
    tLie β A *ᵥ wedge v = ∑ k, wedge (update v k (A *ᵥ v k)) := by
  simp only [wedge_eq_sum, mulVec_sum, mulVec_smul, tLie_mulVec_piKVec, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  refine Fintype.sum_equiv σ _ _ (fun k => ?_)
  congr 2
  ext t
  by_cases h : t = k <;> simp [h]

theorem twedge_map [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (v : β → (d → ι) → R) (f : F) :
    twedge (fun k => f ∘ v k) = f ∘ twedge v := by
  rw [twedge, wedge_map]; rfl

theorem twedge_combination (v : β → (d → ι) → R) (C : Matrix β β R) :
    twedge (fun k => ∑ l, C k l • v l) = C.det • twedge v := by
  rw [twedge, wedge_combination, map_smul, twedge]

theorem twedge_mem_span {v w : β → (d → ι) → R}
    (h : ∀ k, v k ∈ span R (Set.range w)) :
    twedge v ∈ R ∙ twedge w := by
  obtain ⟨a,e⟩ := mem_span_singleton.mp (wedge_mem_span h)
  exact mem_span_singleton.mpr ⟨a, by rw [twedge, twedge, ← e, map_smul]⟩

variable [Fintype d]

theorem twedge_mem {v : β → (d → ι) → R} {V : Submodule R (ι → R)}
    (hv : ∀ k, v k ∈ tspace d V) :
    twedge v ∈ tspace (β × d) V := flatten_mem (wedge_mem hv)

variable [DecidableEq d] [Fintype ι]

theorem tmat_mulVec_twedge (A : Matrix κ ι R) (v : β → (d → ι) → R) :
    tmat (β × d) A *ᵥ twedge v = twedge (fun k => tmat d A *ᵥ v k) := by
  rw [twedge, tmat_mulVec_flatten, tmat_mulVec_wedge, twedge]

theorem tLie_mulVec_twedge [DecidableEq ι] (A : Matrix ι ι R) (v : β → (d → ι) → R) :
    tLie (β × d) A *ᵥ twedge v = ∑ k, twedge (update v k (tLie d A *ᵥ v k)) := by
  rw [twedge, tLie_mulVec_flatten, tLie_mulVec_wedge, map_sum]
  rfl

end

section
variable [Field R]

theorem linearIndependent_of_wedge {v : β → ι → R} (h : wedge v ≠ 0) :
    LinearIndependent R v := by
  rw [← wedgeAlt_apply] at h
  exact of_not_not (fun hn => h (wedgeAlt.map_linearDependent v hn))

theorem wedge_ne_zero [Finite ι] {v : β → ι → R} (h : LinearIndependent R v) :
    wedge v ≠ 0 := by
  let := Fintype.ofFinite ι
  let M := Matrix.of v
  have hr : M.rank = Fintype.card β := M.rank_eq_finrank_span_row.trans
    (linearIndependent_iff_card_eq_finrank_span.mp h).symm
  obtain ⟨i,hi⟩ := M.exists_independent_cols hr.ge
  have hdet : wedge v i ≠ 0 := (M.det_submatrix_ne_zero_iff hr id i).mpr ⟨h,hi⟩
  exact fun e => hdet (congrFun e i)

theorem wedge_ne_zero_iff [Finite ι] {v : β → ι → R} :
    wedge v ≠ 0 ↔ LinearIndependent R v := ⟨linearIndependent_of_wedge, wedge_ne_zero⟩

theorem twedge_ne_zero_iff [Finite d] [Finite ι] {v : β → (d → ι) → R} :
    twedge v ≠ 0 ↔ LinearIndependent R v := by
  simp only [twedge, EmbeddingLike.map_ne_zero_iff, wedge_ne_zero_iff]

theorem slice_wedge_diag (v : β → ι → R) (i : β → ι) (k l : β) :
    slice k i (wedge v) (i l) = if l = k then wedge v i else 0 := by
  rw [slice_apply]
  split
  · next h => rw [h, update_eq_self]
  · next h =>
    rw [wedge_apply]
    apply det_zero_of_column_eq h
    intro t
    simp [h]

theorem linearIndependent_slice_wedge {v : β → ι → R} {i : β → ι} (h : wedge v i ≠ 0) :
    LinearIndependent R (fun k => slice k i (wedge v)) := by
  rw [Fintype.linearIndependent_iff]
  intro c e l
  have := congrFun e (i l)
  simpa [slice_wedge_diag, h] using this

/-- For a nonzero minor, slices there span exactly what the inputs span. -/
theorem span_slice_wedge {v : β → ι → R} {i : β → ι} (h : wedge v i ≠ 0) :
    span R (Set.range fun k => slice k i (wedge v)) = span R (Set.range v) := by
  have := Module.Finite.span_of_finite R (Set.finite_range v)
  apply Submodule.eq_of_le_of_finrank_eq
  · refine span_le.mpr ?_
    rintro _ ⟨k,rfl⟩
    exact slice_mem k i (wedge_mem fun _ => subset_span (Set.mem_range_self _))
  · rw [finrank_span_eq_card (linearIndependent_slice_wedge h),
      finrank_span_eq_card (linearIndependent_of_wedge (fun e => h (congrFun e i)))]

theorem wedge_mem_iff {v : β → ι → R} (hv : wedge v ≠ 0) {V : Submodule R (ι → R)} :
    wedge v ∈ tspace β V ↔ ∀ k, v k ∈ V := by
  refine ⟨fun h => ?_, wedge_mem⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  suffices span R (Set.range v) ≤ V from fun k => this (subset_span (Set.mem_range_self k))
  rw [← span_slice_wedge hi]
  refine span_le.mpr ?_
  rintro _ ⟨k,rfl⟩
  exact slice_mem k i h

theorem wedge_mem_span_iff {v w : β → ι → R} (hv : wedge v ≠ 0) :
    wedge v ∈ R ∙ wedge w ↔ ∀ k, v k ∈ span R (Set.range w) := by
  refine ⟨fun h => (wedge_mem_iff hv).mp ?_, wedge_mem_span⟩
  obtain ⟨c,e⟩ := mem_span_singleton.mp h
  rw [← e]
  exact Submodule.smul_mem _ _ (wedge_mem fun k => subset_span (Set.mem_range_self k))

omit [Fintype β] [DecidableEq β] in
private theorem flatten_mem_span {x y : (β → d → ι) → R} :
    flatten x ∈ R ∙ flatten y ↔ x ∈ R ∙ y := by
  simp only [mem_span_singleton, ← map_smul, EmbeddingLike.apply_eq_iff_eq]

theorem twedge_mem_span_iff {v w : β → (d → ι) → R} (hv : twedge v ≠ 0) :
    twedge v ∈ R ∙ twedge w ↔ ∀ k, v k ∈ span R (Set.range w) := by
  simp only [twedge, EmbeddingLike.map_ne_zero_iff] at hv
  rw [twedge, twedge, flatten_mem_span, wedge_mem_span_iff hv]

end

section
variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem slice_piKVec [CommRing R] (k : β) (i : β → ι) (v : β → ι → R) :
    slice k i (piKVec v) = (∏ t ∈ Finset.univ.erase k, v t (i t)) • v k := by
  ext j
  rw [slice_apply, piKVec_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k),
      update_self, Pi.smul_apply, smul_eq_mul]
  congr 1
  exact Finset.prod_congr rfl (fun _ ht => by rw [update_of_ne (Finset.mem_erase.mp ht).1])

theorem slice_tLie_sub_mem [CommRing R] (k : β) (i : β → ι) (A : Matrix ι ι R)
    {V : Submodule R (ι → R)} {x} (hx : x ∈ tspace β V) :
    slice k i (tLie β A *ᵥ x) - A *ᵥ slice k i x ∈ V := by
  induction hx using tspace_induction with
  | zero => simp
  | add _ _ _ _ h h' =>
    rw [mulVec_add, map_add, map_add, mulVec_add, add_sub_add_comm]
    exact V.add_mem h h'
  | smul _ _ _ h =>
    rw [mulVec_smul, map_smul, map_smul, mulVec_smul, ← smul_sub]
    exact V.smul_mem _ h
  | pure v hv =>
    rw [tLie_mulVec_piKVec, map_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    simp_rw [slice_piKVec]
    have e : (∏ t ∈ Finset.univ.erase k, update v k (A *ᵥ v k) t (i t)) =
        ∏ t ∈ Finset.univ.erase k, v t (i t) :=
      Finset.prod_congr rfl (fun _ ht => by rw [update_of_ne (Finset.mem_erase.mp ht).1])
    rw [e, mulVec_smul, update_self, add_sub_cancel_right]
    refine V.sum_mem (fun l hl => V.smul_mem _ ?_)
    rw [update_of_ne (Finset.mem_erase.mp hl).1.symm]
    exact hv k

variable [Field R]

/-- Detect Lie stability via the wedge line. -/
theorem tLie_wedge_mem_iff (A : Matrix ι ι R) {v : β → ι → R} (hv : wedge v ≠ 0) :
    tLie β A *ᵥ wedge v ∈ R ∙ wedge v ↔
    ∀ x ∈ span R (Set.range v), A *ᵥ x ∈ span R (Set.range v) := by
  let V := span R (Set.range v)
  have hm : ∀ k, v k ∈ V := fun k => subset_span (Set.mem_range_self k)
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    suffices span R (Set.range v) ≤ V.comap A.mulVecLin from fun _ hx => this hx
    rw [← span_slice_wedge hi]
    apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    obtain ⟨a,e⟩ := mem_span_singleton.mp h
    have h' : tLie β A *ᵥ wedge v ∈ tspace β V := e ▸ Submodule.smul_mem _ _ (wedge_mem hm)
    have := V.sub_mem (slice_mem k i h') (slice_tLie_sub_mem k i A (wedge_mem hm))
    rw [sub_sub_cancel] at this
    exact this
  · intro h
    rw [tLie_mulVec_wedge]
    refine Submodule.sum_mem _ fun k _ => wedge_mem_span fun t => ?_
    rcases eq_or_ne t k with rfl | ht
    · rw [update_self]; exact h _ (hm t)
    · rw [update_of_ne ht]; exact hm t

theorem tmat_wedge_mem_iff {A : Matrix ι ι R} (ha : IsUnit A) {v : β → ι → R}
    (hv : wedge v ≠ 0) :
    tmat β A *ᵥ wedge v ∈ R ∙ wedge v ↔
    ∀ x ∈ span R (Set.range v), A *ᵥ x ∈ span R (Set.range v) := by
  have hw : tmat β A *ᵥ wedge v ≠ 0 := by
    have hinj := mulVec_injective_of_isUnit (isUnit_tmat (d := β) ha)
    exact fun e => hv (hinj (by rw [e,mulVec_zero]))
  rw [tmat_mulVec_wedge] at hw ⊢
  rw [wedge_mem_span_iff hw]
  change _ ↔ span R (Set.range v) ≤ (span R (Set.range v)).comap A.mulVecLin
  rw [span_le, Set.range_subset_iff]
  rfl

variable [Fintype d] [DecidableEq d]

theorem tLie_twedge_mem_iff (A : Matrix ι ι R) {v : β → (d → ι) → R} (hv : twedge v ≠ 0) :
    tLie (β × d) A *ᵥ twedge v ∈ R ∙ twedge v ↔
    ∀ x ∈ span R (Set.range v), tLie d A *ᵥ x ∈ span R (Set.range v) := by
  simp only [twedge, EmbeddingLike.map_ne_zero_iff] at hv
  rw [twedge, tLie_mulVec_flatten, flatten_mem_span, tLie_wedge_mem_iff _ hv]

theorem tmat_twedge_mem_iff {A : Matrix ι ι R} (ha : IsUnit A)
    {v : β → (d → ι) → R} (hv : twedge v ≠ 0) :
    tmat (β × d) A *ᵥ twedge v ∈ R ∙ twedge v ↔
    ∀ x ∈ span R (Set.range v), tmat d A *ᵥ x ∈ span R (Set.range v) := by
  simp only [twedge, EmbeddingLike.map_ne_zero_iff] at hv
  rw [twedge, tmat_mulVec_flatten, flatten_mem_span, tmat_wedge_mem_iff (isUnit_tmat ha) hv]

end

section
variable [Field R]

/-- Linear map adjoining a tensor to a family of tensors, wedging, and flattening.
Its kernel is the span of the family if independent. -/
def detector (v : β → (d → ι) → R) :
    ((d → ι) → R) →ₗ[R] ((Option β × d → ι) → R) :=
  flatten.toLinearMap.comp
    (wedgeAlt.toMultilinearMap.toLinearMap (Option.elim' 0 v) none)

theorem detector_apply (v : β → (d → ι) → R) (x : (d → ι) → R) :
    detector v x = twedge (Option.elim' x v) := by
  change flatten (wedgeAlt (update (Option.elim' 0 v) none x)) = _
  rw [wedgeAlt_apply, show update (Option.elim' 0 v) none x = Option.elim' x v by
      funext k; cases k <;> simp, twedge]

theorem ker_detector [Finite d] [Finite ι]
    {v : β → (d → ι) → R} (h : LinearIndependent R v) :
    (detector v).ker = span R (Set.range v) := by
  ext x
  rw [LinearMap.mem_ker, detector_apply]
  apply not_iff_not.mp
  rw [← ne_eq, twedge_ne_zero_iff, linearIndependent_option]
  exact and_iff_right h

variable [Fintype d]

theorem detector_mem {v : β → (d → ι) → R} {V : Submodule R (ι → R)}
    (hv : ∀ k, v k ∈ tspace d V) {x} (hx : x ∈ tspace d V) :
    detector v x ∈ tspace (Option β × d) V := by
  rw [detector_apply]
  apply twedge_mem
  rintro (_|k)
  · exact hx
  · exact hv k

omit [Fintype d] in
theorem detector_mem_span {v w : β → (d → ι) → R}
    (h : ∀ k, v k ∈ span R (Set.range w)) (x : (d → ι) → R) :
    detector v x ∈ R ∙ detector w x := by
  rw [detector_apply, detector_apply]
  apply twedge_mem_span
  rintro (_|k)
  · exact subset_span ⟨none,rfl⟩
  · exact span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨some i,rfl⟩) (h k)

theorem tmat_mulVec_detector [DecidableEq d] [Fintype ι]
    (A : Matrix κ ι R) (v : β → (d → ι) → R) (x : (d → ι) → R) :
    tmat (Option β × d) A *ᵥ detector v x =
      detector (fun k => tmat d A *ᵥ v k) (tmat d A *ᵥ x) := by
  rw [detector_apply, tmat_mulVec_twedge, detector_apply]
  congr 1
  funext k; cases k <;> rfl

end

end OAI.NumberTheory.Transcendence.TPower

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.HarmonicMetric
section

/-!
# Harmonic metrics

Degenerate (even rectangular) version of the harmonic matrix metric PDE. We
give pointwise formulation in terms of connection matrices, and show stability
under tensor products and elementary linear operations.

Matrix norm instances use `Matrix.Norms.Elementwise` throughout.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.HarmonicMetric

open Laplacian Matrix Filter
open scoped Matrix.Norms.Elementwise Kronecker Topology

variable {𝕜 : Type*} [RCLike 𝕜] {m n p q : Type*}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q]

structure Connection (P : ℂ → Matrix m n 𝕜) (A : ℂ → Matrix n n 𝕜) (z : ℂ) : Prop where
  contDiffAt : ContDiffAt ℝ 2 P z
  deriv (d : ℂ) : fderiv ℝ P z d = P z * A d
  lap : Δ P z = P z * (A 1 * A 1 + A Complex.I * A Complex.I)

def HarmonicAt (P : ℂ → Matrix m n 𝕜) (z : ℂ) : Prop := ∃ A, Connection P A z

variable {P : ℂ → Matrix m n 𝕜} {A : ℂ → Matrix n n 𝕜} {z : ℂ}

lemma Connection.harmonicAt (h : Connection P A z) : HarmonicAt P z := ⟨_, h⟩

lemma HarmonicAt.contDiffAt (h : HarmonicAt P z) : ContDiffAt ℝ 2 P z :=
  h.choose_spec.contDiffAt

lemma Connection.differentiableAt (h : Connection P A z) : DifferentiableAt ℝ P z :=
  h.contDiffAt.differentiableAt (by simp)

open InnerProductSpace

lemma Connection.congr (h : Connection P A z)
    {Q : ℂ → Matrix m n 𝕜} (e : P =ᶠ[𝓝 z] Q) : Connection Q A z where
  contDiffAt := h.contDiffAt.congr_of_eventuallyEq e.symm
  deriv d := by rw [← e.fderiv_eq, h.deriv, e.eq_of_nhds]
  lap := by rw [← (laplacian_congr_nhds e).eq_of_nhds, h.lap, e.eq_of_nhds]

lemma HarmonicAt.congr (h : HarmonicAt P z)
    {Q : ℂ → Matrix m n 𝕜} (e : P =ᶠ[𝓝 z] Q) : HarmonicAt Q z :=
  (h.choose_spec.congr e).harmonicAt

lemma Connection.const {C : Matrix m n 𝕜} (h : ∀ d, C * A d = 0) :
    Connection (fun _ => C) A z where
  contDiffAt := contDiffAt_const
  deriv d := by simp [h d]
  lap := by simp [Matrix.mul_add, ← Matrix.mul_assoc, h]

lemma HarmonicAt.const {C : Matrix m n 𝕜} :
    HarmonicAt (fun _ => C) z :=
  ⟨fun _ => 0, .const (by simp)⟩

lemma Connection.add {Q : ℂ → Matrix m n 𝕜}
    (h : Connection P A z) (g : Connection Q A z) :
    Connection (fun x => P x + Q x) A z where
  contDiffAt := h.contDiffAt.add g.contDiffAt
  deriv d := by
    calc
      _ = fderiv ℝ P z d + fderiv ℝ Q z d := DFunLike.congr_fun
        (h.differentiableAt.hasFDerivAt.add g.differentiableAt.hasFDerivAt).fderiv d
      _ = _ := by rw [h.deriv, g.deriv, Matrix.add_mul]
  lap := by
    change Δ (P + Q) z = _
    rw [h.contDiffAt.laplacian_add g.contDiffAt, h.lap, g.lap, Matrix.add_mul]

lemma harmonicAt_iff_of_isUnit [DecidableEq n] {P : ℂ → Matrix n n 𝕜} (hz : IsUnit (P z)) :
    HarmonicAt P z ↔ ContDiffAt ℝ 2 P z ∧
      Δ P z = fderiv ℝ P z 1 * (P z)⁻¹ * fderiv ℝ P z 1 +
        fderiv ℝ P z Complex.I * (P z)⁻¹ * fderiv ℝ P z Complex.I := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hz
  constructor
  · rintro ⟨A, h⟩
    refine ⟨h.contDiffAt, ?_⟩
    simp only [h.lap, h.deriv, Matrix.mul_add, Matrix.mul_assoc,
      nonsing_inv_mul_cancel_left _ _ hdet]
  · rintro ⟨hc, hl⟩
    refine ⟨fun d => (P z)⁻¹ * fderiv ℝ P z d, hc, ?_, ?_⟩
    · intro d
      simp only [mul_nonsing_inv_cancel_left _ _ hdet]
    · simp only [hl, Matrix.mul_add, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hdet]

section map

variable {𝕜' : Type*} [RCLike 𝕜']

/-- Intertwine at the single point on zeroth and first metric jets. -/
lemma Connection.map (h : Connection P A z)
    (L : Matrix m n 𝕜 →L[ℝ] Matrix p q 𝕜')
    (B : ℂ → Matrix q q 𝕜')
    (h₀ : ∀ d, L (P z * A d) = L (P z) * B d)
    (h₁ : ∀ d, L ((fderiv ℝ P z d) * A d) = L (fderiv ℝ P z d) * B d) :
    Connection (fun x => L (P x)) B z where
  contDiffAt := L.contDiff.contDiffAt.comp z h.contDiffAt
  deriv d := by
    calc
      _ = L (fderiv ℝ P z d) := DFunLike.congr_fun
        (L.hasFDerivAt.comp z h.differentiableAt.hasFDerivAt).fderiv d
      _ = _ := by rw [h.deriv, h₀]
  lap := by
    calc
      _ = L (Δ P z) := h.contDiffAt.laplacian_CLM_comp_left
      _ = _ := by
        simp only [h.deriv] at h₁
        simp only [h.lap, Matrix.mul_add, map_add, ← Matrix.mul_assoc, h₁, h₀]

lemma Connection.map' (h : Connection P A z)
    (L : Matrix m n 𝕜 →L[ℝ] Matrix p q 𝕜')
    (B : ℂ → Matrix q q 𝕜')
    (hL : ∀ d X, L (X * A d) = L X * B d) :
    Connection (fun x => L (P x)) B z :=
  h.map L B (fun _ => hL ..) (fun _ => hL ..)

end map

lemma Connection.repair (h : Connection P A z) (S : Matrix n n 𝕜)
    (hS : ∀ᶠ x in 𝓝 z, P x * S = 0) :
    Connection P (fun d => A d - S * A d) z := by
  let L : Matrix m n 𝕜 →L[ℝ] Matrix m n 𝕜 :=
    ((mulLinearMap ℝ).flip S).toContinuousLinearMap
  have hz : L ∘ P =ᶠ[𝓝 z] fun _ => 0 := hS
  have hd (d) : fderiv ℝ P z d * S = 0 := by
    calc
      _ = fderiv ℝ (L ∘ P) z d := (DFunLike.congr_fun
        (L.hasFDerivAt.comp z h.differentiableAt.hasFDerivAt).fderiv d).symm
      _ = 0 := by rw [hz.fderiv_eq]; simp
  refine h.map (.id ℝ _) _ ?_ ?_ <;>
    simp [Matrix.mul_sub, ← Matrix.mul_assoc, hS.self_of_nhds, hd]

lemma Connection.add_repair (h : Connection P A z)
    (S : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (hS : ∀ᶠ x in 𝓝 z, P x * S = 0) (hC : C * S = C) :
    Connection (fun x => P x + C) (fun d => A d - S * A d) z :=
  (h.repair S hS).add (.const (by simp [Matrix.mul_sub, ← Matrix.mul_assoc, hC]))

lemma HarmonicAt.add_repair (h : HarmonicAt P z)
    (S : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (hS : ∀ᶠ x in 𝓝 z, P x * S = 0) (hC : C * S = C) :
    HarmonicAt (fun x => P x + C) z :=
  (h.choose_spec.add_repair S C hS hC).harmonicAt

lemma Connection.re {P : ℂ → Matrix m n ℂ} {A : ℂ → Matrix n n ℂ}
    (h : Connection P A z) (hP : ∀ᶠ x in 𝓝 z, ∀ i j, (P x i j).im = 0) :
    Connection (fun x => (P x).map Complex.re) (fun d => (A d).map Complex.re) z := by
  let L : Matrix m n ℂ →L[ℝ] Matrix m n ℝ :=
    Complex.imLm.mapMatrix.toContinuousLinearMap
  have he : L ∘ P =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hP] with x hx using Matrix.ext fun i j => hx i j
  have hd (d i j) : (fderiv ℝ P z d i j).im = 0 := by
    change L (fderiv ℝ P z d) i j = 0
    have eq : L (fderiv ℝ P z d) = fderiv ℝ (L ∘ P) z d :=
      (DFunLike.congr_fun (L.hasFDerivAt.comp z h.differentiableAt.hasFDerivAt).fderiv d).symm
    rw [eq, he.fderiv_eq]
    simp
  refine h.map Complex.reLm.mapMatrix.toContinuousLinearMap _ ?_ ?_
  all_goals
    intro d
    ext i j
    simp [Matrix.mul_apply, Complex.re_sum, hP.self_of_nhds, hd]

lemma HarmonicAt.re {P : ℂ → Matrix m n ℂ}
    (h : HarmonicAt P z) (hP : ∀ᶠ x in 𝓝 z, ∀ i j, (P x i j).im = 0) :
    HarmonicAt (fun x => (P x).map Complex.re) z :=
  (h.choose_spec.re hP).harmonicAt

/-! ## Divergence criterion -/

section

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma fderiv_bilin {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : E →L[ℝ] F →L[ℝ] G) {f : H → E} {g : H → F} {z : H}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (d : H) :
    fderiv ℝ (fun x => L (f x) (g x)) z d =
      L (f z) (fderiv ℝ g z d) + L (fderiv ℝ f z d) (g z) :=
  DFunLike.congr_fun ((L.hasFDerivAt.comp z hf.hasFDerivAt).clm_apply hg.hasFDerivAt).fderiv d

def clm₂ [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E →ₗ[ℝ] F →ₗ[ℝ] G) : E →L[ℝ] F →L[ℝ] G :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp L).toContinuousLinearMap

end

lemma fderiv_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → Matrix m n 𝕜} {Q : E → Matrix n p 𝕜} {z : E}
    (hp : DifferentiableAt ℝ P z) (hq : DifferentiableAt ℝ Q z) (d : E) :
    fderiv ℝ (fun x => P x * Q x) z d =
      P z * fderiv ℝ Q z d + fderiv ℝ P z d * Q z :=
  fderiv_bilin (clm₂ (mulLinearMap ℝ (A := 𝕜) (l := m) (m := n) (n := p))) hp hq d

lemma lap_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : ContDiffAt ℝ 2 f z) :
    Δ f z = fderiv ℝ (fun x => fderiv ℝ f x 1) z 1 +
      fderiv ℝ (fun x => fderiv ℝ f x Complex.I) z Complex.I := by
  have h := (hf.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have eq (d : ℂ) : fderiv ℝ (fun x => fderiv ℝ f x d) z d =
      fderiv ℝ (fderiv ℝ f) z d d :=
    DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ E) d).hasFDerivAt.comp z
      h.hasFDerivAt).fderiv d
  rw [eq, eq, Lap.coord Complex.orthonormalBasisOneI, Fin.sum_univ_two]
  simp

lemma Connection.of_divergence {A : ℂ → ℂ → Matrix n n 𝕜}
    (hp : ContDiffAt ℝ 2 P z) (ha : ∀ d, DifferentiableAt ℝ (A d) z)
    (hd : ∀ᶠ x in 𝓝 z, ∀ d, fderiv ℝ P x d = P x * A d x)
    (hdiv : P z * (fderiv ℝ (A 1) z 1 + fderiv ℝ (A Complex.I) z Complex.I) = 0) :
    Connection P (fun d => A d z) z := by
  refine ⟨hp, hd.self_of_nhds, ?_⟩
  have eq (d : ℂ) : fderiv ℝ (fun x => fderiv ℝ P x d) z d =
      P z * fderiv ℝ (A d) z d + P z * (A d z * A d z) := by
    have he : (fun x => fderiv ℝ P x d) =ᶠ[𝓝 z] (fun x => P x * A d x) :=
      hd.mono fun x hx => hx d
    rw [he.fderiv_eq, fderiv_mul (hp.differentiableAt (by simp)) (ha d),
      hd.self_of_nhds, Matrix.mul_assoc]
  refine (lap_eq hp).trans ((congrArg₂ (· + ·) (eq 1) (eq Complex.I)).trans ?_)
  rw [add_add_add_comm, ← Matrix.mul_add, hdiv, zero_add, ← Matrix.mul_add]

/-! ## Tensor products -/

variable {Q : ℂ → Matrix p q 𝕜} {B : ℂ → Matrix q q 𝕜}

lemma Connection.bilin {r s : Type*} [Fintype r] [Fintype s]
    (hp : Connection P A z) (hq : Connection Q B z)
    (L : Matrix m n 𝕜 →L[ℝ] Matrix p q 𝕜 →L[ℝ] Matrix r s 𝕜)
    (D : ℂ → Matrix s s 𝕜)
    (hL : ∀ d X Y, L X Y * D d = L X (Y * B d) + L (X * A d) Y) :
    Connection (fun x => L (P x) (Q x)) D z where
  contDiffAt := L.isBoundedBilinearMap.contDiff.contDiffAt.comp z
    (hp.contDiffAt.prodMk hq.contDiffAt)
  deriv d := by
    calc
      _ = L (P z) (fderiv ℝ Q z d) + L (fderiv ℝ P z d) (Q z) :=
        fderiv_bilin L hp.differentiableAt hq.differentiableAt d
      _ = _ := by rw [hp.deriv, hq.deriv, hL]
  lap := by
    have he : Δ (fun x => L (P x) (Q x)) z =
        L (P z) (Δ Q z) + L (Δ P z) (Q z) +
          (2 : ℝ) • ∑ i, L (fderiv ℝ P z (Complex.orthonormalBasisOneI i))
            (fderiv ℝ Q z (Complex.orthonormalBasisOneI i)) :=
      Lap.bilin Complex.orthonormalBasisOneI L hp.contDiffAt hq.contDiffAt
    rw [he]
    simp [hp.lap, hq.lap, hp.deriv, hq.deriv, Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_assoc, hL, two_smul, Fin.sum_univ_two]
    abel

lemma Connection.kronecker [DecidableEq n] [DecidableEq q]
    (hp : Connection P A z) (hq : Connection Q B z) :
    Connection (fun x => P x ⊗ₖ Q x)
      (fun d => (A d ⊗ₖ 1) + (1 ⊗ₖ B d)) z := by
  refine hp.bilin hq (clm₂ (E := Matrix m n 𝕜) (F := Matrix p q 𝕜)
    (G := Matrix (m × p) (n × q) 𝕜) kroneckerBilinear) _ ?_
  intro d X Y
  change (X ⊗ₖ Y) * ((A d ⊗ₖ 1) + (1 ⊗ₖ B d)) =
    X ⊗ₖ (Y * B d) + (X * A d) ⊗ₖ Y
  rw [Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.mul_one, add_comm]

lemma HarmonicAt.kronecker (hp : HarmonicAt P z) (hq : HarmonicAt Q z) :
    HarmonicAt (fun x => P x ⊗ₖ Q x) z := by
  classical
  exact (hp.choose_spec.kronecker hq.choose_spec).harmonicAt

/-! ## Log energy is subharmonic -/

open scoped ComplexOrder

def energy (x : n → 𝕜) : Matrix n n 𝕜 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun M := RCLike.re (star x ⬝ᵥ (M *ᵥ x))
    map_add' M N := by simp [add_mulVec, dotProduct_add]
    map_smul' t M := by simp [smul_mulVec, dotProduct_smul]; exact RCLike.reCLM.map_smul t _
  }

theorem energy_apply (x : n → 𝕜) (M : Matrix n n 𝕜) :
    energy x M = RCLike.re (star x ⬝ᵥ (M *ᵥ x)) := rfl

theorem energy_nonneg (x : n → 𝕜) {M : Matrix n n 𝕜} (hm : M.PosSemidef) :
    0 ≤ energy x M := hm.re_dotProduct_nonneg x

theorem energy_eq_zero (x : n → 𝕜) {M : Matrix n n 𝕜} (hm : M.PosSemidef) :
    energy x M = 0 ↔ M *ᵥ x = 0 := by
  rw [← hm.dotProduct_mulVec_zero_iff, energy_apply]
  have := (RCLike.nonneg_iff.mp (hm.dotProduct_mulVec_nonneg x)).2
  rw [RCLike.ext_iff (z := star x ⬝ᵥ (M *ᵥ x))]
  simp [this]

private lemma cauchy_re {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (x y : E) :
    RCLike.re ⟪x, y⟫_𝕜 ^ 2 ≤ RCLike.re ⟪x, x⟫_𝕜 * RCLike.re ⟪y, y⟫_𝕜 := by
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq, ← mul_pow, ← sq_abs (RCLike.re _)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((RCLike.abs_re_le_norm _).trans
    (norm_inner_le_norm (𝕜 := 𝕜) x y)) 2

lemma energy_cauchy (x y : n → 𝕜) {M : Matrix n n 𝕜} (hm : M.PosSemidef) :
    RCLike.re (star x ⬝ᵥ (M *ᵥ y)) ^ 2 ≤ energy x M * energy y M := by
  simp only [energy_apply, dotProduct_comm (star x), dotProduct_comm (star y)]
  exact @cauchy_re 𝕜 _ (n → 𝕜) (M.toSeminormedAddCommGroup hm)
    (M.toInnerProductSpace hm) x y

lemma energy_square (x : n → 𝕜) {M A : Matrix n n 𝕜} (hM : M.IsHermitian)
    (h : (M * A).IsHermitian) :
    energy (A *ᵥ x) M = energy x (M * (A * A)) := by
  have eq : Aᴴ * M = M * A := by simpa [hM.eq] using h.eq
  rw [energy_apply, energy_apply, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, eq,
      mulVec_mulVec, Matrix.mul_assoc]

variable {M : ℂ → Matrix n n 𝕜}

lemma Connection.hermitian (h : Connection M A z)
    (hM : ∀ᶠ w in 𝓝 z, (M w).IsHermitian) (d : ℂ) :
    (M z * A d).IsHermitian := by
  let L : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 :=
    (starL' ℝ).toContinuousLinearMap
  have eq : L ∘ M =ᶠ[𝓝 z] M := hM
  rw [← h.deriv]
  change L (fderiv ℝ M z d) = _
  calc
    _ = fderiv ℝ (L ∘ M) z d := (DFunLike.congr_fun
      (L.hasFDerivAt.comp z h.differentiableAt.hasFDerivAt).fderiv d).symm
    _ = _ := by rw [eq.fderiv_eq]

lemma Connection.lap_energy (h : Connection M A z)
    (hM : ∀ᶠ w in 𝓝 z, (M w).IsHermitian) (x : n → 𝕜) :
    Δ (fun w => energy x (M w)) z =
      energy (A 1 *ᵥ x) (M z) + energy (A Complex.I *ᵥ x) (M z) := by
  calc
    _ = energy x (Δ M z) := h.contDiffAt.laplacian_CLM_comp_left
    _ = _ := by
      rw [h.lap, Matrix.mul_add, map_add,
        energy_square _ hM.self_of_nhds (h.hermitian hM 1),
        energy_square _ hM.self_of_nhds (h.hermitian hM Complex.I)]

lemma lap_log {g : ℂ → ℝ} (hg : ContDiffAt ℝ 2 g z) (hz : g z ≠ 0) :
    Δ (fun w => Real.log (g w)) z =
      (Δ g z * g z - (fderiv ℝ g z 1 ^ 2 + fderiv ℝ g z Complex.I ^ 2)) / (g z)^2 := by
  have h (L : ℂ →L[ℝ] ℝ) : L 1 ^ 2 + L Complex.I ^ 2 = ‖L‖ ^ 2 := by
    simpa [Fin.sum_univ_two] using
      Complex.orthonormalBasisOneI.sum_sq_inner_left ((toDual ℝ ℂ).symm L)
  rw [h]
  change Δ (Real.log ∘ g) z = _
  rw [Lap.scalar_comp (Real.contDiffAt_log.mpr hz) hg, funext Real.deriv_log, deriv_inv,
    smul_eq_mul, smul_eq_mul]
  field_simp
  ring

lemma Connection.lap_log_energy (h : Connection M A z)
    (hM : ∀ᶠ w in 𝓝 z, (M w).PosSemidef) (x : n → 𝕜) :
    let f (w : ℂ) := Real.log (1 + energy x (M w))
    ContDiffAt ℝ 2 f z ∧ 0 ≤ Δ f z ∧
      (Δ f z = 0 → M z *ᵥ (A 1 *ᵥ x) = 0 ∧ M z *ᵥ (A Complex.I *ᵥ x) = 0) := by
  let g (w : ℂ) := energy x (M w)
  have hg : ContDiffAt ℝ 2 g z :=
    (energy x).contDiff.contDiffAt.comp z h.contDiffAt
  let u (w : ℂ) := 1 + g w
  have hu : ContDiffAt ℝ 2 u z := contDiffAt_const.add hg
  have hm := hM.self_of_nhds
  have hz : u z ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (energy_nonneg x hm)).ne'
  intro f
  refine ⟨hu.log hz, ?_⟩
  have hd (d : ℂ) : fderiv ℝ u z d ^ 2 ≤ g z * energy (A d *ᵥ x) (M z) := by
    have : fderiv ℝ u z d = energy x (fderiv ℝ M z d) :=
      DFunLike.congr_fun (((energy x).hasFDerivAt.comp z
        h.differentiableAt.hasFDerivAt).const_add (1 : ℝ)).fderiv d
    rw [this, h.deriv, energy_apply, ← mulVec_mulVec]
    exact energy_cauchy x (A d *ᵥ x) hm
  have lap : Δ u z = energy (A 1 *ᵥ x) (M z) + energy (A Complex.I *ᵥ x) (M z) := by
    change Δ ((fun _ : ℂ => (1 : ℝ)) + g) z = _
    rw [contDiffAt_const.laplacian_add hg, laplacian_const, Pi.zero_apply, zero_add]
    exact h.lap_energy (hM.mono fun _ h => h.isHermitian) x
  have hl : Δ u z ≤ Δ f z * u z ^ 2 := by
    change Δ u z ≤ Δ (fun w => Real.log (u w)) z * _
    rw [lap_log hu hz, div_mul_cancel₀ _ (pow_ne_zero _ hz), lap]
    simp only [u]
    linarith only [hd 1, hd Complex.I]
  have nn1 := energy_nonneg (A 1 *ᵥ x) hm
  have nni := energy_nonneg (A Complex.I *ᵥ x) hm
  rw [lap] at hl
  constructor
  · exact nonneg_of_mul_nonneg_left ((add_nonneg nn1 nni).trans hl) (sq_pos_of_ne_zero hz)
  · intro hzero
    rw [hzero, zero_mul] at hl
    rw [← energy_eq_zero _ hm, ← energy_eq_zero _ hm]
    exact (add_eq_zero_iff_of_nonneg nn1 nni).mp (hl.antisymm (add_nonneg nn1 nni))

end OAI.NumberTheory.Transcendence.HarmonicMetric

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.TensorAnalysis
section

/-!
# Analysis of concrete tensor powers

Continuity, norm bounds, derivative at the identity, and compatibility
with exponential. Matrix norms here are entrywise sup norms.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix NormedSpace
open scoped Matrix.Norms.Elementwise

variable {ι κ d β K : Type*}

theorem norm_mulVec_le_card [SeminormedRing K] [Fintype ι] [Fintype κ]
    (A : Matrix ι κ K) (x : κ → K) :
    ‖A *ᵥ x‖ ≤ (Fintype.card κ : ℝ) * ‖A‖ * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [mul_assoc]
  calc
    _ ≤ ∑ _j : κ, ‖A‖ * ‖x‖ :=
      norm_sum_le_of_le _ (fun j _ => (norm_mul_le ..).trans (mul_le_mul
        A.norm_entry_le_entrywise_sup_norm (norm_le_pi_norm x j)
        (norm_nonneg _) (norm_nonneg _)))
    _ = _ := by simp

namespace TPower

open MatrixApprox

section
variable [NormedField K] [Fintype d] [DecidableEq d]

theorem norm_piKVec_le {μ : d → Type*} [∀ k, Fintype (μ k)] (v : ∀ k, μ k → K) :
    ‖piKVec v‖ ≤ ∏ k, ‖v k‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [piKVec_apply, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_le_pi_norm _ _)

variable [Fintype ι]

theorem norm_tmat_le [Fintype κ] (A : Matrix ι κ K) :
    ‖tmat d A‖ ≤ ‖A‖ ^ Fintype.card d := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [tmat_apply, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun _ _ => A.norm_entry_le_entrywise_sup_norm)

theorem norm_wedge_le (v : d → ι → K) :
    ‖wedge v‖ ≤ ((Fintype.card d).factorial : ℝ) * ∏ k, ‖v k‖ := by
  rw [wedge_eq_sum, ← Fintype.card_perm, ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const]
  apply norm_sum_le_of_le
  intro σ _
  have e : ‖((σ.sign : ℤ) : K)‖ = 1 := by
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  rw [norm_smul, e, one_mul, ← Equiv.prod_comp σ (fun k => ‖v k‖)]
  exact norm_piKVec_le _

variable [Fintype β] [DecidableEq β]

theorem norm_flatten (x : (β → d → ι) → K) : ‖flatten x‖ = ‖x‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun i => norm_le_pi_norm x (Function.curry i)))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun i => norm_le_pi_norm (flatten x) (Function.uncurry i)))

theorem norm_twedge_le (v : β → (d → ι) → K) :
    ‖twedge v‖ ≤ ((Fintype.card β).factorial : ℝ) * ∏ k, ‖v k‖ := by
  rw [twedge, norm_flatten]
  exact norm_wedge_le _

end

section
variable [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [Fintype d]

theorem continuous_piKVec {μ : d → Type*} :
    Continuous (piKVec (μ := μ) (R := K)) := by
  unfold piKVec; fun_prop

theorem continuous_tmat : Continuous (tmat d (R := K) (ι := ι) (κ := κ)) := by
  apply continuous_matrix
  intro i j
  simp only [tmat_apply]
  fun_prop

variable [DecidableEq d]

theorem continuous_tLie [DecidableEq ι] :
    Continuous (fun A : Matrix ι ι K => tLie d A) := by
  apply continuous_matrix
  intro i j
  simp only [tLie_apply, Matrix.sum_apply, slot_apply']
  fun_prop

theorem continuous_wedge : Continuous (wedge (R := K) (β := d) (ι := ι)) := by
  unfold wedge; fun_prop

omit [Fintype d] [DecidableEq d] in

theorem continuous_twedge [Fintype β] [DecidableEq β] :
    Continuous (twedge (R := K) (β := β) (d := d) (ι := ι)) := by
  apply continuous_pi
  intro i
  simp only [twedge_apply]
  exact (continuous_apply _).comp continuous_wedge

end

theorem continuous_detector [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    [Fintype β] [DecidableEq β] {X : Type*} [TopologicalSpace X]
    {v : X → β → (d → ι) → K} {w : X → (d → ι) → K}
    (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun x => detector (v x) (w x)) := by
  simp only [detector_apply]
  refine continuous_twedge.comp' (continuous_pi ?_)
  rintro (_|k)
  · exact hw
  · exact (continuous_apply k).comp hv

section
variable [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι] [RCLike K]

theorem hasFDerivAt_tmat_one :
    HasFDerivAt (tmat d) ((tLie d).toContinuousLinearMap) (1 : Matrix ι ι K) := by
  let m : ContinuousMultilinearMap K (fun _ : d => Matrix ι ι K)
      (Matrix (d → ι) (d → ι) K) := {
    toMultilinearMap := piKroneckerMulti
    cont := by
      apply continuous_matrix
      intro i j
      change Continuous (fun A : d → Matrix ι ι K => ∏ k, A k (i k) (j k))
      fun_prop
  }
  let L : Matrix ι ι K →L[K] (d → Matrix ι ι K) :=
    ContinuousLinearMap.pi fun _ => .id _ _
  have e : (m.linearDeriv (L 1)).comp L = (tLie d).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro A
    change m.linearDeriv _ (L A) = tLie d A
    rw [ContinuousMultilinearMap.linearDeriv_apply, tLie_apply]
    rfl
  rw [← e]
  exact (m.hasFDerivAt (L 1)).comp 1 L.hasFDerivAt

theorem tmat_exp (A : Matrix ι ι K) :
    tmat d (exp A) = exp (tLie d A) :=
  MExp.map_exp_of_mul tmat_one tmat_mul hasFDerivAt_tmat_one A

theorem tmat_exp_mulVec_eq_iff (𝕜 : Type*) [RCLike 𝕜] [NormedAlgebra 𝕜 K]
    (A : Matrix ι ι K) (x : (d → ι) → K) :
    (∀ t : 𝕜, tmat d (exp (t • A)) *ᵥ x = x) ↔ tLie d A *ᵥ x = 0 := by
  have h (t : 𝕜) : tLie d (t • A) = t • tLie d A := map_smul ((tLie d).restrictScalars 𝕜) t A
  simp only [tmat_exp, h]
  exact MExp.exp_mulVec_eq_iff 𝕜 _ _

theorem hasDerivAt_tmat_of_one {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 K]
    {f : 𝕜 → Matrix ι ι K} {t : 𝕜} {A : Matrix ι ι K}
    (h : HasDerivAt f A t) (h1 : f t = 1) :
    HasDerivAt (fun s => tmat d (f s)) (tLie d A) t :=
  ((hasFDerivAt_tmat_one (d := d) (ι := ι) (K := K)).restrictScalars 𝕜).comp_hasDerivAt_of_eq
    t h h1.symm

end

end TPower

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.TensorPoly
section

/-!
# Tensor powers of harmonic metrics

Includes polynomiality, positivity, derivative API and a general
functoriality principle for harmonic connections.

Also gives a subharmonic mean inequality with equality case, both
general and specialized to the log-energy of a harmonic metric.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix TPower Filter
open scoped Matrix.Norms.Elementwise

variable {m n p q d : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [Fintype d] [DecidableEq d]

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {R : Type*} [NormedCommRing R] [NormedAlgebra 𝕜 R]

lemma IsPoly.piKVec {a : d → Type*} [∀ k, Fintype (a k)] :
    IsPoly 𝕜 (fun v : ∀ k, a k → R => piKVec v) :=
  IsPoly.pi_iff.mpr fun i => IsPoly.prod fun k _ => (IsPoly.eval k).apply (i k)

lemma IsPoly.tmat : IsPoly 𝕜 (fun A : Matrix m n R => tmat d A) :=
  IsPoly.matrix_iff.mpr fun i j => IsPoly.prod fun k _ => IsPoly.id.entry (i k) (j k)

variable [DecidableEq m]

lemma IsPoly.slot_fun (k : d) : IsPoly 𝕜 (fun A : Matrix m m R => slot k A) := by
  refine IsPoly.matrix_iff.mpr fun i j => ?_
  simp only [slot_apply']
  exact (IsPoly.id.entry _ _).mul IsPoly.const

lemma IsPoly.tLie_fun : IsPoly 𝕜 (fun A : Matrix m m R => tLie d A) := by
  simp only [tLie_apply]
  exact IsPoly.sum fun k _ => IsPoly.slot_fun k

end

namespace TPower

omit [Fintype m] [Fintype n] [DecidableEq d] in
lemma tmat_conjTranspose {R : Type*} [CommSemiring R] [StarRing R]
    (A : Matrix m n R) : tmat d Aᴴ = (tmat d A)ᴴ := by
  change tmat d ((A.map (starRingEnd R))ᵀ) = _
  rw [tmat_transpose, tmat_map]; rfl

omit [Fintype m] in
lemma tLie_conjTranspose {R : Type*} [CommSemiring R] [StarRing R] [DecidableEq m]
    (A : Matrix m m R) : tLie d Aᴴ = (tLie d A)ᴴ := by
  change tLie d ((A.map (starRingEnd R))ᵀ) = _
  rw [tLie_transpose, tLie_map]; rfl

section
open scoped ComplexOrder MatrixOrder
variable {R : Type*} [RCLike R]

omit [DecidableEq d] in
lemma tmat_posSemidef {A : Matrix m m R} (h : A.PosSemidef) :
    (tmat d A).PosSemidef := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  change (tmat d (Bᴴ * B)).PosSemidef
  rw [tmat_mul, tmat_conjTranspose]
  exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq d] in
lemma tmat_posDef {A : Matrix m m R} (h : A.PosDef) :
    (tmat d A).PosDef := by
  classical
  exact (tmat_posSemidef h.posSemidef).posDef_iff_isUnit.mpr (isUnit_tmat h.isUnit)

end

open MatrixApprox
variable {a b : d → Type*}

section
omit [Fintype m] [Fintype n] [DecidableEq d]
variable {R : Type*} [CommMonoid R] [TopologicalSpace R] [ContinuousMul R]

lemma continuous_piKronecker :
    Continuous (fun v : ∀ k, Matrix (a k) (b k) R => piKronecker v) := by
  refine continuous_matrix fun i j => ?_
  simp only [piKronecker_apply]
  fun_prop

end

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
variable {R : Type*} [NormedCommRing R] [NormedAlgebra 𝕜 R]
variable [∀ k, Fintype (a k)] [∀ k, Fintype (b k)]

lemma fderiv_piKVec (v w : ∀ k, a k → R) :
    fderiv 𝕜 piKVec v w = ∑ k, piKVec (Function.update v k (w k)) := by
  let L : ContinuousMultilinearMap 𝕜 (fun k => a k → R) _ :=
    ⟨piKVecMulti.restrictScalars 𝕜, continuous_piKVec⟩
  exact (DFunLike.congr_fun (L.hasFDerivAt v).fderiv w).trans (L.linearDeriv_apply v w)

lemma fderiv_piKronecker (v w : ∀ k, Matrix (a k) (b k) R) :
    fderiv 𝕜 piKronecker v w = ∑ k, piKronecker (Function.update v k (w k)) := by
  let L : ContinuousMultilinearMap 𝕜 (fun k => Matrix (a k) (b k) R) _ :=
    ⟨piKroneckerMulti.restrictScalars 𝕜, continuous_piKronecker⟩
  exact (DFunLike.congr_fun (L.hasFDerivAt v).fderiv w).trans (L.linearDeriv_apply v w)

lemma isPoly_piKronecker : IsPoly 𝕜 (fun v : ∀ k, Matrix (a k) (b k) R => piKronecker v) :=
  IsPoly.matrix_iff.mpr fun i j => IsPoly.prod fun k _ => (IsPoly.eval k).entry (i k) (j k)

lemma fderiv_tmat (A X : Matrix m n R) :
    fderiv 𝕜 (tmat d) A X =
      ∑ k : d, piKronecker (Function.update (fun _ => A) k X) := by
  let L := ContinuousLinearMap.pi (fun _ : d => ContinuousLinearMap.id 𝕜 (Matrix m n R))
  exact (DFunLike.congr_fun
    (((isPoly_piKronecker 𝕜).differentiable (L A)).hasFDerivAt.comp A L.hasFDerivAt).fderiv
      X).trans (fderiv_piKronecker 𝕜 (L A) (L X))

lemma fderiv_tmat_one [DecidableEq n] (X : Matrix n n R) :
    fderiv 𝕜 (tmat d) 1 X = tLie d X := by
  rw [fderiv_tmat, tLie_apply]
  rfl

lemma fderiv_tmat_mul_right (A : Matrix m n R) (B X : Matrix n p R) :
    fderiv 𝕜 (tmat d) (A * B) (A * X) = tmat d A * fderiv 𝕜 (tmat d) B X := by
  rw [fderiv_tmat, fderiv_tmat, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tmat, ← piKronecker_mul]
  congr 1
  funext i
  rcases eq_or_ne i k with rfl|hne <;> simp [*]

lemma fderiv_tmat_mul_left (A X : Matrix m n R) (B : Matrix n p R) :
    fderiv 𝕜 (tmat d) (A * B) (X * B) = fderiv 𝕜 (tmat d) A X * tmat d B := by
  rw [fderiv_tmat, fderiv_tmat, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tmat, ← piKronecker_mul]
  congr 1
  funext i
  rcases eq_or_ne i k with rfl|hne <;> simp [*]

lemma fderiv_tmat_right [DecidableEq n] (A : Matrix m n R) (X : Matrix n n R) :
    fderiv 𝕜 (tmat d) A (A * X) = tmat d A * tLie d X := by
  simpa only [Matrix.mul_one, fderiv_tmat_one] using
    fderiv_tmat_mul_right (d := d) 𝕜 A 1 X

lemma fderiv_tmat_left [DecidableEq m] (A : Matrix m n R) (X : Matrix m m R) :
    fderiv 𝕜 (tmat d) A (X * A) = tLie d X * tmat d A := by
  simpa only [Matrix.one_mul, fderiv_tmat_one] using
    fderiv_tmat_mul_left (d := d) 𝕜 1 X A

lemma fderiv_piKVec_tLie [DecidableEq m] (v : d → m → R) (X : Matrix m m R) :
    fderiv 𝕜 piKVec v (fun k => X *ᵥ v k) = tLie d X *ᵥ piKVec v := by
  rw [fderiv_piKVec, tLie_mulVec_piKVec]

variable {𝕜} {f : 𝕜 → Matrix m n R} {z : 𝕜}

lemma hasDerivAt_tmat_right [DecidableEq n] {X : Matrix n n R}
    (hf : HasDerivAt f (f z * X) z) :
    HasDerivAt (fun x => tmat d (f x)) (tmat d (f z) * tLie d X) z := by
  rw [← fderiv_tmat_right 𝕜]
  exact (IsPoly.tmat.differentiable _).hasFDerivAt.comp_hasDerivAt z hf

lemma hasDerivAt_tmat_left [DecidableEq m] {X : Matrix m m R}
    (hf : HasDerivAt f (X * f z) z) :
    HasDerivAt (fun x => tmat d (f x)) (tLie d X * tmat d (f z)) z := by
  rw [← fderiv_tmat_left 𝕜]
  exact (IsPoly.tmat.differentiable _).hasFDerivAt.comp_hasDerivAt z hf

lemma differentiable_tmat :
    Differentiable 𝕜 (fun A : Matrix m n R => tmat d A) :=
  IsPoly.tmat.differentiable

lemma analyticAt_tmat {A : Matrix m n R} :
    AnalyticAt 𝕜 (tmat d) A :=
  IsPoly.tmat.analyticAt A

lemma differentiable_piKVec :
    Differentiable 𝕜 (fun v : ∀ k, a k → R => piKVec v) :=
  (IsPoly.piKVec (a := a)).differentiable

lemma analyticAt_piKVec {v : ∀ k, a k → R} :
    AnalyticAt 𝕜 piKVec v :=
  (IsPoly.piKVec (a := a)).analyticAt v

end TPower

/-! ## Harmonic connections: functoriality -/

namespace HarmonicMetric
open Laplacian Topology

private lemma vectorField {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (A : E →L[ℝ] E) (B : F →L[ℝ] F)
    (h : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (A y) = B (f y)) :
    fderiv ℝ f x (A (A x)) + fderiv ℝ (fderiv ℝ f) x (A x) (A x) =
      B (B (f x)) := by
  have hd := ((hf.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have hg := (hd.clm_apply A.hasFDerivAt).congr_of_eventuallyEq
    (show B ∘ f =ᶠ[𝓝 x] _ from h.mono fun _ h => h.symm)
  rw [← h.self_of_nhds]
  exact DFunLike.congr_fun (hg.unique (B.hasFDerivAt.comp x
    (hf.differentiableAt (by simp)).hasFDerivAt)) (A x)

variable {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜']
variable {P : ℂ → Matrix m n 𝕜} {A : ℂ → Matrix n n 𝕜} {z : ℂ}

private def right (T : Matrix n n 𝕜) : Matrix m n 𝕜 →L[ℝ] Matrix m n 𝕜 :=
  LinearMap.toContinuousLinearMap {
    toFun X := X * T
    map_add' _ _ := Matrix.add_mul _ _ _
    map_smul' _ _ := Matrix.smul_mul _ _ _
  }

lemma Connection.chain (h : Connection P A z)
    {f : Matrix m n 𝕜 → Matrix p q 𝕜'}
    (hf : ContDiffAt ℝ 2 f (P z))
    (B : ℂ → Matrix q q 𝕜')
    (he : ∀ t, ∀ᶠ X in 𝓝 (P z), fderiv ℝ f X (X * A t) = f X * B t) :
    Connection (f ∘ P) B z where
  contDiffAt := hf.comp _ h.contDiffAt
  deriv t := by
    calc
      _ = fderiv ℝ f (P z) (fderiv ℝ P z t) := DFunLike.congr_fun
        (fderiv_comp _ (hf.differentiableAt (by simp)) h.differentiableAt) t
      _ = _ := by rw [h.deriv]; exact (he t).self_of_nhds
  lap := by
    rw [Lap.comp Complex.orthonormalBasisOneI hf h.contDiffAt, h.lap,
      Matrix.mul_add, map_add, Fin.sum_univ_two, add_add_add_comm, Matrix.mul_add]
    simp [← Matrix.mul_assoc]
    erw [h.deriv, h.deriv]
    exact congrArg₂ (· + ·)
      (vectorField hf (right (A 1)) (right (B 1)) (he _))
      (vectorField hf (right (A Complex.I)) (right (B Complex.I)) (he _))

lemma Connection.tmat [DecidableEq n] (h : Connection P A z) :
    Connection (fun w => tmat d (P w)) (fun t => tLie d (A t)) z :=
  h.chain analyticAt_tmat.contDiffAt _
    (fun _ => Eventually.of_forall (fun _ => fderiv_tmat_right ℝ _ _))

lemma HarmonicAt.tmat (h : HarmonicAt P z) :
    HarmonicAt (fun w => tmat d (P w)) z := by
  classical
  exact h.choose_spec.tmat.harmonicAt

end HarmonicMetric

/-! ## Subharmonic mean inequality -/

namespace Lap

open Metric Set Topology MeasureTheory Laplacian Real

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {s : Set ℂ} {a b : ℝ}

private def paramD (f : ℂ × ℝ → F) : ℂ × ℝ → ℂ →L[ℝ] F :=
  fun p => fderiv ℝ (fun z => f (z, p.2)) p.1

variable {f : ℂ × ℝ → F}
section
omit [CompleteSpace F]

private lemma paramD_cont {k : WithTop ℕ∞}
    (h : ∀ z ∈ s, ∀ t, ContDiffAt ℝ (k+1) f (z,t)) :
    ∀ z ∈ s, ∀ t, ContDiffAt ℝ k (paramD f) (z,t) := by
  intro z hz t
  exact ContDiffAt.fderiv (f := fun p : ℂ × ℝ => fun w => f (w,p.2))
    ((h z hz t).comp ((z,t),z) (f := fun x : (ℂ × ℝ) × ℂ => (x.2,x.1.2)) (by fun_prop))
    contDiffAt_fst le_rfl

omit [NormedSpace ℝ F] in
private lemma param_cont {z : ℂ}
    (h : ∀ t, ContinuousAt f (z,t)) : Continuous (fun t => f (z,t)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (h t).comp (f := fun x => (z,x)) (by fun_prop)

private lemma param_integral_cont
    (h : ContinuousOn f (s ×ˢ univ)) :
    ContinuousOn (fun z => ∫ t in a..b, f (z,t)) s := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact h.comp_continuous (f := fun x : s × ℝ => (x.1.val,x.2)) (by fun_prop) (fun x => ⟨x.1.property, trivial⟩)

private lemma param_deriv (hs : IsOpen s)
    (h : ∀ z ∈ s, ∀ t, ContDiffAt ℝ 1 f (z,t)) {z : ℂ} (hz : z ∈ s) :
    HasFDerivAt (fun w => ∫ t in a..b, f (w,t)) (∫ t in a..b, paramD f (z,t)) z := by
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hz)
  have hd w hw t := (paramD_cont (k := 0) h w hw t).continuousAt
  obtain ⟨B,hB⟩ := ((isCompact_closedBall z r).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn
    (f := paramD f) (fun x hx => (hd x.1 (hsub hx.1) x.2).continuousWithinAt)
  have hc w hw := param_cont fun t => (h w hw t).continuousAt
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun _ => B) (F' := fun w t => paramD f (w,t))
    (closedBall_mem_nhds z hr)
    ((hs.eventually_mem hz).mono fun w hw => (hc w hw).aestronglyMeasurable)
    ((hc z hz).intervalIntegrable _ _) (param_cont (hd z hz)).aestronglyMeasurable
    (.of_forall fun t ht w hw => hB _ ⟨hw,uIoc_subset_uIcc ht⟩) intervalIntegrable_const
    (.of_forall fun t _ w hw => (((h w (hsub hw) t).comp w
      (f := fun x => (x,t)) (by fun_prop)).differentiableAt (by simp)).hasFDerivAt)

private lemma param_c2 (hs : IsOpen s)
    (h : ∀ z ∈ s, ∀ t, ContDiffAt ℝ 2 f (z,t)) :
    ContDiffOn ℝ 2 (fun w => ∫ t in a..b, f (w,t)) s := by
  have h₁ w hw t := (h w hw t).of_le (show 1 ≤ _ by simp)
  have hd := paramD_cont (k := 1) h
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hs).mpr
    ⟨fun w hw => (param_deriv hs h₁ hw).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine ContDiffOn.congr ?_ (fun w hw => (param_deriv hs h₁ hw).fderiv)
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hs).mpr
    ⟨fun w hw => (param_deriv hs hd hw).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine ContDiffOn.congr ?_ (fun w hw => (param_deriv hs hd hw).fderiv)
  rw [contDiffOn_zero]
  exact param_integral_cont (fun _ hw => (paramD_cont (k := 0) hd _ hw.1 _).continuousAt.continuousWithinAt)

end

open ContinuousLinearMap in
lemma param_lap (hs : IsOpen s)
    (h : ∀ z ∈ s, ∀ t, ContDiffAt ℝ 2 f (z,t)) {z : ℂ} (hz : z ∈ s) :
    ContDiffAt ℝ 2 (fun w => ∫ t in a..b, f (w,t)) z ∧
    Continuous (fun t => Δ (fun w => f (w,t)) z) ∧
    Δ (fun w => ∫ t in a..b, f (w,t)) z = ∫ t in a..b, Δ (fun w => f (w,t)) z := by
  refine ⟨(param_c2 hs h).contDiffAt (hs.mem_nhds hz), ?_⟩
  let D := paramD (paramD f)
  have hd := paramD_cont (k := 1) h
  have hD : Continuous (fun t => D (z,t)) :=
    param_cont fun t => (paramD_cont (k := 0) hd z hz t).continuousAt
  let e := Complex.orthonormalBasisOneI
  let L (i : Fin 2) := (apply ℝ F (e i)).comp (apply ℝ (ℂ →L[ℝ] F) (e i))
  have aux (g : ℂ → F) : Δ g z = (L 0 + L 1) (fderiv ℝ (fderiv ℝ g) z) := by
    rw [coord e, Fin.sum_univ_two]; rfl
  have eq (t) : Δ (fun w => f (w,t)) z = (L 0 + L 1) (D (z,t)) := aux _
  simp only [eq]
  refine ⟨(L 0 + L 1).continuous.comp hD, ?_⟩
  have he : fderiv ℝ (fun w => ∫ t in a..b, f (w,t)) =ᶠ[𝓝 z]
      fun w => ∫ t in a..b, paramD f (w,t) :=
    (hs.eventually_mem hz).mono fun _ hw =>
      (param_deriv hs (fun w hw t => (h w hw t).of_le (by simp)) hw).fderiv
  rw [aux, he.fderiv_eq, (param_deriv hs hd hz).fderiv]
  exact ((L 0 + L 1).intervalIntegral_comp_comm (hD.intervalIntegrable (μ := volume) a b)).symm

end

private def turn (t : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := z * Complex.exp (t * Complex.I)
  invFun z := z * (Complex.exp (t * Complex.I))⁻¹
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := smul_mul_assoc _ _ _
  left_inv z := by simp
  right_inv z := by simp
  norm_map' z := by simp

variable {f : ℂ → ℝ} {c : ℂ} {r : ℝ}

lemma lap_isometry (T : ℂ ≃ₗᵢ[ℝ] ℂ) (z : ℂ) (h : ContDiffAt ℝ 2 f (c + T z)) :
    Δ (fun w => f (c + T w)) z = Δ f (c + T z) := by
  let g w := c + T w
  let b := Complex.orthonormalBasisOneI
  change Δ (f ∘ g) z = _
  have dg : fderiv ℝ g = fun _ => T.toContinuousLinearEquiv.toContinuousLinearMap :=
    funext fun w => (T.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.const_add c).fderiv
  rw [comp b (g := g) h (by fun_prop), coord b (f := g), dg, coord (b.map T)]
  simp [g]

private def radial (f : ℂ → ℝ) (c z : ℂ) : ℝ :=
  ∫ t in 0..2 * π, f (c + turn t z)

private lemma radial_zero : radial f c 0 = 2 * π * f c := by simp [radial]

private lemma radial_eq (z : ℂ) :
    radial f c z = 2 * π * circleAverage f c ‖z‖ := by
  have he (t : ℝ) : circleMap c ‖z‖ (t + z.arg) = c + turn t z := by
    rw [add_comm t, circleMap, Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc,
      Complex.norm_mul_exp_arg_mul_I]
    rfl
  simp_rw [circleAverage_eq_integral_add z.arg, he]
  rw [smul_eq_mul, mul_inv_cancel_left₀ (by positivity : (2*π) ≠ 0)]
  rfl

private lemma turn_contDiff : ContDiff ℝ 2 (fun p : ℂ × ℝ => c + turn p.2 p.1) := by
  change ContDiff ℝ 2 (fun p : ℂ × ℝ => c + p.1 * Complex.exp (Complex.ofRealCLM p.2 * Complex.I))
  fun_prop

private lemma radial_cont (h : ContinuousOn f (closedBall c r)) :
    ContinuousOn (radial f c) (closedBall 0 r) := by
  apply param_integral_cont (f := fun p => f (c + turn p.2 p.1))
  exact h.comp turn_contDiff.continuous.continuousOn
    (fun x hx => by simpa [mem_closedBall,dist_eq_norm] using hx.1)

private lemma radial_integral {g : ℝ → ℝ} (hc : Continuous g) (hn : ∀ t, 0 ≤ g t) :
    0 ≤ (∫ t in (0:ℝ)..2*π, g t) ∧ ((∫ t in (0:ℝ)..2*π, g t) = 0 → g 0 = 0) := by
  refine ⟨intervalIntegral.integral_nonneg (by positivity) (fun t _ => hn t), ?_⟩
  intro h0
  by_contra h
  exact (intervalIntegral.integral_pos (by positivity : 0 < 2*π) hc.continuousOn (fun t _ =>
    hn t) ⟨0, ⟨le_rfl, by positivity⟩, lt_of_le_of_ne' (hn 0) h⟩).ne' h0

private lemma radial_lap (h : ∀ z ∈ ball c r, Good f z) {z : ℂ} (hz : z ∈ ball 0 r) :
    Good (radial f c) z ∧ (Δ (radial f c) z = 0 → Δ f (c + z) = 0) := by
  let g (p : ℂ × ℝ) := f (c + turn p.2 p.1)
  have hf w (hw : w ∈ ball 0 r) (t : ℝ) : Good f (c + turn t w) :=
    h _ (by simpa [mem_ball,dist_eq_norm] using hw)
  have hg w (hw : w ∈ ball 0 r) t : ContDiffAt ℝ 2 g (w,t) :=
    ContDiffAt.fun_comp (g := f) (f := fun p : ℂ × ℝ => c + turn p.2 p.1) (w,t)
      (hf w hw t).smooth (turn_contDiff (c := c)).contDiffAt
  obtain ⟨h₂,hc,hl⟩ := param_lap (a := 0) (b := 2*π) isOpen_ball hg hz
  change Δ (radial f c) z = _ at hl
  have eq (t : ℝ) : Δ (fun w => g (w,t)) z = Δ f (c + turn t z) :=
    lap_isometry (f := f) (c := c) (turn t) z (hf z hz t).smooth
  simp only [eq] at hc hl
  have hpos := radial_integral (g := fun t => Δ f (c + turn t z)) hc (fun t => (hf z hz t).nonneg)
  change ContDiffAt ℝ 2 (radial f c) z at h₂
  constructor
  · apply Good.mk h₂
    exact hpos.1.trans_eq hl.symm
  intro h0
  have e : turn 0 z = z := by change z * Complex.exp ((0:ℝ) * Complex.I) = _; simp
  have hzero := hpos.2 (hl.symm.trans h0)
  rw [e] at hzero
  exact hzero

private lemma radial_le (hc : ContinuousOn f (closedBall c r))
    (h : ∀ z ∈ ball c r, Good f z) {z : ℂ} (hz : z ∈ closedBall 0 r) :
    radial f c z ≤ 2 * π * circleAverage f c r := by
  by_cases hr : r = 0
  · rw [radial_eq, show ‖z‖ = r from ((show ‖z‖ ≤ r by simpa [mem_closedBall] using hz)).antisymm
      (by rw [hr]; exact norm_nonneg _)]
  refine maximum (isCompact_closedBall 0 r) (radial_cont hc) ?_ ?_ hz
  · intro w hw
    rw [interior_closedBall _ hr] at hw
    exact (radial_lap h hw).1
  · intro w hw
    rw [frontier_closedBall _ hr, mem_sphere, dist_zero_right] at hw
    rw [radial_eq, hw]

lemma submean (hr : 0 ≤ r) (hc : ContinuousOn f (closedBall c r))
    (h : ∀ z ∈ ball c r, Good f z) :
    f c ≤ circleAverage f c r :=
  le_of_mul_le_mul_left ((radial_zero (f := f) (c := c)).symm.le.trans
    (radial_le hc h (mem_closedBall_self hr))) (by positivity)

lemma submean_eq (hc : ContinuousOn f (closedBall c r))
    (h : ∀ z ∈ ball c r, Good f z) (he : f c = circleAverage f c r)
    {y : ℂ} (hy : y ∈ ball c r) : Δ f y = 0 := by
  obtain ⟨z,rfl⟩ : ∃ z, y = c + z := ⟨_, (add_sub_cancel c y).symm⟩
  have hz : z ∈ ball 0 r := by simpa [mem_ball,dist_eq_norm] using hy
  obtain ⟨hg,hg'⟩ := radial_lap h hz
  refine hg' ((nonpos ?_ hg.smooth).antisymm hg.nonneg)
  have hn : ‖z‖ ≤ r := by simpa [mem_closedBall] using ball_subset_closedBall hz
  have hl := submean (norm_nonneg z) (hc.mono (closedBall_subset_closedBall hn))
    (fun w hw => h w (ball_subset_ball hn hw))
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  refine (radial_le hc h (ball_subset_closedBall hw)).trans ?_
  rw [radial_eq, ← he]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

open ContinuousLinearMap in
lemma lap_analyticAt (h : AnalyticAt ℝ f c) : AnalyticAt ℝ (Δ f) c := by
  let e := Complex.orthonormalBasisOneI
  let L (i : Fin 2) := (apply ℝ ℝ (e i)).comp (apply ℝ (ℂ →L[ℝ] ℝ) (e i))
  have eq : Δ f = (L 0 + L 1) ∘ fderiv ℝ (fderiv ℝ f) := by
    funext
    rw [coord e, Fin.sum_univ_two]
    rfl
  rw [eq]
  exact ((L 0 + L 1).analyticAt _).comp h.fderiv.fderiv

lemma analytic_submean {U : Set ℂ} (hp : IsPreconnected U)
    (ha : AnalyticOnNhd ℝ f U) (hl : ∀ z ∈ U, 0 ≤ Δ f z)
    (hr : 0 < r) (hU : closedBall c r ⊆ U) :
    f c ≤ circleAverage f c r ∧
    (f c = circleAverage f c r → ∀ z ∈ U, Δ f z = 0) := by
  have hc := ha.continuousOn.mono hU
  have hg z (hz : z ∈ ball c r) : Good f z :=
    have h := hU (ball_subset_closedBall hz)
    ⟨(ha z h).contDiffAt, hl z h⟩
  refine ⟨submean hr.le hc hg, fun he _ hz => ?_⟩
  exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun z hz => lap_analyticAt (ha z hz)) hp (hU (mem_closedBall_self hr.le))
    ((eventually_mem_set.mpr (ball_mem_nhds c hr)).mono (fun _ => submean_eq hc hg he)) hz

end Lap

namespace HarmonicMetric
open scoped ComplexOrder
open Laplacian Metric

variable {𝕜 : Type*} [RCLike 𝕜]

def logE (x : n → 𝕜) (M : Matrix n n 𝕜) := Real.log (1 + energy x M)

lemma logE_nonneg (x : n → 𝕜) {M : Matrix n n 𝕜} (h : M.PosSemidef) :
    0 ≤ logE x M :=
  Real.log_nonneg (le_add_of_nonneg_right (energy_nonneg x h))

lemma logE_analyticAt (x : n → 𝕜) {M : Matrix n n 𝕜} (h : M.PosSemidef) :
    AnalyticAt ℝ (logE x) M := by
  have hp : 0 < 1 + energy x M := add_pos_of_pos_of_nonneg one_pos (energy_nonneg x h)

  have ha : AnalyticAt ℝ Real.log (1 + energy x M) := analyticAt_id.log hp
  exact ha.comp (f := fun Y => 1 + energy x Y)
    (analyticAt_const.add ((energy x).analyticAt M))

lemma logE_submean (x : n → 𝕜) {U : Set ℂ} (ho : IsOpen U) (hp : IsPreconnected U)
    {M : ℂ → Matrix n n 𝕜} {A : ℂ → ℂ → Matrix n n 𝕜}
    (ha : AnalyticOnNhd ℝ M U) (hM : ∀ z ∈ U, (M z).PosSemidef)
    (hc : ∀ z ∈ U, Connection M (A z) z)
    {r : ℝ} {c : ℂ} (hr : 0 < r) (hu : closedBall c r ⊆ U) :
    let f z := logE x (M z)
    f c ≤ Real.circleAverage f c r ∧
      (f c = Real.circleAverage f c r → ∀ z ∈ U, ∀ t, M z *ᵥ (A z t *ᵥ x) = 0) := by
  intro f
  have hf : AnalyticOnNhd ℝ f U :=
    fun z hz => (logE_analyticAt x (hM z hz)).comp (ha z hz)
  have hv z hz := (hc z hz).lap_log_energy ((ho.eventually_mem hz).mono hM) x
  obtain ⟨hl,he⟩ := Lap.analytic_submean hp hf (fun z hz => (hv z hz).2.1) hr hu
  refine ⟨hl, fun h z hz t => ?_⟩
  obtain ⟨h₁,h₂⟩ := (hv z hz).2.2 (he h z hz)
  rw [mulVec_mulVec, ← (hc z hz).deriv,
    show t = t.re • (1 : ℂ) + t.im • Complex.I by simp [Complex.real_smul],
    map_add, map_smul, map_smul, (hc z hz).deriv, (hc z hz).deriv]
  simp [add_mulVec, smul_mulVec, ← mulVec_mulVec, h₁, h₂]

lemma logE_mulVec (x : n → 𝕜) (A : Matrix m n 𝕜) (M : Matrix m m 𝕜) :
    logE (A *ᵥ x) M = logE x (Aᴴ * M * A) := by
  simp [logE, energy_apply, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc]

lemma logE_congr {x y : n → 𝕜} {M : Matrix n n 𝕜}
    (hm : M.IsHermitian) (h : M *ᵥ x = M *ᵥ y) :
    logE x M = logE y M := by
  rw [logE, logE, energy_apply, energy_apply, h, dotProduct_mulVec, dotProduct_mulVec]
  have he := congrArg star h
  rw [star_mulVec, star_mulVec, hm.eq] at he
  rw [he]

lemma logE_growth (x : n → 𝕜) (C : ℝ) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ T : ℝ, 1 ≤ T → ∀ M : Matrix n n 𝕜, M.PosSemidef → ‖M‖ ≤ C * T ^ k →
        logE x M ≤ D * (1 + Real.log T) := by
  let B := 1 + |(energy x).opNorm| * |C|
  have hb : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨Real.log B + k, add_nonneg (Real.log_nonneg hb) (by positivity),
    fun T ht M hm h => ?_⟩
  have hv : energy x M ≤ |(energy x).opNorm| * (|C| * T ^ k) :=
    (le_abs_self _).trans ((energy x).le_of_opNorm_le_of_le (le_abs_self _)
      (h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) _))))
  calc
    _ ≤ Real.log (B * T ^ k) := by
      refine Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (energy_nonneg x hm)) ?_
      dsimp only [B]
      rw [add_mul, one_mul, mul_assoc]
      exact add_le_add (one_le_pow₀ ht) hv
    _ ≤ _ := by
      rw [Real.log_mul (by linarith) (pow_ne_zero _ (by linarith)), Real.log_pow]
      linarith only [mul_nonneg (Real.log_nonneg hb) (Real.log_nonneg ht),
        show 0 ≤ (k : ℝ) by positivity]

end HarmonicMetric
end OAI.NumberTheory.Transcendence

end
end
end
