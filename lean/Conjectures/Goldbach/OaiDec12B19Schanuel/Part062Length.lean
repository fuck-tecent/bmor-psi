import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part077Rank
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part075Rect
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Derivation.Lie
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part000Arcs
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part026Plane
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part033TailLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part036Transfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part039Decoding
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part049Disc
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part052Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part053NormalRegister
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part055StepArrow
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part057Measurement
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.JetBound.Connection
section

/-!
# The logarithmic connection on moments

The space `jet d y z i` spans the covariant derivatives of the evaluation column
`evalVec z` through order `i`. The horizontal section corresponds to the moments of `log
y`. This is the dual formulation of jets on the sheet group in the Schanuel manuscript.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction

variable {ι K : Type*} {d : ℕ}

/-- Lower the index in coordinate i, if possible. -/
def lower (m : Mon ι d) (i : ι) : Mon ι d :=
  ⟨m.val - Finsupp.single i 1, (Finsupp.degree_mono tsub_le_self).trans m.le⟩

lemma lower_val (m : Mon ι d) (i : ι) : (lower m i).val = m.val - Finsupp.single i 1 := rfl

section Lift
variable [CommRing K] [Fintype ι]

/-- Lie algebra action of infinitesimal translation. -/
def raise (a : ι → K) (v : Mon ι d → K) (m : Mon ι d) : K :=
  ∑ i, a i * (m.val i * v (lower m i))

def raiseL : (ι → K) →ₗ[K] (Mon ι d → K) →ₗ[K] (Mon ι d → K) where
  toFun a := {
    toFun := raise a
    map_add' := by intros; ext; simp [raise, mul_add, Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [raise, Finset.mul_sum, mul_left_comm] }
  map_add' := by intros; ext; simp [raise, add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [raise, Finset.mul_sum, mul_assoc]

theorem raiseL_apply (a : ι → K) (v : Mon ι d → K) (m : Mon ι d) :
    raiseL a v m = ∑ i, a i * (m.val i * v (lower m i)) := rfl

theorem raiseL_comm (a b : ι → K) (v : Mon ι d → K) :
    raiseL a (raiseL b v) = raiseL b (raiseL a v) := by
  ext m
  simp only [raiseL_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases he : i = j
  · subst i; ac_rfl
  rw [show lower (lower m j) i = lower (lower m i) j from Mon.ext tsub_right_comm]
  simp [lower_val, Finsupp.single_eq_of_ne he, Finsupp.single_eq_of_ne (Ne.symm he)]
  ring

theorem deriv_raiseL {R : Type*} [CommRing R] [Algebra R K] (D : Derivation R K K)
    (a : ι → K) (v : Mon ι d → K) :
    D ∘ raiseL a v = raiseL (D ∘ a) v + raiseL a (D ∘ v) := by
  ext m
  simp [raiseL_apply, Derivation.leibniz, Derivation.map_natCast,
    Finset.sum_add_distrib, mul_comm, add_comm]

end Lift

variable [Field K] [Algebra ℚ K]

/-- Logarithmic derivatives. -/
def dlog (y : ι → K) : Derivation ℚ K K →ₗ[K] (ι → K) where
  toFun D i := D (y i) / y i
  map_add' _ _ := by ext; simp [add_div]
  map_smul' _ _ := by ext; simp [mul_div_assoc]

lemma dlog_comm {D E : Derivation ℚ K K} (h : Function.Commute D E) (y : ι → K) :
    D ∘ dlog y E = E ∘ dlog y D := by
  ext
  simp [dlog, Derivation.leibniz_div, h _, mul_comm]

variable [Fintype ι]

/-- Logarithmic connection on moments. -/
def nabla (D : Derivation ℚ K K) (y : ι → K) (v : Mon ι d → K) : Mon ι d → K :=
  D ∘ v - raiseL (dlog y D) v

variable (D : Derivation ℚ K K) (y : ι → K)

lemma nabla_apply (v : Mon ι d → K) (m : Mon ι d) :
    nabla D y v m = D (v m) - ∑ i, D (y i) / y i * (m.val i * v (lower m i)) := rfl

lemma nabla_add (v w : Mon ι d → K) : nabla D y (v + w) = nabla D y v + nabla D y w := by
  ext; simp [nabla]; abel

lemma nabla_smul (c : K) (v : Mon ι d → K) :
    nabla D y (c • v) = D c • v + c • nabla D y v := by
  ext; simp [nabla, Derivation.leibniz]; ring

def nablaL (v : Mon ι d → K) : Derivation ℚ K K →ₗ[K] (Mon ι d → K) where
  toFun δ := nabla δ y v
  map_add' _ _ := by ext; simp [nabla]; abel
  map_smul' _ _ := by ext; simp [nabla, mul_sub]

def move : Module.End ℚ (Mon ι d → K) where
  toFun := nabla D y
  map_add' := nabla_add D y
  map_smul' q v := by
    rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul K q v, nabla_smul,
      Derivation.map_algebraMap, zero_smul, zero_add, IsScalarTower.algebraMap_smul]

variable {D}

lemma nabla_comm {E : Derivation ℚ K K} (h : Function.Commute D E) :
    Commute (move (d := d) D y) (move E y) := by
  apply LinearMap.ext
  intro v
  change nabla D y (nabla E y v) = nabla E y (nabla D y v)
  have sub (δ : Derivation ℚ K K) (a b : Mon ι d → K) : δ ∘ (a - b) = δ ∘ a - δ ∘ b :=
    funext fun i => map_sub δ (a i) _
  have h₁ : D ∘ (E ∘ v) = E ∘ (D ∘ v) := funext fun _ => h _
  simp only [nabla, map_sub, sub, deriv_raiseL]
  rw [h₁, dlog_comm h, raiseL_comm (dlog y D)]
  abel

/-- Span the order-`i` jet of the evaluation column. -/
def jet (d : ℕ) (y z : ι → K) : ℕ → Submodule K (Mon ι d → K)
  | 0 => Submodule.span K {evalVec d z}
  | n + 1 => jet d y z n ⊔ Submodule.span K
      (⋃ δ, nabla δ y '' (jet d y z n : Set _))

variable {y} {z : ι → K} {n : ℕ}

lemma jet_mono : Monotone (jet d y z) := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [jet.eq_2]
  exact le_sup_left

lemma evalVec_mem_jet : evalVec d z ∈ jet d y z n := by
  apply jet_mono (Nat.zero_le n)
  rw [jet]
  exact Submodule.subset_span rfl

lemma nabla_mem_jet {v} (hv : v ∈ jet d y z n) : nabla D y v ∈ jet d y z (n+1) := by
  rw [jet]
  exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_iUnion.mpr ⟨D, v, hv, rfl⟩))

lemma jet_le (S : ℕ → Submodule K (Mon ι d → K)) (mono : Monotone S)
    (h₀ : evalVec d z ∈ S 0) (step : ∀ i δ v, v ∈ S i → nabla δ y v ∈ S (i+1)) :
    jet d y z n ≤ S n := by
  induction n with
  | zero => simpa [jet] using h₀
  | succ i ih =>
    rw [jet]
    refine sup_le (ih.trans (mono (Nat.le_succ _))) (Submodule.span_le.mpr ?_)
    rintro _ hv
    obtain ⟨δ, v, hs, rfl⟩ := Set.mem_iUnion.mp hv
    exact step i δ v (ih hs)

lemma nabla_zero : nabla D y (0 : Mon ι d → K) = 0 := map_zero (move D y)

lemma nabla_mem_of_mem_span {s : Set (Mon ι d → K)} {L : Submodule K (Mon ι d → K)}
    (h₀ : Submodule.span K s ≤ L) (h : ∀ a ∈ s, nabla D y a ∈ L)
    {v} (hv : v ∈ Submodule.span K s) : nabla D y v ∈ L := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [nabla_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [nabla_add]; exact add_mem a b
  | smul _ _ hx a => rw [nabla_smul]; exact add_mem (L.smul_mem _ (h₀ hx)) (L.smul_mem _ a)

/-! ### Dimension bound by ordered derivatives -/

variable {I : Type*}

open scoped IsMulCommutative in
private lemma existsOp {M : Type*} [Monoid M] (f : I → M)
    (h : ∀ i j, Commute (f i) (f j)) :
    ∃ g : (I →₀ ℕ) → M, g 0 = 1 ∧ ∀ i a, g (Finsupp.single i 1 + a) = f i * g a := by
  let := Submonoid.isMulCommutative_closure M (s := Set.range f)
    (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _; exact h i j)
  let F (i : I) : Submonoid.closure (Set.range f) :=
    ⟨f i, Submonoid.subset_closure (Set.mem_range_self _)⟩
  refine ⟨fun a => (a.prod fun i n => F i ^ n).val, by simp, fun i a => ?_⟩
  dsimp only
  rw [Finsupp.prod_add_index', Finsupp.prod_single_index] <;> simp [F, pow_add]

lemma jet_cover (f : I → Derivation ℚ K K) (comm : ∀ i j, Function.Commute (f i) (f j))
    (span : Submodule.span K (Set.range f) = ⊤) :
    ∃ b : Mon I n → Mon ι d → K, jet d y z n ≤ Submodule.span K (Set.range b) := by
  obtain ⟨g, g0, hg⟩ := existsOp (fun i => move (d := d) (f i) y)
    (fun i j => nabla_comm y (comm i j))
  let b {n} (a : Mon I n) := g a.val (evalVec d z)
  let S (n) := Submodule.span K (Set.range (@b n))
  have mono : Monotone S := by
    intro m n le
    refine Submodule.span_mono ?_
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨a.val,a.le.trans le⟩,rfl⟩
  refine ⟨b, jet_le S mono (Submodule.subset_span ⟨0, by simp [b, g0]⟩) ?_⟩
  intro m δ v hv
  apply nabla_mem_of_mem_span (mono (Nat.le_succ m)) _ hv
  rintro _ ⟨a,rfl⟩
  suffices Submodule.span K (Set.range f) ≤ (S (m+1)).comap (nablaL y (b a)) from
    this (x := δ) (span.symm ▸ trivial)
  rw [Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  refine Submodule.subset_span ⟨⟨Finsupp.single i 1 + a.val, ?_⟩, ?_⟩
  · simpa [Nat.add_comm] using Nat.succ_le_succ a.le
  · dsimp only [b]; rw [hg]; rfl

end OAI.NumberTheory.Transcendence.Schanuel.JetBound

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Evaluation
section

/-!
# Integer samples for polynomial moments

Clearing a common denominator gives a polynomial formula for the inclusion of the moments of
an arithmetic plane. Integer sample points give an invertible evaluation matrix over ℚ at
every nonzero integer scale. The inclusion intertwines affine transport on the two moment
spaces.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.MomentPacking

open PolyAction Matrix MovingFlags

variable {A J R S : Type*}

section

variable [CommSemiring R] [CommSemiring S] [Fintype J] (d : ℕ)

/-- Specializes at W=pQ to p^d times the inclusion along Q of the degree ≤ d moment
space. Cleared even if p not a unit, and functorial over base change. -/
def momentMap (p : R) (W : Matrix A J R) : Matrix (Mon A d) (Mon J d) R :=
  of fun m n => p^(d - m.val.degree) * affMat d W 0 m n

lemma map_momentMap (p : R) (W : Matrix A J R) (f : R →+* S) :
    (momentMap d p W).map f = momentMap d (f p) (W.map f) := by
  ext m n
  simp only [momentMap, of_apply, map_apply, map_mul, map_pow]
  rw [← map_affMat_linear d W, map_apply]

lemma momentMap_degree (p : R) (W : Matrix A J R) {m : Mon A d} {n : Mon J d}
    (h : momentMap d p W m n ≠ 0) : m.val.degree = n.val.degree :=
  (degree_eq_of_affMat (right_ne_zero_of_mul h)).symm

lemma momentMap_eq [Fintype A] (p : R) (Q : Matrix A J R) :
    momentMap d p (p • Q) = p^d • affMat d Q 0 := by
  classical
  have w : p • Q = diagonal (fun _ => p) * Q := by
    ext; rw [diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  ext m n
  have e : evalVec d (fun _ : A => p) m = p^m.val.degree := by
    simp [evalVec, Finsupp.degree_apply, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  rw [momentMap, w, of_apply, affMat_mul_linear, affMat_diagonal, diagonal_mul, e, Matrix.smul_apply,
    smul_eq_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel m.le]

lemma momentMap_intertwine [Fintype A] [DecidableEq A] [DecidableEq J]
    (p : R) (W : Matrix A J R)
    (χ : R) (b : A → R) (c : J → R) (hb : W *ᵥ c = p • b)
    {F : Type*} [Field F] (i : R →+* F) (hi : Function.Injective i) (hp : p ≠ 0) :
    affMat d (χ • 1) b * momentMap d p W = momentMap d p W * affMat d (χ • 1) c := by
  have hpi : i p ≠ 0 := fun h => hp (hi (h.trans (map_zero i).symm))
  let Q := (i p)⁻¹ • W.map i
  have hW : W.map i = i p • Q := (smul_inv_smul₀ hpi _).symm
  have hQ : Q *ᵥ (i ∘ c) = i ∘ b := by
    unfold Q
    rw [smul_mulVec]
    funext a
    rw [Pi.smul_apply, ← i.map_mulVec, hb, Pi.smul_apply, smul_eq_mul p, map_mul]
    exact inv_mul_cancel_left₀ hpi _
  apply Matrix.map_injective hi
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_mul, map_momentMap, map_affMat, map_affMat, hW, momentMap_eq,
    Matrix.map_smulₛₗ i i _ (map_mul i χ), Matrix.map_smulₛₗ i i _ (map_mul i χ),
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.mul_smul, Matrix.smul_mul, affMat_mul, affMat_mul, Matrix.smul_mul,
    Matrix.mul_smul Q (i χ), Matrix.one_mul, Matrix.mul_one, hQ, mulVec_zero, zero_add, add_zero]

lemma momentMap_germ {ι : Type*} (u : Ultrafilter ι)
    (p : ι → R) (W : ι → Matrix A J R) :
    momentMap d (seqGerm u p) (matrixGerm u W) = matrixGerm u (fun i => momentMap d (p i) (W i)) := by
  let W' := of fun m n i => W i m n
  refine (map_momentMap d p W' (Filter.Germ.coeRingHom u.toFilter)).symm.trans ?_
  ext m n
  apply Filter.Germ.coe_eq.mpr
  apply Filter.Eventually.of_forall
  intro i
  exact congrArg (fun M => M m n) (map_momentMap d p W' (Pi.evalRingHom (fun _ => R) i))

end

lemma momentMap_sub {ι : Type*} [Fintype J] [SeminormedCommRing R]
    (d : ℕ) {u : Ultrafilter ι} {r : LogScale u} {p : UltraGerm u R} {W : Matrix A J (UltraGerm u R)}
    (hp : r.Sub p) (hW : r.All .sub W) :
    r.All .sub (momentMap d p W) := by
  let U : Subring (UltraGerm u R) := r.subRing
  let W' : Matrix A J U := of fun i j => ⟨W i j, hW i j⟩
  intro m n
  change momentMap d (U.subtype ⟨p, hp⟩) (W'.map U.subtype) m n ∈ U
  rw [← map_momentMap]
  exact (momentMap d (⟨p,hp⟩ : U) W' m n).property

section Sampling

variable (J) [Finite J] (d : ℕ)

lemma exists_sample_basis : ∃ u : Mon J d → J → ℤ, LinearIndependent ℚ
    (fun i => evalVec d (fun j => (u i j : ℚ))) := by
  let S := {x : J → ℚ | ∀ j, ∃ z : ℤ, (z : ℚ) = x j}
  have span : Submodule.span ℚ (evalVec d '' S) = ⊤ := by
    obtain ⟨grid, hgrid⟩ := Infinite.exists_subset_card_eq ℤ (d+1)
    refine span_evalVec_grid S (fun _ => grid.image Int.cast) 1 one_ne_zero ?_ ?_
    · intro i
      rw [Finset.card_image_of_injective _ Int.cast_injective, hgrid]
      simp
    · intro x h _ j
      obtain ⟨z, -, hz⟩ := Finset.mem_image.mp (h j)
      exact ⟨z, hz⟩
  obtain ⟨x, hx, b, hb⟩ := exists_basis_evalVec span
  change ∀ i j, ∃ z : ℤ, (z : ℚ) = x i j at hx
  choose u hu using hx
  exact ⟨u, by simpa only [hu, ← hb] using b.linearIndependent⟩

/-- Packet shifts yielding a basis after taking moments in arbitrarily rescaled coordinates. -/
def samplePoints : Mon J d → J → ℤ := (exists_sample_basis J d).choose

/-- Columns from sampling at p-scaled samplePoints. -/
def sampleMatrix (p : ℤ) : Matrix (Mon J d) (Mon J d) ℤ :=
  of fun m n => evalVec d (p • samplePoints J d n) m

variable [DecidableEq J]

lemma sampleMatrix_base : (sampleMatrix J d 1).det ≠ 0 := by
  let i := Int.castRingHom ℚ
  have h : IsUnit (i.mapMatrix (sampleMatrix J d 1)) := by
    refine linearIndependent_cols_iff_isUnit.mp ?_
    have e : (i.mapMatrix (sampleMatrix J d 1)).col =
        fun n => evalVec d (fun j => (samplePoints J d n j : ℚ)) := by
      funext n m
      change i (evalVec d (1 • samplePoints J d n) m) = _
      rw [one_smul, map_evalVec]
      rfl
    rw [e]
    exact (exists_sample_basis J d).choose_spec
  have det := ((isUnit_iff_isUnit_det _).mp h).ne_zero
  intro hz
  exact det (by rw [← i.map_det, hz, map_zero])

lemma sampleMatrix_det (p : ℤ) :
    (sampleMatrix J d p).det = p^(∑ m : Mon J d, m.val.degree) * (sampleMatrix J d 1).det := by
  have e : sampleMatrix J d p =
      diagonal (fun m : Mon J d => p^m.val.degree) * sampleMatrix J d 1 := by
    ext m n
    rw [diagonal_mul, sampleMatrix, sampleMatrix, of_apply, of_apply, one_smul, evalVec_smul]
  rw [e, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum]

lemma sampleMatrix_ne {p : ℤ} (hp : p ≠ 0) : (sampleMatrix J d p).det ≠ 0 := by
  rw [sampleMatrix_det]
  exact mul_ne_zero (pow_ne_zero _ hp) (sampleMatrix_base J d)

lemma sampleMatrix_det_sub {ι : Type*} {u : Ultrafilter ι} {r : LogScale u}
    {p : ι → ℤ} (hp : r.Sub (seqGerm u p)) :
    r.Sub (seqGerm u (fun i => (sampleMatrix J d (p i)).det)) := by
  simp_rw [sampleMatrix_det J d (p _)]
  let D := ∑ m : Mon J d, m.val.degree
  have he : seqGerm u (fun i => p i ^ D) = seqGerm u p ^ D := by
    exact map_pow (Filter.Germ.coeRingHom _) p D
  have h : r.Sub (seqGerm u (fun i => p i ^ D)) := by
    rw [he]
    exact Subring.pow_mem r.subRing (x := seqGerm u p) hp _
  exact h.mul (r.sub_const (sampleMatrix J d 1).det)

end Sampling

variable [CommRing R] (d : ℕ)

/-- Evaluation as a map from the one-coordinate wire. -/
def evalColumn (x : A → R) : Matrix (Mon A d) Unit R := of fun m _ => evalVec d x m

lemma map_evalColumn [CommRing S] (x : A → R) (f : R →+* S) :
    (evalColumn d x).map f = evalColumn d (f ∘ x) :=
  Matrix.ext fun m _ => map_evalVec f x m

variable [Fintype A] [DecidableEq A]

/-- Moment transport with optional scalar twist. -/
def momentTransport (χ s : Rˣ) (b : A → R) : GL (Mon A d) R :=
  s • AGL.sym d ⟨χ • 1, b⟩

lemma momentTransport_val (χ s : Rˣ) (b : A → R) :
    (momentTransport d χ s b).val = (s:R) • affMat d ((χ:R) • 1) b := rfl

lemma momentTransport_evalColumn (χ s : Rˣ) (b : A → R) :
    (momentTransport d χ s b).val * evalColumn d (χ⁻¹ • -b) =
      evalColumn d 0 * (s • (1 : GL Unit R)).val := by
  rw [momentTransport_val, Matrix.smul_mul, show (s • (1 : GL Unit R)).val = (s:R) • 1 from rfl,
    Matrix.mul_smul, Matrix.mul_one]
  congr 1
  ext m i
  change (affMat _ _ _ *ᵥ evalVec d _) m = evalVec d 0 m
  rw [affMat_mulVec_evalVec, smul_mulVec, one_mulVec, Units.smul_def, smul_smul,
    Units.mul_inv, one_smul, neg_add_cancel]

lemma momentTransport_momentMap [Fintype J] [DecidableEq J]
    (p : R) (W : Matrix A J R)
    (χ s : Rˣ) (b : A → R) (c : J → R) (hb : W *ᵥ c = p • b)
    {F : Type*} [Field F] (i : R →+* F) (hi : Function.Injective i) (hp : p ≠ 0) :
    (momentTransport d χ s b).val * momentMap d p W = momentMap d p W * (momentTransport d χ s c).val := by
  rw [momentTransport_val, momentTransport_val, Matrix.smul_mul, Matrix.mul_smul,
    momentMap_intertwine d p W (χ:R) b c hb i hi hp]

end OAI.NumberTheory.Transcendence.Schanuel.MomentPacking

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.JetBound.BaseChange
section

/-!
# Ultrafilter refinement and scalar extension

Reindex the auxiliary field along a refinement of the ultrafilter. Comparing the two
embeddings at the center bounds the discrepancy on the refined index set.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open ArithmeticPlane MovingFlags Filter

variable {ι J : Type} [Fintype ι] [Fintype J]
  {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
  {U : Ultrafilter ℕ} {D : Type*} {u : Ultrafilter D}

structure Focus (P : ApproxData J y z U) (u : Ultrafilter D) where
  a : D → ℕ
  tendsto : Tendsto a u U

namespace Focus

variable {P : ApproxData J y z U} (t : Focus P u)

structure Fits (k s : LogScale u) : Prop where
  high : ∀ i, k.height i = (P.k (t.a i) : ℝ)
  low : ∀ᶠ i in u, k.height i ^ (1 - P.η) ≤ s.height i

/-- Reindexing the germ ring along the probe refinement. -/
def rho {A : Type*} [Semiring A] : UltraGerm U A →+* UltraGerm u A where
  toFun x := x.compTendsto t.a t.tendsto
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := by
    induction x using Germ.inductionOn
    induction y using Germ.inductionOn
    rfl
  map_mul' x y := by
    induction x using Germ.inductionOn
    induction y using Germ.inductionOn
    rfl

/-- Re-focussed predicting field. -/
def see : P.M →+* UltraGerm u ℂ :=
  t.rho.comp P.M.subtype

lemma see_eq (x : P.M) :
    t.see x = t.rho x.val := rfl

lemma rho_fleck {A : Type*} [Semiring A] (f : ℕ → A) :
    t.rho (seqGerm U f) = seqGerm u (f ∘ t.a) := rfl

def p : UltraGerm u ℤ := seqGerm u (fun i => (P.p (t.a i) : ℤ))
def W := matrixGerm u (P.W ∘ t.a)

lemma p_eq : glow u t.p = seqGerm u (fun i => (P.p (t.a i) : ℂ)) := by
  refine Germ.coe_eq.mpr (.of_forall fun i => ?_)
  exact Int.cast_natCast _

variable {k s : LogScale u}

/-- Errors allowed by the premise are tiny even at the thermal scale. -/
lemma tiny {A : Type*} [Norm A] {x : D → A}
    (err : ∀ᶠ i in u, ‖x i‖ ≤ Real.exp (-((P.k (t.a i) : ℝ)^(1+P.η))))
    (high : ∀ i, k.height i = (P.k (t.a i) : ℝ)) :
    k.Tiny (seqGerm u x) := by
  rw [LogScale.tiny_seqGerm]
  intro c _
  filter_upwards [err,
    k.grows.eventually (eventually_gt_atTop 0),
    ((tendsto_rpow_atTop P.margin.1).comp k.grows).eventually (eventually_ge_atTop c)]
    with i h pos ge
  refine h.trans (Real.exp_le_exp.mpr ?_)
  rw [← high, neg_mul, neg_le_neg_iff, Real.rpow_add pos, Real.rpow_one, mul_comm c]
  exact mul_le_mul_of_nonneg_left ge pos.le

lemma close (high : ∀ i, k.height i = (P.k (t.a i) : ℝ)) (w : K) :
    k.Tiny (t.see (P.lift w) - constGerm u (w : ℂ)) := by
  rw [see_eq,P.lift_eq]
  refine t.tiny (x:=fun i => P.eval w (t.a i) - (w : ℂ)) ?_ high
  filter_upwards [t.tendsto.eventually (P.close w)] with i hi
  rw [← dist_eq_norm_sub]
  exact hi 0 1 (P.center _)

lemma mild (h : t.Fits k s) (x : P.M) : s.Mild (t.see x) := by
  rw [see_eq]
  obtain ⟨x,hx⟩ := x
  induction x using Germ.inductionOn
  rename_i x
  change s.Mild (seqGerm u (x ∘ t.a))
  rw [LogScale.mild_seqGerm]
  refine ⟨1,one_pos,?_⟩
  filter_upwards [t.tendsto.eventually (P.tame x hx), h.low] with i hi hl
  refine hi.trans (Real.exp_le_exp.mpr ?_)
  rwa [one_mul, ← h.high]

lemma p_small (high : ∀ i, k.height i = (P.k (t.a i) : ℝ)) : k.log.Sub t.p := by
  rw [p,LogScale.sub_log]
  intro c hc
  filter_upwards [t.tendsto.eventually (P.p_small c hc)] with i hi
  simpa [high] using hi

lemma W_small (high : ∀ i, k.height i = (P.k (t.a i) : ℝ)) : k.log.All .sub t.W := by
  intro i j
  change k.log.Sub (seqGerm u (fun a => P.W (t.a a) i j))
  rw [LogScale.sub_log]
  intro c hc
  filter_upwards [t.tendsto.eventually (P.W_small c hc)] with b hb
  simpa [high,Int.norm_eq_abs] using hb i j

lemma p_inv : k.log.Sub ((glow u t.p)⁻¹) := by
  rw [p_eq]
  change k.log.Sub (seqGerm u (fun i => (P.p (t.a i) : ℂ)⁻¹))
  refine k.log.sub_of_bounded 1 (.of_forall fun i => ?_)
  rw [norm_inv,Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast P.pos _)

/-- Marked denominator also in the predicting field. -/
def den (P : ApproxData J y z U) : P.M := ⟨_,P.p_mem⟩

lemma see_den : t.see (den P) = glow u t.p := t.p_eq.symm

lemma den_ne (P : ApproxData J y z U) : den P ≠ 0 := by
  intro h
  obtain ⟨i,hi⟩ := (Germ.coe_eq.mp (congrArg Subtype.val h)).exists
  exact Nat.cast_ne_zero.mpr (P.pos i).ne' hi

lemma see_W :
    t.W.map (glow u) = t.see (den P) • P.Q.map t.see := by
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Matrix.map_apply,
    see_den,p_eq,see_eq,P.Q_eq]
  refine Germ.coe_eq.mpr (.of_forall fun n => ?_)
  exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (P.pos _).ne')).symm

/-- Pivot projection. -/
def proj [DecidableEq ι] (P : ApproxData J y z U) (R : Type*) [Semiring R] :
    Matrix J (Option ι) R :=
  (1 : Matrix _ _ R).submatrix P.pivot id

lemma proj_map [DecidableEq ι] (P : ApproxData J y z U)
    {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    (proj P R).map f = proj P S := by
  ext; simp [proj,Matrix.one_apply,apply_ite f]

lemma proj_left [DecidableEq ι] [DecidableEq J] (P : ApproxData J y z U) :
    proj P P.M * P.Q = 1 := by
  ext i j : 1
  change ((1 : Matrix (Option ι) (Option ι) P.M) * P.Q) (P.pivot i) j = _
  rw [Matrix.one_mul,Matrix.one_apply]
  apply Subtype.ext
  rw [P.Q_eq]
  by_cases h : i = j
  · rw [ite_eq_left h,h]
    refine Germ.coe_eq.mpr (.of_forall fun n => ?_)
    simp [P.diag, (P.pos n).ne']
  · rw [ite_eq_right h]
    refine Germ.coe_eq.mpr (.of_forall fun n => ?_)
    simp [P.offdiag n h]

end Focus
end OAI.NumberTheory.Transcendence.Schanuel.JetBound

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.JetBound.Profile
section

/-!
# Profiles adapted to jets

Compare two pullbacks of a profile. One restricts moments to a plane, and the other also
evaluates the moments at zero. A certificate supplies an upper estimate for the first
pullback, a lower estimate for the second, and a strict inequality between their degree
sums per row.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking

variable {ι D : Type} [Fintype ι] [DecidableEq ι]
    {K : IntermediateField ℚ ℂ} {d : ℕ}
    {u : Ultrafilter D}

/-- Step behavior and degree bounds for the original profile. The
affine comparison in the last field is written up to overall scalar. -/
structure JetProfile (y z : Option ι → K) (m b : ℕ)
    (X : Profile u (Mon (Option ι) d)) : Prop where
  weight : ∀ j, X.wt j ∈ Set.Icc b (b+d)
  dormant : ∀ j, X.dorm.degree j ∈ Set.Icc b (b+d)
  steps : ∃ F : Frame (Mon (Option ι) d) ℂ, X.act = F.map (constGerm u) ∧
    F.Mem 0 (evalVec d 0) ∧
    ∀ v, F.Mem m v →
      affMat d ((2 * Real.pi * Complex.I) • 1) (fun i => (z i : ℂ)) *ᵥ v ∈
        vecSpan K.val.toRingHom (jet d y z m)

/-- Sufficient rate requirements on the active length function. -/
structure Rate (floor : ℝ) (N m : ℕ) (a : ℕ → ℝ) : Prop where
  base : a 0 = 0
  mono : ∀ i j, i ≤ j → j ≤ N → a i ≤ a j
  pay : floor * m ≤ a m

def Certificate (k s : LogScale u) (N m : ℕ) (floor : ℝ)
    {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    (X : Profile u I) (M : Matrix I L (UltraGerm u ℤ)) (e : Matrix L Unit (UltraGerm u ℤ)) : Prop :=
  ∃ (C : Profile u I) (V : Profile u L) (T : Profile u Unit),
    C.Tame k s N ∧ V.Tame k s N ∧ T.Tame k s N ∧
    X.Arrow k s C 1 ∧ V.Inj k s C M ∧ T.Arrow k s X (M * e) ∧
    ∀ a, Rate floor N m a → V.degreeSum a < Fintype.card L * T.degreeSum a

/-- Certificates with degree chosen after seeing slope floor, but
before profile, ultrafilter refinement, and thermal realization. -/
def Certificates : Prop :=
  ∀ (ι J : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {U : Ultrafilter ℕ} (P : ApproxData J y z U) (floor : ℝ),
    0 < floor → ∃ d m : ℕ, 0 < d ∧ d ≤ m ∧
    ∀ {D : Type} {u : Ultrafilter D} (t : Focus P u)
      (k s : LogScale u) (N b : ℕ) (X : Profile u (Mon (Option ι) d)),
      t.Fits k s → m ≤ N → b+d ≤ N → JetProfile y z m b X →
      Certificate k s N m floor X (momentMap d t.p t.W) (evalColumn d 0)

end OAI.NumberTheory.Transcendence.Schanuel.JetBound

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Specialization.Relabeling
section

/-!
# Returning to the reference coordinates

The inverse of the dual permutation associated to a transport matrix gives an additive
equivalence on labels. If transport respects an integral Betti map, the corresponding square
of label maps commutes.
-/

section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Matrix ComplexDigits

variable {I J : Type}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (b : ℕ)

def returning (A : GL I ℤ_[2]) : ComplexDigits b I ≃+ ComplexDigits b I where
  toEquiv := (pDual b A)⁻¹
  map_add' := map_add (pAct b A.valᵀ)

lemma returning_apply (A : GL I ℤ_[2]) (x) : returning b A x = pAct b A.valᵀ x := rfl

lemma returning_pAct {A : GL I ℤ_[2]} {B : GL J ℤ_[2]}
    {M N : Matrix J I ℤ_[2]} (h : B.val * M = N * A.val) (x : ComplexDigits b J) :
    returning b A (pAct b Nᵀ x) = pAct b Mᵀ (returning b B x) := by
  rw [returning_apply, returning_apply, ← pAct_mul, ← pAct_mul, ← transpose_mul,
    ← h, transpose_mul]

lemma returning_iAct {A : GL I ℤ_[2]} {B : GL J ℤ_[2]}
    {M N : Matrix J I ℤ}
    (h : B.val * M.map Int.cast = N.map Int.cast * A.val) (x : ComplexDigits b J) :
    returning b A (iAct b Nᵀ x) = iAct b Mᵀ (returning b B x) := by
  rw [← pAct_cast', ← pAct_cast']
  exact returning_pAct b h x

end OAI.NumberTheory.Transcendence.Schanuel.Specialization

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Calibration
section

/-!
# Calibrated diagrams

The relation on families of configurations respects products, shifts,
reference maps and lattice operations. At the centers of the disks, related
configurations also have equal length. Boundary families are indexed by
samples on the circles.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram

open Filter Topology
open StateSpace Circuit CAT Growth

/-- Index data common to the slots, with reference coordinate `k`.
The instruction labels and maps may depend on `k` but not otherwise
on the index or slot. -/
structure DiagramScale (ι J : Type) extends Scale ι where
  k : ι → ℕ
  arena : J → ι → StateSpace

variable {ι J : Type}

/-- Use the mesoscopic calculus in a slot. -/
abbrev DiagramScale.batch (R : DiagramScale ι J) (j : J) : ScaledFamily ι :=
  ⟨R.toScale, R.arena j⟩

structure Wire (R : DiagramScale ι J) where
  carrier : ℕ → Type
  [group : ∀ k, AddCommGroup (carrier k)]
  [alphabet : ∀ k, Alphabet (carrier k)]
  narrow : ∃ C : ℝ, ∀ᶠ i in R.U, R.weight i * width (carrier (R.k i)) ≤ C

instance fieldsch19723p0 : OAI.schProjectionType (@Wire.group) := @Wire.group
instance fieldsch19723p1 : OAI.schProjectionType (@Wire.alphabet) := @Wire.alphabet

namespace Wire

variable {R : DiagramScale ι J}

instance : CoeFun (Wire R) (fun _ => ℕ → Type) := ⟨carrier⟩

abbrev prod (X Y : Wire R) : Wire R where
  carrier k := X k × Y k
  narrow := by
    obtain ⟨C, hC⟩ := X.narrow
    obtain ⟨D, hD⟩ := Y.narrow
    use C + D
    filter_upwards [hC, hD] with i h g
    rw [width_prod, mul_add]
    exact add_le_add h g

/-- Actual labels pulled back along the reference-coordinate map. -/
abbrev lab (X : Wire R) (i : ι) : Type := X (R.k i)

/-- Families over an auxiliary sampling type, over (`slot`) the slots. -/
abbrev States [StateSpace.Facts] (X : Wire R) {P : Type} (slot : P → J) :=
  ∀ p : P, LimitState (R.batch (slot p)) X.lab

/-- Families of raw states. -/
abbrev Family (X : Wire R) (A : Type) :=
  ∀ (j : J) (i : ι), A → R.arena j i (X.lab i)

end Wire

section

variable [StateSpace.Facts]

/-- A reference-diagram predicate with its closure properties. -/
structure PP (R : DiagramScale ι J) (P : Type) (slot : P → J) where
  /-- The related families. -/
  Related (X : Wire R) : X.States slot → Prop
  anchor (X : Wire R) (s : ℝ) : Related X (fun _ => LimitState.anchor _ _ s)
  shift {X} {x} : Related X x → (s : ℝ) → Related X (fun p => LimitState.shift (x p) s)
  pack {X Y} {x y} (hx : Related X x) (hy : Related Y y) :
    Related (X.prod Y) (fun p => LimitState.pack (x p) (y p))
  gradeQuotient {X} {x} (hx : Related X x) (Q K : Wire R) (e : ∀ k, X k ≃+ Q k × K k) :
    Related Q (fun p => LimitState.gradeQuotient (fun i => (e (R.k i)).toEquiv) (x p))
  gradeKernel {X} {x} (hx : Related X x) (Q K : Wire R) (e : ∀ k, X k ≃+ Q k × K k) :
    Related K (fun p => LimitState.gradeKernel (fun i => (e (R.k i)).toEquiv) (x p))

/-- A diagram predicate at centers, where length comparisons hold. -/
structure Center (R : DiagramScale ι J) extends PP R J id where
  length_eq {X} {x} : Related X x → ∀ j j', (x j).length = (x j').length

/-! ### Lattice operations -/

variable {R : DiagramScale ι J} {X : Wire R}

namespace PP

private def diff (X : Type) [AddCommGroup X] : X × X ≃+ X × X where
  toEquiv := diffChart X
  map_add' := by intro _ _; ext <;> simp [add_sub_add_comm]

variable {P : Type} {slot : P → J}
variable (g : PP R P slot) {x y : X.States slot}

lemma inf (hx : g.Related X x) (hy : g.Related X y) :
    g.Related X (fun p => x p ⊓ y p) := by
  simp only [← LimitState.gradeQuotient_diff]
  exact g.gradeQuotient (g.pack hx hy) X X fun _ => diff _

lemma sup (hx : g.Related X x) (hy : g.Related X y) :
    g.Related X (fun p => x p ⊔ y p) := by
  simp only [← LimitState.gradeKernel_diff]
  exact g.gradeKernel (g.pack hx hy) X X fun _ => diff _

lemma clip (hx : g.Related X x) (l u : ℝ) :
    g.Related X (fun p => LimitState.clip l u (x p)) :=
  g.inf (g.sup hx (g.anchor X l)) (g.anchor X u)

end PP

namespace Center

variable (g : Center R) {x y : X.States id}

lemma D_eq (hx : g.Related X x) (hy : g.Related X y) (j j' : J) :
    LimitState.D (x j) (y j) = LimitState.D (x j') (y j') := by
  rw [LimitState.D_via_inf, LimitState.D_via_inf]
  exact congrArg₂ _ (g.length_eq hx j j') (g.length_eq (g.inf hx hy) j j')

lemma le_iff (hx : g.Related X x) (hy : g.Related X y) (j j' : J) :
    x j ≤ y j ↔ x j' ≤ y j' := by
  rw [LimitState.le_def, LimitState.le_def]
  exact eq_iff_eq_cancel_right.mpr (g.D_eq hx hy j j')

lemma eq_iff (hx : g.Related X x) (hy : g.Related X y) (j j' : J) :
    x j = y j ↔ x j' = y j' := by
  rw [le_antisymm_iff, le_antisymm_iff]
  exact and_congr (g.le_iff hx hy j j') (g.le_iff hy hx j j')

end Center

end

/-! ## The sampling lens -/

open Metric

/-- Where to sample in the specializing disks, and which minute inner
regions test stability of the center. -/
structure Lens (ι : Type) where
  Phase : Type
  sample : ι → Phase → ℂ
  mem : ∀ i p, sample i p ∈ (closedBall (0 : ℂ) 1)
  tiny : ι → ℝ → ℝ
  anti : ∀ i, Antitone (tiny i)

abbrev Lens.Tests (L : Lens ι) (J : Type) := J × (ι → L.Phase)

variable {R : DiagramScale ι J} {X : Wire R} {L : Lens ι}

/-- Boundary sampling of a disk family. -/
abbrev sample (L : Lens ι) (d : X.Family ℂ) : X.Family L.Phase :=
  fun j i p => d j i (L.sample i p)

/-- Conditions on a disk family. -/
structure Spot (L : Lens ι) (d : X.Family ℂ) : Prop where
  hol : ∀ j i, WHolo (d j i) (closedBall (0 : ℂ) 1)
  bounded : ∃ l u : ℝ, ∀ j i z, z ∈ (closedBall (0 : ℂ) 1) → Caps l u (d j i z)
  center : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ i in R.U,
    ∀ z : ℂ, z ∈ (closedBall (0 : ℂ) 1) → ‖z‖ ≤ L.tiny i C →
      R.weight i * dist (d j i z) (d j i 0) ^ 2 ≤ ε

def Spot.Pos (d : X.Family ℂ) : Prop :=
  ∃ u : ℝ, ∀ j i z, z ∈ (closedBall (0 : ℂ) 1) → Caps 0 u (d j i z)

section

variable [StateSpace.Facts]

/-- Families realizing the boundary data. -/
def Samples {A : Type} (x : X.Family A) (a : X.States (Prod.fst (β := ι → A))) : Prop :=
  ∀ j p, StateFamily.Represents (fun i => x j i (p i)) (a (j, p))

/-- The calibrated-diagram interface: the two predicates, connected
by specialization through a disk. -/
structure SampleRelation (R : DiagramScale ι J) (L : Lens ι) where
  boundary : PP R (L.Tests J) Prod.fst
  center : Center R
  specialize {X : Wire R} {a} (ha : boundary.Related X a)
    (d : X.Family ℂ) (hd : Spot L d)
    (hbdr : Samples (sample L d) a)
    (b : X.States id) (hcenter : ∀ j, StateFamily.Represents (fun i => d j i 0) (b j)) :
    center.Related X b

end

/-! ## The underlying calibration predicate -/

def Positive {A : Type} (x : X.Family A) : Prop :=
  ∃ u : ℝ, ∀ j i p, Caps 0 u (x j i p)

/-- Uniform closeness on squared-distance scale. -/
def Close {A : Type} (x y : X.Family A) (ε : ℝ) : Prop :=
  ∀ j, ∀ᶠ i in R.U, ∀ p, R.weight i * dist (x j i p) (y j i p) ^ 2 ≤ ε

open scoped unitInterval

/-- A predicate of arithmetically synthesized boundary data and its tests.
Only concerned with samples with a fixed positive cap interval [0,T]
(the cap may vary with the data). -/
structure Calibration (R : DiagramScale ι J) (L : Lens ι) where
  Paired (X : Wire R) : X.Family L.Phase → Prop
  anchor (X : Wire R) (t : ℝ) (ht : 0 ≤ t) :
    Paired X (fun j i _ => (R.arena j i).anchor (X.lab i) t)
  tensor (X Y : Wire R) (x : X.Family L.Phase) (y : Y.Family L.Phase) :
    Positive x → Positive y →
    (Paired (X.prod Y) (fun j i p => (Wiring.pack (x j i p) (y j i p))) ↔ Paired X x ∧ Paired Y y)
  run (X Y : Wire R) (x : X.Family L.Phase) (e : ∀ k, X k ≃+ Y k) :
    Positive x → Paired X x →
    Paired Y (fun j i p => run (e (R.k i)).toEquiv (x j i p))
  chord (X : Wire R) (x y : X.Family L.Phase) (t : I) :
    Positive x → Positive y → Paired X x → Paired X y →
    Paired X (fun j i p => chord (x j i p) (y j i p) t)
  approx (X : Wire R) (x : X.Family L.Phase) :
    Positive x →
    (∀ ε : ℝ, 0 < ε → ∃ y, Positive y ∧ Paired X y ∧ Close x y ε) →
    Paired X x
  test (X : Wire R) (d e : X.Family ℂ) :
    Spot L d → Spot L e → Spot.Pos d → Spot.Pos e →
    Paired X (sample L d) → Paired X (sample L e) →
    ∀ j j', R.eval (fun i => dist (d j i 0) (e j i 0) ^ 2) =
      R.eval (fun i => dist (d j' i 0) (e j' i 0) ^ 2)

/-- Any calibration supplies a relation between boundary and center samples. -/
class SampleCorrespondence : Prop where
  provides {ι J : Type} [StateSpace.Facts]
      (R : DiagramScale ι J) (L : Lens ι) (cal : Calibration R L) :
    ∃ S : SampleRelation R L, ∀ X x a, Positive x → cal.Paired X x → Samples x a →
      S.boundary.Related X a

end OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Bandwidth
section

/-!
Digit band as calibrated reference wire.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram

open Filter Growth
open scoped Alphabet

variable {ι J : Type}

/-- Digit counts define narrow wires on this venue. -/
def Bandwidth (R : DiagramScale ι J) (b : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in R.U, R.weight i * b (R.k i) ≤ C

namespace Bandwidth

variable {R : DiagramScale ι J} {a b : ℕ → ℕ}

theorem mono (h : Bandwidth R b) (h' : ∀ᶠ i in R.U, a (R.k i) ≤ b (R.k i)) : Bandwidth R a :=
  h.imp fun _ h => (h.and h').mono fun _ hi =>
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi.2) (R.nonneg _)).trans hi.1

abbrev wire (h : Bandwidth R b) (α : Type) [Finite α] : Wire R where
  carrier k := ComplexDigits (b k) α
  narrow := by
    obtain ⟨C,hC⟩ := h
    refine ⟨Nat.card α * (2 * C * Real.log 2), hC.mono fun i hi => ?_⟩
    rw [ComplexDigits.width_eq, mul_left_comm, ← mul_assoc _ _ (Real.log _), mul_left_comm _ 2]
    gcongr

end Bandwidth
end OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Boundary
section

/-!
# Boundary relations

An active family consists of paired samples with nonnegative bounds. A
family is relevant if every sufficiently large shift makes it active.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Proof

noncomputable section

open Filter Topology
open StateSpace Circuit CAT Growth
open scoped NNReal unitInterval

variable {ι J : Type} {R : DiagramScale ι J} {L : Lens ι}
  {c : Calibration R L} {X Y Q K : Wire R}

structure Active (c : Calibration R L) {X : Wire R} (x : X.Family L.Phase) : Prop where
  pos : Positive x
  paired : c.Paired X x

variable [StateSpace.Facts] {x : X.Family L.Phase}

lemma active_anchor (c : Calibration R L) (X : Wire R) {t : ℝ} (ht : 0 ≤ t) :
    Active c (X := X) (fun j i _ => (R.arena j i).anchor (X.lab i) t) :=
  ⟨⟨_, fun _ _ _ => caps_anchor _ ht le_rfl⟩, c.anchor X t ht⟩

lemma Active.pack {y : Y.Family L.Phase} (hx : Active c x) (hy : Active c y) :
    Active c (X := X.prod Y) (fun j i p => (Wiring.pack (x j i p) (y j i p))) := by
  refine ⟨?_, (c.tensor _ _ _ _ hx.pos hy.pos).2 ⟨hx.paired, hy.paired⟩⟩
  obtain ⟨_, hu⟩ := hx.pos
  obtain ⟨_, hv⟩ := hy.pos
  exact ⟨_, fun j i p => ((hu j i p).mono le_rfl (le_max_left ..)).pack
    ((hv j i p).mono le_rfl (le_max_right ..))⟩

lemma Active.chord {y : X.Family L.Phase} (hx : Active c x) (hy : Active c y) (t : I) :
    Active c (X := X) (fun j i p => chord (x j i p) (y j i p) t) := by
  refine ⟨?_, c.chord _ _ _ _ hx.pos hy.pos hx.paired hy.paired⟩
  obtain ⟨_, hu⟩ := hx.pos
  obtain ⟨_, hv⟩ := hy.pos
  exact ⟨_, fun j i p => ((hu j i p).mono le_rfl (le_max_left ..)).chord
    ((hv j i p).mono le_rfl (le_max_right ..)) _⟩

lemma Active.run (hx : Active c x) (Y : Wire R) (e : ∀ k, X k ≃+ Y k) :
    Active c (X := Y) (fun j i p => run (e (R.k i)).toEquiv (x j i p)) := by
  refine ⟨?_, c.run _ _ _ e hx.pos hx.paired⟩
  obtain ⟨_, hu⟩ := hx.pos
  exact ⟨_, fun j i p => (hu j i p).run _⟩

/-! ## Flow by chords -/

omit [StateSpace.Facts] in
lemma chord_bound {Z : Type*} [MetricSpace Z] [Space Z] [CompleteSpace Z]
    (r : Ray Z) (a x : Z) (s v : ℝ≥0) (t : I)
    (h : (s : ℝ) = t * (v : ℝ)) :
    dist (r.flow s x) (CAT.chord x (r.flow v a) t) ≤ t * dist x a := by
  have e : CAT.chord x (r.flow v x) t = r.flow s x := by
    apply r.eq_flow
    · rw [dist_comm, dist_chord_left, Ray.dist_flow, h, mul_assoc]
    · apply (r.bus_chord ..).trans
      rw [Ray.bus_flow, h]
      exact le_of_eq (by ring)
  rw [← e]
  exact (dist_chord_tip ..).trans
    (mul_le_mul_of_nonneg_left (r.dist_flow_le ..) t.2.1)

omit [StateSpace.Facts] in
lemma tiny (C : ℝ) (s : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : I) (v : ℝ≥0), (s : ℝ) = t * (v : ℝ) ∧ (t : ℝ) ^ 2 * C ≤ ε := by
  have : ∀ᶠ x : ℝ in 𝓝 0, x ^ 2 * C < ε :=
    (continuousAt_id.pow 2 |>.mul_const C).eventually (gt_mem_nhds (by simpa))
  obtain ⟨t, ⟨ht, h1⟩, hp⟩ := ((this.and (gt_mem_nhds zero_lt_one)).filter_mono
    nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), _).exists
  change 0 < t at hp
  exact ⟨⟨t, hp.le, le_of_lt h1⟩, ⟨s / t, by positivity⟩, (mul_div_cancel₀ _ hp.ne').symm, ht.le⟩

lemma cold_bound (X : Wire R) (u : ℝ) :
    ∃ C : ℝ, ∀ᶠ i in R.U, ∀ (A : StateSpace) (x : A (X.lab i)), Caps 0 u x →
      R.weight i * dist x (A.anchor _ 0) ^ 2 ≤ C := by
  obtain ⟨D, hD⟩ := X.narrow
  use u ^ 2 * D
  filter_upwards [hD] with i hi
  intro A x hx
  have hu := hx.ordered
  have hw := R.nonneg i
  have e : R.weight i * width (X.lab i) ≤ D := hi
  linear_combination R.weight i * hx.dist_lower +
    R.weight i * u * Upper.length_le hx.upper + u ^ 2 * e

omit [StateSpace.Facts] in
lemma triangle {x y z : X.Family L.Phase} {ε : ℝ}
    (h : Close x y (ε / 4)) (g : Close y z (ε / 4)) : Close x z ε := by
  intro j
  filter_upwards [h j, g j] with i h g
  intro p
  have := pow_le_pow_left₀ dist_nonneg (dist_triangle (x j i p) (y j i p) (z j i p)) 2
  have hw := R.nonneg i
  linear_combination R.weight i * this + 2 * h p + 2 * g p +
    R.weight i * sq_nonneg (dist (x j i p) (y j i p) - dist (y j i p) (z j i p))

lemma Active.flow (hx : Active c x)
    (r : ∀ j i, Ray ((R.arena j i) (X.lab i)))
    (hr : ∀ v, Active c (X := X) (fun j i _ =>
      (r j i).flow v ((R.arena j i).anchor _ 0)))
    (s : ℝ≥0) {y : X.Family L.Phase} (hy : Positive y)
    (he : ∀ ε : ℝ, 0 < ε → Close y (fun j i p => (r j i).flow s (x j i p)) ε) :
    Active c y := by
  refine ⟨hy, c.approx _ _ hy ?_⟩
  intro ε hε
  have he' : 0 < ε / 4 := by positivity
  obtain ⟨u, hu⟩ := hx.pos
  obtain ⟨C, hc⟩ := cold_bound X u
  obtain ⟨t, v, hm, ht⟩ := tiny C s he'
  have hp := hx.chord (hr v) t
  refine ⟨_, hp.pos, hp.paired, triangle (L := L) (he _ he') ?_⟩
  intro j
  filter_upwards [hc] with i hc
  intro p
  have e := pow_le_pow_left₀ dist_nonneg
    (chord_bound (r j i) ((R.arena j i).anchor _ 0) (x j i p) s v t hm) 2
  apply le_trans _ ht
  have hw := R.nonneg i
  linear_combination R.weight i * e + (t : ℝ) ^ 2 * hc _ _ (hu j i p)

/-! ## Relevance -/

def raiseBy {A : Type} (x : X.Family A) (s : ℝ) : X.Family A :=
  fun j i p => (R.arena j i).shift (x j i p) s

def Relevant (c : Calibration R L) {X : Wire R} (x : X.Family L.Phase) : Prop :=
  ∀ᶠ s : ℝ in atTop, Active c (raiseBy x s)

lemma Active.relevant (hx : Active c x) : Relevant c x := by
  filter_upwards [eventually_ge_atTop 0] with s hs
  refine hx.flow (fun j i => ((R.arena j i).anchorLine _).pos) ?_ s.toNNReal ?_ ?_
  · intro v
    simp_rw [← Line.shift_pos, ← StateSpace.shift_def, StateSpace.shift_anchor, zero_add]
    exact active_anchor c X v.coe_nonneg
  · obtain ⟨_, hu⟩ := hx.pos
    exact ⟨_, fun j i p => ((hu j i p).shift s).mono (by simpa) le_rfl⟩
  · intro ε hε j
    filter_upwards with i p
    rw [← Line.shift_pos, ← StateSpace.shift_def]
    rw [Real.coe_toNNReal _ hs, raiseBy, dist_self]
    simpa using hε.le

lemma relevant_anchor (c : Calibration R L) (X : Wire R) (t : ℝ) :
    Relevant c (X := X) (fun j i _ => (R.arena j i).anchor _ t) := by
  filter_upwards [eventually_ge_atTop (-t)] with s hs
  unfold raiseBy
  simp only [shift_anchor]
  exact active_anchor c X (by linarith)

omit [StateSpace.Facts] in
lemma relevant_raise (s : ℝ) :
    Relevant c (raiseBy x s) ↔ Relevant c x := by
  unfold Relevant raiseBy
  simp_rw [shift_shift, add_comm s]
  conv_rhs => rw [← map_add_atTop_eq s, eventually_map]

lemma Relevant.pack {y : Y.Family L.Phase} (hx : Relevant c x) (hy : Relevant c y) :
    Relevant c (X := X.prod Y) (fun j i p => (Wiring.pack (x j i p) (y j i p))) := by
  filter_upwards [hx, hy] with s hx hy
  unfold raiseBy
  convert hx.pack hy using 1
  ext j i p
  exact StateSpace.shift_pack ..

lemma Relevant.run (hx : Relevant c x) (Y : Wire R) (e : ∀ k, X k ≃+ Y k) :
    Relevant c (X := Y) (fun j i p => run (e (R.k i)).toEquiv (x j i p)) := by
  filter_upwards [hx] with s hx
  unfold raiseBy
  simp only [← StateSpace.run_shift]
  exact hx.run Y e

/-! ## Phase uniformity -/

variable {a : X.States (Prod.fst (β := ι → L.Phase))}

lemma samples_raise (ha : Samples x a) (s : ℝ) :
    Samples (raiseBy x s) (fun p => LimitState.shift (a p) s) :=
  fun j p => (ha j p).shift s

omit [StateSpace.Facts] in
lemma tags {A : Type} {P : ι → A → Prop} {F : Filter ι}
    (h : ∀ p : ι → A, ∀ᶠ i in F, P i (p i)) :
    ∀ᶠ i in F, ∀ a, P i a := by
  rcases isEmpty_or_nonempty A with hemp | _
  · exact .of_forall fun _ a => (hemp.false a).elim
  have claim (i : ι) : ∃ a : A, P i a → ∀ b, P i b := by
    by_cases g : ∀ b, P i b
    · exact ⟨Classical.ofNonempty, fun _ => g⟩
    obtain ⟨a, ha⟩ := not_forall.mp g
    exact ⟨a, fun h => (ha h).elim⟩
  choose p hp using claim
  exact (h p).mono hp

lemma small_displacement {y : X.Family L.Phase}
    (hx : Samples x a) (hy : Samples y a) (j : J) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in R.U, ∀ p, R.weight i * displacement id (x j i p) (y j i p) ^ 2 ≤ ε := by
  apply tags
  intro p
  obtain ⟨l, u, hl, hu⟩ := (hx j p).live.bounded.pair (hy j p).live.bounded
  have e : R.eval (fun i => defect id (x j i (p i)) (y j i (p i))) = 0 :=
    ((hy j p).equivalent (hx j p)).le
  have e' : R.eval (fun i =>
      2 * (u-l) * defect id (x j i (p i)) (y j i (p i))) = 0 := by
    rw [R.eval_const_mul, e, mul_zero]
  filter_upwards [hl, hu, (R.eval_eq_zero_iff.mp e').eventually (gt_mem_nhds hε)]
    with i hl hu he
  apply le_trans _ (le_of_lt he)
  exact mul_le_mul_of_nonneg_left
    (displacement_sq_le id hl.lower hu.upper hl.ordered) (R.nonneg i)

lemma close_samples {y : X.Family L.Phase}
    (hx : Samples x a) (hy : Samples y a) {ε : ℝ} (hε : 0 < ε) :
    Close x y ε := by
  intro j
  have e : 0 < ε / 9 := by positivity
  filter_upwards [small_displacement hx hy j e, small_displacement hy hx j e] with i hi gi
  intro p
  have h := pow_le_pow_left₀ dist_nonneg
    (dist_le_displacement (x j i p) (y j i p)) 2
  have w := R.nonneg i
  linear_combination R.weight i * h + 6 * hi p + 3 * gi p +
    2 * R.weight i *
      sq_nonneg (displacement id (x j i p) (y j i p) - displacement id (y j i p) (x j i p))

lemma Relevant.change (hx : Relevant c x) {y : X.Family L.Phase} {l u : ℝ}
    (hy : ∀ j i p, Caps l u (y j i p))
    (hxa : Samples x a) (hya : Samples y a) :
    Relevant c y := by
  filter_upwards [hx, eventually_ge_atTop (-l)] with s h hs
  have hp : Positive (raiseBy y s) :=
    ⟨_, fun j i p => ((hy j i p).shift s).mono (by linarith) le_rfl⟩
  exact ⟨hp, c.approx _ _ hp fun _ hε =>
    ⟨_, h.pos, h.paired,
      close_samples (samples_raise hya s) (samples_raise hxa s) hε⟩⟩

/-! ## Grade -/

abbrev Chart (X Q K : Wire R) := ∀ k, X k ≃+ Q k × K k

def Chart.atI (e : Chart X Q K) (i : ι) : X.lab i ≃ Q.lab i × K.lab i :=
  (e (R.k i)).toEquiv

omit [StateSpace.Facts] in
lemma Chart.tile (e : Chart X Q K) : Tile e.atI :=
  fun _ => GoodChart.of_addEquiv _

def Chart.quot (e : Chart X Q K) {A : Type}
    (x : X.Family A) : Q.Family A :=
  fun j i p => gradeQuotient (e.atI i) (x j i p)

def Chart.ker (e : Chart X Q K) {A : Type}
    (x : X.Family A) : K.Family A :=
  fun j i p => gradeKernel (e.atI i) (x j i p)

/-- The flow to the quotient end sends cold to an active reference pair. -/
lemma active_raise_anchor (c : Calibration R L) (Q K : Wire R) (v : ℝ≥0) :
    Active c (X := Q.prod K) (fun j i _ =>
      StateSpace.raise v ((R.arena j i).anchor (Q.lab i × K.lab i) 0)) := by
  simp only [anchor_prod, raise_pack, shift_anchor, zero_add]
  exact (active_anchor c Q v.coe_nonneg).pack (active_anchor c K le_rfl)

/-- Extraction from the split product. -/
lemma split_relevant (t : ℝ)
    {q : Q.Family L.Phase} {k : K.Family L.Phase}
    (hq : Positive (raiseBy q t)) (hk : Positive k)
    (ha : Active c (X := Q.prod K) (fun j i p => (Wiring.pack (raiseBy q t j i p) (k j i p)))) :
    Relevant c q ∧ Relevant c k := by
  obtain ⟨h, g⟩ := (c.tensor _ _ _ _ hq hk).1 ha.paired
  rw [← relevant_raise t]
  exact ⟨Active.relevant ⟨hq, h⟩, Active.relevant ⟨hk, g⟩⟩

lemma Active.grade (hx : Active c x) (ha : Samples x a) (e : Chart X Q K) :
    Relevant c (e.quot x) ∧ Relevant c (e.ker x) := by
  obtain ⟨u, hu⟩ := hx.pos
  let t : ℝ≥0 := u.toNNReal
  have ht : u - 0 ≤ (t : ℝ) := by simp [t, Real.coe_toNNReal']
  have hq (j i p) : Caps 0 (u + t) (raiseBy (e.quot x) t j i p) :=
    (((hu j i p).gradeQuotient (e.tile i)).shift _).mono (by simp) le_rfl
  have hk (j i p) : Caps 0 (u + t) (e.ker x j i p) :=
    ((hu j i p).gradeKernel (e.tile i)).mono le_rfl (le_add_of_nonneg_right t.coe_nonneg)
  refine split_relevant t ⟨_, hq⟩ ⟨_, hk⟩ ?_
  refine (hx.run (Q.prod K) e).flow
    (fun j i => (R.arena j i).readRay Prod.fst) (active_raise_anchor c Q K)
    t ⟨_, fun j i p => (hq j i p).pack (hk j i p)⟩ ?_
  intro ε hε j
  filter_upwards [small_displacement ha ha j (show 0 < ε / 36 by positivity)] with i hi
  intro p
  rw [dist_comm]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
    (separation (e.tile i) (hu j i p) ht) _) (R.nonneg i)).trans ?_
  linear_combination 36 * hi p

lemma Relevant.grade (hx : Relevant c x) (ha : Samples x a) (e : Chart X Q K) :
    Relevant c (e.quot x) ∧ Relevant c (e.ker x) := by
  obtain ⟨s, hs⟩ := Eventually.exists hx
  have h := hs.grade (samples_raise ha s) e
  have hq : e.quot (raiseBy x s) = raiseBy (e.quot x) s := by
    funext j i p; exact gradeQuotient_shift ..
  have hk : e.ker (raiseBy x s) = raiseBy (e.ker x) s := by
    funext j i p; exact gradeKernel_shift ..
  rwa [hq, hk, relevant_raise, relevant_raise] at h

/-- Families realized by relevant samples. -/
def boundary (c : Calibration R L) : PP R (L.Tests J) Prod.fst where
  Related _ a := ∃ x, Relevant c x ∧ Samples x a
  anchor X t := ⟨_, relevant_anchor c X t, fun _ _ => StateFamily.represents_anchor _ _ _⟩
  shift := by
    rintro X a ⟨x, hx, ha⟩ s
    exact ⟨_, (relevant_raise s).2 hx, samples_raise ha s⟩
  pack := by
    rintro X Y a b ⟨x, hx, ha⟩ ⟨y, hy, hb⟩
    exact ⟨_, hx.pack hy, fun j p => (ha j p).pack (hb j p)⟩
  gradeQuotient := by
    rintro X a ⟨x, hx, ha⟩ Q K (e : Chart X Q K)
    exact ⟨_, (hx.grade ha e).1, fun j p => (ha j p).gradeQuotient e.tile⟩
  gradeKernel := by
    rintro X a ⟨x, hx, ha⟩ Q K (e : Chart X Q K)
    exact ⟨_, (hx.grade ha e).2, fun j p => (ha j p).gradeKernel e.tile⟩

end

end OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Proof

end

-- OAI.NumberTheory.Transcendence.Schanuel.Specialization.Interpolation
section

/-!
# Specialization at the center of a disc

For an interpolating family stable under rapidly decaying parameter changes, a relation on the
sampling sets passes to the center. A diagonal argument converts stability along sequences
into the uniform radius bound needed for specialization.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Filter Growth DiskDiagram

variable {ι : Type}

abbrev phase (L : Lens ι) (q : ι → L.Phase) : ι → ClosedUnitDisc :=
  fun i => ⟨L.sample i (q i), L.mem i (q i)⟩

def RapidDecay (U : Ultrafilter ι) (L : Lens ι) (z : ι → ClosedUnitDisc) : Prop :=
  ∀ C, ∀ᶠ i in U, ‖(z i : ℂ)‖ ≤ L.tiny i C

private lemma by_diagonal {U : Ultrafilter ι} {L : Lens ι}
    [CAT.UL.Free U] (p : ι → ClosedUnitDisc → Prop)
    (h : ∀ z, RapidDecay U L z → ∀ᶠ i in U, p i (z i)) :
    ∃ C, ∀ᶠ i in U, ∀ z : ClosedUnitDisc, ‖(z : ℂ)‖ ≤ L.tiny i C → p i z := by
  by_contra hn
  have bad (n : ℕ) : ∀ᶠ i in U, ∃ z : ClosedUnitDisc, ‖(z : ℂ)‖ ≤ L.tiny i n ∧ ¬p i z := by
    filter_upwards [Ultrafilter.eventually_not.mpr (not_exists.mp hn n)] with i hi
    obtain ⟨z, hz⟩ := not_forall.mp hi
    exact ⟨z, Classical.not_imp.mp hz⟩
  obtain ⟨n, hn', hbad⟩ := CAT.UL.diagonal bad
  obtain ⟨z, hz⟩ := hbad.choice
  have hz' : RapidDecay U L z := fun C => by
    filter_upwards [hz, (tendsto_natCast_atTop_atTop.comp hn').eventually
      (eventually_ge_atTop C)] with i hi hi'
    exact hi.1.trans (L.anti i hi')
  obtain ⟨_, ha, hb⟩ := (hz.and (h z hz')).exists
  exact ha.2 hb

variable [StateSpace.Facts] {J : Type} {R : DiagramScale ι J} {L : Lens ι}

lemma specialize_discs
    (free : ∃ n : ι → ℕ, Tendsto n R.U atTop)
    (s : SampleRelation R L) (X : Wire R)
    (d : ∀ j, (ι → ClosedUnitDisc) → LimitState (R.batch j) X.lab)
    (hdisc : ∀ j, Disc (d j))
    (steady : ∀ j z, RapidDecay R.U L z → d j z = d j 0)
    (h : s.boundary.Related X (fun p => d p.1 (phase L p.2))) :
    s.center.Related X (fun j => d j 0) := by
  let : CAT.UL.Free R.U := ⟨free⟩
  choose f hol cap showD using hdisc
  refine s.specialize h f ⟨hol, ⟨_, _, cap⟩, ?_⟩
    (fun j q => showD j (phase L q)) _ (fun j => showD j 0)
  intro j ε hε
  obtain ⟨C, hC⟩ := by_diagonal (U := R.U) (L := L)
    (fun i z => R.weight i * dist (f j i z) (f j i 0) ^ 2 ≤ ε)
    (fun z hz => by
      have he := (showD j z).sq_eq (showD j 0)
      rw [steady j z hz, LimitState.sq_self] at he
      exact (R.eval_eq_zero_iff.mp he).eventually (ge_mem_nhds hε))
  exact ⟨C, hC.mono fun i hi z hz => hi ⟨z, hz⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel.Specialization

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Center
section

/-!
# Measuring a calibrated diagram at the center

We construct a boundary relation and a center relation for each calibration.
-/

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Proof

noncomputable section

open Filter Topology
open StateSpace Circuit CAT Growth

variable {ι J : Type} {R : DiagramScale ι J} {L : Lens ι}
  {c : Calibration R L} {X Y Q K : Wire R}

structure Test (c : Calibration R L) {X : Wire R} (d : X.Family ℂ) : Prop
    extends Spot L d where
  rel : Relevant c (sample L d)

variable [StateSpace.Facts] {d : X.Family ℂ}

/-! ## Test disk calculus -/

lemma Test.shift (hd : Test c d) (s : ℝ) : Test c (raiseBy d s) where
  hol j i := (hd.hol j i).map ((R.arena j i).wMap_shift s)
  bounded := by
    obtain ⟨_, _, h⟩ := hd.bounded
    exact ⟨_, _, fun j i z hz => (h j i z hz).shift s⟩
  center := by
    simp only [raiseBy, dist_shift_shift]
    exact hd.center
  rel := (relevant_raise s).mpr hd.rel

lemma Test.pos (hd : Test c d) :
    ∀ᶠ s in atTop, Spot.Pos (raiseBy d s) := by
  obtain ⟨l, _, h⟩ := hd.bounded
  filter_upwards [eventually_ge_atTop (-l)] with s hs
  exact ⟨_, fun j i z hz => ((h j i z hz).shift s).mono (by linarith) le_rfl⟩

lemma Test.dist {d' : X.Family ℂ} (hd : Test c d) (hd' : Test c d') (j j' : J) :
    R.eval (fun i => dist (d j i 0) (d' j i 0) ^ 2) =
      R.eval (fun i => dist (d j' i 0) (d' j' i 0) ^ 2) := by
  obtain ⟨s, p, p', h, h'⟩ :=
    (hd.pos.and (hd'.pos.and (Eventually.and hd.rel hd'.rel))).exists
  simpa only [raiseBy, StateSpace.dist_shift_shift] using
    c.test X _ _ (hd.shift s).toSpot (hd'.shift s).toSpot p p' h.paired h'.paired j j'

lemma test_anchor (c : Calibration R L) (X : Wire R) (t : ℝ) :
    Test c (X := X) (fun j i _ => (R.arena j i).anchor _ t) where
  hol _ _ := WHolo.const ..
  bounded := ⟨_, _, fun _ _ _ _ => caps_anchor _ le_rfl le_rfl⟩
  center := fun _ _ h => ⟨0, .of_forall fun _ _ _ _ => by simpa using h.le⟩
  rel := relevant_anchor ..

lemma Test.run (hd : Test c d) (Y : Wire R) (f : ∀ k, X k ≃+ Y k) :
    Test c (X := Y) (fun j i z => run (f (R.k i)).toEquiv (d j i z)) where
  hol j i := (hd.hol j i).map (PreservesInterpolation.wMap_run _)
  bounded := by
    obtain ⟨_, _, h⟩ := hd.bounded
    exact ⟨_, _, fun j i z hz => (h j i z hz).run _⟩
  center := by simpa only [dist_run] using hd.center
  rel := hd.rel.run Y f

lemma Test.pack {d' : Y.Family ℂ} (hd : Test c d) (hd' : Test c d') :
    Test c (X := X.prod Y) (fun j i z => (Wiring.pack (d j i z) (d' j i z))) where
  hol j i := (hd.hol j i).map₂ (hd'.hol j i) PreservesInterpolation.wMap_pack
  bounded := by
    obtain ⟨_, _, h⟩ := hd.bounded
    obtain ⟨_, _, h'⟩ := hd'.bounded
    exact ⟨_, _, fun j i z hz =>
      ((h j i z hz).mono (min_le_left ..) (le_max_left ..)).pack
        ((h' j i z hz).mono (min_le_right ..) (le_max_right ..))⟩
  center j ε hε := by
    obtain ⟨C, h⟩ := hd.center j _ (half_pos hε)
    obtain ⟨C', h'⟩ := hd'.center j _ (half_pos hε)
    refine ⟨max C C', ?_⟩
    filter_upwards [h, h'] with i hi hi'
    intro z hz hn
    rw [sq_pack, mul_add]
    exact (add_le_add (hi _ hz (hn.trans (L.anti i (le_max_left ..))))
      (hi' _ hz (hn.trans (L.anti i (le_max_right ..))))).trans_eq (add_halves _)
  rel := hd.rel.pack hd'.rel

/-! ## Reading a length -/

section

variable {A : StateSpace} {U V : Type} [Alphabet U] [Alphabet V]

-- The grade component on axis 1.
def left (x : A (U × V)) : A U := gradeQuotient (Equiv.refl _) x

lemma read_lower (x : A (U × V)) (l t : ℝ) :
    2 * t * (l * width U - A.length (left x)) + t ^ 2 * width U ≤
      dist ((Wiring.pack (A.anchor U (l + t)) (A.anchor V l))) x ^ 2 := by
  apply le_trans _ (pow_le_pow_left₀ dist_nonneg (dist_gradeQuotient (Equiv.refl _) _ x) 2)
  have e : gradeQuotient (Equiv.refl _) ((Wiring.pack (A.anchor U (l + t)) (A.anchor V l))) =
      A.anchor U (l + t) := by
    convert gradeQuotient_pack (Equiv.refl _) (A.anchor U (l + t)) (A.anchor V l) using 2
    exact (run_id _).symm
  rw [e, ← A.shift_anchor, A.dist_shift_sq, A.length_anchor]
  unfold left
  linear_combination sq_nonneg
    (dist (A.anchor U l) (gradeQuotient (Equiv.refl _) x))

lemma read_upper (x : A (U × V)) (l : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    dist ((Wiring.pack (A.anchor U (l + t)) (A.anchor V l))) x ^ 2 ≤
      dist x (A.anchor _ l) ^ 2 +
        2 * t * (l * width U - A.length (left x)) + t ^ 2 * width U := by
  rw [left, gradeQuotient_length, dist_comm, ← A.shift_anchor, A.anchor_prod,
    sub_neg_eq_add, add_comm (l * _), ← A.length_anchor]
  exact dist_shift_left _ _ _ ht

end

lemma Test.left_le {p : (Q.prod K).Family ℂ} (hp : Test c p) (j j' : J) :
    StateFamily.length (B := R.batch j) (fun i => left (p j i 0)) ≤
      StateFamily.length (B := R.batch j') (fun i => left (p j' i 0)) := by
  obtain ⟨l, u, h⟩ := hp.bounded
  -- Uniform bound for squared distance to the anchor at l.
  obtain ⟨C, hC⟩ := cold_bound (Q.prod K) (u + -l)
  apply trim_le_iff.mpr
  intro ε hε
  obtain ⟨t, ht, hs⟩ : ∃ t : ℝ, 0 < t ∧ C + 1 < 2 * t * ε := by
    obtain ⟨t, ht⟩ := exists_gt (max 0 ((C + 1) / ε))
    obtain ⟨ht, hs⟩ := max_lt_iff.mp ht
    exact ⟨t / 2, by positivity, by linarith [(div_lt_iff₀ hε).mp hs]⟩
  have hdist := (trim_le_iff.mp (Test.dist ((test_anchor c Q (l + t)).pack
    (test_anchor c K l)) hp j' j).le) 1 zero_lt_one
  filter_upwards [hC, hdist] with i hC hd
  have hshift := (h j i 0 (by simp)).shift (-l)
  rw [add_neg_cancel] at hshift
  have hbd := hC _ _ hshift
  -- Unshift this bound.
  have e : (R.arena j i).anchor ((Q.prod K).lab i) 0 =
      (R.arena j i).shift ((R.arena j i).anchor _ l) (-l) := by simp
  rw [e, dist_shift_shift] at hbd
  have hw := R.nonneg i
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * t by positivity)
  linear_combination
    hs + hbd + hd + R.weight i * read_upper (p j i 0) l ht.le +
    R.weight i * read_lower (p j' i 0) l t

lemma Test.gradeQuotient {x : X.States id} (hd : Test c d)
    (h : ∀ j, StateFamily.Represents (fun i => d j i 0) (x j)) (e : Chart X Q K) (j j' : J) :
    (LimitState.gradeQuotient e.atI (x j)).length = (LimitState.gradeQuotient e.atI (x j')).length := by
  have g := hd.run (Q.prod K) e
  have agree (m : J) : StateFamily.length (B := R.batch m)
      (fun i => left (Circuit.run (e (R.k i)).toEquiv (d m i 0))) =
      (LimitState.gradeQuotient e.atI (x m)).length := by
    rw [← ((h m).gradeQuotient e.tile).length_eq]
    congr 1
    funext i
    change left (Circuit.run _ (d m i 0)) = StateSpace.gradeQuotient _ _
    unfold left StateSpace.gradeQuotient
    congr 2
    exact run_id _
  rw [← agree, ← agree]
  exact le_antisymm (g.left_le ..) (g.left_le ..)

/-! ## Transitivity on graded objects -/

abbrev Chart.q (e : Chart X Q K) (x : X.States id) : Q.States id :=
  fun j => LimitState.gradeQuotient e.atI (x j)

abbrev Chart.k (e : Chart X Q K) (x : X.States id) : K.States id :=
  fun j => LimitState.gradeKernel e.atI (x j)

variable {U V : Wire R}

def Chart.thenQ (e : Chart X Q K) (f : Chart Q U V) :
    Chart X U (V.prod K) :=
  fun n => (e n).trans (((f n).prodCongr (.refl _)).trans .prodAssoc)

def Chart.thenK (e : Chart X Q K) (f : Chart K U V) :
    Chart X (Q.prod U) V :=
  fun n => (e n).trans (((AddEquiv.refl _).prodCongr (f n)).trans AddEquiv.prodAssoc.symm)

lemma thenQ (e : Chart X Q K) (f : Chart Q U V) (x : X.States id) :
    f.q (e.q x) = (e.thenQ f).q x := by
  funext j
  unfold Chart.q
  apply eq_of_forall_le_iff
  intro z
  rw [LimitState.le_gradeQuotient f.tile, LimitState.map_gradeQuotient e.tile, LimitState.le_gradeQuotient (e.thenQ f).tile]
  rfl

lemma thenK (e : Chart X Q K) (f : Chart K U V) (x : X.States id) :
    f.k (e.k x) = (e.thenK f).k x := by
  funext j
  unfold Chart.k
  apply eq_of_forall_ge_iff
  intro z
  rw [LimitState.gradeKernel_le f.tile, LimitState.map_gradeKernel e.tile, LimitState.gradeKernel_le (e.thenK f).tile]
  rfl

abbrev blank (R : DiagramScale ι J) : Wire R where
  carrier _ := Unit
  narrow := ⟨0, .of_forall (by simp [width])⟩

def fullQ (X : Wire R) : Chart X X (blank R) := fun _ =>
  { toEquiv := allQ _
    map_add' := fun _ _ => rfl }

def fullK (X : Wire R) : Chart X (blank R) X := fun _ =>
  { toEquiv := allK _
    map_add' := fun _ _ => rfl }

lemma fullQ_id (x : X.States id) : (fullQ X).q x = x := by
  funext j
  apply eq_of_forall_le_iff
  intro z
  rw [Chart.q, LimitState.le_gradeQuotient (fullQ X).tile]
  exact LimitState.map_id_iff

lemma fullK_id (x : X.States id) : (fullK X).k x = x := by
  funext j
  apply eq_of_forall_ge_iff
  intro z
  rw [Chart.k, LimitState.gradeKernel_le (fullK X).tile]
  exact LimitState.map_id_iff

/-! ## Center relation -/

def Seed (c : Calibration R L) (X : Wire R) (x : X.States id) : Prop :=
  ∃ d : X.Family ℂ, Test c d ∧ ∀ j, StateFamily.Represents (fun i => d j i 0) (x j)

inductive Rel (c : Calibration R L) : (X : Wire R) → X.States id → Prop
  | seed {X : Wire R} {x} : Seed c X x → Rel c X x
  | quotient {X Q K : Wire R} {x} (e : Chart X Q K) : Rel c X x → Rel c Q (e.q x)
  | kernel {X Q K : Wire R} {x} (e : Chart X Q K) : Rel c X x → Rel c K (e.k x)

variable {x : X.States id} {y : Y.States id}

lemma Rel.shift (hx : Rel c X x) (s : ℝ) :
    Rel c X (fun j => LimitState.shift (x j) s) := by
  induction hx with
  | seed h =>
    obtain ⟨d, hd, h⟩ := h
    exact .seed ⟨_, hd.shift s, fun j => (h j).shift s⟩
  | quotient e _ ih =>
    simp only [Chart.q, ← LimitState.gradeQuotient_shift e.tile]
    exact .quotient e ih
  | kernel e _ ih =>
    simp only [Chart.k, ← LimitState.gradeKernel_shift e.tile]
    exact .kernel e ih

abbrev pair (x : X.States id) (y : Y.States id) : (X.prod Y).States id :=
  fun j => LimitState.pack (x j) (y j)

def zip (e : Chart X Q K) (f : Chart Y U V) :
    Chart (X.prod Y) (Q.prod U) (K.prod V) :=
  fun i => ((e i).prodCongr (f i)).trans (AddEquiv.prodProdProdComm ..)

lemma Rel.zipQ (h : Rel c (X.prod Y) (pair x y))
    (e : Chart X Q K) (f : Chart Y U V) :
    Rel c (Q.prod U) (pair (e.q x) (f.q y)) := by
  convert h.quotient (zip e f) using 1
  exact funext fun j => (LimitState.gradeQuotient_zip e.tile f.tile (x j) (y j)).symm

lemma Rel.zipK (h : Rel c (X.prod Y) (pair x y))
    (e : Chart X Q K) (f : Chart Y U V) :
    Rel c (K.prod V) (pair (e.k x) (f.k y)) := by
  convert h.kernel (zip e f) using 1
  exact funext fun j => (LimitState.gradeKernel_zip e.tile f.tile (x j) (y j)).symm

lemma Rel.pack (hx : Rel c X x) (hy : Rel c Y y) :
    Rel c (X.prod Y) (pair x y) := by
  induction hx with
  | @seed X x h =>
    induction hy with
    | seed h' =>
      obtain ⟨d, hd, h⟩ := h
      obtain ⟨d', hd', h'⟩ := h'
      exact .seed ⟨_, hd.pack hd', fun j => (h j).pack (h' j)⟩
    | quotient f _ ih =>
      simpa only [fullQ_id] using ih.zipQ (fullQ X) f
    | kernel f _ ih =>
      simpa only [fullK_id] using ih.zipK (fullK X) f
  | quotient e _ ih =>
    simpa only [fullQ_id] using ih.zipQ e (fullQ Y)
  | kernel e _ ih =>
    simpa only [fullK_id] using ih.zipK e (fullK Y)

/-! ## Matched length -/

def IsoLen (x : X.States id) : Prop :=
  ∀ j j', (x j).length = (x j').length

lemma split_length (e : Chart X Q K) (hx : IsoLen x) :
    IsoLen (e.q x) ↔ IsoLen (e.k x) := by
  have h (j j' : J) :
      (e.q x j).length + (e.k x j).length = (e.q x j').length + (e.k x j').length :=
    (LimitState.length_grade e.tile (x j)).trans ((hx j j').trans (LimitState.length_grade e.tile (x j')).symm)
  constructor <;> intro g j j'
  · specialize h j j'
    rw [g j j'] at h
    exact add_left_cancel h
  · specialize h j j'
    rw [g j j'] at h
    exact add_right_cancel h

def Matched (x : X.States id) : Prop :=
  ∀ {Q K : Wire R} (e : Chart X Q K), IsoLen (e.q x)

lemma Matched.self (h : Matched x) : IsoLen x := by
  rw [← fullQ_id x]
  exact h (fullQ X)

lemma Matched.kernel (h : Matched x) (e : Chart X Q K) : IsoLen (e.k x) :=
  (split_length e h.self).mp (h e)

lemma Rel.matched (hx : Rel c X x) : Matched x := by
  induction hx with
  | seed h =>
    obtain ⟨d, hd, h⟩ := h
    intro Q K e
    exact hd.gradeQuotient h e
  | quotient e _ ih =>
    intro Q K f
    rw [thenQ]
    exact ih _
  | kernel e _ ih =>
    intro Q K f
    rw [split_length f (ih.kernel e), thenK]
    exact ih.kernel _

/-! ## Sample correspondence -/

def center (c : Calibration R L) : Center R where
  Related := Rel c
  anchor X t := .seed ⟨_, test_anchor c X t, fun _ => StateFamily.represents_anchor ..⟩
  shift := Rel.shift
  pack hx hy := hx.pack hy
  gradeQuotient hx _ _ e := .quotient e hx
  gradeKernel hx _ _ e := .kernel e hx
  length_eq h := Matched.self h.matched

def sampleRelation (c : Calibration R L) : SampleRelation R L where
  boundary := boundary c
  center := center c
  specialize ha d hd hs _ hb := by
    obtain ⟨_, hx, ha⟩ := ha
    obtain ⟨_, _, h⟩ := hd.bounded
    exact Rel.seed ⟨d, ⟨hd, hx.change (fun j i p => h j i _ (L.mem i p)) ha hs⟩, hb⟩

end

end OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Proof

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram

open Proof

theorem SampleCorrespondence.of_estimates : SampleCorrespondence where
  provides _ _ c :=
    ⟨sampleRelation c, fun _ x _ hpos hpair hs => ⟨x, Active.relevant ⟨hpos, hpair⟩, hs⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram

end

-- OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Bound
section

/-!
# Packing bound for arithmetic moment states

`PackingBound` rules out a simultaneous strict length inequality at every sample point. It
compares each state restricted to the arithmetic plane with its evaluation at zero, assuming
the transported states are related at the center.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.MomentPacking

open Growth Growth.LimitState Filter Places PolyAction ArithmeticPlane Kummer DiskDiagram
open scoped Matrix Alphabet

class PackingBound : Prop where
  clash [StateSpace.Facts] {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      {K : IntermediateField ℚ ℂ} {y z : Option I → K} {U : Ultrafilter ℕ}
      (P : ApproxData J y z U) (d : ℕ) {R : DiagramScale ι (Mon J d)}
      (ht : Tendsto R.k R.U U)
      (hw : ∀ᶠ i in R.U, R.weight i = (Real.log (P.k (R.k i)))⁻¹)
      {b : ℕ → ℕ} (B : Bandwidth R b) (S : Center R)
      (σ : Mon J d → ι → Arch)
      (mem : ∀ v, ∀ᶠ i in R.U, σ v i ∈ P.packet (R.k i) (samplePoints J d v))
      (s : Mon J d → ι → ℤ_[2]ˣ)
      (x : (B.wire (Mon (Option I) d)).States id)
      (band : ∀ v, Band 0 1 (x v))
      (rel : S.Related (B.wire (Mon (Option I) d)) (fun v => relabel
        (fun i => (Specialization.returning _ (momentTransport d (χ (σ v i)) (s v i)
          (P.b (R.k i) (σ v i)))).toEquiv) (x v)))
      (gap : ∀ v,
        let y := forward (fun i =>
          ⇑(ComplexDigits.iAct (b (R.k i)) (momentMap d (P.p (R.k i) : ℤ) (P.W (R.k i)))ᵀ)) 1 (x v)
        length y < Fintype.card (Mon J d) *
          length (forward (fun i => ⇑(ComplexDigits.iAct (b (R.k i)) (evalColumn d 0)ᵀ)) 1 y)) :
    False

end OAI.NumberTheory.Transcendence.Schanuel.MomentPacking

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Maps
section

/-!
# Diagram instructions along reference maps
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram

open StateSpace Growth

variable [StateSpace.Facts] {ι J : Type} {R : DiagramScale ι J} {X Y : Wire R}

namespace PP

variable {P : Type} {slot : P → J} (g : PP R P slot) {x : X.States slot} {y : Y.States slot}

theorem relabel (hx : g.Related X x) (Y : Wire R) (e : ∀ k, X k ≃+ Y k) :
    g.Related Y (fun p => LimitState.relabel (fun i => (e (R.k i)).toEquiv) (x p)) := by
  let K : Wire R := {
    carrier := fun _ => Unit
    narrow := ⟨0, .of_forall (by simp [width])⟩
  }
  let d (k) : X k ≃+ Y k × K k := (e k).trans { toEquiv := allQ _, map_add' := fun _ _ => rfl }
  convert g.gradeQuotient hx Y K d using 1
  funext p
  refine eq_of_forall_le_iff fun a => ?_
  have tile : Tile (fun i => (d (R.k i)).toEquiv) := fun _ => GoodChart.of_addEquiv _
  rw [LimitState.le_relabel (.addEquiv _), LimitState.le_gradeQuotient tile]
  rfl

private def mix {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) : X × Y ≃+ Y × X where
  toEquiv := mixQuot f
  map_add' := by intro _ _; ext <;> simp [add_add_add_comm]

theorem graphQuotient (hx : g.Related X x) (hy : g.Related Y y) (f : ∀ k, X k →+ Y k) :
    g.Related Y (fun p => LimitState.graphQuotient (fun i => f (R.k i)) (x p) (y p)) := by
  simp only [LimitState.graphQuotient_def]
  exact g.gradeQuotient (g.relabel (g.pack hx hy) (Y.prod X) (fun k => mix (f k))) Y X (fun _ => .refl _)

theorem graphKernel (hx : g.Related X x) (hy : g.Related Y y) (f : ∀ k, X k →+ Y k) :
    g.Related X (fun p => LimitState.graphKernel (fun i => f (R.k i)) (x p) (y p)) := by
  simp only [LimitState.graphKernel_def]
  exact g.gradeKernel (g.relabel (g.pack hx hy) (Y.prod X) (fun k => mix (f k))) Y X (fun _ => .refl _)

theorem forward (hx : g.Related X x) (Y : Wire R) (f : ∀ k, X k →+ Y k) (u : ℝ) :
    g.Related Y (fun p => LimitState.forward (fun i => f (R.k i)) u (x p)) := by
  simp only [LimitState.forward_def]
  exact g.graphQuotient hx (g.anchor Y u) f

theorem back (hy : g.Related Y y) (X : Wire R) (f : ∀ k, X k →+ Y k) (l : ℝ) :
    g.Related X (fun p => LimitState.back (fun i => f (R.k i)) l (y p)) := by
  simp only [LimitState.back_def]
  exact g.graphKernel (g.anchor X l) hy f

end PP

namespace Center
variable (g : Center R) {x : X.States id} {y : Y.States id}
  (hx : g.Related X x) (hy : g.Related Y y) (f : ∀ k, X k →+ Y k) (j j' : J)
include hx hy

theorem defect_eq :
    LimitState.defect (fun i => f (R.k i)) (x j) (y j) = LimitState.defect (fun i => f (R.k i)) (x j') (y j') := by
  rw [LimitState.defect_via_graphQuotient, LimitState.defect_via_graphQuotient]
  · exact g.D_eq hy (g.graphQuotient hx hy f) j j'
  all_goals exact .of_additive (fun _ => map_add _)

theorem map_iff :
    LimitState.Map (fun i => f (R.k i)) (x j) (y j) ↔ LimitState.Map (fun i => f (R.k i)) (x j') (y j') := by
  rw [LimitState.map_iff, LimitState.map_iff, g.defect_eq hx hy f j j']
  all_goals exact .of_additive (fun _ => map_add _)

end Center

end OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Specialization.Gluing
section

/-!
# Gluing families of related states

Suppose a family has a common lower bound and maps to and from finitely many related families.
If the sum of the composites on labels is the identity, the original family is related as
well. The proof builds lower approximations indexed by incomplete sums.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open DiskDiagram Growth

variable {ι J : Type} {R : DiagramScale ι J} {P : Type} {slot : P → J} [StateSpace.Facts]

/-- The pieces map both ways to the target, and the composite sum
through the pieces is identity on labels. Then if all the pieces
are PP-related and the target is bounded below by some anchor,
it is also PP-related. -/
lemma reassemble {D : Type} [Fintype D]
    (g : PP R P slot) (X : Wire R) (x : X.States slot)
    (l : ℝ) (lower : ∀ p, LimitState.anchor _ _ l ≤ x p)
    (Y : D → Wire R) (y : ∀ d, (Y d).States slot)
    (related : ∀ d, g.Related (Y d) (y d))
    (toPiece : ∀ d k, X k →+ Y d k)
    (toPiece_map : ∀ d p, LimitState.Map (fun i t => toPiece d (R.k i) t) (x p) (y d p))
    (fromPiece : ∀ d k, Y d k →+ X k)
    (fromPiece_map : ∀ d p, LimitState.Map (fun i t => fromPiece d (R.k i) t) (y d p) (x p))
    (split : ∀ k t, ∑ d, fromPiece d k (toPiece d k t) = t) :
    g.Related X x := by
  classical
  -- For each set of pieces make a PP approximation from below that
  -- also maps to the target along the corresponding incomplete sum.
  have approx (s : Finset D) :
      ∃ a : X.States slot, g.Related X a ∧ ∀ p, a p ≤ x p ∧ LimitState.Map
        (fun i t => ∑ d ∈ s, fromPiece d (R.k i) (toPiece d (R.k i) t))
        (a p) (x p) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, g.anchor X l, fun p => ⟨lower p, by simp⟩⟩
    | @insert d s h ih =>
      obtain ⟨a, ha, ha'⟩ := ih
      refine ⟨_, g.sup (g.back (related d) X (toPiece d) l) ha, fun p =>
        ⟨sup_le ((toPiece_map d p).back_le (lower p)) (ha' p).1, ?_⟩⟩
      simp only [Finset.sum_insert h]
      have h1 := (fromPiece_map d p).comp (LimitState.map_back (toPiece_map d p).quasi l _)
      exact (h1.mono_left le_sup_left).add ((ha' p).2.mono_left le_sup_right)
  obtain ⟨a, ha, ha'⟩ := approx Finset.univ
  have he : a = x := funext fun p => le_antisymm (ha' p).1 <|
    LimitState.le_of_map_id <| (ha' p).2.congr fun i t => split _ _
  exact he ▸ ha

end OAI.NumberTheory.Transcendence.Schanuel.Specialization

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.JetBound.Length
section

/-!
# From the degree bound to a length bound

A strict embedding identifies the measurement of a profile with that of the pullback.
Applying this identity to the profiles in a certificate gives a strict length bound per
row.
-/

noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Growth Matrix MovingFlags ArithmeticPlane MomentPacking
open scoped Alphabet

variable [StateSpace.Facts]

section

variable {D : Type} {B : ScaledFamily D}
    {k s : LogScale B.U} {N R m : ℕ} {η : ℝ}
    (F : Measurement B k s N R η)

lemma pay_rate (h : 0 ≤ η) (hm : m ≤ N) :
    Rate η N m F.a where
  base := F.a_zero
  mono i j hij hj := by
    rw [← sub_nonneg, ← Finset.sum_Ico_sub F.a hij]
    exact Finset.sum_nonneg fun _ h' =>
      h.trans (F.inc _ ((Finset.mem_Ico.mp h').2.trans_le hj)).1
  pay := by
    calc
      _ = ∑ _ ∈ Finset.range m, η := by simp [mul_comm]
      _ ≤ ∑ l ∈ Finset.range m, (F.a (l + 1) - F.a l) :=
        Finset.sum_le_sum fun l hl => (F.inc _ ((Finset.mem_range.mp hl).trans_le hm)).1
      _ = _ := by rw [Finset.sum_range_sub, F.a_zero, sub_zero]

variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

lemma lt_wire {V : Profile B.U L} {T : Profile B.U Unit}
    (hV : V.Tame k s N) (hT : T.Tame k s N)
    (h : V.degreeSum F.a < Fintype.card L * T.degreeSum F.a) :
    (F.x V).length < Fintype.card L * (F.x T).length := by
  rw [F.length hV, F.length hT, ← map_natCast (algebraMap ℝ (RealGerm B.U)) (Fintype.card L), ← map_mul]
  apply algebraMap_strictMono
  rw [Fintype.card_unit, Nat.cast_one, mul_one]
  linarith only [h]

/-- Read a profile certificate in the measurement. -/
lemma Certificate.length_lt
    {X : Profile B.U I}
    {M : D → Matrix I L ℤ} {e : D → Matrix L Unit ℤ}
    (cert : Certificate k s N m η X (matrixGerm B.U M) (matrixGerm B.U e))
    (hη : 0 ≤ η) (hm : m ≤ N)
    (hX : X.Tame k s N) :
    let y := LimitState.forward (fun i => ComplexDigits.iAct _ (M i)ᵀ) 1 (F.x X)
    y.length < Fintype.card L * (LimitState.forward (fun i => ComplexDigits.iAct _ (e i)ᵀ) 1 y).length := by
  intro y
  obtain ⟨C, V, T, hC, hV, hT, widen, inj, low, cost⟩ := cert
  have q : B.QuasiAdditive (fun i => ComplexDigits.iAct (screen k R i) (M i)ᵀ) :=
    .of_additive fun _ => map_add _
  have qc : y ≤ F.x V := by
    rw [← F.forward hV hC inj]
    exact LimitState.forward_mono q (F.le hX hC widen) _
  have qt : F.x T ≤ LimitState.forward (fun i => ComplexDigits.iAct _ (e i)ᵀ) 1 y := by
    have cap := (F.band hT).upper
    rw [← matrixGerm_mul] at low
    apply LimitState.Map.le_forward _ cap
    refine (LimitState.map_from_forward q).mpr ⟨?_,
      LimitState.map_of_bounds (.of_additive fun _ => map_add _) le_rfl cap⟩
    apply (F.arrow hT hX low).congr
    intro i v
    rw [transpose_mul, ComplexDigits.iAct_mul]
  exact (LimitState.length_mono qc).trans_lt
    ((lt_wire F hV hT (cost F.a (pay_rate F hη hm))).trans_le
      (mul_le_mul_of_nonneg_left (LimitState.length_mono qt) (Nat.cast_nonneg _)))

end

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
  {U : Ultrafilter ℕ}

/-- Multiplicity choices furnishing the gap for all measurements at η. -/
structure Gap (P : ApproxData J y z U) (η : ℝ) (d m : ℕ) : Prop where
  pos : 0 < d
  le : d ≤ m
  length_lt {D : Type} {B : ScaledFamily D} (t : Focus P B.U) {k s : LogScale B.U} {N R b : ℕ}
    (F : Measurement B k s N R η)
    (hfit : t.Fits k s) (hm : m ≤ N) (hd : b + d ≤ N)
    {X : Profile B.U (Mon (Option ι) d)} (hx : X.Tame k s N)
    (hp : JetProfile y z m b X) :
    let Y := LimitState.forward
      (fun i => ComplexDigits.iAct _ (momentMap d (P.p (t.a i) : ℤ) (P.W (t.a i)))ᵀ) 1 (F.x X)
    Y.length < Fintype.card (Mon J d) *
      (LimitState.forward (fun _ => ComplexDigits.iAct _ (evalColumn d 0)ᵀ) 1 Y).length

lemma Certificates.gap (h : Certificates) (P : ApproxData J y z U) {η : ℝ} (pos : 0 < η) :
    ∃ d m, Gap P η d m := by
  obtain ⟨d, m, hd, hm, get⟩ := h _ _ P η pos
  refine ⟨d, m, hd, hm, ?_⟩
  intro D B t k s N R b F hfit mn bd X hx hp
  apply Certificate.length_lt F _ pos.le mn hx
  rw [← momentMap_germ, matrixGerm_const, map_evalColumn]
  exact get t k s N b X hfit mn bd hp

end OAI.NumberTheory.Transcendence.Schanuel.JetBound

end
end
