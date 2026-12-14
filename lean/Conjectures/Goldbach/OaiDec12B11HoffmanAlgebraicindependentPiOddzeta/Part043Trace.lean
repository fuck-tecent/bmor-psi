import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part032Uniformization

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Curves.Localization.Poly
section

/-!
# Vector polynomials and extension costs

We use an unbundled degree condition `Poly` on vector-valued functions
so that API does not depend on bases or the choice of a coefficient array.
This is equivalent to ordinary polynomiality of the coordinates
in any basis. Here we give conversions, operations, and links to analysis.
Also some lemmas about `Extends`, including a coarse norm comparison.
-/

noncomputable section

open Set

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {M N T ι : Type*} {n m : ℕ}

namespace Poly

section

variable [AddCommGroup M] [Module ℂ M] {P Q : ℂ → M}
variable [AddCommGroup N] [Module ℂ N]
variable [AddCommGroup T] [Module ℂ T]

lemma congr (hP : Poly n P) (h : ∀ z, P z = Q z) : Poly n Q :=
  funext h ▸ hP

lemma zero : Poly n (fun _ => (0 : M)) :=
  ⟨fun _ => 0, by simp⟩

lemma add (hP : Poly n P) (hQ : Poly n Q) :
    Poly n (fun z => P z + Q z) := by
  obtain ⟨f, hf⟩ := hP
  obtain ⟨g, hg⟩ := hQ
  exact ⟨fun i => f i + g i, by simp_rw [hf, hg, smul_add, Finset.sum_add_distrib]; simp⟩

lemma map (hP : Poly n P) (f : M →ₗ[ℂ] N) :
    Poly n (fun z => f (P z)) := by
  obtain ⟨g, hg⟩ := hP
  exact ⟨fun i => f (g i), by simp [hg]⟩

lemma neg (hP : Poly n P) : Poly n (fun z => -P z) :=
  hP.map (-LinearMap.id)

lemma sub (hP : Poly n P) (hQ : Poly n Q) :
    Poly n (fun z => P z - Q z) := by
  simpa only [sub_eq_add_neg] using hP.add hQ.neg

lemma const_smul (a : ℂ) (hP : Poly n P) : Poly n (fun z => a • P z) :=
  hP.map (a • LinearMap.id)

lemma smul_const {p : ℂ → ℂ} (hp : Poly n p) (x : M) :
    Poly n (fun z => p z • x) :=
  hp.map (LinearMap.id.smulRight x)

lemma sum (s : Finset ι) {P : ι → ℂ → M}
    (h : ∀ i ∈ s, Poly n (P i)) : Poly n (fun z => ∑ i ∈ s, P i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (n := n) (M := M))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..)) (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

lemma monomial {i : ℕ} (hi : i ≤ n) (x : M) :
    Poly n (fun z => z ^ i • x) :=
  ⟨fun j => if j = i then x else 0, by simp [smul_ite, hi]⟩

lemma const (x : M) : Poly n (fun _ => x) := by
  simpa using monomial (Nat.zero_le n) x

lemma zero_iff (P : ℂ → M) : Poly 0 P ↔ ∃ x, P = fun _ => x := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f 0, funext (by simpa using hf)⟩
  · rintro ⟨x, rfl⟩; exact const x

lemma pow_id (n : ℕ) : Poly n (fun z => z ^ n) := by
  simpa using monomial (le_refl n) (1 : ℂ)

protected lemma id : Poly 1 (fun z => z) := by simpa using pow_id 1

lemma mono (hP : Poly n P) (hn : n ≤ m) : Poly m P := by
  obtain ⟨f, hf⟩ := hP
  exact (sum _ (fun i hi =>
    monomial ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hn) (f i))).congr
    (fun z => (hf z).symm)

lemma bilinear {Q : ℂ → N} (hP : Poly n P) (hQ : Poly m Q)
    (b : M →ₗ[ℂ] N →ₗ[ℂ] T) :
    Poly (n + m) (fun z => b (P z) (Q z)) := by
  obtain ⟨f, hf⟩ := hP
  obtain ⟨g, hg⟩ := hQ
  simp only [hf, hg, map_sum, LinearMap.sum_apply]
  refine sum _ fun j hj => sum _ fun i hi => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi hj
  exact (monomial (Nat.add_le_add hi hj) (b (f i) (g j))).congr (by
    intro z; simp [pow_add, mul_smul]; exact smul_comm _ _ _)

lemma smul {p : ℂ → ℂ} (hp : Poly n p) (hP : Poly m P) :
    Poly (n + m) (fun z => p z • P z) :=
  hp.bilinear hP (LinearMap.lsmul ℂ M)

end

section

variable [Ring M] [Algebra ℂ M] {P Q : ℂ → M}

lemma mul (hP : Poly n P) (hQ : Poly m Q) :
    Poly (n + m) (fun z => P z * Q z) :=
  hP.bilinear hQ (LinearMap.mul ℂ M)

lemma const_mul (a : M) (hP : Poly n P) :
    Poly n (fun z => a * P z) :=
  hP.map (LinearMap.mul ℂ M a)

lemma mul_const (hP : Poly n P) (a : M) :
    Poly n (fun z => P z * a) :=
  hP.map ((LinearMap.mul ℂ M).flip a)

lemma pow (hP : Poly n P) (k : ℕ) :
    Poly (n * k) (fun z => P z ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const _
  | succ k ih => simp only [pow_succ, Nat.mul_succ]; exact ih.mul hP

end

section

variable [AddCommGroup M] [Module ℂ M] {P : ℂ → M}

lemma comp {p : ℂ → ℂ} (hP : Poly n P) (hp : Poly m p) :
    Poly (n * m) (fun z => P (p z)) := by
  obtain ⟨f, hf⟩ := hP
  simp only [hf]
  refine sum _ fun i hi => ((hp.pow i).smul_const (f i)).mono ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  rw [Nat.mul_comm n]
  gcongr

lemma comp_linear {p : ℂ → ℂ} (hP : Poly n P) (hp : Poly 1 p) :
    Poly n (fun z => P (p z)) := by
  simpa using hP.comp hp

lemma split (hP : Poly (n + 1) P) :
    ∃ Q, Poly n Q ∧ ∀ z : ℂ, z • Q z = P z - P 0 := by
  obtain ⟨f, hf⟩ := hP
  let Q (z : ℂ) := ∑ i ∈ Finset.range (n + 1), z ^ i • f (i + 1)
  have hd (z) : P z = z • Q z + f 0 := by
    rw [hf, Finset.sum_range_succ']
    simp [Q, pow_succ', Finset.smul_sum, mul_smul]
  exact ⟨Q, ⟨_, fun _ => rfl⟩, by simp [hd]⟩

lemma divide (hP : Poly n P) (a : ℂ) :
    ∃ Q, Poly (n - 1) Q ∧ ∀ z, (z - a) • Q z = P z - P a := by
  obtain ⟨Q, hQ, h⟩ := ((hP.comp_linear (Poly.id.add (const a))).mono
    (show n ≤ n - 1 + 1 by omega)).split
  exact ⟨_, hQ.comp_linear (Poly.id.sub (const a)), fun z => by simpa using h (z - a)⟩

end

/-! ## Conversions -/

open Polynomial

section

variable [Ring M] [Algebra ℂ M]

lemma eval_alg (p : M[X]) (hp : p.natDegree ≤ n) :
    Poly n (fun z => p.eval (algebraMap ℂ M z)) := by
  refine ⟨p.coeff, fun z => ?_⟩
  dsimp only
  rw [eval_eq_sum_range' (Nat.lt_succ_iff.mpr hp)]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, Algebra.commutes, map_pow]

lemma iff_eval_alg {P : ℂ → M} :
    Poly n P ↔ ∃ p : M[X], p.natDegree ≤ n ∧ ∀ z, P z = p.eval (algebraMap ℂ M z) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (f i),
      natDegree_sum_le_of_forall_le _ _ ?_, ?_⟩
    · exact fun i hi =>
        (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    · intro z
      rw [hf, eval_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [eval_monomial, Algebra.smul_def, Algebra.commutes, map_pow]
  · rintro ⟨p, hp, h⟩
    exact (eval_alg p hp).congr (fun z => (h z).symm)

end

lemma eval (p : ℂ[X]) (hp : p.natDegree ≤ n) : Poly n (fun z => p.eval z) :=
  eval_alg p hp

lemma iff_eval {P : ℂ → ℂ} :
    Poly n P ↔ ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, P z = p.eval z :=
  iff_eval_alg

section

variable [AddCommGroup M] [Module ℂ M]
variable [AddCommGroup N] [Module ℂ N]
variable {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)]

lemma map_iff (f : M →ₗ[ℂ] N) (hf : Function.Injective f) (P : ℂ → M) :
    Poly n (fun z => f (P z)) ↔ Poly n P := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact ⟨fun h => (h.map g).congr (fun z => DFunLike.congr_fun hg (P z)), fun h => h.map f⟩

lemma pi_iff {P : ℂ → ∀ i, F i} :
    Poly n P ↔ ∀ i, Poly n (fun z => P z i) := by
  refine ⟨fun h i => h.map (LinearMap.proj i), fun h => ?_⟩
  choose f hf using h
  refine ⟨fun k i => f i k, fun z => funext fun i => ?_⟩
  simpa using hf i z

lemma separating_iff (f : ∀ i, M →ₗ[ℂ] F i)
    (hf : ∀ x y, (∀ i, f i x = f i y) → x = y) {P : ℂ → M} :
    Poly n P ↔ ∀ i, Poly n (fun z => f i (P z)) := by
  rw [← map_iff (LinearMap.pi f) (fun x y h => hf x y (congrFun h)), pi_iff]
  rfl

lemma basis_iff (b : Module.Basis ι ℂ M) {P : ℂ → M} :
    Poly n P ↔ ∀ i, ∃ p : ℂ[X], p.natDegree ≤ n ∧
      ∀ z, b.repr (P z) i = p.eval z := by
  rw [separating_iff b.coord (fun _ _ h => b.repr.injective (Finsupp.ext h))]
  exact forall_congr' fun _ => iff_eval

lemma matrix_iff {κ : Type*} {P : ℂ → Matrix ι κ M} :
    Poly n P ↔ ∀ i j, Poly n (fun z => P z i j) := by
  refine (separating_iff
    (fun a : ι × κ => Matrix.entryLinearMap ℂ M a.1 a.2)
    (fun _ _ h => Matrix.ext fun i j => h (i,j))).trans ?_
  exact Prod.forall

lemma entry {κ : Type*} {P : ℂ → Matrix ι κ M}
    (hp : Poly n P) (i j) : Poly n (fun z => P z i j) :=
  matrix_iff.mp hp i j

end

/-! ## Analysis -/

section

variable [NormedAddCommGroup M] [NormedSpace ℂ M] {P : ℂ → M}

lemma mapCLM [NormedAddCommGroup N] [NormedSpace ℂ N] (hP : Poly n P)
    (f : M →L[ℂ] N) : Poly n (fun z => f (P z)) :=
  hP.map f.toLinearMap

lemma analyticAt (hP : Poly n P) (z : ℂ) : AnalyticAt ℂ P z := by
  obtain ⟨f, hf⟩ := hP
  rw [funext hf]
  exact Finset.analyticAt_fun_sum _ (fun _ _ => (analyticAt_id.pow _).smul analyticAt_const)

lemma analyticOnNhd (hP : Poly n P) (s : Set ℂ) :
    AnalyticOnNhd ℂ P s :=
  fun z _ => hP.analyticAt z

lemma differentiable (hP : Poly n P) : Differentiable ℂ P :=
  fun z => (hP.analyticAt z).differentiableAt

lemma continuous (hP : Poly n P) : Continuous P :=
  hP.differentiable.continuous

protected lemma deriv (hP : Poly n P) : Poly (n - 1) (deriv P) := by
  obtain ⟨f, hf⟩ := hP
  have h (z) : deriv P z =
      ∑ i ∈ Finset.range (n + 1), (↑i * z ^ (i - 1)) • f i := by
    rw [funext hf]
    exact (HasDerivAt.fun_sum (fun i _ => (hasDerivAt_pow i z).smul_const (f i))).deriv
  rw [funext h]
  refine sum _ fun i hi => ?_
  exact (((pow_id _).mono (Nat.sub_le_sub_right
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) 1)).const_mul _).smul_const _

protected lemma iteratedDeriv (hP : Poly n P) (m : ℕ) :
    Poly (n - m) (iteratedDeriv m P) := by
  induction m with
  | zero => simpa
  | succ m ih => simpa only [iteratedDeriv_succ, Nat.sub_sub] using ih.deriv

lemma iteratedDeriv_eq_zero (hP : Poly n P) (hm : n < m) :
    iteratedDeriv m P = 0 := by
  cases m with
  | zero => omega
  | succ m =>
    have h := hP.iteratedDeriv m
    rw [Nat.sub_eq_zero_of_le (by omega), zero_iff] at h
    obtain ⟨x, hx⟩ := h
    rw [iteratedDeriv_succ, hx]
    ext z; simp

open Metric

/-- Liouville with polynomial growth outside a disk. -/
lemma of_growth_exterior [CompleteSpace M] (hP : Differentiable ℂ P)
    {R C : ℝ} (h : ∀ z, R ≤ ‖z‖ → ‖P z‖ ≤ C * ‖z‖ ^ n) :
    Poly n P := by
  induction n generalizing P R C with
  | zero =>
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hP.continuous.norm.continuousOn
    have hb (z) : ‖P z‖ ≤ max C B := by
      rcases le_total R ‖z‖ with hz | hz
      · exact le_max_of_le_left (by simpa using h z hz)
      · exact le_max_of_le_right (hB ⟨z, mem_closedBall_zero_iff.mpr hz, rfl⟩)
    rw [zero_iff]
    exact hP.exists_eq_const_of_bounded
      ((isBounded_closedBall (x := (0 : M))).subset
        (range_subset_iff.mpr fun z => mem_closedBall_zero_iff.mpr (hb z)))
  | succ n ih =>
    let Q := dslope P 0
    have hQ : Differentiable ℂ Q :=
      differentiableOn_univ.mp
        ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hP.differentiableOn)
    have he (z) : z • Q z = P z - P 0 := by simpa using sub_smul_dslope P 0 z
    have hp : Poly n Q := by
      refine ih hQ (R := max R 1) (C := C + ‖P 0‖) ?_
      intro z hz
      obtain ⟨hz, hz'⟩ := max_le_iff.mp hz
      apply le_of_mul_le_mul_left _ (one_pos.trans_le hz')
      rw [← norm_smul, he, mul_left_comm, ← pow_succ', add_mul]
      exact (norm_sub_le ..).trans (add_le_add (h z hz)
        (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz')))
    rw [Nat.add_comm]
    exact ((Poly.id.smul hp).add (const (P 0))).congr fun z => by rw [he, sub_add_cancel]

lemma of_growth [CompleteSpace M] (hP : Differentiable ℂ P)
    {C : ℝ} (h : ∀ z, ‖P z‖ ≤ C * (1 + ‖z‖) ^ n) :
    Poly n P :=
  let hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  of_growth_exterior hP (R := 1) (C := C * 2 ^ n) fun z hz =>
    (h z).trans (by rw [mul_assoc, ← mul_pow]; gcongr; linarith)

lemma growth (hP : Poly n P) :
    ∃ C : ℝ, ∀ z, ‖P z‖ ≤ C * (1 + ‖z‖) ^ n := by
  obtain ⟨f, hf⟩ := hP
  refine ⟨∑ i ∈ Finset.range (n + 1), ‖f i‖, fun z => ?_⟩
  rw [hf, Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_smul, norm_pow, mul_comm]
  gcongr
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

end

/-! ## Finite-dimensional polynomial spaces -/

section

variable [AddCommGroup M] [Module ℂ M]

lemma iff_fin {P : ℂ → M} :
    Poly n P ↔ ∃ f : Fin (n + 1) → M, ∀ z, P z = ∑ i, z ^ i.val • f i := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun i => f i, fun z => (hf z).trans
      (Fin.sum_univ_eq_sum_range (fun i => z ^ i • f i) (n + 1)).symm⟩
  · rintro ⟨f, hf⟩
    rw [funext hf]
    exact sum _ fun i _ => monomial (Nat.lt_succ_iff.mp i.isLt) (f i)

private def synth (n : ℕ) (g : ι → ℂ) : (Fin (n + 1) → M) →ₗ[ℂ] (ι → M) where
  toFun f i := ∑ j, (g i) ^ j.val • f j
  map_add' f f' := by ext; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

variable (M) in
/-- Polynomial space, restricting along any map. -/
def space (n : ℕ) (g : ι → ℂ) : Submodule ℂ (ι → M) :=
  (synth n g).range

instance [FiniteDimensional ℂ M] (n : ℕ) (g : ι → ℂ) :
    FiniteDimensional ℂ (space M n g) := by
  unfold space; infer_instance

lemma mem_space {g : ι → ℂ} {q : ι → M} :
    q ∈ space M n g ↔ ∃ P, Poly n P ∧ ∀ i, P (g i) = q i := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨fun z => ∑ j, z ^ j.val • f j, iff_fin.mpr ⟨f, fun _ => rfl⟩, fun _ => rfl⟩
  · rintro ⟨P, hp, h⟩
    obtain ⟨f, hf⟩ := iff_fin.mp hp
    exact ⟨f, funext fun i => (hf (g i)).symm.trans (h i)⟩

end

section

variable [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]

lemma closed_space (n : ℕ) (g : ι → ℂ) :
    IsClosed (space M n g : Set (ι → M)) :=
  (space M n g).closed_of_finiteDimensional

lemma continuous_eval_space [TopologicalSpace ι] (n : ℕ) {g : ι → ℂ} (hg : Continuous g) :
    Continuous (fun p : space M n g × ι => p.1.val p.2) := by
  -- lift by linear right inverse
  let L : (Fin (n + 1) → M) →ₗ[ℂ] space M n g := (synth n g).rangeRestrict
  obtain ⟨F, hF⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  have he (q : space M n g) (i) :
      q.val i = ∑ j, g i ^ j.val • F q j :=
    congrArg (fun p : space M n g => p.val i) (DFunLike.congr_fun hF q).symm
  simp_rw [he]
  exact continuous_finsetSum _ (fun j _ =>
    ((hg.comp continuous_snd).pow _).smul
      ((continuous_apply j).comp (F.continuous_of_finiteDimensional.comp continuous_fst)))

end

end Poly

/-! ## Seminorm estimates -/

lemma seminorm_sum_le [AddCommGroup M] [Module ℂ M] (p : Seminorm ℂ M)
    (s : Finset ι) (f : ι → M) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ hi hs =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add p _ _).trans (by gcongr)

section

variable [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]

lemma continuous_seminorm (p : Seminorm ℂ M) : Continuous p := by
  let b := Module.finBasis ℂ M
  let g x := ∑ i, ‖b.coord i x‖ * p (b i)
  have hg : Continuous g := continuous_finsetSum _ fun i _ =>
    ((b.coord i).continuous_of_finiteDimensional.norm).mul continuous_const
  have he : g 0 = 0 := by simp [g]
  refine Seminorm.continuous_of_continuousAt_zero ?_
  rw [ContinuousAt, map_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (he ▸ hg.tendsto 0) (apply_nonneg p) (fun x => calc
      p x = p (∑ i, b.repr x i • b i) := congrArg p (b.sum_repr x).symm
      _ ≤ _ := (seminorm_sum_le p _ _).trans_eq
        (Finset.sum_congr rfl fun _ _ => map_smul_eq_mul ..))

lemma lower_seminorm {p : Seminorm ℂ M} (hp : ∀ x, p x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ p x := by
  let := FiniteDimensional.proper ℂ M
  have hpos (x : M) (hx : x ∈ Metric.sphere 0 1) : 0 < p x :=
    (apply_nonneg p x).lt_of_ne' (fun h => by simp [hp x h] at hx)
  obtain ⟨c, hc, h⟩ := (isCompact_sphere _ _).exists_forall_le'
    (continuous_seminorm p).continuousOn hpos
  refine ⟨c, hc, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hx' := norm_pos_iff.mpr hx
  have h' := h ((‖x‖ : ℂ)⁻¹ • x) (by simp [norm_smul, hx'.ne'])
  rw [map_smul_eq_mul, norm_inv, Complex.norm_of_nonneg hx'.le] at h'
  exact (le_inv_mul_iff₀' hx').mp h'

lemma compact_seminorm {p : Seminorm ℂ M} (hp : ∀ x, p x = 0 → x = 0) (B : ℝ) :
    IsCompact {x | p x ≤ B} := by
  let := FiniteDimensional.proper ℂ M
  obtain ⟨c, hc, h⟩ := lower_seminorm hp
  exact (isCompact_closedBall 0 (B / c)).of_isClosed_subset
    (isClosed_le (continuous_seminorm p) continuous_const) fun x hx =>
      mem_closedBall_zero_iff.mpr ((le_div_iff₀' hc).mpr ((h x).trans hx))

end

/-! ## Extension costs -/

namespace Extends

variable {A : Finset ℂ} {K K' : Set (U A)} {B B' : ℝ}

section
variable [AddCommGroup M] [Module ℂ M]

lemma mono {p : U A → Seminorm ℂ M} (h : Extends K p n B)
    (hK : K' ⊆ K) (hn : n ≤ m) (hB : B ≤ B') :
    Extends K' p m B' where
  sep hy := h.sep (hK hy)
  poly hy x :=
    let ⟨P, hp, he, hz⟩ := h.poly (hK hy) x
    ⟨P, hp.mono hn, he, fun z hz' =>
      (hz z (hK hz')).trans (mul_le_mul_of_nonneg_right hB (apply_nonneg _ _))⟩

lemma of_direct_bound {p : U A → Seminorm ℂ M}
    (hsep : ∀ y ∈ K, ∀ x, p y x = 0 → x = 0)
    (h : ∀ y ∈ K, ∀ z ∈ K, ∀ x, p z x ≤ B * p y x) :
    Extends K p n B where
  sep := hsep _
  poly hy x := ⟨_, Poly.const x, rfl, fun z hz => h _ hy z hz x⟩

lemma const {p : Seminorm ℂ M} (hp : ∀ x, p x = 0 → x = 0) (hB : 1 ≤ B) :
    Extends K (fun _ => p) n B :=
  of_direct_bound (fun _ _ => hp) fun _ _ _ _ x =>
    le_mul_of_one_le_left (apply_nonneg p x) hB

end

variable [NormedAddCommGroup M] [NormedSpace ℂ M]

lemma norm (hB : 1 ≤ B) :
    Extends K (fun _ => normSeminorm ℂ M) n B :=
  const (fun x (hx : ‖x‖ = 0) => norm_eq_zero.mp hx) hB

/-- Uniform control of the raw norm, even without any regularity in
the base variable, follows from the extension condition. -/
lemma uniform [FiniteDimensional ℂ M] {p : U A → Seminorm ℂ M}
    (h : Extends K p n B) (hK : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧ ∀ y ∈ K, ∀ x, ‖x‖ ≤ D * p y x := by
  let := isCompact_iff_compactSpace.mp hK
  let g : K → ℂ := fun y => y.val
  have hg : Continuous g := continuous_subtype_val.comp continuous_subtype_val
  let S := Poly.space M n g
  let T := {q : K → M | ∀ y, p y.val (q y) ≤ B}
  have hT : IsCompact T :=
    isCompact_pi_infinite fun y => compact_seminorm (h.sep y.prop) B
  have hST : IsCompact ((Subtype.val : S → K → M) ⁻¹' T) :=
    (Poly.closed_space _ _).isClosedEmbedding_subtypeVal.isCompact_preimage hT
  obtain ⟨D, hD⟩ := (hST.prod isCompact_univ).bddAbove_image
    (Poly.continuous_eval_space n hg).norm.continuousOn
  have hu (y) (hy : y ∈ K) (x : M) (hx : p y x = 1) : ‖x‖ ≤ D := by
    obtain ⟨P, hp, he, hP⟩ := h.poly hy x
    let q : S := ⟨_, Poly.mem_space.mpr ⟨P, hp, fun _ => rfl⟩⟩
    have hq : q.val ∈ T := fun z => (hP z z.prop).trans_eq (by rw [hx, mul_one])
    exact hD ⟨(q, ⟨y, hy⟩), ⟨hq, trivial⟩, congrArg (‖·‖) he⟩
  refine ⟨max D 1, lt_max_of_lt_right one_pos, fun y hy x => ?_⟩
  rcases (apply_nonneg (p y) x).eq_or_lt with hx | hx
  · simp [h.sep hy x hx.symm]
  have h' := hu y hy ((p y x : ℂ)⁻¹ • x) (by
    rw [map_smul_eq_mul, norm_inv, Complex.norm_of_nonneg hx.le, inv_mul_cancel₀ hx.ne'])
  rw [norm_smul, norm_inv, Complex.norm_of_nonneg hx.le] at h'
  exact (inv_mul_le_iff₀' hx).mp (h'.trans (le_max_left ..))

end Extends

/-! ## Approximation with point-dependent tolerances -/

def PolyApprox [AddCommGroup M] [Module ℂ M]
    (n : ℕ) (g : ι → ℂ) (p : ι → Seminorm ℂ M) (d : ι → ℝ) (q : ι → M) : Prop :=
  ∃ P, Poly n P ∧ ∀ i, p i (q i - P (g i)) ≤ d i

namespace PolyApprox

section
variable [AddCommGroup M] [Module ℂ M]
variable {g : ι → ℂ} {p : ι → Seminorm ℂ M}
variable {d d' : ι → ℝ} {q q' : ι → M}

lemma mono (h : PolyApprox n g p d q) (hn : n ≤ m) (hd : d ≤ d') :
    PolyApprox m g p d' q :=
  let ⟨P, hp, hq⟩ := h
  ⟨P, hp.mono hn, fun i => (hq i).trans (hd i)⟩

lemma zero : PolyApprox n g p (fun _ => 0) (fun _ => 0) :=
  ⟨_, Poly.zero, fun _ => by simp⟩

lemma neg (h : PolyApprox n g p d q) :
    PolyApprox n g p d (fun i => -q i) := by
  obtain ⟨P, hp, hq⟩ := h
  refine ⟨_, hp.neg, fun i => ?_⟩
  dsimp only
  rw [← neg_sub', map_neg_eq_map]
  exact hq i

lemma add (h : PolyApprox n g p d q) (h' : PolyApprox n g p d' q') :
    PolyApprox n g p (fun i => d i + d' i) (fun i => q i + q' i) := by
  obtain ⟨P, hp, hq⟩ := h
  obtain ⟨P', hp', hq'⟩ := h'
  refine ⟨_, hp.add hp', fun i => ?_⟩
  dsimp only
  rw [add_sub_add_comm]
  exact (map_add_le_add ..).trans (add_le_add (hq i) (hq' i))

lemma sub (h : PolyApprox n g p d q) (h' : PolyApprox n g p d' q') :
    PolyApprox n g p (fun i => d i + d' i) (fun i => q i - q' i) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma smul (c : ℂ) (h : PolyApprox n g p d q) :
    PolyApprox n g p (fun i => ‖c‖ * d i) (fun i => c • q i) := by
  obtain ⟨P, hp, hq⟩ := h
  refine ⟨_, hp.const_smul c, fun i => ?_⟩
  dsimp only
  rw [← smul_sub, map_smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hq i) (norm_nonneg _)

lemma sum {κ : Type*} (s : Finset κ) {d : κ → ι → ℝ} {q : κ → ι → M}
    (h : ∀ k ∈ s, PolyApprox n g p (d k) (q k)) :
    PolyApprox n g p (fun i => ∑ k ∈ s, d k i) (fun i => ∑ k ∈ s, q k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self ..)).add
      (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

lemma convex [Module ℝ M] [IsScalarTower ℝ ℂ M]
    (n) (g : ι → ℂ) (p : ι → Seminorm ℂ M) (d) :
    Convex ℝ {q | PolyApprox n g p d q} := by
  intro q hq q' hq' a b ha hb hab
  have h := (smul (a : ℂ) (show PolyApprox n g p d q from hq)).add (smul (b : ℂ) hq')
  have he (r : ℝ) (x : M) : (r : ℂ) • x = r • x := IsScalarTower.algebraMap_smul ℂ r x
  simp only [Complex.norm_of_nonneg ha, Complex.norm_of_nonneg hb, he,
    ← add_mul, hab, one_mul] at h
  exact h

end

open scoped Pointwise in
lemma isClosed [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    (n) (g : ι → ℂ) {p : ι → Seminorm ℂ M}
    (hp : ∀ i x, p i x = 0 → x = 0) (d) :
    IsClosed {q | PolyApprox n g p d q} := by
  let T := {q : ι → M | ∀ i, p i (q i) ≤ d i}
  have hT : IsCompact T := isCompact_pi_infinite fun i => compact_seminorm (hp i) _
  have he : {q | PolyApprox n g p d q} = T + (Poly.space M n g : Set (ι → M)) := by
    ext q
    constructor
    · rintro ⟨P, hP, h⟩
      let f (i) := P (g i)
      exact ⟨q - f, h, f, Poly.mem_space.mpr ⟨P, hP, fun _ => rfl⟩, sub_add_cancel ..⟩
    · rintro ⟨e, he, f, hf, rfl⟩
      obtain ⟨P, hP, h⟩ := Poly.mem_space.mp hf
      exact ⟨P, hP, fun i => by simpa [h] using he i⟩
  rw [he]
  exact (Poly.closed_space n g).add_left_of_isCompact hT

end PolyApprox

end OAI.NumberTheory.Transcendence.Curves.Kernel

end
end

-- OAI.NumberTheory.Transcendence.Curves.Localization.Weight
section

/-!
# Holomorphic weights for localization

* The base is an open Ω in the punctured plane, containing the core
  with a little margin. We also omit two auxiliary points.
* Construct a holomorphic weight on the projecting disc, delta on the
  fibre of x. Key factors are the inverse derivative and the slope
  based at the origin.
* The weight is summable over fibres, even with an exponential cost
  in disc distance. We give estimates showing polynomial growth and
  decay near punctures (assuming enough room in Ω).

This construction is for all three modes (trimmed quantitative
localization, moderate variant, and sheet separation).
-/

open Filter Metric Set
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare

open Disc

variable {A : Finset ℂ} {R : ℝ}

/-! ## Auxiliary punctures -/

/-- Punctures including the two auxiliaries. -/
def holes (A : Finset ℂ) (R : ℝ) : Finset ℂ :=
  insert (-(2 * R : ℂ)) (insert (2 * R : ℂ) A)

lemma holes_left (A : Finset ℂ) (R : ℝ) : -(2 * R : ℂ) ∈ holes A R := by
  simp [holes]

lemma holes_right (A : Finset ℂ) (R : ℝ) : (2 * R : ℂ) ∈ holes A R := by
  simp [holes]

lemma holes_sub (A : Finset ℂ) (R : ℝ) : A ⊆ holes A R := by
  intro a ha; simp [holes, ha]

lemma holes_card (A : Finset ℂ) (R : ℝ) :
    (holes A R).card ≤ A.card + 2 :=
  (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_insert_le ..) _)

private lemma holes_cases (hg : Geometry A R) {a : ℂ} (ha : a ∈ holes A R) :
    (a ∈ A) ∨ (‖a‖ = 2 * R ∧ (a = -(2 * R : ℂ) ∨ a = 2 * R)) := by
  simp only [holes, Finset.mem_insert] at ha
  rcases ha with rfl | rfl | ha
  · simp [abs_of_pos hg.pos]
  · simp [abs_of_pos hg.pos]
  · exact .inl ha

lemma holes_norm (hg : Geometry A R) {a : ℂ} (ha : a ∈ holes A R) :
    ‖a‖ ≤ 2 * R := by
  rcases holes_cases hg ha with ha' | ha'
  · exact (hg.norm_le ha').trans (by linarith [hg.pos])
  · exact ha'.1.le

private lemma holes_gap (hg : Geometry A R) {a b : ℂ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ = 2 * R) :
    4 / R ≤ dist a b := by
  calc
    _ ≤ 1 := (div_le_one hg.pos).mpr (by linarith [hg.large])
    _ ≤ dist a b := by
      linarith [dist_triangle 0 a b, dist_zero_left a, dist_zero_left b, hg.large]

lemma holes_sep (hg : Geometry A R) {a b : ℂ}
    (ha : a ∈ holes A R) (hb : b ∈ holes A R) (hne : a ≠ b) :
    4 / R ≤ dist a b := by
  rcases holes_cases hg ha with ha' | ha' <;> rcases holes_cases hg hb with hb' | hb'
  · exact hg.sep ha' hb' hne
  · exact holes_gap hg (by linarith [hg.norm_le ha', hg.pos]) hb'.1
  · rw [dist_comm]; exact holes_gap hg (by linarith [hg.norm_le hb', hg.pos]) ha'.1
  · have he : b = -a := by
      rcases ha'.2 with rfl | rfl <;> rcases hb'.2 with rfl | rfl <;> first | contradiction | simp
    rw [he, dist_eq_norm, sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_ofNat, ha'.1]
    exact (div_le_one hg.pos |>.mpr (by linarith [hg.large])).trans (by linarith [hg.large])

lemma core_sep (hg : Geometry A R) {x : U A} (hx : InCore R x)
    {a : ℂ} (ha : a ∈ holes A R) :
    1 / R ≤ dist (x : ℂ) a := by
  rcases holes_cases hg ha with ha' | ha'
  · exact hx.le_dist ha'
  · exact (div_le_div_of_nonneg_right (by norm_num) hg.pos.le).trans
      (holes_gap hg hx.norm_le ha'.1)

/-! ## Setup -/

/-- Region suitable for the weights. -/
structure Region (A : Finset ℂ) (R : ℝ) (Ω : Set ℂ) : Prop where
  geo : Geometry A R
  open_target : IsOpen Ω
  sub : Ω ⊆ U (holes A R)
  margin {y : U A} : InCore R y → ball (y : ℂ) (1 / R^2) ⊆ Ω

variable {Ω : Set ℂ}

lemma full_region (hg : Geometry A R) : Region A R (U (holes A R)) where
  geo := hg
  open_target := isOpen_U _
  sub := subset_rfl
  margin hy a ha ha' := by
    rw [mem_ball, dist_comm] at ha
    exact ha.not_ge ((one_div_le_one_div_of_le hg.pos (le_self_pow₀ hg.one_le (by decide))).trans
      (core_sep hg hy ha'))

lemma Region.core_mem (h : Region A R Ω) {y : U A} (hy : InCore R y) :
    (y : ℂ) ∈ Ω :=
  h.margin hy (mem_ball_self (one_div_pos.mpr (pow_pos h.geo.pos _)))

lemma Region.subU (h : Region A R Ω) : Ω ⊆ U A :=
  fun _ hz ha => h.sub hz (holes_sub _ _ ha)

/-- A choice of projecting disc. -/
structure Model (Ω : Set ℂ) (R : ℝ) (h : ℕ) (x : U A) where
  region : Region A R Ω
  four : 4 ≤ h
  core_x : InCore R x
  f : ℂ → ℂ
  cov : Disc.Cover Ω x D f

variable {x : U A} {h : ℕ}

lemma exists_model (hregion : Region A R Ω) (hh : 4 ≤ h) (hx : InCore R x) :
    Nonempty (Model Ω R h x) := by
  have hne : -(2 * R : ℂ) ≠ 2 * R := by
    exact_mod_cast show -(2 * R) ≠ 2 * R by linarith [hregion.geo.pos]
  obtain ⟨f, hf⟩ := exists_cover hregion.open_target (hregion.core_mem hx)
    (fun ha => hregion.sub ha (holes_left _ _)) (fun hb => hregion.sub hb (holes_right _ _)) hne
  exact ⟨⟨hregion, hh, hx, f, hf⟩⟩

/-! ## Scale factors -/

/-- Disc depth (comparable to hyperbolic distance from zero). -/
def depth (z : ℂ) : ℝ := -Real.log (1 - ‖z‖)

lemma exp_depth {z : ℂ} (hz : z ∈ D) :
    Real.exp (-depth z) = 1 - ‖z‖ := by
  rw [depth, neg_neg, Real.exp_log (sub_pos.mpr (mem_D.mp hz))]

lemma depth_nonneg {z : ℂ} (hz : z ∈ D) : 0 ≤ depth z :=
  neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr (mem_D.mp hz).le)
    (sub_le_self _ (norm_nonneg _)))

@[simp] public lemma depth_zero : depth 0 = 0 := by simp [depth]

/-- Ratio for puncture factors. -/
def ratio (A : Finset ℂ) (R : ℝ) (x y : ℂ) : ℂ :=
  ∏ a ∈ holes A R, ((y - a) / (x - a))

private lemma ratio_self {u : ℂ} (hu : u ∈ U (holes A R)) :
    ratio A R u u = 1 :=
  Finset.prod_eq_one fun _ ha =>
    div_self (sub_ne_zero.mpr (fun e => hu (e.symm ▸ ha)))

private lemma ratio_mul {u v : ℂ} (hu : u ∈ U (holes A R)) (hv : v ∈ U (holes A R)) :
    ratio A R u v * ratio A R v u = 1 := by
  rw [ratio, ratio, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun a ha => ?_
  exact div_mul_div_cancel₀ (sub_ne_zero.mpr (fun e : u = a => hu (e.symm ▸ ha))) |>.trans
    (div_self (sub_ne_zero.mpr (fun e => hv (e.symm ▸ ha))))

/-- Allowed decay factor at y. -/
def Decay (A : Finset ℂ) (R : ℝ) (y : ℂ) (δ : ℝ) : Prop :=
  δ = 1 ∨ ∃ a ∈ holes A R, δ = dist y a

lemma Decay.nonneg {y : ℂ} {δ : ℝ} (hd : Decay A R y δ) : 0 ≤ δ := by
  rcases hd with rfl | ⟨_, -, rfl⟩
  · exact zero_le_one
  · exact dist_nonneg

variable {y : ℂ} {Z δ : ℝ}

private lemma ratio_bound (hg : Geometry A R) (hx : InCore R x)
    (hZ : R ≤ Z) (hy : ‖y‖ ≤ Z) (hd : Decay A R y δ) :
    ‖ratio A R x y‖ ≤ Z ^ (3 * (A.card + 2)) * δ := by
  have Z1 := hg.one_le.trans hZ
  have Zp := one_pos.trans_le Z1
  have fac (a : ℂ) (ha : a ∈ holes A R) :
      ‖(y - a) / ((x : ℂ) - a)‖ ≤ Z * dist y a := by
    rw [norm_div, ← dist_eq_norm, ← dist_eq_norm]
    calc
      _ ≤ dist y a / (1/R) :=
        div_le_div_of_nonneg_left dist_nonneg (one_div_pos.mpr hg.pos) (core_sep hg hx ha)
      _ ≤ _ := by rw [one_div, div_inv_eq_mul, mul_comm]; gcongr
  have fac' (a : ℂ) (ha : a ∈ holes A R) :
      ‖(y - a) / ((x : ℂ) - a)‖ ≤ Z^3 := by
    rw [show Z ^ 3 = Z * Z ^ 2 by ring]
    refine (fac a ha).trans (mul_le_mul_of_nonneg_left ?_ Zp.le)
    calc
      dist y a ≤ 3 * Z := by linarith [dist_le_norm_add_norm y a, holes_norm hg ha]
      _ ≤ Z^2 := by rw [sq]; gcongr; linarith [hg.large]
  obtain ⟨a, ha, he⟩ : ∃ a ∈ holes A R, ‖(y - a) / ((x : ℂ) - a)‖ ≤ Z^3 * δ := by
    rcases hd with rfl | ⟨a, ha, rfl⟩
    · exact ⟨_, holes_left A R, by rw [mul_one]; exact fac' _ (holes_left ..)⟩
    · exact ⟨a, ha, (fac a ha).trans
        (mul_le_mul_of_nonneg_right (le_self_pow₀ Z1 (by decide)) dist_nonneg)⟩
  rw [ratio, norm_prod, ← Finset.prod_erase_mul _ _ ha]
  calc
    _ ≤ (∏ _b ∈ (holes A R).erase a, Z^3) * (Z^3 * δ) := by
      exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun _ hb => fac' _ (Finset.mem_of_mem_erase hb))) he (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, Finset.prod_erase_mul _ (fun _ => Z^3) ha, Finset.prod_const, ← pow_mul]
      have := hd.nonneg
      gcongr; exact holes_card ..

lemma ratio_lower (hg : Geometry A R) (hx : InCore R x)
    {w : U A} (hw : InCore R w) :
    1 ≤ ‖ratio A R x w‖ * R ^ (3 * (A.card + 2)) := by
  have hu := (full_region hg).core_mem hx
  have hv := (full_region hg).core_mem hw
  calc
    _ = ‖ratio A R x w‖ * ‖ratio A R w x‖ := by rw [← norm_mul, ratio_mul hu hv, norm_one]
    _ ≤ _ := by
      gcongr
      simpa using ratio_bound hg hw le_rfl hx.norm_le (.inl rfl)

/-! ## Weights -/

namespace Model

variable (m : Model Ω R h x)

/-- Holomorphic weight on the disc. -/
def weight (z : ℂ) : ℂ :=
  (ratio A R x (m.f z) ^ 20 * dslope m.f 0 z / deriv m.f z) ^ h

lemma weight_zero : m.weight 0 = 1 := by
  rw [weight, m.cov.base, ratio_self (m.region.sub (m.region.core_mem m.core_x)), one_pow,
    dslope_same, one_mul, div_self (m.cov.deriv_ne_zero zero_D), one_pow]

lemma weight_diag {z : ℂ} (hz : z ≠ 0) (he : m.f z = x) : m.weight z = 0 := by
  rw [weight, dslope_of_ne _ hz, slope_def_field, he, m.cov.base, sub_self, zero_div,
    mul_zero, zero_div, zero_pow (by have := m.four; omega)]

lemma weight_diff : DifferentiableOn ℂ m.weight D := by
  have ratio_d : DifferentiableOn ℂ (fun z => ratio A R x (m.f z)) D := by
    unfold ratio
    exact DifferentiableOn.fun_finsetProd (fun a _ => (m.cov.diff.sub_const _).div_const _)
  exact (((ratio_d.pow _).mul
    ((Complex.differentiableOn_dslope (open_D.mem_nhds zero_D)).mpr m.cov.diff)).div
    (m.cov.diff.deriv open_D) (fun _ => m.cov.deriv_ne_zero)).pow _

variable {z : ℂ}

lemma local_dslope {w : ℂ} (hw : ‖w‖ ≤ 1/2000) (hz : z ∈ ball w (1/2000)) :
    ‖dslope m.f w z‖ ≤ R^22 := by
  have hg := m.region.geo
  have sub : ball w (1/2000) ⊆ ball 0 (1/1000) :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have bound (v : ℂ) (hv : v ∈ ball w (1/2000)) : ‖m.f v‖ ≤ R^20 := by
    refine schottky_small hg.large m.cov.diff (by rw [m.cov.base]; exact m.core_x.norm_le)
      (fun _ ht e => m.region.sub (m.cov.maps ht) (e.symm ▸ holes_left A R))
      (fun _ ht e => m.region.sub (m.cov.maps ht) (e.symm ▸ holes_right A R))
      (mem_ball_zero_iff.mp (sub hv)).le
  have map : MapsTo m.f (ball w (1/2000)) (closedBall (m.f w) (2 * R^20)) :=
    fun v hv => (dist_le_norm_add_norm _ _).trans
      (by linarith [bound v hv, bound w (mem_ball_self (by norm_num))])
  refine (Complex.norm_dslope_le_div_of_mapsTo_ball
    (m.cov.diff.mono (sub.trans (ball_subset_ball (by norm_num)))) map hz).trans ?_
  have hs : (4000 : ℝ) ≤ R^2 := (show (4000:ℝ) ≤ 100^2 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) hg.large _)
  linarith [mul_le_mul_of_nonneg_right hs (pow_nonneg hg.pos.le 20)]

lemma dslope_bound (hZ : R ≤ Z) (hz : ‖m.f z‖ ≤ Z) :
    ‖dslope m.f 0 z‖ ≤ Z ^ 22 := by
  have g := m.region.geo
  rcases lt_or_ge ‖z‖ (1/2000) with h | h
  · exact (m.local_dslope (by norm_num) (mem_ball_zero_iff.mpr h)).trans
      (pow_le_pow_left₀ g.pos.le hZ _)
  · rw [dslope_of_ne _ (norm_pos_iff.mp (by linarith)), slope_def_field, norm_div, sub_zero,
      m.cov.base]
    have Zl := g.large.trans hZ
    calc
      _ ≤ (Z + Z) / (1/2000) := by
          gcongr
          exact (norm_sub_le ..).trans (add_le_add hz (m.core_x.norm_le.trans hZ))
      _ = Z * 4000 := by ring
      _ ≤ Z * Z^21 := mul_le_mul_of_nonneg_left (calc
          (4000:ℝ) ≤ 100^2 := by norm_num
          _ ≤ Z^2 := by gcongr
          _ ≤ Z^21 := by gcongr <;> linarith) (by linarith)
      _ = _ := by ring

/-! ## Mass estimates -/

/-- Absolute weight with room to charge a growth factor. -/
def mass (z : ℂ) : ℝ :=
  ‖m.weight z‖ * Real.exp (depth z * h / 2)

lemma mass_nonneg (z : ℂ) : 0 ≤ m.mass z := by
  unfold mass; positivity

lemma norm_weight_le (hz : z ∈ D) : ‖m.weight z‖ ≤ m.mass z :=
  le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp (by have := depth_nonneg hz; positivity))

variable {ρ : ℝ}

private lemma decay_factor (hp : 0 < ρ) (sub : ball y ρ ⊆ Ω) (i : Fiber m.f y) :
    (ρ / ‖deriv m.f i.z‖ / 40 * Real.exp (depth i.z / 2)) ^ h ≤
      (ρ / ‖deriv m.f i.z‖ / 40) ^ 2 := by
  set b := ρ / ‖deriv m.f i.z‖ / 40
  have bp : 0 ≤ b := by unfold b; positivity
  have bd : b ≤ Real.exp (-depth i.z) := by
    have hy := m.cov.lower_deriv_gap i.mem hp (by rwa [i.liesOver])
    have dd := (div_le_iff₀' (norm_pos_iff.mpr (m.cov.deriv_ne_zero i.mem))).mpr hy
    rw [exp_depth i.mem]
    unfold b
    linarith [sq_nonneg (1 - ‖i.z‖), mem_D.mp i.mem]
  have ble (u : ℝ) (hu : u ≤ depth i.z) : b * Real.exp u ≤ 1 := by
    calc
      _ ≤ Real.exp (-depth i.z) * Real.exp (depth i.z) := by gcongr
      _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    _ ≤ (b * Real.exp (depth i.z / 2)) ^ 4 :=
      pow_le_pow_of_le_one (by positivity) (ble _ (by linarith [depth_nonneg i.mem])) m.four
    _ = (b * (b * Real.exp (depth i.z))) ^ 2 := by
      have eq : Real.exp (depth i.z / 2) ^ 2 = Real.exp (depth i.z) := by
        rw [sq, ← Real.exp_add, add_halves]
      rw [← eq]; ring
    _ ≤ _ := by
      gcongr
      exact mul_le_of_le_one_right bp (ble _ le_rfl)

lemma sum_mass_of_dslope (hp : 0 < ρ) (sub : ball y ρ ⊆ Ω)
    {M : ℝ} (hM : 0 ≤ M)
    {S : Finset (Fiber m.f y)} (hs : ∀ i ∈ S, ‖dslope m.f 0 i.z‖ ≤ M) :
    ∑ i ∈ S, m.mass i.z ≤ (‖ratio A R x y‖ ^ 20 * (M * 40 / ρ)) ^ h := by
  let C := ‖ratio A R x y‖ ^ 20 * (M * 40 / ρ)
  have Cp : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ i ∈ S, C ^ h * (ρ / ‖deriv m.f i.z‖ / 40) ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (m.decay_factor hp sub i) (pow_nonneg Cp h))
      rw [mass, weight, norm_pow, norm_div, norm_mul, norm_pow, i.liesOver,
        show depth i.z * h / 2 = h * (depth i.z / 2) by ring, Real.exp_nat_mul,
        ← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      calc
        _ ≤ ‖ratio A R x y‖ ^ 20 * M / ‖deriv m.f i.z‖ * Real.exp (depth i.z / 2) := by
          gcongr; exact hs i hi
        _ = _ := by unfold C; field_simp
    _ ≤ C ^ h := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (pow_nonneg Cp h) (m.cov.packing hp sub S)

private lemma sum_mass (hp : 0 < ρ) (sub : ball y ρ ⊆ Ω)
    (hZ : R ≤ Z) (hy : ‖y‖ ≤ Z) (hd : Decay A R y δ)
    (S : Finset (Fiber m.f y)) :
    ∑ i ∈ S, m.mass i.z ≤
      (Z ^ (100 * (A.card + 2)) * δ ^ 20 / ρ) ^ h := by
  have g := m.region.geo
  have Z1 := g.one_le.trans hZ
  have Zp := one_pos.trans_le Z1
  refine le_trans (m.sum_mass_of_dslope hp sub (by positivity)
    (fun i _ => m.dslope_bound hZ (by rwa [i.liesOver]))) ?_
  have dp := hd.nonneg
  gcongr
  calc
    _ ≤ (Z ^ (3 * (A.card + 2)) * δ) ^ 20 * (Z ^ 22 * Z / ρ) := by
      gcongr
      · exact ratio_bound g m.core_x hZ hy hd
      · linarith [g.large]
    _ = Z ^ (3 * (A.card + 2) * 20 + 23) * δ ^ 20 / ρ := by
      rw [mul_pow, pow_add, pow_mul]
      ring
    _ ≤ _ := by gcongr; omega

def total (y : ℂ) : ℝ :=
  ∑' i : Fiber m.f y, m.mass i.z

lemma total_nonneg (y : ℂ) : 0 ≤ m.total y :=
  tsum_nonneg (fun _ => m.mass_nonneg _)

lemma fiber_empty (hy : y ∉ Ω) : IsEmpty (Fiber m.f y) :=
  ⟨fun i => hy (i.liesOver ▸ m.cov.maps i.mem)⟩

lemma total_out (hy : y ∉ Ω) : m.total y = 0 := by
  have := m.fiber_empty hy
  simp [total]

lemma summable_mass (y : ℂ) : Summable (fun i : Fiber m.f y => m.mass i.z) := by
  by_cases hy : y ∈ Ω
  · obtain ⟨_, hp, sub⟩ := Metric.isOpen_iff.mp m.region.open_target y hy
    exact summable_of_sum_le (fun _ => m.mass_nonneg _)
      (m.sum_mass hp sub (le_max_left ..) (le_max_right ..) (.inl rfl))
  · have := m.fiber_empty hy
    let : Fintype (Fiber m.f y) := Fintype.ofIsEmpty
    exact (hasSum_fintype _).summable

lemma sum_mass_le_total (S : Finset (Fiber m.f y)) :
    ∑ i ∈ S, m.mass i.z ≤ m.total y :=
  (m.summable_mass y).sum_le_tsum _ (fun _ _ => m.mass_nonneg _)

lemma total_bound (hp : 0 < ρ) (sub : ball y ρ ⊆ Ω)
    (hZ : R ≤ Z) (hy : ‖y‖ ≤ Z) (hd : Decay A R y δ) :
    m.total y ≤ (Z ^ (100 * (A.card + 2)) * δ ^ 20 / ρ) ^ h :=
  (m.summable_mass y).tsum_le_of_sum_le (m.sum_mass hp sub hZ hy hd)

lemma locally_bounded_total (hy : y ∈ Ω) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 y, m.total w ≤ C := by
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp m.region.open_target y hy
  let Z := max R (‖y‖ + r)
  refine ⟨(Z ^ (100 * (A.card + 2)) * 1 ^ 20 / (r/2)) ^ h, ?_⟩
  filter_upwards [ball_mem_nhds y (half_pos hr)] with w hw
  rw [mem_ball] at hw
  exact m.total_bound (half_pos hr) ((ball_subset_ball' (by linarith)).trans sub)
    (le_max_left ..)
    (le_trans (by rw [dist_eq_norm] at hw; linarith [norm_le_norm_sub_add w y]) (le_max_right ..))
    (.inl rfl)

lemma total_core {w : U A} (hw : InCore R w) :
    m.total w ≤ (R ^ (110 * (A.card + 2))) ^ h := by
  have R1 := m.region.geo.one_le
  have Rp := one_pos.trans_le R1
  refine (m.total_bound (by positivity) (m.region.margin hw) le_rfl hw.norm_le (.inl rfl)).trans ?_
  rw [one_pow, mul_one, one_div, div_inv_eq_mul, ← pow_add]
  gcongr; omega

lemma total_full (full : U (holes A R) ⊆ Ω)
    (hZ : R ≤ Z) (hy : ‖y‖ ≤ Z) (hd : Decay A R y δ) :
    m.total y ≤ Z ^ (100 * (A.card + 2) * h) * δ ^ 2 := by
  have Zp := m.region.geo.pos.trans_le hZ
  by_cases hy' : y ∈ Ω
  case neg => rw [m.total_out hy']; positivity
  obtain ⟨a, ha, hmin⟩ := (holes A R).exists_min_image (dist y) ⟨_, holes_left A R⟩
  let d := min 1 (dist y a)
  have dp : 0 < d := lt_min one_pos (dist_pos.mpr (fun he => m.region.sub hy' (he.symm ▸ ha)))
  have d1 : d ≤ 1 := min_le_left ..
  have sd (b) (hb : b ∈ holes A R) : d ≤ dist y b :=
    (min_le_right ..).trans (hmin b hb)
  have sub : ball y d ⊆ Ω := by
    intro z hz
    rw [mem_ball, dist_comm] at hz
    exact full (fun he => hz.not_ge (sd z he))
  have ddec : Decay A R y d := by
    rcases min_choice 1 (dist y a) with e | e
    · exact .inl e
    · exact .inr ⟨a, ha, e⟩
  have dd : d ≤ δ := by
    rcases hd with rfl | ⟨_, hb, rfl⟩
    · exact d1
    · exact sd _ hb
  refine (m.total_bound dp sub hZ hy ddec).trans ?_
  rw [mul_div_assoc, show d^20 / d = d^19 by field_simp, mul_pow, ← pow_mul, ← pow_mul]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one dp.le d1 (show 2 ≤ 19 * h by have := m.four; omega)).trans
      (pow_le_pow_left₀ dp.le dd _)) (by positivity)

/-! ## Near-diagonal dominance -/

private lemma dist_dslope (z : ℂ) :
    dist (m.f z) x = ‖z‖ * ‖dslope m.f 0 z‖ := by
  rw [dist_eq_norm, ← m.cov.base, ← sub_smul_dslope, norm_smul, sub_zero]

private lemma small_two (g : Geometry A R) : 1 / R^2 < 1/2000 :=
  one_div_lt_one_div_of_lt (by norm_num)
    (lt_of_lt_of_le (show (2000:ℝ) < 100^2 by norm_num)
      (pow_le_pow_left₀ (by norm_num) g.large _))

variable {s : ℂ → ℂ}

private lemma small_branch (hs : Branch m.f D (ball (x : ℂ) (1 / R^2)) s)
    (sx : s x = 0) (hz : ‖z‖ < 1 / R^24) :
    s (m.f z) = z := by
  have g := m.region.geo
  have Rp := g.pos
  have lt : 1 / R^24 < 1/2000 :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ g.one_le (by decide))) (small_two g)
  have sub : ball 0 (1 / R^24) ⊆ D := ball_subset_ball (by linarith)
  have map : MapsTo m.f (ball 0 (1 / R^24)) (ball (x : ℂ) (1 / R^2)) := by
    intro w hw
    rw [mem_ball, m.dist_dslope]
    have le := m.local_dslope (by norm_num : ‖(0 : ℂ)‖ ≤ _) (ball_subset_ball lt.le hw)
    calc
      _ ≤ ‖w‖ * R^22 := by gcongr
      _ < 1 / R^24 * R^22 := by gcongr; exact mem_ball_zero_iff.mp hw
      _ = _ := by field_simp
  exact (m.cov.lift_unique differentiableOn_id (hs.diff.comp (m.cov.diff.mono sub) map)
    (fun _ hw => (hs.rightInv (map hw)).symm) (mem_ball_self (by positivity)) zero_D
    (by rw [Function.comp_apply, m.cov.base, sx]; rfl) (mem_ball_zero_iff.mpr hz)).symm

private lemma off_dslope (hs : Branch m.f D (ball (x : ℂ) (1 / R^2)) s)
    (sx : s x = 0) (hy : dist y x ≤ 1 / overhead R)
    (i : Fiber m.f y) (hne : i.z ≠ s y) :
    ‖dslope m.f 0 i.z‖ ≤ 1 / R^176 := by
  have lo : 1 / R^24 ≤ ‖i.z‖ := by
    by_contra! bad
    exact hne ((m.small_branch hs sx bad).symm.trans (congrArg _ i.liesOver))
  have Rp := m.region.geo.pos
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 1 / R^24)]
  calc
    _ ≤ ‖i.z‖ * ‖dslope m.f 0 i.z‖ := by gcongr
    _ ≤ 1 / overhead R := by rw [← m.dist_dslope, i.liesOver]; exact hy
    _ = _ := by rw [one_div_mul_one_div, ← pow_add]; rfl

private lemma direct_lower (hs : Branch m.f D (ball (x : ℂ) (1 / R^2)) s)
    (sx : s x = 0) (hy : dist y x ≤ 1 / overhead R) (hy' : y ∈ ball (x : ℂ) (1 / R^2)) :
    depth (s y) ≤ 1 ∧
      (‖ratio A R x y‖ ^ 20 / R^24) ^ h ≤ ‖m.weight (s y)‖ := by
  have g := m.region.geo
  have Rp := g.pos
  have d := Complex.dist_le_div_mul_dist_of_mapsTo_ball hs.diff
    (R₂ := 1) (by rw [sx]; exact hs.maps.mono_right ball_subset_closedBall) hy'
  rw [sx, dist_zero_right, one_div_one_div] at d
  have ly : ‖s y‖ ≤ 1/2000 := by
    refine d.trans (le_trans ?_ (small_two g).le)
    calc
      _ ≤ R^2 * (1 / overhead R) := by gcongr
      _ ≤ R^2 * (1 / R^4) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ g.one_le (by decide))) (by positivity)
      _ = _ := by field_simp
  constructor
  · rw [← neg_le_neg_iff, ← Real.exp_le_exp, exp_depth (hs.maps hy'), Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num) |>.mpr (Real.add_one_le_exp 1)).trans
      (by linarith)
  have hi : ‖deriv m.f (s y)‖ ≤ R^22 := by
    rw [← dslope_same]
    exact m.local_dslope ly (mem_ball_self (by norm_num))
  have lo : 1 / R^2 ≤ ‖dslope m.f 0 (s y)‖ := by
    by_cases e : s y = 0
    · rw [e, dslope_same]
      exact m.cov.lower_deriv zero_D (by positivity)
        (by rw [m.cov.base]; exact m.region.margin m.core_x)
    rw [div_le_iff₀' (by positivity)]
    have ds := m.dist_dslope (s y)
    rw [hs.rightInv hy'] at ds
    rw [ds] at d
    exact le_of_mul_le_mul_left (by linarith) (norm_pos_iff.mpr e)
  rw [weight, norm_pow, norm_div, norm_mul, norm_pow, hs.rightInv hy']
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have dp := norm_pos_iff.mpr (m.cov.deriv_ne_zero (hs.maps hy'))
  calc
    _ = ‖ratio A R x y‖ ^ 20 * (1 / R^2) / R^22 := by field_simp
    _ ≤ _ := by gcongr

set_option maxRecDepth 5000 in
/-- Near x, the inverse branch through 0 dominates exponentially
over the rest of the fibre. -/
theorem dominant {w : U A} (hw : InCore R w) (hy : dist x w ≤ 1 / overhead R) :
    (w : ℂ) ∈ ball (x : ℂ) (1 / R^2) ∧
    ∃ (s : ℂ → ℂ) (i : Fiber m.f w),
      Branch m.f D (ball (x : ℂ) (1 / R^2)) s ∧ s x = 0 ∧ s w = i.z ∧ depth i.z ≤ 1 ∧
      1 ≤ ‖m.weight i.z‖ * (R ^ (110 * (A.card + 2))) ^ h ∧
      ∀ S : Finset (Fiber m.f w), i ∉ S →
        ∑ j ∈ S, ‖m.weight j.z‖ ≤ (1/10 : ℝ) ^ h * ‖m.weight i.z‖ := by
  have g := m.region.geo
  have Rp := g.pos
  rw [dist_comm] at hy
  have hy' : (w : ℂ) ∈ ball (x : ℂ) (1 / R^2) :=
    hy.trans_lt (one_div_lt_one_div_of_lt (pow_pos Rp 2)
      (show R^2 < R^200 from pow_lt_pow_right₀ (by linarith [g.large]) (by decide)))
  obtain ⟨s, hs, sx⟩ := m.cov.branch_at (m.region.margin m.core_x)
    (mem_ball_self (by positivity)) ⟨0, zero_D, m.cov.base⟩
  let i : Fiber m.f w := ⟨s w, hs.maps hy', hs.rightInv hy'⟩
  obtain ⟨l, lo⟩ := m.direct_lower hs sx hy hy'
  refine ⟨hy', s, i, hs, sx, rfl, l, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right lo (by positivity))
    rw [← mul_pow]
    apply one_le_pow₀
    calc
      1 ≤ (‖ratio A R x w‖ * R ^ (3 * (A.card + 2))) ^ 20 :=
        one_le_pow₀ (ratio_lower g m.core_x hw)
      _ = ‖ratio A R x w‖ ^ 20 / R^24 * R ^ (24 + 3 * (A.card + 2) * 20) := by
        rw [mul_pow, pow_add, pow_mul R (3 * (A.card + 2)), ← mul_assoc,
          div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g.one_le (by omega)) (by positivity)
  · intro S hS
    have ds (j) (hj : j ∈ S) := m.off_dslope hs sx hy j
      (fun e => hS ((Fiber.ext e : j = i) ▸ hj))
    refine le_trans (Finset.sum_le_sum fun j _ => m.norm_weight_le j.mem) ?_
    refine (m.sum_mass_of_dslope (by positivity) (m.region.margin hw) (by positivity) ds).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by positivity))
    rw [← mul_pow, mul_comm (1 / 10 : ℝ), div_eq_mul_one_div (‖ratio A R x w‖ ^ 20),
      mul_assoc]
    refine pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
    field_simp
    exact le_trans (by norm_num : (40:ℝ)*10 ≤ 100^2)
      ((pow_le_pow_left₀ (by norm_num) g.large _).trans (pow_le_pow_right₀ g.one_le (by decide)))

/-! ## Finite cutoff -/

private lemma finite_cut (y : ℂ) (T : ℝ) :
    {i : Fiber m.f y | depth i.z ≤ T}.Finite := by
  by_cases hy : y ∈ Ω
  case neg =>
    have := m.fiber_empty hy
    exact toFinite _
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp m.region.open_target y hy
  have sub' : closedBall 0 (1 - Real.exp (-T)) ⊆ D :=
    closedBall_subset_ball (by linarith [Real.exp_pos (-T)])
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    ((m.cov.diff.deriv open_D).continuousOn.mono sub')
  have summ := summable_of_sum_le (fun i => by positivity) (m.cov.packing hr sub)
  have ev : ∀ᶠ i : Fiber m.f y in cofinite, ¬ depth i.z ≤ T := by
    filter_upwards [summ.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (by positivity : 0 < (r / max 1 C / 40)^2))]
      with i hi he
    have b := hC i.z (mem_closedBall_zero_iff.mpr (by
      linarith [exp_depth i.mem, Real.exp_le_exp.mpr (neg_le_neg he)]))
    have := norm_pos_iff.mpr (m.cov.deriv_ne_zero i.mem)
    apply not_le_of_gt hi
    gcongr
    exact b.trans (le_max_right ..)
  exact (mem_cofinite.mp ev).subset fun _ he hn => hn he

def cut (y : ℂ) (T : ℝ) : Finset (Fiber m.f y) :=
  (m.finite_cut y T).toFinset

lemma mem_cut {T : ℝ} {i : Fiber m.f y} :
    i ∈ m.cut y T ↔ depth i.z ≤ T := by simp [cut]

end Model

end OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare

end
end

-- OAI.NumberTheory.Transcendence.Curves.Localization.ModerateSpec
section

/-!
# Moderate growth version of localization (specification)

With a *global* growth condition one can get exact norm inequalities
and doesn't need the `Extends` test. In fact this result can be used
to supply the latter test for other bundles sharing the same geometry.

* `ModerateClaim`: main ingredient.
* `ModerateClaim.with_multiplier`: allow a weight in the growth
  bound (e.g., a polynomial clearing poles).
-/

noncomputable section

open Path.Homotopic.Quotient

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

/-- Extra exponent allowed in the moderate bound. -/
private theorem extraWitness (A : Finset ℂ) : ∃ n : ℕ, n = 1000 * (A.card + 2) :=
  ⟨_, rfl⟩

def extra (A : Finset ℂ) : ℕ := (extraWitness A).choose

theorem extra_eq (A : Finset ℂ) : extra A = 1000 * (A.card + 2) :=
  (extraWitness A).choose_spec

section
variable {A : Finset ℂ} {x : U A} {M : Type*}

/-- Analytic continuation condition on a function of path classes
from a fixed point; as in `Test`. -/
def Hol [NormedAddCommGroup M] [NormedSpace ℂ M] (q : ∀ y, πpath x y → M) : Prop :=
  ∀ {y} (p : πpath x y),
    AnalyticAt ℂ (fun z => q _ (p.trans (direct y (toU A z)))) (y : ℂ)

end

/-- Efficient polynomial gauges from moderate multivalued sections.

Given a germ admitting analytic continuation with a polynomial
growth bound, its central value can be matched by a polynomial with
pointwise seminorms bounded using those of the continuation values.
The degree overhead and loss factor are independent of the dimension
and the growth constant. -/
class ModerateClaim : Prop where
  extend {A : Finset ℂ} {R : ℝ}
    {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    {x : U A} {q : ∀ y, πpath x y → M} {d : ℕ} :
    Geometry A R → InCore R x → Hol q →
    (∃ C : ℝ, ∀ y p, ‖q y p‖ ≤ C * (1 + ‖(y : ℂ)‖) ^ d) →
    ∃ P : ℂ → M, Poly (d + extra A) P ∧ P x = q x (.refl x) ∧
      ∀ y, InCore R y → ∀ (N : Seminorm ℂ M) (B : ℝ), (∀ p, N (q y p) ≤ B) →
        N (P y) ≤ R ^ extra A * B

variable {A : Finset ℂ} {x : U A}

lemma Hol.smul {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {q : ∀ y, πpath x y → M} (hq : Hol q)
    {D : ℂ → ℂ} (hD : ∀ y : U A, AnalyticAt ℂ D (y : ℂ)) :
    Hol (x := x) (fun y p => D y • q y p) := by
  intro y p
  refine AnalyticAt.smul ?_ (hq p)
  exact (hD y).congr ((eventually_coe_toU y).mono fun z hz => congrArg D hz.symm)

variable [ModerateClaim] {R : ℝ}
variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]

lemma ModerateClaim.with_multiplier
    {D : ℂ → ℂ} (hD : ∀ y : U A, AnalyticAt ℂ D (y : ℂ)) (hxD : D x ≠ 0)
    (hg : Geometry A R) (hx : InCore R x)
    {q : ∀ y, πpath x y → M} (hq : Hol q)
    {d : ℕ} (hgr : ∃ C : ℝ, ∀ (y : U A) p, ‖D y‖ * ‖q y p‖ ≤ C * (1 + ‖(y : ℂ)‖) ^ d) :
    ∃ P : ℂ → M, Poly (d + extra A) P ∧ P x = q x (.refl x) ∧
      ∀ y, InCore R y → ∀ (N : Seminorm ℂ M) (B : ℝ), (∀ p, N (q y p) ≤ B) →
        N (P y) ≤ R ^ extra A * (‖D y‖ / ‖D x‖) * B := by
  let f (y : U A) (p : πpath x y) := (D y / D x) • q y p
  have hf : Hol f := hq.smul (D := fun z => D z / D x) fun y =>
    (hD y).div analyticAt_const hxD
  have hfgr : ∃ C : ℝ, ∀ y p, ‖f y p‖ ≤ C * (1 + ‖(y : ℂ)‖) ^ d := by
    obtain ⟨C, hC⟩ := hgr
    refine ⟨C / ‖D x‖, fun y p => ?_⟩
    dsimp only [f]
    rw [norm_smul, norm_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hC y p) (norm_nonneg _)
  obtain ⟨P, hpoly, hPx, hP⟩ := ModerateClaim.extend hg hx hf hfgr
  refine ⟨P, hpoly, ?_, ?_⟩
  · simpa [f, hxD] using hPx
  · intro y hy N B hB
    rw [mul_assoc]
    apply hP y hy N
    intro p
    dsimp only [f]
    rw [map_smul_eq_mul, norm_div]
    exact mul_le_mul_of_nonneg_left (hB p) (by positivity)

set_option maxRecDepth 5000 in
omit [ModerateClaim] in
/-- A single loss bound works in `with_multiplier`, independently of
the two evaluation points. -/
lemma exists_bound_moderate_multiplier
    {D : ℂ → ℂ} (hD : ∀ y : U A, ContinuousAt D (y : ℂ))
    (hne : ∀ y : U A, D y ≠ 0)
    (hR : 0 < R) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y : U A, InCore R x → InCore R y →
      R ^ extra A * (‖D y‖ / ‖D x‖) ≤ L := by
  have hd : Continuous (fun y : U A => D y) := continuous_iff_continuousAt.mpr fun y =>
    (hD y).comp continuous_subtype_val.continuousAt
  have hc : Continuous (fun p : U A × U A => R ^ extra A * (‖D p.2‖ / ‖D p.1‖)) :=
    continuous_const.mul ((hd.comp continuous_snd).norm.div (hd.comp continuous_fst).norm
      (fun _ => norm_ne_zero_iff.mpr (hne _)))
  obtain ⟨L, hL⟩ := ((isCompact_core A hR).prod (isCompact_core A hR)).bddAbove_image hc.continuousOn
  exact ⟨max L 1, lt_max_of_lt_right one_pos, fun x y hx hy =>
    (hL ⟨(x,y), ⟨hx,hy⟩, rfl⟩).trans (le_max_left ..)⟩

end OAI.NumberTheory.Transcendence.Curves.Kernel

end
end

-- OAI.NumberTheory.Transcendence.Curves.Localization.Trace
section

/-!
# Analyticity of the trace

For suitable continuations, evaluate them along the paths provided by
the projecting disc and sum with the localization weights. We give
growth and holomorphy statements for this pushforward. This already
gives two of the main claims: moderate localization and sheet separation.
-/

noncomputable section

open Set Filter Metric Path.Homotopic.Quotient
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare.Model

open Disc

variable {A : Finset ℂ} {R : ℝ} {Ω : Set ℂ} {x : U A} {h : ℕ}
  (m : Model Ω R h x)

/-! ## Paths -/

private abbrev pt {y : U A} (i : Fiber m.f y) : D := ⟨i.z, i.mem⟩

private def discMap : C(D, U A) where
  toFun z := ⟨m.f z, m.region.subU (m.cov.maps z.prop)⟩
  continuous_toFun := m.cov.diff.continuousOn.domRestrict.subtype_mk _

variable {y w v : U A}

private lemma pt_eq (i : Fiber m.f y) : y = m.discMap (m.pt i) := Subtype.ext i.liesOver.symm

private lemma convex_D : Convex ℝ D := convex_ball ..

private def link (i : Fiber m.f y) (j : Fiber m.f w) : πpath y w :=
  ((segPath (m.pt i) (m.pt j) (convex_D.segment_subset i.mem j.mem)).map
    m.discMap).cast (m.pt_eq i) (m.pt_eq j)

def origin : Fiber m.f x :=
  ⟨0, zero_D, m.cov.base⟩

def path (i : Fiber m.f y) : πpath x y :=
  m.link m.origin i

private lemma link_eq (i : Fiber m.f y) (j : Fiber m.f w) (p : Path (m.pt i) (m.pt j)) :
    m.link i j = .mk ((p.map m.discMap.continuous).cast (m.pt_eq i) (m.pt_eq j)) := by
  rw [link, mk_cast, mk_map]
  exact congrArg (fun q => (q.map m.discMap).cast (m.pt_eq i) (m.pt_eq j))
    (πpath.allEq_of_convex convex_D _ (.mk p))

private lemma link_trans (i : Fiber m.f y) (j : Fiber m.f w) (k : Fiber m.f v) :
    (m.link i j).trans (m.link j k) = m.link i k := by
  rw [link, link, link, ← πpath.cast_trans, ← πpath.map_trans]
  rw [segPath_trans convex_D subset_rfl (m.pt i).prop (m.pt j).prop (m.pt k).prop]

lemma path_origin : m.path m.origin = refl x := by
  have e := m.link_trans m.origin m.origin m.origin
  exact πpath.trans_left_cancel _ (e.trans (trans_refl _).symm)

/-- Continuation along a branch. -/
lemma path_trans {B : Set ℂ} (hc : Convex ℝ B) (sub : B ⊆ Ω)
    (hy : (y : ℂ) ∈ B) (hw : (w : ℂ) ∈ B)
    {s : ℂ → ℂ} (hs : Branch m.f D B s)
    {i : Fiber m.f y} {j : Fiber m.f w} (hi : s y = i.z) (hj : s w = j.z) :
    (m.path i).trans (direct y w) = m.path j := by
  suffices e : m.link i j = direct y w by
    rw [← e]
    exact m.link_trans m.origin i j
  let S (z : B) : D := ⟨s z, hs.maps z.2⟩
  have cs : Continuous S := hs.diff.continuousOn.domRestrict.subtype_mk _
  let p := segPathRep (s := B) ⟨y, hy⟩ ⟨w, hw⟩ (hc.segment_subset hy hw)
  let q : Path (m.pt i) (m.pt j) :=
    (p.map cs).cast (Subtype.ext hi.symm) (Subtype.ext hj.symm)
  rw [m.link_eq i j q]
  refine eq_direct hc (sub.trans m.region.subU) fun b => ?_
  change m.f (s (p b)) ∈ B
  rw [hs.rightInv (p b).2]
  exact (p b).2

/-- To bound the path complexity it suffices to get a motion estimate
for projection along some curve in the disc. -/
lemma short_of_lift (i : Fiber m.f y)
    {g : unitInterval → ℂ} (g0 : g 0 = 0) (g1 : g 1 = i.z)
    (cg : Continuous g) (hg : ∀ t, g t ∈ D)
    {n : ℕ} (hn : 0 < n) {S : ℝ}
    (h : ∀ s t : unitInterval, dist s t ≤ 1 / (n : ℝ) →
      ∀ a b : U A, m.f (g s) = a → m.f (g t) = b → Edge S a b) :
    Short S n (m.path i) := by
  let p : Path (m.pt m.origin) (m.pt i) :=
    { toFun := fun t => ⟨g t, hg t⟩
      continuous_toFun := cg.subtype_mk _
      source' := Subtype.ext g0
      target' := Subtype.ext g1 }
  rw [path, m.link_eq _ _ p]
  exact short_of_motion hn fun s t d => h s t d _ _ rfl rfl

/-! ## Fibre sum and bounds -/

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]

/-- Single term at a point above y. -/
def term (q : πpath x y → M) (i : Fiber m.f y) : M :=
  m.weight i.z • q (m.path i)

/-- Trace with given data on a single fibre. -/
def fiberSum (q : πpath x y → M) : M :=
  ∑' i, m.term q i

lemma term_origin (q : πpath x x → M) :
    m.term q m.origin = q (refl x) := by
  rw [term, path_origin]
  simp [origin, m.weight_zero]

lemma term_off_origin (q : πpath x x → M) (i : Fiber m.f x) (hi : i ≠ m.origin) :
    m.term q i = 0 := by
  rw [term, m.weight_diag (fun e => hi (Fiber.ext e)) i.liesOver, zero_smul]

lemma fiberSum_diag (q : πpath x x → M) :
    m.fiberSum q = q (refl x) := by
  rw [fiberSum, tsum_eq_single _ (m.term_off_origin q), m.term_origin]

variable {q : πpath x y → M} {C : ℝ}

private lemma seminorm_sum {N : Seminorm ℂ M} (hC : 0 ≤ C) (s : Finset (Fiber m.f y))
    (hq : ∀ i ∈ s, N (q (m.path i)) ≤ Real.exp (depth i.z * h / 2) * C) :
    N (∑ i ∈ s, m.term q i) ≤ m.total y * C := by
  refine (seminorm_sum_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (m.sum_mass_le_total s) hC))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [term, map_smul_eq_mul, mass, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq i hi) (norm_nonneg _)

lemma seminorm_fiberSum [FiniteDimensional ℂ M]
    (N : Seminorm ℂ M) (hC : 0 ≤ C)
    (hq : ∀ i, N (q (m.path i)) ≤ Real.exp (depth i.z * h / 2) * C) :
    N (m.fiberSum q) ≤ m.total y * C := by
  by_cases h : Summable (m.term q)
  · exact le_of_tendsto ((continuous_seminorm N).continuousAt.tendsto.comp h.hasSum)
      (.of_forall fun s => m.seminorm_sum hC s (fun i _ => hq i))
  rw [fiberSum, tsum_eq_zero_of_not_summable h, map_zero]
  exact mul_nonneg (m.total_nonneg y) hC

lemma tail [FiniteDimensional ℂ M]
    (hsum : Summable (m.term q)) (N : Seminorm ℂ M) (hC : 0 ≤ C)
    (s : Finset (Fiber m.f y))
    (hq : ∀ i ∉ s, N (q (m.path i)) ≤ Real.exp (depth i.z * h / 2) * C) :
    N (m.fiberSum q - ∑ i ∈ s, m.term q i) ≤ m.total y * C := by
  classical
  refine le_of_tendsto ((continuous_seminorm N).continuousAt.tendsto.comp
    (hsum.hasSum.sub_const _)) ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [Function.comp_apply, ← Finset.sum_sdiff_eq_sub ht]
  exact m.seminorm_sum hC _ fun i hi => hq i (Finset.mem_sdiff.mp hi).2

/-- Growth for convergence of the fibre sum. -/
def Growth (q : πpath x y → M) (C : ℝ) : Prop :=
  ∀ i, ‖q (m.path i)‖ ≤ Real.exp (depth i.z * h / 2) * C

omit [NormedSpace ℂ M] in
lemma growth_of_bounded (hC : 0 ≤ C) (hq : ∀ p, ‖q p‖ ≤ C) :
    m.Growth q C :=
  fun i => (hq _).trans (le_mul_of_one_le_left hC
    (Real.one_le_exp (by have := depth_nonneg i.mem; positivity)))

lemma summable_term [CompleteSpace M] (hq : m.Growth q C) :
    Summable (m.term q) := by
  refine ((m.summable_mass y).mul_right C).of_norm_bounded fun i => ?_
  rw [term, norm_smul, mass, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq i) (norm_nonneg _)

lemma norm_fiberSum [FiniteDimensional ℂ M] (hC : 0 ≤ C) (hq : m.Growth q C) :
    ‖m.fiberSum q‖ ≤ m.total y * C :=
  m.seminorm_fiberSum (normSeminorm ℂ M) hC hq

/-! ## Analytic trace -/

open Classical in
/-- Trace, extended by zero to the punctures. -/
def push (q : ∀ y, πpath x y → M) (z : ℂ) : M :=
  if h : z ∈ U A then m.fiberSum (q ⟨z,h⟩) else 0

variable {u : ∀ y, πpath x y → M}

lemma push_at (u : ∀ y, πpath x y → M) (v : U A) :
    m.push u v = m.fiberSum (u v) :=
  dite_eq_left v.prop

lemma push_diag (u : ∀ y, πpath x y → M) :
    m.push u x = u x (refl x) := by
  rw [push_at, fiberSum_diag]

lemma norm_push [FiniteDimensional ℂ M] {z : ℂ}
    (hC : 0 ≤ C) (hq : ∀ hz : z ∈ U A, m.Growth (u ⟨z,hz⟩) C) :
    ‖m.push u z‖ ≤ m.total z * C := by
  unfold push
  split
  · exact m.norm_fiberSum hC (hq _)
  · rw [norm_zero]; exact mul_nonneg (m.total_nonneg _) hC

/-- Analytic continuation on the set V. -/
def Continues (u : ∀ y, πpath x y → M) (V : Set ℂ) : Prop :=
  ∀ (y : U A), (y : ℂ) ∈ V → ∀ p : πpath x y,
    AnalyticAt ℂ (fun z => u _ (p.trans (direct y (toU A z)))) (y : ℂ)

variable {V : Set ℂ}

private lemma continuesOn {B : Set ℂ} (hu : Continues u V)
    (hc : Convex ℝ B) (sub : B ⊆ U A) (sub' : B ⊆ V)
    (hy : (y : ℂ) ∈ B) (p : πpath x y) :
    DifferentiableOn ℂ (fun z => u _ (p.trans (direct y (toU A z)))) B := by
  intro z hz
  let w : U A := ⟨z,sub hz⟩
  apply DifferentiableAt.differentiableWithinAt
  apply AnalyticAt.differentiableAt
  refine (hu w (sub' hz) (p.trans (direct y w))).congr ?_
  have seg : segment ℝ (y : ℂ) w ⊆ U A := (hc.segment_subset hy hz).trans sub
  filter_upwards [(tendsto_toU w).eventually (eventually_direct_trans seg)] with b hb
  rw [trans_assoc, hb]

/-- The pushforward is differentiable in the region wherever the data
give analytic continuations obeying a locally uniform growth condition. -/
theorem push_diff [CompleteSpace M] {z : ℂ} (hz : z ∈ Ω)
    (hV : V ∈ 𝓝 z) (hu : Continues u V) (hC : 0 ≤ C)
    (hgr : ∀ᶠ b in 𝓝 z, ∀ hb : b ∈ U A, m.Growth (u ⟨b,hb⟩) C) :
    DifferentiableAt ℂ (m.push u) z := by
  obtain ⟨B, hB⟩ := m.locally_bounded_total hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (m.region.open_target.mem_nhds hz) hV) (hB.and hgr))
  have sub : ball z r ⊆ Ω := fun _ hb => (hball hb).1.1
  have subU := sub.trans m.region.subU
  let y : U A := ⟨z,m.region.subU hz⟩
  have hy : (y : ℂ) ∈ ball z r := mem_ball_self hr
  obtain ⟨s, hs, hsi, equiv⟩ := m.cov.branches hr sub
  let g (i : Fiber m.f y) (b : ℂ) :=
    m.weight (s i b) • u _ ((m.path i).trans (direct y (toU A b)))
  have gd (i) : DifferentiableOn ℂ (g i) (ball z r) :=
    (m.weight_diff.comp (hs i).diff (hs i).maps).smul
      (continuesOn hu (convex_ball ..) subU (fun _ hb => (hball hb).1.2) hy (m.path i))
  let F (S : Finset (Fiber m.f y)) (b : ℂ) := ∑ i ∈ S, g i b
  have pt (b : ℂ) (hb : b ∈ ball z r) :
      Tendsto (fun S => F S b) atTop (𝓝 (m.push u b)) ∧
      ∀ S, ‖F S b‖ ≤ B * C := by
    let w : U A := ⟨b,subU hb⟩
    have gr : m.Growth (u w) C := (hball hb).2.2 _
    obtain ⟨e, he⟩ : ∃ e : Fiber m.f y ≃ Fiber m.f w, ∀ i, (e i).z = s i w := equiv w hb
    have eq (i : Fiber m.f y) : g i b = m.term (u w) (e i) := by
      change g i w = _
      rw [term, he, ← m.path_trans (convex_ball ..) sub hy
        (show (w : ℂ) ∈ _ from hb) (hs i) (hsi i) (he i).symm]
      unfold g
      rw [toU_coe]
    constructor
    · change HasSum (fun i => g i b) (m.push u w)
      simp only [eq, push_at]
      exact e.hasSum_iff.mpr (m.summable_term gr).hasSum
    · intro S
      calc
        ‖F S b‖ = ‖∑ j ∈ S.map e.toEmbedding, m.term (u w) j‖ := by simp [F, eq]
        _ ≤ m.total w * C := m.seminorm_sum (N := normSeminorm ℂ M) hC _ (fun _ _ => gr _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (hball hb).2.1 hC
  refine DifferentiableOn.differentiableAt ?_ (ball_mem_nhds z hr)
  refine holomorphic_of_bounded (C := B * C) isOpen_ball ?_ (fun b hb => (pt b hb).1)
  exact .of_forall fun S =>
    ⟨DifferentiableOn.fun_sum (fun i _ => gd i), fun b hb => (pt b hb).2 S⟩

/-! ## Untrimmed region -/

variable (M₀ : Model (U (holes A R)) R 4 x)

private lemma moderate_mass {z : ℂ} {δ : ℝ} (hd : Decay A R z δ) :
    M₀.total z ≤ R ^ extra A * (1 + ‖z‖) ^ extra A * δ ^ 2 := by
  have g := M₀.region.geo
  rw [← mul_pow]
  have hz : 1 ≤ 1 + ‖z‖ := by simp
  have hZ : R ≤ R * (1 + ‖z‖) := le_mul_of_one_le_right g.pos.le hz
  have hZ' : ‖z‖ ≤ R * (1 + ‖z‖) :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (zero_le_one.trans hz) g.one_le)
  refine (M₀.total_full subset_rfl hZ hZ' hd).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (g.one_le.trans hZ) (by rw [extra_eq]; omega)) (sq_nonneg _)

variable [FiniteDimensional ℂ M]

set_option maxRecDepth 5000 in
private lemma moderate_diff {z : ℂ}
    (hV : V ∈ 𝓝 z) (hu : Continues u V) (hC : 0 ≤ C)
    (hgr : ∀ᶠ b in 𝓝 z, ∀ hb : b ∈ U A, M₀.Growth (u ⟨b,hb⟩) C) :
    DifferentiableAt ℂ (M₀.push u) z := by
  by_cases hz : z ∈ holes A R
  case neg => exact M₀.push_diff hz hV hu hC hgr
  have vz : M₀.push u z = 0 := by
    have h := M₀.norm_push hC hgr.self_of_nhds
    rw [M₀.total_out (fun hn => hn hz), zero_mul, norm_le_zero_iff] at h
    exact h
  let g (b : ℂ) := R ^ extra A * (1 + ‖b‖) ^ extra A * dist b z * C
  have cg : Continuous g := by unfold g; fun_prop
  have gz : g z = 0 := by simp [g]
  refine (hasDerivAt_iff_tendsto_slope.mpr
    (squeeze_zero_norm' ?_ (gz ▸ cg.continuousWithinAt.tendsto))).differentiableAt
  filter_upwards [hgr.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with b hb hne
  rw [slope_def_module, vz, sub_zero, norm_smul, norm_inv, ← dist_eq_norm,
    inv_mul_le_iff₀ (dist_pos.mpr hne)]
  refine (M₀.norm_push hC hb).trans ?_
  refine (mul_le_mul_of_nonneg_right (M₀.moderate_mass (.inr ⟨z,hz,rfl⟩)) hC).trans ?_
  unfold g
  exact le_of_eq (by ring)

private lemma moderate_poly {d : ℕ} (hu : Hol u) (hC : 0 ≤ C)
    (hg : ∀ y p, ‖u y p‖ ≤ C * (1 + ‖(y : ℂ)‖) ^ d) :
    Poly (d + extra A) (M₀.push u) := by
  have diff : Differentiable ℂ (M₀.push u) := by
    intro z
    refine M₀.moderate_diff univ_mem (fun _ _ => hu)
      (by positivity : 0 ≤ C * (1 + (‖z‖ + 1)) ^ d) ?_
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖z‖ < ‖z‖ + 1 by simp))] with b hb hb'
    exact M₀.growth_of_bounded (by positivity) fun p => (hg _ p).trans (by gcongr)
  refine Poly.of_growth diff (C := R ^ extra A * C) (fun z => ?_)
  have ub := M₀.moderate_mass (z := z) (.inl rfl)
  refine le_trans (M₀.norm_push (by positivity : 0 ≤ C * (1 + ‖z‖) ^ d)
    (fun _ => M₀.growth_of_bounded (by positivity) (hg _))) ?_
  refine (mul_le_mul_of_nonneg_right ub (by positivity)).trans ?_
  rw [pow_add]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare.Model

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

open Poincare

theorem ModerateClaim.assemblyStep : ModerateClaim := by
  constructor
  intro A R M _ _ _ x q d hg hx hq hgr
  obtain ⟨C, hC⟩ := hgr
  obtain ⟨m⟩ := exists_model (full_region hg) (h := 4) le_rfl hx
  refine ⟨m.push q, ?_, m.push_diag q, ?_⟩
  · exact m.moderate_poly hq (le_max_right C 0) (fun y p =>
      (hC y p).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
  · intro y hy N B hB
    have hB0 : 0 ≤ B := (apply_nonneg N _).trans (hB (direct x y))
    rw [m.push_at]
    refine (m.seminorm_fiberSum N hB0 (fun i => (hB _).trans
      (le_mul_of_one_le_left hB0 (Real.one_le_exp (by have := depth_nonneg i.mem; positivity))))).trans ?_
    refine mul_le_mul_of_nonneg_right ((m.total_core hy).trans ?_) hB0
    rw [← pow_mul]
    exact pow_le_pow_right₀ hg.one_le (by rw [extra_eq]; omega)

set_option maxRecDepth 5000 in
theorem SeparatorClaim.assemblyStep.{u} : SeparatorClaim.{u} := by
  intro A S T hrefl htrans x s
  classical
  obtain ⟨R, hg, hx⟩ := ((eventually_geometry A).and (eventually_inCore x)).exists
  obtain ⟨m⟩ := exists_model (full_region hg) (h := 4) le_rfl hx
  -- Indicator continuation on the individual fibres.
  let q (y) (i : S y) (p : πpath x y) : ℂ := if i = T p s then 1 else 0
  have growth (y i) : m.Growth (q y i) 1 :=
    m.growth_of_bounded zero_le_one fun p => by unfold q; split <;> simp
  refine ⟨fun y i => m.fiberSum (q y i), ?_, ?_, ?_, ?_⟩
  · simp [m.fiberSum_diag, q, hrefl]
  · intro i hi
    simp [m.fiberSum_diag, q, hrefl, hi]
  · intro y i
    -- Locally, pin down the sheet by direct transport.
    let u (w) := q w (T (direct y w) i)
    have hu : Model.Continues u (bubble y) := by
      intro w hw p
      refine (analyticAt_const (v := u w p)).congr ?_
      have seg := ((convex_bubble y).segment_subset (self_mem_bubble y) hw).trans
        (bubble_subset y)
      filter_upwards [(tendsto_toU w).eventually (eventually_direct_trans seg)] with b hb
      unfold u q
      rw [← hb, htrans, htrans]
      simp
    have diff : DifferentiableOn ℂ (m.push u) (bubble y) := fun _ hz =>
      (m.moderate_diff ((isOpen_bubble y).mem_nhds hz) hu zero_le_one
        (.of_forall fun _ _ => growth _ _)).differentiableWithinAt
    refine (diff.analyticAt ((isOpen_bubble y).mem_nhds (self_mem_bubble y))).congr ?_
    filter_upwards [eventually_coe_toU y] with b hb
    exact (congrArg (m.push u) hb.symm).trans (m.push_at u _)
  · refine ⟨extra A, R ^ extra A, pow_pos hg.pos _, fun y i => ?_⟩
    refine (m.norm_fiberSum zero_le_one (growth y i)).trans ?_
    simpa using m.moderate_mass (z := y) (.inl rfl)

end OAI.NumberTheory.Transcendence.Curves.Kernel

end
end
