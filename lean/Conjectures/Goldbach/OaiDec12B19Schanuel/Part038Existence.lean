import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part008Basis
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part003LocalLaw
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part056TorusInterpolation
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part060Orbit
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part064Multiplicity
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part065Final
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part081Pivot
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part098Proof
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Finset.Sort
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part010Upgrade
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part028General
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part032Specialization
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part035Feasibility
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Places.ShortSums
section

/-!
# Short linear combinations

Either a Gaussian integer linear form separates the target from zero and is small on the given
family, or Gaussian integer vectors admitting short linear combinations span the target.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places.Coupling

open Arith Module Filter Topology Bornology

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

lemma pivot {I : Type} [Fintype I] {s : Set E} (hs : IsBounded s)
    (b : Basis I ℂ E) (hb : ∀ i, b i ∈ s) :
    ∃ a : Basis I ℂ E, (∀ i, a i ∈ s) ∧ ∀ x ∈ s, ∀ i, ‖a.repr x i‖ ≤ 2 := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  let D (v) := ‖b.det v‖
  have hc : Continuous D := b.continuous_toMatrix.matrix_det.norm
  let t := Set.univ.pi (fun _ : I => s)
  have ht : BddAbove (D '' t) :=
    ((IsBounded.pi (fun _ => hs)).isCompact_closure.image hc).bddAbove.mono
      (Set.image_mono subset_closure)
  have h1 : 1 ∈ D '' t := ⟨b, fun i _ => hb i, by simp [D,Basis.det_self]⟩
  have hp : 0 < sSup (D '' t) := zero_lt_one.trans_le (le_csSup ht h1)
  obtain ⟨_, ⟨v,hv,rfl⟩, hd⟩ := exists_lt_of_lt_csSup ⟨_, h1⟩ (half_lt_self hp)
  have pos := (half_pos hp).trans hd
  obtain ⟨a,rfl⟩ := Gauge.exists_basis_det b (norm_pos_iff.mp pos)
  refine ⟨a, fun i => hv i trivial, fun x hx i => ?_⟩
  have h : Function.update (⇑a) i x ∈ t := by
    intro j _
    by_cases h : j = i
    · simpa [h]
    simpa [h] using hv j trivial
  refine le_of_mul_le_mul_left ?_ pos
  refine le_trans ?_ ((le_csSup ht ⟨_,h,rfl⟩).trans (by linarith only [hd]))
  unfold D
  conv_rhs => rw [b.det.eq_smul_basis_det a]
  simp [Gauge.det_update]

lemma compress {s : Set E} (hs : IsBounded s) :
    ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ finrank ℂ E ∧
    ∃ x : J → E, (∀ j, x j ∈ s) ∧
      ∀ y ∈ s, ∃ c : J → ℂ, (∀ j, ‖c j‖ ≤ 2) ∧ ∑ j, c j • x j = y := by
  obtain ⟨u, hu, eq, hi⟩ := exists_linearIndependent ℂ s
  have := hi.finite
  let := Fintype.ofFinite u
  let V := Submodule.span ℂ (Set.range (Subtype.val : u → E))
  have hb : IsBounded ((Subtype.val : V → E) ⁻¹' s) := by
    rw [Metric.isBounded_iff] at *
    exact hs.imp fun _ h => fun _ hx _ hy => h hx hy
  obtain ⟨a,ha,bd⟩ := pivot hb (Basis.span hi)
    (fun i => by rw [Basis.span_apply]; exact hu i.property)
  refine ⟨_, _, hi.fintype_card_le_finrank, fun j => a j, ha, fun y hy => ?_⟩
  let z : V := ⟨y, by simpa [V, eq] using Submodule.subset_span (R := ℂ) hy⟩
  refine ⟨_, bd z hy, ?_⟩
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
    congrArg Subtype.val (a.sum_repr z)

end

lemma closed_gaussian : IsClosed (gaussian : Set ℂ) := by
  let s := Set.range (Int.cast : ℤ → ℝ)
  have h : IsClosed s := Int.isClosedEmbedding_coe_real.isClosed_range
  have e : (gaussian : Set ℂ) = Complex.re ⁻¹' s ∩ Complex.im ⁻¹' s := by
    ext z
    rw [SetLike.mem_coe, mem_gaussian]
    constructor
    · rintro ⟨a,b,rfl⟩
      exact ⟨⟨a,by simp⟩, ⟨b,by simp⟩⟩
    · rintro ⟨⟨a,ha⟩, ⟨b,hb⟩⟩
      exact ⟨a,b,by apply Complex.ext <;> simp [ha,hb]⟩
  rw [e]
  exact (h.preimage Complex.continuous_re).inter (h.preimage Complex.continuous_im)

variable {I J : Type} [Fintype I] [Fintype J]

def combo (x : J → I → ℂ) (z : J → ℂ) := ∑ j, z j • x j

open scoped Matrix Pointwise

lemma torus_exact [TransferLaws] (x : J → I → ℂ) (y : I → ℂ)
    (hy : ∀ p : I → ℂ, (∀ i, p i ∈ gaussian) →
      (∀ j, ‖p ⬝ᵥ x j‖ ≤ 100 * ((Fintype.card I:ℝ)+1)^3) → p ⬝ᵥ y = 0) :
    ∃ z, ‖z‖ ≤ 1 ∧ ∀ i, (y - combo x z) i ∈ gaussian := by
  let s := {g : I → ℂ | ∀ i, g i ∈ gaussian}
  have hs : IsClosed s := by
    unfold s
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => closed_gaussian.preimage (continuous_apply i)
  suffices h : y ∈ combo x '' Metric.closedBall 0 1 + s by
    obtain ⟨_, ⟨z,hz,rfl⟩, g,hg,rfl⟩ := h
    exact ⟨z, by simpa using hz, by rw [add_sub_cancel_left]; exact hg⟩
  have hc : Continuous (combo x) := by unfold combo; fun_prop
  rw [← (hs.add_left_of_isCompact ((isCompact_closedBall ..).image hc)).closure_eq,
    Metric.mem_closure_iff]
  intro ε he
  let X := Matrix.of (fun i j => x j i)
  obtain ⟨z,hz,h⟩ := TransferLaws.torus X y 1 (ε/2) one_pos (half_pos he)
    (fun p hp _ hb => hy p hp fun j => (one_mul _).symm.le.trans (hb j))
  rw [show X *ᵥ z = combo x z by
    ext; simp [combo,X,Matrix.mulVec,dotProduct,mul_comm]] at h
  choose g hg hg' using h
  have hz' := (pi_norm_le_iff_of_nonneg zero_le_one).mpr hz
  refine ⟨combo x z + g, ⟨_,⟨z,by simpa,rfl⟩,g,hg,rfl⟩, ?_⟩
  rw [dist_eq_norm, ← sub_sub]
  exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos he).le).mpr hg') (half_lt_self he)

/-- Short combination cost (ambient dimension plus one atoms,
coefficients at most two). -/
def Short (s : Set (I → ℂ)) (g : I → ℂ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K), Fintype.card K ≤ Fintype.card I + 1 ∧
    ∃ (x : K → I → ℂ) (c : K → ℂ), (∀ k, x k ∈ s) ∧ (∀ k, ‖c k‖ ≤ 2) ∧
      ∑ k, c k • x k = g

lemma short_add {s : Set (I → ℂ)} {x : J → I → ℂ} {y : I → ℂ}
    (hj : Fintype.card J ≤ Fintype.card I) (hx : ∀ j, x j ∈ s) (hy : y ∈ s)
    {z z' : J → ℂ} (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1) :
    Short s (y + (combo x z - combo x z')) := by
  have hh : ‖z - z'‖ ≤ 2 :=
    (norm_sub_le ..).trans (by linarith only [hz,hz'])
  refine ⟨Option J, inferInstance, inferInstance, by simpa,
    (fun j => j.elim y x), (fun j => j.elim 1 (z-z')),
    fun | none => hy | some j => hx j,
    fun | none => by simp | some j => (norm_le_pi_norm _ j).trans hh, ?_⟩
  simp [Fintype.sum_option, sub_smul, combo, Finset.sum_sub_distrib]

theorem dictionary [TransferLaws] {s : Set (I → ℂ)} (hs : IsBounded s)
    {y : I → ℂ} (hy : y ∈ s)
    (test : ∀ p : I → ℂ, (∀ i, p i ∈ gaussian) →
      (∀ a ∈ s, ‖p ⬝ᵥ a‖ ≤ 200 * ((Fintype.card I:ℝ)+1)^4) →
      p ⬝ᵥ y = 0) :
    y ∈ Submodule.span ℂ {g | (∀ i, g i ∈ gaussian) ∧ Short s g} := by
  obtain ⟨J,_,hj,x,hx,rep⟩ := compress hs
  rw [finrank_fintype_fun_eq_card] at hj
  have approx (n : ℕ) := torus_exact x ((n:ℂ) • y) (by
    intro p hp h
    rw [dotProduct_smul, test p hp, smul_zero]
    intro a ha
    obtain ⟨c,hc,rfl⟩ := rep a ha
    rw [dotProduct_sum]
    refine (norm_sum_le_of_le _
      (n := fun _ => 2 * (100 * ((Fintype.card I:ℝ)+1)^3)) (fun j _ => ?_)).trans ?_
    · rw [dotProduct_smul, norm_smul]
      exact mul_le_mul (hc j) (h j) (norm_nonneg _) (by norm_num)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have le : (Fintype.card J:ℝ) ≤ Fintype.card I + 1 := by exact_mod_cast hj.step
      exact (mul_le_mul_of_nonneg_right le (by positivity)).trans_eq (by ring))
  choose z hz zg using approx
  by_contra he
  obtain ⟨f,hf,ker⟩ := Submodule.exists_le_ker_of_notMem he
  let d (n : ℕ) := (n:ℂ) • y - combo x (z n)
  have eq (n) : f (d n) = f (d 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, ← sub_eq_zero, ← map_sub]
      refine ker (Submodule.subset_span
        ⟨fun i => gaussian.sub_mem (zg _ i) (zg _ i), ?_⟩)
      convert short_add hj hx hy (hz n) (hz (n+1)) using 1
      simp only [d, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel
  obtain ⟨n,hn⟩ := exists_nat_gt (((∑ j, ‖f (x j)‖) + ‖f (d 0)‖) / ‖f y‖)
  have le : (n:ℝ) * ‖f y‖ ≤ (∑ j, ‖f (x j)‖) + ‖f (d 0)‖ := by
    rw [← Complex.norm_natCast, ← norm_smul, ← map_smul, ← eq n,
      show (n:ℂ) • y = combo x (z n) + d n from (add_sub_cancel ..).symm, map_add]
    refine (norm_add_le ..).trans (add_le_add_left ?_ _)
    rw [combo,map_sum]
    refine norm_sum_le_of_le _ (fun j _ => ?_)
    rw [map_smul,norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm _ _).trans (hz n))
  exact le.not_gt ((div_lt_iff₀ (norm_pos_iff.mpr hf)).mp hn)

end OAI.NumberTheory.Transcendence.Schanuel.Places.Coupling

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Growth
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Filter Topology

/-- An ultrafilter and a small parameter. -/
structure Pace (ι : Type) where
  U : Ultrafilter ι
  eps : ι → ℝ
  eps_pos (i) : 0 < eps i
  eps_zero : Tendsto eps U (𝓝 0)

variable {ι : Type}

namespace Pace

/-- Growth slower than any positive power of the large parameter
(upper bound only). -/
def Mild (P : Pace ι) (f : ι → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ c : ℝ, 0 < c → ∀ᶠ i in P.U, P.eps i ^ r * f i ≤ c

variable {P : Pace ι} {f g : ι → ℝ}

lemma Mild.of_eventually_le (hf : P.Mild f)
    (h : ∀ᶠ i in P.U, g i ≤ f i) : P.Mild g := fun r hr c hc => by
  filter_upwards [hf r hr c hc, h] with i hi h
  exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (P.eps_pos i).le _)).trans hi

lemma Mild.of_le (hf : P.Mild f) (h : ∀ i, g i ≤ f i) : P.Mild g :=
  hf.of_eventually_le (.of_forall h)

lemma mild_of_rpow_tendsto
    (h : ∀ r : ℝ, 0 < r → Tendsto (fun i => P.eps i ^ r * f i) P.U (𝓝 0)) : P.Mild f :=
  fun r hr _ hc => (h r hr).eventually (ge_mem_nhds hc)

lemma mild_of_tendsto {x : ℝ} (h : Tendsto f P.U (𝓝 x)) : P.Mild f := by
  apply mild_of_rpow_tendsto
  intro r hr
  simpa [Real.zero_rpow hr.ne'] using (P.eps_zero.rpow_const (p := r) (.inr hr.le)).mul h

lemma mild_const (P : Pace ι) (x : ℝ) : P.Mild (fun _ => x) :=
  mild_of_tendsto tendsto_const_nhds

lemma Mild.max (hf : P.Mild f) (hg : P.Mild g) :
    P.Mild (fun i => max (f i) (g i)) := fun r hr c hc => by
  filter_upwards [hf r hr c hc, hg r hr c hc] with i hi hi'
  rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg (P.eps_pos i).le _)]
  exact max_le hi hi'

lemma Mild.rpow_tendsto (hf : P.Mild f) (hn : ∀ i, 0 ≤ f i) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => P.eps i ^ r * f i) P.U (𝓝 0) :=
  tendsto_order.2 ⟨fun _ h => .of_forall fun i =>
    h.trans_le (mul_nonneg (Real.rpow_nonneg (P.eps_pos i).le _) (hn i)),
    fun _ h => (hf r hr _ (half_pos h)).mono fun _ hi => hi.trans_lt (half_lt_self h)⟩

lemma Mild.tendsto (hf : P.Mild f) (hn : ∀ i, 0 ≤ f i) :
    Tendsto (fun i => P.eps i * f i) P.U (𝓝 0) := by
  simpa using hf.rpow_tendsto hn one_pos

lemma Mild.add (hf : P.Mild f) (hg : P.Mild g) :
    P.Mild (fun i => f i + g i) := fun r hr c hc => by
  filter_upwards [hf r hr _ (half_pos hc), hg r hr _ (half_pos hc)] with i hi hi'
  rw [mul_add]
  exact (add_le_add hi hi').trans (add_halves _).le

open Real in
lemma mild_neg_log_eps (P : Pace ι) : P.Mild (fun i => -Real.log (P.eps i)) := by
  have h : Tendsto P.eps P.U (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨P.eps_zero,.of_forall fun i => P.eps_pos i⟩
  apply mild_of_rpow_tendsto
  intro r hr
  simpa [Function.comp_def, mul_comm] using
    ((tendsto_log_mul_rpow_nhdsGT_zero hr).comp h).neg

lemma Mild.mul (hf : P.Mild f) (hg : P.Mild g) (hn : ∀ i, 0 ≤ g i) :
    P.Mild (fun i => f i * g i) := fun r hr c hc => by
  filter_upwards [hf _ (half_pos hr) _ hc, hg _ (half_pos hr) 1 one_pos] with i hi hi'
  rw [← add_halves r, Real.rpow_add (P.eps_pos i), mul_mul_mul_comm]
  exact (mul_le_mul hi hi'
    (mul_nonneg (Real.rpow_nonneg (P.eps_pos i).le _) (hn i)) hc.le).trans (mul_one _).le

lemma Mild.const_mul (hf : P.Mild f) {x : ℝ} (hx : 0 ≤ x) :
    P.Mild (fun i => x * f i) := by
  simpa [mul_comm] using hf.mul (mild_const P _) (fun _ => hx)

lemma Mild.pow (hf : P.Mild f) (hn : ∀ i, 0 ≤ f i) (n : ℕ) :
    P.Mild (fun i => f i ^ n) := by
  induction n with
  | zero => simpa using mild_const P 1
  | succ n h => simpa [pow_succ] using h.mul hf hn

/-- Polynomial multiplicities have mild log. -/
lemma mild_log_of_poly {r C : ℝ} (hr : 0 ≤ r)
    (h : ∀ᶠ i in P.U, 0 < f i ∧ f i ≤ C * P.eps i ^ (-r)) :
    P.Mild (fun i => Real.log (f i)) := by
  apply ((P.mild_const (Real.log C)).add
    (P.mild_neg_log_eps.const_mul hr)).of_eventually_le
  filter_upwards [h] with i hi
  apply (Real.log_le_log hi.1 hi.2).trans
  have hne := mul_ne_zero_iff.mp (hi.1.trans_le hi.2).ne'
  rw [Real.log_mul hne.1 hne.2, Real.log_rpow (P.eps_pos i), neg_mul, mul_neg]

lemma mild_iff_countable :
    P.Mild f ↔ ∀ n : ℕ, ∀ᶠ i in P.U,
      P.eps i ^ (1 / ((n : ℝ) + 1)) * f i ≤ 1 / ((n : ℝ) + 1) := by
  constructor
  · intro h n
    exact h _ (by positivity) _ (by positivity)
  · intro h r hr c hc
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_min hr hc)
    obtain ⟨hnr,hnc⟩ := lt_min_iff.mp hn
    filter_upwards [h n, P.eps_zero.eventually (ge_mem_nhds one_pos)] with i hi hi'
    rcases le_total (f i) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos
        (Real.rpow_nonneg (P.eps_pos i).le _) h).trans hc.le
    · exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge (P.eps_pos i) hi' hnr.le) h).trans (hi.trans hnc.le)

end Pace

/-- Dimension scale for normalizing total volumes. -/
structure Bulk (ι : Type) where
  amt : ι → ℝ
  pos (i) : 0 < amt i

instance : CoeFun (Bulk ι) (fun _ => ι → ℝ) := ⟨Bulk.amt⟩

instance : Mul (Bulk ι) where
  mul d e := ⟨fun i => d i * e i, fun i => mul_pos (d.pos i) (e.pos i)⟩

@[simp] lemma Bulk.mul_apply (d e : Bulk ι) (i : ι) : (d * e) i = d i * e i := rfl

lemma Bulk.ext {d e : Bulk ι} (h : ∀ i, d i = e i) : d = e := by
  rcases d with ⟨u,_⟩
  rcases e with ⟨v,_⟩
  have eq : u = v := funext h
  subst v
  rfl

def Reg.bulk (X : Reg ι) : Bulk ι := ⟨X.dim, X.dim_pos⟩

@[simp] lemma Reg.bulk_apply (X : Reg ι) (i : ι) : X.bulk i = X.dim i := rfl

lemma Reg.bulk_prod (X Y : Reg ι) : (X.prod Y).bulk = X.bulk * Y.bulk := by
  apply Bulk.ext; intro i
  simp

namespace Pace

/-- Dimension comparison: d = O(e). -/
def Fits (P : Pace ι) (d e : Bulk ι) : Prop :=
  ∃ x : ℝ, Tendsto (fun i => d i / e i) P.U (𝓝 x)

def ratio (P : Pace ι) (d e : Bulk ι) : ℝ :=
  limUnder P.U (fun i => d i / e i)

variable {P : Pace ι} {d e r : Bulk ι}

lemma Fits.limit (h : P.Fits d e) :
    Tendsto (fun i => d i / e i) P.U (𝓝 (P.ratio d e)) :=
  tendsto_nhds_limUnder h

lemma fits_of_bound {C : ℝ} (h : ∀ᶠ i in P.U, d i / e i ≤ C) : P.Fits d e := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds
    (P.U.map (fun i => d i / e i)) (le_principal_iff.mpr
      (show ∀ᶠ i in P.U, d i / e i ∈ Set.Icc 0 C from
        h.mono fun i hi => ⟨(div_pos (d.pos i) (e.pos i)).le, hi⟩))
  exact ⟨x,hx⟩

lemma fits_of_le (h : ∀ i, d i ≤ e i) : P.Fits d e :=
  fits_of_bound (.of_forall fun i => (div_le_one (e.pos i)).mpr (h i))

lemma fits_refl (P : Pace ι) (d : Bulk ι) : P.Fits d d := fits_of_le fun _ => le_rfl

lemma fits_of_eq (h : d = e) : P.Fits d e := h ▸ fits_refl _ _

lemma Fits.trans (h : P.Fits d e) (k : P.Fits e r) : P.Fits d r :=
  ⟨_, (h.limit.mul k.limit).congr (fun i => div_mul_div_cancel₀ (e.pos i).ne')⟩

lemma Fits.mul {d' e' : Bulk ι} (h : P.Fits d e) (k : P.Fits d' e') :
    P.Fits (d * d') (e * e') :=
  ⟨_, (h.limit.mul k.limit).congr (fun _ => div_mul_div_comm ..)⟩

lemma Mild.rescale {f : ι → ℝ} (h : P.Mild (fun i => f i / d i)) (he : P.Fits d e) :
    P.Mild (fun i => f i / e i) :=
  (h.mul (mild_of_tendsto he.limit)
    (fun i => (div_pos (d.pos i) (e.pos i)).le)).of_le
      (fun i => (div_mul_div_cancel₀ (d.pos i).ne').ge)

lemma Fits.tendsto_rescale {f : ι → ℝ} {x : ℝ} (he : P.Fits d e)
    (h : Tendsto (fun i => f i / d i) P.U (𝓝 x)) :
    Tendsto (fun i => f i / e i) P.U (𝓝 (x * P.ratio d e)) :=
  (h.mul he.limit).congr (fun i => div_mul_div_cancel₀ (d.pos i).ne')

open OAI.Analysis

lemma Fits.trim_rescale {f g : ι → ℝ} (he : P.Fits d e)
    (h : trim P.U (fun i => f i / d i) = trim P.U (fun i => g i / d i)) :
    trim P.U (fun i => f i / e i) = trim P.U (fun i => g i / e i) := by
  simp only [trim_eq_iff, ← sub_div] at h ⊢
  simpa only [zero_mul] using he.tendsto_rescale (f := fun i => f i - g i) h

lemma Fits.ratio_nonneg (h : P.Fits d e) : 0 ≤ P.ratio d e :=
  ge_of_tendsto' h.limit (fun i => (div_pos (d.pos i) (e.pos i)).le)

lemma Fits.ratio_mul (h : P.Fits d e) (k : P.Fits e r) :
    P.ratio d e * P.ratio e r = P.ratio d r :=
  tendsto_nhds_unique (k.tendsto_rescale h.limit) (h.trans k).limit

@[simp] lemma ratio_self (P : Pace ι) (d : Bulk ι) : P.ratio d d = 1 :=
  tendsto_nhds_unique (fits_refl P d).limit
    (tendsto_const_nhds.congr fun i => (div_self (d.pos i).ne').symm)

lemma Fits.ratio_pos (h : P.Fits d e) (k : P.Fits e d) : 0 < P.ratio d e := by
  have hh := h.ratio_mul k
  rw [ratio_self] at hh
  exact lt_of_le_of_ne h.ratio_nonneg (Ne.symm (left_ne_zero_of_mul_eq_one hh))

end Pace
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Places.OrbitSpan
section

/-!
# Short integral vectors from the product formula

If the mean logarithmic cost of a family of conjugates is strictly negative, integral vectors
short at every conjugate span the target.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places.Coupling

open Arith Bornology
open scoped ComplexConjugate

variable {I : Type}

section

def mirror (σ : Arch) : Arch :=
  σ.trans (Complex.conjAe.restrictScalars ℚ)

lemma mirror_apply (σ : Arch) (x : ℂ) : mirror σ x = conj (σ x) := rfl

lemma mirror_twice (σ : Arch) : mirror (mirror σ) = σ := by
  ext x
  simp [mirror_apply]

/-- Orbit dictionary, scaled. -/
def atom (q : I → ℂ) (F : Arch → ℝ) (σ : Arch) : I → ℂ :=
  (Real.exp (-F σ) : ℂ) • (σ ∘ q)

end

variable {q : I → ℂ} {F : Arch → ℝ}

open Polynomial in
lemma gaussian_int {x : ℂ} (hx : x ∈ gaussian) : IsIntegral ℤ x := by
  have hi : IsIntegral ℤ Complex.I := ⟨_, monic_X_pow_sub_C (-1) (show 2 ≠ 0 by decide), by simp⟩
  obtain ⟨a,b,rfl⟩ := mem_gaussian.mp hx
  exact (isIntegral_intCast a).add ((isIntegral_intCast b).mul hi)

lemma gaussian_map {p : I → ℂ} (hp : ∀ i, p i ∈ gaussian) (σ : Arch) :
    σ ∘ p = p ∨ σ ∘ p = conj ∘ p := by
  have h : σ Complex.I ^ 2 = Complex.I ^ 2 := by rw [← map_pow, Complex.I_sq]; simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · left
    ext i
    obtain ⟨a,b,hi⟩ := mem_gaussian.mp (hp i)
    simp [hi,h]
  · right
    ext i
    obtain ⟨a,b,hi⟩ := mem_gaussian.mp (hp i)
    simp [hi,h]

lemma conj_range (sym : ∀ σ, F (mirror σ) = F σ)
    {a} (ha : a ∈ Set.range (atom q F)) : conj ∘ a ∈ Set.range (atom q F) := by
  obtain ⟨σ,rfl⟩ := ha
  exact ⟨mirror σ, by ext; simp [atom,sym,mirror_apply, -Complex.ofReal_exp]⟩

variable [Fintype I]

lemma move_short (sym : ∀ σ, F (mirror σ) = F σ)
    {g : I → ℂ} (hg : ∀ i, g i ∈ gaussian)
    (h : Short (Set.range (atom q F)) g) (σ : Arch) :
    Short (Set.range (atom q F)) (σ ∘ g) := by
  rcases gaussian_map hg σ with e|e
  · exact e.symm ▸ h
  obtain ⟨K,_,_,hk,x,c,hx,hc,eq⟩ := h
  refine ⟨K, inferInstance, inferInstance, hk, fun k => conj ∘ x k, conj ∘ c,
    fun k => conj_range sym (hx k), fun k => by simpa using hc k, ?_⟩
  rw [e, ← eq]
  ext; simp

lemma dot_arch (sym : ∀ σ, F (mirror σ) = F σ)
    {p : I → ℂ} (hp : ∀ i, p i ∈ gaussian) {c : ℝ}
    (h : ∀ a ∈ Set.range (atom q F), ‖p ⬝ᵥ a‖ ≤ Real.exp c) (σ : Arch) :
    ‖σ (p ⬝ᵥ q)‖ ≤ Real.exp (c + F σ) := by
  have le (a) (ha : a ∈ Set.range (atom q F)) : ‖(σ ∘ p) ⬝ᵥ a‖ ≤ Real.exp c := by
    rcases gaussian_map hp σ with e|e
    · rw [e]; exact h a ha
    rw [e, ← Complex.norm_conj]
    simpa [dotProduct] using h _ (conj_range sym ha)
  have hh := le _ (Set.mem_range_self σ)
  rw [atom, dotProduct_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hh
  rw [Real.exp_add, mul_comm]
  simpa [dotProduct] using hh

theorem orbit_span [TransferLaws] [Nonempty I]
    (μ : Law) (q : I → ℂ) {G : FinitePlace → ℝ}
    (sym : ∀ σ, F (mirror σ) = F σ)
    (hb : IsBounded (Set.range (atom q F)))
    (fin : ∀ w i, w.abv (q i) ≤ Real.exp (G w))
    (hF : ArchLogBounded F) (hG : FiniteLogBounded G)
    {c : ℝ} (room : 200 * ((Fintype.card I:ℝ)+1)^4 ≤ Real.exp c)
    (neg : c + μ.arch F + μ.fin G < 0) :
    q ∈ Submodule.span ℂ {g | (∀ i, IsIntegral ℤ (g i)) ∧
      ∀ σ : Arch, Short (Set.range (atom q F)) (σ ∘ g)} := by
  apply (Submodule.smul_mem_iff _ (s := (Real.exp (-F 1) : ℂ)) (by exact_mod_cast
    (Real.exp_pos _).ne')).mp
  refine Submodule.span_mono ?_ (dictionary hb (Set.mem_range_self 1) ?_)
  · rintro g ⟨hg,h⟩
    exact ⟨fun i => gaussian_int (hg i), move_short sym hg h⟩
  intro p hp bound
  change _ ⬝ᵥ ((Real.exp _ : ℂ) • q) = _
  rw [dotProduct_smul]
  suffices p ⬝ᵥ q = 0 by rw [this,smul_zero]
  by_contra h
  have a := μ.arch_mono (.log _) ((ArchLogBounded.const c).add hF)
    (fun σ => ((Place.arch σ).abv_le_exp_iff h _).mp
      (dot_arch sym hp (fun x hx => (bound x hx).trans room) σ))
  rw [mean_add, μ.arch_const] at a
  refine neg.not_ge ?_
  rw [← μ.prod (p ⬝ᵥ q)]
  refine add_le_add a (μ.fin_mono (.log _) hG (fun w =>
    ((Place.fin w).abv_le_exp_iff h _).mp
      ((w.nonarch.apply_sum_le_sup Finset.univ_nonempty).trans
        (Finset.sup'_le _ _ (fun i _ => ?_)))))
  rw [map_mul]
  exact (mul_le_of_le_one_left (w.abv.nonneg _)
    (abv_le_one_of_isIntegral w.nonarch (gaussian_int (hp i)))).trans (fin w i)

end OAI.NumberTheory.Transcendence.Schanuel.Places.Coupling

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Parameters
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation
open Filter Topology

/-- A family of temperatures λ (here `t`), archimedean prices, and hub
directions, as the large parameter goes to infinity along an ultrafilter.
We distinguish `eps` (typically the inverse square root of the replication
parameter) from the temperature, which may be even smaller. -/
structure Env (ι : Type) extends Pace ι where
  t : ι → ℝ
  price : ∀ i, ThermalPrice.Thermal (t i)
  side : ι → Side
  t_le (i) : t i ≤ eps i

variable {ι : Type}

namespace Env

variable (W : Env ι)

lemma t_pos (i) : 0 < W.t i := (W.price i).tpos

lemma t_zero : Tendsto W.t W.U (𝓝 0) :=
  squeeze_zero (fun i => (W.t_pos i).le) W.t_le W.eps_zero

/-- Reflect the hub direction. -/
abbrev opp : Env ι := { W with side i := (W.side i).flip }

@[simp] lemma opp_opp : W.opp.opp = W := by simp [opp]

end Env
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Representative
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

open Filter Topology

/-- A bound on expense of a column operator between port layouts. When
`t` is the parameter λ of the archimedean price, this gives expense
at most 2a: the two budgets are each bounded by a (in bits per unit
site-length for TP, in temperature-scaled nats for norm). -/
structure Cost (t : ℝ) (m n : PortLayout) (E : Matrix n.port m.port ℂ) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  tp : TP ((n.net.map wall).prod (m.net.map wall)) (ThermalPrice.vec E) a
  op : ThermalPrice.Op E (Real.exp (a / t))

variable {ι : Type}

/-- Presentation representative. -/
structure Rep (W : Env ι) (d : Bulk ι) (X : Frame ι) where
  pp : ∀ i, PP (X i)
  size : W.Mild (fun i => (pp i).size / d i)
  rad : W.Mild (fun i => (pp i).portLayout.rad / W.eps i)

namespace Rep

variable {W : Env ι} {d e : Bulk ι} {X Y Z : Frame ι}

lemma ext {p q : Rep W d X} (h : ∀ i, p.pp i = q.pp i) : p = q := by
  cases p
  cases q
  cases funext h
  rfl

/-- Literal arrow: can map solutions by inexpensive column operators
for almost all parameters. -/
def Lit (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) : Prop :=
  ∃ a : ι → ℝ, W.Mild (fun i => a i / W.eps i) ∧ ∀ᶠ i in W.U, ∃ E,
    Cost (W.t i) (p.pp i).portLayout (q.pp i).portLayout E (a i) ∧
    (p.pp i).Action (q.pp i) (M i) E

lemma dim (p : Rep W d X) : W.Mild (fun i => X.dim i / d i) :=
  p.size.of_le fun i =>
    div_le_div_of_nonneg_right (p.pp i).dim_le_size (d.pos i).le

/-- Enlarge dimension scale. -/
abbrev rescale (p : Rep W d X) (h : W.Fits d e) : Rep W e X :=
  ⟨p.pp, p.size.rescale h, p.rad⟩

lemma Lit.rescale {p : Rep W d X} {q : Rep W d Y} {M : Mats Y X}
    (h : p.Lit q M) (s : W.Fits d e) :
    (p.rescale s).Lit (q.rescale s) M := h

/-- From a family of generators. -/
abbrev ofGen (X : Frame ι) (g : ∀ i, Gen (X i)) (hs : W.Mild (fun i => X.dim i / d i))
    (hr : W.Mild (fun i => (g i).portLayout.rad / W.eps i)) : Rep W d X where
  pp i := (g i).pp
  size := by simpa only [PP.size_pp, Frame.dim] using hs
  rad := hr

/-- Single-leg wire, varying position. -/
abbrev wire (W : Env ι) (X : Reg ι) (y : ι → ℝ)
    (h : W.Mild (fun i => |y i| / W.eps i)) : Rep W X.bulk X :=
  ofGen X (fun i => Gen.wire (y i) (X i))
    (by simpa [div_self (X.dim_pos _).ne'] using W.mild_const 1)
    (h.of_le fun i =>
      div_le_div_of_nonneg_right (PortLayout.rad_atom_le ..) (W.eps_pos i).le)

abbrev origin (W : Env ι) (X : Reg ι) : Rep W X.bulk X :=
  wire W X (fun _ => 0) (by simpa using W.mild_const 0)

abbrev reindex (p : Rep W d X) (Y : Frame ι) (s : ∀ i, X i ≃ Y i) : Rep W d Y where
  pp i := (p.pp i).reindex (s i)
  size := by simpa using p.size
  rad := p.rad

abbrev push (p : Rep W d X) (Y : Frame ι) (M : Mats Y X) (h : ∀ i, Surj (M i)) :
    Rep W d Y where
  pp i := (p.pp i).push (M i) (h i)
  size := p.size.of_le fun i =>
    div_le_div_of_nonneg_right (PP.size_push_le ..) (d.pos i).le
  rad := p.rad

abbrev pull (q : Rep W d Y) (X : Frame ι) (M : Mats Y X) (h : ∀ i, Inj (M i)) :
    Rep W d X where
  pp i := (q.pp i).pull (M i) (h i)
  size := by simpa only [PP.size_pull] using q.size
  rad := q.rad

abbrev sum (p : Rep W d X) (q : Rep W d Y) : Rep W d (X.sum Y) where
  pp i := (p.pp i).sum (q.pp i)
  size := by simpa [add_div] using p.size.add q.size
  rad := (p.rad.max q.rad).of_le fun i => by
    rw [max_div_div_right (W.eps_pos i).le]
    exact div_le_div_of_nonneg_right (PP.rad_sum_le ..) (W.eps_pos i).le

abbrev merge (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) : Rep W d Y :=
  (p.sum q).push Y _ (fun i => Surj.codiag (M i))

abbrev guardAlong (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) : Rep W d X :=
  (p.sum q).pull X _ (fun i => Inj.graph (M i))

abbrev prod (p : Rep W d X) (q : Rep W e Y) : Rep W (d * e) (X.prod Y) where
  pp i := (p.pp i).prod (q.pp i)
  size := by
    simpa [div_mul_div_comm] using p.size.mul q.size
      (fun i => div_nonneg (q.pp i).size_nonneg (e.pos i).le)
  rad := (p.rad.max q.rad).of_le fun i => by
    rw [max_div_div_right (W.eps_pos i).le]
    exact div_le_div_of_nonneg_right (PortLayout.rad_prod_le ..) (W.eps_pos i).le

end Rep

/-- Scalar matrix for a shift. -/
def dilation (t s : ℝ) (X : Type) [DecidableEq X] : Matrix X X ℂ :=
  (Real.exp (s / t) : ℂ) • (1 : Matrix X X ℂ)

@[simp] theorem dilation_mulVec (t s : ℝ) {X : Type} [DecidableEq X] [Fintype X]
    (v : X → ℂ) : dilation t s X *ᵥ v = (Real.exp (s / t) : ℂ) • v := by
  rw [dilation, smul_mulVec, one_mulVec]

lemma Surj.dilation (t s : ℝ) (X : Type) [DecidableEq X] [Fintype X] :
    Surj (dilation t s X) := fun v =>
  ⟨(Real.exp (s / t) : ℂ)⁻¹ • v, by
    rw [dilation_mulVec]
    exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) v⟩

abbrev PP.shift {X : Type} [DecidableEq X] [Fintype X] (p : PP X) (t s : ℝ) : PP X :=
  p.push _ (Surj.dilation t s X)

namespace Rep

variable {W : Env ι} {d : Bulk ι} {X Y : Frame ι}

abbrev shift (p : Rep W d X) (s : ℝ) : Rep W d X :=
  p.push X _ (fun i => Surj.dilation (W.t i) s (X i))

/-! Unfolding API for pp projection. -/

variable (p : Rep W d X) (q : Rep W d Y) (i : ι)

@[simp] theorem sum_pp : (p.sum q).pp i = (p.pp i).sum (q.pp i) := rfl
@[simp] theorem merge_pp (M : Mats Y X) :
    (p.merge q M).pp i = (p.pp i).merge (q.pp i) (M i) := rfl
@[simp] theorem guardAlong_pp (M : Mats Y X) :
    (p.guardAlong q M).pp i = (p.pp i).guardAlong (q.pp i) (M i) := rfl
@[simp] theorem shift_pp (s : ℝ) : (p.shift s).pp i = (p.pp i).shift (W.t i) s := rfl

@[simp] theorem reindex_pp (s : ∀ i, X i ≃ Y i) :
    (p.reindex Y s).pp i = (p.pp i).reindex (s i) := rfl
@[simp] theorem push_pp (M : Mats Y X) (h : ∀ i, Surj (M i)) :
    (p.push Y M h).pp i = (p.pp i).push (M i) (h i) := rfl
@[simp] theorem pull_pp (M : Mats Y X) (h : ∀ i, Inj (M i)) :
    (q.pull X M h).pp i = (q.pp i).pull (M i) (h i) := rfl
@[simp] theorem prod_pp {e} (r : Rep W e Y) :
    (p.prod r).pp i = (p.pp i).prod (r.pp i) := rfl
@[simp] theorem rescale_pp {e} (h : W.Fits d e) : (p.rescale h).pp i = p.pp i := rfl

@[simp] theorem ofGen_pp (g : ∀ i, Gen (X i)) hs hr :
    (ofGen (W := W) (d := d) X g hs hr).pp i = (g i).pp := rfl

@[simp] theorem wire_pp (R : Reg ι) (y : ι → ℝ) h :
    (wire W R y h).pp i = PP.wire (y i) (R i) := rfl

@[simp] theorem origin_pp (R : Reg ι) :
    (origin W R).pp i = PP.wire 0 (R i) := rfl

end Rep
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.ArrowLaws
section

/-!
# Elementary literal-arrow calculus for presentation representatives

`Kit` is an assembly interface containing composition and the
elementary universal properties. No volume is involved.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

lemma Inj.inr (X Y : Type) [Fintype Y] [DecidableEq Y] :
    Inj (fromRows (0 : Matrix X Y ℂ) (1 : Matrix Y Y ℂ)) := by
  intro x y h
  rw [fromRows_mulVec, fromRows_mulVec, one_mulVec, one_mulVec] at h
  exact funext fun i => congrFun h (.inr i)

lemma Surj.fst (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] :
    Surj (fromCols (1 : Matrix X X ℂ) (0 : Matrix X Y ℂ)) :=
  fun x => ⟨Sum.elim x 0, by rw [fromCols_mulVec_sumElim, one_mulVec, zero_mulVec, add_zero]⟩

variable {ι : Type} {W : Env ι} {d : Bulk ι} {X Y Z : Frame ι}

/-- Elementary laws at one scale. -/
structure KitAt (W : Env ι) (d : Bulk ι) : Prop where
  zero {X Y : Frame ι} (p : Rep W d X) (q : Rep W d Y) : p.Lit q 0
  scalar {X : Frame ι} (p : Rep W d X) (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
    p.Lit p (fun i => c i • (1 : Matrix (X i) (X i) ℂ))
  comp {X Y Z : Frame ι} {p : Rep W d X} {q : Rep W d Y} {r : Rep W d Z}
    {N : Mats Z Y} {M : Mats Y X} :
    q.Lit r N → p.Lit q M → p.Lit r (fun i => N i * M i)
  rows {X Y Z : Frame ι} {p : Rep W d X} {q : Rep W d Y} {r : Rep W d Z}
    {M : Mats Y X} {N : Mats Z X} :
    p.Lit (q.sum r) (fun i => fromRows (M i) (N i)) ↔ p.Lit q M ∧ p.Lit r N
  cols {X Y Z : Frame ι} {p : Rep W d X} {q : Rep W d Y} {r : Rep W d Z}
    {M : Mats Z X} {N : Mats Z Y} :
    (p.sum q).Lit r (fun i => fromCols (M i) (N i)) ↔ p.Lit r M ∧ q.Lit r N

class Kit : Prop where
  identity {t : ℝ} (m : PortLayout) [DecidableEq m.port] :
    Cost t m m 1 0
  laws {ι : Type} {W : Env ι} {d : Bulk ι} : KitAt W d

namespace Rep

open Filter

variable {p : Rep W d X} {q : Rep W d Y} {r : Rep W d Z}
  {M : Mats Y X} {N : Mats Z Y}

lemma Lit.congr {M' : Mats Y X} (h : p.Lit q M)
    (e : ∀ᶠ i in W.U, M i = M' i) : p.Lit q M' := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,(h.and e).mono fun i hi => by rw [← hi.2]; exact hi.1⟩

lemma lit_of_cost_zero
    (h : ∀ i, ∃ E, Cost (W.t i) (p.pp i).portLayout (q.pp i).portLayout E 0 ∧
        (p.pp i).Action (q.pp i) (M i) E) :
    p.Lit q M :=
  ⟨fun _ => 0, by simpa using W.mild_const 0, .of_forall h⟩

lemma push_lit {hm : ∀ i, Surj (M i)} :
    (p.push Y M hm).Lit r N ↔ p.Lit r (fun i => N i * M i) := by
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨a,ha,h.mono ?_⟩
    rintro i ⟨E,hE,h⟩
    refine ⟨E,hE,fun v x hx => ?_⟩
    rw [← mulVec_mulVec]
    exact h ((PP.sol_push _ _ (hm i) ..).mpr ⟨_,hx,rfl⟩)
  · rintro ⟨a,ha,h⟩
    refine ⟨a,ha,h.mono ?_⟩
    rintro i ⟨E,hE,h⟩
    refine ⟨E,hE,fun v y hy => ?_⟩
    obtain ⟨x,hx,rfl⟩ := (PP.sol_push (p.pp i) _ (hm i) ..).mp hy
    rw [mulVec_mulVec]
    exact h hx

lemma lit_pull {hn : ∀ i, Inj (N i)} :
    p.Lit (r.pull Y N hn) M ↔ p.Lit r (fun i => N i * M i) := by
  simp only [Lit, pull_pp, PP.Action, PP.sol_pull, mulVec_mulVec]

variable [Kit]

lemma lit_zero (p : Rep W d X) (q : Rep W d Y) : p.Lit q 0 :=
  Kit.laws.zero p q

lemma Lit.comp (h : q.Lit r N) (k : p.Lit q M) :
    p.Lit r (fun i => N i * M i) := Kit.laws.comp h k

lemma lit_one (p : Rep W d X) : p.Lit p 1 := by
  simpa using! Kit.laws.scalar p (fun _ => 1) (by simp)

lemma lit_rows {T : Mats Z X} :
    p.Lit (q.sum r) (fun i => fromRows (M i) (T i)) ↔ p.Lit q M ∧ p.Lit r T :=
  Kit.laws.rows

lemma lit_cols {T : Mats Z X} :
    (p.sum q).Lit r (fun i => fromCols (T i) (N i)) ↔ p.Lit r T ∧ q.Lit r N :=
  Kit.laws.cols

lemma Lit.add {T : Mats Y X} (h : p.Lit q M) (k : p.Lit q T) :
    p.Lit q (M + T) := by
  simpa [fromCols_mul_fromRows] using!
    (lit_cols.mpr ⟨h,k⟩).comp (lit_rows.mpr ⟨lit_one p,lit_one p⟩)

lemma Lit.neg (h : p.Lit q M) : p.Lit q (-M) := by
  simpa using! h.comp (Kit.laws.scalar p (fun _ => -1) (by simp))

lemma lit_push (p : Rep W d X) (Y : Frame ι) (M : Mats Y X)
    (hm : ∀ i, Surj (M i)) : p.Lit (p.push Y M hm) M := by
  simpa using push_lit.mp (lit_one (p.push Y M hm))

lemma pull_lit (q : Rep W d Y) (X : Frame ι) (M : Mats Y X)
    (hm : ∀ i, Inj (M i)) : (q.pull X M hm).Lit q M := by
  simpa using lit_pull.mp (lit_one (q.pull X M hm))

lemma merge_lit :
    (p.merge q M).Lit r N ↔ p.Lit r (fun i => N i * M i) ∧ q.Lit r N := by
  simp only [merge, push_lit, mul_fromCols, Matrix.mul_one, lit_cols]

lemma lit_guardAlong :
    p.Lit (q.guardAlong r N) M ↔ p.Lit q M ∧ p.Lit r (fun i => N i * M i) := by
  simp only [guardAlong, lit_pull, fromRows_mul, Matrix.one_mul, lit_rows]

lemma lit_merge_left (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) :
    p.Lit (p.merge q M) M := by
  simpa using (merge_lit.mp (lit_one (p.merge q M))).1

lemma lit_merge_right (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) :
    q.Lit (p.merge q M) 1 := (merge_lit.mp (lit_one (p.merge q M))).2

lemma guardAlong_lit_left (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) :
    (p.guardAlong q M).Lit p 1 :=
  (lit_guardAlong.mp (lit_one (p.guardAlong q M))).1

lemma guardAlong_lit_right (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) :
    (p.guardAlong q M).Lit q M := by
  simpa using (lit_guardAlong.mp (lit_one (p.guardAlong q M))).2

lemma Lit.pre {p' : Rep W d X} (h : p.Lit q M) (k : p'.Lit p 1) :
    p'.Lit q M := by simpa using h.comp k

lemma Lit.post {q' : Rep W d Y} (h : p.Lit q M) (k : q.Lit q' 1) :
    p.Lit q' M := by simpa using k.comp h

end Rep

section

variable {A B : Type} [Fintype A] [DecidableEq A]

omit [Fintype A] in
@[simp] lemma dilation_zero (t : ℝ) :
    dilation t 0 A = 1 := by simp [dilation]

lemma dilation_mul [Fintype B] [DecidableEq B] (t s : ℝ) (M : Matrix B A ℂ) :
    dilation t s B * M = M * dilation t s A := by
  simp [dilation]

lemma dilation_comp (t s u : ℝ) :
    dilation t u A * dilation t s A = dilation t (s + u) A := by
  simp [dilation, add_div, Real.exp_add, smul_smul]

end

lemma Rep.lit_shift [Kit] (p : Rep W d X) {s t : ℝ} (h : s ≤ t) :
    (p.shift s).Lit (p.shift t) 1 := by
  rw [Rep.shift, Rep.push_lit]
  have hs : p.Lit p (fun i => dilation (W.t i) (s - t) (X i)) := by
    apply Kit.laws.scalar
    intro i
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (W.t_pos i).le
  simpa [Rep.shift, dilation_comp] using
    (p.lit_push X _ (fun i => Surj.dilation (W.t i) t _)).comp hs

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.LiteralProduct
section

/-!
# Tensor product on literal presentations
-/

noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice

lemma Inj.kron {X Y Z A : Type} [Fintype X] [Fintype Z]
    {M : Matrix Y X ℂ} {N : Matrix A Z ℂ} (h : Inj M) (k : Inj N) :
    Inj (M ⊗ₖ N) := by
  intro v w h'
  have h₁ (a : A) := h (a₁ := fun x => (N *ᵥ (fun z => v (x,z))) a)
      (a₂ := fun x => (N *ᵥ (fun z => w (x,z))) a)
      (funext fun y => (kron_mulVec ..).symm.trans ((congrFun h' (y,a)).trans (kron_mulVec ..)))
  ext ⟨x,z⟩
  exact congrFun (k (funext fun a => congrFun (h₁ a) x)) z

namespace Cost

variable {m n k l : PortLayout} {t : ℝ}

lemma kron {E : Matrix n.port m.port ℂ} {F : Matrix l.port k.port ℂ}
    {a b : ℝ} (h : Cost t m n E a) (g : Cost t k l F b) :
    Cost t (m.prod k) (n.prod l) (E ⊗ₖ F) (a+b) := by
  refine ⟨add_nonneg h.nonneg g.nonneg, ?_, ?_⟩
  · refine (h.tp.tmul g.tp).pull
      (f := fun z : (n.port × l.port) × m.port × k.port =>
         ((z.1.1,z.2.1),(z.1.2,z.2.2))) ?_
    intro s x y i
    exact ⟨⟨fun _ e => (i.1 _ e).1, fun _ e => (i.2 _ e).1⟩,
      fun _ e => (i.1 _ e).2, fun _ e => (i.2 _ e).2⟩
  · rw [add_div, Real.exp_add]
    exact h.op.kronecker g.op

lemma perm [DecidableEq m.port] (e : m.port ≃ n.port)
    (h : m.net.Local n.net e) : Cost t m n (e.pmat ℂ) 0 := by
  rw [show e.pmat ℂ = policy ℂ e.symm by ext; simp [Equiv.pmat_apply, policy]]
  refine ⟨le_rfl, (policy_pure (h.symm.map wall)).tp, ?_⟩
  rw [zero_div, Real.exp_zero]
  exact Op.policy e.symm.injective

end Cost

namespace Rep

variable {ι : Type} {W : Env ι} {d e f : Bulk ι} {X Y Z T : Frame ι}

/-- An inexpensive change of layout mapping solutions. -/
lemma lit_of_solution {p : Rep W d X} {q : Rep W d Y} {M : Mats Y X}
    (σ : ∀ i, (p.pp i).portLayout.port ≃ (q.pp i).portLayout.port)
    (hl : ∀ i, (p.pp i).portLayout.net.Local (q.pp i).portLayout.net (σ i))
    (hs : ∀ i v x, (p.pp i).Sol v x →
      (q.pp i).Sol (v ∘ (σ i).symm) (M i *ᵥ x)) :
    p.Lit q M := by
  refine lit_of_cost_zero (fun i => ⟨_, Cost.perm (σ i) (hl i), ?_⟩)
  intro v x h
  rw [Equiv.pmat_mulVec]
  exact hs i v x h

/-- Lifting a literal arrow through the tensor product. -/
lemma Lit.prod_left [Kit] {p : Rep W d X} {r : Rep W d Z} {M : Mats Z X}
    (h : p.Lit r M) (q : Rep W e Y) :
    (p.prod q).Lit (r.prod q) (fun i => M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,h.mono ?_⟩
  rintro i ⟨E,hE,hs⟩
  exact ⟨_, add_zero (a i) ▸ hE.kron (Kit.identity (q.pp i).portLayout),
    hs.prod_left (q.pp i)⟩

lemma lit_swap (p : Rep W d X) (q : Rep W e Y) (g : W.Fits (d*e) f) (k : W.Fits (e*d) f) :
    ((p.prod q).rescale g).Lit ((q.prod p).rescale k)
      (fun i => (Equiv.prodComm (X i) (Y i)).pmat ℂ) := by
  refine lit_of_solution (fun _ => Equiv.prodComm ..) (fun _ _ _ _ h => ⟨h.2,h.1⟩) ?_
  intro i v x hs
  rw [Equiv.pmat_mulVec]
  exact (PP.sol_prod_swap (p.pp i) (q.pp i) v x).mp hs

lemma Lit.prod_right [Kit] {p : Rep W d X} {r : Rep W d Z} {M : Mats Z X}
    (h : p.Lit r M) (q : Rep W e Y) :
    (q.prod p).Lit (q.prod r) (fun i => (1 : Matrix (Y i) _ ℂ) ⊗ₖ M i) := by
  have g := W.fits_refl (e*d)
  have k : W.Fits (d*e) (e*d) := Pace.fits_of_eq (by apply Bulk.ext; intro i; simp [mul_comm])
  have h' := (lit_swap r q k g).comp (((h.prod_left q).rescale k).comp (lit_swap q p g k))
  apply Lit.congr h'
  apply Eventually.of_forall
  intro i
  rw [Equiv.pmat_mul, Equiv.mul_pmat]
  ext ⟨y,z⟩ ⟨y',x⟩
  exact mul_comm (M i z x) ((1 : Matrix (Y i) _ ℂ) y y')

lemma Lit.prod [Kit] {p : Rep W d X} {r : Rep W d Z} {M : Mats Z X}
    {q : Rep W e Y} {s : Rep W e T} {N : Mats T Y}
    (h : p.Lit r M) (k : q.Lit s N) :
    (p.prod q).Lit (r.prod s) (fun i => M i ⊗ₖ N i) := by
  simpa only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] using
    (k.prod_right r).comp (h.prod_left q)

lemma lit_pull_prod {p : Rep W d Z} {q : Rep W e Y}
    {M : Mats Z X} {h : ∀ i, Inj (M i)} {r : Rep W (d*e) T}
    {N : Mats (X.prod Y) T} :
    r.Lit ((p.pull X M h).prod q) N ↔
    r.Lit (p.prod q) (fun i => (M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) * N i) := by
  simp only [Lit, prod_pp, pull_pp, PP.Action, PP.sol_prod, PP.sol_pull,
    ← mulVec_mulVec, PP.toCol_kron]

variable [Kit]

lemma lit_guard_prod {p : Rep W d X} {s : Rep W d Z} {q : Rep W e Y}
    {M : Mats Z X} {r : Rep W (d*e) T} {N : Mats (X.prod Y) T} :
    r.Lit ((p.guardAlong s M).prod q) N ↔
    r.Lit (p.prod q) N ∧
      r.Lit (s.prod q) (fun i => (M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) * N i) := by
  constructor
  · intro h
    refine ⟨?_, ((guardAlong_lit_right p s M).prod_left q).comp h⟩
    simpa using ((guardAlong_lit_left p s M).prod_left q).comp h
  rintro ⟨h,k⟩
  rw [guardAlong, lit_pull_prod]
  have a := ((lit_rows.mpr ⟨lit_one p, lit_zero p s⟩).prod_left q).comp h
  have b := ((lit_rows.mpr ⟨lit_zero s p, lit_one s⟩).prod_left q).comp k

  apply (a.add b).congr
  refine .of_forall fun i => ?_
  rw [Pi.add_apply, ← Matrix.mul_assoc, ← Matrix.add_mul, ← mul_kronecker_mul,
    Matrix.mul_one, ← add_kronecker]
  simp [fromRows_mul]
  congr 2
  ext (x|x) <;> simp

end Rep
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker
open scoped Matrix.Norms.L2Operator

private lemma perimeter_bound {a b u v l t h r : ℝ} (hs : l + u = v + t)
    (hl : -r ≤ l) (ht : t ≤ r) (ha : a ≤ h + r) (hb : b ≤ h + r) :
    (a + (u - v) + b) / 2 ≤ h + 2 * r := by linarith

/-- Polygonal sharing bound for wall sites plus a hub. -/
theorem hubWidth (s : Side) (h : ℝ) (ws : Finset ℝ) (hw : ws.Nonempty)
    {r : ℝ} (hr : ∀ y ∈ ws, |y| ≤ r) :
    Width (insert (s.hub h) (wall '' (ws : Set ℝ))) (|h| + 2 * r) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hw.card_pos.ne'
  let e := ws.orderIsoOfFin hn
  let y := fun i => (e i).val
  let f : Fin (n+1+1) → Tensor.Plane := Fin.cons (s.hub h) (fun i => wall (y i))
  apply ((width_polygon f).subset ?_).mono
  swap
  · rintro _ (rfl|⟨z,hz,rfl⟩)
    · exact ⟨0,rfl⟩
    · obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
      exact ⟨i.succ, by simp [f,y,hi]⟩
  have d (i : Fin n) :
      dist (f i.succ.castSucc) (f i.succ.succ) = y i.succ - y i.castSucc := by
    simp [f, dist_wall]
    rw [abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.mpr (e.monotone Fin.castSucc_lt_succ.le))
  rw [semiPerim, Fin.sum_univ_succ]
  simp only [d, Finset.sum_sub_distrib]
  rw [dist_comm _ (f 0)]
  have hy (i) : |y i| ≤ r := hr _ (e i).property
  have dr (i : Fin (n+1)) : dist (f 0) (f i.succ) ≤ |h| + r := by
    simp only [f, Fin.cons_zero, Fin.cons_succ]
    exact (s.dist_hub_wall_le h (y i)).trans (add_le_add le_rfl (hy i))
  exact perimeter_bound ((Fin.sum_univ_succ y).symm.trans (Fin.sum_univ_castSucc y))
    (abs_le.mp (hy 0)).1 (abs_le.mp (hy (Fin.last n))).2 (dr 0) (dr (Fin.last n))

theorem wallWidth (ws : Finset ℝ) (hw : ws.Nonempty)
    {r : ℝ} (hr : ∀ y ∈ ws, |y| ≤ r) :
    Width (wall '' (ws : Set ℝ)) (2 * r) := by
  simpa using (hubWidth .east 0 ws hw hr).subset (Set.subset_insert ..)

theorem PortLayout.sceneWidth (m : PortLayout) (s : Side) (h : ℝ) (X : Type) :
    Width (m.scene (s.hub h) X).supp (|h| + 2 * m.rad) :=
  (hubWidth _ _ m.sites m.sites_nonempty (fun _ => m.le_rad)).subset
    (by simpa using m.scene_supp (s.hub h) X)

theorem PortLayout.bankWidth (m : PortLayout) : Width m.bank.supp (2 * m.rad) :=
  (wallWidth _ m.sites_nonempty (fun _ => m.le_rad)).subset (by simpa using m.bank_supp)

theorem PortLayout.pairWidth (m n : PortLayout) :
    Width (m.bank.prod n.bank).supp (2 * max m.rad n.rad) := by
  rw [← PortLayout.prod_bank]
  exact (m.prod n).bankWidth.mono (mul_le_mul_of_nonneg_left (m.rad_prod_le n) (by norm_num))

namespace Cost

variable {t a b : ℝ} {m n k : PortLayout} {E : Matrix n.port m.port ℂ}

lemma mono (h : Cost t m n E a) (ht : 0 < t) (he : a ≤ b) : Cost t m n E b :=
  ⟨h.nonneg.trans he,h.tp.mono he,h.op.mono (by gcongr)⟩

lemma norm_le [DecidableEq m.port] (h : Cost t m n E a) : ‖E‖ ≤ Real.exp (a / t) :=
  (ThermalPrice.op_iff ..).mp h.op

lemma tpBank (h : Cost t m n E a) : TP (n.bank.prod m.bank) (ThermalPrice.vec E) a := h.tp

lemma zero (t : ℝ) (m n : PortLayout) : Cost t m n 0 0 where
  nonneg := le_rfl
  tp := TP.zero _ _
  op := by simp [ThermalPrice.op_iff]

lemma of_pure (t : ℝ) (ho : ThermalPrice.Op E 1) (hp : (n.bank.prod m.bank).Pure (ThermalPrice.vec E)) :
    Cost t m n E 0 :=
  ⟨le_rfl,hp.tp,by simpa using ho⟩

lemma one (t : ℝ) (m : PortLayout) [DecidableEq m.port] : Cost t m m 1 0 := by
  apply of_pure _ ThermalPrice.Op.one
  unfold ThermalPrice.vec
  simp only [Matrix.one_apply]
  exact Layout.pure_eq (m.bank.local_fst m.bank) (m.bank.local_snd m.bank)

lemma atom (t y : ℝ) {X Y : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] {E : Matrix Y X ℂ} (he : ‖E‖ ≤ 1) :
    Cost t (.atom y X) (.atom y Y) E 0 := by
  apply of_pure _ ((ThermalPrice.op_iff E _).mpr he)
  rw [PortLayout.atom_bank, PortLayout.atom_bank]
  apply Layout.At.pure (s := wall y)
  exact fun _ _ h => congrArg _ (Prod.ext (h.1 rfl) (h.2 rfl))

lemma smul (h : Cost t m n E a) {c : ℂ} (hc : ‖c‖ ≤ 1) : Cost t m n (c • E) a where
  nonneg := h.nonneg
  tp := h.tp.smul c
  op := by
    rw [ThermalPrice.op_iff, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans h.norm_le

lemma neg (h : Cost t m n E a) : Cost t m n (-E) a := by
  simpa using h.smul (c := -1) (by simp)

lemma transpose (h : Cost t m n E a) : Cost t n m Eᵀ a where
  nonneg := h.nonneg
  tp := h.tp.pull (f := Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩)
  op := h.op.transpose

lemma mul {F : Matrix m.port k.port ℂ} (h : Cost t m n E a) (g : Cost t k m F b) :
    Cost t k n (E * F) (a + b) where
  nonneg := add_nonneg h.nonneg g.nonneg
  tp := by
    let L := (n.bank.prod k.bank).prod m.bank
    have he : L.Local (n.bank.prod m.bank) (fun p => (p.1.1,p.2)) :=
      fun _ _ _ h => ⟨h.1.1,h.2⟩
    have hf : L.Local (m.bank.prod k.bank) (fun p => (p.2,p.1.2)) :=
      fun _ _ _ h => ⟨h.2,h.1.2⟩
    exact ((h.tpBank.pull he).mul (g.tpBank.pull hf)).contract
  op := by
    rw [add_div, Real.exp_add]
    exact h.op.mul g.op

private lemma overhead (I : Type) [Fintype I] {r : ℝ} (ht : 0 < t) (hr : t ≤ r) :
    (∑ _ : I, Real.exp (a / t)) ≤ Real.exp ((a + r * bits I) / t) := by
  rw [add_div, Real.exp_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (card_le_rpow_bits I).trans
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp, mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (bits_nonneg _)
  apply (Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)).trans
  norm_num; exact (one_le_div ht).mpr hr

lemma sum' {I : Type} [Fintype I] [Nonempty I] {F : I → Matrix n.port m.port ℂ} {r : ℝ}
    (ht : 0 < t) (htr : t ≤ r) (hr : 2 * max n.rad m.rad ≤ r)
    (h : ∀ i, Cost t m n (F i) a) : Cost t m n (∑ i, F i) (a + r * bits I) where
  nonneg := add_nonneg (h Classical.ofNonempty).nonneg
    (mul_nonneg (ht.le.trans htr) (bits_nonneg _))
  tp := (TP.sum ((n.pairWidth m).mono hr) (fun i => (h i).tpBank)).congr
    (fun _ => (Matrix.sum_apply ..).symm)
  op := (ThermalPrice.Op.sum _ (fun i _ => (h i).op)).mono (overhead _ ht htr)

lemma sum {I : Type} [Fintype I] [Nonempty I] {F : I → Matrix n.port m.port ℂ}
    (ht : 0 < t) (h : ∀ i, Cost t m n (F i) a) :
    Cost t m n (∑ i, F i) (a + (2 * max m.rad n.rad + t) * bits I) := by
  have hr : 0 ≤ max m.rad n.rad := le_max_of_le_left m.rad_nonneg
  exact sum' ht (le_add_of_nonneg_left (by positivity))
    (by rw [max_comm]; exact le_add_of_nonneg_right ht.le) h

lemma add {F : Matrix n.port m.port ℂ}
    (h : Cost t m n E a) (g : Cost t m n F b) (ht : 0 < t) :
    Cost t m n (E + F) (max a b + (2 * max m.rad n.rad + t)) := by
  have k : ∀ i : Bool, Cost t m n (bif i then E else F) (max a b)
    | false => g.mono ht (le_max_right ..)
    | true => h.mono ht (le_max_left ..)
  simpa using sum ht k

end Cost

section
variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

lemma PP.sol_wire (y : ℝ) (v x : X → ℂ) :
    (wire y X).Sol v x ↔ v = x := by
  rw [sol_pp, Gen.wire_mat, one_mulVec]

lemma PP.wire_action (y : ℝ) (M : Matrix Y X ℂ) : (wire y X).Action (wire y Y) M M :=
  fun _ _ h => (sol_wire ..).mpr (congrArg M.mulVec ((sol_wire ..).mp h))

end

section

variable {X Y Z : Type}

/-- Selection matrix. -/
def probe (f : X → Y) : Matrix X Y ℂ :=
  (1 : Matrix Y Y ℂ).submatrix f id

lemma probe_apply [DecidableEq Y] (f : X → Y) (x y) :
    probe f x y = if f x = y then 1 else 0 := by
  by_cases h : f x = y <;> simp [probe, Matrix.one_apply, h]

variable [Fintype Y]

@[simp] lemma probe_mulVec (f : X → Y) (v : Y → ℂ) :
    probe f *ᵥ v = v ∘ f :=
  funext fun x => congrFun (one_mulVec v) (f x)

lemma probe_mul (f : X → Y) (M : Matrix Y Z ℂ) :
    probe f * M = M.submatrix f id := by
  ext x z
  exact congrArg (fun N => N (f x) z) (Matrix.one_mul M)

lemma mul_probe (f : X → Y) (M : Matrix Z Y ℂ) :
    M * (probe f)ᵀ = M.submatrix id f :=
  transpose_injective (by rw [transpose_mul, transpose_transpose, probe_mul]; rfl)

omit [Fintype Y] in
lemma probe_transpose_mulVec [Fintype X] {f : X → Y} (hf : Function.Injective f) (v : X → ℂ) :
    (probe f)ᵀ *ᵥ v = Function.extend f v 0 := by
  ext y
  simp only [mulVec, dotProduct, transpose_apply, probe_apply]
  by_cases h : y ∈ Set.range f
  · obtain ⟨x,rfl⟩ := h
    simp [hf.eq_iff, hf.extend_apply]
  · rw [Function.extend_apply' _ _ _ h]
    exact Finset.sum_eq_zero fun x _ => by rw [ite_eq_right (fun hx => h ⟨x,hx⟩), zero_mul]

end

lemma probe_op {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y}
    (hf : Function.Injective f) : ThermalPrice.Op (probe f) 1 :=
  ⟨zero_le_one, fun _ => by rw [probe_mulVec, one_mul]; exact ThermalPrice.eu_comp_le _ hf⟩

lemma probe_pure {S X Y : Type} [Finite Y] {L : Layout S X} {M : Layout S Y}
    {f : X → Y} (hf : L.Local M f) :
    (L.prod M).Pure (ThermalPrice.vec (probe f)) := by
  unfold ThermalPrice.vec
  simp only [probe_apply]
  exact Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M)

lemma Cost.probe (t : ℝ) {m n : PortLayout} {f : m.port → n.port}
    (hf : Function.Injective f) (hl : m.net.Local n.net f) :
    Cost t n m (probe f) 0 :=
  .of_pure t (probe_op hf) (probe_pure (hl.map wall))

namespace PortLayout

variable {I : Type} [Fintype I] [Nonempty I] (m : I → PortLayout)

/-- Projection to a sector. -/
def tagOut (i : I) : Matrix (m i).port (sigma m).port ℂ := probe (tag m i)

/-- Injection into a sector. -/
def tagIn (i : I) : Matrix (sigma m).port (m i).port ℂ := (tagOut m i)ᵀ

@[simp] lemma tagOut_mulVec (i : I) (v : (sigma m).port → ℂ) :
    tagOut m i *ᵥ v = v ∘ tag m i := probe_mulVec ..

lemma tagIn_mulVec (i : I) (v : (m i).port → ℂ) :
    tagIn m i *ᵥ v = Function.extend (tag m i) v 0 :=
  probe_transpose_mulVec (tag_injective ..) _

@[simp] lemma tagOut_tagIn (i : I) [DecidableEq (m i).port] :
    tagOut m i * tagIn m i = 1 := by
  rw [tagIn, tagOut, probe_mul]
  ext x y
  simp [probe_apply, Matrix.one_apply, (tag_injective m i).eq_iff, eq_comm]

lemma tagOut_tagIn_zero {i j : I} (h : i ≠ j) :
    tagOut m i * tagIn m j = 0 := by
  rw [tagIn, tagOut, tagOut, probe_mul]
  ext x y
  rw [submatrix_apply, transpose_apply, probe_apply, ite_eq_right]
  · rfl
  · exact fun he => h (congrArg Sigma.fst
      (tag_sigma_injective m (a₁ := ⟨i,x⟩) (a₂ := ⟨j,y⟩) he.symm))

lemma tag_local (i : I) : (m i).net.Local (sigma m).net (tag m i) :=
  fun _ _ _ => (tag_rel ..).mpr

end PortLayout

variable {I : Type} [Fintype I] [Nonempty I]

lemma Cost.tagOut (t : ℝ) (m : I → PortLayout) (i : I) :
    Cost t (PortLayout.sigma m) (m i) (PortLayout.tagOut m i) 0 :=
  .probe t (PortLayout.tag_injective ..) (PortLayout.tag_local m i)

lemma Cost.tagIn (t : ℝ) (m : I → PortLayout) (i : I) :
    Cost t (m i) (PortLayout.sigma m) (PortLayout.tagIn m i) 0 :=
  (tagOut ..).transpose

namespace PP

variable {X Y Z : Type} {p : PP X} {q : PP Y}

lemma sol_zero (p : PP X) : p.Sol 0 0 := by
  rw [Sol, mulVec_zero]
  ext (_|_) <;> rfl

lemma Sol.add {v w x y} (h : p.Sol v x) (g : p.Sol w y) :
    p.Sol (v + w) (x + y) := by
  rw [Sol, mulVec_add, h, g]
  ext (_|_) <;> simp [pad]

lemma Sol.smul {v x} (h : p.Sol v x) (c : ℂ) :
    p.Sol (c • v) (c • x) := by
  rw [Sol, mulVec_smul, h]
  ext (_|_) <;> simp [pad]

section
variable [Fintype X]

lemma action_zero (p : PP X) (q : PP Y) : p.Action q 0 0 :=
  fun _ _ _ => by rw [zero_mulVec,zero_mulVec]; exact q.sol_zero

lemma action_one (p : PP X) [DecidableEq X] [DecidableEq p.portLayout.port] : p.Action p 1 1 :=
  fun _ _ h => by rwa [one_mulVec,one_mulVec]

lemma Action.smul {M E} (h : p.Action q M E) (c : ℂ) :
    p.Action q (c • M) (c • E) :=
  fun _ _ k => by rw [smul_mulVec,smul_mulVec]; exact (h k).smul _

lemma Action.add {M E N F} (h : p.Action q M E) (g : p.Action q N F) :
    p.Action q (M + N) (E + F) :=
  fun _ _ k => by rw [add_mulVec,add_mulVec]; exact (h k).add (g k)

lemma Action.mul [Fintype Y] {r : PP Z} {M E N F}
    (h : q.Action r N F) (g : p.Action q M E) :
    p.Action r (N * M) (F * E) :=
  fun _ _ k => by rw [← mulVec_mulVec,← mulVec_mulVec]; exact h (g k)

lemma action_sum {J : Type} (s : Finset J) {M : J → Matrix Y X ℂ}
    {E : J → Matrix q.portLayout.port p.portLayout.port ℂ}
    (h : ∀ j ∈ s, p.Action q (M j) (E j)) :
    p.Action q (∑ j ∈ s, M j) (∑ j ∈ s, E j) := by
  induction s using Finset.induction_on with
  | empty => simpa using action_zero p q
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

end

section
variable {A : I → Type} [∀ i, Fintype (A i)] (ps : ∀ i, PP (A i)) (i : I)

lemma sigma_out :
    (sigma ps).Action (ps i) (probe (Sigma.mk i)) (PortLayout.tagOut (fun i => (ps i).portLayout) i) :=
  fun _ _ h => by
    rw [probe_mulVec, PortLayout.tagOut_mulVec]
    exact (sol_sigma ..).mp h i

lemma sigma_in :
    (ps i).Action (sigma ps) (probe (Sigma.mk i))ᵀ (PortLayout.tagIn (fun i => (ps i).portLayout) i) :=
  fun v x h => (sol_sigma ..).mpr fun j => by
    rw [← PortLayout.tagOut_mulVec, mulVec_mulVec, probe_transpose_mulVec sigma_mk_injective]
    by_cases e : j = i
    · subst j
      erw [PortLayout.tagOut_tagIn (fun i => (ps i).portLayout) i, one_mulVec]
      simpa only [sigma_mk_injective.extend_apply] using h
    · have z : (fun a => Function.extend (Sigma.mk i) x (0 : Sigma A → ℂ) ⟨j,a⟩) = 0 :=
        funext fun _ => Function.extend_apply' _ _ _ (by
          rintro ⟨_,he⟩
          exact e (congrArg Sigma.fst he.symm))
      rw [z, PortLayout.tagOut_tagIn_zero _ e, zero_mulVec]
      exact sol_zero _

end

local instance (priority := 2000) (m : Bool → PortLayout) :
    Fintype (PortLayout.sigma m).port := (PortLayout.sigma m).fintype

/-- Modems for binary sum, false-left true-right. -/
abbrev pairLayout (p : PP X) (q : PP Y) (b : Bool) := (sides p q b).portLayout

lemma sol_sum' (p : PP X) (q : PP Y) (v : (p.sum q).portLayout.port → ℂ) (x : X ⊕ Y → ℂ) :
    (p.sum q).Sol v x ↔
      p.Sol (PortLayout.tagOut (pairLayout p q) false *ᵥ v) (x ∘ Sum.inl) ∧
      q.Sol (PortLayout.tagOut (pairLayout p q) true *ᵥ v) (x ∘ Sum.inr) := by
  refine (sol_sum p q v x).trans (and_congr ?_ ?_)
  · exact iff_of_eq (congrArg (fun u => p.Sol u (x ∘ Sum.inl))
      (PortLayout.tagOut_mulVec (pairLayout p q) false v).symm)
  · exact iff_of_eq (congrArg (fun u => q.Sol u (x ∘ Sum.inr))
      (PortLayout.tagOut_mulVec (pairLayout p q) true v).symm)

private lemma sum_tag_eq (m : Bool → PortLayout) (i : Bool) (v : (m i).port → ℂ) :
    PortLayout.tagOut m i *ᵥ (PortLayout.tagIn m i *ᵥ v) = v := by
  rw [mulVec_mulVec, PortLayout.tagOut_tagIn, one_mulVec]

private lemma sum_tag_ne (m : Bool → PortLayout) (i j : Bool) (h : i ≠ j) (v : (m j).port → ℂ) :
    PortLayout.tagOut m i *ᵥ (PortLayout.tagIn m j *ᵥ v) = 0 := by
  rw [mulVec_mulVec, PortLayout.tagOut_tagIn_zero m h, zero_mulVec]

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (p : PP X) (q : PP Y)

omit [DecidableEq Y] in
lemma sum_fst :
    (p.sum q).Action p (fromCols 1 0) (PortLayout.tagOut (pairLayout p q) false) :=
  fun v x h => by
    rw [fromCols_mulVec, one_mulVec, zero_mulVec, add_zero]
    exact ((sol_sum' p q v x).mp h).1

omit [DecidableEq X] in
lemma sum_snd :
    (p.sum q).Action q (fromCols 0 1) (PortLayout.tagOut (pairLayout p q) true) :=
  fun v x h => by
    rw [fromCols_mulVec, one_mulVec, zero_mulVec, zero_add]
    exact ((sol_sum' p q v x).mp h).2

omit [Fintype Y] [DecidableEq Y] in
lemma sum_inl :
    p.Action (p.sum q) (fromRows 1 0) (PortLayout.tagIn (pairLayout p q) false) :=
  fun v x h => by
    rw [sol_sum', fromRows_mulVec, one_mulVec, zero_mulVec]
    exact ⟨(congrArg (fun u => p.Sol u x) (sum_tag_eq (pairLayout p q) false v)).mpr h,
      (congrArg (fun u => q.Sol u 0) (sum_tag_ne (pairLayout p q) true false (by decide) v)).mpr q.sol_zero⟩

omit [Fintype X] [DecidableEq X] in
lemma sum_inr :
    q.Action (p.sum q) (fromRows 0 1) (PortLayout.tagIn (pairLayout p q) true) :=
  fun v x h => by
    rw [sol_sum', fromRows_mulVec, one_mulVec, zero_mulVec]
    exact ⟨(congrArg (fun u => p.Sol u 0) (sum_tag_ne (pairLayout p q) false true (by decide) v)).mpr p.sol_zero,
      (congrArg (fun u => q.Sol u x) (sum_tag_eq (pairLayout p q) true v)).mpr h⟩

end PP

open Filter
variable {ι : Type} {W : Env ι} {d : Bulk ι} {X Y Z : Frame ι}

lemma Env.mild_t (W : Env ι) : W.Mild (fun i => W.t i / W.eps i) :=
  (W.mild_const 1).of_le fun i => (div_le_one (W.eps_pos i)).mpr (W.t_le i)

namespace Rep

variable {p : Rep W d X} {q : Rep W d Y} {r : Rep W d Z}
  {M M' : Mats Y X} {N : Mats Z Y} {T : Mats Z X}

private lemma lit_comp_proof (h : q.Lit r N) (g : p.Lit q M) :
    p.Lit r (fun i => N i * M i) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,g⟩ := g
  refine ⟨fun i => a i + b i, by simpa [add_div] using ha.add hb, ?_⟩
  filter_upwards [h,g]
  rintro i ⟨E,hE,h⟩ ⟨F,hF,g⟩
  exact ⟨_,hE.mul hF,h.mul g⟩

private lemma lit_add_proof (h : p.Lit q M) (g : p.Lit q M') :
    p.Lit q (fun i => M i + M' i) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,g⟩ := g
  refine ⟨fun i => max (a i) (b i) +
    (2 * max (p.pp i).portLayout.rad (q.pp i).portLayout.rad + W.t i), ?_, ?_⟩
  · simp only [add_div, mul_div_assoc, ← max_div_div_right (W.eps_pos _).le]
    exact (ha.max hb).add (((p.rad.max q.rad).const_mul (by norm_num)).add W.mild_t)
  · filter_upwards [h,g]
    rintro i ⟨E,hE,h⟩ ⟨F,hF,g⟩
    exact ⟨_,hE.add hF (W.t_pos i),h.add g⟩

lemma lit_sum_fst (p : Rep W d X) (q : Rep W d Y) :
    (p.sum q).Lit p (fun _ => fromCols 1 0) :=
  lit_of_cost_zero fun i => ⟨_,
    Cost.tagOut _ ((p.pp i).pairLayout (q.pp i)) false, PP.sum_fst ..⟩

lemma lit_sum_snd (p : Rep W d X) (q : Rep W d Y) :
    (p.sum q).Lit q (fun _ => fromCols 0 1) :=
  lit_of_cost_zero fun i => ⟨_,
    Cost.tagOut _ ((p.pp i).pairLayout (q.pp i)) true, PP.sum_snd ..⟩

lemma lit_sum_inl (p : Rep W d X) (q : Rep W d Y) :
    p.Lit (p.sum q) (fun _ => fromRows 1 0) :=
  lit_of_cost_zero fun i => ⟨_,
    Cost.tagIn _ ((p.pp i).pairLayout (q.pp i)) false, PP.sum_inl ..⟩

lemma lit_sum_inr (p : Rep W d X) (q : Rep W d Y) :
    q.Lit (p.sum q) (fun _ => fromRows 0 1) :=
  lit_of_cost_zero fun i => ⟨_,
    Cost.tagIn _ ((p.pp i).pairLayout (q.pp i)) true, PP.sum_inr ..⟩

private lemma lit_rows_proof :
    p.Lit (q.sum r) (fun i => fromRows (M i) (T i)) ↔ p.Lit q M ∧ p.Lit r T := by
  constructor
  · intro h
    exact ⟨by simpa [fromCols_mul_fromRows] using lit_comp_proof (lit_sum_fst q r) h,
           by simpa [fromCols_mul_fromRows] using lit_comp_proof (lit_sum_snd q r) h⟩
  · rintro ⟨h,g⟩
    refine (lit_add_proof (lit_comp_proof (lit_sum_inl q r) h)
      (lit_comp_proof (lit_sum_inr q r) g)).congr (.of_forall fun i => ?_)
    ext (_|_) <;> simp [fromRows_mul]

private lemma lit_cols_proof :
    (p.sum q).Lit r (fun i => fromCols (T i) (N i)) ↔ p.Lit r T ∧ q.Lit r N := by
  constructor
  · intro h
    exact ⟨by simpa [fromCols_mul_fromRows] using lit_comp_proof h (lit_sum_inl p q),
           by simpa [fromCols_mul_fromRows] using lit_comp_proof h (lit_sum_inr p q)⟩
  · rintro ⟨h,g⟩
    refine (lit_add_proof (lit_comp_proof h (lit_sum_fst p q))
      (lit_comp_proof g (lit_sum_snd p q))).congr (.of_forall fun i => ?_)
    ext x (_|_) <;> simp [mul_fromCols]

end Rep

theorem Kit.of_estimates : Kit where
  identity _ _ := Cost.one ..
  laws := {
    zero _ _ := Rep.lit_of_cost_zero fun _ => ⟨_,Cost.zero ..,PP.action_zero ..⟩
    scalar _ _ hc := Rep.lit_of_cost_zero fun i =>
      ⟨_,(Cost.one ..).smul (hc i),(PP.action_one _).smul _⟩
    comp := Rep.lit_comp_proof
    rows := Rep.lit_rows_proof
    cols := Rep.lit_cols_proof }

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Places.OrbitHull
section

/-!
# Span of the Galois orbit

Irreducibility gives an ultrafilter on automorphisms fixing the algebraic numbers such that the
images of each finite tuple on any member set span its orbit. Algebraic tuples generate this
span.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}

section

def Fix (g : Arch) : Prop := ∀ z ∈ alpha, g z = z

abbrev Auto := {g : Arch // Fix g}

def orbit (x : X → ℂ) : Set (X → ℂ) :=
  Set.range (fun g : Auto => g.val ∘ x)

def hull (x : X → ℂ) : Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ (orbit x)

end

open Groups
variable [Finite X]

omit [Finite X] in
lemma self_orbit (x : X → ℂ) : x ∈ orbit x :=
  ⟨⟨1,fun _ _ => rfl⟩, rfl⟩

omit [Finite X] in
lemma locus (x : X → ℂ) : zClosureOver qbar {x} = zClosure (orbit x) := by
  unfold zClosureOver
  congr 1
  ext y
  simp only [Set.image_singleton, Set.mem_iUnion, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ,h,rfl⟩
    let g : Arch := { σ with commutes' := by simp }
    have e : Fix g := fun _ hz => h ⟨_,hz⟩
    exact ⟨⟨g,e⟩, rfl⟩
  · rintro ⟨⟨g,h⟩,rfl⟩
    exact ⟨g.toRingEquiv, fun z => h _ z.property, rfl⟩

lemma irred (x : X → ℂ) : ZIrreducible (orbit x) := by
  rw [← zIrreducible_zClosure_iff, ← locus]
  exact zIrreducible_zClosureOver_singleton x

def gen : Filter Auto where
  sets := {s | ∃ (X : Type) (_ : Finite X) (x : X → ℂ) (U : Set (X → ℂ)), ZOpen U ∧
    (orbit x ∩ U).Nonempty ∧ ∀ g : Auto, g.val ∘ x ∈ U → g ∈ s}
  univ_sets := ⟨Unit,inferInstance,0,_,zOpen_univ,⟨0, self_orbit _, trivial⟩,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨X,f,x,U,o,n,h⟩ sub
    exact ⟨X,f,x,U,o,n,fun g hg => sub (h g hg)⟩
  inter_sets := by
    rintro _ _ ⟨X,_,x,U,o,n,h⟩ ⟨Y,_,y,V,p,m,k⟩
    let z := Sum.elim x y
    let U' := (fun w : X ⊕ Y → ℂ => w ∘ Sum.inl) ⁻¹' U
    let V' := (fun w : X ⊕ Y → ℂ => w ∘ Sum.inr) ⁻¹' V
    have o' : ZOpen U' := o.preimage (regular_pi fun _ => regular_apply _)
    have p' : ZOpen V' := p.preimage (regular_pi fun _ => regular_apply _)
    refine ⟨_,inferInstance,z,_,o'.inter p',
      (irred z).isIrreducible.2 _ _ o'.isOpen p'.isOpen ?_ ?_,
      fun g hg => ⟨h g hg.1,k g hg.2⟩⟩
    · obtain ⟨_,⟨g,rfl⟩,a⟩ := n
      exact ⟨_,⟨g,rfl⟩,a⟩
    · obtain ⟨_,⟨g,rfl⟩,a⟩ := m
      exact ⟨_,⟨g,rfl⟩,a⟩

lemma closedSpace (M : Submodule ℂ (X → ℂ)) : ZClosed (M : Set (X → ℂ)) :=
  regular_id.vPi.zClosed_mem M

theorem rich :
    ∃ u : Ultrafilter Auto, ∀ {X : Type} [Finite X] (x : X → ℂ) (A : Set (X → ℂ)),
      (∀ᶠ g : Auto in u, g.val ∘ x ∈ A) → hull x ≤ Submodule.span ℂ A := by
  have : gen.NeBot := by
    constructor
    rw [Ne, ← empty_mem_iff_bot]
    rintro ⟨_,_,_,_,_,⟨_,⟨g,rfl⟩,hg⟩,h⟩
    exact h g hg
  refine ⟨Ultrafilter.of gen, fun {X} _ x A h => Submodule.span_le.mpr ?_⟩
  intro y hy
  by_contra ne
  have hh : ∀ᶠ g in gen, g.val ∘ x ∉ Submodule.span ℂ A :=
    ⟨X,inferInstance,x,_,(closedSpace (Submodule.span ℂ A)).isClosed.isOpen_compl,
      ⟨y,hy,ne⟩,fun _ e => e⟩
  obtain ⟨g,hg,c⟩ := (h.and (hh.filter_mono (Ultrafilter.of_le _))).exists
  exact c (Submodule.subset_span hg)

lemma algebraic_span (x : X → ℂ) :
    x ∈ Submodule.span ℂ {y | y ∈ hull x ∧ ∀ i, y i ∈ alpha} := by
  have sub : zClosureOver qbar {x} ⊆ (hull x : Set (X → ℂ)) := by
    rw [locus]
    exact zClosure_minimal Submodule.subset_span (closedSpace _)
  let A := {y | y ∈ zClosureOver qbar {x} ∧ IsRationalPoint qbar y}
  have mem : x ∈ zClosure A := by
    unfold A
    rw [zClosed_zClosureOver.zConstructible.zClosure_isRationalPoint definedOver_zClosureOver]
    exact subset_zClosure (subset_zClosureOver rfl)
  refine zClosure_minimal ?_ (closedSpace _) mem
  rintro y ⟨hy,h⟩
  exact Submodule.subset_span ⟨sub hy,
    fun i => isRationalPoint_iff_mem.mp (isRationalPoint_pi_iff.mp h i)⟩

lemma map_alpha (σ : Arch) {z : ℂ} (h : z ∈ alpha) : σ z ∈ alpha :=
  mem_algebraicClosure_iff.mpr ((mem_algebraicClosure_iff.mp h).algHom σ.toAlgHom)

theorem dense_hull (σ : Arch) (x : X → ℂ) :
    σ ∘ x ∈ closure ((fun y => σ ∘ y) '' {y | y ∈ hull x ∧ ∀ i, y i ∈ alpha}) := by
  suffices ∀ y ∈ Submodule.span ℂ {y | y ∈ hull x ∧ ∀ i, y i ∈ alpha},
      σ ∘ y ∈ closure ((fun y => σ ∘ y) '' {y | y ∈ hull x ∧ ∀ i, y i ∈ alpha}) from
    this x (algebraic_span x)
  intro y hy
  induction hy using Submodule.span_induction with
  | mem z h => exact subset_closure ⟨z,h,rfl⟩
  | zero => exact subset_closure ⟨0,⟨(hull x).zero_mem,fun _ => alpha.zero_mem⟩,rfl⟩
  | add y z _ _ ih jh =>
      rw [show σ ∘ (y + z) = σ ∘ y + σ ∘ z from funext fun _ => map_add σ _ _]
      refine map_mem_closure₂ continuous_add ih jh ?_
      rintro _ ⟨v,⟨hv,hv'⟩,rfl⟩ _ ⟨w,⟨hw,hw'⟩,rfl⟩
      exact ⟨v+w,⟨(hull x).add_mem hv hw,fun i => alpha.add_mem (hv' i) (hw' i)⟩,
        funext fun _ => map_add σ _ _⟩
  | smul a y _ ih =>
      rw [show σ ∘ (a • y) = σ a • (σ ∘ y) from funext fun _ => map_mul σ _ _]
      have hd : Dense (qbar : Set ℂ) := dense_of_I_mem I_mem
      refine map_mem_closure₂ continuous_smul (hd _) ih ?_
      rintro b hb _ ⟨v,⟨hv,hv'⟩,rfl⟩
      refine ⟨σ.symm b • v, ⟨(hull x).smul_mem _ hv,
        fun i => alpha.mul_mem (map_alpha _ hb) (hv' i)⟩, ?_⟩
      ext i
      simp

end Coupling
end OAI.NumberTheory.Transcendence.Schanuel.Places

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Places.GaloisClasses
section

/-!
# Separating embeddings

Pairing an integral basis with its scaled trace-dual basis detects when two embeddings agree on
a finite extension of ℚ. For a finite tuple of complex numbers we use a field of definition of
its algebraic locus.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}

open Groups Module

section

structure Tags where
  J : Type
  [fin : Fintype J]
  [ne : Nonempty J]
  emit : J → ℂ
  read : J → ℂ
  emit_int : ∀ j, IsIntegral ℤ (emit j)
  read_int : ∀ j, IsIntegral ℤ (read j)
  bounded : ∃ C : ℝ, ∀ (σ : Arch) (j : J), ‖σ (emit j)‖ ≤ C
  d : ℕ
  dpos : 0 < d
  diagonal : read ⬝ᵥ emit = d
  choices : ∀ σ τ : Arch, (σ ∘ read) ⬝ᵥ (τ ∘ emit) ≠ 0 →
    (σ ∘ read) ⬝ᵥ (τ ∘ emit) = d

instance fieldsch19749p0 : OAI.schProjectionType (@Tags.fin) := @Tags.fin
instance fieldsch19749p1 : OAI.schProjectionType (@Tags.ne) := @Tags.ne

def Tags.Pair (t : Tags) (σ τ : Arch) : Prop :=
  (σ ∘ t.read) ⬝ᵥ (τ ∘ t.emit) ≠ 0

end

open NumberField

lemma of_field (E : Type) [Field E] [NumberField E] (i : E →+* ℂ) :
    ∃ t : Tags, ∀ σ τ : Arch, t.Pair σ τ → ∀ x, σ (i x) = τ (i x) := by
  classical
  let J := Free.ChooseBasisIndex ℤ (RingOfIntegers E)
  let b : Basis J ℚ E := integralBasis E
  obtain ⟨d,dp,-,bd⟩ := Arith.Place.exists_denominator b.traceDual (Set.finite_range _)
  let read j := i (d * b.traceDual j)
  let emit := i ∘ b
  let ext (σ : Arch) := σ.toRingEquiv.toRingHom.comp i
  have e (σ τ : Arch) : (σ ∘ read) ⬝ᵥ (τ ∘ emit) =
      if ext τ = ext σ then (d:ℂ) else 0 := by
    have h : σ ∘ read = (d:ℂ) • (ext σ ∘ b.traceDual) := by
      funext j; simp [read, ext]
    rw [h, show τ ∘ emit = ext τ ∘ b from rfl, smul_dotProduct,
      Exponential.dotProduct_embeddings_traceDual]
    split <;> simp
  have glue (σ τ : Arch) (h : (σ ∘ read) ⬝ᵥ (τ ∘ emit) ≠ 0) :
      ext τ = ext σ :=
    by_contradiction fun ne => h ((e σ τ).trans (ite_eq_right ne))
  refine ⟨{
    J := J
    emit := emit
    read := read
    emit_int := ?_
    read_int := fun j => (bd j).map i.toIntAlgHom
    bounded := ?_
    d := d
    dpos := dp
    diagonal := (e 1 1).trans (ite_eq_left rfl)
    choices := fun σ τ h => (e σ τ).trans (ite_eq_left (glue σ τ h)) },
    fun σ τ h x => DFunLike.congr_fun (glue σ τ h).symm x⟩
  · intro j
    have int : IsIntegral ℤ (b j) := by
      rw [show b j = _ from integralBasis_apply E j]
      exact ((RingOfIntegers.basis E) j).property
    exact int.map i.toIntAlgHom
  · obtain ⟨C,h⟩ := (Set.finite_range
      (fun p : (E →+* ℂ) × J => ‖p.1 (b p.2)‖)).bddAbove
    exact ⟨C, fun σ j => h ⟨(ext σ,j),rfl⟩⟩

/-- On the given tuple, τ can be replaced by σ after an element of
Aut(ℂ/Qbar), as long as tags at σ and τ pair nontrivially. -/
theorem tagged [Finite X] (x : X → ℂ) :
    ∃ t : Tags, ∀ σ τ : Arch, t.Pair σ τ →
      ∃ g : Arch, Fix g ∧ ∀ i, σ (g (x i)) = τ (x i) := by
  obtain ⟨E,fd,e⟩ := exists_zClosureOver_finite ℚ qbar {x}
  let := NumberField.of_module_finite ℚ E
  obtain ⟨t,tag⟩ := of_field E (algebraMap E ℂ)
  refine ⟨t, fun σ τ h => ?_⟩
  let k := (τ.trans σ.symm).toRingEquiv
  have fixes : Fixes k E := fun z => (σ.symm_apply_eq).mpr (tag σ τ h z).symm
  have same := (zClosureOver_singleton_eq_of_twist (x := x) fixes).trans e
  have comp := (zIrreducible_singleton (x := twist k x)).isComponent_zClosureOver E qbar
  rw [same] at comp
  have eq := comp.eq (zIrreducible_zClosureOver_singleton x) (fun _ => id) comp.subset
  obtain ⟨g,hg,gx⟩ := zClosureOver_singleton_eq_iff.mp eq.symm
  exact ⟨{ g with commutes' := by simp }, fun _ hz => hg ⟨_,hz⟩,
    fun i => σ.eq_symm_apply.mp (congrFun gx i)⟩

end Coupling
end OAI.NumberTheory.Transcendence.Schanuel.Places

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Places.Generic
section

/-!
# Galois invariance of the limiting profile

Taking an ultralimit over automorphisms fixing the algebraic numbers gives a profile whose value
agrees with the supremum over each orbit.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}

def turn (v : Profile) (σ : Arch) : Profile where
  ρ L x := v.ρ L (σ ∘ x)
  nonneg _ _ := v.nonneg ..
  zero {X} _ _ L := by
    rw [show σ ∘ (0 : X → ℂ) = 0 from funext fun _ => map_zero σ]
    exact v.zero _
  mono h := v.mono (h.hom σ)
  prod L x := by
    rw [← v.prod]
    congr 1
    ext
    simp
  weak s := by
    obtain ⟨c,hc,h⟩ := v.weak s
    refine ⟨c,hc,fun L hL _ _ _ x => ?_⟩
    rw [show σ ∘ ∑ i, x i = ∑ i, σ ∘ x i by ext; simp]
    exact h L hL _

lemma turn_cold {v : Profile} (h : TightConic v) (σ : Arch) : TightConic (turn v σ) := by
  constructor
  · intro a b
    have e (I : Type) : σ ∘ shared I Bool ℂ = shared I Bool ℂ := by
      ext
      simp [shared,apply_ite σ]
    simpa [Profile.overhead,Profile.shPrice,Profile.log,turn,e] using h.tight a b
  · intro S X _ _ L x p q a b ha hb
    exact h.conic L (σ ∘ x) p q ha hb

lemma map_pow_tensor (σ : Arch) (x : X → ℂ) (n : ℕ) :
    σ ∘ tpow x n = tpow (σ ∘ x) n := by
  ext
  simp

variable {w v : Profile}

lemma span_loss [Finite X] [Nonempty X] (h : v.Good) (L : Layout Plane X)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set ((Fin n → X) → ℂ)),
      (∀ x ∈ A, IsSymmetric x) →
      (∀ x ∈ A, v.ρ (L.pow n) x ≤ a ^ n) →
      ∀ x ∈ Submodule.span ℂ A, v.ρ (L.pow n) x ≤ b ^ n := by
  have t : (1:ℝ) < 2 := by norm_num
  filter_upwards [Profile.eventually_span L
    (sub_pos.mpr (Real.logb_lt_logb t ha hab))] with n hn
  have e {r : ℝ} (hr : 0 < r) : (2:ℝ) ^ (Real.logb 2 r * n) = r ^ n := by
    rw [Real.rpow_mul_natCast (by norm_num), Real.rpow_logb (by norm_num) t.ne' hr]
  simpa only [add_sub_cancel, e ha, e (ha.trans hab)] using hn v h (Real.logb 2 a)

structure Generic (w v : Profile) : Prop extends TightConic v where
  limit : ∃ u : Ultrafilter Auto, ∀ {X : Type} [Finite X] [Nonempty X]
    (L : Layout Plane X) (x : X → ℂ),
    Tendsto (fun g : Auto => w.ρ L (g.val ∘ x)) u (𝓝 (v.ρ L x))
  pay {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → ℂ)
      {a : ℝ} (ha : v.ρ L x < a) :
    ∃ n : ℕ, 0 < n ∧ ∀ y ∈ hull (tpow x n), w.ρ (L.pow n) y ≤ a ^ n

theorem generic (h : TightConic w) : ∃ v, Generic w v := by
  obtain ⟨u,hu⟩ := rich
  obtain ⟨v,hv,hl⟩ := TightConic.compact u (fun g => turn_cold h g.val)
  refine ⟨v,hv,⟨u,hl⟩,?_⟩
  intro X _ _ L x b hb
  obtain ⟨a,ha,hab⟩ := exists_between hb
  obtain ⟨n,pos,hn⟩ := ((eventually_gt_atTop 0).and
    (span_loss h.tight.good L ((v.nonneg L x).trans_lt ha) hab)).exists
  refine ⟨n,pos,?_⟩
  let A := {y | IsSymmetric y ∧ w.ρ (L.pow n) y ≤ a ^ n}
  suffices hull (tpow x n) ≤ Submodule.span ℂ A from
    fun y hy => hn A (fun _ => And.left) (fun _ => And.right) y (this hy)
  apply hu
  filter_upwards [(hl L x).eventually (gt_mem_nhds ha)] with g hg
  rw [map_pow_tensor]
  exact ⟨isSymmetric_tpow _ _, by rw [w.pow]; exact pow_le_pow_left₀ (w.nonneg ..) hg.le _⟩

namespace Generic

variable [Finite X] [Nonempty X] (h : Generic w v)
include h

lemma bounds (L : Layout Plane X) (x : X → ℂ) {g : Arch} (hg : Fix g) :
    w.ρ L (g ∘ x) ≤ v.ρ L x := by
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n,hn,p⟩ := h.pay L x ha
  refine le_of_pow_le_pow_left₀ hn.ne' ((v.nonneg L x).trans ha.le) ?_
  rw [← w.pow, ← map_pow_tensor]
  exact p _ (Submodule.subset_span ⟨⟨g,hg⟩, rfl⟩)

lemma invariant_le (L : Layout Plane X) (x : X → ℂ) {g : Arch} (hg : Fix g) :
    v.ρ L (g ∘ x) ≤ v.ρ L x := by
  obtain ⟨u,hu⟩ := h.limit
  refine le_of_tendsto (hu _ _) (.of_forall fun f => ?_)
  exact h.bounds L x (g := f.val * g) (fun z hz => by
    rw [AlgEquiv.mul_apply, hg z hz, f.property z hz])

theorem invariant (L : Layout Plane X) (x : X → ℂ) {g : Arch} (hg : Fix g) :
    v.ρ L (g ∘ x) = v.ρ L x := by
  refine le_antisymm (h.invariant_le L x hg) ?_
  have f : Fix g.symm := fun z hz => g.injective (by simp [hg z hz])
  simpa [Function.comp_def] using h.invariant_le L (g ∘ x) f

theorem agree (L : Layout Plane X) {x : X → ℂ} (hx : ∀ i, x i ∈ alpha) :
    v.ρ L x = w.ρ L x := by
  obtain ⟨u,hu⟩ := h.limit
  refine tendsto_nhds_unique_of_eventuallyEq (hu L x) tendsto_const_nhds ?_
  exact .of_forall (fun g => congrArg _ (funext fun i => g.property _ (hx i)))

end Generic

end Coupling
end OAI.NumberTheory.Transcendence.Schanuel.Places

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Places.TensorPowers
section

/-!
# Integral spanning families for tensor powers

When the budget exceeds the mean cost, sufficiently high powers lie in the span of integral
tensors with short representations at every conjugate. These representations respect the pairing
of embeddings.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}
open Arith Bornology

structure Packed (t : Tags) (x : X → ℂ) (f : Arch → ℝ)
    (n : ℕ) (b ε : ℝ) (y : (Fin n → X) → ℂ) : Prop where
  integral : ∀ w, IsIntegral ℤ (y w)
  rep (σ : Arch) :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K), Fintype.card K ≤ Real.exp (n * ε) ∧
      ∃ (τ : K → Arch) (c : K → ℂ),
        (∀ k, c k ≠ 0 → t.Pair σ (τ k) ∧ ‖c k‖ ≤ Real.exp (n * (b - f (τ k)))) ∧
        σ ∘ y = ∑ k, c k • tpow (τ k ∘ x) n

variable (t : Tags) (n : ℕ) (x : X → ℂ)
variable [Nonempty X]

abbrev Shelf (t : Tags) (X : Type) (n : ℕ) := t.J × (X → Fin (n+1))

def batch (t : Tags) (x : X → ℂ) (n : ℕ) (i : Shelf t X n) :=
  t.emit i.1 * tpow x n (Function.invFun wordType i.2)

lemma batch_word (j : t.J) (w : Fin n → X) :
    batch t x n (j, wordType w) = t.emit j * tpow x n w := by
  obtain ⟨_,eq⟩ := (isSymmetric_tpow x n).factor
  simp only [batch,eq, Function.comp_apply, Function.apply_invFun_apply]

def unpack (t : Tags) (σ : Arch) : (Shelf t X n → ℂ) →ₗ[ℂ] ((Fin n → X) → ℂ) where
  toFun g w := ∑ j, σ (t.read j) * g (j, wordType w)
  map_add' := by intros; ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [Finset.mul_sum, mul_left_comm]

lemma unpack_batch (σ τ : Arch) :
    unpack n t σ (τ ∘ batch t x n) =
      ((σ ∘ t.read) ⬝ᵥ (τ ∘ t.emit)) • tpow (τ ∘ x) n := by
  ext
  simp [unpack,batch_word,dotProduct,Finset.sum_mul,mul_assoc]

variable [Fintype X] {f : Arch → ℝ} {a b ε : ℝ}
open scoped Classical

lemma of_short {g : Shelf t X n → ℂ} (hg : ∀ i, IsIntegral ℤ (g i))
    (hs : ∀ σ : Arch, Short (Set.range (atom (batch t x n)
      (fun τ => n * (f τ - a)))) (σ ∘ g))
    (card : (Fintype.card (Shelf t X n) : ℝ) + 1 ≤ Real.exp (n * ε))
    (slack : 2 * (t.d:ℝ) ≤ Real.exp (n * (b-a))) :
    Packed t x f n b ε (unpack n t 1 g) := by
  refine ⟨fun w => IsIntegral.sum _ (fun j _ => (t.read_int j).mul (hg (j,wordType w))), ?_⟩
  intro σ
  obtain ⟨K,_,_,hk,v,c,hv,hc,r⟩ := hs σ
  choose τ hτ using hv
  let mult k := (σ ∘ t.read) ⬝ᵥ (τ k ∘ t.emit)
  refine ⟨K, inferInstance, inferInstance, (le_trans (by exact_mod_cast hk) card),
    τ, fun k => c k * mult k * Real.exp (-(n * (f (τ k) - a))), ?_, ?_⟩
  · intro k h
    have p := right_ne_zero_of_mul (left_ne_zero_of_mul h)
    refine ⟨p, ?_⟩
    dsimp only
    rw [show mult k = _ from t.choices _ _ p, norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [show (n:ℝ) * (b - f (τ k)) = n * (b-a) + -(n * (f (τ k)-a)) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (hc k) (Nat.cast_nonneg _)).trans slack) (Real.exp_pos _).le
  · rw [show σ ∘ unpack n t 1 g = unpack n t σ (σ ∘ g) by ext; simp [unpack],
      ← r, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← hτ k, atom, map_smul, map_smul, unpack_batch, smul_smul,
      smul_smul, mul_right_comm (c k)]

lemma batch_size (w : Place) (i : Shelf t X n) :
    w.abv (batch t x n i) ≤ w.abv (t.emit i.1) * Real.exp (n * w.lmax x) := by
  rw [batch, map_mul]
  refine mul_le_mul_of_nonneg_left ?_ (w.abv.nonneg _)
  rw [tpow_apply, map_prod]
  simpa [Real.exp_nat_mul] using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun k _ => w.abv.nonneg (x (Function.invFun wordType i.2 k)))
    (fun _ _ => w.le_exp_lmax ..)

lemma batch_bounded (a : ℝ) (h : ∀ σ, (Place.arch σ).lmax x ≤ f σ) :
    IsBounded (Set.range (atom (batch t x n) (fun σ => n * (f σ - a)))) := by
  obtain ⟨C,hC⟩ := t.bounded
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 1 (Classical.arbitrary _))
  refine isBounded_iff_forall_norm_le.mpr ⟨C * Real.exp (n * a), ?_⟩
  rintro _ ⟨σ,rfl⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
  rw [atom, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (batch_size t n x (Place.arch σ) i)
    (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul (hC ..) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hc
  linarith only [mul_le_mul_of_nonneg_left (h σ) (Nat.cast_nonneg (α := ℝ) n)]

omit [Nonempty X] in
lemma small_shelf (h : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      200 * ((Fintype.card (Shelf t X n) : ℝ)+1)^4 ≤ Real.exp (n*ε) := by
  have pos : 0 < ε / Real.log 2 := by positivity
  filter_upwards [eventually_poly_le (1 + (1 + Fintype.card X)*4) pos,
    eventually_ge_atTop 200, eventually_ge_atTop (Fintype.card t.J)] with n hn h1 h2
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← mul_assoc,
    mul_div_cancel₀ _ (by positivity : Real.log 2 ≠ 0), mul_comm ε] at hn
  simp only [Shelf, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  refine le_trans ?_ hn
  norm_cast
  rw [pow_add, pow_one, pow_mul, pow_add, pow_one]
  refine Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left ?_ _)
  rw [add_mul, one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h2) (Nat.one_le_pow _ _ (by omega))

theorem packed_span [TransferLaws] (μ : Law)
    (sym : ∀ σ, f (mirror σ) = f σ) (hf : ArchLogBounded f)
    (lower : ∀ σ, (Place.arch σ).lmax x ≤ f σ) (he : 0 < ε)
    (budget : μ.arch f + μ.fin (fun w => (Place.fin w).lmax x) < b) :
    ∀ᶠ n : ℕ in atTop,
      tpow x n ∈ Submodule.span ℂ {y | Packed t x f n b ε y} := by
  obtain ⟨a,ha,ab⟩ := exists_between budget
  obtain ⟨η,hη,hηa⟩ := exists_between (sub_pos.mpr ha)
  have tend : Tendsto (fun n : ℕ => Real.exp (n * (b-a))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr ab))
  filter_upwards [eventually_gt_atTop 0, tend.eventually (eventually_ge_atTop (2 * (t.d:ℝ))),
    small_shelf (X := X) t he, small_shelf (X := X) t hη]
    with n hp slack small room
  have raw := orbit_span μ (batch t x n)
    (F := fun σ => n * (f σ - a))
    (G := fun w => n * (Place.fin w).lmax x)
    (fun σ => by rw [sym])
    (batch_bounded t n x a lower)
    (fun w i => (batch_size t n x (Place.fin w) i).trans
      (mul_le_of_le_one_left (Real.exp_pos _).le
        (abv_le_one_of_isIntegral w.nonarch (t.emit_int _))))
    ((hf.sub (ArchLogBounded.const a)).const_mul _) ((LogBoundedOn.lmax x).const_mul _) room
    (by
      rw [mean_const_mul, mean_const_mul, mean_sub, μ.arch_const, ← mul_add, ← mul_add]
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith only [hηa]))
  have e : unpack n t 1 (batch t x n) = (t.d:ℂ) • tpow x n := by
    simpa [Function.comp_def, t.diagonal] using unpack_batch t n x 1 1
  apply (Submodule.smul_mem_iff _ (s := (t.d:ℂ)) (by exact_mod_cast t.dpos.ne')).mp
  rw [← e]
  refine (Submodule.span_le (p := Submodule.comap (unpack n t 1)
    (Submodule.span ℂ {y | Packed t x f n b ε y}))).mpr ?_ raw
  rintro g ⟨hg,hs⟩
  refine Submodule.subset_span (of_short t n x hg hs ?_ slack)
  exact (le_self_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by decide : 4 ≠ 0)).trans
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 200)).trans small)

end Coupling
end OAI.NumberTheory.Transcendence.Schanuel.Places

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Places.Global
section

/-!
# Extension of price bounds to complex tensors

After applying an embedding, approximate tensor powers by algebraic tuples in the span of the
Galois orbit. Continuity and an asymptotic bound on the span extend the inequality to ℂ.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}
variable {w v : Profile} {σ : Arch} {P : Thermal 1}

open scoped Matrix Matrix.Norms.L2Operator Classical

section

variable [Fintype X] [Fintype Y]

lemma eval_bound [Nonempty X] (h : Generic w v) (hp : AdmissiblePrice P w σ)
    (L : Layout Plane X) (x : X → ℂ) :
    P.ρ L (σ ∘ x) ≤ v.ρ L x * eu (σ ∘ x) := by
  refine ge_of_tendsto ((tendsto_id'.mpr
    (nhdsWithin_le_nhds (s := Set.Ioi (v.ρ L x)))).mul_const _) ?_

  filter_upwards [self_mem_nhdsWithin] with a ha
  obtain ⟨n,pos,bound⟩ := h.pay L x ha
  have hn : 0 ≤ a := le_of_lt ((v.nonneg ..).trans_lt ha)
  change _ ≤ a * _
  apply le_of_pow_le_pow_left₀ pos.ne' (mul_nonneg hn (eu_nonneg _))
  rw [← P.pow, mul_pow, ← eu_tpow, ← map_pow_tensor]
  have hc : IsClosed {y | P.ρ (L.pow n) y ≤ a ^ n * eu y} :=
    isClosed_le (P.continuous _) (continuous_const.mul continuous_eu)
  refine closure_minimal ?_ hc (dense_hull σ (tpow x n))
  rintro _ ⟨y,⟨hy,hya⟩, rfl⟩
  refine (hp.upper _ hya).trans ?_
  rw [Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (bound y hy) (eu_nonneg _)

abbrev Rect (n : ℕ) (X Y : Type) := Fin n → X × Y

def flat {n} (x : Rect n X Y → ℂ) : Matrix (Fin n → X) (Fin n → Y) ℂ :=
  Matrix.of fun i j => x (fun l => (i l, j l))

omit [Fintype X] in
lemma flat_pow (M : Matrix X Y ℂ) (y : Y → ℂ) (n : ℕ) :
    flat (tpow (vec M) n) *ᵥ tpow y n = tpow (M *ᵥ y) n := by
  ext i
  simp [Matrix.mulVec, dotProduct, flat, vec, Fintype.prod_sum, Finset.prod_mul_distrib]

lemma flat_op {M : Matrix X Y ℂ} {b : ℝ} (hop : Op M b) (n : ℕ) :
    ‖flat (tpow (vec M) n)‖ ≤ b ^ n :=
  (op_iff ..).mp (by simpa using! Op.pi (fun _ : Fin n => hop))

omit [Fintype X] [Fintype Y] in
lemma flat_cont (n : ℕ) : Continuous (flat (n := n) (X := X) (Y := Y)) := by
  unfold flat
  fun_prop

variable [Nonempty X] [Nonempty Y] (L : Layout Plane X) (R : Layout Plane Y)

lemma pass_kernel (hp : AdmissiblePrice P w σ) {n : ℕ} {x : Rect n X Y → ℂ} {a : ℝ}
    (ha : ∀ z ∈ hull x, w.ρ ((L.prod R).pow n) z ≤ a) (y) :
    P.ρ (L.pow n) (flat (σ ∘ x) *ᵥ y) ≤ a * ‖flat (σ ∘ x)‖ * P.ρ (R.pow n) y := by
  have hc : IsClosed {z : Rect n X Y → ℂ |
      P.ρ (L.pow n) (flat z *ᵥ y) ≤ a * ‖flat z‖ * P.ρ (R.pow n) y} :=
    isClosed_le ((P.continuous _).comp ((flat_cont n).matrix_mulVec continuous_const))
      ((continuous_const.mul (flat_cont n).norm).mul continuous_const)
  refine closure_minimal ?_ hc (dense_hull σ x)
  rintro _ ⟨z,⟨hz,hza⟩, rfl⟩
  have hw : w.ρ ((L.pow n).prod (R.pow n)) (vec (flat z)) ≤ a := by
    refine le_trans ?_ (ha z hz)
    exact w.pull (f := fun p i => (p.1 i, p.2 i))
      (fun _ _ _ e i => ⟨e.1 i,e.2 i⟩) (fun _ => rfl)
  refine (hp.kernel (L.pow n) (R.pow n) (M := flat z) (fun _ _ => hza _)
    (Op.norm _) y).trans ?_
  rw [Real.rpow_one]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) (P.nonneg ..)

lemma kernel_bound (h : Generic w v) (hp : AdmissiblePrice P w σ)
    {M : Matrix X Y ℂ} {b : ℝ} (hop : Op (M.map σ) b) (y : Y → ℂ) :
    P.ρ L (M.map σ *ᵥ y) ≤ v.ρ (L.prod R) (vec M) * b * P.ρ R y := by
  let c := v.ρ (L.prod R) (vec M)
  have ht : Tendsto (fun a => a) (𝓝[>] c) (𝓝 c) := tendsto_id'.mpr nhdsWithin_le_nhds
  refine ge_of_tendsto ((ht.mul_const b).mul_const _) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  obtain ⟨n,pos,bound⟩ := h.pay _ _ ha
  have hn : 0 ≤ a := le_of_lt ((v.nonneg ..).trans_lt ha)
  apply le_of_pow_le_pow_left₀ pos.ne'
    (mul_nonneg (mul_nonneg hn hop.1) (P.nonneg ..))
  have e := pass_kernel L R hp bound (tpow y n)
  rw [map_pow_tensor, show σ ∘ vec M = vec (M.map σ) from rfl,
    flat_pow, P.pow, P.pow] at e
  rw [mul_pow,mul_pow]
  exact e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (flat_op hop n) (pow_nonneg hn n))
    (pow_nonneg (P.nonneg ..) n))

end

structure Global (v : Profile) : Prop extends Seed v where
  extend {P : Thermal 1} {σ : Arch} : AdmissiblePrice P v σ → ProfileBound P v σ ⊤
  invariant {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x)
    {σ : Arch} : Fix σ → v.ρ L (σ ∘ x) = v.ρ L x

theorem globals (src : TensorHeight.HeightObstruction) (pay : BridgeBound) : ∃ v, Global v := by
  obtain ⟨w,hw⟩ := seed src pay
  obtain ⟨v,h⟩ := generic hw.toTightConic
  have e {P} {σ} : AdmissiblePrice P v σ ↔ AdmissiblePrice P w σ := by
    constructor
    · intro hp
      exact ⟨fun L x hx => by rw [← h.agree L hx]; exact hp.upper L hx,
        fun L R M hM _ hop y => by
          rw [← h.agree _ (x := vec M) (fun _ => hM _ _)]
          exact hp.kernel L R hM hop y⟩
    · intro hp
      exact ⟨fun L x hx => by rw [h.agree L hx]; exact hp.upper L hx,
        fun L R M hM _ hop y => by
          rw [h.agree _ (x := vec M) (fun _ => hM _ _)]
          exact hp.kernel L R hM hop y⟩
  refine ⟨v, ⟨h.toTightConic, fun σ => by simpa only [e] using hw.prices σ, ?_⟩,
    fun hp => ⟨?_,?_⟩, h.invariant⟩
  · intro X _ _ L L' r m x hx ints
    have alg i := integral_mem (ints i)
    obtain ⟨σ,P,hP,p⟩ := hw.weak m hx ints
    exact ⟨σ,P,e.mpr hP, by simpa [due,ice,h.agree _ alg] using p⟩
  · intro X _ _ L x _
    rw [Real.rpow_one]
    exact eval_bound h (e.mp hp) L x
  · intro X Y _ _ _ _ L R M _ b hop y
    rw [Real.rpow_one]
    exact kernel_bound L R h (e.mp hp) hop y

end Coupling
end OAI.NumberTheory.Transcendence.Schanuel.Places

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Places.Existence
section

/-!
# Existence of a conic profile with a joint mean

An assumed violation of the mean inequality gives a strict upper bound on the price of each of a
family of integral tensors. The family spans a tensor power whose price exceeds this bound.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}
open scoped ComplexConjugate

variable {f : Arch → ℝ} {v : Profile} {t : Tags} {x : X → ℂ}
variable {L L' : Layout Plane X} {r b ε : ℝ}

variable {n : ℕ} {y : (Fin n → X) → ℂ}

def colors (t : Tags) (x : X → ℂ) (n : ℕ) : Set ((Fin n → X) → ℂ) :=
  {z | ∃ τ : Arch, t.Pair 1 τ ∧ z = tpow (τ ∘ x) n}

lemma symmetric_colors : ∀ z ∈ colors t x n, IsSymmetric z := by
  rintro _ ⟨τ,-,rfl⟩
  exact isSymmetric_tpow _ _

lemma among (hy : Packed t x f n b ε y) :
    y ∈ Submodule.span ℂ (colors t x n) := by
  obtain ⟨K,_,_,-,τ,c,hc,r⟩ := hy.rep 1
  change y = _ at r
  rw [r]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases h : c k = 0
  · simp [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨τ k,(hc k h).1,rfl⟩)

variable [Finite X] [Nonempty X]

def Major (v : Profile) (L : Layout Plane X) (x : X → ℂ) (f : Arch → ℝ) :=
  ∀ s : Sample v 1, s.P.log L (s.σ ∘ x) ≤ f s.σ

lemma lower (hv : Global v) (h : Major v L x f) (σ : Arch) :
    (Place.arch σ).lmax x ≤ f σ := by
  obtain ⟨P,hP⟩ := hv.prices σ
  let s : Sample v 1 := ⟨σ,P,hv.extend hP⟩
  simpa [s] using (s.lower L x).trans (h s)

lemma symmetrize (hv : Global v) (h : Major v L x f) (hf : Cyl f) :
    ∃ g, Major v L x g ∧ Cyl g ∧ (∀ σ, g (mirror σ) = g σ) ∧ ∀ σ, g σ ≤ f σ := by
  let g σ := min (f σ) (f (mirror σ))
  have le (σ) : g σ ≤ f σ := min_le_left ..
  have m : Major v L x g := by
    intro s
    refine le_min (h s) ?_
    have k := h ⟨mirror s.σ, s.P.conjugate, s.friendly.conjugate⟩
    simpa only [Thermal.log,Thermal.conjugate_ρ,
      show conj ∘ mirror s.σ ∘ x = s.σ ∘ x by ext; simp [mirror_apply]] using k
  refine ⟨g, m, ⟨(LogBoundedOn.lmax x).sandwich hf.light (lower hv m) le, ?_⟩,
    fun σ => by simp [g,mirror_twice,min_comm], le⟩
  obtain ⟨t,ht,p⟩ := hf.view
  exact ⟨t,ht,fun σ τ q => congrArg₂ min (p σ τ q)
    (p _ _ (fun z hz => congrArg conj (q z hz)))⟩

structure Match (v : Profile) (L : Layout Plane X) (x : X → ℂ) (f : Arch → ℝ)
    (t : Tags) : Prop where
  icy (τ) : t.Pair 1 τ → v.ρ L (τ ∘ x) = v.ρ L x
  cap {σ τ P} : t.Pair σ τ → AdmissiblePrice P v σ → P.log L (τ ∘ x) ≤ f τ

lemma match_exists (hv : Global v) (h : Major v L x f) (hf : Cyl f) :
    ∃ t, Match v L x f t := by
  obtain ⟨s,hs,p⟩ := hf.view
  have := hs.fintype
  obtain ⟨t,tag⟩ := tagged (Sum.elim x (Subtype.val : s → ℂ))
  refine ⟨t, ?_, ?_⟩
  · intro τ pair
    obtain ⟨g,hg,e⟩ := tag _ _ pair
    rw [← show g ∘ x = τ ∘ x from funext fun i => e (.inl i)]
    exact hv.invariant L x hg
  · intro σ τ P pair like
    obtain ⟨g,hg,e⟩ := tag _ _ pair
    rw [← show (g.trans σ) ∘ x = τ ∘ x from funext fun i => e (.inl i),
      ← p (g.trans σ) τ (fun z hz => e (.inr ⟨z,hz⟩))]
    exact h ⟨g.trans σ, P, hv.extend (like.congr (fun z hz => congrArg σ (hg z hz).symm))⟩

lemma cold_cost (hv : Global v) (hm : Match v L x f t) (hx : x ≠ 0)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ y, Packed t x f n b ε y → y ≠ 0 →
      ice v (L.pow n) y ≤ n * (ice v L x + δ) := by
  have hp := ice_pos_exp v L hx
  have lt : v.ρ L x < Real.exp (ice v L x + δ) :=
    (Real.log_lt_iff_lt_exp hp).mp (by unfold ice; exact lt_add_of_pos_right _ hd)
  filter_upwards [span_loss hv.tight.good L hp lt] with n loss y hy hne
  apply (Real.log_le_iff_le_exp (ice_pos_exp _ _ hne)).mpr
  rw [Real.exp_nat_mul]
  refine loss _ symmetric_colors ?_ _ (among hy)
  rintro _ ⟨τ,hτ,rfl⟩
  rw [v.pow, hm.icy τ hτ]

lemma hot_cost (hm : Match v L x f t) {S : Finset Plane} (hs : S.Nonempty)
    (supp : L.supp ⊆ S) (hy : Packed t x f n b ε y) (hne : y ≠ 0)
    {σ P} (like : AdmissiblePrice P v σ) :
    P.log (L.pow n) (σ ∘ y) ≤ n * ((Tensor.Flat.width S + 1) * ε + b) := by
  obtain ⟨K,_,_,hk,τ,c,hc,eq⟩ := hy.rep σ
  rw [eq, mul_add, mul_left_comm (n:ℝ) (Tensor.Flat.width S + 1)]
  have card := (Real.log_le_iff_le_exp (by positivity)).mpr hk
  refine (P.log_sum_le hs ((L.supp_pow n).trans supp)
    (eq ▸ conjugated_ne σ hne) ?_).trans
    (add_le_add (mul_le_mul_of_nonneg_left card
      (add_nonneg (PeriodRelations.TensorCost.width_nonneg _) zero_le_one)) le_rfl)
  intro k hk
  obtain ⟨nz,tz⟩ := smul_ne_zero_iff.mp hk
  rw [P.log_smul _ nz tz, one_mul, P.log_pow]
  have coeff := (Real.log_le_iff_le_exp (norm_pos_iff.mpr nz)).mpr (hc k nz).2
  linarith only [coeff, mul_le_mul_of_nonneg_left (hm.cap (hc k nz).1 like)
    (Nat.cast_nonneg (α := ℝ) n)]

variable [Arith.TransferLaws] {μ : Law}

lemma high (hv : Global v) (hx : x ≠ 0) (h : Major v L x f) (hf : Cyl f)
    (sym : ∀ σ, f (mirror σ) = f σ)
    (budget : μ.arch f + μ.fin (fun w => (Place.fin w).lmax x) < b)
    (he : 0 < ε) {δ : ℝ} (hd : 0 < δ) (L' : Layout Plane X) (t : Tags) :
    ∀ᶠ n in atTop, ∃ y, Packed t x f n b ε y ∧ y ≠ 0 ∧
      n * (ice v L' x - δ) ≤ ice v (L'.pow n) y := by
  let := Fintype.ofFinite X
  have low : Real.exp (ice v L' x - δ) < v.ρ L' x :=
    (Real.lt_log_iff_exp_lt (ice_pos_exp _ _ hx)).mp (sub_lt_self _ hd)
  obtain ⟨c,lo,hi⟩ := exists_between low
  filter_upwards [packed_span t x μ sym hf.light (lower hv h) he budget,
      span_loss hv.tight.good L' (Real.exp_pos _) lo, eventually_gt_atTop 0]
    with n span loss pos
  by_contra! small
  have le := loss _
    (fun y hy => span_le_symmetricSpace symmetric_colors (among hy))
    (fun y hy => by
      by_cases nz : y = 0
      · rw [nz,v.zero]; positivity
      rw [← Real.exp_nat_mul]
      exact (Real.log_le_iff_le_exp (ice_pos_exp _ _ nz)).mp (small y hy nz).le)
    _ span
  rw [v.pow] at le
  exact le.not_gt (pow_lt_pow_left₀ hi ((Real.exp_pos _).trans lo).le pos.ne')

lemma budget_conflict (hv : Global v) (hx : x ≠ 0) (h : Major v L x f) (hf : Cyl f)
    (sym : ∀ σ, f (mirror σ) = f σ)
    (budget : μ.arch f + μ.fin (fun w => (Place.fin w).lmax x) < b)
    (mv : Move 1 L L' r) :
    due v L L' x r ≤ b := by
  classical
  obtain ⟨t,hm⟩ := match_exists hv h hf
  let S := insert 0 L.finite_supp.toFinset
  have hs : S.Nonempty := Finset.insert_nonempty ..
  have supp : L.supp ⊆ S := fun z hz =>
    Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr hz)

  -- compare as error δ→0
  have lim : Tendsto (fun δ : ℝ => b + ((Tensor.Flat.width S + 1) * δ + 3 * δ)) (𝓝[>] 0) (𝓝 b) := by
    have cont : Continuous (fun δ : ℝ => b + ((Tensor.Flat.width S + 1) * δ + 3 * δ)) := by fun_prop
    simpa only [ContinuousWithinAt,mul_zero,add_zero] using
      cont.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds lim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hd
  obtain ⟨n, pos, cold, y, hy, nz, tall⟩ :=
    ((eventually_gt_atTop 0).and
      ((cold_cost (b := b) (ε := δ) hv hm hx hd).and
        (high hv hx h hf sym budget hd hd L' t))).exists
  obtain ⟨σ,P,like,pays⟩ := hv.weak (mv.pow n) nz hy.integral
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr pos)
  unfold due at *
  linarith only [tall, pays, cold y hy nz, hot_cost hm hs supp hy nz like]

lemma clear (hv : Global v) (μ : Law) : Clear μ v := by
  intro X _ _ L L' r move x hx f hf major
  obtain ⟨g,h,hg,sym,le⟩ := symmetrize hv major hf
  refine le_of_forall_gt_imp_ge_of_dense fun b bd =>
    budget_conflict hv hx h hg sym
      ((add_le_add (μ.arch_mono hg.light hf.light le) le_rfl).trans_lt bd) move

end Coupling

theorem HasConicProfile.of_estimates [Arith.TransferLaws]
    (src : TensorHeight.HeightObstruction) (pay : ThermalPrice.BridgeBound) : HasConicProfile := by
  obtain ⟨_,globalPrice⟩ := Coupling.globals src pay
  exact Coupling.heat globalPrice.toTightConic (Coupling.clear globalPrice)

end OAI.NumberTheory.Transcendence.Schanuel.Places

end
end
