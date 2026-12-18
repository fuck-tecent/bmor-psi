import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Conjectures.QuantumProblems.SicAllDimensions.P001
import Conjectures.QuantumProblems.SicAllDimensions.P003
import Conjectures.QuantumProblems.SicAllDimensions.P007

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open scoped MatrixGroups
namespace SIC
def sfDomain (M : (Matrix (Fin 2) (Fin 2) ℤ)) : Set ℂ :=
  {τ : ℂ | τ.im ≠ 0 ∨ 0 < M.det * (fltDenominator M τ).re}
theorem mem_sfDomain_ofReal_iff (M : SL(2, ℤ)) (τ : ℝ) :
    ((τ : ℝ) : ℂ) ∈ sfDomain (M : (Matrix (Fin 2) (Fin 2) ℤ)) ↔
      0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  simp [sfDomain, ← ofReal_fltDenominator, M.2]
end SIC
end
end

section
noncomputable section
open Complex Filter Topology Set
open scoped MatrixGroups
namespace SIC
lemma ofReal_add_ofReal_mul_eq_iff (tau : ℂ) (htau : tau.im ≠ 0) (x y x' y' : ℝ) :
    (x : ℂ) + (y : ℂ) * tau = (x' : ℂ) + (y' : ℂ) * tau ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    have him := congr_arg Complex.im h
    have hy : y = y' := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        zero_mul, zero_add] at him
      exact mul_right_cancel₀ htau (by simpa only [add_zero] using him)
    subst y'
    have hre := congr_arg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_left_inj] at hre
    exact ⟨hre, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl
lemma intCast_add_intCast_mul_eq_iff (tau : ℂ) (htau : tau.im ≠ 0) (m n m' n' : ℤ) :
    (m : ℂ) + (n : ℂ) * tau = (m' : ℂ) + (n' : ℂ) * tau ↔ m = m' ∧ n = n' := by
  simpa only [Complex.ofReal_intCast, Int.cast_inj] using
    ofReal_add_ofReal_mul_eq_iff tau htau (m : ℝ) n m' n'
def IsPeriodLatticePoint (tau z : ℂ) : Prop :=
  ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * tau
theorem isPeriodLatticePoint_ofReal_iff (τ : ℂ) (hτ : τ.im ≠ 0) (y : ℝ) :
    IsPeriodLatticePoint τ (y : ℂ) ↔ ∃ n : ℤ, y = n := by
  constructor
  · rintro ⟨m, n, hmn⟩
    have hcoeff : y = (m : ℝ) ∧ (0 : ℝ) = n :=
      (ofReal_add_ofReal_mul_eq_iff τ hτ y 0 m n).mp (by simpa using hmn)
    exact ⟨m, hcoeff.1⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, 0, by simp⟩
theorem not_isPeriodLatticePoint_ofReal (τ : ℂ) (hτ : τ.im ≠ 0)
    (y : ℝ) (hy : ∀ n : ℤ, y ≠ n) :
    ¬ IsPeriodLatticePoint τ (y : ℂ) := by
  intro hyLattice
  obtain ⟨n, hn⟩ := (isPeriodLatticePoint_ofReal_iff τ hτ y).mp hyLattice
  exact hy n hn
def SigmaSLatticeFree (τ z : ℝ) : Prop := ∀ a b : ℤ, z ≠ a * τ + b
lemma SigmaSLatticeFree.ne_intCast {τ z : ℝ} (h : SigmaSLatticeFree τ z) (m : ℤ) : z ≠ m := by
  simpa using h 0 m
lemma SigmaSLatticeFree.neg {τ z : ℝ} (h : SigmaSLatticeFree τ z) :
    SigmaSLatticeFree τ (-z) := by
  intro a b hz
  refine h (-a) (-b) ?_
  push_cast
  linarith
lemma SigmaSLatticeFree.add {τ z : ℝ} (h : SigmaSLatticeFree τ z) (c e : ℤ) :
    SigmaSLatticeFree τ (z + c * τ + e) := by
  intro a b hab
  refine h (a - c) (b - e) ?_
  push_cast
  linarith
lemma SigmaSLatticeFree.add_intCast_of_add_one_iff {τ : ℝ} {P : ℝ → Prop}
    (hP : ∀ w : ℝ, SigmaSLatticeFree τ w → (P w ↔ P (w + 1)))
    {w : ℝ} (hw : SigmaSLatticeFree τ w) (h : P w) (n : ℤ) : P (w + n) := by
  induction n using Int.induction_on with
  | zero => simpa using h
  | succ k ih =>
      have hk : SigmaSLatticeFree τ (w + (k : ℝ)) := by
        simpa using hw.add 0 k
      have hstep := (hP _ hk).mp ih
      convert hstep using 1; push_cast; ring
  | pred k ih =>
      have hk : SigmaSLatticeFree τ (w + ((-k - 1 : ℤ) : ℝ)) := by
        simpa using hw.add 0 (-k - 1)
      apply (hP _ hk).mpr
      convert ih using 1; push_cast; ring
lemma sigmaSLatticeFree_iff_not_isPeriodLatticePoint (τ z : ℝ) :
    SigmaSLatticeFree τ z ↔ ¬ IsPeriodLatticePoint (τ : ℂ) (z : ℂ) := by
  constructor
  · intro h ⟨m, n, hmn⟩
    apply h n m
    have hre : z = (m : ℝ) + (n : ℝ) * τ := by
      simpa using congrArg Complex.re hmn
    simpa only [add_comm, mul_comm] using hre
  · intro h a b hab
    apply h
    refine ⟨b, a, ?_⟩
    have hcast := congrArg (fun x : ℝ => (x : ℂ)) hab
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, add_comm] using hcast
lemma not_isPeriodLatticePoint_of_im_ne_zero (z : ℂ) (τ : ℝ)
    (hz : z.im ≠ 0) : ¬ IsPeriodLatticePoint τ z := by
  rintro ⟨m, n, hmn⟩
  apply hz
  rw [hmn]
  simp
lemma not_isPeriodLatticePoint_vertical (τ x t : ℝ)
    (hx : ¬ IsPeriodLatticePoint τ (x : ℂ)) :
    ¬ IsPeriodLatticePoint τ ((x : ℂ) + t * Complex.I) := by
  rintro ⟨m, n, hmn⟩
  apply hx
  refine ⟨m, n, ?_⟩
  apply Complex.ext
  · simpa using congrArg Complex.re hmn
  · simp
structure IsRegularPeriodLatticeCrossing (τ y x : ℝ) : Prop where
  base : ¬ IsPeriodLatticePoint τ (x : ℂ)
  shifted : ¬ IsPeriodLatticePoint τ ((x : ℂ) + y)
lemma not_isPeriodLatticePoint_iff (tau z : ℂ) :
    ¬ IsPeriodLatticePoint tau z ↔ ∀ m n : ℤ, z ≠ (m : ℂ) + (n : ℂ) * tau := by
  simp [IsPeriodLatticePoint]
lemma isPeriodLatticePoint_add_int_mul_add_int_iff (τ z : ℂ) (m n : ℤ) :
    IsPeriodLatticePoint τ (z + (m : ℂ) * τ + n) ↔ IsPeriodLatticePoint τ z := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a - n, b - m, ?_⟩
    rw [Int.cast_sub, Int.cast_sub]
    linear_combination h
  · rintro ⟨a, b, h⟩
    refine ⟨a + n, b + m, ?_⟩
    rw [Int.cast_add, Int.cast_add]
    linear_combination h
lemma isPeriodLatticePoint_add_int_mul_sub_int_iff (τ z : ℂ) (m n : ℤ) :
    IsPeriodLatticePoint τ (z + m * τ - n) ↔ IsPeriodLatticePoint τ z := by
  simpa only [Int.cast_neg, sub_eq_add_neg] using
    isPeriodLatticePoint_add_int_mul_add_int_iff τ z m (-n)
theorem IsRegularPeriodLatticeCrossing.add_int_mul_add_int
    (τ y x : ℝ) (K L : ℤ) (h : IsRegularPeriodLatticeCrossing τ y x) :
    IsRegularPeriodLatticeCrossing τ y (x + (K : ℝ) * τ + L) := by
  constructor
  · have ht := (isPeriodLatticePoint_add_int_mul_add_int_iff
      (τ : ℂ) (x : ℂ) K L).not.mpr h.base
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast] using ht
  · have ht := (isPeriodLatticePoint_add_int_mul_add_int_iff
      (τ : ℂ) ((x : ℂ) + y) K L).not.mpr h.shifted
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, add_assoc, add_comm, add_left_comm] using ht
lemma isPeriodLatticePoint_add_one_iff (tau z : ℂ) :
    IsPeriodLatticePoint tau (z + 1) ↔ IsPeriodLatticePoint tau z := by
  simpa using isPeriodLatticePoint_add_int_mul_add_int_iff tau z 0 1
lemma isPeriodLatticePoint_add_tau_iff (tau z : ℂ) :
    IsPeriodLatticePoint tau (z + tau) ↔ IsPeriodLatticePoint tau z := by
  simpa using isPeriodLatticePoint_add_int_mul_add_int_iff tau z 1 0
lemma isPeriodLatticePoint_zero (tau : ℂ) : IsPeriodLatticePoint tau 0 :=
  ⟨0, 0, by simp⟩
theorem countable_setOf_isPeriodLatticePoint (tau : ℂ) :
    {z | IsPeriodLatticePoint tau z}.Countable := by
  apply (Set.countable_range (fun mn : ℤ × ℤ => (mn.1 : ℂ) + mn.2 * tau)).mono
  rintro z ⟨m, n, rfl⟩
  exact ⟨(m, n), rfl⟩
theorem isPeriodLatticePoint_div_fltDenominator_iff (M : SL(2, ℤ)) {τ : ℂ}
    (hτ : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) (z : ℂ) :
    IsPeriodLatticePoint (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (z / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ↔ IsPeriodLatticePoint τ z := by
  constructor
  · rintro ⟨m, n, hmn⟩
    refine ⟨m * M 1 1 + n * M 0 1, m * M 1 0 + n * M 0 0, ?_⟩
    have h := fltDenominator_mul_intCast_add_intCast_mul M τ hτ m n
    rw [← hmn, mul_div_cancel₀ z hτ] at h
    exact h
  · rintro ⟨m, n, hmn⟩
    refine ⟨m * M 0 0 - n * M 0 1, n * M 1 1 - m * M 1 0, ?_⟩
    rw [hmn]
    exact intCast_add_intCast_mul_div_fltDenominator M τ hτ m n
theorem not_isPeriodLatticePoint_div_fltDenominator_add (M : SL(2, ℤ)) {z τ : ℂ}
    (hden : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hz : ¬ IsPeriodLatticePoint τ z) (k n : ℤ) :
    ¬ IsPeriodLatticePoint (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (z / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ + k * flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n) := by
  exact (isPeriodLatticePoint_add_int_mul_sub_int_iff _ _ k n).not.mpr
    ((isPeriodLatticePoint_div_fltDenominator_iff M hden z).not.mpr hz)
def periodPair (tau : ℂ) (htau : tau.im ≠ 0) : PeriodPair where
  ω₁ := 1
  ω₂ := tau
  indep := by
    rw [LinearIndependent.pair_iff]
    intro x y h
    apply (ofReal_add_ofReal_mul_eq_iff tau htau x y 0 0).mp
    simpa [Complex.real_smul] using h
lemma isPeriodLatticePoint_iff_mem_lattice (tau : ℂ) (htau : tau.im ≠ 0) (z : ℂ) :
    IsPeriodLatticePoint tau z ↔ z ∈ (periodPair tau htau).lattice := by
  simp [IsPeriodLatticePoint, PeriodPair.mem_lattice, periodPair, eq_comm]
theorem finite_periodLattice_inter_compact (tau : ℂ) (htau : tau.im ≠ 0)
    {K : Set ℂ} (hK : IsCompact K) :
    (K ∩ {z | IsPeriodLatticePoint tau z}).Finite := by
  let P := periodPair tau htau
  have hdisc : DiscreteTopology (P.lattice : Set ℂ) := by
    change DiscreteTopology P.lattice
    infer_instance
  have hdiscrete : IsDiscrete (P.lattice : Set ℂ) := ⟨hdisc⟩
  have hset : {z | IsPeriodLatticePoint tau z} = (P.lattice : Set ℂ) := by
    ext z
    exact isPeriodLatticePoint_iff_mem_lattice tau htau z
  rw [hset]
  exact (hK.inter_right P.isClosed_lattice).finite (hdiscrete.mono inter_subset_right)
lemma eventually_not_isPeriodLatticePoint (tau : ℂ) (htau : tau.im ≠ 0) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, ¬ IsPeriodLatticePoint tau w := by
  have h := (periodPair tau htau).compl_lattice_sdiff_singleton_mem_nhds z
  filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with w hw hwz
  rw [isPeriodLatticePoint_iff_mem_lattice tau htau]
  exact fun hmem => hw ⟨hmem, hwz⟩
theorem half_height_le_norm_sub_periodLatticePoint (τ : ℂ) (hτ : 0 < τ.im) (r : ℤ)
    (u : ℂ) (hu : IsPeriodLatticePoint τ u) (s : ℝ) :
    τ.im / 2 ≤ ‖((s : ℂ) + (((r : ℝ) + 1 / 2) * τ.im) * I) - u‖ := by
  obtain ⟨k, j, rfl⟩ := hu
  have hhalf : (1 / 2 : ℝ) ≤ |(r : ℝ) + 1 / 2 - (j : ℝ)| := by
    rcases le_or_gt j r with hj | hj
    · have hj' : (j : ℝ) ≤ r := by exact_mod_cast hj
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hj' : r + 1 ≤ j := by omega
      have hj'' : (r : ℝ) + 1 ≤ j := by exact_mod_cast hj'
      rw [abs_of_nonpos (by linarith)]
      linarith
  have him : (((s : ℂ) + (((r : ℝ) + 1 / 2) * τ.im) * I) -
      ((k : ℂ) + (j : ℂ) * τ)).im = ((r : ℝ) + 1 / 2 - j) * τ.im := by
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im]
    ring
  calc
    τ.im / 2 ≤ |((r : ℝ) + 1 / 2 - j) * τ.im| := by
      rw [abs_mul, abs_of_pos hτ]
      nlinarith [mul_le_mul_of_nonneg_right hhalf hτ.le]
    _ = |(((s : ℂ) + (((r : ℝ) + 1 / 2) * τ.im) * I) -
        ((k : ℂ) + (j : ℂ) * τ)).im| := by rw [him]
    _ ≤ _ := Complex.abs_im_le_norm _
lemma exists_real_not_periodLattice_re (tau : ℂ) :
    ∃ x : ℝ, ∀ z : ℂ, IsPeriodLatticePoint tau z → z.re ≠ x := by
  let S : Set ℝ := Set.range (fun mn : ℤ × ℤ =>
    ((mn.1 : ℂ) + (mn.2 : ℂ) * tau).re)
  have hS : S.Countable := Set.countable_range _
  have hne : S ≠ Set.univ := by
    intro heq
    exact Set.not_countable_univ (heq ▸ hS)
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem S).mp hne
  refine ⟨x, fun z hz heq => hx ?_⟩
  obtain ⟨m, n, rfl⟩ := hz
  exact ⟨(m, n), heq⟩
lemma exists_pos_dist_vertical_periodLattice (tau : ℂ) (htau : tau.im ≠ 0)
    (a b x : ℝ) (hx : ∀ z : ℂ, IsPeriodLatticePoint tau z → z.re ≠ x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.uIcc a b, ∀ z : ℂ,
      IsPeriodLatticePoint tau z → δ ≤ ‖((x : ℂ) + t * I) - z‖ := by
  let K : Set ℂ := (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) '' Set.uIcc a b
  have hK : IsCompact K := isCompact_uIcc.image (by fun_prop)
  have hdisjoint : Disjoint K (periodPair tau htau).lattice :=
    Set.disjoint_left.mpr (by
      rintro z ⟨t, ht, rfl⟩ hz
      have hz' := (isPeriodLatticePoint_iff_mem_lattice tau htau _).mpr hz
      exact hx _ hz' (by simp))
  obtain ⟨r, hr, hdist⟩ :=
    Metric.exists_pos_forall_lt_edist hK (periodPair tau htau).isClosed_lattice hdisjoint
  refine ⟨r, NNReal.coe_pos.mpr hr, ?_⟩
  intro t ht z hz
  have h := hdist ((x : ℂ) + t * I) ⟨t, ht, rfl⟩ z
    ((isPeriodLatticePoint_iff_mem_lattice tau htau z).mp hz)
  have hnn : r < nndist ((x : ℂ) + t * I) z := by
    exact ENNReal.coe_lt_coe.mp (by simpa only [edist_nndist] using h)
  have hdist' : (r : ℝ) < dist ((x : ℂ) + t * I) z := by exact_mod_cast hnn
  simpa only [dist_eq_norm] using hdist'.le
theorem exists_periodLattice_right_sides (tau : ℂ) (htau : tau.im ≠ 0)
    (a b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ X : ℕ → ℝ, Filter.Tendsto X Filter.atTop Filter.atTop ∧
      (∀ n, ∀ t ∈ Set.uIcc a b, ∀ z : ℂ, IsPeriodLatticePoint tau z →
        δ ≤ ‖((X n : ℂ) + t * I) - z‖) ∧
      (∀ n, ∀ z : ℂ, IsPeriodLatticePoint tau z → z.re ≠ X n) := by
  obtain ⟨x, hx⟩ := exists_real_not_periodLattice_re tau
  obtain ⟨δ, hδ, hdist⟩ := exists_pos_dist_vertical_periodLattice tau htau a b x hx
  have hshift : ∀ n : ℕ, ∀ z : ℂ,
      IsPeriodLatticePoint tau z → IsPeriodLatticePoint tau (z - (n : ℂ)) := by
    intro n z hz
    apply (isPeriodLatticePoint_add_int_mul_add_int_iff tau
      (z - (n : ℂ)) 0 (n : ℤ)).mp
    simpa using hz
  refine ⟨δ, hδ, fun n => x + n, ?_, ?_, ?_⟩
  · simpa [add_comm] using
      ((tendsto_natCast_atTop_atTop : Filter.Tendsto (fun n : ℕ => (n : ℝ))
        Filter.atTop Filter.atTop).atTop_add
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => x) Filter.atTop (𝓝 x)))
  · intro n t ht z hz
    calc
      δ ≤ ‖((x : ℂ) + t * I) - (z - n)‖ := hdist t ht _ (hshift n z hz)
      _ = ‖(((x + n : ℝ) : ℂ) + t * I) - z‖ := by
        congr 1
        push_cast
        ring
  · intro n z hz heq
    exact hx _ (hshift n z hz)
      (by simp only [Complex.sub_re, Complex.natCast_re]; linarith)
lemma isBounded_range_of_periodic_one_of_periodic (tau : ℂ) (htau : tau.im ≠ 0)
    {f : ℂ → ℂ} (hf : Continuous f) (h₁ : Function.Periodic f 1)
    (hτ : Function.Periodic f tau) :
    Bornology.IsBounded (range f) := by
  apply (IsZLattice.isCompact_range_of_periodic (periodPair tau htau).lattice f hf ?_).isBounded
  intro z w hw
  obtain ⟨m, n, rfl⟩ := (isPeriodLatticePoint_iff_mem_lattice tau htau w).mpr hw
  rw [← add_assoc, hτ.int_mul n]
  simpa using h₁.int_mul m z
theorem apply_eq_apply_of_differentiable_of_periodic (tau : ℂ)
    (htau : tau.im ≠ 0) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h₁ : Function.Periodic f 1) (hτ : Function.Periodic f tau) (z w : ℂ) :
    f z = f w := by
  exact hf.apply_eq_apply_of_bounded
    (isBounded_range_of_periodic_one_of_periodic tau htau hf.continuous h₁ hτ) z w
lemma periodic_of_forall_not_isPeriodLatticePoint (tau : ℂ) (htau : tau.im ≠ 0)
    {f : ℂ → ℂ} (hf : Continuous f) (p : ℂ)
    (hoff : ∀ z, ¬ IsPeriodLatticePoint tau z → f (z + p) = f z) :
    Function.Periodic f p := by
  intro z
  by_cases hz : IsPeriodLatticePoint tau z
  · have hleft : Tendsto (fun w => f (w + p)) (𝓝[≠] z) (𝓝 (f (z + p))) :=
      (hf.continuousAt.comp (continuousAt_id.add_const p)).mono_left inf_le_left
    have hright : Tendsto f (𝓝[≠] z) (𝓝 (f z)) := hf.continuousAt.mono_left inf_le_left
    have heq : (fun w => f (w + p)) =ᶠ[𝓝[≠] z] f :=
      (eventually_not_isPeriodLatticePoint tau htau z).mono fun w hw => hoff w hw
    exact tendsto_nhds_unique (hleft.congr' heq) hright
  · exact hoff z hz
lemma periodic_of_differentiable_of_eqOn {g : ℂ → ℂ} (hg : Differentiable ℂ g) (p : ℂ)
    {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) (h : ∀ z ∈ U, g (z + p) = g z) :
    Function.Periodic g p := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hshift : Differentiable ℂ (fun z : ℂ => g (z + p)) := hg.comp (by fun_prop)
  have hevent : (fun z : ℂ => g (z + p)) =ᶠ[𝓝 z₀] g := eventuallyEq_of_mem (hU.mem_nhds hz₀) h
  have heqOn : EqOn (fun z : ℂ => g (z + p)) g univ :=
    (hshift.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      (hg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ z₀) hevent
  exact fun z => heqOn (mem_univ z)
private lemma apply_sub_natCast_eq_of_periodic_on_strip {L : ℝ} {f : ℂ → ℂ}
    (hper : ∀ z : ℂ, 0 < z.re → z.re < L - 1 → f (z + 1) = f z) (m : ℕ) :
    ∀ z : ℂ, 0 < z.re → z.re < L → (m : ℝ) < z.re → f (z - (m : ℂ)) = f z := by
  induction m with
  | zero =>
      intro z _ _ _
      simp
  | succ m ih =>
      intro z hz0 hzL hm
      have hstep0 : 0 < (z - ((m + 1 : ℕ) : ℂ)).re := by
        simpa using hm
      have hstepL : (z - ((m + 1 : ℕ) : ℂ)).re < L - 1 := by
        simp only [Complex.sub_re, Complex.natCast_re]
        have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
        linarith
      calc
        f (z - ((m + 1 : ℕ) : ℂ)) =
            f ((z - ((m + 1 : ℕ) : ℂ)) + 1) :=
          (hper (z - ((m + 1 : ℕ) : ℂ)) hstep0 hstepL).symm
        _ = f (z - (m : ℂ)) := by
          congr 1
          push_cast
          ring
        _ = f z := by
          have hmCast : (m : ℝ) < (m + 1 : ℕ) := by
            exact_mod_cast Nat.lt_succ_self m
          exact ih z hz0 hzL (hmCast.trans hm)
private lemma periodic_extension_eventuallyEq {L : ℝ} (hL : 1 < L) {f : ℂ → ℂ}
    (hper : ∀ z : ℂ, 0 < z.re → z.re < L - 1 → f (z + 1) = f z) (z₀ : ℂ) :
    (fun z : ℂ => f (z - ((⌈z.re⌉ - 1 : ℤ) : ℂ))) =ᶠ[𝓝 z₀]
      fun z => f (z - ((⌈z₀.re⌉ - 1 : ℤ) : ℂ)) := by
  set k : ℤ := ⌈z₀.re⌉ with hk
  have hkLower : (k : ℝ) - 1 < z₀.re := by
    rw [hk]
    linarith [Int.ceil_lt_add_one z₀.re]
  have hkUpper : z₀.re ≤ (k : ℝ) := Int.le_ceil z₀.re
  have hmin : 0 < min 1 (L - 1) := lt_min one_pos (sub_pos.mpr hL)
  have hnhds : {z : ℂ | (k : ℝ) - 1 < z.re ∧
      z.re < (k : ℝ) + min 1 (L - 1)} ∈ 𝓝 z₀ := by
    change ({z : ℂ | (k : ℝ) - 1 < z.re} ∩
      {z : ℂ | z.re < (k : ℝ) + min 1 (L - 1)}) ∈ 𝓝 z₀
    apply ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).mem_nhds
    exact ⟨hkLower, hkUpper.trans_lt (lt_add_of_pos_right _ hmin)⟩
  filter_upwards [hnhds] with z hz
  rcases le_or_gt z.re (k : ℝ) with hzk | hzk
  · have hceil : ⌈z.re⌉ = k := Int.ceil_eq_iff.mpr ⟨hz.1, hzk⟩
    simp only [hceil]
  · have hzUpper : z.re ≤ ((k + 1 : ℤ) : ℝ) := by
      calc
        z.re ≤ (k : ℝ) + min 1 (L - 1) := hz.2.le
        _ ≤ (k : ℝ) + 1 := add_le_add_right (min_le_left 1 (L - 1)) _
        _ = ((k + 1 : ℤ) : ℝ) := by norm_num
    have hceil : ⌈z.re⌉ = k + 1 := by
      apply Int.ceil_eq_iff.mpr
      refine ⟨?_, hzUpper⟩
      push_cast
      linarith
    have hz0 : 0 < (z - (k : ℂ)).re := by
      simpa using hzk
    have hzL : (z - (k : ℂ)).re < L - 1 := by
      simp only [Complex.sub_re, Complex.intCast_re]
      linarith [min_le_right 1 (L - 1)]
    simp only [hceil]
    calc
      f (z - (((k + 1 : ℤ) - 1 : ℤ) : ℂ)) = f (z - (k : ℂ)) := by
        congr 1
        push_cast
        ring
      _ = f ((z - (k : ℂ)) + 1) := (hper (z - (k : ℂ)) hz0 hzL).symm
      _ = f (z - ((k - 1 : ℤ) : ℂ)) := by
        congr 1
        push_cast
        ring
theorem exists_differentiable_periodic_one_extension {L : ℝ} (hL : 1 < L) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | 0 < z.re ∧ z.re < L})
    (hper : ∀ z : ℂ, 0 < z.re → z.re < L - 1 → f (z + 1) = f z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ Function.Periodic g 1 ∧
      ∀ z : ℂ, 0 < z.re → z.re < L → g z = f z := by
  refine ⟨fun z => f (z - ((⌈z.re⌉ - 1 : ℤ) : ℂ)), ?_, ?_, ?_⟩
  · intro z₀
    have hpoint0 : 0 < (z₀ - ((⌈z₀.re⌉ - 1 : ℤ) : ℂ)).re := by
      simp only [Complex.sub_re, Complex.intCast_re, Int.cast_sub, Int.cast_one, Complex.one_re]
      linarith [Int.ceil_lt_add_one z₀.re]
    have hpointL : (z₀ - ((⌈z₀.re⌉ - 1 : ℤ) : ℂ)).re < L := by
      simp only [Complex.sub_re, Complex.intCast_re, Int.cast_sub, Int.cast_one, Complex.one_re]
      linarith [Int.le_ceil z₀.re]
    have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < L} := by
      change IsOpen ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < L})
      exact (isOpen_lt continuous_const continuous_re).inter
        (isOpen_lt continuous_re continuous_const)
    have hfdiff : DifferentiableAt ℂ f (z₀ - ((⌈z₀.re⌉ - 1 : ℤ) : ℂ)) :=
      hf.differentiableAt (hopen.mem_nhds ⟨hpoint0, hpointL⟩)
    exact (hfdiff.comp z₀ (differentiableAt_id.sub_const _)).congr_of_eventuallyEq
      (periodic_extension_eventuallyEq hL hper z₀)
  · intro z
    simp only [Complex.add_re, Complex.one_re, Int.ceil_add_one]
    congr 1
    push_cast
    ring
  · intro z hz0 hzL
    have hnNonneg : 0 ≤ ⌈z.re⌉ - 1 := by
      rw [sub_nonneg, Int.one_le_ceil_iff]
      exact hz0
    have hnCast : (((⌈z.re⌉ - 1).toNat : ℕ) : ℂ) = ((⌈z.re⌉ - 1 : ℤ) : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg hnNonneg
    have hnLt : (((⌈z.re⌉ - 1).toNat : ℕ) : ℝ) < z.re := by
      rw [show (((⌈z.re⌉ - 1).toNat : ℕ) : ℝ) = ((⌈z.re⌉ - 1 : ℤ) : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg hnNonneg]
      push_cast
      linarith [Int.ceil_lt_add_one z.re]
    have h := apply_sub_natCast_eq_of_periodic_on_strip hper (⌈z.re⌉ - 1).toNat z hz0 hzL hnLt
    rwa [hnCast] at h
theorem sigmaSLatticeFree_fracSymplecticFormRat_div {τ : ℝ} (hτ : Irrational τ)
    {r : Fin 2 → ℚ} (hr : ¬ IsIntegralIndex r) (M : (Matrix (Fin 2) (Fin 2) ℤ))
    (hden : fltDenominator M τ ≠ 0) :
    SigmaSLatticeFree (flt M τ)
      (fracSymplecticFormRat r τ / fltDenominator M τ) := by
  intro a b hab
  have hd : fltDenominator M τ = (M 1 0 : ℝ) * τ + (M 1 1 : ℝ) := rfl
  have hden' : ((M 1 0 : ℝ) * τ + (M 1 1 : ℝ)) ≠ 0 := by rw [← hd]; exact hden
  rw [div_eq_iff hden, flt, hd] at hab
  have hnum : (r 1 : ℝ) * τ - (r 0 : ℝ) =
      (a : ℝ) * ((M 0 0 : ℝ) * τ + (M 0 1 : ℝ)) +
        (b : ℝ) * ((M 1 0 : ℝ) * τ + (M 1 1 : ℝ)) := by
    rw [show ((r 1 : ℝ) * τ - (r 0 : ℝ)) = fracSymplecticFormRat r τ from rfl, hab, add_mul, mul_assoc, div_mul_cancel₀ _ hden']
  obtain ⟨h1, h0⟩ := ratCast_eq_zero_of_irrational_mul
    (a := r 1 - ((a * M 0 0 + b * M 1 0 : ℤ) : ℚ))
    (b := r 0 + ((a * M 0 1 + b * M 1 1 : ℤ) : ℚ)) hτ (by push_cast; linear_combination hnum)
  exact hr (isIntegralIndex_of_coords ⟨-(a * M 0 1 + b * M 1 1), by push_cast at h0 ⊢; linarith⟩
    ⟨a * M 0 0 + b * M 1 0, by push_cast at h1 ⊢; linarith⟩)
theorem sigmaSLatticeFree_fracSymplecticFormRat {τ : ℝ} (hτ : Irrational τ) {r : Fin 2 → ℚ}
    (hr : ¬ IsIntegralIndex r) : SigmaSLatticeFree τ (fracSymplecticFormRat r τ) := by
  have h := sigmaSLatticeFree_fracSymplecticFormRat_div hτ hr 1
    (by rw [fltDenominator_one]; exact one_ne_zero)
  rwa [flt_one, fltDenominator_one, div_one] at h
theorem isPeriodLatticePoint_fracSymplecticFormRat_iff {τ : ℝ} (hτ : Irrational τ)
    (r : Fin 2 → ℚ) :
    IsPeriodLatticePoint (τ : ℂ) (fracSymplecticFormRat r (τ : ℂ)) ↔ IsIntegralIndex r := by
  constructor
  · intro hlat
    by_contra hr
    have hfree := sigmaSLatticeFree_fracSymplecticFormRat hτ hr
    have hoff := (sigmaSLatticeFree_iff_not_isPeriodLatticePoint τ
      (fracSymplecticFormRat r τ)).mp hfree
    rw [ofReal_fracSymplecticFormRat] at hoff
    exact hoff hlat
  · intro hr
    obtain ⟨a, ha⟩ := hr 0
    obtain ⟨b, hb⟩ := hr 1
    refine ⟨-a, b, ?_⟩
    rw [fracSymplecticFormRat, ha, hb]
    push_cast
    ring
end SIC
end
end

section
noncomputable section
open Complex Real
namespace SIC
lemma one_sub_exp_two_pi_I_eq (x : ℂ) :
    1 - Complex.exp (2 * π * I * x) =
      -2 * I * Complex.exp (π * I * x) * Complex.sin (π * x) := by
  rw [Complex.sin]
  rw [show (π * x) * I = π * I * x by ring,
    show -(π * x) * I = -(π * I * x) by ring]
  rw [show 2 * π * I * x = (π * I * x) + (π * I * x) by ring,
    Complex.exp_add, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]
  simp [I_sq]
lemma one_sub_exp_two_pi_I_eq_two_exp_shift (x : ℂ) :
    1 - Complex.exp (2 * π * I * x) =
      2 * Complex.exp (π * I * x - π / 2 * I) * Complex.sin (π * x) := by
  rw [one_sub_exp_two_pi_I_eq]
  rw [show π * I * x - π / 2 * I = π * I * x + (-π / 2 * I) by ring,
    Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I]
  ring
noncomputable def qPochhammerFin (n : ℤ) (z τ : ℂ) : ℂ :=
  if n = 0 then 1
  else if 0 < n then
    ∏ j ∈ Finset.range n.toNat, (1 - Complex.exp (2 * π * I * (z + j * τ)))
  else
    (∏ j ∈ Finset.range (-n).toNat,
      (1 - Complex.exp (2 * π * I * (z + (n + (j : ℤ) : ℂ) * τ))))⁻¹
lemma analyticAt_qPochhammerFin_of_ne_zero (n : ℤ) (z τ : ℂ)
    (h : qPochhammerFin n z τ ≠ 0) :
    AnalyticAt ℂ (fun w => qPochhammerFin n w τ) z := by
  unfold qPochhammerFin at h ⊢
  split_ifs at h ⊢ with hn hnpos
  · exact analyticAt_const
  · exact (by fun_prop : Differentiable ℂ (fun w =>
      ∏ j ∈ Finset.range n.toNat,
        (1 - Complex.exp (2 * π * I * (w + j * τ))))).analyticAt z
  · apply AnalyticAt.inv _ (by simpa only [ne_eq, inv_eq_zero] using h)
    exact (by fun_prop : Differentiable ℂ (fun w =>
      ∏ j ∈ Finset.range (-n).toNat,
        (1 - Complex.exp (2 * π * I * (w + (n + (j : ℤ) : ℂ) * τ))))).analyticAt z
lemma one_sub_exp_two_pi_I_ne_zero_of_forall_ne_int (x : ℝ)
    (hx : ∀ m : ℤ, x ≠ m) :
    1 - Complex.exp (2 * π * I * x) ≠ 0 := by
  rw [sub_ne_zero]
  intro heq
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp heq.symm
  apply hx m
  have hcast : (x : ℂ) = (m : ℂ) := by
    apply mul_right_cancel₀ Complex.two_pi_I_ne_zero
    calc
      (x : ℂ) * (2 * π * I) = 2 * π * I * x := by ring
      _ = (m : ℂ) * (2 * π * I) := hm
  exact_mod_cast hcast
lemma one_sub_exp_two_pi_I_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    1 - Complex.exp (2 * π * I * z) ≠ 0 := by
  rw [sub_ne_zero]
  intro heq
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp heq.symm
  have hzint : z = (m : ℂ) := by
    apply mul_right_cancel₀ Complex.two_pi_I_ne_zero
    calc
      z * (2 * π * I) = 2 * π * I * z := by ring
      _ = (m : ℂ) * (2 * π * I) := hm
  exact hz (by simp [hzint])
lemma qPochhammerFin_ne_zero_of_forall_ne_int (n : ℤ) (z τ : ℝ)
    (h : ∀ k : ℤ, ((0 ≤ k ∧ k < n) ∨ (n ≤ k ∧ k < 0)) →
      ∀ m : ℤ, z + k * τ ≠ m) :
    qPochhammerFin n z τ ≠ 0 := by
  unfold qPochhammerFin
  split_ifs with hn0 hnpos
  · exact one_ne_zero
  · refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hj' : (j : ℤ) < n := by
      rw [← Int.toNat_of_nonneg hnpos.le]
      exact_mod_cast Finset.mem_range.mp hj
    have hne : ∀ m : ℤ, z + (j : ℝ) * τ ≠ m := by
      intro m hm
      exact h j (Or.inl ⟨by omega, hj'⟩) m (by exact_mod_cast hm)
    simpa only [ofReal_add, ofReal_mul, ofReal_natCast] using
      one_sub_exp_two_pi_I_ne_zero_of_forall_ne_int (z + (j : ℝ) * τ) hne
  · apply inv_ne_zero
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hj' : (j : ℤ) < -n := by
      rw [← Int.toNat_of_nonneg (by omega : 0 ≤ -n)]
      exact_mod_cast Finset.mem_range.mp hj
    have hne : ∀ m : ℤ, z + ((n : ℝ) + (j : ℝ)) * τ ≠ m := by
      intro m hm
      exact h (n + j) (Or.inr ⟨by omega, by omega⟩) m (by exact_mod_cast hm)
    convert one_sub_exp_two_pi_I_ne_zero_of_forall_ne_int
      (z + ((n : ℝ) + (j : ℝ)) * τ) hne using 1
    push_cast
    ring
lemma qPochhammerFin_ne_zero_of_forall_factor_ne_zero (n : ℤ) (z τ : ℂ)
    (h : ∀ j : ℤ, (1 : ℂ) - Complex.exp (2 * π * I * (z + (j : ℂ) * τ)) ≠ 0) :
    qPochhammerFin n z τ ≠ 0 := by
  unfold qPochhammerFin
  split_ifs with h0 hpos
  · exact one_ne_zero
  · refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    have hj := h (j : ℤ)
    push_cast at hj ⊢
    exact hj
  · refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    have hj := h (n + (j : ℤ))
    push_cast at hj ⊢
    exact hj
lemma neg_intCast_div_natCast_ne_int (d : ℕ) (q m : ℤ)
    (hq0 : 0 < q) (hq1 : q < (d : ℤ)) :
    -(q : ℝ) / d ≠ m := by
  intro h
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show (0 : ℤ) < d from hq0.trans hq1)
  have hq0R : (0 : ℝ) < q := by exact_mod_cast hq0
  have hq1R : (q : ℝ) < d := by exact_mod_cast hq1
  have hmNeg : (m : ℝ) < 0 := h ▸ div_neg_of_neg_of_pos (by linarith) hdR
  have hmGt : (-1 : ℝ) < m := by
    rw [← h, neg_div, neg_lt]
    simpa only [neg_neg] using (div_lt_one hdR).2 hq1R
  have hmNegZ : m < 0 := by exact_mod_cast hmNeg
  have hmGtZ : (-1 : ℤ) < m := by exact_mod_cast hmGt
  omega
lemma qPochhammerFin_one (z τ : ℂ) :
    qPochhammerFin 1 z τ = 1 - Complex.exp (2 * π * I * z) := by
  simp [qPochhammerFin]
lemma qPochhammerFin_neg_one (z τ : ℂ) :
    qPochhammerFin (-1) z τ = (1 - Complex.exp (2 * π * I * (z - τ)))⁻¹ := by
  rw [qPochhammerFin, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  norm_num
  ring_nf
lemma qPochhammerFin_natCast (k : ℕ) (z τ : ℂ) :
    qPochhammerFin (k : ℤ) z τ =
      ∏ j ∈ Finset.range k, (1 - Complex.exp (2 * π * I * (z + j * τ))) := by
  rcases eq_or_ne k 0 with hk0 | hk0
  · subst hk0; simp [qPochhammerFin]
  · simp only [qPochhammerFin, ite_eq_right (by exact_mod_cast hk0 : (k : ℤ) ≠ 0),
      ite_eq_left (by exact_mod_cast Nat.pos_of_ne_zero hk0 : (0 : ℤ) < (k : ℤ)), Int.toNat_natCast]
lemma continuousAt_qPochhammerFin (n : ℤ) {z τ : ℂ} (h : qPochhammerFin n z τ ≠ 0) :
    ContinuousAt (fun p : ℂ × ℂ => qPochhammerFin n p.1 p.2) (z, τ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [qPochhammerFin]
    exact continuousAt_const
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · have hnlt : ¬ (0 : ℤ) < n := not_lt.mpr hneg.le
    have hcont : Continuous (fun p : ℂ × ℂ => ∏ j ∈ Finset.range (-n).toNat,
        (1 - Complex.exp (2 * π * I * (p.1 + (n + (j : ℤ) : ℂ) * p.2)))) :=
      continuous_finsetProd _ fun j _ => by fun_prop
    have hne : (∏ j ∈ Finset.range (-n).toNat,
        (1 - Complex.exp (2 * π * I * (z + (n + (j : ℤ) : ℂ) * τ)))) ≠ 0 := by
      intro hzero
      exact h (by rw [qPochhammerFin, ite_eq_right hn0, ite_eq_right hnlt, hzero, inv_zero])
    simp only [qPochhammerFin, ite_eq_right hn0, ite_eq_right hnlt]
    exact hcont.continuousAt.inv₀ hne
  · simp only [qPochhammerFin, ite_eq_right hn0, ite_eq_left hpos]
    exact (continuous_finsetProd _ fun j _ => by fun_prop).continuousAt
set_option maxHeartbeats 1000000 in
lemma qPochhammerFin_add_intCast (n : ℤ) (z τ : ℂ) (k : ℤ) :
    qPochhammerFin n (z + k) τ = qPochhammerFin n z τ := by
  unfold qPochhammerFin
  split_ifs with h h
  · rfl
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    exact exp_two_pi_I_eq_of_sub_intCast _ _ k (by ring)
  · apply congrArg (fun w : ℂ => w⁻¹)
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    exact exp_two_pi_I_eq_of_sub_intCast _ _ k (by push_cast; ring)
set_option maxHeartbeats 1000000 in
lemma qPochhammerFin_tau_add_intCast (n : ℤ) (z τ : ℂ) (k : ℤ) :
    qPochhammerFin n z (τ + k) = qPochhammerFin n z τ := by
  unfold qPochhammerFin
  split_ifs with h h
  · rfl
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    exact exp_two_pi_I_eq_of_sub_intCast _ _ ((j : ℤ) * k) (by push_cast; ring)
  · apply congrArg (fun w : ℂ => w⁻¹)
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    exact exp_two_pi_I_eq_of_sub_intCast _ _ ((n + (j : ℤ)) * k) (by push_cast; ring)
lemma qPochhammerFin_add_one (n : ℤ) (z τ : ℂ)
    (hne : n < 0 → (1 : ℂ) - Complex.exp (2 * π * I * (z + n * τ)) ≠ 0) :
    qPochhammerFin (n + 1) z τ =
      qPochhammerFin n z τ * (1 - Complex.exp (2 * π * I * (z + n * τ))) := by
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have hfac := hne hn
    rcases eq_or_lt_of_le (by omega : n + 1 ≤ 0) with hn1 | hn1
    ·
      have hn' : n = -1 := by omega
      subst hn'
      simp only [qPochhammerFin]
      rw [ite_eq_right (by norm_num : (-1 : ℤ) ≠ 0), ite_eq_right (by norm_num : ¬ (0 : ℤ) < -1)]
      norm_num
      rw [inv_mul_cancel₀]
      simpa using hfac
    ·
      have hn1' : n + 1 < 0 := hn1
      unfold qPochhammerFin
      rw [ite_eq_right hn.ne, ite_eq_right (not_lt.mpr hn.le),
          ite_eq_right hn1'.ne, ite_eq_right (not_lt.mpr hn1'.le)]
      have hcast : (-(n + 1)).toNat + 1 = (-n).toNat := by omega
      rw [← hcast, Finset.prod_range_succ']
      push_cast
      have hprod_eq :
          (∏ x ∈ Finset.range (-(n + 1)).toNat,
              (1 - cexp (2 * (π : ℂ) * I * (z + (↑n + 1 + ↑x) * τ))))
          = ∏ x ∈ Finset.range (-(n + 1)).toNat,
              (1 - cexp (2 * (π : ℂ) * I * (z + (↑n + (↑x + 1)) * τ))) := by
        refine Finset.prod_congr rfl fun x _ => ?_
        ring_nf
      rw [← hprod_eq]
      have h0 : (1 : ℂ) - cexp (2 * (π : ℂ) * I * (z + (↑n + 0) * τ)) =
          1 - cexp (2 * (π : ℂ) * I * (z + ↑n * τ)) := by ring_nf
      rw [h0, mul_inv, inv_mul_cancel_right₀ hfac]
  · subst hn
    simp [qPochhammerFin]
  ·
    have hn1 : (0 : ℤ) < n + 1 := by omega
    unfold qPochhammerFin
    rw [ite_eq_right hn.ne', ite_eq_left hn, ite_eq_right hn1.ne', ite_eq_left hn1]
    have hcast : (n + 1).toNat = n.toNat + 1 := by omega
    rw [hcast, Finset.prod_range_succ]
    have hcast2 : ((n.toNat : ℕ) : ℂ) = (n : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg hn.le
    rw [hcast2]
lemma qPochhammerFin_add (p q : ℤ) (z τ : ℂ)
    (hne : ∀ j : ℤ, (1 : ℂ) - Complex.exp (2 * π * I * (z + (j : ℂ) * τ)) ≠ 0) :
    qPochhammerFin (p + q) z τ =
      qPochhammerFin p z τ * qPochhammerFin q (z + (p : ℂ) * τ) τ := by
  set f : ℤ → ℂ := fun j => 1 - Complex.exp (2 * π * I * (z + (j : ℂ) * τ)) with hf
  have key : ∀ n : ℤ, qPochhammerFin (n + 1) z τ = qPochhammerFin n z τ * f n :=
    fun n => qPochhammerFin_add_one n z τ (fun _ => hne n)
  have harg : ∀ n : ℤ, (z + (p : ℂ) * τ) + (n : ℂ) * τ = z + ((p + n : ℤ) : ℂ) * τ := by
    intro n; push_cast; ring
  have key' : ∀ n : ℤ, qPochhammerFin (n + 1) (z + (p : ℂ) * τ) τ =
      qPochhammerFin n (z + (p : ℂ) * τ) τ * f (p + n) := by
    intro n
    rw [qPochhammerFin_add_one n (z + (p : ℂ) * τ) τ (fun _ => by rw [harg n]; exact hne (p + n)),
      hf]
    simp only [harg n]
  induction q using Int.induction_on with
  | zero => simp [qPochhammerFin]
  | succ k ih =>
      rw [show p + ((k : ℤ) + 1) = (p + (k : ℤ)) + 1 by ring, key, ih, key' (k : ℤ), ← mul_assoc]
  | pred k ih =>
      have hstep : qPochhammerFin (p + (-(k : ℤ) - 1) + 1) z τ =
          qPochhammerFin (p + (-(k : ℤ) - 1)) z τ * f (p + (-(k : ℤ) - 1)) := key _
      have hstep' : qPochhammerFin ((-(k : ℤ) - 1) + 1) (z + (p : ℂ) * τ) τ =
          qPochhammerFin (-(k : ℤ) - 1) (z + (p : ℂ) * τ) τ * f (p + (-(k : ℤ) - 1)) :=
        key' _
      rw [show p + (-(k : ℤ) - 1) + 1 = p + -(k : ℤ) by ring] at hstep
      rw [show (-(k : ℤ) - 1) + 1 = -(k : ℤ) by ring] at hstep'
      refine mul_right_cancel₀ (hne (p + (-(k : ℤ) - 1))) ?_
      rw [← hstep, ih, hstep', ← mul_assoc]
lemma qPochhammerFin_mul_neg_reflect (n : ℤ) (x ν : ℂ)
    (hne : ∀ j : ℤ, (1 : ℂ) - Complex.exp (2 * π * I * (x + (j : ℂ) * ν)) ≠ 0) :
    qPochhammerFin n x ν * qPochhammerFin (-n) (-x) ν *
        (1 - Complex.exp (2 * π * I * (x + (n : ℂ) * ν))) =
      (-1 : ℂ) ^ n *
        Complex.exp (2 * π * I * ((n : ℂ) * x + (n : ℂ) * ((n : ℂ) + 1) / 2 * ν)) *
        (1 - Complex.exp (2 * π * I * x)) := by
  set f : ℤ → ℂ := fun k => 1 - Complex.exp (2 * π * I * (x + (k : ℂ) * ν)) with hf
  set G : ℤ → ℂ :=
    fun k => 1 - Complex.exp (2 * π * I * (-x + ((-(k + 1) : ℤ) : ℂ) * ν)) with hG
  set E : ℤ → ℂ := fun k => Complex.exp (2 * π * I * (x + ((k + 1 : ℤ) : ℂ) * ν)) with hE
  set L : ℤ → ℂ := fun k => qPochhammerFin k x ν * qPochhammerFin (-k) (-x) ν * f k with hL
  set R : ℤ → ℂ := fun k => (-1 : ℂ) ^ k *
    Complex.exp (2 * π * I * ((k : ℂ) * x + (k : ℂ) * ((k : ℂ) + 1) / 2 * ν)) * f 0 with hR
  have hE0 : ∀ k : ℤ, E k ≠ 0 := fun _ => Complex.exp_ne_zero _
  have hrefl : ∀ k : ℤ, E k * G k = -f (k + 1) := by
    intro k
    simp only [hE, hG, hf]
    rw [show (2 : ℂ) * π * I * (-x + ((-(k + 1) : ℤ) : ℂ) * ν) =
          -(2 * π * I * (x + ((k + 1 : ℤ) : ℂ) * ν)) from by push_cast; ring, Complex.exp_neg]
    field_simp
    ring
  have hGne : ∀ k : ℤ, G k ≠ 0 := by
    intro k h0
    have h := hrefl k
    rw [h0, mul_zero, eq_comm, neg_eq_zero] at h
    exact hne (k + 1) (by simpa [hf] using h)
  have hstep : ∀ k : ℤ, L (k + 1) = -(E k) * L k := by
    intro k
    have hA : qPochhammerFin (k + 1) x ν = qPochhammerFin k x ν * f k :=
      qPochhammerFin_add_one k x ν (fun _ => hne k)
    have hB : qPochhammerFin (-k) (-x) ν = qPochhammerFin (-(k + 1)) (-x) ν * G k := by
      have h := qPochhammerFin_add_one (-(k + 1)) (-x) ν (fun _ => hGne k)
      rwa [show -(k + 1) + 1 = -k from by ring] at h
    have hr := hrefl k
    simp only [hL, hE, hG, hf] at hr ⊢
    rw [hA, hB]
    simp only [hG, hf] at hr ⊢
    linear_combination
      (qPochhammerFin k x ν * qPochhammerFin (-(k + 1)) (-x) ν *
        (1 - Complex.exp (2 * π * I * (x + (k : ℂ) * ν)))) * hr
  have hstepR : ∀ k : ℤ, R (k + 1) = -(E k) * R k := by
    intro k
    simp only [hR, hE]
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one,
      show (2 : ℂ) * π * I *
            (((k + 1 : ℤ) : ℂ) * x + ((k + 1 : ℤ) : ℂ) * (((k + 1 : ℤ) : ℂ) + 1) / 2 * ν) =
          2 * π * I * ((k : ℂ) * x + (k : ℂ) * ((k : ℂ) + 1) / 2 * ν) +
            2 * π * I * (x + ((k + 1 : ℤ) : ℂ) * ν) from by push_cast; ring,
      Complex.exp_add]
    ring
  have hiff : ∀ k : ℤ, L k = R k ↔ L (k + 1) = R (k + 1) := by
    intro k
    rw [hstep k, hstepR k]
    exact ⟨fun h => by rw [h], fun h => mul_left_cancel₀ (neg_ne_zero.mpr (hE0 k)) h⟩
  have hzero : L 0 = R 0 := by simp [hL, hR, qPochhammerFin]
  have hmain : ∀ k : ℤ, L k = R k := by
    intro k
    induction k using Int.induction_on with
    | zero => exact hzero
    | succ i ih => exact (hiff i).mp ih
    | pred i ih =>
        refine (hiff (-(i : ℤ) - 1)).mpr ?_
        rwa [show -(i : ℤ) - 1 + 1 = -(i : ℤ) from by ring]
  simpa [hL, hR, hf] using hmain n
set_option maxHeartbeats 1000000 in
lemma qPochhammerFin_add_one_sub_period (k : ℤ) (v τ : ℂ)
    (hne : k < 0 → (1 : ℂ) - Complex.exp (2 * π * I * (v - τ)) ≠ 0) :
    qPochhammerFin (k + 1) (v - τ) τ =
      qPochhammerFin k v τ * (1 - Complex.exp (2 * π * I * (v - τ))) := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have hfac := hne hk
    rcases eq_or_lt_of_le (by omega : k + 1 ≤ 0) with hk1 | hk1
    ·
      have hk' : k = -1 := by omega
      subst hk'
      simp only [qPochhammerFin]
      rw [ite_eq_right (by norm_num : (-1 : ℤ) ≠ 0), ite_eq_right (by norm_num : ¬ (0 : ℤ) < -1)]
      norm_num
      rw [show v + -τ = v - τ from by ring, inv_mul_cancel₀ hfac]
    ·
      have hk1' : k + 1 < 0 := hk1
      unfold qPochhammerFin
      rw [ite_eq_right hk.ne, ite_eq_right (not_lt.mpr hk.le),
          ite_eq_right hk1'.ne, ite_eq_right (not_lt.mpr hk1'.le)]
      have hcast : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
      rw [hcast, Finset.prod_range_succ]
      push_cast
      have hlast : (1 : ℂ) - cexp (2 * (π : ℂ) * I * (v + (↑k + (-(k + 1)).toNat) * τ)) =
          1 - cexp (2 * (π : ℂ) * I * (v - τ)) := by
        have hnn : (0 : ℤ) ≤ -(k + 1) := by omega
        have heq : ((-(k + 1)).toNat : ℂ) = -((k : ℂ) + 1) := by
          exact_mod_cast Int.toNat_of_nonneg hnn
        rw [heq]; ring_nf
      rw [hlast]
      have hprod_eq :
          (∏ x ∈ Finset.range (-(k + 1)).toNat,
              (1 - cexp (2 * (π : ℂ) * I * (v + (↑k + ↑x) * τ))))
          = ∏ x ∈ Finset.range (-(k + 1)).toNat,
              (1 - cexp (2 * (π : ℂ) * I * (v - τ + (↑k + 1 + ↑x) * τ))) := by
        refine Finset.prod_congr rfl fun x _ => ?_
        ring_nf
      rw [hprod_eq, mul_inv, inv_mul_cancel_right₀ hfac]
  · subst hk
    simp [qPochhammerFin]
  ·
    have hk1 : (0 : ℤ) < k + 1 := by omega
    unfold qPochhammerFin
    rw [ite_eq_right hk1.ne', ite_eq_left hk1, ite_eq_right hk.ne', ite_eq_left hk]
    have hcast : (k + 1).toNat = k.toNat + 1 := by omega
    rw [hcast, Finset.prod_range_succ']
    push_cast
    have hfirst : (1 : ℂ) - cexp (2 * (π : ℂ) * I * (v - τ + 0 * τ)) =
        1 - cexp (2 * (π : ℂ) * I * (v - τ)) := by ring_nf
    rw [hfirst]
    apply congrArg (fun w : ℂ => w * (1 - cexp (2 * (π : ℂ) * I * (v - τ))))
    refine Finset.prod_congr rfl fun x _ => ?_
    ring_nf
set_option maxHeartbeats 1000000 in
lemma qPochhammerFin_mul_neg_div_eq_one (v τ : ℝ) (m n : ℤ) (hτ : τ ≠ 0)
    (hm : τ + τ⁻¹ = (m : ℝ)) (hne : qPochhammerFin n v τ ≠ 0) :
    qPochhammerFin n v τ * qPochhammerFin (-n) (v - n / τ) τ = 1 := by
  have hmC : (τ : ℂ) + (τ : ℂ)⁻¹ = (m : ℂ) := by exact_mod_cast hm
  have hτC : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  have hmC2 : (τ : ℂ) * τ + 1 = τ * (m : ℂ) := by
    linear_combination τ * hmC - mul_inv_cancel₀ hτC
  have hcore : ∀ (n' : ℤ) (v' : ℝ), 0 < n' →
      qPochhammerFin (-n') (v' - n' / τ) τ = (qPochhammerFin n' v' τ)⁻¹ := by
    intro n' v' hn'
    have hn0 : n' ≠ 0 := hn'.ne'
    have hnn0 : -n' ≠ 0 := by omega
    have hnnotpos : ¬ (0 < -n') := by omega
    unfold qPochhammerFin
    rw [ite_eq_right hnn0, ite_eq_right hnnotpos, ite_eq_right hn0, ite_eq_left hn', neg_neg]
    apply congrArg (fun w : ℂ => w⁻¹)
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    apply exp_two_pi_I_eq_of_sub_intCast _ _ (-(n' * m))
    push_cast
    field_simp
    linear_combination -(n' : ℂ) * hmC2
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have hn' : 0 < -n := by omega
    have heqn := hcore (-n) (v - n / τ) hn'
    have hsimp : ((v - (n : ℝ) / τ : ℝ) : ℂ) - ((-n : ℤ) : ℂ) / (τ : ℂ) = (v : ℂ) := by
      push_cast; ring
    rw [hsimp, neg_neg] at heqn
    push_cast at heqn
    have hbne : qPochhammerFin (-n) (v - n / τ) τ ≠ 0 := by
      intro hb0
      exact hne (by rw [heqn, hb0, inv_zero])
    rw [heqn]
    exact inv_mul_cancel₀ hbne
  · subst hn
    simp [qPochhammerFin]
  · rw [hcore n v hn]
    exact mul_inv_cancel₀ hne
end SIC
end
end

section
noncomputable section
open Complex Real
namespace SIC
noncomputable def sfExpArg (z τ : ℝ) : ℂ := faddeevSExpArg z τ
noncomputable def sigmaSBase (z τ : ℝ) : ℂ :=
  Complex.exp (sfExpArg z τ) /
    (doubleSine' (z + 1) τ : ℂ)
noncomputable def sigmaS (z τ : ℝ) (m₁ m₂ : ℤ) : ℂ :=
  qPochhammerFin m₁ z τ / qPochhammerFin (-m₂) (z / τ) (-1 / τ) * sigmaSBase z τ
@[simp]
lemma sigmaS_zero_zero (z τ : ℝ) : sigmaS z τ 0 0 = sigmaSBase z τ := by
  simp [sigmaS, qPochhammerFin]
lemma sigmaS_triple_eq (w1 w2 w3 τ : ℝ) (k ℓ : ℤ) :
    sigmaS w3 τ 0 0 * sigmaS w2 τ 0 (-k) * sigmaS w1 τ k (-ℓ) =
      qPochhammerFin k w1 τ /
        (qPochhammerFin k (w2 / τ) (-1 / τ) * qPochhammerFin ℓ (w1 / τ) (-1 / τ)) *
        (sigmaSBase w3 τ * sigmaSBase w2 τ * sigmaSBase w1 τ) := by
  rw [sigmaS_zero_zero]
  unfold sigmaS
  have h0 : qPochhammerFin 0 w2 τ = 1 := by simp [qPochhammerFin]
  rw [h0, neg_neg, neg_neg]
  ring
lemma sigmaSBase_eq_exp_div (z τ : ℝ) :
    sigmaSBase z τ = Complex.exp (sfExpArg z τ) / (doubleSine' (z + 1) τ : ℂ) := rfl
lemma sfExpArg_reflect (z τ : ℝ) : sfExpArg (τ - 1 - z) τ = sfExpArg z τ := by
  unfold sfExpArg
  push_cast
  exact faddeevSExpArg_reflect z τ
theorem sigmaSBase_mul_reflect (z τ : ℝ) :
    sigmaSBase z τ * sigmaSBase (τ - 1 - z) τ = Complex.exp (2 * sfExpArg z τ) := by
  have hrefl : (doubleSine' (τ - 1 - z + 1) τ : ℝ) * (doubleSine' (z + 1) τ : ℝ) = 1 := by
    have h := doubleSine_mul_reflect (z + 1) τ 1
    have harg : τ + 1 - (z + 1) = τ - 1 - z + 1 := by ring
    rw [harg] at h
    exact h
  have hreflC : ((doubleSine' (z + 1) τ : ℝ) : ℂ) * ((doubleSine' (τ - 1 - z + 1) τ : ℝ) : ℂ)
      = 1 := by
    rw [← Complex.ofReal_mul, mul_comm, hrefl, Complex.ofReal_one]
  rw [sigmaSBase_eq_exp_div, sigmaSBase_eq_exp_div, div_mul_div_comm, hreflC, div_one,
    ← Complex.exp_add, sfExpArg_reflect]
  ring_nf
lemma one_sub_exp_two_mul_I_eq (θ : ℝ) :
    (1 : ℂ) - Complex.exp (2 * I * θ) =
      Complex.exp (I * θ - π * I / 2) * (2 * (Real.sin θ : ℂ)) := by
  have h := one_sub_exp_two_pi_I_eq ((θ : ℂ) / π)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (2 : ℂ) * π * I * (θ / π) = 2 * I * θ by field_simp,
    show (π : ℂ) * I * (θ / π) = I * θ by field_simp,
    mul_div_cancel₀ _ hπ, ← Complex.ofReal_sin] at h
  rw [h, Complex.exp_sub, show (π : ℂ) * I / 2 = π / 2 * I by ring,
    Complex.exp_pi_div_two_mul_I]
  field_simp
  simp [I_sq]
lemma sfExpArg_add_one (z τ : ℝ) (hτ : τ ≠ 0) :
    sfExpArg (z + 1) τ - sfExpArg z τ = π * I * (z + 1) / τ - π * I / 2 := by
  unfold sfExpArg
  have hτC : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  push_cast
  rw [faddeevSExpArg_add_one (z : ℂ) (τ : ℂ) hτC]
  ring
lemma sigmaSBase_add_one (z τ : ℝ) (hτ : 0 < τ) (hz : 0 < z + 1) (hzu : z + 1 < τ) :
    sigmaSBase (z + 1) τ =
      sigmaSBase z τ * (1 - Complex.exp (2 * π * I * ((z + 1) / τ))) := by
  have hds : doubleSine' (z + 1 + 1) τ =
      doubleSine' (z + 1) τ / (2 * Real.sin (π * (z + 1) / τ)) :=
    doubleSine'_quasiperiod_one (z + 1) τ hτ hz hzu
  have hsin_pos : 0 < Real.sin (π * (z + 1) / τ) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hτ]; nlinarith [Real.pi_pos]
  have hexp : Complex.exp (sfExpArg (z + 1) τ) =
      Complex.exp (sfExpArg z τ) * Complex.exp (π * I * (z + 1) / τ - π * I / 2) := by
    rw [← Complex.exp_add, ← sfExpArg_add_one z τ hτ.ne']
    congr 1; ring
  have hone_sub : (1 : ℂ) - Complex.exp (2 * π * I * ((z + 1) / τ)) =
      Complex.exp (π * I * (z + 1) / τ - π * I / 2) * (2 * (Real.sin (π * (z + 1) / τ) : ℂ)) := by
    have hkey := one_sub_exp_two_mul_I_eq (π * (z + 1) / τ)
    rw [show (2 : ℂ) * I * ((π * (z + 1) / τ : ℝ) : ℂ) = 2 * π * I * ((z + 1) / τ) from by
        push_cast; ring,
      show I * ((π * (z + 1) / τ : ℝ) : ℂ) - π * I / 2 = π * I * (z + 1) / τ - π * I / 2 from by
        push_cast; ring] at hkey
    exact hkey
  rw [sigmaSBase_eq_exp_div, sigmaSBase_eq_exp_div, hds, hexp, hone_sub]
  have h2sin_ne : (2 * (Real.sin (π * (z + 1) / τ) : ℂ)) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, Complex.ofReal_eq_zero]
    exact hsin_pos.ne'
  push_cast
  field_simp
theorem sigmaS_add_one_sub_one (z τ : ℝ) (n : ℤ) (hτ : 0 < τ) (hz : 0 < z + 1) (hzu : z + 1 < τ) :
    sigmaS (z + 1) τ 0 (n - 1) = sigmaS z τ 0 n := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  set w : ℂ := (((z + 1) / τ : ℝ) : ℂ) with hw_def
  have hq0 : qPochhammerFin (0 : ℤ) (z : ℂ) (τ : ℂ) = 1 := by simp [qPochhammerFin]
  have hq0' : qPochhammerFin (0 : ℤ) ((z + 1 : ℝ) : ℂ) (τ : ℂ) = 1 := by simp [qPochhammerFin]
  have hrw1 : sigmaS z τ 0 n = sigmaSBase z τ / qPochhammerFin (-n) (z / τ) (-1 / τ) := by
    unfold sigmaS; rw [hq0]; ring
  have hA1 : ((z : ℂ) + 1) / τ = w := by rw [hw_def]; push_cast; ring
  have hA1' : (((z + 1 : ℝ) : ℂ)) / τ = w := by rw [hw_def, Complex.ofReal_div]
  have hrw2 : sigmaS (z + 1) τ 0 (n - 1) =
      sigmaSBase (z + 1) τ / qPochhammerFin (-(n - 1)) w (-1 / τ) := by
    unfold sigmaS; rw [hq0', hA1']
    ring
  have hA2 : (z : ℂ) / τ - (-1 / τ) = w := by rw [hw_def]; push_cast; ring
  have hval : (1 : ℂ) - Complex.exp (2 * π * I * w) ≠ 0 := by
    rw [hw_def]
    apply one_sub_exp_two_pi_I_ne_zero_of_forall_ne_int
    intro m hm
    have hmR : ((z + 1) / τ : ℝ) = (m : ℝ) := hm
    rw [div_eq_iff hτ0] at hmR
    rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
    · have : (m : ℝ) * τ < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hm0) hτ
      linarith
    · rw [hm0] at hmR; simp at hmR; linarith
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
      nlinarith
  have hkey := qPochhammerFin_add_one_sub_period (-n) ((z : ℂ) / τ) (-1 / τ)
    (fun _ => by rw [hA2]; exact hval)
  rw [show (-n + 1 : ℤ) = -(n - 1) from by ring, hA2] at hkey
  rw [hrw1, hrw2, sigmaSBase_add_one z τ hτ hz hzu, hA1, hkey]
  field_simp
theorem sigmaS_add_natCast_sub_natCast (z τ : ℝ) (n : ℤ) (k : ℕ) (hτ : 0 < τ)
    (hz : -1 < z) (hzu : z + k < τ) :
    sigmaS (z + k) τ 0 (n - k) = sigmaS z τ 0 n := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hzu_m : (z : ℝ) + m < τ := by push_cast at hzu ⊢; linarith
    have hstep := sigmaS_add_one_sub_one (z + m) τ (n - m) hτ
      (by push_cast at hzu ⊢; linarith) (by push_cast at hzu ⊢; linarith)
    have heq1 : (z : ℝ) + ((m + 1 : ℕ) : ℝ) = z + m + 1 := by push_cast; ring
    have heq2 : n - ((m + 1 : ℕ) : ℤ) = n - m - 1 := by push_cast; ring
    rw [heq1, heq2, hstep]
    exact ih hzu_m
lemma sfExpArg_add_period (z τ : ℝ) (hτ : τ ≠ 0) :
    sfExpArg (z + τ) τ - sfExpArg z τ = π * I * z + π * I / 2 := by
  have hτC : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  calc
    _ = π * I * ((z : ℂ) + 1) - π * I / 2 := by
      simpa only [sfExpArg, Complex.ofReal_add] using
        (faddeevSExpArg_add_tau (z : ℂ) (τ : ℂ) hτC)
    _ = _ := by ring
lemma sigmaSBase_add_period (z τ : ℝ) (hτ : 0 < τ) (hz : -1 < z) (hzu : z < 0) :
    sigmaSBase (z + τ) τ = sigmaSBase z τ * (1 - Complex.exp (2 * π * I * z)) := by
  have hds : doubleSine' (z + 1 + τ) τ = doubleSine' (z + 1) τ / (2 * Real.sin (π * (z + 1))) :=
    doubleSine'_quasiperiod_tau (z + 1) τ hτ (by linarith) (by linarith)
  have hz1 : 0 < z + 1 := by linarith
  have hsin_pos : 0 < Real.sin (π * (z + 1)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    nlinarith [Real.pi_pos]
  have hexp : Complex.exp (sfExpArg (z + τ) τ) =
      Complex.exp (sfExpArg z τ) * Complex.exp (π * I * z + π * I / 2) := by
    rw [← Complex.exp_add, ← sfExpArg_add_period z τ hτ.ne']
    congr 1; ring
  have hone_sub : (1 : ℂ) - Complex.exp (2 * π * I * z) =
      Complex.exp (π * I * z + π * I / 2) * (2 * (Real.sin (π * (z + 1)) : ℂ)) := by
    have hkey := one_sub_exp_two_mul_I_eq (π * (z + 1))
    rw [show (2 : ℂ) * I * ((π * (z + 1) : ℝ) : ℂ) = 2 * π * I * ((z : ℂ) + 1) from by
        push_cast; ring,
      show I * ((π * (z + 1) : ℝ) : ℂ) - π * I / 2 = π * I * z + π * I / 2 from by
        push_cast; ring] at hkey
    rw [exp_two_pi_I_eq_of_sub_intCast ((z : ℂ) + 1) (z : ℂ) 1 (by push_cast; ring)] at hkey
    exact hkey
  rw [sigmaSBase_eq_exp_div, sigmaSBase_eq_exp_div,
    show z + τ + 1 = z + 1 + τ from by ring, hds, hexp, hone_sub]
  have h2sin_ne : (2 * (Real.sin (π * (z + 1)) : ℂ)) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, Complex.ofReal_eq_zero]
    exact hsin_pos.ne'
  push_cast
  field_simp
lemma sigmaS_eq_qPochhammerFin_mul (z τ : ℝ) (m₁ m₂ : ℤ) :
    sigmaS z τ m₁ m₂ = qPochhammerFin m₁ z τ * sigmaS z τ 0 m₂ := by
  unfold sigmaS
  rw [show qPochhammerFin (0 : ℤ) (z : ℂ) (τ : ℂ) = 1 from by simp [qPochhammerFin]]
  ring
theorem sigmaS_add_natCast_sub_natCast' (z τ : ℝ) (m₁ n : ℤ) (k : ℕ) (hτ : 0 < τ)
    (hz : -1 < z) (hzu : z + k < τ) :
    sigmaS (z + k) τ m₁ (n - k) = sigmaS z τ m₁ n := by
  have hq : qPochhammerFin m₁ (((z + k : ℝ)) : ℂ) (τ : ℂ) = qPochhammerFin m₁ (z : ℂ) (τ : ℂ) := by
    rw [show (((z + k : ℝ)) : ℂ) = (z : ℂ) + ((k : ℤ) : ℂ) from by push_cast; ring]
    exact qPochhammerFin_add_intCast m₁ (z : ℂ) τ (k : ℤ)
  rw [sigmaS_eq_qPochhammerFin_mul (z + (k : ℝ)) τ m₁ (n - (k : ℤ)),
    sigmaS_eq_qPochhammerFin_mul z τ m₁ n, hq,
    sigmaS_add_natCast_sub_natCast z τ n k hτ hz hzu]
private lemma sigmaS_secondFactor_add_period (z τ : ℝ) (m : ℤ) (hτ : τ ≠ 0) :
    qPochhammerFin (-m) (((z + τ : ℝ)) / (τ : ℂ)) (-1 / (τ : ℂ)) =
      qPochhammerFin (-m) ((z : ℂ) / (τ : ℂ)) (-1 / (τ : ℂ)) := by
  rw [show ((((z + τ : ℝ)) : ℂ)) / (τ : ℂ) =
      (z : ℂ) / (τ : ℂ) + ((1 : ℤ) : ℂ) by
    have hτC : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
    push_cast
    field_simp]
  exact qPochhammerFin_add_intCast (-m) ((z : ℂ) / (τ : ℂ)) (-1 / (τ : ℂ)) 1
theorem sigmaS_add_period_sub_one (z τ : ℝ) (m₁ m₂ : ℤ) (hτ : 0 < τ) (hz : -1 < z) (hzu : z < 0) :
    sigmaS (z + τ) τ (m₁ - 1) m₂ = sigmaS z τ m₁ m₂ := by
  have hne : (1 : ℂ) - Complex.exp (2 * π * I * z) ≠ 0 := by
    refine one_sub_exp_two_pi_I_ne_zero_of_forall_ne_int z fun m hm => ?_
    rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
    · have hm1 : m ≤ -1 := by omega
      have : (m : ℝ) ≤ -1 := by exact_mod_cast hm1
      rw [hm] at hz; linarith
    · rw [hm0] at hm; norm_num at hm; linarith
    · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
      rw [hm] at hzu; linarith
  have hfirst : qPochhammerFin m₁ (z : ℂ) (τ : ℂ) =
      qPochhammerFin (m₁ - 1) (((z + τ : ℝ)) : ℂ) (τ : ℂ) * (1 - Complex.exp (2 * π * I * z)) := by
    have hkey := qPochhammerFin_add_one_sub_period (m₁ - 1) ((z : ℂ) + (τ : ℂ)) (τ : ℂ)
      (fun _ => by rw [show (z : ℂ) + (τ : ℂ) - (τ : ℂ) = (z : ℂ) from by ring]; exact hne)
    rw [show m₁ - 1 + 1 = m₁ from by ring,
      show (z : ℂ) + (τ : ℂ) - (τ : ℂ) = (z : ℂ) from by ring] at hkey
    rw [hkey, show (((z + τ : ℝ)) : ℂ) = (z : ℂ) + (τ : ℂ) from by push_cast; ring]
  unfold sigmaS
  rw [sigmaS_secondFactor_add_period z τ m₂ hτ.ne', hfirst, sigmaSBase_add_period z τ hτ hz hzu]
  ring
lemma one_sub_exp_dual_ne_zero {ν w : ℝ} (hν : 0 < ν) (hlat : SigmaSLatticeFree ν w)
    (j : ℤ) :
    (1 : ℂ) - Complex.exp (2 * π * I * ((w : ℂ) / (ν : ℂ) + (j : ℂ) * (-1 / (ν : ℂ)))) ≠ 0 := by
  have hν0 : ν ≠ 0 := hν.ne'
  have hνC : (ν : ℂ) ≠ 0 := by exact_mod_cast hν0
  have harg : (w : ℂ) / (ν : ℂ) + (j : ℂ) * (-1 / (ν : ℂ)) = (((w - j) / ν : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [harg]
  refine one_sub_exp_two_pi_I_ne_zero_of_forall_ne_int _ fun m hm => ?_
  refine hlat m j ?_
  field_simp at hm
  linarith
lemma SigmaSLatticeFree.one_sub_exp_ne_zero {ν w : ℝ} (hlat : SigmaSLatticeFree ν w) (j : ℤ) :
    (1 : ℂ) - Complex.exp (2 * π * I * ((w : ℂ) + (j : ℂ) * (ν : ℂ))) ≠ 0 := by
  have harg : (w : ℂ) + (j : ℂ) * (ν : ℂ) = ((w + (j : ℝ) * ν : ℝ) : ℂ) := by push_cast; ring
  rw [harg]
  refine one_sub_exp_two_pi_I_ne_zero_of_forall_ne_int _ fun m hm => ?_
  refine hlat (-j) m ?_
  push_cast
  linarith
end SIC
end
end

section
noncomputable section
open Complex Real
namespace SIC
noncomputable def sfShift (w : ℝ) : ℤ := ⌈w⌉
lemma neg_one_lt_sub_sfShift (w : ℝ) : -1 < w - sfShift w := by
  have hlt := Int.ceil_lt_add_one w
  unfold sfShift
  linarith
lemma sub_sfShift_lt (w τ : ℝ) (hτ : 0 < τ) : w - sfShift w < τ := by
  have hle := Int.le_ceil w
  unfold sfShift
  linarith
lemma sfShift_intCast (n : ℤ) : sfShift (n : ℝ) = n := by
  unfold sfShift
  exact Int.ceil_intCast n
noncomputable def sigmaSHonest (w τ : ℝ) : ℂ :=
  sigmaS (w - sfShift w) τ 0 (sfShift w)
private lemma sigmaS_shift_agree_of_le (w τ : ℝ) (n m : ℤ) (hτ : 0 < τ) (hnm : n ≤ m)
    (hm1 : -1 < w - m) (hn2 : w - n < τ) :
    sigmaS (w - m) τ 0 m = sigmaS (w - n) τ 0 n := by
  have hk : ((m - n).toNat : ℤ) = m - n := Int.toNat_of_nonneg (by omega)
  have hkR : ((m - n).toNat : ℝ) = ((m - n : ℤ) : ℝ) := by exact_mod_cast hk
  have heq1 : (w - m) + ((m - n).toNat : ℝ) = w - n := by rw [hkR]; push_cast; ring
  have heq2 : m - ((m - n).toNat : ℤ) = n := by omega
  have hstep := sigmaS_add_natCast_sub_natCast (w - m) τ m (m - n).toNat hτ hm1
    (by rw [heq1]; exact hn2)
  rw [heq1, heq2] at hstep
  exact hstep.symm
theorem sigmaSHonest_eq_sigmaS_of_mem (w τ : ℝ) (hτ : 0 < τ) (n : ℤ)
    (hn1 : -1 < w - n) (hn2 : w - n < τ) :
    sigmaSHonest w τ = sigmaS (w - n) τ 0 n := by
  unfold sigmaSHonest
  rcases le_total n (sfShift w) with hle | hle
  · exact sigmaS_shift_agree_of_le w τ n (sfShift w) hτ hle (neg_one_lt_sub_sfShift w) hn2
  · exact (sigmaS_shift_agree_of_le w τ (sfShift w) n hτ hle hn1 (sub_sfShift_lt w τ hτ)).symm
lemma sigmaSHonest_intCast (n : ℤ) (τ : ℝ) : sigmaSHonest (n : ℝ) τ = sigmaS 0 τ 0 n := by
  unfold sigmaSHonest
  rw [sfShift_intCast]
  norm_num
lemma sigmaSHonest_zero (τ : ℝ) : sigmaSHonest 0 τ = sigmaSBase 0 τ := by
  have h := sigmaSHonest_intCast 0 τ
  rw [Int.cast_zero] at h
  rw [h, sigmaS_zero_zero]
private lemma sigmaS_zero_congr_of_le (z₁ z₂ τ : ℝ) (n₁ n₂ : ℤ) (hτ : 0 < τ)
    (h₁ : -1 < z₁) (h₂u : z₂ < τ) (hk : n₂ ≤ n₁) (heq : z₁ + n₁ = z₂ + n₂) :
    sigmaS z₂ τ 0 n₂ = sigmaS z₁ τ 0 n₁ := by
  obtain ⟨k, hk'⟩ : ∃ k : ℕ, n₁ - n₂ = (k : ℤ) :=
    ⟨(n₁ - n₂).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hkR : ((k : ℕ) : ℝ) = (n₁ : ℝ) - n₂ := by
    have h' : (((n₁ - n₂ : ℤ)) : ℝ) = (((k : ℤ)) : ℝ) := by rw [hk']
    push_cast at h'; linarith
  have hz2 : z₂ = z₁ + (k : ℝ) := by rw [hkR]; linarith
  have hn2 : n₂ = n₁ - (k : ℤ) := by omega
  rw [hz2, hn2]
  exact sigmaS_add_natCast_sub_natCast z₁ τ n₁ k hτ h₁ (by rw [← hz2]; exact h₂u)
theorem sigmaS_zero_congr (z₁ z₂ τ : ℝ) (n₁ n₂ : ℤ) (hτ : 0 < τ)
    (h₁ : -1 < z₁) (h₁u : z₁ < τ) (h₂ : -1 < z₂) (h₂u : z₂ < τ)
    (heq : z₁ + n₁ = z₂ + n₂) :
    sigmaS z₁ τ 0 n₁ = sigmaS z₂ τ 0 n₂ := by
  rcases le_total n₂ n₁ with hle | hle
  · exact (sigmaS_zero_congr_of_le z₁ z₂ τ n₁ n₂ hτ h₁ h₂u hle heq).symm
  · exact sigmaS_zero_congr_of_le z₂ z₁ τ n₂ n₁ hτ h₂ h₁u hle heq.symm
private lemma sigmaS_period_down (z τ : ℝ) (m₁ m₂ : ℤ) (hτ : 0 < τ) (hz : -1 < z) (hzu : z < τ)
    (hlat : SigmaSLatticeFree τ z) :
    ∃ (z' : ℝ) (m₂' : ℤ), -1 < z' ∧ z' < τ ∧ SigmaSLatticeFree τ z' ∧
      z' + (m₁ - 1) * τ + m₂' = z + m₁ * τ + m₂ ∧
      sigmaS z τ m₁ m₂ = sigmaS z' τ (m₁ - 1) m₂' := by
  have hfl_le : ((⌊z⌋ : ℝ)) ≤ z := Int.floor_le z
  have hfl_lt : z < ⌊z⌋ + 1 := Int.lt_floor_add_one z
  have hfl_ne : ((⌊z⌋ : ℝ)) ≠ z := fun h => hlat.ne_intCast ⌊z⌋ h.symm
  have hy1 : -1 < z - (⌊z⌋ + 1) := by rcases hfl_le.lt_or_eq with h | h; · linarith
                                      · exact absurd h hfl_ne
  have hy2 : z - ((⌊z⌋ : ℝ) + 1) < 0 := by linarith
  have hk0 : (0 : ℤ) ≤ ⌊z⌋ + 1 := by
    have : (-1 : ℤ) ≤ ⌊z⌋ := Int.le_floor.mpr (by push_cast; linarith)
    omega
  have hkR : ((((⌊z⌋ + 1).toNat : ℕ)) : ℝ) = ((⌊z⌋ : ℝ) + 1) := by
    rw [show ((((⌊z⌋ + 1).toNat : ℕ)) : ℝ) = ((((⌊z⌋ + 1).toNat : ℕ) : ℤ) : ℝ) from by
      push_cast; ring, Int.toNat_of_nonneg hk0]
    push_cast; ring
  have hstep1 : sigmaS z τ m₁ m₂ = sigmaS (z - (⌊z⌋ + 1)) τ m₁ (m₂ + (⌊z⌋ + 1)) := by
    have := sigmaS_add_natCast_sub_natCast' (z - ((⌊z⌋ : ℝ) + 1)) τ m₁ (m₂ + (⌊z⌋ + 1))
      ((⌊z⌋ + 1).toNat) hτ hy1 (by rw [hkR]; linarith)
    rw [hkR] at this
    rw [show z - ((⌊z⌋ : ℝ) + 1) + ((⌊z⌋ : ℝ) + 1) = z from by ring] at this
    rw [show m₂ + (⌊z⌋ + 1) - (((⌊z⌋ + 1).toNat : ℕ) : ℤ) = m₂ from by
      rw [Int.toNat_of_nonneg hk0]; ring] at this
    exact this
  refine ⟨z - ((⌊z⌋ : ℝ) + 1) + τ, m₂ + (⌊z⌋ + 1), by linarith, by linarith, ?_,
    by push_cast; ring, ?_⟩
  · rw [show z - ((⌊z⌋ : ℝ) + 1) + τ = z + ((1 : ℤ) : ℝ) * τ + ((-(⌊z⌋ + 1) : ℤ) : ℝ) from by
      push_cast; ring]
    exact hlat.add 1 (-(⌊z⌋ + 1))
  · rw [hstep1, ← sigmaS_add_period_sub_one (z - ((⌊z⌋ : ℝ) + 1)) τ m₁ (m₂ + (⌊z⌋ + 1)) hτ hy1 hy2]
private lemma sigmaS_period_up (z τ : ℝ) (m₁ m₂ : ℤ) (hτ : 0 < τ) (hz : -1 < z) (hzu : z < τ)
    (hlat : SigmaSLatticeFree τ z) :
    ∃ (z' : ℝ) (m₂' : ℤ), -1 < z' ∧ z' < τ ∧ SigmaSLatticeFree τ z' ∧
      z' + (m₁ + 1) * τ + m₂' = z + m₁ * τ + m₂ ∧
      sigmaS z τ m₁ m₂ = sigmaS z' τ (m₁ + 1) m₂' := by
  have hce_le : τ - z ≤ ⌈τ - z⌉ := Int.le_ceil _
  have hce_lt : ((⌈τ - z⌉ : ℝ)) < τ - z + 1 := by exact_mod_cast Int.ceil_lt_add_one _
  have hce_ne : ((⌈τ - z⌉ : ℝ)) ≠ τ - z := fun h => hlat 1 (-⌈τ - z⌉) (by push_cast; linarith)
  have hk0 : (0 : ℤ) ≤ ⌈τ - z⌉ - 1 := by
    have : (0 : ℤ) < ⌈τ - z⌉ := Int.ceil_pos.mpr (by linarith)
    omega
  have hkR : ((((⌈τ - z⌉ - 1).toNat : ℕ)) : ℝ) = ((⌈τ - z⌉ : ℝ) - 1) := by
    rw [show ((((⌈τ - z⌉ - 1).toNat : ℕ)) : ℝ) = ((((⌈τ - z⌉ - 1).toNat : ℕ) : ℤ) : ℝ) from by
      push_cast; ring, Int.toNat_of_nonneg hk0]
    push_cast; ring
  have hu2 : z + ((⌈τ - z⌉ : ℝ) - 1) < τ := by linarith
  have hv1 : -1 < z + ((⌈τ - z⌉ : ℝ) - 1) - τ := by
    rcases hce_le.lt_or_eq with h | h
    · linarith
    · exact absurd h.symm hce_ne
  have hv2 : z + ((⌈τ - z⌉ : ℝ) - 1) - τ < 0 := by linarith
  have hstep1 : sigmaS z τ m₁ m₂ = sigmaS (z + ((⌈τ - z⌉ : ℝ) - 1)) τ m₁ (m₂ - (⌈τ - z⌉ - 1)) := by
    have := sigmaS_add_natCast_sub_natCast' z τ m₁ m₂ ((⌈τ - z⌉ - 1).toNat) hτ hz
      (by rw [hkR]; exact hu2)
    rw [hkR] at this
    rw [show m₂ - (((⌈τ - z⌉ - 1).toNat : ℕ) : ℤ) = m₂ - (⌈τ - z⌉ - 1) from by
      rw [Int.toNat_of_nonneg hk0]] at this
    exact this.symm
  refine ⟨z + ((⌈τ - z⌉ : ℝ) - 1) - τ, m₂ - (⌈τ - z⌉ - 1), hv1, by linarith, ?_,
    by push_cast; ring, ?_⟩
  · rw [show z + ((⌈τ - z⌉ : ℝ) - 1) - τ
        = z + ((-1 : ℤ) : ℝ) * τ + (((⌈τ - z⌉ - 1) : ℤ) : ℝ) from by push_cast; ring]
    exact hlat.add (-1) (⌈τ - z⌉ - 1)
  · rw [hstep1, ← sigmaS_add_period_sub_one (z + ((⌈τ - z⌉ : ℝ) - 1) - τ) τ (m₁ + 1)
      (m₂ - (⌈τ - z⌉ - 1)) hτ hv1 hv2]
    rw [show z + ((⌈τ - z⌉ : ℝ) - 1) - τ + τ = z + ((⌈τ - z⌉ : ℝ) - 1) from by ring,
      show m₁ + 1 - 1 = m₁ from by ring]
private lemma sigmaS_exists_period_zero (τ : ℝ) (hτ : 0 < τ) :
    ∀ (N : ℕ) (m₁ : ℤ), m₁.natAbs = N → ∀ (z : ℝ) (m₂ : ℤ), -1 < z → z < τ →
      SigmaSLatticeFree τ z →
      ∃ (z' : ℝ) (n : ℤ), -1 < z' ∧ z' < τ ∧ z' + n = z + m₁ * τ + m₂ ∧
        sigmaS z τ m₁ m₂ = sigmaS z' τ 0 n := by
  intro N
  induction N with
  | zero =>
      intro m₁ hm₁ z m₂ hz hzu _
      obtain rfl : m₁ = 0 := Int.natAbs_eq_zero.mp hm₁
      exact ⟨z, m₂, hz, hzu, by push_cast; ring, rfl⟩
  | succ M ih =>
      intro m₁ hm₁ z m₂ hz hzu hlat
      rcases lt_or_gt_of_ne (show m₁ ≠ 0 by omega) with hneg | hpos
      · obtain ⟨z', m₂', h1, h2, h3, h4, h5⟩ := sigmaS_period_up z τ m₁ m₂ hτ hz hzu hlat
        obtain ⟨z'', n, g1, g2, g3, g4⟩ := ih (m₁ + 1) (by omega) z' m₂' h1 h2 h3
        exact ⟨z'', n, g1, g2, by push_cast at g3 h4 ⊢; linarith, h5.trans g4⟩
      · obtain ⟨z', m₂', h1, h2, h3, h4, h5⟩ := sigmaS_period_down z τ m₁ m₂ hτ hz hzu hlat
        obtain ⟨z'', n, g1, g2, g3, g4⟩ := ih (m₁ - 1) (by omega) z' m₂' h1 h2 h3
        exact ⟨z'', n, g1, g2, by push_cast at g3 h4 ⊢; linarith, h5.trans g4⟩
theorem sigmaS_congr (z₁ z₂ τ : ℝ) (a₁ b₁ a₂ b₂ : ℤ) (hτ : 0 < τ)
    (h₁ : -1 < z₁) (h₁u : z₁ < τ) (h₂ : -1 < z₂) (h₂u : z₂ < τ)
    (hlat : SigmaSLatticeFree τ z₁)
    (heq : z₁ + a₁ * τ + b₁ = z₂ + a₂ * τ + b₂) :
    sigmaS z₁ τ a₁ b₁ = sigmaS z₂ τ a₂ b₂ := by
  have hlat₂ : SigmaSLatticeFree τ z₂ := by
    intro a b hab
    refine hlat (a + a₂ - a₁) (b + b₂ - b₁) ?_
    push_cast at heq ⊢
    linarith
  obtain ⟨u₁, n₁, p₁, p₂, p₃, p₄⟩ :=
    sigmaS_exists_period_zero τ hτ a₁.natAbs a₁ rfl z₁ b₁ h₁ h₁u hlat
  obtain ⟨u₂, n₂, q₁, q₂, q₃, q₄⟩ :=
    sigmaS_exists_period_zero τ hτ a₂.natAbs a₂ rfl z₂ b₂ h₂ h₂u hlat₂
  rw [p₄, q₄]
  exact sigmaS_zero_congr u₁ u₂ τ n₁ n₂ hτ p₁ p₂ q₁ q₂ (by rw [p₃, q₃, heq])
theorem sigmaSHonest_eq_sigmaS (w z τ : ℝ) (m₁ m₂ : ℤ) (hτ : 0 < τ)
    (hz : -1 < z) (hzu : z < τ) (hlat : SigmaSLatticeFree τ z)
    (heq : z + m₁ * τ + m₂ = w) :
    sigmaSHonest w τ = sigmaS z τ m₁ m₂ := by
  rw [sigmaSHonest]
  refine (sigmaS_congr z (w - sfShift w) τ m₁ m₂ 0 (sfShift w) hτ hz hzu
    (neg_one_lt_sub_sfShift w) (sub_sfShift_lt w τ hτ) hlat ?_).symm
  push_cast
  linarith
theorem sigmaSHonest_lattice_shift (w ν : ℝ) (m₁ m₂ : ℤ) (hν : 0 < ν)
    (hlat : SigmaSLatticeFree ν w) :
    sigmaSHonest (w + m₁ * ν + m₂) ν * qPochhammerFin (-m₂) ((w : ℂ) / (ν : ℂ)) (-1 / (ν : ℂ)) =
      sigmaSHonest w ν * qPochhammerFin m₁ (w : ℂ) (ν : ℂ) := by
  have hν0 : ν ≠ 0 := hν.ne'
  have hνC : (ν : ℂ) ≠ 0 := by exact_mod_cast hν0
  have hlo : -1 < w - (sfShift w : ℝ) := neg_one_lt_sub_sfShift w
  have hhi : w - (sfShift w : ℝ) < ν := sub_sfShift_lt w ν hν
  have hlat₀ : SigmaSLatticeFree ν (w - (sfShift w : ℝ)) := by
    have h := hlat.add 0 (-(sfShift w))
    push_cast at h
    simpa [sub_eq_add_neg] using h
  have h2 : sigmaSHonest (w + m₁ * ν + m₂) ν =
      sigmaS (w - (sfShift w : ℝ)) ν m₁ (m₂ + sfShift w) := by
    refine sigmaSHonest_eq_sigmaS _ _ ν m₁ (m₂ + sfShift w) hν hlo hhi hlat₀ ?_
    push_cast
    ring
  have h1 : sigmaSHonest w ν = sigmaS (w - (sfShift w : ℝ)) ν 0 (sfShift w) := rfl
  have hshift : ((w - (sfShift w : ℝ) : ℝ) : ℂ) = (w : ℂ) + ((-sfShift w : ℤ) : ℂ) := by
    push_cast; ring
  have hplain : qPochhammerFin m₁ ((w - (sfShift w : ℝ) : ℝ) : ℂ) (ν : ℂ) =
      qPochhammerFin m₁ (w : ℂ) (ν : ℂ) := by
    rw [hshift]
    exact qPochhammerFin_add_intCast m₁ (w : ℂ) ν (-sfShift w)
  have hdual : ((w - (sfShift w : ℝ) : ℝ) : ℂ) / (ν : ℂ) +
      ((-sfShift w : ℤ) : ℂ) * (-1 / (ν : ℂ)) = (w : ℂ) / (ν : ℂ) := by
    push_cast
    field_simp
    ring
  have hsplit : qPochhammerFin (-(m₂ + sfShift w))
        (((w - (sfShift w : ℝ) : ℝ) : ℂ) / (ν : ℂ)) (-1 / (ν : ℂ)) =
      qPochhammerFin (-sfShift w) (((w - (sfShift w : ℝ) : ℝ) : ℂ) / (ν : ℂ)) (-1 / (ν : ℂ)) *
        qPochhammerFin (-m₂) ((w : ℂ) / (ν : ℂ)) (-1 / (ν : ℂ)) := by
    have hadd := qPochhammerFin_add (-sfShift w) (-m₂)
      (((w - (sfShift w : ℝ) : ℝ) : ℂ) / (ν : ℂ)) (-1 / (ν : ℂ))
      (one_sub_exp_dual_ne_zero hν hlat₀)
    rw [hdual] at hadd
    rw [show -(m₂ + sfShift w) = -sfShift w + -m₂ from by ring, hadd]
  have hAne : qPochhammerFin (-sfShift w)
      (((w - (sfShift w : ℝ) : ℝ) : ℂ) / (ν : ℂ)) (-1 / (ν : ℂ)) ≠ 0 :=
    qPochhammerFin_ne_zero_of_forall_factor_ne_zero _ _ _ (one_sub_exp_dual_ne_zero hν hlat₀)
  have hBne : qPochhammerFin (-m₂) ((w : ℂ) / (ν : ℂ)) (-1 / (ν : ℂ)) ≠ 0 :=
    qPochhammerFin_ne_zero_of_forall_factor_ne_zero _ _ _ (one_sub_exp_dual_ne_zero hν hlat)
  rw [h1, h2, sigmaS, sigmaS, hsplit, hplain,
    show qPochhammerFin (0 : ℤ) ((w - (sfShift w : ℝ) : ℝ) : ℂ) (ν : ℂ) = 1 from by
      simp [qPochhammerFin]]
  set A := qPochhammerFin (-sfShift w) (((w - (sfShift w : ℝ) : ℝ) : ℂ) / (ν : ℂ)) (-1 / (ν : ℂ))
  set B := qPochhammerFin (-m₂) ((w : ℂ) / (ν : ℂ)) (-1 / (ν : ℂ))
  field_simp
lemma sigmaSHonest_add_one (w ν : ℝ) (hν : 0 < ν) (hlat : SigmaSLatticeFree ν w) :
    sigmaSHonest (w + 1) ν =
      sigmaSHonest w ν * (1 - Complex.exp (2 * π * I * ((w + 1) / ν))) := by
  have hνC : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have harg : (w : ℂ) / (ν : ℂ) - -1 / (ν : ℂ) = ((w : ℂ) + 1) / (ν : ℂ) := by
    field_simp
    ring
  have hne : (1 : ℂ) - Complex.exp (2 * π * I * (((w : ℂ) + 1) / (ν : ℂ))) ≠ 0 := by
    have h := one_sub_exp_dual_ne_zero hν hlat (-1)
    have harg' : (w : ℂ) / (ν : ℂ) + ((-1 : ℤ) : ℂ) * (-1 / (ν : ℂ)) =
        ((w : ℂ) + 1) / (ν : ℂ) := by push_cast; field_simp
    rwa [harg'] at h
  have h := sigmaSHonest_lattice_shift w ν 0 1 hν hlat
  rw [show w + ((0 : ℤ) : ℝ) * ν + ((1 : ℤ) : ℝ) = w + 1 by push_cast; ring,
    show (-(1 : ℤ)) = -1 from rfl, qPochhammerFin_neg_one, harg,
    show qPochhammerFin (0 : ℤ) (w : ℂ) (ν : ℂ) = 1 by simp [qPochhammerFin], mul_one,
    ← div_eq_mul_inv, div_eq_iff hne] at h
  exact h
end SIC
end
end
