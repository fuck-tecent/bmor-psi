import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.TensorProduct.Basic
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior011
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior017

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.RingTheory.AdditivePolynomial
section
section

namespace OAI.RingTheory

open Polynomial

variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S] {f g : R[X]} {h : S[X]}

def IsAdditivePolynomial (p : ℕ) (f : R[X]) : Prop :=
  ∀ i, f.coeff i ≠ 0 → ∃ n : ℕ, i = p ^ n

theorem IsAdditivePolynomial.zero : IsAdditivePolynomial p (0 : R[X]) := by
  simp [IsAdditivePolynomial]

theorem IsAdditivePolynomial.coeff_eq_zero (hf : IsAdditivePolynomial p f) {i : ℕ}
    (hi : ¬ ∃ n : ℕ, i = p ^ n) : f.coeff i = 0 :=
  not_ne_iff.mp (mt (hf i) hi)

theorem IsAdditivePolynomial.of_support_subset (hf : IsAdditivePolynomial p f)
    (hs : h.support ⊆ f.support) : IsAdditivePolynomial p h :=
  fun _ hi => hf _ (mem_support_iff.mp (hs (mem_support_iff.mpr hi)))

theorem IsAdditivePolynomial.map (hf : IsAdditivePolynomial p f) (φ : R →+* S) :
    IsAdditivePolynomial p (f.map φ) :=
  hf.of_support_subset (support_map_subset ..)

theorem IsAdditivePolynomial.add (hf : IsAdditivePolynomial p f) (hg : IsAdditivePolynomial p g) :
    IsAdditivePolynomial p (f + g) := by
  intro i hi
  by_contra h
  exact hi (by rw [coeff_add, hf.coeff_eq_zero h, hg.coeff_eq_zero h, add_zero])

theorem IsAdditivePolynomial.neg (hf : IsAdditivePolynomial p f) : IsAdditivePolynomial p (-f) :=
  hf.of_support_subset (by simp)

theorem IsAdditivePolynomial.sub (hf : IsAdditivePolynomial p f) (hg : IsAdditivePolynomial p g) :
    IsAdditivePolynomial p (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem IsAdditivePolynomial.C_mul (hf : IsAdditivePolynomial p f) (a : R) :
    IsAdditivePolynomial p (C a * f) := by
  intro i hi
  exact hf _ fun h => hi (by rw [coeff_C_mul, h, mul_zero])

theorem IsAdditivePolynomial.sum {ι : Type*} {s : Finset ι} {f : ι → R[X]}
    (hf : ∀ i ∈ s, IsAdditivePolynomial p (f i)) :
    IsAdditivePolynomial p (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => IsAdditivePolynomial.add) .zero hf

theorem IsAdditivePolynomial.X_pow (p n : ℕ) : IsAdditivePolynomial p ((X : R[X]) ^ p ^ n) := by
  intro i hi
  rw [coeff_X_pow] at hi
  exact ⟨n, by_contra fun h => hi (ite_eq_right h)⟩

theorem IsAdditivePolynomial.X : IsAdditivePolynomial p (X : R[X]) := by
  simpa using IsAdditivePolynomial.X_pow (R := R) p 0

theorem IsAdditivePolynomial.natDegree (hf : IsAdditivePolynomial p f) (hf0 : f ≠ 0) :
    ∃ n : ℕ, f.natDegree = p ^ n :=
  hf _ (leadingCoeff_ne_zero.mpr hf0)

theorem IsAdditivePolynomial.coeff_zero [NeZero p] (hf : IsAdditivePolynomial p f) :
    f.coeff 0 = 0 :=
  hf.coeff_eq_zero (by rintro ⟨_, h⟩; exact pow_ne_zero _ (NeZero.ne p) h.symm)

theorem IsAdditivePolynomial.eval_zero [NeZero p] (hf : IsAdditivePolynomial p f) : f.eval 0 = 0 :=
  (coeff_zero_eq_eval_zero f).symm.trans hf.coeff_zero


theorem IsAdditivePolynomial.induction {P : R[X] → Prop} (hf : IsAdditivePolynomial p f)
    (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (monomial : ∀ a (n : ℕ), P (C a * Polynomial.X ^ p ^ n)) : P f := by
  rw [f.as_sum_support_C_mul_X_pow]
  refine Finset.sum_induction _ _ add zero fun i hi => ?_
  obtain ⟨_, rfl⟩ := hf i (mem_support_iff.mp hi)
  exact monomial ..

variable [Fact p.Prime]

section
variable [CharP R p]

theorem IsAdditivePolynomial.pow (hf : IsAdditivePolynomial p f) (n : ℕ) :
    IsAdditivePolynomial p (f ^ p ^ n) := by
  refine hf.induction (P := fun z => IsAdditivePolynomial p (z ^ p ^ n)) ?_ ?_ ?_
  · rw [zero_pow (pow_ne_zero _ (NeZero.ne p))]
    exact .zero
  · intro _ _ hi hj
    rw [add_pow_char_pow]
    exact hi.add hj
  · intro a i
    rw [mul_pow, ← pow_mul, ← pow_add, ← map_pow]
    exact (IsAdditivePolynomial.X_pow _ _).C_mul _

theorem IsAdditivePolynomial.comp (hf : IsAdditivePolynomial p f) (hg : IsAdditivePolynomial p g) :
    IsAdditivePolynomial p (f.comp g) := by
  refine hf.induction (P := fun z => IsAdditivePolynomial p (z.comp g)) ?_ ?_ ?_
  · rw [zero_comp]
    exact .zero
  · intro _ _ hi hj
    rw [add_comp]
    exact hi.add hj
  · intro a i
    rw [mul_comp, C_comp, X_pow_comp]
    exact (hg.pow i).C_mul _

omit [Fact p.Prime] in
theorem IsAdditivePolynomial.derivative (hf : IsAdditivePolynomial p f) :
    derivative f = C (f.coeff 1) := by
  ext i
  rw [coeff_derivative, coeff_C]
  cases i with
  | zero => simp
  | succ i =>
    rw [ite_eq_right (Nat.succ_ne_zero i)]
    by_cases hi : f.coeff (i + 1 + 1) = 0
    · rw [hi, zero_mul]
    obtain ⟨n, hn⟩ := hf _ hi
    rw [← Nat.cast_add_one, hn, (CharP.cast_eq_zero_iff R p _).mpr ?_, mul_zero]
    exact dvd_pow_self p (by rintro rfl; rw [pow_zero] at hn; omega)

omit [Fact p.Prime] in
theorem IsAdditivePolynomial.coeff_one_comp (hf : IsAdditivePolynomial p f) (g : R[X]) :
    (f.comp g).coeff 1 = f.coeff 1 * g.coeff 1 := by
  have h := congrArg (fun f : R[X] => f.coeff 0) (derivative_comp f g)
  rw [mul_comm]
  simpa only [coeff_derivative, hf.derivative, C_comp, coeff_mul_C, Nat.cast_zero,
    zero_add, mul_one] using h

theorem IsAdditivePolynomial.eval_add (hf : IsAdditivePolynomial p f) (x y : R) :
    f.eval (x + y) = f.eval x + f.eval y := by
  refine hf.induction (P := fun z => z.eval (x + y) = z.eval x + z.eval y) ?_ ?_ ?_
  · simp
  · intro _ _ hi hj
    rw [Polynomial.eval_add, hi, hj, add_add_add_comm, Polynomial.eval_add, Polynomial.eval_add]
  · intro a i
    simp only [eval_mul, eval_C, eval_pow, eval_X, add_pow_char_pow, mul_add]

theorem IsAdditivePolynomial.eval_neg (hf : IsAdditivePolynomial p f) (x : R) :
    f.eval (-x) = -f.eval x :=
  eq_neg_of_add_eq_zero_left (by rw [← hf.eval_add, neg_add_cancel, hf.eval_zero])

theorem IsAdditivePolynomial.eval_sub (hf : IsAdditivePolynomial p f) (x y : R) :
    f.eval (x - y) = f.eval x - f.eval y :=
  eq_sub_of_add_eq (by rw [← hf.eval_add, sub_add_cancel])

theorem IsAdditivePolynomial.eval_sum (hf : IsAdditivePolynomial p f) {ι : Type*} (s : Finset ι) (x : ι → R) :
    f.eval (∑ i ∈ s, x i) = ∑ i ∈ s, f.eval (x i) :=
  map_sum (⟨⟨fun x => f.eval x, hf.eval_zero⟩, hf.eval_add⟩ : R →+ R) x s

end

theorem IsAdditivePolynomial.eval₂_add [CharP S p] (hf : IsAdditivePolynomial p f)
    (φ : R →+* S) (x y : S) :
    f.eval₂ φ (x + y) = f.eval₂ φ x + f.eval₂ φ y := by
  simpa only [eval_map] using (hf.map φ).eval_add x y

theorem IsAdditivePolynomial.aeval_add [Algebra R S] [CharP S p]
    (hf : IsAdditivePolynomial p f) (x y : S) :
    aeval (x + y) f = aeval x f + aeval y f :=
  hf.eval₂_add _ x y

variable [CharP R p] [IsDomain R] [Infinite R]

theorem IsAdditivePolynomial.of_eval_add
    (h : ∀ x y : R, f.eval (x + y) = f.eval x + f.eval y) :
    IsAdditivePolynomial p f := by
  have ht (x : R) : taylor x f = f + C (f.eval x) := by
    apply Polynomial.funext
    intro y
    rw [taylor_apply, eval_comp, Polynomial.eval_add, eval_X, eval_C,
      Polynomial.eval_add, eval_C, h]

  have hd (i : ℕ) (hi : i ≠ 0) : hasseDeriv i f = C (f.coeff i) := by
    apply Polynomial.funext
    intro x
    rw [← taylor_coeff, ht, eval_C, coeff_add, coeff_C, ite_eq_right hi, add_zero]
  intro n hn
  have hpos : n ≠ 0 := by
    rintro rfl
    exact hn ((coeff_zero_eq_eval_zero _).trans (by simpa using (h 0 0).symm))
  refine ⟨_, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat
    (Nat.pos_of_ne_zero hpos) ?_⟩
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hcoeff := hasseDeriv_coeff i f (n - i)
  rw [hd i (by omega), coeff_C, ite_eq_right (by omega),
      Nat.sub_add_cancel (by omega)] at hcoeff
  exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff R p _).mp
    ((mul_eq_zero.mp hcoeff.symm).resolve_right hn))

theorem isAdditivePolynomial_iff :
    IsAdditivePolynomial p f ↔ ∀ x y : R, f.eval (x + y) = f.eval x + f.eval y :=
  ⟨IsAdditivePolynomial.eval_add, IsAdditivePolynomial.of_eval_add⟩

theorem IsAdditivePolynomial.aeval_zero {p : ℕ} [NeZero p] {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] {f : R[X]} (hf : IsAdditivePolynomial p f) :
    aeval (0 : S) f = 0 := by
  simpa [aeval_def,eval_map] using (hf.map (algebraMap R S)).eval_zero

theorem IsAdditivePolynomial.natDegree_pos {p : ℕ} [Fact p.Prime] {R : Type*}
    [CommRing R] {f : Polynomial R} (hf : IsAdditivePolynomial p f) (hne : f ≠ 0) :
    0 < f.natDegree := by
  obtain ⟨n,hn⟩ := hf.natDegree hne
  rw [hn]
  exact pow_pos (Fact.out : p.Prime).pos _

end OAI.RingTheory
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Polar.DualPrimitives
section
namespace OAI.NumberTheory.ABC.Polar

open MvPolynomial OAI.RingTheory

variable {K σ : Type*} [Field K] [Infinite K] [Finite σ]

lemma single_of_eval_add (p : ℕ) [Fact p.Prime] [CharP K p]
    {base : Set σ} {f : MvPolynomial σ K}
    (h : ∀ x y z : σ → K, (∀ i ∈ base, z i = x i + y i) → eval z f = eval x f + eval y f)
    {m : σ →₀ ℕ} (hm : m ∈ f.support) :
    ∃ i ∈ base, ∃ e : ℕ, m = Finsupp.single i (p ^ e) := by
  classical
  let := Fintype.ofFinite σ
  let F : (σ → K) →+ K := .mk' (fun x => eval x f) fun x y => h _ _ _ (fun _ _ => rfl)
  let g (i : σ) : Polynomial K := aeval (Pi.single i Polynomial.X) f
  have axis i t : Polynomial.aeval t (g i) = F (Pi.single i t) := by
    unfold g; rw [← AlgHom.comp_apply, comp_aeval, aeval_eq_eval]
    refine congrArg (fun x => eval x f) (funext fun j => ?_)
    by_cases hj : j = i <;> simp [hj]
  have add (i) : IsAdditivePolynomial p (g i) := by
    refine .of_eval_add fun x y => ?_
    change Polynomial.aeval (x + y) (g i) = Polynomial.aeval x (g i) + Polynomial.aeval y (g i)
    rw [axis, axis, axis, Pi.single_add, map_add]
  have repr : f = ∑ i ∈ base.toFinset, Polynomial.aeval (X i) (g i) := by
    apply MvPolynomial.funext
    intro x
    simp_rw [map_sum, ← aeval_eq_eval x, ← Polynomial.aeval_algHom_apply, aeval_X, axis]
    rw [← map_sum, ← add_zero (F _), ← map_zero F]
    exact h _ _ _ fun i hi => by simp [Pi.single_apply, hi]
  rw [repr, mem_support_iff, coeff_sum] at hm
  obtain ⟨i, hi, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Polynomial.aeval_eq_sum_range, coeff_sum] at hm
  obtain ⟨n, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_smul, smul_eq_mul, coeff_X_pow] at hm
  obtain ⟨e, rfl⟩ := add i n (left_ne_zero_of_mul hm)
  exact ⟨i, Set.mem_toFinset.mp hi, e, by symm; simpa using right_ne_zero_of_mul hm⟩

end OAI.NumberTheory.ABC.Polar
end

-- OpenAI math · OAI.NumberTheory.ABC.Polar.DualWittAction
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {I : Type} {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

variable (p) in

 def tests (i : I × Fin s) : I × Fin s →₀ ℕ :=
  Finsupp.single (i.1, 0) (p ^ i.2.val)

lemma tests_ne_zero (i : I × Fin s) : tests p i ≠ 0 := by
  simp [tests, (Fact.out (p := p.Prime)).ne_zero]

private lemma additive_monomials [Finite I] [CharP K p] (f : WP I s K)
    (h : ∀ x y : I → W p s (AlgebraicClosure K),
      waeval (x + y) f = waeval x f + waeval y f)
    {m : I × Fin s →₀ ℕ} (hm : m ∈ f.support) :
    ∃ i : I, ∃ e : ℕ, m = Finsupp.single (i, 0) (p ^ e) := by

  let L := AlgebraicClosure K
  let F : (I → W p s L) →+ L := AddMonoidHom.mk' (fun x => waeval x f) h
  have hF (x y : I → W p s L) (hx : ∀ i, W.base (x i) = W.base (y i)) : F x = F y := by
    have hex (i) : (p : W p s L) ∣ (x - y) i :=
      (W.p_dvd_iff _).mpr (by simp [hx])
    choose z hz using hex
    have : x - y = p • z := funext fun i => by rw [hz, Pi.smul_apply, nsmul_eq_mul]
    rw [← sub_eq_zero, ← map_sub, this, map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  let g := map (algebraMap K L) f
  let pack (x : I × Fin s → L) (i : I) : W p s L := W.mk fun j => x (i, j)
  have he x : eval x g = F (pack x) := by unfold g; rw [eval_map]; rfl
  have h' (x y z : I × Fin s → L) (hz : ∀ i ∈ {i | i.2 = 0}, z i = x i + y i) :
      eval z g = eval x g + eval y g := by
    rw [he, he, he, ← map_add]
    exact hF _ _ fun i => by rw [Pi.add_apply, map_add]; exact hz (i, 0) rfl
  have hm' : m ∈ g.support := by
    rw [mem_support_iff, coeff_map]
    exact (map_ne_zero _).mpr (mem_support_iff.mp hm)
  obtain ⟨⟨i, j⟩, hj, e, he⟩ := single_of_eval_add p h' hm'
  exact ⟨i, e, (show j = 0 from hj) ▸ he⟩

omit [NeZero s] in

private lemma additive_of_invDeriv_constant (f : WP I s K)
    (h : ∀ m ≠ 0, invDeriv p m f = C (f.coeff m))
    {L : Type} [Field L] [Algebra K L] (x y : I → W p s L) :
    let g := f - C (constantCoeff f)
    waeval (x + y) g = waeval x g + waeval y g := by
  suffices waeval (x + y) f - waeval (x + 0) f =
      waeval (0 + y) f - waeval (0 + 0 : I → W p s L) f by
    rw [add_zero, zero_add, zero_add, waeval_zero] at this
    simp only [map_sub, waeval_C]
    rw [sub_eq_iff_eq_add.mp this, add_comm]
    abel
  simp only [waeval_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m = 0
  · subst m
    simp
  · rw [h m hm, waeval_C, waeval_C]

private lemma exists_wlower :
    ∃ a : Action (I × Fin s) K, ∀ i, a (X i) = invDeriv p (tests p i) := by
  refine Action.exists_of_commute _ fun i j => LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, invDeriv_comm]

variable (p) in

def wlower : Action (I × Fin s) K := (exists_wlower (p := p)).choose

variable (p) in
lemma wlower_X (i : I × Fin s) :
    wlower (K := K) p (X i) = invDeriv p (tests p i) :=
  (exists_wlower (p := p)).choose_spec i

lemma shift_wlower (z : I → W p s K) (u f : WP I s K) :
    shift z (wlower p u f) = wlower p u (shift z f) := by
  apply Action.commutes_with _ (shift z).toLinearMap _ u f
  intro i g; rw [wlower_X]; exact shift_invDeriv ..

variable (p) in
lemma invDeriv_wlower (m : I × Fin s →₀ ℕ) (u f : WP I s K) :
    invDeriv p m (wlower p u f) = wlower p u (invDeriv p m f) := by
  apply Action.commutes_with
  intro i g; rw [wlower_X]; exact invDeriv_comm ..

variable (p) in
lemma coeff_wlower (m : I × Fin s →₀ ℕ) (u f : WP I s K) :
    (wlower p u f).coeff m = (wlower p).pair u (invDeriv p m f) := by
  rw [← constantCoeff_invDeriv p, invDeriv_wlower, Action.pair_apply]

variable (p)

omit [NeZero s] in
lemma slot_weight_ge_one {m : I × Fin s →₀ ℕ} (hm : m ≠ 0) :
    1 ≤ Finsupp.weight (wt p) m := by
  refine le_trans (b := Finsupp.weight (1 : I × Fin s → ℝ) m) ?_
    (Witt.weight_mono (one_le_wt p) m)
  rw [Witt.weight_one]
  have : 1 ≤ m.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp hm)
  exact_mod_cast this

omit [Fact p.Prime] in
lemma wt_tests (i : I × Fin s) : Finsupp.weight (wt p) (tests p i) = wt p i := by
  simp [tests, wt, Finsupp.weight_single]

lemma wlower_scaled (v : I → ℝ) :
    (wlower (s := s) (K := K) p).Lowers (scaledWt p v) := by
  intro i g d hg
  rw [wlower_X]
  simpa [tests, Finsupp.weight_single, scaledWt, wt, mul_comm] using
    Homog.invDeriv_scaled hg (tests p i)

lemma wlower_lowers :
    (wlower (I := I) (s := s) (K := K) p).Lowers (wt p) := by
  have e : scaledWt p (1 : I → ℝ) (s := s) = wt p := funext fun i => one_mul _
  rw [← e]
  exact wlower_scaled p 1

variable [CharP K p]

lemma wlower_kernel [Finite I] {d : ℝ} (hd : d < (p : ℝ) ^ s)
    (g : WP I s K) (hg : Deg (wt p) d g)
    (h : ∀ i, wlower p (X i) g = 0) : g = C (constantCoeff g) := by
  classical
  induction d using weight_induction generalizing g with
  | neg e he =>
    rw [((Low.any (wt_nonneg p)).high he).eq_zero hg]
    simp
  | step e _ ih =>
    have hi (m : I × Fin s →₀ ℕ) (hm : m ≠ 0) : invDeriv p m g = C (g.coeff m) := by
      rw [← constantCoeff_invDeriv p]
      refine ih (e - Finsupp.weight (wt p) m) (sub_le_sub_left (slot_weight_ge_one p hm) e)
        ((sub_le_self e (Witt.weight_nonneg (wt_nonneg p) m)).trans_lt hd) _
        (Deg.invDeriv hg m) (fun i => ?_)
      rw [← invDeriv_wlower, h i, map_zero]
    ext m
    by_cases hm : m = 0
    · simp [hm, ← constantCoeff_eq]
    rw [coeff_C, ite_eq_right (Ne.symm hm)]
    by_contra h0
    have hm' : m ∈ (g - C (constantCoeff g)).support := by
      simpa [mem_support_iff, coeff_C, Ne.symm hm] using h0
    obtain ⟨i, n, rfl⟩ := additive_monomials (p := p) _ (additive_of_invDeriv_constant g hi) hm'
    have hn : n < s := (pow_lt_pow_iff_right₀ (show 1 < (p : ℝ) from by
      exact_mod_cast (Fact.out (p := p.Prime)).one_lt)).mp (by
        simpa [wt, Finsupp.weight_single] using (hg _ (mem_support_iff.mpr h0)).trans_lt hd)
    apply h0
    change g.coeff (tests p (i, ⟨n, hn⟩)) = _
    rw [← constantCoeff_invDeriv p, ← wlower_X, h, map_zero]

lemma wlower_perfect [Finite I] {d : ℝ} (hd : d < (p : ℝ) ^ s) :
    PerfectOn (wlower (I := I) (s := s) (K := K) p).pair (through K (wt p) d) :=
  (wlower_lowers p).perfect (one_le_wt p) fun g hg h0 h => by
    rw [wlower_kernel p hd g hg h, h0, map_zero]

end OAI.NumberTheory.ABC.Polar
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Polar.DualPush
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {I J : Type} {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

variable (p)

 def additive (i : I × Fin s) : WP I s K :=
  X (i.1, 0) ^ (p ^ i.2.val)

lemma tests_injective : Function.Injective (tests (I := I) (s := s) p) := by
  intro i j h
  have hw : wt p i = wt p j := by rw [← wt_tests, ← wt_tests, h]
  have e : i.2.val = j.2.val := (pow_right_strictMono₀ (show 1 < (p : ℝ) from by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt)).injective hw
  refine Prod.ext (by_contradiction fun he => ?_) (Fin.ext e)
  have := DFunLike.congr_fun h (i.1, 0)
  simp [tests, ne_comm.mp he, (Fact.out (p := p.Prime)).ne_zero] at this

lemma coeff_tests_additive (i j : I × Fin s) [Decidable (i = j)] :
    (additive (K := K) p i).coeff (tests p j) = if i = j then 1 else 0 := by
  classical
  rw [additive, MvPolynomial.coeff, coeff_X_pow]
  exact if_congr ((tests_injective p).eq_iff) rfl rfl

lemma pair_unit (u : WP I s K) : (wlower p).pair u 1 = constantCoeff u := by
  classical
  induction u using MvPolynomial.induction_on with
  | C r => rw [Action.pair_apply, Action.C_apply, ← C_mul', mul_one]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | mul_X u i _ =>
    have : wlower p (X i) (1 : WP I s K) = 0 := by
      rw [wlower_X, ← C_1, invDeriv_C, ite_eq_right (Ne.symm (tests_ne_zero i))]
    rw [Action.pair_mul, this]
    simp

variable [CharP K p]

lemma wlower_X_additive (i j : I × Fin s) [Decidable (i = j)] :
    wlower p (X j) (additive (K := K) p i) = if i = j then 1 else 0 := by
  classical
  rw [wlower_X, ← waeval_wx (p := p) (invDeriv p _ _), waeval_invDeriv, additive]
  rw [map_pow, waeval_X, ← W.base_apply, map_add, W.base_map, base_wx, base_wx, add_pow_char_pow,
       ← C_pow, coeff_add_apply, coeff_C_apply,
      ite_eq_right (Ne.symm (tests_ne_zero j)), zero_add,
      MvPolynomial.coeff, coeff_X_pow]
  exact if_congr ((tests_injective p).eq_iff) rfl rfl

lemma pair_additive (u : WP I s K) (i : I × Fin s) :
    (wlower p).pair u (additive p i) = u.coeff (Finsupp.single i 1) := by
  classical
  induction u using MvPolynomial.induction_on with
  | C r =>
    rw [Action.pair_apply, Action.C_apply, ← C_mul']
    simp [additive, (Fact.out (p := p.Prime)).ne_zero]
    simp [eq_comm]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, coeff_add_apply, h₁, h₂]
  | mul_X u j _ =>
    rw [Action.pair_mul, wlower_X_additive, MvPolynomial.coeff, coeff_mul_X']
    by_cases h : i = j
    · subst j; simp [pair_unit, ← constantCoeff_eq]
    · simp [h, Ne.symm h]

variable [Fintype I] [Fintype J]

omit [Fintype I] in
lemma pull_additive (A : I → J → ℤ) (i : I × Fin s) :
    pull p A (additive (K := K) p i) =
      ∑ j, C (A i.1 j : K) * additive p (j, i.2) := by
  rw [additive, pull, map_pow, waeval_X, ← W.base_apply, map_encode, encode_apply, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, base_wx, map_intCast, ← iterateFrobenius_def, map_intCast]
  rfl

variable (A : I → J → ℤ)

def image (j : J × Fin s) : WP I s K :=
  have h : wt p j < (p : ℝ) ^ s := pow_lt_pow_right₀ (by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt) j.2.isLt
  (wlower_perfect p h).flip.response ((lcoeff K (tests p j)).comp (pull p A).toLinearMap)

lemma pair_image (j : J × Fin s) (f : WP I s K) :
    (wlower p).pair (image p A j) f = (pull p A f).coeff (tests p j) := by
  refine (wlower_lowers p).graded.flip.apply_response_all _ _ (fun m hm => ?_) f
  change (pull p A _).coeff _ = 0
  exact (pull_homog A (Homog.monomial rfl)).coeff_eq_zero (by rw [wt_tests]; exact hm.ne)

lemma image_homog (j : J × Fin s) :
    Homog (wt p) (wt p j) (image (K := K) p A j) := by
  have h : wt p j < (p : ℝ) ^ s := pow_lt_pow_right₀ (by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt) j.2.isLt
  intro m hm
  obtain ⟨n, -, e, hn⟩ :=
    (wlower_lowers p).graded.flip.detect_support (wlower_perfect p h).flip
      ((wlower_perfect p h).flip.mem_response _) hm
  change (wlower p).pair (image (K := K) p A j) (monomial n 1) ≠ 0 at hn
  rw [pair_image] at hn
  rw [← e, ← wt_tests]
  exact (pull_homog A (Homog.monomial rfl) _ (mem_support_iff.mpr hn)).symm

lemma image_coeff (i : I) (j : J) (h : Fin s) :
    (image p A (j, h)).coeff (Finsupp.single (i, h) 1) = (A i j : K) := by
  classical
  rw [← pair_additive p, pair_image, pull_additive, coeff_sum_apply]
  simp only [coeff_C_mul_apply, coeff_tests_additive]
  simp

lemma chain_image (j : J × Fin s) (f : WP I s K) :
    pull p A (wlower p (image p A j) f) = wlower p (X j) (pull p A f) := by
  classical
  rw [wlower_X, invDeriv_pull]
  apply congrArg
  ext m
  change coeff m _ = coeff m _
  rw [coeff_wlower, pair_image, coeff_sum_apply]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq', mem_invSupport_iff]
  split <;> rename_i hm
  · rfl
  simp [not_not.mp hm]

lemma chain_poly (u : WP J s K) (f : WP I s K) :
    pull p A (wlower p (aeval (image p A) u) f) = wlower p u (pull p A f) := by
  refine intertwine ((wlower p).comp (aeval (image p A))) (wlower p)
    (pull p A).toLinearMap ?_ u f
  intro i g
  rw [AlgHom.comp_apply, aeval_X]
  exact chain_image ..

lemma pair_pull (u : WP J s K) (f : WP I s K) :
    (wlower p).pair u (pull p A f) = (wlower p).pair (aeval (image p A) u) f := by
  rw [Action.pair_apply, ← chain_poly, constantCoeff_pull, Action.pair_apply]

end OAI.NumberTheory.ABC.Polar
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Polar.Retraction
section
section
noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar

structure Retraction {I J K : Type*} [CommSemiring K]
    (wI : I → ℕ) (wJ : J → ℕ) (E : J → MvPolynomial I K) (D : ℕ) (cap : I → ℕ) where
  L : MvPolynomial I K →ₗ[K] MvPolynomial J K
  one : L 1 = 1
  homog {g : MvPolynomial I K} {d : ℕ} (hg : IsWeightedHomogeneous wI g d) :
    IsWeightedHomogeneous wJ (L g) d
  intertwines (j : J) {g : MvPolynomial I K} {d : ℕ} (hg : IsWeightedHomogeneous wI g d)
      (hD : wJ j + d ≤ D) :
    L (E j * g) = X j * L g
  kill (i : I) (g : MvPolynomial I K) : L (X i ^ cap i * g) = 0

def linForm {I J K : Type*} [Fintype I] [CommSemiring K]
    (A : I → J → K) (j : J) : MvPolynomial I K :=
  ∑ i, A i j • X i

abbrev LineRetraction {I J K : Type*} [Fintype I] [CommSemiring K]
    (A : I → J → K) (d q : ℕ) :=
  Retraction (fun _ => 1) (fun _ => 1) (linForm A) d (fun _ => q)

def genWeight {I : Type*} {s : ℕ} (p : ℕ) (x : I × Fin s) : ℕ := p ^ x.2.val

def genCap {I : Type*} {s : ℕ} (p q : ℕ) (x : I × Fin s) : ℕ :=
  q * p ^ (s - 1 - x.2.val)

abbrev TriRetraction {I J : Type*} {p s : ℕ}
    (E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)) (D q : ℕ) :=
  Retraction (genWeight p) (genWeight p) E D (genCap p q)

def TriRetractionStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {p s d q D : ℕ} [Fact p.Prime]
    {A : I → J → ZMod p} {b : J → I → ZMod p}
    {E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)},
  (∀ j l, ∑ i, b j i * A i l = if j = l then 1 else 0) →
  (∀ x, IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x)) →
  (∀ i j h, (E (j, h)).coeff (Finsupp.single (i, h) 1) = A i j) →
  LineRetraction A d q →
  D / (p ^ (s - 1)) ≤ d →
  Nonempty (TriRetraction E D q)

end OAI.NumberTheory.ABC.Polar
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Polar.RetractionAPI
section
section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar
variable {I J : Type*}

namespace Retraction
variable {K : Type*} [CommSemiring K]
  {wI : I → ℕ} {wJ : J → ℕ} {E : J → MvPolynomial I K}
  {D : ℕ} {cap : I → ℕ} (r : Retraction wI wJ E D cap)

lemma aeval_mul (hE : ∀ j, IsWeightedHomogeneous wI (E j) (wJ j))
    {f : MvPolynomial J K} {g : MvPolynomial I K} {m n : ℕ}
    (hf : IsWeightedHomogeneous wJ f m) (hg : IsWeightedHomogeneous wI g n)
    (hD : m + n ≤ D) :
    r.L (aeval E f * g) = f * r.L g := by
  induction hf using Homogeneous.induction_on_C_add_X with
  | zero => simp
  | C => rw [aeval_C, algebraMap_eq, C_mul', C_mul', map_smul]
  | add _ _ _ _ _ hp hq => rw [map_add, add_mul, add_mul, map_add, hp hD, hq hD]
  | mul_X _ _ i hp ih =>
    rw [mul_comm _ (X i), map_mul (aeval E), aeval_X, mul_assoc,
      r.intertwines i ((Homogeneous.aeval hp hE).mul hg) (by omega), ih (by omega), mul_assoc]

lemma kill_support {g : MvPolynomial I K}
    (hg : ∀ d ∈ g.support, ∃ i, cap i ≤ d i) :
    r.L g = 0 := by
  rw [g.as_sum, map_sum]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨i, hi⟩ := hg d hd
  rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi), monomial_add_single,
    mul_comm, r.kill]

end Retraction

lemma TriRetraction.kill_channel {p s D q : ℕ}
    {E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)}
    (r : TriRetraction E D q) (i : I)
    {g : MvPolynomial (I × Fin s) (ZMod p)}
    (hg : ∀ d ∈ g.support, s * q * p ^ (s - 1) < ∑ h : Fin s, d (i, h) * p ^ h.val) :
    r.L g = 0 := by
  apply r.kill_support
  intro d hd
  by_contra! h
  apply (hg d hd).not_ge
  calc
    _ ≤ ∑ _ : Fin s, q * p ^ (s - 1) := Finset.sum_le_sum fun a _ => by
        calc
          _ ≤ genCap p q (i, a) * p ^ a.val := Nat.mul_le_mul_right _ (h _).le
          _ = q * p ^ (s - 1) := by
            unfold genCap
            rw [mul_assoc, ← pow_add]
            exact congrArg (fun k => q * p ^ k) (Nat.sub_add_cancel (by omega))
    _ = _ := by simp [mul_assoc]

end OAI.NumberTheory.ABC.Polar
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Polar.DualTransfer
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} {I J : Type}

lemma weight_wt (m : I × Fin s →₀ ℕ) :
    Finsupp.weight (wt p) m = (Finsupp.weight (genWeight p) m : ℝ) := by
  have : wt (σ := I) (s := s) p = fun i => (genWeight p i : ℝ) := by
    ext; simp [wt, genWeight]
  rw [this, Witt.weight_natCast]

lemma homog_wt_iff {K : Type*} [Field K] {g : WP I s K} {n : ℕ} :
    Homog (wt p) n g ↔ IsWeightedHomogeneous (genWeight p) g n := by
  simp [Homog, OnSupp, weight_wt, mem_support_iff, IsWeightedHomogeneous]

variable [Fintype I] [Fintype J] [Fact p.Prime] [NeZero s]

lemma image_isWeightedHomogeneous (A : I → J → ℤ) (j : J × Fin s) :
    IsWeightedHomogeneous (genWeight p) (image (K := ZMod p) p A j) (genWeight p j) := by
  apply homog_wt_iff.mp; simpa [genWeight, wt] using image_homog p A j

variable {A : I → J → ℤ} {D q : ℕ}
    (r : TriRetraction (s := s) (image (K := ZMod p) (s := s) p A) D q)
    (hD : (D : ℝ) < (p : ℝ) ^ s)

def transfer : WP J s (ZMod p) →ₗ[ZMod p] WP I s (ZMod p) :=
  (wlower_perfect p hD).response.comp
    (r.L.dualMap.comp (wlower p).pair.flip)

lemma transfer_deg (g : WP J s (ZMod p)) : Deg (wt p) D (transfer r hD g) :=
  (wlower_perfect p hD).mem_response _

lemma pair_transfer (g : WP J s (ZMod p)) {u : WP I s (ZMod p)} (hu : Deg (wt p) D u) :
    (wlower p).pair u (transfer r hD g) = (wlower p).pair (r.L u) g :=
  (wlower_perfect p hD).apply_response _ hu

lemma ret_monomial_homog (m : I × Fin s →₀ ℕ) :
    Homog (wt p) (Finsupp.weight (wt p) m) (r.L (monomial m 1)) := by
  rw [weight_wt, homog_wt_iff]
  exact r.homog (isWeightedHomogeneous_monomial _ _ _ rfl)

lemma support_transfer (g : WP J s (ZMod p)) {m}
    (hm : m ∈ (transfer r hD g).support) :
    ∃ n ∈ g.support, Finsupp.weight (wt p) n = Finsupp.weight (wt p) m := by
  obtain ⟨m', hm', e, hn⟩ :=
    (wlower_lowers p).graded.detect_support (wlower_perfect p hD) (transfer_deg r hD g) hm
  rw [pair_transfer _ _ _ (Deg.monomial hm')] at hn
  obtain ⟨k, hk, n, hn', e'⟩ := (wlower_lowers p).graded.detect_overlap hn
  exact ⟨n, hn', by rw [← e', ret_monomial_homog r m' _ hk, e]⟩

lemma transfer_one : transfer r hD 1 = 1 := by
  classical
  ext m
  by_cases hm : m = 0
  · subst m
    rw [← constantCoeff_eq, ← (wlower p).pair_one,
      pair_transfer r hD _ (Deg.one (Nat.cast_nonneg D)), r.one, Action.pair_one]
    simp
  rw [coeff_one, ite_eq_right (Ne.symm hm)]
  by_contra h
  obtain ⟨n, hn, e⟩ := support_transfer r hD 1 (mem_support_iff.mpr h)
  simp only [support_one, Finset.mem_singleton] at hn
  exact (slot_weight_ge_one p hm).not_gt (by rw [← e, hn, map_zero]; exact zero_lt_one)

lemma transfer_axis [DecidableEq I] (g : WP J s (ZMod p)) (i : I) :
    Deg (fun x => if x.1 = i then wt p x else 0)
      ((s : ℝ) * q * (p : ℝ) ^ (s - 1)) (transfer r hD g) := by
  intro m hm
  let v (j : I) : ℝ := if j = i then 1 else 0
  obtain ⟨m', hm', e, hn⟩ :=
    (wlower_scaled p v).graded.detect_support (wlower_perfect p hD) (transfer_deg r hD g) hm
  have ec : Finsupp.weight (scaledWt p v) m' =
      (↑(∑ h : Fin s, m' (i, h) * p ^ h.val) : ℝ) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype]
    · rw [Fintype.sum_prod_type]
      simp [scaledWt, v, wt]
    · simp
  rw [pair_transfer _ _ _ (Deg.monomial hm')] at hn
  rw [show (fun x : I × Fin s => if x.1 = i then wt p x else 0) =
    scaledWt p v from funext fun x => by simp [scaledWt, v], ← e, ec]
  suffices (∑ h : Fin s, m' (i, h) * p ^ h.val) ≤ s * q * p ^ (s - 1) by exact_mod_cast this
  by_contra! h
  exact hn (by
    rw [r.kill_channel i]
    · simp
    · simpa using h)

lemma pull_wlower_transfer {g : WP J s (ZMod p)} (hg : Deg (wt p) D g)
    {m : ℕ} {u : WP I s (ZMod p)} (hu : IsWeightedHomogeneous (genWeight p) u m) :
    pull p A (wlower p u (transfer r hD g)) = wlower p (r.L u) g := by
  refine (wlower_perfect p hD).ext_monomial
    (pull_deg A ((wlower_lowers p).deg' (wt_nonneg p) _ (transfer_deg r hD g)))
    ((wlower_lowers p).deg' (wt_nonneg p) _ hg) ?_
  intro d _
  rw [pair_pull, ← Action.pair_mul, ← Action.pair_mul]
  let n := Finsupp.weight (genWeight p) d
  have hv : IsWeightedHomogeneous (genWeight p) (monomial d (1 : ZMod p)) n :=
    isWeightedHomogeneous_monomial _ _ _ rfl
  have h₁ := homog_wt_iff.mpr ((Homogeneous.aeval hv (image_isWeightedHomogeneous A)).mul hu)
  rcases le_or_gt (n + m) D with h | h
  · rw [pair_transfer r hD _ (h₁.deg.mono (by exact_mod_cast h)),
        r.aeval_mul (image_isWeightedHomogeneous A) hv hu h]
  · have h₂ := homog_wt_iff.mpr (hv.mul (r.homog hu))
    rw [(wlower_lowers p).graded.zero_of_deg_lt h₁ (transfer_deg r hD g) (by exact_mod_cast h),
        (wlower_lowers p).graded.zero_of_deg_lt h₂ hg (by exact_mod_cast h)]

lemma pull_transfer {g : WP J s (ZMod p)} (hg : Deg (wt p) D g) :
    pull p A (transfer r hD g) = g := by
  simpa [r.one] using pull_wlower_transfer r hD hg (isWeightedHomogeneous_one _ _)

lemma shift_transfer {g : WP J s (ZMod p)} (hg : Deg (wt p) D g)
    (z : J → W p s (ZMod p)) :
    shift (encode A z) (transfer r hD g) = transfer r hD (shift z g) := by
  refine (wlower_perfect p hD).ext_monomial (Deg.shift (transfer_deg r hD g) _)
    (transfer_deg r hD _) ?_
  intro m hm
  rw [pair_transfer r hD _ (Deg.monomial hm), Action.pair_apply, Action.pair_apply,
    ← shift_wlower, ← shift_wlower, constantCoeff_shift, constantCoeff_shift,
    ← waeval_pull, pull_wlower_transfer r hD hg (isWeightedHomogeneous_monomial _ _ _ rfl)]

lemma jet_transfer {f g : WP J s (ZMod p)} (hf : Deg (wt p) D f) (hg : Deg (wt p) D g)
    {z : J → W p s (ZMod p)} {b : ℝ}
    (h : Jet z b f g) :
    Jet (encode A z) b (transfer r hD f) (transfer r hD g) := by
  rw [Jet, ← map_sub, shift_transfer r hD (hf.sub hg)]
  intro m hm
  obtain ⟨n, hn, e⟩ := support_transfer r hD _ hm
  exact (h _ hn).trans_eq e

end OAI.NumberTheory.ABC.Polar
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Polar.RetractionExtend
section
section
noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar.OpExtension
variable {I Ω K : Type*} [CommSemiring K]



open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight tmul_mul_tmul)
variable (ι : I → Ω) (L : MvPolynomial I K →ₗ[K] MvPolynomial Ω K)

private def separate : (MvPolynomial Ω K) →ₐ[K] (MvPolynomial I K) ⊗[K] (MvPolynomial Ω K) :=
  aeval (Function.extend ι (fun i => includeLeft (S := K) (X i)) (fun j => includeRight (X j)))

private lemma separate_rename (hι : Function.Injective ι) (g : (MvPolynomial I K)) :
    separate (K := K) ι (rename ι g) = g ⊗ₜ[K] (1 : (MvPolynomial Ω K)) := by
  have : (separate (K := K) ι).comp (rename ι) = includeLeft := by
    ext i : 1
    rw [AlgHom.comp_apply, rename_X, separate, aeval_X, hι.extend_apply]
  exact DFunLike.congr_fun this g

private lemma separate_outside {h : (MvPolynomial Ω K)} (hh : h ∈ supported K (Set.range ι)ᶜ) :
    separate (K := K) ι h = (1 : (MvPolynomial I K)) ⊗ₜ[K] h := by
  let e := rename (R := K) (Subtype.val : ↥((Set.range ι)ᶜ) → Ω)
  have : (separate ι).comp e = includeRight.comp e := by
    ext j : 1
    dsimp [e]
    rw [rename_X, separate, aeval_X, Function.extend_apply' _ _ _ j.property]
    rfl
  rw [supported_eq_range_rename] at hh
  obtain ⟨g, rfl⟩ := hh
  exact DFunLike.congr_fun this g

def extend (ι : I → Ω) (L : (MvPolynomial I K) →ₗ[K] (MvPolynomial Ω K)) : (MvPolynomial Ω K) →ₗ[K] (MvPolynomial Ω K) :=
  TensorProduct.lift ((LinearMap.mul K (MvPolynomial Ω K)).comp L) ∘ₗ (separate ι).toLinearMap

lemma extend_rename_mul (hι : Function.Injective ι) (g : (MvPolynomial I K))
    {h : (MvPolynomial Ω K)} (hh : h ∈ supported K (Set.range ι)ᶜ) :
    extend ι L (rename ι g * h) = L g * h := by
  rw [extend, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul (separate ι), separate_rename ι hι, separate_outside ι hh,
    tmul_mul_tmul, mul_one, one_mul, TensorProduct.lift.tmul]
  rfl

lemma extend_one (hι : Function.Injective ι) (hL : L 1 = 1) :
    extend ι L 1 = 1 := by
  simpa only [map_one, hL, mul_one] using extend_rename_mul ι L hι 1 (one_mem _)

lemma extend_mul_outside {h : (MvPolynomial Ω K)} (hh : h ∈ supported K (Set.range ι)ᶜ) (f : (MvPolynomial Ω K)) :
    extend ι L (h * f) = h * extend ι L f := by
  simp only [extend, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul (separate ι), separate_outside ι hh]
  induction separate (K := K) ι f with
  | add _ _ ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
  | tmul g q =>
    rw [tmul_mul_tmul, one_mul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact mul_left_comm (L g) h q

lemma extend_kill (hι : Function.Injective ι) {x : (MvPolynomial I K)}
    (hL : ∀ g, L (x * g) = 0) (f : (MvPolynomial Ω K)) :
    extend ι L (rename ι x * f) = 0 := by
  simp only [extend, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul (separate ι), separate_rename ι hι]
  induction separate (K := K) ι f with
  | add _ _ ha hb => rw [mul_add, map_add, ha, hb, add_zero]
  | tmul g q =>
    rw [tmul_mul_tmul, TensorProduct.lift.tmul]
    change L (x * g) * _ = _
    rw [hL, zero_mul]

variable {w : Ω → ℕ} {wi : I → ℕ} {s : ℕ}

private lemma separate_induction (hscale : ∀ i, w (ι i) = s * wi i)
    (P : (MvPolynomial Ω K) → ℕ → Prop)
    (zero : ∀ n, P 0 n)
    (add : ∀ f g n, P f n → P g n → P (f + g) n)
    (mul : ∀ (g : (MvPolynomial I K)) a (h : (MvPolynomial Ω K)) b, IsWeightedHomogeneous wi g a →
      IsWeightedHomogeneous w h b → h ∈ supported K (Set.range ι)ᶜ →
      P (rename ι g * h) (s * a + b))
    {f : (MvPolynomial Ω K)} {n : ℕ} (hf : IsWeightedHomogeneous w f n) :
    P f n := by
  suffices ∀ (g : (MvPolynomial I K)) a (h : (MvPolynomial Ω K)) b, IsWeightedHomogeneous wi g a →
      IsWeightedHomogeneous w h b → h ∈ supported K (Set.range ι)ᶜ →
      P (f * (rename ι g * h)) (n + (s * a + b)) from by
    simpa using this 1 0 1 0 (isWeightedHomogeneous_one K wi)
      (isWeightedHomogeneous_one K w) (one_mem _)
  induction hf using Homogeneous.induction_on_C_add_X with
  | zero => intros; rw [zero_mul]; exact zero _
  | add _ _ _ _ _ hp hq =>
    intro g a h b hg hh hs
    rw [add_mul]
    exact add _ _ _ (hp _ _ _ _ hg hh hs) (hq _ _ _ _ hg hh hs)
  | C k =>
    intro g a h b hg hh hs
    simpa only [map_mul, rename_C, mul_assoc, zero_add] using
      mul _ _ _ _ (hg.C_mul k) hh hs
  | mul_X _ _ x _ hp =>
    intro g a h b hg hh hs
    rw [mul_assoc, add_assoc]
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨i, rfl⟩ := hx
      rw [hscale, ← add_assoc (s * _), ← mul_add, ← rename_X (f := ι) i,
        ← mul_assoc (rename ι (X i)), ← map_mul]
      exact hp _ _ _ _ ((isWeightedHomogeneous_X ..).mul hg) hh hs
    · have hm : X x ∈ supported K (Set.range ι)ᶜ :=
        Algebra.subset_adjoin ⟨_, hx, rfl⟩
      rw [mul_left_comm (X x), add_left_comm (w x)]
      exact hp _ _ _ _ hg ((isWeightedHomogeneous_X ..).mul hh) (mul_mem hm hs)

lemma extend_homog (hι : Function.Injective ι)
    (hscale : ∀ i, w (ι i) = s * wi i)
    (hL : ∀ {g a}, IsWeightedHomogeneous wi g a → IsWeightedHomogeneous w (L g) (s * a))
    {f : (MvPolynomial Ω K)} {n : ℕ} (hf : IsWeightedHomogeneous w f n) :
    IsWeightedHomogeneous w (extend ι L f) n := by
  refine separate_induction ι hscale
    (fun f n => IsWeightedHomogeneous w (extend ι L f) n) ?_ ?_ ?_ hf
  · intro; rw [map_zero]; exact isWeightedHomogeneous_zero ..
  · intro _ _ _ hp hq; rw [map_add]; exact hp.add hq
  · intro _ _ _ _ hg hh hs
    rw [extend_rename_mul ι L hι _ hs]
    exact (hL hg).mul hh

lemma extend_intertwines (hι : Function.Injective ι)
    (hscale : ∀ i, w (ι i) = s * wi i)
    {x : (MvPolynomial I K)} {y : (MvPolynomial Ω K)} {f : (MvPolynomial Ω K)} {n : ℕ} (hf : IsWeightedHomogeneous w f n)
    (hL : ∀ {g a}, IsWeightedHomogeneous wi g a → s * a ≤ n → L (x * g) = y * L g) :
    extend ι L (rename ι x * f) = y * extend ι L f := by
  refine separate_induction ι hscale
    (fun f m => m ≤ n → extend ι L (rename ι x * f) = y * extend ι L f)
    ?_ ?_ ?_ hf le_rfl
  · simp
  · intro _ _ _ hp hq hm
    rw [mul_add, map_add, hp hm, hq hm, map_add, mul_add]
  · intro _ _ _ _ hg _ hs hm
    rw [← mul_assoc, ← map_mul, extend_rename_mul ι L hι _ hs,
      extend_rename_mul ι L hι _ hs, hL hg (by omega), mul_assoc]

end OAI.NumberTheory.ABC.Polar.OpExtension
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Polar.RetractionDigit
section
section
noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar.Digit

variable {I J K : Type*} [CommSemiring K]

private def lo (t : ℕ) (d : I →₀ ℕ) : I →₀ ℕ :=
  d.mapRange (· % t) (Nat.zero_mod t)

private def hi (t : ℕ) (d : I →₀ ℕ) : I →₀ ℕ :=
  d.mapRange (· / t) (Nat.zero_div t)

private lemma split {t : ℕ} (ht : 0 < t) (d : I →₀ ℕ) :
    ∃ l h, (∀ i, l i < t) ∧ d = l + t • h :=
  ⟨lo t d, hi t d, fun _ => Nat.mod_lt _ ht, by
    ext i; simp [lo, hi, Nat.mod_add_div]⟩

variable (t : ℕ) (u : I → MvPolynomial J K)
  (L : MvPolynomial I K →ₗ[K] MvPolynomial J K)

def splice : MvPolynomial I K →ₗ[K] MvPolynomial J K :=
  (basisMonomials I K).constr K fun d =>
    aeval u (monomial (lo t d) (1 : K)) * expand t (L (monomial (hi t d) 1))

variable {t}

private lemma splice_monomial_one (ht : 0 < t) {l : I →₀ ℕ} (hl : ∀ i, l i < t) (h : I →₀ ℕ) :
    splice t u L (monomial (l + t • h) 1) =
      aeval u (monomial l (1 : K)) * expand t (L (monomial h 1)) := by
  have hlo : lo t (l + t • h) = l := by
    ext; simp [lo, Nat.mod_eq_of_lt (hl _)]
  have hhi : hi t (l + t • h) = h := by
    ext; simp [hi, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt (hl _)]
  rw [show monomial (l + t • h) (1 : K) = basisMonomials I K (l + t • h)
    by rw [coe_basisMonomials]]
  rw [splice, Module.Basis.constr_basis, hlo, hhi]

private lemma splice_monomial (ht : 0 < t) {l : I →₀ ℕ} (hl : ∀ i, l i < t)
    (h : I →₀ ℕ) (c : K) :
    splice t u L (monomial (l + t • h) c) =
      aeval u (monomial l (1 : K)) * expand t (L (monomial h c)) := by
  have hscale (d : I →₀ ℕ) : monomial d c = c • monomial d (1 : K) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hscale, map_smul, splice_monomial_one u L ht hl,
    hscale h, map_smul, map_smul, mul_smul_comm]

lemma splice_mul_expand (ht : 0 < t) {l : I →₀ ℕ} (hl : ∀ i, l i < t)
    (g : MvPolynomial I K) :
    splice t u L (monomial l 1 * expand t g) =
      aeval u (monomial l (1 : K)) * expand t (L g) := by
  induction g using MvPolynomial.induction_on' with
  | monomial h c =>
    rw [expand_monomial, monomial_mul_monomial, one_mul, splice_monomial u L ht hl]
  | add _ _ ha hb => simp only [map_add, mul_add, ha, hb]

lemma splice_one (ht : 0 < t) (hL : L 1 = 1) :
    splice t u L 1 = 1 := by
  have h0 : monomial (0 : I →₀ ℕ) (1 : K) = 1 := rfl
  simpa only [h0, hL, map_one, one_mul] using
    splice_mul_expand u L ht (l := 0) (fun _ => ht) 1

private lemma monomial_split (l h : I →₀ ℕ) (c : K) :
    monomial (l + t • h) c = monomial l 1 * expand t (monomial h c) := by
  rw [expand_monomial, monomial_mul_monomial, one_mul]

lemma splice_kill (ht : 0 < t) {f : MvPolynomial I K}
    (hL : ∀ g, L (f * g) = 0) (g : MvPolynomial I K) :
    splice t u L (expand t f * g) = 0 := by
  induction g using MvPolynomial.induction_on' with
  | add _ _ ha hb => rw [mul_add, map_add, ha, hb, add_zero]
  | monomial d c =>
    obtain ⟨l, h, hl, rfl⟩ := split ht d
    rw [monomial_split, mul_left_comm, ← map_mul (expand t),
      splice_mul_expand u L ht hl, hL, map_zero, mul_zero]

variable {wI : I → ℕ} {wJ : J → ℕ}

private lemma expand_homog {g : MvPolynomial I K} {a : ℕ}
    (hg : IsWeightedHomogeneous wI g a) :
    IsWeightedHomogeneous wI (expand t g) (t * a) := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial d r hd =>
    rw [expand_monomial]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [map_nsmul, hd, smul_eq_mul])

lemma splice_homog (ht : 0 < t) (hu : ∀ i, IsWeightedHomogeneous wJ (u i) (wI i))
    (hL : ∀ {f a}, IsWeightedHomogeneous wI f a → IsWeightedHomogeneous wJ (L f) a)
    {g : MvPolynomial I K} {b : ℕ} (hg : IsWeightedHomogeneous wI g b) :
    IsWeightedHomogeneous wJ (splice t u L g) b := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial d r hd =>
    obtain ⟨l, h, hl, rfl⟩ := split ht d
    rw [splice_monomial u L ht hl, ← hd, map_add, map_nsmul, smul_eq_mul]
    exact (Homogeneous.aeval (isWeightedHomogeneous_monomial _ _ _ rfl) hu).mul
      (expand_homog (hL (isWeightedHomogeneous_monomial _ _ _ rfl)))

private lemma low_carry {l : I →₀ ℕ} (hl : ∀ i, l i < t) (i : I) :
    (∀ k, (l + Finsupp.single i 1 : I →₀ ℕ) k < t) ∨
      ∃ l' : I →₀ ℕ, (∀ k, l' k < t) ∧
        l + Finsupp.single i 1 = l' + Finsupp.single i t := by
  classical
  by_cases h : l i + 1 < t
  · left
    intro k
    by_cases hk : k = i
    · simpa [hk] using h
    · simpa [Finsupp.single_eq_of_ne hk] using hl k
  · right
    have h' : l i + 1 = t := by have := hl i; omega
    refine ⟨l.erase i, ?_, ?_⟩
    · intro k; rw [Finsupp.erase_apply]; split <;> have := hl k <;> omega
    · ext k
      by_cases hk : k = i
      · simp [hk, h']
      · simp [Finsupp.single_eq_of_ne hk, hk]

lemma splice_X_mul (ht : 0 < t) {i : I} {j : J} (hu : u i = X j) {D : ℕ}
    (hL : ∀ {f a}, IsWeightedHomogeneous wI f a → wI i + a ≤ D →
      L (X i * f) = X j * L f)
    {g : MvPolynomial I K} {b : ℕ} (hg : IsWeightedHomogeneous wI g b)
    (hb : (wI i + b) / t ≤ D) :
    splice t u L (X i * g) = X j * splice t u L g := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial d r hd =>
    obtain ⟨l, h, hl, rfl⟩ := split ht d
    have hX : X i * monomial l (1 : K) = monomial (l + Finsupp.single i 1) 1 := by
      rw [monomial_add_single, pow_one, mul_comm]
    rw [monomial_split, splice_mul_expand u L ht hl, ← mul_assoc, ← mul_assoc,
      ← hu, ← aeval_X (R := K) u i, ← map_mul (aeval u), hX]
    rcases low_carry hl i with hlow | ⟨l', hl', he⟩
    · exact splice_mul_expand u L ht hlow _
    · have hw : wI i + Finsupp.weight wI h ≤ D := by
        apply le_trans _ hb
        rw [Nat.le_div_iff_mul_le ht, mul_comm, mul_add, ← hd, map_add, map_nsmul,
          smul_eq_mul, ← add_assoc]
        have hw := congrArg (Finsupp.weight wI) he
        simp only [map_add, Finsupp.weight_single, smul_eq_mul] at hw
        omega
      rw [he, monomial_add_single, ← expand_X, mul_assoc, ← map_mul (expand t),
        splice_mul_expand u L ht hl',
        hL (isWeightedHomogeneous_monomial _ _ _ rfl) hw,
        map_mul (expand t), expand_X, expand_X,
        map_mul (aeval u), map_pow, aeval_X, hu, mul_assoc]

end OAI.NumberTheory.ABC.Polar.Digit
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Polar.RetractionDilate
section
noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar

variable {I J K : Type*} [Fintype I] [CommRing K]

lemma linForm_homog (A : I → J → K) (j : J) (w : ℕ) :
    IsWeightedHomogeneous (fun _ => w) (linForm A j) w :=
  IsWeightedHomogeneous.sum _ _ _ (fun _ _ => Homogeneous.smul (isWeightedHomogeneous_X ..) _)

namespace Split
open Sum

variable (A : I → J → K)

def π : MvPolynomial (I ⊕ J) K →ₐ[K] MvPolynomial I K :=
  aeval (Sum.elim X (linForm A))

lemma π_inr (j : J) : π A (X (inr j)) = linForm A j := by simp [π]

lemma π_inl (g : MvPolynomial I K) : π A (rename inl g) = g := by
  have : (π A).comp (rename inl) = .id _ _ := by ext; simp [π]
  exact DFunLike.congr_fun this g

lemma π_homog {w n : ℕ} {g : MvPolynomial (I ⊕ J) K}
    (hg : IsWeightedHomogeneous (fun _ => w) g n) :
    IsWeightedHomogeneous (fun _ => w) (π A g) n := by
  apply Homogeneous.aeval hg
  rintro (i | j)
  · exact isWeightedHomogeneous_X ..
  · exact linForm_homog ..

def error (j : J) : MvPolynomial (I ⊕ J) K :=
  X (inr j) - rename inl (linForm A j)

lemma π_error (j : J) : π A (error A j) = 0 := by rw [error, map_sub, π_inr, π_inl, sub_self]

variable [Fintype J] (b : J → I → K)

def ψ : MvPolynomial I K →ₐ[K] MvPolynomial (I ⊕ J) K :=
  aeval (fun i => X (inl i) + ∑ j, b j i • error A j)

lemma ψ_homog {w n : ℕ} {g : MvPolynomial I K}
    (hg : IsWeightedHomogeneous (fun _ => w) g n) :
    IsWeightedHomogeneous (fun _ => w) (ψ A b g) n := by
  apply Homogeneous.aeval hg
  intro i
  refine (isWeightedHomogeneous_X ..).add (IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_)
  exact Homogeneous.smul (Homogeneous.sub (isWeightedHomogeneous_X ..)
    (Homogeneous.rename (linForm_homog A j w) (fun _ => rfl))) _

lemma ψ_X (i : I) : ψ A b (X i) = X (inl i) + ∑ j, b j i • error A j :=
  aeval_X _ _

lemma π_ψ (g : MvPolynomial I K) : π A (ψ A b g) = g := by
  have : (π A).comp (ψ A b) = .id _ _ := by
    ext i : 1
    rw [AlgHom.comp_apply, ψ_X, map_add, map_sum]
    simp only [map_smul, π_error, smul_zero, Finset.sum_const_zero, add_zero]
    simp [π]
  exact DFunLike.congr_fun this g

lemma ψ_form [DecidableEq J]
    (hb : ∀ j k, ∑ i, b j i * A i k = if j = k then 1 else 0) (j : J) :
    ψ A b (linForm A j) = X (inr j) := by
  have hb' (k : J) : ∑ i, A i j * b k i = if k = j then 1 else 0 := by
    rw [← hb]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [linForm, map_sum]
  simp only [map_smul, ψ_X, smul_add, Finset.smul_sum, smul_smul,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, hb', ite_smul, error, linForm]

end Split

open Split Sum

variable {p : ℕ} [Fact p.Prime]

private lemma expand_eq (k : ℕ) (f : MvPolynomial J (ZMod p)) :
    f ^ (p ^ k) = expand (p ^ k) f := by
  have h : iterateFrobenius (ZMod p) p k = RingHom.id _ := by exact Subsingleton.elim _ _
  rw [← map_iterateFrobenius_expand, h, map_id]

theorem LineRetraction.dilate [Fintype J] [DecidableEq J]
    {A : I → J → ZMod p} {d q : ℕ} (r : LineRetraction A d q)
    {b : J → I → ZMod p}
    (hb : ∀ j l, ∑ i, b j i * A i l = if j = l then 1 else 0)
    (k : ℕ) {D : ℕ} (hD : D / (p ^ k) ≤ d) :
    Nonempty (LineRetraction A D (q * p ^ k)) := by
  have ht : 0 < p ^ k := pow_pos (Fact.out (p := p.Prime)).pos _
  let L := r.L ∘ₗ (π A).toLinearMap
  let u : I ⊕ J → MvPolynomial J (ZMod p) := Sum.elim (fun _ => 0) X
  refine ⟨⟨Digit.splice (p ^ k) u L ∘ₗ (ψ A b).toLinearMap, ?_, ?_, ?_, ?_⟩⟩
  · change Digit.splice _ _ _ (ψ A b 1) = 1
    rw [map_one]
    apply Digit.splice_one u L ht
    change r.L (π A 1) = 1
    rw [map_one, r.one]
  · intro g n hg
    apply Digit.splice_homog u L ht _ _ (ψ_homog A b hg)
    · rintro (i | j)
      · exact isWeightedHomogeneous_zero ..
      · exact isWeightedHomogeneous_X ..
    · exact fun {_ _} hf => r.homog (π_homog A hf)
  · intro j g n hg hn
    change Digit.splice _ _ _ (ψ A b (linForm A j * g)) = _
    rw [map_mul (ψ A b), ψ_form A b hb]
    refine Digit.splice_X_mul u L ht rfl ?_ (ψ_homog A b hg)
      ((Nat.div_le_div_right hn).trans hD)
    intro f a hf ha
    change r.L (π A (X (inr j) * f)) = _
    rw [map_mul (π A), π_inr]
    exact r.intertwines j (π_homog A hf) ha
  · intro i g
    change Digit.splice _ _ _ (ψ A b (X i ^ (q * p ^ k) * g)) = 0
    rw [map_mul (ψ A b), pow_mul, map_pow (ψ A b), expand_eq]
    apply Digit.splice_kill u L ht
    intro h
    change r.L (π A (ψ A b (X i ^ q) * h)) = 0
    rw [map_mul (π A), π_ψ]
    exact r.kill i _

end OAI.NumberTheory.ABC.Polar
end
end
