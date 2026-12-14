import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part050Patching
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part078Fixed
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.MvPolynomial
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part028General
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part032Specialization
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part049Disc
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part057Measurement
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part083Slice

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Gap
section

section
namespace OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap

open MvPolynomial OAI.NumberTheory.Transcendence.Arith Elim Real
open Dioph

variable {ι κ : Type}

abbrev Fits (d : ℝ) (P : MvPolynomial ι ℤ) := IntMvSize d d P

lemma Fits.inc {d D : ℝ} {P : MvPolynomial ι ℤ} (h : Fits d P) (l : d ≤ D) :
    Fits D P := h.mono l l

def Gap (a : ι → ℂ) (D M : ℝ) : Prop :=
  ∀ ⦃P⦄, P ≠ 0 → Fits D P → exp (-M) ≤ ‖aeval a P‖

def Cap (a : ι → ℂ) (D M : ℝ) : Prop :=
  ∀ ⦃P⦄, Fits D P → ‖aeval a P‖ ≤ exp M

variable {a : ι → ℂ} {D d M M' : ℝ}

lemma Gap.weaken (ha : Gap a D M) (hd : d ≤ D) (hm : M ≤ M') : Gap a d M' :=
  fun _ h f ↦ (exp_le_exp.mpr (neg_le_neg hm)).trans (ha h (f.inc hd))

lemma Gap.eval_ne (ha : Gap a D M) {P} (h : P ≠ 0) (f : Fits D P) :
    aeval a P ≠ 0 :=
  norm_pos_iff.mp ((exp_pos _).trans_le (ha h f))

lemma Gap.spec_ne (ha : Gap a D M) {P} (h : P ≠ 0) (f : Fits D P) :
    atTuple a P ≠ 0 := by
  have hn := Polynomial.leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (optionEquivLeft ℤ ι).injective).mpr h)
  have h' := ha.eval_ne hn (f.optionCoeff _)
  rw [Polynomial.leadingCoeff, ← coeff_atTuple] at h'
  exact fun h ↦ h' (by rw [h, Polynomial.coeff_zero])

lemma Gap.leading (ha : Gap a D M) {P} (h : P ≠ 0) (f : Fits D P) :
    exp (-M) ≤ ‖(atTuple a P).leadingCoeff‖ := by
  have hn := Polynomial.leadingCoeff_ne_zero.mpr (ha.spec_ne h f)
  rw [Polynomial.leadingCoeff, coeff_atTuple] at hn ⊢
  exact ha (fun e ↦ hn (by rw [e, map_zero])) (f.optionCoeff _)

def Over (a : ι → ℂ) (d : ℝ) (z : ℂ) : Prop :=
  ∃ P, P ≠ 0 ∧ Fits d P ∧ (atTuple a P).eval z = 0

lemma Over.inc {z} (h : Over a d z) (hd : d ≤ D) : Over a D z :=
  h.imp fun _ r ↦ ⟨r.1, r.2.1.inc hd, r.2.2⟩

def cost (n : ℕ) := 12 ^ n * 7 + 1

lemma cost_pos (n : ℕ) : cost n ≠ 0 := Nat.succ_ne_zero _

/-- Conditions to transfer to n roots. -/
structure Gate (a : ι → ℂ) (D M d M' : ℝ) (n : ℕ) : Prop where
  gap : Gap a D M
  cap : Cap a D M
  m1 : 1 ≤ M
  size : (Nat.card ι : ℝ) + n + 2 ≤ d
  degree : d ^ cost n ≤ D
  loss : 3 ^ (n+1) * M ≤ M'

variable {n : ℕ}

lemma Gate.one (h : Gate a D M d M' n) : 1 ≤ d :=
  (one_le_two.trans (le_add_of_nonneg_left (by positivity))).trans h.size

lemma Gate.deg (h : Gate a D M d M' n) : d ≤ D :=
  (le_self_pow₀ h.one (cost_pos n)).trans h.degree

private lemma Gate.start [Finite ι] (h : Gate a D M d M' n) :
    Bi a (d ^ 12 ^ n) (d ^ 12 ^ n) (d ^ 12 ^ n * d) (3 * M) := by
  have hp : d ≤ d ^ 12 ^ n := le_self_pow₀ h.one (by positivity)
  have hs := (add_le_add_left (le_add_of_nonneg_right (Nat.cast_nonneg n)) 2).trans h.size
  have hh := one_le_mul_of_one_le_of_one_le (h.one.trans hp) h.one
  refine Bi.of_int (hs.trans hp) hh h.m1 ?_
  have c : (d ^ 12 ^ n) ^ 6 * (d ^ 12 ^ n * d) ≤ D := by
    simpa only [cost, pow_succ, pow_mul, ← mul_assoc] using h.degree
  intro P size nz
  have fit := size.mono ((le_mul_of_one_le_right (by positivity) hh).trans c) c
  have pne : P ≠ 0 := fun e ↦ nz (by rw [e, map_zero])
  exact (log_bounds nz).mpr ⟨h.gap pne fit, h.cap fit⟩

private lemma Fits.as_algebraic {P : MvPolynomial ι ℤ} (f : Fits d P) (h : 1 ≤ d) :
    MvSize d d d (map (algebraMap ℤ (algebraicClosure ℚ ℂ)) P) :=
  (IntMvSize.mvSize _ f (zero_le_one.trans h)).mono le_rfl h le_rfl

private lemma Gate.traverse [Finite ι] (h : Gate a D M d M' n)
    {z : Fin n → ℂ} (hz : ∀ i, Over a d (z i)) : Bi z d d d M' := by
  have paths : Paths a z d d d := by
    apply paths_of_individual
    intro i
    obtain ⟨P, ne, fit, root⟩ := hz i
    refine ⟨_, fit.as_algebraic h.one, ?_⟩
    rw [Holds, atTuple_map]
    exact ⟨h.gap.spec_ne ne (fit.inc h.deg), root⟩
  have hm := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 3) h.m1
  have step := (Bi.paths paths h.size h.one h.one hm h.start).comp Sum.inr_injective
  rw [Sum.elim_comp_inr, ← mul_assoc, ← pow_succ] at step
  exact step.mono le_rfl le_rfl le_rfl h.loss

lemma Gate.transfer [Finite ι] [Finite κ] (h : Gate a D M d M' (Nat.card κ))
    {z : κ → ℂ} (hz : ∀ i, Over a d (z i))
    {P} (f : Fits d P) (ne : aeval z P ≠ 0) : exp (-M') ≤ ‖aeval z P‖ := by
  have b : Bi z d d d M' :=
    Bi.of_surj (Finite.equivFin κ).symm.surjective (h.traverse fun _ ↦ hz _)
  have v := b (f.as_algebraic h.one)
  rw [aeval_map_algebraMap] at v
  exact ((log_bounds ne).mp (v ne)).1

lemma Fits.sub (i j : ι) (h : 1 ≤ d) : Fits d (X i - X j) := by
  classical
  constructor
  · apply le_trans _ h
    exact Nat.cast_le_one.mpr ((totalDegree_sub ..).trans (by simp))
  · intro m
    apply le_trans _ (one_le_exp (zero_le_one.trans h))
    change ‖(AddMonoidAlgebra.coeff (X i - X j : MvPolynomial ι ℤ)) m‖ ≤ 1
    rw [coeff_sub, coeff_X, coeff_X]
    split_ifs <;> norm_num

lemma Over.base (h : 1 ≤ d) (i : ι) : Over a d (a i) := by
  refine ⟨_, sub_ne_zero.mpr ?_, Fits.sub none (some i) h, ?_⟩
  · exact X_injective.ne (by simp)
  · simp [eval_atTuple, snoc]

lemma Gate.sep [Finite ι] (h : Gate a D M d M' 2)
    {z w} (hz : Over a d z) (hw : Over a d w) (ne : z ≠ w) :
    exp (-M') ≤ dist z w := by
  let y : Bool → ℂ := fun i ↦ if i then z else w
  have hy : ∀ i, Over a d (y i) := by
    rintro (_|_)
    · exact hw
    · exact hz
  have g : Gate a D M d M' (Nat.card Bool) := by simpa
  have v := g.transfer hy (Fits.sub true false h.one)
  rw [map_sub, aeval_X, aeval_X] at v
  rw [dist_eq_norm]
  exact v (sub_ne_zero.mpr ne)

lemma isolated_eval {p : Polynomial ℂ} {z : ℂ} {C : ℝ}
    (lead : exp (-M) ≤ ‖p.leadingCoeff‖) (deg : p.natDegree ≤ d)
    (hC : 0 ≤ C)
    (far : ∀ w, p.eval w = 0 → exp (-C) ≤ dist z w) :
    exp (-(M + d * C)) ≤ ‖p.eval z‖ := by
  have s := IsAlgClosed.splits p
  rw [s.eval_eq_prod_roots z, norm_mul, neg_add, exp_add]
  refine mul_le_mul lead ?_ (exp_pos _).le (norm_nonneg _)
  have h := Multiset.prod_map_le_prod_map₀ (s := p.roots)
    (fun _ => exp (-C)) (fun w => NormedField.toMulRingNorm ℂ (z - w))
    (fun _ _ => (exp_pos _).le)
    (fun w hw => le_trans (far w (Polynomial.mem_roots'.mp hw).2) (dist_eq_norm z w).le)
  rw [Multiset.map_const', Multiset.prod_replicate, ← s.natDegree_eq_card_roots,
    p.roots.prod_hom' (NormedField.toMulRingNorm ℂ) (fun w => z - w)] at h
  refine le_trans ?_ h
  rw [← exp_nat_mul, exp_le_exp, mul_neg, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right deg hC

lemma Gap.near (ha : Gap a D M) {P} (h : P ≠ 0) (f : Fits d P) (hd : d ≤ D)
    {z C} (hC : 0 ≤ C)
    (tiny : ‖aeval (snoc a z) P‖ < exp (-(M + d * C))) :
    ∃ w, (atTuple a P).eval w = 0 ∧ dist w z < exp (-C) := by
  by_contra! none
  rw [← eval_atTuple] at tiny
  have deg := (Nat.cast_le.mpr (natDegree_atTuple a P)).trans f.deg
  apply tiny.not_ge
  exact isolated_eval (ha.leading h (f.inc hd)) deg hC
    (fun w hw ↦ dist_comm w z ▸ none w hw)

/-! ## Asymptotic scales -/

open Filter

noncomputable def amp (k : ℕ) (s : ℝ) := (k : ℝ) ^ s

variable {k : ℕ} {s t : ℝ}

lemma amp_nonneg : 0 ≤ amp k s := rpow_nonneg (Nat.cast_nonneg _) _

lemma amp_pos (hk : 1 ≤ k) : 0 < amp k s :=
  rpow_pos_of_pos (Nat.cast_pos.mpr hk) _

lemma amp_mono (hk : 1 ≤ k) (h : s ≤ t) : amp k s ≤ amp k t :=
  rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk) h

lemma amp_mul (hk : 1 ≤ k) : amp k s * amp k t = amp k (s + t) :=
  (rpow_add (Nat.cast_pos.mpr hk) _ _).symm

lemma amp_pow : amp k s ^ n = amp k (s * n) :=
  (rpow_mul_natCast (Nat.cast_nonneg _) ..).symm

lemma amp_rescale : amp (k ^ n) s = amp k (n * s) := by
  rw [amp, amp, Nat.cast_pow, rpow_natCast_mul (Nat.cast_nonneg _)]

lemma amp_top (h : 0 < s) : Tendsto (fun k ↦ amp k s) atTop atTop :=
  (tendsto_rpow_atTop h).comp tendsto_natCast_atTop_atTop

lemma amp_large (c : ℝ) (s) (h : 0 < s) : ∀ᶠ k in atTop, c ≤ amp k s :=
  (amp_top h).eventually (eventually_ge_atTop c)

lemma amp_lt (c s t : ℝ) (h : s < t) : ∀ᶠ k in atTop, c * amp k s < amp k t := by
  filter_upwards [eventually_ge_atTop 1,
    (amp_top (sub_pos.mpr h)).eventually (eventually_gt_atTop c)] with k hk h
  exact (mul_lt_mul_of_pos_right h (amp_pos hk)).trans_eq (by rw [amp_mul hk, sub_add_cancel])

lemma amp_exp_lt (s t : ℝ) (hs : 0 < t) (h : s < t) :
    ∀ᶠ k in atTop, exp (-amp k t) + exp (-amp k t) < exp (-amp k s) := by
  filter_upwards [amp_large 2 _ hs, amp_lt 2 _ _ h] with k a b
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 from
    le_trans (by norm_num) (add_one_le_exp 1)) (exp_pos _).le).trans_lt
      (by rw [← exp_add, exp_lt_exp]; linarith)

/-- Positive power gap quality, attained at arbitrarily large scales. -/
structure RecurrentGap (a : ι → ℂ) (s : ℝ) : Prop where
  pos : 0 < s
  small : s < 1/10
  freq : ∃ᶠ k in atTop, Gap a (amp k s) (amp k (1 - s))

lemma RecurrentGap.reindex (ha : RecurrentGap a s) {r : κ → ι} (hr : Function.Injective r) :
    RecurrentGap (a ∘ r) s := by
  refine ⟨ha.pos, ha.small, ha.freq.mono ?_⟩
  intro k h P ne f
  rw [← aeval_rename]
  refine h ((map_ne_zero_iff _ (rename_injective _ hr)).mpr ne)
    ⟨(Nat.cast_le.mpr (totalDegree_rename_le ..)).trans f.deg, fun i ↦ ?_⟩
  change ‖(AddMonoidAlgebra.coeff (rename r P)) i‖ ≤ exp (amp k s)
  by_cases hi : i ∈ Set.range (Finsupp.mapDomain r)
  · obtain ⟨j,rfl⟩ := hi
    rw [coeff_rename_mapDomain r hr]
    exact f.coeff j
  rw [coeff_rename_eq_zero _ _ _ (fun j h ↦ (hi ⟨j,h⟩).elim), norm_zero]
  exact (exp_pos _).le

lemma RecurrentGap.indep (ha : RecurrentGap a s) : AlgebraicIndependent ℚ a := by
  have := (IsFractionRing.isAlgebraic_iff' ℤ ℤ ℚ).mp inferInstance
  suffices AlgebraicIndependent ℤ a from this.extendScalars ℚ
  rw [algebraicIndependent_iff]
  intro P h
  have b : ∀ᶠ k in atTop, ∀ i ∈ P.support, ‖P.coeff i‖ ≤ amp k s :=
    (eventually_all_finset _).mpr fun _ _ ↦ amp_large _ _ ha.pos
  obtain ⟨k, g, d, c⟩ :=
    (ha.freq.and_eventually ((amp_large P.totalDegree _ ha.pos).and b)).exists
  by_contra ne
  refine (g.eval_ne ne ⟨d, fun i ↦ ?_⟩) h
  by_cases e : P.coeff i = 0
  · rw [e, norm_zero]; exact (exp_pos _).le
  exact (c i (by simpa using e)).trans (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _))

/-! ## The one-coordinate seed -/

namespace Seed
noncomputable section

private abbrev origin : Empty → ℂ := Empty.elim

private lemma gap (hm : 0 ≤ M) : Gap origin D M := by
  intro P ne _
  obtain ⟨z,rfl⟩ := C_surjective _ P
  have hz : z ≠ 0 := fun e ↦ ne (by rw [e, map_zero])
  refine (exp_le_one_iff.mpr (neg_nonpos.mpr hm)).trans ?_
  rw [aeval_C, eq_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hz

private lemma cap : Cap origin D D := by
  intro P f
  obtain ⟨z,rfl⟩ := C_surjective _ P
  rw [aeval_C, eq_intCast, Complex.norm_intCast, ← Int.norm_eq_abs]
  classical
  simpa only [coeff_C, ite_true] using f.coeff 0

-- Throughout the seed argument gaps are compared via
-- transfer from the empty tuple at quarter-power cost.
private abbrev e : ℝ := 1/10000

private lemma gates : ∀ᶠ k in atTop,
    Gate origin (amp k (1/4)) (amp k (1/4)) (amp k (2*e)) (amp k (1/3)) 2 := by
  filter_upwards [eventually_ge_atTop 1, amp_large 1 (1/4) (by norm_num),
    amp_large 4 (2*e) (by norm_num [e]), amp_lt (3 ^ 3) (1/4) (1/3) (by norm_num)]
    with k hk a b c
  refine ⟨gap amp_nonneg, cap, a, ?_, ?_, c.le⟩
  · exact le_trans (by norm_num) b
  · rw [amp_pow]
    exact amp_mono hk (by norm_num [e,cost])

private def Watches (x : ℂ) (k : ℕ) (w : ℂ) : Prop :=
  Over origin (amp k e) w ∧ dist w x < exp (-amp k (1/2))

private lemma finds {x : ℂ}
    (h : ∀ᶠ k in atTop, ¬Gap (snoc origin x) (amp k e) (amp k (1-e))) :
    ∀ᶠ k in atTop, ∃ w, Watches x k w := by
  filter_upwards [h, eventually_ge_atTop 1] with k h hk
  unfold Gap at h
  push Not at h
  obtain ⟨P,ne,f,tiny⟩ := h
  -- We can use zero gap cost here since the base tuple is empty.
  have less : 0 + amp k e * amp k (1/2) ≤ amp k (1-e) := by
    rw [zero_add, amp_mul hk]
    exact amp_mono hk (by norm_num [e])
  obtain ⟨w,root,close⟩ := (gap le_rfl).near ne f le_rfl amp_nonneg
    (tiny.trans_le (exp_le_exp.mpr (neg_le_neg less)))
  exact ⟨w, ⟨P, ne, f, root⟩, close⟩

private lemma pairs (x : ℂ) : ∀ᶠ k in atTop, ∀ z w, Watches x k z →
    Watches x (k+1) w → z = w := by
  filter_upwards [gates, eventually_ge_atTop 2,
    amp_exp_lt (1/3) (1/2) (by norm_num) (by norm_num)] with k g hk sep z w hz hw
  have a : amp k e ≤ amp k (2*e) := amp_mono (by omega) (by norm_num [e])
  have b : amp (k+1) e ≤ amp k (2*e) := by
    have le : k + 1 ≤ k ^ 2 := by nlinarith
    calc
      _ ≤ amp (k ^ 2) e :=
        rpow_le_rpow (by positivity) (Nat.cast_le.mpr le) (by norm_num [e])
      _ = _ := by rw [amp_rescale]; norm_num
  have c : exp (-amp (k+1) (1/2)) ≤ exp (-amp k (1/2)) :=
    exp_le_exp.mpr (neg_le_neg
      (rpow_le_rpow (by positivity) (Nat.cast_le.mpr (by omega)) (by norm_num)))
  by_contra ne
  refine (g.sep (hz.1.inc a) (hw.1.inc b) ne).not_gt ?_
  exact (dist_triangle_right z w x).trans_lt
    ((add_lt_add hz.2 (hw.2.trans_le c)).trans sep)

private lemma single {x : ℂ} (ht : Transcendental ℚ x) :
    RecurrentGap (snoc origin x) e := by
  refine ⟨by norm_num [e], by norm_num [e], fun h ↦ ?_⟩
  obtain ⟨N, hN⟩ := ((finds h).and (pairs x)).exists_forall_of_atTop
  obtain ⟨w, hw⟩ := (hN N le_rfl).1
  have extend (k : ℕ) (hk : N ≤ k) : Watches x k w := by
    induction k, hk using Nat.le_induction with
    | base => exact hw
    | succ k hk ih =>
      obtain ⟨z,hz⟩ := (hN (k+1) (by omega)).1
      rw [(hN k hk).2 w z ih hz]
      exact hz
  have : dist w x ≤ 0 :=
    ge_of_tendsto (tendsto_exp_neg_atTop_nhds_zero.comp (amp_top (show 0 < (1:ℝ)/2 by norm_num)))
      (by filter_upwards [eventually_ge_atTop N] with k hk using (extend k hk).2.le)
  obtain rfl : x = w := (dist_le_zero.mp this).symm
  obtain ⟨P, ne, _, root⟩ := hw.1
  rw [eval_atTuple] at root
  have ht' : Transcendental ℤ x := ht.restrictScalars (FaithfulSMul.algebraMap_injective ℤ ℚ)
  have hi : AlgebraicIndependent ℤ (snoc origin x) :=
    algebraicIndependent_unique_type_iff.mpr (by
      rw [Subsingleton.elim (default : Option Empty) none]; exact ht')
  exact ne (algebraicIndependent_iff.mp hi P root)

lemma start {x : ℂ} (ht : Transcendental ℚ x) :
    ∃ s, RecurrentGap (fun _ : Fin 1 ↦ x) s :=
  ⟨_, (single ht).reindex (r := fun _ ↦ none) (Function.injective_of_subsingleton _)⟩

end
end Seed

/-! ## Maximal choice

Select a coordinate tuple with the good-scales property containing xᵢ,
of maximal possible length. Thus appending any further coordinate loses
even the weakest power of the gap quality, i.e., at all sufficiently
large scales we have a very small approximation with very small degree
and coefficients.
-/

structure MaximalGap (x : ι → ℂ) {m : ℕ} (idx : Fin m → ι) (s : ℝ) : Prop
    extends RecurrentGap (x ∘ idx) s where
  stop (i : ι) (t : ℝ) : ¬RecurrentGap (snoc (x ∘ idx) (x i)) t

lemma exists_maximalGap [Fintype ι] (x : ι → ℂ) (i : ι) (ht : Transcendental ℚ (x i)) :
    ∃ (m : ℕ) (idx : Fin m → ι) (s : ℝ), i ∈ Set.range idx ∧ MaximalGap x idx s := by
  let S : Set ℕ := {m | ∃ (idx : Fin m → ι), i ∈ Set.range idx ∧ ∃ s, RecurrentGap (x ∘ idx) s}
  have sne : S.Nonempty := ⟨1, fun _ ↦ i, ⟨0, rfl⟩, Seed.start ht⟩
  have bdd : BddAbove S := by
    use Fintype.card ι
    rintro m ⟨idx, _, s, h⟩
    simpa using Fintype.card_le_of_injective idx h.indep.injective.of_comp
  obtain ⟨idx, hi, s, h⟩ := Nat.sSup_mem sne bdd
  refine ⟨_, idx, s, hi, h, ?_⟩
  intro j t bigger
  have mem : sSup S + 1 ∈ S := by
    let e := finSuccEquiv (sSup S)
    refine ⟨snoc idx j ∘ e, ?_, t, ?_⟩
    · obtain ⟨l, hl⟩ := hi
      refine ⟨e.symm (some l), ?_⟩
      rw [Function.comp_apply, e.apply_symm_apply]; exact hl
    · have eq : x ∘ snoc idx j = snoc (x ∘ idx) (x j) := by
        ext1 b; cases b <;> rfl
      rw [← Function.comp_assoc, eq]
      exact bigger.reindex e.injective
  exact Nat.not_succ_le_self _ (le_csSup bdd mem)

lemma MaximalGap.approx {x : ι → ℂ} {m} {idx : Fin m → ι}
    (h : MaximalGap x idx s) (i : ι) (t : ℝ) (ht : 0 < t) (ht' : t < 1/10) :
    ∀ᶠ k in atTop, ∃ P, P ≠ 0 ∧ Fits (amp k t) P ∧
      ‖aeval (snoc (x ∘ idx) (x i)) P‖ < exp (-amp k 3) := by
  have ev : ∀ᶠ l in atTop,
      ¬Gap (snoc (x ∘ idx) (x i)) (amp l (t/4)) (amp l (1 - t/4)) :=
    not_frequently.mp fun f ↦ h.stop i (t/4) ⟨by linarith, by linarith, f⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).eventually ev] with k hk ev
  rw [amp_rescale, amp_rescale, show ((4:ℕ) : ℝ) * (t/4) = t by push_cast; ring,
    Gap] at ev
  push Not at ev
  obtain ⟨P,ne,f,tiny⟩ := ev
  exact ⟨P,ne,f,tiny.trans_le (exp_le_exp.mpr (neg_le_neg (amp_mono hk (by push_cast; linarith))))⟩

end OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Branch
section

/-!
# Opening the sheet

From sufficiently near equations and sufficiently good gaps in a ball,
choose roots. Thanks to transfer they continue to have good gaps.
And as the ball-point varies, they are analytic: the roots are isolated
(and even if repeated, we can apply the implicit function theorem
to the right derivative).
-/

section
namespace OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap

open OAI.NumberTheory.Transcendence.Arith Elim Real Filter
open Metric hiding tendsto_nhds
open scoped Topology

namespace Branch
open Polynomial

variable {M d C : ℝ}

-- A possibly multiple root separated from others has a gap below on
-- the first nonvanishing derivative.
private lemma isolated_derivative {p : Polynomial ℂ} {z : ℂ}
    (lead : exp (-M) ≤ ‖p.leadingCoeff‖) (deg : p.natDegree ≤ d)
    (hC : 0 ≤ C)
    (far : ∀ w, p.eval w = 0 → z ≠ w → exp (-C) ≤ dist z w) :
    exp (-(M + d * C)) ≤ ‖(derivative^[p.rootMultiplicity z] p).eval z‖ := by
  let n := p.rootMultiplicity z
  let q := p /ₘ (X - Polynomial.C z) ^ n
  have ne : p ≠ 0 :=
    leadingCoeff_ne_zero.mp (norm_pos_iff.mp ((exp_pos _).trans_le lead))
  have fac : (X - Polynomial.C z) ^ n * q = p :=
    p.pow_mul_divByMonic_rootMultiplicity_eq z
  have mon := (monic_X_sub_C z).pow n
  have lc := congrArg leadingCoeff fac
  rw [leadingCoeff_mul, mon.leadingCoeff, one_mul] at lc
  rw [← lc] at lead
  have deg' : q.natDegree ≤ d := by
    unfold q
    rw [natDegree_divByMonic _ mon]
    exact (Nat.cast_le.mpr (Nat.sub_le ..)).trans deg
  rw [eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  refine (isolated_eval (z := z) lead deg' hC ?_).trans
    (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.mpr (Nat.factorial_pos _)))
  intro w hw
  apply far
  · rw [← fac, eval_mul, hw, mul_zero]
  · rintro rfl
    exact eval_divByMonic_pow_rootMultiplicity_ne_zero _ ne hw

variable {κ : Type} [Fintype κ]

private noncomputable def jet (P : MvPolynomial (Option κ) ℤ) (n : ℕ) (v : (κ → ℂ) × ℂ) : ℂ :=
  (derivative^[n] (atTuple v.1 P)).eval v.2

variable {P : MvPolynomial (Option κ) ℤ} {y : (κ → ℂ) → ℂ} {a : κ → ℂ}

private lemma jet_analytic (v : (κ → ℂ) × ℂ) (n : ℕ) : AnalyticAt ℂ (jet P n) v := by
  have coeff (Q : MvPolynomial κ ℤ) :
      AnalyticAt ℂ (fun u : (κ → ℂ) × ℂ ↦ MvPolynomial.aeval u.1 Q) v := by
    apply AnalyticAt.aeval_mvPolynomial
    intro i
    let p : (κ → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact (p.analyticAt _).comp (show AnalyticAt ℂ Prod.fst v from analyticAt_fst)
  unfold jet
  simp_rw [atTuple_eq_map, iterate_derivative_map, eval_map, eval₂, Polynomial.sum]
  exact Finset.analyticAt_fun_sum _ fun _ _ ↦ (coeff _).mul (analyticAt_snd.pow _)

open scoped ContDiff in
private lemma simple (n : ℕ) (cy : ContinuousAt y a)
    (eqn : ∀ᶠ b in 𝓝 a, jet P n (b,y b) = 0)
    (ne : jet P (n+1) (a,y a) ≠ 0) :
    AnalyticAt ℂ y a := by
  have h := jet_analytic (P := P) (a,y a) n
  have hd : HasDerivAt (fun z ↦ jet P n (a,z)) (jet P (n+1) (a,y a)) (y a) := by
    unfold jet
    rw [Function.iterate_succ_apply']
    exact Polynomial.hasDerivAt (derivative^[n] (atTuple a P)) (y a)
  have hi : (fderiv ℂ (jet P n) (a,y a) ∘L .inr ℂ (κ → ℂ) ℂ).IsInvertible := by
    rw [((h.differentiableAt.hasFDerivAt.comp (y a)
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) a (y a))).unique hd.hasFDerivAt)]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut _ (Units.mk0 _ ne), rfl⟩
  have hc := h.contDiffAt (n := ω)
  have pn : (ω : ℕ∞ω) ≠ 0 := by simp
  refine (hc.contDiffAt_implicitFunction pn hi).analyticAt.congr ?_
  filter_upwards [(tendsto_id.prodMk_nhds cy).eventually
    (hc.eventually_apply_eq_iff_implicitFunction pn hi), eqn] with b iff eq
  exact iff.mp (eq.trans eqn.self_of_nhds.symm)

private lemma compact_branch {K : Set ℂ} (hK : IsCompact K)
    (root : ∀ᶠ b in 𝓝 a, y b ∈ K ∧ (atTuple b P).eval (y b) = 0)
    (uniq : ∀ w ∈ K, (atTuple a P).eval w = 0 → w = y a) :
    ContinuousAt y a := by
  apply tendsto_nhds.mpr
  intro s op hs
  have cont : Continuous (jet P 0) :=
    continuous_iff_continuousAt.mpr fun _ ↦ (jet_analytic _ _).continuousAt
  have sub : ({a} : Set (κ → ℂ)) ×ˢ (K \ s) ⊆ {v | jet P 0 v ≠ 0} := by
    rintro ⟨_,w⟩ ⟨rfl,hk,ns⟩ eq
    exact ns (uniq w hk eq ▸ hs)
  obtain ⟨u,v,ou,_,hu,hv,nz⟩ := generalized_tube_lemma isCompact_singleton (hK.diff op)
    (isOpen_ne_fun cont continuous_const) sub
  filter_upwards [root, ou.mem_nhds (hu rfl)] with b r hb
  by_contra h
  exact @nz (b,y b) ⟨hb, hv ⟨r.1, h⟩⟩ r.2

variable {D : ℝ}

lemma coincide (g : Gate a D M d C 2) {r : ℝ} (hr : r + r < exp (-C))
    {x z w} (hz : Over a d z) (hw : Over a d w)
    (cz : dist z x ≤ r) (cw : dist w x ≤ r) : z = w := by
  by_contra ne
  exact hr.not_ge ((g.sep hz hw ne).trans ((dist_triangle_right z w x).trans (add_le_add cz cw)))

lemma analytic {x : ℂ} {r : ℝ}
    (ne : P ≠ 0) (f : Fits d P)
    (gates : ∀ᶠ b in 𝓝 a, Gate b D M d C 2)
    (hr : r + r < exp (-C))
    (root : ∀ᶠ b in 𝓝 a, dist (y b) x ≤ r ∧ (atTuple b P).eval (y b) = 0) :
    AnalyticAt ℂ y a := by
  have ga := gates.self_of_nhds
  have ra := root.self_of_nhds
  have cy : ContinuousAt y a :=
    compact_branch (isCompact_closedBall x r) root fun w cw rw ↦
      coincide ga hr ⟨P,ne,f,rw⟩ ⟨P,ne,f,ra.2⟩ cw ra.1

  let μ (b : κ → ℂ) := (atTuple b P).rootMultiplicity (y b)
  let lower := exp (-(M + d*C))
  have pos : 0 < lower := exp_pos _
  have zero (b) {i} (hi : i < μ b) : jet P i (b,y b) = 0 :=
    isRoot_iterate_derivative_of_lt_rootMultiplicity hi
  have low : ∀ᶠ b in 𝓝 a, lower ≤ ‖jet P (μ b) (b,y b)‖ := by
    filter_upwards [gates, root] with b g hb
    exact isolated_derivative (g.gap.leading ne (f.inc g.deg))
      ((Nat.cast_le.mpr (natDegree_atTuple b P)).trans f.deg)
      ((mul_nonneg (by positivity) (zero_le_one.trans g.m1)).trans g.loss)
      (fun w rw ↦ g.sep ⟨P,ne,f,hb.2⟩ ⟨P,ne,f,rw⟩)
  have small : ∀ᶠ b in 𝓝 a, ∀ i ∈ Finset.range (μ a), ‖jet P i (b,y b)‖ < lower := by
    rw [eventually_all_finset]
    intro i hi
    have h := ((jet_analytic (P := P) (a,y a) i).continuousAt.norm.tendsto.comp
      (tendsto_id.prodMk_nhds cy))
    exact h.eventually (gt_mem_nhds (by rwa [zero a (Finset.mem_range.mp hi), norm_zero]))

  have mpos : 0 < μ a := (rootMultiplicity_pos (ga.gap.spec_ne ne (f.inc ga.deg))).mpr ra.2
  refine simple (P := P) (μ a - 1) cy ?_ ?_
  · filter_upwards [small, low] with b s l
    have mle : μ a ≤ μ b := not_lt.mp fun h ↦ (s _ (Finset.mem_range.mpr h)).not_ge l
    exact zero b (by omega)
  · rw [Nat.sub_add_cancel mpos]
    exact norm_pos_iff.mp (pos.trans_le low.self_of_nhds)

end Branch

open MvPolynomial
variable {ι : Type} [Fintype ι] {m k H : ℕ} {x : ι → ℂ} {idx : Fin m → ι}

lemma open_sheet {D M ξ R r h : ℝ}
    (test : Test (x ∘ idx) r R (amp k (-(1-ξ))))
    (rpos : 0 < r)
    (rle : r ≤ exp (-amp k (1+ξ)))
    (sep : exp (-amp k (1+ξ)) + exp (-amp k (1+ξ)) < exp (-amp k (1-ξ)))
    (hd : h ≤ amp k ξ)
    (hh : h ≤ H)
    (pairs : ∀ A ∈ ball (x ∘ idx) r, Gate A D M (amp k ξ) (amp k (1-ξ)) 2)
    (full : ∀ A ∈ ball (x ∘ idx) r, Gate A D M (amp k ξ) (amp k (1-ξ)) (Nat.card ι))
    (approx : ∀ i, ∃ P, P ≠ 0 ∧ Fits h P ∧ ∀ A ∈ ball (x ∘ idx) r,
      ‖aeval (snoc A (x i)) P‖ < exp (-(M + amp k ξ * amp k (1+ξ)))) :
    ∃ w, OnSheet x idx k H ξ R r w := by
  choose P ne fits tiny using approx
  have seek (A) (ha : A ∈ ball (x ∘ idx) r) (i) :=
    (pairs A ha).gap.near (ne i) ((fits i).inc hd) (pairs A ha).deg amp_nonneg
      (tiny i A ha)
  choose! w root close using seek
  have overPoint (A) (ha : A ∈ ball (x ∘ idx) r) (i) : Over A (amp k ξ) (w A i) :=
    ⟨_, ne i, (fits i).inc hd, root A ha i⟩
  refine ⟨w, rpos, ?_, ?_, ?_, ?_, ?_, test⟩
  · intro A ha
    refine AnalyticAt.pi (f := fun i A ↦ w A i) fun i ↦ ?_
    have nb := isOpen_ball.mem_nhds ha
    refine Branch.analytic (x := x i) (D := D) (M := M)
      (ne i) ((fits i).inc hd) ?_ sep ?_
    · filter_upwards [nb] with B hb using pairs B hb
    · filter_upwards [nb] with B hb using ⟨(close B hb i).le, root B hb i⟩
  · intro A ha; funext j
    have g := pairs A ha
    exact Branch.coincide g sep (overPoint A ha (idx j)) (Over.base g.one j)
      (close A ha (idx j)).le
      ((dist_le_pi_dist A (x ∘ idx) j).trans ((mem_ball.mp ha).le.trans rle))
  · exact fun A ha ↦ (dist_pi_le_iff (exp_pos _).le).mpr fun i ↦ (close A ha i).le
  · intro i
    have fit := (fits i).inc hh
    refine ⟨_, Nat.cast_le.mp fit.deg, fit.coeff, ne i, fun A ha ↦ ?_⟩
    exact (eval_atTuple ..).symm.trans (root A ha i)
  · exact fun Q deg coeff A ha ↦ (full A ha).transfer (overPoint A ha) ⟨deg,coeff⟩

/-! ## Transport to the ball

The gap is stable, as is very small value, because of very small radius.
-/

private lemma local_cap (a : ι → ℂ) :
    ∃ c : ℝ, ∀ d b, ∀ y ∈ ball a 1, ∀ P : MvPolynomial ι ℤ,
      IntMvSize d b P → ‖aeval y P‖ ≤ exp (c * d + b) := by
  let K := closedBall a 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  have : Nonempty K := ⟨a, mem_closedBall_self zero_le_one⟩
  let v (i : ι) : C(K, ℂ) :=
    ⟨fun y ↦ y.val i, (continuous_apply i).comp continuous_subtype_val⟩
  have cast (n : ℤ) : ‖algebraMap ℤ C(K, ℂ) n‖ ≤ ‖n‖ := by
    simpa using norm_zsmul_le n (1 : C(K, ℂ))
  obtain ⟨c,_,h⟩ := norm_aeval_le cast v
  refine ⟨c, fun d b y hy P f ↦ ?_⟩
  let z : K := ⟨y,ball_subset_closedBall hy⟩
  have e : (ContinuousMap.evalAlgHom ℤ ℂ z).comp (aeval v) = aeval y :=
    comp_aeval ..
  rw [← e]
  exact ((aeval v P).norm_coe_le_norm z).trans (h f.deg f.coeff)

noncomputable def radius (k : ℕ) (ξ : ℝ) := exp (-amp k (1 + 4*ξ))

variable {s ξ : ℝ}

lemma radius_le : radius k ξ ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr amp_nonneg)

private lemma twice_exp {A B} (h : A + 1 ≤ B) : exp A + exp A < exp B := by
  apply lt_of_lt_of_le _ (exp_le_exp.mpr h)
  rw [exp_add, ← mul_two]
  exact mul_lt_mul_of_pos_left (by linarith [Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)]) (exp_pos _)

private lemma transport (a : ι → ℂ)
    (hs : 0 < s) (little : s < 1/10) (hξ : 0 < ξ) :
    ∀ᶠ k in atTop, ∀ y ∈ ball a (radius k ξ), ∀ P, Fits (amp k s) P →
      ‖aeval y P‖ ≤ exp (2 * amp k (1-s)) ∧
      dist (aeval y P) (aeval a P) ≤ exp (-amp k (1 + 3*ξ)) := by
  obtain ⟨c,hc⟩ := local_cap a
  filter_upwards [
    amp_large 1 (1-s) (by linarith), amp_lt (c+1) s (1-s) (by linarith),
    amp_lt 4 (1-s) (1+4*ξ) (by linarith),
    amp_lt 2 (1+3*ξ) (1+4*ξ) (by linarith)]
    with k big cc loss speed y hy P f
  rw [add_mul, one_mul] at cc
  have bound z (hz : z ∈ ball a 1) :=
    (hc _ _ _ hz _ f).trans (exp_le_exp.mpr cc.le)
  have hd : DifferentiableOn ℂ (fun z ↦ aeval z P) (ball a 1) := by
    intro z _
    apply DifferentiableAt.differentiableWithinAt
    apply AnalyticAt.differentiableAt
    apply AnalyticAt.aeval_mvPolynomial
    intro i
    let p : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact p.analyticAt _
  have y1 := ball_subset_ball radius_le hy
  refine ⟨(bound y y1).trans (exp_le_exp.mpr (by linarith only [big])), ?_⟩
  refine (Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (R₂ := exp (2 * amp k (1-s))) hd ?maps y1).trans ?error
  case error =>
    rw [div_one]
    refine (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le (exp_pos _).le).trans ?_
    rw [radius, ← exp_add, exp_le_exp]
    linarith only [loss, speed]
  case maps =>
    intro z hz
    exact mem_closedBall.mpr ((dist_le_norm_add_norm ..).trans
      ((add_le_add (bound z hz) (bound a (mem_ball_self zero_lt_one))).trans
        (twice_exp (by linarith only [big])).le))

private lemma gates {a : ι → ℂ} (h : RecurrentGap a s)
    (hξ : 0 < ξ) (less : ξ < s) (n : ℕ) (cost_le : ξ * cost n ≤ s) :
    ∀ᶠ k in atTop, Gap a (amp k s) (amp k (1-s)) →
      ∀ y ∈ ball a (radius k ξ),
        Gate y (amp k s) (2 * amp k (1-s)) (amp k ξ) (amp k (1-ξ)) n := by
  have little := h.small
  filter_upwards [
    eventually_ge_atTop 1,
    amp_large 1 (1-s) (by linarith),
    amp_lt 2 (1-s) (1+3*ξ) (by linarith),
    amp_large (Nat.card ι + n + 2) ξ hξ,
    amp_lt (3^(n+1)*2) (1-s) (1-ξ) (by linarith),
    transport a h.pos little hξ]
    with k hk big more size loss tr gap y hy
  rw [mul_assoc] at loss
  refine ⟨?_, fun _ f ↦ (tr y hy _ f).1, by linarith only [big], size,
    by rw [amp_pow]; exact amp_mono hk cost_le, loss.le⟩
  intro P ne f
  have diff := (tr y hy _ f).2.trans (exp_le_exp.mpr (neg_le_neg more.le))
  have twice := twice_exp (show -(2 * amp k (1-s)) + 1 ≤ -amp k (1-s) by linarith only [big])
  have norm := norm_sub_norm_le (aeval a P) (aeval y P)
  rw [← dist_eq_norm, dist_comm] at norm
  linarith only [diff, twice, norm, gap ne f]

private lemma equations (h : MaximalGap x idx s)
    (hξ : 0 < ξ) (less : ξ < s) {t : ℝ} (ht : 0 < t) (tξ : t ≤ ξ) :
    ∀ᶠ k in atTop, ∀ i, ∃ P, P ≠ 0 ∧ Fits (amp k t) P ∧
      ∀ A ∈ ball (x ∘ idx) (radius k ξ),
        ‖aeval (snoc A (x i)) P‖ < exp (-(2 * amp k (1-s) + amp k ξ * amp k (1+ξ))) := by
  rw [eventually_all]
  intro i
  have little := h.small
  filter_upwards [
    eventually_ge_atTop 1,
    amp_large 1 (1-s) (by linarith),
    amp_lt 6 (1-s) (1+3*ξ) (by linarith),
    amp_lt 2 (ξ + (1+ξ)) (1+3*ξ) (by linarith),
    transport (snoc (x ∘ idx) (x i)) h.pos little hξ,
    h.approx i t ht (by linarith)]
    with k hk big cost speedy tr v
  obtain ⟨P, ne, f, tiny⟩ := v
  refine ⟨P, ne, f, fun A ha ↦ ?_⟩
  have hy : snoc A (x i) ∈ ball (snoc (x ∘ idx) (x i)) (radius k ξ) := by
    have p : 0 < radius k ξ := exp_pos _
    refine (dist_pi_lt_iff p).mpr ?_
    rintro (_|j)
    · exact (dist_self _).trans_lt p
    · exact (dist_pi_lt_iff p).mp (mem_ball.mp ha) j
  have diff := (tr _ hy _ (f.inc (amp_mono hk (tξ.trans less.le)))).2
  have tiny' := tiny.le.trans (exp_le_exp.mpr (neg_le_neg
    (amp_mono hk (show 1+3*ξ ≤ 3 by linarith only [less, little]))))
  rw [amp_mul hk, ← dist_zero_right]
  rw [← dist_zero_right] at tiny'
  exact ((dist_triangle ..).trans (add_le_add diff tiny')).trans_lt
    (twice_exp (by linarith only [cost, speedy, big]))

/-- The remaining weighted test estimate still to prove. -/
def Reaches (a : Fin m → ℂ) (s R : ℝ) : Prop :=
  ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop,
    Gap a (amp k s) (amp k (1-s)) → Test a (radius k ξ) R (amp k (-(1-ξ)))

private lemma cost_ev (n : ℕ) (h : 0 < s) :
    ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ξ * cost n ≤ s :=
  (tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_id.mul_const (cost n : ℝ))).eventually
      (ge_mem_nhds (by simpa))

lemma MaximalGap.family (h : MaximalGap x idx s) {R : ℝ} (hR : 1 ≤ R)
    (test : Reaches (x ∘ idx) s R) : Nonempty (Family x idx) := by
  unfold Reaches at test
  obtain ⟨ξ, ⟨hξ,less⟩, c, c', v⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT h.pos)).and
      ((cost_ev 2 h.pos).and ((cost_ev (Nat.card ι) h.pos).and test))).exists
  have little := h.small
  let τ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have seek (n : ℕ) : ∃ k H w, n+2 ≤ k ∧ 1 ≤ H ∧ (H : ℕ) ≤ amp k (τ n) ∧
      OnSheet x idx k H ξ R (radius k ξ) w := by
    let t := min (τ n / 2) ξ
    have tp : 0 < τ n := by unfold τ; positivity
    have tτ : t < τ n := lt_of_le_of_lt (min_le_left ..) (by linarith only [tp])
    have tξ : t ≤ ξ := min_le_right ..
    have ht : 0 < t := lt_min (by positivity) hξ
    refine (show ∃ᶠ k in atTop, _ from ?_).exists
    apply h.freq.mp
    filter_upwards [
      v, gates h.toRecurrentGap hξ less 2 c,
      gates h.toRecurrentGap hξ less _ c', equations h hξ less ht tξ,
      amp_exp_lt (1-ξ) (1+ξ) (by linarith) (by linarith),
      amp_large 1 t ht, amp_lt 2 t (τ n) tτ,
      eventually_ge_atTop (n+2)] with k test g g' eq sep big lt hk gap
    have one : 1 ≤ k := by omega
    have rl : radius k ξ ≤ exp (-amp k (1+ξ)) :=
      exp_le_exp.mpr (neg_le_neg (amp_mono one (by linarith only [hξ])))
    obtain ⟨w, hw⟩ := open_sheet (test gap) (exp_pos _) rl sep (amp_mono one tξ)
      (Nat.le_ceil _) (g gap) (g' gap) eq
    refine ⟨_, w, hk, Nat.one_le_cast.mp (big.trans (Nat.le_ceil _)), ?_, hw⟩
    exact (Nat.ceil_lt_add_one amp_nonneg).le.trans (by linarith only [lt, big])
  choose k H w hk hH small sheet using seek
  have large (n) : 2 ≤ k n := (Nat.le_add_left _ _).trans (hk n)
  refine ⟨h.toRecurrentGap.indep, ξ, ⟨hξ,by linarith⟩, R, hR, k, large, ?_,
    H, hH, ?_, _, w, sheet⟩
  · exact tendsto_atTop_mono (fun n ↦ (Nat.le_add_right _ _).trans (hk n)) tendsto_id
  · intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (ge_mem_nhds hε)] with n hn using
      (small n).trans (amp_mono (one_le_two.trans (large n)) hn)

end OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Approximation.Coherence
section

/-! # Coherent sequences

Say a complex sequence is coherent if it has low height and if all
places in certain packets of positive mass see very nearly the original
sequence. A product-formula argument promotes this condition to a
field of controlled growth with an exact separation property.
See also `Shared.HeightScale` for related ideas with ordinary heights.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Filter MovingFlags

namespace Places.Law

variable (μ : Law)

lemma h_int_le_norm (z : ℤ) : μ.h z ≤ |(z : ℝ)| := by
  have h (v : Place) : v.abv z ≤ Real.exp (v.a * |(z : ℝ)|) :=
    (v.int_le z).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.log_le_self (abs_nonneg _)) v.a_nonneg))
  simpa only [mean_mul_const, id_eq, mean_a, one_mul] using
    μ.h_le (.mul_const .a _) (fun v => mul_nonneg v.a_nonneg (abs_nonneg _)) h

lemma exists_small {x : ℂ} {S : Set Arch} {R : ℝ}
    (h : μ.h x < μ.mass S * R) :
    ∃ σ ∈ S, ‖σ x‖ ≤ Real.exp R := by
  classical
  by_contra! hb
  have hf : Light (fun v => max (v.log x) 0) := .max (.log x) .zero
  apply h.not_ge
  unfold mass Law.h
  rw [← mean_mul_const, mean_apply]
  refine le_add_of_le_of_nonneg ?_ (μ.fin_nonneg hf.fin (fun _ => le_max_right ..))
  refine μ.arch_mono (((ArchLogBounded.const 1).indicator S).mul_const _) hf.arch ?_
  intro σ
  by_cases hs : σ ∈ S
  · rw [Set.indicator_of_mem hs, one_mul]
    exact Real.exp_le_exp.mp ((hb σ hs).le.trans ((Place.arch σ).le_exp_max_log x))
  · rw [Set.indicator_of_notMem hs, zero_mul]
    exact le_max_right ..

end Places.Law

namespace Approximation

open Places

section

/-- Parameters for the coherent sequence construction. -/
structure Bundle (U : Ultrafilter ℕ) where
  k : LogScale U
  η : ℝ
  pos : 0 < η
  small : η < 1
  μ : ℕ → Law
  S : ℕ → Set Arch
  center (n) : 1 ∈ S n
  mass (n) : k.height n ^ (2 * η - 1) ≤ (μ n).mass (S n)

end

namespace Bundle

variable {U : Ultrafilter ℕ} (B : Bundle U)

section

def tol := B.k.pow (1 + B.η) (add_pos one_pos B.pos)
def cap := B.k.pow (1 - B.η) (sub_pos.mpr B.small)

def visitor (σ : ℕ → Arch) : Prop := ∀ᶠ n in U, σ n ∈ B.S n

def view (U : Ultrafilter ℕ) (σ : ℕ → Arch) : UltraGerm U ℂ →+* UltraGerm U ℂ :=
  flash U (fun n => (σ n).toAlgHom.toRingHom)

def Light (x : UltraGerm U ℂ) : Prop :=
  B.k.log.Sub (Germ.map₂ (fun n => (B.μ n).h) (seqGerm U id) x)

structure Coherent (x : UltraGerm U ℂ) : Prop where
  light : B.Light x
  near (σ : ℕ → Arch) (h : B.visitor σ) : B.tol.Tiny (view U σ x - x)

end

lemma view_fleck (σ : ℕ → Arch) (x : ℕ → ℂ) :
    view U σ (seqGerm U x) = seqGerm U (fun n => σ n (x n)) := rfl

lemma light_fleck (x : ℕ → ℂ) :
    B.Light (seqGerm U x) ↔
      ∀ c : ℝ, 0 < c → ∀ᶠ n in U, (B.μ n).h (x n) ≤ B.k.height n ^ c := by
  change B.k.log.Sub (seqGerm U (fun n => (B.μ n).h (x n))) ↔ _
  simpa only [Real.norm_of_nonneg (Law.h_nonneg _ _)] using
    B.k.sub_log (fun n => (B.μ n).h (x n))

private lemma of_le (x : ℕ → ℂ) (r : ℕ → ℝ)
    (hr : B.k.log.Sub (seqGerm U r)) (h : ∀ n, (B.μ n).h (x n) ≤ r n) :
    B.Light (seqGerm U x) :=
  hr.mono (Germ.coe_le.mpr (.of_forall fun n =>
    calc ‖(B.μ n).h (x n)‖ = _ := Real.norm_of_nonneg (Law.h_nonneg _ _)
         _ ≤ _ := (h n).trans (le_abs_self _)))

section

variable {B} {x y : UltraGerm U ℂ}

private lemma Light.add (hx : B.Light x) (hy : B.Light y) : B.Light (x + y) := by
  induction x using Germ.inductionOn with | _ x =>
  induction y using Germ.inductionOn with | _ y =>
  exact of_le B (x+y) (fun n => Real.log 2 + ((B.μ n).h (x n) + (B.μ n).h (y n)))
    ((B.k.log.sub_const (Real.log 2)).add (LogScale.Good.add hx hy))
    (fun n => Law.h_add ..)

private lemma Light.mul (hx : B.Light x) (hy : B.Light y) : B.Light (x * y) := by
  induction x using Germ.inductionOn with | _ x =>
  induction y using Germ.inductionOn with | _ y =>
  exact of_le B (x*y) (fun n => (B.μ n).h (x n) + (B.μ n).h (y n))
    (LogScale.Good.add hx hy) (fun n => Law.h_mul ..)

private lemma Light.neg (hx : B.Light x) : B.Light (-x) := by
  induction x using Germ.inductionOn with | _ x =>
  exact of_le B (-x) _ hx (fun n => (Law.h_neg ..).le)

private lemma Light.inv (hx : B.Light x) : B.Light x⁻¹ := by
  induction x using Germ.inductionOn with | _ x =>
  exact of_le B x⁻¹ _ hx (fun n => (Law.h_inv ..).le)

/-- Product formula input: a light sequence looks small at some visitor. -/
private lemma Light.some_view (hx : B.Light x) :
    ∃ σ, B.visitor σ ∧ B.cap.Sub (view U σ x) := by
  induction x using Germ.inductionOn with | _ x =>
  have hη := B.pos
  have h : ∀ᶠ n in U, ∃ σ ∈ B.S n,
      ‖σ (x n)‖ ≤ Real.exp (B.k.height n ^ (1 - 3 * B.η / 2)) := by
    filter_upwards [(B.light_fleck x).mp hx (B.η/4) (by positivity),
      B.k.grows.eventually (eventually_gt_atTop 1)] with n h₁ h₂
    apply (B.μ n).exists_small
    have hk := one_pos.trans h₂
    refine h₁.trans_lt (lt_of_lt_of_le ?_
      (mul_le_mul_of_nonneg_right (B.mass n) (by positivity)))
    rw [← Real.rpow_add hk]
    exact Real.rpow_lt_rpow_of_exponent_lt h₂ (by linarith)
  obtain ⟨σ, hσ⟩ := h.choice
  refine ⟨σ, hσ.mono (fun _ h => h.1),
    (B.cap.sub_seqGerm (fun n => σ n (x n))).mpr ?_⟩
  intro c hc
  filter_upwards [hσ, B.k.pow_gap (show 1 - 3 * B.η / 2 < 1 - B.η by linarith) c⁻¹]
    with n h hg
  exact h.2.trans (Real.exp_le_exp.mpr ((inv_mul_le_iff₀ hc).mp hg))

end

private lemma gap (c : ℝ) : ∀ᶠ n in U, c * B.cap.height n ≤ B.tol.height n :=
  B.k.pow_gap (by linarith [B.pos] : 1-B.η < 1+B.η) c

namespace Coherent

variable {B} {x y : UltraGerm U ℂ}

private lemma low (hx : B.Coherent x) {σ} (hs : B.visitor σ) :
    B.cap.Low (view U σ x - x) :=
  ((hx.near σ hs).toLow.stepDn B.gap).toLow

lemma tame (hx : B.Coherent x) : B.cap.Sub x := by
  obtain ⟨σ, hs, hg⟩ := hx.light.some_view
  simpa using hg.sub (hx.low hs).toSub

private lemma not_low (hx : B.Coherent x) (hx0 : x ≠ 0) : ¬ B.cap.Low x := by
  intro h
  obtain ⟨σ, hs, hg⟩ := hx.light.inv.some_view
  rw [map_inv₀] at hg
  have hv : B.cap.Low (view U σ x) := by simpa using (hx.low hs).add h
  exact (B.cap.low_iff_not_sub_inv ((map_ne_zero _).mpr hx0)).mp hv hg

lemma separate (hx : B.Coherent x) (ht : B.tol.Tiny x) : x = 0 :=
  by_contra fun hx0 => hx.not_low hx0 (ht.toLow.stepDn B.gap).toLow

lemma mild (hx : B.Coherent x) : B.tol.Mild x :=
  (hx.tame.toMild.stepUp B.gap).toMild

private lemma view_mild (hx : B.Coherent x) {σ} (hs : B.visitor σ) :
    B.tol.Mild (view U σ x) := by simpa using (hx.near σ hs).isMild.add hx.mild

private lemma add (hx : B.Coherent x) (hy : B.Coherent y) : B.Coherent (x+y) :=
  ⟨hx.light.add hy.light, fun σ hs => by
    rw [map_add, add_sub_add_comm]
    exact (hx.near σ hs).add (hy.near σ hs)⟩

private lemma neg (hx : B.Coherent x) : B.Coherent (-x) :=
  ⟨hx.light.neg, fun σ hs => by simpa [sub_eq_add_neg, add_comm] using (hx.near σ hs).neg⟩

private lemma mul_together {x' y' : UltraGerm U ℂ} (hx : B.tol.Tiny (x - x'))
    (hy : B.tol.Tiny (y - y')) (mx : B.tol.Mild x) (my : B.tol.Mild y') :
    B.tol.Tiny (x*y - x'*y') := by
  simpa [mul_sub, sub_mul] using (mx.mul_tiny hy).add (hx.tiny_mul my)

private lemma mul (hx : B.Coherent x) (hy : B.Coherent y) : B.Coherent (x*y) :=
  ⟨hx.light.mul hy.light, fun σ hs => by
    rw [map_mul]
    exact mul_together (hx.near σ hs) (hy.near σ hs) (hx.view_mild hs) hy.mild⟩

private lemma inv (hx : B.Coherent x) : B.Coherent x⁻¹ := by
  refine ⟨hx.light.inv, fun σ hs => ?_⟩
  by_cases h : x = 0
  · rw [h, inv_zero, map_zero, sub_self]; exact B.tol.good_zero
  have hv : view U σ x ≠ 0 := (map_ne_zero _).mpr h
  have hxu : B.tol.Mild x⁻¹ := by
    by_contra he
    exact h (hx.separate ((B.tol.tiny_iff_not_mild_inv h).mpr he))
  have hvu : B.tol.Mild (view U σ x)⁻¹ := by
    by_contra he
    apply h
    apply hx.separate
    simpa using ((B.tol.tiny_iff_not_mild_inv hv).mpr he).sub (hx.near σ hs)
  rw [map_inv₀, inv_sub_inv' hv h, ← neg_sub]
  exact (hvu.mul_tiny (hx.near σ hs).neg).tiny_mul hxu

end Coherent

def field : Subfield (UltraGerm U ℂ) := {
  carrier := {x | B.Coherent x}
  , add_mem' := Coherent.add
  neg_mem' := Coherent.neg
  mul_mem' := Coherent.mul
  inv_mem' _ := Coherent.inv
  zero_mem' :=
    ⟨of_le B 0 0 B.k.log.good_zero (fun _ => (Law.h_zero _).le),
      fun _ _ => by rw [map_zero, sub_self]; exact B.tol.good_zero⟩
  one_mem' :=
    ⟨of_le B 1 0 B.k.log.good_zero (fun _ => (Law.h_one _).le),
      fun _ _ => by rw [map_one, sub_self]; exact B.tol.good_zero⟩ }

lemma mem_field (x : UltraGerm U ℂ) : x ∈ B.field ↔ B.Coherent x := .rfl

lemma integer_mem (z : ℕ → ℤ)
    (hz : ∀ c : ℝ, 0 < c → ∀ᶠ n in U, |(z n : ℝ)| ≤ B.k.height n ^ c) :
    seqGerm U (fun n => (z n : ℂ)) ∈ B.field :=
  ⟨(B.light_fleck _).mpr (fun c hc =>
      (hz c hc).mono fun n h => ((B.μ n).h_int_le_norm (z n)).trans h),
   fun σ _ => by
    simp_rw [view_fleck, map_intCast, sub_self]
    exact B.tol.good_zero⟩

/-- An approximation to a fixed value. -/
def Shadow (x : UltraGerm U ℂ) (z : ℂ) : Prop :=
  x ∈ B.field ∧ B.tol.Tiny (x - constGerm U z)

namespace Shadow

variable {B} {x y : UltraGerm U ℂ} {z w : ℂ}

private lemma zero : B.Shadow 0 0 :=
  ⟨zero_mem _, by rw [map_zero, sub_self]; exact B.tol.good_zero⟩

private lemma one : B.Shadow 1 1 :=
  ⟨one_mem _, by rw [map_one, sub_self]; exact B.tol.good_zero⟩

private lemma add (hx : B.Shadow x z) (hy : B.Shadow y w) : B.Shadow (x+y) (z+w) :=
  ⟨add_mem hx.1 hy.1, by rw [map_add, add_sub_add_comm]; exact hx.2.add hy.2⟩

private lemma neg (hx : B.Shadow x z) : B.Shadow (-x) (-z) :=
  ⟨neg_mem hx.1, by simpa [sub_eq_add_neg, add_comm] using hx.2.neg⟩

private lemma mul (hx : B.Shadow x z) (hy : B.Shadow y w) : B.Shadow (x*y) (z*w) :=
  ⟨mul_mem hx.1 hy.1, by
    rw [map_mul]
    exact Coherent.mul_together hx.2 hy.2 (Coherent.mild hx.1) (B.tol.sub_const w).toMild⟩

lemma unique (hx : B.Shadow x z) (hy : B.Shadow y z) : x = y :=
  sub_eq_zero.mp <| Coherent.separate (B := B) (sub_mem hx.1 hy.1)
    (by simpa using hx.2.sub hy.2)

private lemma inv (hx : B.Shadow x z) : B.Shadow x⁻¹ z⁻¹ := by
  by_cases h : z = 0
  · subst z
    rw [hx.unique zero, inv_zero, inv_zero]
    exact zero
  have hg : constGerm U z ≠ 0 := (map_ne_zero _).mpr h
  have mi : B.tol.Mild (constGerm U z)⁻¹ := by
    rw [← map_inv₀]
    exact (B.tol.sub_const _).toMild
  have hn : x ≠ 0 := by
    intro he
    subst x
    apply (B.tol.tiny_iff_not_mild_inv hg).mp _ mi
    simpa using hx.2.neg
  have xi := inv_mem hx.1
  refine ⟨xi, ?_⟩
  rw [map_inv₀, inv_sub_inv' hn hg, ← neg_sub]
  exact ((Coherent.mild xi).mul_tiny hx.2.neg).tiny_mul mi

lemma views (hx : B.Shadow x z) {σ} (hs : B.visitor σ) :
    B.tol.Tiny (view U σ x - constGerm U z) := by
  simpa using (Coherent.near hx.1 σ hs).add hx.2

lemma close {x : ℕ → ℂ} (hx : B.Shadow (seqGerm U x) z) :
    ∀ᶠ n in U, ∀ σ ∈ B.S n, dist (σ (x n)) z ≤ Real.exp (-B.tol.height n) := by
  by_contra! he
  obtain ⟨σ, hσ⟩ := he.choice
  have hv := hx.views (σ := σ) (hσ.mono fun _ h => h.1)
  obtain ⟨n, ⟨-, hn⟩, h⟩ := (hσ.and ((B.tol.tiny_seqGerm (fun n => σ n (x n)-z)).mp hv 1 one_pos)).exists
  apply hn.not_ge
  simpa [dist_eq_norm_sub] using h

end Shadow

lemma shadow_of_close (x : ℕ → ℂ) (z : ℂ)
    (h : B.Light (seqGerm U x)) (a : ℝ) (ha : 1 + B.η < a)
    (hc : ∀ᶠ n in U, ∀ σ ∈ B.S n, dist (σ (x n)) z ≤ Real.exp (-(B.k.height n ^ a))) :
    B.Shadow (seqGerm U x) z := by
  have hv (σ : ℕ → Arch) (hs : B.visitor σ) : B.tol.Tiny (view U σ (seqGerm U x) - constGerm U z) := by
    refine (B.tol.tiny_seqGerm (fun n => σ n (x n)-z)).mpr fun c _ => ?_
    filter_upwards [hc, hs, B.k.pow_gap ha c] with n hn hs hg
    rw [← dist_eq_norm_sub, neg_mul]
    exact (hn _ hs).trans (Real.exp_le_exp.mpr (neg_le_neg hg))
  have ht : B.tol.Tiny (seqGerm U x - constGerm U z) := hv (fun _ => 1) (.of_forall B.center)
  exact ⟨⟨h, fun σ hs => by simpa using (hv σ hs).sub ht⟩, ht⟩

/-- Extend given shadows on generators to an embedding of the original
field into the field of coherent sequences. -/
lemma extend (K : IntermediateField ℚ ℂ) (s : Set K)
    (hg : IntermediateField.adjoin ℚ s = ⊤)
    (hs : ∀ x ∈ s, ∃ a, B.Shadow a (x : ℂ)) :
    ∃ f : K →+* B.field, ∀ x, B.Shadow (f x) x := by
  let F : Subfield K := {
    carrier := {x | ∃ a, B.Shadow a (x : ℂ)}
    , add_mem' := fun ⟨_,hx⟩ ⟨_,hy⟩ => ⟨_, hx.add hy⟩
    mul_mem' := fun ⟨_,hx⟩ ⟨_,hy⟩ => ⟨_, hx.mul hy⟩
    zero_mem' := ⟨_, .zero⟩
    one_mem' := ⟨_, .one⟩
    neg_mem' := fun ⟨_,hx⟩ => ⟨_, hx.neg⟩
    inv_mem' := fun _ ⟨_,hx⟩ => ⟨_, hx.inv⟩
  }
  have leF : ⊤ ≤ F.toIntermediateField (K := ℚ) (SubfieldClass.ratCast_mem F) := by
    rw [← hg]
    exact IntermediateField.adjoin_le_iff.mpr hs
  choose a ha using show ∀ x : K, ∃ a, B.Shadow a (x : ℂ) from fun x => leF trivial
  exact ⟨{
    toFun x := ⟨a x, (ha x).1⟩
    map_zero' := Subtype.ext ((ha 0).unique .zero)
    map_one' := Subtype.ext ((ha 1).unique .one)
    map_add' x y := Subtype.ext ((ha _).unique ((ha x).add (ha y)))
    map_mul' x y := Subtype.ext ((ha _).unique ((ha x).mul (ha y)))
  }, ha⟩

end Bundle
end Approximation
end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Approximation.Packets
section

/-! # Single-scale packets from sheets

Given a counterexample, invoke sheets (on the coordinates), stations
(on the logarithms), and the product-formula service. Choose the
parameters and a recurrent pivot set. This gives a sequence of
single-scale datasets (`ScalePacket`). We keep the distinguished moving
coordinate equal to its original value.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Approximation

open PolynomialGap Orbit Places Filter

variable {ι : Type} {K : IntermediateField ℚ ℂ}

section

abbrev Pivots (J : Finset ι) := Option (↥J)

/-- One scale's data towards building a ApproxData.
`c` controls sizes and will eventually tend to zero.
-/
structure ScalePacket (good : Law → Prop) (y z : Option ι → K) (i₀ : Option ι)
    (J : Finset ι) (η c : ℝ) where
  k : ℕ
  large : 2 ≤ k
  d : ℕ
  depth : (k : ℝ)^η ≤ 2^d ∧ 2^d ≤ (k : ℝ)^(2*η)
  p : ℕ
  pos : 0 < p
  W : Matrix (Option ι) (Pivots J) ℤ
  pivot (j) : W (col J j) j = p
  offdiag {j j'} : j ≠ j' → W (col J j) j' = 0
  p_size : (p : ℝ) ≤ (k : ℝ)^c
  W_size (i j) : |(W i j : ℝ)| ≤ (k : ℝ)^c

  μ : Law
  approved : good μ
  event : (Pivots J → ℤ) → Set Arch
  mass (u) : (k : ℝ)^(2*η-1) ≤ μ.mass (event u)
  center : 1 ∈ event 0
  fixes {u σ} : σ ∈ event u → σ Complex.I = Complex.I

  sample : K → ℂ
  moves : sample (y i₀) = y i₀
  height : ∀ a ∈ Set.range y ∪ Set.range z, μ.h (sample a) ≤ (k : ℝ)^c
  close {u σ} : σ ∈ event u → ∀ a ∈ Set.range y ∪ Set.range z,
    dist (σ (sample a)) a ≤ Real.exp (-((k : ℝ)^(1+2*η)))
  rel (i) : (p : ℂ) * sample (z i) = ∑ j, (W i j : ℂ) * sample (z (col J j))

  L : Arch → Option ι → ℂ
  period {u σ} : σ ∈ event u → L σ none = (2 * (Real.pi : ℂ) * Complex.I)
  exp {u σ} : σ ∈ event u → ∀ i, Complex.exp (L σ i) = σ (sample (y i))
  L_close {u σ} : σ ∈ event u → ∀ i,
    dist (L σ i) (z i) ≤ Real.exp (-((k : ℝ)^(1+η)))
  linear {u σ} : σ ∈ event u → ∀ i,
    (p : ℂ) * L σ i = ∑ j, (W i j : ℂ) * L σ (col J j)
  shoot {u σ} : σ ∈ event u → ∀ i,
    σ (Complex.exp ((L 1 i + (2 * (Real.pi : ℂ) * Complex.I) * (W.mulVec u i : ℂ)) / 2^d)) =
      Complex.exp (L σ i / 2^d)

end

private lemma fixed {d : ℕ} (hd : 2 ≤ d) (σ : Arch) (m : ℤ)
    (h : σ (Complex.exp (((2 * (Real.pi : ℂ) * Complex.I) + (2 * (Real.pi : ℂ) * Complex.I) * (4*m)) / 2^d)) = Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) / 2^d)) :
    σ Complex.I = Complex.I := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
  have raise (x : ℂ) : Complex.exp (x / 2^(2+e)) ^ (2^e : ℕ) = Complex.exp (x / 4) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    ring
  have H : σ (Complex.exp (((2 * (Real.pi : ℂ) * Complex.I) + (2 * (Real.pi : ℂ) * Complex.I) * (4*m))/4)) = Complex.exp ((2 * (Real.pi : ℂ) * Complex.I)/4) := by
    rw [← raise, ← raise, map_pow, h]
  have eq : Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) / 4) = Complex.I := by
    rw [show (2 * (Real.pi : ℂ) * Complex.I) / 4 = (Real.pi:ℂ) / 2 * Complex.I by ring]
    exact Complex.exp_pi_div_two_mul_I
  rw [add_div, Complex.exp_add, show (2 * (Real.pi : ℂ) * Complex.I) * (4*m)/4 = m * (2 * (Real.pi : ℂ) * Complex.I) by ring, Complex.exp_int_mul,
    Complex.exp_two_pi_mul_I, one_zpow, mul_one, eq] at H
  exact H

section

variable {good : Law → Prop} {y z : Option ι → K} {i₀ : Option ι} {η c : ℝ}
variable {t : Type} [Fintype t] {x : t → ℂ} {m : ℕ} {idx : Fin m → t}

set_option maxHeartbeats 800000 in
private theorem produce_day (S : Family x idx) (ℓ : K → t)
    (slot : ∀ a ∈ Set.range y ∪ Set.range z, x (ℓ a) = (a : ℂ))
    (hit : ℓ (y i₀) ∈ Set.range idx)
    {n R d : ℕ} (s : SheetOrbit S (ℓ ∘ z) (ℓ ∘ y) n R)
    (μ : Law) (approved : good μ)
    (mass : ∀ u, (S.k n : ℝ)^(2*η-1) ≤ μ.mass (packet s d u))
    (height : ∀ i, μ.h (S.w n (x ∘ idx) i) ≤ (S.k n : ℝ)^c)
    (size : 4 * (R : ℝ) ≤ (S.k n : ℝ)^c)
    (depth : (S.k n : ℝ)^η ≤ 2^d ∧ 2^d ≤ (S.k n : ℝ)^(2*η))
    (hd : 2 ≤ d) (margin : 2*η ≤ S.ξ) :
    ∃ P : ScalePacket good y z i₀ s.J η c, P.k = S.k n := by
  have hk : (1:ℝ) ≤ S.k n := by exact_mod_cast one_le_two.trans (S.k_large n)
  have shrink {u v : ℝ} (hu : v ≤ u) :
      Real.exp (-((S.k n : ℝ) ^ (1+u))) ≤ Real.exp (-((S.k n : ℝ) ^ (1+v))) :=
    Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow_of_exponent_le hk
      (add_le_add_right hu 1)))
  have cball := Metric.mem_ball_self (x := x ∘ idx) (S.sheet n).radius
  refine ⟨{
    k := S.k n
    large := S.k_large n
    d := d
    depth := depth
    p := 4*s.p
    pos := mul_pos (by decide) s.pos
    W := (4:ℤ) • s.W
    pivot := fun j => by simp [s.pivot]
    offdiag := fun h => by simp [s.offdiag h]
    p_size := by
      push_cast
      exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr s.bound) (by norm_num)) size
    W_size := fun i j => by
      apply le_trans _ size
      rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat, abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 4)]
      gcongr
      simpa using (Nat.cast_le (α := ℝ)).mpr (s.height i j)
    μ := μ
    approved := approved
    event := fun u => packet s d ((4:ℤ) • u)
    mass := fun _ => mass _
    center := by rw [smul_zero]; exact one_mem_packet s d
    fixes := fun {u σ} h => by
      have q := h.2.2 none
      rw [s.period cball, s.period h.1, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        Int.cast_mul, Int.cast_ofNat] at q
      exact fixed hd σ _ q
    sample := fun a => S.w n (x ∘ idx) (ℓ a)
    moves := by
      rw [← slot _ (.inl ⟨i₀, rfl⟩)]
      obtain ⟨j,hj⟩ := hit
      rw [← hj]
      exact congrFun ((S.sheet n).base _ cball) j
    height := fun a _ => height (ℓ a)
    close := fun h a ha => by
      rw [h.2.1, ← slot a ha]
      exact (dist_le_pi_dist _ _ (ℓ a)).trans (((S.sheet n).close _ h.1).trans (shrink margin))
    rel := fun i => by
      push_cast
      rw [← Function.comp_apply (f := ℓ), mul_assoc, s.algebraic cball i, Finset.mul_sum]
      simp [mul_assoc]
    L := fun σ => s.L (σ ∘ x ∘ idx)
    period := fun h => s.period h.1
    exp := fun h i => by rw [s.exponential h.1, h.2.1]; rfl
    L_close := fun h i => by
      rw [← slot _ (.inr ⟨i, rfl⟩)]
      exact (s.close h.1 i).trans (shrink (show η ≤ S.ξ / 2 by linarith only [margin]))
    linear := fun h i => by
      push_cast
      rw [mul_assoc, s.logs h.1, Finset.mul_sum]
      simp [mul_assoc]
    shoot := fun h i => by
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_smul]
      exact h.2.2 i
  }, rfl⟩

private lemma find_depth (k : ℝ) (η : ℝ) (hk : 0 < k) (ha : 2 ≤ k^η) :
    ∃ d : ℕ, 2 ≤ d ∧ k^η ≤ 2^d ∧ 2^d ≤ k^(2*η) := by
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near (one_le_two.trans ha) (by norm_num : (1:ℝ) < 2)
  refine ⟨n+1, ?_, hhi.le, ?_⟩
  · cases n with
    | succ _ => omega
    | zero => simpa using (not_lt_of_ge ha) (by simpa using hhi)
  · rw [pow_succ, two_mul, Real.rpow_add hk]
    exact mul_le_mul hlo ha (by norm_num) (by positivity)

private lemma packet_margin {C d : ℕ} {k H ξ : ℝ}
    (hk : 1 ≤ k) (hp : 0 < H)
    (hm : 3*η + 2*η*C ≤ ξ)
    (hs : (2*H)^C ≤ k^η) (hd : 2^d ≤ k^(2*η)) :
    k^(2*η-1) ≤ k^(-(1-ξ)) / (2*H*2^d)^C := by
  have hk' := one_pos.trans_le hk
  rw [le_div_iff₀ (by positivity), mul_pow (2*H)]
  calc
    _ ≤ k^(2*η-1) * (k^η * (k^(2*η))^C) := by gcongr
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hk'.le, ← Real.rpow_add hk', ← Real.rpow_add hk']
      apply Real.rpow_le_rpow_of_exponent_le hk
      linarith

private lemma cheap (S : Family x idx) (C : ℕ) (u : ℝ) (hc : 0 < c) :
    ∀ᶠ n in atTop, u * (2 * (S.H n : ℝ))^C ≤ (S.k n : ℝ)^c := by
  let a := c / (C + 1)
  have ha : 0 < a := by unfold a; positivity
  have eq : a + a*C = c := by unfold a; field_simp; ring
  filter_upwards [S.subpower a ha,
    ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop.comp S.scales)).eventually
      (eventually_ge_atTop (u * 2^C))] with n h h'
  have hp : (0:ℝ) < S.k n := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide) (S.k_large n))
  rw [mul_pow, ← mul_assoc, ← eq, Real.rpow_add hp, Real.rpow_mul_natCast hp.le]
  exact mul_le_mul h' (pow_le_pow_left₀ (by positivity) h C) (by positivity) (by positivity)

variable [Fintype ι]

private lemma choose_margin (C : ℕ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0:ℝ) 1) :
    ∃ η ∈ Set.Ioo (0:ℝ) 1, 3*η + 2*η*C ≤ ξ ∧ 2*η ≤ ξ := by
  let η := ξ / (3 + 2*C)
  have := hξ.1
  have p : 0 < η := by unfold η; positivity
  have eq : η * (3 + 2*C) = ξ := div_mul_cancel₀ _ (by positivity)
  have : 0 ≤ η * C := by positivity
  exact ⟨η, ⟨p, by linarith [hξ.2]⟩, by linarith, by linarith⟩

private theorem many_days [SheetOrbits] [PacketBound]
    (adv : Counterexample y z K.val.toRingHom)
    (hg : Adjustable good)
    (S : Family x idx) (ℓ : K → t)
    (slot : ∀ a ∈ Set.range y ∪ Set.range z, x (ℓ a) = (a : ℂ))
    (hit : ℓ (y i₀) ∈ Set.range idx) :
    ∃ η ∈ Set.Ioo (0:ℝ) 1, ∀ (c : ℝ), 0 < c → ∀ N : ℕ,
      ∃ (J : Finset ι) (P : ScalePacket good y z i₀ J η c), N ≤ P.k := by
  obtain ⟨C, -, serve⟩ := PacketBound.has hg S (ℓ ∘ z) (ℓ ∘ y)
  obtain ⟨A, ha⟩ := SheetOrbits.has S (ℓ ∘ z) (ℓ ∘ y)
    ((slot _ (.inr ⟨none, rfl⟩)).trans adv.tau) (by
      intro i
      rw [Function.comp_apply, Function.comp_apply, slot _ (.inr ⟨i,rfl⟩),
          slot _ (.inl ⟨i,rfl⟩)]
      exact adv.exp i)
  obtain ⟨η, hη, hm, margin⟩ := choose_margin C S.hξ
  refine ⟨η, hη, fun c hc N => ?_⟩
  apply (eventually_const (f := (atTop : Filter ℕ))).mp
  filter_upwards [ha, cheap S A 4 hc, cheap S C 1 hη.1, cheap S C 1 hc,
    S.scales.eventually (eventually_ge_atTop N),
    ((tendsto_rpow_atTop hη.1).comp (tendsto_natCast_atTop_atTop.comp S.scales)).eventually
      (eventually_ge_atTop 2)] with n hs size h₁ h₂ large high
  rw [one_mul] at h₁ h₂
  obtain ⟨s⟩ := hs
  have hk : (1:ℝ) ≤ S.k n := by exact_mod_cast one_le_two.trans (S.k_large n)
  have hH : (0:ℝ) < S.H n := by exact_mod_cast (show 0 < S.H n from S.hH n)
  obtain ⟨d, hd, depth⟩ := find_depth _ η (one_pos.trans_le hk) high
  obtain ⟨μ, approve, ht, mass⟩ := serve n s d
  obtain ⟨P, eq⟩ := produce_day S ℓ slot hit s μ approve
    (fun u => (packet_margin hk hH hm h₁ depth.2).trans (mass u))
    (fun i => (ht i).trans h₂) (by push_cast; exact size) depth hd margin
  exact ⟨_, P, eq.symm ▸ large⟩

end

section

/-- Run of Days, with a constant set of pivots. -/
structure PacketSequence (good : Law → Prop) (y z : Option ι → K) (i₀ : Option ι) where
  J : Finset ι
  η : ℝ
  margin : η ∈ Set.Ioo (0:ℝ) 1
  c : ℕ → ℝ
  cheap : Tendsto c atTop (nhds 0)
  day (n : ℕ) : ScalePacket good y z i₀ J η (c n)
  grows (n : ℕ) : n ≤ (day n).k

end

theorem calendar [PolynomialGap.Sheets] [SheetOrbits] [PacketBound] {good : Law → Prop} (hg : Adjustable good)
    [Fintype ι] {y z : Option ι → K} (adv : Counterexample y z K.val.toRingHom)
    (i₀ : Option ι) (ht : Transcendental ℚ (y i₀ : ℂ)) :
    Nonempty (PacketSequence good y z i₀) := by
  classical
  let t := Set.range y ∪ Set.range z
  let := ((Set.finite_range y).union (Set.finite_range z)).fintype
  let x : t → ℂ := fun a => (a.val : ℂ)
  let ℓ (a : K) : t := if h : a ∈ t then ⟨a,h⟩ else ⟨_,.inl ⟨i₀,rfl⟩⟩
  have slot : ∀ a ∈ t, x (ℓ a) = (a : ℂ) := by intro a ha; simp [x, ℓ, ha]
  obtain ⟨m, idx, hit, S⟩ := PolynomialGap.Sheets.has x (ℓ (y i₀)) (by rw [slot _ (.inl ⟨_,rfl⟩)]; exact ht)
  obtain ⟨S⟩ := S
  obtain ⟨η, hη, run⟩ := many_days adv hg S ℓ slot hit
  let e (r : ℕ) := 1 / ((r : ℝ) + 1)
  choose slots witness using fun r => run (e r) (by unfold e; positivity) r
  obtain ⟨J, inf⟩ := Finite.exists_infinite_fiber slots
  choose g hgJ hg using (Set.infinite_coe_iff.mp inf).exists_gt
  have exists_day (n : ℕ) : ∃ P : ScalePacket good y z i₀ J η (e (g n)), n ≤ P.k := by
    rw [← (show slots (g n) = J from hgJ n)]
    obtain ⟨P,hP⟩ := witness (g n)
    exact ⟨P,(hg n).le.trans hP⟩
  choose day grows using exists_day
  exact ⟨⟨J, η, hη, e ∘ g,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_atTop_mono (fun n => (hg n).le) tendsto_id),
    day, grows⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel.Approximation

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Approximation.Construction
section

/-! # Construction of arithmetic approximation data

Starting with a counterexample from the Ax step, use a sequence of
packets to construct coherent approximations. Verify the
transversality condition using derivations in an ultraproduct.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open ArithmeticPlane Places Orbit PolynomialGap

namespace Approximation

open MovingFlags Filter

variable {ι : Type} {K : IntermediateField ℚ ℂ}
variable {good : Law → Prop} {y z : Option ι → K} {i₀ : Option ι}

private def dlog (D : Derivation ℚ ℂ ℂ) : ℂ →+ ℂ where
  toFun x := D (Complex.exp x) / Complex.exp x
  map_zero' := by simp
  map_add' x y := by
    rw [Complex.exp_add, D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring

private lemma on_plane {J : Finset ι} {η c : ℝ}
    (P : ScalePacket good y z i₀ J η c) (D : Derivation ℚ ℂ ℂ) (i) :
    let r := disc (P.sample ∘ y) (P.sample ∘ z) D
    r i = ∑ j, r (col J j) * ((P.W i j : ℂ)/P.p) := by
  have rel := congrArg D (P.rel i)
  have log := congrArg (dlog D) (P.linear P.center i)
  simp only [← nsmul_eq_mul, ← zsmul_eq_mul, map_sum, map_nsmul, map_zsmul] at rel log
  have h k : dlog D (P.L 1 k) = D (P.sample (y k)) / P.sample (y k) := by
    change D (Complex.exp _) / _ = _
    rw [P.exp P.center]; rfl
  simp only [h, nsmul_eq_mul, zsmul_eq_mul] at rel log
  simp only [disc_apply, Function.comp_apply, ← mul_div_assoc, ← Finset.sum_div]

  have hp : (P.p : ℂ) ≠ 0 := by exact_mod_cast P.pos.ne'
  rw [eq_div_iff hp, mul_comm _ (P.p : ℂ), mul_sub, rel, log, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by rw [← mul_sub, mul_comm])

private abbrev U := hyperfilter ℕ

local instance : Module ℚ (UltraGerm U ℂ) := Algebra.toModule

private def tang (D : Derivation ℚ ℂ ℂ) : Derivation ℚ (UltraGerm U ℂ) (UltraGerm U ℂ) :=
  let f : UltraGerm U ℂ →+ UltraGerm U ℂ := {
    toFun := Germ.map D
    map_zero' := Germ.coe_eq.mpr (.of_forall (fun _ => map_zero D))
    map_add' x y := by
      induction x using Germ.inductionOn; induction y using Germ.inductionOn
      exact Germ.coe_eq.mpr (.of_forall (fun _ => map_add ..))
  }
  Derivation.mk' { f with map_smul' := map_rat_smul f } (by
    intro x y
    induction x using Germ.inductionOn; induction y using Germ.inductionOn
    rw [smul_eq_mul, smul_eq_mul]
    exact Germ.coe_eq.mpr (.of_forall (fun _ => D.leibniz ..)))

namespace PacketSequence

variable (C : PacketSequence good y z i₀)

private def samples (a : K) (n : ℕ) := (C.day n).sample a
private def dir (i) (j : Pivots C.J) (n) :=
  ((C.day n).W i j : ℂ) / (C.day n).p

private lemma span_all [Fintype ι]
    (adv : Counterexample y z K.val.toRingHom) (ht : Transcendental ℚ (y i₀ : ℂ))
    (f : K →+* UltraGerm U ℂ)
    (hf : ∀ a ∈ Set.range y ∪ Set.range z, f a = seqGerm U (C.samples a)) :
    LinearMap.range (disc (f ∘ y) (f ∘ z)) ⊔
      Submodule.span (UltraGerm U ℂ) (Set.range fun j i => seqGerm U (C.dir i j)) = ⊤ := by
  obtain ⟨D, hD⟩ : ∃ D : Derivation ℚ ℂ ℂ, D (y i₀) ≠ 0 := by
    by_contra! h
    exact ht (FieldDerivation.isAlgebraic_iff_deriv_zero.mpr h)
  let t := tang D
  apply adv.ax f t
  · intro j i
    apply Germ.coe_eq.mpr
    refine .of_forall fun n => ?_
    change D (C.dir i j n) = 0
    simp [dir, Derivation.leibniz_div]
  · let r i n :=
      disc ((C.day n).sample ∘ y) ((C.day n).sample ∘ z) D i
    apply (Submodule.mem_span_range_iff_exists_fun _).mpr
    refine ⟨fun j => seqGerm U (r (col C.J j)), ?_⟩
    funext i
    rw [Finset.sum_apply, disc_apply, Function.comp_apply, Function.comp_apply,
      hf _ (.inl ⟨i,rfl⟩), hf _ (.inr ⟨i,rfl⟩)]
    change ∑ j, Germ.coeRingHom U.toFilter
      (r (col C.J j) * C.dir i j) = seqGerm U (r i)
    rw [← map_sum]
    apply Germ.coe_eq.mpr
    refine .of_forall fun n => ?_
    rw [Finset.sum_apply]
    exact (on_plane (C.day n) D i).symm
  · refine ⟨i₀, ?_⟩
    rw [hf _ (.inl ⟨_,rfl⟩)]
    intro h
    have H : (fun n => D ((C.day n).sample (y i₀))) =ᶠ[U] (fun _ => 0) := Germ.coe_eq.mp h
    obtain ⟨n, hn⟩ := H.exists
    exact hD (by rwa [← (C.day n).moves])

private lemma k_grows : Tendsto (fun n => (C.day n).k) U atTop :=
  (tendsto_atTop_mono C.grows tendsto_id).mono_left Nat.hyperfilter_le_atTop

private def bundle : Bundle U where
  k := ⟨fun n => (C.day n).k, tendsto_natCast_atTop_atTop.comp C.k_grows⟩
  η := C.η
  pos := C.margin.1
  small := C.margin.2
  μ n := (C.day n).μ
  S n := {σ | ∃ u, σ ∈ (C.day n).event u}
  center n := ⟨0,(C.day n).center⟩
  mass n := ((C.day n).mass 0).trans ((C.day n).μ.mass_mono (fun _ h => ⟨0,h⟩))

private lemma save (r : ℝ) (hr : 0 < r) :
    ∀ᶠ n in U, ((C.day n).k : ℝ) ^ C.c n ≤ C.bundle.k.height n ^ r := by
  have := C.cheap.mono_left Nat.hyperfilter_le_atTop
  filter_upwards [this.eventually (ge_mem_nhds hr)] with n hn
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one_le_two.trans (C.day n).large) hn

private lemma shadow (a : K) (ha : a ∈ Set.range y ∪ Set.range z) :
    C.bundle.Shadow (seqGerm U (C.samples a)) a :=
  C.bundle.shadow_of_close _ _
    ((C.bundle.light_fleck _).mpr (fun r hr => (C.save r hr).mono fun n hn =>
      ((C.day n).height a ha).trans hn))
    (1+2*C.bundle.η) (by linarith [C.bundle.pos])
    (.of_forall fun n _ ⟨_,h⟩ => (C.day n).close h a ha)

private theorem finish [Fintype ι] (adv : Counterexample y z K.val.toRingHom)
    (ht : Transcendental ℚ (y i₀ : ℂ)) :
    ∃ P : ApproxData (Pivots C.J) y z U, ∀ n, good (P.μ n) := by
  -- Embed K coherently
  obtain ⟨f, hf⟩ := C.bundle.extend K _ adv.generated (fun a ha => ⟨_, C.shadow a ha⟩)
  have lift_eq (a) (ha : a ∈ Set.range y ∪ Set.range z) :
      (f a : UltraGerm U ℂ) = seqGerm U (C.samples a) :=
    (hf a).unique (C.shadow a ha)
  have rep (a : K) : ∃ v, (f a : UltraGerm U ℂ) = seqGerm U v ∧
      (a ∈ Set.range y ∪ Set.range z → v = C.samples a) := by
    by_cases ha : a ∈ Set.range y ∪ Set.range z
    · exact ⟨_, lift_eq a ha, fun _ => rfl⟩
    · exact ⟨_, (Quotient.out_eq _).symm, fun h => (ha h).elim⟩
  choose eval lift eval_eq using rep
  have sh (a) : C.bundle.Shadow (seqGerm U (eval a)) a := by rw [← lift]; exact hf a

  -- The plane in the coherent field
  have ps (r : ℝ) (hr : 0 < r) := (C.save r hr).mono fun n hn => (C.day n).p_size.trans hn
  have ws (r : ℝ) (hr : 0 < r) := (C.save r hr).mono fun n hn i j =>
    ((C.day n).W_size i j).trans hn
  have pm : seqGerm U (fun n => ((C.day n).p : ℂ)) ∈ C.bundle.field := by
    simpa using C.bundle.integer_mem (fun n => (C.day n).p) (by simpa using ps)
  have qm (i j) : seqGerm U (C.dir i j) ∈ C.bundle.field :=
    div_mem (C.bundle.integer_mem _ (fun r hr => (ws r hr).mono fun _ h => h i j)) pm

  -- Assemble
  exact ⟨{
    adv := adv
    k := fun n => (C.day n).k
    k_large := fun n => (C.day n).large
    k_grows := C.k_grows
    η := C.η
    margin := C.margin
    d := fun n => (C.day n).d
    depth := fun n => (C.day n).depth
    p := fun n => (C.day n).p
    pos := fun n => (C.day n).pos
    W := fun n => (C.day n).W
    pivot := col C.J
    pivot_injective := Option.map_injective Subtype.val_injective
    pivot_none := ⟨none,rfl⟩
    diag := fun n => (C.day n).pivot
    offdiag := fun n => (C.day n).offdiag
    p_small := ps
    W_small := ws
    μ := fun n => (C.day n).μ
    packet := fun n => (C.day n).event
    mass := fun n u => le_trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast one_le_two.trans (C.day n).large)
      (show C.η-1 ≤ 2*C.η-1 by linarith [C.margin.1])) ((C.day n).mass u)
    center := fun n => (C.day n).center
    fixes := fun {n} => (C.day n).fixes
    eval := eval
    height := fun a =>
      (C.bundle.light_fleck _).mp ((C.bundle.mem_field _).mp (sh a).1).light
    close := fun a => (sh a).close.mono fun _ h _ σ hs => h σ ⟨_,hs⟩
    L := fun n => (C.day n).L
    period := fun {n} => (C.day n).period
    exp := fun {n _ _} h i => by rw [eval_eq _ (.inl ⟨i,rfl⟩)]; exact (C.day n).exp h i
    L_close := fun {n} => (C.day n).L_close
    linear := fun {n} => (C.day n).linear
    shoot := fun {n} => (C.day n).shoot
    M := C.bundle.field
    lift := f
    lift_eq := lift
    Q := Matrix.of (fun i j => ⟨_, qm i j⟩)
    Q_eq := fun _ _ => rfl
    p_mem := pm
    tame := fun a ha => by
      have h := ((C.bundle.mem_field _).mp ha).tame
      simpa only [one_mul] using! (C.bundle.cap.sub_seqGerm a).mp h 1 one_pos
    transverse := (Ax.disc_cover_map_iff _ _ _ C.bundle.field.subtype).mp
      (C.span_all adv ht (C.bundle.field.subtype.comp f) lift_eq)
  }, fun n => (C.day n).approved⟩

end PacketSequence
end Approximation

theorem NoCounterexample.of_estimates :
    PolynomialGap.Sheets → SheetOrbits → PacketBound → NoApproxData → NoCounterexample := by
  rintro sheets stations service ⟨good, hg, no⟩ ι _ K y z adv
  obtain ⟨i, hi⟩ := adv.mov
  obtain ⟨C⟩ := Approximation.calendar hg adv i hi
  obtain ⟨P, hP⟩ := C.finish adv hi
  exact no ι _ K y z _ P hP

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Index
section

namespace OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap

open Real Metric Filter MvPolynomial
open PeriodRelations.Specialization.Polydisc
open OAI.NumberTheory.Transcendence.Arith Dioph
open scoped Topology

variable {m : ℕ}

lemma dense : Dense {a : Fin m → ℂ | AlgebraicIndependent ℚ a} := by
  obtain ⟨E,count,ne,h⟩ := MumfordTate.Spec.Most.ai (r := m)
  exact (MumfordTate.Spec.dense_avoid count ne).mono (fun _ ha ↦ h _ ha)

variable {P : MvPolynomial (Fin m) ℤ} {a : Fin m → ℂ}

lemma ic_inj : Function.Injective ic := FaithfulSMul.algebraMap_injective ℤ ℂ

-- Large-box log sup in bits is at least radius in bits times degree:
-- take top coefficient on each ray. These bound the top homogeneous
-- part throughout the unit disk, where integrality takes over.
open Shared.LinearNormalization in
lemma outer_degree {b A : ℝ} (h : Bound ic P 0 b A) (ne : P ≠ 0) :
    b * P.totalDegree ≤ A := by
  classical
  have deg : (map ic P).totalDegree = P.totalDegree := by
    rw [totalDegree, support_map_of_injective P ic_inj]; rfl
  have comp (n) : homogeneousComponent n (map ic P) =
      map ic (homogeneousComponent n P) := by
    ext
    simp [coeff_map, coeff_homogeneousComponent, apply_ite ic]
  refine sub_nonneg.mp (Bound.small_int_nonneg ?_ (topComponent_ne_zero ne))
  intro v hv
  have vb (i) : ‖v i‖ ≤ 1 := by simpa using hv i
  have c := (h.on_ray vb).coeff P.totalDegree
  have ray_eq : ray ic 0 v P = line (map ic P) 0 v :=
    (ray_map ic (RingHom.id ℂ) 0 v P).symm
  have top := coeff_line_totalDegree (map ic P) (0 : Fin m → ℂ) v
  rw [deg, comp, eval_map] at top
  rw [ray_eq, top] at c
  exact c

lemma point {r R A : ℝ} {x} (hr : ((2 : ℝ) ^ (r : ℝ)) < R)
    (hx : Disc a r x) (high : ((2 : ℝ) ^ (A : ℝ)) < ‖eval₂Hom ic x P‖) :
    ∃ y ∈ ball a R, AlgebraicIndependent ℚ y ∧ log 2 * A ≤ log ‖aeval y P‖ := by
  have cont : Continuous (fun z : Fin m → ℂ ↦ ‖aeval z P‖) := by
    simpa only [eval_map] using! (map ic P).continuous_eval.norm
  have op : IsOpen (ball a R ∩ {z | ((2 : ℝ) ^ (A : ℝ)) < ‖aeval z P‖}) :=
    isOpen_ball.inter (isOpen_lt continuous_const cont)
  have dist : dist x a ≤ ((2 : ℝ) ^ (r : ℝ)) :=
    (dist_pi_le_iff (bit_pos _).le).mpr fun i ↦ by rw [dist_eq_norm]; exact hx i
  obtain ⟨y,⟨hy,b⟩,ind⟩ := dense.inter_open_nonempty _ op ⟨x,dist.trans_lt hr,high⟩
  refine ⟨y,hy,ind,?_⟩
  rw [mul_comm, ← log_rpow zero_lt_two]
  exact log_le_log (bit_pos _) (le_of_lt b)

lemma budget {A d ρ u v W D : ℝ}
    (ha : 0 ≤ A) (large : 32 * d ≤ A)
    (p : 0 ≤ ρ) (q : ρ ≤ 1/2) (loss : ρ * (W/D) ≤ 1/8)
    (hu : log 2 * (-(A*W/D)) ≤ u) (hv : log 2 * (A/2) ≤ v) :
    d ≤ ρ * u + (1 - ρ) * v := by
  calc
    _ ≤ A * (1/32) := by linarith
    _ ≤ A * (log 2 * ((1-ρ)/2 - ρ * (W/D))) := by
      apply mul_le_mul_of_nonneg_left _ ha
      have b : 1/8 ≤ (1-ρ)/2 - ρ * (W/D) := by linarith
      exact le_trans (by norm_num) (mul_le_mul le_log2 b (by norm_num) log2_pos.le)
    _ = ρ * (log 2 * (-(A*W/D))) + (1 - ρ) * (log 2 * (A/2)) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hu p)
      (mul_le_mul_of_nonneg_left hv (by linarith))

noncomputable def outer := ((2 : ℝ) ^ (32 : ℝ)) + 1

-- Contradiction to ExtractIn yields the two points
lemma weighted {D W r ρ : ℝ}
    (hd : 1 ≤ D)
    (denial : ∀ A, 1 ≤ A → ∀ P, ¬ ExtractIn D 1 W A a P)
    (hr : ((2 : ℝ) ^ (-W : ℝ)) < r)
    (p : 0 ≤ ρ) (q : ρ ≤ 1/2) (loss : ρ * (W/D) ≤ 1/8) :
    Test a r outer ρ := by
  have big : ((2 : ℝ) ^ (32 : ℝ)) < outer := lt_add_one _
  intro P ne
  by_cases deg : P.totalDegree = 0
  · -- constants
    obtain ⟨u,um,ui⟩ := dense.inter_open_nonempty (ball a r)
      isOpen_ball ⟨a, mem_ball_self ((bit_pos _).trans hr)⟩
    obtain ⟨v,vm,vi⟩ := dense.inter_open_nonempty (ball (0 : Fin m → ℂ) outer)
      isOpen_ball ⟨0, mem_ball_self ((bit_pos _).trans big)⟩
    refine ⟨u,um,ui,v,vm,vi,?_⟩
    rw [deg, Nat.cast_zero]
    rw [totalDegree_eq_zero_iff_eq_C] at deg
    rw [deg] at ne ⊢
    rw [aeval_C, aeval_C, ← add_mul, add_sub_cancel, one_mul, eq_intCast, Complex.norm_intCast]
    apply log_nonneg
    have cn : (AddMonoidAlgebra.coeff P) 0 ≠ 0 := fun e ↦ ne (by rw [e, map_zero])
    exact_mod_cast Int.one_le_abs cn
  obtain ⟨A,hA⟩ := exists_sharp ic_inj ne 0 32
  have large := outer_degree hA.bound ne
  have dpos : (1:ℝ) ≤ P.totalDegree := Nat.one_le_cast.mpr (by omega)
  have a1 : 1 ≤ A := by linarith
  have apos := zero_le_one.trans a1
  have tiny : ¬Bound ic P a (-W) (-(A*W/D)) := by
    intro t
    have le := le_mul_of_one_le_left apos hd
    apply denial A a1 P
    exact ⟨ne, by linarith,
      (hA.bound.sub (by norm_num)).mono (by simpa), t⟩
  unfold Bound at tiny
  push Not at tiny
  obtain ⟨u₀,ud,uh⟩ := tiny
  obtain ⟨u,um,ui,cost⟩ := point hr ud uh
  obtain ⟨v₀,vd,vh⟩ := hA.attain
  have lt : ((2 : ℝ) ^ (A/2 : ℝ)) < ((2 : ℝ) ^ (A : ℝ)) :=
    rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  obtain ⟨v,vm,vi,income⟩ := point big vd (lt.trans_le vh)
  exact ⟨u,um,ui,v,vm,vi,budget apos large p q loss cost income⟩

lemma bit_lt {M T : ℝ} (ht : 0 ≤ T) (h : 2*M < T) : ((2 : ℝ) ^ (-T : ℝ)) < exp (-M) := by
  rw [rpow_def_of_pos zero_lt_two, exp_lt_exp, mul_neg, neg_lt_neg_iff]
  exact lt_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_right le_log2 ht)

lemma deny {d M D W : ℝ}
    (h : Gap a d M)
    (hd : 1000 ≤ D) (hm : m ≤ D)
    (cost : extCost D m ≤ d)
    (m1 : 1 ≤ M) (room : 2*M*d < W)
    (short : Short M a) :
    ∀ A, 1 ≤ A → ∀ P, ¬ ExtractIn D 1 W A a P := by
  have pos : 0 < extCost D m := by unfold extCost; positivity
  have hi : 2*M < W/extCost D m := (lt_div_iff₀ pos).mpr
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left cost (by positivity)) room)
  have rate : M ≤ W/extCost D m := by linarith
  have low : extCost D m ≤ W := by
    have v := (le_div_iff₀ pos).mp (m1.trans rate)
    rwa [one_mul] at v
  intro A hA P hp
  obtain ⟨Q,e⟩ := extract (n := m) hd (by simp) (by simpa) le_rfl hA (by simpa)
    (short.mono rate) hp
  have ne : Q ≠ 0 := fun z ↦ e.pos.ne' (by rw [z, totalDegree_zero])
  have fit : Fits d Q := by
    refine ⟨e.degree.trans cost, fun j ↦ ?_⟩
    have c := e.unit.coeff j
    rw [mul_one] at c
    rw [ic, Int.coe_castRingHom, Complex.norm_intCast, ← Int.norm_eq_abs] at c
    exact (c.trans (two_pow_le _ pos.le)).trans (exp_le_exp.mpr cost)
  exact (h ne fit).not_gt (e.center.trans_lt
    (bit_lt ((zero_le_one.trans m1).trans rate) hi))

-- Explicit choices at scale k and thickness ξ:
-- W = k^(1+5ξ) and D = k^(8ξ). This makes ρ W / D tend to zero,
-- while (if ξ is small enough) extraction cost stays below k^s.
variable {s ξ : ℝ}

lemma ev_short (a : Fin m → ℂ) (hs : 0 < s) :
    ∀ᶠ k in atTop, Short (amp k s) a := by
  unfold Short
  rw [eventually_all]
  intro i
  filter_upwards [amp_large (2 * ‖a i‖) _ hs] with k hk
  exact le_trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
    (le_two_pow (norm_nonneg _) hk)

lemma ev_deny (h : RecurrentGap a s) (p : 0 < ξ)
    (cost : 8*ξ * (1000:ℝ)^(m+1) ≤ s) :
    ∀ᶠ k in atTop, Gap a (amp k s) (amp k (1-s)) →
      ∀ A, 1 ≤ A → ∀ P, ¬ ExtractIn (amp k (8*ξ)) 1 (amp k (1+5*ξ)) A a P := by
  have pd : 0 < 8*ξ := by positivity
  have ps : 0 < 1-s := by linarith [h.small]
  filter_upwards [
    eventually_ge_atTop 1,
    amp_large 1000 _ pd,
    amp_large m _ pd,
    amp_large 1 _ ps,
    amp_lt 2 (1-s+s) (1+5*ξ) (by linarith),
    ev_short a ps]
    with k hk d m' m1 room short gap
  rw [← amp_mul hk, ← mul_assoc] at room
  refine deny gap d m' ?_ m1 room short
  rw [extCost, amp, ← rpow_mul (Nat.cast_nonneg k)]
  exact amp_mono hk cost

lemma reaches (h : RecurrentGap a s) : Reaches a s outer := by
  have ev : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 8*ξ * (1000:ℝ)^(m+1) ≤ s :=
    (tendsto_nhdsWithin_of_tendsto_nhds ((tendsto_id.const_mul (8:ℝ)).mul_const _)).eventually
      (ge_mem_nhds (by simpa using h.pos))
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)), ev] with ξ ⟨p,q⟩ cost
  filter_upwards [
    eventually_ge_atTop 1, ev_deny h p cost,
    amp_large 1 (8*ξ) (by positivity),
    amp_lt 2 (1+4*ξ) (1+5*ξ) (by linarith),
    amp_lt 2 (-(1-ξ)) 0 (by linarith),
    amp_lt 8 (-(1-ξ) + (1+5*ξ)) (8*ξ) (by linarith)]
    with k hk denial d fits half loss gap
  refine weighted d (denial gap) (bit_lt amp_nonneg fits) amp_nonneg ?_ ?_
  · rw [show amp k 0 = 1 from rpow_zero _] at half
    linarith only [half]
  · rw [← mul_div_assoc, amp_mul hk, div_le_iff₀ (amp_pos hk)]
    linarith only [loss]

theorem Sheets.of_estimates : Sheets := by
  constructor
  intro ι _ x i ht
  obtain ⟨m,idx,s,hi,h⟩ := exists_maximalGap x i ht
  exact ⟨m,idx,hi,h.family
    (le_add_of_nonneg_left (bit_pos 32).le) (reaches h.toRecurrentGap)⟩

end OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap

end
