import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

-- Adapted and regrouped from OurGoldbachProofs/anon-manuscript, project 00, aeb26a667.
-- Apache-2.0. Local abbreviations expanded and dependencies renamed.

-- AllScalesEPSElliott.Defs
namespace AllScalesEPSElliott

def omega (n : ℕ) : ℕ := n.primeFactors.card

def bigOmega (n : ℕ) : ℕ := ArithmeticFunction.cardFactors n

def tau (n : ℕ) : ℕ := n.divisors.card

def smoothPart (w n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (· ≤ w), p ^ n.factorization p

def roughPart (w n : ℕ) : ℕ := n / smoothPart w n

def bigOmegaAbove (w n : ℕ) : ℕ := bigOmega (roughPart w n)

noncomputable def additiveChar (α : ℝ) (n : ℤ) : ℂ :=
  Complex.exp ((2 * Real.pi * α * n : ℝ) * Complex.I)

noncomputable def squaredDistance (f g : ℕ → ℂ) (X : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - (f p * star (g p)).re) / p

noncomputable def countDiff (f : ℕ → ℕ) (x : ℝ) (m : ℤ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => (f (n+1) : ℤ) - f n = m)).card

noncomputable def countDiffOmega := countDiff omega
noncomputable def countDiffBigOmega := countDiff bigOmega
noncomputable def countEqOmega (x : ℝ) := countDiffOmega x 0
noncomputable def countEqBigOmega (x : ℝ) := countDiffBigOmega x 0
noncomputable def countEqTau (x : ℝ) := countDiff tau x 0

noncomputable def valuationQuantile (p : ℕ) (u : ℝ) : ℕ :=
  ⌊-Real.log u / Real.log p⌋₊

def oddPart (n : ℕ) : ℕ := n / 2 ^ n.factorization 2

noncomputable def oddDivisorProduct (w : ℕ) (u : ℕ → ↑unitInterval) (reflected : Bool) : ℕ :=
  ∏ p ∈ Nat.primesLE w,
    oddPart (valuationQuantile p (if reflected then 1 - (u p : ℝ) else (u p : ℝ)) + 1)

noncomputable def cTau : ℝ :=
  ((MeasureTheory.Measure.infinitePi (fun _ : ℕ => (MeasureTheory.volume :
      MeasureTheory.Measure ↑unitInterval))) {u | ∃ w₀ : ℕ, ∀ w ≥ w₀,
        oddDivisorProduct w u false = oddDivisorProduct w u true}).toReal

end AllScalesEPSElliott

-- AllScalesEPSElliott.DirectedSpectral.PaddingBackwardInduction
namespace AllScalesEPSElliott.DirectedSpectral

open Finset

def paddingWord {Q X : Type*} (step : ℕ → X → Q → X) (edge : ℕ → X → Q → ℂ) :
    (m : ℕ) → ℕ → X → (Fin m → Q) → ℂ
  | 0, _, _, _ => 1
  | m+1, i, n, qs => edge i n (qs 0) * paddingWord step edge m (i+1)
      (step i n (qs 0)) (Fin.tail qs)

theorem padding_word_sum_le {Q X : Type*} [Fintype Q] (step : ℕ → X → Q → X)
    (edge : ℕ → X → Q → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hrow : ∀ i n, ∑ q, ‖edge i n q‖ ≤ K) (m i : ℕ) (n : X) :
    ∑ qs : Fin m → Q, ‖paddingWord step edge m i n qs‖ ≤ K ^ m := by
  classical
  induction m generalizing i n with
  | zero => simp [paddingWord]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Q)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, paddingWord, Fin.cons_zero, Fin.tail_cons, Complex.norm_mul,
      ← Finset.mul_sum]
    calc
      _ ≤ ∑ q, ‖edge i n q‖ * K^m := sum_le_sum fun q _ =>
        mul_le_mul_of_nonneg_left (ih (i+1) (step i n q)) (norm_nonneg _)
      _ ≤ K^(m+1) := by
        rw [← sum_mul, pow_succ']
        exact mul_le_mul_of_nonneg_right (hrow i n) (pow_nonneg hK m)

def paddingProduct (q : Finset ℕ) : ℕ := ∏ p ∈ q, p

noncomputable def binWeight (Q : Finset ℕ) (origin : ℕ → ℤ) (lower upper : ℝ)
    (d : ℕ) (n : ℤ) (q : ↥Q.powerset) : ℝ :=
  let x := Real.log ((paddingProduct q * d : ℕ) : ℝ)
  if (∀ p ∈ (q : Finset ℕ), (p : ℤ) ∣ origin p + n) ∧ lower ≤ x ∧ x < upper
  then (4:ℝ) ^ (q : Finset ℕ).card / (5:ℝ) ^
      (Q.filter (fun p : ℕ => (p : ℤ) ∣ origin p + n)).card
  else 0

noncomputable def binDensity (Q : Finset ℕ) (origin : ℕ → ℤ) (lower upper : ℝ)
    (d : ℕ) (n : ℤ) : ℝ :=
  ∑ q : ↥Q.powerset, binWeight Q origin lower upper d n q

noncomputable def paddingEdge (Q : Finset ℕ) (origin : ℕ → ℤ)
    (lower upper L K : ℝ) (phase : ℕ → Finset ℕ → ℂ) (d : ℕ) (n : ℤ) (q : ↥Q.powerset) : ℂ :=
  if binDensity Q origin lower upper d n ≤ K/L ∧ ((q : Finset ℕ).card : ℝ) ≤ 100 * Real.log L
  then ((L * binWeight Q origin lower upper d n q : ℝ) : ℂ) * phase d q
  else 0

theorem padding_backward_induction (Q : Finset ℕ) (origin : ℕ → ℤ)
    (lower upper L K : ℝ) (hL : 0 < L) (hK : 0 ≤ K)
    (phase : ℕ → Finset ℕ → ℂ) (ha : ∀ d q, ‖phase d q‖ ≤ 1)
    (d : ℕ → ℕ) (sign : ℕ → ℤ) (h : ℤ) (m i : ℕ) (n : ℤ) :
    ∑ qs : Fin m → ↥Q.powerset, ‖paddingWord
      (fun k x (q : ↥Q.powerset) => x + sign k * h * (paddingProduct q : ℤ) * (d k : ℤ))
      (fun k => paddingEdge Q origin lower upper L K phase (d k)) m i n qs‖ ≤ K ^ m := by
  classical
  apply padding_word_sum_le _ _ K hK
  intro k x
  by_cases cut : binDensity Q origin lower upper (d k) x ≤ K/L
  · have hp (q : ↥Q.powerset) : 0 ≤ binWeight Q origin lower upper (d k) x q := by
      dsimp only [binWeight]
      split <;> positivity
    calc
      _ ≤ ∑ q : ↥Q.powerset, L * binWeight Q origin lower upper (d k) x q := by
        apply sum_le_sum
        intro q _
        unfold paddingEdge
        split
        · rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL.le (hp q))]
          exact mul_le_of_le_one_right (mul_nonneg hL.le (hp q)) (ha _ _)
        · simpa using mul_nonneg hL.le (hp q)
      _ ≤ _ := by
        rw [← mul_sum, mul_comm]
        exact (le_div_iff₀ hL).mp cut
  · simpa [paddingEdge, cut] using hK

end AllScalesEPSElliott.DirectedSpectral

-- AllScalesEPSElliott.DirectedSpectral.HermitianSplit
namespace AllScalesEPSElliott.DirectedSpectral

variable {ι : Type*}

def plusPart (U : Matrix ι ι ℂ) : Matrix ι ι ℂ := U + U.conjTranspose

def minusPart (U : Matrix ι ι ℂ) : Matrix ι ι ℂ := Complex.I • (U - U.conjTranspose)

theorem plusPart_isHermitian (U : Matrix ι ι ℂ) : (plusPart U).IsHermitian := by
  simp [Matrix.IsHermitian, plusPart, add_comm]

theorem minusPart_isHermitian (U : Matrix ι ι ℂ) : (minusPart U).IsHermitian := by
  simp [Matrix.IsHermitian, minusPart, Complex.star_def, ← smul_neg, neg_sub]

theorem reconstruct_directed (U : Matrix ι ι ℂ) :
    U = (1 / 2 : ℂ) • (plusPart U - Complex.I • minusPart U) := by
  ext i j
  change U i j = (1 / 2 : ℂ) *
    ((U i j + star (U j i)) - Complex.I * (Complex.I * (U i j - star (U j i))))
  rw [← mul_assoc Complex.I, Complex.I_mul_I, neg_one_mul, sub_neg_eq_add]
  ring

theorem directed_entry_norms [LinearOrder ι] (U : Matrix ι ι ℂ)
    (hsupp : ∀ i j, j ≤ i → U i j = 0) (i j : ι) :
    ‖plusPart U i j‖ = ‖U i j‖ + ‖U.conjTranspose i j‖ ∧
    ‖minusPart U i j‖ = ‖U i j‖ + ‖U.conjTranspose i j‖ := by
  rcases le_total i j with h | h
  · simp [plusPart, minusPart, hsupp j i h]
  · simp [plusPart, minusPart, hsupp i j h]

theorem split_entry_norm_eq [LinearOrder ι] (U : Matrix ι ι ℂ)
    (hsupp : ∀ i j, j ≤ i → U i j = 0) (i j : ι) :
    ‖plusPart U i j‖ = ‖minusPart U i j‖ :=
  (directed_entry_norms U hsupp i j).1.trans (directed_entry_norms U hsupp i j).2.symm

theorem norm_word_phase_le_one {Pos : Type*} (positions : Finset Pos)
    (phase : Pos → ℂ) (hphase : ∀ i ∈ positions, ‖phase i‖ ≤ 1) :
    ‖∏ i ∈ positions, phase i‖ ≤ 1 := by
  rw [Complex.norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg (phase i)) hphase

theorem trace_word_majorant {Word Sample : Type*}
    (words : Finset Word) (samples : Finset Sample)
    (phase : Word → ℂ) (mass : Sample → ℝ) (residue : Word → Sample → ℝ)
    (hphase : ∀ w ∈ words, ‖phase w‖ ≤ 1) :
    ‖∑ w ∈ words, ∑ s ∈ samples, phase w * ((mass s * residue w s : ℝ) : ℂ)‖ ≤
      ∑ w ∈ words, |∑ s ∈ samples, mass s * residue w s| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro w hw
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, Complex.norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (hphase w hw)

end AllScalesEPSElliott.DirectedSpectral

-- AllScalesEPSElliott.DirectedSpectral.TraceComparison
namespace AllScalesEPSElliott.DirectedSpectral

def forkEdge (label : Fin 2) (phase : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  if label = 0 then !![0, 1, 1, 0; 1, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0]
  else !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, phase; 0, 1, phase, 0]

def forkNB (phase : ℤ) : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℤ :=
  fun i j => if i.1 = j.1 then 0 else forkEdge j.1 phase i.2 j.2

def forkMoment (phase : ℤ) : ℤ :=
  ∑ i, ∑ j, ((forkNB phase ^ 2) i j) ^ 2

theorem scalar_trace_comparison_counterexample :
    (∀ (l : Fin 2) i j, forkEdge l (-1) i j = forkEdge l (-1) j i ∧
      forkEdge l 1 i j = forkEdge l 1 j i) ∧
    (∀ l : Fin 2, ∀ i j, forkEdge l 1 i j =
      (if l = 1 ∧ i.val.dist j.val = 1 then (-1 : ℤ) else 1) * forkEdge l (-1) i j) ∧
    (∀ l : Fin 2, ∀ i, forkEdge l 1 i i = 0) ∧ forkMoment (-1) = 0 ∧ forkMoment 1 = 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l i j
    fin_cases l <;> fin_cases i <;> fin_cases j <;> decide +kernel
  · intro l i j
    fin_cases l <;> fin_cases i <;> fin_cases j <;> decide +kernel
  · intro l i
    fin_cases l <;> fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable section
open Finset

def nbStep {Label Site : Type*} [DecidableEq Label] (label : Label)
    (edge : Matrix Site Site ℂ) : Matrix (Label × Site) (Label × Site) ℂ :=
  fun i j => if i.1 ≠ j.1 ∧ j.1 = label then edge i.2 j.2 else 0

def wordOperator {E I : Type*} [DecidableEq I] [Fintype I]
    (B : E → Matrix I I ℂ) {k : ℕ} (w : Fin k → E) : Matrix I I ℂ :=
  (List.ofFn (fun j => B (w j))).prod

theorem weighted_matrix_power {E I : Type*} [Fintype E] [Fintype I] [DecidableEq I]
    (a : E → ℂ) (B : E → Matrix I I ℂ) (k : ℕ) :
    (∑ e, a e • B e)^k = ∑ w : Fin k → E, (∏ j, a (w j)) • wordOperator B w := by
  classical
  induction k with
  | zero => simp [wordOperator]
  | succ k ih =>
    rw [pow_succ', ih, ← (Fin.consEquiv (fun _ : Fin (k+1) => E)).sum_comp,
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      wordOperator, List.ofFn_succ, List.prod_cons, sum_mul, mul_sum, smul_mul_smul_comm]
    rw [sum_comm]

def hsSquared {I : Type*} [Fintype I] (H : Matrix I I ℂ) : ℝ :=
  ∑ i, ∑ j, ‖H i j‖^2

private theorem entry_majorant {W S : Type*} [Fintype W] (samples : Finset S)
    (μ : S → ℝ) (hμ : ∀ s ∈ samples, 0 ≤ μ s)
    (a : W → ℂ) (ha : ∀ w, ‖a w‖ ≤ 1) (b : S → W → ℂ) :
    (∑ s ∈ samples, μ s * ‖∑ w, a w * b s w‖^2) ≤
      ∑ w, ∑ v, ‖∑ s ∈ samples, (μ s : ℂ) * (b s w * star (b s v))‖ := by
  let z (s : S) := ∑ w, a w * b s w
  have pos : 0 ≤ ∑ s ∈ samples, μ s * ‖z s‖^2 :=
    sum_nonneg fun s hs => mul_nonneg (hμ s hs) (sq_nonneg _)
  have hid (s : S) : ((μ s * ‖z s‖^2 : ℝ) : ℂ) =
      ∑ w, ∑ v, (a w * star (a v)) * ((μ s : ℂ) * (b s w * star (b s v))) := by
    rw [Complex.sq_norm, Complex.ofReal_mul, ← Complex.mul_conj]
    simp only [z, map_sum]
    simp only [sum_mul, mul_sum, map_mul, Complex.star_def]
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    apply sum_congr rfl
    intro v _
    ring
  have heq : ((∑ s ∈ samples, μ s * ‖z s‖^2 : ℝ) : ℂ) =
      ∑ w, ∑ v, (a w * star (a v)) * (∑ s ∈ samples, (μ s : ℂ) * (b s w * star (b s v))) := by
    rw [Complex.ofReal_sum]
    simp_rw [hid]
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    rw [sum_comm]
    simp_rw [mul_sum]
  change (∑ s ∈ samples, μ s * ‖z s‖^2) ≤ _
  rw [← abs_of_nonneg pos, ← Real.norm_eq_abs, ← Complex.norm_real, heq]
  apply (norm_sum_le ..).trans (sum_le_sum ?_)
  intro w _
  apply (norm_sum_le ..).trans (sum_le_sum ?_)
  intro v _
  rw [Complex.norm_mul, Complex.norm_mul, Complex.star_def, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) (ha w)).trans (ha v))

theorem weighted_hs_word_bound {E I S : Type*} [Fintype E] [Fintype I] [DecidableEq I]
    (samples : Finset S) (μ : S → ℝ) (hμ : ∀ s ∈ samples, 0 ≤ μ s)
    (a : E → ℂ) (ha : ∀ e, ‖a e‖ ≤ 1) (B : S → E → Matrix I I ℂ) (k : ℕ) :
    (∑ s ∈ samples, μ s * hsSquared ((∑ e, a e • B s e)^k)) ≤
      ∑ i, ∑ j, ∑ w : Fin k → E, ∑ v : Fin k → E,
        ‖∑ s ∈ samples, (μ s : ℂ) *
          (wordOperator (B s) w i j * star (wordOperator (B s) v i j))‖ := by
  classical
  simp_rw [hsSquared, weighted_matrix_power, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  exact entry_majorant samples μ hμ _ (fun w => norm_word_phase_le_one univ _
    (fun v _ => ha (w v))) (fun s w => wordOperator (B s) w i j)

def orientedNB {Label Site E : Type*} [DecidableEq Label]
    (label : E → Label) (U : E → Matrix Site Site ℂ) :
    E ⊕ E → Matrix (Label × Site) (Label × Site) ℂ :=
  Sum.elim (fun e => nbStep (label e) (U e)) (fun e => nbStep (label e) (U e).conjTranspose)

def orientedPhase {E : Type*} (minus : Bool) (a : E → ℂ) : E ⊕ E → ℂ :=
  Sum.elim (fun e => if minus then Complex.I * a e else a e)
    (fun e => if minus then -Complex.I * star (a e) else star (a e))

theorem oriented_nb_entries {Label Site E : Type*} [DecidableEq Label] [Fintype E]
    (label : E → Label) (U : E → Matrix Site Site ℂ) (minus : Bool) (a : E → ℂ)
    (i j : Label × Site) :
    (∑ e, orientedPhase minus a e • orientedNB label U e) i j =
    if i.1 = j.1 then 0 else
      ∑ e, if j.1 = label e then
        (if minus then minusPart (a e • U e) else plusPart (a e • U e)) i.2 j.2 else 0 := by
  classical
  simp only [Fintype.sum_sum_type, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, orientedPhase, orientedNB, Sum.elim_inl, Sum.elim_inr, nbStep]
  by_cases heq : i.1 = j.1
  · simp [heq]
  · simp only [heq, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases hl : j.1 = label e
    · cases minus <;> simp [hl,plusPart,minusPart,Matrix.conjTranspose_apply,
          Matrix.smul_apply, smul_eq_mul, mul_comm]
      ring
    · simp [hl]

theorem nonbacktracking_hs_word_bound {Label Site E S : Type*}
    [Fintype Label] [DecidableEq Label] [Fintype Site] [DecidableEq Site] [Fintype E]
    (samples : Finset S) (μ : S → ℝ) (hμ : ∀ s ∈ samples, 0 ≤ μ s)
    (label : E → Label) (U : S → E → Matrix Site Site ℂ)
    (minus : Bool) (a : E → ℂ) (ha : ∀ e, ‖a e‖ ≤ 1) (k : ℕ) :
    (∑ s ∈ samples, μ s * hsSquared ((∑ e, orientedPhase minus a e • orientedNB label (U s) e)^k)) ≤
      ∑ i, ∑ j, ∑ w : Fin k → E ⊕ E, ∑ v : Fin k → E ⊕ E,
        ‖∑ s ∈ samples, (μ s : ℂ) * (wordOperator (orientedNB label (U s)) w i j *
          star (wordOperator (orientedNB label (U s)) v i j))‖ := by
  apply weighted_hs_word_bound _ _ hμ
  intro e
  cases e with
  | inl e => cases minus <;> simpa [orientedPhase, Complex.norm_mul] using ha e
  | inr e => cases minus <;> simpa [orientedPhase, Complex.star_def, Complex.norm_mul, Complex.norm_conj] using ha e

theorem distinct_residue_centered_expectation {p : ℕ} (hp : p.Prime) (a b : Fin p) (hab : a ≠ b) :
    (∑ r : Fin p, ((if r = a then (1:ℝ) else 0) - (p:ℝ)⁻¹) *
      ((if r = b then (1:ℝ) else 0) - (p:ℝ)⁻¹)) / p = -1/(p:ℝ)^2 := by
  classical
  let f (v r : Fin p) : ℝ := if r = v then 1 else 0
  have h (r : Fin p) : (f a r - (p:ℝ)⁻¹) * (f b r - (p:ℝ)⁻¹) =
      (p:ℝ)⁻¹^2 - f a r * (p:ℝ)⁻¹ - f b r * (p:ℝ)⁻¹ := by
    by_cases ha : r = a <;> by_cases hb : r = b
    · exact False.elim (hab (ha.symm.trans hb))
    all_goals
      simp [f,ha,hb,hab,Ne.symm hab]
      ring
  change (∑ r : Fin p, (f a r - _) * (f b r - _)) / _ = _
  simp only [h, sum_sub_distrib, ← sum_mul, f, sum_ite_eq', mem_univ, ↓reduceIte,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp
  ring

theorem eigenvalue_hs_moment {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (v : I → ℂ) (hv : v ≠ 0) (z : ℂ)
    (he : H.mulVec v = z • v) (k : ℕ) : ‖z‖^(2*k) ≤ hsSquared (H^k) := by
  classical
  have hpow (n : ℕ) : (H^n).mulVec v = z^n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, he, smul_smul, pow_succ]
  let V := ∑ i, ‖v i‖^2
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hV : 0 < V := sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hj)⟩
  apply (le_of_mul_le_mul_right _ hV)
  rw [hsSquared, sum_mul]
  change _ ≤ ∑ i, (∑ j, ‖(H^k) i j‖^2)*V
  change _ * (∑ i, ‖v i‖^2) ≤ _
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have heq : (H^k).mulVec v i = z^k*v i := congrFun (hpow k) i
  have hnorm : ‖(H^k).mulVec v i‖ ≤ ∑ j, ‖(H^k) i j‖*‖v j‖ := by
    simpa only [Matrix.mulVec, dotProduct, Complex.norm_mul] using
      (norm_sum_le (s:=univ) (f:=fun j => (H^k) i j * v j))
  have hs := (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun j => ‖(H^k) i j‖) (fun j => ‖v j‖))
  rw [heq, Complex.norm_mul, Complex.norm_pow, mul_pow, ← pow_mul, Nat.mul_comm k 2] at hs
  exact hs

open scoped Classical in

theorem large_eigenvalue_origins {I S : Type*} [Fintype I] [DecidableEq I]
    (origins : Finset S) (μ : S → ℝ) (hμ : ∀ s ∈ origins, 0 ≤ μ s)
    (H : S → Matrix I I ℂ) (k : ℕ) (T B : ℝ) (hT : 0 < T)
    (hB : ∑ s ∈ origins, μ s * hsSquared ((H s)^k) ≤ B) :
    ∑ s ∈ origins with (∃ z : ℂ, T ≤ ‖z‖ ∧ ∃ v : I → ℂ, v ≠ 0 ∧ (H s).mulVec v = z • v), μ s
      ≤ B / T^(2*k) := by
  classical
  rw [le_div_iff₀ (pow_pos hT _), sum_mul]
  apply le_trans _ hB
  apply le_trans (sum_le_sum (g:=fun s => μ s * hsSquared ((H s)^k)) ?_)
  · apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    intro s hs _
    unfold hsSquared
    exact mul_nonneg (hμ s hs) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  · intro s hs
    obtain ⟨hs', z, hz, v, hv, he⟩ := mem_filter.mp hs
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hT.le hz _).trans
      (eigenvalue_hs_moment (H s) v hv z he k)) (hμ s hs')

end

end AllScalesEPSElliott.DirectedSpectral

-- AllScalesEPSElliott.Stage2Elliott.ArithmeticGraph
namespace AllScalesEPSElliott.Stage2Graph

open Finset Real DirectedSpectral
open scoped Classical
noncomputable section

structure Data where
  X : ℝ
  L : ℝ
  W : ℝ
  J : ℕ
  bands : Fin J → Finset ℕ
  Q : Finset ℕ
  h : ℕ
  l : ℕ
  b : ℤ

namespace Data

variable (G : Data)

def P := univ.biUnion G.bands
def D : Finset ℕ :=
  (univ : Finset ((i : Fin G.J) → G.bands i)).image fun t => ∏ i, (t i : ℕ)
def η := exp (-(G.J : ℝ))
def K := exp (4 * (G.J : ℝ))
def V := ∏ i, ∑ p ∈ G.bands i, (p : ℝ)⁻¹
def S := ∏ p ∈ G.Q, (1 + 4 / (p : ℝ))
def bins := Icc 0 ⌊100 * G.L / G.η⌋₊
def T (j : ℕ) := G.X * exp (j * G.η)
def M := ⌈exp (103 * G.L)⌉₊
def blockSite (t i : ℕ) := t + i + 1

def binPairs (j : ℕ) : Finset (ℕ × ℕ) :=
  (G.D ×ˢ (G.Q.powerset.image paddingProduct)).filter fun x =>
    let y := log ((x.1 * x.2 : ℕ) : ℝ)
    (x.2.primeFactors.card : ℝ) ≤ 100 * log G.L ∧
      j * G.η ≤ y ∧ y < (j + 1 : ℕ) * G.η

def degree (R : Finset ℕ) (n : ℤ) := (R.filter fun p : ℕ => (p : ℤ) ∣ n).card
def siteWeight (n : ℤ) := (5 : ℝ) ^ degree G.Q n
def u (q : ℕ) := (4 : ℝ) ^ q.primeFactors.card
def incidence (p : ℕ) (n : ℤ) : ℝ := if (p : ℤ) ∣ n then 1 else 0
def centered (d : ℕ) (n : ℤ) := ∏ p ∈ d.primeFactors, (incidence p n - (p : ℝ)⁻¹)
def envelope (d : ℕ) (n : ℤ) := ∏ p ∈ d.primeFactors, (incidence p n + (p : ℝ)⁻¹)

abbrev Step := Bool × (ℕ × ℕ)

def displacement (s : Step) : ℤ :=
  (if s.1 then 1 else -1) * (G.h : ℤ) * s.2.2 * s.2.1

def reverseWalk (w : List Step) : List Step :=
  w.reverse.map fun s => (!s.1, s.2)

def forwardProhibited (w : List Step) : Prop :=
  3 ≤ w.length ∧ w.length ≤ ⌊G.L ^ (1/10 : ℝ)⌋₊ ∧
  (∀ i : ℕ, ∀ hi : i + 1 < w.length, (w[i]'(by omega)).2.1 ≠ (w[i+1]'hi).2.1) ∧
  (∀ p ∈ G.P, ∀ i j k : Fin w.length, i ≤ j → j ≤ k →
    p ∣ (w[i.val]'i.isLt).2.1 → p ∣ (w[k.val]'k.isLt).2.1 → p ∣ (w[j.val]'j.isLt).2.1) ∧
  ∃ (first last : Step), w.head? = some first ∧ w.getLast? = some last ∧
    ∃ p ∈ first.2.1.primeFactors, ¬p ∣ last.2.1 ∧
      ∃ a : ℕ, 0 < a ∧ a + 1 < w.length ∧
        (p : ℤ) ∣ ((w.drop a).map G.displacement).sum

def rareSite (j : ℕ) (n : ℤ) : Prop :=
  ∃ w : List Step, G.forwardProhibited w ∧
    (∀ v : List Step, v <:+: w → v.length < w.length →
      ¬G.forwardProhibited v ∧ ¬G.forwardProhibited (reverseWalk v)) ∧
    ∀ i : Fin w.length, (w[i.val]'i.isLt).2 ∈ G.binPairs j ∧
      (((w[i.val]'i.isLt).2.1 * (w[i.val]'i.isLt).2.2 : ℕ) : ℤ) ∣ n + ((w.take i.val).map G.displacement).sum

def density (j d : ℕ) (n : ℤ) :=
  binDensity G.Q (fun _ => 0) (j * G.η) ((j+1 : ℕ) * G.η) d n

def traceKeep (j d : ℕ) (n : ℤ) : Prop :=
  (degree G.Q n : ℝ) ≤ 400 * log G.L ∧ G.density j d n ≤ G.K / G.L ∧ ¬G.rareSite j n

def keep (j d : ℕ) (n : ℤ) : Prop :=
  G.traceKeep j d n ∧ (degree G.P n : ℝ) ≤ 6 * G.W * G.J

def arrival (n d q : ℕ) := n + G.h * q * d

def keepPair (j n d q : ℕ) : Prop := G.keep j d n ∧ G.keep j d (G.arrival n d q)

def congruent (n d q : ℕ) : Prop := (n : ℤ) ≡ G.b * q * d [ZMOD (G.l : ℤ)]

def forwardEdge (j t : ℕ) (e : G.binPairs j) : Matrix (Fin G.M) (Fin G.M) ℂ :=
  fun i i' =>
    let n := blockSite t i.val
    let n' := blockSite t i'.val
    let d := e.val.1
    let q := e.val.2
    if n' = G.arrival n d q ∧ q ∣ n ∧ G.congruent n d q ∧
        G.traceKeep j d n ∧ G.traceKeep j d n' then
      ((G.L * u q * centered d n / sqrt (G.siteWeight n * G.siteWeight n') : ℝ) : ℂ)
    else 0

def label (j : ℕ) (e : G.binPairs j) : G.D :=
  ⟨e.val.1, (mem_product.mp (mem_filter.mp e.property).1).1⟩

def wordMoment (j : ℕ) : ℝ :=
  let k := ⌊G.L⌋₊
  let N := ⌊G.T j⌋₊
  let B t := orientedNB (G.label j) (G.forwardEdge j t)
  ∑ i, ∑ i', ∑ w : Fin k → (G.binPairs j) ⊕ (G.binPairs j),
    ∑ v : Fin k → (G.binPairs j) ⊕ (G.binPairs j),
      ‖∑ t ∈ range N, (((N : ℝ)⁻¹ : ℝ) : ℂ) *
        (wordOperator (B t) w i i' * star (wordOperator (B t) v i i'))‖

def deletedEnvelope (j : ℕ) : ℝ :=
  (G.T j)⁻¹ * ∑ n ∈ Icc 1 ⌊G.T j⌋₊, ∑ e ∈ G.binPairs j,
    if e.2 ∣ n ∧ ¬G.keepPair j n e.1 e.2 then u e.2 * envelope e.1 n else 0

def Admissible (A : ℝ) : Prop :=
  1 ≤ G.L ∧ exp (G.L ^ A) ≤ G.X ∧ 1 ≤ G.h ∧ (G.h : ℝ) ≤ G.L ^ (1/100 : ℝ) ∧
  1 ≤ G.l ∧ (G.l : ℝ) ≤ exp G.L ∧
  G.Q = (Nat.primesLE ⌊exp G.L⌋₊).filter (fun p : ℕ =>
    G.L ^ (100 : ℕ) < (p : ℝ) ∧ p % 5 ≠ 1) ∧
  (∀ p ∈ G.Q ∪ G.P, p.Coprime (G.l * G.h)) ∧
  (∀ i i', i ≠ i' → Disjoint (G.bands i) (G.bands i')) ∧
  1 ≤ G.J ∧ (G.J : ℝ) ≤ log G.L / (1200 * G.W) ∧
  (∀ i, let mass := ∑ p ∈ G.bands i, (p : ℝ)⁻¹
        G.W ≤ mass ∧ mass ≤ 2 * G.W) ∧
  ∃ Y : Fin G.J → ℝ, (∑ i, Y i) < 2 * G.L ∧ ∀ i, ∀ p ∈ G.bands i,
    p.Prime ∧ p % 5 = 1 ∧ G.L ^ (199/200 : ℝ) ≤ log p ∧ log p ≤ Y i ∧ log p ≤ G.L

end Data
end
end AllScalesEPSElliott.Stage2Graph

-- AllScalesEPSElliott.LiteratureInputs
namespace AllScalesEPSElliott

open Filter Real
open scoped Topology

noncomputable section

def primeMass (s : Finset ℕ) : ℝ := ∑ p ∈ s, (p : ℝ)⁻¹

def primesTo (x : ℝ) : Finset ℕ := Nat.primesLE ⌊x⌋₊

def thetaModFive (ones : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ (primesTo x).filter (fun p => decide (p % 5 = 1) = ones), log p

structure ModFiveThetaInput : Prop where
  estimate : ∃ c > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ x : ℝ in atTop, ∀ ones : Bool,
    |thetaModFive ones x - (if ones then 1/4 else 3/4) * x| ≤
      B * x * exp (-c * √(log x))

structure MertensInput : Prop where
  estimate : ∃ M : ℝ, ∃ B > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
    |primeMass (primesTo x) - log (log x) - M| ≤ B / log x

def archPhase (t : ℝ) (n : ℕ) : ℂ := Complex.exp ((t * log n : ℝ) * Complex.I)

def twistedChar {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * archPhase t n

def mrtQ (X H : ℝ) : ℝ := min ((log X) ^ (1 / 125 : ℝ)) ((log H) ^ 5)

def mrtDistance (f : ℕ → ℂ) (X Q : ℝ) : ℝ :=
  sInf {v | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q ∧ ∃ χ : DirichletCharacter ℂ q,
    ∃ t : ℝ, |t| ≤ X ∧ v = squaredDistance f (twistedChar χ t) X}

def shortSum (f : ℕ → ℂ) (α H x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (max 1 ⌈x⌉₊) ⌊x+H⌋₊, f n * additiveChar α n

structure MRTShortExponentialInput : Prop where
  estimate : ∃ B > (0 : ℝ), ∀ (X H : ℝ), 10 ≤ H → H ≤ X → ∀ f : ℕ → ℂ,
    f 1 = 1 → (∀ n, 0 < n → ‖f n‖ ≤ 1) →
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a*b) = f a * f b) →
    ∀ α : ℝ, (∫ x in (0 : ℝ)..X, ‖shortSum f α H x‖) ≤ B * H * X *
      (exp (-mrtDistance f X (mrtQ X H) / 20) +
        log (log H) / log H + 1 / (log X) ^ (1 / 700 : ℝ))

def vkBand (X : ℝ) : Finset ℕ :=
  (primesTo (X/2)).filter (fun p => exp ((log X) ^ (3/4 : ℝ)) ≤ (p : ℝ))

def pntBand (X : ℝ) : Finset ℕ :=
  (primesTo (X/2)).filter (fun p => exp ((log X) ^ (1/2 : ℝ)) < (p : ℝ))

structure ColemanVKPrimeSumInput : Prop where
  estimate : ∃ B > (0 : ℝ), ∀ᶠ X : ℝ in atTop, ∀ q : ℕ,
    0 < q → (q : ℝ) ≤ (log (2 * X^2)) ^ (1/125 : ℝ) →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X^2 →
    χ ≠ 1 ∨ 2 * log (log X) ≤ |t| →
    ‖∑ p ∈ vkBand X, twistedChar χ t p / (p : ℂ)‖ ≤ B

structure ClassicalPNTPrimeSumInput : Prop where
  estimate : ∃ B > (0 : ℝ), ∀ᶠ X : ℝ in atTop, ∀ t : ℝ,
    (log X) ^ (-(1/2) : ℝ) ≤ |t| → |t| < 2 * log (log X) →
    ‖∑ p ∈ pntBand X, archPhase t p / (p : ℂ)‖ ≤ B

structure FundamentalSieveLemmaInput : Prop where
  estimate : ∃ C > (0 : ℝ), ∀ (z D X : ℝ) (K : Finset ℤ) (bad : ℕ → Finset ℕ),
    2 ≤ z → z < D → 0 < X →
    (∀ p ∈ primesTo z, (bad p).card ≤ min 2 (p-1) ∧ ∀ a ∈ bad p, a < p) →
    (∀ d : ℕ, Squarefree d → (∀ p ∈ d.primeFactors, (p : ℝ) ≤ z) → (d : ℝ) < D →
      let ν := ∏ p ∈ d.primeFactors, ((bad p).card : ℝ)
      |((K.filter (fun n => ∀ p ∈ d.primeFactors, (n % (p : ℤ)).toNat ∈ bad p)).card : ℝ) -
        X * ν / d| ≤ ν) →
    let V := ∏ p ∈ primesTo z, (1 - ((bad p).card : ℝ)/p)
    |((K.filter (fun n => ∀ p ∈ primesTo z, (n % (p : ℤ)).toNat ∉ bad p)).card : ℝ) -
      X * V| ≤ C * (X * V * exp (-(log D / log z)) + D * log D)

structure SmoothNumberTailInput : Prop where
  estimate : ∃ B > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (N z : ℕ) (T : ℝ),
    2 ≤ z → (z : ℝ) ≤ T → T ≤ N →
    (((Finset.Icc 1 N).filter (fun n => T < (smoothPart z n : ℝ))).card : ℝ) ≤
      B * N * exp (-c * log T / log z)

structure OpenAI007WordwiseTraceAndCutInput : Prop where
  estimate : ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ Ccut > (0 : ℝ),
    ∀ A : ℝ, 1000 ≤ A → C₁ + 20 < A → ∀ W : ℝ, 10 ≤ W →
    ∀ᶠ L : ℝ in atTop, ∀ G : Stage2Graph.Data, G.L = L → G.W = W → G.Admissible A →
      (∀ j ∈ G.bins, G.wordMoment j ≤
        (G.K * (C₂ * sqrt W) ^ G.J) ^ (2 * ⌊L⌋₊)) ∧
      (∑ j ∈ G.bins, G.deletedEnvelope j) ≤ Ccut * G.S * G.V *
        (2 ^ G.J * (G.K⁻¹ + L ^ (-100 : ℝ) + exp (-2 * W * G.J)) +
          exp (-(L ^ (9/10 : ℝ)))) ∧
      ∀ j ∈ G.bins, ∀ i : Fin G.M,
        let N := ⌊G.T j⌋₊
        (∑ t ∈ Finset.range N,
          let n : ℤ := Stage2Graph.Data.blockSite t i.val
          if (Stage2Graph.Data.degree G.Q n : ℝ) ≤ 400 * log L then G.siteWeight n else 0) ≤
            2 * (N : ℝ) * G.S

end

end AllScalesEPSElliott
