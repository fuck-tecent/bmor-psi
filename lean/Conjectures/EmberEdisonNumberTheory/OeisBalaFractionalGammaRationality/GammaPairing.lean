import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

noncomputable section

open scoped BigOperators

namespace BalaFractional

/-- The fractional part, kept in `ℚ` so that all finite products below are rational. -/
def fractRat (q : ℚ) : ℚ := Int.fract q

/-- The rational product `∏_{j=1}^{⌊q⌋} (j + {q})`. -/
def rising (q : ℚ) : ℚ :=
  ∏ j ∈ Finset.Ico 1 (⌊q⌋₊ + 1), (j + fractRat q)

/-- The real version of the finite product in `rising`. -/
def risingReal (f : ℝ) (K : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico 1 (K + 1), (j + f)

/-- The numerator Gamma product for a finite family of rational parameters. -/
def gammaTop {ι : Type*} [Fintype ι] (a : ι → ℚ) (n : ℕ) : ℝ :=
  ∏ i, Real.Gamma (((a i * n : ℚ) : ℝ) + 1)

/-- The denominator Gamma product for a finite family of rational parameters. -/
def gammaBot {κ : Type*} [Fintype κ] (b : κ → ℚ) (n : ℕ) : ℝ :=
  ∏ j, Real.Gamma (((b j * n : ℚ) : ℝ) + 1)

/-- The real Gamma ratio from the note. -/
def gammaRatio {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℚ) (b : κ → ℚ) (n : ℕ) : ℝ :=
  gammaTop a n / gammaBot b n

/-- The explicit rational representative obtained after Gamma pairing. -/
def rationalRatio {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℚ) (b : κ → ℚ) (n : ℕ) : ℚ :=
  (∏ i, rising (a i * n)) / (∏ j, rising (b j * n))

/-- The residual Gamma product after removing the rational rising factors. -/
def residualGamma {ι : Type*} [Fintype ι] (a : ι → ℚ) (n : ℕ) : ℝ :=
  ∏ i, Real.Gamma ((fractRat (a i * n) : ℝ) + 1)

/-- Indices whose fractional part is nonzero. -/
abbrev NonzeroFract {ι : Type*} (a : ι → ℚ) (n : ℕ) :=
  {i : ι // fractRat (a i * n) ≠ 0}

/-- Pairing of the nonzero fractional parts, with multiplicities retained by the equivalence. -/
def Pairing {ι κ : Type*} (a : ι → ℚ) (b : κ → ℚ) (n : ℕ) : Prop :=
  ∃ σ : NonzeroFract a n ≃ NonzeroFract b n,
    ∀ i, fractRat (a i.1 * n) = fractRat (b (σ i).1 * n)

/-- Pairing is required in every integral residue, as in condition (P) of the note. -/
def PairingAll {ι κ : Type*} (a : ι → ℚ) (b : κ → ℚ) : Prop :=
  ∀ n : ℕ, Pairing a b n

theorem cast_rising (q : ℚ) :
    (rising q : ℝ) = risingReal (fractRat q : ℝ) ⌊q⌋₊ := by
  simp only [rising, risingReal, Rat.cast_prod, Rat.cast_add, Rat.cast_natCast]

theorem risingReal_succ (f : ℝ) (K : ℕ) :
    risingReal f (K + 1) = ((K : ℝ) + 1 + f) * risingReal f K := by
  unfold risingReal
  rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ K + 1)]
  push_cast
  ring

theorem gamma_eq_residual_mul_risingReal (f : ℝ) (hf : 0 ≤ f) (K : ℕ) :
    Real.Gamma (((K : ℝ) + f) + 1) =
      Real.Gamma (f + 1) * risingReal f K := by
  induction K with
  | zero => simp [risingReal]
  | succ K ih =>
      rw [show ((K + 1 : ℕ) : ℝ) + f + 1 = (((K : ℝ) + f) + 1) + 1 by push_cast; ring]
      rw [Real.Gamma_add_one (by positivity : ((K : ℝ) + f + 1) ≠ 0)]
      rw [ih, risingReal_succ]
      ring

/-- The exact single-term Gamma recurrence used in Lemma 0. -/
theorem gamma_eq_residual_mul_rising (q : ℚ) (hq : 0 ≤ q) :
    Real.Gamma ((q : ℝ) + 1) =
      Real.Gamma ((fractRat q : ℝ) + 1) * (rising q : ℝ) := by
  have hq' : (⌊q⌋₊ : ℚ) + fractRat q = q := by
    rw [natCast_floor_eq_intCast_floor hq]
    exact Int.floor_add_fract q
  have hdecomp : (⌊q⌋₊ : ℝ) + (fractRat q : ℝ) = (q : ℝ) := by
    exact_mod_cast hq'
  have hf : (0 : ℝ) ≤ (fractRat q : ℝ) := by
    exact_mod_cast Int.fract_nonneg q
  rw [← hdecomp, cast_rising]
  exact gamma_eq_residual_mul_risingReal (fractRat q : ℝ) hf ⌊q⌋₊

theorem rising_pos {q : ℚ} (hq : 0 ≤ q) : 0 < rising q := by
  unfold rising
  apply Finset.prod_pos
  intro j hj
  have hj' := Finset.mem_Ico.mp hj
  exact add_pos_of_pos_of_nonneg (by exact_mod_cast hj'.1) (Int.fract_nonneg q)

theorem residualGamma_eq_of_pairing {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℚ) (b : κ → ℚ) (n : ℕ) (hp : Pairing a b n) :
    residualGamma a n = residualGamma b n := by
  classical
  rcases hp with ⟨σ, hσ⟩
  have hA : residualGamma a n =
      ∏ i : NonzeroFract a n,
        Real.Gamma ((fractRat (a i.1 * n) : ℝ) + 1) := by
    unfold residualGamma
    refine Finset.prod_congr_set {i | fractRat (a i * n) ≠ 0} _ _ ?_ ?_
    · intro i hi
      rfl
    · intro i hi
      have hz : fractRat (a i * n) = 0 := by
        simpa only [Set.mem_setOf_eq, not_not] using hi
      simp [hz]
  have hB : residualGamma b n =
      ∏ j : NonzeroFract b n,
        Real.Gamma ((fractRat (b j.1 * n) : ℝ) + 1) := by
    unfold residualGamma
    apply Finset.prod_congr_set {j | fractRat (b j * n) ≠ 0}
    · intro j hj
      rfl
    · intro j hj
      have hz : fractRat (b j * n) = 0 := by
        simpa only [Set.mem_setOf_eq, not_not] using hj
      simp [hz]
  rw [hA, hB]
  refine Fintype.prod_equiv σ
    (fun i => Real.Gamma ((fractRat (a i.1 * n) : ℝ) + 1))
    (fun j => Real.Gamma ((fractRat (b j.1 * n) : ℝ) + 1)) ?_
  intro i
  rw [hσ i]

theorem residualGamma_ne_zero {ι : Type*} [Fintype ι]
    (a : ι → ℚ) (n : ℕ) : residualGamma a n ≠ 0 := by
  unfold residualGamma
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  apply (Real.Gamma_pos_of_pos ?_).ne'
  have hf : 0 ≤ (fractRat (a i * n) : ℝ) := by
    exact_mod_cast Int.fract_nonneg (a i * n)
  linarith

/-- Lemma 0, in the two-family form: the real Gamma ratio is the cast of an explicit positive
rational.  The equivalence in `Pairing` is precisely the multiset condition with repetitions. -/
theorem gammaRatio_eq_cast_rationalRatio {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℚ) (b : κ → ℚ) (n : ℕ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hp : Pairing a b n) :
    (rationalRatio a b n : ℝ) = gammaRatio a b n := by
  have htop : gammaTop a n =
      residualGamma a n * ((∏ i, rising (a i * n) : ℚ) : ℝ) := by
    unfold gammaTop residualGamma
    rw [Rat.cast_prod]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    exact gamma_eq_residual_mul_rising (a i * n)
      (mul_nonneg (ha i) (Nat.cast_nonneg n))
  have hbot : gammaBot b n =
      residualGamma b n * ((∏ j, rising (b j * n) : ℚ) : ℝ) := by
    unfold gammaBot residualGamma
    rw [Rat.cast_prod]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    exact gamma_eq_residual_mul_rising (b j * n)
      (mul_nonneg (hb j) (Nat.cast_nonneg n))
  unfold gammaRatio rationalRatio
  rw [htop, hbot, residualGamma_eq_of_pairing a b n hp]
  push_cast
  exact (mul_div_mul_left _ _ (residualGamma_ne_zero b n)).symm

theorem rationalRatio_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℚ) (b : κ → ℚ) (n : ℕ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    0 < rationalRatio a b n := by
  unfold rationalRatio
  exact div_pos
    (Finset.prod_pos fun i hi => rising_pos (mul_nonneg (ha i) (Nat.cast_nonneg n)))
    (Finset.prod_pos fun j hj => rising_pos (mul_nonneg (hb j) (Nat.cast_nonneg n)))

end BalaFractional

end
