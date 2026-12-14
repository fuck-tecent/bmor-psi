import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.LaurentEuler
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.MomentZeta

/-!
Series for the three-variable Laurent moments. Uses the integral Euler
factors above and the bound of q³ for the number of phase summands.
Adapted from FriedlanderIwaniec1985Tau3Ap58over115/BirchZeta.lean, Apache-2.0.
The zeta series construction there was adapted from Google DeepMind
formal-papers under Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/MomentZeta.lean
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section
namespace Dwork.FKM.LaurentMoment

private theorem card_atom (K : Type*) [Field K] [Fintype K] [Fintype Kˣ] :
    Fintype.card (Atom K) ≤ Fintype.card K ^ 3 := by
  have h : Fintype.card Kˣ ≤ Fintype.card K :=
    Fintype.card_le_of_injective Units.val Units.val_injective
  rw [show Fintype.card (Atom K) = Fintype.card Kˣ ^ 3 by
    simp only [Atom, Fintype.card_prod]; ring]
  exact Nat.pow_le_pow_left h _

theorem MM_le (p e f : ℕ) [Fact p.Prime] (a b c : ZMod p) (k m : ℕ) :
    MM p e f a b c k m ≤ ((p : ℤ) ^ (2 + 6 * k)) ^ m := by
  by_cases hm : m = 0
  · simp [MM, hm]
  let K := FqSubfield p 1 m
  have hq : Fintype.card K = p ^ m := by
    rw [card_fqSubfield p 1 m (by decide) (by omega), one_mul]
  have hp : p ≤ Fintype.card K := hq ▸ Nat.le_self_pow hm _
  have hpt : Fintype.card (Pt K k) * p ≤ (p ^ (2 + 6 * k)) ^ m := by
    have hu : Fintype.card Kˣ ≤ Fintype.card K :=
      Fintype.card_le_of_injective Units.val Units.val_injective
    unfold Pt
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine (Nat.mul_le_mul (Nat.mul_le_mul hu
      (Nat.pow_le_pow_left (card_atom K) _)) hp).trans ?_
    rw [hq, ← pow_mul, ← pow_succ', ← pow_succ, ← pow_mul, ← pow_mul]
    exact le_of_eq (congr_arg (p ^ ·) (by ring))
  unfold MM
  rw [ite_eq_right hm]
  calc
    _ ≤ ∑ _x : Pt K k, (p : ℤ) := Finset.sum_le_sum fun x _ => by
      unfold Birch.traceValue
      split <;> omega
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact_mod_cast hpt

def momentZetaSeries (p e f : ℕ) [Fact p.Prime] (a b c : ZMod p) (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (expSeriesCoeff (MM p e f a b c k))

@[simp]
lemma constantCoeff_momentZetaSeries (p e f : ℕ) [Fact p.Prime] (a b c : ZMod p) (k : ℕ) :
    PowerSeries.constantCoeff (momentZetaSeries p e f a b c k) = 1 := by
  simp [momentZetaSeries]

theorem X_mul_derivative_momentZetaSeries (p e f : ℕ) [Fact p.Prime] (a b c : ZMod p) (k : ℕ) :
    PowerSeries.X * PowerSeries.derivative (momentZetaSeries p e f a b c k) =
      PowerSeries.mk (fun m => if m = 0 then 0 else (MM p e f a b c k m : ℚ)) *
        momentZetaSeries p e f a b c k := by
  ext m
  cases m with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ r =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
    simp only [PowerSeries.coeff_mk, ↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero,
      momentZetaSeries]
    rw [expSeriesCoeff_succ, mul_comm, ← Nat.cast_succ,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)),
      Fin.sum_univ_eq_sum_range
        (fun j => (MM p e f a b c k (j + 1) : ℚ) *
          expSeriesCoeff (MM p e f a b c k) (r - j)) (r + 1)]
    exact Finset.sum_congr rfl fun j _ => by congr 2; omega

theorem exists_int_coeff_momentZetaSeries (p e f : ℕ) [Fact p.Prime] (a b c : ZMod p) (k : ℕ) :
    ∀ m : ℕ, ∃ z : ℤ, PowerSeries.coeff m (momentZetaSeries p e f a b c k) = (z : ℚ) :=
  coeff_exp_int_of_euler_factors (MM p e f a b c k)
    (momentZetaSeries p e f a b c k) (constantCoeff_momentZetaSeries p e f a b c k)
    (X_mul_derivative_momentZetaSeries p e f a b c k) (exists_euler_approx_moment p e f a b c k)

def momentZetaCoeff (p e f : ℕ) [Fact p.Prime] (a b c : ZMod p) (k : ℕ) (m : ℕ) : ℤ :=
  (exists_int_coeff_momentZetaSeries p e f a b c k m).choose

@[simp]
theorem coeff_momentZetaSeries_eq_intCast (p e f : ℕ) [Fact p.Prime] (a b c : ZMod p) (k m : ℕ) :
    PowerSeries.coeff m (momentZetaSeries p e f a b c k) = (momentZetaCoeff p e f a b c k m : ℚ) :=
  (exists_int_coeff_momentZetaSeries p e f a b c k m).choose_spec

@[simp]
theorem momentZetaCoeff_zero (p e f : ℕ) [Fact p.Prime] (a b c : ZMod p) (k : ℕ) :
    momentZetaCoeff p e f a b c k 0 = 1 := by
  have h := coeff_momentZetaSeries_eq_intCast p e f a b c k 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_momentZetaSeries] at h
  exact_mod_cast h.symm

theorem abs_momentZetaCoeff_le (p e f : ℕ) [Fact p.Prime] (a b c : ZMod p) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, |(momentZetaCoeff p e f a b c k m : ℝ)| ≤ C ^ m := by
  let C : ℝ := (p : ℝ) ^ (2 + 6 * k)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hC : 1 ≤ C := one_le_pow₀ hp1
  have hM_le : ∀ j : ℕ, (MM p e f a b c k j : ℝ) ≤ C ^ j := by
    intro j
    simpa [C] using (Int.cast_le (R := ℝ)).mpr (MM_le p e f a b c k j)
  have hnonneg : ∀ m : ℕ, (0 : ℝ) ≤ (momentZetaCoeff p e f a b c k m : ℝ) := fun m => by
    have hq := coeff_nonneg_of_X_mul_derivative (MM p e f a b c k)
      (momentZetaSeries p e f a b c k) (constantCoeff_momentZetaSeries p e f a b c k)
      (X_mul_derivative_momentZetaSeries p e f a b c k)
      (fun j _ => MM_nonneg p e f a b c k j) m
    rw [coeff_momentZetaSeries_eq_intCast] at hq
    exact_mod_cast hq
  have hbound : ∀ m : ℕ, (momentZetaCoeff p e f a b c k m : ℝ) ≤ C ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => simp
      | succ r =>
        have hrec_q : ((momentZetaCoeff p e f a b c k (r + 1) : ℤ) : ℚ) =
            ((r + 1 : ℕ) : ℚ)⁻¹ *
              ∑ j : Fin (r + 1),
                (MM p e f a b c k (j.1 + 1) : ℚ) *
                  ((momentZetaCoeff p e f a b c k (r - j.1) : ℤ) : ℚ) := by
          have h1 := coeff_momentZetaSeries_eq_intCast p e f a b c k (r + 1)
          rw [momentZetaSeries, PowerSeries.coeff_mk, expSeriesCoeff_succ] at h1
          rw [← h1]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have h2 := coeff_momentZetaSeries_eq_intCast p e f a b c k (r - j.1)
          rw [momentZetaSeries, PowerSeries.coeff_mk] at h2
          rw [h2]
        have hrec : (momentZetaCoeff p e f a b c k (r + 1) : ℝ) =
            ((r + 1 : ℕ) : ℝ)⁻¹ *
              ∑ j : Fin (r + 1),
                (MM p e f a b c k (j.1 + 1) : ℝ) *
                  (momentZetaCoeff p e f a b c k (r - j.1) : ℝ) := by
          simpa using congr_arg (Rat.cast (K := ℝ)) hrec_q
        rw [hrec]
        have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
        calc
          ((r + 1 : ℕ) : ℝ)⁻¹ *
              ∑ j : Fin (r + 1),
                (MM p e f a b c k (j.1 + 1) : ℝ) *
                  (momentZetaCoeff p e f a b c k (r - j.1) : ℝ)
            ≤ ((r + 1 : ℕ) : ℝ)⁻¹ * ∑ _j : Fin (r + 1), C ^ (r + 1) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_)
                (inv_nonneg.mpr hr_pos.le)
              calc
                (MM p e f a b c k (j.1 + 1) : ℝ) *
                    (momentZetaCoeff p e f a b c k (r - j.1) : ℝ)
                  ≤ C ^ (j.1 + 1) * C ^ (r - j.1) :=
                    mul_le_mul (hM_le (j.1 + 1)) (ih (r - j.1) (by omega)) (hnonneg _)
                      (pow_nonneg (le_trans zero_le_one hC) _)
                _ = C ^ (r + 1) := by rw [← pow_add]; congr 1; omega
          _ = C ^ (r + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                inv_mul_cancel_left₀ hr_pos.ne']
  exact ⟨C, hC, fun m => by rw [abs_of_nonneg (hnonneg m)]; exact hbound m⟩

theorem moment_div_le_momentZetaCoeff {p e f : ℕ} [Fact p.Prime] {a b c : ZMod p} {k m : ℕ} (hm : 1 ≤ m) :
    (MM p e f a b c k m : ℝ) / (m : ℝ) ≤ (momentZetaCoeff p e f a b c k m : ℝ) := by
  have hq := div_le_coeff_of_X_mul_derivative (MM p e f a b c k)
    (momentZetaSeries p e f a b c k) (constantCoeff_momentZetaSeries p e f a b c k)
    (X_mul_derivative_momentZetaSeries p e f a b c k)
    (fun j _ => MM_nonneg p e f a b c k j) m hm
  rw [coeff_momentZetaSeries_eq_intCast] at hq
  exact_mod_cast hq

end Dwork.FKM.LaurentMoment
