import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.BirchEuler
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.BirchMoment
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.BirchZeta.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/- Adapted from Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/MomentZeta.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section

namespace Dwork.Birch

private theorem card_atom (K : Type*) [Field K] [Fintype K] [Fintype Kˣ] :
    Fintype.card (Atom K) ≤ Fintype.card K ^ 7 := by
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hraw : Fintype.card (Raw K) ≤ q ^ 5 := by
    have h : Fintype.card Kˣ ≤ q := Fintype.card_le_of_injective Units.val Units.val_injective
    rw [show Fintype.card (Raw K) = Fintype.card Kˣ ^ 5 by
      simp only [Raw, Fintype.card_prod]; ring]
    exact Nat.pow_le_pow_left h _
  have h1 : 1 ≤ q ^ 5 := one_le_pow₀ (by omega)
  have h2 : q ≤ q ^ 5 := Nat.le_self_pow (by decide) _
  have h3 : q * q ≤ q ^ 5 := by
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have h4 : 4 ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
  calc
    Fintype.card (Atom K) = Fintype.card (Raw K) + (1 + (q + q * q)) := by
      simp only [Atom, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, q]
    _ ≤ 4 * q ^ 5 := by omega
    _ ≤ q ^ 2 * q ^ 5 := Nat.mul_le_mul_right _ h4
    _ = Fintype.card K ^ 7 := (pow_add q 2 5).symm

theorem MM_le (p : ℕ) [Fact p.Prime] (a b : (ZMod p)ˣ) (k m : ℕ) :
    MM p a b k m ≤ ((p : ℤ) ^ (2 + 14 * k)) ^ m := by
  by_cases hm : m = 0
  · simp [MM, hm]
  let K := FqSubfield p 1 m
  have hq : Fintype.card K = p ^ m := by
    rw [card_fqSubfield p 1 m (by decide) (by omega), one_mul]
  have hp : p ≤ Fintype.card K := hq ▸ Nat.le_self_pow hm _
  have hpt : Fintype.card (Pt K k) * p ≤ (p ^ (2 + 14 * k)) ^ m := by
    have hu : Fintype.card Kˣ ≤ Fintype.card K :=
      Fintype.card_le_of_injective Units.val Units.val_injective
    simp only [Pt, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine (Nat.mul_le_mul (Nat.mul_le_mul hu
      (Nat.pow_le_pow_left (card_atom K) _)) hp).trans ?_
    rw [hq, ← pow_mul, ← pow_succ', ← pow_succ, ← pow_mul, ← pow_mul]
    exact le_of_eq (congr_arg (p ^ ·) (by ring))
  unfold MM
  rw [ite_eq_right hm]
  calc
    _ ≤ ∑ _x : Pt K k, (p : ℤ) := Finset.sum_le_sum fun x _ => by
      unfold traceValue
      split <;> omega
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact_mod_cast hpt

def momentZetaSeries (p : ℕ) [Fact p.Prime] (a b : (ZMod p)ˣ) (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (expSeriesCoeff (MM p a b k))

@[simp]
lemma constantCoeff_momentZetaSeries (p : ℕ) [Fact p.Prime] (a b : (ZMod p)ˣ) (k : ℕ) :
    PowerSeries.constantCoeff (momentZetaSeries p a b k) = 1 := by
  simp [momentZetaSeries]

theorem X_mul_derivative_momentZetaSeries (p : ℕ) [Fact p.Prime] (a b : (ZMod p)ˣ) (k : ℕ) :
    PowerSeries.X * PowerSeries.derivative (momentZetaSeries p a b k) =
      PowerSeries.mk (fun m => if m = 0 then 0 else (MM p a b k m : ℚ)) *
        momentZetaSeries p a b k := by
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
        (fun j => (MM p a b k (j + 1) : ℚ) *
          expSeriesCoeff (MM p a b k) (r - j)) (r + 1)]
    exact Finset.sum_congr rfl fun j _ => by congr 2; omega

theorem exists_int_coeff_momentZetaSeries (p : ℕ) [Fact p.Prime] (a b : (ZMod p)ˣ) (k : ℕ) :
    ∀ m : ℕ, ∃ z : ℤ, PowerSeries.coeff m (momentZetaSeries p a b k) = (z : ℚ) :=
  coeff_exp_int_of_euler_factors (MM p a b k)
    (momentZetaSeries p a b k) (constantCoeff_momentZetaSeries p a b k)
    (X_mul_derivative_momentZetaSeries p a b k) (exists_euler_approx_moment p a b k)

def momentZetaCoeff (p : ℕ) [Fact p.Prime] (a b : (ZMod p)ˣ) (k : ℕ) (m : ℕ) : ℤ :=
  (exists_int_coeff_momentZetaSeries p a b k m).choose

@[simp]
theorem coeff_momentZetaSeries_eq_intCast (p : ℕ) [Fact p.Prime] (a b : (ZMod p)ˣ) (k m : ℕ) :
    PowerSeries.coeff m (momentZetaSeries p a b k) = (momentZetaCoeff p a b k m : ℚ) :=
  (exists_int_coeff_momentZetaSeries p a b k m).choose_spec

@[simp]
theorem momentZetaCoeff_zero (p : ℕ) [Fact p.Prime] (a b : (ZMod p)ˣ) (k : ℕ) :
    momentZetaCoeff p a b k 0 = 1 := by
  have h := coeff_momentZetaSeries_eq_intCast p a b k 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_momentZetaSeries] at h
  exact_mod_cast h.symm

theorem abs_momentZetaCoeff_le (p : ℕ) [Fact p.Prime] (a b : (ZMod p)ˣ) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, |(momentZetaCoeff p a b k m : ℝ)| ≤ C ^ m := by
  let C : ℝ := (p : ℝ) ^ (2 + 14 * k)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hC : 1 ≤ C := one_le_pow₀ hp1
  have hM_le : ∀ j : ℕ, (MM p a b k j : ℝ) ≤ C ^ j := by
    intro j
    simpa [C] using (Int.cast_le (R := ℝ)).mpr (MM_le p a b k j)
  have hnonneg : ∀ m : ℕ, (0 : ℝ) ≤ (momentZetaCoeff p a b k m : ℝ) := fun m => by
    have hq := coeff_nonneg_of_X_mul_derivative (MM p a b k)
      (momentZetaSeries p a b k) (constantCoeff_momentZetaSeries p a b k)
      (X_mul_derivative_momentZetaSeries p a b k)
      (fun j _ => MM_nonneg p a b k j) m
    rw [coeff_momentZetaSeries_eq_intCast] at hq
    exact_mod_cast hq
  have hbound : ∀ m : ℕ, (momentZetaCoeff p a b k m : ℝ) ≤ C ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => simp
      | succ r =>
        have hrec_q : ((momentZetaCoeff p a b k (r + 1) : ℤ) : ℚ) =
            ((r + 1 : ℕ) : ℚ)⁻¹ *
              ∑ j : Fin (r + 1),
                (MM p a b k (j.1 + 1) : ℚ) *
                  ((momentZetaCoeff p a b k (r - j.1) : ℤ) : ℚ) := by
          have h1 := coeff_momentZetaSeries_eq_intCast p a b k (r + 1)
          rw [momentZetaSeries, PowerSeries.coeff_mk, expSeriesCoeff_succ] at h1
          rw [← h1]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have h2 := coeff_momentZetaSeries_eq_intCast p a b k (r - j.1)
          rw [momentZetaSeries, PowerSeries.coeff_mk] at h2
          rw [h2]
        have hrec : (momentZetaCoeff p a b k (r + 1) : ℝ) =
            ((r + 1 : ℕ) : ℝ)⁻¹ *
              ∑ j : Fin (r + 1),
                (MM p a b k (j.1 + 1) : ℝ) *
                  (momentZetaCoeff p a b k (r - j.1) : ℝ) := by
          simpa using congr_arg (Rat.cast (K := ℝ)) hrec_q
        rw [hrec]
        have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
        calc
          ((r + 1 : ℕ) : ℝ)⁻¹ *
              ∑ j : Fin (r + 1),
                (MM p a b k (j.1 + 1) : ℝ) *
                  (momentZetaCoeff p a b k (r - j.1) : ℝ)
            ≤ ((r + 1 : ℕ) : ℝ)⁻¹ * ∑ _j : Fin (r + 1), C ^ (r + 1) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_)
                (inv_nonneg.mpr hr_pos.le)
              calc
                (MM p a b k (j.1 + 1) : ℝ) *
                    (momentZetaCoeff p a b k (r - j.1) : ℝ)
                  ≤ C ^ (j.1 + 1) * C ^ (r - j.1) :=
                    mul_le_mul (hM_le (j.1 + 1)) (ih (r - j.1) (by omega)) (hnonneg _)
                      (pow_nonneg (le_trans zero_le_one hC) _)
                _ = C ^ (r + 1) := by rw [← pow_add]; congr 1; omega
          _ = C ^ (r + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                inv_mul_cancel_left₀ hr_pos.ne']
  exact ⟨C, hC, fun m => by rw [abs_of_nonneg (hnonneg m)]; exact hbound m⟩

theorem moment_div_le_momentZetaCoeff {p : ℕ} [Fact p.Prime] {a b : (ZMod p)ˣ} {k m : ℕ} (hm : 1 ≤ m) :
    (MM p a b k m : ℝ) / (m : ℝ) ≤ (momentZetaCoeff p a b k m : ℝ) := by
  have hq := div_le_coeff_of_X_mul_derivative (MM p a b k)
    (momentZetaSeries p a b k) (constantCoeff_momentZetaSeries p a b k)
    (X_mul_derivative_momentZetaSeries p a b k)
    (fun j _ => MM_nonneg p a b k j) m hm
  rw [coeff_momentZetaSeries_eq_intCast] at hq
  exact_mod_cast hq

end Dwork.Birch
