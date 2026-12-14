import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.FiberTests
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasNodes
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.BinaryReduction
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.CutToGrid

/- CycleDefs -/
section

/-! Cyclic translations on odd residue classes with a common length for every class. -/

namespace GBLin.Fiber
open Finset Filter
open scoped BigOperators ComplexConjugate
noncomputable section

variable {Q T d m : ℕ} [NeZero Q] [NeZero T]

def rep (r : ZMod Q) : ℕ := (Q + 2*r.val) % (2*Q)

def carry (r : ZMod Q) (a : Fin d) : ZMod T :=
  (((rep r : ℤ) - 2^(a.val+1) - (rep (r + Alias.aliasNeg Q d a) : ℤ)) /
    ((2:ℤ)*Q) : ℤ)

def cycleStep (d m : ℕ) (f : ZMod Q → ZMod T → ℝ) (r : ZMod Q) (t : ZMod T) : ℝ :=
  𝔼 a : Fin d, 𝔼 i : Fin m,
    f (r + Alias.aliasNeg Q d a) (t + carry r a - shifts T (2*Q) d m a i)

def cycleInput (Q T : ℕ) [NeZero Q] [NeZero T] (r : ZMod Q) (t : ZMod T) : ℝ :=
  Alias.baseWeight Q r * primeSite (2*Q) T (rep r) t

def cycleMass (Q T d m : ℕ) [NeZero Q] [NeZero T] : ℝ :=
  let P := cycleStep (Q:=Q) (T:=T) d m
  𝔼 r, 𝔼 t, (P (P (P (cycleInput Q T))) r t)^2

def cycleFreq (Q T d m : ℕ) [NeZero Q] [NeZero T] (j : ZMod T) (a : Fin d) : ℝ :=
  ‖CP.sym phase (shifts T (2*Q) d m) j a‖

def cycleCoeff (Q T : ℕ) [NeZero Q] [NeZero T] (j : ZMod T) (r : ZMod Q) : ℝ :=
  ‖coef (fun t => (primeSite (2*Q) T (rep r) t : ℂ)) j‖

def cyclePower (Q T d m : ℕ) [NeZero Q] [NeZero T] (j : ZMod T) : ℝ :=
  let U := Alias.T (Alias.aliasNeg Q d) (cycleFreq Q T d m j)
  𝔼 r, (U (U (U (fun z => Alias.baseWeight Q z * cycleCoeff Q T j z))) r)^2


end
end GBLin.Fiber

end

/- CycleCellsRep -/
section

/-! Odd representatives modulo twice the base modulus. -/

namespace GBLin.Fiber

variable {Q : ℕ}

theorem rep_odd (ho : Odd Q) (r : ZMod Q) : Odd (rep r) := by
  rw [Nat.odd_iff, rep, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 Q)]
  rw [Nat.odd_iff] at ho
  omega

theorem rep_pos (ho : Odd Q) (r : ZMod Q) : 0 < rep r := by
  have h := Nat.odd_iff.mp (rep_odd ho r)
  omega

variable [NeZero Q]

theorem rep_lt (r : ZMod Q) : rep r < 2*Q := by
  have h := NeZero.pos Q
  exact Nat.mod_lt _ (by positivity)

theorem rep_cast (r : ZMod Q) : (rep r : ZMod Q) = 2*r := by
  have h : (Q + 2*r.val) % (2*Q) ≡ Q + 2*r.val [MOD Q] :=
    Nat.mod_mod_of_dvd _ (dvd_mul_left Q 2)
  rw [rep, (ZMod.natCast_eq_natCast_iff _ _ _).mpr h, Nat.cast_add, ZMod.natCast_self,
    zero_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]

theorem rep_coprime (ho : Odd Q) (r : ZMod Q) :
    (rep r).Coprime (2*Q) ↔ IsUnit r := by
  have h : IsUnit (2 : ZMod Q) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 Q).mpr (Nat.coprime_two_left.mpr ho)
  rw [Nat.coprime_mul_iff_right, Nat.coprime_two_right, and_iff_right (rep_odd ho r),
    ← ZMod.isUnit_iff_coprime, rep_cast, IsUnit.mul_iff, and_iff_right h]

end GBLin.Fiber

end

/- CycleParseval -/
section

/-! Plancherel on the cyclic fibers. Translation by a carry contributes
only a common unit phase for all shifts at a fixed label. -/

namespace GBLin.Fiber
open Finset
open scoped BigOperators ComplexConjugate

variable {Q T d m : ℕ} [NeZero Q] [NeZero T]

private theorem coef_translated (f : ZMod T → ℝ) (b j : ZMod T) :
    coef (fun t => (f (t+b):ℂ)) j = coef (fun t => (f t:ℂ)) j * phase b j := by
  calc
    _ = 𝔼 u : ZMod T, (f u:ℂ) * conj (phase (u-b) j) := by
      refine Fintype.expect_equiv (Equiv.addRight b) _ _ fun t => ?_
      simp
    _ = _ := by
      simp only [phase_waves.sub, map_mul, starRingEnd_self_apply,
        ← mul_assoc, ← expect_mul, coef]

private theorem coef_average {ι : Type} [Fintype ι] (f : ι → ZMod T → ℝ) (j : ZMod T) :
    coef (fun t => ((𝔼 i, f i t : ℝ):ℂ)) j =
      𝔼 i, coef (fun t => (f i t:ℂ)) j := by
  simp only [coef, Complex.ofReal_expect, expect_mul]
  rw [expect_comm]

private theorem coef_row (f : ZMod T → ℝ) (b j : ZMod T) (v : Fin m → ZMod T) :
    ‖coef (fun t => ((𝔼 i, f (t+b-v i) : ℝ):ℂ)) j‖ =
      ‖𝔼 i, phase (v i) j‖ * ‖coef (fun t => (f t:ℂ)) j‖ := by
  rw [coef_average (fun i t => f (t+b-v i))]
  simp_rw [add_sub_assoc, coef_translated, phase_waves.sub, ← mul_assoc, ← mul_expect]
  have hconj : (𝔼 i, conj (phase (v i) j)) = conj (𝔼 i, phase (v i) j) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      map_div₀, map_natCast, map_sum]
  rw [hconj, norm_mul, norm_mul, phase_waves.unit, mul_one, RCLike.norm_conj, mul_comm]

private theorem step_le (j : ZMod T) {f : ZMod Q → ZMod T → ℝ} {g : ZMod Q → ℝ}
    (hf : ∀ r, ‖coef (fun t => (f r t:ℂ)) j‖ ≤ g r) (r : ZMod Q) :
    ‖coef (fun t => (cycleStep d m f r t:ℂ)) j‖ ≤
      Alias.T (Alias.aliasNeg Q d) (cycleFreq Q T d m j) g r := by
  unfold cycleStep
  rw [coef_average (fun a t => 𝔼 i : Fin m, f (r + Alias.aliasNeg Q d a)
    (t + carry r a - shifts T (2*Q) d m a i))]
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect fun a _ => ?_)
  rw [coef_row]
  exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)

private theorem input_eq (j : ZMod T) (r : ZMod Q) :
    ‖coef (fun t => (cycleInput Q T r t:ℂ)) j‖ =
      Alias.baseWeight Q r * cycleCoeff Q T j r := by
  have hn : 0 ≤ Alias.baseWeight Q r := by
    unfold Alias.baseWeight
    split <;> positivity
  simp only [cycleInput, cycleCoeff, coef, Complex.ofReal_mul, mul_assoc, ← mul_expect]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]

theorem cycle_parseval (Q T d m : ℕ) [NeZero Q] [NeZero T] [NeZero d] [NeZero m] :
    cycleMass Q T d m ≤ ∑ j, cyclePower Q T d m j := by
  let P := cycleStep (Q:=Q) (T:=T) d m
  let f := P (P (P (cycleInput Q T)))
  have hE (r : ZMod Q) :
      (𝔼 t, (f r t)^2) = ∑ j, ‖coef (fun t => (f r t:ℂ)) j‖^2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      parseval (fun t => (f r t:ℂ))
  change (𝔼 r, 𝔼 t, (f r t)^2) ≤ _
  simp_rw [hE]
  rw [expect_sum_comm]
  refine sum_le_sum fun j _ => expect_le_expect fun r _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  apply step_le j
  intro s
  apply step_le j
  intro a
  apply step_le j
  exact fun x => (input_eq j x).le

end GBLin.Fiber

end
