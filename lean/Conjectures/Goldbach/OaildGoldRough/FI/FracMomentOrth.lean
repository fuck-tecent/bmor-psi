import Conjectures.Goldbach.OaildGoldRough.FI.FracDyadDef
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/FracMomentOrth.lean, Apache-2.0. -/

/-!
# Orthogonality for moments of rational frequencies

The numerator set is symmetric. Changing the sign of the numerator in the
conjugated factors makes all factors enter the same determinant. We only
clear denominators for the terms that survive the coprimality restriction.
The phase convention is that of logtrusoul's
Dyadic2kLitHighModulusGhClosure, Part013 (Apache-2.0).
-/

noncomputable section
namespace FIGold.FracMoment
open Finset Goldbach.Dyadic2k.HighModulus
open scoped ComplexConjugate

def flip (u : ℤ × ℕ) : ℤ × ℕ := (-u.1, u.2)

def wave (c : ℕ) (A : ℤ) (u : ℤ × ℕ) : ZMod c :=
  (A : ZMod c) * (u.1 : ZMod c) * (u.2 : ZMod c)⁻¹

private theorem clear_denominators {c m : ℕ} {A : ℤ}
    (t : Fin m → ℤ × ℕ) (ht : ∀ i, (t i).2.Coprime c)
    (hz : ∑ i, wave c A (t i) = 0) : (c : ℤ) ∣ A * fracDet t := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let d (i : Fin m) : ZMod c := ((t i).2 : ZMod c)
  calc
    _ = (∑ i, wave c A (t i)) * ∏ j, d j := by
      simp only [fracDet, Int.cast_mul, Int.cast_sum, Int.cast_prod, Int.cast_natCast,
        mul_sum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_prod_erase univ d (mem_univ i), wave]
      have hd : (d i)⁻¹ * d i = 1 := by
        rw [mul_comm]
        exact ZMod.coe_mul_inv_eq_one _ (ht i)
      change _ = (_ * (d i)⁻¹) * (d i * _)
      rw [mul_assoc, ← mul_assoc (d i)⁻¹, hd, one_mul]
      simp only [d, mul_assoc]
    _ = 0 := by rw [hz, zero_mul]

private theorem norm_pow_product (z : ℂ) (m : ℕ) :
    ((‖z‖ ^ (2*m) : ℝ) : ℂ) = ∏ i : Fin (2*m), if i.val < m then z else conj z := by
  rw [pow_mul, Complex.sq_norm, Complex.ofReal_pow, ← Complex.mul_conj, mul_pow,
    two_mul, Fin.prod_univ_add]
  simp [Fin.val_castAdd]

private theorem addChar_sum {c : ℕ} [NeZero c] {ι : Type*} (s : Finset ι)
    (g : ι → ZMod c) :
    ZMod.stdAddChar (∑ i ∈ s, g i) = ∏ i ∈ s, ZMod.stdAddChar (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

private theorem flip_sum {c : ℕ} [NeZero c] (A : ℤ) (x : ZMod c)
    (V : Finset (ℤ × ℕ)) (hV : ∀ a ∈ V, flip a ∈ V) (w : ℤ × ℕ → ℂ) :
    conj (∑ a ∈ V, w a * ZMod.stdAddChar (x * wave c A a)) =
      ∑ a ∈ V, conj (w (flip a)) * ZMod.stdAddChar (x * wave c A a) := by
  have hinv (a : ℤ × ℕ) (_ : a ∈ V) : flip (flip a) = a := by simp [flip]
  rw [map_sum]
  refine sum_nbij' flip flip hV hV hinv hinv fun a ha => ?_
  rw [hinv a ha, map_mul]
  have hneg : x * wave c A (flip a) = -(x * wave c A a) := by simp [flip, wave]
  rw [hneg, AddChar.map_neg_eq_inv, Complex.inv_eq_conj (by simp [ZMod.stdAddChar_apply])]

def fracSum {c : ℕ} [NeZero c] (A : ℤ) (V : Finset (ℤ × ℕ))
    (w : ℤ × ℕ → ℂ) (x : ZMod c) : ℂ :=
  ∑ a ∈ V, w a * ZMod.stdAddChar (x * wave c A a)

private theorem moment_expand {c : ℕ} [NeZero c] (m : ℕ) (A : ℤ)
    (V : Finset (ℤ × ℕ)) (hV : ∀ a ∈ V, flip a ∈ V) (w : ℤ × ℕ → ℂ) (x : ZMod c) :
    ((‖fracSum A V w x‖^(2*m) : ℝ) : ℂ) =
      ∑ t ∈ Fintype.piFinset (fun _ : Fin (2*m) => V),
        (∏ i, if i.val < m then w (t i) else conj (w (flip (t i)))) *
        ZMod.stdAddChar (x * ∑ i, wave c A (t i)) := by
  let W (i : Fin (2*m)) (a : ℤ × ℕ) :=
    if i.val < m then w a else conj (w (flip a))
  rw [norm_pow_product]
  calc
    _ = ∏ i, ∑ a ∈ V, W i a * ZMod.stdAddChar (x * wave c A a) := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i.val < m
      · simp only [W, ite_eq_left hi, fracSum]
      · simp only [W, ite_eq_right hi, fracSum, flip_sum A x V hV w]
    _ = _ := by
      rw [← sum_prod_piFinset V (fun i a => W i a * ZMod.stdAddChar (x * wave c A a))]
      refine sum_congr rfl fun t _ => ?_
      rw [prod_mul_distrib, mul_sum, addChar_sum]

/-- Completing the residue variable converts the even moment into a count
of tuples. No condition on common factors of the shift and modulus is needed. -/
theorem moment_le {c : ℕ} [NeZero c] (m : ℕ) (A : ℤ)
    (V : Finset (ℤ × ℕ)) (hV : ∀ a ∈ V, flip a ∈ V)
    (hcop : ∀ a ∈ V, a.2.Coprime c) (w : ℤ × ℕ → ℂ) (hw : ∀ a ∈ V, ‖w a‖ ≤ 1) :
    (∑ x : ZMod c, ‖fracSum A V w x‖^(2*m)) ≤ (c : ℝ) *
      (((Fintype.piFinset (fun _ : Fin (2*m) => V)).filter
        (fun t => (c : ℤ) ∣ A * fracDet t)).card : ℝ) := by
  let T := Fintype.piFinset (fun _ : Fin (2*m) => V)
  let W (t : Fin (2*m) → ℤ × ℕ) : ℂ :=
    ∏ i, if i.val < m then w (t i) else conj (w (flip (t i)))
  let v (t : Fin (2*m) → ℤ × ℕ) : ZMod c := ∑ i, wave c A (t i)
  have hW (t) (ht : t ∈ T) : ‖W t‖ ≤ 1 := by
    unfold W
    rw [norm_prod]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    have hi := Fintype.mem_piFinset.mp ht i
    split
    · exact hw _ hi
    · rw [Complex.norm_conj]
      exact hw _ (hV _ hi)
  have hmain : ((∑ x : ZMod c, ‖fracSum A V w x‖^(2*m) : ℝ) : ℂ) =
      ∑ t ∈ T.filter (fun t => v t = 0), W t * (c : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [moment_expand m A V hV w]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun t _ => ?_
    change (∑ x : ZMod c, W t * ZMod.stdAddChar (x * v t)) = _
    rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar c), ZMod.card]
    split <;> simp
  have hsub : T.filter (fun t => v t = 0) ⊆ T.filter (fun t => (c : ℤ) ∣ A * fracDet t) := by
    intro t ht
    obtain ⟨ht, hz⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht, clear_denominators t
      (fun i => hcop _ (Fintype.mem_piFinset.mp ht i)) hz⟩
  have h := congrArg norm hmain
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  refine h.le.trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ _ ∈ T.filter (fun t => v t = 0), (c : ℝ) := by
      refine sum_le_sum fun t ht => ?_
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) (hW t (mem_filter.mp ht).1)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hsub) (Nat.cast_nonneg _)

end FIGold.FracMoment
