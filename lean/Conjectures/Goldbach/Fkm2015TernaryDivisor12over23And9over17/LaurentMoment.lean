import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.Laurent
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.BirchMoment

/-!
Twisting the three Laurent coefficients by the second, second and fourth
powers of the same scalar permutes the values of the additive character.
We sum over that scalar as well as the parameter of the family. This
expresses each even moment as an integer count over a product of tori.

Adapted from FriedlanderIwaniec1985Tau3Ap58over115/BirchMoment.lean
(Apache-2.0). Its finite-field character arguments were adapted from
Google DeepMind formal-papers, Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/FiniteFieldModel.lean
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/MomentZeta.lean
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section

namespace Dwork.FKM.LaurentMoment

abbrev Atom (K : Type*) [Field K] := Kˣ × Kˣ × Kˣ
abbrev Pt (K : Type*) [Field K] (k : ℕ) := Kˣ × (Fin (2*k) → Atom K)

def phase {K : Type*} [Field K] (a b c : K) (x : Atom K) : K :=
  (x.1 : K) + (x.2.1 : K) + (x.2.2 : K) + a / (x.1 : K) + b / (x.2.1 : K) +
    c / ((x.1 : K) * (x.2.1 : K) * (x.2.2 : K))

def total {K : Type*} [Field K] {k : ℕ} (r s : ℕ) (a b c : K) (x : Pt K k) : K :=
  ∑ j, phase (a * (x.1 : K)^r) (b * (x.1 : K)^s) (c * (x.1 : K)^(r+s)) (x.2 j)

def MM (p r s : ℕ) [Fact p.Prime] (a b c : ZMod p) (k m : ℕ) : ℤ :=
  if m = 0 then 0 else
    ∑ x : Pt (FqSubfield p 1 m) k, Birch.traceValue (fqTrace p 1 m
      (total r s (zmodInFq p 1 m a) (zmodInFq p 1 m b) (zmodInFq p 1 m c) x))

section Char

variable {K F : Type*} [Field K] [Fintype Kˣ] [Field F]

theorem S_mulShift (ψ : AddChar K F) (h : Kˣ) (a b c : K) :
    S (ψ.mulShift (h : K)) a b c =
      S ψ ((h : K)^2 * a) ((h : K)^2 * b) ((h : K)^4 * c) := by
  unfold S
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun x => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun y => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun z => ?_
  have hh (q : Kˣ) : Equiv.mulLeft h q = h * q := rfl
  simp only [AddChar.mulShift_apply, hh, Units.val_mul]
  congr 1
  field_simp

theorem star_S [Finite K] (ψ : AddChar K ℂ) (a b c : K) :
    star (S ψ a b c) = S ψ a b c := by
  have hstar (x : K) : star (ψ x) = ψ⁻¹ x := by
    rw [RCLike.star_def, ← Complex.inv_eq_conj (ψ.norm_apply x), AddChar.inv_apply,
      ψ.map_neg_eq_inv]
  have hneg : ψ⁻¹ = ψ.mulShift ((-1 : Kˣ) : K) := by
    ext x
    simp [AddChar.mulShift_apply, AddChar.inv_apply, ψ.map_neg_eq_inv]
  calc
    _ = S ψ⁻¹ a b c := by simp only [S, star_sum, hstar]
    _ = _ := by rw [hneg, S_mulShift]; simp [show (-1 : K)^4 = 1 by ring]

lemma S_eq_sum (ψ : AddChar K F) (a b c : K) :
    S ψ a b c = ∑ x : Atom K, ψ (phase a b c x) := by
  simp only [S, Atom, Fintype.sum_prod_type, phase]

private theorem sum_S_pow (r s k : ℕ) (ψ : AddChar K F) (a b c : K) :
    (∑ t : Kˣ, S ψ (a * (t : K)^r) (b * (t : K)^s) (c * (t : K)^(r+s)) ^ (2 * k)) =
      ∑ x : Pt K k, ψ (total r s a b c x) := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hpow (x : F) : x ^ (2 * k) = ∏ _i : Fin (2 * k), x := by simp
  rw [hpow, S_eq_sum, Finset.prod_univ_sum]
  have hψ (u : Finset (Fin (2*k))) (g : Fin (2*k) → K) :
      ψ (∑ j ∈ u, g j) = ∏ j ∈ u, ψ (g j) := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert i u hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ψ.map_add_eq_mul, ih]
  simp only [Fintype.piFinset_univ, total, hψ]

end Char

variable {p m r s k : ℕ} [Fact p.Prime] {a b c : ZMod p}

private lemma zmod_scale (h : (ZMod p)ˣ) (d : ZMod p) (j : ℕ) :
    zmodInFq p 1 m ((h : ZMod p)^j * d) =
      (zmodUnitInFq p 1 m h : FqSubfield p 1 m)^j * zmodInFq p 1 m d := by
  apply Subtype.ext
  simp

theorem sum_SAt_pow_eq_MM {F : Type*} [Field F] {ω : F}
    (hω : ω ^ p = 1) (hω1 : ω ≠ 1) (hm : 1 ≤ m) :
    (∑ h : (ZMod p)ˣ, ∑ t : (FqSubfield p 1 m)ˣ,
      SAt p m r s ((h : ZMod p)^2 * a) ((h : ZMod p)^2 * b)
        ((h : ZMod p)^4 * c) t ω hω ^ (2*k)) =
      (MM p r s a b c k m : F) := by
  classical
  let ψ := canonicalAddChar p 1 m ω hω
  let α := zmodInFq p 1 m a
  let β := zmodInFq p 1 m b
  let γ := zmodInFq p 1 m c
  have hterm (h : (ZMod p)ˣ) (t : (FqSubfield p 1 m)ˣ) :
      SAt p m r s ((h : ZMod p)^2 * a) ((h : ZMod p)^2 * b)
        ((h : ZMod p)^4 * c) t ω hω =
        S (ψ.mulShift (zmodUnitInFq p 1 m h : FqSubfield p 1 m))
          (α * (t : FqSubfield p 1 m)^r) (β * (t : FqSubfield p 1 m)^s)
          (γ * (t : FqSubfield p 1 m)^(r+s)) := by
    rw [S_mulShift, SAt, zmod_scale, zmod_scale, zmod_scale, mul_assoc, mul_assoc, mul_assoc]
  simp_rw [hterm, sum_S_pow]
  rw [Finset.sum_comm, MM, ite_eq_right (by omega : m ≠ 0), Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∑ h : (ZMod p)ˣ, ω ^ (fqTrace p 1 m (zmodInFq p 1 m (h : ZMod p) *
    total r s α β γ x)).val) = _
  simp_rw [fqTrace_mul_zmod]
  exact Birch.sum_zmod_units_trace hω hω1 _

theorem MM_real_eq_sum_norm_pow {ω : ℂ} (hω : ω ^ p = 1) (hω1 : ω ≠ 1)
    (hm : 1 ≤ m) :
    (MM p r s a b c k m : ℝ) =
      ∑ h : (ZMod p)ˣ, ∑ t : (FqSubfield p 1 m)ˣ,
        ‖SAt p m r s ((h : ZMod p)^2 * a) ((h : ZMod p)^2 * b)
          ((h : ZMod p)^4 * c) t ω hω‖ ^ (2*k) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_intCast, ← sum_SAt_pow_eq_MM hω hω1 hm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  let x := SAt p m r s ((h : ZMod p)^2 * a) ((h : ZMod p)^2 * b)
    ((h : ZMod p)^4 * c) t ω hω
  have hs : star x = x := star_S _ _ _ _
  have he : x ^ 2 = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [sq x, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rw [← RCLike.star_def, hs]
  rw [pow_mul, pow_mul, Complex.ofReal_pow, he]

theorem MM_nonneg (p r s : ℕ) [Fact p.Prime] (a b c : ZMod p) (k m : ℕ) :
    0 ≤ MM p r s a b c k m := by
  by_cases hm : 1 ≤ m
  · have hp : p.Prime := Fact.out
    suffices (0 : ℝ) ≤ (MM p r s a b c k m : ℝ) by exact_mod_cast this
    rw [MM_real_eq_sum_norm_pow (expTwoPiI_pow hp.ne_zero) (expTwoPiI_ne_one hp.one_lt) hm]
    positivity
  simp [MM, show m = 0 by omega]

theorem norm_SAt_pow_le_MM {ω : ℂ} (hω : ω ^ p = 1) (hω1 : ω ≠ 1)
    (hm : 1 ≤ m) (t : (FqSubfield p 1 m)ˣ) :
    ‖SAt p m r s a b c t ω hω‖ ^ (2*k) ≤ (MM p r s a b c k m : ℝ) := by
  rw [MM_real_eq_sum_norm_pow hω hω1 hm]
  refine le_trans ?_ (Finset.single_le_sum (f := fun h : (ZMod p)ˣ =>
      ∑ t : (FqSubfield p 1 m)ˣ, ‖SAt p m r s ((h : ZMod p)^2 * a)
        ((h : ZMod p)^2 * b) ((h : ZMod p)^4 * c) t ω hω‖ ^ (2*k))
      (fun _ _ => by positivity) (Finset.mem_univ 1))
  simp only [Units.val_one, one_pow, one_mul]
  exact Finset.single_le_sum (f := fun t => ‖SAt p m r s a b c t ω hω‖ ^ (2*k))
    (fun _ _ => by positivity) (Finset.mem_univ t)

end Dwork.FKM.LaurentMoment
