import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.BirchDefs
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.BirchMoment.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/- The private shift and additive orthogonality lemmas are adapted from
   Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/FiniteFieldModel.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/MomentZeta.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section

namespace Dwork.Birch

section Shift

variable {K F : Type*} [Field K] [Fintype Kˣ] [Field F]

private lemma hyperKloostermanSum_mulShift {R S : Type*} [CommRing R] [Fintype Rˣ]
    [CommSemiring S] (ψ : AddChar R S) (c : Rˣ) (n : ℕ) (b : Rˣ) :
    AddChar.hyperKloostermanSum (ψ.mulShift (c : R)) n b =
      AddChar.hyperKloostermanSum ψ n (c ^ n * b) := by
  classical
  rw [AddChar.hyperKloostermanSum_def, AddChar.hyperKloostermanSum_def]
  refine Finset.sum_bij (fun u _ i => c * u i) (fun u hu => ?_)
    (fun _ _ _ _ h => funext fun i => mul_left_cancel (congr_fun h i))
    (fun v hv => ?_) (fun u _ => by simp only [AddChar.mulShift_apply, Finset.mul_sum,
      Units.val_mul])
  · rw [Units.mem_hyperbolaFinset] at hu ⊢
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hu]
  · rw [Units.mem_hyperbolaFinset] at hv
    refine ⟨fun i => c⁻¹ * v i, ?_, funext fun i => mul_inv_cancel_left c (v i)⟩
    rw [Units.mem_hyperbolaFinset, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hv, ← mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, one_mul]

theorem B_mulShift (ψ : AddChar K F) (c a b : Kˣ) :
    B (ψ.mulShift (c : K)) a b = B ψ (c ^ 2 * a) (c ^ 2 * b) := by
  unfold B
  refine Fintype.sum_equiv (Equiv.mulLeft c) _ _ fun j => ?_
  have hc (d : Kˣ) : c ^ 3 * (d * j) = c ^ 2 * d * (c * j) := by
    rw [pow_succ]; ac_rfl
  rw [show (Equiv.mulLeft c) j = c * j from rfl]
  simp only [hyperKloostermanSum_mulShift, hc, Units.val_mul,
    AddChar.mulShift_apply]

theorem C_mulShift [Fintype K] (ψ : AddChar K F) (c a b : Kˣ) :
    C (ψ.mulShift (c : K)) a b = C ψ (c ^ 2 * a) (c ^ 2 * b) := by
  simp only [C, B_mulShift]

theorem B_eq_sum (ψ : AddChar K F) (a b : Kˣ) :
    B ψ a b = ∑ x : Raw K, ψ (rawPhase a b x) := by
  have h3 (z : Kˣ) : ψ.hyperKloostermanSum 3 z =
      ∑ u : Kˣ, ∑ v : Kˣ, ψ ((z * u⁻¹ * v⁻¹ : Kˣ) : K) * ψ (v : K) * ψ (u : K) := by
    rw [AddChar.hyperKloostermanSum_succ]
    simp_rw [AddChar.hyperKloostermanSum_succ ψ 1, AddChar.hyperKloostermanSum_one,
      Finset.sum_mul]
  simp only [B, h3, Fintype.sum_prod_type, rawPhase, AddChar.map_add_eq_mul, mul_assoc,
    Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem C_eq_sum [Fintype K] (ψ : AddChar K F) (a b : Kˣ) :
    C ψ a b = ∑ x : Atom K, ψ (phase a b x) := by
  simp [C, B_eq_sum, Atom, Fintype.sum_sum_type, phase, sq, add_assoc]

theorem star_B [Finite K] (ψ : AddChar K ℂ) (a b : Kˣ) : star (B ψ a b) = B ψ a b := by
  have hstar (x : K) : star (ψ x) = ψ⁻¹ x := by
    rw [RCLike.star_def, ← Complex.inv_eq_conj (ψ.norm_apply x), AddChar.inv_apply,
      ψ.map_neg_eq_inv]
  have hneg : ψ⁻¹ = ψ.mulShift ((-1 : Kˣ) : K) := by
    ext x
    simp [AddChar.mulShift_apply, AddChar.inv_apply, ψ.map_neg_eq_inv]
  calc
    _ = B ψ⁻¹ a b := by simp only [B_eq_sum, star_sum, hstar]
    _ = _ := by rw [hneg, B_mulShift]; simp

theorem star_C [Fintype K] (ψ : AddChar K ℂ) (a b : Kˣ) : star (C ψ a b) = C ψ a b := by
  simp [C, star_B]

end Shift

section Moment

variable {p r k : ℕ} [Fact p.Prime] {a b : (ZMod p)ˣ}

private lemma sum_zmod_units_pow_eq_neg_one {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    {ω : F} (hω : ω ^ p = 1) (hω1 : ω ≠ 1) :
    (∑ t ∈ Finset.univ.erase (0 : ZMod p), ω ^ t.val) = -1 := by
  have hall : (∑ t : ZMod p, ω ^ t.val) = 0 := by
    have heq : (∑ t : ZMod p, ω ^ t.val) = ∑ j ∈ Finset.range p, ω ^ j :=
      Finset.sum_bij (fun t _ => t.val) (fun t _ => Finset.mem_range.mpr t.val_lt)
        (fun _ _ _ _ h => ZMod.val_injective p h)
        (fun j hj => ⟨(j : ZMod p), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
        (fun _ _ => rfl)
    rw [heq]
    have hmul := geom_sum_mul ω p
    rw [hω, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hω1)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), ZMod.val_zero, pow_zero] at hall
  exact eq_neg_of_add_eq_zero_right hall

theorem sum_zmod_units_trace {F : Type*} [Field F] {ω : F} (hω : ω ^ p = 1)
    (hω1 : ω ≠ 1) (t : ZMod p) :
    (∑ c : (ZMod p)ˣ, ω ^ ((c : ZMod p) * t).val) = (traceValue t : F) := by
  by_cases ht : t = 0
  · have hp : Fintype.card (ZMod p)ˣ = p - 1 := by rw [Fintype.card_units, ZMod.card]
    simp [ht, traceValue, hp, Nat.cast_sub (Fact.out : p.Prime).one_le]
  rw [traceValue, ite_eq_right ht]
  push_cast
  rw [← sum_zmod_units_pow_eq_neg_one hω hω1]
  refine Finset.sum_bij (fun c _ => (c : ZMod p) * t)
    (fun c _ => Finset.mem_erase.mpr ⟨mul_ne_zero c.ne_zero ht, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Units.ext (mul_right_cancel₀ ht h)) ?_ (fun _ _ => rfl)
  intro x hx
  exact ⟨Units.mk0 (x / t) (div_ne_zero (Finset.mem_erase.mp hx).1 ht), Finset.mem_univ _,
    div_mul_cancel₀ x ht⟩

private theorem sum_C_pow {K F : Type*} [Field K] [Fintype K] [Fintype Kˣ] [Field F]
    (ψ : AddChar K F) (a b : Kˣ) :
    (∑ s : Kˣ, C ψ (a * s ^ 3) (b * s) ^ (2 * k)) =
      ∑ x : Pt K k, ψ (total a b x) := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hpow (x : F) : x ^ (2 * k) = ∏ _i : Fin (2 * k), x := by simp
  rw [hpow, C_eq_sum, Finset.prod_univ_sum]
  have hψ (t : Finset (Fin (2 * k))) (g : Fin (2 * k) → K) :
      ψ (∑ i ∈ t, g i) = ∏ i ∈ t, ψ (g i) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i u hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ψ.map_add_eq_mul, ih]
  simp only [Fintype.piFinset_univ, total, hψ]

theorem zmodUnit_sq_mul (p r : ℕ) [Fact p.Prime] (c a : (ZMod p)ˣ) :
    zmodUnitInFq p 1 r (c ^ 2 * a) = zmodUnitInFq p 1 r c ^ 2 * zmodUnitInFq p 1 r a := by
  apply Units.ext
  apply Subtype.ext
  simp only [zmodUnitInFq_coe, Units.val_mul, sq, map_mul,
    Subfield.coe_mul]

theorem sum_CAt_pow_eq_MM {F : Type*} [Field F] {ω : F}
    (hω : ω ^ p = 1) (hω1 : ω ≠ 1) (hr : 1 ≤ r) :
    (∑ c : (ZMod p)ˣ, ∑ s : (FqSubfield p 1 r)ˣ,
      CAt p r (c ^ 2 * a) (c ^ 2 * b) s ω hω ^ (2 * k)) =
      (MM p a b k r : F) := by
  classical
  let ψ := canonicalAddChar p 1 r ω hω
  let α := zmodUnitInFq p 1 r a
  let β := zmodUnitInFq p 1 r b
  have hterm (c : (ZMod p)ˣ) (s : (FqSubfield p 1 r)ˣ) :
      CAt p r (c ^ 2 * a) (c ^ 2 * b) s ω hω =
        C (ψ.mulShift (zmodUnitInFq p 1 r c : FqSubfield p 1 r)) (α * s ^ 3) (β * s) := by
    rw [C_mulShift, CAt, zmodUnit_sq_mul, zmodUnit_sq_mul, mul_assoc, mul_assoc]
  simp_rw [hterm, sum_C_pow]
  rw [Finset.sum_comm, MM, ite_eq_right (by omega : r ≠ 0), Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∑ c : (ZMod p)ˣ, ω ^ (fqTrace p 1 r (zmodInFq p 1 r (c : ZMod p) *
    total α β x)).val) = _
  simp_rw [fqTrace_mul_zmod]
  exact sum_zmod_units_trace hω hω1 _

theorem MM_real_eq_sum_norm_pow {ω : ℂ} (hω : ω ^ p = 1) (hω1 : ω ≠ 1)
    (hr : 1 ≤ r) :
    (MM p a b k r : ℝ) =
      ∑ c : (ZMod p)ˣ, ∑ s : (FqSubfield p 1 r)ˣ,
        ‖CAt p r (c ^ 2 * a) (c ^ 2 * b) s ω hω‖ ^ (2 * k) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_intCast, ← sum_CAt_pow_eq_MM hω hω1 hr, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  let x := CAt p r (c ^ 2 * a) (c ^ 2 * b) s ω hω
  have hs : star x = x := star_C _ _ _
  have he : x ^ 2 = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [sq x, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rw [← RCLike.star_def, hs]
  rw [pow_mul, pow_mul, Complex.ofReal_pow, he]

theorem MM_nonneg (p : ℕ) [Fact p.Prime] (a b : (ZMod p)ˣ) (k r : ℕ) :
    0 ≤ MM p a b k r := by
  by_cases hr : 1 ≤ r
  · have hp : p.Prime := Fact.out
    suffices (0 : ℝ) ≤ (MM p a b k r : ℝ) by exact_mod_cast this
    rw [MM_real_eq_sum_norm_pow (expTwoPiI_pow hp.ne_zero) (expTwoPiI_ne_one hp.one_lt) hr]
    positivity
  simp [MM, show r = 0 by omega]

theorem norm_CAt_pow_le_MM {ω : ℂ} (hω : ω ^ p = 1) (hω1 : ω ≠ 1)
    (hr : 1 ≤ r) (s : (FqSubfield p 1 r)ˣ) :
    ‖CAt p r a b s ω hω‖ ^ (2 * k) ≤ (MM p a b k r : ℝ) := by
  rw [MM_real_eq_sum_norm_pow hω hω1 hr]
  refine le_trans ?_ (Finset.single_le_sum (f := fun c : (ZMod p)ˣ =>
      ∑ t : (FqSubfield p 1 r)ˣ, ‖CAt p r (c ^ 2 * a) (c ^ 2 * b) t ω hω‖ ^ (2 * k))
      (fun _ _ => by positivity) (Finset.mem_univ 1))
  simp only [one_pow, one_mul]
  exact Finset.single_le_sum (f := fun t => ‖CAt p r a b t ω hω‖ ^ (2 * k))
    (fun _ _ => by positivity) (Finset.mem_univ s)

end Moment

theorem B_ringEquiv {K K' F : Type*} [Field K] [Field K'] [Fintype Kˣ] [Fintype K'ˣ]
    [Field F] (e : K ≃+* K') (ψ : AddChar K' F) (a b : Kˣ) :
    B (ψ.compAddMonoidHom e.toAddMonoidHom) a b =
      B ψ (Units.mapEquiv e.toMulEquiv a) (Units.mapEquiv e.toMulEquiv b) := by
  unfold B
  refine Fintype.sum_equiv (Units.mapEquiv e.toMulEquiv).toEquiv _ _ fun x => ?_
  rw [AddChar.hyperKloostermanSum_ringEquiv, AddChar.hyperKloostermanSum_ringEquiv,
    map_mul, map_mul]
  rfl

def primeEquiv (p : ℕ) [Fact p.Prime] : ZMod p ≃+* FqSubfield p 1 1 where
  toFun := zmodInFq p 1 1
  invFun := fqTrace p 1 1
  left_inv x := by
    apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
    rw [algebraMap_fqTrace]
    simp
  right_inv x := by
    apply Subtype.ext
    rw [zmodInFq_coe, algebraMap_fqTrace]
    simp
  map_mul' _ _ := by apply Subtype.ext; simp
  map_add' _ _ := by apply Subtype.ext; simp

theorem CAt_one_eq_std (p : ℕ) [Fact p.Prime] (a b : (ZMod p)ˣ) :
    CAt p 1 a b 1 (expTwoPiI p) (expTwoPiI_pow (Fact.out : p.Prime).ne_zero) =
      B ZMod.stdAddChar a b + 1 + (p : ℂ) + (p : ℂ)^2 := by
  let ψ := canonicalAddChar p 1 1 (expTwoPiI p) (expTwoPiI_pow (Fact.out : p.Prime).ne_zero)
  have hp : ψ.compAddMonoidHom (primeEquiv p).toAddMonoidHom = ZMod.stdAddChar := by
    ext x
    change (expTwoPiI p) ^ ((primeEquiv p).symm (primeEquiv p x)).val =
      ZMod.stdAddChar (N := p) x
    rw [RingEquiv.symm_apply_apply, expTwoPiI, ← Complex.exp_nat_mul]
    have h := ZMod.stdAddChar_coe (N := p) (x.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at h
    rw [h]
    congr 1
    ring
  have hu (x : (ZMod p)ˣ) : Units.mapEquiv (primeEquiv p).toMulEquiv x =
      zmodUnitInFq p 1 1 x := by apply Units.ext; rfl
  rw [CAt, C, one_pow, mul_one, mul_one, card_fqSubfield p 1 1 (by decide) (by decide),
    one_mul, pow_one, ← hp, B_ringEquiv, hu, hu]

end Dwork.Birch
