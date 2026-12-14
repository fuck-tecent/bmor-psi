import Mathlib

-- Catalan.Classical.Reduction
section
namespace Catalan

theorem five_pow_hundred : ¬ (5 ^ 100 ≡ 1 [MOD 101 ^ 2]) := by
  norm_num

theorem reduce_to_primes : (∀ p q : ℕ, p.Prime → q.Prime → ∀ x y : ℤ, 1 < x → 1 < y →
    x ^ p = y ^ q + 1 → p = 2 ∧ q = 3 ∧ x = 3 ∧ y = 2) →
    ∀ (x y : ℤ) (a b : ℕ), 1 < a → 1 < b → 1 < x → 1 < y → x ^ a = y ^ b + 1 →
    a = 2 ∧ b = 3 ∧ x = 3 ∧ y = 2 := by
  intro hclass x y a b ha hb hx hy hxy
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
  obtain ⟨q, hq, hqb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  obtain ⟨a', ha'⟩ := exists_eq_mul_right_of_dvd hpa
  obtain ⟨b', hb'⟩ := exists_eq_mul_right_of_dvd hqb
  have ha'pos : 0 < a' := by
    by_contra hzero
    have hzero' : a' = 0 := Nat.eq_zero_of_not_pos hzero
    rw [hzero', mul_zero] at ha'
    omega
  have hb'pos : 0 < b' := by
    by_contra hzero
    have hzero' : b' = 0 := Nat.eq_zero_of_not_pos hzero
    rw [hzero', mul_zero] at hb'
    omega
  have hx' : 1 < x ^ a' := one_lt_pow₀ hx ha'pos.ne'
  have hy' : 1 < y ^ b' := one_lt_pow₀ hy hb'pos.ne'
  have hxpow : (x ^ a') ^ p = x ^ a := by
    rw [← pow_mul, ha', Nat.mul_comm]
  have hypow : (y ^ b') ^ q = y ^ b := by
    rw [← pow_mul, hb', Nat.mul_comm]
  have hinner : (x ^ a') ^ p = (y ^ b') ^ q + 1 := by
    rw [hxpow, hypow]
    exact hxy
  obtain ⟨hp2, hq3, hx3, hy2⟩ := hclass p q hp hq (x ^ a') (y ^ b') hx' hy' hinner
  have hxpowNat : x.natAbs ^ a' = 3 := by
    simpa [Int.natAbs_pow] using congrArg Int.natAbs hx3
  have hypowNat : y.natAbs ^ b' = 2 := by
    simpa [Int.natAbs_pow] using congrArg Int.natAbs hy2
  have hxa' : x.natAbs = 3 ∧ a' = 1 := (Nat.prime_three.pow_eq_iff).mp hxpowNat
  have hyb' : y.natAbs = 2 ∧ b' = 1 := (Nat.prime_two.pow_eq_iff).mp hypowNat
  have hxeq : x = 3 := by
    have hxnonneg : 0 ≤ x := by omega
    calc
      x = |x| := (abs_of_nonneg hxnonneg).symm
      _ = (x.natAbs : ℤ) := (Int.natCast_natAbs x).symm
      _ = 3 := by exact_mod_cast hxa'.1
  have hyeq : y = 2 := by
    have hynonneg : 0 ≤ y := by omega
    calc
      y = |y| := (abs_of_nonneg hynonneg).symm
      _ = (y.natAbs : ℤ) := (Int.natCast_natAbs y).symm
      _ = 2 := by exact_mod_cast hyb'.1
  have haeq : a = 2 := by
    rw [ha', hxa'.2, mul_one]
    exact hp2
  have hbeq : b = 3 := by
    rw [hb', hyb'.2, mul_one]
    exact hq3
  exact ⟨haeq, hbeq, hxeq, hyeq⟩

end Catalan
end


-- Catalan.CaseOne.PrimaryUnits
section
noncomputable section
namespace Catalan.UnitQuotient

def qPowers (B : Type*) [CommGroup B] (q : ℕ) : Subgroup B where
  carrier := {b | ∃ a : B, a ^ q = b}
  one_mem' := ⟨1, one_pow q⟩
  mul_mem' := by
    rintro a b ⟨a', rfl⟩ ⟨b', rfl⟩
    exact ⟨a' * b', mul_pow a' b' q⟩
  inv_mem' := by
    rintro a ⟨a', rfl⟩
    exact ⟨a'⁻¹, inv_pow a' q⟩

abbrev ModSquare (A : Type*) [CommRing A] (q : ℕ) :=
  A ⧸ Ideal.span ({(q : A) ^ 2} : Set A)

def modSquareUnit (A : Type*) [CommRing A] (q : ℕ) : Aˣ →* (ModSquare A q)ˣ :=
  Units.map (Ideal.Quotient.mk (Ideal.span ({(q : A) ^ 2} : Set A))).toMonoidHom

def primaryUnits (A : Type*) [CommRing A] (q : ℕ) : Subgroup Aˣ :=
  (qPowers (ModSquare A q)ˣ q).comap (modSquareUnit A q)

lemma mem_primaryUnits_iff (A : Type*) [CommRing A] (q : ℕ) (hq : 0 < q) (u : Aˣ) :
    u ∈ primaryUnits A q ↔ ∃ v : A, (q : A) ^ 2 ∣ (u : A) - v ^ q := by
  constructor
  · intro hu
    change modSquareUnit A q u ∈ qPowers (ModSquare A q)ˣ q at hu
    change ∃ w : (ModSquare A q)ˣ, w ^ q = modSquareUnit A q u at hu
    obtain ⟨w, hw⟩ := hu
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (w : ModSquare A q)
    have hval : (w : ModSquare A q) ^ q =
        Ideal.Quotient.mk (Ideal.span ({(q : A) ^ 2} : Set A)) (u : A) := by
      have hval := congrArg (fun z : (ModSquare A q)ˣ => (z : ModSquare A q)) hw
      change (w : ModSquare A q) ^ q =
        Ideal.Quotient.mk (Ideal.span ({(q : A) ^ 2} : Set A)) (u : A) at hval
      exact hval
    have hqeq : (Ideal.Quotient.mk (Ideal.span ({(q : A) ^ 2} : Set A))) (v ^ q) =
        Ideal.Quotient.mk (Ideal.span ({(q : A) ^ 2} : Set A)) (u : A) := by
      calc
        Ideal.Quotient.mk (Ideal.span ({(q : A) ^ 2} : Set A)) (v ^ q) =
            (Ideal.Quotient.mk (Ideal.span ({(q : A) ^ 2} : Set A)) v) ^ q := by
              rw [map_pow]
        _ = (w : ModSquare A q) ^ q := by rw [hv]
        _ = Ideal.Quotient.mk (Ideal.span ({(q : A) ^ 2} : Set A)) (u : A) := hval
    have hmem : (u : A) - v ^ q ∈ Ideal.span ({(q : A) ^ 2} : Set A) := by
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem (u : A) (v ^ q)).mp hqeq.symm
    exact ⟨v, Ideal.mem_span_singleton.mp hmem⟩
  · rintro ⟨v, hv⟩
    change modSquareUnit A q u ∈ qPowers (ModSquare A q)ˣ q
    change ∃ w : (ModSquare A q)ˣ, w ^ q = modSquareUnit A q u
    have hmem : (u : A) - v ^ q ∈ Ideal.span ({(q : A) ^ 2} : Set A) :=
      Ideal.mem_span_singleton.mpr hv
    have hqeq : Ideal.Quotient.mk (Ideal.span ({(q : A) ^ 2} : Set A)) (u : A) =
        Ideal.Quotient.mk (Ideal.span ({(q : A) ^ 2} : Set A)) (v ^ q) :=
      Ideal.Quotient.mk_eq_mk_iff_sub_mem (u : A) (v ^ q) |>.mpr hmem
    have hunitpow : IsUnit ((Ideal.Quotient.mk
        (Ideal.span ({(q : A) ^ 2} : Set A))) v ^ q) := by
      rw [← map_pow, ← hqeq]
      exact IsUnit.map _ u.isUnit
    have hunit : IsUnit (Ideal.Quotient.mk
        (Ideal.span ({(q : A) ^ 2} : Set A)) v) :=
      (isUnit_pow_iff hq.ne').mp hunitpow
    let w : (ModSquare A q)ˣ := hunit.unit
    refine ⟨w, ?_⟩
    apply Units.ext
    have hw : (w : ModSquare A q) =
        Ideal.Quotient.mk (Ideal.span ({(q : A) ^ 2} : Set A)) v :=
      hunit.unit_spec
    change (w : ModSquare A q) ^ q =
      Ideal.Quotient.mk (Ideal.span ({(q : A) ^ 2} : Set A)) (u : A)
    rw [hw, ← map_pow]
    exact hqeq.symm

lemma qPowers_le_primaryUnits (A : Type*) [CommRing A] (q : ℕ) :
    qPowers Aˣ q ≤ primaryUnits A q := by
  intro u hu
  change modSquareUnit A q u ∈ qPowers (ModSquare A q)ˣ q
  change ∃ w : (ModSquare A q)ˣ, w ^ q = modSquareUnit A q u
  change ∃ v : Aˣ, v ^ q = u at hu
  obtain ⟨v, rfl⟩ := hu
  exact ⟨modSquareUnit A q v, by rw [map_pow]⟩

end Catalan.UnitQuotient
end
end


-- Catalan.CaseOne.PowerQuotient
section
noncomputable section
namespace Catalan.UnitQuotient

abbrev PowerQuotient (B : Type*) [CommGroup B] (q : ℕ) :=
  Additive (B ⧸ qPowers B q)

def powerClass {B : Type*} [CommGroup B] (q : ℕ) (b : B) : PowerQuotient B q :=
  Additive.ofMul (QuotientGroup.mk b)

lemma powerQuotient_exponent {B : Type*} [CommGroup B]
    (q : ℕ) (v : PowerQuotient B q) : q • v = 0 := by
  induction v using QuotientGroup.induction_on with
  | _ b =>
    change Additive.ofMul (QuotientGroup.mk (b ^ q)) = 0
    apply Additive.ofMul.injective
    exact (QuotientGroup.eq_one_iff (b ^ q)).mpr ⟨b, rfl⟩

noncomputable instance powerQuotientModule (B : Type*) [CommGroup B] (q : ℕ) :
    Module (ZMod q) (PowerQuotient B q) :=
  AddCommGroup.zmodModule (powerQuotient_exponent (B := B) q)

noncomputable def powerMap {B D : Type*} [CommGroup B] [CommGroup D]
    (q : ℕ) (f : B →* D) : PowerQuotient B q →ₗ[ZMod q] PowerQuotient D q := by
  have hf : qPowers B q ≤ (qPowers D q).comap f := by
    intro b hb
    change f b ∈ qPowers D q
    change ∃ a : B, a ^ q = b at hb
    obtain ⟨a, rfl⟩ := hb
    exact ⟨f a, by rw [map_pow]⟩
  let g : B ⧸ qPowers B q →* D ⧸ qPowers D q :=
    QuotientGroup.map (qPowers B q) (qPowers D q) f hf
  let ga : Additive (B ⧸ qPowers B q) →+ Additive (D ⧸ qPowers D q) :=
    { toFun := fun x => Additive.ofMul (g (Additive.toMul x))
      map_zero' := by
        change g 1 = 1
        exact g.map_one
      map_add' := by
        intro x y
        change g ((Additive.toMul x) * (Additive.toMul y)) =
          g (Additive.toMul x) * g (Additive.toMul y)
        exact g.map_mul _ _ }
  exact ga.toZModLinearMap q

lemma powerMap_apply {B D : Type*} [CommGroup B] [CommGroup D]
    (q : ℕ) (f : B →* D) (b : B) :
    powerMap q f (powerClass q b) = powerClass q (f b) := by
  rfl

end Catalan.UnitQuotient
end
end


-- Catalan.Cyclotomic.Basic
section
open scoped BigOperators nonZeroDivisors Pointwise
open NumberField

noncomputable section
namespace Catalan

abbrev G (p : ℕ) (K : Type*) [Field K] [NumberField K] := K ≃ₐ[ℚ] K

abbrev R (p : ℕ) (K : Type*) [Field K] [NumberField K] := MonoidAlgebra ℤ (G p K)

section CyclotomicPrelude
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K]
  [hcycl : IsCyclotomicExtension {p} ℚ K]

noncomputable def ζ : K := IsCyclotomicExtension.zeta p ℚ K

lemma ζ_spec : IsPrimitiveRoot (ζ p K) p :=
  IsCyclotomicExtension.zeta_spec p ℚ K

noncomputable def σ (a : (ZMod p)ˣ) : G p K := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  exact (IsCyclotomicExtension.Rat.galEquivZMod p K).symm a

lemma σ_apply_ζ (a : (ZMod p)ˣ) :
    σ p K a (ζ p K) = ζ p K ^ (a : ZMod p).val := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  simpa only [σ, MulEquiv.apply_symm_apply] using
    IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p K
      ((IsCyclotomicExtension.Rat.galEquivZMod p K).symm a) (ζ_spec p K).pow_eq_one

lemma σ_mul (a b : (ZMod p)ˣ) : σ p K (a * b) = σ p K a * σ p K b := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  exact (IsCyclotomicExtension.Rat.galEquivZMod p K).symm.map_mul a b

lemma σ_bijective : Function.Bijective (σ p K) := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  exact (IsCyclotomicExtension.Rat.galEquivZMod p K).symm.bijective

noncomputable def ι : G p K := σ p K (-1)

noncomputable def ΘS (k : ℕ) : R p K :=
  ∑ a : (ZMod p)ˣ, MonoidAlgebra.single (σ p K a)⁻¹
    ((((a : ZMod p).val * k : ℕ) / p : ℕ) : ℤ)

noncomputable def pθ : R p K :=
  ∑ a : (ZMod p)ˣ, MonoidAlgebra.single (σ p K a)⁻¹
    (((a : ZMod p).val : ℕ) : ℤ)

def stickSpan : Submodule ℤ (R p K) :=
  Submodule.span ℤ (Set.range (ΘS p K) ∪ {pθ p K})
end CyclotomicPrelude

end Catalan
end
end


-- Catalan.Cyclotomic.GroupRing
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
section Definitions
variable (p : ℕ) (K : Type*) [Field K] [NumberField K]

def weight (Θ : R p K) : ℤ := Θ.coeff.sum fun _ m => m

def size (Θ : R p K) : ℤ := Θ.coeff.sum fun _ m => |m|

def actUnit (τ : G p K) : Kˣ →* Kˣ :=
  Units.map τ.toRingEquiv.toRingHom.toMonoidHom

def upow (a : Kˣ) (Θ : R p K) : Kˣ :=
  Θ.coeff.prod fun τ m => (actUnit p K τ a) ^ m

end Definitions

section Algebra
variable (p : ℕ) (K : Type*) [Field K] [NumberField K]

local instance : Fintype (G p K) := Fintype.ofFinite _

lemma weight_eq_sum (Θ : R p K) :
    weight p K Θ = ∑ τ : G p K, Θ.coeff τ := by
  exact Finsupp.sum_fintype _ _ (fun _ => rfl)

lemma size_eq_sum (Θ : R p K) :
    size p K Θ = ∑ τ : G p K, |Θ.coeff τ| := by
  exact Finsupp.sum_fintype _ _ (fun _ => abs_zero)

lemma weight_zero : weight p K (0 : R p K) = 0 := by
  simp only [weight, MonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]

lemma size_zero : size p K (0 : R p K) = 0 := by
  simp only [size, MonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]

lemma weight_add (Θ Ψ : R p K) :
    weight p K (Θ + Ψ) = weight p K Θ + weight p K Ψ := by
  simp only [weight_eq_sum, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    Finset.sum_add_distrib]

lemma weight_neg (Θ : R p K) : weight p K (-Θ) = -weight p K Θ := by
  simp only [weight_eq_sum, MonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    Finset.sum_neg_distrib]

lemma weight_sub (Θ Ψ : R p K) :
    weight p K (Θ - Ψ) = weight p K Θ - weight p K Ψ := by
  rw [sub_eq_add_neg, weight_add, weight_neg, sub_eq_add_neg]

lemma size_nonneg (Θ : R p K) : 0 ≤ size p K Θ := by
  rw [size_eq_sum]
  exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma size_neg (Θ : R p K) : size p K (-Θ) = size p K Θ := by
  simp only [size_eq_sum, MonoidAlgebra.coeff_neg, Finsupp.neg_apply, abs_neg]

lemma size_add_le (Θ Ψ : R p K) :
    size p K (Θ + Ψ) ≤ size p K Θ + size p K Ψ := by
  simp only [size_eq_sum, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => abs_add_le _ _)

lemma size_sub_le (Θ Ψ : R p K) :
    size p K (Θ - Ψ) ≤ size p K Θ + size p K Ψ := by
  simpa only [sub_eq_add_neg, size_neg] using size_add_le p K Θ (-Ψ)

lemma abs_coeff_le_size (Θ : R p K) (τ : G p K) :
    |Θ.coeff τ| ≤ size p K Θ := by
  rw [size_eq_sum]
  exact Finset.single_le_sum (f := fun τ : G p K => |Θ.coeff τ|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ τ)

lemma size_eq_zero_iff (Θ : R p K) : size p K Θ = 0 ↔ Θ = 0 := by
  constructor
  · intro h
    apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro τ
    have ht := abs_coeff_le_size p K Θ τ
    rw [h] at ht
    have hz : |Θ.coeff τ| = 0 := le_antisymm ht (abs_nonneg _)
    simpa only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply] using abs_eq_zero.mp hz
  · rintro rfl
    exact size_zero p K

def posPart (Θ : R p K) : R p K :=
  MonoidAlgebra.ofCoeff (Θ.coeff.mapRange (fun m : ℤ => max m 0) (by norm_num))

def negPart (Θ : R p K) : R p K :=
  MonoidAlgebra.ofCoeff (Θ.coeff.mapRange (fun m : ℤ => max (-m) 0) (by norm_num))

lemma part_identities (Θ : R p K) :
    Θ = posPart p K Θ - negPart p K Θ ∧
    size p K Θ = size p K (posPart p K Θ) + size p K (negPart p K Θ) ∧
    weight p K Θ = size p K (posPart p K Θ) - size p K (negPart p K Θ) := by
  have hp (τ : G p K) : (posPart p K Θ).coeff τ = max (Θ.coeff τ) 0 := rfl
  have hn (τ : G p K) : (negPart p K Θ).coeff τ = max (-Θ.coeff τ) 0 := rfl
  have hpoint (τ : G p K) :
      |Θ.coeff τ| = |max (Θ.coeff τ) 0| + |max (-Θ.coeff τ) 0| ∧
      Θ.coeff τ = |max (Θ.coeff τ) 0| - |max (-Θ.coeff τ) 0| := by
    rw [abs_of_nonneg (le_max_right (Θ.coeff τ) 0),
      abs_of_nonneg (le_max_right (-Θ.coeff τ) 0)]
    rcases le_total 0 (Θ.coeff τ) with h | h
    · rw [abs_of_nonneg h]; constructor <;> omega
    · rw [abs_of_nonpos h]; constructor <;> omega
  refine ⟨?_, ?_, ?_⟩
  · apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro τ
    change Θ.coeff τ = max (Θ.coeff τ) 0 - max (-Θ.coeff τ) 0
    omega
  · rw [size_eq_sum, size_eq_sum, size_eq_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro τ _
    rw [hp, hn]
    exact (hpoint τ).1
  · rw [weight_eq_sum, size_eq_sum, size_eq_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro τ _
    rw [hp, hn]
    exact (hpoint τ).2

lemma max_part_size (Θ : R p K) :
    (max (size p K (posPart p K Θ)) (size p K (negPart p K Θ)) : ℝ) =
      ((size p K Θ : ℝ) + |(weight p K Θ : ℝ)|) / 2 := by
  obtain ⟨_, hs, hw⟩ := part_identities p K Θ
  have hs' : (size p K Θ : ℝ) =
      (size p K (posPart p K Θ) : ℝ) + (size p K (negPart p K Θ) : ℝ) := by
    exact_mod_cast hs
  have hw' : (weight p K Θ : ℝ) =
      (size p K (posPart p K Θ) : ℝ) - (size p K (negPart p K Θ) : ℝ) := by
    exact_mod_cast hw
  rcases le_total (size p K (posPart p K Θ)) (size p K (negPart p K Θ)) with h | h
  · rw [max_eq_right (show (size p K (posPart p K Θ) : ℝ) ≤ size p K (negPart p K Θ) by exact_mod_cast h)]
    have hn : (weight p K Θ : ℝ) ≤ 0 := by
      exact_mod_cast (show weight p K Θ ≤ 0 by omega)
    rw [abs_of_nonpos hn]
    linarith
  · rw [max_eq_left (show (size p K (negPart p K Θ) : ℝ) ≤ size p K (posPart p K Θ) by exact_mod_cast h)]
    have hn : (0 : ℝ) ≤ weight p K Θ := by
      exact_mod_cast (show 0 ≤ weight p K Θ by omega)
    rw [abs_of_nonneg hn]
    linarith

lemma aug_size_lt_two (Θ : R p K) (hw : weight p K Θ = 0)
    (hs : (size p K Θ : ℝ) < 2) : Θ = 0 := by
  rcases part_identities p K Θ with ⟨_, hspl, hwpl⟩
  have hp := size_nonneg p K (posPart p K Θ)
  have hn := size_nonneg p K (negPart p K Θ)
  have hs' : size p K Θ < 2 := by exact_mod_cast hs
  apply (size_eq_zero_iff p K Θ).mp
  omega

lemma finite_size_ball (r : ℝ) :
    Set.Finite {Θ : R p K | (size p K Θ : ℝ) ≤ r} := by
  classical
  let N : ℤ := ⌊r⌋
  let B := {m : ℤ // m ∈ Set.Icc (-N) N}
  let : Fintype B := (Set.finite_Icc (-N) N).fintype
  let S := {Θ : R p K | (size p K Θ : ℝ) ≤ r}
  have hb (Θ : S) (τ : G p K) : |Θ.val.coeff τ| ≤ N := by
    apply le_trans (abs_coeff_le_size p K Θ.val τ)
    exact Int.le_floor.mpr Θ.property
  let f : S → (G p K → B) := fun Θ τ =>
    ⟨Θ.val.coeff τ, (abs_le.mp (hb Θ τ))⟩
  have hf : Function.Injective f := by
    intro Θ Ψ h
    apply Subtype.ext
    apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro τ
    exact congrArg Subtype.val (congrFun h τ)
  let : Finite S := Finite.of_injective f hf
  exact Set.toFinite S

lemma upow_fintype (a : Kˣ) (Θ : R p K) :
    upow p K a Θ = ∏ τ : G p K, (actUnit p K τ a) ^ (Θ.coeff τ) := by
  exact Finsupp.prod_fintype _ _ (fun _ => zpow_zero _)

lemma upow_zero (a : Kˣ) : upow p K a (0 : R p K) = 1 := by
  simp only [upow, MonoidAlgebra.coeff_zero, Finsupp.prod_zero_index]

lemma upow_add (a : Kˣ) (Θ Ψ : R p K) :
    upow p K a (Θ + Ψ) = upow p K a Θ * upow p K a Ψ := by
  unfold upow
  rw [MonoidAlgebra.coeff_add]
  exact Finsupp.prod_add_index' (fun _ => zpow_zero _)
    (fun _ _ _ => zpow_add _ _ _)

def upowAddHom (a : Kˣ) : R p K →+ Additive Kˣ where
  toFun Θ := Additive.ofMul (upow p K a Θ)
  map_zero' := upow_zero p K a
  map_add' := upow_add p K a

lemma upow_neg (a : Kˣ) (Θ : R p K) :
    upow p K a (-Θ) = (upow p K a Θ)⁻¹ := by
  exact (upowAddHom p K a).map_neg Θ

lemma upow_single (a : Kˣ) (τ : G p K) (m : ℤ) :
    upow p K a (MonoidAlgebra.single τ m) = (actUnit p K τ a) ^ m := by
  exact Finsupp.prod_single_index (zpow_zero _)

lemma actUnit_mul (σ τ : G p K) (a : Kˣ) :
    actUnit p K (σ * τ) a = actUnit p K σ (actUnit p K τ a) := by
  apply Units.ext
  rfl

lemma upow_base_one (Θ : R p K) : upow p K (1 : Kˣ) Θ = 1 := by
  simp only [upow_fintype, map_one, one_zpow, Finset.prod_const_one]

lemma upow_base_mul (a b : Kˣ) (Θ : R p K) :
    upow p K (a * b) Θ = upow p K a Θ * upow p K b Θ := by
  simp only [upow_fintype, map_mul, mul_zpow, Finset.prod_mul_distrib]

lemma upow_pow (a : Kˣ) (Θ : R p K) (n : ℕ) :
    upow p K (a ^ n) Θ = upow p K a Θ ^ n := by
  induction n with
  | zero => simp only [pow_zero, upow_base_one]
  | succ n ih => rw [pow_succ, upow_base_mul, ih, pow_succ]

lemma upow_mul_single_int (a : Kˣ) (σ : G p K) (m : ℤ) (Θ : R p K) :
    upow p K a (MonoidAlgebra.single σ m * Θ) =
      (actUnit p K σ (upow p K a Θ)) ^ m := by
  refine MonoidAlgebra.induction_linear Θ ?_ ?_ ?_
  · simp only [mul_zero, upow_zero, map_one, one_zpow]
  · intro Θ Ψ hΘ hΨ
    rw [mul_add, upow_add, hΘ, hΨ, upow_add, map_mul, mul_zpow]
  · intro τ n
    rw [MonoidAlgebra.single_mul_single, upow_single, upow_single, map_zpow,
      ← actUnit_mul, mul_comm m n, zpow_mul]

lemma upow_mul_single (a : Kˣ) (τ : G p K) (Θ : R p K) :
    upow p K a (MonoidAlgebra.single τ 1 * Θ) =
      actUnit p K τ (upow p K a Θ) := by
  simpa only [zpow_one] using upow_mul_single_int p K a τ 1 Θ

lemma upow_mul (a : Kˣ) (A Θ : R p K) :
    upow p K a (A * Θ) = upow p K (upow p K a Θ) A := by
  refine MonoidAlgebra.induction_linear A ?_ ?_ ?_
  · simp only [zero_mul, upow_zero]
  · intro A B hA hB
    rw [add_mul, upow_add, hA, hB, upow_add]
  · intro τ m
    rw [upow_mul_single_int, upow_single]

end Algebra

end Catalan
end
end


-- Catalan.Cyclotomic.UnitPowers
section
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma qtorsion_trivial (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) (hq2 : q ≠ 2)
    (a : Kˣ) (ha : a ^ q = 1) : a = 1 := by
  have hq : q.Prime := Fact.out
  have hpow : (a : K) ^ q = 1 := by
    exact congrArg (fun u : Kˣ => (u : K)) ha
  have hdiv : orderOf (a : K) ∣ q := orderOf_dvd_of_pow_eq_one hpow
  rcases (Nat.dvd_prime hq).mp hdiv with horder | horder
  · apply Units.ext
    have h := pow_orderOf_eq_one (a : K)
    simpa only [horder, pow_one, Units.val_one] using h
  · have hroot : IsPrimitiveRoot (a : K) q := by
      rw [← horder]
      exact IsPrimitiveRoot.orderOf (a : K)
    have hd : q ∣ 2 * p := hroot.dvd_of_isCyclotomicExtension p hq.ne_zero
    exfalso
    rcases hq.dvd_mul.mp hd with htwo | hp
    · rcases (Nat.dvd_prime Nat.prime_two).mp htwo with h | h
      · exact hq.ne_one h
      · exact hq2 h
    · rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hp with h | h
      · exact hq.ne_one h
      · exact hpq h.symm

lemma unit_pow_injective (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) (hq2 : q ≠ 2) :
    Function.Injective (fun a : Kˣ => a ^ q) := by
  intro a b hab
  change a ^ q = b ^ q at hab
  have h : (a / b) ^ q = 1 := by rw [div_pow, hab, div_self']
  exact div_eq_one.mp (qtorsion_trivial p K q hpq hq2 (a / b) h)

local instance unitPowersFintypeG : Fintype (G p K) := Fintype.ofFinite _

omit [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K] in
lemma map_upow (φ : K →+* ℂ) (a : Kˣ) (Θ : R p K) :
    φ ((upow p K a Θ : Kˣ) : K) =
      ∏ τ : G p K, (φ (τ (a : K))) ^ (Θ.coeff τ) := by
  classical
  rw [upow_fintype]
  change φ ((Units.coeHom K) (∏ τ : G p K, actUnit p K τ a ^ Θ.coeff τ)) = _
  rw [map_prod]
  simp only [map_prod]
  apply Finset.prod_congr rfl
  intro τ _
  change φ ((actUnit p K τ a ^ Θ.coeff τ : Kˣ) : K) = _
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀]
  rfl

end Catalan
end
end


-- Catalan.CaseOne.TorsionReduction
section
open NumberField
noncomputable section
namespace Catalan.UnitQuotient

noncomputable def unitTorsionMap (K : Type*) [Field K] [NumberField K] (q : ℕ) :
    PowerQuotient (𝓞 K)ˣ q →ₗ[ZMod q]
      PowerQuotient ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K) q :=
  powerMap q (QuotientGroup.mk' (NumberField.Units.torsion K))

lemma torsion_le_qPowers
    (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) (hq2 : q ≠ 2) :
    NumberField.Units.torsion K ≤ qPowers (𝓞 K)ˣ q := by
  let e : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
  have he : Function.Injective e := Units.map_injective RingOfIntegers.coe_injective
  have hinj : Function.Injective (fun u : (𝓞 K)ˣ => u ^ q) := by
    intro a b hab
    apply he
    apply unit_pow_injective p K q hpq hq2
    simpa only [map_pow] using congrArg e hab
  have hinjT : Function.Injective (fun u : NumberField.Units.torsion K => u ^ q) := by
    intro a b hab
    apply Subtype.ext
    exact hinj (congrArg Subtype.val hab)
  have hsurj := Finite.surjective_of_injective hinjT
  intro u hu
  obtain ⟨v, hv⟩ := hsurj ⟨u, hu⟩
  exact ⟨(v : (𝓞 K)ˣ), congrArg Subtype.val hv⟩

lemma unitTorsionMap_bijective_of_torsion_le
    (K : Type*) [Field K] [NumberField K] (q : ℕ)
    (hT : NumberField.Units.torsion K ≤ qPowers (𝓞 K)ˣ q) :
    Function.Bijective (unitTorsionMap K q) := by
  let instTorsionQuotComm : IsMulCommutative ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K) :=
    ⟨⟨fun a b => Quotient.inductionOn₂' a b fun a b =>
      congrArg (QuotientGroup.mk' (NumberField.Units.torsion K)) (mul_comm a b)⟩⟩
  constructor
  · apply (injective_iff_map_eq_zero (unitTorsionMap K q)).mpr
    intro v hv
    induction v using QuotientGroup.induction_on with
    | _ b =>
      change (QuotientGroup.mk (QuotientGroup.mk b) :
        ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K) ⧸
          qPowers ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K) q) = 1 at hv
      obtain ⟨d, hd⟩ := (QuotientGroup.eq_one_iff
        (N := qPowers ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K) q)
        (QuotientGroup.mk' (NumberField.Units.torsion K) b)).mp hv
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (NumberField.Units.torsion K) d
      have hmem : b / a ^ q ∈ NumberField.Units.torsion K := by
        apply (QuotientGroup.eq_one_iff (b / a ^ q)).mp
        change (QuotientGroup.mk' (NumberField.Units.torsion K)) (b / a ^ q) = 1
        rw [map_div, map_pow, hd]
        exact div_self' _
      obtain ⟨c, hc⟩ := hT hmem
      change (QuotientGroup.mk b : (𝓞 K)ˣ ⧸ qPowers (𝓞 K)ˣ q) = 1
      apply (QuotientGroup.eq_one_iff b).mpr
      exact ⟨c * a, by rw [mul_pow, hc, div_mul_cancel]⟩
  · intro v
    induction v using QuotientGroup.induction_on with
    | _ d =>
      obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (NumberField.Units.torsion K) d
      exact ⟨powerClass q b, rfl⟩

lemma unitTorsionMap_bijective
    (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) (hq2 : q ≠ 2) :
    Function.Bijective (unitTorsionMap K q) := by
  exact unitTorsionMap_bijective_of_torsion_le K q (torsion_le_qPowers p K q hpq hq2)

end Catalan.UnitQuotient
end
end


-- Catalan.CaseOne.PowerBasisDivisibility
section
open scoped BigOperators
open Polynomial
noncomputable section
namespace Catalan.Primary

lemma powerBasis_dvd_aeval_coeff
    (A : Type*) [CommRing A] [Algebra ℤ A] (pb : PowerBasis ℤ A)
    (f : ℤ[X]) (hf : f.natDegree < pb.dim) (n : ℤ)
    (hdiv : (n : A) ∣ aeval pb.gen f) (i : Fin pb.dim) : n ∣ f.coeff i := by
  cases Subsingleton.elim ‹Algebra ℤ A› (Ring.toIntAlgebra A)
  classical
  obtain ⟨d, hd⟩ := hdiv
  rw [aeval_eq_sum_range' hf, Finset.sum_range] at hd
  have he : (∑ j : Fin pb.dim, f.coeff j • pb.basis j) = n • d := by
    simpa only [pb.basis_eq_pow, zsmul_eq_mul] using hd
  refine ⟨pb.basis.repr d i, ?_⟩
  have hcoord := congrArg (fun t : A => pb.basis.repr t i) he
  simpa only [pb.basis.repr_sum_self, map_smul, Finsupp.smul_apply, smul_eq_mul]
    using hcoord

end Catalan.Primary
end
end


-- Catalan.Wieferich.Core
section
open scoped BigOperators ComplexConjugate
open NumberField

namespace Catalan.A1e

lemma symmetry (p q : ℕ) (hp : Odd p) (hq : Odd q)
    (x y : ℤ) (h : x ^ p = y ^ q + 1) :
    (-y) ^ q = (-x) ^ p + 1 := by
  rw [hq.neg_pow, hp.neg_pow]
  linarith

lemma one_add_pow_remainder {A : Type*} [CommRing A] (a : A) (n : ℕ) :
    ∃ r : A, (1 + a) ^ n = 1 + (n : A) * a + a ^ 2 * r := by
  induction n with
  | zero =>
      refine ⟨0, ?_⟩
      simp only [pow_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  | succ n ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨(n : A) + r + a * r, ?_⟩
      rw [pow_succ, hr, Nat.cast_succ]
      ring

lemma one_add_mul_pow_dvd {A : Type*} [CommRing A] (q : ℕ) (t : A) :
    (q : A) ^ 2 ∣ (1 + (q : A) * t) ^ q - 1 := by
  obtain ⟨r, hr⟩ := one_add_pow_remainder ((q : A) * t) q
  refine ⟨t + t ^ 2 * r, ?_⟩
  rw [hr]
  ring

lemma one_sub_pow_remainder {A : Type*} [CommRing A]
    (t z : A) (n : ℕ) :
    ∃ r : A, (1 - t * z) ^ n = 1 - t * ((n : A) * z) + t ^ 2 * r := by
  obtain ⟨r, hr⟩ := one_add_pow_remainder (-t * z) n
  refine ⟨z ^ 2 * r, ?_⟩
  calc
    (1 - t * z) ^ n = (1 + (-t * z)) ^ n := by congr 1; ring
    _ = 1 + (n : A) * (-t * z) + (-t * z) ^ 2 * r := hr
    _ = 1 - t * ((n : A) * z) + t ^ 2 * (z ^ 2 * r) := by ring

lemma prod_one_sub_remainder {A I : Type*} [CommRing A]
    (s : Finset I) (t : A) (z : I → A) (m : I → ℕ) :
    ∃ r : A, (∏ i ∈ s, (1 - t * z i) ^ m i) =
      1 - t * (∑ i ∈ s, (m i : A) * z i) + t ^ 2 * r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨0, ?_⟩
      simp only [Finset.prod_empty, Finset.sum_empty, mul_zero, sub_zero, add_zero]
  | @insert i s hi ih =>
      obtain ⟨r, hr⟩ := one_sub_pow_remainder t (z i) (m i)
      obtain ⟨r', hr'⟩ := ih
      let c : A := (m i : A) * z i
      let L : A := ∑ j ∈ s, (m j : A) * z j
      refine ⟨c * L + r + r' - t * (c * r' + r * L) + t ^ 2 * r * r', ?_⟩
      rw [Finset.prod_insert hi, Finset.sum_insert hi, hr, hr']
      dsimp only [c, L]
      ring

lemma primary_of_frobenius_lift {A : Type*} [CommRing A]
    (q : ℕ) (F : A ≃+* A)
    (hF : ∀ a : A, (q : A) ∣ a ^ q - F a)
    (b : A) (hb : (q : A) ∣ b ^ q - 1) :
    (q : A) ^ 2 ∣ b ^ q - 1 := by
  have hd : (q : A) ∣ F b - 1 := by
    convert dvd_sub hb (hF b) using 1
    ring
  obtain ⟨c, hc⟩ := hd
  have he : b - 1 = (q : A) * F.symm c := by
    have hh := congrArg F.symm hc
    simpa only [map_sub, map_one, map_mul, map_natCast,
      RingEquiv.symm_apply_apply] using hh
  have he' : b = 1 + (q : A) * F.symm c := by
    linear_combination he
  rw [he']
  exact one_add_mul_pow_dvd q (F.symm c)

lemma integral_qth_root {K : Type*} [Field K] [NumberField K]
    (q : ℕ) (hq : 0 < q) (A : 𝓞 K) (b : K) (hb : b ^ q = (A : K)) :
    ∃ B : 𝓞 K, B ^ q = A := by
  have hi : IsIntegral ℤ b := IsIntegral.of_pow hq (by
    rw [hb]
    exact A.isIntegral_coe)
  let B : 𝓞 K := ⟨b, hi⟩
  refine ⟨B, ?_⟩
  apply RingOfIntegers.coe_injective
  rw [map_pow]
  exact hb

lemma kronecker_unit_pair {K : Type*} [Field K] [NumberField K]
    (u v : (𝓞 K)ˣ)
    (hconj : ∀ φ : K →+* ℂ, φ (v : K) = conj (φ (u : K))) :
    ∃ n : ℕ, 0 < n ∧ ((u : K) / (v : K)) ^ n = 1 := by
  let w : (𝓞 K)ˣ := u / v
  have hw : ((w : 𝓞 K) : K) = (u : K) / (v : K) := by
    change (w : K) = (u : K) / (v : K)
    dsimp only [w]
    calc
      ((u / v : (𝓞 K)ˣ) : K) = ((u * v ^ (-1 : ℤ) : (𝓞 K)ˣ) : K) := by
        simp only [zpow_neg_one, div_eq_mul_inv]
      _ = (u : K) * (v : K) ^ (-1 : ℤ) := by
        rw [NumberField.Units.coe_mul, NumberField.Units.coe_zpow]
      _ = (u : K) / (v : K) := by
        simp only [zpow_neg_one, div_eq_mul_inv]
  have hi : IsIntegral ℤ ((u : K) / (v : K)) :=
    hw ▸ (w : 𝓞 K).isIntegral_coe
  have hn : ∀ φ : K →+* ℂ, ‖φ ((u : K) / (v : K))‖ = 1 := by
    intro φ
    have hu : φ (u : K) ≠ 0 := by
      intro hzero
      apply NumberField.Units.coe_ne_zero u
      apply φ.injective
      simpa only [map_zero] using hzero
    rw [map_div₀, hconj φ, norm_div, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr hu)]
  obtain ⟨n, hn0, he⟩ :=
    NumberField.Embeddings.pow_eq_one_of_norm_eq_one K ℂ hi hn
  exact ⟨n, hn0, he⟩

lemma qth_root_of_bezout {M : Type*} [CommGroup M]
    (z : M) (N q : ℕ) (r s : ℤ)
    (hN : z ^ N = 1) (hbez : r * (q : ℤ) + s * (N : ℤ) = 1) :
    ∃ w : M, w ^ q = z := by
  have hNz : z ^ (N : ℤ) = 1 := by
    simpa only [zpow_natCast] using hN
  have hh : z ^ (r * (q : ℤ) + s * (N : ℤ)) = z := by
    rw [hbez, zpow_one]
  rw [zpow_add, mul_comm s (N : ℤ),
    zpow_mul z r (q : ℤ), zpow_mul z (N : ℤ) s,
    hNz, one_zpow, mul_one] at hh
  refine ⟨z ^ r, ?_⟩
  simpa only [zpow_natCast] using hh

lemma qth_root_of_coprime {M : Type*} [CommGroup M]
    (z : M) (N q : ℕ) (hN : z ^ N = 1) (hc : Nat.Coprime q N) :
    ∃ w : M, w ^ q = z := by
  apply qth_root_of_bezout z N q (Nat.gcdA q N) (Nat.gcdB q N) hN
  have hg := Nat.gcd_eq_gcd_ab q N
  rw [hc.gcd_eq_one] at hg
  norm_num only [Nat.cast_one] at hg
  nlinarith [hg]

end Catalan.A1e
end


-- Catalan.Cyclotomic.Elements
section
open scoped BigOperators nonZeroDivisors Pointwise
open NumberField

noncomputable section
namespace Catalan

section Cyclotomic
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma cyclotomic_degree : Module.finrank ℚ K = p - 1 := by
  rw [IsCyclotomicExtension.finrank (n := p) (K := ℚ) K
    (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos)]
  simpa only [pow_one, Nat.sub_self, pow_zero, one_mul] using
    (Nat.totient_prime_pow (Fact.out : p.Prime) (show 0 < (1 : ℕ) by decide))

lemma embedding_isComplex (hp2 : p ≠ 2) (φ : K →+* ℂ) :
    (InfinitePlace.mk φ).IsComplex := by
  have hprime : p.Prime := Fact.out
  have hpgt : 2 < p := by
    have hpge : 2 ≤ p := hprime.two_le
    omega
  letI : NumberField.IsTotallyComplex K :=
    IsCyclotomicExtension.Rat.isTotallyComplex K hpgt
  exact InfinitePlace.isComplex_mk_iff.mpr
    (NumberField.IsTotallyComplex.complexEmbedding_not_isReal φ)

lemma norm_conj_zeta (φ : K →+* ℂ) (τ : G p K) :
    ‖φ (τ (ζ p K))‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one
  · rw [← map_pow, ← map_pow, (ζ_spec p K).pow_eq_one, map_one, map_one]
  · exact (Fact.out : p.Prime).ne_zero

lemma x_sub_ζ_ne_zero (x : ℤ) (hp2 : p ≠ 2) :
    (x : K) - ζ p K ≠ 0 := by
  intro hzero
  have hxζ : (x : K) = ζ p K := sub_eq_zero.mp hzero
  have hxpK : (x : K) ^ p = (1 : K) := by
    rw [hxζ, (ζ_spec p K).pow_eq_one]
  have hxp : x ^ p = (1 : ℤ) := by
    exact_mod_cast hxpK
  have hprime : p.Prime := Fact.out
  have hpodd : Odd p := hprime.odd_of_ne_two hp2
  have hxone : x = 1 := hpodd.pow_injective (by simpa using hxp)
  have hζone : ζ p K = 1 := by
    rw [← hxζ]
    exact_mod_cast hxone
  exact (ζ_spec p K).ne_one hprime.one_lt hζone

lemma integral_conj_zeta (τ : G p K) : IsIntegral ℤ (τ (ζ p K)) := by
  have hprime : p.Prime := Fact.out
  apply IsIntegral.of_pow (R := ℤ) (n := p) hprime.pos
  have hpow : (τ (ζ p K)) ^ p = (1 : K) := by
    rw [← map_pow, (ζ_spec p K).pow_eq_one, map_one]
  simpa [hpow] using (isIntegral_one : IsIntegral ℤ (1 : K))

end Cyclotomic
end Catalan
end
end


-- Catalan.Mihailescu.Ideal
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
section BaseElement
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

def xmζ (x : ℤ) (hp2 : p ≠ 2) : Kˣ :=
  Units.mk0 _ (x_sub_ζ_ne_zero p K x hp2)
end BaseElement

section MihIdeal
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime] (x : ℤ)

def mihIdeal (hp2 : p ≠ 2) : Ideal (R p K) := by
  refine
    { carrier := {Θ | ∃ b : Kˣ, upow p K (xmζ p K x hp2) Θ = b ^ q}
      zero_mem' := ?zeroClosure, add_mem' := ?addClosure, smul_mem' := ?smulClosure }
  case zeroClosure =>
    refine ⟨1, ?_⟩
    rw [upow_zero, one_pow]
  case addClosure =>
    rintro Θ Ψ ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    rw [upow_add, ha, hb, mul_pow]
  case smulClosure =>
    rintro A Θ ⟨b, hb⟩
    change ∃ c : Kˣ, upow p K (xmζ p K x hp2) (A * Θ) = c ^ q
    refine ⟨upow p K b A, ?_⟩
    rw [upow_mul, hb, upow_pow]

def mihAug (hp2 : p ≠ 2) : AddSubgroup (R p K) := by
  refine
    { carrier := {Θ | Θ ∈ mihIdeal p K q x hp2 ∧ weight p K Θ = 0}
      zero_mem' := ?zeroClosure, add_mem' := ?addClosure, neg_mem' := ?negClosure }
  case zeroClosure => exact ⟨(mihIdeal p K q x hp2).zero_mem, weight_zero p K⟩
  case addClosure =>
    rintro Θ Ψ ⟨hΘ, hwΘ⟩ ⟨hΨ, hwΨ⟩
    exact ⟨(mihIdeal p K q x hp2).add_mem hΘ hΨ,
      by rw [weight_add, hwΘ, hwΨ, add_zero]⟩
  case negClosure =>
    rintro Θ ⟨hΘ, hwΘ⟩
    exact ⟨(mihIdeal p K q x hp2).neg_mem hΘ,
      by rw [weight_neg, hwΘ, neg_zero]⟩

def augBall (hp2 : p ≠ 2) (r : ℝ) : Set (R p K) :=
  {Θ ∈ mihIdeal p K q x hp2 | weight p K Θ = 0 ∧ (size p K Θ : ℝ) ≤ r}

lemma finite_aug_ball (hp2 : p ≠ 2) (r : ℝ) :
    (augBall p K q x hp2 r).Finite := by
  exact (finite_size_ball p K r).subset (fun _ h => h.2.2)

def alpha (hp2 : p ≠ 2) (Θ : mihIdeal p K q x hp2) : Kˣ :=
  Classical.choose Θ.property

lemma alpha_pow (hp2 : p ≠ 2) (Θ : mihIdeal p K q x hp2) :
    alpha p K q x hp2 Θ ^ q = upow p K (xmζ p K x hp2) Θ.val := by
  exact (Classical.choose_spec Θ.property).symm

lemma alpha_zero (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2) :
    alpha p K q x hp2 0 = 1 := by
  apply unit_pow_injective p K q hpq hq2
  dsimp only
  rw [alpha_pow, one_pow]
  exact upow_zero p K _

lemma alpha_add (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (Θ Ψ : mihIdeal p K q x hp2) :
    alpha p K q x hp2 (Θ + Ψ) = alpha p K q x hp2 Θ * alpha p K q x hp2 Ψ := by
  apply unit_pow_injective p K q hpq hq2
  dsimp only
  rw [alpha_pow, mul_pow, alpha_pow, alpha_pow]
  exact upow_add p K _ Θ.val Ψ.val

def alphaHom (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2) :
    (mihIdeal p K q x hp2) →+ Additive Kˣ where
  toFun Θ := Additive.ofMul (alpha p K q x hp2 Θ)
  map_zero' := alpha_zero p K q x hp2 hpq hq2
  map_add' := alpha_add p K q x hp2 hpq hq2

lemma alpha_neg (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (Θ : mihIdeal p K q x hp2) :
    alpha p K q x hp2 (-Θ) = (alpha p K q x hp2 Θ)⁻¹ := by
  exact (alphaHom p K q x hp2 hpq hq2).map_neg Θ

end MihIdeal

section Embedding
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
local instance mihIdealFintypeG : Fintype (G p K) := Fintype.ofFinite _

lemma map_upow_xmζ (φ : K →+* ℂ) (x : ℤ) (hp2 : p ≠ 2) (Θ : R p K) :
    φ ((upow p K (xmζ p K x hp2) Θ : Kˣ) : K) =
      ∏ τ : G p K, ((x : ℂ) - φ (τ (ζ p K))) ^ (Θ.coeff τ) := by
  rw [map_upow]
  apply Finset.prod_congr rfl
  intro τ _
  congr 1
  change φ (τ ((x : K) - ζ p K)) = (x : ℂ) - φ (τ (ζ p K))
  simp only [map_sub, map_intCast]

end Embedding
end Catalan
end
end


-- Catalan.Wieferich.Defs
section
open scoped BigOperators ComplexConjugate
open NumberField
noncomputable section
namespace Catalan.A1e

section Cyclotomic
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K]

def minusPart (T : R p K) : R p K :=
  (MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1) * T

noncomputable def testTheta : R p K := minusPart p K (ΘS p K 2)

noncomputable def lambdaUnit (x : ℤ) (hp2 : p ≠ 2) : Kˣ :=
  xmζ p K x hp2 /
    Units.mk0 (1 - ζ p K) (by
      simpa only [Int.cast_one] using
        (x_sub_ζ_ne_zero p K (1 : ℤ) hp2))

noncomputable def zetaInteger : 𝓞 K := (ζ_spec p K).toInteger

noncomputable def inverseConjugate (a : (ZMod p)ˣ) : 𝓞 K :=
  RingOfIntegers.mapRingHom
    ((σ p K a)⁻¹).toRingEquiv.toRingHom
    ((zetaInteger p K) ^ (p - 1))

def liftCoefficient (q : ℕ) (a : (ZMod p)ˣ) : ℕ :=
  if 2 * (a : ZMod p).val < p then q ^ 2 - 1 else 1

noncomputable def liftProduct (q : ℕ) (x : ℤ) : 𝓞 K :=
  ∏ a : (ZMod p)ˣ,
    (1 - (x : 𝓞 K) * inverseConjugate p K a) ^ liftCoefficient p q a

noncomputable def liftLinear (q : ℕ) : 𝓞 K :=
  ∑ a : (ZMod p)ˣ,
    (liftCoefficient p q a : 𝓞 K) * inverseConjugate p K a

lemma theta_two_mem : ΘS p K 2 ∈ stickSpan p K := by
  exact Submodule.subset_span (Or.inl ⟨2, rfl⟩)

end Cyclotomic
end Catalan.A1e
end
end


-- Catalan.Wieferich.Frobenius
section
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField
namespace Catalan.A1e
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma cyclotomic_frobenius_lift
    (q : ℕ) (hq : q.Prime) (hpq : p ≠ q) :
    ∃ F : (𝓞 K) ≃+* (𝓞 K),
      ∀ a : 𝓞 K, (q : 𝓞 K) ∣ a ^ q - F a := by
  let pNeZero : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let qPrime : Fact q.Prime := ⟨hq⟩
  have hqp : q.Coprime p := ((Nat.coprime_primes (Fact.out : p.Prime) hq).mpr hpq).symm
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime q hqp
  let F : (𝓞 K) ≃+* (𝓞 K) := RingOfIntegers.mapRingEquiv (σ p K u).toRingEquiv
  have hFroot : F (ζ_spec p K).toInteger = (ζ_spec p K).toInteger ^ q := by
    apply RingOfIntegers.coe_injective
    change σ p K u (ζ p K) = ζ p K ^ q
    rw [σ_apply_ζ]
    simp only [u, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    exact (pow_eq_pow_mod q (ζ_spec p K).pow_eq_one).symm
  let I : Ideal (𝓞 K) := Ideal.span {(q : 𝓞 K)}
  let Q := (𝓞 K) ⧸ I
  let π : (𝓞 K) →+* Q := Ideal.Quotient.mk I
  have hmap : ∀ a : 𝓞 K, π (a ^ q) = π (F a) := by
    rcases subsingleton_or_nontrivial Q with hQ | hQ
    · intro a
      exact hQ.elim _ _
    · let quotientNontrivial : Nontrivial Q := hQ
      have hqzero : (q : Q) = 0 := by
        change π (q : 𝓞 K) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      let quotientChar : CharP Q q := (CharP.charP_iff_prime_eq_zero hq).mpr hqzero
      have heq : ((frobenius Q q).comp π).toIntAlgHom =
          (π.comp F.toRingHom).toIntAlgHom := by
        apply (ζ_spec p K).integralPowerBasis.algHom_ext
        change π ((ζ_spec p K).integralPowerBasis.gen) ^ q =
          π (F ((ζ_spec p K).integralPowerBasis.gen))
        rw [IsPrimitiveRoot.integralPowerBasis_gen, hFroot, map_pow]
      intro a
      have h := DFunLike.congr_fun heq a
      simpa only [RingHom.toIntAlgHom_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        frobenius_def, map_pow] using h
  refine ⟨F, fun a => ?_⟩
  apply Ideal.mem_span_singleton.mp
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (hmap a)

end Catalan.A1e
end
end


-- Catalan.CaseOne.PrimaryCongruence
section
open NumberField
noncomputable section
namespace Catalan.Primary

lemma square_dvd_pow_sub_pow (A : Type*) [CommRing A] (q : ℕ) (hq : q.Prime)
    (a b : A) (hab : (q : A) ∣ a - b) :
    (q : A) ^ 2 ∣ a ^ q - b ^ q := by
  obtain ⟨t, ht⟩ := hab
  have ha : a = (q : A) * t + b := by
    calc
      a = (a - b) + b := by ring
      _ = (q : A) * t + b := by rw [ht]
  have hpow : (q : A) ^ 2 ∣ ((q : A) * t) ^ q := by
    rw [mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (q : A) hq.two_le) _
  have hlin : (q : A) ^ 2 ∣ (q : A) * ((q : A) * t) := by
    exact ⟨t, by ring⟩
  have hmain := Nat.Prime.dvd_add_pow_sub_pow_of_dvd
    ((q : A) * t) b hq hpow hlin
  simpa [ha] using hmain

lemma prime_dvd_of_dvd_pow
    (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (q : ℕ) (hq : q.Prime) (hpq : p ≠ q) (a : 𝓞 K)
    (ha : (q : 𝓞 K) ∣ a ^ q) : (q : 𝓞 K) ∣ a := by
  obtain ⟨F, hF⟩ := A1e.cyclotomic_frobenius_lift p K q hq hpq
  have hFa : (q : 𝓞 K) ∣ F a := by
    have hsub := dvd_sub ha (hF a)
    simpa only [sub_sub_cancel] using hsub
  obtain ⟨c, hc⟩ := hFa
  refine ⟨F.symm c, ?_⟩
  have hmap := congrArg F.symm hc
  simpa only [map_mul, map_natCast, RingEquiv.symm_apply_apply] using hmap

end Catalan.Primary
end
end


-- Catalan.CaseOne.PrimaryPolynomial
section
open scoped BigOperators
open Polynomial
noncomputable section
namespace Catalan.Primary

def primaryPolynomial (q : ℕ) : ℤ[X] :=
  Polynomial.ofFn q (fun i => if i.val = 0 then 0 else (q.choose i.val / q : ℕ))

lemma primaryPolynomial_natDegree_lt (q : ℕ) (hq : 0 < q) :
    (primaryPolynomial q).natDegree < q := by
  exact Polynomial.ofFn_natDegree_lt hq _

lemma primaryPolynomial_coeff_pred (q : ℕ) (hq : q.Prime) :
    (primaryPolynomial q).coeff (q - 1) = 1 := by
  unfold primaryPolynomial
  rw [Polynomial.ofFn_coeff_eq_val_of_lt _ (by have := hq.two_le; omega)]
  simp only [show q - 1 ≠ 0 by have := hq.two_le; omega, if_false]
  have hc : q.choose (q - 1) = q := by
    rw [Nat.choose_symm hq.one_le, Nat.choose_one_right]
  rw [hc, Nat.div_self hq.pos]
  norm_num

lemma primaryPolynomial_identity (q : ℕ) (hq : q.Prime) :
    C (q : ℤ) * primaryPolynomial q = (1 + X) ^ q - 1 - X ^ q := by
  ext n
  rw [coeff_C_mul, coeff_sub, coeff_sub, coeff_one_add_X_pow, coeff_one, coeff_X_pow]
  by_cases hn0 : n = 0
  · subst n
    simp [primaryPolynomial, Polynomial.ofFn_coeff_eq_val_of_lt _ hq.pos, Ne.symm hq.ne_zero]
  by_cases hnq : n = q
  · subst n
    simp [primaryPolynomial, Polynomial.ofFn_coeff_eq_zero_of_ge _ le_rfl, hq.ne_zero]
  by_cases hn : n < q
  · rw [primaryPolynomial, Polynomial.ofFn_coeff_eq_val_of_lt _ hn]
    simp only [hn0, if_false, hnq, sub_zero]
    exact_mod_cast (Nat.mul_div_cancel' (hq.dvd_choose_self hn0 hn))
  · have hqn : q < n := by omega
    simp [primaryPolynomial, Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hn),
      Nat.choose_eq_zero_of_lt hqn, hn0, hnq]

lemma primaryPolynomial_natDegree (q : ℕ) (hq : q.Prime) :
    (primaryPolynomial q).natDegree = q - 1 := by
  have hl := primaryPolynomial_natDegree_lt q hq.pos
  have hh : q - 1 ≤ (primaryPolynomial q).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [primaryPolynomial_coeff_pred q hq]; norm_num)
  omega

lemma primaryPolynomial_monic (q : ℕ) (hq : q.Prime) :
    (primaryPolynomial q).Monic := by
  change (primaryPolynomial q).coeff (primaryPolynomial q).natDegree = 1
  rw [primaryPolynomial_natDegree q hq, primaryPolynomial_coeff_pred q hq]

end Catalan.Primary
end
end


-- Catalan.CaseOne.PrimaryObstruction
section
open Polynomial NumberField
noncomputable section
namespace Catalan.Primary
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma not_dvd_primaryPolynomial_eval (q : ℕ) (hq : q.Prime) (hqp : q < p) :
    ¬ (q : 𝓞 K) ∣ aeval (ζ_spec p K).toInteger (primaryPolynomial q) := by
  intro hd
  let pb := (ζ_spec p K).integralPowerBasis
  have hdim : pb.dim = p - 1 := by
    rw [IsPrimitiveRoot.integralPowerBasis_dim, Nat.totient_prime (Fact.out : p.Prime)]
  have hf : (primaryPolynomial q).natDegree < pb.dim := by
    rw [hdim]
    exact (primaryPolynomial_natDegree_lt q hq.pos).trans_le (by omega)
  have hi : q - 1 < pb.dim := by rw [hdim]; omega
  have hcoeff := powerBasis_dvd_aeval_coeff (𝓞 K) pb (primaryPolynomial q) hf
    (q : ℤ) (by
      simpa only [pb, IsPrimitiveRoot.integralPowerBasis_gen, Int.cast_natCast] using hd)
    ⟨q - 1, hi⟩
  change (q : ℤ) ∣ (primaryPolynomial q).coeff (q - 1) at hcoeff
  rw [primaryPolynomial_coeff_pred q hq] at hcoeff
  exact hq.not_dvd_one (by exact_mod_cast hcoeff)

lemma zeta_sum_not_qth_mod_square (q : ℕ) (hq : q.Prime) (hqp : q < p) :
    ¬ ∃ ν : 𝓞 K, (q : 𝓞 K) ^ 2 ∣ 1 + (ζ_spec p K).toInteger ^ q - ν ^ q := by
  rintro ⟨ν, hν⟩
  let z : 𝓞 K := (ζ_spec p K).toInteger
  let b : 𝓞 K := 1 + z
  have hpoly : (q : 𝓞 K) * aeval z (primaryPolynomial q) = b ^ q - 1 - z ^ q := by
    have he := congrArg (aeval z) (primaryPolynomial_identity q hq)
    simpa only [map_mul, map_sub, map_pow, map_add, map_one, aeval_C, aeval_X,
      map_natCast, b] using he
  have hqP : (q : 𝓞 K) ∣ b ^ q - 1 - z ^ q := ⟨_, hpoly.symm⟩
  have hqA : (q : 𝓞 K) ∣ 1 + z ^ q - ν ^ q :=
    dvd_trans (show (q : 𝓞 K) ∣ (q : 𝓞 K) ^ 2 from ⟨q, by ring⟩) hν
  have hbq : (q : 𝓞 K) ∣ b ^ q - ν ^ q := by
    convert dvd_add hqP hqA using 1 <;> ring
  obtain ⟨F, hF⟩ := A1e.cyclotomic_frobenius_lift p K q hq (Ne.symm (Nat.ne_of_lt hqp))
  have hFdiff : (q : 𝓞 K) ∣ F b - F ν := by
    convert dvd_sub hbq (dvd_sub (hF b) (hF ν)) using 1 <;> ring
  have hroot : (q : 𝓞 K) ∣ b - ν := by
    obtain ⟨c, hc⟩ := hFdiff
    refine ⟨F.symm c, ?_⟩
    simpa only [map_sub, map_mul, map_natCast, RingEquiv.symm_apply_apply] using
      congrArg F.symm hc
  have hpow2 := square_dvd_pow_sub_pow (𝓞 K) q hq b ν hroot
  have hprod : (q : 𝓞 K) ^ 2 ∣ (q : 𝓞 K) * aeval z (primaryPolynomial q) := by
    rw [hpoly]
    convert dvd_sub hpow2 hν using 1 <;> ring
  have hq0 : (q : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hred : (q : 𝓞 K) ∣ aeval z (primaryPolynomial q) := by
    rw [pow_two] at hprod
    exact (mul_dvd_mul_iff_left hq0).mp hprod
  exact not_dvd_primaryPolynomial_eval p K q hq hqp hred

end Catalan.Primary
end
end


-- Catalan.CaseOne.RatioUnits
section
open NumberField
noncomputable section
namespace Catalan.Circular
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma exists_ratio_unit (a b : (ZMod p)ˣ) :
    ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) =
      (1 - ζ p K ^ (a : ZMod p).val) / (1 - ζ p K ^ (b : ZMod p).val) := by
  let instRatioNeZeroP : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have ha : IsPrimitiveRoot (σ p K a (ζ p K)) p :=
    (ζ_spec p K).map_of_injective (σ p K a).injective
  have hb : IsPrimitiveRoot (σ p K b (ζ p K)) p :=
    (ζ_spec p K).map_of_injective (σ p K b).injective
  obtain ⟨u, hu⟩ :=
    IsCyclotomicExtension.Rat.associated_sub_one_of_isPrimitiveRoot p hb ha
  have hmul := congrArg (fun z : 𝓞 K => (z : K)) hu
  change (σ p K b (ζ p K) - 1) * ((u : 𝓞 K) : K) = σ p K a (ζ p K) - 1 at hmul
  rw [σ_apply_ζ, σ_apply_ζ] at hmul
  have hbne : ζ p K ^ (b : ZMod p).val ≠ 1 := by
    rw [← σ_apply_ζ]
    exact hb.ne_one (Fact.out : p.Prime).one_lt
  refine ⟨u, (eq_div_iff (sub_ne_zero.mpr hbne.symm)).mpr ?_⟩
  linear_combination -hmul

end Catalan.Circular
end
end


-- Catalan.CaseOne.CircularUnits
section
open NumberField
noncomputable section
namespace Catalan.Circular
section Action
variable (p : ℕ) (K : Type*) [Field K] [NumberField K]

def unitAction (τ : G p K) : (𝓞 K)ˣ →* (𝓞 K)ˣ :=
  Units.map (RingOfIntegers.mapRingHom τ.toRingEquiv.toRingHom).toMonoidHom

lemma unitAction_coe (τ : G p K) (u : (𝓞 K)ˣ) :
    ((unitAction p K τ u : 𝓞 K) : K) = τ ((u : 𝓞 K) : K) := rfl

end Action
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

def circularUnits : Subgroup (𝓞 K)ˣ :=
  Subgroup.closure {u | u ∈ NumberField.Units.torsion K ∨
    ∃ a b : (ZMod p)ˣ, ((u : 𝓞 K) : K) =
      (1 - ζ p K ^ (a : ZMod p).val) / (1 - ζ p K ^ (b : ZMod p).val)}

def primaryCircularUnits (q : ℕ) : Subgroup (𝓞 K)ˣ :=
  circularUnits p K ⊓ UnitQuotient.primaryUnits (𝓞 K) q

lemma exists_zeta_sum_circular (q : ℕ) (hq : q.Prime) (hqp : q < p) :
    ∃ u : (𝓞 K)ˣ, u ∈ circularUnits p K ∧
      (u : 𝓞 K) = 1 + (ζ_spec p K).toInteger ^ q := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hq.two_le; omega
  have hqcp : q.Coprime p := (Nat.coprime_primes hq hp).mpr (Nat.ne_of_lt hqp)
  have h2cp : Nat.Coprime 2 p :=
    (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  let a : (ZMod p)ˣ := ZMod.unitOfCoprime (2 * q) (h2cp.mul_left hqcp)
  let b : (ZMod p)ˣ := ZMod.unitOfCoprime q hqcp
  have ha : ζ p K ^ (a : ZMod p).val = ζ p K ^ (2 * q) := by
    simp only [a, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    exact (pow_eq_pow_mod (2 * q) (ζ_spec p K).pow_eq_one).symm
  have hb : ζ p K ^ (b : ZMod p).val = ζ p K ^ q := by
    simp only [b, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    exact (pow_eq_pow_mod q (ζ_spec p K).pow_eq_one).symm
  obtain ⟨u, hu⟩ := exists_ratio_unit p K a b
  refine ⟨u, Subgroup.subset_closure (Or.inr ⟨a, b, hu⟩), ?_⟩
  have hroot : IsPrimitiveRoot (ζ p K ^ q) p := by
    simpa only [σ_apply_ζ, hb] using
      (ζ_spec p K).map_of_injective (σ p K b).injective
  have hden : 1 - ζ p K ^ q ≠ 0 := sub_ne_zero.mpr (hroot.ne_one hp.one_lt).symm
  have hvalue : ((u : 𝓞 K) : K) = 1 + ζ p K ^ q := by
    rw [hu, ha, hb, mul_comm 2 q, pow_mul]
    field_simp [hden]
    ring
  apply RingOfIntegers.ext
  change ((u : 𝓞 K) : K) = 1 + ζ p K ^ q
  exact hvalue

lemma primaryCircularUnits_ne (q : ℕ) (hq : q.Prime) (hqp : q < p) :
    primaryCircularUnits p K q ≠ circularUnits p K := by
  intro heq
  obtain ⟨u, huC, hu⟩ := exists_zeta_sum_circular p K q hq hqp
  have hprim : u ∈ UnitQuotient.primaryUnits (𝓞 K) q := by
    have hh : u ∈ primaryCircularUnits p K q := heq.symm ▸ huC
    exact hh.2
  obtain ⟨ν, hν⟩ := (UnitQuotient.mem_primaryUnits_iff (𝓞 K) q hq.pos u).mp hprim
  rw [hu] at hν
  exact Primary.zeta_sum_not_qth_mod_square p K q hq hqp ⟨ν, hν⟩

end Catalan.Circular
end
end


-- Catalan.CaseOne.UnitRepresentation
section
open NumberField
noncomputable section
namespace Catalan.UnitModule
open UnitQuotient
variable (p : ℕ) (K : Type*) [Field K] [NumberField K] (q : ℕ)

noncomputable def unitRepresentation :
    Representation (ZMod q) (G p K) (PowerQuotient (𝓞 K)ˣ q) where
  toFun τ := powerMap q (Circular.unitAction p K τ)
  map_one' := by
    apply LinearMap.ext
    intro v
    induction v using QuotientGroup.induction_on with
    | _ u =>
      change powerMap q (Circular.unitAction p K 1) (powerClass q u) = powerClass q u
      rw [powerMap_apply]
      congr 1

  map_mul' := by
    intro σ τ
    apply LinearMap.ext
    intro v
    induction v using QuotientGroup.induction_on with
    | _ u =>
      change powerMap q (Circular.unitAction p K (σ * τ)) (powerClass q u) =
        powerMap q (Circular.unitAction p K σ)
          (powerMap q (Circular.unitAction p K τ) (powerClass q u))
      rw [powerMap_apply, powerMap_apply, powerMap_apply]
      congr 1

abbrev UnitPowerModule := (unitRepresentation p K q).asModule

def unitClass (u : (𝓞 K)ˣ) : UnitPowerModule p K q :=
  (unitRepresentation p K q).asModuleEquiv.symm (powerClass q u)

lemma unitClass_surjective : Function.Surjective (unitClass p K q) := by
  intro v
  induction v using QuotientGroup.induction_on with
  | _ u => exact ⟨u, rfl⟩

lemma single_smul_unitClass (τ : G p K) (u : (𝓞 K)ˣ) :
    (MonoidAlgebra.single τ (1 : ZMod q)) • unitClass p K q u =
      unitClass p K q (Circular.unitAction p K τ u) := by
  apply (unitRepresentation p K q).asModuleEquiv.injective
  rw [Representation.asModuleEquiv_map_smul]
  simp only [unitClass, LinearEquiv.apply_symm_apply, Representation.asAlgebraHom_single_one]
  exact powerMap_apply q (Circular.unitAction p K τ) u

end Catalan.UnitModule
end
end


-- Catalan.CaseOne.IntegralRepresentation
section
open NumberField
noncomputable section
namespace Catalan.UnitModule

abbrev UnitLattice (K : Type*) [Field K] [NumberField K] :=
  Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)

variable (p : ℕ) (K : Type*) [Field K] [NumberField K]

noncomputable instance unitLatticeIntModule : Module ℤ (UnitLattice K) :=
  @AddCommGroup.toIntModule (UnitLattice K) Additive.addCommGroup

def integralUnitClass (u : (𝓞 K)ˣ) : UnitLattice K :=
  Additive.ofMul (QuotientGroup.mk u)

noncomputable def torsionAction (τ : G p K) :
    ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K) →*
      ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K) :=
  QuotientGroup.map (NumberField.Units.torsion K) (NumberField.Units.torsion K)
    (Circular.unitAction p K τ) (CommGroup.le_comap_torsion _)

lemma torsionAction_apply (τ : G p K) (u : (𝓞 K)ˣ) :
    torsionAction p K τ (QuotientGroup.mk u) =
      QuotientGroup.mk (Circular.unitAction p K τ u) := by
  exact QuotientGroup.map_mk _ _ _ _ _

noncomputable def integralUnitRepresentation : Representation ℤ (G p K) (UnitLattice K) where
  toFun τ := by
    let g := torsionAction p K τ
    let ga : @AddMonoidHom (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K))
        (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K))
        AddCommGroup.toAddGroup.toAddZeroClass.toAddZero
        AddCommGroup.toAddGroup.toAddZeroClass.toAddZero :=
      { toFun := fun x => Additive.ofMul (g (Additive.toMul x))
        map_zero' := by
          change g 1 = 1
          exact g.map_one
        map_add' := by
          intro x y
          change g ((Additive.toMul x) * (Additive.toMul y)) =
            g (Additive.toMul x) * g (Additive.toMul y)
          exact g.map_mul _ _ }
    exact ga.toIntLinearMap
  map_one' := by
    apply LinearMap.ext
    intro v
    induction v using QuotientGroup.induction_on with
    | _ u =>
      dsimp
      change Additive.ofMul (torsionAction p K 1 (QuotientGroup.mk u)) =
        Additive.ofMul (QuotientGroup.mk u)
      rw [torsionAction_apply]
      congr 1
  map_mul' := by
    intro σ τ
    apply LinearMap.ext
    intro v
    induction v using QuotientGroup.induction_on with
    | _ u =>
      dsimp
      change Additive.ofMul (torsionAction p K (σ * τ) (QuotientGroup.mk u)) =
        Additive.ofMul (torsionAction p K σ
          (torsionAction p K τ (QuotientGroup.mk u)))
      rw [torsionAction_apply, torsionAction_apply, torsionAction_apply]
      congr 1

lemma integralUnitRepresentation_apply (τ : G p K) (u : (𝓞 K)ˣ) :
    integralUnitRepresentation p K τ (integralUnitClass K u) =
      integralUnitClass K (Circular.unitAction p K τ u) := by
  dsimp [integralUnitRepresentation, integralUnitClass]
  rw [torsionAction_apply]

lemma integralUnitClass_surjective : Function.Surjective (integralUnitClass K) := by
  intro v
  induction v using QuotientGroup.induction_on with
  | _ u => exact ⟨u, rfl⟩

lemma unitTorsionMap_equivariant (q : ℕ) (τ : G p K)
    (v : UnitQuotient.PowerQuotient (𝓞 K)ˣ q) :
    UnitQuotient.powerMap q (torsionAction p K τ) (UnitQuotient.unitTorsionMap K q v) =
      UnitQuotient.unitTorsionMap K q
        (UnitQuotient.powerMap q (Circular.unitAction p K τ) v) := by
  induction v using QuotientGroup.induction_on with
  | _ u =>
    change UnitQuotient.powerMap q (torsionAction p K τ)
        (UnitQuotient.powerClass q
          (QuotientGroup.mk' (NumberField.Units.torsion K) u)) =
      UnitQuotient.powerClass q
        (QuotientGroup.mk' (NumberField.Units.torsion K)
          (Circular.unitAction p K τ u))
    rw [UnitQuotient.powerMap_apply]
    have hact : torsionAction p K τ
        (QuotientGroup.mk' (NumberField.Units.torsion K) u) =
        QuotientGroup.mk' (NumberField.Units.torsion K)
          (Circular.unitAction p K τ u) := by
      change torsionAction p K τ (QuotientGroup.mk u) =
        QuotientGroup.mk (Circular.unitAction p K τ u)
      exact torsionAction_apply p K τ u
    rw [hact]

end Catalan.UnitModule
end
end


-- Catalan.CaseOne.LatticeCharpoly
section
noncomputable section
namespace Catalan.UnitLog

lemma charpoly_eq_map_of_lattice_intertwining
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    [Module.Free ℤ L] [Module.Finite ℤ L]
    (f : L →ₗ[ℤ] L) (g : E →ₗ[ℝ] E)
    (hfg : ∀ x : L, g (x : E) = (f x : E)) :
    g.charpoly = f.charpoly.map (Int.castRingHom ℝ) := by
  classical
  let b := Module.Free.chooseBasis ℤ L
  let bR := b.ofZLatticeBasis ℝ L
  have hmatrix : LinearMap.toMatrix bR bR g =
      (LinearMap.toMatrix b b f).map (Int.castRingHom ℝ) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.map_apply]
    change (b.ofZLatticeBasis ℝ L).repr (g ((b.ofZLatticeBasis ℝ L) j)) i =
      (b.repr (f (b j)) i : ℝ)
    rw [Module.Basis.ofZLatticeBasis_apply, hfg, Module.Basis.ofZLatticeBasis_repr_apply]
  rw [← LinearMap.charpoly_toMatrix g bR, hmatrix, Matrix.charpoly_map,
    LinearMap.charpoly_toMatrix f b]

end Catalan.UnitLog
end
end


-- Catalan.CaseOne.FullLog
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan.UnitLog
variable (K : Type*) [Field K] [NumberField K]

def fullLog (u : (𝓞 K)ˣ) : InfinitePlace K → ℝ :=
  fun w => (w.mult : ℝ) * Real.log (w ((u : 𝓞 K) : K))

def zeroSum : Submodule ℝ (InfinitePlace K → ℝ) := by
  refine
    { carrier := {f | ∑ w, f w = 0}
      zero_mem' := ?zeroClosure, add_mem' := ?addClosure, smul_mem' := ?smulClosure }
  case zeroClosure => simp
  case addClosure =>
    intro f g hf hg
    change (∑ w, (f w + g w)) = 0
    rw [Finset.sum_add_distrib, hf, hg, add_zero]
  case smulClosure =>
    intro c f hf
    change (∑ w, c * f w) = 0
    rw [← Finset.mul_sum, hf, mul_zero]

lemma fullLog_one : fullLog K 1 = 0 := by
  funext w
  simp [fullLog]

lemma fullLog_mul (u v : (𝓞 K)ˣ) : fullLog K (u * v) = fullLog K u + fullLog K v := by
  funext w
  simp only [fullLog, Pi.add_apply, Units.val_mul, map_mul]
  rw [Real.log_mul (Units.pos_at_place u w).ne' (Units.pos_at_place v w).ne']
  ring

lemma fullLog_sum (u : (𝓞 K)ˣ) : ∑ w, fullLog K u w = 0 :=
  Units.sum_mult_mul_log u

lemma fullLog_eq_zero_iff (u : (𝓞 K)ˣ) :
    fullLog K u = 0 ↔ u ∈ NumberField.Units.torsion K := by
  rw [Units.mem_torsion]
  constructor
  · intro hu w
    exact Units.dirichletUnitTheorem.mult_log_place_eq_zero.mp (congrFun hu w)
  · intro hu
    funext w
    simp only [fullLog, hu w, Real.log_one, mul_zero, Pi.zero_apply]

lemma fullLog_span : Submodule.span ℝ (Set.range (fullLog K)) = zeroSum K := by
  classical
  let w0 : InfinitePlace K := Units.dirichletUnitTheorem.w₀
  let lift : Units.dirichletUnitTheorem.logSpace K →ₗ[ℝ] (InfinitePlace K → ℝ) :=
    { toFun := fun f w => if hw : w = w0 then -∑ v, f v else f ⟨w, hw⟩
      map_add' := by
        intro f g
        funext w
        by_cases hw : w = w0
        · simp [hw, Finset.sum_add_distrib, add_comm]
        · simp [hw]
      map_smul' := by
        intro c f
        funext w
        by_cases hw : w = w0
        · simp [hw, smul_eq_mul, Finset.mul_sum]
        · simp [hw] }
  have hlift (u : (𝓞 K)ˣ) :
      lift (Units.logEmbedding K (Additive.ofMul u)) = fullLog K u := by
    funext w
    change (if hw : w = w0 then -∑ v, Units.logEmbedding K (Additive.ofMul u) v
      else Units.logEmbedding K (Additive.ofMul u) ⟨w, hw⟩) = fullLog K u w
    split_ifs with hw
    · subst w
      rw [Units.dirichletUnitTheorem.sum_logEmbedding_component]
      simp only [fullLog, neg_mul, neg_neg, w0]
    · rfl
  have hspan : ∀ f, lift f ∈ Submodule.span ℝ (Set.range (fullLog K)) := by
    have hle : Submodule.span ℝ (Units.unitLattice K : Set (Units.dirichletUnitTheorem.logSpace K)) ≤
        (Submodule.span ℝ (Set.range (fullLog K))).comap lift := by
      apply Submodule.span_le.mpr
      intro f hf
      obtain ⟨u, hu, rfl⟩ := hf
      change lift (Units.logEmbedding K u) ∈ Submodule.span ℝ (Set.range (fullLog K))
      rw [show u = Additive.ofMul u.toMul from rfl, hlift]
      exact Submodule.subset_span ⟨u.toMul, rfl⟩
    rw [Units.dirichletUnitTheorem.unitLattice_span_eq_top] at hle
    intro f
    exact hle (Submodule.mem_top : f ∈ (⊤ : Submodule ℝ _))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨u, rfl⟩
    exact fullLog_sum K u
  · intro f hf
    let g : Units.dirichletUnitTheorem.logSpace K := fun w => f w.val
    have hfg : lift g = f := by
      funext w
      change (if hw : w = w0 then -∑ v : {w : InfinitePlace K // w ≠ w0}, f v.val else f w) = f w
      split_ifs with hw
      · subst w
        have hsum : ∑ w, f w = 0 := hf
        rw [Fintype.sum_eq_add_sum_subtype_ne _ w0] at hsum
        linarith
      · rfl
    rw [← hfg]
    exact hspan g

lemma fullLog_unitAction (p : ℕ) (τ : G p K) (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    fullLog K (Circular.unitAction p K τ u) w =
      fullLog K u (w.comap τ.toRingEquiv.toRingHom) := by
  classical
  have hmult : (w.comap τ.toRingEquiv.toRingHom).mult = w.mult := by
    unfold InfinitePlace.mult
    exact if_congr (InfinitePlace.isReal_comap_iff τ.toRingEquiv) rfl rfl
  dsimp only [fullLog]
  rw [hmult]
  rfl

end Catalan.UnitLog
end
end


-- Catalan.CaseOne.LogSpaceEquiv
section
open NumberField
noncomputable section
namespace Catalan.UnitLog
variable (K : Type*) [Field K] [NumberField K]

local instance infinitePlaceDecidableEq : DecidableEq (InfinitePlace K) := Classical.decEq _

def logSpaceLift : Units.dirichletUnitTheorem.logSpace K →ₗ[ℝ] (InfinitePlace K → ℝ) where
  toFun f w := if hw : w = Units.dirichletUnitTheorem.w₀ then -∑ v, f v else f ⟨w, hw⟩
  map_add' := by
    intro f g
    funext w
    by_cases hw : w = Units.dirichletUnitTheorem.w₀
    · simp [hw, Finset.sum_add_distrib, add_comm]
    · simp [hw]
  map_smul' := by
    intro c f
    funext w
    by_cases hw : w = Units.dirichletUnitTheorem.w₀
    · simp [hw, smul_eq_mul, Finset.mul_sum]
    · simp [hw]

lemma logSpaceLift_mem (f : Units.dirichletUnitTheorem.logSpace K) :
    logSpaceLift K f ∈ zeroSum K := by
  classical
  change ∑ w, logSpaceLift K f w = 0
  rw [Fintype.sum_eq_add_sum_subtype_ne _ Units.dirichletUnitTheorem.w₀]
  have hrest : (∑ w : {w : InfinitePlace K // w ≠ Units.dirichletUnitTheorem.w₀},
      logSpaceLift K f w.val) = ∑ w, f w := by
    apply Finset.sum_congr rfl
    intro w _
    simp [logSpaceLift, w.property]
  rw [hrest]
  simp [logSpaceLift]

def logSpaceEquiv : Units.dirichletUnitTheorem.logSpace K ≃ₗ[ℝ] zeroSum K where
  toFun f := ⟨logSpaceLift K f, logSpaceLift_mem K f⟩
  invFun f w := f.val w.val
  left_inv f := by
    funext w
    simp [logSpaceLift, w.property]
  right_inv f := by
    apply Subtype.ext
    funext w
    change (if hw : w = Units.dirichletUnitTheorem.w₀ then
      -∑ v : {v : InfinitePlace K // v ≠ Units.dirichletUnitTheorem.w₀}, f.val v.val
      else f.val w) = f.val w
    split_ifs with hw
    · subst w
      have hf : ∑ v, f.val v = 0 := f.property
      rw [Fintype.sum_eq_add_sum_subtype_ne _ Units.dirichletUnitTheorem.w₀] at hf
      linarith
    · rfl
  map_add' f g := Subtype.ext ((logSpaceLift K).map_add f g)
  map_smul' c f := Subtype.ext ((logSpaceLift K).map_smul c f)

lemma logSpaceEquiv_logEmbedding (u : (𝓞 K)ˣ) :
    (logSpaceEquiv K (Units.logEmbedding K (Additive.ofMul u)) : InfinitePlace K → ℝ) =
      fullLog K u := by
  funext w
  change (if hw : w = Units.dirichletUnitTheorem.w₀ then
    -∑ v, Units.logEmbedding K (Additive.ofMul u) v else
      Units.logEmbedding K (Additive.ofMul u) ⟨w, hw⟩) = fullLog K u w
  split_ifs with hw
  · subst w
    rw [Units.dirichletUnitTheorem.sum_logEmbedding_component]
    simp only [fullLog, neg_mul, neg_neg]
  · rfl

def placeEquiv (p : ℕ) (τ : G p K) : InfinitePlace K ≃ InfinitePlace K where
  toFun w := w.comap τ.toRingEquiv.toRingHom
  invFun w := w.comap τ.symm.toRingEquiv.toRingHom
  left_inv w := by
    ext x
    change w (τ (τ.symm x)) = w x
    rw [τ.apply_symm_apply]
  right_inv w := by
    ext x
    change w (τ.symm (τ x)) = w x
    rw [τ.symm_apply_apply]

def zeroSumAction (p : ℕ) (τ : G p K) : zeroSum K →ₗ[ℝ] zeroSum K where
  toFun f := ⟨fun w => f.val (w.comap τ.toRingEquiv.toRingHom), by
    change ∑ w, f.val (placeEquiv K p τ w) = 0
    rw [Equiv.sum_comp]
    exact f.property⟩
  map_add' f g := rfl
  map_smul' c f := rfl

def logRealAction (p : ℕ) (τ : G p K) :
    Units.dirichletUnitTheorem.logSpace K →ₗ[ℝ] Units.dirichletUnitTheorem.logSpace K :=
  (logSpaceEquiv K).symm.toLinearMap.comp
    ((zeroSumAction K p τ).comp (logSpaceEquiv K).toLinearMap)

lemma logRealAction_logEmbedding (p : ℕ) (τ : G p K) (u : (𝓞 K)ˣ) :
    logRealAction K p τ (Units.logEmbedding K (Additive.ofMul u)) =
      Units.logEmbedding K (Additive.ofMul (Circular.unitAction p K τ u)) := by
  apply (logSpaceEquiv K).injective
  change logSpaceEquiv K ((logSpaceEquiv K).symm
    (zeroSumAction K p τ (logSpaceEquiv K (Units.logEmbedding K (Additive.ofMul u))))) = _
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  funext w
  change (logSpaceEquiv K (Units.logEmbedding K (Additive.ofMul u))).val
      (w.comap τ.toRingEquiv.toRingHom) =
    (logSpaceEquiv K (Units.logEmbedding K (Additive.ofMul (Circular.unitAction p K τ u)))).val w
  rw [logSpaceEquiv_logEmbedding, logSpaceEquiv_logEmbedding]
  exact (fullLog_unitAction K p τ u w).symm

end Catalan.UnitLog
end
end


-- Catalan.CaseOne.ModNAction
section
noncomputable section
namespace Catalan.UnitReduction
variable (M : Type*) [AddCommGroup M] (q : ℕ)

noncomputable def modNMap (f : M →ₗ[ℤ] M) : ModN M q →ₗ[ZMod q] ModN M q :=
  ModN.liftEquiv'.symm ⟨(ModN.mkQ q).comp f.toAddMonoidHom, fun x => by
    change q • ModN.mkQ q (f x) = 0
    rw [← map_nsmul]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨f x, by simp⟩⟩

lemma modNMap_apply (f : M →ₗ[ℤ] M) (x : M) :
    modNMap M q f (ModN.mkQ q x) = ModN.mkQ q (f x) := rfl

open scoped BigOperators in
private lemma modN_basis_repr_mkQ [NeZero q] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ M) (x : M) (i : ι) :
    (ModN.basis (n := q) b).repr (ModN.mkQ q x) i = (b.repr x i : ZMod q) := by
  have hx : ModN.mkQ q x =
      ∑ j, (b.repr x j : ZMod q) • (ModN.basis (n := q) b) j := by
    calc
      ModN.mkQ q x = ModN.mkQ q (∑ j, b.repr x j • b j) :=
        congrArg (ModN.mkQ q) (b.sum_repr x).symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [map_zsmul, ModN.basis_apply_eq_mkQ, Int.cast_smul_eq_zsmul]
  rw [hx]
  exact congrFun ((ModN.basis (n := q) b).repr_sum_self (fun j => (b.repr x j : ZMod q))) i

lemma modNMap_toMatrix [NeZero q] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ M) (f : M →ₗ[ℤ] M) :
    LinearMap.toMatrix (ModN.basis (n := q) b) (ModN.basis (n := q) b) (modNMap M q f) =
      (LinearMap.toMatrix b b f).map (Int.castRingHom (ZMod q)) := by
  ext i j
  rw [LinearMap.toMatrix_apply, ModN.basis_apply_eq_mkQ, modNMap_apply,
    modN_basis_repr_mkQ]
  rw [Matrix.map_apply, LinearMap.toMatrix_apply]
  rfl

noncomputable instance modNModuleFree [NeZero q] [Module.Free ℤ M] :
    Module.Free (ZMod q) (ModN M q) :=
  Module.Free.of_basis (ModN.basis (n := q) (Module.Free.chooseBasis ℤ M))

lemma modNMap_charpoly [NeZero q] [Module.Free ℤ M] [Module.Finite ℤ M]
    (f : M →ₗ[ℤ] M) :
    (modNMap M q f).charpoly = f.charpoly.map (Int.castRingHom (ZMod q)) := by
  classical
  let b := Module.Free.chooseBasis ℤ M
  rw [← LinearMap.charpoly_toMatrix (modNMap M q f) (ModN.basis (n := q) b),
    modNMap_toMatrix, Matrix.charpoly_map, LinearMap.charpoly_toMatrix]

end Catalan.UnitReduction
end
end


-- Catalan.CaseOne.PowerModN
section
noncomputable section
namespace Catalan.UnitQuotient
variable (B : Type*) [CommGroup B] (q : ℕ)

noncomputable def modNToPower :
    ModN (Additive B) q →ₗ[ZMod q] PowerQuotient B q :=
  ModN.liftEquiv'.symm
    ⟨(QuotientGroup.mk' (qPowers B q)).toAdditive,
      fun b => powerQuotient_exponent q (powerClass q (Additive.toMul b))⟩

private lemma modNToPower_apply (b : B) :
    modNToPower B q (ModN.mkQ q (Additive.ofMul b)) = powerClass q b := rfl

lemma modNToPower_bijective : Function.Bijective (modNToPower B q) := by
  constructor
  · apply (injective_iff_map_eq_zero (modNToPower B q)).mpr
    intro v hv
    induction v using QuotientAddGroup.induction_on with
    | _ b =>
      change (QuotientGroup.mk (Additive.toMul b) : B ⧸ qPowers B q) = 1 at hv
      obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff (Additive.toMul b)).mp hv
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨Additive.ofMul a, ?_⟩
      change (q : ℤ) • Additive.ofMul a = b
      rw [natCast_zsmul]
      exact congrArg Additive.ofMul ha
  · intro v
    induction v using QuotientGroup.induction_on with
    | _ b =>
      exact ⟨ModN.mkQ q (Additive.ofMul b), modNToPower_apply B q b⟩

noncomputable def powerQuotientModN :
    PowerQuotient B q ≃ₗ[ZMod q] ModN (Additive B) q :=
  (LinearEquiv.ofBijective (modNToPower B q) (modNToPower_bijective B q)).symm

lemma powerQuotientModN_apply (b : B) :
    powerQuotientModN B q (powerClass q b) = ModN.mkQ q (Additive.ofMul b) := by
  apply (LinearEquiv.ofBijective (modNToPower B q) (modNToPower_bijective B q)).injective
  change (LinearEquiv.ofBijective (modNToPower B q) (modNToPower_bijective B q))
    ((LinearEquiv.ofBijective (modNToPower B q) (modNToPower_bijective B q)).symm
      (powerClass q b)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (modNToPower_apply B q b).symm

end Catalan.UnitQuotient
end
end


-- Catalan.CaseOne.Places
section
open NumberField
noncomputable section
namespace Catalan.UnitLog
variable (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] [IsGalois ℚ K]

lemma gal_place_bijective (w : InfinitePlace K) :
    Function.Bijective (fun σ : K ≃ₐ[ℚ] K => w.comap σ.toRingEquiv.toRingHom) := by
  let instFreeInfinitePlaces : IsCancelSMul (K ≃ₐ[ℚ] K) (InfinitePlace K) :=
    isCancelSMul_iff_stabilizer_eq_bot.mpr fun v =>
      ((IsTotallyReal.isReal v).isUnramified ℚ).stabilizer_eq_bot
  constructor
  · intro σ τ h
    have haction : σ⁻¹ • w = τ⁻¹ • w := h
    exact inv_injective (IsCancelSMul.right_cancel σ⁻¹ τ⁻¹ w haction)
  · intro v
    have hbase : w.comap (algebraMap ℚ K) = v.comap (algebraMap ℚ K) :=
      Subsingleton.elim _ _
    obtain ⟨σ, hσ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq hbase
    exact ⟨σ⁻¹, hσ⟩

noncomputable def galPlaceEquiv (w : InfinitePlace K) : (K ≃ₐ[ℚ] K) ≃ InfinitePlace K :=
  Equiv.ofBijective (fun σ => w.comap σ.toRingEquiv.toRingHom) (gal_place_bijective K w)

lemma galPlaceEquiv_mul (w : InfinitePlace K) (σ τ : K ≃ₐ[ℚ] K) :
    galPlaceEquiv K w (σ * τ) =
      (galPlaceEquiv K w σ).comap τ.toRingEquiv.toRingHom := by
  rfl

end Catalan.UnitLog
end
end


-- Catalan.CaseOne.Regular
section
open NumberField
noncomputable section
namespace Catalan.UnitLog
variable (K : Type*) [Field K] [NumberField K]

def groupZeroSum : Submodule ℝ ((K ≃ₐ[ℚ] K) → ℝ) := by
  refine
    { carrier := {f | ∑ σ, f σ = 0}
      zero_mem' := ?zeroClosure, add_mem' := ?addClosure, smul_mem' := ?smulClosure }
  case zeroClosure => simp
  case addClosure =>
    intro f g hf hg
    change (∑ σ, (f σ + g σ)) = 0
    rw [Finset.sum_add_distrib, hf, hg, add_zero]
  case smulClosure =>
    intro c f hf
    change (∑ σ, c * f σ) = 0
    rw [← Finset.mul_sum, hf, mul_zero]

noncomputable def regularZeroSumAction (τ : K ≃ₐ[ℚ] K) : groupZeroSum K →ₗ[ℝ] groupZeroSum K where
  toFun f := ⟨fun σ => f.val (σ * τ), by
    change (∑ σ, f.val (Equiv.mulRight τ σ)) = 0
    rw [Equiv.sum_comp]
    exact f.property⟩
  map_add' f g := rfl
  map_smul' c f := rfl

lemma regularZeroSumAction_apply (τ : K ≃ₐ[ℚ] K) (f : groupZeroSum K) (σ : K ≃ₐ[ℚ] K) :
    (regularZeroSumAction K τ f).val σ = f.val (σ * τ) := rfl

variable [IsTotallyReal K] [IsGalois ℚ K]

noncomputable def zeroSumRegularEquiv (w : InfinitePlace K) : zeroSum K ≃ₗ[ℝ] groupZeroSum K where
  toFun f := ⟨fun σ => f.val (galPlaceEquiv K w σ), by
    change (∑ σ, f.val (galPlaceEquiv K w σ)) = 0
    rw [Equiv.sum_comp]
    exact f.property⟩
  invFun f := ⟨fun v => f.val ((galPlaceEquiv K w).symm v), by
    change (∑ v, f.val ((galPlaceEquiv K w).symm v)) = 0
    rw [Equiv.sum_comp]
    exact f.property⟩
  left_inv f := by
    apply Subtype.ext
    funext v
    exact congrArg f.val ((galPlaceEquiv K w).apply_symm_apply v)
  right_inv f := by
    apply Subtype.ext
    funext σ
    exact congrArg f.val ((galPlaceEquiv K w).symm_apply_apply σ)
  map_add' f g := rfl
  map_smul' c f := rfl

lemma zeroSumRegularEquiv_apply (w : InfinitePlace K) (f : zeroSum K) (σ : K ≃ₐ[ℚ] K) :
    (zeroSumRegularEquiv K w f).val σ = f.val (galPlaceEquiv K w σ) := rfl

lemma zeroSumRegularEquiv_intertwining (w : InfinitePlace K) (p : ℕ) (τ : G p K)
    (f : zeroSum K) :
    zeroSumRegularEquiv K w (zeroSumAction K p τ f) =
      regularZeroSumAction K τ (zeroSumRegularEquiv K w f) := by
  apply Subtype.ext
  funext σ
  change f.val ((galPlaceEquiv K w σ).comap τ.toRingEquiv.toRingHom) =
    f.val (galPlaceEquiv K w (σ * τ))
  rw [galPlaceEquiv_mul]

end Catalan.UnitLog
end
end


-- Catalan.CaseOne.UnitCharpoly
section
open NumberField
noncomputable section
namespace Catalan.UnitModule
open UnitQuotient
variable (p : ℕ) (K : Type*) [Field K] [NumberField K]

def logLatticeAction (τ : G p K) : Units.unitLattice K →ₗ[ℤ] Units.unitLattice K :=
  (Units.logEmbeddingEquiv K).conj (integralUnitRepresentation p K τ)

lemma logLatticeAction_intertwining (τ : G p K) (v : Units.unitLattice K) :
    UnitLog.logRealAction K p τ (v : Units.dirichletUnitTheorem.logSpace K) =
      (logLatticeAction p K τ v : Units.dirichletUnitTheorem.logSpace K) := by
  obtain ⟨z, rfl⟩ := (Units.logEmbeddingEquiv K).surjective v
  obtain ⟨u, rfl⟩ := integralUnitClass_surjective K z
  simp only [logLatticeAction, LinearEquiv.conj_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, integralUnitRepresentation_apply]
  change UnitLog.logRealAction K p τ (Units.logEmbedding K (Additive.ofMul u)) =
    Units.logEmbedding K (Additive.ofMul (Circular.unitAction p K τ u))
  exact UnitLog.logRealAction_logEmbedding K p τ u

lemma integralUnit_charpoly_real (τ : G p K) :
    (UnitLog.logRealAction K p τ).charpoly =
      (integralUnitRepresentation p K τ).charpoly.map (Int.castRingHom ℝ) := by
  classical
  calc
    (UnitLog.logRealAction K p τ).charpoly =
        (logLatticeAction p K τ).charpoly.map (Int.castRingHom ℝ) :=
      UnitLog.charpoly_eq_map_of_lattice_intertwining (Units.unitLattice K)
        (logLatticeAction p K τ) (UnitLog.logRealAction K p τ)
        (logLatticeAction_intertwining p K τ)
    _ = _ := by rw [logLatticeAction, LinearEquiv.charpoly_conj]

noncomputable instance unitPowerModuleFinite (q : ℕ) :
    Module.Finite (ZMod q) (PowerQuotient (𝓞 K)ˣ q) := by
  let f : Additive (𝓞 K)ˣ →ₗ[ℤ] PowerQuotient (𝓞 K)ˣ q :=
    (QuotientGroup.mk' (qPowers (𝓞 K)ˣ q)).toAdditive.toIntLinearMap
  have hs : Function.Surjective f := by
    intro v
    induction v using QuotientGroup.induction_on with
    | _ u => exact ⟨Additive.ofMul u, rfl⟩
  have hfinite : Module.Finite ℤ (PowerQuotient (𝓞 K)ˣ q) := Module.Finite.of_surjective f hs
  exact Module.Finite.of_restrictScalars_finite ℤ (ZMod q) _

def unitReductionMap (q : ℕ) : PowerQuotient (𝓞 K)ˣ q →ₗ[ZMod q] ModN (UnitLattice K) q :=
  (powerQuotientModN ((𝓞 K)ˣ ⧸ Units.torsion K) q).toLinearMap.comp (unitTorsionMap K q)

lemma unitReductionMap_apply (q : ℕ) (u : (𝓞 K)ˣ) :
    unitReductionMap K q (powerClass q u) = ModN.mkQ q (integralUnitClass K u) := by
  change powerQuotientModN ((𝓞 K)ˣ ⧸ Units.torsion K) q
      (powerClass q (QuotientGroup.mk u)) = _
  exact powerQuotientModN_apply _ q _

lemma unitReductionMap_intertwining (q : ℕ) (τ : G p K)
    (v : PowerQuotient (𝓞 K)ˣ q) :
    unitReductionMap K q (unitRepresentation p K q τ v) =
      UnitReduction.modNMap (UnitLattice K) q (integralUnitRepresentation p K τ)
        (unitReductionMap K q v) := by
  induction v using QuotientGroup.induction_on with
  | _ u =>
    change unitReductionMap K q (powerMap q (Circular.unitAction p K τ) (powerClass q u)) =
      UnitReduction.modNMap (UnitLattice K) q (integralUnitRepresentation p K τ)
        (unitReductionMap K q (powerClass q u))
    rw [powerMap_apply, unitReductionMap_apply, unitReductionMap_apply,
      UnitReduction.modNMap_apply, integralUnitRepresentation_apply]

lemma unitReductionMap_bijective_of_torsion_le (q : ℕ)
    (hT : Units.torsion K ≤ qPowers (𝓞 K)ˣ q) :
    Function.Bijective (unitReductionMap K q) :=
  (powerQuotientModN ((𝓞 K)ˣ ⧸ Units.torsion K) q).bijective.comp
    (unitTorsionMap_bijective_of_torsion_le K q hT)

lemma unitRepresentation_charpoly_of_torsion_le (q : ℕ) [Fact q.Prime]
    (hT : Units.torsion K ≤ qPowers (𝓞 K)ˣ q) (τ : G p K) :
    (unitRepresentation p K q τ).charpoly =
      (integralUnitRepresentation p K τ).charpoly.map (Int.castRingHom (ZMod q)) := by
  let e := LinearEquiv.ofBijective (unitReductionMap K q)
    (unitReductionMap_bijective_of_torsion_le K q hT)
  have hconj : e.conj (unitRepresentation p K q τ) =
      UnitReduction.modNMap (UnitLattice K) q (integralUnitRepresentation p K τ) := by
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := e.surjective v
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact unitReductionMap_intertwining p K q τ w
  rw [← LinearEquiv.charpoly_conj e, hconj, UnitReduction.modNMap_charpoly]

def logRegularEquiv [IsTotallyReal K] [IsGalois ℚ K] (w : InfinitePlace K) :
    Units.dirichletUnitTheorem.logSpace K ≃ₗ[ℝ] UnitLog.groupZeroSum K :=
  (UnitLog.logSpaceEquiv K).trans (UnitLog.zeroSumRegularEquiv K w)

lemma logRegularEquiv_intertwining [IsTotallyReal K] [IsGalois ℚ K]
    (w : InfinitePlace K) (τ : G p K) (v : Units.dirichletUnitTheorem.logSpace K) :
    logRegularEquiv K w (UnitLog.logRealAction K p τ v) =
      UnitLog.regularZeroSumAction K τ (logRegularEquiv K w v) := by
  change UnitLog.zeroSumRegularEquiv K w
      (UnitLog.logSpaceEquiv K ((UnitLog.logSpaceEquiv K).symm
        (UnitLog.zeroSumAction K p τ (UnitLog.logSpaceEquiv K v)))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact UnitLog.zeroSumRegularEquiv_intertwining K w p τ (UnitLog.logSpaceEquiv K v)

lemma integralUnit_charpoly_regular [IsTotallyReal K] [IsGalois ℚ K]
    (w : InfinitePlace K) (τ : G p K) :
    (UnitLog.regularZeroSumAction K τ).charpoly =
      (integralUnitRepresentation p K τ).charpoly.map (Int.castRingHom ℝ) := by
  classical
  let e := logRegularEquiv K w
  have he : e.conj (UnitLog.logRealAction K p τ) = UnitLog.regularZeroSumAction K τ := by
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := e.surjective v
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact logRegularEquiv_intertwining p K w τ x
  rw [← he, LinearEquiv.charpoly_conj, integralUnit_charpoly_real]

variable [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]

lemma unitReductionMap_bijective (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) (hq2 : q ≠ 2) :
    Function.Bijective (unitReductionMap K q) :=
  unitReductionMap_bijective_of_torsion_le K q (torsion_le_qPowers p K q hpq hq2)

def unitReductionEquiv (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) (hq2 : q ≠ 2) :
    PowerQuotient (𝓞 K)ˣ q ≃ₗ[ZMod q] ModN (UnitLattice K) q :=
  LinearEquiv.ofBijective (unitReductionMap K q) (unitReductionMap_bijective p K q hpq hq2)

lemma unitRepresentation_charpoly (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) (hq2 : q ≠ 2)
    (τ : G p K) :
    (unitRepresentation p K q τ).charpoly =
      (integralUnitRepresentation p K τ).charpoly.map (Int.castRingHom (ZMod q)) := by
  exact unitRepresentation_charpoly_of_torsion_le p K q
    (torsion_le_qPowers p K q hpq hq2) τ

end Catalan.UnitModule
end
end


-- Catalan.CaseOne.CyclotomicPlaces
section
open NumberField
noncomputable section
namespace Catalan.UnitModule
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma cyclotomicGal_cyclic : IsCyclic (G p K) := by
  have hp : p.Prime := Fact.out
  let instNeZeroP : NeZero p := ⟨hp.ne_zero⟩
  exact (IsCyclotomicExtension.Rat.galEquivZMod p K).isCyclic.mpr inferInstance

lemma exists_cyclotomic_generator : ∃ τ : G p K, ∀ σ : G p K, σ ∈ Subgroup.zpowers τ := by
  have instCyclic : IsCyclic (G p K) := cyclotomicGal_cyclic p K
  exact IsCyclic.exists_generator

lemma cyclotomicPlace_card (hp2 : 2 < p) :
    Fintype.card (InfinitePlace K) = (p - 1) / 2 := by
  have hp : p.Prime := Fact.out
  let instNeZeroP : NeZero p := ⟨hp.ne_zero⟩
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero K hp2,
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two p K,
    zero_add, Nat.totient_prime hp]

end Catalan.UnitModule
end
end


-- Catalan.CaseTwo.FiniteFive
section
namespace Catalan

theorem small_five_wieferich_candidates (q : ℕ) (hq : q.Prime)
    (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hbound : q < 144)
    (hmod : q ^ 4 ≡ 1 [MOD 25]) :
    q = 7 ∨ q = 43 ∨ q = 101 ∨ q = 107 := by
  interval_cases q <;> norm_num [Nat.ModEq] at *

theorem five_no_double_wieferich_small (q : ℕ) (hq : q.Prime)
    (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hbound : q < 144) :
    ¬ ((q ^ 4 ≡ 1 [MOD 25]) ∧
      (5 ^ (q - 1) ≡ 1 [MOD q ^ 2])) := by
  rintro ⟨hmod, hother⟩
  rcases small_five_wieferich_candidates q hq hq2 hq5 hbound hmod with
    h7 | h43 | h101 | h107
  · subst q
    norm_num [Nat.ModEq] at hother
  · subst q
    norm_num [Nat.ModEq] at hother
  · subst q
    norm_num [Nat.ModEq] at hother
  · subst q
    norm_num [Nat.ModEq] at hother

end Catalan
end


-- Catalan.CaseTwo.Mignotte
section
namespace Catalan

lemma mignotte_lower_bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (h1 : q ≡ 1 [MOD p ^ 2]) : 4 * p ^ 2 + 1 ≤ q
 := by
  obtain ⟨k, hk⟩ := h1.symm.dvd'
  have hqrep : q = p ^ 2 * k + 1 := by have := hq.one_le; omega
  have hkpos : 0 < k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    rw [hkz, mul_zero, zero_add] at hqrep
    exact hq.ne_one hqrep
  have hpSq : 25 ≤ p ^ 2 := by
    simpa using Nat.pow_le_pow_left hp5 2
  have hqLB : p ^ 2 + 1 ≤ q := by
    have hm := Nat.mul_le_mul_left (p ^ 2) (show 1 ≤ k by omega)
    nlinarith only [hm, hqrep]
  have hpmod : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hqmod : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hkmod : k % 2 = 0 := by
    have he := congrArg (fun t : ℕ => t % 2) hqrep
    norm_num [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hpmod, hqmod] at he
    omega
  have hk4 : 4 ≤ k := by
    by_contra hklt
    have hk2 : k = 2 := by omega
    have hp3 : ¬ 3 ∣ p := by
      intro hd
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
      omega
    have hpmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
      have hnz : p % 3 ≠ 0 := fun he => hp3 (Nat.dvd_of_mod_eq_zero he)
      omega
    have hpsq3 : p ^ 2 % 3 = 1 := by
      rcases hpmod3 with he | he <;> norm_num [Nat.pow_mod, he]
    have hq3 : 3 ∣ q := by
      apply Nat.dvd_of_mod_eq_zero
      rw [hqrep, hk2]
      norm_num [Nat.add_mod, Nat.mul_mod, hpsq3]
    have hqeq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hq3
    omega
  have hm := Nat.mul_le_mul_left (p ^ 2) hk4
  nlinarith only [hm, hqrep]

end Catalan
end


-- Catalan.CaseTwo.WieferichLift
section
namespace Catalan

lemma wieferich_lift_congruence (p q : ℕ) (hp : p.Prime)
    (h1 : q ≡ 1 [MOD p]) (hw : q ^ (p - 1) ≡ 1 [MOD p ^ 2]) :
    q ≡ 1 [MOD p ^ 2] := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hxy : (p : ℤ) ∣ (q : ℤ) - 1 := by simpa using h1.symm.dvd
  have hx : ¬ (p : ℤ) ∣ (q : ℤ) := by
    intro hd
    have hunit : (p : ℤ) ∣ 1 := by
      have hd' := dvd_sub hd hxy
      have he : (q : ℤ) - ((q : ℤ) - 1) = 1 := by ring
      rwa [he] at hd'
    have hn : p ∣ 1 := by exact_mod_cast hunit
    have := Nat.le_of_dvd (by decide : 0 < 1) hn
    have := hp.two_le
    omega
  have hn : ¬ (p : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := by
    intro hd
    have hdN : p ∣ p - 1 := by exact_mod_cast hd
    have hp2 := hp.two_le
    have := Nat.le_of_dvd (by omega : 0 < p - 1) hdN
    omega
  have he : emultiplicity (p : ℤ) ((q : ℤ) ^ (p - 1) - 1) =
      emultiplicity (p : ℤ) ((q : ℤ) - 1) := by
    simpa only [one_pow] using emultiplicity_pow_sub_pow_of_prime hpZ hxy hx hn
  have hd : (p : ℤ) ^ 2 ∣ (q : ℤ) ^ (p - 1) - 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using hw.symm.dvd
  have hqd : (p : ℤ) ^ 2 ∣ (q : ℤ) - 1 := by
    rw [pow_dvd_iff_le_emultiplicity] at hd ⊢
    rwa [he] at hd
  apply Nat.modEq_of_dvd
  simpa only [Nat.cast_pow, Nat.cast_one, neg_sub] using hqd.neg_right

end Catalan
end


-- Catalan.CaseTwo.WeakBoundExclusion
section
namespace Catalan.CaseTwo

lemma not_modEq_one_of_large_weak_bound
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p)
    (hbound : q < 4 * (p - 1) ^ 2)
    (hw : q ^ (p - 1) ≡ 1 [MOD p ^ 2]) : ¬ q ≡ 1 [MOD p] := by
  intro h1
  have hlow := mignotte_lower_bound p q hp hq hp5 (wieferich_lift_congruence p q hp h1 hw)
  have hsub : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
  nlinarith

lemma not_modEq_one_of_seven_weak_bound
    (q : ℕ) (hq : q.Prime) (hbound : q < 180)
    (hw : q ^ 6 ≡ 1 [MOD 49]) : ¬ q ≡ 1 [MOD 7] := by
  intro h1
  have hmod := wieferich_lift_congruence 7 q (by decide) h1 hw
  have hlow := mignotte_lower_bound 7 q (by decide) hq (by decide) hmod
  norm_num at hlow
  omega

lemma not_modEq_one_of_five_weak_bound
    (q : ℕ) (hq : q.Prime) (hbound : q < 144)
    (hw1 : q ^ 4 ≡ 1 [MOD 25]) (hw2 : 5 ^ (q - 1) ≡ 1 [MOD q ^ 2]) :
    ¬ q ≡ 1 [MOD 5] := by
  intro h1
  have hq2 : q ≠ 2 := by intro he; norm_num [he, Nat.ModEq] at h1
  have hq5 : q ≠ 5 := by intro he; norm_num [he, Nat.ModEq] at h1
  exact five_no_double_wieferich_small q hq hq2 hq5 hbound ⟨hw1, hw2⟩

end Catalan.CaseTwo
end


-- Catalan.Cassels.PowerFactors
section
namespace Catalan

lemma int_eq_odd_pow_of_natAbs_eq_pow (n : ℕ) (hn : Odd n)
    (z : ℤ) (r : ℕ) (h : z.natAbs = r ^ n) :
    ∃ a : ℤ, z = a ^ n := by
  have habs : |z| = (r : ℤ) ^ n := by
    simpa only [Int.natCast_natAbs, Nat.cast_pow] using
      congrArg (fun k : ℕ => (k : ℤ)) h
  by_cases hz : 0 ≤ z
  · exact ⟨r, by simpa only [abs_of_nonneg hz] using habs⟩
  · refine ⟨-(r : ℤ), ?_⟩
    rw [hn.neg_pow]
    rw [abs_of_neg (lt_of_not_ge hz)] at habs
    omega

lemma cassels_coprime_power_factors (n : ℕ) (hn : Odd n)
    (A B C : ℤ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hg : Int.gcd A B = 1) (h : A * B = C ^ n) :
    ∃ a b : ℤ, A = a ^ n ∧ B = b ^ n := by
  have hnat : A.natAbs * B.natAbs = C.natAbs ^ n := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h
  have hgNat : IsUnit (GCDMonoid.gcd A.natAbs B.natAbs) := by
    change IsUnit (Nat.gcd A.natAbs B.natAbs)
    change Int.gcd A B = 1 at hg
    rw [show Nat.gcd A.natAbs B.natAbs = 1 from hg]
    exact isUnit_one
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hgNat hnat
  have hgNat' : IsUnit (GCDMonoid.gcd B.natAbs A.natAbs) := by
    simpa only [gcd_comm] using hgNat
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow hgNat' (by
    simpa only [Nat.mul_comm] using hnat)
  obtain ⟨a', ha'⟩ := int_eq_odd_pow_of_natAbs_eq_pow n hn A a ha
  obtain ⟨b', hb'⟩ := int_eq_odd_pow_of_natAbs_eq_pow n hn B b hb
  exact ⟨a', b', ha', hb'⟩


end Catalan
end


-- Catalan.Cassels.Defs
section
open scoped BigOperators

namespace Catalan

def casselsCyclo (n : ℕ) (x : ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, x ^ i

def casselsCoeff (p q k : ℕ) : ℚ :=
  (∏ i ∈ Finset.range k, ((p : ℚ) - (i : ℚ) * (q : ℚ))) /
    ((q : ℚ) ^ k * (k.factorial : ℚ))

def casselsIndex (p q : ℕ) : ℕ := p / q + 1

def casselsDenExp (q k : ℕ) : ℕ := k + padicValNat q k.factorial

def casselsScale (p q : ℕ) : ℤ :=
  (q : ℤ) ^ casselsDenExp q (casselsIndex p q)

noncomputable def casselsF (p q : ℕ) (t : ℝ) : ℝ :=
  Real.rpow ((1 + t) ^ p - t ^ p) (1 / (q : ℝ))

noncomputable def casselsTaylor (p q m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (casselsCoeff p q k : ℝ) * t ^ k

def casselsError (p q : ℕ) (a y : ℤ) : ℚ :=
  (a : ℚ) ^ (casselsIndex p q * q - p) * (y : ℚ) -
    ∑ k ∈ Finset.range (casselsIndex p q + 1),
      casselsCoeff p q k * (a : ℚ) ^ (q * (casselsIndex p q - k))

end Catalan
end


-- Catalan.Cassels.Valuation
section
namespace Catalan

theorem cassels_cyclo_exact_valuation (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (x : ℤ) (hx : (p : ℤ) ∣ x - 1) :
    padicValInt p (casselsCyclo p x) = 1 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpx : ¬ (p : ℤ) ∣ x := by
    intro hpx
    apply hpZ.not_dvd_one
    simpa only [sub_sub_cancel] using dvd_sub hpx hx
  have hm : emultiplicity (p : ℤ) (casselsCyclo p x) = 1 := by
    simpa [casselsCyclo] using
      (emultiplicity_geom_sum₂_eq_one hpZ (hp.odd_of_ne_two hp2) hx hpx)
  have hs : casselsCyclo p x ≠ 0 := by
    intro hzero
    simp [hzero] at hm
  rw [padicValInt.of_ne_one_ne_zero]
  exact multiplicity_eq_of_emultiplicity_eq_some hm


end Catalan
end


-- Catalan.Cassels.Elementary
section
open scoped BigOperators

namespace Catalan

lemma int_pow_sub_one_factor (n : ℕ) (x : ℤ) :
    x ^ n - 1 = (x - 1) * casselsCyclo n x := by
  exact (mul_geom_sum x n).symm

lemma cassels_cyclo_sub_dvd (n : ℕ) (x : ℤ) :
    x - 1 ∣ casselsCyclo n x - (n : ℤ) := by
  induction n with
  | zero =>
      simp only [casselsCyclo, Finset.range_zero, Finset.sum_empty,
        Nat.cast_zero, sub_zero]
      exact dvd_zero _
  | succ n ih =>
      have he : casselsCyclo (n + 1) x - ((n + 1 : ℕ) : ℤ) =
          (casselsCyclo n x - (n : ℤ)) + (x ^ n - 1) := by
        simp only [casselsCyclo, Finset.sum_range_succ, Nat.cast_add,
          Nat.cast_one]
        ring
      rw [he]
      exact dvd_add ih (sub_one_dvd_pow_sub_one x n)

lemma gcd_x_sub_one_cyclotomic (p : ℕ) (hp : p.Prime) (x : ℤ) :
    Int.gcd (x - 1) (casselsCyclo p x) = 1 ∨
      Int.gcd (x - 1) (casselsCyclo p x) = p := by
  let g : ℕ := Int.gcd (x - 1) (casselsCyclo p x)
  have hgx : (g : ℤ) ∣ x - 1 := Int.gcd_dvd_left _ _
  have hgs : (g : ℤ) ∣ casselsCyclo p x := Int.gcd_dvd_right _ _
  have hgd : (g : ℤ) ∣ casselsCyclo p x - (p : ℤ) :=
    dvd_trans hgx (cassels_cyclo_sub_dvd p x)
  have hgp : (g : ℤ) ∣ (p : ℤ) := by
    have ht := dvd_sub hgs hgd
    have he : casselsCyclo p x - (casselsCyclo p x - (p : ℤ)) = p := by ring
    rwa [he] at ht
  have hgpN : g ∣ p := by exact_mod_cast hgp
  exact (Nat.dvd_prime hp).mp hgpN

lemma cassels_emultiplicity_eq (p : ℕ) (hp : p.Prime)
    (a : ℤ) (ha : a ≠ 0) :
    emultiplicity (p : ℤ) a = (padicValInt p a : ℕ∞) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [← Int.emultiplicity_natAbs p a]
  exact (padicValNat_eq_emultiplicity (p := p)
    (Int.natAbs_ne_zero.mpr ha)).symm

lemma cassels_padicValInt_pow (p : ℕ) (hp : p.Prime)
    (a : ℤ) (n : ℕ) :
    padicValInt p (a ^ n) = n * padicValInt p a := by
  letI : Fact p.Prime := ⟨hp⟩
  simpa only [padicValInt, Int.natAbs_pow] using
    (padicValNat.pow (p := p) a.natAbs n)

lemma cassels_padicValInt_mul (p : ℕ) (hp : p.Prime)
    (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValInt p (a * b) = padicValInt p a + padicValInt p b := by
  letI : Fact p.Prime := ⟨hp⟩
  exact padicValInt.mul ha hb

lemma cassels_prime_dvd_of_dvd_pow (p : ℕ) (hp : p.Prime)
    (a : ℤ) (n : ℕ) (h : (p : ℤ) ∣ a ^ n) : (p : ℤ) ∣ a := by
  exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h

lemma cassels_bad_factor (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (x y : ℤ) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (hpy : ¬ (p : ℤ) ∣ y) :
    ∃ a : ℤ, a ≠ 0 ∧ x - 1 = a ^ q := by
  have hprod : (x - 1) * casselsCyclo p x = y ^ q := by
    rw [← int_pow_sub_one_factor p x]
    linarith
  have hA : x - 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact (pow_ne_zero q hy) hprod.symm
  have hB : casselsCyclo p x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact (pow_ne_zero q hy) hprod.symm
  have hg : Int.gcd (x - 1) (casselsCyclo p x) = 1 := by
    rcases gcd_x_sub_one_cyclotomic p hp x with hg | hg
    · exact hg
    · exfalso
      have hpA : (p : ℤ) ∣ x - 1 := by
        have ht := Int.gcd_dvd_left (x - 1) (casselsCyclo p x)
        rwa [hg] at ht
      have hpPow : (p : ℤ) ∣ y ^ q := by
        rw [← hprod]
        exact dvd_mul_of_dvd_left hpA _
      exact hpy (cassels_prime_dvd_of_dvd_pow p hp y q hpPow)
  obtain ⟨a, b, ha, hb⟩ := cassels_coprime_power_factors q
    (hq.odd_of_ne_two hq2) (x - 1) (casselsCyclo p x) y hA hB hg hprod
  refine ⟨a, ?_, ha⟩
  intro ha0
  rw [ha0, zero_pow hq.ne_zero] at ha
  exact hA ha

lemma cassels_solution_symm (p q : ℕ) (hp : Odd p) (hq : Odd q)
    (x y : ℤ) (h : x ^ p = y ^ q + 1) :
    (-y) ^ q = (-x) ^ p + 1 := by
  rw [hq.neg_pow, hp.neg_pow]
  linarith

lemma cassels_consecutive_gap (n : ℕ) (z : ℤ) (hz : 1 ≤ z) :
    (n : ℤ) ≤ (z + 1) ^ n - z ^ n := by
  have hpow : ∀ k : ℕ, (1 : ℤ) ≤ z ^ k := by
    intro k
    induction k with
    | zero => simp only [pow_zero, le_refl]
    | succ k ih =>
        rw [pow_succ]
        have hm := mul_le_mul_of_nonneg_right ih (show 0 ≤ z by omega)
        nlinarith
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hm := mul_le_mul_of_nonneg_left ih (show 0 ≤ z + 1 by omega)
      have hnz : 0 ≤ (n : ℤ) * z :=
        mul_nonneg (Nat.cast_nonneg n) (by omega)
      have hzpow := hpow n
      rw [pow_succ, pow_succ, Nat.cast_succ]
      nlinarith

lemma cassels_equal_exponents_false (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ p + 1) : False := by
  have ho : Odd p := hp.odd_of_ne_two hp2
  have hpZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hpos : ∀ X Y : ℤ, 1 ≤ Y → X ^ p = Y ^ p + 1 → False := by
    intro X Y hY H
    have hYX : Y < X := ho.pow_lt_pow.mp (by omega)
    have hmon : (Y + 1) ^ p ≤ X ^ p := ho.pow_le_pow.mpr (by omega)
    have hgap := cassels_consecutive_gap p Y hY
    omega
  by_cases hypos : 0 < y
  · exact hpos x y (by omega) h
  · have hyn : y < 0 := by omega
    have hyp : y ^ p < 0 := ho.pow_neg hyn
    have hxp : x ^ p ≤ 0 := by omega
    have hxn : x < 0 := by
      have ht : x ≤ 0 := ho.pow_nonpos_iff.mp hxp
      omega
    exact hpos (-y) (-x) (by omega)
      (cassels_solution_symm p p ho ho x y h)


end Catalan
end


-- Catalan.Cassels.BetweenPowers
section
namespace Catalan

private lemma pow_lt_pow_rev {p q : ℕ} (hqp : q < p) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) : a ^ p < a ^ q := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hqp)
  have hr0 : r ≠ 0 := by omega
  have hrr : a ^ r < 1 := pow_lt_one₀ (le_of_lt ha0) ha1 hr0
  have hmul := mul_lt_mul_of_pos_left hrr (pow_pos ha0 q)
  rw [hr, pow_add]
  simpa only [mul_one] using hmul

private lemma real_pos_between {p q : ℕ} (hqp : q < p) (hq0 : 0 < q)
    {B : ℝ} (hB : 1 < B) :
    (B ^ q - 1) ^ p < (B ^ p - 1) ^ q := by
  let t : ℝ := B⁻¹
  have hB0 : 0 < B := by linarith
  have ht0 : 0 < t := by
    dsimp [t]
    exact inv_pos.mpr hB0
  have ht1 : t < 1 := by
    dsimp [t]
    exact inv_lt_one_of_one_lt₀ hB
  have htp : t ^ p < t ^ q := pow_lt_pow_rev hqp ht0 ht1
  have h1q : 0 < 1 - t ^ q := by
    have hq1 : t ^ q < 1 :=
      pow_lt_one₀ (le_of_lt ht0) ht1 (Nat.ne_of_gt hq0)
    linarith
  have hbase : 1 - t ^ q < 1 - t ^ p := by linarith [htp]
  have hpow1 : (1 - t ^ q) ^ p < (1 - t ^ q) ^ q := by
    have hbase1 : 1 - t ^ q < 1 := sub_lt_self 1 (pow_pos ht0 q)
    exact pow_lt_pow_rev hqp h1q hbase1
  have hpow2 : (1 - t ^ q) ^ q < (1 - t ^ p) ^ q := by
    exact pow_lt_pow_left₀ hbase (le_of_lt h1q) (Nat.ne_of_gt hq0)
  have hnorm : (1 - t ^ q) ^ p < (1 - t ^ p) ^ q := lt_trans hpow1 hpow2
  have hscale : 0 < B ^ (p * q) := pow_pos hB0 _
  have hleft : (B ^ q - 1) ^ p / B ^ (p * q) = (1 - t ^ q) ^ p := by
    dsimp [t]
    rw [inv_pow]
    field_simp [ne_of_gt hB0]
    rw [div_pow, ← pow_mul, Nat.mul_comm]
    field_simp [ne_of_gt hB0]
  have hright : (B ^ p - 1) ^ q / B ^ (p * q) = (1 - t ^ p) ^ q := by
    dsimp [t]
    rw [inv_pow]
    field_simp [ne_of_gt hB0]
    rw [div_pow, ← pow_mul, Nat.mul_comm]
    field_simp [ne_of_gt hB0]
  have hnorm' : (B ^ q - 1) ^ p / B ^ (p * q) <
      (B ^ p - 1) ^ q / B ^ (p * q) := by
    rw [hleft, hright]
    exact hnorm
  exact (div_lt_div_iff_of_pos_right hscale).mp hnorm'

private lemma real_neg_between {p q : ℕ} (hqp : q < p)
    {C : ℝ} (hC : 1 ≤ C) :
    (C ^ p + 1) ^ q < (C ^ q + 1) ^ p := by
  let t : ℝ := C⁻¹
  have hC0 : 0 < C := by linarith
  have ht0 : 0 < t := by
    dsimp [t]
    exact inv_pos.mpr hC0
  have ht1 : t ≤ 1 := by
    dsimp [t]
    exact (inv_le_one₀ hC0).mpr hC
  have htp : t ^ p ≤ t ^ q :=
    pow_le_pow_of_le_one (le_of_lt ht0) ht1 (Nat.le_of_lt hqp)
  have hbase : 1 + t ^ p ≤ 1 + t ^ q := by linarith
  have hpowle : (1 + t ^ p) ^ q ≤ (1 + t ^ q) ^ q :=
    pow_le_pow_left₀ (by positivity) hbase q
  have hbasepos : 1 < 1 + t ^ q := by
    have : 0 < t ^ q := pow_pos ht0 q
    linarith
  have hpowlt : (1 + t ^ q) ^ q < (1 + t ^ q) ^ p :=
    pow_lt_pow_right₀ hbasepos hqp
  have hnorm : (1 + t ^ p) ^ q < (1 + t ^ q) ^ p :=
    lt_of_le_of_lt hpowle hpowlt
  have hscale : 0 < C ^ (p * q) := pow_pos hC0 _
  have hleft : (C ^ p + 1) ^ q / C ^ (p * q) = (1 + t ^ p) ^ q := by
    dsimp [t]
    rw [inv_pow]
    field_simp [ne_of_gt hC0]
    rw [div_pow, ← pow_mul, Nat.mul_comm]
    field_simp [ne_of_gt hC0]
  have hright : (C ^ q + 1) ^ p / C ^ (p * q) = (1 + t ^ q) ^ p := by
    dsimp [t]
    rw [inv_pow]
    field_simp [ne_of_gt hC0]
    rw [div_pow, ← pow_mul, Nat.mul_comm]
    field_simp [ne_of_gt hC0]
  have hnorm' : (C ^ p + 1) ^ q / C ^ (p * q) <
      (C ^ q + 1) ^ p / C ^ (p * q) := by
    rw [hleft, hright]
    exact hnorm
  exact (div_lt_div_iff_of_pos_right hscale).mp hnorm'

lemma cassels_between_powers (p q : ℕ) (hp : Odd p) (hq : Odd q)
    (hq3 : 3 ≤ q) (hqp : q < p) (b : ℤ) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    (b ^ q - 1) ^ p < (b ^ p - 1) ^ q + 1 ∧
      (b ^ p - 1) ^ q + 1 < (b ^ q) ^ p := by
  have hq0 : 0 < q := by omega
  have hq3Z : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  by_cases hbpos : 2 ≤ b
  · have hB : (1 : ℝ) < (b : ℝ) := by
      exact_mod_cast (show (1 : ℤ) < b by omega)
    have hreal := real_pos_between hqp hq0 hB
    have hmid : (b ^ q - 1) ^ p < (b ^ p - 1) ^ q := by
      exact_mod_cast hreal
    have hp0 : 0 < p := by omega
    have hpow : (2 : ℤ) ≤ b ^ p := by
      calc
        (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ b ^ p := pow_le_pow_left₀ (by norm_num) hbpos p
    have hz : 1 ≤ b ^ p - 1 := by omega
    have hgap := cassels_consecutive_gap q (b ^ p - 1) hz
    have hgap' : (q : ℤ) ≤ (b ^ p) ^ q - (b ^ p - 1) ^ q := by
      simpa only [sub_add_cancel] using hgap
    have hupper : (b ^ p - 1) ^ q + 1 < (b ^ p) ^ q := by
      linarith
    constructor
    · linarith
    · have heq : (b ^ p) ^ q = (b ^ q) ^ p := by
        calc
          (b ^ p) ^ q = b ^ (p * q) := (pow_mul b p q).symm
          _ = b ^ (q * p) := by rw [Nat.mul_comm]
          _ = (b ^ q) ^ p := pow_mul b q p
      rw [heq] at hupper
      exact hupper
  · have hbneg : b ≤ -1 := by omega
    let c : ℤ := -b
    have hc : 1 ≤ c := by
      dsimp [c]
      omega
    have hC : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hreal := real_neg_between hqp hC
    have hmid : (c ^ p + 1) ^ q < (c ^ q + 1) ^ p := by
      exact_mod_cast hreal
    have hcp : 1 ≤ c ^ p := one_le_pow₀ hc
    have hgap := cassels_consecutive_gap q (c ^ p) hcp
    have hgap' : (q : ℤ) ≤ (c ^ p + 1) ^ q - (c ^ p) ^ q := by
      simpa only [add_comm] using hgap
    have hupperc : (c ^ p) ^ q + 1 < (c ^ p + 1) ^ q := by
      linarith
    have hbq : b ^ q = - c ^ q := by
      dsimp [c]
      rw [hq.neg_pow]
      simp
    have hbp : b ^ p = - c ^ p := by
      dsimp [c]
      rw [hp.neg_pow]
      simp
    have hleft : (b ^ q - 1) ^ p = - (c ^ q + 1) ^ p := by
      rw [hbq]
      have he : -c ^ q - 1 = -(c ^ q + 1) := by ring
      rw [he, hp.neg_pow]
    have hmiddle : (b ^ p - 1) ^ q + 1 = -(c ^ p + 1) ^ q + 1 := by
      rw [hbp]
      have he : -c ^ p - 1 = -(c ^ p + 1) := by ring
      rw [he, hq.neg_pow]
    have hright : (b ^ q) ^ p = -(c ^ q) ^ p := by
      rw [hbq, hp.neg_pow]
    constructor
    · rw [hleft, hmiddle]
      linarith
    · rw [hmiddle, hright]
      have hpoweq : (c ^ q) ^ p = (c ^ p) ^ q := by
        calc
          (c ^ q) ^ p = c ^ (q * p) := (pow_mul c q p).symm
          _ = c ^ (p * q) := by rw [Nat.mul_comm]
          _ = (c ^ p) ^ q := pow_mul c p q
      rw [hpoweq]
      linarith


end Catalan
end


-- Catalan.Cassels.EasyDivisibility
section
namespace Catalan

lemma cassels_easy_q_dvd_x (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : (q : ℤ) ∣ x := by
  by_contra hqx
  have hop : Odd p := hp.odd_of_ne_two hp2
  have hoq : Odd q := hq.odd_of_ne_two hq2
  have hs := cassels_solution_symm p q hop hoq x y h
  have hn : ¬ (q : ℤ) ∣ -x := by simpa only [dvd_neg] using hqx
  obtain ⟨a, ha0, ha⟩ := cassels_bad_factor q p hq hp hp2
    (-y) (-x) (neg_ne_zero.mpr hx) hs hn
  let b : ℤ := -a
  have hb0 : b ≠ 0 := neg_ne_zero.mpr ha0
  have hbpow : y + 1 = b ^ p := by
    dsimp [b]
    rw [hop.neg_pow]
    linarith
  have hb1 : b ≠ 1 := by
    intro hb
    rw [hb, one_pow] at hbpow
    exact hy (by linarith)
  have hq3 : 3 ≤ q := by have ht := hq.two_le; omega
  have hbnd := cassels_between_powers p q hop hoq hq3 hqp b hb0 hb1
  have hyb : y = b ^ p - 1 := by linarith
  have hlo : (b ^ q - 1) ^ p < x ^ p := by
    rw [h, hyb]
    exact hbnd.1
  have hhi : x ^ p < (b ^ q) ^ p := by
    rw [h, hyb]
    exact hbnd.2
  have hlo' := hop.pow_lt_pow.mp hlo
  have hhi' := hop.pow_lt_pow.mp hhi
  omega


end Catalan
end


-- Catalan.Cassels.CoefficientBounds
section
open scoped BigOperators

namespace Catalan

lemma casselsCoeff_real_eq (p q k : ℕ) (hq0 : 0 < q) :
    (casselsCoeff p q k : ℝ) =
      (∏ i ∈ Finset.range k, ((p : ℝ) / (q : ℝ) - (i : ℝ))) /
        (k.factorial : ℝ) := by
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq0)
  have hfactor : ∀ i : ℕ,
      (p : ℚ) - (i : ℚ) * (q : ℚ) =
        (q : ℚ) * ((p : ℚ) / (q : ℚ) - (i : ℚ)) := by
    intro i
    field_simp
  have hprod :
      (∏ i ∈ Finset.range k, ((p : ℚ) - (i : ℚ) * (q : ℚ))) =
        (q : ℚ) ^ k *
          (∏ i ∈ Finset.range k, ((p : ℚ) / (q : ℚ) - (i : ℚ))) := by
    rw [show (∏ i ∈ Finset.range k, ((p : ℚ) - (i : ℚ) * (q : ℚ))) =
        ∏ i ∈ Finset.range k,
          ((q : ℚ) * ((p : ℚ) / (q : ℚ) - (i : ℚ))) by
      apply Finset.prod_congr rfl
      intro i hi
      rw [hfactor i]]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    simp [Finset.card_range]
  have hrat : casselsCoeff p q k =
      (∏ i ∈ Finset.range k, ((p : ℚ) / (q : ℚ) - (i : ℚ))) /
        (k.factorial : ℚ) := by
    unfold casselsCoeff
    rw [hprod]
    field_simp
  rw [hrat]
  rw [Rat.cast_div_of_ne_zero]
  · simp
  · exact_mod_cast (Rat.den_ne_zero
      (∏ i ∈ Finset.range k, ((p : ℚ) / (q : ℚ) - (i : ℚ))))
  · simpa using (Nat.factorial_ne_zero k)

lemma cassels_coeff_cutoff_aux (alpha : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hlo : (m : ℝ) - 1 ≤ alpha) (hhi : alpha ≤ (m : ℝ)) :
    |(∏ i ∈ Finset.range (m + 1), (alpha - (i : ℝ))) /
        ((m + 1).factorial : ℝ)| ≤ 1 / ((m : ℝ) + 1) := by
  have hm0 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hm
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm0
  have hfacpos : 0 < (m.factorial : ℝ) := by positivity
  have hfac_succ : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    norm_num
  have hprod_nonneg :
      0 ≤ ∏ i ∈ Finset.range m, (alpha - (i : ℝ)) := by
    apply Finset.prod_nonneg
    intro i hi
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hi_le_pred : i ≤ m - 1 := Nat.le_pred_of_lt hi_lt
    have hi_le_alpha : (i : ℝ) ≤ alpha := by
      calc
        (i : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hi_le_pred
        _ = (m : ℝ) - 1 := by norm_num [Nat.cast_sub hm]
        _ ≤ alpha := hlo
    exact sub_nonneg.mpr hi_le_alpha
  have hprod_le :
      (∏ i ∈ Finset.range m, (alpha - (i : ℝ))) ≤
        ∏ i ∈ Finset.range m, ((m : ℝ) - (i : ℝ)) := by
    apply Finset.prod_le_prod₀
    · intro i hi
      have hi_lt : i < m := Finset.mem_range.mp hi
      have hi_le_pred : i ≤ m - 1 := Nat.le_pred_of_lt hi_lt
      have hi_le_alpha : (i : ℝ) ≤ alpha := by
        calc
          (i : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hi_le_pred
          _ = (m : ℝ) - 1 := by norm_num [Nat.cast_sub hm]
          _ ≤ alpha := hlo
      exact sub_nonneg.mpr hi_le_alpha
    · intro i hi
      exact sub_le_sub_right hhi _
  have hprod_factorial :
      ∏ i ∈ Finset.range m, ((m : ℝ) - (i : ℝ)) = (m.factorial : ℝ) := by
    have hterm : ∀ i ∈ Finset.range m,
        ((m : ℝ) - (i : ℝ)) = ((m - i : ℕ) : ℝ) := by
      intro i hi
      have hi_le : i ≤ m := Nat.le_of_lt (Finset.mem_range.mp hi)
      rw [Nat.cast_sub hi_le]
    rw [show (∏ i ∈ Finset.range m, ((m : ℝ) - (i : ℝ))) =
        ∏ i ∈ Finset.range m, ((m - i : ℕ) : ℝ) by
      apply Finset.prod_congr rfl
      intro i hi
      exact hterm i hi]
    have hnat : ∏ i ∈ Finset.range m, (m - i) = m.factorial := by
      rw [← Nat.descFactorial_eq_prod_range,
        Nat.descFactorial_eq_factorial_mul_choose]
      simp
    exact_mod_cast hnat
  have hprod_le_fac :
      (∏ i ∈ Finset.range m, (alpha - (i : ℝ))) ≤ (m.factorial : ℝ) := by
    rw [← hprod_factorial]
    exact hprod_le
  have hlast_abs : |alpha - (m : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hsplit :
      (∏ i ∈ Finset.range (m + 1), (alpha - (i : ℝ))) =
        (∏ i ∈ Finset.range m, (alpha - (i : ℝ))) * (alpha - (m : ℝ)) := by
    rw [Finset.prod_range_succ]
  have hdenpos : 0 < ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    positivity
  have hnum :
      (∏ i ∈ Finset.range m, (alpha - (i : ℝ))) * |alpha - (m : ℝ)| ≤
        (m.factorial : ℝ) * 1 := by
    exact mul_le_mul hprod_le_fac hlast_abs (abs_nonneg _) hfacpos.le
  calc
    |(∏ i ∈ Finset.range (m + 1), (alpha - (i : ℝ))) /
        ((m + 1).factorial : ℝ)| =
        ((∏ i ∈ Finset.range m, (alpha - (i : ℝ))) *
          |alpha - (m : ℝ)|) /
          (((m : ℝ) + 1) * (m.factorial : ℝ)) := by
      rw [abs_div, hsplit, abs_mul, abs_of_nonneg hprod_nonneg, hfac_succ,
        abs_of_pos hdenpos]
    _ ≤ ((m.factorial : ℝ) * 1) /
          (((m : ℝ) + 1) * (m.factorial : ℝ)) := by
      exact div_le_div_of_nonneg_right hnum hdenpos.le
    _ = 1 / ((m : ℝ) + 1) := by
      field_simp

lemma cassels_coeff_cutoff_bound (p q m : ℕ) (hq0 : 0 < q) (hm : 1 ≤ m)
    (hlo : (m : ℝ) - 1 ≤ (p : ℝ) / (q : ℝ))
    (hhi : (p : ℝ) / (q : ℝ) ≤ (m : ℝ)) :
    |(casselsCoeff p q (m + 1) : ℝ)| ≤ 1 / ((m : ℝ) + 1) := by
  rw [casselsCoeff_real_eq p q (m + 1) hq0]
  exact cassels_coeff_cutoff_aux ((p : ℝ) / (q : ℝ)) m hm hlo hhi

end Catalan
end


-- Catalan.Cassels.RemainderArithmetic
section
namespace Catalan

lemma cassels_index_bounds (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p) :
    3 ≤ q ∧ Odd p ∧ 2 ≤ casselsIndex p q ∧ casselsIndex p q + 1 ≤ p ∧
      (casselsIndex p q : ℝ) - 1 ≤ (p : ℝ) / (q : ℝ) ∧
      (p : ℝ) / (q : ℝ) < (casselsIndex p q : ℝ) := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hd : 1 ≤ p / q := Nat.div_pos (Nat.le_of_lt hqp) hq.pos
  have hmul : q * (p / q) ≤ p := Nat.mul_div_le p q
  have h3d : 3 * (p / q) ≤ q * (p / q) :=
    Nat.mul_le_mul_right (p / q) hq3
  have hm : 2 ≤ casselsIndex p q := by unfold casselsIndex; omega
  have hmp : casselsIndex p q + 1 ≤ p := by unfold casselsIndex; omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hlo : (casselsIndex p q : ℝ) - 1 ≤ (p : ℝ) / (q : ℝ) := by
    apply (le_div_iff₀ hqR).mpr
    have hmulR : (q : ℝ) * (p / q : ℕ) ≤ (p : ℝ) := by exact_mod_cast hmul
    simp only [casselsIndex, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    nlinarith
  have hupper : p < (p / q + 1) * q := by
    have hmod := Nat.mod_lt p hq.pos
    have hdecomp := Nat.mod_add_div p q
    nlinarith
  have hhi : (p : ℝ) / (q : ℝ) < (casselsIndex p q : ℝ) := by
    apply (div_lt_iff₀ hqR).mpr
    exact_mod_cast hupper
  exact ⟨hq3, hp.odd_of_ne_two hp2, hm, hmp, hlo, hhi⟩

lemma cassels_remainder_of_bounds (p q m : ℕ) (hq : 3 ≤ q) (hm : 2 ≤ m)
    (t : ℝ) (ht : |t| < 1)
    (hTaylor : |Real.rpow (1 + t) ((p : ℝ) / (q : ℝ)) -
        casselsTaylor p q m t| ≤
      |t| ^ (m + 1) / (((m : ℝ) + 1) * (1 - |t|) ^ 2))
    (hRoot : |casselsF p q t - Real.rpow (1 + t) ((p : ℝ) / (q : ℝ))| ≤
      |t| ^ (m + 1) / ((q : ℝ) * (1 - |t|) ^ 2)) :
    |casselsF p q t - casselsTaylor p q m t| ≤
      |t| ^ (m + 1) / (1 - |t|) ^ 2 := by
  let R : ℝ := |t| ^ (m + 1) / (1 - |t|) ^ 2
  have hR : 0 ≤ R := div_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hmR : (3 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (show 3 ≤ m + 1 by omega)
  have hRoot' : |casselsF p q t - Real.rpow (1 + t) ((p : ℝ) / (q : ℝ))| ≤ R / 3 := by
    apply hRoot.trans
    change _ ≤ (|t| ^ (m + 1) / (1 - |t|) ^ 2) / 3
    rw [div_div, mul_comm ((1 - |t|) ^ 2) 3]
    exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
      (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr ht)))
      (mul_le_mul_of_nonneg_right hqR (sq_nonneg _))
  have hTaylor' : |Real.rpow (1 + t) ((p : ℝ) / (q : ℝ)) - casselsTaylor p q m t| ≤ R / 3 := by
    apply hTaylor.trans
    change _ ≤ (|t| ^ (m + 1) / (1 - |t|) ^ 2) / 3
    rw [div_div, mul_comm ((1 - |t|) ^ 2) 3]
    exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
      (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr ht)))
      (mul_le_mul_of_nonneg_right hmR (sq_nonneg _))
  have htri := abs_sub_le (casselsF p q t)
    (Real.rpow (1 + t) ((p : ℝ) / (q : ℝ))) (casselsTaylor p q m t)
  change _ ≤ R
  linarith


end Catalan
end


-- Catalan.Cassels.RootCorrection
section
namespace Catalan

lemma cassels_rpow_sub_le {r L A B : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hL : 0 < L) (hA : L ≤ A) (hB : L ≤ B) :
    |Real.rpow B r - Real.rpow A r| ≤
      (r * Real.rpow L (r - 1)) * |B - A| := by
  have hd : ∀ x ∈ Set.Ici L,
      HasDerivWithinAt (fun x : ℝ => Real.rpow x r)
        (r * Real.rpow x (r - 1)) (Set.Ici L) x := by
    intro x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (hL.trans_le hx)))).hasDerivWithinAt
  have hb : ∀ x ∈ Set.Ici L,
      ‖r * Real.rpow x (r - 1)‖ ≤ r * Real.rpow L (r - 1) := by
    intro x hx
    simp only [Real.rpow_eq_pow]
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg hr0 (Real.rpow_nonneg (hL.le.trans hx) _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hL hx (sub_nonpos.mpr hr1)) hr0
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Ici L) hA hB

lemma cassels_root_inputs_lower (p : ℕ) (hpodd : Odd p)
    (t : ℝ) (ht : |t| ≤ (1 : ℝ) / 2) :
    0 < (1 - |t|) ^ p ∧
      (1 - |t|) ^ p ≤ (1 + t) ^ p ∧
      (1 - |t|) ^ p ≤ (1 + t) ^ p - t ^ p := by
  have hb : 0 < 1 - |t| := by linarith
  have hb1 : 1 - |t| ≤ 1 := by linarith [abs_nonneg t]
  have hba : 1 - |t| ≤ 1 + t := by linarith [neg_abs_le t]
  have hA : (1 - |t|) ^ p ≤ (1 + t) ^ p := pow_le_pow_left₀ hb.le hba p
  refine ⟨pow_pos hb p, hA, ?_⟩
  by_cases ht0 : 0 ≤ t
  · have hp0 : p ≠ 0 := by rcases hpodd with ⟨k, hk⟩; omega
    have hbin := pow_add_pow_le (x := (1 : ℝ)) (y := t) (n := p)
      zero_le_one ht0 hp0
    have hbp : (1 - |t|) ^ p ≤ 1 := pow_le_one₀ hb.le hb1
    simp only [one_pow] at hbin
    linarith
  · have htp : t ^ p ≤ 0 := hpodd.pow_nonpos (le_of_not_ge ht0)
    linarith

lemma cassels_power_absorption (p m : ℕ) (hmp : m + 1 ≤ p)
    (α u b : ℝ) (hu : 0 ≤ u) (hb : 0 < b) (hb1 : b ≤ 1) (hub : u ≤ b)
    (hlo : (m : ℝ) - 1 ≤ α) :
    u ^ p * Real.rpow b (α - (p : ℝ)) ≤ u ^ (m + 1) / b ^ 2 := by
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le hmp
  have hcast : (p : ℝ) = (m : ℝ) + 1 + (N : ℝ) := by exact_mod_cast hN
  calc
    u ^ p * b ^ (α - (p : ℝ)) =
        (u ^ (m + 1) * u ^ N) * b ^ (α - (p : ℝ)) := by
      rw [hN, pow_add]
    _ ≤ (u ^ (m + 1) * b ^ N) * b ^ (α - (p : ℝ)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hub N) (pow_nonneg hu _))
        (Real.rpow_nonneg hb.le _)
    _ = u ^ (m + 1) * b ^ (α - (m : ℝ) - 1) := by
      rw [mul_assoc, ← Real.rpow_natCast b N, ← Real.rpow_add hb]
      congr 2
      linarith
    _ ≤ u ^ (m + 1) * b ^ (-2 : ℝ) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith)) (pow_nonneg hu _)
    _ = u ^ (m + 1) / b ^ 2 := by
      rw [Real.rpow_neg hb.le, Real.rpow_ofNat]
      rfl

lemma cassels_root_correction_bound
    (p q m : ℕ) (hpodd : Odd p) (hq0 : 0 < q) (hmp : m + 1 ≤ p)
    (hlo : (m : ℝ) - 1 ≤ (p : ℝ) / (q : ℝ))
    (t : ℝ) (ht : |t| ≤ (1 : ℝ) / 2) :
    |casselsF p q t - Real.rpow (1 + t) ((p : ℝ) / (q : ℝ))| ≤
      |t| ^ (m + 1) / ((q : ℝ) * (1 - |t|) ^ 2) := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hr0 : 0 ≤ (1 : ℝ) / q := le_of_lt (one_div_pos.mpr hq)
  have hr1 : (1 : ℝ) / q ≤ 1 := (div_le_one hq).mpr hq1
  have hb : 0 < 1 - |t| := by linarith
  have ha : 0 < 1 + t := by linarith [neg_abs_le t]
  obtain ⟨hL, hA, hB⟩ := cassels_root_inputs_lower p hpodd t ht
  have hroot := cassels_rpow_sub_le hr0 hr1 hL hA hB
  have hAr : Real.rpow ((1 + t) ^ p) ((1 : ℝ) / q) =
      Real.rpow (1 + t) ((p : ℝ) / q) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    congr 1
    ring
  have hLr : Real.rpow ((1 - |t|) ^ p) ((1 : ℝ) / q - 1) =
      Real.rpow (1 - |t|) ((p : ℝ) / q - (p : ℝ)) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    congr 1
    ring
  have hdiff : |((1 + t) ^ p - t ^ p) - (1 + t) ^ p| = |t| ^ p := by
    rw [sub_sub_cancel_left, abs_neg, abs_pow]
  rw [hAr, hLr, hdiff] at hroot
  have habs := cassels_power_absorption p m hmp ((p : ℝ) / q) |t| (1 - |t|)
    (abs_nonneg t) hb (by linarith [abs_nonneg t]) (by linarith) hlo
  unfold casselsF
  calc
    |Real.rpow ((1 + t) ^ p - t ^ p) ((1 : ℝ) / q) -
        Real.rpow (1 + t) ((p : ℝ) / q)|
      ≤ ((1 : ℝ) / q * Real.rpow (1 - |t|) ((p : ℝ) / q - (p : ℝ))) * |t| ^ p := hroot
    _ = ((1 : ℝ) / q) *
        (|t| ^ p * Real.rpow (1 - |t|) ((p : ℝ) / q - (p : ℝ))) := by ring
    _ ≤ ((1 : ℝ) / q) * (|t| ^ (m + 1) / (1 - |t|) ^ 2) :=
      mul_le_mul_of_nonneg_left habs hr0
    _ = |t| ^ (m + 1) / ((q : ℝ) * (1 - |t|) ^ 2) := by
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring

end Catalan
end


-- Catalan.Cassels.TaylorBound
section
open scoped BigOperators Topology
open Set

namespace Catalan

lemma hasDerivAt_shifted_rpow_product (α : ℝ) (k : ℕ) (s : ℝ)
    (hs : 0 < 1 + s) :
    HasDerivAt
      (fun x : ℝ => (∏ i ∈ Finset.range k, (α - (i : ℝ))) *
        Real.rpow (1 + x) (α - (k : ℝ)))
      ((∏ i ∈ Finset.range (k + 1), (α - (i : ℝ))) *
        Real.rpow (1 + s) (α - ((k + 1 : ℕ) : ℝ))) s := by
  have h := (((hasDerivAt_id s).const_add 1).rpow_const
    (p := α - (k : ℝ)) (Or.inl (ne_of_gt hs))).const_mul
      (∏ i ∈ Finset.range k, (α - (i : ℝ)))
  simpa only [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one,
    sub_add_eq_sub_sub, Real.rpow_eq_pow, id_eq, one_mul, mul_assoc] using h

lemma iteratedDerivWithin_shifted_rpow (α : ℝ) (k : ℕ) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hpos : ∀ x ∈ S, 0 < 1 + x)
    (s : ℝ) (hs : s ∈ S) :
    iteratedDerivWithin k (fun x : ℝ => Real.rpow (1 + x) α) S s =
      (∏ i ∈ Finset.range k, (α - (i : ℝ))) *
        Real.rpow (1 + s) (α - (k : ℝ)) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ,
      derivWithin_congr (fun x hx => ih x hx) (ih s hs)]
    exact (hasDerivAt_shifted_rpow_product α k s (hpos s hs)).hasDerivWithinAt.derivWithin
      (hS s hs)

lemma contDiffOn_shifted_rpow (α : ℝ) (n : WithTop ℕ∞) (S : Set ℝ)
    (hpos : ∀ x ∈ S, 0 < 1 + x) :
    ContDiffOn ℝ n (fun x : ℝ => Real.rpow (1 + x) α) S := by
  exact (contDiffOn_const.add contDiffOn_id).rpow_const_of_ne
    (fun x hx => ne_of_gt (hpos x hx))

lemma taylorWithinEval_eq_casselsTaylor_of_coeff (p q m : ℕ)
    (hformula : ∀ k : ℕ, (casselsCoeff p q k : ℝ) =
      (∏ i ∈ Finset.range k, ((p : ℝ) / (q : ℝ) - (i : ℝ))) /
        (k.factorial : ℝ))
    (S : Set ℝ) (hS : UniqueDiffOn ℝ S)
    (hpos : ∀ x ∈ S, 0 < 1 + x) (hzero : (0 : ℝ) ∈ S) (t : ℝ) :
    taylorWithinEval (fun x : ℝ => Real.rpow (1 + x) ((p : ℝ) / (q : ℝ)))
      m S 0 t = casselsTaylor p q m t := by
  rw [taylor_within_apply, casselsTaylor]
  apply Finset.sum_congr rfl
  intro k hk
  rw [iteratedDerivWithin_shifted_rpow _ _ S hS hpos 0 hzero, hformula k]
  simp only [sub_zero, add_zero, Real.rpow_eq_pow, Real.one_rpow, mul_one, smul_eq_mul]
  ring

lemma cassels_rpow_le_inv_sq (x b γ : ℝ)
    (hb : 0 < b) (hb1 : b ≤ 1) (hbx : b ≤ x)
    (hglo : -2 ≤ γ) (hghi : γ ≤ 0) :
    Real.rpow x γ ≤ 1 / b ^ 2 := by
  calc
    Real.rpow x γ ≤ b ^ γ := Real.rpow_le_rpow_of_nonpos hb hbx hghi
    _ ≤ b ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hb hb1 hglo
    _ = 1 / b ^ 2 := by norm_num [Real.rpow_neg hb.le, one_div]

lemma cassels_power_taylor_bound_of_coeff
    (p q m : ℕ) (hq0 : 0 < q) (hm : 1 ≤ m)
    (hlo : (m : ℝ) - 1 ≤ (p : ℝ) / (q : ℝ))
    (hhi : (p : ℝ) / (q : ℝ) ≤ (m : ℝ))
    (hformula : ∀ k : ℕ, (casselsCoeff p q k : ℝ) =
      (∏ i ∈ Finset.range k, ((p : ℝ) / (q : ℝ) - (i : ℝ))) /
        (k.factorial : ℝ))
    (hcoeff : |(casselsCoeff p q (m + 1) : ℝ)| ≤ 1 / ((m : ℝ) + 1))
    (t : ℝ) (ht : |t| < 1) :
    |Real.rpow (1 + t) ((p : ℝ) / (q : ℝ)) - casselsTaylor p q m t| ≤
      |t| ^ (m + 1) / (((m : ℝ) + 1) * (1 - |t|) ^ 2) := by
  clear hq0
  by_cases ht0 : t = 0
  · subst t
    have htaylor0 : casselsTaylor p q m 0 = 1 := by
      rw [casselsTaylor, Finset.sum_eq_single 0]
      · simp [hformula 0]
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    simp [htaylor0]
  have h0t : (0 : ℝ) ≠ t := Ne.symm ht0
  have hb : 0 < 1 - |t| := sub_pos.mpr ht
  have hS : UniqueDiffOn ℝ (uIcc 0 t) := uniqueDiffOn_uIcc h0t
  have hlower : ∀ x ∈ uIcc (0 : ℝ) t, -|t| ≤ x := by
    intro x hx
    exact (le_min (neg_nonpos.mpr (abs_nonneg t)) (neg_abs_le t)).trans hx.1
  have hpos : ∀ x ∈ uIcc (0 : ℝ) t, 0 < 1 + x := by
    intro x hx
    have hxlo := hlower x hx
    linarith
  have hf : ContDiffOn ℝ (m + 1)
      (fun x : ℝ => Real.rpow (1 + x) ((p : ℝ) / (q : ℝ))) (uIcc 0 t) :=
    contDiffOn_shifted_rpow _ _ _ hpos
  have hd : DifferentiableOn ℝ
      (iteratedDerivWithin m
        (fun x : ℝ => Real.rpow (1 + x) ((p : ℝ) / (q : ℝ))) (uIcc 0 t))
      (uIcc 0 t) := by
    apply hf.differentiableOn_iteratedDerivWithin _ hS
    norm_cast
    omega
  obtain ⟨x, hx, hrem⟩ := taylor_mean_remainder_lagrange h0t hf.of_succ
    (hd.mono Ioo_subset_Icc_self)
  have hxS : x ∈ uIcc (0 : ℝ) t := ⟨hx.1.le, hx.2.le⟩
  rw [taylorWithinEval_eq_casselsTaylor_of_coeff p q m hformula _ hS hpos
    left_mem_uIcc t, iteratedDerivWithin_shifted_rpow _ _ _ hS hpos x hxS] at hrem
  simp only [sub_zero] at hrem
  have hrem' : Real.rpow (1 + t) ((p : ℝ) / (q : ℝ)) - casselsTaylor p q m t =
      (casselsCoeff p q (m + 1) : ℝ) *
        Real.rpow (1 + x) ((p : ℝ) / (q : ℝ) - ((m + 1 : ℕ) : ℝ)) *
        t ^ (m + 1) := by
    rw [hrem, hformula (m + 1)]
    ring
  have hrpow : Real.rpow (1 + x)
      ((p : ℝ) / (q : ℝ) - ((m + 1 : ℕ) : ℝ)) ≤ 1 / (1 - |t|) ^ 2 := by
    apply cassels_rpow_le_inv_sq _ _ _ hb
    · linarith [abs_nonneg t]
    · linarith [hlower x hxS]
    · push_cast
      linarith
    · push_cast
      linarith
  have hrpow0 : 0 ≤ Real.rpow (1 + x)
      ((p : ℝ) / (q : ℝ) - ((m + 1 : ℕ) : ℝ)) :=
    Real.rpow_nonneg (hpos x hxS).le _
  rw [hrem', abs_mul, abs_mul, abs_of_nonneg hrpow0, abs_pow]
  calc
    _ ≤ (1 / ((m : ℝ) + 1)) * (1 / (1 - |t|) ^ 2) * |t| ^ (m + 1) := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (abs_nonneg t) _)
      exact mul_le_mul hcoeff hrpow hrpow0 (by positivity)
    _ = |t| ^ (m + 1) / (((m : ℝ) + 1) * (1 - |t|) ^ 2) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

end Catalan
end


-- Catalan.Cassels.Remainder
section
open scoped BigOperators

namespace Catalan

lemma cassels_power_taylor_bound
    (p q m : ℕ) (hq0 : 0 < q) (hm : 1 ≤ m)
    (hlo : (m : ℝ) - 1 ≤ (p : ℝ) / (q : ℝ))
    (hhi : (p : ℝ) / (q : ℝ) ≤ (m : ℝ))
    (t : ℝ) (ht : |t| < 1) :
    |Real.rpow (1 + t) ((p : ℝ) / (q : ℝ)) - casselsTaylor p q m t| ≤
      |t| ^ (m + 1) / (((m : ℝ) + 1) * (1 - |t|) ^ 2) := by
  exact cassels_power_taylor_bound_of_coeff p q m hq0 hm hlo hhi
    (fun k => casselsCoeff_real_eq p q k hq0)
    (cassels_coeff_cutoff_bound p q m hq0 hm hlo hhi) t ht

lemma cassels_remainder_bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p)
    (t : ℝ) (ht : |t| ≤ (1 : ℝ) / 2) :
    |casselsF p q t - casselsTaylor p q (casselsIndex p q) t| ≤
      |t| ^ (casselsIndex p q + 1) / (1 - |t|) ^ 2 := by
  obtain ⟨hq3, hpodd, hm2, hmp, hlo, hhi⟩ :=
    cassels_index_bounds p q hp hq hp2 hq2 hqp
  have ht1 : |t| < 1 := lt_of_le_of_lt ht (by norm_num)
  exact cassels_remainder_of_bounds p q (casselsIndex p q) hq3 hm2 t ht1
    (cassels_power_taylor_bound p q (casselsIndex p q) hq.pos (by omega)
      hlo hhi.le t ht1)
    (cassels_root_correction_bound p q (casselsIndex p q) hpodd hq.pos
      hmp hlo t ht)


end Catalan
end


-- Catalan.Cassels.DenominatorDefs
section
open scoped BigOperators

namespace Catalan

def casselsNumProd (p q k : ℕ) : ℤ :=
  ∏ i ∈ Finset.range k, ((p : ℤ) - (i : ℤ) * (q : ℤ))

def casselsFactorialCore (q k : ℕ) : ℕ :=
  k.factorial / q ^ padicValNat q k.factorial

def casselsCoeffNum (p q k : ℕ) : ℤ :=
  casselsNumProd p q k / (casselsFactorialCore q k : ℤ)

end Catalan
end


-- Catalan.Cassels.CoefficientReconstruction
section
open scoped BigOperators

namespace Catalan

lemma casselsCoeff_eq_numProd (p q k : ℕ) :
    casselsCoeff p q k = (casselsNumProd p q k : ℚ) /
      ((q : ℚ) ^ k * (k.factorial : ℚ)) := by
  simp only [casselsCoeff, casselsNumProd, Int.cast_prod, Int.cast_sub,
    Int.cast_mul, Int.cast_natCast]

lemma cassels_coeff_eq_of_factorization (p q k u : ℕ) (B : ℤ)
    (hq : q ≠ 0) (hu : u ≠ 0)
    (hfac : k.factorial = q ^ padicValNat q k.factorial * u)
    (hnum : casselsNumProd p q k = (u : ℤ) * B) :
    casselsCoeff p q k = (B : ℚ) / (q : ℚ) ^ casselsDenExp q k := by
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have huQ : (u : ℚ) ≠ 0 := by exact_mod_cast hu
  have hfacQ : (k.factorial : ℚ) =
      (q : ℚ) ^ padicValNat q k.factorial * (u : ℚ) := by
    exact_mod_cast hfac
  have hnumQ : (casselsNumProd p q k : ℚ) = (u : ℚ) * (B : ℚ) := by
    exact_mod_cast hnum
  rw [casselsCoeff_eq_numProd, hnumQ, hfacQ, casselsDenExp, pow_add]
  field_simp


end Catalan
end


-- Catalan.Mihailescu.BoundsDefs
section
noncomputable section
namespace Catalan

def mihRadius (p q : ℕ) (ε : ℝ) : ℝ := (2 - ε) * q / (p - 1)

def mihThreshold (p : ℕ) (ε : ℝ) : ℝ :=
  (36 * 2 ^ (p - 1) / ((p - 1 : ℝ) ^ 2)) ^ (1 / ε)

end Catalan
end
end

