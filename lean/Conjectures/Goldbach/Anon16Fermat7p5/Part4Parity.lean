import Conjectures.Goldbach.Anon16Fermat7p5.Part2Reduction

/- Adapted from cavendish1026,
Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite,
Chunks 004, 038, 043, 044 and 045. The support calculations here will
be applied after changing the coordinate over the quintic root field. -/
namespace Fermat75.Descent
-- FaltMumfordNormEval
section
open Polynomial
noncomputable section
namespace DotFaltMumford
variable {K : Type*} [Field K]
theorem norm_sub_adjoinRoot_eq_eval (u : K[X]) (hu : u.Monic) (α : K) :
    Algebra.norm K (algebraMap K (AdjoinRoot u) α - AdjoinRoot.root u) = u.eval α := by
  classical
  let p := AdjoinRoot.powerBasis hu.ne_zero
  have hp : p.gen = AdjoinRoot.root u := rfl
  have hm : minpoly K p.gen = u := by
    rw [hp, AdjoinRoot.minpoly_root hu.ne_zero, hu.leadingCoeff, inv_one, C_1, mul_one]
  have hchar : (Algebra.leftMulMatrix p.basis p.gen).charpoly = u :=
    (charpoly_leftMulMatrix p).trans hm
  have hscalar :
      Algebra.leftMulMatrix p.basis (algebraMap K (AdjoinRoot u) α) =
        Matrix.scalar (Fin p.dim) α := by
    rw [(Algebra.leftMulMatrix p.basis).commutes]
    rfl
  calc
    _ = (Algebra.leftMulMatrix p.basis (algebraMap K (AdjoinRoot u) α -
        AdjoinRoot.root u)).det := Algebra.norm_eq_matrix_det p.basis _
    _ = (Matrix.scalar (Fin p.dim) α - Algebra.leftMulMatrix p.basis p.gen).det := by
      rw [map_sub,hscalar,hp]
    _ = (Algebra.leftMulMatrix p.basis p.gen).charpoly.eval α :=
      (Matrix.eval_charpoly _ _).symm
    _ = _ := congrArg (fun f : K[X] => f.eval α) hchar
end DotFaltMumford
end
end

-- FaltRelativePrimeNormProduct
section
open scoped BigOperators
namespace DotFaltMumford
noncomputable local instance fractionRingLiftForProofFaltRelativePrimeNormProduct {A K : Type*} [CommRing A] [Field K] [Algebra A K] [FaithfulSMul A K] : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
theorem relNorm_finite_prime_factorization
    {R S I : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
    [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
    (s : Finset I) (P : I → Ideal S) (p : I → Ideal R) (e : I → ℕ)
    (hP : ∀ i ∈ s, (P i).IsMaximal)
    (hp : ∀ i ∈ s, (p i).IsMaximal)
    (hlying : ∀ i ∈ s, (P i).LiesOver (p i)) :
    Ideal.relNorm R (∏ i ∈ s, P i ^ e i) =
      ∏ i ∈ s, p i ^ ((P i).inertiaDeg R * e i) := by
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  let : (P i).IsMaximal := hP i hi
  let : (p i).IsMaximal := hp i hi
  let : (P i).LiesOver (p i) := hlying i hi
  rw [map_pow, Ideal.relNorm_eq_pow_of_isMaximal (P i) (p i), pow_mul]
end DotFaltMumford
end

-- FaltSquareClasses
section
open scoped nonZeroDivisors
namespace DotFaltSquareClasses
variable {A B C : Type*} [CommGroup A] [CommGroup B] [CommGroup C]
def squarePrincipalImage (p : A →* B) : Set (A ⧸ (powMonoidHom (α := A) 2).range) :=
  QuotientGroup.mk' (powMonoidHom (α := A) 2).range '' {x | ∃ I : B, p x = I ^ 2}
theorem finite_squarePrincipalImage [Finite C] (p : A →* B) (cl : B →* C)
    (hcl : ∀ I : B, cl I = 1 → ∃ t : A, p t = I)
    {U : Type*} [Finite U] (u : U → A)
    (hu : ∀ x, p x = 1 → ∃ i : U, ∃ t : A, x = u i * t ^ 2) :
    (squarePrincipalImage p).Finite := by
  classical
  let P := {z : A × B // p z.1 = z.2 ^ 2}
  let label : P → C := fun z => cl z.1.2
  let L := Set.range label
  have hex (c : L) : ∃ z : P, label z = c.1 := c.2
  choose rep hrep using hex
  let q := QuotientGroup.mk' (powMonoidHom (α := A) 2).range
  let out : L × U → A ⧸ (powMonoidHom (α := A) 2).range :=
    fun z => q ((rep z.1).1.1 * u z.2)
  refine (Set.finite_range out).subset ?_
  rintro _ ⟨x, ⟨I, hx⟩, rfl⟩
  change q x ∈ Set.range out
  let c : L := ⟨cl I, ⟨⟨(x, I), hx⟩, rfl⟩⟩
  let y : A := (rep c).1.1
  let J : B := (rep c).1.2
  have hy : p y = J ^ 2 := (rep c).2
  have hc : cl J = cl I := hrep c
  have hone : cl (I / J) = 1 := by rw [map_div, hc, div_self']
  obtain ⟨t, ht⟩ := hcl _ hone
  have ht' : p t ^ 2 * p y = p x := by
    rw [ht, hy, hx, ← mul_pow]
    simp
  have hz : p (x / (t ^ 2 * y)) = 1 := by
    rw [map_div, map_mul, map_pow, ht', div_self']
  obtain ⟨i, w, hw⟩ := hu _ hz
  have hfinal : x = (y * u i) * (t * w) ^ 2 := by
    calc
      x = x / (t ^ 2 * y) * (t ^ 2 * y) := by simp
      _ = (y * u i) * (t * w) ^ 2 := by rw [hw, mul_pow]; ac_rfl
  refine ⟨(c, i), ?_⟩
  change q (y * u i) = q x
  have hsq : q ((t * w) ^ 2) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨t * w, rfl⟩
  simpa only [map_mul, hsq, mul_one] using congrArg q hfinal.symm
theorem finite_fractional_ideal_squareclasses (R : Type*) [CommRing R] [IsDomain R]
    [Finite (ClassGroup R)] {U : Type*} [Finite U] (u : U → (FractionRing R)ˣ)
    (hu : ∀ x, toPrincipalIdeal R (FractionRing R) x = 1 →
      ∃ i : U, ∃ t : (FractionRing R)ˣ, x = u i * t ^ 2) :
    (squarePrincipalImage (toPrincipalIdeal R (FractionRing R))).Finite := by
  refine finite_squarePrincipalImage _ (ClassGroup.mk (FractionRing R)) ?_ u hu
  intro I hI
  have e : ClassGroup.mk (FractionRing R) 1 = ClassGroup.mk (FractionRing R) I := by
    rw [map_one, hI]
  obtain ⟨t, ht⟩ := ClassGroup.mk_eq_mk.mp e
  exact ⟨t, by simpa using ht⟩
theorem fractional_ideal_isSquare_of_even (R : Type*) [CommRing R] [IsDedekindDomain R]
    (I : (FractionalIdeal R⁰ (FractionRing R))ˣ)
    (hEven : ∀ v : IsDedekindDomain.HeightOneSpectrum R,
      Even (FractionalIdeal.count (FractionRing R) v I.val)) :
    ∃ J : (FractionalIdeal R⁰ (FractionRing R))ˣ, I = J ^ 2 := by
  classical
  let f (v : IsDedekindDomain.HeightOneSpectrum R) : FractionalIdeal R⁰ (FractionRing R) :=
    (v.asIdeal : FractionalIdeal R⁰ (FractionRing R)) ^
      ((FractionalIdeal.count (FractionRing R) v I.val) / 2)
  have hn (v : IsDedekindDomain.HeightOneSpectrum R) : f v ≠ 0 :=
    zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)
  have hf : Function.HasFiniteMulSupport f := by
    change {v | ¬ f v = 1}.Finite
    rw [← Filter.eventually_cofinite]
    filter_upwards [FractionalIdeal.finite_factors I.val] with v hv
    simp [f, hv]
  let J := Units.mk0 (∏ᶠ v, f v) (finprod_ne_zero hn)
  refine ⟨J, Units.ext ?_⟩
  change I.val = (∏ᶠ v, f v) ^ 2
  rw [finprod_pow hf, ← FractionalIdeal.finprod_heightOneSpectrum_factorization' (FractionRing R) I.ne_zero]
  refine finprod_congr (fun v => ?_)
  dsimp [f]
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  obtain ⟨k, hk⟩ := hEven v
  omega
end DotFaltSquareClasses
end

-- FaltSquareClassUnits
section
open scoped nonZeroDivisors
namespace DotFaltSquareClasses
theorem trivial_principal_from_unit (R : Type*) [CommRing R] [IsDomain R]
    (x : (FractionRing R)ˣ) (hx : toPrincipalIdeal R (FractionRing R) x = 1) :
    ∃ a : Rˣ, Units.map (algebraMap R (FractionRing R)).toMonoidHom a = x := by
  have lift (z : (FractionRing R)ˣ) (hz : toPrincipalIdeal R (FractionRing R) z = 1) :
      ∃ a : R, algebraMap R (FractionRing R) a = (z : FractionRing R) := by
    apply (FractionalIdeal.mem_one_iff R⁰).mp
    have eq := congrArg Units.val hz
    rw [coe_toPrincipalIdeal, Units.val_one] at eq
    rw [← eq]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨a, ha⟩ := lift x hx
  obtain ⟨b, hb⟩ := lift x⁻¹ (by rw [map_inv, hx, inv_one])
  have hab : a * b = 1 := (IsFractionRing.injective R (FractionRing R)) <| by
    rw [map_mul, ha, hb, map_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  refine ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, Units.ext ha⟩
theorem finite_squareclasses_of_units_fg (R : Type*) [CommRing R] [IsDomain R]
    [Finite (ClassGroup R)] [Group.FG Rˣ] :
    (squarePrincipalImage (toPrincipalIdeal R (FractionRing R))).Finite := by
  classical
  let S := (powMonoidHom (α := Rˣ) 2).range
  let Q := Rˣ ⧸ S
  have : Finite Q := Subgroup.finiteIndex_iff_finite_quotient.mp
    (Subgroup.finiteIndex_range_powMonoidHom_of_fg Rˣ (n := 2) (by decide))
  have hsurj (q : Q) : ∃ z : Rˣ, (z : Q) = q := QuotientGroup.mk_surjective q
  choose rep hr using hsurj
  let f := Units.map (algebraMap R (FractionRing R)).toMonoidHom
  refine finite_fractional_ideal_squareclasses R (f ∘ rep) ?_
  intro x hx
  obtain ⟨a, ha⟩ := trivial_principal_from_unit R x hx
  let q : Q := (a : Q)
  have h : ((a / rep q : Rˣ) : Q) = 1 := by
    rw [QuotientGroup.mk_div, hr, div_self']
  obtain ⟨v, hv⟩ := (QuotientGroup.eq_one_iff _).mp h
  refine ⟨q, f v, ?_⟩
  change v ^ 2 = a / rep q at hv
  rw [← ha, Function.comp_apply, ← map_pow, ← map_mul, hv]
  congr 1
  exact (mul_div_cancel (rep q) a).symm
end DotFaltSquareClasses
end

-- FaltSquareClassFiniteS
section
open scoped nonZeroDivisors
namespace DotFaltSquareClasses
variable {G V T : Type*} [Group G] [Group T]
theorem finite_supported_classes [Finite T] (v : V → G →* T) (S : Set V)
    (hS : S.Finite) (h0 : Set.Finite {x : G | ∀ w, v w x = 1}) :
    Set.Finite {x : G | ∀ w ∉ S, v w x = 1} := by
  have : Finite S := hS
  let H : Subgroup G := {
    carrier := {x | ∀ w ∉ S, v w x = 1}
    one_mem' := fun w _ => map_one _
    mul_mem' := fun ha hb w hw => by rw [map_mul, ha w hw, hb w hw, one_mul]
    inv_mem' := fun ha w hw => by rw [map_inv, ha w hw, inv_one] }
  let r : H →* (S → T) := {
    toFun x w := v w x
    map_one' := funext fun w => map_one _
    map_mul' a b := funext fun w => map_mul _ _ _ }
  have hker : Finite r.ker := by
    have : Finite {x : G | ∀ w, v w x = 1} := h0
    refine Finite.of_injective (f := fun k : r.ker =>
      (⟨(k.val : G), fun w => ?_⟩ : {x : G | ∀ w, v w x = 1})) ?_
    · by_cases hw : w ∈ S
      · exact congrFun k.property ⟨w, hw⟩
      · exact k.val.property w hw
    · intro a b hab
      have e : (a.val : G) = (b.val : G) := congrArg (fun x : {x : G | ∀ w, v w x = 1} => x.val) hab
      exact Subtype.ext (Subtype.ext e)
  exact (r.finite_iff_finite_ker_range.mpr ⟨hker, inferInstance⟩ : Finite H)
section Arithmetic
variable (R : Type*) [CommRing R] [IsDedekindDomain R]
abbrev SquareQ := (FractionRing R)ˣ ⧸ (powMonoidHom (α := (FractionRing R)ˣ) 2).range
noncomputable def countParity (w : IsDedekindDomain.HeightOneSpectrum R) :
    (FractionRing R)ˣ →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd
    ((FractionalIdeal.count (FractionRing R) w (toPrincipalIdeal R (FractionRing R) x).val : ℤ) : ZMod 2)
  map_one' := by simp [FractionalIdeal.count_one]
  map_mul' a b := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
    rw [map_mul, Units.val_mul, FractionalIdeal.count_mul (FractionRing R) w
      (toPrincipalIdeal R (FractionRing R) a).ne_zero
      (toPrincipalIdeal R (FractionRing R) b).ne_zero, Int.cast_add]
    rfl
private theorem countParity_sq (w : IsDedekindDomain.HeightOneSpectrum R)
    (x : (FractionRing R)ˣ) : countParity R w (x ^ 2) = 1 := by
  change Multiplicative.ofAdd
    ((FractionalIdeal.count (FractionRing R) w
      (toPrincipalIdeal R (FractionRing R) (x ^ 2)).val : ℤ) : ZMod 2) =
    Multiplicative.ofAdd (0 : ZMod 2)
  apply congrArg (Multiplicative.ofAdd : ZMod 2 → Multiplicative (ZMod 2))
  rw [map_pow, Units.val_pow_eq_pow_val, FractionalIdeal.count_pow, Int.cast_mul]
  have h2 : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
  change (2 : ZMod 2) * _ = 0
  rw [h2, zero_mul]
noncomputable def parity (w : IsDedekindDomain.HeightOneSpectrum R) :
    SquareQ R →* Multiplicative (ZMod 2) :=
  QuotientGroup.lift (powMonoidHom (α := (FractionRing R)ˣ) 2).range (countParity R w)
    (fun z hz => by
      obtain ⟨x, hx⟩ := hz
      change x ^ 2 = z at hx
      change countParity R w z = 1
      rw [← hx]
      exact countParity_sq R w x)
theorem finite_arithmetic_parity_classes [Finite (ClassGroup R)] [Group.FG Rˣ]
    (S : Set (IsDedekindDomain.HeightOneSpectrum R)) (hS : S.Finite) :
    Set.Finite {q : SquareQ R | ∀ w ∉ S, parity R w q = 1} := by
  apply finite_supported_classes (parity R) S hS
  refine (finite_squareclasses_of_units_fg R).subset ?_
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨x, fractional_ideal_isSquare_of_even R _ (fun w => ?_), rfl⟩
  have h : parity R w (x : SquareQ R) = 1 := hq w
  rw [parity, QuotientGroup.lift_mk] at h
  change ((FractionalIdeal.count (FractionRing R) w (toPrincipalIdeal R (FractionRing R) x).val : ℤ) : ZMod 2) = 0 at h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
  exact ⟨k, hk.trans (two_mul k)⟩
end Arithmetic
end DotFaltSquareClasses
end

-- FaltPointwiseFractionalCountDraft
section
open scoped nonZeroDivisors
namespace DotFaltPointwiseDescent
open FractionalIdeal IsDedekindDomain
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
noncomputable def fieldOrder (v : HeightOneSpectrum R) (a : FractionRing R) : ℤ :=
  FractionalIdeal.count (FractionRing R) v (spanSingleton R⁰ a)
theorem fieldOrder_mul (v : HeightOneSpectrum R) (a b : FractionRing R)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    fieldOrder v (a*b) = fieldOrder v a + fieldOrder v b := by
  unfold fieldOrder
  rw [map_mul, FractionalIdeal.count_mul _ _ (spanSingleton_ne_zero_iff.mpr ha)
    (spanSingleton_ne_zero_iff.mpr hb)]

end DotFaltPointwiseDescent
end
-- FaltRationalMumfordSupportParityDraft
section
open scoped BigOperators
namespace DotFaltMumford
theorem nonintegral_support_difference_even
    {F : Type*} [Field F] (ν : F → ℤ)
    (νzero : ν 0 = 0) (νneg : ∀ a, ν (-a) = ν a)
    (νpow : ∀ a (n : ℕ), ν (a^n) = (n:ℤ)*ν a)
    (νadd : ∀ a b, a ≠ 0 → b ≠ 0 → ν a < ν b → ν (a+b) = ν a)
    (d : ℕ) (hd : Odd d) (c α β γ : F)
    (hc : 0 ≤ ν c) (hα : 0 ≤ ν α) (hβ : ν β < 0)
    (h : γ^2=β^d+c) :
    Even (ν (α-β)) := by
  have hd0 : 0 < d := by
    obtain ⟨n,hn⟩ := hd
    omega
  have hβ0 : β ≠ 0 := by
    intro e
    rw [e,νzero] at hβ
    exact (lt_irrefl _ hβ)
  have hpowneg : ν (β^d) < 0 := by
    rw [νpow]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hd0) hβ
  have hval : ν (β^d+c) = ν (β^d) := by
    by_cases hc0 : c = 0
    · simp only [hc0,add_zero]
    · exact νadd _ _ (pow_ne_zero _ hβ0) hc0 (hpowneg.trans_le hc)
  have hdeq := congrArg ν h
  rw [hval,νpow,νpow] at hdeq
  norm_num at hdeq
  have hdif : ν (α-β) = ν β := by
    by_cases ha0 : α = 0
    · rw [ha0,zero_sub,νneg]
    · rw [show α-β = -β+α by ring, νadd _ _ (neg_ne_zero.mpr hβ0) ha0
        (by rw [νneg]; exact hβ.trans_le hα), νneg]
  rw [hdif]
  obtain ⟨n,hn⟩ := hd
  have hdn : (d:ℤ) = 2*(n:ℤ)+1 := by exact_mod_cast hn
  refine ⟨ν γ-(n:ℤ)*ν β,?_⟩
  rw [hdn,add_mul,mul_assoc,one_mul] at hdeq
  omega
theorem even_inertia_sum {I : Type*} (s : Finset I) (r w : I → ℤ)
    (h : ∀ i ∈ s, Even (r i)) : Even (∑ i ∈ s, w i*r i) := by
  classical
  let a : I → ℤ := fun i => if hi : i ∈ s then Classical.choose (h i hi) else 0
  refine ⟨∑ i ∈ s, w i*a i,?_⟩
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have ha : r i = a i + a i := by
    simpa only [a, dite_eq_left hi] using Classical.choose_spec (h i hi)
  rw [ha,mul_add]
end DotFaltMumford
end

-- FaltRelativeNormOrderParity
section
open scoped nonZeroDivisors BigOperators Classical
open IsDedekindDomain DotFaltPointwiseDescent
namespace DotFaltMumford
noncomputable local instance fractionRingLiftForProofFaltRelativeNormOrderParity {A K : Type*} [CommRing A] [Field K] [Algebra A K] [FaithfulSMul A K] : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
theorem count_prime_ideal_product
    {R I : Type*} [CommRing R] [IsDedekindDomain R]
    (p : HeightOneSpectrum R) (s : Finset I) (q : I → HeightOneSpectrum R)
    (n : I → ℕ) :
    FractionalIdeal.count (FractionRing R) p
        (↑(∏ i ∈ s, (q i).asIdeal ^ n i) : FractionalIdeal R⁰ (FractionRing R)) =
      ∑ i ∈ s, if q i = p then (n i : ℤ) else 0 := by
  classical
  let k : Ideal R →+* FractionalIdeal R⁰ (FractionRing R) :=
    FractionalIdeal.coeIdealHom R⁰ (FractionRing R)
  change FractionalIdeal.count (FractionRing R) p
      (k (∏ i ∈ s, (q i).asIdeal ^ n i)) = _
  rw [map_prod]
  rw [FractionalIdeal.count_prod]
  · apply Finset.sum_congr rfl
    intro i _
    rw [map_pow, FractionalIdeal.count_pow]
    change (n i : ℤ)*FractionalIdeal.count (FractionRing R) p
      (↑(q i).asIdeal : FractionalIdeal R⁰ (FractionRing R)) = _
    rw [FractionalIdeal.count_maximal]
    split_ifs <;> simp
  · intro i _
    rw [map_pow]
    exact pow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr (q i).ne_bot)
section Relative
variable {R S : Type*}
    [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
    [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
omit [Algebra.IsSeparable (FractionRing R) (FractionRing S)] in
theorem relative_intNorm_ne_zero (a : S) (ha : a ≠ 0) :
    Algebra.intNorm R S a ≠ 0 := by
  intro h
  have he : Ideal.relNorm R (Ideal.span {a} : Ideal S) = ⊥ := by
    rw [Ideal.relNorm_singleton,h,Ideal.span_singleton_zero]
  exact ha (Ideal.span_singleton_eq_bot.mp (Ideal.relNorm_eq_bot_iff.mp he))
theorem fieldOrder_intNorm_of_prime_factors {I : Type*}
    (v : HeightOneSpectrum R) (s : Finset I)
    (P : I → HeightOneSpectrum S) (p : I → HeightOneSpectrum R)
    (e : I → ℕ) (a : S)
    (hP : ∀ i ∈ s, (P i).asIdeal.IsMaximal)
    (hp : ∀ i ∈ s, (p i).asIdeal.IsMaximal)
    (hlying : ∀ i ∈ s, (P i).asIdeal.LiesOver (p i).asIdeal)
    (hfactor : (Ideal.span {a} : Ideal S) = ∏ i ∈ s, (P i).asIdeal ^ e i) :
    fieldOrder v (algebraMap R (FractionRing R) (Algebra.intNorm R S a)) =
      ∑ i ∈ s, if p i = v then (((P i).asIdeal.inertiaDeg R * e i : ℕ) : ℤ) else 0 := by
  classical
  unfold fieldOrder
  rw [← FractionalIdeal.coeIdeal_span_singleton, ← Ideal.relNorm_singleton (R := R), hfactor]
  rw [relNorm_finite_prime_factorization s (fun i => (P i).asIdeal)
    (fun i => (p i).asIdeal) e hP hp hlying]
  exact count_prime_ideal_product v s p (fun i => (P i).asIdeal.inertiaDeg R * e i)
theorem fieldOrder_intNorm_ratio_even_of_prime_factors {I : Type*}
    (v : HeightOneSpectrum R) (s : Finset I)
    (P : I → HeightOneSpectrum S) (p : I → HeightOneSpectrum R)
    (e f : I → ℕ) (a b : S)
    (hP : ∀ i ∈ s, (P i).asIdeal.IsMaximal)
    (hp : ∀ i ∈ s, (p i).asIdeal.IsMaximal)
    (hlying : ∀ i ∈ s, (P i).asIdeal.LiesOver (p i).asIdeal)
    (hfa : (Ideal.span {a} : Ideal S) = ∏ i ∈ s, (P i).asIdeal ^ e i)
    (hfb : (Ideal.span {b} : Ideal S) = ∏ i ∈ s, (P i).asIdeal ^ f i)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hpar : ∀ i ∈ s, p i = v → Even ((e i:ℤ)-(f i:ℤ))) :
    Even (fieldOrder v (algebraMap R (FractionRing R) (Algebra.intNorm R S a) /
      algebraMap R (FractionRing R) (Algebra.intNorm R S b))) := by
  classical
  let A := algebraMap R (FractionRing R) (Algebra.intNorm R S a)
  let B := algebraMap R (FractionRing R) (Algebra.intNorm R S b)
  have hnA : Algebra.intNorm R S a ≠ 0 := relative_intNorm_ne_zero a ha
  have hnB : Algebra.intNorm R S b ≠ 0 := relative_intNorm_ne_zero b hb
  have hA : A ≠ 0 := fun h => hnA (IsFractionRing.injective R (FractionRing R)
    (h.trans (map_zero (algebraMap R (FractionRing R))).symm))
  have hB : B ≠ 0 := fun h => hnB (IsFractionRing.injective R (FractionRing R)
    (h.trans (map_zero (algebraMap R (FractionRing R))).symm))
  have hd := fieldOrder_mul v (A/B) B (div_ne_zero hA hB) hB
  rw [div_mul_cancel₀ _ hB] at hd
  have he : fieldOrder v (A/B) = fieldOrder v A-fieldOrder v B := by omega
  change Even (fieldOrder v (A/B))
  rw [he, fieldOrder_intNorm_of_prime_factors v s P p e a hP hp hlying hfa,
    fieldOrder_intNorm_of_prime_factors v s P p f b hP hp hlying hfb, ← Finset.sum_sub_distrib]
  have hsum :
      (∑ i ∈ s, ((if p i = v then (((P i).asIdeal.inertiaDeg R * e i : ℕ) : ℤ) else 0) -
        (if p i = v then (((P i).asIdeal.inertiaDeg R * f i : ℕ) : ℤ) else 0))) =
      ∑ i ∈ s, (if p i = v then ((P i).asIdeal.inertiaDeg R : ℤ) else 0) *
        (if p i = v then ((e i:ℤ)-(f i:ℤ)) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : p i = v <;> simp [h, mul_sub]
  rw [hsum]
  apply even_inertia_sum
  intro i hi
  split_ifs with h
  · exact hpar i hi h
  · exact ⟨0,by simp⟩
end Relative
end DotFaltMumford
end

-- FaltCanonicalRelativeNormParity
section
open scoped nonZeroDivisors BigOperators
open IsDedekindDomain DotFaltPointwiseDescent Function
namespace DotFaltMumford
noncomputable local instance fractionRingLiftForProofFaltCanonicalRelativeNormParity {A K : Type*} [CommRing A] [Field K] [Algebra A K] [FaithfulSMul A K] : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
noncomputable def integralPrimeExponent {S : Type*} [CommRing S] [IsDedekindDomain S]
    (P : HeightOneSpectrum S) (a : S) : ℕ :=
  (Associates.mk P.asIdeal).count (Associates.mk (Ideal.span {a})).factors
private theorem principalIdeal_ne_zero {S : Type*} [CommRing S]
    (a : S) (ha : a ≠ 0) : (Ideal.span {a} : Ideal S) ≠ 0 := by
  intro h
  have hh : a ∈ (Ideal.span {a} : Ideal S) := Ideal.mem_span_singleton_self a
  rw [h] at hh
  exact ha (by simpa using hh)
theorem fieldOrder_integral_ratio_eq_exponent_sub
    {S : Type*} [CommRing S] [IsDedekindDomain S] (P : HeightOneSpectrum S)
    (a b : S) (ha : a ≠ 0) (hb : b ≠ 0) :
    fieldOrder P (algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) b) =
      (integralPrimeExponent P a : ℤ) - (integralPrimeExponent P b : ℤ) := by
  let A := algebraMap S (FractionRing S) a
  let B := algebraMap S (FractionRing S) b
  have hA : A ≠ 0 := fun h => ha (IsFractionRing.injective S (FractionRing S)
    (h.trans (map_zero (algebraMap S (FractionRing S))).symm))
  have hB : B ≠ 0 := fun h => hb (IsFractionRing.injective S (FractionRing S)
    (h.trans (map_zero (algebraMap S (FractionRing S))).symm))
  have hh := fieldOrder_mul P (A/B) B (div_ne_zero hA hB) hB
  rw [div_mul_cancel₀ _ hB] at hh
  have hcnt (r : S) (hr : r ≠ 0) :
      fieldOrder P (algebraMap S (FractionRing S) r) = integralPrimeExponent P r := by
    unfold fieldOrder integralPrimeExponent
    rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coeIdeal _ _ (principalIdeal_ne_zero r hr)]
  change fieldOrder P (A/B) = _
  rw [show fieldOrder P (A/B) = fieldOrder P A-fieldOrder P B by omega]
  rw [hcnt a ha,hcnt b hb]
theorem exists_common_integral_prime_factors
    {S : Type*} [CommRing S] [IsDedekindDomain S] (a b : S) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ s : Finset (HeightOneSpectrum S),
      (Ideal.span {a} : Ideal S) = ∏ P ∈ s, P.asIdeal ^ integralPrimeExponent P a ∧
      (Ideal.span {b} : Ideal S) = ∏ P ∈ s, P.asIdeal ^ integralPrimeExponent P b := by
  classical
  let A : Ideal S := Ideal.span {a}
  let B : Ideal S := Ideal.span {b}
  have hA : A ≠ 0 := principalIdeal_ne_zero a ha
  have hB : B ≠ 0 := principalIdeal_ne_zero b hb
  have hfA := Ideal.hasFiniteMulSupport hA
  have hfB := Ideal.hasFiniteMulSupport hB
  let s := hfA.toFinset ∪ hfB.toFinset
  have hsA : mulSupport (fun P : HeightOneSpectrum S => P.maxPowDividing A) ⊆ ↑s := by
    intro P hP
    exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset hfA).mpr hP)
  have hsB : mulSupport (fun P : HeightOneSpectrum S => P.maxPowDividing B) ⊆ ↑s := by
    intro P hP
    exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset hfB).mpr hP)
  refine ⟨s,?_,?_⟩
  · have h := Ideal.finprod_heightOneSpectrum_factorization hA
    rw [finprod_eq_prod_of_mulSupport_subset _ hsA] at h
    exact h.symm
  · have h := Ideal.finprod_heightOneSpectrum_factorization hB
    rw [finprod_eq_prod_of_mulSupport_subset _ hsB] at h
    exact h.symm
theorem fieldOrder_norm_ratio_even
    {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
    [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
    (v : HeightOneSpectrum R) (p : HeightOneSpectrum S → HeightOneSpectrum R)
    (hP : ∀ P : HeightOneSpectrum S, P.asIdeal.IsMaximal) (hp : ∀ P : HeightOneSpectrum S, (p P).asIdeal.IsMaximal)
    (hlying : ∀ P : HeightOneSpectrum S, P.asIdeal.LiesOver (p P).asIdeal)
    (a b : S) (ha : a ≠ 0) (hb : b ≠ 0)
    (hpar : ∀ P, p P = v → Even (fieldOrder P
      (algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) b))) :
    Even (fieldOrder v (algebraMap R (FractionRing R) (Algebra.intNorm R S a) /
      algebraMap R (FractionRing R) (Algebra.intNorm R S b))) := by
  obtain ⟨s,hfa,hfb⟩ := exists_common_integral_prime_factors a b ha hb
  have h := fieldOrder_intNorm_ratio_even_of_prime_factors v s id p
    (fun P => integralPrimeExponent P a) (fun P => integralPrimeExponent P b)
    a b (fun P _ => hP P) (fun P _ => hp P) (fun P _ => hlying P) hfa hfb ha hb
    (fun P _ hPv => by rw [← fieldOrder_integral_ratio_eq_exponent_sub P a b ha hb]; exact hpar P hPv)
  exact h
end DotFaltMumford
end

-- FaltAmbientRelativeNormParity
section
open scoped nonZeroDivisors
open IsDedekindDomain DotFaltPointwiseDescent
namespace DotFaltMumford
noncomputable local instance fractionRingLiftForProofFaltAmbientRelativeNormParity {A K : Type*} [CommRing A] [Field K] [Algebra A K] [FaithfulSMul A K] : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
section Under
variable {R S : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra.IsIntegral R S]
def contractHeightOne (P : HeightOneSpectrum S) : HeightOneSpectrum R :=
  ⟨P.asIdeal.under R,
    P.isPrime.comap (algebraMap R S),
    Ideal.IsIntegral.under_ne_bot R P.ne_bot⟩
theorem contractHeightOne_liesOver (P : HeightOneSpectrum S) :
    P.asIdeal.LiesOver (contractHeightOne (R := R) P).asIdeal := by
  exact (Ideal.liesOver_iff _ _).mpr rfl
theorem contractHeightOne_isMaximal (P : HeightOneSpectrum S) :
    (contractHeightOne (R := R) P).asIdeal.IsMaximal := by
  let : P.asIdeal.IsMaximal := P.isPrime.isMaximal P.ne_bot
  exact Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) P.asIdeal
end Under
section Ambient
variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable def ambientFieldOrder (P : HeightOneSpectrum R) (x : K) : ℤ :=
  FractionalIdeal.count K P (FractionalIdeal.spanSingleton R⁰ x)
theorem ambientFieldOrder_integral_ratio
    (P : HeightOneSpectrum R) (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    ambientFieldOrder P (algebraMap R K a / algebraMap R K b) =
      (integralPrimeExponent P a : ℤ) - integralPrimeExponent P b := by
  let A := algebraMap R K a
  let B := algebraMap R K b
  have hA : A ≠ 0 := fun h => ha (IsFractionRing.injective R K
    (h.trans (map_zero (algebraMap R K)).symm))
  have hB : B ≠ 0 := fun h => hb (IsFractionRing.injective R K
    (h.trans (map_zero (algebraMap R K)).symm))
  have hm (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
      ambientFieldOrder P (x*y) = ambientFieldOrder P x + ambientFieldOrder P y := by
    unfold ambientFieldOrder
    rw [map_mul, FractionalIdeal.count_mul _ _
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx)
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy)]
  have hh := hm (A/B) B (div_ne_zero hA hB) hB
  rw [div_mul_cancel₀ _ hB] at hh
  have hcnt (r : R) (hr : r ≠ 0) :
      ambientFieldOrder P (algebraMap R K r) = integralPrimeExponent P r := by
    have hI : (Ideal.span {r} : Ideal R) ≠ 0 := by
      intro h
      have hh : r ∈ (Ideal.span {r} : Ideal R) := Ideal.mem_span_singleton_self r
      rw [h] at hh
      exact hr (by simpa using hh)
    unfold ambientFieldOrder integralPrimeExponent
    rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coeIdeal _ _ hI]
  change ambientFieldOrder P (A/B) = _
  have h := show ambientFieldOrder P (A/B) = ambientFieldOrder P A-ambientFieldOrder P B by omega
  exact h.trans (congrArg₂ (· - ·) (hcnt a ha) (hcnt b hb))
end Ambient
section Tower
variable {R S K L : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S]
    [Module.IsTorsionFree R S] [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
    [Field K] [Field L] [Algebra R K] [Algebra S L] [IsFractionRing R K] [IsFractionRing S L]
    [Algebra K L] [Algebra R L] [IsScalarTower R S L] [IsScalarTower R K L]
    [IsIntegralClosure S R L] [FiniteDimensional K L]
theorem ambientFieldOrder_norm_ratio_even (v : HeightOneSpectrum R)
    (a b : S) (ha : a ≠ 0) (hb : b ≠ 0)
    (hpar : ∀ P : HeightOneSpectrum S, contractHeightOne (R := R) P = v →
      Even (ambientFieldOrder P (algebraMap S L a / algebraMap S L b))) :
    Even (ambientFieldOrder v (Algebra.norm K (algebraMap S L a / algebraMap S L b))) := by
  let p : HeightOneSpectrum S → HeightOneSpectrum R := contractHeightOne
  have hpar' (P : HeightOneSpectrum S) (hP : p P = v) :
      Even (fieldOrder P (algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) b)) := by
    rw [fieldOrder_integral_ratio_eq_exponent_sub P a b ha hb,
      ← ambientFieldOrder_integral_ratio (K := L) P a b ha hb]
    exact hpar P hP
  have h := fieldOrder_norm_ratio_even v p (fun P => P.isPrime.isMaximal P.ne_bot)
    (fun P => contractHeightOne_isMaximal (R := R) P)
    (fun P => contractHeightOne_liesOver (R := R) P) a b ha hb hpar'
  have ha' : Algebra.intNorm R S a ≠ 0 := relative_intNorm_ne_zero a ha
  have hb' : Algebra.intNorm R S b ≠ 0 := relative_intNorm_ne_zero b hb
  rw [fieldOrder_integral_ratio_eq_exponent_sub _ _ _ ha' hb'] at h
  let A := algebraMap S L a
  let B := algebraMap S L b
  have hB : B ≠ 0 := fun hz => hb (IsFractionRing.injective S L
    (hz.trans (map_zero (algebraMap S L)).symm))
  have hn (r : S) : Algebra.norm K (algebraMap S L r) =
      algebraMap R K (Algebra.intNorm R S r) := by
    rw [Algebra.algebraMap_intNorm (L := L)]
  have hNB : Algebra.norm K B ≠ 0 := by
    change Algebra.norm K (algebraMap S L b) ≠ 0
    rw [hn]
    exact fun hz => hb' (IsFractionRing.injective R K
      (hz.trans (map_zero (algebraMap R K)).symm))
  have hd : Algebra.norm K (A/B) = Algebra.norm K A / Algebra.norm K B := by
    apply (eq_div_iff hNB).mpr
    rw [← map_mul, div_mul_cancel₀ _ hB]
  change Even (ambientFieldOrder v (Algebra.norm K (A/B)))
  rw [hd]
  change Even (ambientFieldOrder v
    (Algebra.norm K (algebraMap S L a) / Algebra.norm K (algebraMap S L b)))
  rw [hn a, hn b, ambientFieldOrder_integral_ratio _ _ _ ha' hb']
  exact h
end Tower
end DotFaltMumford
end

-- FaltAmbientFieldOrderValuation
section
namespace DotFaltMumford
open FractionalIdeal IsDedekindDomain
open scoped nonZeroDivisors
variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
theorem ambientFieldOrder_mul (v : HeightOneSpectrum R) (a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ambientFieldOrder v (a*b) = ambientFieldOrder v a + ambientFieldOrder v b := by
  unfold ambientFieldOrder
  rw [map_mul, FractionalIdeal.count_mul _ _ (spanSingleton_ne_zero_iff.mpr ha)
    (spanSingleton_ne_zero_iff.mpr hb)]
theorem valuation_eq_exp_neg_ambientFieldOrder_of_int (v : HeightOneSpectrum R)
    (a : R) (ha : a ≠ 0) :
    v.valuation K (algebraMap R K a) =
      WithZero.exp (-ambientFieldOrder v (algebraMap R K a)) := by
  have hI : (Ideal.span {a} : Ideal R) ≠ 0 := by
    intro e
    exact ha (by simpa [e] using (Ideal.mem_span_singleton_self a : a ∈ Ideal.span {a}))
  rw [v.valuation_of_algebraMap, v.intValuation_if_neg ha]
  unfold ambientFieldOrder
  rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coeIdeal _ _ hI]
theorem valuation_eq_exp_neg_ambientFieldOrder (v : HeightOneSpectrum R) (x : K)
    (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-ambientFieldOrder v x) := by
  obtain ⟨a,b,hb,hx'⟩ := IsFractionRing.div_surjective R x
  let i : R →+* K := algebraMap R K
  have hi : Function.Injective i := IsFractionRing.injective R K
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb' : i b ≠ 0 := fun h => hb0 (hi (h.trans (map_zero i).symm))
  change i a / i b = x at hx'
  have ha : a ≠ 0 := by
    intro h
    exact hx (by rw [← hx',h,map_zero,zero_div])
  have hprod : x*i b = i a := by rw [← hx', div_mul_cancel₀ _ hb']
  have horder := congrArg (ambientFieldOrder v) hprod
  rw [ambientFieldOrder_mul v x (i b) hx hb'] at horder
  rw [← hx', Valuation.map_div, valuation_eq_exp_neg_ambientFieldOrder_of_int v _ ha,
    valuation_eq_exp_neg_ambientFieldOrder_of_int v _ hb0, ← WithZero.exp_sub, hx']
  congr 1
  dsimp only [i] at horder ⊢
  omega
theorem ambientFieldOrder_mem_valuationSubring_iff (v : HeightOneSpectrum R) (x : K)
    (hx : x ≠ 0) :
    x ∈ (v.valuation K).valuationSubring ↔ 0 ≤ ambientFieldOrder v x := by
  rw [Valuation.mem_valuationSubring_iff, valuation_eq_exp_neg_ambientFieldOrder v x hx,
    WithZero.exp_le_one_iff, neg_nonpos]
theorem ambientFieldOrder_pow (v : HeightOneSpectrum R) (x : K) (hx : x ≠ 0)
    (n : ℕ) : ambientFieldOrder v (x^n) = (n : ℤ)*ambientFieldOrder v x := by
  induction n with
  | zero =>
    have H := ambientFieldOrder_mul v (1 : K) 1 one_ne_zero one_ne_zero
    simp only [one_mul] at H
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    omega
  | succ n ih =>
    rw [pow_succ,ambientFieldOrder_mul v _ _ (pow_ne_zero _ hx) hx, ih,Nat.cast_succ]
    ring
theorem ambientFieldOrder_add_of_lt (v : HeightOneSpectrum R) (x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : ambientFieldOrder v x < ambientFieldOrder v y) :
    x+y ≠ 0 ∧ ambientFieldOrder v (x+y) = ambientFieldOrder v x := by
  have hν : v.valuation K y < v.valuation K x := by
    rw [valuation_eq_exp_neg_ambientFieldOrder v y hy,valuation_eq_exp_neg_ambientFieldOrder v x hx,
      WithZero.exp_lt_exp]
    omega
  have H := (v.valuation K).map_add_eq_of_lt_left hν
  have hn : x+y ≠ 0 := by
    intro ht
    rw [ht,map_zero,valuation_eq_exp_neg_ambientFieldOrder v x hx] at H
    exact WithZero.exp_ne_zero H.symm
  rw [valuation_eq_exp_neg_ambientFieldOrder v _ hn,valuation_eq_exp_neg_ambientFieldOrder v x hx,
    WithZero.exp_inj] at H
  exact ⟨hn, by omega⟩
theorem ambientFieldOrder_add_of_ne (v : HeightOneSpectrum R) (x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : ambientFieldOrder v x ≠ ambientFieldOrder v y) :
    x+y ≠ 0 ∧ ambientFieldOrder v (x+y) = min (ambientFieldOrder v x) (ambientFieldOrder v y) := by
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [min_eq_left h.le]
    exact ambientFieldOrder_add_of_lt v x y hx hy h
  · rw [min_eq_right h.le,add_comm]
    exact ambientFieldOrder_add_of_lt v y x hy hx h
@[simp] theorem ambientFieldOrder_zero (v : HeightOneSpectrum R) :
    ambientFieldOrder v (0 : K) = 0 := by
  simp only [ambientFieldOrder,map_zero,FractionalIdeal.count_zero]
theorem ambientFieldOrder_neg (v : HeightOneSpectrum R) (x : K) :
    ambientFieldOrder v (-x) = ambientFieldOrder v x := by
  by_cases hx : x = 0
  · rw [hx,neg_zero]
  · have H := (v.valuation K).map_neg x
    rw [valuation_eq_exp_neg_ambientFieldOrder v _ (neg_ne_zero.mpr hx),
      valuation_eq_exp_neg_ambientFieldOrder v _ hx,WithZero.exp_inj] at H
    omega
theorem ambientFieldOrder_pow_all (v : HeightOneSpectrum R) (x : K) (n : ℕ) :
    ambientFieldOrder v (x^n) = (n : ℤ)*ambientFieldOrder v x := by
  by_cases hx : x = 0
  · by_cases hn : n = 0
    · simpa only [hn,pow_zero,Nat.cast_zero,zero_mul] using
        (ambientFieldOrder_pow v (1 : K) one_ne_zero 0)
    · simp only [hx,zero_pow hn,ambientFieldOrder_zero,mul_zero]
  · exact ambientFieldOrder_pow v x hx n
theorem ambientFieldOrder_mem_valuationSubring (v : HeightOneSpectrum R) (x : K) :
    x ∈ (v.valuation K).valuationSubring ↔ 0 ≤ ambientFieldOrder v x := by
  by_cases hx : x = 0
  · simp [hx,(v.valuation K).valuationSubring.zero_mem]
  · exact ambientFieldOrder_mem_valuationSubring_iff v x hx
end DotFaltMumford
end

-- FaltSupportDifferenceLocalParity
section
open scoped BigOperators
namespace DotFaltMumford
theorem integral_support_difference_even
    {R F k : Type*} [CommRing R] [Field F] [Field k]
    (i : R →+* F) (hi : Function.Injective i) (ε : R →+* k) (ν : F → ℤ)
    (hunit : ∀ z : R, ε z ≠ 0 → ν (i z) = 0)
    (νmul : ∀ a b : F, a ≠ 0 → b ≠ 0 → ν (a*b) = ν a+ν b)
    (νpow : ∀ a : F, ∀ n : ℕ, ν (a^n) = (n:ℤ)*ν a)
    (d : ℕ) (c γ : F) (α β : R)
    (hα : (i α)^d+c = 0) (hβ : γ^2=(i β)^d+c)
    (hβne : i α ≠ i β)
    (hgood : (d:k)*(ε α)^(d-1) ≠ 0) :
    Even (ν (i α-i β)) := by
  by_cases h : ε (α-β) = 0
  · have hres : ε α = ε β := by
      rwa [map_sub,sub_eq_zero] at h
    let q : R := ∑ l ∈ Finset.range d, α^l*β^(d-1-l)
    have hqmod : ε q = (d:k)*(ε α)^(d-1) := by
      unfold q
      simp only [map_sum,map_mul,map_pow,← hres]
      exact geom_sum₂_self (ε α) d
    have hq0 : ε q ≠ 0 := hqmod ▸ hgood
    have hq : ν (i q) = 0 := hunit q hq0
    have hfactor : q*(α-β) = α^d-β^d := geom_sum₂_mul α β d
    have hfactorF : i q*(i α-i β) = (i α)^d-(i β)^d := by
      simpa only [map_mul,map_sub,map_pow] using congrArg i hfactor
    have hsq : (i α-i β)*i q = -(γ^2) := by rw [mul_comm,hfactorF]; linear_combination hα+hβ
    have hδ : i α-i β ≠ 0 := sub_ne_zero.mpr hβne
    have hiq : i q ≠ 0 := by
      intro hz
      have hz' : q = 0 := hi (hz.trans (map_zero i).symm)
      exact hq0 (by simp [hz'])
    have hγ : γ ≠ 0 := by
      intro hz
      exact mul_ne_zero hδ hiq (by simpa [hz] using hsq)
    have hneg : ν (-(γ^2)) = 2*ν γ := by
      have hminus : ν (i (-1:R)) = 0 := hunit _ (by simp)
      rw [map_neg,map_one] at hminus
      rw [show -(γ^2) = (-1:F)*(γ^2) by ring,
        νmul _ _ (by simp) (pow_ne_zero _ hγ),hminus,zero_add,νpow]
      norm_num
    have hh := congrArg ν hsq
    rw [νmul _ _ hδ hiq,hq,add_zero,hneg] at hh
    exact ⟨ν γ,by omega⟩
  · rw [← map_sub,hunit _ h]
    exact ⟨0,by simp⟩
theorem support_difference_even_at_good_residue
    {R F k : Type*} [CommRing R] [Field F] [Field k]
    (i : R →+* F) (hi : Function.Injective i) (ε : R →+* k) (ν : F → ℤ)
    (hunit : ∀ z : R, ε z ≠ 0 → ν (i z) = 0)
    (νzero : ν 0 = 0) (νneg : ∀ a, ν (-a) = ν a)
    (νmul : ∀ a b : F, a ≠ 0 → b ≠ 0 → ν (a*b) = ν a+ν b)
    (νpow : ∀ a : F, ∀ n : ℕ, ν (a^n) = (n:ℤ)*ν a)
    (νadd : ∀ a b, a ≠ 0 → b ≠ 0 → ν a < ν b → ν (a+b) = ν a)
    (d : ℕ) (hd : Odd d) (c β γ : F) (α : R)
    (hc : 0 ≤ ν c) (hαint : 0 ≤ ν (i α))
    (hβcases : (∃ b : R, i b = β) ∨ ν β < 0)
    (hα : (i α)^d+c = 0) (hβ : γ^2=β^d+c) (hβne : i α ≠ β)
    (hgood : (d:k)*(ε α)^(d-1) ≠ 0) :
    Even (ν (i α-β)) := by
  rcases hβcases with ⟨b,rfl⟩ | hn
  · exact integral_support_difference_even i hi ε ν hunit νmul νpow d c γ α b
      hα hβ hβne hgood
  · exact nonintegral_support_difference_even ν νzero νneg νpow νadd d hd c
      (i α) β γ hc hαint hn hβ
end DotFaltMumford
end

-- FaltAmbientGoodPrimeSupportParity
section
open scoped WithZero
open IsDedekindDomain DotFaltPointwiseDescent
namespace DotFaltMumford
noncomputable section
variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
theorem support_difference_parity_in_ambient_fraction_ring
    (p : HeightOneSpectrum R)
    (hord : ∀ x : K, x ≠ 0 →
      p.valuation K x = WithZero.exp (-ambientFieldOrder p x))
    (hzero : ambientFieldOrder p (0 : K) = 0)
    (hneg : ∀ a : K, ambientFieldOrder p (-a) = ambientFieldOrder p a)
    (hpow : ∀ (a : K) (n : ℕ), ambientFieldOrder p (a^n) = (n:ℤ)*ambientFieldOrder p a)
    (hadd : ∀ (a b : K), a ≠ 0 → b ≠ 0 → ambientFieldOrder p a < ambientFieldOrder p b →
      ambientFieldOrder p (a+b) = ambientFieldOrder p a)
    (d : ℕ) (hd : Odd d) (c : ℤ) (α : R) (β y : K)
    (hdp : (d : R) ∉ p.asIdeal) (hcp : (c : R) ∉ p.asIdeal)
    (hα : (algebraMap R K α)^d+(c : K)=0)
    (hβ : y^2=β^d+(c : K))
    (hne : algebraMap R K α ≠ β) :
    Even (ambientFieldOrder p (algebraMap R K α-β)) := by
  let v := p.valuation K
  let A := v.valuationSubring
  let j : A →+* K := A.subtype
  let k := IsLocalRing.ResidueField A
  let ε : A →+* k := IsLocalRing.residue A
  let α' : A := ⟨algebraMap R K α,p.valuation_le_one α⟩
  have hj : Function.Injective j := Subtype.val_injective
  have hnonnegative (x : K) (hx : v x ≤ 1) : 0 ≤ ambientFieldOrder p x := by
    by_cases h : x=0
    · rw [h,hzero]
    · change p.valuation K x ≤ 1 at hx
      rw [hord x h,WithZero.exp_le_one_iff] at hx
      omega
  have hεunit (x : A) (hx : ε x ≠ 0) : ambientFieldOrder p (j x) = 0 := by
    have hnot : ¬ v (j x) < 1 := by
      intro h
      exact hx ((IsLocalRing.residue_eq_zero_iff x).mpr ((v.mem_maximalIdeal_iff).mpr h))
    have hle : v (j x) ≤ 1 := x.property
    have he : v (j x) = 1 := le_antisymm hle (le_of_not_gt hnot)
    have hn : j x ≠ 0 := by intro h; rw [h,map_zero] at he; exact zero_ne_one he
    have hh : WithZero.exp (-ambientFieldOrder p (j x)) = (1 : ℤᵐ⁰) := (hord (j x) hn).symm.trans he
    have h₁ := WithZero.exp_le_one_iff.mp hh.le
    have h₂ := WithZero.one_le_exp_iff.mp hh.ge
    omega
  have hres_nat : (d : k) ≠ 0 := by
    intro H
    have Hz : ε (d : A) = 0 := (map_natCast ε d).trans H
    have hm := (v.mem_maximalIdeal_iff).mp ((IsLocalRing.residue_eq_zero_iff (d : A)).mp Hz)
    have hv : v (algebraMap R K (d : R)) < 1 := by
      rw [map_natCast]
      simpa only [show (↑(d : A) : K) = (d : K) from map_natCast j d] using hm
    exact hdp ((p.valuation_lt_one_iff_mem (K := K) (d : R)).mp hv)
  have hres_int : (c : k) ≠ 0 := by
    intro H
    have Hz : ε (c : A) = 0 := (map_intCast ε c).trans H
    have hm := (v.mem_maximalIdeal_iff).mp ((IsLocalRing.residue_eq_zero_iff (c : A)).mp Hz)
    have hv : v (algebraMap R K (c : R)) < 1 := by
      rw [map_intCast]
      simpa only [show (↑(c : A) : K) = (c : K) from map_intCast j c] using hm
    exact hcp ((p.valuation_lt_one_iff_mem (K := K) (c : R)).mp hv)
  have hαres : ε α' ≠ 0 := by
    intro H
    have hh : α'^d+(c:A)=0 := by
      apply hj
      rw [map_add,map_pow,map_intCast,map_zero]
      change (algebraMap R K α)^d+(c:K)=0
      exact hα
    have hm := congrArg ε hh
    simp only [map_add,map_pow,map_intCast,map_zero,H,
      zero_pow (by obtain ⟨l,hl⟩ := hd; omega : d ≠ 0),zero_add] at hm
    exact hres_int hm
  have hcases : (∃ b : A, j b=β) ∨ ambientFieldOrder p β < 0 := by
    by_cases H : v β ≤ 1
    · exact Or.inl ⟨⟨β,H⟩,rfl⟩
    · right
      have hn : β ≠ 0 := by intro e; exact H (by simp [e])
      change ¬ p.valuation K β ≤ 1 at H
      rw [hord β hn,WithZero.exp_le_one_iff] at H
      omega
  have hcv : v (c:K) ≤ 1 := by
    simpa only [map_intCast] using p.valuation_le_one (K := K) (c:R)
  exact support_difference_even_at_good_residue j hj ε (ambientFieldOrder p) hεunit hzero hneg
    (ambientFieldOrder_mul p) hpow hadd d hd c β y α' (hnonnegative c hcv)
    (hnonnegative (j α') α'.property) hcases hα hβ hne (mul_ne_zero hres_nat (pow_ne_zero _ hαres))
theorem ambient_good_prime_support_parity (p : HeightOneSpectrum R)
    (d : ℕ) (hd : Odd d) (c : ℤ) (α : R) (β y : K)
    (hdp : (d:R) ∉ p.asIdeal) (hcp : (c:R) ∉ p.asIdeal)
    (hα : (algebraMap R K α)^d+(c:K)=0) (hβ : y^2=β^d+(c:K))
    (hne : algebraMap R K α ≠ β) :
    Even (ambientFieldOrder p (algebraMap R K α-β)) :=
  support_difference_parity_in_ambient_fraction_ring p
    (valuation_eq_exp_neg_ambientFieldOrder p) (ambientFieldOrder_zero p)
    (ambientFieldOrder_neg p) (ambientFieldOrder_pow_all p)
    (fun a b ha hb hlt => (ambientFieldOrder_add_of_lt p a b ha hb hlt).2)
    d hd c α β y hdp hcp hα hβ hne
end
end DotFaltMumford
end

-- FaltSupportRootNumberFieldDraft
section
open Polynomial IsDedekindDomain
open scoped NumberField
namespace DotFaltMumford
section Contraction
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
theorem intCast_not_mem_of_contraction (P : Ideal (𝓞 L)) (Q : Ideal (𝓞 K))
    (hP : P.comap (algebraMap (𝓞 K) (𝓞 L)) = Q) (a : ℤ)
    (ha : (a : 𝓞 K) ∉ Q) : (a : 𝓞 L) ∉ P := by
  intro h
  apply ha
  rw [← hP]
  exact Ideal.mem_comap.mpr (by simpa only [map_intCast] using h)
end Contraction
section SupportField
variable {K : Type*} [Field K] [NumberField K]
variable (p : K[X]) [Fact (Irreducible p)]
theorem supportRootNumberField : NumberField (AdjoinRoot p) := {
  to_charZero := charZero_of_injective_algebraMap (algebraMap K (AdjoinRoot p)).injective
  to_finiteDimensional := by
    let : FiniteDimensional K (AdjoinRoot p) := (AdjoinRoot.powerBasis
      (Fact.out : Irreducible p).ne_zero).finite
    exact FiniteDimensional.trans ℚ K (AdjoinRoot p)
}
theorem supportRoot_good_prime [NumberField (AdjoinRoot p)] (P : HeightOneSpectrum (𝓞 (AdjoinRoot p)))
    (d : ℕ) (c : ℤ)
    (hd : (d : 𝓞 K) ∉ (contractHeightOne (R := 𝓞 K) P).asIdeal)
    (hc : (c : 𝓞 K) ∉ (contractHeightOne (R := 𝓞 K) P).asIdeal) :
    (d : 𝓞 (AdjoinRoot p)) ∉ P.asIdeal ∧
      (c : 𝓞 (AdjoinRoot p)) ∉ P.asIdeal := by
  let Q := (contractHeightOne (R := 𝓞 K) P).asIdeal
  have hP : P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 (AdjoinRoot p))) = Q := rfl
  constructor
  · have h := intCast_not_mem_of_contraction P.asIdeal Q hP (d : ℤ)
      (by simpa only [Int.cast_natCast] using hd)
    simpa only [Int.cast_natCast] using h
  · exact intCast_not_mem_of_contraction P.asIdeal Q hP c hc
end SupportField
end DotFaltMumford
end

-- FaltMumfordSupportNormProduct
section
open Polynomial UniqueFactorizationMonoid
noncomputable section
namespace DotFaltMumford
variable {K : Type*} [Field K] [DecidableEq K]
theorem support_factor_point (u f v p : K[X]) (hu : u.Monic)
    (hdiv : u ∣ f-v^2) (hp : p ∈ normalizedFactors u) :
    Irreducible p ∧ p.Monic ∧
      (AdjoinRoot.mk p v)^2 = aeval (AdjoinRoot.root p) f := by
  classical
  obtain ⟨hirr,hmon,hpu⟩ := (Polynomial.mem_normalizedFactors_iff hu.ne_zero).mp hp
  have hquot : AdjoinRoot.mk p (f-v^2) = 0 :=
    AdjoinRoot.mk_eq_zero.mpr (dvd_trans hpu hdiv)
  rw [map_sub,map_pow,sub_eq_zero] at hquot
  exact ⟨hirr,hmon,by rw [AdjoinRoot.aeval_eq]; exact hquot.symm⟩
theorem support_factor_eval_ne_zero (u p : K[X]) (_hu : u.Monic)
    (hp : p ∈ normalizedFactors u) (α : K) (ha : u.eval α ≠ 0) :
    p.eval α ≠ 0 := by
  intro h
  obtain ⟨q,hq⟩ := dvd_of_mem_normalizedFactors hp
  exact ha (by rw [hq,eval_mul,h,zero_mul])
end DotFaltMumford
end
end

-- FaltActualSupportEvaluationParity
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped NumberField nonZeroDivisors
open scoped Classical
namespace DotFaltMumford
noncomputable section
noncomputable local instance fractionRingLiftForProofFaltActualSupportEvaluationParity {A K : Type*} [CommRing A] [Field K] [Algebra A K] [FaithfulSMul A K] : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]
theorem support_factor_eval_ambient_even
    (d : ℕ) (hd : Odd d) (c : ℤ) (u v p : K[X]) (hu : u.Monic)
    (hdiv : u ∣ (X^d + C (c : K))-v^2) (hp : p ∈ normalizedFactors u)
    (α : 𝓞 K) (hα : (α : K)^d+(c:K)=0) (hue : u.eval (α : K) ≠ 0)
    (P : HeightOneSpectrum (𝓞 K))
    (hdp : (d : 𝓞 K) ∉ P.asIdeal) (hcp : (c : 𝓞 K) ∉ P.asIdeal) :
    Even (ambientFieldOrder P (p.eval (α : K))) := by
  obtain ⟨hirr,hpm,hβpoly⟩ := support_factor_point u (X^d+C (c:K)) v p hu hdiv hp
  let : Fact (Irreducible p) := ⟨hirr⟩
  let L := AdjoinRoot p
  let : NumberField L := supportRootNumberField p
  let : FiniteDimensional K L := (AdjoinRoot.powerBasis hpm.ne_zero).finite
  let β : L := AdjoinRoot.root p
  let y : L := AdjoinRoot.mk p v
  have hβ : y^2=β^d+(c:L) := by
    simpa only [map_add,map_pow,aeval_X,aeval_C,map_intCast] using hβpoly
  let αL : 𝓞 L := algebraMap (𝓞 K) (𝓞 L) α
  have hαL : algebraMap (𝓞 L) L αL = algebraMap K L (α : K) := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 K) K L]
  have heq : (algebraMap (𝓞 L) L αL)^d+(c:L)=0 := by
    rw [hαL]
    simpa only [map_add,map_pow,map_intCast,map_zero] using congrArg (algebraMap K L) hα
  let z : L := algebraMap K L (α : K)-β
  have hnorm : Algebra.norm K z=p.eval (α : K) := norm_sub_adjoinRoot_eq_eval p hpm (α : K)
  have hn : p.eval (α : K) ≠ 0 := support_factor_eval_ne_zero u p hu hp _ hue
  have hz : z ≠ 0 := by
    intro e
    apply hn
    rw [← hnorm,e,Algebra.norm_zero]
  obtain ⟨a,b,hb,hzratio⟩ := IsFractionRing.div_surjective (𝓞 L) z
  have hb₀ : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha : a ≠ 0 := by intro e; exact hz (by rw [← hzratio,e,map_zero,zero_div])
  have hpar (Q : HeightOneSpectrum (𝓞 L)) (hQ : contractHeightOne (R := 𝓞 K) Q = P) :
      Even (ambientFieldOrder Q ((algebraMap (𝓞 L) L a)/(algebraMap (𝓞 L) L b))) := by
    obtain ⟨hdQ,hcQ⟩ := supportRoot_good_prime p Q d c (by rwa [hQ]) (by rwa [hQ])
    have hne : algebraMap (𝓞 L) L αL ≠ β := by
      rw [hαL]
      exact sub_ne_zero.mp hz
    have hnow := ambient_good_prime_support_parity Q d hd c αL β y hdQ hcQ heq hβ hne
    rw [hαL] at hnow
    exact hzratio.symm ▸ hnow
  have H := ambientFieldOrder_norm_ratio_even (R := 𝓞 K) (S := 𝓞 L)
    (K := K) (L := L) P a b ha hb₀ hpar
  rw [hzratio,hnorm] at H
  exact H
omit [DecidableEq K] in
theorem ambient_even_order_multiset_product {I : Type*} (s : Multiset I) (f : I → K)
    (P : HeightOneSpectrum (𝓞 K))
    (hne : ∀ i ∈ s, f i ≠ 0) (hpar : ∀ i ∈ s, Even (ambientFieldOrder P (f i))) :
    Even (ambientFieldOrder P (s.map f).prod) := by
  induction s using Multiset.induction_on with
  | empty =>
    change Even (ambientFieldOrder P (1:K))
    have h₁ : ambientFieldOrder P (1:K) = 0 := by
      unfold ambientFieldOrder
      rw [map_one,FractionalIdeal.count_one]
    rw [h₁]
    exact ⟨0,rfl⟩
  | cons a t ih =>
    have ha := hne a (Multiset.mem_cons_self _ _)
    have hn : (t.map f).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      intro hx
      obtain ⟨i,hi,hi0⟩ := Multiset.mem_map.mp hx
      exact hne i (Multiset.mem_cons_of_mem hi) hi0
    have ht := ih (fun i hi => hne i (Multiset.mem_cons_of_mem hi))
      (fun i hi => hpar i (Multiset.mem_cons_of_mem hi))
    rw [Multiset.map_cons,Multiset.prod_cons,ambientFieldOrder_mul P _ _ ha hn]
    exact (hpar a (Multiset.mem_cons_self _ _)).add ht
theorem support_eval_ambient_even
    (d : ℕ) (hd : Odd d) (c : ℤ) (u v : K[X]) (hu : u.Monic)
    (hdiv : u ∣ (X^d + C (c : K))-v^2)
    (α : 𝓞 K) (hα : (α : K)^d+(c:K)=0) (hue : u.eval (α : K) ≠ 0)
    (P : HeightOneSpectrum (𝓞 K))
    (hdp : (d : 𝓞 K) ∉ P.asIdeal) (hcp : (c : 𝓞 K) ∉ P.asIdeal) :
    Even (ambientFieldOrder P (u.eval (α : K))) := by
  have hprod : (normalizedFactors u).prod = u :=
    (prod_normalizedFactors_eq hu.ne_zero).trans hu.normalize_eq_self
  have heq : u.eval (α : K) = ((normalizedFactors u).map (fun p => p.eval (α : K))).prod :=
    (congrArg (fun P : K[X] => P.eval (α : K)) hprod.symm).trans
      (map_multiset_prod (Polynomial.evalRingHom (α : K)) (normalizedFactors u))
  rw [heq]
  apply ambient_even_order_multiset_product
  · intro p hp
    exact support_factor_eval_ne_zero u p hu hp _ hue
  · intro p hp
    exact support_factor_eval_ambient_even d hd c u v p hu hdiv hp α hα hue P hdp hcp
end
end DotFaltMumford
end

-- FaltSquareClassNumberFieldDraft
section
open scoped NumberField
namespace DotFaltSquareClasses
variable (K : Type*) [Field K] [NumberField K]
noncomputable local instance ringOfIntegersClassGroupFintype : Fintype (ClassGroup (𝓞 K)) :=
  ClassGroup.fintypeOfAdmissibleOfFinite ℚ K AbsoluteValue.absIsAdmissible
local instance ringOfIntegersUnitsFG : Group.FG (𝓞 K)ˣ :=
  Group.fg_iff_monoid_fg.mpr inferInstance
theorem finite_numberRing_squareclasses :
    (squarePrincipalImage (toPrincipalIdeal (𝓞 K) (FractionRing (𝓞 K)))).Finite :=
  finite_squareclasses_of_units_fg (𝓞 K)
theorem finite_numberRing_parity_classes
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (hS : S.Finite) :
    Set.Finite {q : SquareQ (𝓞 K) | ∀ w ∉ S, parity (𝓞 K) w q = 1} :=
  finite_arithmetic_parity_classes (𝓞 K) S hS
end DotFaltSquareClasses
end

open Polynomial DotFaltSquareClasses DotFaltPointwiseDescent IsDedekindDomain
open scoped NumberField nonZeroDivisors Classical
namespace DotFaltMumford
noncomputable section
theorem finite_bad_places (K : Type*) [Field K] [NumberField K]
    (d : ℕ) (c : ℤ) (hd : 0 < d) (hc : c ≠ 0) :
    Set.Finite {v : HeightOneSpectrum (𝓞 K) | (d:𝓞 K)*(c:𝓞 K) ∈ v.asIdeal} := by
  let z : 𝓞 K := (d:𝓞 K)*(c:𝓞 K)
  have hz : z ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (Int.cast_ne_zero.mpr hc)
  have hspan : (Ideal.span {z} : Ideal (𝓞 K)) ≠ 0 := by
    intro h
    exact hz (Ideal.span_singleton_eq_bot.mp h)
  exact (Ideal.finite_factors hspan).subset (fun v hv => Ideal.dvd_span_singleton.mpr hv)

variable {L : Type} [Field L] [NumberField L]
abbrev toFrac (L : Type) [Field L] [NumberField L] :=
  IsLocalization.algEquiv (𝓞 L)⁰ L (FractionRing (𝓞 L))

theorem toFrac_order (P : HeightOneSpectrum (𝓞 L)) (x : L) (hx : x ≠ 0) :
    fieldOrder P (toFrac L x) = ambientFieldOrder P x := by
  let A := 𝓞 L
  obtain ⟨a,b,hb,hq⟩ := IsFractionRing.div_surjective A x
  have hb₀ : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha : a ≠ 0 := by intro e; exact hx (by rw [← hq,e,map_zero,zero_div])
  have he (a : A) : toFrac L (algebraMap A L a) =
      algebraMap A (FractionRing A) a := (toFrac L).commutes a
  rw [← hq,map_div₀,he,he,fieldOrder_integral_ratio_eq_exponent_sub P a b ha hb₀,
    ambientFieldOrder_integral_ratio P a b ha hb₀]

/-- The square class of the support evaluated at the branch point minus one. -/
def label (x : L) (hx : x ≠ 0) : SquareQ (𝓞 L) :=
  QuotientGroup.mk (Units.mk0 (toFrac L x) ((map_ne_zero (toFrac L)).mpr hx))

theorem label_eq {x y : L} {hx : x ≠ 0} {hy : y ≠ 0}
    (he : label x hx = label y hy) : ∃ w : L, x = y * w^2 := by
  let i := toFrac L
  let X := Units.mk0 (i x) ((map_ne_zero i).mpr hx)
  let Y := Units.mk0 (i y) ((map_ne_zero i).mpr hy)
  have hs : ((X/Y : (FractionRing (𝓞 L))ˣ) : SquareQ (𝓞 L)) = 1 := by
    rw [QuotientGroup.mk_div,show (X : SquareQ (𝓞 L)) = (Y : SquareQ (𝓞 L)) from he,div_self']
  obtain ⟨w,hw⟩ := (QuotientGroup.eq_one_iff _).mp hs
  have he' : X = Y * w^2 := by rw [show w^2 = X/Y from hw,mul_div_cancel]
  refine ⟨i.symm w.val,i.injective ?_⟩
  rw [map_mul,map_pow,AlgEquiv.apply_symm_apply]
  exact congrArg Units.val he'

def allowed (L : Type) [Field L] [NumberField L] : Set (SquareQ (𝓞 L)) :=
  {q | ∀ v : HeightOneSpectrum (𝓞 L), (5 : 𝓞 L) ∉ v.asIdeal → parity (𝓞 L) v q = 1}

theorem allowed_finite (L : Type) [Field L] [NumberField L] : (allowed L).Finite := by
  simpa [allowed] using finite_numberRing_parity_classes L _ (finite_bad_places L 5 1
    (by decide) (by decide))

theorem label_allowed (u v : L[X]) (hu : u.Monic)
    (hdiv : u ∣ X^5 + 1 - v^2) (hne : u.eval (-1) ≠ 0) :
    label _ hne ∈ allowed L := by
  intro P hp
  change ((fieldOrder P (toFrac L (u.eval (-1))) : ℤ) : ZMod 2) = 0
  rw [toFrac_order P _ hne,ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat,← even_iff_two_dvd]
  have h1 : (1:𝓞 L) ∉ P.asIdeal := fun h => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have ht := support_eval_ambient_even 5 (by decide) 1 u v hu
    (by simpa using hdiv) (-1) (by norm_num) (by simpa using hne) P
    (by simpa using hp) (by simpa using h1)
  simpa using ht

end
end DotFaltMumford
end Fermat75.Descent
