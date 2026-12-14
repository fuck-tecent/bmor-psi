import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Units
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Trace

/-! Adapted from aesisverystrong, AntQgold5HinzObstructionFreeChen.Part000
(614d6d9b1, Apache-2.0). -/

section
namespace RootTwoDot.GoldenGauss

variable {R : Type*} [CommRing R] [Fintype R]

theorem shifted_gauss_zero_of_stabilizer (χ : MulChar R ℂ) (ψ : AddChar R ℂ)
    (a : R) (u : Rˣ) (ha : a*(u:R)=a) (hu : χ (u:R) ≠ 1) :
    gaussSum χ (ψ.mulShift a) = 0 := by
  have hshift : (ψ.mulShift a).mulShift (u:R) = ψ.mulShift a := by
    ext x
    simp only [AddChar.mulShift_apply, ← mul_assoc, ha]
  have h := gaussSum_mulShift χ (ψ.mulShift a) u
  rw [hshift] at h
  exact eq_zero_of_mul_eq_self_left hu h

theorem finite_gauss_shift_transform (χ : MulChar R ℂ) (ψ : AddChar R ℂ)
    (hχ : ∀ a : R, ¬ IsUnit a → ∃ u : Rˣ, a*(u:R)=a ∧ χ (u:R) ≠ 1)
    (a : R) : gaussSum χ (ψ.mulShift a) = χ⁻¹ a * gaussSum χ ψ := by
  by_cases ha : IsUnit a
  · obtain ⟨u,rfl⟩ := ha
    exact gaussSum_mulShift_eq χ ψ u
  · obtain ⟨u,hu,hχu⟩ := hχ a ha
    rw [shifted_gauss_zero_of_stabilizer χ ψ a u hu hχu, MulChar.map_nonunit χ⁻¹ ha, zero_mul]

theorem finite_additive_parseval {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive)
    (hchar : 0 < ringChar R) (f : R → ℂ) :
    (∑ a : R, ‖∑ x : R, f x * ψ (a*x)‖^2) =
      (Fintype.card R : ℝ) * ∑ x : R, ‖f x‖^2 := by
  classical
  have hc : ((∑ a : R, ‖∑ x : R, f x * ψ (a*x)‖^2 : ℝ) : ℂ) =
      (Fintype.card R : ℂ) * ∑ x : R, ((‖f x‖^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hn (a : R) : ((‖∑ x : R, f x * ψ (a*x)‖^2 : ℝ) : ℂ) =
        (∑ x : R, f x * ψ (a*x)) * starRingEnd ℂ (∑ x : R, f x * ψ (a*x)) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hn, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    have hswap :
        ∑ a : R, ∑ x : R, ∑ y : R,
          f x * ψ (a*x) * (starRingEnd ℂ (f y) * starRingEnd ℂ (ψ (a*y))) =
        ∑ x : R, ∑ y : R, f x * starRingEnd ℂ (f y) * ∑ a : R, ψ (a*(x-y)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [AddChar.starComp_apply hchar, AddChar.inv_apply, mul_sub, sub_eq_add_neg,
        AddChar.map_add_eq_mul]
      ring
    rw [hswap]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hterm (y : R) :
        f x * starRingEnd ℂ (f y) * ∑ a : R, ψ (a*(x-y)) =
          if y=x then (Fintype.card R : ℂ) * (f x * starRingEnd ℂ (f x)) else 0 := by
      rw [AddChar.sum_mulShift _ hψ]
      by_cases hy : y=x
      · subst hy
        simp [mul_comm]
      · simp [hy, sub_ne_zero.mpr (Ne.symm hy)]
    simp_rw [hterm]
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast hc

theorem finite_gauss_norm_sq (χ : MulChar R ℂ) (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (hchar : 0 < ringChar R)
    (hχ : ∀ a : R, ¬ IsUnit a → ∃ u : Rˣ, a*(u:R)=a ∧ χ (u:R) ≠ 1) :
    ‖gaussSum χ ψ‖^2 = (Fintype.card R : ℝ) := by
  classical
  have hshift : ∀ a : R, ‖gaussSum χ (ψ.mulShift a)‖^2 =
      ‖gaussSum χ ψ‖^2 * ‖χ a‖^2 := by
    intro a
    rw [finite_gauss_shift_transform χ ψ hχ a, norm_mul, mul_pow, ← MulChar.star_apply']
    simp [mul_comm]
  have hP := finite_additive_parseval hψ hchar (fun x => χ x)
  change (∑ a : R, ‖gaussSum χ (ψ.mulShift a)‖^2) =
    (Fintype.card R : ℝ) * ∑ x : R, ‖χ x‖^2 at hP
  simp_rw [hshift, ← Finset.mul_sum] at hP
  have hS : (0 : ℝ) < ∑ x : R, ‖χ x‖^2 := by
    calc
      (0 : ℝ) < ‖χ (1:R)‖^2 := by norm_num
      _ ≤ _ := Finset.single_le_sum (fun x _ => sq_nonneg ‖χ x‖) (Finset.mem_univ (1:R))
  exact mul_right_cancel₀ hS.ne' hP

def PrimitiveOnCongruenceKernels (χ : MulChar R ℂ) : Prop :=
  ∀ I : Ideal R, I ≠ ⊥ → ∃ u : Rˣ, (u:R)-1 ∈ I ∧ χ (u:R) ≠ 1

theorem primitive_congruence_has_stabilizers (χ : MulChar R ℂ)
    (hχ : PrimitiveOnCongruenceKernels χ) (a : R) (ha : ¬ IsUnit a) :
    ∃ u : Rˣ, a*(u:R)=a ∧ χ (u:R) ≠ 1 := by
  let I : Ideal R :=
    { carrier := {x | a*x=0}
      zero_mem' := mul_zero _, add_mem' := fun {x y} hx hy => by
        change a*x=0 at hx
        change a*y=0 at hy
        change a*(x+y)=0
        rw [mul_add,hx,hy,add_zero]
      smul_mem' := fun c x hx => by
        change a*x=0 at hx
        change a*(c*x)=0
        rw [mul_left_comm,hx,mul_zero] }
  have hI : I ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective (fun x : R => a*x) := by
      intro x y hxy
      change a*x = a*y at hxy
      have hsub : x-y ∈ I := by change a*(x-y)=0; rw [mul_sub,hxy,sub_self]
      rw [hbot] at hsub
      exact sub_eq_zero.mp (Ideal.mem_bot.mp hsub)
    have hsurj := Finite.injective_iff_surjective.mp hinj
    obtain ⟨b,hb⟩ := hsurj 1
    exact ha (isUnit_iff_exists_inv.mpr ⟨b,hb⟩)
  obtain ⟨u,hu,hune⟩ := hχ I hI
  change a*((u:R)-1)=0 at hu
  rw [mul_sub,mul_one,sub_eq_zero] at hu
  exact ⟨u,hu,hune⟩

theorem finite_gauss_norm_sq_of_primitive_congruence (χ : MulChar R ℂ)
    (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (hchar : 0 < ringChar R)
    (hχ : PrimitiveOnCongruenceKernels χ) :
    ‖gaussSum χ ψ‖^2 = (Fintype.card R : ℝ) :=
  finite_gauss_norm_sq χ ψ hψ hchar (primitive_congruence_has_stabilizers χ hχ)

omit [Fintype R] in
theorem primitive_congruence_inv {χ : MulChar R ℂ}
    (hχ : PrimitiveOnCongruenceKernels χ) : PrimitiveOnCongruenceKernels χ⁻¹ := by
  intro I hI
  obtain ⟨u,hu,hne⟩ := hχ I hI
  refine ⟨u,hu,?_⟩
  intro h
  have hh : χ (u:R) * χ⁻¹ (u:R) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u.isUnit]
  exact hne (by simpa [h] using hh)

section Characters
open scoped Classical
variable [Fintype (MulChar R ℂ)]

private lemma enoughRoots (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n :=
  ⟨⟨Complex.exp (2 * Real.pi * Complex.I / n), Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩,
    inferInstance⟩

private theorem sum_character_values (x : R) :
    ∑ χ : MulChar R ℂ, χ x = if x = 1 then (Fintype.card (MulChar R ℂ) : ℂ) else 0 := by
  classical
  have : NeZero (Monoid.exponent Rˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent Rˣ) := enoughRoots _
  by_cases hx : x=1
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    obtain ⟨χ,hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R ℂ hx
    refine eq_zero_of_mul_eq_self_left hχ ?_
    simp only [Finset.mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ (fun _ => rfl)

private theorem sum_character_cross {a : R} (ha : IsUnit a) (b : R) :
    ∑ χ : MulChar R ℂ, χ⁻¹ a * χ b =
      if a=b then (Fintype.card (MulChar R ℂ) : ℂ) else 0 := by
  classical
  rcases ha with ⟨u,rfl⟩
  have hr (χ : MulChar R ℂ) : χ⁻¹ (u:R) * χ b = χ (((u⁻¹ : Rˣ):R)*b) := by
    rw [map_mul]
    congr 1
    have h₁ : χ (u:R) * χ ((u⁻¹ : Rˣ):R) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have h₂ : χ (u:R) * χ⁻¹ (u:R) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u.isUnit]
    exact mul_left_cancel₀ ((MulChar.apply_ne_zero_iff).mpr u.isUnit) (h₂.trans h₁.symm)
  simp_rw [hr,sum_character_values]
  have hiff : (((u⁻¹ : Rˣ):R)*b=1) ↔ (u:R)=b := by
    constructor
    · intro h
      have h' := congrArg (fun t : R => (u:R)*t) h
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one] at h'
      exact h'.symm
    · rintro rfl
      rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
  simp [hiff]

theorem finite_multiplicative_parseval (F : R → ℂ) :
    ∑ χ : MulChar R ℂ, ‖∑ a : R, χ⁻¹ a * F a‖^2 =
      (Fintype.card (MulChar R ℂ) : ℝ) * ∑ a ∈ Finset.univ.filter IsUnit, ‖F a‖^2 := by
  classical
  have hC : ((∑ χ : MulChar R ℂ, ‖∑ a : R, χ⁻¹ a * F a‖^2 : ℝ) : ℂ) =
      (Fintype.card (MulChar R ℂ) : ℂ) *
        ∑ a ∈ Finset.univ.filter IsUnit, ((‖F a‖^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hnorm (χ : MulChar R ℂ) : ((‖∑ a : R, χ⁻¹ a * F a‖^2 : ℝ) : ℂ) =
        (∑ a : R, χ⁻¹ a * F a) * starRingEnd ℂ (∑ a : R, χ⁻¹ a * F a) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnorm, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap :
        ∑ a : R, ∑ χ : MulChar R ℂ, ∑ b : R,
          χ⁻¹ a * F a * (starRingEnd ℂ (χ⁻¹ b) * starRingEnd ℂ (F b)) =
        ∑ a : R, ∑ b : R, F a * starRingEnd ℂ (F b) *
          ∑ χ : MulChar R ℂ, χ⁻¹ a * χ b := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun χ _ => ?_)
      rw [show (starRingEnd ℂ) (χ⁻¹ b) = χ b by
        change star (χ⁻¹ b) = χ b
        simpa only [inv_inv] using MulChar.star_apply' χ⁻¹ b]
      ring
    rw [hswap, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases ha : IsUnit a
    · simp only [ha, ↓reduceIte]
      have hterm (b : R) :
          F a * starRingEnd ℂ (F b) * (∑ χ : MulChar R ℂ, χ⁻¹ a * χ b) =
            if b=a then (Fintype.card (MulChar R ℂ) : ℂ) * (F a * starRingEnd ℂ (F a)) else 0 := by
        rw [sum_character_cross ha b]
        by_cases hba : b=a
        · subst hba; simp [mul_comm]
        · simp [hba, Ne.symm hba]
      simp only [hterm,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,
        Complex.mul_conj,Complex.normSq_eq_norm_sq]
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_eq_zero (fun b _ => ?_)
      have hzero : ∑ χ : MulChar R ℂ, χ⁻¹ a * χ b = 0 :=
        Finset.sum_eq_zero (fun χ _ => by simp [MulChar.map_nonunit χ⁻¹ ha])
      rw [hzero,mul_zero]
  exact_mod_cast hC

theorem finite_multiplicative_to_additive {ι : Type*} (S : Finset ι) (e : ι → R)
    (b : ι → ℂ) (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (hchar : 0 < ringChar R)
    (J : Finset (MulChar R ℂ)) (hJ : ∀ χ ∈ J, PrimitiveOnCongruenceKernels χ) :
    (Fintype.card R : ℝ) * (∑ χ ∈ J, ‖∑ n ∈ S, b n * χ (e n)‖^2) ≤
      (Fintype.card (MulChar R ℂ) : ℝ) *
        ∑ a ∈ Finset.univ.filter IsUnit, ‖∑ n ∈ S, b n * ψ (a*e n)‖^2 := by
  classical
  let F : R → ℂ := fun a => ∑ n ∈ S, b n * ψ (a*e n)
  have hconv (χ : MulChar R ℂ) (hχ : PrimitiveOnCongruenceKernels χ) :
      gaussSum χ⁻¹ ψ * (∑ n ∈ S, b n * χ (e n)) = ∑ a : R, χ⁻¹ a * F a := by
    rw [Finset.mul_sum]
    have hterm (n : ι) :
        gaussSum χ⁻¹ ψ * (b n * χ (e n)) =
          b n * gaussSum χ⁻¹ (ψ.mulShift (e n)) := by
      rw [finite_gauss_shift_transform χ⁻¹ ψ
        (primitive_congruence_has_stabilizers χ⁻¹ (primitive_congruence_inv hχ)), inv_inv]
      ring
    simp_rw [hterm,gaussSum,Finset.mul_sum,AddChar.mulShift_apply,F]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [mul_comm (e n) a]
    ring
  have heq (χ : MulChar R ℂ) (hχ : PrimitiveOnCongruenceKernels χ) :
      (Fintype.card R : ℝ) * ‖∑ n ∈ S, b n * χ (e n)‖^2 =
        ‖∑ a : R, χ⁻¹ a * F a‖^2 := by
    rw [← hconv χ hχ, norm_mul, mul_pow,
      finite_gauss_norm_sq_of_primitive_congruence χ⁻¹ ψ hψ hchar
        (primitive_congruence_inv hχ)]
  calc
    _ = ∑ χ ∈ J, ‖∑ a : R, χ⁻¹ a * F a‖^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun χ hχ => heq χ (hJ χ hχ))
    _ ≤ ∑ χ : MulChar R ℂ, ‖∑ a : R, χ⁻¹ a * F a‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := finite_multiplicative_parseval F

end Characters
end RootTwoDot.GoldenGauss

end

section
namespace RootTwoDot.GoldenModulus
open HinzBridge GoldenGauss
open scoped Classical
abbrev GZ := QuadraticAlgebra ℤ 1 2
abbrev GMod (d : GZ) := GZ ⧸ Ideal.span ({d} : Set GZ)

theorem golden_quotient_card (d : GZ) :
    Nat.card (GMod d) = (QuadraticAlgebra.norm d).natAbs := by
  let : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr discr_not_square
  let : IsPrincipalIdealRing GZ := golden_principal_ideals
  let : IsDedekindDomain GZ := inferInstance
  let : Infinite GZ := Module.Free.infinite ℤ GZ
  change Submodule.cardQuot (Ideal.span ({d} : Set GZ)) = _
  rw [← Ideal.absNorm_apply, Ideal.absNorm_span_singleton, Algebra.norm_quadraticAlgebra_apply]

noncomputable abbrev fintypeGMod {d : GZ} (hd : d ≠ 0) : Fintype (GMod d) := by
  haveI : Finite (GMod d) := Nat.finite_of_card_ne_zero (by
    rw [golden_quotient_card]
    exact Int.natAbs_ne_zero.mpr (norm_ne_zero hd))
  exact Fintype.ofFinite _

theorem card_mulchar_eq_card_units (R : Type*) [CommRing R] [Fintype R] [Fintype Rˣ]
    [Fintype (MulChar R ℂ)] : Fintype.card (MulChar R ℂ) = Fintype.card Rˣ := by
  have : NeZero (Monoid.exponent Rˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent Rˣ) :=
    ⟨⟨Complex.exp (2 * Real.pi * Complex.I / (Monoid.exponent Rˣ)),
      Complex.isPrimitiveRoot_exp _ (NeZero.ne _)⟩,inferInstance⟩
  rw [← Nat.card_eq_fintype_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
    Nat.card_eq_fintype_card]

set_option maxHeartbeats 1200000 in

theorem golden_modulus_gauss_bound {d : GZ} [Fintype (GMod d)]
    [Fintype (MulChar (GMod d) ℂ)] {ι : Type*} (S : Finset ι) (e : ι → GMod d)
    (b : ι → ℂ) (ψ : AddChar (GMod d) ℂ) (hψ : ψ.IsPrimitive)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, PrimitiveOnCongruenceKernels χ) :
    (((QuadraticAlgebra.norm d).natAbs : ℝ) / (Fintype.card (GMod d)ˣ : ℝ)) *
      (∑ χ ∈ J, ‖∑ n ∈ S, b n * χ (e n)‖^2) ≤
        ∑ a : (GMod d)ˣ, ‖∑ n ∈ S, b n * ψ ((a : GMod d)*e n)‖^2 := by
  have hchar : 0 < ringChar (GMod d) := Nat.pos_of_ne_zero (CharP.ringChar_ne_zero_of_finite _)
  have h := finite_multiplicative_to_additive S e b ψ hψ hchar J hJ
  rw [Fintype.card_eq_nat_card (α:=GMod d), golden_quotient_card,
      card_mulchar_eq_card_units] at h
  have hphi : (0 : ℝ) < Fintype.card (GMod d)ˣ := by
    exact_mod_cast Fintype.card_pos (α := (GMod d)ˣ)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hphi).mpr
  conv_rhs => rw [mul_comm]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_of_eq
  symm
  refine Finset.sum_nbij (fun u : (GMod d)ˣ => (u : GMod d)) ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u.isUnit⟩
  · intro u _ v _ h
    exact Units.ext h
  · intro a ha
    have hu := (Finset.mem_filter.mp ha).2
    exact ⟨hu.unit,Finset.mem_univ _,hu.unit_spec⟩
  · intro a _
    rfl

end RootTwoDot.GoldenModulus

end

section
namespace RootTwoDot.HinzVaughan
open IncidenceAlgebra
open scoped Classical BigOperators

section Poset
variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
abbrev IA (α : Type*) [PartialOrder α] := IncidenceAlgebra ℝ α

noncomputable def low (w : α→ℝ) (U : ℝ) (f : IA α) : IA α where
  toFun a b := if w a ≤ U*w b then f a b else 0
  eq_zero_of_not_le' := by intro a b h; split_ifs <;> simp [apply_eq_zero_of_not_le h]

noncomputable def logKernel (w : α→ℝ) : IA α where
  toFun a b := if a≤b then Real.log (w a) - Real.log (w b) else 0
  eq_zero_of_not_le' := by intro a b h; simp [h]

noncomputable def mangoldt (w : α→ℝ) : IA α := mu ℝ * logKernel w

theorem sum_mangoldt_eq_log (w : α→ℝ) : zeta ℝ * mangoldt w = logKernel w := by
  rw [mangoldt, ←mul_assoc,zeta_mul_mu,one_mul]

def FourTermsStatement (w : α→ℝ) (U : ℝ) : Prop :=
    let Λ := mangoldt w
    let G := low w U (mu ℝ)
    let L := low w U Λ
    let Z : IA α := zeta ℝ
    Λ = L - G*Z*L + G*logKernel w - (G*Z-1)*(Λ-L)

theorem four_terms (w : α→ℝ) (U : ℝ) :
    let Λ := mangoldt w
    let G := low w U (mu ℝ)
    let L := low w U Λ
    let Z : IA α := zeta ℝ
    Λ = L - G*Z*L + G*logKernel w - (G*Z-1)*(Λ-L) := by
  dsimp only
  rw [←sum_mangoldt_eq_log w]
  simp only [sub_mul,mul_sub,one_mul,←mul_assoc]
  abel

theorem small_mobius_remainder (w : α→ℝ) (hw : Antitone w) {U : ℝ} (hU : 0≤U)
    {a b : α} (h : w a ≤ U*w b) :
    (low w U (mu ℝ) * zeta ℝ - 1 : IA α) a b = 0 := by
  have hs : (low w U (mu ℝ) * zeta ℝ : IA α) a b = (mu ℝ * zeta ℝ : IA α) a b := by
    rw [IncidenceAlgebra.mul_apply,IncidenceAlgebra.mul_apply]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := (Finset.mem_Icc.mp hk).2
    have hcut := h.trans (mul_le_mul_of_nonneg_left (hw hk') hU)
    simp [low,hcut]
  rw [IncidenceAlgebra.sub_apply, hs, mu_mul_zeta, sub_self]

def DoubleHighStatement (w : α→ℝ) (U : ℝ) (a b : α) : Prop :=
    let Λ := mangoldt w
    let T : IA α := low w U (mu ℝ) * zeta ℝ - 1
    (T*(Λ-low w U Λ)) a b =
      ∑ k∈Finset.Icc a b, if U*w k < w a ∧ U*w b < w k then T a k * Λ k b else 0

theorem typeII_exact (w : α→ℝ) (hw : Antitone w) {U : ℝ} (hU : 0≤U)
    (a b : α) :
    let Λ := mangoldt w
    let T : IA α := low w U (mu ℝ) * zeta ℝ - 1
    (T*(Λ-low w U Λ)) a b =
      ∑ k∈Finset.Icc a b, if U*w k < w a ∧ U*w b < w k then T a k * Λ k b else 0 := by
  dsimp only
  rw [IncidenceAlgebra.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hak : w a ≤ U*w k
  · rw [small_mobius_remainder w hw hU hak]
    simp [not_lt_of_ge hak]
  · by_cases hkb : w k ≤ U*w b
    · simp [low,IncidenceAlgebra.sub_apply,hkb, not_lt_of_ge hkb]
    · simp [low,IncidenceAlgebra.sub_apply,hkb,lt_of_not_ge hak,lt_of_not_ge hkb]

end Poset

abbrev GI := GoldenModulus.GZ

private noncomputable instance : IsDomain GI := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GI := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GI := Module.Free.infinite ℤ GI
private noncomputable instance goldenFiniteQ : Ring.HasFiniteQuotients GI where
  finiteQuotient := by
    intro I hI
    obtain ⟨t,ht⟩ := (inferInstance : I.IsPrincipal).principal
    change I = Ideal.span ({t} : Set GI) at ht
    have ht0 : t ≠ 0 := by rintro rfl; exact hI (ht.trans Ideal.span_singleton_zero)
    rw [ht]
    let := GoldenModulus.fintypeGMod ht0
    exact Finite.of_fintype (GoldenModulus.GMod t)

noncomputable def normI (I : Ideal GI) : ℝ := Nat.card (GI ⧸ I)

theorem normI_mul (a b : Ideal GI) : normI (a*b) = normI a * normI b := by
  simp only [normI,←Ideal.absNorm_eq_natCard, map_mul,Nat.cast_mul]

abbrev DivWindow (t : GI) := { I : Ideal GI // t∈I }

noncomputable instance windowFinite (t : GI) [NeZero t] : Fintype (DivWindow t) :=
  (Ring.HasFiniteQuotients.finite_setOfPred_mem t (NeZero.ne t)).fintype

noncomputable instance windowLocallyFinite (t : GI) [NeZero t] : LocallyFiniteOrder (DivWindow t) :=
  Fintype.toLocallyFiniteOrder

noncomputable def windowNorm (t : GI) (I : DivWindow t) := normI I.1

theorem windowNorm_pos (t : GI) [NeZero t] (a : DivWindow t) : 0<windowNorm t a := by
  have hne : a.1 ≠ ⊥ := by
    intro h
    exact NeZero.ne t (Ideal.mem_bot.mp (h ▸ a.2))
  dsimp only [windowNorm,normI]
  rw [← Ideal.absNorm_eq_natCard,Nat.cast_pos]
  exact Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hne)

theorem windowNorm_antitone (t : GI) [NeZero t] : Antitone (windowNorm t) := by
  intro a b hab
  have hd : b.1 ∣ a.1 := Ideal.dvd_iff_le.mpr hab
  have hw := map_dvd Ideal.absNorm hd
  have hh := windowNorm_pos t a
  dsimp only [windowNorm,normI] at hh ⊢
  simp only [← Ideal.absNorm_eq_natCard, Nat.cast_pos,Nat.cast_le] at hh ⊢
  exact Nat.le_of_dvd hh hw

theorem golden_ideal_vaughan (t : GI) [NeZero t] (U : ℝ) : FourTermsStatement (windowNorm t) U :=
  four_terms (α:=DivWindow t) (windowNorm t) U

theorem golden_ideal_vaughan_double_high (t : GI) [NeZero t] {U : ℝ} (hU : 0≤U)
    (a b : DivWindow t) : DoubleHighStatement (windowNorm t) U a b :=
  typeII_exact (windowNorm t) (windowNorm_antitone t) hU a b

theorem log_norm_prime_powers (I : Ideal GI) (hI : I ≠ ⊥) :
    let m := UniqueFactorizationMonoid.normalizedFactors I
    Real.log (normI I) =
      ∑ p ∈ m.toFinset, ∑ _k ∈ Finset.range (m.count p), Real.log (normI p) := by
  classical
  let m := UniqueFactorizationMonoid.normalizedFactors I
  have hm : m.prod = I := Ideal.prod_normalizedFactors_eq_self hI
  have hp (p : Ideal GI) (h : p∈m.toFinset) : normI p ≠ 0 := by
    have hp0 := (UniqueFactorizationMonoid.prime_of_normalized_factor p
      (Multiset.mem_toFinset.mp h)).ne_zero
    rw [normI, ← Ideal.absNorm_eq_natCard, Nat.cast_ne_zero]
    exact Ideal.absNorm_eq_zero_iff.not.mpr hp0
  let φ : Ideal GI →* ℝ :=
    { toFun := normI
      map_one' := by simp [normI]
      map_mul' := normI_mul }
  have H := congrArg (fun d => Real.log (φ d)) hm
  rw [map_multiset_prod, Finset.prod_multiset_map_count] at H
  change Real.log (∏ p∈m.toFinset, normI p ^ m.count p) = Real.log (normI I) at H
  rw [Real.log_prod (fun p h=>pow_ne_zero (m.count p) (hp p h))] at H
  change _ = ∑ p ∈ m.toFinset, ∑ _k ∈ Finset.range (m.count p), Real.log (normI p)
  rw [← H]
  simp [Real.log_pow]

end RootTwoDot.HinzVaughan

namespace RootTwoDot.HinzVaughan
open UniqueFactorizationMonoid
open scoped Classical BigOperators

noncomputable def lambdaI (a : Ideal GI) : ℝ :=
  if h : ∃ p : Ideal GI, Prime p ∧ ∃ n : ℕ, a=p^(n+1)
    then Real.log (normI h.choose) else 0

theorem prime_power_unique {p q : Ideal GI} (hp : Prime p) (hq : Prime q)
    {i j : ℕ} (he : p^(i+1)=q^(j+1)) : p=q ∧ i=j := by
  have hdiv : p ∣ q^(j+1) := he ▸ dvd_pow_self p (by omega : i+1 ≠ 0)
  have hpow := hp.dvd_of_dvd_pow hdiv
  have hsame : p=q := associated_iff_eq.mp (hp.irreducible.associated_of_dvd hq.irreducible hpow)
  subst q
  exact ⟨rfl, Nat.succ.inj ((pow_inj_of_not_isUnit hp.not_isUnit hp.ne_zero).mp he)⟩

theorem lambdaI_power (p : Ideal GI) (hp : Prime p) (n : ℕ) :
    lambdaI (p^(n+1))=Real.log (normI p) := by
  have H : ∃ q : Ideal GI, Prime q ∧ ∃ j : ℕ, p^(n+1)=q^(j+1) := ⟨p,hp,n,rfl⟩
  rw [lambdaI,dite_eq_left H]
  obtain ⟨j,hj⟩ := H.choose_spec.2
  rw [←(prime_power_unique hp H.choose_spec.1 hj).1]

theorem power_dvd_iff_count {I p : Ideal GI} (hI : I≠⊥) (hp : Prime p) (k : ℕ) :
    p^k ∣ I ↔ k≤(normalizedFactors I).count p := by
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hp.ne_zero) hI,
    normalizedFactors_pow, normalizedFactors_irreducible hp.irreducible,
    Multiset.nsmul_singleton,←Multiset.le_count_iff_replicate_le]
  simp

theorem lambdaI_divisor_sum (I : Ideal GI) (hI : I≠⊥) (S : Finset (Ideal GI))
    (hS : ∀ a, a∈S ↔ a∣I) :
    (∑ a∈S, lambdaI a) = Real.log (normI I) := by
  classical
  let m := normalizedFactors I
  let P := m.toFinset.sigma (fun p=>Finset.range (m.count p))
  let f (z : (p : Ideal GI) × ℕ) := z.1 ^ (z.2+1)
  have H {z} (hz : z∈P) : Prime z.1 ∧ z.2<m.count z.1 := by
    have h := Finset.mem_sigma.mp hz
    exact ⟨prime_of_normalized_factor _ (Multiset.mem_toFinset.mp h.1), Finset.mem_range.mp h.2⟩
  have hs : P.image f ⊆ S := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    exact (hS _).mpr ((power_dvd_iff_count hI (H hz).1 (z.2+1)).mpr (H hz).2)
  have hzero (a : Ideal GI) (ha : a∈S) (hnot : a∉P.image f) : lambdaI a=0 := by
    unfold lambdaI
    split_ifs with h
    · exfalso; apply hnot
      obtain ⟨p,hp,n,rfl⟩ := h
      have hct := (power_dvd_iff_count hI hp (n+1)).mp ((hS _).mp ha)
      have hmem : p∈m := Multiset.count_pos.mp (by change 0<(normalizedFactors I).count p; omega)
      exact Finset.mem_image.mpr ⟨⟨p,n⟩,Finset.mem_sigma.mpr
        ⟨Multiset.mem_toFinset.mpr hmem,Finset.mem_range.mpr hct⟩,rfl⟩
    · rfl
  rw [←Finset.sum_subset hs hzero, Finset.sum_image]
  · rw [log_norm_prime_powers I hI, Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro n _
    exact lambdaI_power p (prime_of_normalized_factor _ (Multiset.mem_toFinset.mp hp)) n
  · rintro ⟨p,i⟩ hi ⟨q,j⟩ hj he
    obtain ⟨rfl,rfl⟩ := prime_power_unique (H hi).1 (H hj).1 he
    rfl

end RootTwoDot.HinzVaughan

namespace RootTwoDot.HinzVaughan
open IncidenceAlgebra
open scoped Classical BigOperators

noncomputable def quotI (a b : Ideal GI) : Ideal GI :=
  if h : a≤b then (Ideal.dvd_iff_le.mpr h).choose else 0

theorem quotI_spec {a b : Ideal GI} (h : a≤b) : a = b*quotI a b := by
  rw [quotI, dite_eq_left h]
  exact (Ideal.dvd_iff_le.mpr h).choose_spec

theorem window_ne_zero (t : GI) [NeZero t] (a : DivWindow t) : a.1 ≠ (0:Ideal GI) :=
  by
  intro h
  change a.1 = ⊥ at h
  exact NeZero.ne t (Ideal.mem_bot.mp (h ▸ a.2))

noncomputable def standardKernel (t : GI) : IA (DivWindow t) where
  toFun a b := if a≤b then lambdaI (quotI a.1 b.1) else 0
  eq_zero_of_not_le' := by intro a b h; simp [h]

theorem usual_kernel_zeta (t : GI) [NeZero t] :
    (zeta ℝ : IA (DivWindow t)) * standardKernel t = logKernel (windowNorm t) := by
  classical
  apply IncidenceAlgebra.ext
  intro a b hab
  let D := quotI a.1 b.1
  let f (k : DivWindow t) := quotI k.1 b.1
  let S := (Finset.Icc a b).image f
  have hb := window_ne_zero t b
  have ha := window_ne_zero t a
  have hd : a.1 = b.1*D := quotI_spec hab
  have hD : D ≠ 0 := by intro e; exact ha (by rw [hd,e,mul_zero])
  have hS (d : Ideal GI) : d∈S ↔ d∣D := by
    constructor
    · intro hy
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hak,hkb⟩ := Finset.mem_Icc.mp hk
      obtain ⟨e,he⟩ := Ideal.dvd_iff_le.mpr (show a.1≤k.1 from hak)
      have hkf : k.1 = b.1*f k := quotI_spec hkb
      exact ⟨e, mul_left_cancel₀ hb (calc
        b.1*D = a.1 := hd.symm
        _ = k.1*e := he
        _ = b.1*(f k*e) := by rw [hkf,mul_assoc])⟩
    · rintro ⟨e,he⟩
      have hadd : a.1 = (b.1*d)*e := by rw [hd,he,mul_assoc]
      have hak : a.1 ≤ b.1*d := Ideal.dvd_iff_le.mp ⟨e,hadd⟩
      have hkb : b.1*d ≤ b.1 := Ideal.mul_le_left
      let k : DivWindow t := ⟨b.1*d,hak a.2⟩
      refine Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨hak,hkb⟩,?_⟩
      exact mul_left_cancel₀ hb (quotI_spec hkb).symm
  have hii : Set.InjOn f (Finset.Icc a b : Finset (DivWindow t)) := by
    intro k hk l hl hkl
    apply Subtype.ext
    have ek : k.1 = b.1*f k := quotI_spec (Finset.mem_Icc.mp hk).2
    have el : l.1 = b.1*f l := quotI_spec (Finset.mem_Icc.mp hl).2
    rw [ek,el,hkl]
  have hBD : 0<normI D := by
    rw [normI,←Ideal.absNorm_eq_natCard,Nat.cast_pos]
    exact Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD)
  have hpd : Real.log (normI D) = Real.log (windowNorm t a)-Real.log (windowNorm t b) := by
    have eq := congrArg (fun x => Real.log (normI x)) hd
    change Real.log (normI a.1) = Real.log (normI (b.1*D)) at eq
    have hbpos : 0<normI b.1 := windowNorm_pos t b
    rw [normI_mul,Real.log_mul hbpos.ne' hBD.ne'] at eq
    change _ = Real.log (normI a.1)-Real.log (normI b.1)
    linarith
  calc
    _ = ∑ k∈Finset.Icc a b, lambdaI (f k) := by
      rw [IncidenceAlgebra.mul_apply]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [IncidenceAlgebra.zeta_of_le (Finset.mem_Icc.mp hk).1, standardKernel,
        IncidenceAlgebra.coe_mk, ite_eq_left (Finset.mem_Icc.mp hk).2,one_mul,f]
    _ = ∑ d∈S,lambdaI d := (Finset.sum_image hii).symm
    _ = Real.log (normI D) := lambdaI_divisor_sum D hD S hS
    _ = _ := by simpa [logKernel,hab] using hpd

theorem mangoldt_eq_standard (t : GI) [NeZero t] :
    mangoldt (windowNorm t) = standardKernel t := by
  rw [mangoldt,←usual_kernel_zeta t,←mul_assoc,mu_mul_zeta]
  apply IncidenceAlgebra.ext
  intro a b hab
  rw [IncidenceAlgebra.mul_apply]
  simp [IncidenceAlgebra.one_apply,hab]

theorem standard_mangoldt_apply (t : GI) [NeZero t] {a b : DivWindow t} (hab : a≤b) :
    mangoldt (windowNorm t) a b = lambdaI (quotI a.1 b.1) := by
  rw [mangoldt_eq_standard]
  simp [standardKernel,hab]

end RootTwoDot.HinzVaughan

end

section
namespace RootTwoDot.HinzMobius
open HinzVaughan UniqueFactorizationMonoid
open scoped Classical BigOperators

noncomputable def muI (I : Ideal GI) : ℝ :=
  if (normalizedFactors I).Nodup then (-1:ℝ)^(normalizedFactors I).card else 0

theorem abs_muI_le (I : Ideal GI) : |muI I| ≤ 1 := by
  unfold muI; split_ifs <;> simp [abs_pow]

theorem alternating_subset_sum {α : Type*} (S : Finset α) :
    (∑ T∈S.powerset, (-1:ℝ)^T.card) = (if S.Nonempty then 0 else 1) := by
  classical
  have h := Finset.prod_add_one (f:=fun _ : α => (-1:ℝ)) S
  simp only [neg_add_cancel,Finset.prod_const] at h
  rw [←h]
  by_cases hs : S.Nonempty
  · simp [hs,Finset.card_ne_zero.mpr hs]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem muI_divisor_sum (I : Ideal GI) (hI : I≠⊥) (S : Finset (Ideal GI))
    (hS : ∀ a, a∈S ↔ a∣I) :
    (∑ a∈S, muI a) = if I=1 then 1 else 0 := by
  classical
  let m := normalizedFactors I
  let F : Finset (Ideal GI) → Ideal GI := fun U=>U.val.prod
  have spec (U : Finset (Ideal GI)) (hU : U∈m.toFinset.powerset) :
      normalizedFactors (F U)=U.val := by
    apply normalizedFactors_prod_eq_self_of_subset (a:=I)
    intro p hp
    exact Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hU (show p∈U from hp))
  have hinj : Set.InjOn F (m.toFinset.powerset : Finset (Finset (Ideal GI))) := by
    intro U hU V hV hUV; apply Finset.val_inj.mp
    rw [←spec U hU,←spec V hV,hUV]
  have hSsub : m.toFinset.powerset.image F ⊆ S := by
    intro I' hi
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hi
    apply (hS _).mpr
    have hnon : F U ≠ 0 := by
      dsimp [F]
      apply Multiset.prod_ne_zero
      intro hp
      have hp' : (0:Ideal GI) ∈ normalizedFactors I := Multiset.mem_toFinset.mp
        (Finset.mem_powerset.mp hU (show (0:Ideal GI)∈U from hp))
      exact (prime_of_normalized_factor _ hp').ne_zero rfl
    rw [dvd_iff_normalizedFactors_le_normalizedFactors hnon hI, spec U hU]
    apply (Multiset.le_iff_subset U.nodup).mpr
    intro p hp
    exact Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hU (show p∈U from hp))
  have hzero (a : Ideal GI) (ha : a∈S) (hn : a∉m.toFinset.powerset.image F) : muI a=0 := by
    have hd := (hS a).mp ha
    have ha0 : a≠0 := by rintro rfl; exact hI (zero_dvd_iff.mp hd)
    have hall := (dvd_iff_normalizedFactors_le_normalizedFactors ha0 hI).mp hd
    unfold muI
    split_ifs with h
    · exfalso; apply hn
      let U := (normalizedFactors a).toFinset
      have hU : U⊆m.toFinset := by
        intro p hp
        exact Multiset.mem_toFinset.mpr (Multiset.subset_of_le hall (Multiset.mem_toFinset.mp hp))
      refine Finset.mem_image.mpr ⟨U,Finset.mem_powerset.mpr hU,?_⟩
      dsimp [F,U]
      simpa [h.dedup] using Ideal.prod_normalizedFactors_eq_self ha0
    · rfl
  rw [← Finset.sum_subset hSsub hzero,Finset.sum_image hinj]
  calc
    _ = ∑ U∈m.toFinset.powerset,(-1:ℝ)^U.card := by
      apply Finset.sum_congr rfl
      intro U hu
      simp [muI,spec U hu,U.nodup]
    _ = _ := by
      rw [alternating_subset_sum]
      by_cases h : I=1
      · subst I; simp [m]
      · have hm : m≠0 := by
          intro e
          have hp := Ideal.prod_normalizedFactors_eq_self hI
          change m.prod=I at hp
          exact h (by simpa only [e,Multiset.prod_zero] using hp.symm)
        have hne : m.toFinset.Nonempty := by
          obtain ⟨p,hp⟩ := Multiset.exists_mem_of_ne_zero hm
          exact ⟨p,Multiset.mem_toFinset.mpr hp⟩
        rw [ite_eq_left hne,ite_eq_right h]

open IncidenceAlgebra

noncomputable def scalarKernel (F : Ideal GI → ℝ) (t : GI) : IA (DivWindow t) where
  toFun a b := if a≤b then F (quotI a.1 b.1) else 0
  eq_zero_of_not_le' := by intro a b h; simp [h]

theorem zeta_scalar (t : GI) [NeZero t] {a b : DivWindow t} (hab : a ≤ b)
    (F G : Ideal GI → ℝ) (hG : ∀ D : Ideal GI, D≠⊥ → ∀ S : Finset (Ideal GI),
      (∀ e, e∈S ↔ e∣D) → (∑ e∈S, F e) = G D) :
    ((zeta ℝ : IA (DivWindow t)) * scalarKernel F t) a b =
      G (quotI a.1 b.1) := by
  classical
  let D := quotI a.1 b.1
  let f (k : DivWindow t) := quotI k.1 b.1
  let S := (Finset.Icc a b).image f
  have hb := window_ne_zero t b
  have ha := window_ne_zero t a
  have hd : a.1 = b.1*D := quotI_spec hab
  have hD : D ≠ 0 := by intro e; exact ha (by rw [hd,e,mul_zero])
  have hS (d : Ideal GI) : d∈S ↔ d∣D := by
    constructor
    · intro hy
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hak,hkb⟩ := Finset.mem_Icc.mp hk
      obtain ⟨e,he⟩ := Ideal.dvd_iff_le.mpr (show a.1≤k.1 from hak)
      have hkf : k.1 = b.1*f k := quotI_spec hkb
      exact ⟨e, mul_left_cancel₀ hb (calc
        b.1*D = a.1 := hd.symm
        _ = k.1*e := he
        _ = b.1*(f k*e) := by rw [hkf,mul_assoc])⟩
    · rintro ⟨e,he⟩
      have hadd : a.1 = (b.1*d)*e := by rw [hd,he,mul_assoc]
      have hak : a.1 ≤ b.1*d := Ideal.dvd_iff_le.mp ⟨e,hadd⟩
      have hkb : b.1*d ≤ b.1 := Ideal.mul_le_left
      let k : DivWindow t := ⟨b.1*d,hak a.2⟩
      refine Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨hak,hkb⟩,?_⟩
      exact mul_left_cancel₀ hb (quotI_spec hkb).symm
  have hii : Set.InjOn f (Finset.Icc a b : Finset (DivWindow t)) := by
    intro k hk l hl hkl
    apply Subtype.ext
    have ek : k.1 = b.1*f k := quotI_spec (Finset.mem_Icc.mp hk).2
    have el : l.1 = b.1*f l := quotI_spec (Finset.mem_Icc.mp hl).2
    rw [ek,el,hkl]
  calc
    _ = ∑ k∈Finset.Icc a b, F (f k) := by
      rw [IncidenceAlgebra.mul_apply]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [IncidenceAlgebra.zeta_of_le (Finset.mem_Icc.mp hk).1, scalarKernel,
        IncidenceAlgebra.coe_mk, ite_eq_left (Finset.mem_Icc.mp hk).2,one_mul,f]
    _ = ∑ d∈S,F d := (Finset.sum_image hii).symm
    _ = _ := hG D hD S hS

theorem zeta_scalar_muI (t : GI) [NeZero t] :
    (zeta ℝ : IA (DivWindow t)) * scalarKernel muI t = 1 := by
  apply IncidenceAlgebra.ext
  intro a b hab
  rw [zeta_scalar t hab muI (fun e=>if e=1 then 1 else 0) muI_divisor_sum]
  have hb := window_ne_zero t b
  have hd := quotI_spec (show a.1≤b.1 from hab)
  have hiff : quotI a.1 b.1=1 ↔ a=b := by
    constructor
    · intro h
      apply Subtype.ext
      simpa only [h,mul_one] using hd
    · rintro rfl
      exact mul_left_cancel₀ hb (by rw [←hd,mul_one])
  simp only [IncidenceAlgebra.one_apply,hiff]

theorem incidence_mu_eq_scalar (t : GI) [NeZero t] :
    (mu ℝ : IA (DivWindow t)) = scalarKernel muI t := by
  calc
    _ = mu ℝ * ((zeta ℝ : IA (DivWindow t)) * scalarKernel muI t) := by
      rw [zeta_scalar_muI]; exact (mul_one _).symm
    _ = _ := by rw [←mul_assoc, mu_mul_zeta]; exact one_mul _

theorem incidence_mu_abs_le_one (t : GI) [NeZero t] (a b : DivWindow t) :
    |(mu ℝ : IA (DivWindow t)) a b| ≤ 1 := by
  rw [incidence_mu_eq_scalar]
  by_cases h : a≤b
  · simpa [scalarKernel,h] using abs_muI_le (quotI a.1 b.1)
  · simp [scalarKernel,h]

end RootTwoDot.HinzMobius

end
