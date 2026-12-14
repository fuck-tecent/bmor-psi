import Mathlib

open IsLocalRing KaehlerDifferential

namespace MGPAuxMPTLocalSmoothReduced

variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]

private lemma nat_unit (K : Type*) [Field K] [CharZero K] [Algebra K A]
    {j : ℕ} (hj : j ≠ 0) : IsUnit (j : A) := by
  simpa only [map_natCast] using
    ((isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hj : (j : K) ≠ 0)).map (algebraMap K A))

private lemma nil_derivative (d : Derivation K A A) {x : A} (hx : IsNilpotent x) :
    IsNilpotent (d x) := by
  obtain ⟨k,hk⟩ := hx
  suffices ∀ j : ℕ, x ^ k * d x ^ j = 0 → IsNilpotent (d x) by
    exact this 0 (by rw [hk,zero_mul])
  clear hk
  induction k with
  | zero =>
    intro j hj
    exact ⟨j,by simpa only [pow_zero,one_mul] using hj⟩
  | succ k ih =>
    intro j hj
    apply ih (1+j+j)
    have he := congrArg (fun y => d y * d x ^ j) hj
    simp only [map_zero,zero_mul,d.leibniz (x^(k+1)) (d x ^ j),d.leibniz_pow x (k+1),
      nsmul_eq_mul,smul_eq_mul,Nat.succ_sub_one] at he
    apply (nat_unit K (A := A) (Nat.succ_ne_zero k)).mul_left_cancel
    rw [mul_zero]
    calc
      _ = (x^(k+1) * d (d x ^ j) + d x ^ j *
            ((↑(k+1 : ℕ) : A) * (x^k * d x))) * d x ^ j -
          x^(k+1) * d x ^ j * d (d x ^ j) := by simp only [pow_add,pow_one]; ring
      _ = 0 := by rw [he,hj,zero_mul,sub_zero]

omit [CharZero K] in
private lemma euler (I : Ideal A) (d : Derivation K A A)
    (h₀ : ∀ x, d x ∈ I) (h₁ : ∀ x ∈ I, d x - x ∈ I^2) :
    ∀ (n : ℕ) (x : A), x ∈ I ^ n → d x - (n : A) * x ∈ I ^ (n+1) := by
  intro n
  induction n with
  | zero =>
    intro x _
    simpa only [Nat.cast_zero,zero_mul,sub_zero,Nat.zero_add,pow_one] using h₀ x
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have hr : d (a*b) - (↑(n+1 : ℕ) : A)*(a*b) =
          (d a - (n : A)*a)*b + a*(d b - b) := by
        rw [d.leibniz,smul_eq_mul,smul_eq_mul,Nat.cast_add,Nat.cast_one]
        ring
      rw [hr]
      apply add_mem
      · rw [pow_succ I (n+1)]
        exact Ideal.mul_mem_mul (ih a ha) hb
      · rw [pow_add I n 2]
        exact Ideal.mul_mem_mul ha (h₁ b hb)
    · intro a b ha hb
      rw [map_add,mul_add,add_sub_add_comm]
      exact add_mem ha hb

lemma local_smooth_reduced (K : Type*) [Field K] [CharZero K] (A : Type*) [CommRing A]
    [Algebra K A] [IsNoetherianRing A] [IsLocalRing A]
    [Algebra.EssFiniteType K A] [Algebra.FormallySmooth K A] : IsReduced A := by
  classical
  have hs : Function.Surjective (algebraMap A (ResidueField A)) := residue_surjective
  have _ : Algebra.EssFiniteType K (ResidueField A) :=
    Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom K A (ResidueField A)) hs
  have hsm : Algebra.FormallySmooth K (ResidueField A) := inferInstance
  obtain ⟨l,hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := K) hs).mp hsm
  let I := RingHom.ker (algebraMap A (ResidueField A))
  have hIm : I = maximalIdeal A := by
    change RingHom.ker (residue A) = _
    exact ker_residue
  let j := TensorProduct.mk A (ResidueField A) Ω[A⁄K] 1
  obtain ⟨t,ht⟩ := Module.projective_lifting_property I.toCotangent (l ∘ₗ j)
    I.toCotangent_surjective
  let d : Derivation K A A := (I.subtype ∘ₗ t).compDer (D K A)
  have hd (x : A) : d x ∈ I := (t (D K A x)).2
  have hd' (x : A) (hx : x ∈ I) : d x - x ∈ I ^ 2 := by
    change (↑(t (D K A x)) : A) - (↑(⟨x,hx⟩ : I) : A) ∈ I ^ 2
    rw [← I.toCotangent_eq]
    calc
      _ = (l ∘ₗ j) (D K A x) := DFunLike.congr_fun ht (D K A x)
      _ = _ := DFunLike.congr_fun hl (I.toCotangent ⟨x,hx⟩)
  have _ : Module.Free A Ω[A⁄K] := Module.free_of_flat_of_isLocalRing
  let b := Module.Free.chooseBasis A Ω[A⁄K]
  have hdN {x : A} (hx : IsNilpotent x) (n : ℕ)
      (ih : ∀ y : A, IsNilpotent y → y ∈ I ^ n) : d x ∈ I ^ (n + 1) := by
    change (I.subtype ∘ₗ t) (D K A x) ∈ _
    rw [← b.linearCombination_repr (D K A x),Finsupp.linearCombination_apply,
      Finsupp.sum,map_sum,pow_succ]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul,smul_eq_mul]
    exact Ideal.mul_mem_mul (ih _ (nil_derivative ((b.coord i).compDer (D K A)) hx)) (t (b i)).2
  have hN : ∀ (n : ℕ) (x : A), IsNilpotent x → x ∈ I ^ n := by
    intro n
    induction n with
    | zero =>
      intro x _
      rw [pow_zero,Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ n ih =>
      intro x hx
      by_cases hn : n = 0
      · rw [hn,pow_one,hIm]
        apply (mem_maximalIdeal x).mpr
        intro hu
        obtain ⟨j,hj⟩ := hx
        have hu' := hu.pow j
        rw [hj] at hu'
        exact not_isUnit_zero hu'
      have hnx := sub_mem (hdN hx n ih) (euler I d hd hd' n x (ih x hx))
      rw [sub_sub_cancel] at hnx
      obtain ⟨a,ha⟩ := isUnit_iff_exists_inv'.mp (nat_unit K (A := A) hn)
      simpa only [← mul_assoc,ha,one_mul] using (I ^ (n+1)).mul_mem_left a hnx
  constructor
  intro x hx
  apply IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal A) A) x
  intro n
  apply SModEq.zero.mpr
  rw [Ideal.smul_eq_mul,Ideal.mul_top,← hIm]
  exact hN n x hx

theorem smooth_reduced (K : Type*) [Field K] [CharZero K] (A : Type*) [CommRing A]
    [Algebra K A] [Algebra.Smooth K A] : IsReduced A := by
  have _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  apply isReduced_ofLocalizationMaximal A
  intro J hJ
  exact local_smooth_reduced K (Localization.AtPrime J)

end MGPAuxMPTLocalSmoothReduced


namespace MGPAuxMPTLocalGeometry

open AlgebraicGeometry CategoryTheory

variable {Ω : Type} [Field Ω]

lemma reduced_scheme [CharZero Ω] {P : Scheme.{0}}
    (p : P ⟶ Spec (CommRingCat.of Ω)) [Smooth p] : AlgebraicGeometry.IsReduced P := by
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover P P.affineOpenCover.openCover).mpr
  intro i
  let A := P.affineOpenCover.X i
  let j : Spec A ⟶ P := P.affineOpenCover.f i
  have _ : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (P.affineOpenCover.openCover.f i))
  obtain ⟨a,ha⟩ := Spec.map_surjective (j ≫ p)
  let _ : Algebra Ω A := a.hom.toAlgebra
  have _ : Algebra.Smooth Ω A := by
    change a.hom.Smooth
    apply (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := a)).mp
    rw [ha]
    infer_instance
  exact (affine_isReduced_iff A).mpr (MGPAuxMPTLocalSmoothReduced.smooth_reduced Ω A)

end MGPAuxMPTLocalGeometry
