import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportBasis
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportResidues
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportJets
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Perfect
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportTwist
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportVariance

/- CrtAverage -/
namespace Chowla02
open Polynomial Finset

noncomputable def crtAverage (B : R3) (f : R3 → R3 → ℂ) : ℂ :=
  ((3:ℂ)^(4*B.natDegree))⁻¹ * ∑ x ∈ basisBox (2*B.natDegree),
    ∑ y ∈ basisBox (2*B.natDegree), f x y

def CrtPeriodic (P : R3) (f : R3 → R3 → ℂ) : Prop :=
  ∀ x y x' y' : R3, P^2 ∣ x-x' → P^2 ∣ y-y' → f x y = f x' y'

end Chowla02

/- CrtAverageProd -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {P Q : R3}

/-- Reduction to two coprime square moduli parametrizes the full product
of the two residue boxes, including when either modulus is a unit. -/
theorem crt_sum_mul (hP : P.Monic) (hQ : Q.Monic) (hc : IsCoprime P Q)
    (f g : R3 → ℂ)
    (hf : ∀ x y : R3, P^2 ∣ x-y → f x = f y)
    (hg : ∀ x y : R3, Q^2 ∣ x-y → g x = g y) :
    (∑ x ∈ basisBox (2*(P*Q).natDegree), f x * g x) =
      (∑ x ∈ basisBox (2*P.natDegree), f x) * (∑ x ∈ basisBox (2*Q.natDegree), g x) := by
  let M := basisBox (2*(P*Q).natDegree)
  let ρ (x : R3) := (x %ₘ (P^2), x %ₘ (Q^2))
  have hd {A : R3} (ha : A.Monic) (x y : R3)
      (he : x %ₘ (A^2) = y %ₘ (A^2)) : A^2 ∣ x-y := by
    rw [← modByMonic_eq_zero_iff_dvd (ha.pow 2), sub_modByMonic, he, sub_self]
  have hi : Set.InjOn ρ (↑M : Set R3) := by
    intro x hx y hy he
    have hc' : IsCoprime (P^2) (Q^2) := hc.pow_left.pow_right
    have hdiv := hc'.mul_dvd (hd hP x y (congrArg Prod.fst he))
      (hd hQ x y (congrArg Prod.snd he))
    rw [← mul_pow] at hdiv
    apply sub_eq_zero.mp
    by_contra hn
    have hlow := natDegree_le_of_dvd hdiv hn
    rw [natDegree_pow] at hlow
    have hhi := (natDegree_lt_iff_degree_lt hn).mpr
      ((degree_sub_le x y).trans_lt (max_lt ((basisBox_mem _ _).mp hx) ((basisBox_mem _ _).mp hy)))
    exact hhi.not_ge hlow
  have hm {A : R3} (ha : A.Monic) (x : R3) :
      x %ₘ (A^2) ∈ basisBox (2*A.natDegree) := by
    rw [basisBox_mem, ← ha.natDegree_pow, ← degree_eq_natDegree (ha.pow 2).ne_zero]
    exact degree_modByMonic_lt _ (ha.pow 2)
  have hi' : M.image ρ = basisBox (2*P.natDegree) ×ˢ basisBox (2*Q.natDegree) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨hm hP x, hm hQ x⟩
    · rw [card_image_of_injOn hi, card_product]
      unfold M
      rw [basisBox_card, basisBox_card, basisBox_card, natDegree_mul hP.ne_zero hQ.ne_zero,
        mul_add, pow_add]
  calc
    _ = ∑ z ∈ M.image ρ, f z.1 * g z.2 := by
      rw [sum_image hi]
      refine sum_congr rfl fun x _ => ?_
      exact congrArg₂ (· * ·) (hf _ _ (dvd_modByMonic_sub x (P^2))).symm
        (hg _ _ (dvd_modByMonic_sub x (Q^2))).symm
    _ = _ := by rw [hi',sum_product,sum_mul]; simp only [mul_sum]

theorem crtAverage_mul (hP : P.Monic) (hQ : Q.Monic) (hc : IsCoprime P Q)
    (f g : R3 → R3 → ℂ) (hf : CrtPeriodic P f) (hg : CrtPeriodic Q g) :
    crtAverage (P*Q) (fun x y => f x y * g x y) = crtAverage P f * crtAverage Q g := by
  have hi (x : R3) := crt_sum_mul hP hQ hc (f x) (g x)
    (fun y z h => hf x y x z (by simp) h) (fun y z h => hg x y x z (by simp) h)
  have ho := crt_sum_mul hP hQ hc
    (fun x => ∑ y ∈ basisBox (2*P.natDegree), f x y)
    (fun x => ∑ y ∈ basisBox (2*Q.natDegree), g x y)
    (fun x z h => sum_congr rfl fun y _ => hf x y z y h (by simp))
    (fun x z h => sum_congr rfl fun y _ => hg x y z y h (by simp))
  unfold crtAverage
  simp_rw [hi]
  rw [ho, natDegree_mul hP.ne_zero hQ.ne_zero, mul_add, pow_add, mul_inv_rev]
  ring

theorem CrtPeriodic.prod {S : Finset R3} (f : R3 → R3 → R3 → ℂ)
    (hf : ∀ P ∈ S, CrtPeriodic P (f P)) :
    CrtPeriodic (∏ P ∈ S, P) (fun x y => ∏ P ∈ S, f P x y) := by
  intro x y x' y' hx hy
  refine prod_congr rfl fun P hP => ?_
  have hd : P^2 ∣ (∏ Q ∈ S, Q)^2 := pow_dvd_pow_of_dvd (dvd_prod_of_mem (fun Q => Q) hP) 2
  exact hf P hP x y x' y' (hd.trans hx) (hd.trans hy)

theorem crtAverage_prod {S : Finset R3} (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (f : R3 → R3 → R3 → ℂ) (hf : ∀ P ∈ S, CrtPeriodic P (f P)) :
    crtAverage (∏ P ∈ S, P) (fun x y => ∏ P ∈ S, f P x y) =
      ∏ P ∈ S, crtAverage P (f P) := by
  induction S using Finset.induction_on with
  | empty => simp [crtAverage, basisBox_card]
  | @insert P S hp ih =>
    have hP := hS P (mem_insert_self _ _)
    have hs (Q : R3) (hq : Q ∈ S) := hS Q (mem_insert_of_mem hq)
    have ht (Q : R3) (hq : Q ∈ S) := hf Q (mem_insert_of_mem hq)
    have hm : (∏ Q ∈ S, Q).Monic := monic_prod_of_monic S _ fun Q hq => (hs Q hq).1
    have hc : IsCoprime P (∏ Q ∈ S, Q) := by
      refine IsCoprime.prod_right fun Q hq => hP.2.coprime_iff_not_dvd.mpr ?_
      intro hd
      have he := eq_of_monic_of_associated hP.1 (hs Q hq).1
        (hP.2.associated_of_dvd (hs Q hq).2 hd)
      exact hp (he.symm ▸ hq)
    simp only [prod_insert hp]
    rw [crtAverage_mul hP.1 hm hc (f P) _ (hf P (mem_insert_self _ _)) (CrtPeriodic.prod f ht),
      ih hs ht]

end Chowla02

/- CrtJet -/
namespace Chowla02
open Polynomial Finset

variable {P : R3}

/-- The power basis gives finite coordinates even for a reducible modulus. -/
noncomputable abbrev crtField (hP : P.Monic) : Fintype (AdjoinRoot P) :=
  Fintype.ofEquiv (Fin P.natDegree → ZMod 3) (AdjoinRoot.powerBasisAux' hP).equivFun.toEquiv.symm

theorem crtField_card (hP : P.Monic) [Fintype (AdjoinRoot P)] :
    Fintype.card (AdjoinRoot P) = 3 ^ P.natDegree := by
  rw [Fintype.card_congr (AdjoinRoot.powerBasisAux' hP).equivFun.toEquiv,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem crtSeparable (hp : Irreducible P) : IsCoprime P (derivative P) :=
  PerfectField.separable_of_irreducible hp

/-- Reduction of the value and derivative is a bijection from the full
box modulo P² to two independent residue coordinates. -/
theorem crtJet_bijective (hP : P.Monic) (hd : IsCoprime P (derivative P))
    [Fintype (AdjoinRoot P)] :
    Function.Bijective (fun x : V3 (2*P.natDegree) =>
      (AdjoinRoot.mk P x.val, AdjoinRoot.mk P (derivative x.val))) := by
  let _ := boxFintype (2*P.natDegree)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y he
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp he
    have hs : P^2 ∣ x.val - y.val := by
      rw [← jet_zero_iff_sq hd, map_sub]
      exact ⟨AdjoinRoot.mk_eq_mk.mp h₁, AdjoinRoot.mk_eq_mk.mp h₂⟩
    have h := (oneJet_zero_iff hP hd _).mpr hs
    rw [map_sub, sub_eq_zero] at h
    exact oneJet_inj hP hd le_rfl h
  · rw [degreeLT_card_three, Fintype.card_prod, crtField_card hP, ← pow_add, two_mul]

theorem crtJet_sum (hP : P.Monic) (hd : IsCoprime P (derivative P))
    [Fintype (AdjoinRoot P)] (f : AdjoinRoot P → AdjoinRoot P → ℂ) :
    (∑ x ∈ basisBox (2*P.natDegree), f (AdjoinRoot.mk P x) (AdjoinRoot.mk P (derivative x))) =
      ∑ a, ∑ c, f a c := by
  let _ := boxFintype (2*P.natDegree)
  let e := Equiv.ofBijective _ (crtJet_bijective hP hd)
  rw [basisBox_sum]
  exact (e.sum_comp (fun z => f z.1 z.2)).trans (Fintype.sum_prod_type _)

end Chowla02

/- CrtFour -/
namespace Chowla02
open Polynomial Finset

variable {P : R3}

/-- First sum over the two jets, then put the two values before the
two derivatives to match the local Fourier sums. -/
theorem crtFour (hP : P.Monic) (hi : Irreducible P) [Fintype (AdjoinRoot P)]
    (f : AdjoinRoot P → AdjoinRoot P → AdjoinRoot P → AdjoinRoot P → ℂ) :
    crtAverage P (fun x y => f (AdjoinRoot.mk P x) (AdjoinRoot.mk P y)
      (AdjoinRoot.mk P (derivative x)) (AdjoinRoot.mk P (derivative y))) =
      ((3 : ℂ)^(4*P.natDegree))⁻¹ * ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  have hd := crtSeparable hi
  rw [crtAverage, crtJet_sum hP hd (fun a c => ∑ y ∈ basisBox (2*P.natDegree),
    f a (AdjoinRoot.mk P y) c (AdjoinRoot.mk P (derivative y)))]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ c, ∑ b, ∑ d, f a b c d :=
      sum_congr rfl fun c _ => crtJet_sum hP hd (fun b d => f a b c d)
    _ = _ := sum_comm

/-- The local value and derivative pair depends only on the class modulo P². -/
theorem crtFour_periodic (hi : Irreducible P)
    (f : AdjoinRoot P → AdjoinRoot P → AdjoinRoot P → AdjoinRoot P → ℂ) :
    CrtPeriodic P (fun x y => f (AdjoinRoot.mk P x) (AdjoinRoot.mk P y)
      (AdjoinRoot.mk P (derivative x)) (AdjoinRoot.mk P (derivative y))) := by
  intro x y x' y' hx hy
  rw [← jet_zero_iff_sq (crtSeparable hi), map_sub] at hx hy
  simp only [AdjoinRoot.mk_eq_mk.mpr hx.1, AdjoinRoot.mk_eq_mk.mpr hy.1,
    AdjoinRoot.mk_eq_mk.mpr hx.2, AdjoinRoot.mk_eq_mk.mpr hy.2]

/-- Normalizing a local bound of size L times the square of the field size
leaves its reciprocal square as a saving. -/
theorem crtFour_norm (hP : P.Monic) [Fintype (AdjoinRoot P)] {z : ℂ} {L : ℝ}
    (hz : ‖z‖ ≤ L * (Fintype.card (AdjoinRoot P) : ℝ)^2) :
    ‖((3 : ℂ)^(4*P.natDegree))⁻¹ * z‖ * (3 : ℝ)^(2*P.natDegree) ≤ L := by
  rw [crtField_card hP, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm P.natDegree 2] at hz
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, mul_assoc,
    inv_mul_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right hz (by positivity)).trans_eq ?_
  rw [mul_assoc, ← pow_add, show 2*P.natDegree + 2*P.natDegree = 4*P.natDegree by omega,
    mul_comm]

end Chowla02

/- CrtResidue -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {S : Finset R3} {P Q : R3}

noncomputable def crtCof (S : Finset R3) (P : R3) : R3 := ∏ Q ∈ S.erase P, Q

theorem crtCof_mul (hP : P ∈ S) : P*crtCof S P = ∏ Q ∈ S, Q :=
  mul_prod_erase S (fun Q => Q) hP

theorem crtCof_monic (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (P : R3) :
    (crtCof S P).Monic :=
  monic_prod_of_monic _ _ (fun Q hQ => (hS Q (mem_of_mem_erase hQ)).1)

private theorem crt_prime_coprime (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hP : P ∈ S) (hQ : Q ∈ S) (hne : P ≠ Q) : IsCoprime P Q := by
  obtain ⟨hpm,hpi⟩ := hS P hP
  obtain ⟨hqm,hqi⟩ := hS Q hQ
  apply hpi.coprime_iff_not_dvd.mpr
  exact fun hd => hne (eq_of_monic_of_associated hpm hqm (hpi.associated_of_dvd hqi hd))

theorem crtCof_coprime (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hP : P ∈ S) :
    IsCoprime P (crtCof S P) := by
  refine IsCoprime.prod_right (fun Q hQ => ?_)
  exact crt_prime_coprime hS hP (mem_of_mem_erase hQ) (mem_erase.mp hQ).1.symm

/-- Orthogonal residue idempotents sum to one modulo the full modulus. -/
theorem crtCof_sum_dvd (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) {k : ℕ} {J : R3 → R3}
    (hJ : ∀ P ∈ S, P^k ∣ (crtCof S P)^k * J P - 1) :
    (∏ P ∈ S, P)^k ∣ (∑ P ∈ S, (crtCof S P)^k * J P) - 1 := by
  rw [← prod_pow]
  refine Finset.prod_dvd_of_coprime
    (fun _ hp _ hq hn => (crt_prime_coprime hS hp hq hn).pow_left.pow_right) ?_
  intro P hP
  rw [← add_sum_erase S _ hP, add_sub_right_comm]
  refine dvd_add (hJ P hP) (Finset.dvd_sum fun Q hQ => ?_)
  have hd : P ∣ crtCof S Q :=
    dvd_prod_of_mem (fun x => x) (mem_erase.mpr ⟨(mem_erase.mp hQ).1.symm, hP⟩)
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd k) _

theorem crtResidue_of (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) {k : ℕ} {J : R3 → R3}
    (hJ : ∀ P ∈ S, P^k ∣ (crtCof S P)^k * J P - 1) (x : R3) :
    res3 ((∏ P ∈ S, P)^k) x = ∑ P ∈ S, res3 (P^k) (J P*x) := by
  let B := ∏ P ∈ S, P
  have hb : B.Monic := monic_prod_of_monic S _ (fun P hp => (hS P hp).1)
  let f : R3 →+ ZMod 3 :=
    { toFun := res3 (B^k)
      map_zero' := res3_zero _
      map_add' := res3_add _ }
  let T (P : R3) := (crtCof S P)^k * J P * x
  calc
    _ = f (∑ P ∈ S, T P) := by
      symm
      apply res3_congr (hb.pow k)
      have hd := dvd_mul_of_dvd_left (crtCof_sum_dvd hS hJ) x
      rwa [sub_mul, one_mul, sum_mul] at hd
    _ = ∑ P ∈ S, f (T P) := map_sum f T S
    _ = _ := by
      refine sum_congr rfl (fun P hp => ?_)
      change res3 ((∏ Q ∈ S, Q)^k) ((crtCof S P)^k * J P * x) = _
      rw [← crtCof_mul hp, mul_pow, mul_assoc]
      exact res3_scale ((hS P hp).1.pow k) ((crtCof_monic hS P).pow k) _

theorem crtResidue (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (k : ℕ) :
    ∃ J : R3 → R3, (∀ P ∈ S, P^k ∣ (crtCof S P)^k * J P - 1) ∧
      ∀ x : R3, res3 ((∏ P ∈ S, P)^k) x = ∑ P ∈ S, res3 (P^k) (J P*x) := by
  have hex (P : R3) : ∃ j : R3, P ∈ S → P^k ∣ (crtCof S P)^k * j - 1 := by
    by_cases hp : P ∈ S
    · have hc : IsCoprime (P^k) ((crtCof S P)^k) :=
        (crtCof_coprime hS hp).pow_left.pow_right
      obtain ⟨u,j,he⟩ := hc
      refine ⟨j, fun _ => ⟨-u, ?_⟩⟩
      rw [← he]
      ring
    exact ⟨0, fun h => (hp h).elim⟩
  let J (P : R3) := Classical.choose (hex P)
  have hJ (P : R3) (hp : P ∈ S) : P^k ∣ (crtCof S P)^k * J P - 1 :=
    Classical.choose_spec (hex P) hp
  exact ⟨J,hJ,crtResidue_of hS hJ⟩

end Chowla02

/- CrtScale -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {I J : Finset R3} {P : R3}

/-- At a shared prime, the two cofactors have the same intersection factor. -/
theorem crtCof_inter (hp : P ∈ I ∩ J) :
    crtCof I P = crtCof (I ∩ J) P * (∏ Q ∈ I \ J, Q) := by
  have hd : Disjoint ((I ∩ J).erase P) (I \ J) := by
    exact disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp h').2 (mem_inter.mp (mem_of_mem_erase h)).2
  have he : I.erase P = (I ∩ J).erase P ∪ (I \ J) := by
    ext Q
    by_cases h : Q = P
    · subst Q
      simp [(mem_inter.mp hp).2]
    by_cases hQ : Q ∈ J <;> simp [h, hQ]
  unfold crtCof
  rw [he, prod_union hd]

theorem crtCof_inter_right (hp : P ∈ I ∩ J) :
    crtCof J P = crtCof (I ∩ J) P * (∏ Q ∈ J \ I, Q) := by
  rw [inter_comm] at hp ⊢
  exact crtCof_inter hp

variable {K : Type*} [Field K] {U Y : R3}

theorem crtScale_num (φ : R3 →+* K) (U V : R3) :
    φ (derivative (U^3*V)) = φ U ^ 3 * φ (derivative V) := by
  rw [derivative_mul, jet_derivative_cube, zero_mul, zero_add, map_mul, map_pow]

/-- The same cube occurs in the local denominator and cancels. The formula
includes zero values of the remaining denominator. -/
theorem crtScale (φ : R3 →+* K) (hY : φ Y = 0) (hU : φ U ≠ 0) (V T : R3) :
    φ (derivative (U^3*V)) / (φ (derivative (U*Y)) ^ 2 * φ (U*T)) =
      φ (derivative V) / (φ (derivative Y)^2 * φ T) := by
  have hd : φ (derivative (U*Y)) = φ U * φ (derivative Y) := by
    rw [derivative_mul, map_add, map_mul, map_mul, hY, mul_zero, zero_add]
  rw [crtScale_num, hd, map_mul φ U T,
    show (φ U * φ (derivative Y))^2 * (φ U * φ T) =
      φ U ^ 3 * (φ (derivative Y)^2 * φ T) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 3 hU)

theorem crtScale_zero (φ : R3 →+* K) (hU : φ U = 0) (V : R3) :
    φ (derivative (U^3*V)) = 0 := by
  rw [crtScale_num, hU, zero_pow (by decide : 3 ≠ 0), zero_mul]

end Chowla02

/- CrtHat -/
namespace Chowla02

open Finset Polynomial
open scoped Classical

noncomputable def crtTwist (B ξ ζ x y : R3) : ℂ :=
  ZMod.stdAddChar (-(res3 (B^2) (ξ*x) + res3 (B^2) (ζ*y)))

variable {B : R3}

theorem crtTwist_periodic (hB : B.Monic) (ξ ζ : R3) :
    CrtPeriodic B (crtTwist B ξ ζ) := by
  intro x y x' y' hx hy
  unfold crtTwist
  rw [res3_congr (f := ξ*x) (g := ξ*x') (hB.pow 2) (by rw [← mul_sub]; exact hx.mul_left _),
    res3_congr (f := ζ*y) (g := ζ*y') (hB.pow 2) (by rw [← mul_sub]; exact hy.mul_left _)]

theorem crtTwist_char (hB : B.Monic) (ξ ζ : R3) (x y : V3 (B^2).natDegree) :
    (-(resChar (B^2) (B^2) (residue3 (hB.pow 2) ξ,residue3 (hB.pow 2) ζ))) (x,y) =
      crtTwist B ξ ζ x.val y.val := by
  have he (t u : R3) :
      res3 (B^2) ((residue3 (hB.pow 2) t).val * u) = res3 (B^2) (t*u) := by
    apply res3_congr (hB.pow 2)
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_modByMonic_sub _ _) _
  rw [AddChar.neg_apply', crtTwist, AddChar.map_neg_eq_inv]
  simp only [resChar, he]
  rfl

theorem crtHat [Fintype (V3 (B^2).natDegree)] (hB : B.Monic)
    (f : R3 → R3 → ℂ) (ξ ζ : R3) :
    varHat hB (fun x => f x.1.val x.2.val) ξ ζ =
      crtAverage B (fun x y => crtTwist B ξ ζ x y * f x y) := by
  have hc : Fintype.card (RP (B^2) (B^2)) = 3^(4*B.natDegree) := by
    rw [pair_card, hB.natDegree_pow, show 2*B.natDegree + 2*B.natDegree = 4*B.natDegree by omega]
  rw [varHat, coeffHat, hc, Nat.cast_pow, Nat.cast_ofNat, Fintype.sum_prod_type, crtAverage,
    ← hB.natDegree_pow 2]
  simp_rw [basisBox_sum]
  refine congrArg (_ * ·) (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
  rw [crtTwist_char hB]

end Chowla02

/- CrtFactor -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {S : Finset R3} {J : R3 → R3}

theorem crtAdd_product (S : Finset R3) (f : R3 → ZMod 3) :
    ZMod.stdAddChar (∑ P ∈ S, f P) = ∏ P ∈ S, ZMod.stdAddChar (f P) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert P T hP ih => rw [sum_insert hP, prod_insert hP, AddChar.map_add_eq_mul, ih]

theorem crtTwist_prod (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hJ : ∀ P ∈ S, P^2 ∣ (crtCof S P)^2 * J P - 1) (ξ ζ x y : R3) :
    crtTwist (∏ P ∈ S, P) ξ ζ x y =
      ∏ P ∈ S, crtTwist P (J P*ξ) (J P*ζ) x y := by
  unfold crtTwist
  rw [crtResidue_of hS hJ, crtResidue_of hS hJ, ← sum_add_distrib,
    ← sum_neg_distrib, crtAdd_product]
  simp only [mul_assoc]

noncomputable def crtFactor (P j ξ ζ : R3) (f : R3 → R3 → ℂ) : ℂ :=
  crtAverage P (fun x y => crtTwist P (j*ξ) (j*ζ) x y * f x y)

/-- An exact factorization of the paired Fourier coefficient, with
the same reciprocal of the squared cofactor in both coordinates. -/
theorem crtHat_prod (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hJ : ∀ P ∈ S, P^2 ∣ (crtCof S P)^2 * J P - 1)
    (hB : (∏ P ∈ S, P).Monic) [Fintype (V3 ((∏ P ∈ S, P)^2).natDegree)]
    (f : R3 → R3 → R3 → ℂ) (hf : ∀ P ∈ S, CrtPeriodic P (f P)) (ξ ζ : R3) :
    varHat hB (fun z => ∏ P ∈ S, f P z.1.val z.2.val) ξ ζ =
      ∏ P ∈ S, crtFactor P (J P) ξ ζ (f P) := by
  rw [crtHat hB (fun x y => ∏ P ∈ S, f P x y)]
  simp_rw [crtTwist_prod hS hJ, ← prod_mul_distrib]
  apply crtAverage_prod hS (fun P x y => crtTwist P (J P*ξ) (J P*ζ) x y * f P x y)
  intro P hp x y x' y' hx hy
  dsimp only
  rw [crtTwist_periodic (hS P hp).1 _ _ x y x' y' hx hy, hf P hp x y x' y' hx hy]

end Chowla02

/- CrtLinear -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {P T J : R3}

/-- The sign in varHat is negative on both columns. The two
divisibilities retain the original unscaled frequencies. -/
theorem crtLinear (hP : P.Monic) (hi : Irreducible P) (hJ : P^2 ∣ T^2*J-1)
    (ξ ζ : R3) :
    ∃ l k α β : R3, P ∣ ξ-T^2*derivative P*α ∧ P ∣ ζ-T^2*derivative P*β ∧
    ∀ x y : R3, crtTwist P (J*ξ) (J*ζ) x y =
      jetResidueChar hP
        (-(AdjoinRoot.mk P l) * AdjoinRoot.mk P x + -(AdjoinRoot.mk P k) * AdjoinRoot.mk P y +
          -(AdjoinRoot.mk P α) * AdjoinRoot.mk P (derivative x) +
          -(AdjoinRoot.mk P β) * AdjoinRoot.mk P (derivative y)) := by
  obtain ⟨l,α,hξ,he⟩ := jetLocal_choice hP (crtSeparable hi) hJ ξ
  obtain ⟨k,β,hζ,hf⟩ := jetLocal_choice hP (crtSeparable hi) hJ ζ
  refine ⟨l,k,α,β,hξ,hζ,fun x y => ?_⟩
  rw [crtTwist, he, hf, ← res3_add, AddChar.map_neg_eq_inv, ← jetResidueChar_mk hP,
    ← AddChar.map_neg_eq_inv]
  simp only [map_add, map_mul, neg_mul]
  congr 1
  abel

abbrev CrtQuad (P : R3) := AdjoinRoot P → AdjoinRoot P → AdjoinRoot P → AdjoinRoot P → ℂ

noncomputable def crtEval (P : R3) (f : CrtQuad P) (x y : R3) : ℂ :=
  f (AdjoinRoot.mk P x) (AdjoinRoot.mk P y)
    (AdjoinRoot.mk P (derivative x)) (AdjoinRoot.mk P (derivative y))

theorem crtLinear_factor (hP : P.Monic) (hi : Irreducible P)
    [Fintype (AdjoinRoot P)] (hJ : P^2 ∣ T^2*J-1) (ξ ζ : R3) (f : CrtQuad P) :
    ∃ l k α β : R3, P ∣ ξ-T^2*derivative P*α ∧ P ∣ ζ-T^2*derivative P*β ∧
      crtFactor P J ξ ζ (crtEval P f) =
        ((3 : ℂ)^(4*P.natDegree))⁻¹ * ∑ a, ∑ b, ∑ c, ∑ d,
          jetResidueChar hP (-(AdjoinRoot.mk P l)*a + -(AdjoinRoot.mk P k)*b +
            -(AdjoinRoot.mk P α)*c + -(AdjoinRoot.mk P β)*d) * f a b c d := by
  obtain ⟨l,k,α,β,hξ,hζ,ht⟩ := crtLinear hP hi hJ ξ ζ
  refine ⟨l,k,α,β,hξ,hζ,?_⟩
  unfold crtFactor crtEval
  simp_rw [ht]
  exact crtFour hP hi (fun a b c d =>
    jetResidueChar hP (-(AdjoinRoot.mk P l)*a + -(AdjoinRoot.mk P k)*b +
      -(AdjoinRoot.mk P α)*c + -(AdjoinRoot.mk P β)*d) * f a b c d)

end Chowla02

/- CrtEnergy -/
namespace Chowla02
open Finset
open scoped Classical ComplexConjugate

/-- Index each frequency by the ordered pair that produced it. -/
noncomputable def crtTerms (S : Finset ((R3 × R3) × R3)) (T : VarPair → Finset (R3 × R3)) :
    Finset VarTerm :=
  (S ×ˢ S).biUnion fun p => {p} ×ˢ T p

variable {S : Finset ((R3 × R3) × R3)} {T : VarPair → Finset (R3 × R3)}

theorem crtTerms_mem {z : VarTerm} :
    z ∈ crtTerms S T ↔ z.1.1 ∈ S ∧ z.1.2 ∈ S ∧ z.2 ∈ T z.1 := by
  rw [crtTerms, mem_biUnion]
  constructor
  · rintro ⟨p,hp,hz⟩
    obtain ⟨he,ht⟩ := mem_product.mp hz
    have h := mem_singleton.mp he
    subst p
    exact ⟨(mem_product.mp hp).1, (mem_product.mp hp).2, ht⟩
  · rintro ⟨hi,hj,ht⟩
    exact ⟨z.1,mem_product.mpr ⟨hi,hj⟩,mem_product.mpr ⟨mem_singleton_self _,ht⟩⟩

theorem crtTerms_sum_pair {E : Type*} [AddCommMonoid E]
    (S : Finset ((R3 × R3) × R3)) (T : VarPair → Finset (R3 × R3)) (F : VarTerm → E) :
    ∑ z ∈ crtTerms S T, F z = ∑ p ∈ S ×ˢ S, ∑ ξ ∈ T p, F (p,ξ) := by
  have hd : Set.PairwiseDisjoint (↑(S ×ˢ S) : Set VarPair)
      (fun p => ({p} : Finset VarPair) ×ˢ T p) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun z hi hj => hij ?_
    exact (mem_singleton.mp (mem_product.mp hi).1).symm.trans
      (mem_singleton.mp (mem_product.mp hj).1)
  rw [crtTerms, sum_biUnion hd]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_product, sum_singleton]

theorem crtTerms_sum {E : Type*} [AddCommMonoid E]
    (S : Finset ((R3 × R3) × R3)) (T : VarPair → Finset (R3 × R3)) (F : VarTerm → E) :
    ∑ z ∈ crtTerms S T, F z = ∑ i ∈ S, ∑ j ∈ S, ∑ ξ ∈ T (i,j), F ((i,j),ξ) := by
  rw [crtTerms_sum_pair, sum_product]

/-- The ordered pair sum is real and nonnegative after multiplication by
the sample size, so taking its norm loses nothing. -/
theorem crtEnergy {α : Type*} (S : Finset ((R3 × R3) × R3))
    (T : VarPair → Finset (R3 × R3)) (W : Finset α)
    (f : ((R3 × R3) × R3) → α → ℂ) (F : VarTerm → ℂ)
    (hf : ∀ i ∈ S, ∀ j ∈ S, ∑ w ∈ W, f i w * conj (f j w) =
      (W.card : ℂ) * ∑ ξ ∈ T (i,j), F ((i,j),ξ)) :
    (∑ w ∈ W, ‖∑ i ∈ S, f i w‖^2) = (W.card : ℝ) * ‖∑ z ∈ crtTerms S T, F z‖ := by
  have he (w : α) : ((‖∑ i ∈ S, f i w‖^2 : ℝ) : ℂ) =
      ∑ p ∈ S ×ˢ S, f p.1 w * conj (f p.2 w) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul, sum_product]
    simp only [mul_sum]
  have hs : ((∑ w ∈ W, ‖∑ i ∈ S, f i w‖^2 : ℝ) : ℂ) =
      (W.card : ℂ) * ∑ z ∈ crtTerms S T, F z := by
    simp only [Complex.ofReal_sum, he]
    rw [sum_comm, crtTerms_sum_pair, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    exact hf p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2
  have hn : 0 ≤ ∑ w ∈ W, ‖∑ i ∈ S, f i w‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h := congrArg norm hs
  rwa [Complex.norm_real, Real.norm_of_nonneg hn, norm_mul, Complex.norm_natCast] at h

end Chowla02

/- CrtRow -/
namespace Chowla02
open Finset
open scoped ComplexConjugate

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Local contribution of a single row before the Fourier twist. -/
noncomputable def crtRow (ψ : AddChar K ℂ) (z u v a b c d : K) : ℂ :=
  if a*d - c*b ≠ 0 ∧ u*a + v*b = 0 then
    ψ (z*(u*c + v*d)/(a*d - c*b)^2)
  else 0

theorem crtRow_conj (ψ : AddChar K ℂ) (z u v a b c d : K) :
    conj (crtRow ψ z u v a b c d) = crtRow ψ (-z) u v a b c d := by
  unfold crtRow
  split
  · rw [neg_mul, neg_div, ψ.map_neg_eq_inv, ψ.inv_apply_eq_conj]
  · rw [map_zero]

/-- Twisting one row gives the single-slope transform. -/
theorem crtRow_single (ψ : AddChar K ℂ) (z u v l k α β : K) :
    (∑ a, ∑ b, ∑ c, ∑ d, ψ (l*a + k*b + α*c + β*d) * crtRow ψ z u v a b c d) =
      slopeMode ψ z u v l k α β := by
  unfold slopeMode
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  unfold crtRow
  split
  · rw [← ψ.map_add_eq_mul]
    congr 1
    ring
  · rw [mul_zero]

/-- At a shared prime, conjugating the second row subtracts its rational
phase while retaining its value constraint. -/
theorem crtRow_shared (ψ : AddChar K ℂ) (z z' u v u' v' l k α β : K) :
    (∑ a, ∑ b, ∑ c, ∑ d, ψ (l*a + k*b + α*c + β*d) *
      (crtRow ψ z u v a b c d * conj (crtRow ψ z' u' v' a b c d))) =
      sharedMode ψ z z' u v u' v' l k α β := by
  unfold sharedMode
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [crtRow_conj]
  unfold crtRow
  by_cases h₁ : a*d - c*b ≠ 0 ∧ u*a + v*b = 0
  · rw [ite_eq_left h₁]
    by_cases h₂ : a*d - c*b ≠ 0 ∧ u'*a + v'*b = 0
    · have h : a*d - c*b ≠ 0 ∧ u*a + v*b = 0 ∧ u'*a + v'*b = 0 := ⟨h₁.1,h₁.2,h₂.2⟩
      rw [ite_eq_left h₂, ite_eq_left h, ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
      congr 1
      ring
    · have h : ¬ (a*d - c*b ≠ 0 ∧ u*a + v*b = 0 ∧ u'*a + v'*b = 0) :=
        fun hh => h₂ ⟨hh.1,hh.2.2⟩
      rw [ite_eq_right h₂, ite_eq_right h, mul_zero, mul_zero]
  · have h : ¬ (a*d - c*b ≠ 0 ∧ u*a + v*b = 0 ∧ u'*a + v'*b = 0) :=
      fun hh => h₁ ⟨hh.1,hh.2.1⟩
    rw [ite_eq_right h₁, ite_eq_right h, zero_mul, mul_zero]

end Chowla02

/- Local source credit: Chowla02, Task02CRT.lean. The proof text is included here. -/
