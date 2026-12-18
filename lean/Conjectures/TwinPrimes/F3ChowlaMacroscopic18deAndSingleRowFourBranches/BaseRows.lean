import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BaseBasis
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BaseResidues
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BaseJets
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Perfect
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BaseVariance

/- Task02CRT -/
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

/- Task02Rows -/
/- CrtModes -/
namespace Chowla02
open Polynomial Finset
open scoped ComplexConjugate Classical

variable {P T J ξ ζ α β : R3}

theorem crtDerivative (hξ : P ∣ ξ-T^2*derivative P*α)
    (hζ : P ∣ ζ-T^2*derivative P*β) (t : R3 × R3)
    (h : (AdjoinRoot.mk P t.2)^3 * (-AdjoinRoot.mk P α) -
      (AdjoinRoot.mk P t.1)^3 * (-AdjoinRoot.mk P β) = 0) :
    P ∣ freqCross ξ ζ t := by
  apply jetLocal_dvd hξ hζ
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_sub, map_mul, map_mul, map_pow, map_pow]
  rw [mul_neg, mul_neg, sub_eq_zero, neg_inj] at h
  exact sub_eq_zero.mpr h

variable [Fact (Irreducible P)]

noncomputable def crtLine (hP : P.Monic) (z : AdjoinRoot P) (t : R3 × R3) : CrtQuad P :=
  crtRow (jetResidueChar hP) z ((AdjoinRoot.mk P t.1)^3) ((AdjoinRoot.mk P t.2)^3)

theorem crtLine_conj (hP : P.Monic) (z : AdjoinRoot P) (t : R3 × R3) (x y : R3) :
    conj (crtEval P (crtLine hP z t) x y) = crtEval P (crtLine hP (-z) t) x y := by
  let _ := crtField hP
  exact crtRow_conj _ _ _ _ _ _ _ _

theorem crtFactor_single (hP : P.Monic) (hJ : P^2 ∣ T^2*J-1) (ξ ζ : R3)
    {z : AdjoinRoot P} (hz : z ≠ 0) {t : R3 × R3} (ht : ¬P ∣ t.1 ∨ ¬P ∣ t.2) :
    let W := crtFactor P J ξ ζ (crtEval P (crtLine hP z t))
    (W ≠ 0 → P ∣ freqCross ξ ζ t) ∧ ‖W‖ * (3:ℝ)^(2*P.natDegree) ≤ 4 := by
  let _ := crtField hP
  have hi : Irreducible P := Fact.out
  have : CharP (AdjoinRoot P) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (AdjoinRoot P)).injective 3
  have hp := jetResidueChar_ne_one hP hi.natDegree_pos
  obtain ⟨l,k,α,β,hξ,hζ,h⟩ := crtLinear_factor hP hi hJ ξ ζ (crtLine hP z t)
  unfold crtLine at h
  rw [crtRow_single] at h
  dsimp only
  rw [show crtFactor P J ξ ζ (crtEval P (crtLine hP z t)) = _ from h]
  constructor
  · intro hn
    exact crtDerivative hξ hζ t
      (slopeMode_support _ hp _ _ _ _ _ _ _ (right_ne_zero_of_mul hn))
  · apply crtFour_norm hP
    apply slopeMode_bound _ hp _ _ _ _ _ _ _ hz
    exact ht.imp (fun hx => pow_ne_zero 3 (fun he => hx (AdjoinRoot.mk_eq_zero.mp he)))
      (fun hx => pow_ne_zero 3 (fun he => hx (AdjoinRoot.mk_eq_zero.mp he)))

end Chowla02


namespace Chowla02
open Polynomial Finset
open scoped Classical ComplexConjugate

variable {P T J A A' : R3} [Fact (Irreducible P)]

theorem crtFactor_shared (hP : P.Monic) (hJ : P^2 ∣ T^2*J-1) (ξ ζ : R3)
    {z : AdjoinRoot P} (hz : z ≠ 0) (ha : AdjoinRoot.mk P A ≠ 0) (ha' : AdjoinRoot.mk P A' ≠ 0)
    {t : R3 × R3} (ht : ¬P ∣ t.1 ∨ ¬P ∣ t.2) (t' : R3 × R3) :
    let W := crtFactor P J ξ ζ (fun x y =>
      crtEval P (crtLine hP (z/(AdjoinRoot.mk P A)^3) t) x y *
      conj (crtEval P (crtLine hP (z/(AdjoinRoot.mk P A')^3) t') x y))
    (W ≠ 0 → P ∣ cancelDet t t' ∧ P ∣ freqCross ξ ζ t ∧ P ∣ freqCross ξ ζ t') ∧
      ‖W‖ * (3:ℝ)^(2*P.natDegree) ≤
        4 * (if P ∣ A*t'.1-A'*t.1 ∧ P ∣ A*t'.2-A'*t.2 then (3:ℝ)^P.natDegree else 1) := by
  let _ := crtField hP
  have hi : Irreducible P := Fact.out
  have : CharP (AdjoinRoot P) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (AdjoinRoot P)).injective 3
  let φ := AdjoinRoot.mk P
  let ψ := jetResidueChar hP
  have hp : ψ ≠ 1 := jetResidueChar_ne_one hP hi.natDegree_pos
  have hφ (u : R3) : φ u = 0 ↔ P ∣ u := AdjoinRoot.mk_eq_zero
  let f : CrtQuad P := fun a b c d =>
    crtLine hP (z/(φ A)^3) t a b c d * conj (crtLine hP (z/(φ A')^3) t' a b c d)
  change (crtFactor P J ξ ζ (crtEval P f) ≠ 0 → _) ∧
    ‖crtFactor P J ξ ζ (crtEval P f)‖ * _ ≤ _
  obtain ⟨l,k,α,β,hξ,hζ,h⟩ := crtLinear_factor hP hi hJ ξ ζ f
  have h' := h
  unfold f crtLine at h'
  rw [crtRow_shared] at h'
  rw [show crtFactor P J ξ ζ (crtEval P f) = _ from h']
  constructor
  · intro hn
    have hh := right_ne_zero_of_mul hn
    have hdet := sharedSupport_det ψ φ hφ t t' _ _ _ _ _ _ hh
    have hne := div_ne_zero hz (pow_ne_zero 3 ha')
    obtain ⟨h₁,h₂⟩ := sharedMode_support ψ hp _ _ _ _ _ _ _ _ _ _ hne hh
    exact ⟨hdet,crtDerivative hξ hζ t h₁,crtDerivative hξ hζ t' h₂⟩
  · apply crtFour_norm hP
    have ht' : φ t.1 ≠ 0 ∨ φ t.2 ≠ 0 :=
      ht.imp (fun ha he => ha ((hφ _).mp he)) (fun ha he => ha ((hφ _).mp he))
    refine (sharedSupport_bound ψ hp φ hφ z hz ha ha' t t' ht' _ _ _ _).trans ?_
    split
    · rw [crtField_card hP, Nat.cast_pow, Nat.cast_ofNat, pow_succ _ 2]
      have hn : (0:ℝ) ≤ (3:ℝ)^P.natDegree := by positivity
      nlinarith [show 0 ≤ ((3:ℝ)^P.natDegree)^2 * 3^P.natDegree by positivity]
    · rw [mul_one]

end Chowla02

/- CrtPart -/
namespace Chowla02
open Finset Polynomial
open scoped Classical ComplexConjugate

abbrev CrtBase := (P : R3) → AdjoinRoot P

/-- A row of the paired sum, with the inverse cube contributed by
the cofactor of its own modulus. The common numerator depends only on P. -/
noncomputable def crtPart (Z : CrtBase) (I : Finset R3) (t : R3 × R3) (P : R3) :
    R3 → R3 → ℂ :=
  if h : P.Monic ∧ Irreducible P then
    let _ : Fact (Irreducible P) := ⟨h.2⟩
    crtEval P (crtLine h.1 (Z P / (AdjoinRoot.mk P (crtCof I P))^3) t)
  else fun _ _ => 0

noncomputable def crtPair (Z : CrtBase) (I J : Finset R3) (t t' : R3 × R3)
    (P x y : R3) : ℂ :=
  (if P ∈ I then crtPart Z I t P x y else 1) *
    (if P ∈ J then conj (crtPart Z J t' P x y) else 1)

noncomputable def crtValue (Z : CrtBase) (I : Finset R3) (t : R3 × R3) (x y : R3) : ℂ :=
  ∏ P ∈ I, crtPart Z I t P x y

variable {I J : Finset R3} {P j T : R3}

theorem crtPair_prod (Z : CrtBase) (I J : Finset R3) (t t' : R3 × R3) (x y : R3) :
    (∏ P ∈ I ∪ J, crtPair Z I J t t' P x y) =
      crtValue Z I t x y * conj (crtValue Z J t' x y) := by
  unfold crtValue crtPair
  rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, inter_eq_right.mpr subset_union_left,
    inter_eq_right.mpr subset_union_right, map_prod]

theorem crtPart_periodic (h : P.Monic ∧ Irreducible P) (Z : CrtBase)
    (I : Finset R3) (t : R3 × R3) : CrtPeriodic P (crtPart Z I t P) := by
  unfold crtPart
  rw [dite_eq_left h]
  exact crtFour_periodic h.2 _

theorem crtPair_periodic (h : P.Monic ∧ Irreducible P) (Z : CrtBase)
    (I J : Finset R3) (t t' : R3 × R3) : CrtPeriodic P (crtPair Z I J t t' P) := by
  intro x y x' y' hx hy
  rw [crtPair, crtPair, crtPart_periodic h Z I t x y x' y' hx hy,
    crtPart_periodic h Z J t' x y x' y' hx hy]

theorem crtCof_nonzero (hI : ∀ Q ∈ I, Q.Monic ∧ Irreducible Q) (hP : P ∈ I) :
    AdjoinRoot.mk P (crtCof I P) ≠ 0 := by
  intro h
  have hd := AdjoinRoot.mk_eq_zero.mp h
  exact (hI P hP).2.not_isUnit ((crtCof_coprime hI hP).isUnit_of_dvd hd)

theorem crtPart_shared {Z : CrtBase} (hS : ∀ Q ∈ I ∪ J, Q.Monic ∧ Irreducible Q)
    (hP : P ∈ I ∩ J) (hz : Z P ≠ 0)
    (hJ : P^2 ∣ T^2*j-1) (ξ ζ : R3)
    {t : R3 × R3} (ht : ¬P ∣ t.1 ∨ ¬P ∣ t.2) (t' : R3 × R3) :
    let W := crtFactor P j ξ ζ (crtPair Z I J t t' P)
    (W ≠ 0 → P ∣ cancelDet t t' ∧ P ∣ freqCross ξ ζ t ∧ P ∣ freqCross ξ ζ t') ∧
      ‖W‖ * (3:ℝ)^(2*P.natDegree) ≤
        4 * (if P ∈ varSharedPrimes I J t t' then (3:ℝ)^P.natDegree else 1) := by
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hP
  have h := hS P (mem_union_left _ h₁)
  let _ : Fact (Irreducible P) := ⟨h.2⟩
  have hC := crtCof_nonzero (fun Q hQ => hS Q (mem_union_left _ (mem_inter.mp hQ).1)) hP
  have hA := crtCof_nonzero (fun Q hQ => hS Q (mem_union_left _ hQ)) h₁
  have hA' := crtCof_nonzero (fun Q hQ => hS Q (mem_union_right _ hQ)) h₂
  rw [crtCof_inter hP, map_mul] at hA
  rw [crtCof_inter_right hP, map_mul] at hA'
  have hW := crtFactor_shared h.1 hJ ξ ζ (div_ne_zero hz (pow_ne_zero 3 hC))
    (right_ne_zero_of_mul hA) (right_ne_zero_of_mul hA') ht t'
  have he : crtPair Z I J t t' P = (fun x y =>
      crtEval P (crtLine h.1 (Z P / (AdjoinRoot.mk P (crtCof (I ∩ J) P))^3 /
        (AdjoinRoot.mk P (∏ Q ∈ I \ J,Q))^3) t) x y *
      conj (crtEval P (crtLine h.1 (Z P / (AdjoinRoot.mk P (crtCof (I ∩ J) P))^3 /
        (AdjoinRoot.mk P (∏ Q ∈ J \ I,Q))^3) t') x y)) := by
    funext x y
    rw [crtPair, ite_eq_left h₁, ite_eq_left h₂]
    unfold crtPart
    rw [dite_eq_left h, dite_eq_left h]
    rw [crtCof_inter hP, crtCof_inter_right hP, map_mul, map_mul, mul_pow, mul_pow, div_div,
      div_div]
  rw [he]
  simp only [varSharedPrimes, mem_filter, hP, true_and]
  exact hW

theorem crtPair_bound {Z : CrtBase} (hS : ∀ Q ∈ I ∪ J, Q.Monic ∧ Irreducible Q)
    (hP : P ∈ I ∪ J) (hz : Z P ≠ 0)
    (hJ : P^2 ∣ T^2*j-1) (ξ ζ : R3)
    {t t' : R3 × R3} (ht : P ∈ I → ¬P ∣ t.1 ∨ ¬P ∣ t.2)
    (ht' : P ∈ J → ¬P ∣ t'.1 ∨ ¬P ∣ t'.2) :
    let W := crtFactor P j ξ ζ (crtPair Z I J t t' P)
    (P ∈ I ∩ J → W ≠ 0 → P ∣ cancelDet t t') ∧
    (P ∈ I → W ≠ 0 → P ∣ freqCross ξ ζ t) ∧
    (P ∈ J → W ≠ 0 → P ∣ freqCross ξ ζ t') ∧
      ‖W‖ * (3:ℝ)^(2*P.natDegree) ≤
        4 * (if P ∈ varSharedPrimes I J t t' then (3:ℝ)^P.natDegree else 1) := by
  have h := hS P hP
  let _ : Fact (Irreducible P) := ⟨h.2⟩
  by_cases hs : P ∈ I ∩ J
  · obtain ⟨hd,hn⟩ := crtPart_shared hS hs hz hJ ξ ζ (ht (mem_inter.mp hs).1) t'
    exact ⟨fun _ hw => (hd hw).1,fun _ hw => (hd hw).2.1,fun _ hw => (hd hw).2.2,hn⟩
  have he : P ∉ varSharedPrimes I J t t' := fun hp => hs (mem_filter.mp hp).1
  rcases mem_union.mp hP with h₁ | h₂
  · have h₂ : P ∉ J := fun h' => hs (mem_inter.mpr ⟨h₁,h'⟩)
    have ha := crtCof_nonzero (fun Q hQ => hS Q (mem_union_left _ hQ)) h₁
    have hx := crtFactor_single h.1 hJ ξ ζ (div_ne_zero hz (pow_ne_zero 3 ha)) (ht h₁)
    have eq : crtPair Z I J t t' P =
        crtEval P (crtLine h.1 (Z P/(AdjoinRoot.mk P (crtCof I P))^3) t) := by
      funext x y
      rw [crtPair, ite_eq_left h₁, ite_eq_right h₂, mul_one, crtPart, dite_eq_left h]
    rw [eq]
    simp only [hs, he, h₁, h₂, ite_false, mul_one]
    exact ⟨fun h' => False.elim h',fun _ => hx.1,fun h' => False.elim h',hx.2⟩
  · have h₁ : P ∉ I := fun h' => hs (mem_inter.mpr ⟨h',h₂⟩)
    have ha := crtCof_nonzero (fun Q hQ => hS Q (mem_union_right _ hQ)) h₂
    have hx := crtFactor_single h.1 hJ ξ ζ (neg_ne_zero.mpr (div_ne_zero hz (pow_ne_zero 3 ha))) (ht' h₂)
    have eq : crtPair Z I J t t' P =
        crtEval P (crtLine h.1 (-(Z P/(AdjoinRoot.mk P (crtCof J P))^3)) t') := by
      funext x y
      rw [crtPair, ite_eq_right h₁, ite_eq_left h₂, one_mul, crtPart, dite_eq_left h]
      exact crtLine_conj _ _ _ _ _
    rw [eq]
    simp only [hs, he, h₁, h₂, ite_false, mul_one]
    exact ⟨fun h' => False.elim h',fun h' => False.elim h',fun _ => hx.1,hx.2⟩

end Chowla02


namespace Chowla02
open Polynomial Finset
open scoped Classical ComplexConjugate

abbrev CrtIndex := (R3 × R3) × R3

structure CrtValid (r v x y : ℕ) (Z : CrtBase) (R : R3)
    (i : CrtIndex) (I : Finset R3) : Prop where
  ht : i.1 ∈ basisBox x ×ˢ basisBox y
  hY : i.2 = ∏ P ∈ I, P
  hv : (∏ P ∈ I, P).natDegree = v
  hp : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree
  hc : ∀ P ∈ I, IsCoprime P R
  hz : ∀ P ∈ I, Z P ≠ 0
  hn : ∀ P ∈ I, ¬ P ∣ i.1.1 ∨ ¬ P ∣ i.1.2

variable {r v x y : ℕ} {Z : CrtBase} {R : R3} {i j : CrtIndex} {I J : Finset R3}

theorem CrtValid.primes (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J) :
    ∀ P ∈ I ∪ J, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree :=
  fun P h => (mem_union.mp h).elim (hi.hp P) (hj.hp P)

theorem CrtValid.good (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J) :
    ∀ P ∈ I ∪ J, P.Monic ∧ Irreducible P :=
  fun P h => ⟨(hi.primes hj P h).1,(hi.primes hj P h).2.1⟩

theorem CrtValid.monic (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J) :
    (∏ P ∈ I ∪ J, P).Monic :=
  monic_prod_of_monic _ _ fun P hp => (hi.good hj P hp).1

theorem CrtValid.coprime (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J) :
    IsCoprime (∏ P ∈ I ∪ J, P) R :=
  IsCoprime.prod_left fun P hp => (mem_union.mp hp).elim (hi.hc P) (hj.hc P)

/-- All the local hypotheses of the counting argument follow from the
row hypotheses and the coefficient of the product of the two rows. -/
theorem crtIndex_local (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J)
    [Fintype (V3 ((∏ P ∈ I ∪ J, P)^2).natDegree)]
    {L D : ℕ} {s : R3 × R3} (hs : s ∈ basisBox L ×ˢ basisBox D)
    {ξ ζ : R3} (he : s = (jetUnit (∏ P ∈ I ∪ J, P) R ξ, jetUnit (∏ P ∈ I ∪ J, P) R ζ))
    {C : ℂ} (hC : ‖C‖ ≤ ‖varHat (hi.monic hj)
      (fun z => ∏ P ∈ I ∪ J, crtPair Z I J i.1 j.1 P z.1.val z.2.val) ξ ζ‖) :
    ∃ F : R3 → ℂ, VarLocal r v x y (∏ P ∈ I ∩ J, P).natDegree
      (varSharedM I J i.1 j.1).natDegree L D ((i,j),s) C I J R ξ ζ F := by
  obtain ⟨a,ha,_⟩ := crtResidue (hi.good hj) 2
  let F (P : R3) := crtFactor P (a P) ξ ζ (crtPair Z I J i.1 j.1 P)
  have h (P : R3) (hp : P ∈ I ∪ J) := crtPair_bound (hi.good hj) hp
    (show Z P ≠ 0 from (mem_union.mp hp).elim (hi.hz P) (hj.hz P)) (ha P hp) ξ ζ (hi.hn P) (hj.hn P)
  rw [crtHat_prod (hi.good hj) ha (hi.monic hj) (crtPair Z I J i.1 j.1)
    (fun P hp => crtPair_periodic (hi.good hj P hp) _ _ _ _ _)] at hC
  exact ⟨F, hi.ht, hj.ht, hs, hi.hY, hj.hY, hi.hv, hj.hv, rfl, rfl, hi.primes hj,
    hi.coprime hj, he, fun P hp => (h P (mem_union_left _ (mem_inter.mp hp).1)).1 hp,
    fun P hp => (h P (mem_union_left _ hp)).2.1 hp,
    fun P hp => (h P (mem_union_right _ hp)).2.2.1 hp, hC, fun P hp => (h P hp).2.2.2⟩

end Chowla02

/- CrtExpand -/
namespace Chowla02
open Polynomial Finset
open scoped Classical ComplexConjugate

variable {r v x y : ℕ} {Z : CrtBase} {R : R3} {i j : CrtIndex} {I J : Finset R3}

theorem crtValue_residue (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J)
    (X Y : R3) :
    (∏ P ∈ I ∪ J, crtPair Z I J i.1 j.1 P
      (residue3 ((hi.monic hj).pow 2) X).val (residue3 ((hi.monic hj).pow 2) Y).val) =
        crtValue Z I i.1 X Y * conj (crtValue Z J j.1 X Y) := by
  rw [← crtPair_prod]
  exact CrtPeriodic.prod (crtPair Z I J i.1 j.1)
    (fun P hP => crtPair_periodic (hi.good hj P hP) _ _ _ _ _) _ _ _ _
    (dvd_modByMonic_sub _ _) (dvd_modByMonic_sub _ _)

/-- Full sum of a pair of weighted rows on an affine box. The domain of
the two short frequencies is determined solely by the union of the primes. -/
theorem crtIndex_expand (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J)
    (A C : R3) (m n : ℕ) [Fintype (V3 m)] [Fintype (V3 n)]
    {p q : ℂ} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    let d := (∏ P ∈ I ∪ J, P).natDegree
    let T := basisBox (2*d-m) ×ˢ basisBox (2*d-n)
    ∃ F : R3 × R3 → ℂ,
      (∑ a : V3 m, ∑ b : V3 n,
        (p * crtValue Z I i.1 (A+R*a.val) (C+R*b.val)) *
        conj (q * crtValue Z J j.1 (A+R*a.val) (C+R*b.val))) =
        (3:ℂ)^(m+n) * ∑ s ∈ T, F s ∧
      ∀ s ∈ T, ∃ ξ ζ f, VarLocal r v x y (∏ P ∈ I ∩ J, P).natDegree
        (varSharedM I J i.1 j.1).natDegree (2*d-m) (2*d-n)
        ((i,j),s) (F s) I J R ξ ζ f := by
  let B := ∏ P ∈ I ∪ J, P
  let _ := boxFintype (B^2).natDegree
  let f : RP (B^2) (B^2) → ℂ := fun z => ∏ P ∈ I ∪ J, crtPair Z I J i.1 j.1 P z.1.val z.2.val
  obtain ⟨U,hU,_,hinv⟩ := varReindex (hi.monic hj) (hi.coprime hj)
  let K (s : R3 × R3) := varTranslate (hi.monic hj) f A C (jetUnit B U s.1) (jetUnit B U s.2)
  refine ⟨fun s => p*conj q*K s,?_,?_⟩
  · rw [← mul_sum, mul_left_comm, sum_product]
    have he := varPoisson (hi.monic hj) (hi.coprime hj) hU A C m n f
    refine Eq.trans ?_ (congrArg (p*conj q*·) he)
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    dsimp only [f]
    rw [crtValue_residue hi hj, map_mul]
    ring
  · intro s hs
    obtain ⟨hs₁,hs₂⟩ := mem_product.mp hs
    have hi' {s : R3} {m : ℕ} (hs : s ∈ basisBox (2*B.natDegree-m)) :
        jetUnit B R (jetUnit B U s) = s :=
      hinv s ((basisBox_mem _ _).mpr
        (((basisBox_mem _ _).mp hs).trans_le (Nat.cast_le.mpr (Nat.sub_le _ _))))
    refine ⟨jetUnit B U s.1,jetUnit B U s.2,crtIndex_local hi hj hs
      (Prod.ext (hi' hs₁).symm (hi' hs₂).symm) ?_⟩
    have hc : ‖p*conj q‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul hp hq (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans_eq ?_
    exact varTranslate_norm (hi.monic hj) f A C _ _

end Chowla02

/- CrtFamily -/
namespace Chowla02
open Finset Polynomial
open scoped Classical ComplexConjugate

variable {r v x y : ℕ} {Z : CrtBase} {R : R3}

noncomputable def crtSeries (Z : CrtBase) (S : Finset CrtIndex)
    (I : CrtIndex → Finset R3) (p : CrtIndex → ℂ) (E K : R3) : ℂ :=
  ∑ i ∈ S, p i * crtValue Z (I i) i.1 E K

/-- A full square expansion over arbitrary active rows. Every frequency
is tagged by the ordered pair of rows, including when their moduli agree. -/
theorem crtFamily (A C : R3) (m n : ℕ) [Fintype (V3 m)] [Fintype (V3 n)]
    (S : Finset CrtIndex) (I : CrtIndex → Finset R3) (p : CrtIndex → ℂ)
    (hS : ∀ i ∈ S, CrtValid r v x y Z R i (I i)) (hp : ∀ i ∈ S, ‖p i‖ ≤ 1) :
    ∃ (T : Finset VarTerm) (F : VarTerm → ℂ),
      (∑ a : V3 m, ∑ b : V3 n,
        ‖crtSeries Z S I p (A+R*a.val) (C+R*b.val)‖^2) =
        (3:ℝ)^(m+n) * ‖∑ z ∈ T, F z‖ ∧
      ∀ z ∈ T, ∃ g h I' J' ξ ζ f, VarLocal r v x y g h
        (2*(2*v-g)-m) (2*(2*v-g)-n) z (F z) I' J' R ξ ζ f := by
  let d (u : VarPair) := (∏ P ∈ I u.1 ∪ I u.2, P).natDegree
  let T (u : VarPair) := basisBox (2*d u-m) ×ˢ basisBox (2*d u-n)
  let a (i : CrtIndex) (z : V3 m × V3 n) :=
    p i * crtValue Z (I i) i.1 (A+R*z.1.val) (C+R*z.2.val)
  let W := (univ : Finset (V3 m × V3 n))
  have hc : W.card = 3^(m+n) := by
    rw [show W = univ by rfl, card_univ, Fintype.card_prod, degreeLT_card_three,
      degreeLT_card_three, pow_add]
  have hex (u : VarPair) : ∃ F : R3 × R3 → ℂ, u.1 ∈ S → u.2 ∈ S →
      (∑ w ∈ W, a u.1 w * conj (a u.2 w)) = (W.card:ℂ) * ∑ s ∈ T u, F s ∧
      ∀ s ∈ T u, ∃ g h I' J' ξ ζ f, VarLocal r v x y g h
        (2*(2*v-g)-m) (2*(2*v-g)-n) (u,s) (F s) I' J' R ξ ζ f := by
    by_cases hu : u.1 ∈ S ∧ u.2 ∈ S
    · have h₁ := hS _ hu.1
      have h₂ := hS _ hu.2
      obtain ⟨F,he,hl⟩ := crtIndex_expand h₁ h₂ A C m n (hp _ hu.1) (hp _ hu.2)
      refine ⟨F,fun _ _ => ⟨?_,?_⟩⟩
      · rw [hc, Nat.cast_pow, Nat.cast_ofNat, show W = univ by rfl, Fintype.sum_prod_type]
        exact he
      intro s hs
      obtain ⟨ξ,ζ,f,hf⟩ := hl s hs
      rw [varShared_union_degree (h₁.primes h₂) h₁.hv h₂.hv] at hf
      exact ⟨_,_,_,_,ξ,ζ,f,hf⟩
    exact ⟨fun _ => 0,fun h₁ h₂ => (hu ⟨h₁,h₂⟩).elim⟩
  let F (z : VarTerm) := Classical.choose (hex z.1) z.2
  refine ⟨crtTerms S T,F,?_,?_⟩
  · have he := crtEnergy S T W a F (fun i hi j hj =>
      (Classical.choose_spec (hex (i,j)) hi hj).1)
    rw [hc, Nat.cast_pow, Nat.cast_ofNat, show W = univ by rfl, Fintype.sum_prod_type] at he
    exact he
  intro z hz
  obtain ⟨h₁,h₂,hs⟩ := crtTerms_mem.mp hz
  exact (Classical.choose_spec (hex z.1) h₁ h₂).2 z.2 hs

end Chowla02

/- CrtWitness -/
namespace Chowla02
open Finset Polynomial Window
open scoped Classical

variable {n d e r k l w q u δ : ℕ} {R : R3}

/-- A representation on a fibre by a sum of rows with bounded constant
weights. The active sets and weights can vary with the fibre. -/
def CrtSeriesOn (r v x y l w δ : ℕ) (R A C : R3) (G : R3 × R3 → ℂ) : Prop :=
  ∃ (Z : CrtBase) (S : Finset CrtIndex) (I : CrtIndex → Finset R3) (p : CrtIndex → ℂ),
    (∀ i ∈ S, CrtValid r v x y Z R i (I i)) ∧ (∀ i ∈ S, ‖p i‖ ≤ 1) ∧
    ∀ E ∈ boundFiber R (l+1) δ A, ∀ K ∈ boundFiber R (w+1) δ C,
      G (E,K) = crtSeries Z S I p E K

theorem crtSeriesOn_expand {v x y : ℕ} {G : R3 × R3 → ℂ}
    (hR : R ≠ 0) {A C : R3} (h : CrtSeriesOn r v x y l w δ R A C G) :
    let m := l+1-δ-R.natDegree
    let n' := w+1-δ-R.natDegree
    ∃ (T : Finset VarTerm) (F : VarTerm → ℂ),
      (∑ E ∈ boundFiber R (l+1) δ A, ∑ K ∈ boundFiber R (w+1) δ C, ‖G (E,K)‖^2) =
        (3:ℝ)^(m+n') * ‖∑ z ∈ T, F z‖ ∧
      ∀ z ∈ T, ∃ g h I J ξ ζ f, VarLocal r v x y g h
        (2*(2*v-g)-m) (2*(2*v-g)-n') z (F z) I J R ξ ζ f := by
  obtain ⟨Z,S,I,p,hS,hp,hf⟩ := h
  let _ := boxFintype (l+1-δ-R.natDegree)
  let _ := boxFintype (w+1-δ-R.natDegree)
  obtain ⟨T,F,he,hl⟩ := crtFamily A C (l+1-δ-R.natDegree) (w+1-δ-R.natDegree) S I p hS hp
  refine ⟨T,F,?_,hl⟩
  rw [← he]
  have he' : (∑ E ∈ boundFiber R (l+1) δ A, ∑ K ∈ boundFiber R (w+1) δ C, ‖G (E,K)‖^2) =
      ∑ E ∈ boundFiber R (l+1) δ A, ∑ K ∈ boundFiber R (w+1) δ C,
        ‖crtSeries Z S I p E K‖^2 :=
    sum_congr rfl fun E hE => sum_congr rfl fun K hK => by rw [hf E hE K hK]
  rw [he']
  simp_rw [boundFiber_sum hR]

/-- The inner Fourier majorant in varLift_witness is proved here for
the concrete row sum. Only a representation of the extension by these
rows on each fibre is required. -/
theorem crtWitness (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hk : k = r/1000) (hq : q ≤ 6*k) (hs : 200*n ≤ r*r)
    (hw : l+w = wideA n d e r+1) (hl : l ≤ w) (hu : u ≤ wideV d e r)
    (hy : 0 < coeffLen n d e r k w u)
    {S : Finset R3}
    (hS : ∀ Z ∈ S, Z ≠ 0 ∧ ∃ E F : R3, W E F = Z ∧ E.natDegree = l ∧ F.natDegree = w)
    (f : R3 → ℂ) (G : R3 × R3 → ℂ)
    (hext : ∀ Z ∈ S, ∀ t : R3 × R3, W t.1 t.2 = Z → t.1.natDegree = l →
      t.2.natDegree = w → f Z = G t)
    (hR : R ≠ 0) (hc : δ+R.natDegree = boundCost n d e r k q)
    (hrep : ∀ (X : V3 (l+1)) (Y : V3 (w+1)),
      CrtSeriesOn r (wideV d e r-u) (coeffLen n d e r k l u) (coeffLen n d e r k w u)
        l w δ R X.val Y.val G) :
    ‖∑ Z ∈ S, f Z‖ * 3^(2*r) ≤ (3:ℝ)^(wideA n d e r+(wideV d e r-u)) := by
  apply varLift_witness H he hr hk hq hs hw hl hu hy hS f G hext hR δ
  intro X Y
  obtain ⟨T,F,he',hf⟩ := crtSeriesOn_expand hR (hrep X Y)
  refine ⟨T,F,he'.le,?_⟩
  intro z hz _
  obtain ⟨g,h,I,J,ξ,ζ,f',h'⟩ := hf z hz
  refine ⟨g,h,I,J,R,ξ,ζ,f',?_⟩
  simp only [wideFreq, ← hc, ← Nat.sub_sub]
  exact h'

end Chowla02

/- Task02RowPhase -/
/- CrtQuot -/
namespace Chowla02
open Polynomial

variable {K : Type*} [Field K] {B D Z I J U T : K}

theorem crtQuot (hI : I * (B * (U * (D * T))^2 * Z^2) = 1) (hJ : T*J = 1)
    (V H : K) :
    Z ≠ 0 ∧ U ≠ 0 ∧ B*D^2 ≠ 0 ∧
      (-H/(B*D^2)/T^3)*V/Z^2 = -(J*(I*U^2*V*H)) := by
  have hz : Z ≠ 0 := by rintro rfl; simp at hI
  have hu : U ≠ 0 := by rintro rfl; simp at hI
  have ht : T ≠ 0 := by rintro rfl; simp at hJ
  have hb : B*D^2 ≠ 0 := by
    intro he
    rw [show B*(U*(D*T))^2*Z^2 = B*D^2 * (U*T*Z)^2 by ring,
      he, zero_mul, mul_zero] at hI
    exact zero_ne_one hI
  refine ⟨hz,hu,hb,?_⟩
  rw [div_div, div_mul_eq_mul_div, div_div,
    div_eq_iff (mul_ne_zero (mul_ne_zero hb (pow_ne_zero 3 ht)) (pow_ne_zero 2 hz))]
  calc
    -H*V = (-H*V) * (T*J) * (I * (B * (U * (D*T))^2 * Z^2)) := by
      rw [hI, hJ, mul_one, mul_one]
    _ = _ := by ring

theorem crtFactor_derivative {P : R3} (φ : R3 →+* K) (hp : φ P = 0) (U T : R3) :
    φ (derivative (U*(P*T))) = φ U * (φ (derivative P) * φ T) := by
  simp only [derivative_mul, map_add, map_mul, hp, zero_mul, mul_zero, zero_add, add_zero]

end Chowla02

/- CrtTrim -/
namespace Chowla02
open Polynomial

variable {Y U D p E F : R3} {t : R3 × R3}

/-- A common factor of the two raw coefficients enters the value cubed. -/
theorem basisValue_scale (E F U : R3) (t : R3 × R3) :
    basisValue E F (U*t.1,U*t.2) = U^3 * basisValue E F t := by
  simp only [basisValue, mul_pow, mul_add, mul_assoc]

theorem crtTrim_dvd (hY : Y = U*D) (hc : IsCoprime D U) (E F : R3) (t : R3 × R3) :
    Y ∣ basisValue E F (U*t.1,U*t.2) ↔ D ∣ basisValue E F t := by
  rw [hY, basisValue_scale]
  have hc' : IsCoprime D (U^3) := hc.pow_right
  constructor
  · intro hd
    exact hc'.dvd_of_dvd_mul_left ((dvd_mul_left D U).trans hd)
  · rintro ⟨B,hB⟩
    refine ⟨U^2*B, ?_⟩
    rw [hB]
    ring

theorem crtTrim_axis_dvd (hY : Y = U*D) (hc : IsCoprime (p*D) U) (E F : R3)
    (t : R3 × R3) :
    p*Y ∣ basisValue E F (U*t.1,U*t.2) ↔ p*D ∣ basisValue E F t :=
  crtTrim_dvd (show p*Y = U*(p*D) by rw [hY]; ring) hc E F t

/-- After division by the modulus, two copies of the common factor remain.
Only U must be monic, since multiplication by U preserves monicity. -/
theorem crtTrim_quot_right (hY : Y = U*D) (hU : U.Monic)
    (hd : p*D ∣ basisValue E F t) :
    basisValue E F (U*t.1,U*t.2) /ₘ (p*Y) = U^2 * (basisValue E F t /ₘ (p*D)) := by
  have he : p*Y = U*(p*D) := by rw [hY]; ring
  rw [he, basisValue_scale]
  by_cases hm : (p*D).Monic
  · obtain ⟨B,hB⟩ := hd
    rw [hB, show U^3*(p*D*B) = U*(p*D)*(U^2*B) by ring,
      mul_divByMonic_cancel_left _ (hU.mul hm), mul_divByMonic_cancel_left _ hm]
  · have hn : ¬ (U*(p*D)).Monic := by
      intro h
      apply hm
      rw [Monic.def, leadingCoeff_mul, show U.leadingCoeff = 1 from hU, one_mul] at h
      exact h
    rw [divByMonic_eq_of_not_monic _ hn, divByMonic_eq_of_not_monic _ hm, mul_zero]

theorem crtTrim_quot (hY : Y = U*D) (hU : U.Monic) (hc : IsCoprime (p*D) U)
    (hd : p*Y ∣ basisValue E F (U*t.1,U*t.2)) :
    basisValue E F (U*t.1,U*t.2) /ₘ (p*Y) = U^2 * (basisValue E F t /ₘ (p*D)) :=
  crtTrim_quot_right hY hU ((crtTrim_axis_dvd hY hc E F t).mp hd)

end Chowla02

/- CrtPhase -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

noncomputable def crtPhaseBase (B H : R3) : CrtBase := fun P =>
  if hi : Irreducible P then
    let _ : Fact (Irreducible P) := ⟨hi⟩
    (-(AdjoinRoot.mk P H)) / (AdjoinRoot.mk P B * (AdjoinRoot.mk P (derivative P))^2)
  else 0

variable {S : Finset R3} {P B H I U J E K : R3} {t : R3 × R3}

theorem crtPhase_local (hP : P.Monic ∧ Irreducible P) (hp : P ∈ S)
    (hI : U*(∏ Q ∈ S, Q) ∣ I*(B*(derivative (U*(∏ Q ∈ S, Q)))^2*(W E K)^2)-1)
    (hJ : P ∣ crtCof S P*J-1)
    (hv : P ∣ basisValue E K t) (H : R3) :
    crtPart (crtPhaseBase B H) S t P E K =
      ZMod.stdAddChar (-res3 P (J*(I*U^2*derivative (basisValue E K t)*H))) ∧
      (¬P ∣ H → crtPhaseBase B H P ≠ 0) := by
  let _ : Fact (Irreducible P) := ⟨hP.2⟩
  let φ := AdjoinRoot.mk P
  have h0 : P ∣ U*(∏ Q ∈ S, Q) := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun Q => Q) hp) _
  have hi := (AdjoinRoot.mk_eq_zero (f := P)).mpr (h0.trans hI)
  have hj := (AdjoinRoot.mk_eq_zero (f := P)).mpr hJ
  have h := (AdjoinRoot.mk_eq_zero (f := P)).mpr hv
  simp only [map_sub, map_one, sub_eq_zero, map_mul, map_pow] at hi hj
  rw [← crtCof_mul hp, crtFactor_derivative φ (AdjoinRoot.mk_self (f := P))] at hi
  obtain ⟨hz,_,hb,he⟩ := crtQuot hi hj (φ (derivative (basisValue E K t))) (φ H)
  constructor
  · have hw : φ (W E K) = φ E * φ (derivative K) - φ (derivative E) * φ K := by
      rw [W, hasseDeriv_one, map_sub, map_mul, map_mul]
    simp only [basisValue, map_add, map_mul, map_pow] at h
    rw [crtPart, dite_eq_left hP]
    simp only [crtEval, crtLine, crtPhaseBase, dite_eq_left hP.2, crtRow]
    rw [← hw, ite_eq_left ⟨hz,h⟩]
    rw [basisValue_deriv, map_add, map_mul, map_mul, map_pow, map_pow] at he
    rw [he, AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, ← jetResidueChar_mk hP.1]
    simp only [map_mul, map_pow, basisValue_deriv, map_add, φ]
  · intro hH
    simp only [crtPhaseBase, dite_eq_left hP.2]
    exact div_ne_zero (neg_ne_zero.mpr (fun h1 => hH (AdjoinRoot.mk_eq_zero.mp h1))) hb

theorem crtPhase_off (hP : P.Monic ∧ Irreducible P)
    (hv : ¬P ∣ basisValue E K t) (Z : CrtBase) (S : Finset R3) :
    crtPart Z S t P E K = 0 := by
  let _ : Fact (Irreducible P) := ⟨hP.2⟩
  have hn : AdjoinRoot.mk P (basisValue E K t) ≠ 0 :=
    fun h => hv (AdjoinRoot.mk_eq_zero.mp h)
  simp only [basisValue, map_mul, map_add, map_pow] at hn
  rw [crtPart, dite_eq_left hP]
  simp only [crtEval, crtLine, crtRow, hn, and_false, ite_false]

end Chowla02

/- CrtPhaseProd -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {S : Finset R3} {B H I U E K : R3} {t : R3 × R3}

theorem crtPhase_zero (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hv : ¬(∏ P ∈ S, P) ∣ basisValue E K t) (Z : CrtBase) :
    crtValue Z S t E K = 0 := by
  have hx := mt (varShared_prod_dvd hS) hv
  push Not at hx
  obtain ⟨P,hp,h⟩ := hx
  exact prod_eq_zero hp (crtPhase_off (hS P hp) h Z S)

theorem crtPhase_prod (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hI : U*(∏ Q ∈ S, Q) ∣ I*(B*(derivative (U*(∏ Q ∈ S, Q)))^2*(W E K)^2)-1)
    (hv : (∏ P ∈ S, P) ∣ basisValue E K t) (H : R3) :
    crtValue (crtPhaseBase B H) S t E K =
      ZMod.stdAddChar (-res3 (∏ P ∈ S, P) (I*U^2*derivative (basisValue E K t)*H)) ∧
      ∀ P ∈ S, ¬P ∣ H → crtPhaseBase B H P ≠ 0 := by
  obtain ⟨J,hJ,hr⟩ := crtResidue hS 1
  simp only [pow_one] at hJ hr
  have hf (P : R3) (hp : P ∈ S) := crtPhase_local (hS P hp) hp hI (hJ P hp)
    ((dvd_prod_of_mem (fun Q => Q) hp).trans hv) H
  refine ⟨?_,fun P hp => (hf P hp).2⟩
  rw [crtValue, hr, ← sum_neg_distrib, crtAdd_product]
  exact prod_congr rfl fun P hp => (hf P hp).1

end Chowla02

/- CrtSplit -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {S : Finset R3} {p q Y E K U M L I : R3} {t : R3 × R3}

noncomputable def crtFront (Z Y p A V : R3) : ℂ :=
  ZMod.stdAddChar (-res3 ((Z*Y)^2) ((V /ₘ (p*Y))*A))

theorem crtFront_norm (Z Y p A V : R3) : ‖crtFront Z Y p A V‖ = 1 :=
  AddChar.norm_apply _ _

theorem crtPhase_split (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hU : U.Monic) (hY : Y = U*(∏ P ∈ S,P)) (hc : IsCoprime (∏ P ∈ S,P) U)
    (hI : Y ∣ I*(q^3*(p*derivative Y)^2*(W E K)^2*L^2*M^2)-1)
    (hv : Y ∣ basisValue E K (U*t.1,U*t.2)) (a b A : R3) :
    basisPhase (W E K) Y M L a b p I A E K (U*t.1,U*t.2) =
      crtFront (W E K) Y p A (basisValue E K (U*t.1,U*t.2)) *
        crtValue (crtPhaseBase (q^3*p^2*L^2*M^2) (W (M*L*p) (M*b-L*a))) S t E K := by
  let H := W (M*L*p) (M*b-L*a)
  have hy := (crtTrim_dvd hY hc E K t).mp hv
  have hi : Y ∣ I*(q^3*p^2*L^2*M^2*(derivative Y)^2*(W E K)^2)-1 := by
    convert hI using 1
    ring
  rw [hY] at hi
  have he := (crtPhase_prod hS hi hy H).1
  have hd : (∏ P ∈ S,P).Monic := monic_prod_of_monic S _ (fun P hp => (hS P hp).1)
  have hr :
      res3 Y (I*((U*t.1)^3*derivative E+(U*t.2)^3*derivative K)*H) =
      res3 (∏ P ∈ S,P) (I*U^2*derivative (basisValue E K t)*H) := by
    rw [hY, mul_comm U (∏ P ∈ S,P), ← res3_scale hd hU (I*U^2*derivative (basisValue E K t)*H),
      basisValue_deriv]
    congr 1
    ring
  simp only [basisPhase, crtFront]
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, hr, he]

end Chowla02
