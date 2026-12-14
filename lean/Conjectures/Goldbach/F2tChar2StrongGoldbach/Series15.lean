import Conjectures.Goldbach.F2tChar2StrongGoldbach.Part27b2CSplitAndRegimesFq
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series04
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series10
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series11
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series14
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Walsh
import Mathlib.FieldTheory.Finite.GaloisField

-- Adapted for this bundle from SuperPolyChar2.Part44bTraceSieve. See entry for licenses and changes.
section Part44bTraceSieve
namespace SuperPolyChar2.Part44b

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 Char2Chowla.Part25d1
open SuperPolyChar2.Part39a SuperPolyChar2.Part42a SuperPolyChar2.Part42b
open scoped Classical

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]
noncomputable local instance finiteTraceBox (d : ℕ) : Fintype (degreeLT F d) := fintypeDegreeLTK F d

set_option maxHeartbeats 4000000 in
private noncomputable def wordForm {d : ℕ} (w : F[X]) : degreeLT F d →+ ZMod 2 where
  toFun x := trK ((w*x.1).coeff (d-1))
  map_zero' := by simp
  map_add' := by intro x y; simp [mul_add]

set_option maxHeartbeats 4000000 in
private theorem wordForm_injective {d : ℕ} (hd : 0< d) :
    Function.Injective (fun w : degreeLT F d => wordForm (d:=d) w.1) := by
  intro v w h
  apply Subtype.ext
  ext j
  by_cases hj : j< d
  · let i := (d-1)-j
    have hi : i< d := by dsimp [i]; omega
    by_contra hcoeff
    let a := v.1.coeff j - w.1.coeff j
    have ha : a≠0 := sub_ne_zero.mpr hcoeff
    obtain ⟨y,hy⟩ := trK_ne_zero (K:=F)
    let c := y/a
    let x : degreeLT F d := ⟨C c * X^i,mem_degreeLT.mpr (by
      apply (degree_mul_le ..).trans_lt
      rw [degree_X_pow]
      exact ((add_le_add_left degree_C_le _) : _ ≤ (0:WithBot ℕ)+i).trans_lt (by simpa using hi))⟩
    have hc := DFunLike.congr_fun h x
    change trK ((v.1*(C c*X^i)).coeff (d-1)) = trK ((w.1*(C c*X^i)).coeff (d-1)) at hc
    rw [show d-1=j+i by dsimp [i];omega,show v.1*(C c*X^i)=(C c*v.1)*X^i by ring,
      show w.1*(C c*X^i)=(C c*w.1)*X^i by ring,coeff_mul_X_pow,coeff_mul_X_pow,coeff_C_mul,coeff_C_mul] at hc
    apply hy
    rw [show y=c*v.1.coeff j-c*w.1.coeff j by rw [←mul_sub];exact (div_mul_cancel₀ y ha).symm,map_sub,hc,sub_self]
  · have hz (x : degreeLT F d) : x.1.coeff j=0 :=
      coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp x.2).trans_le (by exact_mod_cast (le_of_not_gt hj)))
    rw [hz v,hz w]

set_option maxHeartbeats 4000000 in
private theorem word_orthogonal {d : ℕ} (hd : 0< d) (v w : degreeLT F d) :
    wAvg (fun x : degreeLT F d => walshSign (wordForm (d:=d) v.1 x)*walshSign (wordForm (d:=d) w.1 x)) =
      if v=w then 1 else 0 := by
  classical
  have he (x : degreeLT F d) : walshSign (wordForm (d:=d) v.1 x)*walshSign (wordForm (d:=d) w.1 x) =
      walshSign (((wordForm (d:=d) v.1)+(wordForm (d:=d) w.1)) x) := (walshSign_add ..).symm
  have hz : (wordForm (d:=d) v.1)+(wordForm (d:=d) w.1)=0 ↔ v=w := by
    constructor
    · intro h
      apply wordForm_injective hd
      ext x
      have hx := DFunLike.congr_fun h x
      change wordForm (d:=d) v.1 x+wordForm (d:=d) w.1 x=0 at hx
      exact add_right_cancel (hx.trans (CharTwo.add_self_eq_zero _).symm)
    · rintro rfl
      ext x
      change wordForm (d:=d) v.1 x+wordForm (d:=d) v.1 x=0
      exact CharTwo.add_self_eq_zero _
  simp_rw [he]
  rw [wAvg,sum_primal_walshSign]
  by_cases h : v=w
  · rw [ite_eq_left (hz.mpr h),ite_eq_left h,div_self (by exact_mod_cast Fintype.card_ne_zero)]
  · rw [ite_eq_right (fun he => h (hz.mp he)),ite_eq_right h,zero_div]

set_option maxHeartbeats 4000000 in
noncomputable def primeSign (p u x : F[X]) : ℝ :=
  walshSign (trK ((frequencyWord 1 p (u*x)).coeff 0))

omit [Fintype F] [CharP F 2] in
set_option maxHeartbeats 4000000 in
private theorem freq_lt {p u : F[X]} {d t : ℕ} (hm : p.Monic) (ht : p.natDegree=t)
    (du : u.natDegree< t) :
    (frequencyWord d p u).degree < (↑d:WithBot ℕ) := by
  change ((X^d*u)/ₘp).degree < _
  by_cases hz : (X^d*u)/ₘp=0
  · simp [hz]
  by_cases h0 : u=0
  · simp [h0] at hz
  have hle : p.degree ≤ (X^d*u).degree := le_of_not_gt (fun he => hz ((divByMonic_eq_zero_iff hm).mpr he))
  rw [degree_eq_natDegree hm.ne_zero,degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ X_ne_zero) h0),
    natDegree_mul (pow_ne_zero _ X_ne_zero) h0,natDegree_X_pow,ht] at hle
  have ha : t≤ d+u.natDegree := by exact_mod_cast hle
  rw [degree_eq_natDegree hz,natDegree_divByMonic _ hm,natDegree_mul (pow_ne_zero _ X_ne_zero) h0,natDegree_X_pow,ht]
  exact_mod_cast (by omega : d+u.natDegree-t < d)

set_option maxHeartbeats 4000000 in
theorem prime_large_sieve (S : Finset (F[X] × F[X])) {d t : ℕ} (hd : 0< d)
    (hm : ∀ z∈ S, z.1.Monic) (hi : ∀ z∈ S, Irreducible z.1)
    (dt : ∀ z∈ S, z.1.natDegree=t) (hn : ∀ z∈ S, z.2≠0)
    (du : ∀ z∈ S, z.2.natDegree< t) (a : ↥S→ℝ) :
    wAvg (fun x : degreeLT F d => (∑ z : ↥S, a z*primeSign z.1.1 z.1.2 x.1)^2) ≤
      ((qK F:ℝ)^(2*t-d))*∑ z : ↥S,(a z)^2 := by
  classical
  let key (z : ↥S) : degreeLT F d := ⟨frequencyWord d z.1.1 z.1.2,
    mem_degreeLT.mpr (freq_lt (hm _ z.2) (dt _ z.2) (du _ z.2))⟩
  have hM (w : degreeLT F d) : ((univ:Finset ↥S).filter (fun z => key z=w)).card ≤ (qK F)^(2*t-d) := by
    let U := (univ:Finset ↥S).filter (fun z => key z=w)
    let V := S.filter (fun z => frequencyWord d z.1 z.2=w.1)
    let f (z : ↥U) : ↥V := ⟨z.1.1,mem_filter.mpr ⟨z.1.2,congrArg Subtype.val ((mem_filter.mp z.2).2)⟩⟩
    have hf : Function.Injective f := by
      intro x y e
      exact Subtype.ext (Subtype.ext (congrArg (fun z : ↥V => z.1) e))
    have hh := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe,Fintype.card_coe] at hh
    have h₁ := word_fiber_bound S d t hm hi dt hn du w.1
    refine hh.trans (le_trans ?_ h₁)
    apply Finset.card_le_card
    intro z hz
    simpa only [V,Finset.mem_filter] using hz
  have hw (x : degreeLT F d) (z : ↥S) : primeSign z.1.1 z.1.2 x.1 = walshSign (wordForm (key z).1 x) := by
    unfold primeSign
    exact congrArg (fun z : F => walshSign (trK z)) (word_pairing (hm _ z.2) _ _ hd (mem_degreeLT.mp x.2)).symm
  simp_rw [hw]
  have hs := large_sieve (fun w : degreeLT F d => fun x => walshSign (wordForm (d:=d) w.1 x))
    (word_orthogonal hd) key _ hM a
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hs

end SuperPolyChar2.Part44b
namespace SuperPolyChar2.Part44b

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1
open SuperPolyChar2.Part39a SuperPolyChar2.Part32a SuperPolyChar2.Part42a SuperPolyChar2.Part42b
open scoped Classical
variable {F₂ : Type*} [Field F₂] [Fintype F₂] [CharP F₂ 2]
noncomputable local instance finiteTracePairBox (n : ℕ) : Fintype (degreeLT F₂ n) := fintypeDegreeLTK F₂ n
noncomputable local instance finiteTracePairMonics (n : ℕ) : Fintype (MonicDegK F₂ n) := fintypeMonicDegK F₂ n

set_option maxHeartbeats 4000000 in
theorem two_prime_large_sieve (S : Finset (F₂[X] × F₂[X])) {d t : ℕ} (hd : 0< d)
    (hm : ∀ z∈ S, z.1.Monic) (hi : ∀ z∈ S, Irreducible z.1)
    (dt : ∀ z∈ S, z.1.natDegree=t) (hn : ∀ z∈ S, z.2≠0)
    (du : ∀ z∈ S, z.2.natDegree< t) (a : ↥S→↥S→ℝ) :
    wAvg (fun z : degreeLT F₂ d × degreeLT F₂ d =>
      (∑ i : ↥S, (∑ j : ↥S, a i j*primeSign j.1.1 j.1.2 z.2.1) * primeSign i.1.1 i.1.2 z.1.1)^2) ≤
      ((qK F₂:ℝ)^(2*t-d))^2 * ∑ i : ↥S, ∑ j : ↥S, (a i j)^2 := by
  let M := (qK F₂:ℝ)^(2*t-d)
  let f (x y : degreeLT F₂ d) :=
    (∑ i : ↥S, (∑ j : ↥S, a i j*primeSign j.1.1 j.1.2 y.1)*primeSign i.1.1 i.1.2 x.1)^2
  have h₁ (y:degreeLT F₂ d) : wAvg (fun x => f x y) ≤
      M*∑ i : ↥S, (∑ j : ↥S,a i j*primeSign j.1.1 j.1.2 y.1)^2 :=
    prime_large_sieve S hd hm hi dt hn du _
  have h₂ (i:↥S) := prime_large_sieve S hd hm hi dt hn du (a i)
  have hprod : wAvg (fun z : degreeLT F₂ d × degreeLT F₂ d => f z.1 z.2) =
      wAvg (fun y => wAvg (fun x => f x y)) := by
    unfold wAvg
    rw [Fintype.sum_prod_type,Finset.sum_comm,←Finset.sum_div,Fintype.card_prod,Nat.cast_mul,div_div]
  change wAvg (fun z : degreeLT F₂ d × degreeLT F₂ d => f z.1 z.2) ≤ M^2 * _
  rw [hprod]
  have hstep := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := (Finset.univ : Finset (degreeLT F₂ d))) (fun y _ => h₁ y))
    (Nat.cast_nonneg (Fintype.card (degreeLT F₂ d)) : 0 ≤ (Fintype.card (degreeLT F₂ d):ℝ))
  refine hstep.trans ?_
  rw [←Finset.mul_sum,Finset.sum_comm, mul_div_assoc,pow_two,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [M]; positivity)
  rw [Finset.sum_div,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h₂ i

set_option maxHeartbeats 4000000 in
theorem frobenius_prime_large_sieve {A d t : ℕ} (hd : 0< d)
    {π τ : F₂[X]} (hπ : π.Monic) (hτ : τ.Monic) (hπi : Irreducible π) (hτi : Irreducible τ) (hne : π≠τ)
    (v w : F₂[X]) (h₁ : ∀ x : MonicDegK F₂ A, (axisD π x.1-v).degree < (↑d:WithBot ℕ))
    (h₂ : ∀ x : MonicDegK F₂ A, (axisD τ x.1-w).degree < (↑d:WithBot ℕ))
    (S : Finset (F₂[X] × F₂[X]))
    (hm : ∀ z∈ S, z.1.Monic) (hi : ∀ z∈ S, Irreducible z.1)
    (dt : ∀ z∈ S, z.1.natDegree=t) (hn : ∀ z∈ S, z.2≠0)
    (du : ∀ z∈ S, z.2.natDegree< t) (a : ↥S→↥S→ℝ) :
    wAvg (fun x : MonicDegK F₂ A => (∑ i : ↥S, (∑ j : ↥S,
        a i j*primeSign j.1.1 j.1.2 (axisD τ x.1-w))*primeSign i.1.1 i.1.2 (axisD π x.1-v))^2) ≤
      ((qK F₂:ℝ)^(2*d)/(qK F₂:ℝ)^A)*((qK F₂:ℝ)^(2*t-d))^2 * ∑ i : ↥S, ∑ j : ↥S, (a i j)^2 := by
  let f (x : MonicDegK F₂ A) : degreeLT F₂ d × degreeLT F₂ d :=
    (⟨axisD π x.1-v,mem_degreeLT.mpr (h₁ x)⟩,⟨axisD τ x.1-w,mem_degreeLT.mpr (h₂ x)⟩)
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    apply axis_pair_injective hπ hτ hπi hτi hne
    exact Prod.ext (sub_left_inj.mp (congrArg (fun z : degreeLT F₂ d × degreeLT F₂ d => z.1.1) e))
      (sub_left_inj.mp (congrArg (fun z : degreeLT F₂ d × degreeLT F₂ d => z.2.1) e))
  let W (z : degreeLT F₂ d × degreeLT F₂ d) :=
    ∑ i : ↥S,(∑ j : ↥S,a i j*primeSign j.1.1 j.1.2 z.2.1)*primeSign i.1.1 i.1.2 z.1.1
  have hsub := restrict_second_moment f inj W
  simp only [Fintype.card_prod,card_degreeLTK,card_monicDegK,Nat.cast_mul,Nat.cast_pow] at hsub
  rw [←pow_add,←two_mul] at hsub
  refine hsub.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (two_prime_large_sieve S hd hm hi dt hn du a) (by positivity)

end SuperPolyChar2.Part44b

namespace SuperPolyChar2.Part44b

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 Char2Chowla.Part25d1
open SuperPolyChar2.Part39a SuperPolyChar2.Part42b
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] [CharP F 2]
noncomputable local instance finiteTraceResidues (d : ℕ) : Fintype (degreeLT F d) := fintypeDegreeLTK F d

omit [Fintype F] in
set_option maxHeartbeats 4000000 in
theorem primeSign_add (p u x y : F[X]) :
    primeSign p u (x+y) = primeSign p u x * primeSign p u y := by
  simp only [primeSign,frequencyWord,mul_add,add_divByMonic,coeff_add,map_add,walshSign_add]

omit [Fintype F] in
set_option maxHeartbeats 4000000 in
theorem primeSign_multiple {p : F[X]} (hm : p.Monic) (u z : F[X]) :
    primeSign p u (p*z) = 1 := by
  unfold primeSign frequencyWord
  rw [pow_one,show X*(u*(p*z)) = p*(X*(u*z)) by ring,mul_divByMonic_cancel_left _ hm]
  simp only [coeff_X_mul_zero,map_zero,walshSign_zero]

set_option maxHeartbeats 4000000 in
theorem residue_orthogonality {p : F[X]} {t : ℕ} (hm : p.Monic) (dt : p.natDegree=t)
    (ht : 0< t) (x : F[X]) :
    wAvg (fun u : degreeLT F t => primeSign p u.1 x) = if p∣x then 1 else 0 := by
  classical
  by_cases h : p∣x
  · rw [ite_eq_left h]
    obtain ⟨z,rfl⟩ := h
    simp only [primeSign_multiple hm,wAvg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact div_self (by exact_mod_cast Fintype.card_ne_zero)
  rw [ite_eq_right h]
  let R := x %ₘ p
  have hr : R≠0 := fun he => h ((modByMonic_eq_zero_iff_dvd hm).mp he)
  have hrdeg : R.natDegree< t := by
    have he := degree_modByMonic_lt x hm
    rw [degree_eq_natDegree hr,degree_eq_natDegree hm.ne_zero,dt] at he
    exact_mod_cast he
  let w : degreeLT F t := ⟨frequencyWord t p R,mem_degreeLT.mpr (freq_lt hm dt hrdeg)⟩
  have hn : w≠0 := by
    intro e
    have he := congrArg Subtype.val e
    change (X^t*R)/ₘp=0 at he
    have hd := (divByMonic_eq_zero_iff hm).mp he
    rw [degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ X_ne_zero) hr),degree_eq_natDegree hm.ne_zero,
      natDegree_mul (pow_ne_zero _ X_ne_zero) hr,natDegree_X_pow,dt] at hd
    have : t+R.natDegree< t := by exact_mod_cast hd
    omega
  have hx (u : degreeLT F t) : primeSign p u.1 x =
      walshSign (wordForm (d:=t) w.1 u)*walshSign (wordForm (d:=t) 0 u) := by
    calc primeSign p u.1 x = primeSign p u.1 (R+p*(x/ₘp)) := by rw [show R+p*(x/ₘp)=x from modByMonic_add_div x p]
         _ = primeSign p u.1 R := by rw [primeSign_add,primeSign_multiple hm,mul_one]
         _ = _ := by
           simp only [wordForm,AddMonoidHom.coe_mk,ZeroHom.coe_mk,zero_mul,coeff_zero,map_zero,walshSign_zero,mul_one,primeSign]
           rw [mul_comm u.1 R,←word_pairing hm R u.1 ht (mem_degreeLT.mp u.2)]
  simp_rw [hx]
  exact (word_orthogonal ht w 0).trans (ite_eq_right hn)

set_option maxHeartbeats 4000000 in
theorem residue_parseval {p : F[X]} {t : ℕ} (hm : p.Monic) (dt : p.natDegree=t)
    (ht : 0< t) {I : Type*} [Fintype I] (x : I→F[X]) (c : I→ℝ) :
    wAvg (fun u : degreeLT F t => (∑ i, c i*primeSign p u.1 (x i))^2) =
      ∑ i, ∑ j, (c i*c j)*(if p∣x i+x j then 1 else 0) := by
  classical
  have hx (u : degreeLT F t) :
      (∑ i, c i*primeSign p u.1 (x i))^2 =
        ∑ i, ∑ j, (c i*c j)*primeSign p u.1 (x i+x j) := by
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [primeSign_add]
    ring
  simp_rw [hx]
  unfold wAvg
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.mul_sum,mul_div_assoc]
  exact congrArg (fun v:ℝ=>(c i*c j)*v) (residue_orthogonality hm dt ht (x i+x j))

end SuperPolyChar2.Part44b

end Part44bTraceSieve

-- Adapted for this bundle from SuperPolyChar2.Part63HayesWildDictionary. See entry for licenses and changes.
section Part63HayesWildDictionary
namespace SuperPolyChar2.Part63

open Polynomial Finset Part53HayesUnits
open scoped Classical
noncomputable section

section Digits

variable {K : Type*} [Field K] {k : ℕ}

set_option maxHeartbeats 4000000 in
def wildDigits (x : Trunc K k) (i : Fin (k+1)) : K :=
  (AdjoinRoot.mk_surjective x).choose.coeff i.val

set_option maxHeartbeats 4000000 in
theorem wildDigits_mk (P : K[X]) (i : Fin (k+1)) :
    wildDigits (AdjoinRoot.mk (powerMod k) P) i = P.coeff i.val := by
  have h := AdjoinRoot.mk_eq_mk.mp (AdjoinRoot.mk_surjective
    (AdjoinRoot.mk (powerMod k) P)).choose_spec
  exact sub_eq_zero.mp ((coeff_sub _ _ _).symm.trans
    (X_pow_dvd_iff.mp h i.val i.isLt))

set_option maxHeartbeats 4000000 in
theorem wildDigits_zero (x : Trunc K k) :
    wildDigits x 0 = constant k x := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [wildDigits_mk, constant_mk]
  rfl

set_option maxHeartbeats 4000000 in
theorem wildDigits_injective :
    Function.Injective (wildDigits (K := K) (k := k)) := by
  intro x y h
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨Q,rfl⟩ := AdjoinRoot.mk_surjective y
  apply AdjoinRoot.mk_eq_mk.mpr
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_sub, sub_eq_zero]
  simpa only [wildDigits_mk] using congrFun h ⟨i, hi⟩

set_option maxHeartbeats 4000000 in
theorem wildDigits_surjective :
    Function.Surjective (wildDigits (K := K) (k := k)) := by
  intro d
  refine ⟨AdjoinRoot.mk (powerMod k) (∑ i : Fin (k+1), monomial i.val (d i)), ?_⟩
  funext i
  rw [wildDigits_mk, finsetSum_coeff, sum_eq_single i]
  · exact coeff_monomial_same _ _
  · intro j _ hj
    exact coeff_monomial_of_ne _ (fun e => hj (Fin.ext e.symm))
  · simp

set_option maxHeartbeats 4000000 in
private theorem wild_unit (x : Trunc K k) (hx : constant k x ≠ 0) : IsUnit x := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [constant_mk] at hx
  have h : (C (P.coeff 0)⁻¹ * P).coeff 0 = 1 := by
    rw [coeff_C_mul, inv_mul_cancel₀ hx]
  have hm := mk_isUnit k h
  rw [map_mul, IsUnit.mul_iff] at hm
  exact hm.2

set_option maxHeartbeats 4000000 in
private theorem wild_exists_digits (a : K) (ha : a ≠ 0) (d : Fin k → K) :
    ∃ u : (Trunc K k)ˣ, constant k u.val = a ∧ ∀ i : Fin k,
      wildDigits u.val i.succ = d i := by
  let e : Fin (k+1) → K := Fin.cons a d
  obtain ⟨x,hx⟩ := wildDigits_surjective e
  have h0 : constant k x = a := by rw [← wildDigits_zero, hx]; exact Fin.cons_zero _ _
  let h := wild_unit x (h0 ▸ ha)
  refine ⟨h.unit, ?_, ?_⟩
  · rw [h.unit_spec, h0]
  · intro i
    rw [h.unit_spec, hx]
    exact Fin.cons_succ _ _ _

set_option maxHeartbeats 4000000 in
def wildUnitEquiv (K : Type*) [Field K] (k : ℕ) :
    (Trunc K k)ˣ ≃ (Kˣ × (Fin k → K)) := by
  refine Equiv.ofBijective (fun x => (Units.map (constant k).toMonoidHom x,
    fun i : Fin k => wildDigits x.val i.succ)) ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨h₀,hd⟩ := Prod.mk.inj h
    apply Units.ext
    apply wildDigits_injective
    funext i
    refine Fin.cases ?_ (fun j => congrFun hd j) i
    rw [wildDigits_zero, wildDigits_zero]
    exact congrArg Units.val h₀
  · rintro ⟨a,d⟩
    obtain ⟨x,hx,hxd⟩ := wild_exists_digits a.val a.ne_zero d
    exact ⟨x, Prod.ext (Units.ext hx) (funext hxd)⟩

set_option maxHeartbeats 4000000 in
def wildTopEquiv (K : Type*) [Field K] (k : ℕ) :
    oneUnits (K := K) k ≃ (Fin k → K) := by
  refine Equiv.ofBijective (fun x i => wildDigits x.val.val i.succ) ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    apply (wildUnitEquiv K k).injective
    apply Prod.ext
    · have hx : Units.map (constant k).toMonoidHom x.val = 1 := x.property
      have hy : Units.map (constant k).toMonoidHom y.val = 1 := y.property
      exact hx.trans hy.symm
    · exact h
  · intro d
    obtain ⟨x,hx,hxd⟩ := wild_exists_digits (1 : K) one_ne_zero d
    have hu : Units.map (constant k).toMonoidHom x = 1 := Units.ext hx
    exact ⟨⟨x,hu⟩, funext hxd⟩

set_option maxHeartbeats 4000000 in
theorem wild_top_card (K : Type*) [Field K] (k : ℕ) :
    Nat.card (oneUnits (K := K) k) = Nat.card K ^ k := by
  rw [Nat.card_congr (wildTopEquiv K k), Nat.card_fun, Nat.card_fin]

set_option maxHeartbeats 4000000 in
theorem wild_unit_card (K : Type*) [Field K] (k : ℕ) :
    Nat.card (Trunc K k)ˣ = (Nat.card K - 1) * Nat.card K ^ k := by
  rw [Nat.card_congr (wildUnitEquiv K k), Nat.card_prod, Nat.card_units, Nat.card_fun,
    Nat.card_fin]

set_option maxHeartbeats 4000000 in
theorem splitFiberBox_card {ι : Type*} [Fintype ι] (K : Type*) [Field K] [Fintype K]
    (m : ι → ℕ) (k : ℕ) :
    Nat.card (SplitFiberBox K m k) =
      (Fintype.card K)^k * ∏ i, (Fintype.card K - 1) * (Fintype.card K)^(m i) := by
  unfold SplitFiberBox
  rw [Nat.card_prod, Nat.card_pi, wild_top_card, mul_comm]
  simp only [wild_unit_card, Nat.card_eq_fintype_card (α := K)]

set_option maxHeartbeats 4000000 in
abbrev splitBoxFintype {ι : Type*} [Fintype ι] (K : Type*) [Field K] [Fintype K]
    (m : ι → ℕ) (k : ℕ) : Fintype (SplitFiberBox K m k) := by
  letI : ∀ i, Fintype (Trunc K (m i))ˣ :=
    fun i => Fintype.ofEquiv _ (wildUnitEquiv K (m i)).symm
  letI : Fintype (oneUnits (K := K) k) := Fintype.ofEquiv _ (wildTopEquiv K k).symm
  unfold SplitFiberBox
  infer_instance

end Digits

section Descent

variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E]
  [Algebra F E] {k : ℕ}

set_option maxHeartbeats 4000000 in
theorem wild_frob_mk (k : ℕ) (P : E[X]) :
    truncFiberFrob F E k (AdjoinRoot.mk (powerMod k) P) =
      AdjoinRoot.mk (powerMod k)
        (P.map (FiniteField.frobeniusAlgEquivOfAlgebraic F E).toRingHom) := by
  unfold truncFiberFrob
  rw [AdjoinRoot.coe_mapRingEquiv]
  unfold AdjoinRoot.map
  rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
    ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]
  rfl

set_option maxHeartbeats 4000000 in
theorem wild_frob_digit (x : Trunc E k) (i : Fin (k+1)) :
    wildDigits (truncFiberFrob F E k x) i =
      FiniteField.frobeniusAlgEquivOfAlgebraic F E (wildDigits x i) := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [wild_frob_mk, wildDigits_mk, coeff_map, wildDigits_mk]
  rfl

omit [Fintype F] [Finite E] in
set_option maxHeartbeats 4000000 in
theorem wild_incl_digit (x : Trunc F k) (i : Fin (k+1)) :
    wildDigits (truncFiberIncl F E k x) i = algebraMap F E (wildDigits x i) := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [truncFiberIncl_mk, wildDigits_mk, coeff_map, wildDigits_mk]

set_option maxHeartbeats 4000000 in
theorem wild_frob_period (x : Trunc E k) :
    (truncFiberFrob F E k)^[Module.finrank F E] x = x := by
  apply wildDigits_injective
  funext i
  have h (s : ℕ) : wildDigits ((truncFiberFrob F E k)^[s] x) i =
      (FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ s) (wildDigits x i) := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply', wild_frob_digit, ih, pow_succ']
      rfl
  rw [h, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F E, pow_orderOf_eq_one]
  rfl

set_option maxHeartbeats 4000000 in
theorem wild_fixed_descent {x : Trunc E k} (hx : truncFiberFrob F E k x = x) :
    ∃ z : Trunc F k, truncFiberIncl F E k z = x := by
  have h (i : Fin (k+1)) : wildDigits x i ∈ Set.range (algebraMap F E) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro φ
    obtain ⟨j,rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E).2 φ
    rw [AlgEquiv.coe_pow]
    apply Function.iterate_fixed
    rw [← wild_frob_digit, hx]
  choose d hd using h
  obtain ⟨z,hz⟩ := wildDigits_surjective d
  refine ⟨z, wildDigits_injective ?_⟩
  funext i
  rw [wild_incl_digit, hz, hd i]

set_option maxHeartbeats 4000000 in
theorem wild_fixed_unit_descent {x : (Trunc E k)ˣ}
    (hx : Units.map (truncFiberFrob F E k).toMonoidHom x = x) :
    ∃ z : (Trunc F k)ˣ, Units.map (truncFiberIncl F E k).toMonoidHom z = x := by
  obtain ⟨z,hz⟩ := wild_fixed_descent F (x := x.val) (congrArg Units.val hx)
  have hn : constant k z ≠ 0 := by
    intro hc
    have h : constant k x.val ≠ 0 :=
      (Units.map (constant k).toMonoidHom x).ne_zero
    apply h
    rw [← hz, truncFiberIncl_constant, hc, map_zero]
  let h := wild_unit z hn
  refine ⟨h.unit, Units.ext ?_⟩
  change truncFiberIncl F E k h.unit.val = x.val
  rw [h.unit_spec, hz]

set_option maxHeartbeats 4000000 in
theorem wild_fixed_top_descent {x : oneUnits (K := E) k}
    (hx : Units.map (truncFiberFrob F E k).toMonoidHom x.val = x.val) :
    ∃ z : oneUnits (K := F) k, Units.map (truncFiberIncl F E k).toMonoidHom z.val = x.val := by
  obtain ⟨z,hz⟩ := wild_fixed_unit_descent F hx
  have hz₁ : constant k z.val = 1 := by
    apply (algebraMap F E).injective
    have h : truncFiberIncl F E k z.val = x.val.val := congrArg Units.val hz
    rw [map_one, ← truncFiberIncl_constant, h]
    exact congrArg Units.val
      (show Units.map (constant k).toMonoidHom x.val = 1 from x.property)
  have hu : Units.map (constant k).toMonoidHom z = 1 := Units.ext hz₁
  exact ⟨⟨z,hu⟩,hz⟩

set_option maxHeartbeats 4000000 in
theorem wild_lang_norm {u y : (Trunc E k)ˣ}
    (hy : Units.map (truncFiberFrob F E k).toMonoidHom y = u*y) :
    normFiberPrefix (truncFiberFrob F E k) u (Module.finrank F E) = 1 := by
  let σ := truncFiberFrob F E k
  have h (s : ℕ) : (normFiberPrefix σ u s * y).val = σ^[s] y.val := by
    induction s with
    | zero => simp [normFiberPrefix]
    | succ s ih =>
      rw [normFiberPrefix_succ, mul_assoc, ← hy, ← map_mul,
        Function.iterate_succ_apply', ← ih]
      rfl
  apply mul_right_cancel (b := y)
  rw [one_mul]
  apply Units.ext
  exact (h _).trans (wild_frob_period F y.val)

set_option maxHeartbeats 4000000 in
theorem wild_lang_quotient {u y w : (Trunc E k)ˣ}
    (hy : Units.map (truncFiberFrob F E k).toMonoidHom y = u*y)
    (hw : Units.map (truncFiberFrob F E k).toMonoidHom w = u*w) :
    Units.map (truncFiberFrob F E k).toMonoidHom (y⁻¹ * w) = y⁻¹ * w := by
  rw [map_mul, map_inv, hy, hw, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

set_option maxHeartbeats 4000000 in
theorem wild_lang_norm_eq {a c y : (Trunc E k)ˣ}
    (hy : Units.map (truncFiberFrob F E k).toMonoidHom y = (a * c⁻¹)*y) :
    normFiberPrefix (truncFiberFrob F E k) a (Module.finrank F E) =
      normFiberPrefix (truncFiberFrob F E k) c (Module.finrank F E) := by
  have h := wild_lang_norm F hy
  change normFiberPrefixHom (truncFiberFrob F E k) _ (a * c⁻¹) = 1 at h
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  exact h

end Descent

section ExactSplit

variable {ι : Type*} (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E]
  [Algebra F E] {m : ι → ℕ} {k : ℕ}

omit [Fintype F] [Finite E] in
set_option maxHeartbeats 4000000 in
def splitBoxIncl (E : Type*) [Field E] [Algebra F E] (m : ι → ℕ) (k : ℕ) :
    SplitFiberBox F m k →* SplitFiberBox E m k where
  toFun z := (fun i => Units.map (truncFiberIncl F E (m i)).toMonoidHom (z.1 i),
    ⟨_,truncFiberIncl_oneUnits F k z.2⟩)
  map_one' := Prod.ext (funext fun _ => map_one _) (Subtype.ext (map_one _))
  map_mul' _ _ := Prod.ext (funext fun _ => map_mul _ _ _) (Subtype.ext (map_mul _ _ _))

omit [Fintype F] [Finite E] in
set_option maxHeartbeats 4000000 in
theorem splitBoxIncl_injective (m : ι → ℕ) (k : ℕ) :
    Function.Injective (splitBoxIncl F E m k) := by
  intro z w h
  apply Prod.ext
  · funext i
    exact Units.map_injective (f := (truncFiberIncl F E (m i)).toMonoidHom)
      (truncFiberIncl_injective F (m i)) (congrArg (fun p => p.1 i) h)
  · exact Subtype.ext (Units.map_injective (f := (truncFiberIncl F E k).toMonoidHom)
      (truncFiberIncl_injective F k) (congrArg (fun p => p.2.val) h))

set_option maxHeartbeats 4000000 in
theorem splitSolution_eq_norm {a c y : SplitFiberBox E m k}
    (hy : splitFiberSolution F a c y) : splitFiberNorm F a = splitFiberNorm F c :=
  Prod.ext (funext fun i => wild_lang_norm_eq F (hy.1 i)) (wild_lang_norm_eq F hy.2)

set_option maxHeartbeats 4000000 in
def splitSolutionEquiv {a c y : SplitFiberBox E m k} (hy : splitFiberSolution F a c y) :
    SplitFiberBox F m k ≃ {w // splitFiberSolution F a c w} := by
  let L (z : SplitFiberBox F m k) := y * splitBoxIncl F E m k z
  have hl (z : SplitFiberBox F m k) : splitFiberSolution F a c (L z) :=
    ⟨fun i => truncFiber_translate F (m i) (hy.1 i) (z.1 i),
      truncFiber_translate F k hy.2 z.2.val⟩
  refine Equiv.ofBijective (fun z => ⟨L z, hl z⟩) ⟨?_, ?_⟩
  · intro z w he
    apply splitBoxIncl_injective F (E := E)
    exact mul_left_cancel (a := y) (congrArg Subtype.val he)
  · rintro ⟨w,hw⟩
    choose z hz using fun i => wild_fixed_unit_descent F
      (wild_lang_quotient F (hy.1 i) (hw.1 i))
    obtain ⟨u,hu⟩ := wild_fixed_top_descent F (x := y.2⁻¹ * w.2)
      (wild_lang_quotient F hy.2 hw.2)
    have h : splitBoxIncl F E m k (z,u) = y⁻¹ * w :=
      Prod.ext (funext hz) (Subtype.ext hu)
    exact ⟨(z,u), Subtype.ext (show y * splitBoxIncl F E m k (z,u) = w by
      rw [h, mul_inv_cancel_left])⟩

set_option maxHeartbeats 4000000 in
theorem splitSolution_nonempty_iff (a c : SplitFiberBox E m k) :
    Nonempty {w // splitFiberSolution F a c w} ↔ splitFiberNorm F a = splitFiberNorm F c := by
  constructor
  · rintro ⟨⟨w,hw⟩⟩
    exact splitSolution_eq_norm F hw
  · intro h
    obtain ⟨f⟩ := splitFiber_embedding F h
    exact ⟨f 1⟩

set_option maxHeartbeats 4000000 in
theorem splitSolution_card (a c : SplitFiberBox E m k) :
    Nat.card {w // splitFiberSolution F a c w} =
    if splitFiberNorm F a = splitFiberNorm F c then Nat.card (SplitFiberBox F m k) else 0 := by
  split_ifs with h
  · obtain ⟨⟨y,hy⟩⟩ := (splitSolution_nonempty_iff F a c).mpr h
    exact Nat.card_congr (splitSolutionEquiv F hy).symm
  · have : IsEmpty {w // splitFiberSolution F a c w} :=
      not_nonempty_iff.mp (mt (splitSolution_nonempty_iff F a c).mp h)
    simp

set_option maxHeartbeats 4000000 in
theorem splitFiber_twist_exact {A : Type*} [Fintype (SplitFiberBox F m k)]
    [Fintype (SplitFiberBox E m k)] (U : Finset A) (f : A → SplitFiberBox E m k)
    (c : SplitFiberBox E m k) :
    Fintype.card (SplitFiberBox F m k) *
      (U.filter fun x => splitFiberNorm F (f x) = splitFiberNorm F c).card =
    ∑ x ∈ U, (univ.filter fun y => splitFiberSolution F (f x) c y).card := by
  rw [mul_comm, ← smul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro x _
  rw [← Fintype.card_subtype]
  simpa only [Nat.card_eq_fintype_card] using (splitSolution_card F (f x) c).symm

end ExactSplit

section Infinity

variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E] [Algebra F E]

omit [Finite E] in

set_option maxHeartbeats 4000000 in
theorem wild_linear_label (k : ℕ) (x : E) :
    (reverseUnit k (monic_X_sub_C x)).val.val =
      AdjoinRoot.mk (powerMod k) (1 - C x * X) := by
  rw [reverseUnit_coe, reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X,
    reflect_C, pow_one]

set_option maxHeartbeats 4000000 in
theorem wild_frob_linear (k : ℕ) (x : E) :
    Units.map (truncFiberFrob F E k).toMonoidHom (reverseUnit k (monic_X_sub_C x)).val =
      (reverseUnit k (monic_X_sub_C
        (FiniteField.frobeniusAlgEquivOfAlgebraic F E x))).val := by
  apply Units.ext
  change truncFiberFrob F E k (reverseUnit k (monic_X_sub_C x)).val.val = _
  rw [wild_linear_label, wild_frob_mk, wild_linear_label]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_C,
    Polynomial.map_X]
  rfl

set_option maxHeartbeats 4000000 in
theorem wild_frob_linear_iterate (k i : ℕ) (x : E) :
    (Units.map (truncFiberFrob F E k).toMonoidHom)^[i]
      (reverseUnit k (monic_X_sub_C x)).val =
      (reverseUnit k (monic_X_sub_C
        ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i) x))).val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, wild_frob_linear, pow_succ']
    rfl

set_option maxHeartbeats 4000000 in
theorem wild_norm_linear (k : ℕ) (x : E) :
    (normFiberPrefix (truncFiberFrob F E k)
      (reverseUnit k (monic_X_sub_C x)).val (Module.finrank F E)).val =
      AdjoinRoot.mk (powerMod k)
        (∏ i ∈ range (Module.finrank F E), (X - C
          ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i) x))).reverse := by
  unfold normFiberPrefix
  generalize Module.finrank F E = r
  induction r with
  | zero =>
    rw [range_zero, prod_empty, prod_empty, reverse, natDegree_one, reflect_one,
      pow_zero, map_one]
    rfl
  | succ r ih =>
    rw [prod_range_succ, prod_range_succ, Units.val_mul, ih, wild_frob_linear_iterate,
      reverseUnit_coe, reverse_mul_of_domain, map_mul]

set_option maxHeartbeats 4000000 in
theorem wild_norm_linear_descent (k : ℕ) (x : E) {P : F[X]} (hp : P.Monic)
    (he : P.map (algebraMap F E) =
      ∏ i ∈ range (Module.finrank F E), (X - C
        ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i) x))) :
    normFiberPrefix (truncFiberFrob F E k) (reverseUnit k (monic_X_sub_C x)).val
      (Module.finrank F E) =
      Units.map (truncFiberIncl F E k).toMonoidHom (reverseUnit k hp).val := by
  apply Units.ext
  rw [wild_norm_linear, ← he]
  change _ = truncFiberIncl F E k (reverseUnit k hp).val.val
  rw [reverseUnit_coe, truncFiberIncl_mk, reverse, hp.natDegree_map, reflect_map]
  rfl

end Infinity

section RelativeNorm

variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E]
  [Algebra F E] {k : ℕ}

set_option maxHeartbeats 4000000 in
theorem wild_norm_fixed (x : (Trunc E k)ˣ) :
    Units.map (truncFiberFrob F E k).toMonoidHom
      (normFiberPrefix (truncFiberFrob F E k) x (Module.finrank F E)) =
      normFiberPrefix (truncFiberFrob F E k) x (Module.finrank F E) := by
  let σ := truncFiberFrob F E k
  have h (r : ℕ) : ((Units.map σ.toMonoidHom)^[r] x).val = σ^[r] x.val := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      rfl
  have hσ : (Units.map σ.toMonoidHom)^[Module.finrank F E] x = x :=
    Units.ext ((h _).trans (wild_frob_period F x.val))
  apply mul_right_cancel (b := x)
  rw [← normFiberPrefix_succ]
  unfold normFiberPrefix
  rw [prod_range_succ, hσ]

set_option maxHeartbeats 4000000 in
def wildUnitNormBase (E : Type*) [Field E] [Finite E] [Algebra F E] (k : ℕ) :
    (Trunc E k)ˣ →* (Trunc F k)ˣ := by
  let I := Units.map (truncFiberIncl F E k).toMonoidHom
  let N := normFiberPrefixHom (truncFiberFrob F E k) (Module.finrank F E)
  have h (x : (Trunc E k)ˣ) : ∃ z, I z = N x :=
    wild_fixed_unit_descent F (wild_norm_fixed F x)
  have hinj : Function.Injective I :=
    Units.map_injective (truncFiberIncl_injective F k)
  refine { toFun := fun x => (h x).choose
           map_one' := hinj ?_
           map_mul' := fun x y => hinj ?_ }
  · rw [(h 1).choose_spec, map_one, map_one]
  · rw [(h (x*y)).choose_spec, map_mul, map_mul, (h x).choose_spec, (h y).choose_spec]

set_option maxHeartbeats 4000000 in
theorem wildUnitNormBase_spec (x : (Trunc E k)ˣ) :
    Units.map (truncFiberIncl F E k).toMonoidHom (wildUnitNormBase F E k x) =
      normFiberPrefix (truncFiberFrob F E k) x (Module.finrank F E) :=
  (wild_fixed_unit_descent F (wild_norm_fixed F x)).choose_spec

set_option maxHeartbeats 4000000 in
theorem wildUnitNormBase_top (x : oneUnits (K := E) k) :
    wildUnitNormBase F E k x.val ∈ oneUnits (K := F) k := by
  have hc : constant k x.val.val = 1 := congrArg Units.val
    (show Units.map (constant k).toMonoidHom x.val = 1 from x.property)
  have h (r : ℕ) :
      constant k (normFiberPrefix (truncFiberFrob F E k) x.val r).val = 1 := by
    induction r with
    | zero => simp [normFiberPrefix]
    | succ r ih =>
      rw [normFiberPrefix_succ, Units.val_mul, map_mul, hc, mul_one]
      change constant k (truncFiberFrob F E k _) = 1
      rw [truncFiberFrob_constant, ih, map_one]
  have hi : truncFiberIncl F E k (wildUnitNormBase F E k x.val).val =
      (normFiberPrefix (truncFiberFrob F E k) x.val (Module.finrank F E)).val :=
    congrArg Units.val (wildUnitNormBase_spec F x.val)
  change Units.map (constant k).toMonoidHom (wildUnitNormBase F E k x.val) = 1
  apply Units.ext
  change constant k (wildUnitNormBase F E k x.val).val = 1
  apply (algebraMap F E).injective
  rw [map_one, ← truncFiberIncl_constant, hi, h]

set_option maxHeartbeats 4000000 in
def wildTopNormBase (E : Type*) [Field E] [Finite E] [Algebra F E] (k : ℕ) :
    oneUnits (K := E) k →* oneUnits (K := F) k where
  toFun x := ⟨_, wildUnitNormBase_top F x⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

set_option maxHeartbeats 4000000 in
theorem wildTopNormBase_linear (k : ℕ) (x : E) {P : F[X]} (hp : P.Monic)
    (he : P.map (algebraMap F E) =
      ∏ i ∈ range (Module.finrank F E), (X - C
        ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i) x))) :
    wildTopNormBase F E k (reverseUnit k (monic_X_sub_C x)) = reverseUnit k hp := by
  apply Subtype.ext
  apply Units.map_injective (f := (truncFiberIncl F E k).toMonoidHom)
    (truncFiberIncl_injective F k)
  exact (wildUnitNormBase_spec F _).trans (wild_norm_linear_descent F k x hp he)

variable {ι : Type*} {m : ι → ℕ}

set_option maxHeartbeats 4000000 in
def splitBoxNormBase (E : Type*) [Field E] [Finite E] [Algebra F E] (m : ι → ℕ) (k : ℕ) :
    SplitFiberBox E m k →* SplitFiberBox F m k where
  toFun x := (fun i => wildUnitNormBase F E (m i) (x.1 i), wildTopNormBase F E k x.2)
  map_one' := Prod.ext (funext fun _ => map_one _) (map_one _)
  map_mul' _ _ := Prod.ext (funext fun _ => map_mul _ _ _) (map_mul _ _ _)

set_option maxHeartbeats 4000000 in
theorem splitBoxNormBase_spec (x : SplitFiberBox E m k) :
    let y := splitBoxIncl F E m k (splitBoxNormBase F E m k x)
    (y.1, y.2.val) = splitFiberNorm F x :=
  Prod.ext (funext fun i => wildUnitNormBase_spec F (x.1 i)) (wildUnitNormBase_spec F x.2.val)

set_option maxHeartbeats 4000000 in
theorem splitBoxNormBase_eq_iff (x y : SplitFiberBox E m k) :
    splitBoxNormBase F E m k x = splitBoxNormBase F E m k y ↔
      splitFiberNorm F x = splitFiberNorm F y := by
  rw [← splitBoxNormBase_spec F x, ← splitBoxNormBase_spec F y]
  constructor
  · intro h
    rw [h]
  · intro h
    apply splitBoxIncl_injective F (E := E)
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (Subtype.ext h₂)

set_option maxHeartbeats 4000000 in
theorem splitBoxNormBase_count {A : Type*} [Fintype ι] [Fintype (SplitFiberBox E m k)]
    (U : Finset A) (f : A → SplitFiberBox E m k) (c : SplitFiberBox E m k) :
    ((Fintype.card F)^k * ∏ i, (Fintype.card F - 1) * (Fintype.card F)^(m i)) *
      (U.filter fun x => splitBoxNormBase F E m k (f x) = splitBoxNormBase F E m k c).card =
    ∑ x ∈ U, (univ.filter fun y => splitFiberSolution F (f x) c y).card := by
  rw [← splitFiberBox_card, mul_comm, ← smul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro x _
  simp only [splitBoxNormBase_eq_iff]
  rw [← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card (α := {y // splitFiberSolution F (f x) c y}),
    splitSolution_card]
  split_ifs <;> rfl

end RelativeNorm

end
end SuperPolyChar2.Part63

end Part63HayesWildDictionary

-- Adapted for this bundle from SuperPolyChar2.Part63HayesTopNormTower. See entry for licenses and changes.
section Part63HayesTopNormTower
namespace SuperPolyChar2.Part63

open Polynomial Finset Part53HayesUnits
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
private def towerUnitIncl (F E : Type*) [Field F] [Field E] [Algebra F E] (k : ℕ) :
    (Trunc F k)ˣ →* (Trunc E k)ˣ :=
  Units.map (truncFiberIncl F E k).toMonoidHom

set_option maxHeartbeats 4000000 in
private def towerUnitFrob (F E : Type*) [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] (k : ℕ) : (Trunc E k)ˣ →* (Trunc E k)ˣ :=
  Units.map (truncFiberFrob F E k).toMonoidHom

set_option maxHeartbeats 4000000 in
private theorem towerUnitFrob_iterate_val (F E : Type*) [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] (k i : ℕ) (x : (Trunc E k)ˣ) :
    ((towerUnitFrob F E k)^[i] x).val = (truncFiberFrob F E k)^[i] x.val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

set_option maxHeartbeats 4000000 in
private theorem towerFrob_iterate_digit (F E : Type*) [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] (k n : ℕ) (x : Trunc E k) (i : Fin (k+1)) :
    wildDigits ((truncFiberFrob F E k)^[n] x) i = (wildDigits x i) ^ Fintype.card F ^ n := by
  have h (s : ℕ) : wildDigits ((truncFiberFrob F E k)^[s] x) i =
      (FiniteField.frobeniusAlgEquivOfAlgebraic F E)^[s] (wildDigits x i) := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', wild_frob_digit, ih]
  rw [h, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

set_option maxHeartbeats 4000000 in
private theorem towerIterate_map_prod {G ι : Type*} [CommMonoid G] (f : G →* G)
    (n : ℕ) (s : Finset ι) (a : ι → G) :
    f^[n] (∏ i ∈ s, a i) = ∏ i ∈ s, f^[n] (a i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_prod]
    simp_rw [Function.iterate_succ_apply']

set_option maxHeartbeats 4000000 in
private theorem towerBlockProd {G : Type*} [CommMonoid G] (g : ℕ → G) (s r : ℕ) :
    (∏ j ∈ range r, ∏ i ∈ range s, g (i + s*j)) = ∏ i ∈ range (s*r), g i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prod_range_succ, ih, Nat.mul_succ, prod_range_add]
    exact congrArg (fun u => (∏ i ∈ range (s*r), g i) * u)
      (prod_congr rfl fun i _ => congrArg g (Nat.add_comm i (s*r)))

section Tower

variable (K F E : Type*) [Field K] [Field F] [Field E] [Fintype K] [Fintype F]
  [Finite E] [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]

omit [Fintype K] [Fintype F] [Finite E] in
set_option maxHeartbeats 4000000 in
theorem truncFiberIncl_tower (k : ℕ) :
    (truncFiberIncl F E k).comp (truncFiberIncl K F k) = truncFiberIncl K E k := by
  apply RingHom.ext
  intro x
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [RingHom.comp_apply, truncFiberIncl_mk, truncFiberIncl_mk, truncFiberIncl_mk,
    Polynomial.map_map, ← IsScalarTower.algebraMap_eq K F E]

omit [Fintype K] [Fintype F] [Finite E] in
set_option maxHeartbeats 4000000 in
private theorem towerUnitIncl_apply (k : ℕ) (x : (Trunc K k)ˣ) :
    towerUnitIncl F E k (towerUnitIncl K F k x) = towerUnitIncl K E k x := by
  apply Units.ext
  change truncFiberIncl F E k (truncFiberIncl K F k x.val) = truncFiberIncl K E k x.val
  exact DFunLike.congr_fun (truncFiberIncl_tower K F E k) x.val

omit [IsScalarTower K F E] in
set_option maxHeartbeats 4000000 in
private theorem towerFrob_incl_iterate (k n : ℕ) (x : (Trunc F k)ˣ) :
    towerUnitIncl F E k ((towerUnitFrob K F k)^[n] x) =
      (towerUnitFrob K E k)^[n] (towerUnitIncl F E k x) := by
  apply Units.ext
  change truncFiberIncl F E k ((towerUnitFrob K F k)^[n] x).val =
    ((towerUnitFrob K E k)^[n] (towerUnitIncl F E k x)).val
  rw [towerUnitFrob_iterate_val, towerUnitFrob_iterate_val]
  apply wildDigits_injective
  funext i
  change wildDigits (truncFiberIncl F E k ((truncFiberFrob K F k)^[n] x.val)) i =
    wildDigits ((truncFiberFrob K E k)^[n] (truncFiberIncl F E k x.val)) i
  rw [wild_incl_digit, towerFrob_iterate_digit, towerFrob_iterate_digit, wild_incl_digit,
    map_pow]

omit [IsScalarTower K F E] in
set_option maxHeartbeats 4000000 in
private theorem towerUnitFrob_step (k : ℕ) (x : (Trunc E k)ˣ) :
    (towerUnitFrob K E k)^[Module.finrank K F] x = towerUnitFrob F E k x := by
  apply Units.ext
  rw [towerUnitFrob_iterate_val]
  apply wildDigits_injective
  funext i
  change wildDigits ((truncFiberFrob K E k)^[Module.finrank K F] x.val) i =
    wildDigits (truncFiberFrob F E k x.val) i
  rw [towerFrob_iterate_digit, wild_frob_digit]
  change (wildDigits x.val i) ^ Fintype.card K ^ Module.finrank K F =
    (wildDigits x.val i) ^ Fintype.card F
  rw [← Module.card_eq_pow_finrank (K := K)]

omit [IsScalarTower K F E] in
set_option maxHeartbeats 4000000 in
private theorem towerUnitFrob_steps (k j : ℕ) (x : (Trunc E k)ˣ) :
    (towerUnitFrob F E k)^[j] x =
      (towerUnitFrob K E k)^[Module.finrank K F * j] x := by
  rw [Function.iterate_mul, funext (towerUnitFrob_step K F E k)]

set_option maxHeartbeats 4000000 in
theorem wildUnitNormBase_tower (k : ℕ) (x : (Trunc E k)ˣ) :
    wildUnitNormBase K F k (wildUnitNormBase F E k x) = wildUnitNormBase K E k x := by
  let s := Module.finrank K F
  let d := Module.finrank F E
  let y := wildUnitNormBase F E k x
  apply Units.map_injective (f := (truncFiberIncl K E k).toMonoidHom)
    (truncFiberIncl_injective K k)
  change towerUnitIncl K E k (wildUnitNormBase K F k y) =
    towerUnitIncl K E k (wildUnitNormBase K E k x)
  have h₁ : towerUnitIncl K F k (wildUnitNormBase K F k y) =
      normFiberPrefix (truncFiberFrob K F k) y s := wildUnitNormBase_spec K y
  have h₂ : towerUnitIncl F E k y = normFiberPrefix (truncFiberFrob F E k) x d :=
    wildUnitNormBase_spec F x
  have h₃ : towerUnitIncl K E k (wildUnitNormBase K E k x) =
      normFiberPrefix (truncFiberFrob K E k) x (s*d) := by
    rw [show s*d = Module.finrank K E from Module.finrank_mul_finrank K F E]
    exact wildUnitNormBase_spec K x
  rw [h₃, ← towerUnitIncl_apply K F E k, h₁, normFiberPrefix, map_prod]
  change (∏ i ∈ range s, towerUnitIncl F E k ((towerUnitFrob K F k)^[i] y)) =
    normFiberPrefix (truncFiberFrob K E k) x (s*d)
  simp_rw [towerFrob_incl_iterate K F E, h₂]
  change (∏ i ∈ range s, (towerUnitFrob K E k)^[i] (∏ j ∈ range d,
      (towerUnitFrob F E k)^[j] x)) = ∏ i ∈ range (s*d), (towerUnitFrob K E k)^[i] x
  simp_rw [towerIterate_map_prod, towerUnitFrob_steps K F E, ← Function.iterate_add_apply]
  rw [Finset.prod_comm]
  exact towerBlockProd (fun i => (towerUnitFrob K E k)^[i] x) s d

set_option maxHeartbeats 4000000 in
theorem wildTopNormBase_tower (k : ℕ) (x : oneUnits (K := E) k) :
    wildTopNormBase K F k (wildTopNormBase F E k x) = wildTopNormBase K E k x :=
  Subtype.ext (wildUnitNormBase_tower K F E k x.val)

set_option maxHeartbeats 4000000 in
theorem wildTopNormBase_comp (k : ℕ) :
    (wildTopNormBase K F k).comp (wildTopNormBase F E k) = wildTopNormBase K E k :=
  MonoidHom.ext (wildTopNormBase_tower K F E k)

end Tower

section Polynomial

variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E] [Algebra F E]

set_option maxHeartbeats 4000000 in
private theorem wildFrob_iterate_mk_top (k r : ℕ) (P : E[X]) :
    (truncFiberFrob F E k)^[r] (AdjoinRoot.mk (powerMod k) P) =
      AdjoinRoot.mk (powerMod k)
        (P.map ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ r).toRingEquiv.toRingHom)) := by
  induction r with
  | zero =>
    change _ = AdjoinRoot.mk (powerMod k) (P.map (RingHom.id E))
    rw [Polynomial.map_id]
    rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, wild_frob_mk, Polynomial.map_map, pow_succ']
    rfl

set_option maxHeartbeats 4000000 in
private theorem reverse_map_monic_top {A B : Type*} [Field A] [Field B] (f : A →+* B)
    {P : A[X]} (hp : P.Monic) : (P.map f).reverse = P.reverse.map f := by
  rw [reverse, hp.natDegree_map, reflect_map]
  rfl

set_option maxHeartbeats 4000000 in
private theorem wildFrob_reverse (k i : ℕ) {P : E[X]} (hp : P.Monic) :
    ((towerUnitFrob F E k)^[i] (reverseUnit k hp).val).val =
      AdjoinRoot.mk (powerMod k)
        (P.map ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i).toRingEquiv.toRingHom)).reverse := by
  rw [towerUnitFrob_iterate_val, reverseUnit_coe, wildFrob_iterate_mk_top,
    reverse_map_monic_top _ hp]

set_option maxHeartbeats 4000000 in
theorem wild_norm_reverse (k r : ℕ) {P : E[X]} (hp : P.Monic) :
    (normFiberPrefix (truncFiberFrob F E k) (reverseUnit k hp).val r).val =
      AdjoinRoot.mk (powerMod k)
        (∏ i ∈ range r,
          P.map ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i).toRingEquiv.toRingHom)).reverse := by
  unfold normFiberPrefix
  induction r with
  | zero =>
    rw [range_zero, prod_empty, prod_empty, reverse, natDegree_one, reflect_one,
      pow_zero, map_one]
    rfl
  | succ r ih =>
    rw [prod_range_succ, prod_range_succ, Units.val_mul, ih,
      show (((Units.map (truncFiberFrob F E k).toMonoidHom)^[r] (reverseUnit k hp).val)).val
          = _ from wildFrob_reverse F k r hp,
      reverse_mul_of_domain, map_mul]

set_option maxHeartbeats 4000000 in
theorem wildTopNormBase_reverse (k : ℕ) {P : E[X]} (hp : P.Monic)
    {B : F[X]} (hb : B.Monic)
    (he : B.map (algebraMap F E) = ∏ i ∈ range (Module.finrank F E),
      P.map ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i).toRingEquiv.toRingHom)) :
    wildTopNormBase F E k (reverseUnit k hp) = reverseUnit k hb := by
  apply Subtype.ext
  apply Units.map_injective (f := (truncFiberIncl F E k).toMonoidHom)
    (truncFiberIncl_injective F k)
  change Units.map (truncFiberIncl F E k).toMonoidHom
      (wildUnitNormBase F E k (reverseUnit k hp).val) =
    Units.map (truncFiberIncl F E k).toMonoidHom (reverseUnit k hb).val
  rw [wildUnitNormBase_spec]
  apply Units.ext
  rw [wild_norm_reverse F k _ hp, ← he]
  change _ = truncFiberIncl F E k (reverseUnit k hb).val.val
  rw [reverseUnit_coe, truncFiberIncl_mk, reverse_map_monic_top _ hb]

end Polynomial

end
end SuperPolyChar2.Part63

end Part63HayesTopNormTower

-- Adapted for this bundle from SuperPolyChar2.Part46eSquareDivisorTail. See entry for licenses and changes.
section Part46eSquareDivisorTail
namespace SuperPolyChar2.Part46e

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 SuperPolyChar2.Part33a
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
theorem square_incidence_exact (h : K[X]) {n j : ℕ} (hj : 2*j ≤ n) :
    (∑ d : MonicDegK K j, ((univ : Finset (MonicDegK K n)).filter
      (fun F => d.val ^ 2 ∣ F.val + h)).card) = qK K ^ (n-j) := by
  classical
  have hd (d : MonicDegK K j) : ((univ : Finset (MonicDegK K n)).filter
      (fun F => d.val ^ 2 ∣ F.val+h)).card = qK K ^ (n-2*j) := by
    have deg : (d.val ^ 2).natDegree = 2*j := by rw [d.2.1.natDegree_pow, d.2.2]
    simpa [deg] using (card_monicDegK_ap_dvd (N := n) (Q := 1) (C := h)
      (d.2.1.pow 2) isCoprime_one_left (deg ▸ hj))
  simp only [hd, sum_const, card_univ, card_monicDegK, nsmul_eq_mul, Nat.cast_id, ← pow_add]
  congr 1
  omega

set_option maxHeartbeats 4000000 in
theorem square_incidence_tail (h : K[X]) (n k : ℕ) (S : Finset (MonicDegK K n)) :
    (∑ j ∈ Icc k (n/2), ∑ d : MonicDegK K j,
      ((S.filter (fun F => d.val ^ 2 ∣ F.val+h)).card : ℝ)) / (qK K : ℝ)^n ≤
        ((qK K : ℝ)⁻¹)^k / (1-(qK K : ℝ)⁻¹) := by
  classical
  let q : ℝ := qK K
  have hq : 1 < q := by
    have hc := Fintype.one_lt_card (α := K)
    change (1 : ℝ) < (Fintype.card K : ℝ)
    exact_mod_cast hc
  have hpos : 0 < q := by linarith
  have hi : q⁻¹ < 1 := (inv_lt_one₀ hpos).mpr hq
  change _ / q^n ≤ q⁻¹^k / (1-q⁻¹)
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ j ∈ Icc k (n/2), q⁻¹^j := by
      apply sum_le_sum
      intro j hj
      have hdeg : 2*j ≤ n := by have := (mem_Icc.mp hj).2; omega
      have h₁ : (∑ d : MonicDegK K j, (S.filter (fun F => d.val^2 ∣ F.val+h)).card)
          ≤ qK K ^ (n-j) := by
        rw [← square_incidence_exact h hdeg]
        exact sum_le_sum fun d _ => card_le_card
          (filter_subset_filter _ (subset_univ S))
      apply (div_le_iff₀ (pow_pos hpos n)).mpr
      calc _ ≤ q ^ (n-j) := by dsimp [q]; exact_mod_cast h₁
           _ = q⁻¹ ^ j * q^n := by
             rw [inv_pow, inv_mul_eq_div, eq_div_iff (pow_ne_zero _ hpos.ne'), ← pow_add]
             congr 1; omega
    _ ≤ q⁻¹^k / (1-q⁻¹) := by
      by_cases hk : k ≤ n/2
      · rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
        simp only [pow_add, ← mul_sum]
        rw [geom_sum_eq hi.ne]
        have hs : ((q⁻¹)^(n/2+1-k)-1)/(q⁻¹-1) ≤ 1/(1-q⁻¹) := by
          rw [← neg_div_neg_eq, neg_sub, neg_sub]
          apply div_le_div_of_nonneg_right _ (by linarith)
          linarith [pow_nonneg (inv_nonneg.mpr hpos.le) (n/2+1-k)]
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hs (pow_nonneg (inv_nonneg.mpr hpos.le) k)
      · rw [Icc_eq_empty_of_lt (by omega), sum_empty]
        exact div_nonneg (pow_nonneg (inv_nonneg.mpr hpos.le) k) (by linarith)

end SuperPolyChar2.Part46e

end Part46eSquareDivisorTail

-- Adapted for this bundle from SuperPolyChar2.Part52JointIncidence. See entry for licenses and changes.
section Part52JointIncidence
namespace SuperPolyChar2.Part52JointIncidence

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part33a Part52SieveDivision
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


omit [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem incompatible {p d c U h F : K[X]}
    (pd : p∣d) (pc : p∣c) (hh : ¬ p∣h) :
    ¬ (d∣F ∧ c∣U*F+h) := by
  rintro ⟨x,y⟩
  apply hh
  have H := dvd_sub (pc.trans y) (dvd_mul_of_dvd_right (pd.trans x) U)
  rwa [add_sub_cancel_left] at H

set_option maxHeartbeats 4000000 in
theorem compatible_count {d c U h : K[X]} {n : ℕ}
    (dm : d.Monic) (cm : c.Monic) (dc : IsCoprime d c) (uc : IsCoprime U c)
    (deg : d.natDegree+c.natDegree≤ n) :
    ((univ : Finset (MonicDegK K n)).filter (fun F =>
      d∣F.val ∧ c∣U*F.val+h)).card = qK K^(n-(d.natDegree+c.natDegree)) := by
  obtain ⟨a,_,_,ha⟩ := inverse_residue (h := -h) uc
  obtain ⟨b,hb,_,_⟩ := inverse_residue (h := a) dc
  have cnd (F : MonicDegK K n) : (d∣F.val ∧ c∣U*F.val+h) ↔ d*c∣F.val-d*b := by
    rw [show (c∣U*F.val+h) ↔ c∣F.val-a by simpa only [sub_neg_eq_add] using ha F.val]
    exact (and_comm.trans (crt_class dc hb))
  have eq : ((univ : Finset (MonicDegK K n)).filter
      (fun F => d∣F.val ∧ c∣U*F.val+h)) =
      (univ.filter (fun F : MonicDegK K n => d*c∣F.val-d*b)) := by
    ext F
    simp only [mem_filter,mem_univ,true_and]
    exact cnd F
  rw [eq]
  have de : (d*c).natDegree=d.natDegree+c.natDegree :=
    natDegree_mul dm.ne_zero cm.ne_zero
  have H := card_monicDegK_ap_dvd (N:=n) (Q:=1) (C:=-(d*b)) (dm.mul cm)
    isCoprime_one_left (de ▸ deg)
  simpa only [one_mul,←sub_eq_add_neg,de] using H

end SuperPolyChar2.Part52JointIncidence

end Part52JointIncidence

-- Adapted for this bundle from SuperPolyChar2.Part52ActualJointModel. See entry for licenses and changes.
section Part52ActualJointModel
namespace SuperPolyChar2.Part52ActualJointModel
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS
open Part52JointIncidence Part52JointEventPolynomial
open Part52BinMoments Part52JointBernoulliMoments
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
noncomputable abbrev polyDecEq : DecidableEq K[X] := Classical.decEq _
noncomputable local instance (priority := 10000) : DecidableEq K[X] := polyDecEq

set_option maxHeartbeats 4000000 in
noncomputable def localProb (P : K[X]) : ℝ := ((qK K:ℝ)⁻¹)^P.natDegree

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem product_coprime {D C : Finset K[X]} (dc : Disjoint D C)
    (dp : ∀ i∈ D,i.Monic ∧ Irreducible i) (cp : ∀ i∈ C,i.Monic ∧ Irreducible i) :
    IsCoprime (∏ i∈ D,i) (∏ i∈ C,i) := by
  apply IsCoprime.prod_left
  intro i hi
  apply IsCoprime.prod_right
  intro j hj
  apply (dp i hi).2.coprime_iff_not_dvd.mpr
  intro ij
  have e := monic_prime_dvd_prime_eq (dp i hi).1 (cp j hj).1
    (dp i hi).2.prime (cp j hj).2.prime ij
  exact (disjoint_left.mp dc hi) (e ▸ hj)

set_option maxHeartbeats 4000000 in
private theorem product_probability (D : Finset K[X])
    (dm : ∀ i∈ D,i.Monic) :
    (∏ i∈ D,localProb i) = ((qK K:ℝ)⁻¹)^(∏ i∈ D,i).natDegree := by
  unfold localProb
  rw [prod_pow_eq_pow_sum,Polynomial.natDegree_prod]
  intro i hi
  exact (dm i hi).ne_zero

set_option maxHeartbeats 4000000 in
private theorem pair_event {U h : K[X]} {S T : Finset K[X]}
    (sp : ∀ i∈ S,i.Monic ∧ Irreducible i)
    (tp : ∀ i∈ T,i.Monic ∧ Irreducible i)
    (tc : ∀ i∈ T,IsCoprime U i ∧ IsCoprime i h)
    {D C : Finset K[X]} (ds : D⊆ S) (ct : C⊆ T)
    (n : ℕ) (degree : (∏ i∈ D,i).natDegree+(∏ i∈ C,i).natDegree≤ n) :
    (∑ F : MonicDegK K n,
      if D⊆ S.filter (·∣F.1) ∧ C⊆ T.filter (·∣U*F.1+h) then (1:ℝ) else 0) =
      if Disjoint D C then (qK K:ℝ)^n*((∏ i∈ D,localProb i)*(∏ i∈ C,localProb i)) else 0 := by
  have dp (i) (hi : i∈ D) := sp i (ds hi)
  have cp (i) (hi : i∈ C) := tp i (ct hi)
  let d := ∏ i∈ D,i
  let c := ∏ i∈ C,i
  have h1 (F : K[X]) : D⊆ S.filter (·∣F) ↔ d∣F := by
    unfold d
    rw [prod_monic_primes_dvd_iff_K (fun i hi => (dp i hi).1)
      (fun i hi => (dp i hi).2.prime) F]
    exact ⟨fun H i hi => (mem_filter.mp (H hi)).2,
      fun H i hi => mem_filter.mpr ⟨ds hi,H i hi⟩⟩
  have h2 (F : K[X]) : C⊆ T.filter (·∣F) ↔ c∣F := by
    unfold c
    rw [prod_monic_primes_dvd_iff_K (fun i hi => (cp i hi).1)
      (fun i hi => (cp i hi).2.prime) F]
    exact ⟨fun H i hi => (mem_filter.mp (H hi)).2,
      fun H i hi => mem_filter.mpr ⟨ct hi,H i hi⟩⟩
  simp_rw [h1,h2]
  by_cases dc : Disjoint D C
  · rw [ite_eq_left dc,sum_boole]
    have dm : d.Monic := monic_prod_of_monic _ _ (fun i hi => (dp i hi).1)
    have cm : c.Monic := monic_prod_of_monic _ _ (fun i hi => (cp i hi).1)
    have uc : IsCoprime U c := IsCoprime.prod_right (fun i hi => (tc i (ct hi)).1)
    rw [compatible_count dm cm (product_coprime dc dp cp) uc degree]
    rw [product_probability D (fun i hi => (dp i hi).1),
      product_probability C (fun i hi => (cp i hi).1),←pow_add,inv_pow]
    push_cast
    have qp : (qK K:ℝ)≠0 := by exact_mod_cast (Fintype.card_ne_zero (α:=K))
    set e := d.natDegree+c.natDegree
    change e≤ n at degree
    change (qK K:ℝ)^(n-e)=(qK K:ℝ)^n*((qK K:ℝ)^e)⁻¹
    rw [show (qK K:ℝ)^n=(qK K:ℝ)^(n-e)*(qK K:ℝ)^e by rw [←pow_add,Nat.sub_add_cancel degree]]
    rw [mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ qp),mul_one]
  · rw [ite_eq_right dc]
    obtain ⟨i,hi,hic⟩ := not_disjoint_iff.mp dc
    apply sum_eq_zero
    intro F _
    have no : ¬(d∣F.val ∧ c∣U*F.val+h) := by
      have pd : i∣d := dvd_prod_of_mem _ hi
      have pc : i∣c := dvd_prod_of_mem _ hic
      have hn : ¬i∣h := fun H => (cp i hic).2.not_isUnit
        ((isRelPrime_iff_isCoprime.mpr (tc i (ct hic)).2) dvd_rfl H)
      exact incompatible pd pc hn
    exact ite_eq_right no

set_option maxHeartbeats 4000000 in
theorem actual_model {S T : Finset K[X]} (ts : T⊆ S)
    (sp : ∀ i∈ S,i.Monic ∧ Irreducible i) (U h : K[X])
    (tc : ∀ i∈ T,IsCoprime U i ∧ IsCoprime i h)
    (n : ℕ) (u v : Finset K[X]→ℝ)
    (degree : ∀ D∈ S.powerset,∀ C∈ T.powerset,u D≠0 → v C≠0 →
      (∏ i∈ D,i).natDegree+(∏ i∈ C,i).natDegree≤ n) :
    (∑ F : MonicDegK K n,
      evalPoly S u (S.filter (·∣F.val))*evalPoly T v (T.filter (·∣U*F.val+h))) =
      (qK K:ℝ)^n*(∑ A∈ S.powerset,bernoulliMass S A localProb * evalPoly S u A *
        modelPoly T v (conditionalProb A localProb localProb)) := by
  have ne (i : K[X]) (hi : i∈ T) : localProb i≠1 := by
    have id := (sp i (ts hi)).2.natDegree_pos
    have Q1 : (1:ℝ)< qK K := by exact_mod_cast (Fintype.one_lt_card (α:=K))
    have Q0 : (0:ℝ)< qK K := by linarith
    exact (pow_lt_one₀ (by positivity) ((inv_lt_one₀ Q0).mpr Q1) id.ne').ne
  rw [joint_event_polynomial S T ts u v localProb localProb ne]
  have pp (F : MonicDegK K n) :
      evalPoly S u (S.filter (·∣F.val))*evalPoly T v (T.filter (·∣U*F.val+h)) =
      ∑ D∈ S.powerset,∑ C∈ T.powerset,
        (u D*v C)*(if D⊆ S.filter (·∣F.val) ∧ C⊆ T.filter (·∣U*F.val+h) then 1 else 0) := by
    unfold evalPoly
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro D _
    apply sum_congr rfl
    intro C _
    by_cases dd : D⊆ S.filter (·∣F.val) <;> by_cases cc : C⊆ T.filter (·∣U*F.val+h) <;> simp [dd,cc]
  simp_rw [pp]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro D hd
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro C hc
  rw [←mul_sum]
  by_cases uD : u D=0
  · simp [uD]
  by_cases vC : v C=0
  · simp [vC]
  rw [pair_event sp (fun i hi => sp i (ts hi)) tc (mem_powerset.mp hd) (mem_powerset.mp hc)
    n (degree D hd C hc uD vC)]
  split_ifs <;> ring

end SuperPolyChar2.Part52ActualJointModel

end Part52ActualJointModel

-- Adapted for this bundle from SuperPolyChar2.Part52InputBins. See entry for licenses and changes.
section Part52InputBins
namespace SuperPolyChar2.Part52InputBins
open Finset Polynomial GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part52LocalDensity Part52DyadicModel Part52ActualJointModel
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
noncomputable def inputBin (K : Type*) [Field K] [Fintype K] (z j : ℕ) : Finset K[X] :=
  primeBand K 1 z ∩ primeBand K (lo z j) (hi z j)

set_option maxHeartbeats 4000000 in
private theorem supported_meta {P : K[X]} {z : ℕ} (hp : P∈ primeBand K 1 z) :
    1≤ P.natDegree ∧ P.natDegree≤ z ∧ P∈ monicIrredFinsetK K P.natDegree := by
  obtain ⟨d,hd,hP⟩ := mem_biUnion.mp hp
  have dp := (mem_monicIrredFinsetK_iff.mp hP).2.2
  rw [dp]
  exact ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2,hP⟩

set_option maxHeartbeats 4000000 in
private theorem bin_iff {P : K[X]} {z j : ℕ} :
    P∈ inputBin K z j ↔ P∈ primeBand K 1 z ∧ lo z j≤ P.natDegree ∧ P.natDegree≤ hi z j := by
  constructor
  · intro hp
    obtain ⟨d,hd,hP⟩ := mem_biUnion.mp (mem_inter.mp hp).2
    have dp := (mem_monicIrredFinsetK_iff.mp hP).2.2
    rw [dp]
    exact ⟨(mem_inter.mp hp).1,(mem_Icc.mp hd).1,(mem_Icc.mp hd).2⟩
  · rintro ⟨hp,hl,hh⟩
    exact mem_inter.mpr ⟨hp,mem_biUnion.mpr ⟨P.natDegree,mem_Icc.mpr ⟨hl,hh⟩,
      (supported_meta hp).2.2⟩⟩

set_option maxHeartbeats 4000000 in
theorem bins_partition (K : Type*) [Field K] [Fintype K] (z : ℕ) :
    (range (z+1)).biUnion (inputBin K z) = primeBand K 1 z := by
  classical
  ext P
  constructor
  · intro hp
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
    exact (bin_iff.mp hj).1
  · intro hp
    obtain ⟨dp,dz,_⟩ := supported_meta hp
    have witness : z/2^(z+1)< P.natDegree := by
      rw [Nat.div_eq_of_lt (Nat.lt_two_pow_self.trans
        (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : z< z+1)))]
      omega
    let H : ∃ j : ℕ, z/2^(j+1)< P.natDegree := ⟨z,witness⟩
    let j := Nat.find H
    have jz : j≤ z := Nat.find_min' H witness
    have jl : lo z j≤ P.natDegree := Nat.find_spec H
    have ju : P.natDegree≤ hi z j := by
      cases ej : j with
      | zero => simp [hi,dz]
      | succ i =>
        have hne := Nat.find_min H (show i< j by omega)
        exact le_of_not_gt hne
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),bin_iff.mpr ⟨hp,jl,ju⟩⟩

set_option maxHeartbeats 4000000 in
theorem bins_disjoint (K : Type*) [Field K] [Fintype K] (z : ℕ) {i j : ℕ} (hne : i≠j) :
    Disjoint (inputBin K z i) (inputBin K z j) := by
  have H {u v : ℕ} (lt : u< v) : Disjoint (inputBin K z u) (inputBin K z v) := by
    apply disjoint_left.mpr
    intro P hp hq
    have low := (bin_iff.mp hp).2.1
    have up := (bin_iff.mp hq).2.2
    have bound : hi z v≤ z/2^(u+1) :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by positivity)
    dsimp [lo] at low
    omega
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact H hh
  · exact (H hh).symm

set_option maxHeartbeats 4000000 in
private theorem dyadic_sum (k r : ℕ) :
    (∑ j∈ range r, ((k+j+1:ℕ):ℝ)/(2:ℝ)^j)≤2*((k:ℝ)+2) := by
  induction r generalizing k with
  | zero => simp; positivity
  | succ r ih =>
    rw [sum_range_succ']
    have tail :
        (∑ j∈ range r, ((k+(j+1)+1:ℕ):ℝ)/(2:ℝ)^(j+1)) =
          (1/2:ℝ)*∑ j∈ range r, ((k+1+j+1:ℕ):ℝ)/(2:ℝ)^j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [pow_succ,show k+(j+1)+1=k+1+j+1 by omega]
      ring
    rw [tail]
    simp only [pow_zero,div_one,Nat.cast_add,Nat.cast_one] at ⊢
    have H := ih (k+1)
    push_cast at H
    linarith only [H]

set_option maxHeartbeats 4000000 in
theorem input_support_degree (z k : ℕ) (A : Finset K[X])
    (sub : A⊆ primeBand K 1 z)
    (cap : ∀ j∈ range (z+1), (A∩inputBin K z j).card≤2*(k+j)+2) :
    (∑ P∈ A,P.natDegree)≤4*(k+2)*z := by
  classical
  let J := range (z+1)
  let S (j : ℕ) := A∩inputBin K z j
  have part : J.biUnion S=A := by
    ext P
    constructor
    · intro hp
      obtain ⟨j,_,hh⟩ := mem_biUnion.mp hp
      exact (mem_inter.mp hh).1
    · intro hp
      have H : P∈ J.biUnion (inputBin K z) := by rw [show J.biUnion (inputBin K z)=_ from bins_partition K z]; exact sub hp
      obtain ⟨j,hj,hh⟩ := mem_biUnion.mp H
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hp,hh⟩⟩
  have split : (∑ P∈ A,P.natDegree) = ∑ j∈ J, ∑ P∈ S j,P.natDegree := by
    rw [←part,Finset.sum_biUnion]
    intro i _ j _ hne
    exact (bins_disjoint K z hne).mono inter_subset_right inter_subset_right
  have termBound (j) (hj : j∈ J) : (∑ P∈ S j,P.natDegree)≤(2*(k+j)+2)*hi z j := by
    calc
      _ ≤ ∑ _P∈ S j,hi z j := sum_le_sum (fun P hP =>
        (bin_iff.mp (mem_inter.mp hP).2).2.2)
      _ = (S j).card*hi z j := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (cap j hj)
  have castHi (j) : (hi z j:ℝ)≤(z:ℝ)/(2:ℝ)^j := by
    apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^j)).mpr
    exact_mod_cast Nat.div_mul_le_self z (2^j)
  rw [split]
  apply (sum_le_sum termBound).trans
  have r : ((∑ j∈ J,(2*(k+j)+2)*hi z j : ℕ):ℝ) ≤ (4:ℝ)*((k:ℝ)+2)*(z:ℝ) := by
    push_cast
    calc
      _ ≤ ∑ j∈ J, (2*(k+j)+2:ℝ)*((z:ℝ)/(2:ℝ)^j) :=
        sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (castHi j) (by positivity))
      _ = (2*(z:ℝ))*∑ j∈ J, ((k+j+1:ℕ):ℝ)/(2:ℝ)^j := by
        rw [mul_sum]; apply sum_congr rfl; intro j _; push_cast; ring
      _ ≤ (2*(z:ℝ))*(2*((k:ℝ)+2)) :=
        mul_le_mul_of_nonneg_left (dyadic_sum k (z+1)) (by positivity)
      _ = _ := by ring
  exact_mod_cast r

set_option maxHeartbeats 4000000 in
private theorem band_sum (a z : ℕ) (f : ℕ→ℝ) :
    ∑ P ∈ primeBand K a z, f P.natDegree =
      ∑ j ∈ Icc a z, (Iq K j:ℝ)*f j := by
  classical
  unfold primeBand
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro j _
    rw [sum_congr rfl (fun P hP => congrArg f (mem_monicIrredFinsetK_iff.mp hP).2.2)]
    simp [Iq,nsmul_eq_mul]
  · intro i _ j _ hne
    apply disjoint_left.mpr
    intro P hi hj
    exact hne ((mem_monicIrredFinsetK_iff.mp hi).2.2.symm.trans
      (mem_monicIrredFinsetK_iff.mp hj).2.2)

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem input_mass (z j : ℕ) :
    (∑ P∈ inputBin K z j,localProb P)≤2 := by
  let a := lo z j
  let b := hi z j
  have ap : 1≤ a := by unfold a lo; exact Nat.succ_le_succ (Nat.zero_le _)
  by_cases h : a≤ b
  · have ratio : b≤2*a := by
      unfold b a hi lo
      rw [pow_succ,←Nat.div_div_eq_div_mul]
      omega
    let q : ℝ := qK K
    have qp : 0< q := qK_cast_pos
    have harmon : (∑ d∈ Icc a b,(1:ℝ)/(d:ℝ))≤2 := by
      have H := Part32c.sum_inv_Icc_le_log ap h
      have a' : (0:ℝ)< a := by exact_mod_cast (show 0< a by omega)
      have b' : (0:ℝ)< b := by exact_mod_cast (show 0< b by omega)
      have r : (b:ℝ)/(a:ℝ)≤2 := (div_le_iff₀ a').mpr (by exact_mod_cast ratio)
      have l := Real.log_le_log (div_pos b' a') r
      have lg := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      have ai : (1:ℝ)/(a:ℝ)≤1 := (div_le_one a').mpr (by exact_mod_cast ap)
      linarith only [H,l,lg,ai]
    apply (sum_le_sum_of_subset_of_nonneg
      (show inputBin K z j⊆ primeBand K a b from inter_subset_right)
      (fun _ _ _ => by unfold localProb; positivity)).trans
    unfold localProb
    rw [band_sum]
    apply le_trans _ harmon
    apply sum_le_sum
    intro d hd
    have dp := (mem_Icc.mp hd).1
    have dpos : (0:ℝ)< d := by exact_mod_cast (show 0< d by omega)
    rw [inv_pow,←div_eq_mul_inv]
    apply (div_le_div_iff₀ (pow_pos qp _) dpos).mpr
    rw [one_mul,mul_comm]
    dsimp [q]
    exact_mod_cast Iq_upper_bound (K:=K) (by omega : 0< d)
  · have e : inputBin K z j=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro P hp
      have H := bin_iff.mp hp
      exact h (H.2.1.trans H.2.2)
    rw [e,sum_empty]
    norm_num

set_option maxHeartbeats 4000000 in
theorem survival_upper (z : ℕ) (hz : 1≤ z) :
    (∏ P∈ primeBand K 1 z,(1-localProb P))≤ Real.exp 4/(z:ℝ) := by
  let S := primeBand K 1 z
  let q : ℝ := qK K
  have zp : 0<(z:ℝ) := by exact_mod_cast hz
  have q1 : 1≤ q := by dsimp [q]; exact_mod_cast (Fintype.card_pos (α:=K))
  have lower : Real.log (z:ℝ)-4≤∑ P∈ S,localProb P := by
    unfold S localProb
    simp only [inv_pow]
    rw [band_sum 1 z (fun d => ((qK K:ℝ)^d)⁻¹)]
    have H := Part32c.sum_Iq_div_qpow_ge (K:=K) (show 1≤(1:ℕ) by decide) hz
    simp only [Nat.cast_one,div_eq_mul_inv,inv_one,mul_one] at H
    have L := Real.log_le_log zp (show (z:ℝ)≤((z+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ z)
    linarith only [H,L]
  have p1 (P : K[X]) : localProb P≤1 := by
    unfold localProb
    apply pow_le_one₀ (by positivity)
    exact (inv_le_one₀ (by linarith : 0< q)).mpr q1
  calc
    _ ≤ ∏ P∈ S,Real.exp (-localProb P) := prod_le_prod₀
      (fun P _ => sub_nonneg.mpr (p1 P))
      (fun P _ => by simpa only [sub_eq_add_neg,add_comm (1:ℝ)] using Real.add_one_le_exp (-localProb P))
    _ = Real.exp (-(∑ P∈ S,localProb P)) := by rw [←Real.exp_sum,sum_neg_distrib]
    _ ≤ Real.exp (4-Real.log (z:ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_sub,Real.exp_log zp]

end SuperPolyChar2.Part52InputBins

end Part52InputBins

