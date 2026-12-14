import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part007
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part009
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part010
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part011
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part012
import Mathlib

/- SieveCoefficientTail.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.Wheel.Rough

private theorem mu_product (T : Finset ℕ) (hT : ∀ p ∈ T,p.Prime) :
    ArithmeticFunction.moebius (∏ p ∈ T,p) = (-1 : ℤ)^T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    have hprime := hT p (mem_insert_self ..)
    have hs (s : ℕ) (h : s ∈ T) := hT s (mem_insert_of_mem h)
    have hc : p.Coprime (∏ s ∈ T, s) := Nat.coprime_prod_right_iff.mpr fun s h =>
      (Nat.coprime_primes hprime (hs s h)).mpr (fun e => hp (e ▸ h))
    rw [prod_insert hp,card_insert_of_notMem hp,ArithmeticFunction.isMultiplicative_moebius.2 hc,
      ArithmeticFunction.moebius_apply_prime hprime, ih hs, pow_succ, mul_comm]

theorem sum_prime_subsets {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (q : ℕ) :
    (∑ T ∈ P.powerset, (if q ∣ ∏ p ∈ T,p then (-1:ℝ)^T.card/((∏ p ∈ T,p:ℕ):ℝ) else 0)) =
      ∑ s ∈ (∏ p ∈ P,p).divisors.filter (fun s => q ∣ s), (ArithmeticFunction.moebius s:ℝ)/s := by
  classical
  let N := ∏ p ∈ P,p
  have hN : 0 < N := prod_pos fun p hp => (hP p hp).pos
  have hpf : N.primeFactors=P := Nat.primeFactors_prod hP
  have hsf : Squarefree N := by
    have h := Nat.squarefree_prod_primeFactors N
    rwa [hpf] at h
  rw [sum_filter]
  apply sum_nbij' (fun T : Finset ℕ => ∏ p ∈ T,p) Nat.primeFactors
  · intro T hT
    exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hT),hN.ne'⟩
  · intro s hs
    exact mem_powerset.mpr (hpf ▸ Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hs) hN.ne')
  · intro T hT
    exact Nat.primeFactors_prod (fun p hp => hP p (mem_powerset.mp hT hp))
  · intro s hs
    exact Nat.prod_primeFactors_of_squarefree (hsf.squarefree_of_dvd (Nat.dvd_of_mem_divisors hs))
  · intro T hT
    rw [mu_product T (fun p hp => hP p (mem_powerset.mp hT hp))]
    push_cast
    rfl

theorem resonance_tail {P : Finset ℕ} (z k q : ℕ) (hP : P ⊆ Icc 1 z) :
    let f := fun T : Finset ℕ => if q ∣ ∏ p ∈ T,p then (-1:ℝ)^T.card/((∏ p ∈ T,p:ℕ):ℝ) else 0
    |(∑ T ∈ P.powerset,f T) - ∑ T ∈ P.powerset.filter (fun T => T.card < k), f T| ≤
      ((z:ℝ)+1)^6/(2:ℝ)^k := by
  classical
  intro f
  have h := Finset.sum_filter_add_sum_filter_not P.powerset (fun T : Finset ℕ => T.card < k) f
  simp only [not_lt] at h
  rw [← h, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (Sieve.tail_layers z k P
    (fun p => 1/(p:ℝ)) hP (fun p hp => ⟨by positivity, div_le_div_of_nonneg_right (by norm_num) (by positivity)⟩)))
  intro T _
  by_cases hd : q ∣ ∏ p ∈ T,p
  · simp only [f,ite_eq_left hd,abs_div,abs_pow,abs_neg,abs_one,one_pow]
    rw [prod_div_distrib,prod_const_one,Nat.cast_prod,abs_of_nonneg (prod_nonneg (fun p (_ : p ∈ T) => (Nat.cast_nonneg p : (0:ℝ) ≤ p)))]
  · simp only [f,ite_eq_right hd,abs_zero]
    exact prod_nonneg fun _ _ => by positivity

theorem complex_resonance_tail {q : ℕ} [NeZero q] (z t k a r : ℕ) (ht : 0 < t) :
    let P := activePrimes z t
    ‖(t:ℂ)*sieveFiberCoefficient z q a r t -
      (normalizer z:ℂ)*∑ T ∈ P.powerset.filter (fun T => T.card < k), (-1:ℂ)^T.card *
        (if q ∣ ∏ p ∈ T,p then rootPhase q a r t/((∏ p ∈ T,p : ℕ):ℂ) else 0)‖ ≤
      normalizer z * (((z:ℝ)+1)^6/(2:ℝ)^k) := by
  classical
  intro P
  let f := fun T : Finset ℕ => if q ∣ ∏ p ∈ T,p then (-1:ℝ)^T.card/((∏ p ∈ T,p:ℕ):ℝ) else 0
  let C := (normalizer z:ℂ)*rootPhase q a r t
  have hP (p : ℕ) (hp : p ∈ P) := (mem_filter.mp (mem_filter.mp hp).1).2
  have hsub : P ⊆ Icc 1 z := fun p hp => mem_Icc.mpr
    ⟨(hP p hp).one_le, (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2⟩
  have heq (T : Finset ℕ) : (-1:ℂ)^T.card *
      (if q ∣ ∏ p ∈ T,p then rootPhase q a r t/((∏ p ∈ T,p:ℕ):ℂ) else 0) =
      rootPhase q a r t * (f T : ℂ) := by
    by_cases hd : q ∣ ∏ p ∈ T,p
    · simp only [f,ite_eq_left hd,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_neg,
        Complex.ofReal_one,Complex.ofReal_natCast]; ring
    · simp [f,hd]
  have hfull : (t:ℂ)*sieveFiberCoefficient z q a r t = C*((∑ T ∈ P.powerset, f T : ℝ):ℂ) := by
    unfold sieveFiberCoefficient
    rw [show (∑ T ∈ P.powerset, f T) = _ from sum_prime_subsets hP q]
    dsimp only [C,activeProduct,P]
    push_cast
    field_simp [show (t:ℂ) ≠ 0 by exact_mod_cast ht.ne']
  rw [hfull]
  simp_rw [heq]
  rw [← mul_sum, ← Complex.ofReal_sum, ← mul_assoc, ← show C=(normalizer z:ℂ)*rootPhase q a r t from rfl,
    ← mul_sub, ← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hC : ‖C‖ = normalizer z := by
    simp only [C,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (normalizer_nonneg z),
      rootPhase,AddChar.norm_apply,mul_one]
  rw [hC]
  exact mul_le_mul_of_nonneg_left (resonance_tail z k q hsub) (normalizer_nonneg z)

end PrimeHalfGap.Wheel.Rough
end

/- RoughPrimeMain.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.Wheel.Rough
open PhaseTransfer

theorem rough_prime_main {z t q : ℕ} [NeZero q] (hz : 0 < z) (ht : 0 < t)
    (hcover : t.primeFactors ⊆ primes z) (a r l h k : ℕ)
    (ha : a.Coprime q) (hr : r.Coprime t) (β : ℝ) :
    ‖(∑ n ∈ Ioc l (l+h), cis (β*n)*ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q))*(weight z (r+t*n):ℂ)) -
      ((t:ℂ)*primeFiberCoefficient q a r t)*∑ n ∈ Ioc l (l+h), cis (β*n)‖ ≤
      normalizer z * (2*(h:ℝ)*(((z:ℝ)+1)^6/(2:ℝ)^k) +
        (z:ℝ)^k*Real.exp 3*(1+q*(1+|β| *h))) + (h:ℝ)*((t:ℝ)/((t.totient:ℝ)*z)) := by
  classical
  let A := ∑ n ∈ Ioc l (l+h), cis (β*n)*ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q))*(weight z (r+t*n):ℂ)
  let L := ∑ n ∈ Ioc l (l+h), cis (β*n)
  let P := (t:ℂ)*primeFiberCoefficient q a r t
  let W := (t:ℂ)*sieveFiberCoefficient z q a r t
  let T := truncatedResonance z t k q a r
  have hL : ‖L‖ ≤ h := (norm_sum_le _ _).trans_eq (by simp [norm_cis])
  have hP : ‖P-W‖ ≤ (t:ℝ)/((t.totient:ℝ)*z) := compressed_prime_sieve_coefficient_gap z a r t hz ht hcover ha hr
  have hT : ‖W-T‖ ≤ normalizer z * (((z:ℝ)+1)^6/(2:ℝ)^k) := complex_resonance_tail z t k a r ht
  have hA := rough_all_frequencies hz ht a r l h k ha hr β
  have e : ‖T-P‖ ≤ normalizer z * (((z:ℝ)+1)^6/(2:ℝ)^k) + (t:ℝ)/((t.totient:ℝ)*z) := by
    rw [norm_sub_rev]
    exact (norm_sub_le_norm_sub_add_norm_sub P W T).trans ((add_le_add hP hT).trans_eq (add_comm _ _))
  change ‖A - P*L‖ ≤ _
  calc
    _ ≤ ‖A-T*L‖ + ‖T*L-P*L‖ := norm_sub_le_norm_sub_add_norm_sub A (T*L) (P*L)
    _ = ‖A-T*L‖ + ‖T-P‖*‖L‖ := by rw [← sub_mul,norm_mul]
    _ ≤ _ := (add_le_add hA (mul_le_mul e hL (norm_nonneg _) ((norm_nonneg _).trans e))).trans_eq (by ring)

end PrimeHalfGap.Wheel.Rough
end

/- RealFrequencyBound.  -/
section
open Finset
open PrimeHalfGap.PhaseTransfer PrimeHalfGap.Wheel.Rough
namespace PrimeHalfGap.TruePrimeWindow

noncomputable def comparisonError (C γ : ℝ) (X z k t h : ℕ) : ℝ :=
  ((C+4*γ)*(1+2*γ)+2*γ)*(X:ℝ)^(8/15:ℝ)*(1+Real.log (2*(X:ℝ)))^2 +
  (Wheel.normalizer z*(2*(h:ℝ)*(((z:ℝ)+1)^6/(2:ℝ)^k) +
    (z:ℝ)^k*Real.exp 3*(1+dirichletDenominator X+γ*h/dirichletDenominator X)) +
    (h:ℝ)*((t:ℝ)/((t.totient:ℝ)*z)))

theorem reduced_frequency_bound : ∃ C : ℝ, 0 < C ∧ ∀ (X z k r t q a l h : ℕ)
    [NeZero t] [NeZero q] [NeZero (t*q)] (γ η : ℝ), 2 ≤ X → X ≤ r+t*l →
    r+t*(l+h) ≤ 4*X → t*q ≤ X → (t*h:ℕ) ≤ (X:ℝ)^(11/20:ℝ) →
    q ≤ dirichletDenominator X → 0 ≤ γ → |η| ≤ γ/((q:ℝ)*dirichletDenominator X) →
    r<t → r.Coprime t → a.Coprime q → 0 < z → t.primeFactors ⊆ Wheel.primes z →
    ‖∑ n ∈ Ioc l (l+h), cis ((2*Real.pi*a/q+η)*n)*
      ((PrimeHalfGap.weight (r+t*n) - Wheel.weight z (r+t*n):ℝ):ℂ)‖ ≤
      comparisonError C γ X z k t h := by
  obtain ⟨C,hC,prime⟩ := compressed_prime_power_saving
  refine ⟨C,hC,?_⟩
  intro X z k r t q a l h _ _ _ γ η hX hl hu htq hh hq hγ hη hr hrt ha hz hcover
  have hp := prime X r t q a l h γ η hX hl hu htq hh hq hγ hη hr hrt
  have hw := rough_prime_main hz (NeZero.pos t) hcover a r l h k ha hrt η
  let P := ∑ n ∈ Ioc l (l+h), (PrimeHalfGap.weight (r+t*n):ℂ) *cis ((2*Real.pi*a/q+η)*n)
  let W := ∑ n ∈ Ioc l (l+h), cis (η*n)*ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q))*(Wheel.weight z (r+t*n):ℂ)
  let V := (t:ℂ)*primeFiberCoefficient q a r t * ∑ n ∈ Ioc l (l+h), cis (η*n)
  have he : (∑ n ∈ Ioc l (l+h), cis ((2*Real.pi*a/q+η)*n)*
      ((PrimeHalfGap.weight (r+t*n) - Wheel.weight z (r+t*n):ℝ):ℂ)) = P-W := by
    unfold P W
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro n _
    rw [← harmonic_mul_cis q a n η,Complex.ofReal_sub]; ring
  rw [he]
  refine (norm_sub_le_norm_sub_add_norm_sub P V W).trans ((add_le_add hp ((norm_sub_rev V W).le.trans hw)).trans ?_)
  have hn := normalizer_nonneg z
  have hqpos : (0:ℝ) < q := by exact_mod_cast (NeZero.pos q)
  have hQpos : (0:ℝ) < dirichletDenominator X := by exact_mod_cast ((NeZero.pos q).trans_le hq)
  have hb : (q:ℝ)*(1+|η| * h) ≤ (dirichletDenominator X:ℝ) + γ*h/dirichletDenominator X := by
    calc
      _ ≤ (q:ℝ)*(1+γ/((q:ℝ)*dirichletDenominator X)*h) := by gcongr
      _ = (q:ℝ)+γ*h/dirichletDenominator X := by field_simp
      _ ≤ _ := by gcongr
  unfold comparisonError
  have hhbr : 1+(q:ℝ)*(1+|η| *h) ≤ 1+dirichletDenominator X+γ*h/dirichletDenominator X := by linarith
  gcongr

end PrimeHalfGap.TruePrimeWindow
end

/- DirichletRealPhase.  -/
section
namespace PrimeHalfGap.PhaseTransfer

theorem dirichlet_natural_radians (α : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ q a : ℕ, ∃ η : ℝ, 0 < q ∧ q ≤ Q ∧ a < q ∧ a.Coprime q ∧
      |η| ≤ (2*Real.pi)/((q:ℝ)*Q) ∧
      ∀ n : ℕ, cis (α*n) = cis ((2*Real.pi*a/q+η)*n) := by
  obtain ⟨j,q,hq,hq',hc,herr⟩ := dirichlet_radians α hQ
  let a := (j % (q:ℤ)).natAbs
  let k := j / (q:ℤ)
  let η := α - 2*Real.pi*(j:ℝ)/q
  have hqℤ : 0 < (q:ℤ) := by exact_mod_cast hq
  have hqℝ : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have ha : (a:ℤ) = j % (q:ℤ) := Int.natAbs_of_nonneg (Int.emod_nonneg _ hqℤ.ne')
  have halt : a < q := by
    exact_mod_cast (ha.trans_lt (Int.emod_lt_of_pos _ hqℤ))
  have hgcd := Int.gcd_emod j q
  have hcop : a.Coprime q := by
    change Int.gcd (j % (q:ℤ)) (q:ℤ) = 1
    rw [hgcd]
    exact hc
  have hsplit : (a:ℤ)+(q:ℤ)*k = j := by rw [ha]; exact Int.emod_add_mul_ediv j q
  have hsplit' : (a:ℝ)+(q:ℝ)*(k:ℝ) = j := by exact_mod_cast hsplit
  refine ⟨q,a,η,hq,hq',halt,hcop,herr,?_⟩
  intro n
  have hangle : α*n = (2*Real.pi*a/q+η)*n + 2*Real.pi*((k*(n:ℤ):ℤ):ℝ) := by
    dsimp only [η]
    rw [← hsplit']
    push_cast
    field_simp
    ring
  rw [hangle, cis_add]
  suffices cis (2*Real.pi*((k*(n:ℤ):ℤ):ℝ)) = 1 by rw [this,mul_one]
  let v : ℤ := k*(n:ℤ)
  change Complex.exp (Complex.I * (((2*Real.pi*(v:ℝ)):ℝ):ℂ)) = 1
  convert Complex.exp_int_mul_two_pi_mul_I v using 2
  push_cast
  ring

theorem dirichlet_all_real_phase {X : ℝ} (α : ℝ) (hX : 1 ≤ X) :
    ∃ q a : ℕ, ∃ η : ℝ, 0 < q ∧ q ≤ dirichletDenominator X ∧ a < q ∧ a.Coprime q ∧
      |η| ≤ (2*Real.pi)/((q:ℝ)*dirichletDenominator X) ∧
      ∀ n : ℕ, cis (α*n) = cis ((2*Real.pi*a/q+η)*n) :=
  dirichlet_natural_radians α (denominator_bounds hX).1

end PrimeHalfGap.PhaseTransfer
end

/- CenteredAllFrequencies.  -/
section
open Finset
open PrimeHalfGap.PhaseTransfer
namespace PrimeHalfGap.TruePrimeWindow

theorem all_real_centered_frequency_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (X z k r t l h : ℕ) [NeZero t] (α : ℝ),
    2 ≤ X → X ≤ r+t*l → r+t*(l+h) ≤ 4*X → t*dirichletDenominator X ≤ X →
    (t*h:ℕ) ≤ (X:ℝ)^(11/20:ℝ) → r<t → r.Coprime t →
    0 < z → t.primeFactors ⊆ Wheel.primes z →
    ‖∑ n ∈ Ioc l (l+h), cis (α*n) *
      ((PrimeHalfGap.weight (r+t*n) - Wheel.weight z (r+t*n):ℝ):ℂ)‖ ≤
      comparisonError C (2*Real.pi) X z k t h := by
  obtain ⟨C,hC,h⟩ := reduced_frequency_bound
  refine ⟨C,hC,?_⟩
  intro X z k r t l h₀ _ α hX hl hu hmod hlen hr hrt hz hcover
  have hX' : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  obtain ⟨q,a,η,hq,hqQ,_,hcop,hη,hphase⟩ := dirichlet_all_real_phase α hX'
  let : NeZero q := ⟨hq.ne'⟩
  let : NeZero (t*q) := ⟨Nat.mul_ne_zero (NeZero.ne t) hq.ne'⟩
  simp_rw [hphase]
  exact h X z k r t q a l h₀ (2*Real.pi) η hX hl hu
    ((Nat.mul_le_mul_left t hqQ).trans hmod) hlen hqQ (by positivity) hη hr hrt hcop hz hcover

end PrimeHalfGap.TruePrimeWindow
end

/- WideCenteredFrequency.  -/
section
open Finset
open PrimeHalfGap.PhaseTransfer PrimeHalfGap.Wheel.Rough
namespace PrimeHalfGap.TruePrimeWindow

theorem wide_reduced_frequency_bound : ∃ C : ℝ, 0 < C ∧ ∀ (X z k r t q a l h : ℕ)
    [NeZero t] [NeZero q] [NeZero (t*q)] (γ η : ℝ), 2 ≤ X → 1 ≤ r+t*l → X ≤ 2*(r+t*l) →
    r+t*(l+h) ≤ 4*X → t*q ≤ X → t*q ≤ r+t*l → (t*h:ℕ) ≤ 10*(X:ℝ)^(11/20:ℝ) →
    q ≤ dirichletDenominator X → 0 ≤ γ → |η| ≤ γ/((q:ℝ)*dirichletDenominator X) →
    r<t → r.Coprime t → a.Coprime q → 0 < z → t.primeFactors ⊆ Wheel.primes z →
    ‖∑ n ∈ Ioc l (l+h), cis ((2*Real.pi*a/q+η)*n)*
      ((PrimeHalfGap.weight (r+t*n) - Wheel.weight z (r+t*n):ℝ):ℂ)‖ ≤
      comparisonError (4000*((C+4*γ)*(1+2*γ))+20*γ) γ X z k t h := by
  obtain ⟨C,hC,prime⟩ := compressed_prime_wide_saving
  refine ⟨C,hC,?_⟩
  intro X z k r t q a l h _ _ _ γ η hX hl hxL hu htq htl hh hq hγ hη hr hrt ha hz hcover
  have hp := prime X r t q a l h γ η hX hl hxL hu htq htl hh hq hγ hη hr hrt
  have hw := rough_prime_main hz (NeZero.pos t) hcover a r l h k ha hrt η
  let P := ∑ n ∈ Ioc l (l+h), (PrimeHalfGap.weight (r+t*n):ℂ) *cis ((2*Real.pi*a/q+η)*n)
  let W := ∑ n ∈ Ioc l (l+h), cis (η*n)*ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q))*(Wheel.weight z (r+t*n):ℂ)
  let V := (t:ℂ)*primeFiberCoefficient q a r t * ∑ n ∈ Ioc l (l+h), cis (η*n)
  have he : (∑ n ∈ Ioc l (l+h), cis ((2*Real.pi*a/q+η)*n)*
      ((PrimeHalfGap.weight (r+t*n) - Wheel.weight z (r+t*n):ℝ):ℂ)) = P-W := by
    unfold P W
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro n _
    rw [← harmonic_mul_cis q a n η,Complex.ofReal_sub]; ring
  rw [he]
  refine (norm_sub_le_norm_sub_add_norm_sub P V W).trans ((add_le_add hp ((norm_sub_rev V W).le.trans hw)).trans ?_)
  have hn := normalizer_nonneg z
  have hqpos : (0:ℝ) < q := by exact_mod_cast (NeZero.pos q)
  have hQpos : (0:ℝ) < dirichletDenominator X := by exact_mod_cast ((NeZero.pos q).trans_le hq)
  have hb : (q:ℝ)*(1+|η| * h) ≤ (dirichletDenominator X:ℝ) + γ*h/dirichletDenominator X := by
    calc
      _ ≤ (q:ℝ)*(1+γ/((q:ℝ)*dirichletDenominator X)*h) := by gcongr
      _ = (q:ℝ)+γ*h/dirichletDenominator X := by field_simp
      _ ≤ _ := by gcongr
  unfold comparisonError
  have hhbr : 1+(q:ℝ)*(1+|η| *h) ≤ 1+dirichletDenominator X+γ*h/dirichletDenominator X := by linarith
  have hcoeff : 0 ≤ 4000*((C+4*γ)*(1+2*γ))+20*γ := by positivity
  have hrate : 4000*((C+4*γ)*(1+2*γ))+20*γ ≤
      ((4000*((C+4*γ)*(1+2*γ))+20*γ)+4*γ)*(1+2*γ)+2*γ := by
    nlinarith only [hcoeff,hγ,mul_nonneg hcoeff hγ,sq_nonneg γ]
  gcongr

theorem all_real_wide_centered_frequency :
    ∃ C : ℝ, 0<C ∧ ∀ (X z k r t l h : ℕ) [NeZero t] (α : ℝ),
      2 ≤ X → 1 ≤ r+t*l → X ≤ 2*(r+t*l) → r+t*(l+h) ≤ 4*X →
      2*(t*dirichletDenominator X) ≤ X → (t*h:ℕ) ≤ 10*(X:ℝ)^(11/20:ℝ) →
      r<t → r.Coprime t → 0<z → t.primeFactors ⊆ Wheel.primes z →
      ‖∑ n ∈ Ioc l (l+h), cis (α*n) *
        ((PrimeHalfGap.weight (r+t*n)-Wheel.weight z (r+t*n):ℝ):ℂ)‖ ≤
        comparisonError C (2*Real.pi) X z k t h := by
  obtain ⟨C,hC,h⟩ := wide_reduced_frequency_bound
  let γ := 2*Real.pi
  let C₁ := 4000*((C+4*γ)*(1+2*γ))+20*γ
  have hc₁ : 0 < C₁ := by dsimp [C₁,γ]; positivity
  refine ⟨C₁,hc₁,?_⟩
  intro X z k r t l h₀ _ α hX hl hxL hu hmod hlen hr hrt hz hcover
  have hX' : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  obtain ⟨q,a,η,hq,hqQ,_,hcop,hη,hphase⟩ := dirichlet_all_real_phase α hX'
  let : NeZero q := ⟨hq.ne'⟩
  let : NeZero (t*q) := ⟨Nat.mul_ne_zero (NeZero.ne t) hq.ne'⟩
  have hsmall := Nat.mul_le_mul_left t hqQ
  simp_rw [hphase]
  exact h X z k r t q a l h₀ (2*Real.pi) η hX hl hxL hu (by omega) (by omega)
    hlen hqQ (by positivity) hη hr hrt hcop hz hcover

end PrimeHalfGap.TruePrimeWindow
end

/- PairDFTGeometry.  -/
section
namespace PrimeHalfGap.PairProgressions

theorem padding_length_le {H t K : ℕ} (htH : t ≤ H) (hK : t*K ≤ 2*H) :
    t*(2*K+((2*H)/t-H/t)+1) ≤ 10*H := by
  have hdiv := Nat.mul_div_le (2*H) t
  have hmain : t*((2*H)/t-H/t) ≤ 2*H := (Nat.mul_le_mul_left t (Nat.sub_le ..)).trans (by
    simpa [Nat.mul_comm] using hdiv)
  have he : t*(2*K+((2*H)/t-H/t)+1) = 2*(t*K)+t*((2*H)/t-H/t)+t := by ring
  omega

theorem dft_interval_geometry {X M H t N r a b : ℕ}
    (_hH : 0<H) (ht : 0<t) (htH : t≤H) (hs : 32*H≤X) (hXM : X≤M)
    (hMX : M≤2*X) (hN : t*N≤10*H) (hr : r<t)
    (ha : M/t-(2*H)/t ≤ a)
    (hb : b ≤ M/t+2*((M+H)/t-M/t)+(2*H)/t+N+2)
    (hwidth : b-a ≤ N) (hab : a<b) :
    1≤a ∧ 1≤r+t*(a-1) ∧ X≤2*(r+t*(a-1)) ∧
      r+t*((a-1)+(b-a)) ≤ 3*X ∧ t*(b-a) ≤ 10*H := by
  let lo := M/t
  let B := (2*H)/t
  let J := (M+H)/t-M/t
  have h0 : t*lo ≤ M := by simpa [lo,Nat.mul_comm] using Nat.mul_div_le M t
  have h1 : M < t*lo+t := by
    have hmod := Nat.mod_add_div M t
    have hlt := Nat.mod_lt M ht
    dsimp [lo]; omega
  have hB : t*B ≤ 2*H := by simpa [B,Nat.mul_comm] using Nat.mul_div_le (2*H) t
  have hBJ : t*((M+H)/t) ≤ M+H := by simpa [Nat.mul_comm] using Nat.mul_div_le (M+H) t
  have hle : lo ≤ (M+H)/t := Nat.div_le_div_right (by omega : M≤M+H)
  have hJ : t*J + t*lo = t*((M+H)/t) := by
    rw [← Nat.mul_add]; congr 1; exact Nat.sub_add_cancel hle
  have hloB : lo ≤ a+B := by dsimp only [lo,B]; omega
  have hlow := Nat.mul_le_mul_left t hloB
  rw [Nat.mul_add] at hlow
  have hap : 1≤a := by
    by_contra! h
    have ha0 : a=0 := by omega
    rw [ha0,Nat.mul_zero] at hlow
    omega
  have hpred : t*(a-1)+t = t*a := by
    rw [← Nat.mul_one t] at ⊢
    conv_lhs => rw [show t*1*(a-1)+t*1 = t*(a-1)+t*1 by ring, ← Nat.mul_add]
    simpa only [Nat.mul_one] using congrArg (t*·) (show a-1+1=a by omega)
  have hseen : t*b ≤ t*lo+2*(t*J)+t*B+t*N+2*t := by
    apply (Nat.mul_le_mul_left t hb).trans_eq
    dsimp [lo,J,B]; ring
  have hbpred : (a-1)+(b-a) ≤ b := by omega
  have hupper := Nat.mul_le_mul_left t hbpred
  refine ⟨hap,?_,?_,?_,(Nat.mul_le_mul_left t hwidth).trans hN⟩ <;> omega

theorem dft_seen_upper {X M H t N r i : ℕ} (ht : 0<t) (htH : t≤H)
    (hs : 32*H≤X) (hMX : M≤2*X) (hN : t*N≤10*H) (hr : r<t)
    (hi : i ≤ M/t+2*((M+H)/t-M/t)+(2*H)/t+N+2) : r+i*t ≤ 3*X := by
  let lo := M/t
  let J := (M+H)/t-M/t
  have h0 : t*lo ≤ M := by simpa [lo,Nat.mul_comm] using Nat.mul_div_le M t
  have h1 : M < t*lo+t := by
    have hmod := Nat.mod_add_div M t
    have hlt := Nat.mod_lt M ht
    dsimp [lo]; omega
  have hB : t*((2*H)/t) ≤ 2*H := by simpa [Nat.mul_comm] using Nat.mul_div_le (2*H) t
  have hBJ : t*((M+H)/t) ≤ M+H := by simpa [Nat.mul_comm] using Nat.mul_div_le (M+H) t
  have hle : lo ≤ (M+H)/t := Nat.div_le_div_right (by omega : M≤M+H)
  have hJ : t*J + t*lo = t*((M+H)/t) := by
    rw [← Nat.mul_add]; congr 1; exact Nat.sub_add_cancel hle
  have hseen : t*i ≤ t*lo+2*(t*J)+t*((2*H)/t)+t*N+2*t := by
    apply (Nat.mul_le_mul_left t hi).trans_eq
    dsimp [lo,J]; ring
  rw [Nat.mul_comm i t]
  omega

end PrimeHalfGap.PairProgressions
end

/- CompressedHalfOpen.  -/
section
open Finset
namespace PrimeHalfGap.PhaseTransfer

theorem compressed_half_open_eq (P W : ℕ → ℂ) (r t a b : ℕ) (ha : 0<a) (α : ℝ) :
    (∑ i ∈ Ico a b, (P (r+i*t)-W (r+i*t)) *
        Complex.exp ((((α*(i:ℝ)):ℝ):ℂ)*Complex.I)) =
    ∑ i ∈ Ioc (a-1) ((a-1)+(b-a)), cis (α*(i:ℝ))*(P (r+t*i)-W (r+t*i)) := by
  have hi : Ico a b = Ioc (a-1) ((a-1)+(b-a)) := by
    ext i
    simp only [mem_Ico,mem_Ioc]
    omega
  rw [hi]
  apply sum_congr rfl
  intro i _
  simp only [cis, Nat.mul_comm i t, mul_comm Complex.I, mul_comm (_ - _)]

theorem compressed_half_open_at_zero (P W : ℕ → ℂ) (r t b : ℕ) (hb : 0<b) (α : ℝ) :
    (∑ i ∈ Ico 0 b, (P (r+i*t)-W (r+i*t)) *
        Complex.exp ((((α*(i:ℝ)):ℝ):ℂ)*Complex.I)) =
    (P r-W r) + ∑ i ∈ Ioc 0 (b-1), cis (α*(i:ℝ))*(P (r+t*i)-W (r+t*i)) := by
  have hi : Ico 0 b = insert 0 (Ioc 0 (b-1)) := by
    ext i
    simp only [mem_Ico,mem_insert,mem_Ioc]
    omega
  rw [hi, sum_insert (by simp)]
  simp only [Nat.cast_zero,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,Nat.add_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [cis,Nat.mul_comm i t,mul_comm Complex.I,mul_comm (_ - _)]

theorem compressed_half_open_bound {lower seen N t : ℕ} (hlower : 0<lower)
    (P W : ℕ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ r < t, ∀ l H : ℕ, lower ≤ l+1 → l+H+1 ≤ seen → H ≤ N → ∀ α : ℝ,
      ‖∑ i ∈ Ioc l (l+H), cis (α*(i:ℝ))*(P (r+t*i)-W (r+t*i))‖ ≤ δ) :
    ∀ r < t, ∀ a b : ℕ, lower ≤ a → b ≤ seen → b-a ≤ N → ∀ α : ℝ,
      ‖∑ i ∈ Ico a b, (P (r+i*t)-W (r+i*t)) *
        Complex.exp ((((α*(i:ℝ)):ℝ):ℂ)*Complex.I)‖ ≤ δ := by
  intro r hr a b ha hb hN α
  by_cases hab : a ≤ b
  · rw [compressed_half_open_eq P W r t a b (by omega)]
    exact h r hr (a-1) (b-a) (by omega) (by omega) hN α
  · simpa only [Ico_eq_empty_of_le (by omega : b ≤ a),sum_empty,norm_zero] using hδ

theorem compressed_half_open_eq_sub (P W : ℕ → ℂ) (r t a b : ℕ) (ha : 0<a) (α : ℝ) :
    (∑ i ∈ Ico a b, (P (r+i*t)-W (r+i*t)) *
        Complex.exp ((((α*(i:ℝ)):ℝ):ℂ)*Complex.I)) =
      (∑ i ∈ Ioc (a-1) ((a-1)+(b-a)), cis (α*(i:ℝ))*P (r+t*i)) -
      (∑ i ∈ Ioc (a-1) ((a-1)+(b-a)), cis (α*(i:ℝ))*W (r+t*i)) := by
  rw [compressed_half_open_eq P W r t a b ha, ←sum_sub_distrib]
  exact sum_congr rfl (fun i _ => mul_sub _ _ _)

end PrimeHalfGap.PhaseTransfer
end

/- NonunitAffineWindow.  -/
section
open Finset

namespace PrimeHalfGap.Wheel

theorem nonunit_affine_weights {z t r u : ℕ} (ht : 0 < t)
    (hs : t.primeFactors ⊆ primes z) (hr : ¬r.Coprime t) (hm : t < r+t*u) :
    PrimeHalfGap.weight (r+t*u) = 0 ∧ weight z (r+t*u) = 0 := by
  obtain ⟨p,hp,hpr,hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hr
  have hpm : p ∣ r+t*u := dvd_add hpr (dvd_mul_of_dvd_left hpt u)
  have hsieve := hs (Nat.mem_primeFactors.mpr ⟨hp,hpt,ht.ne'⟩)
  have notunit : ¬(r+t*u).Coprime t :=
    Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpm,hpt⟩
  have notprime : ¬(r+t*u).Prime := fun h => notunit
    (h.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht hm))
  have notgood : ¬∀ s ∈ primes z, ¬s ∣ r+t*u := fun h => h p hsieve hpm
  exact ⟨by simp only [PrimeHalfGap.weight,ite_eq_right notprime],
    by simp only [weight,ite_eq_right notgood]⟩

theorem nonunit_affine_sums {z t r : ℕ} (ht : 0 < t) (hs : t.primeFactors ⊆ primes z)
    (hr : ¬r.Coprime t) (U : Finset ℕ) (hU : ∀ u ∈ U, t < r+t*u) (F : ℕ → ℂ) :
    (∑ u ∈ U, (PrimeHalfGap.weight (r+t*u) : ℂ)*F u) = 0 ∧
    (∑ u ∈ U, (weight z (r+t*u) : ℂ)*F u) = 0 ∧
    (∑ u ∈ U, ((PrimeHalfGap.weight (r+t*u) - weight z (r+t*u) : ℝ):ℂ)*F u) = 0 := by
  have h u (hu : u ∈ U) := nonunit_affine_weights ht hs hr (hU u hu)
  exact ⟨sum_eq_zero fun u hu => by simp [(h u hu).1],
    sum_eq_zero fun u hu => by simp [(h u hu).2],
    sum_eq_zero fun u hu => by simp [(h u hu).1,(h u hu).2]⟩

end PrimeHalfGap.Wheel
end

/- ActualDFTWindow.  -/
section
open Finset PrimeHalfGap.PhaseTransfer PrimeHalfGap.TruePrimeWindow
namespace PrimeHalfGap.PairProgressions

private theorem comparison_nonneg {C γ : ℝ} (hC : 0≤C) (hγ : 0≤γ) (X z k t h : ℕ) :
    0≤comparisonError C γ X z k t h := by
  unfold comparisonError
  positivity [Wheel.Rough.normalizer_nonneg z]

private theorem comparison_mono {C γ : ℝ} (hγ : 0≤γ) (X z k t : ℕ) {h H : ℕ} (hh : h≤H) :
    comparisonError C γ X z k t h ≤ comparisonError C γ X z k t H := by
  unfold comparisonError
  have hn := Wheel.Rough.normalizer_nonneg z
  gcongr

theorem actual_dft_window : ∃ C : ℝ, 0<C ∧
    ∀ (X M H N z k t : ℕ) [NeZero t],
      2≤X → 0<H → 32*H≤X → X≤M → M≤2*X → t≤H → t*N≤10*H →
      (H:ℝ)≤(X:ℝ)^(11/20:ℝ) → 2*(t*dirichletDenominator X)≤X →
      0<z → t.primeFactors ⊆ Wheel.primes z →
      ∀ r<t, ∀ a b : ℕ, M/t-(2*H)/t ≤ a →
        b ≤ M/t+2*((M+H)/t-M/t)+(2*H)/t+N+2 → b-a ≤ N → ∀ α : ℝ,
      ‖∑ i ∈ Ico a b, ((PrimeHalfGap.weight (r+i*t):ℂ) - (Wheel.weight z (r+i*t):ℂ)) *
        Complex.exp ((((α*(i:ℝ)):ℝ):ℂ)*Complex.I)‖ ≤ comparisonError C (2*Real.pi) X z k t N := by
  obtain ⟨C,hC,h⟩ := all_real_wide_centered_frequency
  refine ⟨C,hC,?_⟩
  intro X M H N z k t _ hX hH hs hXM hMX htH hN hwidth hmod hz hcover r hr a b ha hb hn α
  have ht := NeZero.pos t
  have hδ := comparison_nonneg hC.le (show 0≤2*Real.pi by positivity) X z k t N
  by_cases hne : a<b
  · obtain ⟨ha1,hle,hleft,hend,hlen⟩ :=
      dft_interval_geometry hH ht htH hs hXM hMX hN hr ha hb hn hne
    rw [compressed_half_open_eq (fun n => (PrimeHalfGap.weight n:ℂ)) (fun n => (Wheel.weight z n:ℂ)) r t a b ha1 α]
    by_cases hrt : r.Coprime t
    · have hlen' : ((t*(b-a):ℕ):ℝ) ≤ 10*(X:ℝ)^(11/20:ℝ) :=
        (show ((t*(b-a):ℕ):ℝ) ≤ 10*(H:ℝ) by exact_mod_cast hlen).trans
          (mul_le_mul_of_nonneg_left hwidth (by norm_num))
      have hwin := h X z k r t (a-1) (b-a) α hX hle hleft (by omega) hmod hlen' hr hrt hz hcover
      apply (le_trans ?_ (comparison_mono (by positivity) X z k t hn))
      simpa only [Complex.ofReal_sub] using hwin
    · have he : (∑ n ∈ Ioc (a-1) ((a-1)+(b-a)), cis (α*n)*
            ((PrimeHalfGap.weight (r+t*n):ℂ)-(Wheel.weight z (r+t*n):ℂ))) = 0 := by
        apply sum_eq_zero; intro n hu
        have hu' := (mem_Ioc.mp hu).1
        have hlow := Nat.mul_lt_mul_of_pos_left hu' ht
        have hz₁ := Wheel.nonunit_affine_weights ht hcover hrt (show t<r+t*n by omega)
        simp only [hz₁.1,hz₁.2,sub_self,mul_zero]
      simpa only [he,norm_zero] using hδ
  · simpa only [Ico_eq_empty_of_le (by omega : b≤a),sum_empty,norm_zero] using hδ

end PrimeHalfGap.PairProgressions
end

/- PairDFTTools. OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68. Adapted from OAI.Combinatorics.SquareDifference.GaussSum. -/
section
open Finset
open scoped BigOperators
namespace PrimeHalfGap.DFTTools

lemma dft_inner {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) :
    ∑ k : ZMod N, star (ZMod.dft f k) * ZMod.dft g k =
      (N : ℂ) * ∑ x : ZMod N, star (f x) * g x := by
  classical
  have hs (x : ZMod N) : star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) :=
    (AddChar.map_neg_eq_conj _ x).symm
  simp_rw [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul, hs, neg_neg,
    sum_mul, mul_sum]
  have hprod (k x y : ZMod N) :
      star (f x) * ZMod.stdAddChar (x * k) *
          (ZMod.stdAddChar (-(y * k)) * g y) =
      ZMod.stdAddChar (k * (x - y)) * (star (f x) * g y) := by
    rw [mul_comm (star (f x)), mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [hprod]
  rw [sum_comm]
  simp_rw [sum_comm (f := fun k y : ZMod N =>
    ZMod.stdAddChar (k * ( _ - y)) * (star (f _) * g y))]
  simp_rw [← sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
  simp only [Nat.cast_ite, ZMod.card, Nat.cast_zero, ite_mul, zero_mul,
    sub_eq_zero, sum_ite_eq, mem_univ, ite_true]

lemma dft_parseval {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    ∑ k : ZMod N, ‖ZMod.dft f k‖ ^ 2 =
      (N : ℝ) * ∑ x : ZMod N, ‖f x‖ ^ 2 := by
  have h := dft_inner f f
  simp_rw [← starRingEnd_apply, Complex.conj_mul'] at h
  exact_mod_cast h

lemma dft_convolution {N : ℕ} [NeZero N] (a b : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (fun x => ∑ y : ZMod N, a (x - y) * b y) k =
      ZMod.dft a k * ZMod.dft b k := by
  classical
  simp only [ZMod.dft_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  have hshift (y : ZMod N) :
      ∑ x : ZMod N, ZMod.stdAddChar (-(x * k)) * (a (x - y) * b y) =
        ∑ t : ZMod N, ZMod.stdAddChar (-((t + y) * k)) * (a t * b y) := by
    apply Fintype.sum_equiv (Equiv.subRight y)
    intro x
    simp
  simp_rw [hshift, add_mul, neg_add, AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro y _
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  ring

lemma convolution_l2_sq_le {N : ℕ} [NeZero N] (a b : ZMod N → ℂ)
    {M : ℝ} (ha : ∀ k, ‖ZMod.dft a k‖ ≤ M) :
    ∑ x : ZMod N, ‖∑ y : ZMod N, a (x - y) * b y‖ ^ 2 ≤
      M ^ 2 * ∑ y : ZMod N, ‖b y‖ ^ 2 := by
  have hm : 0 ≤ M := (norm_nonneg _).trans (ha 0)
  have hbnd : ∑ k : ZMod N,
      ‖ZMod.dft (fun x => ∑ y : ZMod N, a (x - y) * b y) k‖ ^ 2 ≤
      M ^ 2 * ∑ k : ZMod N, ‖ZMod.dft b k‖ ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    rw [dft_convolution, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha k) 2)
      (sq_nonneg _)
  rw [dft_parseval, dft_parseval] at hbnd
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  nlinarith

end PrimeHalfGap.DFTTools
end

/- FourierEnergy.  -/
section
open Finset
open scoped BigOperators

namespace PrimeHalfGap.FourierEnergy

variable {n : ℕ} [NeZero n]

theorem convolution_bound (F G : ZMod n → ℂ) {δ : ℝ}
    (hF : ∀ r, ‖ZMod.dft F r‖ ≤ δ) :
    ∑ m : ZMod n, ‖∑ d : ZMod n, F (m - d) * G d‖ ^ 2 ≤
      δ ^ 2 * ∑ d : ZMod n, ‖G d‖ ^ 2 :=
  PrimeHalfGap.DFTTools.convolution_l2_sq_le F G hF

theorem single_mode_window (C D : Finset (ZMod n)) (F G : ZMod n → ℂ)
    (ψ : AddChar (ZMod n) ℂ) {δ : ℝ} (hF : ∀ r, ‖ZMod.dft F r‖ ≤ δ) :
    ∑ m ∈ C, ‖∑ d ∈ D, F (m-d) * G d * ψ (m+d)‖ ^ 2 ≤
      δ ^ 2 * ∑ d ∈ D, ‖G d‖ ^ 2 := by
  classical
  let V := fun d : ZMod n => if d ∈ D then G d * ψ d else 0
  have hconv (m : ZMod n) :
      (∑ d ∈ D, F (m-d) * G d * ψ (m+d)) =
        ψ m * ∑ d : ZMod n, F (m-d) * V d := by
    have he : (∑ d : ZMod n, F (m-d) * V d) = ∑ d ∈ D, F (m-d) * (G d * ψ d) := by
      apply Eq.symm
      calc
        _ = ∑ d ∈ D, F (m-d) * V d := by
          apply sum_congr rfl
          intro d hd
          simp [V, hd]
        _ = _ := sum_subset (subset_univ _) (fun d _ hd => by simp [V, hd])
    rw [he, mul_sum]
    apply sum_congr rfl
    intro d _
    rw [AddChar.map_add_eq_mul]
    ring
  have hnorm : (∑ d : ZMod n, ‖V d‖^2) = ∑ d ∈ D, ‖G d‖^2 := by
    symm
    calc
      _ = ∑ d ∈ D, ‖V d‖^2 := by
        apply sum_congr rfl
        intro d hd
        simp [V, hd, ψ.norm_apply]
      _ = _ := sum_subset (subset_univ _) (fun d _ hd => by simp [V, hd])
  calc
    _ = ∑ m ∈ C, ‖∑ d : ZMod n, F (m-d) * V d‖^2 := by
      apply sum_congr rfl
      intro m _
      rw [hconv, norm_mul, ψ.norm_apply, one_mul]
    _ ≤ ∑ m : ZMod n, ‖∑ d : ZMod n, F (m-d) * V d‖^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := by simpa only [hnorm] using convolution_bound F V hF

theorem modes_window {ι : Type*} (I : Finset ι) (c : ι → ℂ) (ψ : ι → AddChar (ZMod n) ℂ)
    (C D : Finset (ZMod n)) (F G : ZMod n → ℂ) {δ : ℝ} (hF : ∀ r, ‖ZMod.dft F r‖ ≤ δ) :
    ∑ m ∈ C, ‖∑ d ∈ D, F (m-d) * G d * ∑ i ∈ I, c i * ψ i (m+d)‖ ^ 2 ≤
      (∑ i ∈ I, ‖c i‖)^2 * (δ^2 * ∑ d ∈ D, ‖G d‖^2) := by
  classical
  let T (i : ι) (m : ZMod n) := ∑ d ∈ D, F (m-d) * G d * ψ i (m+d)
  let A := ∑ i ∈ I, ‖c i‖
  have hA : 0 ≤ A := sum_nonneg (fun i _ => norm_nonneg _)
  have he (m : ZMod n) : (∑ d ∈ D, F (m-d) * G d * ∑ i ∈ I, c i * ψ i (m+d)) =
      ∑ i ∈ I, c i * T i m := by
    simp only [T, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro d _
    ring
  have hs (m : ZMod n) : ‖∑ i ∈ I, c i * T i m‖^2 ≤ A * ∑ i ∈ I, ‖c i‖ * ‖T i m‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp_rw [norm_mul]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul I (fun _ _ => norm_nonneg _) (fun _ _ => by positivity)
    intro i _
    exact le_of_eq (by ring)
  calc
    _ ≤ ∑ m ∈ C, A * ∑ i ∈ I, ‖c i‖ * ‖T i m‖^2 := by
      apply sum_le_sum
      intro m _
      rw [he]
      exact hs m
    _ = A * ∑ i ∈ I, ‖c i‖ * ∑ m ∈ C, ‖T i m‖^2 := by
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]
    _ ≤ A * ∑ i ∈ I, ‖c i‖ * (δ^2 * ∑ d ∈ D, ‖G d‖^2) := by
      apply mul_le_mul_of_nonneg_left _ hA
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (single_mode_window C D F G (ψ i) hF) (norm_nonneg _)
    _ = _ := by rw [← sum_mul]; change A * (A * _) = A^2 * _; ring

end PrimeHalfGap.FourierEnergy
end

/- PairProgressions.  -/
section
open Finset
namespace PrimeHalfGap.PairProgressions

theorem sum_multiples {A : Type*} [AddCommMonoid A] (s : ℕ → A) (H t : ℕ) (ht : 0 < t) :
    (∑ d ∈ (Ioc H (2*H)).filter (t ∣ ·), s d) =
      ∑ k ∈ Ioc (H/t) ((2*H)/t), s (k*t) := by
  apply Finset.sum_nbij' (· / t) (· * t)
  · intro d hd
    obtain ⟨hI,hdiv⟩ := mem_filter.mp hd
    obtain ⟨hL,hU⟩ := mem_Ioc.mp hI
    rw [mem_Ioc, Nat.div_lt_iff_lt_mul ht, Nat.div_mul_cancel hdiv]
    exact ⟨hL, Nat.div_le_div_right hU⟩
  · intro k hk
    obtain ⟨hL,hU⟩ := mem_Ioc.mp hk
    exact mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul ht).mp hL, (Nat.le_div_iff_mul_le ht).mp hU⟩, dvd_mul_left ..⟩
  · intro d hd
    exact Nat.div_mul_cancel (mem_filter.mp hd).2
  · intro k _
    exact Nat.mul_div_cancel _ ht
  · intro d hd
    rw [Nat.div_mul_cancel (mem_filter.mp hd).2]

def quotientCenters (C : Finset ℕ) (t r : ℕ) : Finset ℕ :=
  (C.filter (fun m => m % t = r)).image (· / t)

private theorem injective_quotient (C : Finset ℕ) (t r : ℕ) :
    Set.InjOn (· / t) (↑(C.filter (fun m => m % t = r)) : Set ℕ) := by
  intro a ha b hb h
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  change a/t = b/t at h
  calc
    a = a % t + t*(a/t) := (Nat.mod_add_div ..).symm
    _ = b % t + t*(b/t) := by rw [ha',hb',h]
    _ = b := Nat.mod_add_div ..

theorem sum_quotientCenters_card (C : Finset ℕ) (t : ℕ) (ht : 0 < t) :
    (∑ r ∈ range t, ((quotientCenters C t r).card : ℝ)) = C.card := by
  have h (r : ℕ) : (quotientCenters C t r).card = (C.filter (fun m => m % t=r)).card :=
    card_image_of_injOn (injective_quotient C t r)
  simpa [h] using
    (sum_fiberwise_of_maps_to (s := C) (g := fun m => m % t)
      (t := range t) (fun m _ => mem_range.mpr (Nat.mod_lt m ht)) (fun _ => (1:ℝ)))

theorem pair_energy_split (C : Finset ℕ) (H t : ℕ) (ht : 0 < t)
    (hC : ∀ m ∈ C, 2*H ≤ m) (F G : ℕ → ℂ) :
    (∑ m ∈ C, ‖∑ d ∈ (Ioc H (2*H)).filter (t ∣ ·), F (m-d) * G (m+d)‖^2) =
      ∑ r ∈ range t, ∑ u ∈ quotientCenters C t r,
        ‖∑ k ∈ Ioc (H/t) ((2*H)/t), F (r + (u-k)*t) * G (r + (u+k)*t)‖^2 := by
  rw [← sum_fiberwise_of_maps_to (g := fun m : ℕ => m % t)
    (t := range t) (fun m _ => mem_range.mpr (Nat.mod_lt m ht))]
  apply sum_congr rfl
  intro r _
  rw [quotientCenters, sum_image (injective_quotient C t r)]
  apply sum_congr rfl
  intro m hm
  have hr := (mem_filter.mp hm).2
  have hm2 : 2*H ≤ m := hC m (mem_filter.mp hm).1
  have hbase : m = r+(m/t)*t := by rw [← hr, mul_comm, Nat.mod_add_div]
  rw [sum_multiples _ H t ht]
  congr 1
  congr 1
  apply sum_congr rfl
  intro k hk
  have hku := (mem_Ioc.mp hk).2.trans (Nat.div_le_div_right hm2 : (2*H)/t ≤ m/t)
  have hsub : m-k*t = r+(m/t-k)*t := by
    rw [Nat.sub_mul, ← Nat.add_sub_assoc (Nat.mul_le_mul_right t hku), ← hbase]
  have hadd : m+k*t = r+(m/t+k)*t := by rw [Nat.add_mul, ← Nat.add_assoc, ← hbase]
  rw [hsub,hadd]

end PrimeHalfGap.PairProgressions
end
