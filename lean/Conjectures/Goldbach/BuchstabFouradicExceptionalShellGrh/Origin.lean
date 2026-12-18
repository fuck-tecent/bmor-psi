import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity

/- This proof uses the community results GrhGoldbachExceptionDensity by subfish-zhou,
AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity, the digamma estimates of
AlpogeLiuChenGrhSmoothedPrimitivePrimeSeries and GmDirichletZeroCount.
The local Fourier, prime-power and contour arguments adapt parts of these sources
under Apache-2.0. The four-adic scale is inspired by the Buchstab switching project. -/
/- The conductor reduction follows AlpogeLiuChenDirectPrimitiveCharacterExplicitBound,
   ZeroLineBridge, Apache-2.0. The hypothesis used below is the frozen half-plane condition. -/
namespace PrimePairSieve

class StripProof : Prop where
  half : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ),
    1/2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0

namespace Multiplicity
open Complex DirichletCharacter

lemma primitive_checked [StripProof] {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ)
    (hp : χ.IsPrimitive) (hs : 0 < s.re) (ht : s.re < 1) (hz : χ.LFunction s = 0) :
    s.re = 1/2 := by
  have hs0 : s ≠ 0 := by intro e; rw [e,zero_re] at hs; linarith
  have hs1 : s ≠ 1 := by intro e; rw [e,one_re] at ht; linarith
  rcases lt_trichotomy s.re (1/2) with h|h|h
  · have hs' : 1/2 < (1-s).re := by rw [sub_re,one_re]; linarith
    have he : 1-s ≠ 1 := by simpa using hs0
    have hn := StripProof.half d χ⁻¹ (1-s) hs' (.inr he)
    have hn' : DirichletCharacter.completedLFunction χ⁻¹ (1-s) ≠ 0 := by
      intro hc
      apply hn
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _
        (1-s) (.inl (sub_ne_zero.mpr (Ne.symm hs1))),hc,zero_div]
    have hg := GBLinnikWeilRightDecomp.gamma_nonzero χ hs
    rw [χ.LFunction_eq_completed_div_gammaFactor _ (.inl hs0)] at hz
    have hzero := (div_eq_zero_iff.mp hz).resolve_right hg
    have hf := hp.completedLFunction_one_sub (1-s)
    rw [sub_sub_cancel,hzero] at hf
    exact False.elim ((mul_ne_zero (mul_ne_zero
      (Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne d))))
      (DirichletCharacter.rootNumber_ne_zero hp)) hn') hf.symm)
  · exact h
  exact False.elim (StripProof.half d χ s h (.inr hs1) hz)

theorem zeros_checked [StripProof] :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2 := by
  intro q _ χ z hz0 hz1 hLz
  have hz_ne1 : z ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hz1
    linarith
  have hdvd : χ.conductor ∣ q := χ.conductor_dvd_level
  have hcond_ne0 : χ.conductor ≠ 0 := by
    intro h0
    rw [h0] at hdvd
    exact NeZero.ne q (zero_dvd_iff.mp hdvd)
  have : NeZero χ.conductor := ⟨hcond_ne0⟩
  let χ₀ : DirichletCharacter ℂ χ.conductor := χ.primitiveCharacter
  have hch : changeLevel hdvd χ₀ = χ := χ.changeLevel_primitiveCharacter
  have hprim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hfac := DirichletCharacter.LFunction_changeLevel hdvd χ₀ (Or.inr hz_ne1)
  rw [hch, hLz] at hfac
  have hprod_ne : (∏ p ∈ q.primeFactors, (1 - χ₀ (p : ZMod χ.conductor) * (p : ℂ) ^ (-z))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hnorm_lt : ‖χ₀ (p : ZMod χ.conductor) * (p : ℂ) ^ (-z)‖ < 1 := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp_prime.pos, Complex.neg_re]
      have hrpow_lt : (p : ℝ) ^ (-z.re) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
      have hchar : ‖χ₀ (p : ZMod χ.conductor)‖ ≤ 1 := χ₀.norm_le_one _
      calc
        ‖χ₀ (p : ZMod χ.conductor)‖ * (p : ℝ) ^ (-z.re)
            ≤ 1 * (p : ℝ) ^ (-z.re) :=
          mul_le_mul_of_nonneg_right hchar (Real.rpow_nonneg hp_pos.le _)
        _ < 1 := by linarith
    intro h0
    have heq : χ₀ (p : ZMod χ.conductor) * (p : ℂ) ^ (-z) = 1 := by
      exact (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hnorm_lt
    exact lt_irrefl 1 hnorm_lt
  have hL0 : χ₀.LFunction z = 0 := by
    rcases mul_eq_zero.mp hfac.symm with h0 | h0
    · exact h0
    · exact False.elim (hprod_ne h0)
  exact primitive_checked χ₀ z hprim hz0 hz1 hL0

end Multiplicity
end PrimePairSieve

namespace PrimePairSieve.Multiplicity

open Finset ArithmeticFunction Filter GoldbachDensity GoldbachDensityTransfer
open scoped Topology
noncomputable section

def reps (n : ℕ) := (range (n+1)).filter fun p => p.Prime ∧ (n-p).Prime

def powers (n : ℕ) := 2 * (Chebyshev.psi n - Chebyshev.theta n) * Real.log n

private noncomputable def nonprimePart (k : ℕ) : ℝ :=
  if k.Prime then 0 else vonMangoldt k

private theorem nonprimePart_sum (n : ℕ) :
    ∑ k ∈ range (n+1), nonprimePart k = Chebyshev.psi n - Chebyshev.theta n := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,Finset.sum_filter]
  have hset : range (n+1) = insert 0 (Ioc 0 n) := by
    ext k; simp
  rw [hset,sum_insert (by simp)]
  simp only [nonprimePart,Nat.not_prime_zero,ite_false,ArithmeticFunction.map_zero,zero_add]
  apply sum_congr rfl
  intro k hk
  by_cases h : k.Prime <;> simp [h]

theorem convolution_bound (n : ℕ) (hn' : 1 ≤ n) :
    mangoldtConvolution n ≤ powers n + (reps n).card * (Real.log n)^2 := by
  have hlog (k : ℕ) (hk : k ≤ n) : vonMangoldt k ≤ Real.log n := by
    rcases eq_or_ne k 0 with rfl | hk₀
    · simpa using Real.log_nonneg (by exact_mod_cast hn')
    exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk₀)
      (by exact_mod_cast hk))
  have hpoint (k : ℕ) (hk : k ∈ range (n+1)) :
      vonMangoldt k * vonMangoldt (n-k) ≤
        nonprimePart k * Real.log n + nonprimePart (n-k) * Real.log n +
        if k.Prime ∧ (n-k).Prime then (Real.log n)^2 else 0 := by
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have hl := Real.log_nonneg (by exact_mod_cast hn' : (1:ℝ) ≤ n)
    by_cases hp : k.Prime
    · by_cases hq : (n-k).Prime
      · simp only [nonprimePart,hp,hq,ite_true,zero_mul,zero_add,and_self,pow_two]
        exact mul_le_mul (hlog k hkn) (hlog (n-k) (Nat.sub_le ..)) vonMangoldt_nonneg hl
      simp only [nonprimePart,hp,hq,ite_true,ite_false,zero_mul,zero_add,and_false,add_zero]
      rw [mul_comm (vonMangoldt k)]
      exact mul_le_mul_of_nonneg_left (hlog k hkn) vonMangoldt_nonneg
    · have hz : 0 ≤ nonprimePart (n-k) := by unfold nonprimePart; split <;> simp [vonMangoldt_nonneg]
      rw [nonprimePart,ite_eq_right hp,ite_eq_right (by simp [hp]),add_zero]
      exact (mul_le_mul_of_nonneg_left (hlog (n-k) (Nat.sub_le ..)) vonMangoldt_nonneg).trans
        (le_add_of_nonneg_right (mul_nonneg hz hl))
  have href : (∑ k ∈ range (n+1), nonprimePart (n-k)) = ∑ k ∈ range (n+1), nonprimePart k := by
    simpa using sum_range_reflect nonprimePart (n+1)
  calc
    _ ≤ _ := sum_le_sum hpoint
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,href,nonprimePart_sum,
        ← sum_filter,sum_const,nsmul_eq_mul]
      unfold powers reps
      ring

end
end PrimePairSieve.Multiplicity
namespace GoldbachDensity
open Finset

private noncomputable def correction (p : ℕ) : ℝ := (p:ℝ)^2 / ((p:ℝ)^2-1)

private theorem correction_product (q : ℕ) (hq : 0 < q) :
    (∏ p ∈ Icc 2 q, correction p) = 2*(q:ℝ)/(q+1) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hset : Icc 2 (n+1) = insert (n+1) (Icc 2 n) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hset,prod_insert (by simp),ih,correction]
    push_cast
    have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hd : 0 < ((n:ℝ)+1)^2-1 := by nlinarith
    field_simp
    ring

private theorem expand_factors (q : ℕ) (hq : 0 < q) :
    (∏ p ∈ q.primeFactors, (1+(p:ℝ)⁻¹)) ≤ ∑ d ∈ q.divisors, (d:ℝ)⁻¹ := by
  let f := fun s : Finset ℕ => ∏ p ∈ s, p
  have hinv (s : Finset ℕ) (hs : s ∈ q.primeFactors.powerset) :
      (f s).primeFactors = s :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
  have hi : Set.InjOn f (q.primeFactors.powerset : Set (Finset ℕ)) := by
    intro s hs t ht he
    exact (hinv s hs).symm.trans ((congrArg Nat.primeFactors he).trans (hinv t ht))
  have hs : q.primeFactors.powerset.image f ⊆ q.divisors := by
    intro d hd
    obtain ⟨s,ht,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ (fun p => p)
      (mem_powerset.mp ht)).trans (Nat.prod_primeFactors_dvd q),hq.ne'⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (d:ℝ)⁻¹)
    hs (fun _ _ _ => by positivity))
  rw [sum_image hi,prod_one_add]
  simp only [f,Nat.cast_prod,prod_inv_distrib,le_refl]

private theorem totient_by_divisors (q : ℕ) (hq : 0<q) :
    (q:ℝ)/q.totient ≤ 2 * ∑ d ∈ q.divisors, (d:ℝ)⁻¹ := by
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hp (p : ℕ) (h : p ∈ q.primeFactors) : 2 ≤ (p:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
  have hD : (∏ p ∈ q.primeFactors, ((p:ℝ)-1)) ≠ 0 :=
    (Finset.prod_pos fun p h => by linarith [hp p h]).ne'
  have hh : (q.totient:ℝ)*(∏ p ∈ q.primeFactors, (p:ℝ)) =
      (q:ℝ)*(∏ p ∈ q.primeFactors, ((p:ℝ)-1)) := by
    have ho := congrArg (fun a : ℕ => (a:ℝ)) (Nat.totient_mul_prod_primeFactors q)
    push_cast at ho
    convert ho using 2
    apply Finset.prod_congr rfl
    intro p h
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors h).one_le]; simp
  have hs : q.primeFactors ⊆ Icc 2 q := by
    intro p h
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors h).two_le, Nat.le_of_mem_primeFactors h⟩
  have hl (p : ℕ) (h : p ∈ Icc 2 q) : 1 ≤ correction p := by
    have hh : 2 ≤ (p:ℝ) := by exact_mod_cast (mem_Icc.mp h).1
    exact (one_le_div (by nlinarith : 0 < (p:ℝ)^2-1)).mpr (by linarith)
  have hb : (∏ p ∈ q.primeFactors, correction p) ≤ 2 := by
    apply (prod_le_prod_of_subset_of_one_le₀ hs
      (fun p h => zero_le_one.trans (hl p (hs h))) (fun p h _ => hl p h)).trans
    rw [correction_product q hq]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  calc
    _ = ∏ p ∈ q.primeFactors, (p:ℝ)/((p:ℝ)-1) := by
      rw [Finset.prod_div_distrib]; field_simp; linarith only [hh]
    _ = (∏ p ∈ q.primeFactors, correction p) *
          ∏ p ∈ q.primeFactors, (1+(p:ℝ)⁻¹) := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro p h
      have hr := hp p h
      have hd : 0 < (p:ℝ)^2-1 := by nlinarith
      have he : 0 < (p:ℝ)-1 := by linarith
      have hf : 0 < (p:ℝ) := by linarith
      rw [correction]
      field_simp
      ring
    _ ≤ _ := mul_le_mul hb (expand_factors q hq) (by positivity) (by norm_num)

private theorem sum_inv_log {Q : ℕ} {X : ℝ} (hx : 1 ≤ X) (hQ : (Q:ℝ) ≤ X) :
    (∑ d ∈ Icc 1 Q, (d:ℝ)⁻¹) ≤ Real.log X + 2 := by
  have h := harmonic_le_one_add_log Q
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  rcases Nat.eq_zero_or_pos Q with rfl | hp
  · norm_num
    linarith [Real.log_nonneg hx]
  · linarith [Real.log_le_log (Nat.cast_pos.mpr hp) hQ]

theorem totient_ratio_log {q : ℕ} {X : ℝ} (hq : 0 < q) (hQ : (q:ℝ) ≤ X) :
    (q:ℝ)/q.totient ≤ 2 * (Real.log X + 2) := by
  have hx : 1 ≤ X := le_trans (by exact_mod_cast hq : (1:ℝ) ≤ q) hQ
  apply (totient_by_divisors q hq).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (sum_inv_log hx hQ)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro d hd
  exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd hq (Nat.mem_divisors.mp hd).1⟩

end GoldbachDensity

open Finset Real
open scoped Classical
noncomputable section

namespace PrimePairSieve.Shell
open Multiplicity GoldbachDensity

def exceptional (X : ℝ) :=
  (range (Nat.floor X + 1)).filter fun n =>
    4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q

def E (X : ℝ) := ((exceptional X).card:ℝ)

def missing (n : ℕ) :=
  ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q

def window (Y : ℝ) :=
  (Ioc ⌊Y/4⌋₊ ⌊Y⌋₊).filter (fun n => 4 ≤ n ∧ Even n ∧ missing n)

theorem shell_identity {Y : ℝ} (hy : 0 ≤ Y) :
    E Y - E (Y/4) = ((window Y).card:ℝ) := by
  have hs : exceptional (Y/4) ⊆ exceptional Y := by
    intro n hn
    obtain ⟨hm,h⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hm).trans_le
      (Nat.succ_le_succ (Nat.floor_mono (by linarith : Y/4 ≤ Y)))),h⟩
  have he : window Y = exceptional Y \ exceptional (Y/4) := by
    ext n
    simp only [window,missing,exceptional,mem_filter,mem_sdiff,mem_range]
    grind
  rw [he,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  rfl

lemma large_log {Y : ℝ} (hy : ((4*10^18:ℕ):ℝ) ≤ Y) : 42 ≤ Real.log Y := by
  have h2 : (2:ℝ)^61 ≤ Y := le_trans (by norm_num) hy
  have hh := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hh
  push_cast at hh
  linarith [Real.log_two_gt_d9]

end PrimePairSieve.Shell
end
open Finset ArithmeticFunction
open scoped Classical
noncomputable section
namespace PrimePairSieve.Shell

def fiber (X : ℕ) (s : Finset ℕ) := (Icc 1 X).filter (fun n => n.primeFactors = s)
def mass (X : ℕ) (s : Finset ℕ) := ∑ n ∈ fiber X s, (n:ℝ)⁻¹

lemma mass_step (X p : ℕ) (s : Finset ℕ) (hp : p.Prime) (hs : p ∉ s) :
    ((p:ℝ)-1)*mass X (insert p s) ≤ mass X s := by
  let S := insert p s
  let g := fun n : ℕ => n/p
  have hmul {n : ℕ} (h : n ∈ fiber X S) : g n * p = n :=
    Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (by
      rw [(mem_filter.mp h).2]
      exact mem_insert_self ..))
  have hi : Set.InjOn g (fiber X S) := by
    intro m hm n hn he
    exact (hmul hm).symm.trans ((congrArg (fun t => t*p) he).trans (hmul hn))
  have hsub : (fiber X S).image g ⊆ fiber X s ∪ fiber X S := by
    intro i h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    have hu := hmul hn
    obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
    have hpos : g n ≠ 0 := by intro hh; rw [hh,zero_mul] at hu; omega
    have hg : g n ∈ Icc 1 X :=
      mem_Icc.mpr ⟨Nat.pos_of_ne_zero hpos,(Nat.div_le_self n p).trans hn₂⟩
    have he := (mem_filter.mp hn).2
    have hh : (g n).primeFactors ∪ {p} = insert p s := by
      rw [← hp.primeFactors,← Nat.primeFactors_mul hpos hp.ne_zero,hu,he]
    by_cases h : p ∈ (g n).primeFactors
    · apply mem_union_right
      apply mem_filter.mpr
      refine ⟨hg,?_⟩
      rwa [union_singleton,insert_eq_of_mem h] at hh
    · apply mem_union_left
      apply mem_filter.mpr
      refine ⟨hg,?_⟩
      rw [union_singleton] at hh
      simpa [h,hs] using congrArg (fun t => Finset.erase t p) hh
  have hd : Disjoint (fiber X s) (fiber X S) := by
    apply disjoint_left.mpr
    intro n h1 h2
    have he := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
    exact hs (he.symm ▸ (show p ∈ S from mem_insert_self ..))
  have ht := sum_le_sum_of_subset_of_nonneg (f:=fun n : ℕ => (n:ℝ)⁻¹) hsub
    (fun _ _ _ => by positivity)
  rw [sum_image hi,sum_union hd] at ht
  have h1 : (p:ℝ) * mass X S ≤ mass X s + mass X S := by
    apply le_trans _ ht
    rw [mass,mul_sum]
    apply sum_le_sum
    intro n hn
    have hq : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
    have he : (n:ℝ) = (g n:ℝ)*p := by exact_mod_cast (hmul hn).symm
    rw [he,mul_inv]
    exact le_of_eq (by field_simp)
  change ((p:ℝ)-1)*mass X S ≤ _
  linarith

lemma mass_bound (X : ℕ) (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) :
    mass X s ≤ (∏ p ∈ s, ((p:ℝ)-1))⁻¹ := by
  induction s using Finset.induction_on with
  | empty =>
    have hs : fiber X ∅ ⊆ {1} := by
      intro n hn
      obtain ⟨hu,hh⟩ := mem_filter.mp hn
      exact mem_singleton.mpr ((Nat.primeFactors_eq_empty.mp hh).resolve_left
        (show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hu).1))
    apply le_trans (sum_le_sum_of_subset_of_nonneg (f:=fun n : ℕ => (n:ℝ)⁻¹)
      hs (fun _ _ _ => by positivity))
    simp
  | insert p s hs ih =>
    have h := hp p (mem_insert_self ..)
    have hpos : 0 < (p:ℝ)-1 := by
      have : 2 ≤ (p:ℝ) := by exact_mod_cast h.two_le
      linarith
    apply le_of_mul_le_mul_left _ hpos
    apply ((mass_step X p s h hs).trans (ih (fun _ hq => hp _ (mem_insert_of_mem hq)))).trans_eq
    rw [prod_insert hs,mul_inv,← mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul]

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

lemma rad_bound (X d : ℕ) (hd : 0 < d) (hs : Squarefree d) :
    (∑ n ∈ (Icc 1 X).filter (fun n => rad n = d), (n:ℝ)⁻¹) ≤ (d.totient:ℝ)⁻¹ := by
  have hsub : (Icc 1 X).filter (fun n => rad n = d) ⊆ fiber X d.primeFactors := by
    intro n hn
    obtain ⟨h,h'⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨h,by rw [← h',rad,Nat.primeFactors_prod_primeFactors]⟩
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
  apply (mass_bound _ _ (fun _ h => Nat.prime_of_mem_primeFactors h)).trans_eq
  have ht := Nat.totient_mul_prod_primeFactors d
  rw [Nat.prod_primeFactors_of_squarefree hs,mul_comm d.totient] at ht
  have he := Nat.eq_of_mul_eq_mul_left hd ht
  rw [he,Nat.cast_prod]
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,Nat.cast_one]

/-- The lower bound used for the major arc energy subtraction. -/
theorem subtraction (X : ℕ) :
    Real.log ((X:ℝ)+1) ≤ ∑ d ∈ Icc 1 X, (moebius d:ℝ)^2 / d.totient := by
  have hh := log_add_one_le_harmonic X
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  apply hh.trans
  let D := (Icc 1 X).filter Squarefree
  have hd (n : ℕ) (hn : n ∈ Icc 1 X) : rad n ∈ D := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
    have hp : 0 < rad n := prod_pos fun p h => (Nat.prime_of_mem_primeFactors h).pos
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,(Nat.le_of_dvd h₁ (Nat.prod_primeFactors_dvd n)).trans h₂⟩,
      Nat.squarefree_prod_primeFactors n⟩
  rw [← sum_fiberwise_of_maps_to hd]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show D ⊆ Icc 1 X from filter_subset ..)
    (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro d hd'
  obtain ⟨ht,hs⟩ := mem_filter.mp hd'
  have hsq : (moebius d:ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hs
  rw [hsq,one_div]
  exact rad_bound X d (mem_Icc.mp ht).1 hs

end PrimePairSieve.Shell

end
