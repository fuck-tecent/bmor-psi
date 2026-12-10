import Conjectures.Goldbach.B13InnerLowNearAndEndpointSaving
import Mathlib

section

namespace B33LatticeCount
open Finset
noncomputable section

def apCount (lo hi r : ℤ) (q : ℕ) : ℕ :=
  ((Ioc lo hi).filter (fun x => x ≡ r [ZMOD (q:ℤ)])).card

theorem ediv_real_bounds (z : ℤ) (q : ℕ) (hq : 0 < q) :
    ((z / q : ℤ):ℝ) ≤ (z:ℝ)/q ∧
      (z:ℝ)/q < ((z / q : ℤ):ℝ)+1 := by
  have hqz : (0:ℤ) < q := by exact_mod_cast hq
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have h0 := Int.emod_nonneg z hqz.ne'
  have h1 := Int.emod_lt_of_pos z hqz
  have he : z/(q:ℤ)*(q:ℤ)+z % q=z := by
    simpa only [add_comm] using Int.emod_add_ediv_mul z q
  have heR : ((z/q:ℤ):ℝ)*q+((z % q:ℤ):ℝ)=z := by exact_mod_cast he
  have h0R : (0:ℝ) ≤ ((z % q:ℤ):ℝ) := by exact_mod_cast h0
  have h1R : ((z % q:ℤ):ℝ) < q := by exact_mod_cast h1
  constructor
  · apply (le_div_iff₀ hqr).mpr
    linarith
  · apply (div_lt_iff₀ hqr).mpr
    nlinarith

theorem apCount_bound (lo hi r : ℤ) (q : ℕ) (hq : 0 < q) :
    |(apCount lo hi r q:ℝ)-max ((hi:ℝ)-lo) 0/q| ≤ 1 := by
  have hqz : (0:ℤ) < q := by exact_mod_cast hq
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  by_cases horder : lo ≤ hi
  · have hc : (apCount lo hi r q:ℤ)=
        max ((hi-r)/(q:ℤ)-(lo-r)/(q:ℤ)) 0 := by
      unfold apCount
      convert Int.Ioc_filter_modEq_card lo hi hqz r using 1 <;>
        simp only [← Int.cast_sub,Int.cast_natCast,Rat.floor_intCast_div_natCast]
    have hdiv : (lo-r)/(q:ℤ) ≤ (hi-r)/(q:ℤ) :=
      Int.ediv_le_ediv hqz (by omega)
    rw [max_eq_left (by omega)] at hc
    have hcR : (apCount lo hi r q:ℝ)=
        (((hi-r)/(q:ℤ):ℤ):ℝ)-(((lo-r)/(q:ℤ):ℤ):ℝ) := by exact_mod_cast hc
    rw [hcR,max_eq_left (by exact_mod_cast (show 0 ≤ hi-lo by omega))]
    obtain ⟨hl0,hl1⟩ := ediv_real_bounds (lo-r) q hq
    obtain ⟨hh0,hh1⟩ := ediv_real_bounds (hi-r) q hq
    push_cast at hl0 hl1 hh0 hh1
    have he : ((hi:ℝ)-lo)/q=((hi:ℝ)-r)/q-((lo:ℝ)-r)/q := by ring
    rw [he]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have he : apCount lo hi r q=0 := by
      unfold apCount
      rw [Ioc_eq_empty (by omega),filter_empty,card_empty]
    rw [he,Nat.cast_zero,max_eq_right (by exact_mod_cast (show hi-lo ≤ 0 by omega))]
    norm_num

def linearCount (a b n : ℕ) (lo hi : ℤ) : ℕ :=
  ((Ioc lo hi).filter (fun x => (a:ℤ)*x ≡ (n:ℤ) [ZMOD (b:ℤ)])).card

theorem compatible_of_solution {a b n : ℕ} {x : ℤ}
    (hx : (a:ℤ)*x ≡ (n:ℤ) [ZMOD (b:ℤ)]) : a.gcd b ∣ n := by
  have hgb : ((a.gcd b:ℕ):ℤ) ∣ (b:ℤ) := by exact_mod_cast Nat.gcd_dvd_right a b
  have hga : ((a.gcd b:ℕ):ℤ) ∣ (a:ℤ) := by exact_mod_cast Nat.gcd_dvd_left a b
  have hd := hgb.trans (Int.modEq_iff_dvd.mp hx)
  have hx' := dvd_mul_of_dvd_left hga x
  have hnz : ((a.gcd b:ℕ):ℤ) ∣ (n:ℤ) := by
    convert dvd_add hd hx' using 1 <;> ring
  exact_mod_cast hnz

theorem linear_class {a b n : ℕ} (hb : 0 < b) (hn : a.gcd b ∣ n) :
    ∃ r : ℤ,∀ x : ℤ,
      ((a:ℤ)*x ≡ (n:ℤ) [ZMOD (b:ℤ)]) ↔
        x ≡ r [ZMOD ((b/(a.gcd b):ℕ):ℤ)] := by
  let g := a.gcd b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgn : g*(n/g)=n := Nat.mul_div_cancel' hn
  have hgr : ((g:ℕ):ℤ)*((a/g:ℕ):ℤ)=a := by exact_mod_cast Nat.mul_div_cancel' hga
  have hbr : ((g:ℕ):ℤ)*((b/g:ℕ):ℤ)=b := by exact_mod_cast Nat.mul_div_cancel' hgb
  let r : ℤ := Nat.gcdA a b*(n/g:ℕ)
  have hr : (a:ℤ)*r ≡ (n:ℤ) [ZMOD (b:ℤ)] := by
    have hh := (Int.gcd_a_modEq a b).mul_right ((n/g:ℕ):ℤ)
    change (a:ℤ)*(Nat.gcdA a b*((n/g:ℕ):ℤ)) ≡ (n:ℤ) [ZMOD (b:ℤ)]
    convert hh using 1
    · ring
    · exact_mod_cast hgn.symm
  refine ⟨r,?_⟩
  intro x
  constructor
  · intro hx
    have hh := Int.ModEq.cancel_left_div_gcd (by exact_mod_cast hb) (hx.trans hr.symm)
    simpa only [Int.gcd_natCast_natCast,Nat.gcd_comm,Int.natCast_ediv] using hh
  · intro hx
    have hh := (hx.mul_left ((a/g:ℕ):ℤ)).mul_left' (c:=(g:ℤ))
    change (g:ℤ)*(((a/g:ℕ):ℤ)*x) ≡ (g:ℤ)*(((a/g:ℕ):ℤ)*r)
      [ZMOD (g:ℤ)*((b/g:ℕ):ℤ)] at hh
    have hh' : (a:ℤ)*x ≡ (a:ℤ)*r [ZMOD (b:ℤ)] := by
      simpa only [← mul_assoc,hgr,hbr] using hh
    exact hh'.trans hr

theorem linearCount_bound (a b n : ℕ) (lo hi : ℤ) (hb : 0 < b) :
    |(linearCount a b n lo hi:ℝ)-
      (if a.gcd b ∣ n then max ((hi:ℝ)-lo) 0*(a.gcd b:ℕ)/b else 0)| ≤ 1 := by
  by_cases hn : a.gcd b ∣ n
  · obtain ⟨r,hr⟩ := linear_class hb hn
    have hq : 0 < b/(a.gcd b) :=
      Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b))
        (Nat.gcd_pos_of_pos_right a hb)
    have he : linearCount a b n lo hi=apCount lo hi r (b/(a.gcd b)) := by
      unfold linearCount apCount
      congr 1
      ext x
      simp only [mem_filter,hr]
    rw [if_pos hn,he]
    have hg : (0:ℝ) < (a.gcd b:ℕ) := by exact_mod_cast Nat.gcd_pos_of_pos_right a hb
    have hbR : (0:ℝ) < b := by exact_mod_cast hb
    have hbq : ((b/(a.gcd b):ℕ):ℝ)=(b:ℝ)/(a.gcd b:ℕ) := by
      rw [Nat.cast_div (Nat.gcd_dvd_right a b) hg.ne']
    have hh := apCount_bound lo hi r (b/(a.gcd b)) hq
    rw [hbq] at hh
    simpa only [div_div_eq_mul_div] using hh
  · have he : linearCount a b n lo hi=0 := by
      unfold linearCount
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro x hx hlin
      exact hn (compatible_of_solution hlin)
    simp only [he,Nat.cast_zero,if_neg hn,sub_zero,abs_zero,zero_le_one]

end
end B33LatticeCount

end

section

namespace B33WeilCompletion
open Finset AddChar ZMod
open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section

def twisted {q : ℕ} [NeZero q] (m : ZMod q) (d : ℤ) (x : ZMod q) :=
  stdAddChar (m*x)*reciprocalPhase q d x

private theorem dft_twisted {q : ℕ} [NeZero q] (m j : ZMod q) (d : ℤ) :
    ZMod.dft (twisted m d) j = completeKloosterman q (m-j) d := by
  simp only [ZMod.dft_apply,smul_eq_mul,twisted,completeKloosterman]
  apply sum_congr rfl
  intro x hx
  rw [←mul_assoc,←map_add_eq_mul]
  congr 2
  ring

theorem incomplete_twisted {q : ℕ} [NeZero q] (m : ZMod q) (d A : ℤ) (L : ℕ) (hL : L ≤ q) :
    ‖∑ j ∈ range L,twisted m d ((A:ZMod q)+(j:ZMod q))‖ ≤
      (3+2*Real.log q)*(q.divisors.card:ℝ)*Real.sqrt (q.gcd d.natAbs)*Real.sqrt q := by
  have hf (x : ZMod q) : twisted m d x = (q:ℂ)⁻¹*
      ∑ j : ZMod q,stdAddChar (j*x)*completeKloosterman q (m-j) d := by
    have h := congrFun (ZMod.dft.symm_apply_apply (twisted m d)) x
    simpa only [ZMod.invDFT_apply,smul_eq_mul,dft_twisted] using h.symm
  let B := (q.divisors.card:ℝ)*Real.sqrt (q.gcd d.natAbs)*Real.sqrt q
  have hb (j : ZMod q) : ‖completeKloosterman q (m-j) d‖ ≤ B := by
    apply (completeKloosterman_weil_zmod q (m-j) d).trans
    have hd : q.gcd ((m-j).val.gcd d.natAbs) ∣ q.gcd d.natAbs :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
    have he := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (NeZero.pos q)) hd
    dsimp [B]
    gcongr
  have heq : (∑ j ∈ range L,twisted m d ((A:ZMod q)+(j:ZMod q))) =
      (q:ℂ)⁻¹*∑ i : ZMod q,intervalFourier q A L i * completeKloosterman q (m-i) d := by
    simp_rw [hf]
    rw [← mul_sum,sum_comm]
    simp_rw [← sum_mul]
    rfl
  rw [heq,norm_mul,norm_inv,Complex.norm_natCast]
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hB : 0 ≤ B := by positivity
  calc
    _ ≤ (q:ℝ)⁻¹*∑ i : ZMod q,‖intervalFourier q A L i‖*B := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_sum_le _ _).trans
      exact sum_le_sum fun i _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)
    _ = (q:ℝ)⁻¹*(∑ i : ZMod q,‖intervalFourier q A L i‖)*B := by rw [← sum_mul]; ring
    _ ≤ (q:ℝ)⁻¹*((q:ℝ)*(3+2*Real.log q))*B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (intervalFourier_lone A L hL) (by positivity)) hB
    _ = _ := by rw [←mul_assoc (q:ℝ)⁻¹,inv_mul_cancel₀ hq.ne',one_mul]; dsimp [B]; ring

theorem incomplete_linear_gate {q : ℕ} [NeZero q] (m t : ZMod q) (d A : ℤ) (L : ℕ) (hL : L ≤ q) :
    ‖∑ j ∈ range L,if m*((A:ZMod q)+(j:ZMod q))=t then
      reciprocalPhase q d ((A:ZMod q)+(j:ZMod q)) else 0‖ ≤
      (3+2*Real.log q)*(q.divisors.card:ℝ)*Real.sqrt (q.gcd d.natAbs)*Real.sqrt q := by
  let x := fun j : ℕ => (A:ZMod q)+(j:ZMod q)
  let K := (3+2*Real.log q)*(q.divisors.card:ℝ)*Real.sqrt (q.gcd d.natAbs)*Real.sqrt q
  have hc (z : ZMod q) : ∑ h : ZMod q,stdAddChar (z*h) = if z=0 then (q:ℂ) else 0 := by
    split_ifs with h
    · simp [h,ZMod.card]
    · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar q h)
  have hc' : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hf (j : ℕ) : (if m*x j=t then reciprocalPhase q d (x j) else 0) =
      (q:ℂ)⁻¹*∑ h : ZMod q,stdAddChar (-t*h)*twisted (m*h) d (x j) := by
    have he : (∑ h : ZMod q,stdAddChar (-t*h)*twisted (m*h) d (x j)) =
        (∑ h : ZMod q,stdAddChar ((m*x j-t)*h))*reciprocalPhase q d (x j) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro h hh
      rw [twisted,← mul_assoc,← map_add_eq_mul]
      congr 2
      ring
    rw [he,hc]
    by_cases h : m*x j=t
    · rw [if_pos h,if_pos (sub_eq_zero.mpr h),← mul_assoc,inv_mul_cancel₀ hc',one_mul]
    · rw [if_neg h,if_neg (mt sub_eq_zero.mp h),zero_mul,mul_zero]
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  change ‖∑ j ∈ range L,if m*x j=t then reciprocalPhase q d (x j) else 0‖ ≤ K
  simp_rw [hf]
  rw [← mul_sum,sum_comm]
  simp_rw [← mul_sum]
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (q:ℝ)⁻¹*(∑ _h : ZMod q,K) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro h hh
      rw [norm_mul,stdAddChar_norm,one_mul]
      exact incomplete_twisted (m*h) d A L hL
    _ = K := by simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]; field_simp

theorem lifted_congruence {c D : ℕ} [NeZero c] (hD : D ∣ c) (z : ℤ) :
    ((c/D:ℕ):ZMod c)*(z:ZMod c)=0 ↔ (D:ℤ) ∣ z := by
  have hprod : (c/D)*D=c := Nat.div_mul_cancel hD
  have hz : ((c/D:ℕ):ℤ) ≠ 0 := by
    exact_mod_cast (show c/D ≠ 0 from fun h => NeZero.ne c (by simpa only [h,zero_mul] using hprod.symm))
  rw [← Int.cast_natCast (R:=ZMod c),← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have he : ((c/D:ℕ):ℤ)*(D:ℤ)=c := by exact_mod_cast hprod
  rw [← he,mul_dvd_mul_iff_left hz]

end
end B33WeilCompletion

end

section

namespace B33RowCoprimeCompletion

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta
open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem coprime_indicator {N : ℕ} (hN : N ≠ 0) (p : ℕ) :
    (∑ d ∈ N.divisors, if d ∣ p then (moebius d:ℂ) else 0) =
      if p.Coprime N then 1 else 0 := by
  classical
  have hG : p.gcd N ≠ 0 := Nat.gcd_ne_zero_right hN
  rw [← sum_filter, show N.divisors.filter (fun d => d ∣ p) = (p.gcd N).divisors by
    ext d
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hN,hG,and_comm]]
  have hsum := congrArg (fun f : ArithmeticFunction ℂ => f (p.gcd N))
    (coe_moebius_mul_coe_zeta (R := ℂ))
  rw [coe_mul_zeta_apply] at hsum
  simp only [intCoe_apply] at hsum
  rw [hsum, ArithmeticFunction.one_apply]

theorem multiples_interval {A B d : ℕ} {R : Type*} [AddCommMonoid R]
    (hA : 0 < A) (hB : 0 < B) (hd : 0 < d) (F : ℕ → R) :
    (∑ p ∈ (Ico A B).filter (fun p => d ∣ p), F p) =
      ∑ j ∈ Ico ((A-1)/d+1) ((B-1)/d+1),F (d*j) := by
  classical
  let l := (A-1)/d+1
  let u := (B-1)/d+1
  have hRange (j : ℕ) : d*j ∈ Ico A B ↔ j ∈ Ico l u := by
    simp only [mem_Ico,l,u]
    rw [show (A-1)/d+1 ≤ j ↔ (A-1)/d < j by omega,
      show j < (B-1)/d+1 ↔ j ≤ (B-1)/d by omega,
      Nat.div_lt_iff_lt_mul hd,Nat.le_div_iff_mul_le hd,Nat.mul_comm j d]
    omega
  apply sum_nbij' (fun p => p/d) (fun j => d*j)
  · intro p hp
    have hp' := mem_filter.mp hp
    exact (hRange _).mp (by simpa only [Nat.mul_div_cancel' hp'.2] using hp'.1)
  · intro j hj
    exact mem_filter.mpr ⟨(hRange _).mpr hj,dvd_mul_right _ _⟩
  · intro p hp
    exact Nat.mul_div_cancel' (mem_filter.mp hp).2
  · intro j _
    exact Nat.mul_div_cancel_left j hd
  · intro p hp
    rw [Nat.mul_div_cancel' (mem_filter.mp hp).2]

theorem coprime_interval {A B N : ℕ} (hA : 0 < A) (hB : 0 < B) (hN : 0 < N)
    (F : ℕ → ℂ) :
    (∑ p ∈ Ico A B, if p.Coprime N then F p else 0) =
      ∑ d ∈ N.divisors, (moebius d:ℂ)*(∑ j ∈ Ico ((A-1)/d+1) ((B-1)/d+1),F (d*j)) := by
  classical
  calc
    _ = ∑ p ∈ Ico A B,(∑ d ∈ N.divisors, if d ∣ p then (moebius d:ℂ) else 0)*F p := by
      simp_rw [coprime_indicator hN.ne', ite_mul, one_mul, zero_mul]
    _ = ∑ d ∈ N.divisors,∑ p ∈ Ico A B,if d ∣ p then (moebius d:ℂ)*F p else 0 := by
      simp_rw [sum_mul,ite_mul,zero_mul]
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter, ← mul_sum, multiples_interval hA hB (Nat.pos_of_mem_divisors hd)]

theorem rescale_nonunit {c : ℕ} [NeZero c] (H : ℤ) (d j : ℕ) (hd : ¬d.Coprime c) :
    reciprocalPhase c H ((d*j:ℕ):ZMod c)=0 := by
  simp only [Nat.cast_mul, reciprocalPhase, IsUnit.mul_iff,
    ZMod.isUnit_iff_coprime, hd, false_and, ite_false]

theorem rescale_unit {c : ℕ} [NeZero c] (H : ℤ) (d v j : ℕ)
    (h : (d:ZMod c)*(v:ZMod c)=1) :
    reciprocalPhase c H ((d*j:ℕ):ZMod c) =
      reciprocalPhase c (H*v) (j:ZMod c) := by
  have hd := IsUnit.of_mul_eq_one (v:ZMod c) h
  have hunit : IsUnit ((d:ZMod c)*(j:ZMod c)) ↔ IsUnit (j:ZMod c) := by
    rw [IsUnit.mul_iff, and_iff_right hd]
  simp only [Nat.cast_mul,reciprocalPhase,hunit]
  split_ifs with hj
  swap
  · rfl
  have hjInv := ZMod.mul_inv_of_unit (j:ZMod c) hj
  have hinv : ((d:ZMod c)*(j:ZMod c))*((v:ZMod c)*(j:ZMod c)⁻¹)=1 := by
    calc
      _ = ((d:ZMod c)*(v:ZMod c))*((j:ZMod c)*(j:ZMod c)⁻¹) := by ring
      _ = _ := by rw [h,hjInv,one_mul]
  rw [ZMod.inv_eq_of_mul_eq_one _ _ _ hinv,Int.cast_mul,Int.cast_natCast,mul_assoc]

end B33RowCoprimeCompletion

end

section

namespace B33DivisorMoment
open Finset ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.zeta
noncomputable section

lemma square_le_sigma_convolution_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (k + 1) ^ 2 ≤ (sigma 0 * sigma 0) (p ^ k) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => sigma 0 a * sigma 0 b),
    Nat.sum_divisors_prime_pow hp]
  calc
    (k + 1) ^ 2 = ∑ i ∈ range (k + 1), (k + 1) := by simp [pow_two]
    _ ≤ ∑ i ∈ range (k + 1), sigma 0 (p ^ i) * sigma 0 (p ^ k / p ^ i) := by
      apply sum_le_sum
      intro i hi
      have hik : i ≤ k := by simpa using hi
      rw [Nat.pow_div hik hp.pos,
        sigma_zero_apply_prime_pow hp, sigma_zero_apply_prime_pow hp]
      have hsub : i + (k - i) = k := Nat.add_sub_of_le hik
      nlinarith

lemma real_harmonic_eq_sum (N : ℕ) :
    (harmonic N : ℝ) = ∑ n ∈ Ioc 0 N, (n : ℝ)⁻¹ := by
  have hset : Ioc 0 N = Icc 1 N := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  simp [hset, harmonic_eq_sum_Icc]

lemma real_harmonic_nonneg (N : ℕ) : 0 ≤ (harmonic N : ℝ) := by
  rw [real_harmonic_eq_sum]
  positivity

lemma real_harmonic_mono {M N : ℕ} (h : M ≤ N) :
    (harmonic M : ℝ) ≤ (harmonic N : ℝ) := by
  rw [real_harmonic_eq_sum, real_harmonic_eq_sum]
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right h)
    (fun _ _ _ => by positivity)

theorem sum_zeta_pow_le_harmonic (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (ζ ^ (k + 1)) n : ℕ) ≤
      (N : ℝ) * (harmonic N : ℝ) ^ k := by
  induction k generalizing N with
  | zero =>
    rw [Nat.zero_add, pow_one, sum_Ioc_zeta, pow_zero, mul_one]
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ',
      sum_Ioc_mul_eq_sum_sum]
    simp only [Nat.cast_sum, Nat.cast_mul]
    calc
      ∑ n ∈ Ioc 0 N, (ζ n : ℝ) *
          (∑ m ∈ Ioc 0 (N / n), ((ζ ^ (k + 1)) m : ℝ))
        ≤ ∑ n ∈ Ioc 0 N, ((N : ℝ) / n) * (harmonic N : ℝ) ^ k := by
          apply sum_le_sum
          intro n hn
          have hn0 : n ≠ 0 := (mem_Ioc.mp hn).1.ne'
          rw [zeta_apply_ne hn0, Nat.cast_one, one_mul]
          have hi := ih (N / n)
          simp only [Nat.cast_sum] at hi
          exact hi.trans (mul_le_mul Nat.cast_div_le
            (pow_le_pow_left₀ (real_harmonic_nonneg _) (real_harmonic_mono (Nat.div_le_self N n)) k)
            (pow_nonneg (real_harmonic_nonneg _) _) (by positivity))
      _ = (N : ℝ) * (harmonic N : ℝ) ^ (k + 1) := by
        simp_rw [div_eq_mul_inv, mul_assoc]
        rw [← mul_sum, ← sum_mul, ← real_harmonic_eq_sum, pow_succ]
        ring

private theorem divisor_power_bound_step (j k : ℕ) {p : ℕ} (hp : p.Prime)
    (h : ∀ a : ℕ, (a+1)^j≤(ζ^k) (p^a)) (a : ℕ) :
    (a+1)^(j+1)≤(ζ^(2*k)) (p^a) := by
  rw [Nat.mul_comm 2 k,pow_mul,pow_two,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun b c ↦ (ζ^k) b * (ζ^k) c),Nat.sum_divisors_prime_pow hp]
  calc
    _ = ∑ _i∈range (a+1),(a+1)^j := by
      rw [sum_const,card_range,nsmul_eq_mul,pow_succ,Nat.mul_comm]
      rfl
    _ ≤ _ := by
      refine sum_le_sum fun i hi ↦ ?_
      have hia : i≤a := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hi' : a+1≤(i+1)*(a-i+1) := by
        have ha := Nat.add_sub_of_le hia
        nlinarith only [ha,Nat.zero_le (i*(a-i))]
      rw [Nat.pow_div hia hp.pos]
      exact ((Nat.pow_le_pow_left hi' j).trans_eq (mul_pow ..)).trans
        (Nat.mul_le_mul (h i) (h (a-i)))

private theorem divisor_fourth_majorant_prime_power {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a+1)^4≤(ζ^16) (p^a) := by
  have h2 (b : ℕ) : (b+1)^2≤(ζ^4) (p^b) := by
    have hs : sigma 0 = ζ*ζ := by rw [←zeta_mul_pow_eq_sigma,pow_zero_eq_zeta]
    have he : (sigma 0)*(sigma 0) = ζ^4 := by rw [hs]; ring
    exact he ▸ square_le_sigma_convolution_prime_pow hp b
  exact divisor_power_bound_step 3 8 hp (divisor_power_bound_step 2 4 hp h2) a

theorem card_divisors_fourth_le_zeta_sixteen (n : ℕ) :
    n.divisors.card^4≤(ζ^16) n := by
  by_cases hn : n=0
  · simp [hn]
  have hM : IsMultiplicative (ζ^16 : ArithmeticFunction ℕ) := isMultiplicative_zeta.pow
  rw [Nat.card_divisors hn,←prod_pow,hM.multiplicative_factorization (ζ^16) hn]
  change _ ≤ ∏ p∈n.factorization.support, (ζ^16) (p^n.factorization p)
  rw [Nat.support_factorization]
  exact prod_le_prod fun _ hp ↦ divisor_fourth_majorant_prime_power (Nat.prime_of_mem_primeFactors hp) _

theorem sum_divisor_fourth_power_le (T : ℕ) :
    (∑ n∈Ioc 0 T,(n.divisors.card:ℝ)^4) ≤ (T:ℝ)*(harmonic T:ℝ)^15 := by
  calc
    _ ≤ ∑ n∈Ioc 0 T,(((ζ^16 : ArithmeticFunction ℕ) n:ℕ):ℝ) :=
      sum_le_sum fun n _ ↦ by exact_mod_cast card_divisors_fourth_le_zeta_sixteen n
    _ ≤ _ := by
      simpa only [Nat.cast_sum] using sum_zeta_pow_le_harmonic 15 T

private theorem divisor_sixth_majorant_prime_power {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a+1)^6≤(ζ^64) (p^a) := by
  have h5 := divisor_power_bound_step 4 16 hp (divisor_fourth_majorant_prime_power hp)
  exact divisor_power_bound_step 5 32 hp h5 a

theorem sum_divisor_second_power_le (T : ℕ) :
    (∑ n∈Ioc 0 T,(n.divisors.card:ℝ)^2) ≤ (T:ℝ)*(harmonic T:ℝ)^3 := by
  have hsig : sigma 0 = ζ*ζ := by rw [←zeta_mul_pow_eq_sigma,pow_zero_eq_zeta]
  have hpow : sigma 0 * sigma 0 = ζ^4 := by rw [hsig]; ring
  have majorant (n : ℕ) : n.divisors.card^2 ≤ (ζ^4) n := by
    by_cases hn : n=0
    · simp [hn]
    have hM : IsMultiplicative (ζ^4 : ArithmeticFunction ℕ) := isMultiplicative_zeta.pow
    rw [Nat.card_divisors hn,←prod_pow,hM.multiplicative_factorization (ζ^4) hn]
    change _ ≤ ∏ p∈n.factorization.support, (ζ^4) (p^n.factorization p)
    rw [Nat.support_factorization]
    exact prod_le_prod fun p hp ↦ hpow ▸
      square_le_sigma_convolution_prime_pow (Nat.prime_of_mem_primeFactors hp) (n.factorization p)
  calc
    _ ≤ ∑ n∈Ioc 0 T,(((ζ^4 : ArithmeticFunction ℕ) n:ℕ):ℝ) :=
      sum_le_sum fun n _ ↦ by exact_mod_cast majorant n
    _ ≤ _ := by
      simpa only [Nat.cast_sum] using sum_zeta_pow_le_harmonic 3 T

theorem sum_divisor_sixth_power_le (T : ℕ) :
    (∑ n∈Ioc 0 T,(n.divisors.card:ℝ)^6) ≤ (T:ℝ)*(harmonic T:ℝ)^63 := by
  have majorant (n : ℕ) : n.divisors.card^6 ≤ (ζ^64) n := by
    by_cases hn : n=0
    · simp [hn]
    have hM : IsMultiplicative (ζ^64 : ArithmeticFunction ℕ) := isMultiplicative_zeta.pow
    rw [Nat.card_divisors hn,←prod_pow,hM.multiplicative_factorization (ζ^64) hn]
    change _ ≤ ∏ p∈n.factorization.support, (ζ^64) (p^n.factorization p)
    rw [Nat.support_factorization]
    exact prod_le_prod fun _ hp ↦ divisor_sixth_majorant_prime_power (Nat.prime_of_mem_primeFactors hp) _
  calc
    _ ≤ ∑ n∈Ioc 0 T,(((ζ^64 : ArithmeticFunction ℕ) n:ℕ):ℝ) :=
      sum_le_sum fun n _ ↦ by exact_mod_cast majorant n
    _ ≤ _ := by
      simpa only [Nat.cast_sum] using sum_zeta_pow_le_harmonic 63 T

end
end B33DivisorMoment

end

section

namespace B33TagCounting

open Finset

theorem gcd_lcm_sqrt_factor {N e g : ℕ} (hN : 0 < N) :
    Real.sqrt ((N.gcd (e.lcm g):ℕ):ℝ) ≤ (N.gcd e:ℝ)*(N.gcd g:ℝ) := by
  have hp := Nat.gcd_pos_of_pos_left (e.lcm g) hN
  have h₀ : N.gcd (e.lcm g) ∣ N.gcd (e*g) := Nat.dvd_gcd
    (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.lcm_dvd_mul _ _))
  have h₁ : N.gcd (e*g) ∣ (N.gcd e)*(N.gcd g) := gcd_mul_dvd_mul_gcd _ _ _
  have hpos : 0 < (N.gcd e)*(N.gcd g) :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hN) (Nat.gcd_pos_of_pos_left _ hN)
  exact (Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hp))).trans
    (by exact_mod_cast Nat.le_of_dvd hpos (h₀.trans h₁))

private theorem multiples_totient (U d : ℕ) (hd : 0 < d) :
    (∑ e ∈ (Icc 1 U).filter (fun e => d ∣ e), (d.totient:ℝ)/e) ≤ (harmonic U:ℝ) := by
  have he : Icc 1 U = Ico 1 (U+1) := by ext e; simp
  rw [he, B33RowCoprimeCompletion.multiples_interval (by omega) (by omega) hd]
  simp only [Nat.sub_self,Nat.zero_div,Nat.zero_add,Nat.add_sub_cancel]
  have hs : Ico 1 (U/d+1) ⊆ Ioc 0 U := by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_Ico.mp hj
    have hjU := (Nat.lt_succ_iff.mp h2).trans (Nat.div_le_self U d)
    exact mem_Ioc.mpr ⟨h1,hjU⟩
  rw [B33DivisorMoment.real_harmonic_eq_sum]
  apply (sum_le_sum (g := fun j : ℕ => (j:ℝ)⁻¹) ?_).trans
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  intro j hj
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hj' : (0:ℝ) < j := by exact_mod_cast (mem_Ico.mp hj).1
  calc
    _ ≤ (d:ℝ)/((d*j:ℕ):ℝ) := div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.totient_le d) (by positivity)
    _ = _ := by push_cast; field_simp

theorem gcd_harmonic {N : ℕ} (hN : 0 < N) (U : ℕ) :
    (∑ e ∈ Icc 1 U, (e.gcd N:ℝ)/e) ≤ (N.divisors.card:ℝ)*(harmonic U:ℝ) := by
  classical
  calc
    _ = ∑ e ∈ Icc 1 U, ∑ d ∈ N.divisors, if d ∣ e then (d.totient:ℝ)/e else 0 := by
      apply sum_congr rfl
      intro e _
      rw [← sum_filter, ← sum_div]
      have hf : N.divisors.filter (fun d => d ∣ e) = (e.gcd N).divisors := by
        ext d
        simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hN.ne',
          (Nat.gcd_pos_of_pos_right e hN).ne',and_comm]
      rw [hf]
      exact congrArg (fun x : ℝ => x/e) (by exact_mod_cast (Nat.sum_totient (e.gcd N)).symm)
    _ ≤ ∑ _d ∈ N.divisors,(harmonic U:ℝ) := by
      rw [sum_comm]
      apply sum_le_sum
      intro d hd
      rw [← sum_filter]
      exact multiples_totient U d (Nat.pos_of_mem_divisors hd)
    _ = _ := by simp

theorem small_product_gcd {N : ℕ} (hN : 0 < N) (U Y : ℕ) :
    (∑ e ∈ Icc 1 U,∑ d ∈ Icc 1 U,if d*e ≤ Y then (e.gcd N:ℝ) else 0) ≤
      (Y:ℝ)*((N.divisors.card:ℝ)*(harmonic U:ℝ)) := by
  classical
  calc
    _ ≤ ∑ e ∈ Icc 1 U, (Y:ℝ)*((e.gcd N:ℝ)/e) := by
      apply sum_le_sum
      intro e he
      have he' := (mem_Icc.mp he).1
      have hs : (Icc 1 U).filter (fun d => d*e ≤ Y) ⊆ Icc 1 (Y/e) := by
        intro d hd
        obtain ⟨hd₁,hd₂⟩ := mem_filter.mp hd
        exact mem_Icc.mpr ⟨(mem_Icc.mp hd₁).1,(Nat.le_div_iff_mul_le he').mpr hd₂⟩
      have hcard : (((Icc 1 U).filter (fun d => d*e ≤ Y)).card:ℝ) ≤ (Y:ℝ)/e :=
        (by exact_mod_cast (card_le_card hs).trans (by simp : (Icc 1 (Y/e)).card ≤ Y/e) :
          (((Icc 1 U).filter (fun d => d*e ≤ Y)).card:ℝ) ≤ ((Y/e:ℕ):ℝ)).trans Nat.cast_div_le
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
    _ = (Y:ℝ)*(∑ e ∈ Icc 1 U, (e.gcd N:ℝ)/e) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (gcd_harmonic hN U) (by positivity)

end B33TagCounting

end

section

open Finset ArithmeticFunction
open scoped BigOperators

namespace B33Kernel

noncomputable def density (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun g => if g ∣ n then (g : ℝ) else 0, by simp⟩

noncomputable def ramanujan (n : ℕ) : ArithmeticFunction ℝ :=
  (moebius : ArithmeticFunction ℝ) * density n

theorem ramanujan_divisor_sum (n g : ℕ) :
    ∑ r ∈ g.divisors, ramanujan n r = if g ∣ n then (g : ℝ) else 0 := by
  have h : ((zeta : ArithmeticFunction ℝ) * ramanujan n) = density n := by
    unfold ramanujan
    rw [← mul_assoc, coe_zeta_mul_coe_moebius, one_mul]
  have he := congrArg (fun f : ArithmeticFunction ℝ => f g) h
  rw [coe_zeta_mul_apply] at he
  exact he

theorem ramanujan_eq (n r : ℕ) :
    ramanujan n r = ∑ d ∈ r.divisors,
      if d ∣ n then (d : ℝ) * (moebius (r / d) : ℝ) else 0 := by
  rw [ramanujan, ArithmeticFunction.mul_apply]
  change (∑ x ∈ r.divisorsAntidiagonal,
      (moebius x.1 : ℝ) * density n x.2) = _
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => (moebius a : ℝ) * density n b)]
  apply sum_congr rfl
  intro d hd
  simp only [density, ArithmeticFunction.coe_mk]
  split_ifs <;> ring

theorem moebius_abs_le (d : ℕ) : |(moebius d : ℝ)| ≤ 1 := by
  have h := ArithmeticFunction.abs_moebius_le_one (n := d)
  have h' : ((|moebius d| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h
  simpa only [Int.cast_abs, Int.cast_one] using h'

theorem ramanujan_abs_le (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    |ramanujan n r| ≤ ∑ d ∈ (Nat.gcd r n).divisors, (d : ℝ) := by
  rw [ramanujan_eq]
  have hs : r.divisors.filter (fun d => d ∣ n) = (Nat.gcd r n).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdr, _⟩, hdn⟩
      exact ⟨⟨hdr, hdn⟩, (Nat.gcd_pos_of_pos_left n hr).ne'⟩
    · rintro ⟨⟨hdr, hdn⟩, _⟩
      exact ⟨⟨hdr, hr.ne'⟩, hdn⟩
  rw [← sum_filter, hs]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d hd
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  exact (mul_le_mul_of_nonneg_left (moebius_abs_le _) (Nat.cast_nonneg d)).trans_eq
    (mul_one _)

theorem inv_sq_step (x : ℝ) (hx : 1 ≤ x) :
    1 / (x + 1)^2 ≤ 1/x - 1/(x+1) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  rw [div_sub_div _ _ hx0.ne' hx1.ne']
  have he : 1 * (x+1) - x*1 = (1:ℝ) := by ring
  rw [he]
  apply (div_le_div_iff₀ (pow_pos hx1 2) (mul_pos hx0 hx1)).mpr
  nlinarith

theorem inv_sq_tail (K Y : ℕ) (hK : 0 < K) :
    ∑ j ∈ Ioc K Y, 1/(j:ℝ)^2 ≤ 1/(K:ℝ) := by
  by_cases hKY : K ≤ Y
  · have aux : ∀ M, K ≤ M →
        ∑ j ∈ Ioc K M, 1/(j:ℝ)^2 ≤ 1/(K:ℝ)-1/(M:ℝ) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M hM ih =>
        rw [sum_Ioc_succ_top hM]
        have hMr : (1:ℝ) ≤ M := by exact_mod_cast (hK.trans_le hM)
        have hs := inv_sq_step (M:ℝ) hMr
        push_cast
        linarith
    exact (aux Y hKY).trans (sub_le_self _ (by positivity))
  · rw [Ioc_eq_empty_of_le (by omega : Y ≤ K), sum_empty]
    positivity

theorem inv_sq_initial (Y : ℕ) :
    ∑ j ∈ Icc 1 Y, 1/(j:ℝ)^2 ≤ 2 := by
  by_cases hY : 1 ≤ Y
  · have hs : Icc 1 Y = insert 1 (Ioc 1 Y) := by
      ext j
      simp only [mem_Icc, mem_insert, mem_Ioc]
      omega
    rw [hs, sum_insert (by simp)]
    have ht := inv_sq_tail 1 Y (by omega)
    norm_num at ht ⊢
    linarith
  · rw [Icc_eq_empty_of_lt (by omega : Y < 1), sum_empty]
    norm_num

theorem multiples_change (d R Y : ℕ) (hd : 0 < d) :
    ∑ q ∈ (Ioc R Y).filter (fun q => d ∣ q), (d:ℝ)/(q:ℝ)^2 =
      (1/(d:ℝ)) * ∑ k ∈ ((Ioc R Y).filter (fun q => d ∣ q)).image
        (fun q => q/d), 1/(k:ℝ)^2 := by
  have hdr : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hi : Set.InjOn (fun q => q/d)
      (((Ioc R Y).filter (fun q => d ∣ q) : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    dsimp only at hab
    rw [← Nat.div_mul_cancel ha', ← Nat.div_mul_cancel hb', hab]
  rw [sum_image hi, mul_sum]
  apply sum_congr rfl
  intro q hq
  have hdq := (mem_filter.mp hq).2
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le R) (mem_Ioc.mp (mem_filter.mp hq).1).1
  have hqr : (q:ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
  rw [Nat.cast_div hdq hdr]
  field_simp

theorem multiples_tail (d R Y : ℕ) (hd : 0 < d) (hR : 0 < R) :
    ∑ q ∈ (Ioc R Y).filter (fun q => d ∣ q), (d:ℝ)/(q:ℝ)^2 ≤ 2/(R:ℝ) := by
  rw [multiples_change d R Y hd]
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have hRr : (0:ℝ) < R := by exact_mod_cast hR
  have hi : ((Ioc R Y).filter (fun q => d ∣ q)).image (fun q => q/d) ⊆
      Ioc (R/d) (Y/d) := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hk
    obtain ⟨hq, hdq⟩ := mem_filter.mp hq
    obtain ⟨hRq, hqY⟩ := mem_Ioc.mp hq
    refine mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hqY⟩
    rw [Nat.div_lt_iff_lt_mul hd, Nat.div_mul_cancel hdq]
    exact hRq
  have hs : (∑ k ∈ ((Ioc R Y).filter (fun q => d ∣ q)).image (fun q => q/d),
      1/(k:ℝ)^2) ≤ ∑ k ∈ Ioc (R/d) (Y/d), 1/(k:ℝ)^2 :=
    sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity)
  by_cases hdR : d ≤ R
  · have hK : 0 < R/d := Nat.div_pos hdR hd
    have hKr : (0:ℝ) < (R/d:ℕ) := by exact_mod_cast hK
    have hrem := Nat.mod_lt R hd
    have heuc := Nat.mod_add_div R d
    have hsize : R ≤ 2 * (d * (R/d)) := by nlinarith
    have hsizer : (R:ℝ) ≤ 2*((d:ℝ)*(R/d:ℕ)) := by exact_mod_cast hsize
    calc
      _ ≤ (1/(d:ℝ))*(1/(R/d:ℕ)) := by
        exact mul_le_mul_of_nonneg_left (hs.trans (inv_sq_tail _ _ hK)) (by positivity)
      _ = 1/((d:ℝ)*(R/d:ℕ)) := by field_simp
      _ ≤ 2/(R:ℝ) := (div_le_div_iff₀ (mul_pos hdr hKr) hRr).mpr (by simpa using hsizer)
  · have hK : R/d=0 := Nat.div_eq_of_lt (by omega)
    have heq : Ioc (R/d) (Y/d) = Icc 1 (Y/d) := by
      rw [hK]
      ext k
      simp only [mem_Ioc, mem_Icc]
      omega
    rw [heq] at hs
    have hRd : (R:ℝ) ≤ d := by exact_mod_cast (show R ≤ d by omega)
    calc
      _ ≤ (1/(d:ℝ))*2 :=
        mul_le_mul_of_nonneg_left (hs.trans (inv_sq_initial _)) (by positivity)
      _ = 2/(d:ℝ) := by ring
      _ ≤ 2/(R:ℝ) := (div_le_div_iff₀ hdr hRr).mpr (by linarith)

theorem multiples_initial (d Y : ℕ) (hd : 0 < d) :
    ∑ q ∈ (Icc 1 Y).filter (fun q => d ∣ q), (d:ℝ)/(q:ℝ)^2 ≤ 2/(d:ℝ) := by
  have heq : Icc 1 Y = Ioc 0 Y := by
    ext q
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [heq, multiples_change d 0 Y hd]
  have hi : ((Ioc 0 Y).filter (fun q => d ∣ q)).image (fun q => q/d) ⊆ Icc 1 Y := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hk
    obtain ⟨hq, hdq⟩ := mem_filter.mp hq
    obtain ⟨hq0, hqY⟩ := mem_Ioc.mp hq
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq0 hdq) hd,
      (Nat.div_le_self q d).trans hqY⟩
  have hs : (∑ k ∈ ((Ioc 0 Y).filter (fun q => d ∣ q)).image (fun q => q/d),
      1/(k:ℝ)^2) ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity)).trans (inv_sq_initial Y)
  calc
    _ ≤ (1/(d:ℝ))*2 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

theorem ramanujan_majorant (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    |ramanujan n r|/(r:ℝ)^2 ≤
      ∑ d ∈ n.divisors, if d ∣ r then (d:ℝ)/(r:ℝ)^2 else 0 := by
  have hs : (Nat.gcd r n).divisors = n.divisors.filter (fun d => d ∣ r) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdr, hdn⟩, _⟩
      exact ⟨⟨hdn, hn.ne'⟩, hdr⟩
    · rintro ⟨⟨hdn, _⟩, hdr⟩
      exact ⟨⟨hdr, hdn⟩, (Nat.gcd_pos_of_pos_left n hr).ne'⟩
  rw [← sum_filter, ← sum_div, ← hs]
  exact div_le_div_of_nonneg_right (ramanujan_abs_le n r hn hr) (by positivity)

theorem ramanujan_tail (n R Y : ℕ) (hn : 0 < n) (hR : 0 < R) :
    ∑ r ∈ Ioc R Y, |ramanujan n r|/(r:ℝ)^2 ≤
      2*(n.divisors.card:ℝ)/(R:ℝ) := by
  apply (sum_le_sum (fun r hr => ramanujan_majorant n r hn
    (lt_of_le_of_lt (Nat.zero_le R) (mem_Ioc.mp hr).1))).trans
  rw [sum_comm]
  calc
    _ ≤ ∑ d ∈ n.divisors, 2/(R:ℝ) := by
      apply sum_le_sum
      intro d hd
      rw [← sum_filter]
      exact multiples_tail d R Y (Nat.pos_of_mem_divisors hd) hR
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

theorem ramanujan_initial (n Y : ℕ) (hn : 0 < n) :
    ∑ r ∈ Icc 1 Y, |ramanujan n r|/(r:ℝ)^2 ≤ 2*(1+Real.log n) := by
  apply (sum_le_sum (fun r hr => ramanujan_majorant n r hn (mem_Icc.mp hr).1)).trans
  rw [sum_comm]
  have hh : ∑ d ∈ n.divisors, 1/(d:ℝ) ≤ 1+Real.log n := by
    have hs : n.divisors ⊆ Icc 1 n := fun d hd =>
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
    apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    have h := harmonic_le_one_add_log n
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      one_div] using h
  calc
    _ ≤ ∑ d ∈ n.divisors, 2/(d:ℝ) := by
      apply sum_le_sum
      intro d hd
      rw [← sum_filter]
      exact multiples_initial d Y (Nat.pos_of_mem_divisors hd)
    _ = 2 * ∑ d ∈ n.divisors, 1/(d:ℝ) := by rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)

noncomputable def divisorSum (w : ℕ → ℝ) (U r : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 U, if r ∣ d then w d else 0

noncomputable def quadratic (w : ℕ → ℝ) (U n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 U, ∑ e ∈ Icc 1 U,
    w d * w e * (if Nat.gcd d e ∣ n then (Nat.gcd d e : ℝ) else 0)

theorem common_divisor_sum (U n d e : ℕ) (hd : d ∈ Icc 1 U)
    (he : e ∈ Icc 1 U) :
    (∑ r ∈ Icc 1 U, if r ∣ d ∧ r ∣ e then ramanujan n r else 0) =
      if Nat.gcd d e ∣ n then (Nat.gcd d e : ℝ) else 0 := by
  have hg : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e (mem_Icc.mp hd).1
  have hs : (Icc 1 U).filter (fun r => r ∣ d ∧ r ∣ e) = (Nat.gcd d e).divisors := by
    ext r
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨_, hrd, hre⟩
      exact ⟨⟨hrd, hre⟩, hg.ne'⟩
    · rintro ⟨⟨hrd, hre⟩, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hrd (mem_Icc.mp hd).1,
        (Nat.le_of_dvd (mem_Icc.mp hd).1 hrd).trans (mem_Icc.mp hd).2⟩, hrd, hre⟩
  rw [← sum_filter, hs]
  exact ramanujan_divisor_sum n (Nat.gcd d e)

theorem quadratic_diagonalization (w : ℕ → ℝ) (U n : ℕ) :
    quadratic w U n = ∑ r ∈ Icc 1 U, ramanujan n r * (divisorSum w U r)^2 := by
  have hp (r : ℕ) : ramanujan n r * (divisorSum w U r)^2 =
      ∑ d ∈ Icc 1 U, ∑ e ∈ Icc 1 U,
        if r ∣ d ∧ r ∣ e then (w d * w e) * ramanujan n r else 0 := by
    unfold divisorSum
    rw [pow_two, sum_mul_sum, mul_sum]
    apply sum_congr rfl
    intro d hd
    rw [mul_sum]
    apply sum_congr rfl
    intro e he
    by_cases hrd : r ∣ d <;> by_cases hre : r ∣ e <;> simp [hrd, hre] <;> ring
  symm
  simp_rw [hp]
  rw [sum_comm]
  unfold quadratic
  apply sum_congr rfl
  intro d hd
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  calc
    _ = (w d*w e) * ∑ r ∈ Icc 1 U,
        if r ∣ d ∧ r ∣ e then ramanujan n r else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      split_ifs <;> simp
    _ = _ := by rw [common_divisor_sum U n d e hd he]

theorem quadratic_abs_bound (w : ℕ → ℝ) (n U R : ℕ) (hn : 0 < n)
    (hR : 0 < R) (hRU : R ≤ U) (δ H : ℝ)
    (hhead : ∀ r ∈ Icc 1 R, |divisorSum w U r| ≤ δ/(r:ℝ))
    (htail : ∀ r ∈ Ioc R U, |divisorSum w U r| ≤ H/(r:ℝ)) :
    |quadratic w U n| ≤
      2*(1+Real.log n)*δ^2 + 2*(n.divisors.card:ℝ)/(R:ℝ)*H^2 := by
  rw [quadratic_diagonalization]
  have hs : Icc 1 U = Icc 1 R ∪ Ioc R U := by
    ext r
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 R) (Ioc R U) := by
    apply disjoint_left.mpr
    intro r hr hr'
    have := mem_Icc.mp hr
    have := mem_Ioc.mp hr'
    omega
  have hterm (r : ℕ) (K : ℝ) (hb : |divisorSum w U r| ≤ K/(r:ℝ)) :
      |ramanujan n r * (divisorSum w U r)^2| ≤
        (|ramanujan n r|/(r:ℝ)^2)*K^2 := by
    rw [abs_mul, abs_pow]
    calc
      _ ≤ |ramanujan n r| * (K/(r:ℝ))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb 2) (abs_nonneg _)
      _ = _ := by rw [div_pow]; ring
  apply (abs_sum_le_sum_abs _ _).trans
  rw [hs, sum_union hd]
  apply add_le_add
  · calc
      _ ≤ ∑ r ∈ Icc 1 R, (|ramanujan n r|/(r:ℝ)^2)*δ^2 :=
        sum_le_sum (fun r hr => hterm r δ (hhead r hr))
      _ = (∑ r ∈ Icc 1 R, |ramanujan n r|/(r:ℝ)^2)*δ^2 := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (ramanujan_initial n R hn) (sq_nonneg δ)
  · calc
      _ ≤ ∑ r ∈ Ioc R U, (|ramanujan n r|/(r:ℝ)^2)*H^2 :=
        sum_le_sum (fun r hr => hterm r H (htail r hr))
      _ = (∑ r ∈ Ioc R U, |ramanujan n r|/(r:ℝ)^2)*H^2 := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (ramanujan_tail n R U hn hR) (sq_nonneg H)

noncomputable def muWeight (d : ℕ) : ℝ := (moebius d : ℝ)/(d:ℝ)

noncomputable def cofactorMean (r Y : ℕ) : ℝ :=
  ∑ e ∈ (Icc 1 Y).filter (fun e => Nat.Coprime e r), muWeight e

theorem moebius_divisor_sum (U r : ℕ) (hr : 0 < r) :
    divisorSum muWeight U r = ((moebius r:ℝ)/(r:ℝ))*cofactorMean r (U/r) := by
  unfold divisorSum
  rw [← sum_filter]
  have hbij : (∑ d ∈ (Icc 1 U).filter (fun d => r ∣ d), muWeight d) =
      ∑ e ∈ Icc 1 (U/r), muWeight (r*e) := by
    apply sum_nbij' (fun d => d/r) (fun e => r*e)
    · intro d hd
      simp only [mem_filter, mem_Icc] at hd ⊢
      obtain ⟨⟨hd1, hd2⟩, c, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left c hr]
      constructor
      · rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0] at hd1; simp at hd1
        · exact h0
      · exact (Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm]; exact hd2)
    · intro e he
      simp only [mem_filter, mem_Icc] at he ⊢
      obtain ⟨he1, he2⟩ := he
      refine ⟨⟨Nat.mul_pos hr he1, ?_⟩, Dvd.intro e rfl⟩
      have := (Nat.le_div_iff_mul_le hr).mp he2
      rw [mul_comm]; exact this
    · intro d hd
      exact Nat.mul_div_cancel' (mem_filter.mp hd).2
    · intro e _
      exact Nat.mul_div_cancel_left e hr
    · intro d hd
      rw [Nat.mul_div_cancel' (mem_filter.mp hd).2]
  rw [hbij]
  have ht : ∀ e ∈ Icc 1 (U/r), muWeight (r*e) =
      if Nat.Coprime e r then ((moebius r:ℝ)/(r:ℝ))*muWeight e else 0 := by
    intro e he
    unfold muWeight
    split_ifs with hc
    · rw [IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius hc.symm]
      push_cast
      field_simp
    · have hns : ¬Squarefree (r*e) := fun h => hc (Nat.squarefree_mul_iff.mp h).1.symm
      rw [moebius_eq_zero_of_not_squarefree hns]
      simp
  rw [sum_congr rfl ht]
  unfold cofactorMean
  rw [mul_sum, sum_filter]

theorem muWeight_abs_le (d : ℕ) : |muWeight d| ≤ 1/(d:ℝ) := by
  unfold muWeight
  rw [abs_div, abs_of_nonneg (show (0:ℝ) ≤ d from Nat.cast_nonneg d)]
  exact div_le_div_of_nonneg_right (moebius_abs_le d) (Nat.cast_nonneg d)

theorem cofactorMean_abs_le (r Y : ℕ) : |cofactorMean r Y| ≤ 1+Real.log Y := by
  unfold cofactorMean
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ e ∈ (Icc 1 Y).filter (fun e => Nat.Coprime e r), 1/(e:ℝ) :=
      sum_le_sum (fun e _ => muWeight_abs_le e)
    _ ≤ ∑ e ∈ Icc 1 Y, 1/(e:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      have h := harmonic_le_one_add_log Y
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        one_div] using h

theorem moebius_divisor_sum_abs_le (U r : ℕ) (hr : 0 < r) (hU : 0 < U) :
    |divisorSum muWeight U r| ≤ (1+Real.log U)/(r:ℝ) := by
  rw [moebius_divisor_sum U r hr, abs_mul]
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hU' : (0:ℝ) < U := by exact_mod_cast hU
  have hm : |cofactorMean r (U/r)| ≤ 1+Real.log U := by
    by_cases hY : 0 < (U/r:ℕ)
    · apply (cofactorMean_abs_le r (U/r)).trans
      have hY' : (0:ℝ) < (U/r:ℕ) := by exact_mod_cast hY
      have hle : ((U/r:ℕ):ℝ) ≤ U := by exact_mod_cast Nat.div_le_self U r
      linarith [Real.log_le_log hY' hle]
    · have h0 : (U/r:ℕ)=0 := Nat.eq_zero_of_not_pos hY
      rw [h0]
      have he : cofactorMean r 0=0 := by simp [cofactorMean]
      rw [he, abs_zero]
      have hl : 0 ≤ Real.log U := Real.log_nonneg (by exact_mod_cast hU)
      linarith
  have hw : |(moebius r:ℝ)/(r:ℝ)| ≤ 1/(r:ℝ) := muWeight_abs_le r
  calc
    _ ≤ (1/(r:ℝ))*(1+Real.log U) :=
      mul_le_mul hw hm (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem moebius_quadratic_abs_bound (n U R : ℕ) (hn : 0 < n)
    (hR : 0 < R) (hRU : R ≤ U) (δ : ℝ) (hδ : 0 ≤ δ)
    (hm : ∀ r ∈ Icc 1 R, |cofactorMean r (U/r)| ≤ δ) :
    |quadratic muWeight U n| ≤ 2*(1+Real.log n)*δ^2 +
      2*(n.divisors.card:ℝ)/(R:ℝ)*(1+Real.log U)^2 := by
  apply quadratic_abs_bound muWeight n U R hn hR hRU δ (1+Real.log U)
  · intro r hr
    rw [moebius_divisor_sum U r (mem_Icc.mp hr).1, abs_mul]
    calc
      _ ≤ (1/(r:ℝ))*δ := mul_le_mul (muWeight_abs_le r) (hm r hr)
        (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · intro r hr
    exact moebius_divisor_sum_abs_le U r
      (lt_trans hR (mem_Ioc.mp hr).1) (hR.trans_le hRU)

theorem moebius_quadratic_expansion (U n : ℕ) :
    quadratic muWeight U n = ∑ d ∈ Icc 1 U, ∑ e ∈ Icc 1 U,
      if Nat.gcd d e ∣ n then
        ((moebius d:ℝ)*(moebius e:ℝ)*(Nat.gcd d e:ℝ))/((d:ℝ)*(e:ℝ))
      else 0 := by
  unfold quadratic muWeight
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro e he
  have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1).ne'
  have he0 : (e:ℝ) ≠ 0 := by exact_mod_cast (show 0 < e from (mem_Icc.mp he).1).ne'
  split_ifs
  · field_simp
    <;> ring
  · ring

end B33Kernel

end

section

namespace B33ScaleFacts
open Real

theorem floor_ge_half {x : ℝ} (hx : 2 ≤ x) : x/2 ≤ (⌊x⌋₊ : ℝ) := by
  have h := Nat.lt_floor_add_one x
  linarith

theorem floor_sq_div_ge_quarter {x : ℝ} {r : ℕ} (hx : 4 ≤ x)
    (hr : 0 < r) (hrx : (r:ℝ) ≤ x) :
    x/4 ≤ (⌊x^(2:ℕ)⌋₊/r : ℕ) := by
  have hU := Nat.lt_floor_add_one (x^(2:ℕ))
  have hdiv : (⌊x^(2:ℕ)⌋₊:ℝ) < (r:ℝ)*((⌊x^(2:ℕ)⌋₊/r : ℕ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ ⌊x^(2:ℕ)⌋₊ hr
  have hmul : (r:ℝ)*((⌊x^(2:ℕ)⌋₊/r : ℕ)+1) ≤
      x*((⌊x^(2:ℕ)⌋₊/r : ℕ)+1) := mul_le_mul_of_nonneg_right hrx (by positivity)
  by_contra! h
  have hxy : x*(⌊x^(2:ℕ)⌋₊/r : ℕ) < x*(x/4) :=
    mul_lt_mul_of_pos_left h (by linarith)
  nlinarith [sq_nonneg (x-2)]

theorem power_sq {n : ℕ} : ((n:ℝ)^(1/32:ℝ))^2 = (n:ℝ)^(1/16:ℝ) := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

theorem quotient_range {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hrR : r ≤ ⌊(n:ℝ)^(1/32:ℝ)⌋₊)
    (hx : 4 ≤ (n:ℝ)^(1/32:ℝ)) (hg : 4 ≤ (n:ℝ)^(17/800:ℝ)) :
    (r:ℝ) ≤ (n:ℝ)^(1/20:ℝ) ∧
      (n:ℝ)^(1/100:ℝ) ≤ (⌊(n:ℝ)^(1/16:ℝ)⌋₊/r : ℕ) ∧
      ⌊(n:ℝ)^(1/16:ℝ)⌋₊/r ≤ n := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hrf : (r:ℝ) ≤ (⌊(n:ℝ)^(1/32:ℝ)⌋₊:ℝ) := by exact_mod_cast hrR
  have hR : (r:ℝ) ≤ (n:ℝ)^(1/32:ℝ) := hrf.trans (Nat.floor_le (by positivity))
  refine ⟨hR.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)),?_,?_⟩
  · have he : (n:ℝ)^(1/32:ℝ) = (n:ℝ)^(1/100:ℝ)*(n:ℝ)^(17/800:ℝ) := by
      rw [← Real.rpow_add hn0]
      norm_num
    have h4 := mul_le_mul_of_nonneg_left hg
      (Real.rpow_nonneg (Nat.cast_nonneg n) (1/100:ℝ))
    have hq := floor_sq_div_ge_quarter hx (by omega : 0 < r) hR
    rw [power_sq] at hq
    rw [he] at hq
    linarith
  · apply (Nat.div_le_self _ _).trans
    apply Nat.floor_le_of_le
    exact Real.rpow_le_self_of_one_le hn1 (by norm_num)

end B33ScaleFacts

end

section

namespace B33KernelBudget

theorem head_bound (L : ℝ) (A : ℕ) (hL : 2 ≤ L) :
    2*L*(1/L^(A+2))^2 ≤ (1/2:ℝ)/L^A := by
  have hL0 : 0 < L := by linarith
  have hpow : 4 ≤ L^(A+3) := by
    have ha : 1 ≤ L^A := one_le_pow₀ (by linarith)
    have h3 : 4 ≤ L^3 := by nlinarith [sq_nonneg (L-2)]
    rw [pow_add]
    exact h3.trans (le_mul_of_one_le_left (by positivity) ha)
  have hhalf : 2/L^(A+3) ≤ (1/2:ℝ) :=
    (div_le_iff₀ (pow_pos hL0 _)).mpr (by linarith)
  have he : 2*L*(1/L^(A+2))^2 = (2/L^(A+3))/L^A := by
    field_simp
    simp only [pow_add,pow_succ,pow_two]
    ring
  rw [he]
  exact div_le_div_of_nonneg_right hhalf (pow_nonneg hL0.le _)

theorem tail_bound (C L p : ℝ) (A : ℕ) (hL : 0 < L) (hp : 0 < p)
    (hb : 8*C*L^(A+2) ≤ p) :
    4*C/p*L^2 ≤ (1/2:ℝ)/L^A := by
  apply (le_div_iff₀ (pow_pos hL _)).mpr
  have he : (4*C/p*L^2)*L^A = (4*C*L^(A+2))/p := by
    rw [pow_add,pow_two]
    ring
  rw [he]
  exact (div_le_iff₀ hp).mpr (by linarith)

theorem budget (C L p : ℝ) (A : ℕ) (hL : 2 ≤ L) (hp : 0 < p)
    (hb : 8*C*L^(A+2) ≤ p) :
    2*L*(1/L^(A+2))^2 + 4*C/p*L^2 ≤ 1/L^A := by
  have h := add_le_add (head_bound L A hL) (tail_bound C L p A (by linarith) hp hb)
  have he : (1/2:ℝ)/L^A+(1/2:ℝ)/L^A = 1/L^A := by ring
  simpa only [he] using h

end B33KernelBudget

end
