import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open ArithmeticFunction Filter
open Finset hiding tsum_subtype
noncomputable section
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Topology

private def sfU (a p : ℕ) : ℝ := if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2
private def sfC (a : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else ∏ p ∈ n.primeFactors,
    (-1:ℝ)^(n.factorization p - 1) * (sfU a p - 1),by simp⟩
private def sfMu (n : ℕ) := (μ n:ℝ)
private def sfSq : ArithmeticFunction ℝ :=
  ⟨fun n => if Nat.sqrt n ^ 2 = n then sfMu (Nat.sqrt n) else 0,by simp [sfMu]⟩
private def sfB (a : ℕ) := sfC a * sfSq
private def sfL (t : ℕ) := ∏ p ∈ t.primeFactors,
  let x := (p:ℝ)
  let u := (x/(x-1))^2
  u/((1-1/x)*(1+u/x))
private lemma sfCp (a : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sfC a (p^(k+1)) = (-1:ℝ)^k * (sfU a p - 1) := by
  simp [sfC,hp.ne_zero,Nat.primeFactors_pow_succ,hp.primeFactors,hp.factorization_pow]

private lemma sfCm (a : ℕ) : (sfC a).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [sfC],?_⟩
  intro m n hm hn hc
  simp only [sfC,coe_mk,mul_ne_zero hm hn,hm,hn,↓reduceIte,hc.primeFactors_mul,
    prod_union hc.disjoint_primeFactors,Nat.factorization_mul hm hn,Finsupp.add_apply]
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    have he : ¬p ∣ n := by
      intro h
      exact disjoint_left.mp hc.disjoint_primeFactors hp (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp,h,hn⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd he,add_zero]
  · refine prod_congr rfl fun p hp => ?_
    have he : ¬p ∣ m := by
      intro h
      exact disjoint_left.mp hc.symm.disjoint_primeFactors hp (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp,h,hm⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd he,zero_add]

private lemma sfSq_sq (n : ℕ) : sfSq (n^2) = sfMu n := by
  simp [sfSq,sq,Nat.sqrt_eq]
private lemma sfSq_ns (n : ℕ) (h : ¬∃ m : ℕ, n = m^2) : sfSq n = 0 := by
  simp only [sfSq,coe_mk,ite_eq_right (show Nat.sqrt n ^ 2 ≠ n from fun he => h ⟨_,he.symm⟩)]

private lemma sfSqm : sfSq.IsMultiplicative := by
  refine ⟨by simp [sfSq,sfMu],?_⟩
  intro m n h
  by_cases he : ∃ k : ℕ, m*n = k^2
  · obtain ⟨k,hk⟩ := he
    obtain ⟨x,rfl⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (GCDMonoid.gcd m n) by
      change IsUnit (Nat.gcd m n); rw [h.gcd_eq_one];exact isUnit_one) hk
    obtain ⟨y,rfl⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (GCDMonoid.gcd n (x^2)) by
      change IsUnit (Nat.gcd n (x^2));rw [h.symm.gcd_eq_one];exact isUnit_one) ((mul_comm _ _).trans hk)
    have hxy : x.Coprime y := (h.of_dvd_left (dvd_pow_self _ (by norm_num : 2 ≠ 0))).of_dvd_right
      (dvd_pow_self _ (by norm_num : 2 ≠ 0))
    rw [← mul_pow,sfSq_sq,sfSq_sq,sfSq_sq,sfMu,sfMu,sfMu,
      isMultiplicative_moebius.map_mul_of_coprime hxy,Int.cast_mul]
  rw [sfSq_ns _ he]
  by_cases hm : ∃ k : ℕ, m = k^2
  · have hn : ¬ ∃ l : ℕ, n = l^2 := by
      rintro ⟨l,rfl⟩
      obtain ⟨k,rfl⟩ := hm
      exact he ⟨k*l,mul_pow _ _ _ |>.symm⟩
    rw [sfSq_ns _ hn,mul_zero]
  rw [sfSq_ns _ hm,zero_mul]

private lemma sfSqP {p : ℕ} (hp : p.Prime) : sfSq p = 0 := by
  refine sfSq_ns p ?_
  rintro ⟨m,hm⟩
  have h := congrArg (fun n : ℕ => n.factorization p) hm
  simp only [hp.factorization,Nat.factorization_pow,Finsupp.single_eq_same,Finsupp.smul_apply,
    smul_eq_mul] at h
  omega
private lemma sfSqP3 {p : ℕ} (hp : p.Prime) (k : ℕ) : sfSq (p^(k+3)) = 0 := by
  by_cases he : ∃ m : ℕ, p^(k+3) = m^2
  · obtain ⟨m,hm⟩ := he
    have h := congrArg (fun n : ℕ => n.factorization p) hm
    simp only [hp.factorization_pow,Nat.factorization_pow,Finsupp.single_eq_same,Finsupp.smul_apply,
      smul_eq_mul] at h
    have hz : m ≠ 0 := by rintro rfl;simp [hp.ne_zero] at hm
    have hd : p^2 ∣ m := (hp.pow_dvd_iff_le_factorization hz).mpr (by omega)
    have hn : ¬ Squarefree m := fun hs => (Nat.squarefree_iff_prime_squarefree.mp hs p hp)
      (by simpa only [sq] using hd)
    rw [hm,sfSq_sq,sfMu,moebius_eq_zero_of_not_squarefree hn,Int.cast_zero]
  exact sfSq_ns _ he

private lemma sfBm (a : ℕ) : (sfB a).IsMultiplicative := (sfCm a).mul sfSqm
private lemma sfBP (a : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sfB a (p^k) = ∑ i ∈ range (k+1), sfC a (p^(k-i))*sfSq (p^i) := by
  rw [sfB,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal'
    (fun x y => sfC a x * sfSq y),Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i hi => ?_
  have he : p^k / p^i = p^(k-i) := by
    have h : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    exact Nat.pow_div h hp.pos
  rw [he]

private lemma sfBP1 (a : ℕ) {p : ℕ} (hp : p.Prime) : sfB a p = sfU a p - 1 := by
  have h := sfBP a hp 1
  have hu := sfCp a hp 0
  norm_num [sum_range_succ,sfSqm.map_one,sfSqP hp] at h hu
  exact h.trans hu
private lemma sfBP2 (a : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sfB a (p^(k+2)) = sfC a (p^(k+2)) - sfC a (p^k) := by
  rw [sfBP a hp,sum_range_succ',sum_range_succ',sum_range_succ']
  have he : sfSq (p^2) = -1 := by rw [sfSq_sq,sfMu,moebius_apply_prime hp];norm_num
  simp only [sfSqP3 hp,mul_zero,sum_const_zero,Nat.zero_add,pow_one,pow_zero,
    sfSqP hp,sfSqm.map_one,he,Nat.sub_zero,Nat.add_sub_cancel]
  ring
private lemma sfBP3 (a : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sfB a (p^(k+3)) = 0 := by
  rw [sfBP2 a hp (k+1),sfCp a hp (k+2),sfCp a hp k,pow_add]
  ring

private lemma sfTest (u U : ℕ → ℝ) (hn : ∀ n, 0 ≤ u n) (h0 : u 0 = 0)
    (h1 : u 1 = 1) (hm : ∀ {m n : ℕ}, m.Coprime n → u (m*n) = u m*u n)
    (ht : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => u (p^k)))
    (hU : Summable U) (hu : ∀ n, 0 ≤ U n)
    (hb : ∀ p : ℕ, p.Prime → (∑' k : ℕ, u (p^k)) ≤ 1+U p) : Summable u := by
  refine summable_of_sum_range_le hn (c := Real.exp (∑' p, U p)) fun N => ?_
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := u) h1 hm (fun {p} hp => (ht hp).norm) N).2
  have hs' := hasSum_subtype_iff_indicator.mp hs
  calc
    _ = ∑ i ∈ range N, (N.smoothNumbers).indicator u i := by
      refine sum_congr rfl fun i hi => ?_
      by_cases h : i = 0
      · subst i; simp [Set.indicator,h0]
      · exact (Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt
          (Nat.pos_of_ne_zero h) (mem_range.mp hi)) u).symm
    _ ≤ ∏ p ∈ N.primesBelow, ∑' k, u (p^k) :=
      by rw [← hs'.tsum_eq]; exact hs'.summable.sum_le_tsum _ fun i _ => Set.indicator_nonneg (fun i _ => hn i) i
    _ ≤ ∏ p ∈ N.primesBelow, Real.exp (U p) := by
      refine Finset.prod_le_prod₀ (fun i _ => tsum_nonneg fun k => hn (i^k)) ?_
      intro p hp
      have h := (Nat.mem_primesBelow.mp hp).2
      linarith [hb p h,Real.add_one_le_exp (U p)]
    _ ≤ _ := by
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (hU.sum_le_tsum _ fun i _ => hu i)

private lemma sfGeo (a : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => |sfC a (p^(k+1))|/(↑(p^(k+1):ℕ):ℝ))
      (|sfU a p - 1|/(p:ℝ)*(1-1/(p:ℝ))⁻¹) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  refine ((hasSum_geometric_of_lt_one (by positivity : (0:ℝ) ≤ 1/p)
    ((div_lt_one (by linarith)).mpr (by linarith))).mul_left _).congr_fun ?_
  intro k
  rw [sfCp a hp,Nat.cast_pow,pow_succ]
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    div_eq_mul_inv,mul_inv]
  ring

private lemma sfBound (a : ℕ) (ha : 0 < a) {p : ℕ} (hp : p.Prime) :
    |sfU a p - 1| ≤ ((a:ℝ)+8)/p := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (0:ℝ) < p-1 := by linarith
  unfold sfU
  split
  next hd =>
    have hh : (p:ℝ) ≤ a := by exact_mod_cast Nat.le_of_dvd ha hd
    norm_num
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  next =>
    have he : ((p:ℝ)/(p-1))^2-1 = (2*(p:ℝ)-1)/(p-1)^2 := by field_simp;ring
    rw [he,abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg _))]
    apply (div_le_div_of_nonneg_right (show (8:ℝ) ≤ a+8 by simp) (by positivity : (0:ℝ) ≤ p)).trans'
    field_simp
    nlinarith [sq_nonneg ((p:ℝ)-2)]

private lemma sfCS (a : ℕ) (ha : 0 < a) :
    Summable (fun n : ℕ => |sfC a n|/(n:ℝ)) := by
  have ht : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => |sfC a (p^k)|/(↑(p^k:ℕ):ℝ)) :=
    fun {_} hp => (summable_nat_add_iff 1).mp (sfGeo a hp).summable
  refine sfTest _ (fun p => (2*((a:ℝ)+8))*(1/(p:ℝ)^2)) (fun n => by positivity)
    (by simp) (by simp [(sfCm a).map_one]) ?_ ht
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left _)
    (fun p => by positivity) ?_
  · intro m n h
    rw [(sfCm a).map_mul_of_coprime h,Nat.cast_mul,abs_mul,div_mul_div_comm]
  intro p hp
  rw [(ht hp).tsum_eq_zero_add,(sfGeo a hp).tsum_eq,pow_zero,(sfCm a).map_one,
    Nat.cast_one,abs_one,div_one]
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp' : (0:ℝ) < p := by linarith
  have hi : 0 < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one hp').mpr (by linarith))
  gcongr 1 + ?_
  calc
    _ ≤ (((a:ℝ)+8)/p)/p * (1-1/(p:ℝ))⁻¹ := by gcongr;exact sfBound a ha hp
    _ ≤ (((a:ℝ)+8)/p)/p * 2 := by
      gcongr
      rw [inv_le_iff_one_le_mul₀ hi];field_simp;linarith
    _ = _ := by ring

private lemma sfMS : Summable (fun n : ℕ => ‖sfMu n/(n:ℝ)^2‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  intro n
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  by_cases h : μ n = 0
  · simp [sfMu,h]
  rcases moebius_ne_zero_iff_eq_or.mp h with h|h <;> simp [sfMu,h]

private def sfT (a D : ℕ) (p : ℕ × ℕ) : ℝ :=
  if D ∣ p.1*p.2^2 then (sfC a p.1 / (p.1:ℝ))*(sfMu p.2 / (p.2:ℝ)^2) else 0
private def sfR (a D : ℕ) (p : ℕ × ℕ) : ℝ :=
  if D ∣ p.1*p.2 then (sfC a p.1 / (p.1:ℝ))*(sfSq p.2 / (p.2:ℝ)) else 0
private def sfW (a D n : ℕ) : ℝ := if D ∣ n then sfB a n / (n:ℝ) else 0
private def sfZ (a D : ℕ) := ∑' n, sfW a D n

private lemma sfTS (a D : ℕ) (ha : 0 < a) : Summable (sfT a D) := by
  have hc : Summable (fun n : ℕ => ‖sfC a n / (n:ℝ)‖) := by
    simpa only [Real.norm_eq_abs,abs_div,Nat.abs_cast] using sfCS a ha
  refine ((summable_mul_of_summable_norm hc sfMS).indicator {p | D ∣ p.1*p.2^2}).congr fun p => ?_
  simp [Set.indicator,sfT]

private lemma sfRS (a D : ℕ) (ha : 0 < a) : HasSum (sfR a D) (∑' p, sfT a D p) := by
  have h : Function.Injective (fun p : ℕ × ℕ => (p.1,p.2^2)) := by
    rintro ⟨x,y⟩ ⟨w,z⟩ he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext he.1 (Nat.pow_left_injective (by decide : 2 ≠ 0) he.2)
  apply (h.hasSum_iff ?_).mp
  · refine (sfTS a D ha).hasSum.congr_fun fun p => ?_
    simp [Function.comp,sfR,sfT,sfSq_sq]
  rintro ⟨x,y⟩ hn
  have hy : ¬∃ m : ℕ, y = m^2 := by
    rintro ⟨m,rfl⟩
    exact hn ⟨(x,m),rfl⟩
  simp [sfR,sfSq_ns y hy]

private lemma sfWS (a D : ℕ) (ha : 0 < a) : HasSum (sfW a D) (∑' p, sfT a D p) := by
  refine ((sfRS a D ha).tsum_fiberwise (fun p : ℕ × ℕ => p.1*p.2)).congr_fun ?_
  intro n
  rw [tsum_subtype]
  by_cases hz : n = 0
  · subst n
    simp only [sfW,ArithmeticFunction.map_zero,zero_div,ite_self]
    refine Eq.trans (show (0:ℝ) = ∑' _p : ℕ × ℕ, (0:ℝ) by simp) ?_
    apply tsum_congr
    rintro ⟨d,k⟩
    by_cases h : d = 0 ∨ k = 0
    · rcases h with rfl | rfl <;> simp [Set.indicator,sfR]
    · simp [Set.indicator,mul_eq_zero,h]
  rw [tsum_eq_sum (s := n.divisorsAntidiagonal)]
  · simp only [sfW,sfB,ArithmeticFunction.mul_apply,sum_div]
    by_cases hd : D ∣ n
    · rw [ite_eq_left hd]
      refine sum_congr rfl fun p hp => ?_
      have h := (Nat.mem_divisorsAntidiagonal.mp hp).1
      rw [Set.indicator_of_mem (show p ∈ (fun q : ℕ × ℕ => q.1*q.2) ⁻¹' {n} from h)]
      simp only [sfR,h,hd,↓reduceIte,div_mul_div_comm,← Nat.cast_mul]
    · rw [ite_eq_right hd]
      symm
      exact sum_eq_zero fun p hp => by
        have h := (Nat.mem_divisorsAntidiagonal.mp hp).1
        simp [Set.indicator,sfR,h,hd]
  · intro p hp
    exact Set.indicator_of_notMem (fun h => hp (Nat.mem_divisorsAntidiagonal.mpr ⟨h,hz⟩)) _

private lemma sfBzero (a n : ℕ) {p : ℕ} (hp : p.Prime) (hd : p^3 ∣ n) :
    sfB a n = 0 := by
  by_cases hz : n = 0
  · simp [hz]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ((hp.pow_dvd_iff_le_factorization hz).mp hd)
  have h := (sfBm a).map_mul_of_coprime ((Nat.coprime_ordCompl hp hz).pow_left (n.factorization p))
  rw [Nat.ordProj_mul_ordCompl_eq_self,hk,add_comm 3 k,sfBP3 a hp,zero_mul] at h
  exact h

private lemma sfZzero (a D : ℕ) {p : ℕ} (hp : p.Prime) (hd : p^3 ∣ D) :
    sfZ a D = 0 := by
  refine Eq.trans ?_ (show (∑' _n : ℕ, (0:ℝ)) = 0 by simp)
  apply tsum_congr
  intro n
  unfold sfW
  split
  next h => rw [sfBzero a n hp (hd.trans h),zero_div]
  rfl

private lemma sfDiff (a D : ℕ) (ha : 0 < a) {p : ℕ} (hp : p.Prime)
    (hd : p.Coprime D) (e : ℕ) :
    sfZ a (D*p^e) - sfZ a (D*p^(e+1)) =
    (sfB a (p^e)/(↑(p^e:ℕ):ℝ)) * (sfZ a D - sfZ a (D*p)) := by
  have hs (d : ℕ) := (sfWS a d ha).summable
  unfold sfZ
  rw [← (hs _).tsum_sub (hs _),← (hs D).tsum_sub (hs _),← tsum_mul_left]
  have he : 0 < p^e := pow_pos hp.pos _
  have hin : Function.Injective (fun n : ℕ => p^e * n) := fun _ _ h => Nat.mul_left_cancel he h
  rw [← hin.tsum_eq]
  · refine tsum_congr fun n => ?_
    have h1 : D*p^e ∣ p^e*n ↔ D ∣ n := by rw [mul_comm D, Nat.mul_dvd_mul_iff_left he]
    have h2 : D*p^(e+1) ∣ p^e*n ↔ D*p ∣ n := by
      rw [pow_succ,mul_left_comm,Nat.mul_dvd_mul_iff_left he]
    simp only [sfW,h1,h2]
    by_cases hD : D ∣ n
    · by_cases hDp : D*p ∣ n
      · simp [hD,hDp]
      have hc : p.Coprime n := hp.coprime_iff_not_dvd.mpr
        fun hh => hDp (hd.symm.mul_dvd_of_dvd_of_dvd hD hh)
      simp only [hD,hDp,↓reduceIte,sub_zero,(sfBm a).map_mul_of_coprime (hc.pow_left e),
        Nat.cast_mul,div_mul_div_comm]
    have hDp : ¬ D*p ∣ n := fun h => hD ((dvd_mul_right _ _).trans h)
    simp [hD,hDp]
  intro n hn
  by_contra h
  have hne : ¬ p^e ∣ n := fun ⟨k,hk⟩ => h ⟨k,hk.symm⟩
  have h1 : ¬ D*p^e ∣ n := fun hh => hne ((dvd_mul_left _ _).trans hh)
  have h2 : ¬ D*p^(e+1) ∣ n := fun hh => h1 ((by rw [pow_succ,← mul_assoc];apply dvd_mul_right : D*p^e ∣ D*p^(e+1)).trans hh)
  exact hn (by simp [sfW,h1,h2])

private lemma sfAlgebra (u x A B C : ℝ) (hx : 1 < x) (hu : 0 ≤ u)
    (h1 : B-C = (u-1)/x*(A-B)) (h2 : C = -u/x^2*(A-B)) :
    C = -(u/((1-1/x)*(1+u/x))) * A / x^2 := by
  have hx' : 0 < x := by linarith
  have hn : 0 < 1-1/x := sub_pos.mpr ((div_lt_one hx').mpr hx)
  have he : A = (1-1/x)*(1+u/x)*(A-B) := by
    linear_combination h1 + h2
  conv_rhs => rw [he]
  rw [h2]
  field_simp

private lemma sfPrime (a D : ℕ) (ha : 0 < a) {p : ℕ} (hp : p.Prime)
    (hd : p.Coprime D) (hc : p.Coprime a) :
    sfZ a (D*p^2) = -(sfL p) * sfZ a D / (p:ℝ)^2 := by
  have h1 := sfDiff a D ha hp hd 1
  have h2 := sfDiff a D ha hp hd 2
  have hb : sfB a (p^2) = -sfU a p := by
    have h := sfBP2 a hp 0
    have f := sfCp a hp 1
    norm_num [(sfCm a).map_one] at h f
    linarith
  rw [pow_one,sfBP1 a hp] at h1
  rw [sfZzero a _ hp (dvd_mul_left _ _),sub_zero,hb,Nat.cast_pow] at h2
  have h := sfAlgebra _ _ _ _ _ (by exact_mod_cast hp.one_lt : (1:ℝ) < p)
    (by unfold sfU;split <;> positivity : 0 ≤ sfU a p) h1 h2
  simpa [sfL,hp.primeFactors,sfU,hp.coprime_iff_not_dvd.mp hc] using h

private lemma sfMulti (a D : ℕ) (ha : 0 < a) (t : ℕ) (ht : 0 < t)
    (hs : Squarefree t) (hc : t.Coprime a) (hd : t.Coprime D) :
    sfZ a (D*t^2) = sfMu t*sfL t*sfZ a D / (t:ℝ)^2 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht1 : t = 1
    · simp [ht1,sfMu,sfL]
    obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd ht1
    obtain ⟨hpk,_,hk⟩ := Nat.squarefree_mul_iff.mp hs
    obtain ⟨hpa,hka⟩ := Nat.coprime_mul_iff_left.mp hc
    obtain ⟨hpd,hkd⟩ := Nat.coprime_mul_iff_left.mp hd
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at ht
    have hlt : k < p*k := by nlinarith [hp.one_lt]
    have hL : sfL (p*k) = sfL p * sfL k := by
      simp only [sfL,hpk.primeFactors_mul,prod_union hpk.disjoint_primeFactors]
    have hm : sfMu (p*k) = -sfMu k := by
      simp [sfMu,isMultiplicative_moebius.map_mul_of_coprime hpk,moebius_apply_prime hp]
    rw [mul_pow,mul_comm (p^2),← mul_assoc,sfPrime a _ ha hp
      (hpd.mul_right (hpk.pow_right 2)) hpa,ih k hlt hk0 hk hka hkd,hL,hm,Nat.cast_mul]
    ring

private lemma sfDen (r m : ℕ) (hm : 0 < m) :
    ((r:ℚ)/m).den = m/m.gcd r := by
  have h := Rat.den_divInt (r:ℤ) (m:ℤ)
  simpa [Rat.divInt_eq_div,Int.gcd_def,hm.ne'] using h

private lemma sfScale (a r m t : ℕ) (ha : 0 < a) (hm : 0 < m) (ht : 0 < t)
    (hr : r.Coprime t) :
    ((r:ℚ)/((m:ℚ)*(t:ℚ)^2)/a).den = ((r:ℚ)/m/a).den * t^2 := by
  have he : (r:ℚ)/((m:ℚ)*(t:ℚ)^2)/a = (r:ℚ)/↑(m*a*t^2) := by
    push_cast;ring
  rw [he,div_div,← Nat.cast_mul]
  rw [sfDen _ _ (by positivity),sfDen _ _ (by positivity),
    Nat.Coprime.gcd_mul_right_cancel _ (hr.symm.pow_left 2),mul_comm (m*a) (t^2),
    Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _),mul_comm]

private lemma sfTransfer (a r m t : ℕ) (ha : 0 < a) (hm : 0 < m) (ht : 0 < t)
    (hr : r.Coprime (m*t)) (hs : Squarefree (m*t)) :
    sfZ a ((r:ℚ)/((m:ℚ)*(t:ℚ)^2)/a).den =
      if a.Coprime t then sfMu t*sfL t*sfZ a ((r:ℚ)/m/a).den/(t:ℝ)^2 else 0 := by
  have hrt := (Nat.coprime_mul_iff_right.mp hr).2
  rw [sfScale a r m t ha hm ht hrt,div_div,← Nat.cast_mul,sfDen _ _ (by positivity)]
  obtain ⟨hmt,_,hst⟩ := Nat.squarefree_mul_iff.mp hs
  split
  next hc =>
    exact sfMulti a _ ha t ht hst hc.symm
      ((hmt.symm.mul_right hc.symm).of_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))
  next hc =>
    obtain ⟨p,hp,hpa,hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hc' : p.Coprime ((m*a).gcd r) :=
      (hrt.symm.of_dvd_left hpt).of_dvd_right (Nat.gcd_dvd_right _ _)
    have hd : p ∣ m*a/(m*a).gcd r := by
      apply hc'.dvd_of_dvd_mul_right
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
      exact hpa.trans (dvd_mul_left _ _)
    exact sfZzero a _ hp (by rw [pow_succ' p 2] ; exact mul_dvd_mul hd (pow_dvd_pow_of_dvd hpt 2))

end

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SF5 : (let μ : ℕ → ℝ := fun r => (ArithmeticFunction.moebius r:ℝ)
let c : ℕ → ℕ → ℝ := fun a n => if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1)
let g : ℕ → ℚ → ℕ × ℕ → ℝ := fun a u p =>
 if 0 < p.1 ∧ 0 < p.2 ∧ (u/(a:ℚ)).den ∣ p.1*p.2^2 then
   c a p.1 * μ p.2 / ((a:ℝ)*(p.1:ℝ)*(p.2:ℝ)^2) else 0
let V : ℕ → ℚ → ℝ := fun a u => ∑' p, g a u p
let L : ℕ → ℝ := fun t => ∏ p ∈ t.primeFactors,
 let x := (p:ℝ)
 let u := (x/(x-1))^2
 u/((1-1/x)*(1+u/x))
∀ a : ℕ, 0 < a →
 (∀ u : ℚ, 0 < u → Summable (fun p => |g a u p|) ∧
   ((∃ p : ℕ, p.Prime ∧ p^3 ∣ u.den) → V a u = 0)) ∧
 ∀ r m t : ℕ, 0 < r → 0 < m → 0 < t → Nat.Coprime r (m*t) → Squarefree (m*t) →
  V a ((r:ℚ)/((m:ℚ)*(t:ℚ)^2)) =
   if Nat.Coprime a t then μ t*L t*V a ((r:ℚ)/(m:ℚ))/(t:ℝ)^2 else 0) := by
  intro mu c g V L a ha
  have hg (u : ℚ) : g a u = fun p => sfT a (u/(a:ℚ)).den p / (a:ℝ) := by
    funext p
    rcases p with ⟨n,k⟩
    by_cases hn : n = 0
    · simp [hn,g,sfT]
    by_cases hk : k = 0
    · simp [hk,g,sfT]
    have hcn : c a n = sfC a n := rfl
    simp only [g,Nat.pos_of_ne_zero hn,Nat.pos_of_ne_zero hk,true_and,hcn,sfT]
    split
    · change sfC a n * sfMu k / _ = _
      simp only [div_eq_mul_inv,mul_inv]
      ring
    simp
  have hv (u : ℚ) : V a u = sfZ a (u/(a:ℚ)).den / (a:ℝ) := by
    change (∑' p, g a u p) = _
    rw [hg,tsum_div_const,sfZ,(sfWS a _ ha).tsum_eq]
  constructor
  · intro u _
    constructor
    · rw [hg]
      exact ((sfTS a _ ha).div_const _).abs
    rintro ⟨p,hp,hd⟩
    have hh := Rat.mul_den_dvd (u/(a:ℚ)) a
    rw [div_mul_cancel₀ _ (by positivity : (a:ℚ) ≠ 0),Rat.den_natCast,mul_one] at hh
    rw [hv,sfZzero a _ hp (hd.trans hh),zero_div]
  intro r m t _ hm ht hr hs
  rw [hv,hv,sfTransfer a r m t ha hm ht hr hs]
  change _ = if a.Coprime t then sfMu t*sfL t*_/_ else 0
  split <;> ring
