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
  simp only [sfSq,coe_mk,if_neg (show Nat.sqrt n ^ 2 ≠ n from fun he => h ⟨_,he.symm⟩)]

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
    div_pow,div_eq_mul_inv,mul_inv]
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
    · rw [if_pos hd]
      refine sum_congr rfl fun p hp => ?_
      have h := (Nat.mem_divisorsAntidiagonal.mp hp).1
      rw [Set.indicator_of_mem (show p ∈ (fun q : ℕ × ℕ => q.1*q.2) ⁻¹' {n} from h)]
      simp only [sfR,h,hd,↓reduceIte,div_mul_div_comm,← Nat.cast_mul]
    · rw [if_neg hd]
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

private def vxG (a : ℕ) (u : ℚ) (p : ℕ × ℕ) :=
  if 0 < p.1 ∧ 0 < p.2 ∧ (u/(a:ℚ)).den ∣ p.1*p.2^2 then
   sfC a p.1 * sfMu p.2 / ((a:ℝ)*(p.1:ℝ)*(p.2:ℝ)^2) else 0
private lemma vxGS (a : ℕ) (ha : 0 < a) (u : ℚ) : Summable (vxG a u) := by
  have hg : vxG a u = fun p => sfT a (u/(a:ℚ)).den p / (a:ℝ) := by
    funext p
    rcases p with ⟨n,k⟩
    by_cases hn : n = 0
    · simp [hn,vxG,sfT]
    by_cases hk : k = 0
    · simp [hk,vxG,sfT]
    simp only [vxG,Nat.pos_of_ne_zero hn,Nat.pos_of_ne_zero hk,true_and,sfT]
    split <;> ring
  rw [hg]
  exact (sfTS a _ ha).div_const _


private def wxU (p : ℕ) := ((p:ℝ)/(p-1))^2
private def wxBase (p : ℕ) := (1-1/(p:ℝ))*(1+wxU p/(p:ℝ))
private def wxQ (p : ℕ) := 1/((p:ℝ)^2*wxBase p)
private def wxK (p : ℕ) := 1/(1+sfL p ^ 2/(p:ℝ))
private def wxA (a p : ℕ) : ℝ :=
  if p.Prime then (1-1/(p:ℝ))*(1+sfU a p/(p:ℝ)) else 1
private lemma wxBP2 (a : ℕ) {p : ℕ} (hp : p.Prime) : sfB a (p^2) = -sfU a p := by
  have h := sfBP2 a hp 0
  have f := sfCp a hp 1
  norm_num [(sfCm a).map_one] at h f
  linarith
private lemma wxLocal (a : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, sfW a 1 (p^e)) = wxA a p := by
  rw [tsum_eq_sum (s:=range 3)]
  · simp only [sfW,one_dvd,↓reduceIte]
    rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,pow_zero,pow_one,
      (sfBm a).map_one,sfBP1 a hp,wxBP2 a hp,Nat.cast_one,Nat.cast_pow,wxA,ite_eq_left hp]
    ring
  · intro e he
    have h : 3 ≤ e := Nat.le_of_not_lt (fun h => he (mem_range.mpr h))
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp [sfW,add_comm 3 k,sfBP3 a hp]

private lemma wxProd (a : ℕ) (ha : 0 < a) : HasProd (wxA a) (sfZ a 1) := by
  have h1 : sfW a 1 1 = 1 := by simp [sfW,(sfBm a).map_one]
  have hm : ∀ {m n : ℕ}, m.Coprime n → sfW a 1 (m*n) = sfW a 1 m*sfW a 1 n := by
    intro m n h
    simp [sfW,(sfBm a).map_mul_of_coprime h,Nat.cast_mul,div_mul_div_comm]
  refine (EulerProduct.eulerProduct_hasProd_mulIndicator h1 hm (sfWS a 1 ha).summable.norm
    (by simp [sfW])).congr_fun ?_
  intro p
  by_cases hp : p.Prime
  · rw [Set.mulIndicator_of_mem (show p ∈ {p : ℕ | p.Prime} from hp)]
    exact (wxLocal a hp).symm
  simp [wxA,Set.mulIndicator,hp]

private lemma wxBaseEq {p : ℕ} (hp : p.Prime) :
    wxBase p = 1+1/((p:ℝ)*(p-1)) := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h1 : 0 < (p:ℝ)-1 := by linarith
  unfold wxBase wxU
  field_simp
  ring
private lemma wxBaseGt {p : ℕ} (hp : p.Prime) : 1 < wxBase p := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [wxBaseEq hp]
  exact lt_add_of_pos_right _ (by have h' : 0 < (p:ℝ)-1 := by linarith
                                  positivity)
private lemma wxBaseP {p : ℕ} (hp : p.Prime) : 0 < wxBase p := zero_lt_one.trans (wxBaseGt hp)
private lemma wxA1 {p : ℕ} (hp : p.Prime) : wxA 1 p = wxBase p := by
  simp [wxA,wxBase,sfU,wxU,hp,hp.not_dvd_one]


private def wxCorr (p : ℕ) := (1-1/(p:ℝ))/wxBase p
private def wxProdF (t : ℕ → ℝ) (n : ℕ) := ∏ p ∈ n.primeFactors, t p
private lemma wxCorrEq {a : ℕ} (ha : 0 < a) :
    sfZ a 1 = sfZ 1 1 * wxProdF wxCorr a := by
  let f := (a.primeFactors : Set ℕ).mulIndicator wxCorr
  have hf : HasProd f (wxProdF wxCorr a) := by
    have he : wxProdF wxCorr a = ∏ p ∈ a.primeFactors, f p :=
      prod_congr rfl fun p hp => by simp [f,Set.mulIndicator,hp]
    rw [he]
    exact hasProd_prod_of_ne_finset_one (fun p hp => by simp [f,Set.mulIndicator,hp])
  refine (wxProd a ha).unique (((wxProd 1 one_pos).mul hf).congr_fun ?_)
  intro p
  by_cases hp : p.Prime
  · rw [wxA1 hp]
    by_cases h : p ∣ a
    · have he := Nat.mem_primeFactors.mpr ⟨hp,h,ha.ne'⟩
      simp only [f,Set.mulIndicator_of_mem (show p ∈ (a.primeFactors:Set ℕ) from he),
        wxA,ite_eq_left hp,sfU,ite_eq_left h,zero_div,add_zero,mul_one,wxCorr]
      field_simp [(wxBaseP hp).ne']
    have he : p ∉ a.primeFactors := fun he => h (Nat.mem_primeFactors.mp he).2.1
    simp [wxA,hp,f,Set.mulIndicator,he,sfU,h,wxBase,wxU]
  have he : p ∉ a.primeFactors := fun he => hp (Nat.prime_of_mem_primeFactors he)
  simp [wxA,hp,f,Set.mulIndicator,he]

private lemma wxNS {a : ℕ} (ha : 0 < a) (hs : ¬Squarefree a) : sfZ a a = 0 := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,h⟩ := hs
  have hpa : p ∣ a := (dvd_mul_right p p).trans h
  unfold sfZ
  refine Eq.trans ?_ (show (∑' _n : ℕ, (0:ℝ)) = 0 by simp)
  apply tsum_congr
  intro n
  rw [sfW]
  split
  next hd =>
    by_cases hn : n = 0
    · simp [hn]
    have h2 := (hp.pow_dvd_iff_le_factorization hn).mp
      (show p^2 ∣ n by rw [sq];exact h.trans hd)
    by_cases h3 : 3 ≤ n.factorization p
    · rw [sfBzero a n hp ((hp.pow_dvd_iff_le_factorization hn).mpr h3),zero_div]
    have he : n.factorization p = 2 := by omega
    have hh := (sfBm a).map_mul_of_coprime ((Nat.coprime_ordCompl hp hn).pow_left (n.factorization p))
    rw [Nat.ordProj_mul_ordCompl_eq_self,he,wxBP2 a hp,sfU,ite_eq_left hpa,neg_zero,zero_mul] at hh
    rw [hh,zero_div]
  rfl

private lemma wxStep {a p d : ℕ} (ha : 0 < a) (hp : p.Prime) (hpa : p ∣ a) (hd : p.Coprime d) :
    sfZ a (p*d)/(p:ℝ) * wxCorr p = -wxQ p * sfZ a d := by
  have h1 := sfDiff a d ha hp hd 1
  have h2 := sfDiff a d ha hp hd 2
  rw [pow_one,sfBP1 a hp,sfU,ite_eq_left hpa,zero_sub] at h1
  rw [sfZzero a _ hp (dvd_mul_left _ _),sub_zero,wxBP2 a hp,sfU,ite_eq_left hpa,neg_zero,
    zero_div,zero_mul] at h2
  rw [h2,sub_zero] at h1
  have h0 := hp.pos
  have hb := wxBaseP hp
  rw [mul_comm p d,wxCorr,wxQ]
  field_simp at h1 ⊢
  linarith

private lemma wxProdMul (t : ℕ → ℝ) {a b : ℕ} (h : a.Coprime b) :
    wxProdF t (a*b) = wxProdF t a * wxProdF t b := by
  rw [wxProdF,wxProdF,wxProdF,h.primeFactors_mul,prod_union h.disjoint_primeFactors]
private lemma wxPF (t : ℕ → ℝ) {p : ℕ} (hp : p.Prime) : wxProdF t p = t p := by
  simp [wxProdF,hp.primeFactors]
private lemma wxInd {a : ℕ} (ha : 0 < a) (d : ℕ) (hd : 0 < d) (hs : Squarefree d) (hv : d ∣ a) :
    sfZ a d/(d:ℝ)*wxProdF wxCorr d = sfZ a 1 * sfMu d * wxProdF wxQ d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd1 : d = 1
    · simp [hd1,wxProdF,sfMu]
    obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd hd1
    obtain ⟨hpk,_,hk⟩ := Nat.squarefree_mul_iff.mp hs
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hd
    have hlt : k < p*k := by nlinarith [hp.one_lt]
    have hm : sfMu (p*k) = -sfMu k := by
      simp [sfMu,isMultiplicative_moebius.map_mul_of_coprime hpk,moebius_apply_prime hp]
    rw [wxProdMul _ hpk,wxProdMul _ hpk,wxPF _ hp,wxPF _ hp,hm,Nat.cast_mul]
    calc
      _ = (sfZ a (p*k)/(p:ℝ)*wxCorr p)/k * wxProdF wxCorr k := by ring
      _ = -wxQ p * (sfZ a k/(k:ℝ)*wxProdF wxCorr k) := by
        rw [wxStep ha hp ((dvd_mul_right p k).trans hv) hpk];ring
      _ = _ := by rw [ih k hlt hk0 hk ((dvd_mul_left k p).trans hv)];ring

private def wxV (a : ℕ) (u : ℚ) := ∑' p, vxG a u p
private def wxV1 (a : ℕ) := if a = 0 then 0 else wxV a 1
private lemma wxFormula (a : ℕ) : wxV1 a = sfZ 1 1 * (sfMu a * wxProdF wxQ a) := by
  by_cases hz : a = 0
  · simp [wxV1,hz,sfMu]
  have ha := Nat.pos_of_ne_zero hz
  have he : (1/(a:ℚ)).den = a := by
    have h := Rat.den_divInt (1:ℤ) (a:ℤ)
    simpa [Rat.divInt_eq_div,Int.gcd_def,hz] using h
  have hg : vxG a 1 = fun p => sfT a a p / (a:ℝ) := by
    funext p
    rcases p with ⟨n,k⟩
    by_cases hn : n = 0
    · simp [hn,vxG,sfT]
    by_cases hk : k = 0
    · simp [hk,vxG,sfT]
    simp only [vxG,Nat.pos_of_ne_zero hn,Nat.pos_of_ne_zero hk,true_and,sfT,he]
    split <;> ring
  rw [wxV1,ite_eq_right hz,wxV,hg,tsum_div_const,← (sfWS a a ha).tsum_eq]
  change sfZ a a / (a:ℝ) = _
  by_cases hs : Squarefree a
  · have hc : 0 < wxProdF wxCorr a := by
      refine prod_pos fun p hp => ?_
      have h := Nat.prime_of_mem_primeFactors hp
      have h1 : (1:ℝ) < p := by exact_mod_cast h.one_lt
      exact div_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr h1)) (wxBaseP h)
    apply mul_right_cancel₀ hc.ne'
    rw [wxInd ha a ha hs (dvd_refl _),wxCorrEq ha]
    ring
  simp [wxNS ha hs,sfMu,moebius_eq_zero_of_not_squarefree hs]


private def wxF (t : ℕ → ℝ) (a : ℕ) := sfMu a * wxProdF (fun p => wxQ p*t p) a
private def wxH (t : ℕ → ℝ) (p : ℕ) :=
  if p.Prime then wxBase p - t p/(p:ℝ)^2 else 1
private lemma wxFS {t : ℕ → ℝ} (ht : ∀ p : ℕ, p.Prime → |t p| ≤ 1) : Summable (wxF t) := by
  refine Summable.of_norm_bounded (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)) ?_
  intro n
  rw [Real.norm_eq_abs,wxF]
  by_cases hs : Squarefree n
  · have hm : |sfMu n| ≤ 1 := by
      by_cases h : μ n = 0
      · simp [sfMu,h]
      rcases moebius_ne_zero_iff_eq_or.mp h with h|h <;> simp [sfMu,h]
    rw [abs_mul,wxProdF,Finset.abs_prod]
    refine (mul_le_of_le_one_left (by positivity) hm).trans ?_
    calc
      _ ≤ ∏ p ∈ n.primeFactors, 1/(p:ℝ)^2 := by
        refine prod_le_prod₀ (by intros;positivity) fun p hp => ?_
        have h := Nat.prime_of_mem_primeFactors hp
        have hp' := wxBaseP h
        rw [abs_mul,wxQ,abs_of_pos (by have := h.pos;positivity : 0 < 1/((p:ℝ)^2*wxBase p))]
        refine (mul_le_of_le_one_right (by positivity) (ht p h)).trans ?_
        exact one_div_le_one_div_of_le (by have := h.pos;positivity)
          (le_mul_of_one_le_right (by positivity) (wxBaseGt h).le)
      _ = _ := by
        rw [prod_div_distrib,prod_const_one,prod_pow,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
  simp [sfMu,moebius_eq_zero_of_not_squarefree hs]
private lemma wxEuler {t : ℕ → ℝ} (ht : ∀ p : ℕ, p.Prime → |t p| ≤ 1) :
    HasProd (wxH t) (sfZ 1 1 * ∑' n, wxF t n) := by
  have h1 : wxF t 1 = 1 := by simp [wxF,wxProdF,sfMu]
  have hm : ∀ {m n : ℕ}, m.Coprime n → wxF t (m*n) = wxF t m * wxF t n := by
    intro m n h
    rw [wxF,wxProdMul _ h,wxF,wxF,sfMu,sfMu,sfMu,isMultiplicative_moebius.map_mul_of_coprime h]
    push_cast;ring
  have he := EulerProduct.eulerProduct_hasProd_mulIndicator h1 hm (wxFS ht).norm
    (by simp [wxF,sfMu])
  refine ((wxProd 1 one_pos).mul he).congr_fun ?_
  intro p
  by_cases hp : p.Prime
  · rw [wxH,ite_eq_left hp,wxA1 hp,Set.mulIndicator_of_mem (show p ∈ {p : ℕ | p.Prime} from hp),
      tsum_eq_sum (s:=range 2)]
    · rw [sum_range_succ,sum_range_succ,sum_range_zero,pow_zero,pow_one,h1,zero_add,
        wxF,wxPF _ hp,sfMu,moebius_apply_prime hp]
      have h := wxBaseP hp
      have h' := hp.pos
      push_cast
      rw [wxQ];field_simp;ring
    · intro n hn
      rw [mem_range] at hn
      simp [wxF,sfMu,moebius_apply_prime_pow hp (by omega : n ≠ 0),show n ≠ 1 by omega]
  simp [wxH,wxA,hp,Set.mulIndicator]
private lemma wxHas {t : ℕ → ℝ} (ht : ∀ p : ℕ, p.Prime → |t p| ≤ 1) :
    HasSum (fun a => wxV1 a * wxProdF t a) (∏' p, wxH t p) := by
  rw [(wxEuler ht).tprod_eq]
  refine ((wxFS ht).hasSum.mul_left (sfZ 1 1)).congr_fun fun a => ?_
  rw [wxFormula,wxF,wxProdF,wxProdF,wxProdF,prod_mul_distrib]
  ring
private lemma wxHas1 : HasSum wxV1 (∏' p, wxH (fun _ => 1) p) := by
  simpa [wxProdF] using wxHas (t:=fun _ => 1) (by simp)

private lemma wxLpos {p : ℕ} (hp : p.Prime) : 0 < sfL p := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h0 : 0 < (p:ℝ)-1 := by linarith
  have he : sfL p = wxU p / wxBase p := by simp [sfL,hp.primeFactors,wxBase,wxU]
  rw [he]
  exact div_pos (by unfold wxU;positivity) (wxBaseP hp)
private lemma wxKlt {p : ℕ} (hp : p.Prime) : 0 < wxK p ∧ wxK p < 1 := by
  have h1 : 0 < sfL p := wxLpos hp
  have h0 := hp.pos
  have h : 0 < sfL p^2/(p:ℝ) := by positivity
  exact ⟨by unfold wxK;positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
private lemma wxH1 (p : ℕ) : 1 ≤ wxH (fun _ => 1) p := by
  by_cases hp : p.Prime
  · have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have h' : 0 < (p:ℝ)-1 := by linarith
    rw [wxH,ite_eq_left hp,wxBaseEq hp]
    linarith [one_div_le_one_div_of_le (by positivity : 0 < (p:ℝ)*(p-1))
      (by nlinarith : (p:ℝ)*(p-1) ≤ (p:ℝ)^2)]
  simp [wxH,hp]
private lemma wxHp {p : ℕ} (hp : p.Prime) : wxH (fun _ => 1) p < wxH wxK p := by
  have hp' := hp.pos
  rw [wxH,wxH,ite_eq_left hp,ite_eq_left hp]
  exact sub_lt_sub_left (div_lt_div_of_pos_right (wxKlt hp).2 (by positivity)) _
private lemma wxHK (p : ℕ) : wxH (fun _ => 1) p ≤ wxH wxK p := by
  by_cases hp : p.Prime
  · exact (wxHp hp).le
  simp [wxH,hp]
private lemma wxKt (p : ℕ) (hp : p.Prime) : |wxK p| ≤ 1 := by
  rw [abs_of_pos (wxKlt hp).1];exact (wxKlt hp).2.le
private lemma wxStrict :
    0 < (∏' p, wxH (fun _ => 1) p) ∧ (∏' p, wxH (fun _ => 1) p) < ∏' p, wxH wxK p := by
  have h1 := (wxEuler (t:=fun _ => 1) (by simp)).multipliable.hasProd
  have h2 := (wxEuler wxKt).multipliable.hasProd
  have one (s : Finset ℕ) : 1 ≤ ∏ p ∈ s, wxH (fun _ => 1) p := by
    simpa using (prod_le_prod₀ (s:=s) (f:=fun _ => (1:ℝ)) (by intros;norm_num)
      (fun p _ => wxH1 p))
  have h3 : 1 ≤ ∏' p, wxH (fun _ => 1) p :=
    ge_of_tendsto h1 (Eventually.of_forall one)
  refine ⟨by linarith,?_⟩
  have h : (∏' p, wxH (fun _ => 1) p) + (wxH wxK 2 - wxH (fun _ => 1) 2) ≤ ∏' p, wxH wxK p := by
    refine le_of_tendsto_of_tendsto (h1.add_const _) h2 ?_
    filter_upwards [eventually_ge_atTop ({2}:Finset ℕ)] with s hs
    have hm : 2 ∈ s := hs (mem_singleton_self _)
    change (∏ p ∈ s, wxH (fun _ => 1) p) + _ ≤ ∏ p ∈ s, wxH wxK p
    rw [← mul_prod_erase _ _ hm,← mul_prod_erase _ (wxH wxK) hm]
    have h4 : 1 ≤ ∏ p ∈ s.erase 2, wxH (fun _ => 1) p :=
      one _
    have h5 := prod_le_prod₀ (s:=s.erase 2) (fun p _ => zero_le_one.trans (wxH1 p)) (fun p _ => wxHK p)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (zero_le_one.trans ((wxH1 _).trans (wxHK _))))
    nlinarith [wxHp Nat.prime_two]
  linarith [wxHp Nat.prime_two]

private def wxRloc (n p : ℕ) :=
  if p.Prime then (1-1/(p:ℝ))*(1+(if Squarefree p ∧ n.Coprime p then (sfL p)^2 else 0)/(p:ℝ)) else 1
private def wxR (n : ℕ) := ∏' p, wxRloc n p
private lemma wxR1 {p : ℕ} (hp : p.Prime) :
    wxRloc 1 p = (1-1/(p:ℝ))*(1+sfL p^2/(p:ℝ)) := by
  simp [wxRloc,hp,hp.squarefree]
private lemma wxRpos (p : ℕ) : 0 < wxRloc 1 p := by
  by_cases hp : p.Prime
  · have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    rw [wxR1 hp]
    exact mul_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr h)) (by positivity)
  simp [wxRloc,hp]
private lemma wxLU {p : ℕ} (hp : p.Prime) :
    1 ≤ sfL p ∧ sfL p ≤ 1+8/(p:ℝ) ∧ sfL p ≤ 5 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : 0 < (p:ℝ)-1 := by linarith
  have he : sfL p = wxU p / wxBase p := by simp [sfL,hp.primeFactors,wxBase,wxU]
  have h1 : wxBase p ≤ wxU p := by
    rw [wxBaseEq hp,wxU]
    field_simp
    nlinarith [sq_nonneg ((p:ℝ)-2)]
  have h2 : wxU p ≤ 1+8/(p:ℝ) := by
    rw [wxU]
    field_simp
    nlinarith [sq_nonneg ((p:ℝ)-2)]
  rw [he]
  have hl := (div_le_self (show 0 ≤ wxU p by unfold wxU;positivity) (wxBaseGt hp).le).trans h2
  exact ⟨(one_le_div (wxBaseP hp)).mpr h1,hl,hl.trans (by
    have : 8/(p:ℝ) ≤ 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith)⟩

private lemma wxRB (p : ℕ) : |wxRloc 1 p - 1| ≤ 80*(1/(p:ℝ)^2) := by
  by_cases hp : p.Prime
  · have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h0 : (0:ℝ) < p := by linarith
    obtain ⟨h1,h2,h3⟩ := wxLU hp
    have h4 : ((sfL p)^2-1)*p ≤ 48 := by
      rw [show (sfL p)^2-1 = (sfL p-1)*(sfL p+1) by ring,mul_right_comm]
      have hh : (sfL p-1)*p ≤ 8 := (le_div_iff₀ h0).mp (by linarith)
      nlinarith
    rw [wxR1 hp,abs_le]
    constructor <;> field_simp <;> nlinarith [mul_nonneg (show 0 ≤ sfL p^2-1 by nlinarith) h0.le]
  simp [wxRloc,hp]

private lemma wxRprod : HasProd (wxRloc 1) (wxR 1) ∧ 0 < wxR 1 := by
  have hs : Summable (fun p => wxRloc 1 p - 1) := by
    refine Summable.of_norm_bounded
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left (80:ℝ)) ?_
    intro p
    rw [Real.norm_eq_abs]
    exact wxRB p
  have he : Summable (fun p => Real.log (wxRloc 1 p)) := by
    simpa only [add_sub_cancel] using Real.summable_log_one_add_of_summable hs
  exact ⟨(Real.multipliable_of_summable_log wxRpos he).hasProd,
    (Real.exp_pos _).trans_eq (Real.rexp_tsum_eq_tprod wxRpos he)⟩


private lemma wxRfactor {a : ℕ} (ha : 0 < a) : wxR a = wxR 1 * wxProdF wxK a := by
  let f := (a.primeFactors : Set ℕ).mulIndicator wxK
  have hf : HasProd f (wxProdF wxK a) := by
    have he : wxProdF wxK a = ∏ p ∈ a.primeFactors, f p :=
      prod_congr rfl fun p hp => by simp [f,Set.mulIndicator,hp]
    rw [he]
    exact hasProd_prod_of_ne_finset_one (fun p hp => by simp [f,Set.mulIndicator,hp])
  apply HasProd.tprod_eq
  refine (wxRprod.1.mul hf).congr_fun ?_
  intro p
  by_cases hp : p.Prime
  · rw [wxR1 hp]
    by_cases h : p ∣ a
    · have he := Nat.mem_primeFactors.mpr ⟨hp,h,ha.ne'⟩
      have hc : ¬a.Coprime p := by rw [Nat.coprime_comm,hp.coprime_iff_not_dvd];simp [h]
      have h0 : 0 < 1+sfL p^2/(p:ℝ) := by positivity
      simp [wxRloc,f,Set.mulIndicator,he,hp,hc,wxK,mul_assoc,h0.ne']
    have he : p ∉ a.primeFactors := fun he => h (Nat.mem_primeFactors.mp he).2.1
    have hc := (hp.coprime_iff_not_dvd.mpr h).symm
    simp [wxRloc,hp,f,Set.mulIndicator,he,hp.squarefree]
    left;rw [ite_eq_left hc]
  have he : p ∉ a.primeFactors := fun he => hp (Nat.prime_of_mem_primeFactors he)
  simp [wxRloc,hp,f,Set.mulIndicator,he]

private lemma wxRbound {a : ℕ} (ha : 0 < a) : |wxR a| ≤ wxR 1 := by
  rw [wxRfactor ha,abs_mul,abs_of_pos wxRprod.2,wxProdF,Finset.abs_prod]
  exact mul_le_of_le_one_right wxRprod.2.le
    (by simpa using (prod_le_prod₀ (s:=a.primeFactors) (f:=fun p => |wxK p|)
        (fun _ _ => abs_nonneg _) (fun p hp => wxKt p (Nat.prime_of_mem_primeFactors hp))))

private def wxMask (s : Finset ℕ) (n : ℕ) := ∏ p ∈ s, if p ∣ n then wxK p else 1
private lemma wxMaskEq {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {n : ℕ} (hn : 0 < n) (h : n.primeFactors ⊆ s) : wxMask s n = wxProdF wxK n := by
  unfold wxMask wxProdF
  rw [← prod_filter]
  have he : s.filter (· ∣ n) = n.primeFactors := by
    ext p
    exact ⟨fun hp => Nat.mem_primeFactors.mpr ⟨hs p (mem_filter.mp hp).1,(mem_filter.mp hp).2,hn.ne'⟩,
      fun hp => mem_filter.mpr ⟨h hp,(Nat.mem_primeFactors.mp hp).2.1⟩⟩
  rw [he]

private lemma wxPSD (s I : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (v : ℕ → ℝ) :
    (∑ i ∈ I, wxMask s i*v i)^2 ≤ ∑ i ∈ I, ∑ j ∈ I, wxMask s (i*j)*v i*v j := by
  induction s using Finset.induction_on generalizing v with
  | empty => simp [wxMask,sq,← mul_sum,← sum_mul]
  | @insert p s hp ih =>
    have h := hs p (mem_insert_self _ _)
    have hs' (q) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    let f (i : ℕ) := (if p ∣ i then wxK p else 1)*v i
    let g (i : ℕ) := if p ∣ i then v i else 0
    let c := wxK p*(1-wxK p)
    have hc : 0 ≤ c := mul_nonneg (wxKlt h).1.le (sub_nonneg.mpr (wxKlt h).2.le)
    have h1 (i : ℕ) : wxMask (insert p s) i*v i = wxMask s i*f i := by
      unfold wxMask f
      rw [prod_insert hp];ring
    have h2 (i j : ℕ) : wxMask (insert p s) (i*j)*v i*v j =
        wxMask s (i*j)*f i*f j + c*(wxMask s (i*j)*g i*g j) := by
      unfold wxMask f g c
      rw [prod_insert hp]
      simp only [h.dvd_mul]
      by_cases hi : p ∣ i <;> by_cases hj : p ∣ j <;> simp [hi,hj] <;> ring_nf <;> simp
    simp_rw [h2,h1,sum_add_distrib,← mul_sum]
    exact (ih hs' f).trans (le_add_of_nonneg_right (mul_nonneg hc ((sq_nonneg _).trans (ih hs' g))))

private lemma wxMaskMul {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (n a : ℕ) :
    wxMask s (a*n) = wxMask s n * wxMask (s.filter fun p => ¬p ∣ n) a := by
  unfold wxMask
  rw [prod_filter,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  simp only [(hs p hp).dvd_mul]
  by_cases h : p ∣ n <;> simp [h]

private def wxPr (A : ℕ) := (Icc 1 A).filter Nat.Prime
private lemma wxPrP (A : ℕ) (p : ℕ) (hp : p ∈ wxPr A) : p.Prime := (mem_filter.mp hp).2
private lemma wxMaskP {A n : ℕ} (hn : 0 < n) (h : n ≤ A) :
    wxMask (wxPr A) n = wxProdF wxK n := by
  apply wxMaskEq (wxPrP A) hn
  intro p hp
  obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1.pos,(Nat.le_of_dvd hn h2).trans h⟩,h1⟩

private lemma wxNonneg (A n : ℕ) (hn : 0 < n) (v : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Icc 1 A, ∑ j ∈ Icc 1 A, wxR (i*j*n)*v i*v j := by
  let s := wxPr (A*A*n)
  let t := s.filter fun p => ¬ p ∣ n
  have hh : ∀ p ∈ s, Nat.Prime p := wxPrP _
  have ht : ∀ p ∈ t, Nat.Prime p := fun p hp => hh _ (mem_filter.mp hp).1
  have h1 : 0 ≤ wxMask s n := by
    refine prod_nonneg fun p hp => ?_
    split
    · exact (wxKlt (hh p hp)).1.le
    exact zero_le_one
  have h2 := mul_nonneg (mul_nonneg wxRprod.2.le h1)
    ((sq_nonneg _).trans (wxPSD t (Icc 1 A) ht v))
  refine h2.trans_eq ?_
  simp_rw [mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  obtain ⟨hi',hi''⟩ := mem_Icc.mp hi
  obtain ⟨hj',hj''⟩ := mem_Icc.mp hj
  have hp := Nat.mul_pos (Nat.mul_pos hi' hj') hn
  rw [wxRfactor hp,← wxMaskP hp (Nat.mul_le_mul_right n (Nat.mul_le_mul hi'' hj'')),
      wxMaskMul hh]
  unfold t
  ring

private def wxT (p : ℕ × ℕ) := wxR (p.1*p.2)*wxV1 p.1*wxV1 p.2
private lemma wxTS : Summable wxT := by
  have h := (summable_mul_of_summable_norm wxHas1.summable.norm wxHas1.summable.norm).abs
  refine Summable.of_norm_bounded (h.mul_left (wxR 1)) ?_
  rintro ⟨a,b⟩
  by_cases ha : a = 0
  · simp [wxT,ha,wxV1]
  by_cases hb : b = 0
  · simp [wxT,hb,wxV1]
  simp only [wxT,Real.norm_eq_abs,mul_assoc,abs_mul]
  exact mul_le_mul_of_nonneg_right (wxRbound (by positivity)) (by positivity)

private lemma wxBox (A : ℕ) :
    wxR 1*(∑ a ∈ range (A+1), wxV1 a*wxProdF wxK a)^2 ≤
      ∑ p ∈ range (A+1) ×ˢ range (A+1), wxT p := by
  let s := wxPr ((A+1)^2)
  have hv (i : ℕ) (hi : i ∈ range (A+1)) :
      wxV1 i*wxProdF wxK i = wxMask s i*wxV1 i := by
    by_cases h : i = 0
    · simp [h,wxV1]
    have h1 := mem_range.mp hi
    have h2 : i ≤ (A+1)^2 := by nlinarith
    rw [mul_comm,wxMaskP (Nat.pos_of_ne_zero h) h2]
  rw [sum_congr rfl hv,sum_product]
  refine (mul_le_mul_of_nonneg_left (wxPSD s _ (wxPrP _) wxV1) wxRprod.2.le).trans_eq ?_
  simp_rw [mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  by_cases h : i = 0
  · simp [h,wxV1,wxT]
  by_cases h' : j = 0
  · simp [h',wxV1,wxT]
  have h0 : 0 < i*j := by positivity
  have h1 : i*j ≤ (A+1)^2 := by
    rw [sq]
    exact Nat.mul_le_mul (mem_range.mp hi).le (mem_range.mp hj).le
  rw [wxMaskP h0 h1,wxT]
  simp only
  rw [wxRfactor h0]
  ring

private lemma wxLast : wxR 1 * (∏' p, wxH (fun _ => 1) p)^2 < ∑' p, wxT p := by
  have ht : Tendsto (fun N : ℕ => range (N+1) ×ˢ range (N+1)) atTop atTop := by
    refine tendsto_atTop.mpr fun s => ?_
    filter_upwards [eventually_ge_atTop (s.sup fun p => max p.1 p.2)] with N hn
    intro p hp
    have h := (le_sup (f:=fun p : ℕ × ℕ => max p.1 p.2) hp).trans hn
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (max_le_iff.mp h).1),
      mem_range.mpr (Nat.lt_succ_of_le (max_le_iff.mp h).2)⟩
  have hl := (wxHas wxKt).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hr := wxTS.hasSum.comp ht
  refine lt_of_lt_of_le ?_ (le_of_tendsto_of_tendsto
    ((hl.pow 2).const_mul (wxR 1)) hr (Eventually.of_forall wxBox))
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ wxStrict.2 wxStrict.1.le (by decide)) wxRprod.2

end

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SF11 : (let μ : ℕ → ℝ := fun r => (ArithmeticFunction.moebius r:ℝ)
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
let f : ℕ → ℕ → ℝ := fun n t =>
 if Squarefree t ∧ Nat.Coprime n t then (L t)^2 else 0
let ρ : ℕ → ℝ := fun n =>
 ∏' p : ℕ, if p.Prime then (1-1/(p:ℝ))*(1+f n p/(p:ℝ)) else 1
let S : ℝ := ∏' p : ℕ, if p.Prime then
  (1-1/(p:ℝ))*(1+((p:ℝ)/((p:ℝ)-1))^2/(p:ℝ))-1/(p:ℝ)^2 else 1
let T : ℕ × ℕ → ℝ := fun p => if 0 < p.1 ∧ 0 < p.2 then
  ρ (p.1*p.2)*V p.1 1*V p.2 1 else 0
(∀ (a : ℕ) (u : ℚ), 0 < a → 0 < u → Summable (fun p => |g a u p|)) ∧
0 < S ∧ HasSum (fun a : ℕ => if a = 0 then 0 else V a 1) S ∧
Summable (fun p => |T p|) ∧ 0 < ρ 1 ∧ ρ 1*S^2 < (∑' p, T p) ∧
∀ r m A : ℕ, 0 < r → 0 < m → Nat.Coprime r m →
 0 ≤ ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 A,
  ρ (a*b*r*m)*V a ((r:ℚ)/(m:ℚ))*V b ((r:ℚ)/(m:ℚ))) := by
  intro mu c g V L f rho S T
  have he : T = wxT := by
    funext p
    rcases p with ⟨a,b⟩
    by_cases ha : a = 0
    · simp [T,ha,wxT,wxV1]
    by_cases hb : b = 0
    · simp [T,hb,wxT,wxV1]
    simp only [T,Nat.pos_of_ne_zero ha,Nat.pos_of_ne_zero hb,and_self,↓reduceIte,
      wxT,wxV1,ha,hb]
    rfl
  rw [he]
  refine ⟨fun a u ha _ => (vxGS a ha u).abs,wxStrict.1,wxHas1,wxTS.abs,wxRprod.2,wxLast,?_⟩
  intro r m A hr hm _
  simp_rw [mul_assoc (_*_) r m]
  exact wxNonneg A (r*m) (Nat.mul_pos hr hm) (fun i => wxV i ((r:ℚ)/m))
