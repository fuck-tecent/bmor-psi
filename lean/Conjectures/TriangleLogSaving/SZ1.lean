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
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Topology
noncomputable section

private def zzF : ArithmeticFunction ℝ :=
  ⟨fun d => if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, 1/((p:ℝ)-2) else 0,by simp⟩
private def zzW : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else ∏ p ∈ n.primeFactors, if 2 < p then 1 + 1/((p:ℝ)-2) else 1,by simp⟩
private def zzN : ArithmeticFunction ℝ := ⟨fun n => n,by simp⟩
private def zzG := (zzF.pmul zzN) * (μ : ArithmeticFunction ℝ)
private def zzg (n : ℕ) := zzG n / (n:ℝ)

private lemma zzFm : zzF.IsMultiplicative := by
  refine ⟨by simp [zzF],?_⟩
  intro m n h
  simp only [zzF,coe_mk,Nat.odd_mul,Nat.squarefree_mul h,h.primeFactors_mul,
    prod_union h.disjoint_primeFactors]
  split_ifs <;> simp_all
private lemma zzWm : zzW.IsMultiplicative := by
  refine ⟨by simp [zzW],?_⟩
  intro m n h
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  simp [zzW,hm,hn,h.primeFactors_mul,prod_union h.disjoint_primeFactors]
private lemma zzNm : zzN.IsMultiplicative := by
  exact ⟨by simp [zzN],by intros; simp [zzN]⟩
private lemma zzGm : zzG.IsMultiplicative :=
  (zzFm.pmul zzNm).mul isMultiplicative_moebius.intCast
private lemma zzGS (n : ℕ) : ∑ d ∈ n.divisors, zzG d = zzF n * n := by
  rw [← coe_mul_zeta_apply,zzG,mul_assoc,coe_moebius_mul_coe_zeta,mul_one]
  rfl

private lemma zzFp {p : ℕ} (hp : p.Prime) :
    zzF p = if 2 < p then 1/((p:ℝ)-2) else 0 := by
  by_cases h : 2 < p
  · simp [zzF,h,hp.odd_of_ne_two (by omega),hp.prime.squarefree,hp.primeFactors]
  · have := hp.two_le
    have hh : p = 2 := by omega
    subst p; norm_num [zzF]
private lemma zzFpp {p : ℕ} (hp : p.Prime) (k : ℕ) : zzF (p^(k+2)) = 0 := by
  simp [zzF,Nat.squarefree_pow_iff hp.ne_one (show k+2 ≠ 0 by omega)]

private lemma zzWS (n : ℕ) : zzW n = ∑ d ∈ n.divisors, zzF d := by
  have he : zzW = zzF * (ζ : ArithmeticFunction ℝ) := by
    apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ zzWm _
      (zzFm.mul isMultiplicative_zeta.natCast)).mpr
    intro p k hp
    rw [coe_mul_zeta_apply,Nat.sum_divisors_prime_pow hp]
    cases k with
    | zero => simp [zzWm.map_one,zzFm.map_one]
    | succ k =>
      rw [sum_range_succ',sum_range_succ']
      simp only [Nat.zero_add,zzFpp hp,sum_const_zero,pow_zero,pow_one,zzFm.map_one,zzFp hp]
      simp only [zzW,coe_mk,Nat.primeFactors_pow_succ,hp.primeFactors,
        pow_ne_zero _ hp.ne_zero,↓reduceIte,prod_singleton]
      split <;> ring
  rw [he,coe_mul_zeta_apply]

private lemma zzGp {p : ℕ} (hp : p.Prime) (k : ℕ) :
    zzG (p^(k+1)) = zzF (p^(k+1)) * ↑(p^(k+1)) - zzF (p^k) * ↑(p^k) := by
  have h := zzGS (p^(k+1))
  have h' := zzGS (p^k)
  rw [Nat.sum_divisors_prime_pow hp,sum_range_succ] at h
  rw [Nat.sum_divisors_prime_pow hp] at h'
  rw [← h,← h']
  ring
private lemma zzg1 : zzg 1 = 1 := by simp [zzg,zzGm.map_one]
private lemma zzgp {p : ℕ} (hp : p.Prime) :
    zzg p = if 2 < p then 2/((p:ℝ)*((p:ℝ)-2)) else -(1/2) := by
  have he := zzGp hp 0
  simp only [Nat.zero_add,pow_zero,pow_one,zzFm.map_one,zzFp hp,Nat.cast_one] at he
  rw [zzg,he]
  split_ifs with h
  · have h' : (2:ℝ) < p := by exact_mod_cast h
    field_simp; ring
  · have := hp.two_le
    have hh : p = 2 := by omega
    subst p; norm_num
private lemma zzgpp {p : ℕ} (hp : p.Prime) :
    zzg (p^2) = if 2 < p then -(1/((p:ℝ)*((p:ℝ)-2))) else 0 := by
  rw [zzg,zzGp hp 1,zzFpp hp 0,pow_one,zzFp hp]
  split_ifs with h
  · have h' : (2:ℝ) < p := by exact_mod_cast h
    push_cast; field_simp; ring
  · simp
private lemma zzg0 {p : ℕ} (hp : p.Prime) (k : ℕ) : zzg (p^(k+3)) = 0 := by
  rw [zzg,zzGp hp (k+2),zzFpp hp (k+1),zzFpp hp k]
  simp

private lemma zzLocal (u : ℕ → ℝ) (hu : ∀ k, u (k+3) = 0) :
    Summable u ∧ ∑' k, u k = u 0 + u 1 + u 2 := by
  have h : Summable u := (summable_nat_add_iff 3).mp (by simp [hu])
  refine ⟨h,?_⟩
  rw [← h.sum_add_tsum_nat_add 3]
  simp [hu,sum_range_succ]

private lemma zzSumTest (u U : ℕ → ℝ) (hn : ∀ n, 0 ≤ u n) (h0 : u 0 = 0)
    (h1 : u 1 = 1) (hm : ∀ {m n : ℕ}, m.Coprime n → u (m*n) = u m*u n)
    (ht : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, u (p^(k+3)) = 0)
    (hU : Summable U) (hu : ∀ n, 0 ≤ U n)
    (hb : ∀ p : ℕ, p.Prime → u p + u (p^2) ≤ U p) : Summable u := by
  refine summable_of_sum_range_le hn (c := Real.exp (∑' p, U p)) fun N => ?_
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := u) h1 hm (fun {p} hp => (zzLocal _ (by intro k; simp [ht hp])).1) N).2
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
      rw [(zzLocal _ (ht h)).2,pow_zero,pow_one,h1]
      linarith [hb p h,Real.add_one_le_exp (U p)]
    _ ≤ _ := by
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (hU.sum_le_tsum _ fun i _ => hu i)

private lemma zzgm {m n : ℕ} (h : m.Coprime n) : zzg (m*n) = zzg m * zzg n := by
  simp only [zzg,zzGm.map_mul_of_coprime h,Nat.cast_mul]
  exact (div_mul_div_comm _ _ _ _).symm

private lemma zzPrimeBd {p : ℕ} (hp : p.Prime) :
    |zzg p| + |zzg (p^2)| ≤ 9/(p:ℝ)^2 := by
  rw [zzgp hp,zzgpp hp]
  split_ifs with h
  · have ht : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    have hh : (2:ℝ) < p := by linarith
    rw [abs_neg,abs_of_pos (by positivity),abs_of_pos (by positivity)]
    field_simp
    linarith
  · have := hp.two_le
    obtain rfl : p = 2 := by omega
    norm_num

private lemma zzMoment {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1/2) :
    Summable fun n : ℕ => |zzg n| * (n:ℝ)^s := by
  apply zzSumTest _ (fun p => 9*(1/(p:ℝ)^(2-2*s))) (fun n => by positivity)
    (by simp [zzg]) (by simp [zzg1])
  · intro m n h
    rw [zzgm h,abs_mul,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
    ring
  · intro p hp k; simp [zzg0 hp]
  · exact (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 2-2*s)).mul_left _
  · intro n; positivity
  intro p hp
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h' : (0:ℝ) < p := by linarith
  rw [Real.rpow_sub h',Real.rpow_two, Nat.cast_pow]
  have he : ((p:ℝ)^2)^s = (p:ℝ)^(2*s) := by
    simpa using (Real.rpow_natCast_mul h'.le 2 s).symm
  rw [he]
  have hi := Real.rpow_le_rpow_of_exponent_le h (show s ≤ 2*s by linarith)
  calc
    _ ≤ (|zzg p| + |zzg (p^2)|) * (p:ℝ)^(2*s) := by
      rw [add_mul]
      gcongr
    _ ≤ _ := (mul_le_mul_of_nonneg_right (zzPrimeBd hp) (by positivity :
      0 ≤ (p:ℝ)^(2*s))).trans_eq (by field_simp)

private def zzQ (n : ℕ) := zzF n / (n:ℝ)
private lemma zzQm {m n : ℕ} (h : m.Coprime n) : zzQ (m*n) = zzQ m * zzQ n := by
  simp only [zzQ,zzFm.map_mul_of_coprime h,Nat.cast_mul]
  exact (div_mul_div_comm _ _ _ _).symm

private lemma zzFn (n : ℕ) : 0 ≤ zzF n := by
  simp only [zzF,coe_mk]
  split_ifs with h
  · apply prod_nonneg
    intro p hp
    have hl := (Nat.prime_of_mem_primeFactors hp).two_le
    have he : 2 ≤ (p:ℝ) := by exact_mod_cast hl
    exact div_nonneg zero_le_one (sub_nonneg.mpr he)
  · exact le_rfl
private lemma zzQn (n : ℕ) : 0 ≤ zzQ n := div_nonneg (zzFn n) (by positivity)
private lemma zzQ1 : zzQ 1 = 1 := by simp [zzQ,zzFm.map_one]
private lemma zzQ0 {p : ℕ} (hp : p.Prime) (k : ℕ) : zzQ (p^(k+2)) = 0 := by
  simp [zzQ,zzFpp hp]
private lemma zzQS : Summable zzQ := by
  refine zzSumTest _ (fun p => 9*(1/(p:ℝ)^2)) zzQn (by simp [zzQ]) zzQ1
    zzQm (fun {p} hp k => zzQ0 hp (k+1)) ?_ (fun n => by positivity) ?_
  · simpa using (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 2)).mul_left 9
  intro p hp
  rw [zzQ0 hp 0,add_zero]
  have hh := zzPrimeBd hp
  rw [zzgpp hp] at hh
  rw [zzQ,zzFp hp]
  split_ifs with h
  · have ht : (2:ℝ) < p := by exact_mod_cast h
    rw [ite_eq_left h,abs_neg,abs_of_pos (by positivity : 0 < 1/((p:ℝ)*(p-2)))] at hh
    rw [show 9 * (1/(p:ℝ)^2) = 9/(p:ℝ)^2 by ring]
    convert (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hh) using 1
    field_simp
  · rw [zero_div]; positivity

private def zzC := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
private lemma zzQsum : 0 < zzC ∧ HasSum zzQ (1/zzC) := by
  have hp : 0 < ∑' d, zzQ d := zzQS.tsum_pos zzQn 1 (by rw [zzQ1]; norm_num)
  have he := EulerProduct.eulerProduct_hasProd_mulIndicator zzQ1 (@zzQm) zzQS.norm
    (by simp [zzQ])
  have heq : zzC = (∑' d, zzQ d)⁻¹ := by
    unfold zzC
    refine HasProd.tprod_eq ?_
    refine (he.inv₀ hp.ne').congr_fun ?_
    intro p
    by_cases h : p.Prime
    · rw [Set.mulIndicator_of_mem (show p ∈ {p : ℕ | p.Prime} from h),
        (zzLocal _ (fun k => zzQ0 h (k+1))).2,pow_zero,pow_one,zzQ1,zzQ0 h 0,zzQ,zzFp h]
      by_cases hh : 2 < p
      · have ht : (2:ℝ) < p := by exact_mod_cast hh
        simp only [h,hh, and_self,↓reduceIte,add_zero]
        have hp1 : 0 < (p:ℝ)-1 := by linarith
        have hi : 0 < 1 + 1 / ((p:ℝ)-2) / p := by positivity
        rw [← one_div (1 + 1 / ((p:ℝ)-2) / p),eq_div_iff hi.ne']
        field_simp
        ring
      · simp [hh]
    · simp [Set.mulIndicator,h]
  rw [heq,one_div,inv_inv]
  exact ⟨inv_pos.mpr hp,zzQS.hasSum⟩

private lemma zzgs : Summable zzg := by
  apply Summable.of_norm
  simpa [Real.norm_eq_abs] using zzMoment (s := 0) le_rfl (by norm_num)

private lemma zzgsum : HasSum zzg (1/(2*zzC)) := by
  have he := EulerProduct.eulerProduct_hasProd_mulIndicator zzg1 (@zzgm) zzgs.norm
    (by simp [zzg])
  have hq := EulerProduct.eulerProduct_hasProd_mulIndicator zzQ1 (@zzQm) zzQS.norm
    (by simp [zzQ])
  have hm := (hasProd_ite_eq (2:ℕ) (1/2:ℝ)).mul hq
  have heq : (∑' d, zzg d) = 1/2 * (∑' n, zzQ n) := by
    apply he.unique
    refine hm.congr_fun ?_
    intro p
    by_cases h : p.Prime
    · have hh : p ∈ {p : ℕ | p.Prime} := h
      rw [Set.mulIndicator_of_mem hh,Set.mulIndicator_of_mem hh,
        (zzLocal (fun k => zzg (p^k)) (zzg0 h)).2,(zzLocal (fun k => zzQ (p^k)) (fun k => zzQ0 h (k+1))).2,
        pow_zero,pow_one,zzg1,zzQ1,zzQ0 h 0,zzQ,zzFp h,zzgp h,zzgpp h]
      by_cases ht : 2 < p
      · simp only [ht,show p ≠ 2 by omega,↓reduceIte]
        have hl : (2:ℝ) < p := by exact_mod_cast ht
        field_simp; ring
      · have := h.two_le
        obtain rfl : p = 2 := by omega
        norm_num
    · have hn : p ≠ 2 := by rintro rfl; exact h Nat.prime_two
      simp [Set.mulIndicator,h,hn]
  rw [zzQsum.2.tsum_eq] at heq
  convert zzgs.hasSum using 1
  rw [heq];ring

private def zzT (w : ℕ → ℝ) (p : ℕ × ℕ) := zzg p.1 * (1/(p.2:ℝ)) * w (p.1*p.2)
private lemma zzSplit (w : ℕ → ℝ) (hw : Summable (zzT w)) :
    HasSum (fun n => zzF n * w n) (∑' d : ℕ, zzg d * ∑' k : ℕ, 1/(k:ℝ) * w (d*k)) := by
  have he : (∑' d : ℕ, zzg d * ∑' k : ℕ, 1/(k:ℝ) * w (d*k)) = ∑' p, zzT w p := by
    rw [hw.tsum_prod]
    apply tsum_congr; intro d
    rw [← tsum_mul_left]
    exact tsum_congr fun k => by simp [zzT,mul_assoc]
  rw [he]
  refine (hw.hasSum.tsum_fiberwise (fun p : ℕ × ℕ => p.1*p.2)).congr_fun ?_
  intro n
  rw [tsum_subtype]
  by_cases hz : n = 0
  · subst n
    rw [ArithmeticFunction.map_zero,zero_mul]
    refine Eq.trans (show (0:ℝ) = ∑' _p : ℕ × ℕ, (0:ℝ) by simp) ?_
    apply tsum_congr
    rintro ⟨d,k⟩
    by_cases h : d = 0 ∨ k = 0
    · rcases h with rfl | rfl <;> simp [Set.indicator,zzT,zzg]
    · simp [Set.indicator,mul_eq_zero,h]
  rw [tsum_eq_sum (s := n.divisorsAntidiagonal)]
  · have hn : (n:ℝ) ≠ 0 := by exact_mod_cast hz
    have hf : zzF n = (∑ d ∈ n.divisors, zzG d)/(n:ℝ) := by rw [zzGS,mul_div_cancel_right₀ _ hn]
    rw [hf,sum_div,sum_mul,← Nat.sum_divisorsAntidiagonal
      (fun d _ => zzG d / (n:ℝ) * w n)]
    refine sum_congr rfl fun p hp => ?_
    have h := (Nat.mem_divisorsAntidiagonal.mp hp).1
    rw [Set.indicator_of_mem (show p ∈ (fun q : ℕ × ℕ => q.1*q.2) ⁻¹' {n} from h)]
    simp only [zzT,zzg,h]
    rw [← h,Nat.cast_mul]; simp only [div_eq_mul_inv,mul_inv]; ring
  · intro p hp
    exact Set.indicator_of_notMem (fun h => hp (Nat.mem_divisorsAntidiagonal.mpr ⟨h,hz⟩)) _

private lemma zzHarm (Y : ℕ) :
    (∑ n ∈ Icc 1 Y, zzF n) = ∑' d : ℕ, zzg d * (harmonic (Y/d) : ℝ) := by
  let w : ℕ → ℝ := fun n => if n ∈ Icc 1 Y then 1 else 0
  have hw : Summable (zzT w) := by
    apply summable_of_ne_finset_zero (s := (Icc 1 Y) ×ˢ (Icc 1 Y))
    rintro ⟨d,k⟩ h
    have hn : d*k ∉ Icc 1 Y := by
      intro hi
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
      have hd : 0 < d := Nat.pos_of_ne_zero (by intro hz; simp [hz] at h₁)
      have hk : 0 < k := Nat.pos_of_ne_zero (by intro hz; simp [hz] at h₁)
      exact h (mem_product.mpr ⟨mem_Icc.mpr ⟨hd,(Nat.le_mul_of_pos_right _ hk).trans h₂⟩,
        mem_Icc.mpr ⟨hk,(Nat.le_mul_of_pos_left _ hd).trans h₂⟩⟩)
    simp only [zzT,w,hn,↓reduceIte,mul_zero]
  have he := (zzSplit w hw).tsum_eq
  rw [tsum_eq_sum (s := Icc 1 Y) (fun n hn => by simp only [w,hn,↓reduceIte,mul_zero,mul_one])] at he
  calc
    _ = ∑ n ∈ Icc 1 Y, zzF n * w n := sum_congr rfl fun n hn => by simp only [w,hn,↓reduceIte,mul_zero,mul_one]
    _ = _ := he.trans (by
      apply tsum_congr; intro d
      by_cases hd : d = 0
      · simp [hd,zzg]
      have hm (k : ℕ) : d*k ∈ Icc 1 Y ↔ k ∈ Icc 1 (Y/d) := by
        rw [mem_Icc,mem_Icc,Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd),mul_comm k]
        have : 0 < d := Nat.pos_of_ne_zero hd
        simp only [Nat.one_le_iff_ne_zero,ne_eq,mul_eq_zero,hd,false_or]
      rw [tsum_eq_sum (s := Icc 1 (Y/d)) (fun k hk => by simp only [w,hm,hk,↓reduceIte,mul_zero]),
        harmonic_eq_sum_Icc,Rat.cast_sum]
      congr 1
      exact sum_congr rfl fun k hk => by simp only [w,hm,hk,↓reduceIte,mul_one,one_div,Rat.cast_inv,Rat.cast_natCast])

private def zzR (m : ℕ) := ∑' k : ℕ, if m < k then 1/(k:ℝ)^2 else 0
private lemma zzTail (Y : ℕ) :
    (∑' n : ℕ, if Y < n then zzQ n else 0) =
    ∑' d : ℕ, zzg d * (zzR (Y/d)/(d:ℝ)) := by
  let w : ℕ → ℝ := fun n => if Y < n then 1/(n:ℝ) else 0
  have hd : Summable (fun d : ℕ => zzg d / (d:ℝ)) := by
    refine Summable.of_norm_bounded zzgs.norm fun d => ?_
    by_cases h : d = 0
    · simp [h]
    have h' : (1:ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [norm_div,Real.norm_eq_abs (d:ℝ),abs_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_self (norm_nonneg _) h'
  have hk : Summable (fun k : ℕ => 1/(k:ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hw : Summable (zzT w) := by
    refine ((summable_mul_of_summable_norm hd.norm hk.norm).indicator
      {p : ℕ × ℕ | Y < p.1*p.2}).congr ?_
    rintro ⟨d,k⟩
    simp only [Set.indicator,Set.mem_setOf_eq,zzT,w,Nat.cast_mul]
    split <;> simp only [div_eq_mul_inv,mul_inv,inv_pow] <;> ring
  have he := (zzSplit w hw).tsum_eq
  refine Eq.trans ?_ (he.trans ?_)
  · apply tsum_congr; intro n
    simp only [w,zzQ];split <;> ring
  apply tsum_congr; intro d
  by_cases hz : d = 0
  · simp [hz,zzg]
  rw [zzR,← tsum_div_const]
  congr 1
  apply tsum_congr; intro k
  simp only [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hz),mul_comm k]
  simp only [w,Nat.cast_mul]
  split <;> simp only [div_eq_mul_inv,mul_inv,inv_pow] <;> ring

private lemma zzDiff (m : ℕ) :
    HasSum (fun k : ℕ => 1/((k:ℝ)+m+1) - 1/((k:ℝ)+m+1+1)) (1/((m:ℝ)+1)) := by
  have hh : Tendsto (fun k : ℕ => (k:ℝ)+m+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_atTop_add_const_right _ (m:ℝ) tendsto_natCast_atTop_atTop)
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => sub_nonneg.mpr
    (one_div_le_one_div_of_le (by positivity) (by linarith)))]
  have h := tendsto_const_nhds (x := 1/((m:ℝ)+1)) |>.sub (tendsto_inv_atTop_zero.comp hh)
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have ht := sum_range_sub (fun k : ℕ => 1/((k:ℝ)+m+1)) n
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add] at ht
  simp only [Function.comp_apply,Pi.sub_apply,one_div] at *
  simp_rw [show ∀ i : ℕ, (i:ℝ)+1+m+1 = i+m+1+1 by intro i;ring] at ht
  rw [sum_sub_distrib] at ht ⊢
  linarith

private lemma zzRsum (m : ℕ) :
    HasSum (fun k : ℕ => 1/((k:ℝ)+m+1)^2) (zzR m) := by
  have h : Summable (fun k : ℕ => if m < k then 1/(k:ℝ)^2 else 0) := by
    refine ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).indicator
      {k : ℕ | m < k}).congr ?_
    intro k; simp only [Set.indicator,Set.mem_setOf_eq]
  have he := h.sum_add_tsum_nat_add (m+1)
  rw [sum_eq_zero (fun k hk => if_neg (show ¬m < k from Nat.not_lt.mpr
    (Nat.le_of_lt_succ (mem_range.mp hk)))),zero_add] at he
  have ht := (summable_nat_add_iff (m+1)).mpr h
  rw [zzR,← he]
  refine ht.hasSum.congr_fun fun k => ?_
  rw [if_pos (by omega : m < k + (m+1))]
  push_cast;ring

private lemma zzRB (m : ℕ) :
    1/((m:ℝ)+1) ≤ zzR m ∧ zzR m ≤ 1/((m:ℝ)+1) + 1/((m:ℝ)+1)^2 := by
  have h (x : ℝ) (hx : 0 < x) :
      1/(x+1)^2 ≤ 1/x - 1/(x+1) ∧ 1/x - 1/(x+1) ≤ 1/x^2 := by
    constructor <;> field_simp <;> linarith
  refine ⟨hasSum_le (fun k : ℕ => (h ((k:ℝ)+m+1) (by positivity)).2) (zzDiff m) (zzRsum m),?_⟩
  have ha := zzRsum m
  have ht := ha.summable.tsum_eq_zero_add
  rw [ha.tsum_eq] at ht
  have hl := hasSum_le
    (fun k : ℕ => by push_cast; rw [show (k:ℝ)+1+m+1 = k+m+1+1 by ring];exact (h _ (by positivity)).1)
    ((summable_nat_add_iff 1).mpr ha.summable).hasSum (zzDiff m)
  simp only [Nat.cast_zero,zero_add] at ht
  linarith

private lemma zzFloor {Y d : ℕ} (hd : 0 < d) :
    ((Y/d:ℕ):ℝ) ≤ (Y:ℝ)/d ∧ (Y:ℝ)/d < ((Y/d:ℕ):ℝ)+1 := by
  refine ⟨Nat.cast_div_le,(div_lt_iff₀ (by positivity : (0:ℝ) < d)).mpr ?_⟩
  rw [add_mul,one_mul]
  exact_mod_cast Nat.lt_div_mul_add hd

private lemma zzScale {x s : ℝ} {m : ℕ} (hx : 0 < x) (hm : (m:ℝ) ≤ x)
    (hm' : x < m+1) (hs : 0 < s) (hs' : s < 1/2) :
    1/((m:ℝ)+1) ≤ x^(-s) := by
  rw [Real.rpow_neg hx.le,one_div]
  refine inv_anti₀ (by positivity) ?_
  calc
    _ ≤ ((m:ℝ)+1)^s := Real.rpow_le_rpow hx.le hm'.le hs.le
    _ ≤ _ := by simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (m:ℝ)+1 by simp) (show s ≤ 1 by linarith)

private lemma zzRx {x s : ℝ} {m : ℕ} (hx : 0 < x) (hm : (m:ℝ) ≤ x)
    (hm' : x < m+1) (hs : 0 < s) (hs' : s < 1/2) :
    |x*zzR m - 1| ≤ x^(-s) := by
  have h := zzRB m
  refine le_trans (abs_le.mpr ⟨?_,?_⟩) (zzScale hx hm hm' hs hs')
  · have he := mul_le_mul hm h.1 (by positivity) hx.le
    have hh : (m:ℝ)*(1/(m+1)) = 1-1/((m:ℝ)+1) := by field_simp <;> ring
    linarith
  · have he := mul_le_mul hm'.le h.2 ((by positivity : 0 ≤ 1/((m:ℝ)+1)).trans h.1) (by positivity)
    have hh : ((m:ℝ)+1)*(1/(m+1)+1/((m:ℝ)+1)^2) = 1+1/((m:ℝ)+1) := by field_simp <;> ring
    linarith

private lemma zzHx {x s : ℝ} {m : ℕ} (hx : 0 < x) (hm : (m:ℝ) ≤ x)
    (hm' : x < m+1) (hs : 0 < s) (hs' : s < 1/2) :
    |(harmonic m : ℝ) - (Real.log x + Real.eulerMascheroniConstant)| ≤ (2+1/s)*x^(-s) := by
  by_cases hz : m = 0
  · subst m; simp only [Nat.cast_zero,zero_add] at hm'
    simp only [harmonic_zero,Rat.cast_zero,zero_sub,abs_neg]
    have hl := Real.log_le_rpow_div (inv_nonneg.mpr hx.le) hs
    rw [Real.log_inv,Real.inv_rpow hx.le,← Real.rpow_neg hx.le] at hl
    have hi : 1 ≤ x^(-s) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hx hm'.le (show -s ≤ 0 by linarith)
    have ha := Real.log_nonpos hx.le hm'.le
    have hb := Real.one_half_lt_eulerMascheroniConstant
    have hc := Real.eulerMascheroniConstant_lt_two_thirds
    rw [add_mul,one_div,inv_mul_eq_div]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hp : (1:ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hz
  have ht : (0:ℝ) < m := by linarith
  have hl := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant m
  have hu := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' m
  simp only [Real.eulerMascheroniSeq,Real.eulerMascheroniSeq',hz,↓reduceIte] at hl hu
  have ha := Real.log_le_log ht hm
  have hb := Real.log_le_log hx hm'.le
  have hc := Real.log_le_sub_one_of_pos (show 0 < ((m:ℝ)+1)/m by positivity)
  rw [Real.log_div (by positivity) ht.ne',add_div,div_self ht.ne'] at hc
  have hd : 1/(m:ℝ) ≤ 2*(1/((m:ℝ)+1)) := by field_simp;linarith
  have he := zzScale hx hm hm' hs hs'
  have hf : 0 ≤ 1/s*x^(-s) := by positivity
  rw [add_mul]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private lemma zzPower {Y d : ℕ} (hy : 0 < Y) (hd : 0 < d) (s : ℝ) :
    ((Y:ℝ)/d)^(-s) = (d:ℝ)^s * (Y:ℝ)^(-s) := by
  rw [Real.div_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity : (0:ℝ) ≤ d),
    div_inv_eq_mul,mul_comm]

private def zzB := ∑' d : ℕ, zzg d * (Real.eulerMascheroniConstant - Real.log d)
private lemma zzLogg : Summable fun d : ℕ => zzg d * (Real.eulerMascheroniConstant - Real.log d) := by
  have h : Summable fun d : ℕ => zzg d * Real.log d := by
    refine Summable.of_norm_bounded ((zzMoment (s := 1/4) (by norm_num) (by norm_num)).mul_right 4) ?_
    intro d
    by_cases hd : d = 0
    · simp [hd]
    have ht : (1:ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.log_nonneg ht),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    linarith [Real.log_le_rpow_div (Nat.cast_nonneg d : (0:ℝ) ≤ d) (show (0:ℝ) < 1/4 by norm_num)]
  simp_rw [mul_sub]
  exact (zzgs.mul_right _).sub h

private def zzM (s : ℝ) := ∑' d : ℕ, |zzg d| * (d:ℝ)^s
private lemma zzErr {s : ℝ} (hs : 0 < s) (hs' : s < 1/2)
    (A V : ℕ → ℝ) (t D : ℝ) (hv : HasSum V t)
    (hb : ∀ d : ℕ, |A d - V d| ≤ |zzg d| * (d:ℝ)^s * D) :
    |(∑' d, A d) - t| ≤ zzM s * D := by
  have hm := (zzMoment hs.le hs').mul_right D
  have he : Summable (fun d => A d - V d) := by
    exact Summable.of_norm_bounded hm fun d => by rw [Real.norm_eq_abs]; exact hb d
  have ha : Summable A := by simpa using he.add hv.summable
  rw [← hv.tsum_eq,← ha.tsum_sub hv.summable,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm he.norm).trans ?_
  rw [zzM,← tsum_mul_right]
  exact he.norm.tsum_le_tsum (fun d => by rw [Real.norm_eq_abs];exact hb d) hm

private def zzc := 1/(2*zzC)
private lemma zzAsym {s : ℝ} (hs : 0 < s) (hs' : s < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 0 < Y →
      |(∑ n ∈ Icc 1 Y, zzF n) - zzc*Real.log Y - zzB| ≤ C*(Y:ℝ)^(-s) ∧
      |(∑' n : ℕ, if Y < n then zzQ n else 0) - zzc/(Y:ℝ)| ≤ C*(Y:ℝ)^(-1-s) := by
  have hm : 0 ≤ zzM s := tsum_nonneg fun n => by positivity
  refine ⟨(zzM s+1)*(2+1/s),by positivity,?_⟩
  intro Y hy
  have hyp : (0:ℝ) < Y := by positivity
  constructor
  · rw [zzHarm,sub_sub]
    refine le_trans (zzErr hs hs' _ _ _ ((2+1/s)*(Y:ℝ)^(-s))
      ((zzgsum.mul_right (Real.log Y)).add zzLogg.hasSum) ?_) ?_
    · intro d
      by_cases hz : d = 0
      · simp [hz,zzg]
      have hd := Nat.pos_of_ne_zero hz
      have ht := zzHx (div_pos hyp (by positivity : (0:ℝ) < d)) (zzFloor hd).1 (zzFloor hd).2 hs hs'
      rw [Real.log_div hyp.ne' (by positivity),zzPower hy hd] at ht
      convert mul_le_mul_of_nonneg_left ht (abs_nonneg (zzg d)) using 1
      · rw [← abs_mul]; congr 1; ring
      · ring
    · rw [← mul_assoc]
      gcongr
      linarith
  · rw [zzTail]
    refine le_trans (zzErr hs hs' _ _ _ ((Y:ℝ)^(-1-s))
      (zzgsum.div_const (Y:ℝ)) ?_) ?_
    · intro d
      by_cases hz : d = 0
      · simp [hz,zzg]
      have hd := Nat.pos_of_ne_zero hz
      have ht := zzRx (div_pos hyp (by positivity : (0:ℝ) < d)) (zzFloor hd).1 (zzFloor hd).2 hs hs'
      rw [zzPower hy hd] at ht
      rw [sub_eq_add_neg (-1:ℝ),Real.rpow_add hyp,Real.rpow_neg_one]
      convert mul_le_mul_of_nonneg_left ht (abs_nonneg (zzg d / (Y:ℝ))) using 1
      · rw [← abs_mul]; congr 1;field_simp
      · rw [abs_div,abs_of_pos hyp];ring
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [show 0 ≤ 1/s by positivity]

private lemma zzCount (Y d : ℕ) (hd : 0 < d) :
    ((Icc 1 Y).filter (fun n => d ∣ n)).card = Y/d := by
  have h : (Icc 1 Y).filter (fun n => d ∣ n) = (Icc 1 (Y/d)).image (fun k => k*d) := by
    ext n
    simp only [mem_filter,mem_Icc,mem_image,Nat.le_div_iff_mul_le hd]
    constructor
    · rintro ⟨⟨hn,hy⟩,h⟩
      have he := Nat.div_mul_cancel h
      exact ⟨n/d,⟨Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at he;omega),
        he.symm ▸ hy⟩,he⟩
    · rintro ⟨k,⟨hk,hy⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hk hd,hy⟩,dvd_mul_left d k⟩
  rw [h,card_image_of_injective _ (fun i j he => Nat.eq_of_mul_eq_mul_right hd he)]
  simp

private lemma zzPrefix (Y : ℕ) :
    ∑ n ∈ Icc 1 Y, zzW n = ∑ d ∈ Icc 1 Y, zzF d * ((Y/d:ℕ):ℝ) := by
  have h (n : ℕ) (hn : n ∈ Icc 1 Y) :
      zzW n = ∑ d ∈ Icc 1 Y, if d ∣ n then zzF d else 0 := by
    rw [zzWS,← sum_filter]
    congr 1
    ext d
    obtain ⟨hn,hy⟩ := mem_Icc.mp hn
    simp only [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,(Nat.le_of_dvd hn h.1).trans hy⟩,h.1⟩,
      fun h => ⟨h.2,by omega⟩⟩
  rw [sum_congr rfl h,sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter,sum_const,zzCount Y d (mem_Icc.mp hd).1,nsmul_eq_mul,mul_comm]

private lemma zzQsplit (Y : ℕ) :
    1/zzC = (∑ d ∈ Icc 1 Y, zzQ d) + (∑' d : ℕ, if Y < d then zzQ d else 0) := by
  have h := zzQS.indicator {d : ℕ | Y < d}
  have he := zzQS.sub h
  have ht := he.tsum_add h
  simp only [sub_add_cancel] at ht
  rw [← zzQsum.2.tsum_eq,ht]
  congr 1
  · rw [tsum_eq_sum (s := Icc 1 Y)]
    · refine sum_congr rfl fun d hd => ?_
      rw [Set.indicator_of_notMem (show d ∉ {d : ℕ | Y < d} from not_lt.mpr (mem_Icc.mp hd).2),sub_zero]
    intro d hd
    by_cases hz : d = 0
    · simp [hz,zzQ,Set.indicator]
    have hlt : Y < d := by simp only [mem_Icc] at hd;omega
    rw [Set.indicator_of_mem (show d ∈ {d : ℕ | Y < d} from hlt),sub_self]
  · apply tsum_congr; intro d; simp only [Set.indicator,Set.mem_setOf_eq]

private lemma zzDiscrep (Y : ℕ) :
    |(∑ n ∈ Icc 1 Y, zzW n) - (Y:ℝ)/zzC| ≤
    (∑ d ∈ Icc 1 Y, zzF d) + (Y:ℝ) * |∑' d : ℕ, if Y < d then zzQ d else 0| := by
  rw [zzPrefix,show (Y:ℝ)/zzC = Y*(1/zzC) by ring,zzQsplit Y,mul_add,← sub_sub,mul_sum,
    ← sum_sub_distrib]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
    have h := zzFloor (Y := Y) (d := d) (mem_Icc.mp hd).1
    rw [zzQ,show zzF d * ((Y/d:ℕ):ℝ) - (Y:ℝ) * (zzF d/d) =
      zzF d * (((Y/d:ℕ):ℝ) - (Y:ℝ)/d) by ring,abs_mul,abs_of_nonneg (zzFn d)]
    have ht : |((Y/d:ℕ):ℝ) - (Y:ℝ)/d| ≤ 1 := abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩
    exact (mul_le_mul_of_nonneg_left ht (zzFn d)).trans_eq (mul_one _)
  · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg Y : (0:ℝ) ≤ Y)]

private lemma zzPrefixBound : ∃ D : ℝ, 0 < D ∧ ∀ Y : ℕ,
    |(∑ n ∈ Icc 1 Y, zzW n) - (Y:ℝ)/zzC| ≤ D*(1+Real.log Y) := by
  obtain ⟨C,hc,h⟩ := zzAsym (s := 1/4) (by norm_num) (by norm_num)
  have hcc : 0 < zzc := by unfold zzc; have := zzQsum.1;positivity
  refine ⟨2*C + 2*zzc + |zzB|,by positivity,?_⟩
  intro Y
  by_cases hz : Y = 0
  · subst Y; simp; positivity
  have hy := Nat.pos_of_ne_zero hz
  have hp : (1:ℝ) ≤ Y := by exact_mod_cast hy
  have hl := Real.log_nonneg hp
  have he : (Y:ℝ)^(-(1/4:ℝ)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hp (show -(1/4:ℝ) ≤ 0 by norm_num)
  have hf := (abs_le.mp (h Y hy).1).2
  have hg := (abs_le.mp (h Y hy).2).2
  have ht : 0 ≤ ∑' d : ℕ, if Y < d then zzQ d else 0 :=
    tsum_nonneg fun d => by split <;> simp [zzQn]
  refine (zzDiscrep Y).trans ?_
  rw [abs_of_nonneg ht]
  have hh := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg Y)
  rw [mul_sub,mul_div_cancel₀ _ (by positivity : (Y:ℝ) ≠ 0),
    sub_eq_add_neg (-1:ℝ),Real.rpow_add (by positivity : (0:ℝ) < Y),Real.rpow_neg_one,
    show (Y:ℝ)*(C*((Y:ℝ)⁻¹*(Y:ℝ)^(-(1/4:ℝ)))) = C*(Y:ℝ)^(-(1/4:ℝ)) by field_simp] at hh
  nlinarith [mul_le_mul_of_nonneg_left he hc.le,le_abs_self zzB,
    mul_nonneg (abs_nonneg zzB) hl]

private def zzS (n : ℕ) := if 2 ∣ n then 2*zzC*zzW n else 0
private lemma zzEven (n : ℕ) : zzS (2*n) = 2*zzC*zzW n := by
  rw [zzS,if_pos (dvd_mul_right _ _)]
  by_cases hn : n = 0
  · simp [hn]
  congr 1
  simp only [zzW,coe_mk,mul_ne_zero (by norm_num : 2 ≠ (0:ℕ)) hn,hn,↓reduceIte,
    Nat.primeFactors_mul (by norm_num : 2 ≠ (0:ℕ)) hn,Nat.prime_two.primeFactors,
    singleton_union]
  by_cases h : 2 ∈ n.primeFactors
  · rw [insert_eq_of_mem h]
  · rw [prod_insert h];simp

private lemma zzSsum (Y : ℕ) :
    ∑ n ∈ Icc 1 Y, zzS n = 2*zzC*∑ k ∈ Icc 1 (Y/2), zzW k := by
  have h : (Icc 1 Y).filter (fun n => 2 ∣ n) = (Icc 1 (Y/2)).image (fun k => 2*k) := by
    ext n
    simp only [mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨hn,hy⟩,⟨k,hk⟩⟩
      exact ⟨k,by omega⟩
    · rintro ⟨k,⟨hk,hy⟩,rfl⟩
      exact ⟨by omega,dvd_mul_right _ _⟩
  rw [← sum_filter_of_ne (p := fun n => 2 ∣ n) (by
    intro n hn hne; by_contra hh;exact hne (by simp [zzS,hh])),h,
    sum_image (by intro i _ j _ he;exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) he),mul_sum]
  exact sum_congr rfl fun n _ => zzEven n

private lemma zzInterval (F : ℕ → ℝ) (c D : ℝ) (hd : 0 < D)
    (hf : ∀ Y : ℕ, |(∑ n ∈ Icc 1 Y, F n) - (Y:ℝ)*c| ≤ D*(1+Real.log Y))
    (a H : ℕ) (hh : 0 < H) :
    |(∑ n ∈ Ioc a (a+H), F n) - (H:ℝ)*c| ≤ 6*D*Real.log (2*((a:ℝ)+H)) := by
  let L := Real.log (2*((a:ℝ)+H))
  have hp : (1:ℝ) ≤ H := by exact_mod_cast hh
  have hl : 1/2 ≤ L := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ 2*((a:ℝ)+H) by linarith)
    unfold L;linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have hb (Y : ℕ) (hy : Y ≤ a+H) : |(∑ n ∈ Icc 1 Y, F n) - (Y:ℝ)*c| ≤ 3*D*L := by
    have he : Real.log Y ≤ L := by
      by_cases h : Y = 0
      · rw [h,Nat.cast_zero,Real.log_zero];linarith
      apply Real.log_le_log (by positivity)
      have h' : (Y:ℝ) ≤ a+H := by exact_mod_cast hy
      linarith
    exact (hf Y).trans (by nlinarith)
  have hu : Icc 1 (a+H) = Icc 1 a ∪ Ioc a (a+H) := by
    ext i; simp only [mem_Icc,mem_Ioc,mem_union];omega
  have ht := hb (a+H) le_rfl
  rw [hu,sum_union (by simp only [disjoint_left,mem_Icc,mem_Ioc];omega),Nat.cast_add] at ht
  change _ ≤ 6*D*L
  rw [abs_le] at ht ⊢
  constructor <;> linarith [(abs_le.mp (hb a (by omega))).1,(abs_le.mp (hb a (by omega))).2]

private lemma zzAll :
    ∃ C : ℝ, 0 < C ∧ ∀ a H : ℕ, 0 < H →
      let I := Ioc a (a+H)
      let B := C * Real.log (2*((a:ℝ)+(H:ℝ)))
      |(∑ n ∈ I, zzW n) - (H:ℝ)/zzC| ≤ B ∧ |(∑ n ∈ I, zzS n) - (H:ℝ)| ≤ B ∧
      |(∑ n ∈ I, zzS (2*n)) - 2*(H:ℝ)| ≤ B ∧ (∑ n ∈ I, zzS (2*n-1)) = 0 := by
  obtain ⟨D,hd,h⟩ := zzPrefixBound
  have hc := zzQsum.1
  let K := D + 2*zzC*D + 1
  have hk : 0 < K := by unfold K;positivity
  have hl (Y : ℕ) : 0 ≤ Real.log Y := by
    by_cases hy : Y = 0
    · simp [hy]
    exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hy)
  have hw (Y : ℕ) : |(∑ n ∈ Icc 1 Y, zzW n) - (Y:ℝ)*(1/zzC)| ≤ K*(1+Real.log Y) := by
    rw [← mul_div_assoc,mul_one]
    exact (h Y).trans (mul_le_mul_of_nonneg_right (by unfold K;nlinarith) (by linarith [hl Y]))
  have he (Y : ℕ) :
      |(∑ n ∈ Icc 1 Y, zzS (2*n)) - (Y:ℝ)*2| ≤ 2*zzC*D*(1+Real.log Y) := by
    simp_rw [zzEven]
    rw [← mul_sum,show (Y:ℝ)*2 = 2*zzC*((Y:ℝ)/zzC) by field_simp,← mul_sub,abs_mul,
      abs_of_pos (by positivity : 0 < 2*zzC),mul_assoc (2*zzC) D]
    exact mul_le_mul_of_nonneg_left (h Y) (by positivity)
  have hs (Y : ℕ) : |(∑ n ∈ Icc 1 Y, zzS n) - (Y:ℝ)*1| ≤ K*(1+Real.log Y) := by
    have ht := he (Y/2)
    simp_rw [zzEven] at ht
    rw [← mul_sum] at ht
    have hlog : Real.log (Y/2:ℕ) ≤ Real.log Y := by
      by_cases hz : Y/2 = 0
      · rw [hz,Nat.cast_zero,Real.log_zero];exact hl Y
      exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.div_le_self _ _))
    have hb := ht.trans (mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) (by positivity))
    have hv : ((Y/2:ℕ):ℝ)*2 ≤ Y := by exact_mod_cast (show Y/2*2 ≤ Y by omega)
    have hv' : (Y:ℝ) ≤ ((Y/2:ℕ):ℝ)*2+1 := by exact_mod_cast (show Y ≤ Y/2*2+1 by omega)
    rw [zzSsum,mul_one]
    rw [abs_le] at hb ⊢
    unfold K
    constructor <;> nlinarith [hl Y]
  refine ⟨6*K,by positivity,?_⟩
  intro a H hh I B
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [mul_one_div] using zzInterval _ _ _ hk hw a H hh
  · simpa only [mul_one] using zzInterval _ _ _ hk hs a H hh
  · have ht (Y : ℕ) := (he Y).trans (mul_le_mul_of_nonneg_right (show 2*zzC*D ≤ K by
      unfold K;linarith) (by linarith [hl Y] : 0 ≤ 1+Real.log Y))
    simpa only [mul_comm (H:ℝ) 2] using zzInterval _ _ _ hk ht a H hh
  · refine sum_eq_zero fun n hn => ?_
    have ha := (mem_Ioc.mp hn).1
    rw [zzS,if_neg (by omega)]

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SZ1 : (let C₂ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
let W : ℕ → ℝ := fun n => ∏ p ∈ n.primeFactors, if 2 < p then 1 + 1 / ((p:ℝ)-2) else 1
let S : ℕ → ℝ := fun n => if 2 ∣ n then 2*C₂*W n else 0
let f : ℕ → ℝ := fun d => if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, 1/((p:ℝ)-2) else 0
let c : ℝ := 1/(2*C₂)
0 < C₂ ∧ (∀ n : ℕ, 0 < n → W n = ∑ d ∈ n.divisors, f d) ∧
HasSum (fun d : ℕ => f d / (d:ℝ)) (1/C₂) ∧
(∃ b : ℝ, ∀ s : ℝ, 0 < s → s < 1/2 → ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 0 < Y →
  |(∑ d ∈ Finset.Icc 1 Y, f d) - c*Real.log Y - b| ≤ C*(Y:ℝ)^(-s) ∧
  |(∑' d : ℕ, if Y < d then f d / (d:ℝ) else 0) - c/(Y:ℝ)| ≤ C*(Y:ℝ)^(-1-s)) ∧
(∃ C : ℝ, 0 < C ∧ ∀ a H : ℕ, 0 < H →
  let I := Finset.Ioc a (a+H)
  let B := C * Real.log (2*((a:ℝ)+(H:ℝ)))
  |(∑ n ∈ I, W n) - (H:ℝ)/C₂| ≤ B ∧ |(∑ n ∈ I, S n) - (H:ℝ)| ≤ B ∧
  |(∑ n ∈ I, S (2*n)) - 2*(H:ℝ)| ≤ B ∧ (∑ n ∈ I, S (2*n-1)) = 0)) := by
  intro C₂ W S f c
  have hw (n : ℕ) (hn : 0 < n) : W n = zzW n := by
    simp only [zzW,coe_mk,hn.ne',↓reduceIte,W]
  have hs (n : ℕ) (hn : 0 < n) : S n = zzS n := by
    unfold S zzS
    rw [hw n hn]
    rfl
  refine ⟨zzQsum.1,fun n hn => (hw n hn).trans (zzWS n),zzQsum.2,
    ⟨zzB,fun s hs ht => zzAsym hs ht⟩,?_⟩
  obtain ⟨C,hc,h⟩ := zzAll
  refine ⟨C,hc,?_⟩
  intro a H hh I B
  have hp (n : ℕ) (hn : n ∈ I) : 0 < n := by have := (mem_Ioc.mp hn).1;omega
  rw [sum_congr (s₁ := I) rfl (fun n hn => hw n (hp n hn)),
    sum_congr (s₁ := I) rfl (fun n hn => hs n (hp n hn)),
    sum_congr (s₁ := I) rfl (fun n hn => hs (2*n) (by have := hp n hn;omega)),
    sum_congr (s₁ := I) rfl (fun n hn => hs (2*n-1) (by have := hp n hn;omega))]
  exact h a H hh
