import Conjectures.TriangleLogSaving.Z081.PrimeGap186Defect
import Mathlib

namespace LamSieve

noncomputable def L (d : ℕ) : ℝ :=
  if 1 ≤ d ∧ Odd d ∧ Squarefree d
  then ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 2))
  else 0

end LamSieve

namespace LamSieve
open ArithmeticFunction Finset
noncomputable section

def f : ArithmeticFunction ℝ := prodPrimeFactors (fun p => 6 / (p:ℝ))

def w : ArithmeticFunction ℝ := ⟨fun d => f d / (d:ℝ),by simp⟩

theorem f_nn (n : ℕ) : 0 ≤ f n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [f,prodPrimeFactors_apply hn]
  exact prod_nonneg fun _ _ => by positivity

theorem w_nn (n : ℕ) : 0 ≤ w n :=
  div_nonneg (f_nn n) (Nat.cast_nonneg _)

theorem f_mul : f.IsMultiplicative :=
  IsMultiplicative.prodPrimeFactors _

theorem w_mul : w.IsMultiplicative := by
  constructor
  · simp [w,f_mul.map_one]
  intro m n hmn
  simp only [w,coe_mk,f_mul.map_mul_of_coprime hmn,Nat.cast_mul,div_mul_div_comm]

theorem prime_ge {n p : ℕ} (hn : Odd n) (hp : p ∈ n.primeFactors) : 3 ≤ (p:ℝ) := by
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hne : p ≠ 2 := by rintro rfl; exact hn.not_two_dvd_nat hd
  have h2 := pr.two_le
  exact_mod_cast (show 3 ≤ p by omega)

theorem L_nn (n : ℕ) : 0 ≤ L n := by
  unfold L
  split
  · rename_i h
    exact prod_nonneg fun p hp => div_nonneg (by norm_num) (by linarith [prime_ge h.2.1 hp])
  · exact le_rfl

theorem L_divisor (n : ℕ) (hn : 1 ≤ n) :
    L n ≤ (∑ d ∈ n.divisors, f d) / (n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold L
  split
  · rename_i h
    rw [le_div_iff₀ hn', ← f_mul.prodPrimeFactors_one_add_of_squarefree h.2.2]
    have hnprod : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ) := by
      rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree h.2.2]
    rw [hnprod, ← prod_mul_distrib]
    apply prod_le_prod₀
    · intro p hp
      exact mul_nonneg (div_nonneg (by norm_num) (by linarith [prime_ge h.2.1 hp])) (by positivity)
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have h3 := prime_ge h.2.1 hp
    rw [f,prodPrimeFactors_apply pr.ne_zero,pr.primeFactors,prod_singleton]
    have h1 : 0 < (p:ℝ) := by linarith
    have h2 : 0 < (p:ℝ)-2 := by linarith
    field_simp
    nlinarith
  · exact div_nonneg (sum_nonneg fun d _ => f_nn d) hn'.le

theorem prime_sum {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    ∑ j ∈ range (k+1), w (p^j) ≤ Real.exp (12 / (p:ℝ)^2) := by
  have h2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hl (j : ℕ) : w (p^(j+1)) = 6 / (p:ℝ)^2 * ((p:ℝ)⁻¹)^j := by
    simp only [w,coe_mk,f,prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_pow_succ, hp.primeFactors,prod_singleton, Nat.cast_pow]
    rw [inv_pow,pow_succ]
    ring
  have hle : (p:ℝ)⁻¹ ≤ 1/2 := by
    simpa using one_div_le_one_div_of_le (by norm_num) h2
  have hs : (∑ j ∈ range k, ((p:ℝ)⁻¹)^j) ≤ 2 := by
    have hn : (0:ℝ) ≤ 1/2 := by norm_num
    have hr : (1:ℝ)/2 < 1 := by norm_num
    calc
      _ ≤ ∑ j ∈ range k, ((1:ℝ)/2)^j :=
        sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) hle j
      _ ≤ ∑' j : ℕ, ((1:ℝ)/2)^j :=
        (summable_geometric_of_lt_one hn hr).sum_le_tsum _ (fun _ _ => by positivity)
      _ = 2 := by rw [tsum_geometric_of_lt_one hn hr]; norm_num
  rw [sum_range_succ',pow_zero,w_mul.map_one]
  simp_rw [hl, ← Finset.mul_sum]
  refine le_trans ?_ (Real.add_one_le_exp _)
  apply add_le_add_left
  exact (mul_le_mul_of_nonneg_left hs (show 0 ≤ 6 / (p:ℝ)^2 by positivity)).trans_eq (by ring)

theorem w_bound : ∃ B : ℝ, 0 < B ∧ ∀ M : ℕ, (∑ d ∈ Icc 1 M, w d) ≤ B := by
  let u := fun p : ℕ => 12 / (p:ℝ)^2
  have hu : Summable u := by
    simpa only [u,div_eq_mul_inv] using
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2:ℕ))).mul_left (12:ℝ)
  refine ⟨Real.exp (∑' p, u p),Real.exp_pos _,?_⟩
  intro M
  have hm := Nat.factorial_ne_zero M
  have hsub : Icc 1 M ⊆ M.factorial.divisors := by
    intro d hd
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial h1 h2,hm⟩
  apply (sum_le_sum_of_subset_of_nonneg (f:=fun d => w d) hsub (fun d _ _ => w_nn d)).trans
  have hmult := w_mul.mul isMultiplicative_zeta.natCast
  rw [← coe_mul_zeta_apply, hmult.multiplicative_factorization _ hm, Finsupp.prod,
    Nat.support_factorization]
  apply le_trans (b := ∏ p ∈ M.factorial.primeFactors, Real.exp (u p))
  · apply prod_le_prod₀
    · intro p _
      rw [coe_mul_zeta_apply]
      exact sum_nonneg fun d _ => w_nn d
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow pr]
    exact prime_sum pr _
  rw [← Real.exp_sum]
  exact Real.exp_le_exp.mpr (hu.sum_le_tsum _ fun p _ => by dsimp [u]; positivity)

end
end LamSieve

namespace LamSieve
open Finset

theorem switch_bound (M Y : ℕ) (a : ℕ → ℕ → ℝ) (b : ℕ → ℕ → ℝ)
    (hb : ∀ d q, 0 ≤ b d q)
    (ha : ∀ n d : ℕ, Y < n → d ∈ n.divisors → a n d ≤ b d (n/d)) :
    (∑ n ∈ Ioc Y M, ∑ d ∈ n.divisors, a n d) ≤
      ∑ d ∈ Icc 1 M, ∑ q ∈ Ioc (Y / d) M, b d q := by
  rw [sum_sigma',sum_sigma']
  let e : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.2,x.1 / x.2⟩
  let r := fun x : (Σ _ : ℕ, ℕ) => (⟨x.1*x.2,x.1⟩ : Σ _ : ℕ, ℕ)
  have hi : Set.LeftInvOn r e ↑((Ioc Y M).sigma (fun n : ℕ => n.divisors)) := by
    intro x hx
    obtain ⟨_,h⟩ := mem_sigma.mp hx
    dsimp [r,e]
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h)]
  refine sum_le_sum_of_injOn e hi.injOn ?_ ?_ (fun x _ _ => hb _ _)
  · intro x hx
    obtain ⟨⟨n,d⟩, hnd,rfl⟩ := mem_image.mp hx
    obtain ⟨hn,hd⟩ := mem_sigma.mp hnd
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
    have hd' : 0 < d := Nat.pos_of_mem_divisors hd
    simp only [e,mem_sigma,mem_Icc,mem_Ioc]
    refine ⟨⟨hd',(Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)).trans hn₂⟩,
      (Nat.div_lt_iff_lt_mul hd').mpr ?_,(Nat.div_le_self _ _).trans hn₂⟩
    rwa [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
  · intro x hx
    obtain ⟨hn,hd⟩ := mem_sigma.mp hx
    exact ha x.1 x.2 (mem_Ioc.mp hn).1 hd

theorem tail_sq (K M : ℕ) (hm : K ≤ M) :
    ∑ q ∈ Ioc K M, (1 / (q:ℝ)^2) ≤ 2 / ((K:ℝ)+1) := by
  let u := fun i : ℕ => 2 / (i:ℝ)
  calc
    _ ≤ ∑ q ∈ Ioc K M, (u q - u (q+1)) := by
      apply sum_le_sum
      intro q hq
      have h : (1:ℝ) ≤ q := by exact_mod_cast (Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (mem_Ioc.mp hq).1))
      have h0 : (0:ℝ) < q := by linarith
      dsimp only [u]
      rw [Nat.cast_add,Nat.cast_one]
      field_simp
      nlinarith
    _ = u (K+1) - u (M+1) := by
      rw [show Ioc K M = Ico (K+1) (M+1) by ext i; simp]
      rw [sum_Ico_eq_sub _ (Nat.succ_le_succ hm)]
      have ht (n : ℕ) : (∑ i ∈ range n, (u i - u (i+1))) = u 0 - u n := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [sum_range_succ,ih]
          ring
      rw [ht,ht]
      ring
    _ ≤ _ := by
      have hu : 0 ≤ u (M+1) := by dsimp [u]; positivity
      exact (sub_le_self _ hu).trans_eq (by simp [u])

end LamSieve

namespace LamSieve

open Finset

private theorem multiples (a H d : ℕ) (hd : 1 ≤ d) :
    (((Ioc a (a+H)).filter (fun k => d ∣ k)).card : ℝ) ≤ (H:ℝ)/d + 1 := by
  have hdu : Disjoint ((Ioc 0 a).filter (fun k => d ∣ k))
      ((Ioc a (a+H)).filter (fun k => d ∣ k)) := by
    rw [disjoint_left]
    intro k hk hl
    exact (not_le.mpr (mem_Ioc.mp (mem_filter.mp hl).1).1)
      (mem_Ioc.mp (mem_filter.mp hk).1).2
  have hu : (Ioc 0 a).filter (fun k => d ∣ k) ∪ (Ioc a (a+H)).filter (fun k => d ∣ k) =
      (Ioc 0 (a+H)).filter (fun k => d ∣ k) := by
    ext k
    simp only [mem_union, mem_filter, mem_Ioc]
    by_cases hk : d ∣ k <;> simp [hk]
    omega
  have hn := card_union_of_disjoint hdu
  rw [hu, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at hn
  have hd' : 0 < d := hd
  have hmul := Nat.div_mul_le_self (a+H) d
  rw [hn, add_mul] at hmul
  have hdiv := Nat.div_add_mod a d
  rw [mul_comm d] at hdiv
  have hv : ((Ioc a (a+H)).filter (fun k => d ∣ k)).card * d ≤ H+d := by
    have := Nat.mod_lt a hd'
    omega
  have hr : (((Ioc a (a+H)).filter (fun k => d ∣ k)).card:ℝ) * d ≤ (H:ℝ) + d := by
    exact_mod_cast hv
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < d by exact_mod_cast hd')
  rwa [add_mul, div_mul_cancel₀ _ (by positivity), one_mul]

theorem third {B : ℝ} (_hB : 0 < B) (hn : ∀ n, 0 ≤ L n)
    (h1 : ∀ Y : ℕ, 1 ≤ Y → (∑ d ∈ Finset.Icc 1 Y, L d) ≤ B * Real.log (2 * (Y:ℝ)))
    (h2 : ∀ Y : ℕ, 1 ≤ Y → (∑ d ∈ Finset.Icc 1 Y, L d / (d:ℝ)) ≤ B) :
    ∀ N a H : ℕ, 2 ≤ N → 1 ≤ H → a + H ≤ N →
    (∑ k ∈ Finset.Ioc a (a + H), ∑ d ∈ k.divisors, L d) ≤
      B * ((H : ℝ) + Real.log (2 * (N : ℝ))) := by
  intro N a H hN hH ha
  have hN' : 1 ≤ N := by omega
  have hw (k : ℕ) (hk : k ∈ Ioc a (a+H)) : k.divisors =
      (Icc 1 N).filter (fun d => d ∣ k) := by
    obtain ⟨hk1,hk2⟩ := mem_Ioc.mp hk
    have hp : 0 < k := by omega
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · intro he
      exact ⟨⟨Nat.pos_of_dvd_of_pos he.1 hp, (Nat.le_of_dvd hp he.1).trans (hk2.trans ha)⟩, he.1⟩
    · exact fun he => ⟨he.2, hp.ne'⟩
  calc
    _ = ∑ k ∈ Ioc a (a+H), ∑ d ∈ Icc 1 N, if d ∣ k then L d else 0 := by
      refine sum_congr rfl fun k hk => ?_
      rw [hw k hk, sum_filter]
    _ = ∑ d ∈ Icc 1 N, ∑ k ∈ Ioc a (a+H), if d ∣ k then L d else 0 := sum_comm
    _ ≤ ∑ d ∈ Icc 1 N, ((H:ℝ)*(L d/d) + L d) := by
      refine sum_le_sum fun d hd => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_right (multiples a H d (mem_Icc.mp hd).1) (hn d)) ?_
      exact le_of_eq (by ring)
    _ = (H:ℝ)*(∑ d ∈ Icc 1 N, L d / (d:ℝ)) + ∑ d ∈ Icc 1 N, L d := by
      rw [sum_add_distrib, Finset.mul_sum]
    _ ≤ (H:ℝ)*B + B * Real.log (2 * (N:ℝ)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (h2 N hN') (by positivity)) (h1 N hN')
    _ = _ := by ring

end LamSieve

namespace LamSieve

open Finset

theorem log_lb (Y : ℕ) (hy : 1 ≤ Y) : 1 + Real.log Y ≤ 2 * Real.log (2 * (Y:ℝ)) := by
  have hy' : 1 ≤ (Y:ℝ) := by exact_mod_cast hy
  rw [Real.log_mul (by norm_num) (by linarith)]
  linarith [Real.log_two_gt_d9,Real.log_nonneg hy']

theorem first (Y : ℕ) (hy : 1 ≤ Y) :
    (∑ n ∈ Icc 1 Y, L n) ≤ (∑ d ∈ Icc 1 Y, w d) * (2 * Real.log (2 * (Y:ℝ))) := by
  have hh : ∑ q ∈ Icc 1 Y, (q:ℝ)⁻¹ ≤ 2 * Real.log (2 * (Y:ℝ)) := by
    have h := (harmonic_le_one_add_log Y).trans (log_lb Y hy)
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using h
  calc
    _ ≤ ∑ n ∈ Ioc 0 Y, ∑ d ∈ n.divisors, f d / (n:ℝ) := by
      rw [show Ioc 0 Y = Icc 1 Y by ext; simp; omega]
      refine sum_le_sum fun n hn => ?_
      rw [← sum_div]
      exact L_divisor n (mem_Icc.mp hn).1
    _ ≤ ∑ d ∈ Icc 1 Y, ∑ q ∈ Ioc (0/d) Y, w d * (q:ℝ)⁻¹ := by
      refine switch_bound _ _ _ _ (fun d q => mul_nonneg (w_nn _) (by positivity)) ?_
      intro n d _ hd
      have hd' : d ∣ n := Nat.dvd_of_mem_divisors hd
      change f d / (n:ℝ) ≤ f d / (d:ℝ) * ((↑(n/d) : ℝ))⁻¹
      rw [← div_eq_mul_inv,div_div, ← Nat.cast_mul, Nat.mul_div_cancel' hd']
    _ ≤ _ := by
      simp only [Nat.zero_div,show Ioc 0 Y = Icc 1 Y by ext; simp; omega, ← Finset.mul_sum,
        ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left hh (sum_nonneg fun d _ => w_nn d)

theorem second (Y M : ℕ) (hym : Y ≤ M) :
    (∑ n ∈ Ioc Y M, L n / (n:ℝ)) * max (Y:ℝ) 1 ≤ 2 * (∑ d ∈ Icc 1 M, w d) := by
  let D := max (Y:ℝ) 1
  have hD : 0 ≤ D := le_trans zero_le_one (le_max_right _ _)
  rw [sum_mul]
  calc
    _ ≤ ∑ n ∈ Ioc Y M, ∑ d ∈ n.divisors, (f d / (n:ℝ)) / (n:ℝ) * D := by
      refine sum_le_sum fun n hn => ?_
      rw [← sum_mul, ← sum_div, ← sum_div]
      have hn' : 1 ≤ n := (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (L_divisor n hn') (by positivity)) hD
    _ ≤ ∑ d ∈ Icc 1 M, ∑ q ∈ Ioc (Y/d) M, (w d * D / d) * (1 / (q:ℝ)^2) := by
      refine switch_bound _ _ _ _ ?_ ?_
      · intro d q
        exact mul_nonneg (div_nonneg (mul_nonneg (w_nn _) hD) (by positivity)) (by positivity)
      intro n d _ hd
      have h : ((n:ℝ)) = (d:ℝ) * ((↑(n/d) : ℝ)) := by
        rw [← Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
      rw [h]
      simp only [w, ArithmeticFunction.coe_mk]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun d hd => ?_
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      have hd' : 0 < (d:ℝ) := by exact_mod_cast hd0
      have hi : 0 < (↑(Y/d):ℝ)+1 := by positivity
      have h₁ : Y < (Y/d + 1) * d := (Nat.div_lt_iff_lt_mul hd0).mp (Nat.lt_succ_self _)
      have h₂ : (Y:ℝ) ≤ (↑(Y/d)+1) * (d:ℝ) := by exact_mod_cast h₁.le
      have h₃ : D ≤ (↑(Y/d)+1) * (d:ℝ) := max_le h₂
        (one_le_mul_of_one_le_of_one_le (by simp) (by exact_mod_cast hd0))
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (tail_sq (Y/d) M ((Nat.div_le_self _ _).trans hym))
        (div_nonneg (mul_nonneg (w_nn _) hD) hd'.le)).trans ?_
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left h₃ (w_nn d)]

end LamSieve

theorem Conjectures.TriangleLogSaving.Z081 : (∃ C : ℝ, 0 < C ∧
  let lam : ℕ → ℝ := fun d =>
    if 1 ≤ d ∧ Odd d ∧ Squarefree d
    then ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 2))
    else 0
  (∀ Y : ℕ, 1 ≤ Y →
    (∑ d ∈ Finset.Icc 1 Y, lam d) ≤ C * Real.log (2 * (Y : ℝ))) ∧
  (∀ Y M : ℕ, 1 ≤ Y → Y ≤ M →
    (∑ d ∈ Finset.Ioc Y M, lam d / (d : ℝ)) ≤ C * Real.log (2 * (Y : ℝ)) / (Y : ℝ)) ∧
  (∀ N a H : ℕ, 2 ≤ N → 1 ≤ H → a + H ≤ N →
    (∑ k ∈ Finset.Ioc a (a + H), ∑ d ∈ k.divisors, lam d)
      ≤ C * ((H : ℝ) + Real.log (2 * (N : ℝ))))) := by
  obtain ⟨B,hB,hb⟩ := LamSieve.w_bound
  have hC : 0 < 4*B := by positivity
  have h1 (Y : ℕ) (hy : 1 ≤ Y) :
      (∑ d ∈ Finset.Icc 1 Y, LamSieve.L d) ≤ 4 * B * Real.log (2 * (Y:ℝ)) := by
    have hl := LamSieve.log_lb Y hy
    have hl' := Real.log_nonneg (show 1 ≤ (Y:ℝ) by exact_mod_cast hy)
    refine (LamSieve.first Y hy).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right (hb Y)
      (show 0 ≤ Real.log (2 * (Y:ℝ)) by linarith)]
  have h2 (Y : ℕ) (_hy : 1 ≤ Y) :
      (∑ d ∈ Finset.Icc 1 Y, LamSieve.L d / (d:ℝ)) ≤ 4 * B := by
    have h := LamSieve.second 0 Y (Nat.zero_le _)
    rw [Nat.cast_zero,max_eq_right zero_le_one,mul_one,
      show Finset.Ioc 0 Y = Finset.Icc 1 Y by ext; simp; omega] at h
    linarith [hb Y]
  refine ⟨4*B,hC,h1,?_,LamSieve.third hC LamSieve.L_nn h1 h2⟩
  intro Y M hy hm
  have hy' : 1 ≤ (Y:ℝ) := by exact_mod_cast hy
  have hl : 1 ≤ 2 * Real.log (2 * (Y:ℝ)) :=
    (le_add_of_nonneg_right (Real.log_nonneg hy')).trans (LamSieve.log_lb Y hy)
  have h := LamSieve.second Y M hm
  rw [max_eq_left hy'] at h
  apply (le_div_iff₀ (show 0 < (Y:ℝ) by linarith)).mpr
  exact h.trans (by nlinarith [hb M,mul_le_mul_of_nonneg_left hl hB.le])
