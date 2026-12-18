import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Analytic.Order
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
namespace Phase
open Finset
noncomputable section

abbrev X (K : ℕ) := Fin (K+1) → ℝ

def rowPrimes (q : ℕ) : Finset ℕ := (range (q+1)).filter Nat.Prime

def rowPart (q n : ℕ) : ℕ := ∏ p ∈ rowPrimes q, p ^ n.factorization p

def rowRest (q n : ℕ) : ℕ := n / rowPart q n

def angle {K : ℕ} (q : ℕ) (x : X K) (n : ℕ) : ℝ :=
  let r := rowRest q n
  let b := fun j : ℕ => x (Fin.ofNat (K+1) j)
  2 * Real.pi * ((∑ p ∈ rowPrimes q, (n.factorization p : ℝ) * b p) +
    if r = 1 then 0 else b r)

def row (q n j : ℕ) : ℤ :=
  if j ∈ rowPrimes q then (n.factorization j : ℤ)
  else if j = rowRest q n ∧ 1 < rowRest q n then 1 else 0

def rel (K q : ℕ) (k : ℕ → ℤ) : Prop :=
  ∀ j ∈ Icc 1 K, (∑ n ∈ Icc 1 K, k n * row q n j) = 0

end
end Phase

namespace Phase
open MeasureTheory Finset
noncomputable section

def wave (t : ℝ) : ℂ := Complex.exp (Complex.I * (t:ℂ))

def circle (t : ℝ) : ℂ := wave (2 * Real.pi * t)

def cube (K : ℕ) : Measure (X K) := volume.restrict (Set.Icc 0 (fun _ => 1))

def freq {K N : ℕ} (u : Fin K → Fin (2*N+1)) (n : ℕ) : ℤ :=
  if h : n-1 < K then ((u ⟨n-1,h⟩).val:ℤ)-N else 0

def tri (N : ℕ) (k : ℤ) : ℝ := 1 - |(k:ℝ)|/((N:ℝ)+1)

def triProd (K N : ℕ) (k : ℕ → ℤ) : ℝ := ∏ n ∈ Icc 1 K, tri N (k n)

def dot (K : ℕ) (k : ℕ → ℤ) (a : ℕ → ℝ) : ℝ := ∑ n ∈ Icc 1 K, (k n : ℝ)*a n

def coord {K : ℕ} (x : X K) (n : ℕ) : ℝ := x (Fin.ofNat (K+1) n)

def mode {K : ℕ} (k : ℕ → ℤ) (x : X K) : ℂ := circle (dot K k (coord x))

def coeff {K : ℕ} (O : X K → ℝ) (k : ℕ → ℤ) : ℂ :=
  ∫ x, (O x : ℂ) * wave (-2 * Real.pi * dot K k (coord x)) ∂cube K

def loc {K : ℕ} (q : ℕ) (a : ℕ → ℝ) (x : X K) (i : Fin (K+1)) : ℝ :=
  (angle q x i.val + a i.val) / (2 * Real.pi)

def Periodic {K : ℕ} (O : X K → ℝ) : Prop :=
  ∀ x y : X K, (∀ j : Fin K, circle (x j.succ) = circle (y j.succ)) → O x = O y

end
end Phase

namespace Phase
open Finset
noncomputable section

theorem rowPrimes_spec {p q : ℕ} : p ∈ rowPrimes q ↔ p ≤ q ∧ p.Prime := by
  simp [rowPrimes]

theorem rowPrimes_mono {q r : ℕ} (h : q ≤ r) : rowPrimes q ⊆ rowPrimes r := by
  intro p hp
  obtain ⟨hle,hp'⟩ := rowPrimes_spec.mp hp
  exact rowPrimes_spec.mpr ⟨hle.trans h,hp'⟩

theorem rowPart_pos (q n : ℕ) : 0 < rowPart q n :=
  prod_pos (fun _p hp => pow_pos (rowPrimes_spec.mp hp).2.pos _)

theorem rowPart_fac (q n j : ℕ) :
    (rowPart q n).factorization j = if j ∈ rowPrimes q then n.factorization j else 0 := by
  unfold rowPart
  rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (rowPrimes_spec.mp hp).2.ne_zero)]
  calc
    _ = ∑ p ∈ rowPrimes q, if p=j then n.factorization j else 0 := by
      apply sum_congr rfl
      intro p hp
      have hpr := (rowPrimes_spec.mp hp).2
      rw [Nat.factorization_pow,hpr.factorization,Finsupp.smul_apply,Finsupp.single_apply]
      split_ifs with he <;> simp [he]
    _ = _ := by simp

theorem rowPart_dvd (q n : ℕ) : rowPart q n ∣ n := by
  by_cases h : n=0
  · simp [h]
  apply (Nat.factorization_le_iff_dvd (rowPart_pos q n).ne' h).mp
  intro j
  rw [rowPart_fac]
  split <;> simp

theorem rowRest_pos {q n : ℕ} (hn : 0 < n) : 0 < rowRest q n :=
  Nat.div_pos (Nat.le_of_dvd hn (rowPart_dvd q n)) (rowPart_pos q n)

theorem rowRest_le (q n : ℕ) : rowRest q n ≤ n := Nat.div_le_self _ _

theorem rowRest_fac (q n j : ℕ) :
    (rowRest q n).factorization j = if j ∈ rowPrimes q then 0 else n.factorization j := by
  rw [rowRest,Nat.factorization_div (rowPart_dvd q n),Finsupp.tsub_apply,rowPart_fac]
  split <;> simp

theorem rowRest_not_mem {q n : ℕ} : rowRest q n ∉ rowPrimes q := by
  intro h
  have hp := (rowPrimes_spec.mp h).2
  have hs := rowRest_fac q n (rowRest q n)
  rw [hp.factorization_self,ite_eq_left h] at hs
  contradiction

theorem rowRest_refine {q r n : ℕ} (hqr : q ≤ r) (hn : 0 < n) :
    rowRest r (rowRest q n) = rowRest r n := by
  apply Nat.eq_of_factorization_eq (rowRest_pos (rowRest_pos (q:=q) hn)).ne'
    (rowRest_pos (q:=r) hn).ne'
  intro j
  rw [rowRest_fac,rowRest_fac (q:=q),rowRest_fac]
  by_cases h : j ∈ rowPrimes r
  · rw [ite_eq_left h,ite_eq_left h]
  · have hq : j ∉ rowPrimes q := fun hc => h (rowPrimes_mono hqr hc)
    rw [ite_eq_right h,ite_eq_right h,ite_eq_right hq]

theorem row_split (q n j : ℕ) :
    row q n j = (if j ∈ rowPrimes q then (n.factorization j:ℤ) else 0) +
      (if j=rowRest q n ∧ 1 < rowRest q n then 1 else 0) := by
  by_cases h : j ∈ rowPrimes q
  · have h' : ¬(j=rowRest q n ∧ 1 < rowRest q n) :=
      fun he => rowRest_not_mem (he.1 ▸ h)
    simp [row,h,h']
  · simp [row,h]

theorem row_one (r j : ℕ) : row r 1 j = 0 := by
  have h : rowPart r 1=1 := by
    simp only [rowPart,Nat.factorization_one,Finsupp.zero_apply,pow_zero,prod_const_one]
  simp [row,rowRest,h]

theorem row_prime {p r : ℕ} (h : p ∈ rowPrimes r) (j : ℕ) :
    row r p j = if p=j then 1 else 0 := by
  have hp := (rowPrimes_spec.mp h).2
  have he : rowPart r p = p := by
    apply Nat.eq_of_factorization_eq (rowPart_pos _ _).ne' hp.ne_zero
    intro i
    rw [rowPart_fac]
    by_cases hi : i ∈ rowPrimes r
    · rw [ite_eq_left hi]
    · have hn : p ≠ i := fun e => hi (e ▸ h)
      rw [ite_eq_right hi,hp.factorization,Finsupp.single_apply,ite_eq_right hn]
  rw [row,rowRest,he,Nat.div_self hp.pos]
  by_cases h' : p=j
  · subst j
    simp [h,hp.factorization_self]
  · by_cases hj : j ∈ rowPrimes r
    · rw [ite_eq_left hj,ite_eq_right h',hp.factorization,Finsupp.single_apply,ite_eq_right h']
      rfl
    · simp [hj,h']

theorem row_refine {q r n j : ℕ} (hq : q ≤ r) (hn : 0 < n) :
    row r n j = (if j ∈ rowPrimes q then (n.factorization j:ℤ) else 0)+row r (rowRest q n) j := by
  rw [row_split r n j,row_split r (rowRest q n) j,rowRest_refine hq hn,rowRest_fac]
  by_cases hb : j ∈ rowPrimes q
  · have hh := rowPrimes_mono hq hb
    simp [hb,hh]
  · by_cases hh : j ∈ rowPrimes r <;> simp [hb,hh]

theorem row_composite {K q r n j : ℕ} (hq : q ≤ r) (_hr : r ≤ K)
    (hn : n ∈ Icc 1 K) (hj : j ∈ Icc 1 K) :
    row r n j = ∑ i ∈ Icc 1 K, row q n i * row r i j := by
  have hn' := mem_Icc.mp hn
  rw [row_refine hq hn'.1]
  simp_rw [row_split q n,add_mul]
  rw [sum_add_distrib]
  congr 1
  · symm
    calc
      _ = ∑ i ∈ Icc 1 K, if i=j then (if j ∈ rowPrimes q then (n.factorization j:ℤ) else 0) else 0 := by
        apply sum_congr rfl
        intro i hi
        by_cases hp : i ∈ rowPrimes q
        · rw [ite_eq_left hp,row_prime (rowPrimes_mono hq hp)]
          by_cases he : i=j
          · subst i; simp [hp]
          · simp [he]
        · by_cases he : i=j
          · subst i; simp [hp]
          · simp [hp,he]
      _ = _ := by simp [hj]
  · by_cases hrest : 1 < rowRest q n
    · have hm : rowRest q n ∈ Icc 1 K :=
        mem_Icc.mpr ⟨by omega,(rowRest_le q n).trans hn'.2⟩
      symm
      simp only [hrest,and_true,ite_mul,one_mul,zero_mul,sum_ite_eq' _ _ _,ite_eq_left hm]
    · have he : rowRest q n = 1 := by have := rowRest_pos (q:=q) hn'.1; omega
      simp [he,row_one]

theorem rel_mono {K Q R : ℕ} {k : ℕ→ℤ} (hq : Q ≤ R) (hr : R ≤ K)
    (h : rel K Q k) : rel K R k := by
  intro j hj
  calc
    (∑ n ∈ Icc 1 K, k n * row R n j) =
        ∑ n ∈ Icc 1 K, ∑ i ∈ Icc 1 K, (k n * row Q n i) * row R i j := by
      apply sum_congr rfl
      intro n hn
      rw [row_composite hq hr hn hj,mul_sum]
      simp only [mul_assoc]
    _ = ∑ i ∈ Icc 1 K, (∑ n ∈ Icc 1 K, k n * row Q n i) * row R i j := by
      rw [sum_comm]
      simp only [sum_mul]
    _ = 0 := sum_eq_zero (fun i hi => by rw [h i hi,zero_mul])

theorem angle_row {K q n : ℕ} (hq : q ≤ K) (hn : n ∈ Icc 1 K) (x : X K) :
    angle q x n = 2 * Real.pi * ∑ j ∈ Icc 1 K, (row q n j:ℝ) * x (Fin.ofNat (K+1) j) := by
  let b (j : ℕ) := x (Fin.ofNat (K+1) j)
  let r := rowRest q n
  have hfilter : (Icc 1 K).filter (fun p => p ∈ rowPrimes q) = rowPrimes q := by
    ext p
    simp only [mem_filter, and_iff_right_iff_imp]
    intro hp
    obtain ⟨hle,hp'⟩ := rowPrimes_spec.mp hp
    exact mem_Icc.mpr ⟨hp'.pos,hle.trans hq⟩
  change 2*Real.pi*((∑ p ∈ rowPrimes q, (n.factorization p:ℝ)*b p) +
    if r=1 then 0 else b r) = 2*Real.pi * ∑ j ∈ Icc 1 K, (row q n j:ℝ)*b j
  congr 1
  simp_rw [row_split q n,Int.cast_add,add_mul,sum_add_distrib]
  congr 1
  · calc
      _ = ∑ p ∈ (Icc 1 K).filter (fun p => p ∈ rowPrimes q), (n.factorization p:ℝ)*b p := by rw [hfilter]
      _ = _ := by simp only [sum_filter,Int.cast_ite,Int.cast_natCast,Int.cast_zero,ite_mul,zero_mul]
  · have hn' := mem_Icc.mp hn
    have hr : 0 < r := rowRest_pos hn'.1
    by_cases he : r=1
    · dsimp [r] at he
      simp [r,he]
    · have hrest : 1 < r := by omega
      have hm : r ∈ Icc 1 K := mem_Icc.mpr ⟨hr,(rowRest_le q n).trans hn'.2⟩
      change (if r=1 then 0 else b r) =
        ∑ j ∈ Icc 1 K, ((if j=r ∧ 1<r then 1 else 0 : ℤ):ℝ)*b j
      simp [he,hrest,hm,ite_mul]

theorem angle_cont {K : ℕ} (q n : ℕ) : Continuous (fun x : X K => angle q x n) := by
  have hsum (P : Finset ℕ) : Continuous (fun x : X K =>
      ∑ p ∈ P, (n.factorization p:ℝ)*x (Fin.ofNat (K+1) p)) := by
    induction P using Finset.induction_on with
    | empty => simpa only [sum_empty] using (continuous_const : Continuous (fun _ : X K => (0:ℝ)))
    | insert p P hp ih =>
      simp only [sum_insert hp]
      exact (continuous_const.mul (continuous_apply (Fin.ofNat (K+1) p))).add ih
  have h₁ := hsum (rowPrimes q)
  have h₂ : Continuous (fun x : X K =>
      if rowRest q n=1 then (0:ℝ) else x (Fin.ofNat (K+1) (rowRest q n))) := by
    by_cases h : rowRest q n=1
    · simpa only [h,ite_true] using (continuous_const : Continuous (fun _ : X K => (0:ℝ)))
    · simpa only [h,ite_false] using (continuous_apply (Fin.ofNat (K+1) (rowRest q n)) :
        Continuous (fun x : X K => x (Fin.ofNat (K+1) (rowRest q n))))
  exact continuous_const.mul (h₁.add h₂)

end
end Phase

namespace Phase
open Finset
noncomputable section

def transpose (K q : ℕ) (k : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ n ∈ Icc 1 K, k n * row q n j

theorem coord_loc {K q n : ℕ} (hn : n ∈ Icc 1 K) (a : ℕ → ℝ) (x : X K) :
    coord (loc q a x) n = (angle q x n + a n)/(2*Real.pi) := by
  have hn' : n < K+1 := (mem_Icc.mp hn).2.trans_lt (Nat.lt_succ_self K)
  simp only [coord,loc,Fin.val_ofNat,Nat.mod_eq_of_lt hn']

theorem dot_loc {K q : ℕ} (hq : q ≤ K) (a : ℕ → ℝ) (x : X K) (k : ℕ → ℤ) :
    2*Real.pi*dot K k (coord (loc q a x)) =
      dot K k a + 2*Real.pi*dot K (transpose K q k) (coord x) := by
  have hπ : 2*Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have he (n : ℕ) (hn : n ∈ Icc 1 K) :
      2*Real.pi*((k n:ℝ)*coord (loc q a x) n) =
        (k n:ℝ)*a n + 2*Real.pi*∑ j ∈ Icc 1 K,
          (k n:ℝ)*(row q n j:ℝ)*coord x j := by
    have hsum : (k n:ℝ)*(∑ j ∈ Icc 1 K, (row q n j:ℝ)*coord x j) =
        ∑ j ∈ Icc 1 K, (k n:ℝ)*(row q n j:ℝ)*coord x j := by
      rw [mul_sum]
      simp only [mul_assoc]
    have hangle : angle q x n = 2*Real.pi*∑ j ∈ Icc 1 K, (row q n j:ℝ)*coord x j :=
      angle_row hq hn x
    calc
      _ = (k n:ℝ)*(((angle q x n + a n)/(2*Real.pi))*(2*Real.pi)) := by
        rw [coord_loc hn]
        ac_rfl
      _ = (k n:ℝ)*(a n + angle q x n) := by rw [div_mul_cancel₀ _ hπ,add_comm]
      _ = _ := by
        rw [←hsum,hangle,mul_add]
        ac_rfl
  have hswap : (∑ n ∈ Icc 1 K, ∑ j ∈ Icc 1 K,
      (k n:ℝ)*(row q n j:ℝ)*coord x j) = dot K (transpose K q k) (coord x) := by
    rw [sum_comm]
    unfold dot
    apply sum_congr rfl
    intro j _
    rw [transpose,Int.cast_sum,sum_mul]
    simp only [Int.cast_mul]
  unfold dot at ⊢
  rw [mul_sum]
  calc
    _ = ∑ n ∈ Icc 1 K, ((k n:ℝ)*a n + 2*Real.pi*∑ j ∈ Icc 1 K,
        (k n:ℝ)*(row q n j:ℝ)*coord x j) := sum_congr rfl he
    _ = _ := by rw [sum_add_distrib,←mul_sum,hswap];rfl

theorem mode_loc {K q : ℕ} (hq : q ≤ K) (a : ℕ → ℝ) (x : X K) (k : ℕ → ℤ) :
    mode k (loc q a x) = wave (dot K k a) * mode (transpose K q k) x := by
  unfold mode circle wave
  rw [dot_loc hq a x k,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem loc_cont {K : ℕ} (q : ℕ) (a : ℕ → ℝ) :
    Continuous (fun x : X K => loc q a x) := by
  apply continuous_pi
  intro i
  exact ((angle_cont q i.val).add continuous_const).div_const _

end
end Phase

namespace Phase
open MeasureTheory Finset
noncomputable section

theorem cube_pi (K : ℕ) :
    cube K = Measure.pi (fun _ : Fin (K+1) => volume.restrict (Set.Icc (0:ℝ) 1)) := by
  rw [cube,volume_pi,← Set.pi_univ_Icc]
  exact Measure.restrict_pi_pi _ _

theorem cube_prod {𝕜 : Type*} [RCLike 𝕜] {K : ℕ} (f : Fin K → ℝ → 𝕜) :
    ∫ x : X K, (∏ j : Fin K, f j (x j.succ)) ∂cube K =
      ∏ j : Fin K, ∫ t in Set.Icc (0:ℝ) 1, f j t := by
  let g : Fin (K+1) → ℝ → 𝕜 := Fin.cons (fun _ => 1) f
  have hg : ∀ x : X K, (∏ j : Fin K, f j (x j.succ)) =
      ∏ i : Fin (K+1), g i (x i) := by
    intro x
    rw [Fin.prod_univ_succ]
    simp [g]
  simp_rw [hg]
  rw [cube_pi,integral_fintype_prod_eq_prod g,Fin.prod_univ_succ]
  simp [g,integral_const,Measure.real]

theorem cube_integrable {E : Type*} [NormedAddCommGroup E] {K : ℕ} {f : X K → E}
    (hf : Continuous f) : Integrable f (cube K) := by
  exact hf.integrableOn_Icc

theorem cube_one (K : ℕ) : (∫ _ : X K, (1:ℝ) ∂cube K) = 1 := by
  simpa [Measure.real] using cube_prod (K:=K) (fun _ _ => (1:ℝ))

theorem cube_prob (K : ℕ) : IsProbabilityMeasure (cube K) := by
  refine ⟨?_⟩
  rw [cube_pi,Measure.pi_univ]
  simp

theorem circle_integral (k : ℤ) :
    (∫ x in Set.Icc (0:ℝ) 1, circle (k*x)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk,circle,wave,Measure.real]
  rw [ite_eq_right hk]
  let c := (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hk)
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero)
  have he : (fun x : ℝ => circle (k*x)) = fun x : ℝ => Complex.exp (c*x) := by
    funext x
    unfold circle wave c
    push_cast
    congr 1
    ring
  rw [he,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num),
    integral_exp_mul_complex hc]
  simp [c,Complex.exp_int_mul_two_pi_mul_I]

end
end Phase

namespace Phase
open Finset
noncomputable section

theorem wave_zero : wave 0 = 1 := by simp [wave]

theorem wave_add (s t : ℝ) : wave (s+t) = wave s * wave t := by
  simp only [wave,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem circle_zero : circle 0 = 1 := by simp [circle,wave_zero]

theorem circle_add (s t : ℝ) : circle (s+t) = circle s * circle t := by
  simp only [circle,mul_add,wave_add]

theorem circle_neg (s : ℝ) : circle (-s) = star (circle s) := by
  rw [circle,circle,wave,wave]
  simp [← Complex.exp_conj,map_ofNat]

theorem circle_sub (s t : ℝ) : circle (s-t) = circle s * star (circle t) := by
  rw [sub_eq_add_neg,circle_add,circle_neg]

theorem circle_pow (s : ℝ) (a : ℕ) : circle (a*s) = (circle s)^a := by
  induction a with
  | zero => simp [circle_zero]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,circle_add,ih,pow_succ]

theorem circle_sum {ι : Type*} (I : Finset ι) (f : ι → ℝ) :
    circle (∑ i ∈ I, f i) = ∏ i ∈ I, circle (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [circle_zero]
  | @insert a I ha ih => rw [sum_insert ha,prod_insert ha,circle_add,ih]

theorem norm_wave (s : ℝ) : ‖wave s‖ = 1 := by simp [wave,Complex.norm_exp]

theorem norm_circle (s : ℝ) : ‖circle s‖ = 1 := norm_wave _

theorem wave_cont : Continuous wave := by unfold wave; fun_prop

theorem circle_cont : Continuous circle := by unfold circle wave; fun_prop

theorem sum_Icc {K : ℕ} {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    ∑ n ∈ Icc 1 K, f n = ∑ j : Fin K, f (j.val+1) := by
  have h : Icc 1 K = Ico 1 (K+1) := by ext; simp
  rw [h,sum_Ico_eq_sum_range,Nat.add_sub_cancel,Fin.sum_univ_eq_sum_range (fun j => f (j+1)) K]
  simp only [Nat.add_comm 1]

theorem prod_Icc {K : ℕ} {A : Type*} [CommMonoid A] (f : ℕ → A) :
    ∏ n ∈ Icc 1 K, f n = ∏ j : Fin K, f (j.val+1) := by
  have h : Icc 1 K = Ico 1 (K+1) := by ext; simp
  rw [h,prod_Ico_eq_prod_range,Nat.add_sub_cancel,Fin.prod_univ_eq_prod_range (fun j => f (j+1)) K]
  simp only [Nat.add_comm 1]

theorem coord_succ {K : ℕ} (x : X K) (j : Fin K) : coord x (j.val+1) = x j.succ := by
  unfold coord
  congr 1
  ext
  simp [Fin.ofNat,Nat.mod_eq_of_lt (Nat.succ_lt_succ j.isLt)]

theorem freq_succ {K N : ℕ} (u : Fin K → Fin (2*N+1)) (j : Fin K) :
    freq u (j.val+1) = (u j).val - (N:ℤ) := by
  simp [freq,j.isLt]

end
end Phase



namespace Phase
open Finset
noncomputable section

def squareIndex (N : ℕ) := range (N+1) ×ˢ range (N+1)

def along (N : ℕ) (p : ℕ × ℕ) := p.1 + N - p.2

theorem along_bounds {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ squareIndex N) :
    along N p ∈ range (2*N+1) := by
  simp only [along,squareIndex,mem_product,mem_range] at *
  omega

theorem same_card (N i : ℕ) :
    ((squareIndex N).filter (fun p => along N p = i)).card = (Icc (i-N) (min i N)).card := by
  apply card_bij (fun p _ => p.1)
  · intro p hp
    rw [mem_filter] at hp
    simp only [along,squareIndex,mem_product,mem_range,mem_Icc] at *
    omega
  · intro p hp q hq he
    rw [mem_filter] at hp hq
    simp only [along,squareIndex,mem_product,mem_range] at *
    exact Prod.ext he (by omega)
  · intro a ha
    refine ⟨(a,a+N-i),?_,rfl⟩
    rw [mem_filter]
    simp only [along,squareIndex,mem_product,mem_range,mem_Icc] at *
    omega

theorem along_card {N i : ℕ} (hi : i ∈ range (2*N+1)) :
    (((squareIndex N).filter (fun p => along N p = i)).card:ℝ) =
      ((N:ℝ)+1) * tri N ((i:ℤ)-N) := by
  rw [same_card,Nat.card_Icc,tri,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  have hl := mem_range.mp hi
  by_cases hiN : i ≤ N
  · have hh : (i:ℝ) ≤ N := by exact_mod_cast hiN
    rw [min_eq_left hiN,Nat.sub_eq_zero_of_le hiN,Nat.sub_zero,Nat.cast_add,Nat.cast_one,
      abs_of_nonpos (sub_nonpos.mpr hh)]
    field_simp
    ring
  · have hh : (N:ℝ) ≤ i := by exact_mod_cast (show N ≤ i by omega)
    rw [min_eq_right (by omega : N ≤ i),Nat.cast_sub (by omega : i-N ≤ N+1),
      Nat.cast_sub (by omega : N ≤ i),Nat.cast_add,Nat.cast_one,abs_of_nonneg (sub_nonneg.mpr hh)]
    field_simp

theorem along_sum (N : ℕ) (f : ℤ → ℂ) :
    ∑ a ∈ range (N+1), ∑ b ∈ range (N+1), f ((a:ℤ)-b) =
      ((N:ℂ)+1) * ∑ i : Fin (2*N+1), (tri N ((i.val:ℤ)-N):ℂ) * f ((i.val:ℤ)-N) := by
  let g := fun i : ℕ => f ((i:ℤ)-N)
  calc
    _ = ∑ p ∈ squareIndex N, g (along N p) := by
      rw [squareIndex,sum_product]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      have hb' := mem_range.mp hb
      unfold g along
      exact congrArg f (by dsimp; omega)
    _ = ∑ i ∈ range (2*N+1), ∑ p ∈ (squareIndex N).filter (fun p => along N p = i), g i :=
      (sum_fiberwise_of_maps_to' (fun _ hp => along_bounds hp) g).symm
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (tri N ((i:ℤ)-N):ℂ)*f ((i:ℤ)-N)),mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [sum_const,nsmul_eq_mul,←mul_assoc]
      have hh := congrArg Complex.ofReal (along_card hi)
      push_cast at hh
      rw [hh]

end
end Phase





namespace Phase
open MeasureTheory Finset
noncomputable section

def fejer (N : ℕ) (t : ℝ) : ℝ :=
  ‖∑ a ∈ range (N+1), circle t ^ a‖^2 / ((N:ℝ)+1)

theorem fejer_pos (N : ℕ) (t : ℝ) : 0 ≤ fejer N t := by unfold fejer; positivity

theorem fejer_cont (N : ℕ) : Continuous (fejer N) := by
  unfold fejer
  have := circle_cont
  fun_prop

theorem fejer_tail (N : ℕ) (t : ℝ) :
    fejer N t * ‖circle t - 1‖^2 ≤ 4 / ((N:ℝ)+1) := by
  have hh : ‖circle t ^ (N+1) - 1‖ ≤ 2 := by
    have h := norm_sub_le (circle t ^ (N+1)) 1
    simpa [norm_pow,norm_circle,one_add_one_eq_two] using h
  rw [fejer,div_mul_eq_mul_div,←mul_pow,←norm_mul,geom_sum_mul]
  exact div_le_div_of_nonneg_right
    ((pow_le_pow_left₀ (norm_nonneg _) hh 2).trans (by norm_num)) (by positivity)

theorem fejer_series (N : ℕ) (t : ℝ) :
    (fejer N t:ℂ) = ∑ i : Fin (2*N+1), (tri N ((i.val:ℤ)-N):ℂ) *
      circle ((((i.val:ℤ)-N:ℤ):ℝ)*t) := by
  let S := ∑ a ∈ range (N+1), circle t ^ a
  have hS : S * star S = ∑ a ∈ range (N+1), ∑ b ∈ range (N+1),
      circle ((((a:ℤ)-b:ℤ):ℝ)*t) := by
    unfold S
    rw [star_sum,sum_mul_sum]
    refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_mul,circle_sub,circle_pow,circle_pow]
  have hd : (↑N:ℂ)+1 ≠ 0 := by
    exact_mod_cast (show (N:ℝ)+1 ≠ 0 by positivity)
  calc
    _ = (S * star S) / ((N:ℂ)+1) := by
      change ((‖S‖^2 / ((N:ℝ)+1):ℝ):ℂ) = _
      push_cast
      exact congrArg (· / ((N:ℂ)+1)) (Complex.mul_conj' S).symm
    _ = _ := by
      rw [hS,along_sum N (fun k : ℤ => circle (k*t)),mul_div_cancel_left₀ _ hd]

theorem circle_shift (k : ℤ) (y : ℝ) :
    (∫ t in Set.Icc (0:ℝ) 1, circle (k*(y-t))) = if k = 0 then 1 else 0 := by
  have h : (fun t : ℝ => circle (k*(y-t))) =
      fun t : ℝ => circle (k*y) * circle (((-k:ℤ):ℝ)*t) := by
    funext t
    rw [←circle_add,Int.cast_neg,neg_mul,mul_sub,sub_eq_add_neg]
  rw [h,integral_const_mul,circle_integral]
  by_cases hk : k = 0 <;> simp [hk,circle_zero]

theorem fejer_mass (N : ℕ) (y : ℝ) :
    (∫ t in Set.Icc (0:ℝ) 1, fejer N (y-t)) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_one]
  simp_rw [fejer_series]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul,circle_shift]
    let a : Fin (2*N+1) := ⟨N,by omega⟩
    rw [sum_eq_single_of_mem a (mem_univ a)]
    · simp [a,tri]
    · intro i _ hi
      have h : (i.val:ℤ)-N ≠ 0 := by
        intro he
        exact hi (Fin.ext (show i.val = N by omega))
      rw [ite_eq_right h,mul_zero]
  · intro i _
    apply Continuous.integrableOn_Icc
    have := circle_cont
    fun_prop

end
end Phase



namespace Phase
open Finset
noncomputable section

theorem circle_arg (z : ℂ) (hz : ‖z‖ = 1) :
    circle (Complex.arg z / (2*Real.pi)) = z := by
  have hp : 2*Real.pi ≠ 0 := by positivity
  rw [circle,mul_div_cancel₀ _ hp,wave,mul_comm]
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

theorem periodic_close {K : ℕ} {O : X K → ℝ} (hp : Periodic O) {y : X K}
    (hc : ContinuousAt O y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X K, (∀ j : Fin K,
      ‖circle (y j.succ - x j.succ) - 1‖ < δ) → |O x - O y| < ε := by
  obtain ⟨r,hr,hhr⟩ := Metric.continuousAt_iff.mp hc ε hε
  have hct : ContinuousAt (fun z : ℂ => Complex.arg z / (2*Real.pi)) 1 :=
    (Complex.continuousAt_arg Complex.one_mem_slitPlane).div_const _
  obtain ⟨δ,hδ,hhδ⟩ := Metric.continuousAt_iff.mp hct r hr
  refine ⟨δ,hδ,?_⟩
  intro x hx
  let d := fun j : Fin K => Complex.arg (circle (y j.succ - x j.succ)) / (2*Real.pi)
  let w : X K := Fin.cons (y 0) (fun j => y j.succ - d j)
  have hxy : O x = O w := by
    apply hp
    intro j
    have hd : circle (d j) = circle (y j.succ - x j.succ) := circle_arg _ (norm_circle _)
    calc
      circle (x j.succ) = circle (y j.succ - (y j.succ - x j.succ)) := by rw [sub_sub_cancel]
      _ = circle (w j.succ) := by
        rw [show w j.succ = y j.succ - d j by simp [w]]
        rw [circle_sub,←hd,←circle_sub]
  have hw : dist w y < r := by
    rw [dist_pi_lt_iff hr]
    intro j
    cases j using Fin.cases with
    | zero => simpa [w] using hr
    | succ j =>
      have hu := hhδ (show dist (circle (y j.succ - x j.succ)) 1 < δ from
        by rw [dist_eq_norm]; exact hx j)
      simpa [w,d,Real.dist_eq] using hu
  rw [hxy,←Real.dist_eq]
  exact hhr hw

end
end Phase




namespace Phase
open MeasureTheory Finset
noncomputable section

def density {K : ℕ} (N : ℕ) (I : Finset (Fin K)) (y x : X K) : ℝ :=
  ∏ j ∈ I, fejer N (y j.succ - x j.succ)

def others {K : ℕ} (N : ℕ) (y x : X K) : ℝ :=
  ∑ j : Fin K, density N (univ.erase j) y x

def smooth {K : ℕ} (O : X K → ℝ) (N : ℕ) (y : X K) : ℝ :=
  ∫ x, O x * density N univ y x ∂cube K

theorem density_nn {K : ℕ} (N : ℕ) (I : Finset (Fin K)) (y x : X K) :
    0 ≤ density N I y x := prod_nonneg (fun _ _ => fejer_pos _ _)

theorem others_nn {K : ℕ} (N : ℕ) (y x : X K) :
    0 ≤ others N y x := sum_nonneg (fun _ _ => density_nn _ _ _ _)

theorem density_cont {K : ℕ} (N : ℕ) (I : Finset (Fin K)) (y : X K) :
    Continuous (density N I y) := by
  unfold density
  have := fejer_cont N
  fun_prop

theorem others_cont {K : ℕ} (N : ℕ) (y : X K) : Continuous (others N y) := by
  unfold others
  exact continuous_finsetSum _ (fun _ _ => density_cont _ _ _)

theorem density_mass {K : ℕ} (N : ℕ) (I : Finset (Fin K)) (y : X K) :
    (∫ x, density N I y x ∂cube K) = 1 := by
  let f := fun (j : Fin K) (t : ℝ) => if j ∈ I then fejer N (y j.succ-t) else 1
  have he : density N I y = fun x : X K => ∏ j : Fin K, f j (x j.succ) := by
    funext x
    simp only [density,f,←prod_filter,filter_mem_eq_inter,univ_inter]
  rw [he,cube_prod f]
  apply prod_eq_one
  intro j _
  by_cases hj : j ∈ I
  · simpa only [f,ite_eq_left hj] using fejer_mass N (y j.succ)
  · simp [f,hj,Measure.real]

theorem others_mass {K : ℕ} (N : ℕ) (y : X K) :
    (∫ x, others N y x ∂cube K) = (K:ℝ) := by
  unfold others
  rw [integral_finsetSum _ (fun _ _ => cube_integrable (density_cont _ _ _))]
  simp [density_mass]

theorem fejer_far {N : ℕ} {t δ : ℝ} (hδ : 0 < δ) (ht : δ ≤ ‖circle t - 1‖) :
    fejer N t ≤ (4 / δ^2) / ((N:ℝ)+1) := by
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le ht 2) (fejer_pos N t)
  rw [div_right_comm,le_div_iff₀ (by positivity : 0 < δ^2)]
  exact hm.trans (fejer_tail N t)

theorem density_error {K : ℕ} (O : X K → ℝ) {B ε δ : ℝ}
    (hb : ∀ x, |O x| ≤ B) (hε : 0 < ε) (hδ : 0 < δ) (y : X K)
    (hn : ∀ x : X K, (∀ j : Fin K, ‖circle (y j.succ - x j.succ) - 1‖ < δ) →
      |O x - O y| < ε) (N : ℕ) (x : X K) :
    |O x - O y| * density N univ y x ≤
      ε * density N univ y x + ((2 * B * (4 / δ^2)) / ((N:ℝ)+1)) * others N y x := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb y)
  have hd := density_nn N univ y x
  by_cases hx : ∀ j : Fin K, ‖circle (y j.succ - x j.succ) - 1‖ < δ
  · exact (mul_le_mul_of_nonneg_right (hn x hx).le hd).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (others_nn _ _ _)))
  push Not at hx
  obtain ⟨j,hj⟩ := hx
  have hu : |O x - O y| ≤ 2*B := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hb x) (hb y))
  have hv : density N (univ.erase j) y x ≤ others N y x :=
    single_le_sum (f:=fun i => density N (univ.erase i) y x)
      (fun _ _ => density_nn _ _ _ _) (mem_univ j)
  have hdj : density N univ y x =
      fejer N (y j.succ - x j.succ) * density N (univ.erase j) y x :=
    (mul_prod_erase _ _ (mem_univ j)).symm
  apply le_add_of_nonneg_of_le (mul_nonneg hε.le hd)
  rw [hdj,←mul_assoc]
  have hh := mul_le_mul hu (fejer_far (N:=N) hδ hj) (fejer_pos _ _) (by positivity)
  rw [←mul_div_assoc] at hh
  exact mul_le_mul hh hv (density_nn _ _ _ _) (by positivity)

end
end Phase

namespace Phase
open MeasureTheory Finset Filter
open scoped Topology
noncomputable section

theorem smooth_integrable {K : ℕ} {O : X K → ℝ} {B : ℝ}
    (hm : Measurable O) (hb : ∀ x, |O x| ≤ B) (N : ℕ) (y : X K) :
    Integrable (fun x => O x * density N univ y x) (cube K) := by
  have hd := density_cont N univ y
  apply ((cube_integrable hd).const_mul B).mono'
    (hm.mul hd.measurable).aestronglyMeasurable
  exact Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs, Pi.mul_apply,abs_mul,abs_of_nonneg (density_nn _ _ _ _)]
    exact mul_le_mul_of_nonneg_right (hb x) (density_nn _ _ _ _))

theorem smooth_bound {K : ℕ} {O : X K → ℝ} {B : ℝ}
    (hm : Measurable O) (hb : ∀ x, |O x| ≤ B) (N : ℕ) (y : X K) :
    |smooth O N y| ≤ B := by
  unfold smooth
  apply (abs_integral_le_integral_abs).trans
  calc
    _ ≤ ∫ x, B * density N univ y x ∂cube K := by
      apply integral_mono (smooth_integrable hm hb N y).abs
        ((cube_integrable (density_cont N univ y)).const_mul B)
      intro x
      simp only [abs_mul,abs_of_nonneg (density_nn N univ y x)]
      exact mul_le_mul_of_nonneg_right (hb x) (density_nn _ _ _ _)
    _ = B := by rw [integral_const_mul,density_mass,mul_one]

theorem smooth_error {K : ℕ} {O : X K → ℝ} {B ε δ : ℝ}
    (hm : Measurable O) (hb : ∀ x, |O x| ≤ B)
    (hε : 0 < ε) (hδ : 0 < δ) (y : X K)
    (hn : ∀ x : X K, (∀ j : Fin K, ‖circle (y j.succ - x j.succ) - 1‖ < δ) →
      |O x - O y| < ε) (N : ℕ) :
    |smooth O N y - O y| ≤ ε + ((2 * B * (4 / δ^2)) / ((N:ℝ)+1)) * K := by
  let c := (2 * B * (4 / δ^2)) / ((N:ℝ)+1)
  have hd := cube_integrable (density_cont N univ y)
  have ho := cube_integrable (others_cont N y)
  have he : smooth O N y - O y = ∫ x, O x * density N univ y x -
      O y * density N univ y x ∂cube K := by
    rw [integral_sub (smooth_integrable hm hb N y) (hd.const_mul (O y)),
      integral_const_mul,density_mass,mul_one,smooth]
  rw [he]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ x, ε * density N univ y x + c * others N y x ∂cube K := by
      apply integral_mono ((smooth_integrable hm hb N y).sub (hd.const_mul (O y))).abs
        ((hd.const_mul ε).add (ho.const_mul c))
      intro x
      simp only [Pi.add_apply,Pi.sub_apply,←sub_mul,abs_mul,abs_of_nonneg (density_nn N univ y x)]
      exact density_error O hb hε hδ y hn N x
    _ = _ := by
      rw [integral_add (hd.const_mul ε) (ho.const_mul c),integral_const_mul,
        integral_const_mul,density_mass,others_mass,mul_one]

theorem smooth_limit {K : ℕ} {O : X K → ℝ} {B : ℝ}
    (hm : Measurable O) (hb : ∀ x, |O x| ≤ B) (hp : Periodic O)
    {y : X K} (hc : ContinuousAt O y) :
    Tendsto (fun N : ℕ => smooth O N y) atTop (𝓝 (O y)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hn⟩ := periodic_close hp hc (half_pos hε)
  have ht : Tendsto (fun N : ℕ => (2*B*(4/δ^2))/((N:ℝ)+1)*K) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
    simpa only [mul_one_div,mul_zero,zero_mul] using
      (h.const_mul (2*B*(4/δ^2))).mul_const (K:ℝ)
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε))] with N hN
  rw [Real.dist_eq]
  exact (smooth_error hm hb (half_pos hε) hδ y hn N).trans_lt
    (by simpa only [add_halves] using add_lt_add_right hN (ε/2))

end
end Phase

namespace Phase
open MeasureTheory Finset
open scoped Classical
noncomputable section

theorem mode_prod {K : ℕ} (k : ℕ → ℤ) (x : X K) :
    mode k x = ∏ j : Fin K, circle ((k (j.val+1):ℝ)*x j.succ) := by
  rw [mode,dot,sum_Icc,circle_sum]
  simp only [coord_succ]

theorem mode_integral {K : ℕ} (k : ℕ → ℤ) :
    (∫ x : X K, mode k x ∂cube K) = if ∀ n ∈ Icc 1 K, k n = 0 then 1 else 0 := by
  simp_rw [mode_prod]
  rw [cube_prod (fun j t => circle ((k (j.val+1):ℝ)*t))]
  simp_rw [circle_integral]
  have hiff : (∀ n ∈ Icc 1 K, k n=0) ↔ ∀ j : Fin K, k (j.val+1)=0 := by
    constructor
    · intro h j
      exact h (j.val+1) (mem_Icc.mpr ⟨by omega,j.isLt⟩)
    · intro h n hn
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
      let j : Fin K := ⟨n-1,by omega⟩
      have hj : j.val+1=n := by dsimp [j];omega
      simpa only [hj] using h j
  rw [hiff]
  by_cases hz : ∀ j : Fin K, k (j.val+1)=0
  · rw [ite_eq_left hz]
    exact prod_eq_one (fun j _ => ite_eq_left (hz j))
  · rw [ite_eq_right hz]
    push Not at hz
    obtain ⟨j,hj⟩ := hz
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

theorem mode_integral_loc {K q : ℕ} (hq : q ≤ K) (k : ℕ → ℤ) (a : ℕ → ℝ) :
    (∫ x : X K, mode k (loc q a x) ∂cube K) =
      if rel K q k then wave (dot K k a) else 0 := by
  simp_rw [mode_loc hq]
  rw [integral_const_mul,mode_integral]
  change wave (dot K k a) * (if rel K q k then 1 else 0) = _
  by_cases h : rel K q k <;> simp [h]

theorem mode_cont {K : ℕ} (k : ℕ → ℤ) : Continuous (fun x : X K => mode k x) := by
  change Continuous (fun x : X K => circle (∑ n ∈ Icc 1 K, (k n:ℝ)*coord x n))
  exact circle_cont.comp (continuous_finsetSum _
    (fun n _ => continuous_const.mul (continuous_apply (Fin.ofNat (K+1) n))))

end
end Phase

namespace Phase
open MeasureTheory Finset Filter
open scoped Classical
noncomputable section

theorem prod_cast {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∏ i ∈ s, f i:ℝ):ℂ) = ∏ i ∈ s, (f i:ℂ) :=
  map_prod Complex.ofRealHom _ _

theorem density_series {K : ℕ} (N : ℕ) (y x : X K) :
    (density N univ y x:ℂ) = ∑ u : Fin K → Fin (2*N+1),
      (triProd K N (freq u):ℂ) * (mode (freq u) y * star (mode (freq u) x)) := by
  unfold density
  rw [prod_cast]
  simp_rw [fejer_series]
  rw [Fintype.prod_sum (fun (j : Fin K) (i : Fin (2*N+1)) =>
    (tri N ((i.val:ℤ)-N):ℂ) * circle ((((i.val:ℤ)-N:ℤ):ℝ)*(y j.succ - x j.succ)))]
  apply sum_congr rfl
  intro u _
  rw [triProd,prod_Icc,prod_cast,mode_prod,mode_prod,star_prod]
  simp only [freq_succ,mul_sub,circle_sub,prod_mul_distrib]

theorem mode_norm {K : ℕ} (k : ℕ → ℤ) (x : X K) : ‖mode k x‖ = 1 :=
  norm_circle _

theorem coeff_eq {K : ℕ} (O : X K → ℝ) (k : ℕ → ℤ) :
    coeff O k = ∫ x, (O x:ℂ) * star (mode k x) ∂cube K := by
  unfold coeff mode
  simp_rw [←circle_neg]
  simp only [circle,mul_neg,neg_mul]

theorem coeff_integrable {K : ℕ} {O : X K → ℝ} {B : ℝ} (hm : Measurable O)
    (hb : ∀ x, |O x| ≤ B) (k : ℕ → ℤ) :
    Integrable (fun x => (O x:ℂ) * star (mode k x)) (cube K) := by
  have := cube_prob K
  have hmeas : Measurable (fun x : X K => (O x:ℂ) * star (mode k x)) :=
    (Complex.continuous_ofReal.measurable.comp hm).mul (mode_cont k).star.measurable
  refine (integrable_const B).mono' hmeas.aestronglyMeasurable (Eventually.of_forall ?_)
  intro x
  simpa only [norm_mul,norm_star,mode_norm,Complex.norm_real,Real.norm_eq_abs,mul_one]
    using hb x

theorem smooth_series {K : ℕ} {O : X K → ℝ} {B : ℝ} (hm : Measurable O)
    (hb : ∀ x, |O x| ≤ B) (N : ℕ) (y : X K) :
    (smooth O N y:ℂ) = ∑ u : Fin K → Fin (2*N+1),
      (triProd K N (freq u):ℂ) * coeff O (freq u) * mode (freq u) y := by
  let term := fun (u : Fin K → Fin (2*N+1)) (x : X K) =>
    (triProd K N (freq u):ℂ) * ((O x:ℂ) * star (mode (freq u) x)) * mode (freq u) y
  have ht : ∀ u, Integrable (term u) (cube K) :=
    fun u => ((coeff_integrable hm hb (freq u)).const_mul _).mul_const _
  calc
    _ = ∫ x, ∑ u, term u x ∂cube K := by
      rw [smooth,←integral_complex_ofReal]
      apply integral_congr_ae
      refine Eventually.of_forall ?_
      intro x
      dsimp only
      rw [Complex.ofReal_mul,density_series,mul_sum]
      apply sum_congr rfl
      intro u _
      unfold term
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => ht i)]
      apply sum_congr rfl
      intro u _
      unfold term
      rw [integral_mul_const,integral_const_mul,coeff_eq]

theorem smooth_cont {K : ℕ} {O : X K → ℝ} {B : ℝ} (hm : Measurable O)
    (hb : ∀ x, |O x| ≤ B) (N : ℕ) : Continuous (smooth O N) := by
  have he : smooth O N = fun y : X K => (∑ u : Fin K → Fin (2*N+1),
      (triProd K N (freq u):ℂ) * coeff O (freq u) * mode (freq u) y).re := by
    funext y
    rw [←smooth_series hm hb]
    rfl
  rw [he]
  exact Complex.continuous_re.comp (continuous_finsetSum _ (fun u _ =>
    continuous_const.mul (mode_cont (freq u))))

end
end Phase

namespace Phase
open MeasureTheory Finset Filter
open scoped Topology Classical
noncomputable section

def average {K : ℕ} (O : X K → ℝ) (q : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∫ x, O (loc q a x) ∂cube K

def term {K : ℕ} (O : X K → ℝ) (q : ℕ) (a : ℕ → ℝ) (N : ℕ) (k : ℕ → ℤ) : ℝ :=
  ((triProd K N k:ℂ) * coeff O k * (if rel K q k then wave (dot K k a) else 0)).re

def project {K : ℕ} (O : X K → ℝ) (Q R : ℕ) (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ u : Fin K → Fin (2*N+1),
    if rel K R (freq u) ∧ ¬ rel K Q (freq u) then
      triProd K N (freq u) * (coeff O (freq u) * (1-wave (dot K (freq u) a))).re else 0

theorem average_limit {K : ℕ} {O : X K → ℝ} {B : ℝ}
    (hm : Measurable O) (hb : ∀ x, |O x| ≤ B) (hp : Periodic O)
    {q : ℕ} {a : ℕ → ℝ} (hc : ∀ᵐ x ∂cube K, ContinuousAt O (loc q a x)) :
    Tendsto (fun N : ℕ => average (smooth O N) q a) atTop (𝓝 (average O q a)) := by
  have := cube_prob K
  apply tendsto_integral_of_dominated_convergence (F:=fun N x => smooth O N (loc q a x))
    (f:=fun x => O (loc q a x)) (fun _ => B)
  · intro N
    exact ((smooth_cont hm hb N).comp (loc_cont q a)).aestronglyMeasurable
  · exact integrable_const _
  · intro N
    exact Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact smooth_bound hm hb _ _)
  · filter_upwards [hc] with x hx
    exact smooth_limit hm hb hp hx

theorem average_sum {K q : ℕ} {O : X K → ℝ} {B : ℝ} (hm : Measurable O)
    (hb : ∀ x, |O x| ≤ B) (hq : q ≤ K) (a : ℕ → ℝ) (N : ℕ) :
    average (smooth O N) q a = ∑ u : Fin K → Fin (2*N+1), term O q a N (freq u) := by
  let F := fun (u : Fin K → Fin (2*N+1)) (x : X K) =>
    (triProd K N (freq u):ℂ) * coeff O (freq u) * mode (freq u) (loc q a x)
  have hi : ∀ u, Integrable (F u) (cube K) := by
    intro u
    apply cube_integrable
    exact continuous_const.mul ((mode_cont (freq u)).comp (loc_cont q a))
  have he : (average (smooth O N) q a:ℂ) = ∑ u, ∫ x, F u x ∂cube K := by
    rw [average,←integral_complex_ofReal,←integral_finsetSum _ (fun i _ => hi i)]
    exact integral_congr_ae (Eventually.of_forall (fun x => smooth_series hm hb N (loc q a x)))
  have hre := congrArg Complex.re he
  rw [Complex.ofReal_re,Complex.re_sum] at hre
  apply hre.trans
  apply sum_congr rfl
  intro u _
  unfold F term
  rw [integral_const_mul,mode_integral_loc hq]

theorem term_diff {K Q R : ℕ} (O : X K → ℝ) (hqr : Q ≤ R) (hr : R ≤ K)
    (a : ℕ → ℝ) (N : ℕ) (k : ℕ → ℤ) :
    (term O R 0 N k - term O Q 0 N k) - (term O R a N k - term O Q a N k) =
      if rel K R k ∧ ¬ rel K Q k then
        triProd K N k * (coeff O k * (1-wave (dot K k a))).re else 0 := by
  by_cases hq : rel K Q k
  · simp [term,hq,rel_mono hqr hr hq]
  by_cases h : rel K R k
  · have hz : dot K k 0 = 0 := by simp [dot]
    simp only [term,h,hq,hz,wave_zero,not_false_eq_true,and_self,ite_true,ite_false,
      mul_zero,mul_one,Complex.zero_re,sub_zero,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im]
    ring
  · simp [term,h,hq]

theorem project_identity {K Q R : ℕ} {O : X K → ℝ} {B : ℝ} (hm : Measurable O)
    (hb : ∀ x, |O x| ≤ B) (hqr : Q ≤ R) (hr : R ≤ K) (a : ℕ → ℝ) (N : ℕ) :
    (average (smooth O N) R 0 - average (smooth O N) Q 0) -
      (average (smooth O N) R a - average (smooth O N) Q a) = project O Q R a N := by
  simp only [average_sum hm hb hr,average_sum hm hb (hqr.trans hr),←sum_sub_distrib]
  exact sum_congr rfl (fun u _ => term_diff O hqr hr a N (freq u))

theorem project_limit {K Q R : ℕ} {O : X K → ℝ} {B : ℝ} (hm : Measurable O)
    (hb : ∀ x, |O x| ≤ B) (hp : Periodic O) (hqr : Q ≤ R) (hr : R ≤ K) (a : ℕ → ℝ)
    (hR₀ : ∀ᵐ x ∂cube K, ContinuousAt O (loc R 0 x))
    (hQ₀ : ∀ᵐ x ∂cube K, ContinuousAt O (loc Q 0 x))
    (hRa : ∀ᵐ x ∂cube K, ContinuousAt O (loc R a x))
    (hQa : ∀ᵐ x ∂cube K, ContinuousAt O (loc Q a x)) :
    Tendsto (project O Q R a) atTop
      (𝓝 ((average O R 0 - average O Q 0) - (average O R a - average O Q a))) := by
  have h₀ := (average_limit hm hb hp hR₀).sub (average_limit hm hb hp hQ₀)
  have ha := (average_limit hm hb hp hRa).sub (average_limit hm hb hp hQa)
  exact (h₀.sub ha).congr' (Eventually.of_forall (project_identity hm hb hqr hr a))

end
end Phase

namespace Phase
open MeasureTheory Finset Filter
open scoped Topology Classical
noncomputable section

def Invariant (K : ℕ) (off : (ℕ → ℝ) → ℝ) : Prop :=
  ∀ a b : ℕ → ℝ, (∀ n ∈ Icc 1 K, wave (a n) = wave (b n)) → off a = off b

def observable (K : ℕ) (off : (ℕ → ℝ) → ℝ) (x : X K) : ℝ :=
  off (fun n => 2 * Real.pi * coord x n)

theorem observable_periodic {K : ℕ} {off : (ℕ → ℝ) → ℝ} (h : Invariant K off) :
    Periodic (observable K off) := by
  intro x y he
  apply h
  intro n hn
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
  let j : Fin K := ⟨n-1,by omega⟩
  have hj : n = j.val+1 := by dsimp [j]; omega
  rw [hj,coord_succ,coord_succ]
  exact he j

theorem observable_avg {K : ℕ} {off : (ℕ → ℝ) → ℝ} (h : Invariant K off)
    (q : ℕ) (a : ℕ → ℝ) :
    average (observable K off) q a = ∫ x : X K, off (angle q x + a) ∂cube K := by
  apply integral_congr_ae
  refine Eventually.of_forall ?_
  intro x
  apply h
  intro n hn
  rw [coord_loc hn,mul_div_cancel₀ _ (by positivity),Pi.add_apply]

theorem observable_limit {K Q R : ℕ} {off : (ℕ → ℝ) → ℝ} (h : Invariant K off)
    (hm : Measurable (observable K off)) (hb : ∃ B : ℝ, ∀ x, |observable K off x| ≤ B)
    (hqr : Q ≤ R) (hr : R ≤ K) (a : ℕ → ℝ)
    (hR₀ : ∀ᵐ x ∂cube K, ContinuousAt (observable K off) (loc R 0 x))
    (hQ₀ : ∀ᵐ x ∂cube K, ContinuousAt (observable K off) (loc Q 0 x))
    (hRa : ∀ᵐ x ∂cube K, ContinuousAt (observable K off) (loc R a x))
    (hQa : ∀ᵐ x ∂cube K, ContinuousAt (observable K off) (loc Q a x)) :
    Tendsto (project (observable K off) Q R a) atTop
      (𝓝 (((∫ x : X K, off (angle R x + 0) ∂cube K) - (∫ x : X K, off (angle Q x + 0) ∂cube K)) -
      ((∫ x : X K, off (angle R x + a) ∂cube K) - (∫ x : X K, off (angle Q x + a) ∂cube K)))) := by
  obtain ⟨_,hB⟩ := hb
  simpa only [observable_avg h] using
    project_limit hm hB (observable_periodic h) hqr hr a hR₀ hQ₀ hRa hQa

def fieldMap (K : ℕ) (r θ : ℂ → ℂ) (a : ℕ → ℝ) (z : ℂ) : ℂ := r z +
  ∑ n ∈ Finset.Icc 1 K, 2 * Complex.cos (θ z + (a n : ℂ) - z * (Real.log n : ℂ)) /
      (Real.sqrt n : ℂ)

theorem field_same (K : ℕ) (r θ : ℂ → ℂ) (a b : ℕ → ℝ)
    (h : ∀ n ∈ Icc 1 K, wave (a n) = wave (b n)) : fieldMap K r θ a = fieldMap K r θ b := by
  funext z
  unfold fieldMap
  refine congrArg (r z + ·) (sum_congr rfl ?_)
  intro n hn
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h n hn)
  have he : (a n:ℂ) = (b n:ℂ) + (m:ℂ) * (2 * Real.pi) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    exact hm.trans (by ring)
  rw [he,show θ z + ((b n:ℂ)+(m:ℂ)*(2*Real.pi)) - z * Real.log n =
    (θ z + (b n:ℂ) - z * Real.log n) + (m:ℂ)*(2*Real.pi) by ring,
    Complex.cos_add_int_mul_two_pi]

def observe (K : ℕ) (t ell L : ℝ) (w : ℕ → ℂ → ℂ) (f : ℂ → ℂ) : ℝ :=
  let roots := {z : ℂ | t < z.re ∧ z.re < t + ell ∧ |L * z.im| ≤ 2 ∧ f z = 0}
  ∑ j ∈ Finset.range K,
    let m := fun z => analyticOrderNatAt f z
    let W := ∑ᶠ z ∈ roots, (m z : ℂ) * w j z
    let D := ∑ᶠ z ∈ roots, (m z : ℝ) * ‖w j z‖^2
    ‖W‖^2 - D

theorem field_invariant (K : ℕ) (t ell L : ℝ) (w : ℕ → ℂ → ℂ) (r θ : ℂ → ℂ) :
    Invariant K (fun a => observe K t ell L w (fieldMap K r θ a)) := by
  intro a b h
  exact congrArg (observe K t ell L w) (field_same K r θ a b h)

end
end Phase

namespace Phase
open MeasureTheory Filter Finset
open scoped Topology Classical
noncomputable section

theorem twist_limit {K Q R : ℕ} {off : (ℕ → ℝ) → ℝ} (h : Invariant K off)
    (hm : Measurable (observable K off)) (hb : ∃ B : ℝ, ∀ x, |observable K off x| ≤ B)
    (hqr : Q ≤ R) (hr : R ≤ K) (twist : (ℕ → ℕ → ℝ) → ℕ → ℝ)
    (hz : twist 0 = 0) (d : ℕ → ℕ → ℝ)
    (hc : ∀ q ∈ ({Q,R} : Finset ℕ), ∀ b ∈ ({0,d} : Finset (ℕ → ℕ → ℝ)),
      ∀ᵐ x ∂cube K, ContinuousAt (observable K off) (loc q (twist b) x)) :
    Tendsto (project (observable K off) Q R (twist d)) atTop
      (𝓝 (((∫ x : X K, off (angle R x + twist 0) ∂cube K) -
         (∫ x : X K, off (angle Q x + twist 0) ∂cube K)) -
        ((∫ x : X K, off (angle R x + twist d) ∂cube K) -
         (∫ x : X K, off (angle Q x + twist d) ∂cube K)))) := by
  have hR₀ := hc R (by simp) 0 (by simp)
  have hQ₀ := hc Q (by simp) 0 (by simp)
  rw [hz] at hR₀ hQ₀ ⊢
  exact observable_limit h hm hb hqr hr (twist d) hR₀ hQ₀
    (hc R (by simp) d (by simp)) (hc Q (by simp) d (by simp))

end
end Phase

namespace Phase
open Set Filter Complex
open scoped Topology
noncomputable section

theorem diff_exp_branch {U : Set ℂ} (ho : IsOpen U) {f g : ℂ → ℂ}
    (hf : ContinuousOn f U) (hg : EqOn (Complex.exp ∘ f) g U)
    {z : ℂ} (hz : z ∈ U) (hd : DifferentiableAt ℂ g z) (h0 : g z ≠ 0) :
    DifferentiableAt ℂ f z := by
  have hfz := hf.continuousAt (ho.mem_nhds hz)
  have hc : ContinuousAt (fun w => (f w - f z).im) z :=
    Complex.continuous_im.continuousAt.comp (hfz.sub continuousAt_const)
  have hsmall : ∀ᶠ w in 𝓝 z, (f w-f z).im ∈ Set.Ioo (-Real.pi) Real.pi := by
    apply hc.eventually
    change Ioo (-Real.pi) Real.pi ∈ 𝓝 ((f z-f z).im)
    simp only [sub_self,Complex.zero_im]
    exact Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
  have heq : (fun w => Complex.log (g w / g z) + f z) =ᶠ[𝓝 z] f := by
    filter_upwards [ho.mem_nhds hz,hsmall] with w hw hws
    have hz' : Complex.exp (f z) = g z := hg hz
    have hw' : Complex.exp (f w) = g w := hg hw
    rw [←hw',←hz',←Complex.exp_sub,Complex.log_exp hws.1 hws.2.le,sub_add_cancel]
  have hgd : DifferentiableAt ℂ (fun w => g w/g z) z := hd.div_const _
  have hslit : g z / g z ∈ Complex.slitPlane := by
    rw [div_self h0]
    simp

  have hl : DifferentiableAt ℂ Complex.log (g z / g z) := Complex.differentiableAt_log hslit
  have hl2 : DifferentiableAt ℂ (Complex.log ∘ (fun w => g w / g z)) z :=
    DifferentiableAt.comp z hl hgd
  change DifferentiableAt ℂ (fun w => Complex.log (g w / g z)) z at hl2
  have hh := hl2.add_const (f z)
  exact hh.congr_of_eventuallyEq heq.symm

theorem gamma_exists : ∃ G : ℂ → ℂ,
    G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) ∧
      ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w := by
  let U := {z : ℂ | 0 < z.re}
  let x : ℂ := 1/4
  have hx : x ∈ U := by norm_num [x,U,Complex.div_re]
  have ho : IsOpen U := Complex.isOpen_re_gt 0
  have hu : IsSimplyConnected U := by
    have hC : ContractibleSpace U := (convex_halfSpace_re_gt 0).contractibleSpace ⟨x,hx⟩
    exact @SimplyConnectedSpace.ofContractible U _ hC
  have hdiff : ∀ z ∈ U, DifferentiableAt ℂ Complex.Gamma z := by
    intro z hz
    have hz0 : 0 < z.re := hz
    apply Complex.differentiableAt_Gamma
    intro m eq
    have hh := congrArg Complex.re eq
    simp only [Complex.neg_re,Complex.natCast_re] at hh
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hc : ContinuousOn Complex.Gamma U := fun z hz => (hdiff z hz).continuousAt.continuousWithinAt
  have hzero : (0:ℂ) ∉ Complex.Gamma '' U := by
    rintro ⟨z,hz,he⟩
    exact Complex.Gamma_ne_zero_of_re_pos hz he
  obtain ⟨f,hf,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hu ho hc hzero
  let c : ℂ := (Real.log ‖Complex.Gamma x‖:ℂ)
  have hcExp : Complex.exp c = Complex.Gamma x := by
    unfold c x
    rw [show (1/4:ℂ) = ((1/4:ℝ):ℂ) by norm_num,Complex.Gamma_ofReal,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (Real.Gamma_pos_of_pos (by norm_num)),←Complex.ofReal_exp,
      Real.exp_log (Real.Gamma_pos_of_pos (by norm_num))]
  let G : ℂ → ℂ := fun z => f z - f x + c
  refine ⟨G,by change G x = c; simp [G],?_⟩
  intro z hz
  have hfz : DifferentiableAt ℂ f z := diff_exp_branch ho hf he hz (hdiff z hz)
    (Complex.Gamma_ne_zero_of_re_pos hz)
  refine ⟨(hfz.sub_const (f x)).add_const c,?_⟩
  have h1 : Complex.exp (f z) = Complex.Gamma z := he hz
  have h2 : Complex.exp (f x) = Complex.Gamma x := he hx
  simp only [G,Complex.exp_add,Complex.exp_sub,h1,h2,hcExp]
  exact div_mul_cancel₀ _ (Complex.Gamma_ne_zero_of_re_pos (show 0 < x.re from hx))

end
end Phase
