import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

theorem Conjectures.TriangleLogSaving.F04a : (∀ (a : ℕ), 0 < a →
  let f2 : ℕ → ℝ := fun p => ((p : ℝ) / ((p : ℝ) - 1)) ^ 2
  let va : ℕ → ℝ := fun q =>
    if q = 0 then 0
    else (if Squarefree q then 1 else 0) *
      ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 *
      (if Nat.Coprime q a then 1 else 0)
  (∀ s : ℂ, 0 < s.re →
    Summable (fun p : Nat.Primes =>
      if (p : ℕ) ∣ a then (0 : ℝ)
      else ‖(((f2 (p : ℕ) - 1 : ℝ) : ℂ) * ((p : ℂ) ^ (-s))) /
            (1 + (p : ℂ) ^ (-s))‖)) ∧
  (∀ s : ℂ, 1 < s.re →
    Summable (fun q : ℕ => ‖(va (q + 1) : ℂ) * (((q + 1 : ℕ) : ℂ) ^ (-s))‖) ∧
    (∑' q : ℕ, (va (q + 1) : ℂ) * (((q + 1 : ℕ) : ℂ) ^ (-s))) *
        riemannZeta (2 * s) =
      riemannZeta s *
        (∏ p ∈ a.primeFactors, (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹) *
        ∏' p : Nat.Primes,
          (if (p : ℕ) ∣ a then (1 : ℂ)
           else 1 + (((f2 (p : ℕ) - 1 : ℝ) : ℂ) * (((p : ℕ) : ℂ) ^ (-s))) /
                    (1 + ((p : ℕ) : ℂ) ^ (-s))))) := by
  intro a ha f2 va
  have vb (p : ℕ) (hp : p.Prime) : |f2 p - 1| ≤ 6/(p:ℝ) ∧ |f2 p| ≤ 4 := by
    have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have pp : 0 < (p:ℝ) := by linarith
    let r := (p:ℝ) / (p-1:ℝ)
    have hpp : 0 < (p:ℝ) - 1 := by linarith
    have r1 : 1 ≤ r := (one_le_div hpp).mpr (by linarith)
    have r2 : r ≤ 2 := (div_le_iff₀ hpp).mpr (by linarith)
    change |r^2-1| ≤ _ ∧ |r^2| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ r1)),le_div_iff₀ pp,abs_of_nonneg (sq_nonneg r)]
    have h : (r-1)*(p:ℝ) = r := by unfold r; field_simp; ring
    rw [show (r^2-1)*(p:ℝ) = r*(r+1) by linear_combination (r+1)*h]
    constructor <;> nlinarith
  let P := fun (s : ℂ) (n : ℕ) => (n:ℂ)^(-s)
  have pn (s : ℂ) (p : ℕ) (hp : p.Prime) : ‖P s p‖ = 1/(p:ℝ)^s.re := by
    unfold P
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, Real.rpow_neg (by positivity), one_div]
  have small (s : ℂ) (hs : 0 < s.re) (p : ℕ) (hp : p.Prime) :
      ‖P s p‖ ≤ 1/(2:ℝ)^s.re := by
    rw [pn s p hp]
    exact one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow (by norm_num)
      (by exact_mod_cast hp.two_le) hs.le)
  have lt (s : ℂ) (hs : 0 < s.re) : 1/(2:ℝ)^s.re < 1 :=
    (div_lt_one (by positivity)).mpr (Real.one_lt_rpow (by norm_num) hs)
  let X := fun (s : ℂ) (p : Nat.Primes) =>
    if (p:ℕ) ∣ a then (0:ℂ) else ((f2 p - 1:ℝ):ℂ)*P s p/(1+P s p)
  have sx (s : ℂ) (hs : 0 < s.re) : Summable (fun p => ‖X s p‖) := by
    let d := 1-1/(2:ℝ)^s.re
    have pd : 0 < d := sub_pos.mpr (lt s hs)
    have sm := ((Real.summable_one_div_nat_rpow.mpr (show 1 < s.re+1 by linarith)).mul_left
      (6/d)).subtype (fun p : ℕ => Nat.Prime p)
    refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) ?_ sm
    intro p
    change ‖X s p‖ ≤ 6/d*(1/(p:ℝ)^(s.re+1))
    unfold X
    split
    · rw [norm_zero]; positivity
    have pp : 0 < (p:ℝ) := by exact_mod_cast p.property.pos
    have hd : d ≤ ‖1+P s p‖ := by
      have h := norm_sub_le (1+P s p) (P s p)
      rw [add_sub_cancel_right,norm_one] at h
      unfold d
      linarith [small s hs p p.property]
    rw [norm_div,norm_mul, Complex.norm_real,Real.norm_eq_abs,pn s p p.property]
    refine (div_le_div₀ (by positivity : 0 ≤ 6/(p:ℝ)*(1/(p:ℝ)^s.re)) (mul_le_mul_of_nonneg_right (vb p p.property).1
      (by positivity : 0 ≤ 1/(p:ℝ)^s.re)) pd hd).trans_eq ?_
    rw [Real.rpow_add pp,Real.rpow_one]
    ring
  constructor
  · intro s hs
    simpa only [X, P, apply_ite norm, norm_zero] using sx s hs
  intro s hs
  have hsp : 0 < s.re := by linarith
  have va1 : va 1 = 1 := by simp [va]
  have vm : ∀ {m n : ℕ}, m.Coprime n → va (m*n) = va m * va n := by
    intro m n hmn
    change va (m*n) = va m * va n
    by_cases hm : m = 0
    · simp [hm, va]
    by_cases hn : n = 0
    · simp [hn, va]
    simp only [va, if_neg hm, if_neg hn, if_neg (mul_ne_zero hm hn),
      Nat.squarefree_mul_iff, Nat.coprime_mul_iff_left, Nat.totient_mul hmn,
      Nat.cast_mul, mul_div_mul_comm, mul_pow]
    by_cases s : Squarefree m <;> by_cases t : Squarefree n <;> by_cases u : m.Coprime a <;> by_cases v : n.Coprime a <;> simp only [s,t,u,v,hmn,and_true,true_and,false_and,and_false,ite_true,ite_false,zero_mul,mul_zero,one_mul,mul_one] <;> first | ring1 | grind
  let F := fun n : ℕ => (va n:ℂ) * P s n
  have F0 : F 0 = 0 := by simp [F,va]
  have F1 : F 1 = 1 := by simp [F,va1,P]
  have FM : ∀ {m n : ℕ}, m.Coprime n → F (m*n) = F m * F n := by
    intro m n hc
    have h : P s (m*n) = P s m * P s n :=
      map_mul (riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs)) m n
    unfold F
    rw [vm hc,h,Complex.ofReal_mul]
    ring
  have high (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : k ∉ Finset.range 2) : F (p^k) = 0 := by
    rw [Finset.mem_range] at hk
    have hn : ¬ Squarefree (p^k) := by rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]; omega
    simp [F,va,hn]
  have prime (p : ℕ) (hp : p.Prime) :
      F p = if p ∣ a then 0 else (f2 p:ℂ) * P s p := by
    by_cases bad : p ∣ a <;>
      simp [F,va,hp.ne_zero,hp.squarefree,hp.coprime_iff_not_dvd,bad,Nat.totient_prime hp,
        Nat.cast_sub hp.one_le,f2]
  let f := fun n => ‖F n‖
  have fp (n : ℕ) : 0 ≤ f n := norm_nonneg _
  have f1 : f 1 = 1 := by simp [f,F1]
  have fm : ∀ {m n : ℕ}, m.Coprime n → f (m*n) = f m * f n := by
    intro m n hc
    simp only [f,FM hc,norm_mul]
  have high' (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : k ∉ Finset.range 2) : f (p^k) = 0 := by
    rw [show f (p^k) = ‖F (p^k)‖ from rfl,high p hp k hk,norm_zero]
  have sm : ∀ {p : ℕ}, p.Prime → Summable (fun i : ℕ => ‖f (p^i)‖) := by
    intro p hp
    exact summable_of_ne_finset_zero (s := Finset.range 2) fun i hi => by rw [high' p hp i hi,norm_zero]
  let R := fun n : ℕ => 4 * (1 / (n:ℝ)^s.re)
  have rp (n : ℕ) : 0 ≤ R n := by unfold R; positivity
  have rs : Summable R := (Real.summable_one_div_nat_rpow.mpr hs).mul_left 4
  have local_le (p : ℕ) (hp : p.Prime) :
      (∑' i : ℕ, f (p^i)) ≤ 1 + R p := by
    rw [tsum_eq_sum (high' p hp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, f1, zero_add, pow_one]
    apply add_le_add le_rfl
    unfold f
    rw [prime p hp]
    split
    · rw [norm_zero]; exact rp p
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,pn s p hp]
    exact mul_le_mul_of_nonneg_right (vb p hp).2 (by positivity)
  have bound (N : ℕ) : (∑ n ∈ Finset.range N, f (n+1)) ≤
      Real.exp (∑' n, R n) := by
    let s := Nat.smoothNumbers (N+2)
    let e : ℕ → s := fun i => ⟨min i N + 1, Nat.mem_smoothNumbers_of_lt (by omega)
      (by have := min_le_right i N; omega)⟩
    have he (i : ℕ) (hi : i ∈ Finset.range N) : (e i : ℕ) = i+1 := by
      simp [e, min_eq_left (Finset.mem_range.mp hi).le]
    have inj : Set.InjOn e (Finset.range N) := by
      intro i hi j hj hij
      have h := congrArg Subtype.val hij
      rw [he i hi, he j hj] at h
      omega
    have eu := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
      f1 (@fm) (@sm) (N+2)).2
    calc
      _ = ∑ i ∈ (Finset.range N).image e, f (i:ℕ) := by
        rw [Finset.sum_image inj]
        exact Finset.sum_congr rfl fun i hi => by rw [he i hi]
      _ ≤ ∑' i : s, f (i:ℕ) := eu.summable.sum_le_tsum _ (fun i _ => fp _)
      _ = ∏ p ∈ (N+2).primesBelow, ∑' i : ℕ, f (p^i) := eu.tsum_eq
      _ ≤ ∏ p ∈ (N+2).primesBelow, (1 + R p) :=
        Finset.prod_le_prod₀ (fun p _ => tsum_nonneg (fun i => fp _))
          (fun p hp => local_le p (Nat.mem_primesBelow.mp hp).2)
      _ ≤ _ := (Real.prod_one_add_le_exp_sum _ rp).trans
          (Real.exp_le_exp.mpr (rs.sum_le_tsum _ (fun n _ => rp n)))
  have sf : Summable (fun n => f (n+1)) := summable_of_sum_range_le (fun n => fp (n+1)) bound
  refine ⟨sf, ?_⟩
  have sf' : Summable (fun n => ‖F n‖) := (summable_nat_add_iff 1).mp sf
  have ef := EulerProduct.eulerProduct_hasProd F1 (@FM) sf' F0
  rw [sf'.of_norm.tsum_eq_zero_add, F0,zero_add] at ef
  let Y := fun n : ℕ => if n ∣ a then (1 + P s n)⁻¹ else 1
  have ey : HasProd (fun p : Nat.Primes => Y p)
      (∏ p ∈ a.primeFactors, (1 + P s p)⁻¹) := by
    change HasProd (Y ∘ (Subtype.val : {p : ℕ // p ∈ {n | Nat.Prime n}} → ℕ)) _
    rw [hasProd_subtype_iff_mulIndicator]
    have eq : (∏ p ∈ a.primeFactors, (1+P s p)⁻¹) =
        ∏ p ∈ a.primeFactors, ({n : ℕ | Nat.Prime n} : Set ℕ).mulIndicator Y p := by
      refine Finset.prod_congr rfl ?_
      intro p hp
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
      rw [Set.mulIndicator_of_mem (show p ∈ {n : ℕ | Nat.Prime n} from hp)]
      simp [Y, hd]
    rw [eq]
    refine hasProd_prod_of_ne_finset_one ?_
    intro p hp
    by_cases h : Nat.Prime p
    · have hn : ¬ p ∣ a := fun d => hp (Nat.mem_primeFactors.mpr ⟨h,d,ha.ne'⟩)
      simp [Set.mulIndicator,Y,h,hn]
    · simp [Set.mulIndicator,h]
  let Z := fun p : Nat.Primes => if (p:ℕ) ∣ a then (1:ℂ)
    else 1 + ((f2 p - 1:ℝ):ℂ)*P s p/(1+P s p)
  have ez : HasProd Z (∏' p, Z p) := by
    apply Multipliable.hasProd
    have h := multipliable_one_add_of_summable (sx s hsp)
    have e : Z = fun p => 1 + X s p := by
      funext p
      unfold Z X
      split <;> simp
    rw [e]
    exact h
  have h2s : 1 < (2*s).re := by simp; linarith
  have lhs := ef.mul (riemannZeta_eulerProduct_hasProd h2s)
  have rhs := ((riemannZeta_eulerProduct_hasProd hs).mul ey).mul ez
  refine lhs.unique ?_
  refine rhs.congr_fun ?_
  intro p
  have pp : (p:ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hpow : (p:ℂ)^(-(2*s)) = P s p * P s p := by
    rw [show -(2*s) = -s + -s by ring, Complex.cpow_add _ _ pp]
  have hn := (small s hsp p p.property).trans_lt (lt s hsp)
  have hminus : 1 - P s p ≠ 0 := sub_ne_zero.mpr (by
    intro h; rw [← h,norm_one] at hn; exact lt_irrefl _ hn)
  have hplus : 1 + P s p ≠ 0 := by
    intro h
    rw [show P s p = -1 by linear_combination h, norm_neg,norm_one] at hn
    exact lt_irrefl _ hn
  rw [tsum_eq_sum (high p p.property)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,F1,zero_add,pow_one,
    prime p p.property,hpow,show 1-P s p*P s p = (1-P s p)*(1+P s p) by ring]
  change _ = ((1-P s p)⁻¹ * Y p) * Z p
  unfold Y Z
  by_cases h : (p:ℕ) ∣ a <;> simp only [h,ite_true,ite_false,Complex.ofReal_sub,Complex.ofReal_one] <;>
    field_simp <;> ring
