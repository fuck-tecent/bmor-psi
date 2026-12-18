import Conjectures.TriangleLogSaving.Am112.AmSpec
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace PairBudget
open Finset
noncomputable section

def divWt (D : Finset ℕ) : ℝ := ∏ p ∈ D, wt p

def moment (P : Finset ℕ) : ℝ := ∑ D ∈ P.powerset, divWt D * Real.log (size D)

theorem mass_sum (P : Finset ℕ) : mass P = ∑ D ∈ P.powerset, divWt D :=
  Finset.prod_one_add P

theorem weight_nonneg (D : Finset ℕ) : 0 ≤ divWt D := by unfold divWt wt; positivity

theorem size_positive {D : Finset ℕ} (h : ∀ p ∈ D, 0 < p) : 0 < size D := by
  unfold size
  exact prod_pos h

theorem moment_bound (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) :
    moment P ≤ mass P * ∑ p ∈ P, wt p * Real.log p := by
  induction P using Finset.induction_on with
  | empty => simp [moment,divWt,size,mass]
  | insert p P hp ih =>
    have ppos : 0 < p := hP p (mem_insert_self _ _)
    have hP' : ∀ q ∈ P, 0 < q := fun q hq => hP q (mem_insert_of_mem hq)
    have h := ih hP'
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast ppos)
    have hw : 0 ≤ wt p := by unfold wt; positivity
    have hm : 0 ≤ mass P := by unfold mass wt; positivity
    have he : (∑ D ∈ P.powerset, divWt (insert p D) * Real.log (size (insert p D))) =
        wt p * (Real.log p * mass P + moment P) := by
      calc
        _ = ∑ D ∈ P.powerset, wt p * (Real.log p * divWt D + divWt D * Real.log (size D)) := by
          apply sum_congr rfl
          intro D hD
          have hDP := mem_powerset.mp hD
          have hnp : p ∉ D := fun h => hp (hDP h)
          have hsz := size_positive (fun q hq => hP' q (hDP hq))
          have hs : size (insert p D) = p*size D := prod_insert hnp
          have hwD : divWt (insert p D) = wt p*divWt D := prod_insert hnp
          rw [hs,hwD,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
          ring
        _ = _ := by rw [←mul_sum,sum_add_distrib,←mul_sum,←mass_sum,moment]
    change (∑ D ∈ (insert p P).powerset, divWt D * Real.log (size D)) ≤ _
    rw [sum_powerset_insert hp,he,←moment,show mass (insert p P)= (1+wt p)*mass P from prod_insert hp,
      sum_insert hp]
    have h₁ := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1+wt p)
    have h₂ : 0 ≤ wt p * (wt p * (Real.log p*mass P)) := by positivity
    nlinarith only [h₁,h₂]

theorem sum_floor_prime_log (y : ℕ) :
    ∑ p ∈ y.primesLE, (y/p : ℕ) * Real.log p ≤ (y:ℝ)*Real.log y := by
  have he : (∑ p ∈ y.primesLE, (y/p : ℕ)*Real.log p) =
      ∑ n ∈ Ioc 0 y, ∑ p ∈ n.primeFactors, Real.log p := by
    calc
      _ = ∑ p ∈ y.primesLE, ∑ n ∈ Ioc 0 y, if p ∣ n then Real.log p else 0 := by
        apply sum_congr rfl
        intro p hp
        rw [←sum_filter,sum_const,Nat.Ioc_filter_dvd_card_eq_div,nsmul_eq_mul]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro n hn
        rw [←sum_filter]
        congr 1
        ext p
        simp only [mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
        have hn' := mem_Ioc.mp hn
        exact ⟨fun ⟨⟨hy,hp⟩,hd⟩ => ⟨hp,hd,by omega⟩,
          fun ⟨hp,hd,_⟩ => ⟨⟨(Nat.le_of_dvd hn'.1 hd).trans hn'.2,hp⟩,hd⟩⟩
  rw [he]
  calc
    _ ≤ ∑ n ∈ Ioc 0 y, Real.log y := by
      apply sum_le_sum
      intro n hn
      have hpos := (mem_Ioc.mp hn).1
      have hle := (mem_Ioc.mp hn).2
      have hprod := Nat.prod_primeFactors_dvd n
      have hposp (p : ℕ) (hp : p ∈ n.primeFactors) : (0:ℝ)<p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      rw [←Real.log_prod (fun p hp => (hposp p hp).ne'),←Nat.cast_prod]
      have hP : 0 < ∏ p ∈ n.primeFactors, p := prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
      exact Real.log_le_log (by exact_mod_cast hP) (by exact_mod_cast (Nat.le_of_dvd hpos hprod).trans hle)
    _ = _ := by rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]

theorem sum_wt_log (y : ℕ) (hy : 2 ≤ y) :
    ∑ p ∈ y.primesLE, wt p * Real.log p ≤ 4*Real.log y := by
  have hy0 : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  calc
    _ ≤ ∑ p ∈ y.primesLE, (4/(y:ℝ))*((y/p:ℕ)*Real.log p) := by
      apply sum_le_sum
      intro p hp
      have hp2 := (Nat.prime_of_mem_primesLE hp).two_le
      have hp0 : 0 < p := by omega
      have hpy := Nat.le_of_mem_primesLE hp
      have hq : 1 ≤ y/p := Nat.div_pos hpy hp0
      have hd := Nat.mod_add_div y p
      have hr := Nat.mod_lt y hp0
      have hpq : p ≤ p*(y/p) := by simpa only [mul_one] using Nat.mul_le_mul_left p hq
      have hN : y ≤ 2*p*(y/p) := by rw [mul_assoc];omega
      have hR : (y:ℝ) ≤ 2*(p:ℝ)*(y/p:ℕ) := by exact_mod_cast hN
      have hpR : 0 < (p:ℝ) := by exact_mod_cast hp0
      have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
      have hwt : wt p ≤ 4/(y:ℝ)*(y/p:ℕ) := by
        rw [wt,div_mul_eq_mul_div,div_le_div_iff₀ hpR hy0]
        nlinarith only [hR]
      calc
        _ ≤ (4/(y:ℝ)*(y/p:ℕ))*Real.log p :=
          mul_le_mul_of_nonneg_right hwt (Real.log_nonneg hp1)
        _ = _ := by ring
    _ = (4/(y:ℝ))*∑ p ∈ y.primesLE, (y/p:ℕ)*Real.log p := by rw [mul_sum]
    _ ≤ _ := by
      have hl := mul_le_mul_of_nonneg_left (sum_floor_prime_log y)
        (show 0 ≤ 4/(y:ℝ) by positivity)
      have he : (4/(y:ℝ))*((y:ℝ)*Real.log y)=4*Real.log y := by field_simp
      rwa [he] at hl

theorem retained_ge (y : ℕ) (hy : 2 ≤ y) :
    mass y.primesLE / 2 ≤ retained y.primesLE (y^16) := by
  let P := y.primesLE
  let Bad := P.powerset.filter (fun D => ¬ size D ≤ y^16)
  have hposit (p : ℕ) (hp : p ∈ P) : 0 < p := (Nat.prime_of_mem_primesLE hp).pos
  have hy0 : (0:ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hy1 : (1:ℝ) < y := by exact_mod_cast (show 1 < y by omega)
  have hlog := Real.log_pos hy1
  have hm0 : 0 ≤ mass P := by unfold mass wt; positivity
  have he : retained P (y^16) + ∑ D ∈ Bad, divWt D = mass P := by
    exact (sum_filter_add_sum_filter_not (s:=P.powerset) (p:=fun D => size D ≤ y^16)
      (f:=divWt)).trans (mass_sum P).symm
  have hupper : moment P ≤ mass P* (4*Real.log y) :=
    (moment_bound P hposit).trans (mul_le_mul_of_nonneg_left (sum_wt_log y hy) hm0)
  have hMarkov : (16*Real.log y) * ∑ D ∈ Bad, divWt D ≤ moment P := by
    rw [mul_sum]
    calc
      _ ≤ ∑ D ∈ Bad, divWt D * Real.log (size D) := by
        apply sum_le_sum
        intro D hD
        have hz : ((y:ℝ)^16) ≤ size D := by exact_mod_cast (le_of_not_ge (mem_filter.mp hD).2)
        have hlog' := Real.log_le_log (by positivity : 0 < (y:ℝ)^16) hz
        rw [Real.log_pow] at hlog'
        norm_num only [Nat.cast_ofNat] at hlog'
        simpa only [mul_comm (16*Real.log y)] using
          mul_le_mul_of_nonneg_left hlog' (weight_nonneg D)
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro D hD _
        have hsz : (1:ℝ) ≤ size D := by
          exact_mod_cast (size_positive (fun p hp => hposit p (mem_powerset.mp hD hp)))
        exact mul_nonneg (weight_nonneg D) (Real.log_nonneg hsz)
  have hf := hMarkov.trans hupper
  have bracket : 0 ≤ (mass P/2 - ∑ D ∈ Bad,divWt D) * Real.log y := by
    nlinarith only [hf,mul_nonneg hm0 hlog.le]
  have hB := nonneg_of_mul_nonneg_left bracket hlog
  have hr : mass P/2 ≤ retained P (y^16) := by linarith
  exact hr

end
end PairBudget
