import Mathlib
import Conjectures.Goldbach.VinogradovPolylogMinorSaving
import Conjectures.Goldbach.KcDeviationComparisonEquivalence.SingularWheel
import Conjectures.Goldbach.KcDeviationComparisonEquivalence.IntervalSieve

namespace KcDev.WheelFourthMoment

open scoped BigOperators ComplexConjugate
open Finset Filter MeasureTheory KcDev.SingularWheel KcDev.IntervalSieve

noncomputable section

def SI (a b : ℕ) (α : ℝ) : ℂ :=
  ∑ t ∈ Finset.Ioc a b, (w t : ℂ) * ePhase ((t : ℝ) * α)

def BI (z a b : ℕ) (α : ℝ) : ℂ :=
  ∑ t ∈ Finset.Ioc a b, (betaV z t : ℂ) * ePhase ((t : ℝ) * α)

def gHat (z a b : ℕ) (α : ℝ) : ℂ :=
  SI a b α - BI z a b α

def I0 (a b : ℕ) (β : ℝ) : ℂ :=
  ∑ t ∈ Finset.Ioc a b, ePhase ((t : ℝ) * β)

def Rminus (n a b : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ioc a b, w t * w (n - t)

def PVminus (z n a b : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ioc a b, betaV z t * w (n - t)

private lemma coprime_mod_left_iff (a m : ℕ) : Nat.Coprime (a % m) m ↔ Nat.Coprime a m := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm a m, Nat.gcd_rec m a]

theorem ePhase_eq_majorArc (x : ℝ) : ePhase x = GoldbachMajorArc.phase x := rfl

theorem ePhase_eq_vaughan (x : ℝ) : ePhase x = OAI.Problem337.VaughanBilinear.phase x := by
  unfold ePhase OAI.Problem337.VaughanBilinear.phase
  rw [Real.fourierChar_apply]

theorem w_eq_primeWeight (k : ℕ) : w k = GoldbachMajorArc.primeWeight k := rfl

theorem SI_eq_sub_primeSum {a b : ℕ} (hab : a ≤ b) (α : ℝ) :
    SI a b α = GoldbachMajorArc.primeSum b α - GoldbachMajorArc.primeSum a α := by
  have hsplit : Finset.range (b + 1) = Finset.range (a + 1) ∪ Finset.Ioc a b := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.range (a + 1)) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2
    omega
  unfold GoldbachMajorArc.primeSum SI
  rw [hsplit, Finset.sum_union hdisj]
  simp only [w_eq_primeWeight, ePhase_eq_majorArc]
  ring

theorem I0_eq_sub_kernel {a b : ℕ} (hab : a ≤ b) (β : ℝ) :
    I0 a b β = GoldbachMajorArc.kernel b β - GoldbachMajorArc.kernel a β := by
  have hsplit : Finset.range (b + 1) = Finset.range (a + 1) ∪ Finset.Ioc a b := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.range (a + 1)) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2
    omega
  unfold GoldbachMajorArc.kernel I0
  rw [hsplit, Finset.sum_union hdisj]
  simp only [ePhase_eq_majorArc]
  ring

theorem continuous_SI (a b : ℕ) : Continuous (SI a b) :=
  continuous_finsetSum _ fun t _ => continuous_const.mul (continuous_ePhase_mul (t : ℝ))

theorem continuous_BI (z a b : ℕ) : Continuous (BI z a b) :=
  continuous_finsetSum _ fun t _ => continuous_const.mul (continuous_ePhase_mul (t : ℝ))

theorem continuous_gHat (z a b : ℕ) : Continuous (gHat z a b) :=
  (continuous_SI a b).sub (continuous_BI z a b)

theorem continuous_I0 (a b : ℕ) : Continuous (I0 a b) :=
  continuous_finsetSum _ fun t _ => continuous_ePhase_mul (t : ℝ)

/-! ### Fourth moment of I0 and squarefree reciprocal totient-cube tail -/

theorem integral_I0_fourth_le (a b : ℕ) (_hab : a ≤ b) :
    (∫ β in (-(1 / 2) : ℝ)..(1 / 2), ‖I0 a b β‖ ^ 4) ≤ ((b - a : ℕ) : ℝ) ^ 3 := by
  let I := Finset.Ioc a b
  have hcast : ((∫ β in (-(1 / 2) : ℝ)..(1 / 2), ‖I0 a b β‖ ^ 4 : ℝ) : ℂ) =
      ∫ β in (-(1 / 2) : ℝ)..(1 / 2), ((‖I0 a b β‖ ^ 4 : ℝ) : ℂ) :=
    (intervalIntegral.integral_ofReal (f := fun β : ℝ => ‖I0 a b β‖ ^ 4)).symm
  have hexpand : ∀ β : ℝ, ((‖I0 a b β‖ ^ 4 : ℝ) : ℂ) =
      ∑ t1 ∈ I, ∑ t2 ∈ I, ∑ t3 ∈ I, ∑ t4 ∈ I,
        ePhase ((((t1 + t2 : ℕ) : ℤ) - ((t3 + t4 : ℕ) : ℤ) : ℤ) * β) := by
    intro β
    have h4 : ((‖I0 a b β‖ ^ 4 : ℝ) : ℂ) =
        (I0 a b β * I0 a b β) * conj (I0 a b β * I0 a b β) := by
      have hsq : ((‖I0 a b β * I0 a b β‖ ^ 2 : ℝ) : ℂ) =
          (I0 a b β * I0 a b β) * conj (I0 a b β * I0 a b β) := by
        rw [Complex.ofReal_pow]
        exact (Complex.mul_conj' _).symm
      rw [norm_mul, mul_pow] at hsq
      rw [← hsq]
      congr 1
      ring
    rw [h4]
    unfold I0
    change ((∑ t1 ∈ I, ePhase ((t1 : ℝ) * β)) * (∑ t2 ∈ I, ePhase ((t2 : ℝ) * β))) *
      conj ((∑ t3 ∈ I, ePhase ((t3 : ℝ) * β)) * (∑ t4 ∈ I, ePhase ((t4 : ℝ) * β))) = _
    rw [map_mul, map_sum]
    nth_rw 1 [Finset.sum_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    nth_rw 1 [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t3 _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t4 _ => ?_
    rw [← ePhase_neg, ← ePhase_neg, ← ePhase_add, ← ePhase_add, ← ePhase_add]
    congr 1
    push_cast
    ring
  have hint_eq : (∫ β in (-(1 / 2) : ℝ)..(1 / 2), ((‖I0 a b β‖ ^ 4 : ℝ) : ℂ)) =
      ∑ t1 ∈ I, ∑ t2 ∈ I, ∑ t3 ∈ I, ∑ t4 ∈ I,
        if (((t1 + t2 : ℕ) : ℤ) - ((t3 + t4 : ℕ) : ℤ)) = 0 then (1 : ℂ) else 0 := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun t1 _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun t2 _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun t3 _ => ?_
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun t4 _ => integral_ePhase_int_centered _
          · intro t4 _; exact (continuous_ePhase_mul _).intervalIntegrable _ _
        · intro t3 _
          exact (continuous_finsetSum I fun t4 _ => continuous_ePhase_mul _).intervalIntegrable _ _
      · intro t2 _
        exact (continuous_finsetSum I fun t3 _ =>
          continuous_finsetSum I fun t4 _ => continuous_ePhase_mul _).intervalIntegrable _ _
    · intro t1 _
      exact (continuous_finsetSum I fun t2 _ =>
        continuous_finsetSum I fun t3 _ =>
          continuous_finsetSum I fun t4 _ => continuous_ePhase_mul _).intervalIntegrable _ _
  have hreal : (∫ β in (-(1 / 2) : ℝ)..(1 / 2), ‖I0 a b β‖ ^ 4) =
      ∑ t1 ∈ I, ∑ t2 ∈ I, ∑ t3 ∈ I, ∑ t4 ∈ I,
        if (((t1 + t2 : ℕ) : ℤ) - ((t3 + t4 : ℕ) : ℤ)) = 0 then (1 : ℝ) else 0 := by
    have hre := congrArg Complex.re (hcast.trans hint_eq)
    simpa [Complex.re_sum, apply_ite Complex.re] using hre
  rw [hreal]
  have hinner (t1 t2 t3 : ℕ) :
      (∑ t4 ∈ I, if (((t1 + t2 : ℕ) : ℤ) - ((t3 + t4 : ℕ) : ℤ)) = 0 then (1 : ℝ) else 0) ≤ 1 := by
    have hcard : (I.filter (fun t4 => (((t1 + t2 : ℕ) : ℤ) - ((t3 + t4 : ℕ) : ℤ)) = 0)).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro x hx y hy
      have h1 := (Finset.mem_filter.mp hx).2
      have h2 := (Finset.mem_filter.mp hy).2
      omega
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  calc
    ∑ t1 ∈ I, ∑ t2 ∈ I, ∑ t3 ∈ I, ∑ t4 ∈ I,
        (if (((t1 + t2 : ℕ) : ℤ) - ((t3 + t4 : ℕ) : ℤ)) = 0 then (1 : ℝ) else 0)
      ≤ ∑ _t1 ∈ I, ∑ _t2 ∈ I, ∑ _t3 ∈ I, (1 : ℝ) :=
        Finset.sum_le_sum fun t1 _ => Finset.sum_le_sum fun t2 _ =>
          Finset.sum_le_sum fun t3 _ => hinner t1 t2 t3
    _ = (I.card : ℝ) ^ 3 := by simp [pow_three]
    _ = ((b - a : ℕ) : ℝ) ^ 3 := by dsimp [I]; rw [Nat.card_Ioc]

private lemma sum_inv_totient_cube_sqfree_aux (Q : ℕ) (P : Finset ℕ) (hP : P = Q.primesLE) :
    (∑ r ∈ (Finset.Icc 1 Q).filter Squarefree, (1 : ℝ) / ((r.totient : ℝ) ^ 3)) ≤ Real.exp 2 := by
  have hprime (t : Finset ℕ) (ht : t ∈ P.powerset) : ∀ p ∈ t, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primesLE (hP ▸ Finset.mem_powerset.mp ht hp)
  have hfac (t : Finset ℕ) (ht : t ∈ P.powerset) : (∏ p ∈ t, p).primeFactors = t :=
    Nat.primeFactors_prod (hprime t ht)
  have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (P.powerset : Set (Finset ℕ)) := by
    intro t1 ht1 t2 ht2 h
    exact (hfac t1 ht1).symm.trans ((congrArg Nat.primeFactors h).trans (hfac t2 ht2))
  have hsub : (Finset.Icc 1 Q).filter Squarefree ⊆ P.powerset.image (fun t => ∏ p ∈ t, p) := by
    intro r hr
    obtain ⟨hrI, hsq⟩ := Finset.mem_filter.mp hr
    obtain ⟨_, hrQ⟩ := Finset.mem_Icc.mp hrI
    refine Finset.mem_image.mpr ⟨r.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
    refine Finset.mem_powerset.mpr fun p hp => ?_
    rw [hP]
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hrQ, Nat.prime_of_mem_primeFactors hp⟩
  calc
    ∑ r ∈ (Finset.Icc 1 Q).filter Squarefree, (1 : ℝ) / ((r.totient : ℝ) ^ 3)
      ≤ ∑ r ∈ P.powerset.image (fun t => ∏ p ∈ t, p), (1 : ℝ) / ((r.totient : ℝ) ^ 3) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) 3))
    _ = ∑ t ∈ P.powerset, (1 : ℝ) / (((∏ p ∈ t, p).totient : ℝ) ^ 3) := Finset.sum_image hinj
    _ = ∑ t ∈ P.powerset, ∏ p ∈ t, (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 3) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [totient_prod_primes t (hprime t ht), Nat.cast_prod, ← Finset.prod_pow, one_div,
          ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun p _ => (one_div _).symm
    _ = ∏ p ∈ P, (1 + (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 3)) :=
        (Finset.prod_one_add (s := P) (f := fun p => (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 3))).symm
    _ ≤ ∏ p ∈ P, Real.exp ((1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 3)) := by
        refine Finset.prod_le_prod₀
          (fun _ _ => add_nonneg zero_le_one (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) 3)))
          fun p _ => ?_
        linarith only [Real.add_one_le_exp ((1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 3))]
    _ = Real.exp (∑ p ∈ P, (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 3)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 2 := by
        apply Real.exp_le_exp.mpr
        have hstep : ∑ p ∈ P, (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 3) ≤
            ∑ p ∈ P, (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : 2 ≤ p := (Nat.prime_of_mem_primesLE (hP ▸ hp)).two_le
          have h1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ p - 1 by omega)
          have h1pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by linarith only [h1]
          exact div_le_div_of_nonneg_left zero_le_one (pow_pos h1pos 2) (by nlinarith only [h1])
        refine hstep.trans ?_
        have hinjSub : Set.InjOn (fun p : ℕ => p - 1) (P : Set ℕ) := by
          intro p1 hp1 p2 hp2 h
          dsimp only at h
          have h1 := (Nat.prime_of_mem_primesLE (hP ▸ hp1)).two_le
          have h2 := (Nat.prime_of_mem_primesLE (hP ▸ hp2)).two_le
          omega
        have hsubIcc : P.image (fun p => p - 1) ⊆ Finset.Icc 1 Q := by
          intro k hk
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨hpQ, hpr⟩ := Nat.mem_primesLE.mp (hP ▸ hp)
          have hp2 := hpr.two_le
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        calc
          ∑ p ∈ P, (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2)
            = ∑ k ∈ P.image (fun p : ℕ => p - 1), (1 : ℝ) / ((k : ℝ) ^ 2) :=
              (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 2)) hinjSub).symm
          _ ≤ ∑ k ∈ Finset.Icc 1 Q, (1 : ℝ) / ((k : ℝ) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubIcc
                (fun _ _ _ => div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) 2))
          _ ≤ 2 := sum_inv_sq_Icc_le Q

theorem sum_inv_totient_cube_sqfree_le (Q : ℕ) :
    (∑ r ∈ (Finset.Icc 1 Q).filter Squarefree, (1 : ℝ) / ((r.totient : ℝ) ^ 3)) ≤ Real.exp 2 :=
  sum_inv_totient_cube_sqfree_aux Q Q.primesLE rfl

theorem sum_inv_totient_cube_not_dvd_V_le {z Q : ℕ} (hz : 2 ≤ z) :
    (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Squarefree q ∧ ¬ q ∣ V z),
      (1 : ℝ) / ((q.totient : ℝ) ^ 3)) ≤ 2 * Real.exp 2 / ((z : ℝ) ^ 2) := by
  classical
  let Sbad := (Finset.Icc 1 Q).filter (fun q => Squarefree q ∧ ¬ q ∣ V z)
  let Pz := Q.primesLE.filter (fun p => z < p)
  let fiber : ℕ → Finset ℕ := fun p =>
    ((Finset.Icc 1 Q).filter (fun r => Squarefree r ∧ Nat.Coprime p r)).image (fun r => p * r)
  have hsub : Sbad ⊆ Pz.biUnion fiber := by
    intro q hq
    obtain ⟨hqI, hsq, hndvd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hqI
    have hex : ∃ p ∈ q.primeFactors, z < p := by
      by_contra hno
      push Not at hno
      exact hndvd (dvd_V_of_squarefree hsq hno)
    obtain ⟨p, hpq, hpz⟩ := hex
    have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hpq
    have hpdvd : p ∣ q := Nat.dvd_of_mem_primeFactors hpq
    have hpQ : p ≤ Q := (Nat.le_of_mem_primeFactors hpq).trans hqQ
    let r := q / p
    have hqr : q = p * r := (Nat.mul_div_cancel' hpdvd).symm
    have hsq_r : Squarefree r := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpdvd)
    have hcop : Nat.Coprime p r := by
      rw [hqr] at hsq
      exact Nat.coprime_of_squarefree_mul hsq
    have hr1 : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hq1 hpdvd) hpr.pos
    have hrQ : r ≤ Q := (Nat.div_le_self q p).trans hqQ
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpQ, hpr⟩, hpz⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hrQ⟩, hsq_r, hcop⟩, hqr.symm⟩
  have hsum_fiber (p : ℕ) (hp : p ∈ Pz) :
      (∑ q ∈ fiber p, (1 : ℝ) / ((q.totient : ℝ) ^ 3)) ≤
        ((1 : ℝ) / (((p : ℝ) - 1) ^ 3)) * Real.exp 2 := by
    have hpr := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
    have hinj : Set.InjOn (fun r => p * r)
        (((Finset.Icc 1 Q).filter (fun r => Squarefree r ∧ Nat.Coprime p r)) : Set ℕ) :=
      fun _ _ _ _ h => (Nat.mul_right_inj hpr.ne_zero).mp h
    dsimp [fiber]
    rw [Finset.sum_image hinj]
    have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
      linarith
    calc
      ∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Squarefree r ∧ Nat.Coprime p r),
          (1 : ℝ) / (((p * r).totient : ℝ) ^ 3)
        = ((1 : ℝ) / (((p : ℝ) - 1) ^ 3)) *
            ∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Squarefree r ∧ Nat.Coprime p r),
              (1 : ℝ) / ((r.totient : ℝ) ^ 3) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hcop := (Finset.mem_filter.mp hr).2.2
          rw [Nat.totient_mul hcop, Nat.totient_prime hpr, Nat.cast_mul,
            Nat.cast_sub hpr.one_le, Nat.cast_one, mul_pow]
          exact (one_div_mul_one_div _ _).symm
      _ ≤ ((1 : ℝ) / (((p : ℝ) - 1) ^ 3)) *
            ∑ r ∈ (Finset.Icc 1 Q).filter Squarefree, (1 : ℝ) / ((r.totient : ℝ) ^ 3) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro r hr
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.1⟩
      _ ≤ ((1 : ℝ) / (((p : ℝ) - 1) ^ 3)) * Real.exp 2 := by
          exact mul_le_mul_of_nonneg_left (sum_inv_totient_cube_sqfree_le Q) (by positivity)
  have hPz_sum : (∑ p ∈ Pz, (1 : ℝ) / (((p : ℝ) - 1) ^ 3)) ≤ 2 / ((z : ℝ) ^ 2) := by
    calc
      ∑ p ∈ Pz, (1 : ℝ) / (((p : ℝ) - 1) ^ 3)
        ≤ ∑ p ∈ Pz, (1 / (z : ℝ)) * ((1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpz : z < p := (Finset.mem_filter.mp hp).2
          have hzR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
          have hge : (z : ℝ) ≤ (p : ℝ) - 1 := by
            have : z + 1 ≤ p := hpz
            have : (z : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast this
            linarith
          have hp1pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_pos_of_pos hp1pos]
      _ = (1 / (z : ℝ)) * ∑ p ∈ Pz, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := (Finset.mul_sum ..).symm
      _ ≤ (1 / (z : ℝ)) * ∑ k ∈ Finset.Ioc z Q, (1 : ℝ) / (((k : ℝ) - 1) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro p hp
          obtain ⟨hpm, hpz⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_Ioc.mpr ⟨hpz, (Nat.mem_primesLE.mp hpm).1⟩
      _ ≤ (1 / (z : ℝ)) * (2 / (z : ℝ)) := by
          gcongr
          exact sum_inv_sub_one_sq_Ioc_le hz
      _ = 2 / ((z : ℝ) ^ 2) := by ring
  have hbiU : ∀ s : Finset ℕ,
      (∑ q ∈ s.biUnion fiber, (1 : ℝ) / ((q.totient : ℝ) ^ 3)) ≤
        ∑ p ∈ s, ∑ q ∈ fiber p, (1 : ℝ) / ((q.totient : ℝ) ^ 3) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hps]
      have hu := Finset.sum_union_inter (s₁ := fiber p) (s₂ := s.biUnion fiber)
        (f := fun q => (1 : ℝ) / ((q.totient : ℝ) ^ 3))
      have hnn : 0 ≤ ∑ q ∈ fiber p ∩ s.biUnion fiber, (1 : ℝ) / ((q.totient : ℝ) ^ 3) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
  calc
    ∑ q ∈ Sbad, (1 : ℝ) / ((q.totient : ℝ) ^ 3)
      ≤ ∑ q ∈ Pz.biUnion fiber, (1 : ℝ) / ((q.totient : ℝ) ^ 3) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ Pz, ∑ q ∈ fiber p, (1 : ℝ) / ((q.totient : ℝ) ^ 3) := hbiU Pz
    _ ≤ ∑ p ∈ Pz, ((1 : ℝ) / (((p : ℝ) - 1) ^ 3)) * Real.exp 2 :=
        Finset.sum_le_sum hsum_fiber
    _ = (∑ p ∈ Pz, (1 : ℝ) / (((p : ℝ) - 1) ^ 3)) * Real.exp 2 := (Finset.sum_mul ..).symm
    _ ≤ (2 / ((z : ℝ) ^ 2)) * Real.exp 2 := by gcongr
    _ = 2 * Real.exp 2 / ((z : ℝ) ^ 2) := by ring

/-! ### Major-arc expansion for SI and BI -/

theorem norm_unitMean_eq {q a : ℕ} (hq : 0 < q) (hcop : Nat.Coprime a q) :
    ‖GoldbachMajorArc.unitMean q a‖ = if Squarefree q then 1 / (q.totient : ℝ) else 0 := by
  rw [GoldbachMajorArc.unitMean_eq_ram hcop, norm_div, Complex.norm_natCast]
  have hram : ‖GoldbachMajorArc.ram q 1‖ = if Squarefree q then 1 else 0 := by
    have haux : ∀ n : ℕ, 0 < n → ‖GoldbachMajorArc.ram n 1‖ = if Squarefree n then 1 else 0 := by
      intro n
      induction n using Nat.recOnPosPrimePosCoprime with
      | zero => intro h; omega
      | one => intro _; simp [GoldbachMajorArc.ram_one]
      | prime_pow p k hp hk =>
        intro _
        cases k with
        | zero => omega
        | succ j =>
          cases j with
          | zero =>
            have h1 : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
            simp [GoldbachMajorArc.ram_prime hp, h1, hp.squarefree]
          | succ m =>
            have hnsq : ¬ Squarefree (p ^ (m + 2)) := by
              intro hsq
              have hpp : p * p ∣ p ^ (m + 2) := by
                rw [← sq]
                exact pow_dvd_pow p (by omega)
              exact hp.not_isUnit (hsq p hpp)
            have h1 : ¬ p ^ (m + 2) ∣ 1 := fun h =>
              hp.ne_one (Nat.dvd_one.mp ((dvd_pow_self p (by omega)).trans h))
            have h2 : ¬ p ^ (m + 1) ∣ 1 := fun h =>
              hp.ne_one (Nat.dvd_one.mp ((dvd_pow_self p (by omega)).trans h))
            have hr := GoldbachMajorArc.ram_primePower p (m + 1) 1 hp
            simp [hr, h1, h2, hnsq]
      | coprime u v hu hv huv iu iv =>
        intro _
        rw [GoldbachMajorArc.ram_mul (by omega) (by omega) huv, norm_mul,
          iu (by omega), iv (by omega)]
        by_cases h1 : Squarefree u <;> by_cases h2 : Squarefree v <;>
          simp [h1, h2, Nat.squarefree_mul huv]
    exact haux q hq
  rw [hram]
  split_ifs <;> simp

theorem geom_sum_ePhase_rat {q k : ℕ} (hq : 0 < q) :
    (∑ j ∈ Finset.range q, ePhase ((j : ℝ) * (k : ℝ) / (q : ℝ))) =
      if q ∣ k then (q : ℂ) else 0 := by
  let ζ : ℂ := ePhase ((k : ℝ) / (q : ℝ))
  have hterm : ∀ j : ℕ, ePhase ((j : ℝ) * (k : ℝ) / (q : ℝ)) = ζ ^ j := by
    intro j
    dsimp [ζ]
    unfold ePhase
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  by_cases hd : q ∣ k
  · rw [ite_eq_left hd]
    obtain ⟨m, rfl⟩ := hd
    have hζ : ζ = 1 := by
      dsimp [ζ]
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have harg : ((q * m : ℕ) : ℝ) / (q : ℝ) = ((m : ℤ) : ℝ) := by
        push_cast; field_simp [hqR]
      rw [harg]
      exact ePhase_int m
    simp [hζ]
  · rw [ite_eq_right hd]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      dsimp [ζ, ePhase] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero (by norm_num) Real.pi_ne_zero
      have hdiv : ((k : ℝ) / (q : ℝ) : ℂ) = (n : ℂ) := by
        have hstep : (((2 * Real.pi * ((k : ℝ) / (q : ℝ)) : ℝ) : ℂ) - (n : ℂ) * (2 * Real.pi)) * Complex.I = 0 := by
          linear_combination hn
        have hzero : (((2 * Real.pi * ((k : ℝ) / (q : ℝ)) : ℝ) : ℂ) - (n : ℂ) * (2 * Real.pi)) = 0 :=
          (mul_eq_zero.mp hstep).resolve_right hI
        have hmul : (2 * Real.pi : ℂ) * ((k : ℝ) / (q : ℝ) : ℂ) = (2 * Real.pi : ℂ) * (n : ℂ) := by
          push_cast at hzero ⊢
          linear_combination hzero
        exact mul_left_cancel₀ h2pi hmul
      have hR : (k : ℝ) / (q : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hkm : (k : ℝ) = (n : ℝ) * (q : ℝ) := (div_eq_iff hqR).mp hR
      have hkZ : (k : ℤ) = n * (q : ℤ) := by exact_mod_cast hkm
      have hn0 : 0 ≤ n := by nlinarith [show (0 : ℤ) ≤ k by positivity, show (0 : ℤ) < q by exact_mod_cast hq]
      refine hd ⟨n.toNat, ?_⟩
      have h1 : (k : ℤ) = (q : ℤ) * (n.toNat : ℤ) := by rw [Int.toNat_of_nonneg hn0]; linarith
      exact_mod_cast h1
    have hζq : ζ ^ q = 1 := by
      rw [← hterm q]
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have harg : (q : ℝ) * (k : ℝ) / (q : ℝ) = ((k : ℤ) : ℝ) := by
        push_cast; field_simp [hqR]
      rw [harg]
      exact ePhase_int k
    have hmul := geom_sum_mul ζ q
    rw [hζq, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)

theorem sum_betaV_period {z q a : ℕ} (hq : 0 < q) (hcop : Nat.Coprime a q) :
    (∑ r ∈ Finset.range (q * V z),
      (betaV z r : ℂ) * ePhase ((r : ℝ) * ((a : ℝ) / (q : ℝ)))) =
      ((q * V z : ℕ) : ℂ) * (if q ∣ V z then GoldbachMajorArc.unitMean q a else 0) := by
  let Vz := V z
  have hVz : 0 < Vz := V_pos z
  have hbij : (∑ r ∈ Finset.range (q * Vz), (betaV z r : ℂ) * ePhase ((r : ℝ) * ((a : ℝ) / (q : ℝ)))) =
      ∑ s ∈ Finset.range Vz, ∑ j ∈ Finset.range q,
        (betaV z (j * Vz + s) : ℂ) * ePhase (((j * Vz + s : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun r _ => (r % Vz, r / Vz)) ?_ ?_ ?_ ?_
    · intro r hr
      have hrlt := Finset.mem_range.mp hr
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hVz),
        Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith))⟩
    · intro r1 _ r2 _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      have hd1 := Nat.div_add_mod r1 Vz
      have hd2 := Nat.div_add_mod r2 Vz
      dsimp at h1 h2
      nlinarith
    · intro p hp
      obtain ⟨hs, hj⟩ := Finset.mem_product.mp hp
      have hslt := Finset.mem_range.mp hs
      have hjlt := Finset.mem_range.mp hj
      refine ⟨p.2 * Vz + p.1, Finset.mem_range.mpr ?_, ?_⟩
      · have : (p.2 + 1) * Vz ≤ q * Vz := Nat.mul_le_mul_right Vz hjlt
        nlinarith
      · apply Prod.ext
        · dsimp; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hslt]
        · dsimp
          rw [add_comm, Nat.add_mul_div_right _ _ hVz, Nat.div_eq_of_lt hslt, zero_add]
    · intro r _
      dsimp
      have hd := Nat.div_add_mod r Vz
      have heq : r / Vz * Vz + r % Vz = r := by linarith
      rw [heq]
  rw [hbij]
  have hinner (s : ℕ) :
      (∑ j ∈ Finset.range q, (betaV z (j * Vz + s) : ℂ) *
          ePhase (((j * Vz + s : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))) =
        (betaV z s : ℂ) * ePhase ((s : ℝ) * ((a : ℝ) / (q : ℝ))) *
          (if q ∣ Vz then (q : ℂ) else 0) := by
    have hcop_eq (j : ℕ) : betaV z (j * Vz + s) = betaV z s := by
      unfold betaV
      have : Nat.Coprime (j * Vz + s) Vz ↔ Nat.Coprime s Vz := by
        rw [add_comm]
        exact Nat.coprime_add_mul_right_left s Vz j
      simp [Vz, this]
    calc
      ∑ j ∈ Finset.range q, (betaV z (j * Vz + s) : ℂ) *
          ePhase (((j * Vz + s : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))
        = (betaV z s : ℂ) * ePhase ((s : ℝ) * ((a : ℝ) / (q : ℝ))) *
            ∑ j ∈ Finset.range q, ePhase ((j : ℝ) * ((Vz * a : ℕ) : ℝ) / (q : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hcop_eq j]
          have harg : ((j * Vz + s : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)) =
              (s : ℝ) * ((a : ℝ) / (q : ℝ)) + (j : ℝ) * ((Vz * a : ℕ) : ℝ) / (q : ℝ) := by
            push_cast; ring
          rw [harg, ePhase_add]
          ring
      _ = (betaV z s : ℂ) * ePhase ((s : ℝ) * ((a : ℝ) / (q : ℝ))) *
            (if q ∣ Vz * a then (q : ℂ) else 0) := by
          rw [geom_sum_ePhase_rat hq]
      _ = (betaV z s : ℂ) * ePhase ((s : ℝ) * ((a : ℝ) / (q : ℝ))) *
            (if q ∣ Vz then (q : ℂ) else 0) := by
          congr 1
          have hiff : q ∣ Vz * a ↔ q ∣ Vz := by
            constructor
            · intro h; exact hcop.symm.dvd_of_dvd_mul_right h
            · intro h; exact dvd_mul_of_dvd_left h a
          simp [hiff]
  simp_rw [hinner]
  rw [← Finset.sum_mul]
  by_cases hqV : q ∣ Vz
  · rw [ite_eq_left hqV, ite_eq_left hqV]
    let W := Vz / q
    have hVW : Vz = q * W := (Nat.mul_div_cancel' hqV).symm
    have hsqV : Squarefree Vz := V_squarefree z
    have hcopQW : Nat.Coprime q W := by
      rw [hVW] at hsqV
      exact Nat.coprime_of_squarefree_mul hsqV
    have hWpos : 0 < W := Nat.div_pos (Nat.le_of_dvd hVz hqV) hq
    have hsum_units :
        (∑ s ∈ (Finset.range Vz).filter (fun s => Nat.Coprime s Vz),
          ePhase ((s : ℝ) * ((a : ℝ) / (q : ℝ)))) =
        (W.totient : ℂ) *
          ∑ s1 ∈ (Finset.range q).filter (fun s1 => Nat.Coprime s1 q),
            ePhase ((s1 : ℝ) * ((a : ℝ) / (q : ℝ))) := by
      let Uq := (Finset.range q).filter (fun s1 => Nat.Coprime s1 q)
      let UW := (Finset.range W).filter (fun s2 => Nat.Coprime s2 W)
      let UV := (Finset.range Vz).filter (fun s => Nat.Coprime s Vz)
      have : NeZero Vz := ⟨hVz.ne'⟩
      let e : ZMod Vz ≃+* ZMod q × ZMod W :=
        (ZMod.ringEquivCongr hVW).trans (ZMod.chineseRemainder hcopQW)
      have hcardUW : UW.card = W.totient := by
        dsimp [UW]
        rw [Nat.totient_eq_card_coprime]
        congr 1; ext x; simp only [Finset.mem_filter]; exact and_congr_right fun _ => Nat.coprime_comm
      have hbij2 : ∑ s ∈ UV, ePhase ((s : ℝ) * ((a : ℝ) / (q : ℝ))) =
          ∑ p ∈ Uq ×ˢ UW, ePhase ((p.1 : ℝ) * ((a : ℝ) / (q : ℝ))) := by
        refine Finset.sum_bij (fun s _ => (s % q, s % W)) ?_ ?_ ?_ ?_
        · intro s hs
          obtain ⟨_, hcs⟩ := Finset.mem_filter.mp hs
          rw [hVW] at hcs
          obtain ⟨hc1, hc2⟩ := Nat.coprime_mul_iff_right.mp hcs
          refine Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt s hq), ?_⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt s hWpos), ?_⟩⟩
          · exact (coprime_mod_left_iff s q).mpr hc1
          · exact (coprime_mod_left_iff s W).mpr hc2
        · intro s1 hs1 s2 hs2 h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          dsimp at h1 h2
          have hm1 : Nat.ModEq q s1 s2 := h1
          have hm2 : Nat.ModEq W s1 s2 := h2
          have hmV : Nat.ModEq Vz s1 s2 := by
            rw [hVW]
            exact (Nat.modEq_and_modEq_iff_modEq_mul hcopQW).mp ⟨hm1, hm2⟩
          exact hmV.eq_of_lt_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hs1).1)
            (Finset.mem_range.mp (Finset.mem_filter.mp hs2).1)
        · intro p hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
          obtain ⟨h1lt, h1cop⟩ := Finset.mem_filter.mp hp1
          obtain ⟨h2lt, h2cop⟩ := Finset.mem_filter.mp hp2
          let s := (e.symm ((p.1 : ZMod q), (p.2 : ZMod W))).val
          have hes : e (s : ZMod Vz) = ((p.1 : ZMod q), (p.2 : ZMod W)) := by
            dsimp [s]; rw [ZMod.natCast_zmod_val, e.apply_symm_apply]
          have hsq1 : (s : ZMod q) = (p.1 : ZMod q) := by
            have := congrArg Prod.fst hes
            have hc : (e (s : ZMod Vz)).1 = (s : ZMod q) := congrArg Prod.fst (map_natCast e s)
            exact hc.symm.trans this
          have hsw1 : (s : ZMod W) = (p.2 : ZMod W) := by
            have := congrArg Prod.snd hes
            have hc : (e (s : ZMod Vz)).2 = (s : ZMod W) := congrArg Prod.snd (map_natCast e s)
            exact hc.symm.trans this
          have hmodq : s % q = p.1 := by
            have := (ZMod.natCast_eq_natCast_iff s p.1 q).mp hsq1
            change s % q = p.1 % q at this
            rw [Nat.mod_eq_of_lt (Finset.mem_range.mp h1lt)] at this
            exact this
          have hmodW : s % W = p.2 := by
            have := (ZMod.natCast_eq_natCast_iff s p.2 W).mp hsw1
            change s % W = p.2 % W at this
            rw [Nat.mod_eq_of_lt (Finset.mem_range.mp h2lt)] at this
            exact this
          have hcs : Nat.Coprime s Vz := by
            rw [hVW]
            refine Nat.coprime_mul_iff_right.mpr ⟨?_, ?_⟩
            · rw [← coprime_mod_left_iff, hmodq]; exact h1cop
            · rw [← coprime_mod_left_iff, hmodW]; exact h2cop
          refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), hcs⟩,
            Prod.ext hmodq hmodW⟩
        · intro s _
          dsimp
          have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
          have hsd : (s : ℝ) = ((s % q : ℕ) : ℝ) + (q : ℝ) * ((s / q : ℕ) : ℝ) := by
            have := (Nat.div_add_mod s q).symm
            exact_mod_cast (by linarith : s = s % q + q * (s / q))
          have harg : (s : ℝ) * ((a : ℝ) / (q : ℝ)) =
              ((s % q : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)) + (((s / q * a : ℕ) : ℤ) : ℝ) := by
            rw [Int.cast_natCast, Nat.cast_mul]
            nth_rw 1 [hsd]
            field_simp [hqR]
          rw [harg, ePhase_add, ePhase_int, mul_one]
      rw [hbij2, Finset.sum_product_right]
      simp only [Finset.sum_const, nsmul_eq_mul, hcardUW]
      rfl
    have hsum_beta : (∑ s ∈ Finset.range Vz, (betaV z s : ℂ) * ePhase ((s : ℝ) * ((a : ℝ) / (q : ℝ)))) =
        ((Vz : ℂ) / (Vz.totient : ℂ)) *
          ∑ s ∈ (Finset.range Vz).filter (fun s => Nat.Coprime s Vz),
            ePhase ((s : ℝ) * ((a : ℝ) / (q : ℝ))) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold betaV
      by_cases hc : Nat.Coprime s Vz
      · rw [ite_eq_left hc, ite_eq_left hc]; push_cast; rfl
      · rw [ite_eq_right hc, ite_eq_right hc]; simp
    rw [hsum_beta, hsum_units]
    unfold GoldbachMajorArc.unitMean
    simp only [← ePhase_eq_majorArc]
    have htot : (Vz.totient : ℂ) = (q.totient : ℂ) * (W.totient : ℂ) := by
      rw [hVW, Nat.totient_mul hcopQW, Nat.cast_mul]
    have hWφ : (W.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hWpos).ne'
    have hqφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
    rw [htot]
    have hcomm : (∑ s1 ∈ (Finset.range q).filter (fun s1 => Nat.Coprime s1 q),
        ePhase ((s1 : ℝ) * ((a : ℝ) / (q : ℝ)))) =
        ∑ x ∈ (Finset.range q).filter (fun x => Nat.Coprime x q),
          ePhase ((a : ℝ) * (x : ℝ) / (q : ℝ)) :=
      Finset.sum_congr rfl fun x _ => by congr 1; ring
    rw [hcomm]
    push_cast
    dsimp only [Vz]
    field_simp [hWφ, hqφ]
  · rw [ite_eq_right hqV, ite_eq_right hqV]
    simp

theorem BI_major_arc_approx {z q a : ℕ} (hq : 0 < q) (hcop : Nat.Coprime a q)
    {aI bI : ℕ} (hab : aI ≤ bI) (β : ℝ) :
    let μ : ℂ := if q ∣ V z then GoldbachMajorArc.unitMean q a else 0
    ‖BI z aI bI ((a : ℝ) / (q : ℝ) + β) - μ * I0 aI bI β‖ ≤
      2 * ((q * V z : ℕ) : ℝ) * ((V z : ℝ) + 1) * (1 + 2 * Real.pi * (bI : ℝ) * |β|) := by
  intro μ
  let M := q * V z
  have hMpos : 0 < M := mul_pos hq (V_pos z)
  let u : ℕ → ℂ := fun k => (betaV z k : ℂ) * ePhase ((k : ℝ) * ((a : ℝ) / (q : ℝ))) - μ
  have hu_per : ∀ k : ℕ, u (k + M) = u k := by
    intro k
    have hcop' : Nat.Coprime (k + M) (V z) ↔ Nat.Coprime k (V z) := by
      dsimp [M]
      exact Nat.coprime_add_mul_right_left k (V z) q
    have hbeta : betaV z (k + M) = betaV z k := by unfold betaV; simp [hcop']
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have harg : ((k + M : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)) =
        (k : ℝ) * ((a : ℝ) / (q : ℝ)) + (((V z * a : ℕ) : ℤ) : ℝ) := by
      dsimp [M]; push_cast; field_simp [hqR]
    dsimp only [u]
    rw [hbeta, harg, ePhase_add, ePhase_int, mul_one]
  have hu_zero : (∑ r ∈ Finset.range M, u r) = 0 := by
    dsimp [u]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      sum_betaV_period hq hcop]
    dsimp [M, μ]
    ring
  have hu_norm : ∀ k : ℕ, ‖u k‖ ≤ (V z : ℝ) + 1 := by
    intro k
    dsimp [u]
    have hb : ‖(betaV z k : ℂ) * ePhase ((k : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ≤ (V z : ℝ) := by
      rw [norm_mul, norm_ePhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (betaV_nonneg z k)]
      exact (betaV_le_ratio z k).trans (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast V_totient_pos z))
    have hμ : ‖μ‖ ≤ 1 := by
      dsimp [μ]
      split_ifs
      · rw [norm_unitMean_eq hq hcop]
        split_ifs
        · exact (div_le_one (by exact_mod_cast Nat.totient_pos.mpr hq)).mpr
            (by exact_mod_cast Nat.totient_pos.mpr hq)
        · norm_num
      · simp
    exact (norm_sub_le _ _).trans (by linarith)
  have hpart : ∀ m : ℕ, ‖∑ k ∈ Finset.range m, u k‖ ≤ (M : ℝ) * ((V z : ℝ) + 1) := by
    intro m
    let qm := m / M
    let rm := m % M
    have hm : m = qm * M + rm := by dsimp [qm, rm]; linarith [Nat.div_add_mod m M]
    have hshift : ∀ t r : ℕ, u (t * M + r) = u r := by
      intro t r
      induction t with
      | zero => simp
      | succ s' ihs =>
        have : (s' + 1) * M + r = (s' * M + r) + M := by ring
        rw [this, hu_per, ihs]
    have hblocks : ∀ t : ℕ, ∑ k ∈ Finset.range (t * M), u k = 0 := by
      intro t
      induction t with
      | zero => simp
      | succ s ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
        simp_rw [hshift s]
        exact hu_zero
    have hsplit : ∑ k ∈ Finset.range m, u k = ∑ r ∈ Finset.range rm, u (qm * M + r) := by
      rw [hm, Finset.sum_range_add, hblocks qm, zero_add]
    rw [hsplit]
    calc
      ‖∑ r ∈ Finset.range rm, u (qm * M + r)‖
        ≤ ∑ r ∈ Finset.range rm, ‖u (qm * M + r)‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.range rm, ((V z : ℝ) + 1) := Finset.sum_le_sum fun r _ => hu_norm _
      _ = (rm : ℝ) * ((V z : ℝ) + 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (M : ℝ) * ((V z : ℝ) + 1) := by
          gcongr
          exact_mod_cast (Nat.mod_lt m hMpos).le
  have habel : ∀ n : ℕ,
      ‖(∑ k ∈ Finset.range (n + 1), (betaV z k : ℂ) * ePhase ((k : ℝ) * ((a : ℝ) / (q : ℝ) + β))) -
        μ * GoldbachMajorArc.kernel n β‖ ≤
      (M : ℝ) * ((V z : ℝ) + 1) * (1 + 2 * Real.pi * (n : ℝ) * |β|) := by
    intro n
    let v : ℕ → ℂ := fun k => ePhase ((k : ℝ) * β)
    have hexp : (∑ k ∈ Finset.range (n + 1), (betaV z k : ℂ) * ePhase ((k : ℝ) * ((a : ℝ) / (q : ℝ) + β))) -
        μ * GoldbachMajorArc.kernel n β = ∑ k ∈ Finset.range (n + 1), v k * u k := by
      unfold GoldbachMajorArc.kernel
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_add, ePhase_add, ← ePhase_eq_majorArc]
      dsimp [v, u]
      ring
    rw [hexp]
    simp_rw [← smul_eq_mul]
    rw [Finset.sum_range_by_parts v u (n + 1)]
    simp only [Nat.add_sub_cancel, smul_eq_mul]
    have hfirst : ‖v n * ∑ k ∈ Finset.range (n + 1), u k‖ ≤ (M : ℝ) * ((V z : ℝ) + 1) := by
      rw [norm_mul, show ‖v n‖ = 1 from norm_ePhase _, one_mul]
      exact hpart (n + 1)
    have hstep (i : ℕ) : ‖v (i + 1) - v i‖ ≤ 2 * Real.pi * |β| := by
      dsimp [v]
      have hsh : ((i + 1 : ℕ) : ℝ) * β = (i : ℝ) * β + β := by push_cast; ring
      rw [hsh, ePhase_add, ← mul_sub_one, norm_mul, norm_ePhase, one_mul]
      unfold ePhase
      rw [mul_comm _ Complex.I]
      calc
        ‖Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) - 1‖
          ≤ ‖2 * Real.pi * β‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
        _ = 2 * Real.pi * |β| := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have htail : ‖∑ i ∈ Finset.range n, (v (i + 1) - v i) * ∑ k ∈ Finset.range (i + 1), u k‖ ≤
        (n : ℝ) * (2 * Real.pi * |β| * ((M : ℝ) * ((V z : ℝ) + 1))) := by
      calc
        ‖∑ i ∈ Finset.range n, (v (i + 1) - v i) * ∑ k ∈ Finset.range (i + 1), u k‖
          ≤ ∑ i ∈ Finset.range n, ‖(v (i + 1) - v i) * ∑ k ∈ Finset.range (i + 1), u k‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range n, (2 * Real.pi * |β| * ((M : ℝ) * ((V z : ℝ) + 1))) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul]
            exact mul_le_mul (hstep i) (hpart (i + 1)) (norm_nonneg _) (by positivity)
        _ = (n : ℝ) * (2 * Real.pi * |β| * ((M : ℝ) * ((V z : ℝ) + 1))) := by simp
    calc
      ‖v n * (∑ k ∈ Finset.range (n + 1), u k) -
          ∑ i ∈ Finset.range n, (v (i + 1) - v i) * ∑ k ∈ Finset.range (i + 1), u k‖
        ≤ ‖v n * ∑ k ∈ Finset.range (n + 1), u k‖ +
            ‖∑ i ∈ Finset.range n, (v (i + 1) - v i) * ∑ k ∈ Finset.range (i + 1), u k‖ := norm_sub_le _ _
      _ ≤ (M : ℝ) * ((V z : ℝ) + 1) +
            (n : ℝ) * (2 * Real.pi * |β| * ((M : ℝ) * ((V z : ℝ) + 1))) := by linarith
      _ = (M : ℝ) * ((V z : ℝ) + 1) * (1 + 2 * Real.pi * (n : ℝ) * |β|) := by ring
  have hBI_sub : BI z aI bI ((a : ℝ) / (q : ℝ) + β) - μ * I0 aI bI β =
      ((∑ k ∈ Finset.range (bI + 1), (betaV z k : ℂ) * ePhase ((k : ℝ) * ((a : ℝ) / (q : ℝ) + β))) -
        μ * GoldbachMajorArc.kernel bI β) -
      ((∑ k ∈ Finset.range (aI + 1), (betaV z k : ℂ) * ePhase ((k : ℝ) * ((a : ℝ) / (q : ℝ) + β))) -
        μ * GoldbachMajorArc.kernel aI β) := by
    have hsplit : Finset.range (bI + 1) = Finset.range (aI + 1) ∪ Finset.Ioc aI bI := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range (aI + 1)) (Finset.Ioc aI bI) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2
      omega
    rw [I0_eq_sub_kernel hab]
    unfold BI
    rw [hsplit, Finset.sum_union hdisj]
    ring
  rw [hBI_sub]
  have h1 := habel bI
  have h2 := habel aI
  have ha_le : (aI : ℝ) ≤ (bI : ℝ) := by exact_mod_cast hab
  have h2' : (M : ℝ) * ((V z : ℝ) + 1) * (1 + 2 * Real.pi * (aI : ℝ) * |β|) ≤
      (M : ℝ) * ((V z : ℝ) + 1) * (1 + 2 * Real.pi * (bI : ℝ) * |β|) := by gcongr
  calc
    ‖_ - _‖ ≤ _ + _ := norm_sub_le _ _
    _ ≤ (M : ℝ) * ((V z : ℝ) + 1) * (1 + 2 * Real.pi * (bI : ℝ) * |β|) +
        (M : ℝ) * ((V z : ℝ) + 1) * (1 + 2 * Real.pi * (bI : ℝ) * |β|) := by linarith
    _ = 2 * (M : ℝ) * ((V z : ℝ) + 1) * (1 + 2 * Real.pi * (bI : ℝ) * |β|) := by ring

theorem SI_major_arc_approx {H q a aI bI : ℕ} (hab : aI ≤ bI) (hbH : bI ≤ H) (β : ℝ) :
    ‖SI aI bI ((a : ℝ) / (q : ℝ) + β) - GoldbachMajorArc.unitMean q a * I0 aI bI β‖ ≤
      2 * GoldbachMajorArc.prefixError H ((a : ℝ) / (q : ℝ)) (GoldbachMajorArc.unitMean q a) *
        (1 + 2 * Real.pi * (H : ℝ) * |β|) := by
  have hmono : ∀ n : ℕ, n ≤ H →
      GoldbachMajorArc.prefixError n ((a : ℝ) / (q : ℝ)) (GoldbachMajorArc.unitMean q a) ≤
        GoldbachMajorArc.prefixError H ((a : ℝ) / (q : ℝ)) (GoldbachMajorArc.unitMean q a) := by
    intro n hn
    unfold GoldbachMajorArc.prefixError
    refine Finset.sup'_le _ _ fun m hm => ?_
    exact Finset.le_sup' (fun m => ‖∑ k ∈ Finset.range m, GoldbachMajorArc.centerErrorTerm ((a : ℝ) / (q : ℝ)) (GoldbachMajorArc.unitMean q a) k‖)
      (Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
  have hsub : SI aI bI ((a : ℝ) / (q : ℝ) + β) - GoldbachMajorArc.unitMean q a * I0 aI bI β =
      (GoldbachMajorArc.primeSum bI ((a : ℝ) / (q : ℝ) + β) -
        GoldbachMajorArc.unitMean q a * GoldbachMajorArc.kernel bI β) -
      (GoldbachMajorArc.primeSum aI ((a : ℝ) / (q : ℝ) + β) -
        GoldbachMajorArc.unitMean q a * GoldbachMajorArc.kernel aI β) := by
    rw [SI_eq_sub_primeSum hab, I0_eq_sub_kernel hab]
    ring
  rw [hsub]
  have h1 := GoldbachMajorArc.shifted_sum_error bI ((a : ℝ) / (q : ℝ)) β (GoldbachMajorArc.unitMean q a)
  have h2 := GoldbachMajorArc.shifted_sum_error aI ((a : ℝ) / (q : ℝ)) β (GoldbachMajorArc.unitMean q a)
  have hP0 : 0 ≤ GoldbachMajorArc.prefixError H ((a : ℝ) / (q : ℝ)) (GoldbachMajorArc.unitMean q a) := by
    unfold GoldbachMajorArc.prefixError
    exact (norm_nonneg _).trans
      (Finset.le_sup' (f := fun m => ‖∑ k ∈ Finset.range m,
        GoldbachMajorArc.centerErrorTerm ((a : ℝ) / (q : ℝ)) (GoldbachMajorArc.unitMean q a) k‖)
        (Finset.mem_range.mpr (by omega : 0 < H + 2)))
  have hfac_b : GoldbachMajorArc.prefixError bI ((a : ℝ) / (q : ℝ)) (GoldbachMajorArc.unitMean q a) *
      (1 + 2 * Real.pi * (bI : ℝ) * |β|) ≤
      GoldbachMajorArc.prefixError H ((a : ℝ) / (q : ℝ)) (GoldbachMajorArc.unitMean q a) *
      (1 + 2 * Real.pi * (H : ℝ) * |β|) := by
    refine mul_le_mul (hmono bI hbH) ?_ (by positivity) hP0
    have : (bI : ℝ) ≤ (H : ℝ) := by exact_mod_cast hbH
    gcongr
  have hfac_a : GoldbachMajorArc.prefixError aI ((a : ℝ) / (q : ℝ)) (GoldbachMajorArc.unitMean q a) *
      (1 + 2 * Real.pi * (aI : ℝ) * |β|) ≤
      GoldbachMajorArc.prefixError H ((a : ℝ) / (q : ℝ)) (GoldbachMajorArc.unitMean q a) *
      (1 + 2 * Real.pi * (H : ℝ) * |β|) := by
    refine mul_le_mul (hmono aI (hab.trans hbH)) ?_ (by positivity) hP0
    have : (aI : ℝ) ≤ (H : ℝ) := by exact_mod_cast (hab.trans hbH)
    gcongr
  calc
    ‖_ - _‖ ≤ _ + _ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-! ### Minor-arc set and pointwise bounds -/

def Qpow (H : ℕ) : ℕ := GoldbachMajorArc.Polylog.cutoff 14 H

def majorArc (H q a : ℕ) : Set ℝ :=
  Set.Icc (0 : ℝ) 1 ∩ {α : ℝ | |α - (a : ℝ) / (q : ℝ)| ≤ (Qpow H : ℝ) / ((q : ℝ) * (H : ℝ))}

def MajorSet (H : ℕ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 (Qpow H),
    ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q), majorArc H q a

theorem measurableSet_majorArc (H q a : ℕ) : MeasurableSet (majorArc H q a) := by
  unfold majorArc
  refine measurableSet_Icc.inter ?_
  have hcont : Continuous (fun α : ℝ => |α - (a : ℝ) / (q : ℝ)|) := by fun_prop
  exact hcont.measurable (measurableSet_Iic)

theorem measurableSet_MajorSet (H : ℕ) : MeasurableSet (MajorSet H) := by
  unfold MajorSet
  refine Finset.measurableSet_biUnion _ fun q _ => ?_
  exact Finset.measurableSet_biUnion _ fun a _ => measurableSet_majorArc H q a

theorem minor_dirichlet {Q H : ℕ} (hQ : 1 ≤ Q) (hQH : Q ≤ H) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hminor : ∀ q a : ℕ, 1 ≤ q → q ≤ Q → a ≤ q → Nat.Coprime a q →
      (Q : ℝ) / ((q : ℝ) * (H : ℝ)) < |t - (a : ℝ) / (q : ℝ)|) :
    ∃ q a : ℕ, Q < q ∧ q ≤ H / Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
  let B := H / Q
  have hB : 0 < B := Nat.div_pos hQH hQ
  obtain ⟨s, hs, hd⟩ := Real.exists_rat_abs_sub_le_and_den_le t hB
  have hdpos : (0 : ℝ) < (s.den : ℝ) := Nat.cast_pos.mpr s.pos
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  rw [Rat.cast_def, mul_comm ((B : ℝ) + 1) (s.den : ℝ)] at hs
  have hclose : |t * (s.den : ℝ) - (s.num : ℝ)| < 1 := by
    have h := mul_le_mul_of_nonneg_right hs hdpos.le
    rw [← abs_of_pos hdpos, ← abs_mul, abs_of_pos hdpos] at h
    rw [sub_mul, div_mul_cancel₀ _ hdpos.ne'] at h
    refine h.trans_lt ?_
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    nlinarith
  obtain ⟨hl, hu⟩ := abs_lt.mp hclose
  have ht0 : 0 ≤ t * (s.den : ℝ) := mul_nonneg ht.1 hdpos.le
  have ht1 : t * (s.den : ℝ) ≤ (s.den : ℝ) := by simpa using mul_le_mul_of_nonneg_right ht.2 hdpos.le
  have hnlo : (-1 : ℤ) < s.num := by exact_mod_cast (show (-1 : ℝ) < (s.num : ℝ) by linarith)
  have hnhi : s.num < (s.den : ℤ) + 1 := by exact_mod_cast (show (s.num : ℝ) < (s.den : ℝ) + 1 by linarith)
  have hcast : (s.num.natAbs : ℤ) = s.num := by
    rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
  have hcastR : (s.num.natAbs : ℝ) = (s.num : ℝ) := by rw [← Int.cast_natCast, hcast]
  have hle : s.num.natAbs ≤ s.den := by exact_mod_cast (show (s.num.natAbs : ℤ) ≤ (s.den : ℤ) by omega)
  rw [← hcastR] at hs
  have hqgt : Q < s.den := by
    by_contra hsmall
    push Not at hsmall
    have hgt := hminor s.den s.num.natAbs s.pos hsmall hle s.reduced
    have hHlt : (H : ℝ) < (Q : ℝ) * ((B : ℝ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ H hQ
    have hcmp : 1 / ((s.den : ℝ) * ((B : ℝ) + 1)) ≤ (Q : ℝ) / ((s.den : ℝ) * (H : ℝ)) := by
      have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (hQ.trans hQH)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hHlt.le hdpos.le]
    linarith
  have hqsec : |t - (s.num.natAbs : ℝ) / (s.den : ℝ)| ≤ 1 / ((s.den : ℝ) ^ 2) := by
    refine hs.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ_of_le hd) hdpos.le
  exact ⟨s.den, s.num.natAbs, hqgt, hd, hle, s.reduced, hqsec⟩

theorem norm_geometric_ePhase_sum_le {x : ℝ} (hx : 0 < OAI.Problem337.RealPhase.integerDistance x)
    (N : ℕ) :
    ‖∑ j ∈ Finset.range N, ePhase ((j : ℝ) * x)‖ ≤
      1 / (2 * OAI.Problem337.RealPhase.integerDistance x) := by
  have hsin_pos : 0 < |Real.sin (Real.pi * x)| :=
    lt_of_lt_of_le (by linarith) (OAI.Problem337.RealPhase.two_integerDistance_le_abs_sin x)
  have hsin_ne : Real.sin (Real.pi * x) ≠ 0 := abs_pos.mp hsin_pos
  have heq : (∑ j ∈ Finset.range N, ePhase ((j : ℝ) * x)) =
      ∑ j ∈ Finset.range N, Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold ePhase
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hbound : ‖∑ j ∈ Finset.range N, ePhase ((j : ℝ) * x)‖ ≤ 1 / |Real.sin (Real.pi * x)| := by
    rw [heq]
    have hnorm := OAI.Problem337.norm_geometric_phase_sum_le hsin_ne N
    simpa only [mul_comm Complex.I] using hnorm
  refine hbound.trans ?_
  rw [one_div_le_one_div hsin_pos (by linarith)]
  exact OAI.Problem337.RealPhase.two_integerDistance_le_abs_sin x

theorem BI_minor_arc_bound {z H aI bI : ℕ} (hH : 0 < H) (hVQ : V z ≤ Qpow H)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hminor : α ∉ MajorSet H) :
    ‖BI z aI bI α‖ ≤ (V z : ℝ) * (H : ℝ) / (2 * (Qpow H : ℝ)) := by
  let Vz := V z
  have hVz : 0 < Vz := V_pos z
  have hQpos : 0 < Qpow H := lt_of_lt_of_le hVz hVQ
  have hdist : (Qpow H : ℝ) / (H : ℝ) < OAI.Problem337.RealPhase.integerDistance ((Vz : ℝ) * α) := by
    let m : ℤ := round ((Vz : ℝ) * α)
    have hm0 : 0 ≤ m := by
      have h1 : (-1 / 2 : ℝ) < (Vz : ℝ) * α := by
        have : 0 ≤ (Vz : ℝ) * α := mul_nonneg (Nat.cast_nonneg _) hα.1
        linarith
      have h2 := abs_sub_round ((Vz : ℝ) * α)
      have hmR : (-1 : ℝ) < (m : ℝ) := by linarith [(abs_le.mp h2).2]
      have : (-1 : ℤ) < m := by exact_mod_cast hmR
      omega
    have hmV : m ≤ (Vz : ℤ) := by
      have h1 : (Vz : ℝ) * α ≤ (Vz : ℝ) := by simpa using mul_le_mul_of_nonneg_left hα.2 (Nat.cast_nonneg (α := ℝ) Vz)
      have h2 := abs_sub_round ((Vz : ℝ) * α)
      have hmR : (m : ℝ) < (Vz : ℝ) + 1 := by linarith [(abs_le.mp h2).1]
      have : m < (Vz : ℤ) + 1 := by exact_mod_cast hmR
      omega
    let mn : ℕ := m.natAbs
    have hmn_cast : (mn : ℝ) = (m : ℝ) := by
      have : (mn : ℤ) = m := by dsimp [mn]; rw [Int.natCast_natAbs, abs_of_nonneg hm0]
      exact_mod_cast this
    have hmn_le : mn ≤ Vz := by
      have : (mn : ℤ) ≤ (Vz : ℤ) := by dsimp [mn]; rw [Int.natCast_natAbs, abs_of_nonneg hm0]; exact hmV
      exact_mod_cast this
    let g := Nat.gcd mn Vz
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right mn hVz
    let a0 := mn / g
    let q0 := Vz / g
    have hq0_pos : 0 < q0 := Nat.div_pos (Nat.le_of_dvd hVz (Nat.gcd_dvd_right mn Vz)) hgpos
    have hq0_le : q0 ≤ Vz := Nat.div_le_self Vz g
    have ha0_le : a0 ≤ q0 := Nat.div_le_div_right hmn_le
    have hcop0 : Nat.Coprime a0 q0 := Nat.coprime_div_gcd_div_gcd hgpos
    have hfrac : (a0 : ℝ) / (q0 : ℝ) = (mn : ℝ) / (Vz : ℝ) := by
      have h1 : mn = a0 * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left mn Vz)).symm
      have h2 : Vz = q0 * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right mn Vz)).symm
      have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
      have hqR : (q0 : ℝ) ≠ 0 := by exact_mod_cast hq0_pos.ne'
      have hVR : (Vz : ℝ) ≠ 0 := by exact_mod_cast hVz.ne'
      rw [h1, h2]
      push_cast
      field_simp [hgR, hqR]
    have hnot : ¬ |α - (a0 : ℝ) / (q0 : ℝ)| ≤ (Qpow H : ℝ) / ((q0 : ℝ) * (H : ℝ)) := by
      intro hle
      apply hminor
      unfold MajorSet
      refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hq0_pos, hq0_le.trans hVQ⟩) ?_
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcop0⟩) ?_
      exact ⟨hα, hle⟩
    push Not at hnot
    rw [hfrac] at hnot
    have hVR : (0 : ℝ) < (Vz : ℝ) := by exact_mod_cast hVz
    have hmul := mul_lt_mul_of_pos_left hnot hVR
    have hlhs : (Vz : ℝ) * |α - (mn : ℝ) / (Vz : ℝ)| =
        OAI.Problem337.RealPhase.integerDistance ((Vz : ℝ) * α) := by
      unfold OAI.Problem337.RealPhase.integerDistance
      nth_rw 1 [← abs_of_pos hVR]
      rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hVR.ne', hmn_cast]
    have hrhs : (Qpow H : ℝ) / (H : ℝ) ≤ (Vz : ℝ) * ((Qpow H : ℝ) / ((q0 : ℝ) * (H : ℝ))) := by
      have hqR : (0 : ℝ) < (q0 : ℝ) := by exact_mod_cast hq0_pos
      have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
      have hqle : (q0 : ℝ) ≤ (Vz : ℝ) := by exact_mod_cast hq0_le
      rw [mul_div_assoc', div_le_div_iff₀ hHR (mul_pos hqR hHR)]
      have hQ0 : 0 ≤ (Qpow H : ℝ) := Nat.cast_nonneg _
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqle hQ0) hHR.le]
    linarith
  have hdist_pos : 0 < OAI.Problem337.RealPhase.integerDistance ((Vz : ℝ) * α) :=
    lt_trans (by positivity) hdist
  have hfib : BI z aI bI α = ((Vz : ℂ) / (Vz.totient : ℂ)) *
      ∑ r ∈ (Finset.range Vz).filter (fun r => Nat.Coprime r Vz),
        ∑ t ∈ (Finset.Ioc aI bI).filter (fun t => t % Vz = r), ePhase ((t : ℝ) * α) := by
    unfold BI
    rw [Finset.mul_sum]
    have hpart := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.Ioc aI bI).filter (fun t => Nat.Coprime t Vz))
      (t := (Finset.range Vz).filter (fun r => Nat.Coprime r Vz))
      (g := fun t => t % Vz)
      (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt t hVz),
        (coprime_mod_left_iff t Vz).mpr (Finset.mem_filter.mp ht).2⟩)
      (fun t => ePhase ((t : ℝ) * α))
    have hrew : (∑ t ∈ Finset.Ioc aI bI, (betaV z t : ℂ) * ePhase ((t : ℝ) * α)) =
        ((Vz : ℂ) / (Vz.totient : ℂ)) *
          ∑ t ∈ (Finset.Ioc aI bI).filter (fun t => Nat.Coprime t Vz), ePhase ((t : ℝ) * α) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold betaV
      by_cases hc : Nat.Coprime t Vz
      · rw [ite_eq_left hc, ite_eq_left hc]; push_cast; rfl
      · rw [ite_eq_right hc, ite_eq_right hc]; simp
    rw [hrew, ← hpart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨ht, _⟩, hmod⟩; exact ⟨ht, hmod⟩
    · rintro ⟨ht, hmod⟩
      refine ⟨⟨ht, ?_⟩, hmod⟩
      rw [← coprime_mod_left_iff, hmod]
      exact (Finset.mem_filter.mp hr).2
  have hinner_bound (r : ℕ) (hr : r < Vz) :
      ‖∑ t ∈ (Finset.Ioc aI bI).filter (fun t => t % Vz = r), ePhase ((t : ℝ) * α)‖ ≤
        1 / (2 * OAI.Problem337.RealPhase.integerDistance ((Vz : ℝ) * α)) := by
    let S := (Finset.Ioc aI bI).filter (fun t => t % Vz = r)
    change ‖∑ t ∈ S, ePhase ((t : ℝ) * α)‖ ≤ _
    by_cases hne : S.Nonempty
    · let t0 := S.min' hne
      let t1 := S.max' hne
      have ht0S : t0 ∈ S := Finset.min'_mem S hne
      have ht1S : t1 ∈ S := Finset.max'_mem S hne
      have ht0_le_t1 : t0 ≤ t1 := Finset.min'_le S t1 ht1S
      have hmod0 : t0 % Vz = r := (Finset.mem_filter.mp ht0S).2
      have hmod1 : t1 % Vz = r := (Finset.mem_filter.mp ht1S).2
      have hdvd : Vz ∣ t1 - t0 := (Nat.modEq_iff_dvd' ht0_le_t1).mp (hmod0.trans hmod1.symm)
      obtain ⟨L, hL⟩ := hdvd
      rw [mul_comm] at hL
      have hS_eq : S = (Finset.range (L + 1)).image (fun j => t0 + j * Vz) := by
        ext t
        simp only [Finset.mem_image, Finset.mem_range]
        constructor
        · intro htS
          have hge : t0 ≤ t := Finset.min'_le S t htS
          have hle : t ≤ t1 := Finset.le_max' S t htS
          have hmodt : t % Vz = r := (Finset.mem_filter.mp htS).2
          obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hge).mp (hmod0.trans hmodt.symm)
          rw [mul_comm] at hj
          have hjL : j ≤ L := by
            have : j * Vz ≤ L * Vz := by omega
            exact (Nat.mul_le_mul_right_iff hVz).mp this
          exact ⟨j, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩
          have ht0I := Finset.mem_Ioc.mp (Finset.mem_filter.mp ht0S).1
          have ht1I := Finset.mem_Ioc.mp (Finset.mem_filter.mp ht1S).1
          have hle1 : t0 + j * Vz ≤ t1 := by
            have : j * Vz ≤ L * Vz := Nat.mul_le_mul_right Vz (by omega)
            omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
          rw [Nat.add_mul_mod_self_right, hmod0]
      rw [hS_eq, Finset.sum_image (fun j1 _ j2 _ h => by
        have : j1 * Vz = j2 * Vz := by omega
        exact (Nat.mul_left_inj hVz.ne').mp this)]
      have hfac : (∑ j ∈ Finset.range (L + 1), ePhase (((t0 + j * Vz : ℕ) : ℝ) * α)) =
          ePhase ((t0 : ℝ) * α) * ∑ j ∈ Finset.range (L + 1), ePhase ((j : ℝ) * ((Vz : ℝ) * α)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have harg : ((t0 + j * Vz : ℕ) : ℝ) * α = (t0 : ℝ) * α + (j : ℝ) * ((Vz : ℝ) * α) := by
          push_cast; ring
        rw [harg, ePhase_add]
      rw [hfac, norm_mul, norm_ePhase, one_mul]
      exact norm_geometric_ePhase_sum_le hdist_pos (L + 1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp; positivity
  rw [hfib, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hcardU : ((Finset.range Vz).filter (fun r => Nat.Coprime r Vz)).card = Vz.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1; ext r; simp only [Finset.mem_filter]; exact and_congr_right fun _ => Nat.coprime_comm
  have hφpos : (0 : ℝ) < (Vz.totient : ℝ) := by exact_mod_cast V_totient_pos z
  calc
    (Vz : ℝ) / (Vz.totient : ℝ) *
        ‖∑ r ∈ (Finset.range Vz).filter (fun r => Nat.Coprime r Vz),
          ∑ t ∈ (Finset.Ioc aI bI).filter (fun t => t % Vz = r), ePhase ((t : ℝ) * α)‖
      ≤ (Vz : ℝ) / (Vz.totient : ℝ) *
          ∑ r ∈ (Finset.range Vz).filter (fun r => Nat.Coprime r Vz),
            (1 / (2 * OAI.Problem337.RealPhase.integerDistance ((Vz : ℝ) * α))) := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
        exact hinner_bound r (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    _ = (Vz : ℝ) / (Vz.totient : ℝ) *
          ((Vz.totient : ℝ) * (1 / (2 * OAI.Problem337.RealPhase.integerDistance ((Vz : ℝ) * α)))) := by
        rw [Finset.sum_const, hcardU, nsmul_eq_mul]
    _ = (Vz : ℝ) / (2 * OAI.Problem337.RealPhase.integerDistance ((Vz : ℝ) * α)) := by
        field_simp [hφpos.ne']
    _ ≤ (Vz : ℝ) / (2 * ((Qpow H : ℝ) / (H : ℝ))) := by gcongr
    _ = (Vz : ℝ) * (H : ℝ) / (2 * (Qpow H : ℝ)) := by
        have hHR : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
        have hQR : (Qpow H : ℝ) ≠ 0 := by exact_mod_cast hQpos.ne'
        field_simp [hHR, hQR]

theorem SI_minor_arc_bound :
    ∃ H0 : ℕ, 16 ≤ H0 ∧ ∀ H : ℕ, H0 ≤ H →
      ∀ aI bI : ℕ, aI ≤ bI → bI ≤ H →
      ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → α ∉ MajorSet H →
        ‖SI aI bI α‖ ≤ 2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 2 := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog_top : Tendsto (fun H : ℕ => Real.log (H : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp ht
  have hlog14 : ∀ᶠ H : ℕ in atTop, Qpow H ≤ H := by
    have hasy := ((isLittleO_log_rpow_rpow_atTop (14 : ℝ) (by norm_num : (0 : ℝ) < 1)).comp_tendsto ht).bound
      (show (0 : ℝ) < (4 : ℝ)⁻¹ ^ 14 by positivity)
    filter_upwards [hasy, eventually_ge_atTop (2 : ℕ)] with H hH hH2
    have hcut := GoldbachMajorArc.Polylog.cutoff_le_log 14 hH2
    have hL0 : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ H by omega))
    have hH0 : 0 ≤ (H : ℝ) := Nat.cast_nonneg H
    change ‖(Real.log (H : ℝ)) ^ (14 : ℝ)‖ ≤ (4 : ℝ)⁻¹ ^ 14 * ‖(H : ℝ) ^ (1 : ℝ)‖ at hH
    rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hL0 14), abs_of_nonneg hH0] at hH
    have hpow : (4 * Real.log (H : ℝ)) ^ 14 ≤ (H : ℝ) := by
      rw [mul_pow]
      have h4 : (4 : ℝ) ^ 14 * (4 : ℝ)⁻¹ ^ 14 = 1 := by rw [← mul_pow]; norm_num
      have hm := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ 14)
      nlinarith only [hm, h4]
    exact_mod_cast (hcut.trans hpow)
  have hH5 : ∀ᶠ H : ℕ in atTop, (Real.log (H : ℝ)) ^ 7 ≤ (H : ℝ) ^ (1 / 5 : ℝ) := by
    have h := ((isLittleO_log_rpow_rpow_atTop (7 : ℝ) (by norm_num : (0 : ℝ) < 1 / 5)).comp_tendsto ht).bound one_pos
    filter_upwards [h, hlog_top.eventually_ge_atTop 1] with H hH hL
    have hL0 : 0 ≤ Real.log (H : ℝ) := by linarith
    have hH0 : 0 ≤ (H : ℝ) := Nat.cast_nonneg H
    change ‖(Real.log (H : ℝ)) ^ (7 : ℝ)‖ ≤ 1 * ‖(H : ℝ) ^ (1 / 5 : ℝ)‖ at hH
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_mul,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hL0 7), abs_of_nonneg (Real.rpow_nonneg hH0 _)] at hH
    exact hH
  have hsqrt : ∀ᶠ H : ℕ in atTop, (Real.log (H : ℝ)) ^ 4 ≤ Real.sqrt (H : ℝ) := by
    have h := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto ht).bound one_pos
    filter_upwards [h, hlog_top.eventually_ge_atTop 1] with H hH hL
    have hL0 : 0 ≤ Real.log (H : ℝ) := by linarith
    have hH0 : 0 ≤ (H : ℝ) := Nat.cast_nonneg H
    change ‖(Real.log (H : ℝ)) ^ (4 : ℝ)‖ ≤ 1 * ‖(H : ℝ) ^ (1 / 2 : ℝ)‖ at hH
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_mul,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hL0 4), abs_of_nonneg (Real.rpow_nonneg hH0 _)] at hH
    rw [Real.sqrt_eq_rpow]
    exact hH
  obtain ⟨H1, hH1⟩ := eventually_atTop.mp (eventually_ge_atTop (1000 : ℕ) |>.and
    (hlog14.and (hH5.and (hsqrt.and (hlog_top.eventually_ge_atTop 100000)))))
  refine ⟨max H1 16, le_max_right _ _, ?_⟩
  intro H hH aI bI hab hbH α hα hminor
  obtain ⟨hH1000, hQH, h5, hsq, hL100⟩ := hH1 H ((le_max_left _ _).trans hH)
  change 100000 ≤ Real.log (H : ℝ) at hL100
  have hLpos : 0 < Real.log (H : ℝ) := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hlog_le_dyadic : Real.log (H : ℝ) ≤ (Nat.log 2 (H + 2) : ℝ) := by
    let k := Nat.log 2 (H + 2)
    have hk : 3 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
    have hpow : H < 2 ^ (k + 1) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (H + 2)
      dsimp [k]; omega
    have hl := Real.log_le_log hHpos (show (H : ℝ) ≤ (2 : ℝ) ^ (k + 1) by exact_mod_cast hpow.le)
    rw [Real.log_pow] at hl
    push_cast at hl
    have hlog2 : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep : ((k : ℝ) + 1) * Real.log 2 ≤ ((k : ℝ) + 1) * (3 / 4) := by gcongr
    linarith
  have hQ_ge : (Real.log (H : ℝ)) ^ 14 ≤ (Qpow H : ℝ) := by
    unfold Qpow GoldbachMajorArc.Polylog.cutoff
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ hLpos.le hlog_le_dyadic 14
  have hQ64 : 64 ≤ Qpow H := by
    have : (64 : ℝ) ≤ (Qpow H : ℝ) :=
      (show (64 : ℝ) ≤ (Real.log (H : ℝ)) ^ 14 by
        have h1 : (2 : ℝ) ^ 14 ≤ (Real.log (H : ℝ)) ^ 14 := pow_le_pow_left₀ (by norm_num) (by linarith) 14
        have h2 : (64 : ℝ) ≤ (2 : ℝ) ^ 14 := by norm_num
        linarith).trans hQ_ge
    exact_mod_cast this
  have hminor' : ∀ q a : ℕ, 1 ≤ q → q ≤ Qpow H → a ≤ q → Nat.Coprime a q →
      (Qpow H : ℝ) / ((q : ℝ) * (H : ℝ)) < |α - (a : ℝ) / (q : ℝ)| := by
    intro q a hq1 hqQ haq hcop
    by_contra hle
    push Not at hle
    apply hminor
    unfold MajorSet
    refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hq1, hqQ⟩) ?_
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcop⟩) ?_
    exact ⟨hα, hle⟩
  obtain ⟨q, a, hQq, hqB, haq, hcop, happrox⟩ := minor_dirichlet (by omega : 1 ≤ Qpow H) hQH hα hminor'
  have hprime_m : ∀ m : ℕ, m ≤ H → ‖GoldbachMajorArc.primeSum m α‖ ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ 2 := by
    intro m hmH
    by_cases hmq : m < q
    · have htriv : ‖GoldbachMajorArc.primeSum m α‖ ≤ ((m + 1 : ℕ) : ℝ) * Real.log (H : ℝ) := by
        unfold GoldbachMajorArc.primeSum
        refine (norm_sum_le _ _).trans ?_
        calc
          ∑ k ∈ Finset.range (m + 1), ‖(GoldbachMajorArc.primeWeight k : ℂ) * GoldbachMajorArc.phase ((k : ℝ) * α)‖
            ≤ ∑ _k ∈ Finset.range (m + 1), Real.log (H : ℝ) := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [norm_mul, ← ePhase_eq_majorArc, norm_ePhase, mul_one, Complex.norm_real,
                Real.norm_eq_abs, ← w_eq_primeWeight, abs_of_nonneg (w_nonneg k)]
              have hkH : k ≤ H := by have := Finset.mem_range.mp hk; omega
              exact w_le_log (by exact_mod_cast hkH) (by exact_mod_cast (show 1 ≤ H by omega))
          _ = ((m + 1 : ℕ) : ℝ) * Real.log (H : ℝ) := by simp
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ (H : ℝ) / (Qpow H : ℝ) := by
        have h1 : m + 1 ≤ q := hmq
        have h2 : q ≤ H / Qpow H := hqB
        have h3 : (m + 1 : ℕ) * Qpow H ≤ H := (Nat.le_div_iff_mul_le (by omega)).mp (h1.trans h2)
        exact (le_div_iff₀ (by exact_mod_cast (show 0 < Qpow H by omega))).mpr (by exact_mod_cast h3)
      refine htriv.trans ?_
      have hQpos : (0 : ℝ) < (Qpow H : ℝ) := by exact_mod_cast (show 0 < Qpow H by omega)
      calc
        ((m + 1 : ℕ) : ℝ) * Real.log (H : ℝ)
          ≤ ((H : ℝ) / (Qpow H : ℝ)) * Real.log (H : ℝ) := by gcongr
        _ ≤ ((H : ℝ) / (Real.log (H : ℝ)) ^ 14) * Real.log (H : ℝ) := by gcongr
        _ = (H : ℝ) / (Real.log (H : ℝ)) ^ 13 := by field_simp [hLpos.ne']
        _ ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_left hHpos.le (pow_pos hLpos 2)
              (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log (H : ℝ)) (by norm_num : 2 ≤ 13))
    · push Not at hmq
      have hm64 : 64 ≤ m := by omega
      have hmR : (64 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm64
      have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
      have hmH' : (m : ℝ) ≤ (H : ℝ) := by exact_mod_cast hmH
      have hmlog1 : 1 ≤ Real.log (m : ℝ) := by
        have : Real.exp 1 ≤ (m : ℝ) := by linarith [Real.exp_one_lt_d9]
        simpa using Real.log_le_log (Real.exp_pos 1) this
      have hmpow2 : (2 : ℝ) ≤ (m : ℝ) ^ (2 / 5 : ℝ) := by
        have h25 : (2 : ℝ) ^ (5 : ℕ) ≤ (m : ℝ) ^ (2 : ℕ) := by nlinarith
        have hpow := Real.rpow_le_rpow (by positivity) h25 (show (0 : ℝ) ≤ 1 / 5 by norm_num)
        rw [← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hmpos.le] at hpow
        norm_num at hpow
        exact hpow
      have hcopZ : IsCoprime (a : ℤ) (q : ℤ) := hcop.isCoprime
      have hv := OAI.Problem337.Vaughan.vonMangoldt_sum_log_bound α (a : ℤ) q (by omega)
        hcopZ (by simpa using happrox) m hmq hmpow2 hmlog1
      have hsum_eq : (∑ k ∈ Finset.range (m + 1),
            (ArithmeticFunction.vonMangoldt k : ℂ) * ePhase ((k : ℝ) * α)) =
          OAI.Problem337.Vaughan.weightedSum (Finset.Ioc 0 m)
            (fun k => OAI.Problem337.VaughanBilinear.phase (α * (k : ℝ)))
            ArithmeticFunction.vonMangoldt := by
        unfold OAI.Problem337.Vaughan.weightedSum
        rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le m)]
        simp only [ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ePhase_eq_vaughan, mul_comm (k : ℝ) α]
      have hdiff_psi : ‖(∑ k ∈ Finset.range (m + 1),
            (ArithmeticFunction.vonMangoldt k : ℂ) * ePhase ((k : ℝ) * α)) -
          GoldbachMajorArc.primeSum m α‖ ≤ 2 * Real.sqrt (m : ℝ) * Real.log (m : ℝ) := by
        have hnon (k : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt k - w k := by
          unfold w
          by_cases hk : Nat.Prime k
          · simp [hk, ArithmeticFunction.vonMangoldt_apply_prime hk]
          · simp [hk, ArithmeticFunction.vonMangoldt_nonneg]
        have heq_sub : (∑ k ∈ Finset.range (m + 1), (ArithmeticFunction.vonMangoldt k : ℂ) * ePhase ((k : ℝ) * α)) -
            GoldbachMajorArc.primeSum m α =
            ∑ k ∈ Finset.range (m + 1), ((ArithmeticFunction.vonMangoldt k - w k : ℝ) : ℂ) * ePhase ((k : ℝ) * α) := by
          unfold GoldbachMajorArc.primeSum
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← w_eq_primeWeight, ← ePhase_eq_majorArc]
          push_cast; ring
        rw [heq_sub]
        calc
          ‖∑ k ∈ Finset.range (m + 1), ((ArithmeticFunction.vonMangoldt k - w k : ℝ) : ℂ) * ePhase ((k : ℝ) * α)‖
            ≤ ∑ k ∈ Finset.range (m + 1), ‖((ArithmeticFunction.vonMangoldt k - w k : ℝ) : ℂ) * ePhase ((k : ℝ) * α)‖ :=
              norm_sum_le _ _
          _ = ∑ k ∈ Finset.range (m + 1), (ArithmeticFunction.vonMangoldt k - w k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [norm_mul, norm_ePhase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnon k)]
          _ = Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ) := by
              rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le m)]
              simp [Chebyshev.psi, Chebyshev.theta, w, Finset.sum_filter, Finset.sum_sub_distrib]
          _ ≤ 2 * Real.sqrt (m : ℝ) * Real.log (m : ℝ) := Chebyshev.psi_sub_theta_le (by linarith)
      have htri := norm_sub_le
        (∑ k ∈ Finset.range (m + 1), (ArithmeticFunction.vonMangoldt k : ℂ) * ePhase ((k : ℝ) * α))
        ((∑ k ∈ Finset.range (m + 1), (ArithmeticFunction.vonMangoldt k : ℂ) * ePhase ((k : ℝ) * α)) -
          GoldbachMajorArc.primeSum m α)
      rw [sub_sub_cancel] at htri
      have hL7_le_sqrtQ : (Real.log (H : ℝ)) ^ 7 ≤ Real.sqrt (Qpow H : ℝ) := by
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
        calc
          ((Real.log (H : ℝ)) ^ 7) ^ 2 = (Real.log (H : ℝ)) ^ 14 := by ring
          _ ≤ (Qpow H : ℝ) := hQ_ge
      have hq_high : (q : ℝ) ≤ (H : ℝ) / (Qpow H : ℝ) := by
        have hmul : q * Qpow H ≤ H := (Nat.le_div_iff_mul_le (by omega)).mp hqB
        exact (le_div_iff₀ (by exact_mod_cast (show 0 < Qpow H by omega))).mpr (by exact_mod_cast hmul)
      have hq_low : (Qpow H : ℝ) ≤ (q : ℝ) := by exact_mod_cast hQq.le
      have hE_le : OAI.Problem337.Vaughan.approximationEnvelope (m : ℝ) (q : ℝ) ≤
          3 * (H : ℝ) / (Real.log (H : ℝ)) ^ 7 := by
        unfold OAI.Problem337.Vaughan.approximationEnvelope
        have h1 : (m : ℝ) / Real.sqrt (q : ℝ) ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ 7 := by
          refine (div_le_div_of_nonneg_right hmH' (Real.sqrt_nonneg _)).trans ?_
          exact div_le_div_of_nonneg_left hHpos.le (by positivity) (hL7_le_sqrtQ.trans (Real.sqrt_le_sqrt hq_low))
        have h2 : (m : ℝ) ^ (4 / 5 : ℝ) ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ 7 := by
          refine (Real.rpow_le_rpow hmpos.le hmH' (by norm_num)).trans ?_
          rw [le_div_iff₀ (by positivity)]
          calc
            (H : ℝ) ^ (4 / 5 : ℝ) * (Real.log (H : ℝ)) ^ 7
              ≤ (H : ℝ) ^ (4 / 5 : ℝ) * (H : ℝ) ^ (1 / 5 : ℝ) := by gcongr
            _ = (H : ℝ) := by rw [← Real.rpow_add hHpos]; norm_num
        have h3 : Real.sqrt ((m : ℝ) * (q : ℝ)) ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ 7 := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          rw [div_pow]
          have hmq_le : (m : ℝ) * (q : ℝ) ≤ (H : ℝ) ^ 2 / (Qpow H : ℝ) := by
            calc
              (m : ℝ) * (q : ℝ) ≤ (H : ℝ) * ((H : ℝ) / (Qpow H : ℝ)) :=
                mul_le_mul hmH' hq_high (Nat.cast_nonneg _) hHpos.le
              _ = (H : ℝ) ^ 2 / (Qpow H : ℝ) := by ring
          refine hmq_le.trans ?_
          have hpow14 : ((Real.log (H : ℝ)) ^ 7) ^ 2 = (Real.log (H : ℝ)) ^ 14 := by ring
          rw [hpow14]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hQ_ge
        have hsum3 : (H : ℝ) / (Real.log (H : ℝ)) ^ 7 + (H : ℝ) / (Real.log (H : ℝ)) ^ 7 +
            (H : ℝ) / (Real.log (H : ℝ)) ^ 7 = 3 * (H : ℝ) / (Real.log (H : ℝ)) ^ 7 := by ring
        linarith
      have hv_bound : ‖∑ k ∈ Finset.range (m + 1),
            (ArithmeticFunction.vonMangoldt k : ℂ) * ePhase ((k : ℝ) * α)‖ ≤
          (1 / 2 : ℝ) * (H : ℝ) / (Real.log (H : ℝ)) ^ 2 := by
        rw [hsum_eq]
        refine hv.trans ?_
        have hlogm : Real.log (m : ℝ) ≤ Real.log (H : ℝ) := Real.log_le_log hmpos hmH'
        have hlog4 : (Real.log (m : ℝ)) ^ 4 ≤ (Real.log (H : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by linarith) hlogm 4
        have hE0 := OAI.Problem337.Vaughan.approximationEnvelope_nonneg (m : ℝ) (q : ℝ) hmpos.le
        have hstep : 16200 * (Real.log (m : ℝ)) ^ 4 *
            OAI.Problem337.Vaughan.approximationEnvelope (m : ℝ) (q : ℝ) ≤
            16200 * (Real.log (H : ℝ)) ^ 4 * (3 * (H : ℝ) / (Real.log (H : ℝ)) ^ 7) := by
          gcongr
        refine hstep.trans ?_
        have hEq : 16200 * (Real.log (H : ℝ)) ^ 4 * (3 * (H : ℝ) / (Real.log (H : ℝ)) ^ 7) =
            48600 * (H : ℝ) / (Real.log (H : ℝ)) ^ 3 := by
          field_simp [hLpos.ne']
          ring
        rw [hEq, div_le_div_iff₀ (by positivity) (by positivity)]
        have hpow3 : (Real.log (H : ℝ)) ^ 3 = (Real.log (H : ℝ)) ^ 2 * Real.log (H : ℝ) := by ring
        rw [hpow3]
        nlinarith only [hL100, mul_pos hHpos (pow_pos hLpos 2)]
      have hpsi_bound : 2 * Real.sqrt (m : ℝ) * Real.log (m : ℝ) ≤
          (1 / 2 : ℝ) * (H : ℝ) / (Real.log (H : ℝ)) ^ 2 := by
        have h1 : 2 * Real.sqrt (m : ℝ) * Real.log (m : ℝ) ≤ 2 * Real.sqrt (H : ℝ) * Real.log (H : ℝ) := by
          gcongr
        refine h1.trans ?_
        rw [le_div_iff₀ (by positivity)]
        have hsqH := Real.sq_sqrt hHpos.le
        have hL3 : 4 * (Real.log (H : ℝ)) ^ 3 ≤ Real.sqrt (H : ℝ) := by
          have : 4 * (Real.log (H : ℝ)) ^ 3 ≤ (Real.log (H : ℝ)) ^ 4 := by
            have : (Real.log (H : ℝ)) ^ 4 = (Real.log (H : ℝ)) ^ 3 * Real.log (H : ℝ) := by ring
            rw [this]
            nlinarith only [hL100, pow_pos hLpos 3]
          linarith
        have hmul := mul_le_mul_of_nonneg_left hL3 (Real.sqrt_nonneg (H : ℝ))
        rw [← sq, hsqH] at hmul
        have h4 : 2 * Real.sqrt (H : ℝ) * Real.log (H : ℝ) * (Real.log (H : ℝ)) ^ 2 =
            (1 / 2 : ℝ) * (Real.sqrt (H : ℝ) * (4 * (Real.log (H : ℝ)) ^ 3)) := by ring
        linarith only [hmul, h4]
      have hhalf : (1 / 2 : ℝ) * (H : ℝ) / (Real.log (H : ℝ)) ^ 2 +
          (1 / 2 : ℝ) * (H : ℝ) / (Real.log (H : ℝ)) ^ 2 = (H : ℝ) / (Real.log (H : ℝ)) ^ 2 := by ring
      linarith
  rw [SI_eq_sub_primeSum hab]
  have h1 := hprime_m bI hbH
  have h2 := hprime_m aI (hab.trans hbH)
  calc
    ‖GoldbachMajorArc.primeSum bI α - GoldbachMajorArc.primeSum aI α‖
      ≤ ‖GoldbachMajorArc.primeSum bI α‖ + ‖GoldbachMajorArc.primeSum aI α‖ := norm_sub_le _ _
    _ ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ 2 + (H : ℝ) / (Real.log (H : ℝ)) ^ 2 := by linarith
    _ = 2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 2 := by ring

end
end KcDev.WheelFourthMoment
