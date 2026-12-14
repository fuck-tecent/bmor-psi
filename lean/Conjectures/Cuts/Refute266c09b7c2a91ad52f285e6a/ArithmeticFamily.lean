import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset ArithmeticFunction

namespace SignedRamanujan

noncomputable def weightedId (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ∣ n then (d : ℝ) else 0, by simp⟩

private theorem weightedId_mult (n : ℕ) : (weightedId n).IsMultiplicative := by
  constructor
  · simp [weightedId]
  intro a b hab
  have hd : a*b ∣ n ↔ a ∣ n ∧ b ∣ n :=
    ⟨fun h => ⟨(dvd_mul_right a b).trans h,(dvd_mul_left b a).trans h⟩,
      fun h => hab.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> simp [weightedId,hd,ha,hb]

noncomputable def coeff (n q : ℕ) : ℝ :=
  if Squarefree q then (weightedId n * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) q /
    (q.totient : ℝ)^2 else 0

theorem coeff_divisor_formula (n q : ℕ) :
    coeff n q = (ArithmeticFunction.moebius q : ℝ)^2 *
      (∑ j ∈ q.divisors.filter (fun j => j ∣ n),
        (j : ℝ) * (ArithmeticFunction.moebius (q/j) : ℝ)) / (q.totient : ℝ)^2 := by
  by_cases hq : Squarefree q
  · have hm : (ArithmeticFunction.moebius q : ℝ)^2 = 1 := by
      exact_mod_cast moebius_sq_eq_one_of_squarefree hq
    rw [coeff, ite_eq_left hq,hm,one_mul,ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun d e : ℕ => (weightedId n) d * (ArithmeticFunction.moebius : ArithmeticFunction ℝ) e), sum_filter]
    congr 1
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∣ n <;> simp [weightedId,hj]
  · simp [coeff,hq,moebius_eq_zero_of_not_squarefree hq]

private theorem coeff_numerator_inside {n d : ℕ} (hd : Squarefree d) (hdn : d ∣ n) :
    (weightedId n * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) d = (d.totient : ℝ) := by
  let μ : ArithmeticFunction ℝ := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  have hnum := IsMultiplicative.prodPrimeFactors_add_of_squarefree (weightedId_mult n)
    (isMultiplicative_moebius.intCast (R:=ℝ)) hd
  rw [ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero] at hnum
  change (weightedId n * μ) d = _
  rw [← hnum]
  have hφ : (d.totient:ℝ) = ∏ p ∈ d.primeFactors, ((p:ℝ)-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hd,
      Nat.div_self (Nat.pos_of_ne_zero hd.ne_zero),one_mul,Nat.cast_prod]
    exact prod_congr rfl (fun p hp => Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le)
  rw [hφ]
  apply prod_congr rfl
  intro p hp
  have hpn := (Nat.dvd_of_mem_primeFactors hp).trans hdn
  change (weightedId n) p + (ArithmeticFunction.moebius p : ℝ) = _
  simp [weightedId, hpn,
    moebius_apply_prime (Nat.prime_of_mem_primeFactors hp), sub_eq_add_neg]

private theorem coeff_numerator_outside {n e : ℕ} (he : e.Coprime n) :
    (weightedId n * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) e =
      (ArithmeticFunction.moebius e : ℝ) := by
  by_cases h0 : e = 0
  · simp [h0]
  exact (show
      (weightedId n * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) e =
          (ArithmeticFunction.moebius e : ℝ) from by
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun d e : ℕ => (weightedId n) d * (ArithmeticFunction.moebius : ArithmeticFunction ℝ) e)]
    have hfilter : (e.divisors.filter fun d => d ∣ n) = {1} := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, mem_singleton]
      constructor
      · rintro ⟨⟨hd,_⟩,hdn⟩
        exact Nat.dvd_one.mp (he.gcd_eq_one ▸ Nat.dvd_gcd hd hdn)
      · intro h
        subst d
        simp [h0]
    calc
      _ = ∑ d ∈ e.divisors.filter (fun d => d ∣ n),
          (d : ℝ) * (ArithmeticFunction.moebius (e/d) : ℝ) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases h : i ∣ n <;> simp [weightedId,h]
      _ = _ := by simp [hfilter])

theorem coeff_multiply {n d e : ℕ} (hq : Squarefree (d*e)) (hdn : d ∣ n)
    (hen : e.Coprime n) :
    coeff n (d*e) = (ArithmeticFunction.moebius e : ℝ) /
      ((d.totient : ℝ) * (e.totient : ℝ)^2) := by
  have hh := Nat.squarefree_mul_iff.mp hq
  have hm := (weightedId_mult n).mul (isMultiplicative_moebius.intCast (R:=ℝ))
  rw [coeff, ite_eq_left hq,hm.map_mul_of_coprime hh.1,
    coeff_numerator_inside hh.2.1 hdn, coeff_numerator_outside hen,
    Nat.totient_mul hh.1, Nat.cast_mul]
  have hp : (d.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hh.2.1.ne_zero)).ne'
  have hpe : (e.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hh.2.2.ne_zero)).ne'
  field_simp

end SignedRamanujan

namespace SignedRamanujan

theorem coeff_cutoff_split (n Q R : ℕ) (hn : n ≠ 0) :
    (∑ q ∈ (Finset.Ioc Q R).filter Squarefree, coeff n q) =
      ∑ d ∈ n.divisors.filter Squarefree,
        ∑ e ∈ (Finset.Ioc 0 R).filter
            (fun e => Squarefree e ∧ e.Coprime n ∧ Q < d*e ∧ d*e ≤ R),
          (ArithmeticFunction.moebius e : ℝ) / ((d.totient : ℝ) * (e.totient : ℝ)^2) := by
  let L := (Finset.Ioc Q R).filter Squarefree
  let F := fun d => (Finset.Ioc 0 R).filter
      (fun e => Squarefree e ∧ e.Coprime n ∧ Q < d*e ∧ d*e ≤ R)
  let U := (n.divisors.filter Squarefree).sigma F
  let f : ℕ → (Sigma fun _ : ℕ => ℕ) := fun q => ⟨q.gcd n, q / q.gcd n⟩
  let g : (Sigma fun _ : ℕ => ℕ) → ℕ := fun z => z.1*z.2
  rw [sum_sigma' (n.divisors.filter Squarefree) F (fun d e =>
    (ArithmeticFunction.moebius e : ℝ) / ((d.totient : ℝ) * (e.totient : ℝ)^2))]
  change (∑ q ∈ L, coeff n q) =
    ∑ z ∈ U, (ArithmeticFunction.moebius z.2 : ℝ) / ((z.1.totient : ℝ) * (z.2.totient : ℝ)^2)
  apply sum_nbij' f g
  · intro q hq
    obtain ⟨hR,hs⟩ := mem_filter.mp hq
    obtain ⟨hQ,hR⟩ := mem_Ioc.mp hR
    have hprod : q.gcd n * (q / q.gcd n) = q :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
    have hg : Squarefree (q.gcd n * (q / q.gcd n)) := by rwa [hprod]
    have hd := Nat.squarefree_mul_iff.mp hg
    have hepos : 0 < q / q.gcd n := Nat.pos_of_ne_zero hd.2.2.ne_zero
    have hel : q / q.gcd n ≤ R := by
      exact (Nat.div_le_self _ _).trans hR
    apply mem_sigma.mpr
    exact ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hn⟩,hd.2.1⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hepos,hel⟩,
        ⟨hd.2.2, Nat.coprime_div_gcd_of_squarefree hs, by change Q < q.gcd n * (q / q.gcd n); rwa [hprod],
          by change q.gcd n * (q / q.gcd n) ≤ R; rwa [hprod]⟩⟩⟩
  · rintro ⟨d,e⟩ hz
    obtain ⟨hd,he⟩ := mem_sigma.mp hz
    have hd' := mem_filter.mp hd
    have he' := (mem_filter.mp he).2
    have hdvd := (Nat.mem_divisors.mp hd'.1).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨he'.2.2.1, he'.2.2.2⟩,
      Nat.squarefree_mul_iff.mpr ⟨he'.2.1.symm.coprime_dvd_left hdvd, hd'.2, he'.1⟩⟩
  · intro q _
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  · rintro ⟨d,e⟩ hz
    obtain ⟨hd,he⟩ := mem_sigma.mp hz
    have hd' := mem_filter.mp hd
    have he' := (mem_filter.mp he).2
    have hdvd := (Nat.mem_divisors.mp hd'.1).1
    have hgd : Nat.gcd (d*e) n = d := by
      rw [Nat.mul_comm d e]
      exact Nat.gcd_mul_of_coprime_of_dvd he'.2.1 hdvd
    change (⟨(d*e).gcd n, d*e/(d*e).gcd n⟩ : Sigma fun _ : ℕ => ℕ) = ⟨d,e⟩
    rw [hgd, Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hd'.2.ne_zero)]
  · intro q hq
    have hs := (mem_filter.mp hq).2
    have hprod : q.gcd n * (q / q.gcd n) = q :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
    have hh := coeff_multiply (n := n) (d := q.gcd n) (e := q / q.gcd n)
      (by rwa [hprod]) (Nat.gcd_dvd_right _ _) (Nat.coprime_div_gcd_of_squarefree hs)
    rw [hprod] at hh
    exact hh

end SignedRamanujan

namespace SignedRamanujan

theorem totient_power_lower {q : ℕ} (hq : Squarefree q) :
    (q : ℝ)^3 ≤ 64 * (q.totient : ℝ)^4 := by
  classical
  let b := q.primeFactors.filter (fun p => p < 4)
  have hb : b ⊆ ({2,3} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpm, hlt⟩ := mem_filter.mp hp
    have hmin := (Nat.prime_of_mem_primeFactors hpm).two_le
    have he : p = 2 ∨ p = 3 := by omega
    rcases he with rfl | rfl <;> simp
  have hcard : b.card ≤ 2 := by
    simpa using card_le_card hb
  have ht : (q.totient:ℝ) = ∏ p ∈ q.primeFactors, ((p:ℝ)-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hq,
      Nat.div_self (Nat.pos_of_ne_zero hq.ne_zero),one_mul,Nat.cast_prod]
    exact prod_congr rfl (fun p hp => Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le)
  have hmul : (∏ p ∈ q.primeFactors, (if p < 4 then (8 : ℝ) else 1)) ≤ 64 := by
    rw [prod_ite, prod_const, prod_const, one_pow, mul_one]
    exact (pow_le_pow_right₀ (by norm_num : 1 ≤ (8 : ℝ)) hcard).trans (by norm_num)
  have hqprod : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq]
  rw [hqprod, ht, ← prod_pow, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ q.primeFactors, ((if p < 4 then (8 : ℝ) else 1) * ((p:ℝ)-1)^4) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro p hp
      have hmin := (Nat.prime_of_mem_primeFactors hp).two_le
      by_cases hsmall : p < 4
      · rw [ite_eq_left hsmall]
        have he : p = 2 ∨ p = 3 := by omega
        rcases he with rfl | rfl <;> norm_num
      · rw [ite_eq_right hsmall, one_mul]
        have h4 : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
        have h3 : (3 : ℝ) ≤ (p : ℝ)-1 := by linarith
        calc
          (p : ℝ)^3 ≤ ((4/3 : ℝ) * ((p:ℝ)-1))^3 :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
          _ ≤ (3 : ℝ) * ((p:ℝ)-1)^3 := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ ≤ ((p:ℝ)-1)^4 := by
            rw [show (4 : ℕ) = 1+3 by norm_num, pow_add, pow_one]
            exact mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ * (∏ p ∈ q.primeFactors, ((p:ℝ)-1)^4) := prod_mul_distrib
    _ ≤ _ := mul_le_mul_of_nonneg_right hmul (prod_nonneg fun _ _ => by positivity)

end SignedRamanujan

namespace SignedRamanujan

theorem absolute_moebius_totient_bound (q : ℕ) :
    ‖(ArithmeticFunction.moebius q : ℝ) / (q.totient : ℝ)^2‖ ≤
      8 * (q : ℝ)^(-(3/2 : ℝ)) := by
  by_cases hq : Squarefree q
  · have hqne : q ≠ 0 := hq.ne_zero
    have hqpos : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hqne
    have hφ : 0 < (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hqne)
    have hn : ‖(ArithmeticFunction.moebius q : ℝ)‖ = 1 := by
      rw [Real.norm_eq_abs, ← Int.cast_abs, abs_moebius_eq_one_of_squarefree hq, Int.cast_one]
    have h3 : (q : ℝ) ^ 3 = ((q : ℝ) ^ (3/2 : ℝ)) ^ 2 := by
      calc
        _ = (q : ℝ) ^ ((3/2 : ℝ) * (2 : ℝ)) := by norm_num [Real.rpow_natCast]
        _ = _ := by rw [Real.rpow_mul hqpos.le, Real.rpow_two]
    have h4 : (q : ℝ) ^ (3/2 : ℝ) ≤ 8 * (q.totient : ℝ)^2 := by
      apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity)
      rw [← h3, mul_pow, ← pow_mul]
      norm_num
      exact totient_power_lower hq
    rw [norm_div, hn, norm_pow, Real.norm_of_nonneg hφ.le, Real.rpow_neg hqpos.le, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hqpos _)).2
    simpa using h4
  · simp only [moebius_eq_zero_of_not_squarefree hq, Int.cast_zero, zero_div, norm_zero]
    positivity

theorem summable_absolute_moebius_totient :
    Summable (fun q : ℕ => ‖(ArithmeticFunction.moebius q : ℝ) / (q.totient : ℝ)^2‖) :=
  ((Real.summable_nat_rpow.mpr (by norm_num : -(3/2 : ℝ) < -1)).mul_left 8).of_nonneg_of_le
    (fun _ => norm_nonneg _) absolute_moebius_totient_bound

end SignedRamanujan

namespace SignedRamanujan

open MeasureTheory

theorem moebius_totient_tail_bound (N : ℕ) (hN : 0 < N) :
    (∑' j : ℕ, ‖(ArithmeticFunction.moebius (j+N+1) : ℝ) /
      ((j+N+1 : ℕ).totient : ℝ)^2‖) ≤ 16 * (N : ℝ)^(-(1/2 : ℝ)) := by
  have hp : (N : ℝ) > 0 := by exact_mod_cast hN
  let f := fun x : ℝ => x ^ (-(3/2 : ℝ))
  have ha : AntitoneOn f (Set.Ici (N : ℝ)) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num : -(3/2 : ℝ) ≤ 0)).mono
      (fun x hx => hp.trans_le hx)
  have hi : IntegrableOn f (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2 : ℝ) < -1) hp
  have hnon : ∀ x ∈ Set.Ioi (N : ℝ), 0 ≤ f x := fun x hx =>
    Real.rpow_nonneg (hp.trans hx).le _
  have ht := ha.tsum_comp_add_le_integral N hi hnon
  have hsum : Summable (fun j : ℕ => 8 * f (j+N+1 : ℕ)) := by
    have hj : Function.Injective (fun j : ℕ => j+N+1) := by
      intro a b h
      change a+N+1 = b+N+1 at h
      omega
    exact ((Real.summable_nat_rpow.mpr (by norm_num : -(3/2 : ℝ) < -1)).mul_left 8).comp_injective hj
  have hu : Summable (fun j : ℕ => ‖(ArithmeticFunction.moebius (j+N+1) : ℝ) /
      ((j+N+1 : ℕ).totient : ℝ)^2‖) := by
    apply summable_absolute_moebius_totient.comp_injective
    intro a b h
    change a+N+1 = b+N+1 at h
    omega
  calc
    _ ≤ (∑' j : ℕ, 8 * f (j+N+1 : ℕ)) :=
      hu.tsum_le_tsum (fun j => absolute_moebius_totient_bound (j+N+1)) hsum
    _ = 8 * (∑' j : ℕ, f (j+N+1 : ℕ)) := tsum_mul_left
    _ ≤ 8 * (∫ x in Set.Ioi (N : ℝ), f x) :=
      mul_le_mul_of_nonneg_left ht (by norm_num)
    _ = _ := by
      dsimp only [f]
      rw [integral_Ioi_rpow_of_lt (by norm_num : -(3/2 : ℝ) < -1) hp]
      norm_num
      ring

end SignedRamanujan

namespace SignedRamanujan

def outerDivisors (n : ℕ) := (n.divisors.filter Squarefree : Finset ℕ)

abbrev AdmissibleRest (n Q d : ℕ) :=
  {e : ℕ // Squarefree e ∧ e.Coprime n ∧ Q < d*e}

def splitIndex (n Q : ℕ) (hn : n ≠ 0) :
    {q : ℕ // Squarefree q ∧ Q < q} ≃
      (Σ d : outerDivisors n, AdmissibleRest n Q d.val) := by
  classical
  refine
    { toFun := fun q => ⟨⟨q.val.gcd n, ?_⟩, ⟨q.val / q.val.gcd n, ?_⟩⟩
      invFun := fun z => ⟨z.1.val * z.2.val, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hn⟩,
      q.property.1.squarefree_of_dvd (Nat.gcd_dvd_left _ _)⟩
  · have hp : q.val.gcd n * (q.val / q.val.gcd n) = q.val :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hs : Squarefree (q.val.gcd n * (q.val/q.val.gcd n)) := by
      rw [hp]
      exact q.property.1
    exact ⟨(Nat.squarefree_mul_iff.mp hs).2.2,
      Nat.coprime_div_gcd_of_squarefree q.property.1, by rw [hp]; exact q.property.2⟩
  · have hd := mem_filter.mp z.1.property
    have hdiv := (Nat.mem_divisors.mp hd.1).1
    exact ⟨Nat.squarefree_mul_iff.mpr
      ⟨z.2.property.2.1.symm.coprime_dvd_left hdiv, hd.2,z.2.property.1⟩, z.2.property.2.2⟩
  · intro q
    exact Subtype.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _))
  · rintro ⟨⟨d,hd⟩,⟨e,he⟩⟩
    have hd' := mem_filter.mp hd
    have hdiv := (Nat.mem_divisors.mp hd'.1).1
    have hgd : Nat.gcd (d*e) n = d := by
      rw [Nat.mul_comm d e]
      exact Nat.gcd_mul_of_coprime_of_dvd he.2.1 hdiv
    apply Sigma.subtype_ext
    · exact Subtype.ext hgd
    · change d*e/(d*e).gcd n = e
      rw [hgd, Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hd'.2.ne_zero)]

theorem infiniteCutoffSplit (n Q : ℕ) (hn : n ≠ 0) :
    (∑' q : {q : ℕ // Squarefree q ∧ Q < q}, coeff n q.val) =
      ∑ d ∈ outerDivisors n, ∑' e : AdmissibleRest n Q d,
        (ArithmeticFunction.moebius e.val : ℝ) /
          ((d.totient : ℝ) * (e.val.totient : ℝ)^2) := by
  classical
  let G := fun z : (Σ d : outerDivisors n, AdmissibleRest n Q d.val) =>
    (ArithmeticFunction.moebius z.2.val : ℝ) /
      ((z.1.val.totient : ℝ) * (z.2.val.totient : ℝ)^2)
  have hnorm : ∀ d : outerDivisors n, Summable (fun e : AdmissibleRest n Q d.val =>
      ‖G ⟨d,e⟩‖) := by
    intro d
    have hh := summable_absolute_moebius_totient.subtype
      (fun e : ℕ => Squarefree e ∧ e.Coprime n ∧ Q < d.val*e)
    convert hh.div_const (d.val.totient : ℝ) using 1
    funext e
    simp only [G, Function.comp_apply, norm_div, norm_mul, norm_pow, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (d.val.totient : ℝ)),
      abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (e.val.totient : ℝ))]
    ring
  have hG : Summable G := by
    apply Summable.of_norm
    apply (summable_sigma_of_nonneg (fun z => norm_nonneg (G z))).2
    exact ⟨hnorm, (hasSum_fintype _).summable⟩
  calc
    _ = ∑' z, G z := by
      rw [← (splitIndex n Q hn).symm.tsum_eq (fun q => coeff n q.val)]
      apply tsum_congr
      intro z
      have hd := (mem_filter.mp z.1.property)
      exact coeff_multiply
        (Nat.squarefree_mul_iff.mpr ⟨z.2.property.2.1.symm.coprime_dvd_left
          (Nat.mem_divisors.mp hd.1).1, hd.2, z.2.property.1⟩)
        (Nat.mem_divisors.mp hd.1).1 z.2.property.2.1
    _ = ∑' d : outerDivisors n, ∑' e, G ⟨d,e⟩ :=
      hG.tsum_sigma' fun d => (hnorm d).of_norm
    _ = _ := by
      simpa only [G] using Finset.tsum_subtype (outerDivisors n) (fun d =>
        ∑' e : AdmissibleRest n Q d, (ArithmeticFunction.moebius e.val : ℝ) /
          ((d.totient : ℝ) * (e.val.totient : ℝ)^2))

end SignedRamanujan

namespace SignedRamanujan

open Filter
open scoped Topology

noncomputable def coprimeSeries (M : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun e => if e.Coprime M then (ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ)^2 else 0,
    by simp⟩

private theorem coprimeSeries_mult (M : ℕ) : (coprimeSeries M).IsMultiplicative := by
  constructor
  · simp [coprimeSeries]
  intro a b hab
  have hmu := isMultiplicative_moebius.map_mul_of_coprime hab
  change (if (a*b).Coprime M then _ else _) =
    (if a.Coprime M then _ else _) * (if b.Coprime M then _ else _)
  by_cases ha : a.Coprime M <;> by_cases hb : b.Coprime M <;>
    simp [Nat.coprime_mul_iff_left, ha, hb, hmu, Nat.totient_mul hab, Nat.cast_mul, Int.cast_mul, mul_pow, mul_div_mul_comm] <;> split_ifs <;> simp_all

private theorem coprimeSeries_norm_summable (M : ℕ) :
    Summable (fun e => ‖coprimeSeries M e‖) := by
  apply summable_absolute_moebius_totient.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro e
  change ‖if e.Coprime M then (ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ)^2 else 0‖ ≤ _
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using (norm_nonneg ((ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ)^2))

private theorem primeLocal (M p : ℕ) (hp : p.Prime) :
    (∑' j : ℕ, coprimeSeries M (p^j)) = 1 + coprimeSeries M p := by
  rw [tsum_eq_sum (s := {0,1})]
  · simp [coprimeSeries]
  · intro j hj
    have hj' : 2 ≤ j := by
      simp only [mem_insert, mem_singleton, not_or] at hj
      omega
    have hs : ¬ Squarefree (p ^ j) := by
      rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
      omega
    simp [coprimeSeries, moebius_eq_zero_of_not_squarefree hs]

private theorem primeLocal_unit_interval (M p : ℕ) (hp : p.Prime) (h2 : 2 ∣ M) :
    0 ≤ 1 + coprimeSeries M p ∧ 1 + coprimeSeries M p ≤ 1 := by
  by_cases hpm : p.Coprime M
  · have hne : p ≠ 2 := by
      intro h
      subst p
      have h := Nat.dvd_gcd (dvd_refl 2) h2
      rw [hpm.gcd_eq_one] at h
      norm_num at h
    have h3 : (3 : ℝ) ≤ p := by
      exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
    have hφ : (p.totient : ℝ) = (p : ℝ)-1 := by
      rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
    have hbound : (1 : ℝ) ≤ ((p:ℝ)-1)^2 :=
      (by norm_num : (1 : ℝ)^2 = 1) ▸ pow_le_pow_left₀ zero_le_one (by linarith) 2
    have hfrac : 1 / ((p:ℝ)-1)^2 ≤ 1 :=
      (div_le_iff₀ (by positivity)).2 (by simpa using hbound)
    have hfrac0 : (0 : ℝ) ≤ 1 / ((p:ℝ)-1)^2 := by positivity
    have he : coprimeSeries M p = -(1 / ((p:ℝ)-1)^2) := by
      simp [coprimeSeries, hpm, moebius_apply_prime hp, hφ, neg_div]
    rw [he]
    exact ⟨by linarith, by linarith⟩
  · simp [coprimeSeries,hpm]

theorem coprime_sum_upper (M : ℕ) (h2 : 2 ∣ M) (h3 : (3 : ℕ).Coprime M) :
    (∑' e : ℕ, coprimeSeries M e) ≤ 3/4 := by
  have H := (coprimeSeries_mult M).eulerProduct (coprimeSeries_norm_summable M)
  apply le_of_tendsto H
  filter_upwards [eventually_gt_atTop (3 : ℕ)] with v hv
  have hmem : 3 ∈ Nat.primesBelow v := by
    simp [Nat.mem_primesBelow, hv, (by decide : Nat.Prime 3)]
  have hc : (∑' j : ℕ, coprimeSeries M (3^j)) = 3/4 := by
    rw [primeLocal M 3 (by decide)]
    change 1 + (if Nat.Coprime 3 M then (ArithmeticFunction.moebius 3 : ℝ) / ((Nat.totient 3 : ℕ) : ℝ)^2 else 0) = _
    rw [ite_eq_left h3]
    norm_num [moebius_apply_prime (by decide : Nat.Prime 3),
      Nat.totient_prime (by decide : Nat.Prime 3)]
  rw [← prod_erase_mul _ _ hmem, hc]
  apply mul_le_of_le_one_left (by norm_num)
  apply prod_le_one₀
  · intro p hp
    have hp' := Nat.prime_of_mem_primesBelow (mem_of_mem_erase hp)
    rw [primeLocal M p hp']
    exact (primeLocal_unit_interval M p hp' h2).1
  · intro p hp
    have hp' := Nat.prime_of_mem_primesBelow (mem_of_mem_erase hp)
    rw [primeLocal M p hp']
    exact (primeLocal_unit_interval M p hp' h2).2

end SignedRamanujan

namespace SignedRamanujan

noncomputable def cutRest (M Q d : ℕ) : ℝ :=
  ∑' e : ℕ, if Q < d*e then coprimeSeries M e else 0

theorem negativeBand_cutRest_eq (M Q d : ℕ) (h2 : 2 ∣ M)
    (hdQ : d ≤ Q) (hQd : Q < 3*d) :
    cutRest M Q d = (∑' e : ℕ, coprimeSeries M e) - 1 := by
  classical
  have hh := (coprimeSeries_norm_summable M).of_norm.tsum_eq_add_tsum_ite (1 : ℕ)
  have h1 : coprimeSeries M 1 = 1 := by simp [coprimeSeries]
  rw [h1] at hh
  rw [hh, add_sub_cancel_left]
  apply tsum_congr
  intro e
  by_cases he : e.Coprime M
  · have hcut : Q < d*e ↔ e ≠ 1 := by
      constructor
      · intro h h'
        subst e
        exact (not_lt_of_ge hdQ) (by simpa using h)
      · intro hne
        by_cases h0 : e = 0
        · subst e
          have hm : 1 = M := by simpa using he.gcd_eq_one.symm
          omega
        have hne2 : e ≠ 2 := by
          intro h
          subst e
          have h := Nat.dvd_gcd (dvd_refl 2) h2
          rw [he.gcd_eq_one] at h
          norm_num at h
        have hmul : d*3 ≤ d*e := Nat.mul_le_mul_left d (show 3 ≤ e by omega)
        rw [Nat.mul_comm 3 d] at hQd
        exact hQd.trans_le hmul
    by_cases h : e = 1
    · rw [ite_eq_right (fun a => (hcut.mp a) h), ite_eq_left h]
    · rw [ite_eq_left (hcut.mpr h), ite_eq_right h]
  · have hz : coprimeSeries M e = 0 := by
      change (if e.Coprime M then (ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ)^2 else 0) = 0
      rw [ite_eq_right he]
    simp only [hz, ite_self]

theorem negativeBand_parity_pair (M Q d : ℕ) (h2 : 2 ∣ M)
    (h3 : (3 : ℕ).Coprime M) (hd : 2*d ≤ Q) (hQd : Q < 3*d) :
    cutRest M Q d + cutRest M Q (2*d) ≤ -(1/2 : ℝ) := by
  have h₁ := negativeBand_cutRest_eq M Q d h2 (by omega) hQd
  have h₂ := negativeBand_cutRest_eq M Q (2*d) h2 hd (by omega)
  rw [h₁,h₂]
  have h := coprime_sum_upper M h2 h3
  linarith

end SignedRamanujan

namespace SignedRamanujan

theorem coreCoefficient_cutRest (M Q d : ℕ) :
    (∑' e : AdmissibleRest M Q d, (ArithmeticFunction.moebius e.val : ℝ) /
      ((d.totient : ℝ) * (e.val.totient : ℝ)^2)) = cutRest M Q d / (d.totient : ℝ) := by
  classical
  unfold cutRest
  rw [div_eq_mul_inv, ← tsum_mul_right]
  change (∑' e : {e : ℕ | Squarefree e ∧ e.Coprime M ∧ Q < d*e},
      (ArithmeticFunction.moebius e.val : ℝ) / ((d.totient : ℝ) * (e.val.totient : ℝ)^2)) = _
  rw [tsum_subtype {e : ℕ | Squarefree e ∧ e.Coprime M ∧ Q < d*e}
    (fun e => (ArithmeticFunction.moebius e : ℝ) / ((d.totient : ℝ) * (e.totient : ℝ)^2))]
  apply tsum_congr
  intro e
  by_cases hs : Squarefree e <;> by_cases hc : e.Coprime M <;> by_cases hq : Q < d*e <;>
    simp [Set.indicator, coprimeSeries, hs, hc, hq, moebius_eq_zero_of_not_squarefree, div_eq_mul_inv,
      mul_assoc, mul_left_comm]

theorem infiniteCutoffSplit_cutRest (n Q : ℕ) (hn : n ≠ 0) :
    (∑' q : {q : ℕ // Squarefree q ∧ Q < q}, coeff n q.val) =
      ∑ d ∈ outerDivisors n, cutRest n Q d / (d.totient : ℝ) := by
  rw [infiniteCutoffSplit n Q hn]
  apply Finset.sum_congr rfl
  intro d _
  exact coreCoefficient_cutRest n Q d

private theorem cutRest_term_norm (M Q d e : ℕ) :
    ‖if Q < d*e then coprimeSeries M e else 0‖ ≤
      ‖(ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ)^2‖ := by
  split_ifs
  · change ‖if e.Coprime M then (ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ)^2 else 0‖ ≤ _
    split_ifs
    · exact le_rfl
    · simpa only [norm_zero] using (norm_nonneg ((ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ)^2))
  · simpa only [norm_zero] using (norm_nonneg ((ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ)^2))

theorem cutRest_bound_of_cutoff (M Q d N : ℕ) (hN : 0 < N)
    (hsmall : ∀ e ≤ N, d*e ≤ Q) :
    ‖cutRest M Q d‖ ≤ 16 * (N : ℝ)^(-(1/2 : ℝ)) := by
  classical
  let f : ℕ → ℝ := fun e => if Q < d*e then coprimeSeries M e else 0
  have hn : Summable (‖f ·‖) :=
    summable_absolute_moebius_totient.of_nonneg_of_le (fun _ => norm_nonneg _)
      (cutRest_term_norm M Q d)
  have hsum := hn.sum_add_tsum_nat_add (N+1)
  have hzero : (∑ e ∈ Finset.range (N+1), ‖f e‖) = 0 := by
    apply sum_eq_zero
    intro e he
    have hh : e ≤ N := Nat.le_of_lt_succ (mem_range.mp he)
    simp [f, not_lt_of_ge (hsmall e hh)]
  rw [hzero, zero_add] at hsum
  change ‖∑' e, f e‖ ≤ _
  refine (norm_tsum_le_tsum_norm hn).trans ?_
  rw [← hsum]
  have hinj : Function.Injective (fun j : ℕ => j+(N+1)) := by
    intro a b h
    change a+(N+1) = b+(N+1) at h
    omega
  have hue := summable_absolute_moebius_totient.comp_injective hinj
  have hu := hn.comp_injective hinj
  refine (hu.tsum_le_tsum (fun e => cutRest_term_norm M Q d (e+(N+1))) hue).trans ?_
  simpa only [Function.comp_apply, ← Nat.add_assoc] using moebius_totient_tail_bound N hN

theorem cutRest_uniform_bound (M Q d : ℕ) : ‖cutRest M Q d‖ ≤ 17 := by
  let f : ℕ → ℝ := fun e => ‖(ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ)^2‖
  have hf := summable_absolute_moebius_totient
  have hN := hf.sum_add_tsum_nat_add 2
  have htail := moebius_totient_tail_bound 1 (by decide)
  have hfin : (∑ e ∈ Finset.range 2, f e) = 1 := by
    norm_num [f, Finset.sum_range_succ]
  have htotal : (∑' e : ℕ, f e) ≤ 17 := by
    change (∑ e ∈ Finset.range 2, f e) + (∑' i : ℕ, f (i+2)) = (∑' e : ℕ, f e) at hN
    rw [← hN, hfin]
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at htail
    have ht : (∑' i : ℕ, f (i+2)) ≤ 16 := by
      simpa only [f, Nat.add_assoc] using htail
    linarith
  let g : ℕ → ℝ := fun e => if Q < d*e then coprimeSeries M e else 0
  have hg : Summable (‖g ·‖) := hf.of_nonneg_of_le (fun _ => norm_nonneg _)
    (cutRest_term_norm M Q d)
  exact (norm_tsum_le_tsum_norm hg).trans
    ((hg.tsum_le_tsum (cutRest_term_norm M Q d) hf).trans htotal)

end SignedRamanujan

namespace SignedRamanujan

theorem squarefreeDivisors_powerset_sum {R : Type*} [AddCommMonoid R]
    (n : ℕ) (hn : n ≠ 0) (F : ℕ → R) :
    ∑ d ∈ outerDivisors n, F d =
      ∑ S ∈ n.primeFactors.powerset, F (∏ p ∈ S, p) := by
  classical
  unfold outerDivisors
  apply sum_nbij' Nat.primeFactors (fun S => ∏ p ∈ S, p)
  · intro d hd
    apply mem_powerset.mpr
    exact Nat.primeFactors_mono (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hn
  · intro S hS
    have hS' := mem_powerset.mp hS
    have hp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS' hp)
    have hs : Squarefree (∏ p ∈ S,p) :=
      squarefree_prod_of_pairwise_isCoprime
        (fun p hpm q hqm hpq =>
          Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p hpm) (hp q hqm)).mpr hpq))
        (fun p hp' => (hp p hp').squarefree)
    have hd : (∏ p ∈ S, p) ∣ n :=
      (Finset.prod_dvd_prod_of_subset _ _ id hS').trans n.prod_primeFactors_dvd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn⟩,hs⟩
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2
  · intro S hS
    exact Nat.primeFactors_prod (fun p hp =>
      Nat.prime_of_mem_primeFactors ((mem_powerset.mp hS) hp))
  · intro d hd
    rw [Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2]

end SignedRamanujan

namespace SignedRamanujan

theorem split_powerset_insert {R : Type*} [AddCommMonoid R]
    (B : Finset ℕ) (p : ℕ) (hp : p ∉ B) (F : Finset ℕ → R) :
    ∑ S ∈ (insert p B).powerset, F S =
      ∑ S ∈ B.powerset, (F S + F (insert p S)) := by
  rw [powerset_insert, sum_union, sum_add_distrib]
  · congr 1
    apply sum_image
    intro A hA C hC h
    have ha := notMem_of_mem_powerset_of_notMem hA hp
    have hc := notMem_of_mem_powerset_of_notMem hC hp
    simpa only [erase_insert ha, erase_insert hc] using congrArg (fun S : Finset ℕ => S.erase p) h
  · apply disjoint_left.mpr
    intro S hS ht
    obtain ⟨T, _, hT⟩ := mem_image.mp ht
    exact notMem_of_mem_powerset_of_notMem hS hp (hT ▸ mem_insert_self p T)

private theorem prime_not_dvd_prod {p : ℕ} (hp : p.Prime) {B : Finset ℕ} (hpB : p ∉ B)
    (hB : ∀ q ∈ B, q.Prime) : ¬ p ∣ ∏ q ∈ B, q := by
  intro h
  have hP : p ∈ (∏ q ∈ B,q).primeFactors :=
    Nat.mem_primeFactors.mpr
      ⟨hp,h,prod_ne_zero_iff.mpr (fun q hq => (hB q hq).ne_zero)⟩
  rw [Nat.primeFactors_prod hB] at hP
  exact hpB hP

theorem cutoff_of_prime_block (B : Finset ℕ) (l Q : ℕ)
    (hB : ∀ p ∈ B, p.Prime) (h2 : 2 ∉ B) (hl : l ∉ B)
    (hlp : l.Prime) (hl2 : l ≠ 2) :
    let n := ∏ p ∈ insert 2 (insert l B), p
    (∑' q : {q : ℕ // Squarefree q ∧ Q < q}, coeff n q.val) =
      ∑ S ∈ B.powerset,
        (let d := ∏ p ∈ S, p
         (cutRest n Q d + cutRest n Q (2*d)) / (d.totient : ℝ) +
         (cutRest n Q (l*d) + cutRest n Q (2*(l*d))) /
           (((l-1 : ℕ) : ℝ) * (d.totient : ℝ))) := by
  classical
  dsimp only
  let n := ∏ p ∈ insert 2 (insert l B), p
  have hp : ∀ p ∈ insert 2 (insert l B), p.Prime := by
    intro p hp'
    rcases mem_insert.mp hp' with rfl | hp'
    · exact Nat.prime_two
    rcases mem_insert.mp hp' with rfl | hp'
    · exact hlp
    · exact hB _ hp'
  have hn : n ≠ 0 := prod_ne_zero_iff.mpr (fun p hp' => (hp p hp').ne_zero)
  have hPF : n.primeFactors = insert 2 (insert l B) := Nat.primeFactors_prod hp
  let F := fun S : Finset ℕ =>
    cutRest n Q (∏ p ∈ S,p) / ((∏ p ∈ S,p).totient : ℝ)
  change (∑' q : {q : ℕ // Squarefree q ∧ Q < q}, coeff n q.val) = _
  rw [infiniteCutoffSplit_cutRest n Q hn, squarefreeDivisors_powerset_sum n hn, hPF]
  change (∑ S ∈ (insert 2 (insert l B)).powerset, F S) = _
  rw [split_powerset_insert (insert l B) 2 (by simp [Ne.symm hl2,h2]),
    split_powerset_insert B l hl]
  apply sum_congr rfl
  intro S hS
  let d := ∏ p ∈ S,p
  have hSsub := mem_powerset.mp hS
  have hSd : ∀ p ∈ S, p.Prime := fun p hp' => hB p (hSsub hp')
  have hS2 : 2 ∉ S := fun hh => h2 (hSsub hh)
  have hSl : l ∉ S := fun hh => hl (hSsub hh)
  have hSc2 : Nat.Coprime 2 d :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (prime_not_dvd_prod Nat.prime_two hS2 hSd)
  have hScl : l.Coprime d :=
    hlp.coprime_iff_not_dvd.mpr (prime_not_dvd_prod hlp hSl hSd)
  have hSc2l : Nat.Coprime 2 (l*d) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes Nat.prime_two hlp).mpr hl2.symm,hSc2⟩
  simp only [F, prod_insert hS2, prod_insert hSl, prod_insert (show 2 ∉ insert l S by simp [Ne.symm hl2,hS2])]
  change ((cutRest n Q d / (d.totient : ℝ) + cutRest n Q (2*d) / ((2*d).totient : ℝ)) +
    (cutRest n Q (l*d) / ((l*d).totient : ℝ) + cutRest n Q (2*(l*d)) / ((2*(l*d)).totient : ℝ))) = _
  rw [Nat.totient_mul hSc2, Nat.totient_mul hSc2l, Nat.totient_mul hScl,
    Nat.totient_prime hlp]
  norm_num [Nat.cast_mul]
  rw [← add_div, ← add_div]

end SignedRamanujan

namespace SignedRamanujan

theorem cutoff_prime_block_upper (B : Finset ℕ) (l Q k N : ℕ) (hN : 0 < N)
    (hB : ∀ p ∈ B, p.Prime) (h2 : 2 ∉ B) (h3 : 3 ∉ B) (hl : l ∉ B)
    (hlp : l.Prime) (hl2 : l ≠ 2) (hl3 : l ≠ 3)
    (hsmall : ∀ S ∈ B.powerset, S.card < k → (2*(∏ p ∈ S,p))*N ≤ Q)
    (hband : ∀ S ∈ B.powerset, S.card = k →
      2*(∏ p ∈ S,p) ≤ Q ∧ Q < 3*(∏ p ∈ S,p)) :
    let n := ∏ p ∈ insert 2 (insert l B), p
    let w := fun S : Finset ℕ => (1 : ℝ) / ((∏ p ∈ S, p).totient : ℝ)
    (∑' q : {q : ℕ // Squarefree q ∧ Q < q}, coeff n q.val) ≤
      -(1/2 : ℝ) * (∑ S ∈ B.powerset.filter (fun S => S.card = k), w S) +
      (32 * (N : ℝ)^(-(1/2 : ℝ))) * (∑ S ∈ B.powerset.filter (fun S => S.card < k), w S) +
      34 * (∑ S ∈ B.powerset.filter (fun S => k < S.card), w S) +
      (34 / ((l-1 : ℕ) : ℝ)) * (∑ S ∈ B.powerset, w S) := by
  classical
  dsimp only
  let n := ∏ p ∈ insert 2 (insert l B), p
  let w := fun S : Finset ℕ => (1 : ℝ) / ((∏ p ∈ S, p).totient : ℝ)
  have hn2 : 2 ∣ n := by
    change 2 ∣ ∏ p ∈ insert 2 (insert l B),p
    rw [prod_insert (by simp [Ne.symm hl2,h2])]
    exact dvd_mul_right 2 _
  have hn3 : (3 : ℕ).Coprime n := by
    have hp3 : Nat.Prime 3 := by decide
    apply hp3.coprime_iff_not_dvd.mpr
    apply prime_not_dvd_prod hp3 (by simp [Ne.symm hl3,h3])
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact Nat.prime_two
    rcases mem_insert.mp hp with rfl | hp
    · exact hlp
    · exact hB _ hp
  have hL : 0 ≤ (((l-1 : ℕ) : ℝ)) := by positivity
  change (∑' q : {q : ℕ // Squarefree q ∧ Q < q}, coeff n q.val) ≤
    -(1/2 : ℝ) * (∑ S ∈ B.powerset.filter (fun S => S.card = k), w S) +
      (32 * (N : ℝ)^(-(1/2 : ℝ))) * (∑ S ∈ B.powerset.filter (fun S => S.card < k), w S) +
      34 * (∑ S ∈ B.powerset.filter (fun S => k < S.card), w S) +
      (34 / ((l-1 : ℕ) : ℝ)) * (∑ S ∈ B.powerset, w S)
  rw [cutoff_of_prime_block B l Q hB h2 hl hlp hl2]
  simp only [mul_sum]
  simp only [sum_filter]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro S hS
  let d := ∏ p ∈ S, p
  have hφ : 0 ≤ (d.totient : ℝ) := by positivity
  have hU (t : ℕ) : cutRest n Q t ≤ 17 :=
    (Real.le_norm_self _).trans (cutRest_uniform_bound n Q t)
  have hC : (cutRest n Q (l*d) + cutRest n Q (2*(l*d))) /
      (((l-1 : ℕ) : ℝ) * (d.totient : ℝ)) ≤ (34 / ((l-1 : ℕ) : ℝ)) * w S := by
    have hs : cutRest n Q (l*d) + cutRest n Q (2*(l*d)) ≤ 34 := by
      linarith only [hU (l*d),hU (2*(l*d))]
    calc
      _ ≤ (34 : ℝ) / (((l-1 : ℕ) : ℝ) * (d.totient : ℝ)) :=
        div_le_div_of_nonneg_right hs (mul_nonneg hL hφ)
      _ = _ := by simp [w,d,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  have hmain : (cutRest n Q d + cutRest n Q (2*d)) / (d.totient : ℝ) ≤
      (-(1/2 : ℝ)) * (if S.card = k then w S else 0) +
      (32 * (N : ℝ)^(-(1/2 : ℝ))) * (if S.card < k then w S else 0) +
      34 * (if k < S.card then w S else 0) := by
    rcases lt_trichotomy S.card k with hlt | heq | hgt
    · have hh2 : ∀ e ≤ N, 2*d*e ≤ Q := fun e he =>
        (Nat.mul_le_mul_left _ he).trans (hsmall S hS hlt)
      have hh1 : ∀ e ≤ N, d*e ≤ Q := fun e he =>
        (Nat.mul_le_mul_right e (show d ≤ 2*d by omega)).trans (hh2 e he)
      have hu1 := (Real.le_norm_self _).trans (cutRest_bound_of_cutoff n Q d N hN hh1)
      have hu2 := (Real.le_norm_self _).trans (cutRest_bound_of_cutoff n Q (2*d) N hN hh2)
      have hs : cutRest n Q d + cutRest n Q (2*d) ≤ 32 * (N : ℝ)^(-(1/2 : ℝ)) := by
        linarith only [hu1,hu2]
      simpa [w,d,hlt,ne_of_lt hlt,not_lt_of_ge hlt.le,div_eq_mul_inv] using
        div_le_div_of_nonneg_right hs hφ
    · have hb := hband S hS heq
      have hs := negativeBand_parity_pair n Q d hn2 hn3 hb.1 hb.2
      simpa [w,d,heq,div_eq_mul_inv] using div_le_div_of_nonneg_right hs hφ
    · have hs : cutRest n Q d + cutRest n Q (2*d) ≤ 34 := by
        linarith only [hU d,hU (2*d)]
      simpa [w,d,hgt,ne_of_gt hgt,not_lt_of_ge hgt.le,div_eq_mul_inv] using
        div_le_div_of_nonneg_right hs hφ
  simpa only [mul_ite,mul_zero] using add_le_add hmain hC

end SignedRamanujan

namespace SignedRamanujan

theorem weighted_powerset_upper {α : Type*} (B : Finset α) (w : α → ℝ)
    (hw : ∀ p ∈ B, 0 ≤ w p) :
    (∑ S ∈ B.powerset, ∏ p ∈ S, w p) ≤ Real.exp (∑ p ∈ B, w p) := by
  rw [← prod_one_add]
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun p hp => add_nonneg zero_le_one (hw p hp)) (fun p _ =>
    (add_comm 1 (w p)).le.trans (Real.add_one_le_exp _))

theorem weighted_high_degree_upper {α : Type*} (B : Finset α) (w : α → ℝ) (k : ℕ)
    (hw : ∀ p ∈ B, 0 ≤ w p)
    (hs : 0 < ∑ p ∈ B, w p) (hs1 : (∑ p ∈ B, w p) ≤ 1) :
    (∑ S ∈ B.powerset.filter (fun S => k < S.card), ∏ p ∈ S, w p) ≤
      (∑ p ∈ B, w p)^(k+1) * Real.exp 1 := by
  classical
  let s := ∑ p ∈ B, w p
  let v := fun p => w p / s
  have hv : ∀ p ∈ B, 0 ≤ v p := fun p hp => div_nonneg (hw p hp) hs.le
  have hvsum : (∑ p ∈ B, v p) = 1 := by
    simp only [v, div_eq_mul_inv, ← sum_mul]
    exact div_self hs.ne'
  calc
    _ ≤ ∑ S ∈ B.powerset.filter (fun S => k < S.card), s^(k+1) * (∏ p ∈ S, v p) := by
      apply sum_le_sum
      intro S hS
      obtain ⟨hS, hcard⟩ := mem_filter.mp hS
      have hsub := mem_powerset.mp hS
      have hp0 : 0 ≤ ∏ p ∈ S, v p := prod_nonneg (fun p hp => hv p (hsub hp))
      have he : (∏ p ∈ S,w p) = s^S.card * (∏ p ∈ S,v p) := by
        rw [show s^S.card = ∏ _p ∈ S,s from (prod_const _).symm, ← prod_mul_distrib]
        apply prod_congr rfl
        intro p _
        dsimp only [v]
        rw [← mul_div_assoc]
        exact (mul_div_cancel_left₀ (w p) hs.ne').symm
      rw [he]
      apply mul_le_mul_of_nonneg_right _ hp0
      exact pow_le_pow_of_le_one hs.le hs1 (Nat.succ_le_of_lt hcard)
    _ = s^(k+1) * (∑ S ∈ B.powerset.filter (fun S => k < S.card), ∏ p ∈ S, v p) := by rw [mul_sum]
    _ ≤ s^(k+1) * (∑ S ∈ B.powerset, ∏ p ∈ S, v p) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs.le _)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun S hS _ =>
        prod_nonneg (fun p hp => hv p ((mem_powerset.mp hS) hp)))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs.le _)
      simpa only [hvsum] using weighted_powerset_upper B v hv

theorem reciprocal_totient_product_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (1 : ℝ) / ((∏ p ∈ S, p).totient : ℝ) = ∏ p ∈ S, (1 : ℝ)/((p : ℝ)-1) := by
  have hPF := Nat.primeFactors_prod hS
  have hs : Squarefree (∏ p ∈ S,p) := by
    have hh := Nat.squarefree_prod_primeFactors (∏ p ∈ S,p)
    rwa [hPF] at hh
  rw [Nat.totient_eq_div_primeFactors_mul, hPF, Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero),
    one_mul, Nat.cast_prod]
  simp only [one_div, ← prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (hS p hp).one_le, Nat.cast_one]

end SignedRamanujan

namespace SignedRamanujan

theorem cutoff_prime_block_quantitative (B : Finset ℕ) (l Q k N : ℕ) (hN : 0 < N)
    (hB : ∀ p ∈ B, p.Prime) (h2 : 2 ∉ B) (h3 : 3 ∉ B) (hl : l ∉ B)
    (hlp : l.Prime) (hl2 : l ≠ 2) (hl3 : l ≠ 3)
    (hsmall : ∀ S ∈ B.powerset, S.card < k → (2*(∏ p ∈ S,p))*N ≤ Q)
    (hband : ∀ S ∈ B.powerset, S.card = k →
      2*(∏ p ∈ S,p) ≤ Q ∧ Q < 3*(∏ p ∈ S,p))
    (hs : let s := ∑ p ∈ B, (1 : ℝ) / ((p : ℝ)-1); 0 < s ∧ s ≤ 1) :
    let n := ∏ p ∈ insert 2 (insert l B), p
    let w := fun p : ℕ => (1 : ℝ) / ((p : ℝ)-1)
    let s := ∑ p ∈ B, w p
    (∑' q : {q : ℕ // Squarefree q ∧ Q < q}, coeff n q.val) ≤
      -(1/2 : ℝ) * (∑ S ∈ B.powersetCard k, ∏ p ∈ S, w p) +
      (32 * (N : ℝ)^(-(1/2 : ℝ)) + 34 * s^(k+1) + 34 / ((l-1 : ℕ) : ℝ)) * Real.exp 1 := by
  classical
  dsimp only at hs ⊢
  let w := fun p : ℕ => (1 : ℝ) / ((p : ℝ)-1)
  let s := ∑ p ∈ B,w p
  let u := fun S : Finset ℕ => ∏ p ∈ S,w p
  let u' := fun S : Finset ℕ => (1 : ℝ) / ((∏ p ∈ S,p).totient : ℝ)
  have hw : ∀ p ∈ B, 0 ≤ w p := by
    intro p hp
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (hB p hp).two_le
    exact div_nonneg zero_le_one (by linarith)
  have hu : ∀ S ∈ B.powerset, u' S = u S := fun S hS =>
    reciprocal_totient_product_primes S (fun p hp => hB p ((mem_powerset.mp hS) hp))
  have hsums : ∀ f : Finset ℕ → Prop, ∀ [DecidablePred f],
      (∑ S ∈ B.powerset.filter f, u' S) = ∑ S ∈ B.powerset.filter f, u S := by
    intro f _
    exact sum_congr rfl (fun S hS => hu S (mem_filter.mp hS).1)
  have hsumu : (∑ S ∈ B.powerset, u' S) = ∑ S ∈ B.powerset, u S := sum_congr rfl hu
  have htotal : (∑ S ∈ B.powerset, u S) ≤ Real.exp 1 :=
    (weighted_powerset_upper B w hw).trans (Real.exp_le_exp.mpr hs.2)
  have hlow : (∑ S ∈ B.powerset.filter (fun S => S.card < k), u S) ≤ Real.exp 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun S hS _ =>
      prod_nonneg (fun p hp => hw p ((mem_powerset.mp hS) hp)))).trans htotal
  have hhi := weighted_high_degree_upper B w k hw hs.1 hs.2
  have H := cutoff_prime_block_upper B l Q k N hN hB h2 h3 hl hlp hl2 hl3 hsmall hband
  dsimp only at H
  change _ ≤ -(1/2 : ℝ) * (∑ S ∈ B.powerset.filter (fun S => S.card = k), u' S) +
      (32 * (N : ℝ)^(-(1/2 : ℝ))) * (∑ S ∈ B.powerset.filter (fun S => S.card < k), u' S) +
      34 * (∑ S ∈ B.powerset.filter (fun S => k < S.card), u' S) +
      (34 / ((l-1 : ℕ) : ℝ)) * (∑ S ∈ B.powerset, u' S) at H
  rw [hsums _, hsums _, hsums _, hsumu, ← powersetCard_eq_filter] at H
  refine H.trans ?_
  rw [show (32 * (N : ℝ)^(-(1/2 : ℝ)) + 34 * s^(k+1) + 34 / ((l-1 : ℕ) : ℝ)) *
      Real.exp 1 = (32 * (N : ℝ)^(-(1/2 : ℝ))) * Real.exp 1 +
        34 * (s^(k+1) * Real.exp 1) + (34 / ((l-1 : ℕ) : ℝ)) * Real.exp 1 by ring]
  have h1 := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 32 * (N : ℝ)^(-(1/2 : ℝ)) by positivity)
  have h2' := mul_le_mul_of_nonneg_left hhi (show 0 ≤ (34 : ℝ) by norm_num)
  have h3' := mul_le_mul_of_nonneg_left htotal (show 0 ≤ (34 / ((l-1 : ℕ) : ℝ)) by positivity)
  linarith only [h1,h2',h3']

end SignedRamanujan

open Finset

def symmetricMass {α : Type*} (B : Finset α) (w : α → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ B.powersetCard k, ∏ p ∈ S, w p

theorem symmetricMass_nonneg {α : Type*} {B : Finset α} {w : α → ℝ}
    (h : ∀ p ∈ B, 0 ≤ w p) (k : ℕ) : 0 ≤ symmetricMass B w k := by
  apply sum_nonneg
  intro S hS
  exact prod_nonneg (fun p hp => h p ((mem_powersetCard.mp hS).1 hp))

theorem symmetricMass_recurrence {α : Type*} [DecidableEq α]
    (B : Finset α) (w : α → ℝ) (k : ℕ) :
    (∑ S ∈ B.powersetCard k, (∏ p ∈ S, w p) * (∑ p ∈ B \ S, w p)) =
      ((k + 1 : ℕ) : ℝ) * symmetricMass B w (k + 1) := by
  classical
  let L : Finset (Sigma fun _ : Finset α => α) :=
    (B.powersetCard k).sigma (fun S => B \ S)
  let R : Finset (Sigma fun _ : Finset α => α) :=
    (B.powersetCard (k+1)).sigma id
  let addOne : (Sigma fun _ : Finset α => α) → (Sigma fun _ : Finset α => α) :=
    fun x => ⟨insert x.2 x.1, x.2⟩
  let dropOne : (Sigma fun _ : Finset α => α) → (Sigma fun _ : Finset α => α) :=
    fun x => ⟨x.1.erase x.2, x.2⟩
  have hsum : (∑ x ∈ L, (∏ p ∈ x.1, w p) * w x.2) =
      ∑ x ∈ R, ∏ p ∈ x.1, w p := by
    apply sum_nbij' addOne dropOne
    · rintro ⟨S,p⟩ h
      have hs := mem_sigma.mp h
      have hS := mem_powersetCard.mp hs.1
      have hp := mem_sdiff.mp hs.2
      apply mem_sigma.mpr
      exact ⟨mem_powersetCard.mpr
        ⟨insert_subset hp.1 hS.1, by rw [card_insert_of_notMem hp.2, hS.2]⟩,
        mem_insert_self p S⟩
    · rintro ⟨S,p⟩ h
      have hs := mem_sigma.mp h
      have hS := mem_powersetCard.mp hs.1
      apply mem_sigma.mpr
      have hp : p ∈ S := hs.2
      have hc : S.card = k+1 := hS.2
      exact ⟨mem_powersetCard.mpr
        ⟨(erase_subset p S).trans hS.1, by change (S.erase p).card = k; rw [card_erase_of_mem hp,hc,Nat.add_sub_cancel]⟩,
        mem_sdiff.mpr ⟨hS.1 hp,notMem_erase p S⟩⟩
    · rintro ⟨S,p⟩ h
      have hp := (mem_sdiff.mp (mem_sigma.mp h).2).2
      simp [addOne, dropOne, erase_insert hp]
    · rintro ⟨S,p⟩ h
      have hp : p ∈ S := (mem_sigma.mp h).2
      simp [addOne, dropOne, hp]
    · rintro ⟨S,p⟩ h
      have hp := (mem_sdiff.mp (mem_sigma.mp h).2).2
      simp [addOne, prod_insert hp, mul_comm]
  simp only [L, R, sum_sigma, id_eq, ← mul_sum] at hsum
  unfold symmetricMass
  rw [mul_sum]
  refine hsum.trans (sum_congr rfl ?_)
  intro S hS
  rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hS).2]

theorem symmetricMass_recurrence_bounds {α : Type*} [DecidableEq α]
    (B : Finset α) (w : α → ℝ) (k : ℕ) (m : ℝ)
    (hw : ∀ p ∈ B, 0 ≤ w p ∧ w p ≤ m) :
    let s := ∑ p ∈ B, w p
    (s - k*m) * symmetricMass B w k ≤
       ((k+1 : ℕ) : ℝ) * symmetricMass B w (k+1) ∧
    ((k+1 : ℕ) : ℝ) * symmetricMass B w (k+1) ≤ s * symmetricMass B w k := by
  dsimp only
  rw [← symmetricMass_recurrence]
  unfold symmetricMass
  rw [mul_sum, mul_sum]
  constructor
  · apply sum_le_sum
    intro S hS
    have hs := mem_powersetCard.mp hS
    rw [mul_comm (∑ p ∈ B, w p - (k : ℝ) * m)]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p hp => (hw p (hs.1 hp)).1)
    have h := sum_sdiff (f := w) hs.1
    have hu : (∑ p ∈ S, w p) ≤ (k : ℝ) * m := by
      calc
        _ ≤ ∑ _p ∈ S, m := sum_le_sum fun p hp => (hw p (hs.1 hp)).2
        _ = _ := by simp [hs.2, nsmul_eq_mul]
    linarith only [h,hu]
  · apply sum_le_sum
    intro S hS
    have hs := mem_powersetCard.mp hS
    rw [mul_comm (∑ p ∈ B, w p)]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p hp => (hw p (hs.1 hp)).1)
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p hp _ => (hw p hp).1)

open Filter
open scoped Topology

theorem factorial_symmetricMass_tendsto_one {α β : Type*} [DecidableEq α]
    (l : Filter β) (B : β → Finset α) (w : β → α → ℝ) (m : β → ℝ)
    (hw : ∀ᶠ x in l, ∀ p ∈ B x, 0 ≤ w x p ∧ w x p ≤ m x)
    (hs : ∀ᶠ x in l, ∑ p ∈ B x, w x p = 1)
    (hm : Tendsto m l (𝓝 0)) (k : ℕ) :
    Tendsto (fun x => (k.factorial : ℝ) * symmetricMass (B x) (w x) k) l (𝓝 1) := by
  induction k with
  | zero => simpa [symmetricMass] using (tendsto_const_nhds : Tendsto (fun _ : β => (1 : ℝ)) l (𝓝 1))
  | succ k ih =>
    have hlow : Tendsto (fun x =>
        (1 - (k : ℝ) * m x) * ((k.factorial : ℝ) * symmetricMass (B x) (w x) k))
        l (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul hm)).mul ih
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow ih
    · filter_upwards [hw, hs] with x hwx hsx
      have h := (symmetricMass_recurrence_bounds (B x) (w x) k (m x) hwx).1
      rw [hsx] at h
      have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (k.factorial : ℝ) by positivity)
      rw [Nat.factorial_succ, Nat.cast_mul]
      simpa only [mul_left_comm, mul_assoc] using h'
    · filter_upwards [hw, hs] with x hwx hsx
      have h := (symmetricMass_recurrence_bounds (B x) (w x) k (m x) hwx).2
      rw [hsx] at h
      have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (k.factorial : ℝ) by positivity)
      rw [Nat.factorial_succ, Nat.cast_mul]
      simpa only [one_mul, mul_left_comm, mul_assoc] using h'

theorem normalized_symmetricMass {α : Type*} (B : Finset α) (w : α → ℝ)
    (s : ℝ) (k : ℕ) :
    symmetricMass B (fun p => w p / s) k = symmetricMass B w k / s ^ k := by
  unfold symmetricMass
  rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro S hS
  rw [prod_div_distrib, prod_const, (mem_powersetCard.mp hS).2, div_eq_mul_inv]

theorem factorial_symmetricMass_ratio_tendsto_one {α β : Type*} [DecidableEq α]
    (l : Filter β) (B : β → Finset α) (w : β → α → ℝ) (m : β → ℝ)
    (hw : ∀ᶠ x in l, ∀ p ∈ B x, 0 ≤ w x p ∧ w x p ≤ m x)
    (hs : ∀ᶠ x in l, 0 < ∑ p ∈ B x, w x p)
    (hm : Tendsto (fun x => m x / ∑ p ∈ B x, w x p) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun x =>
       (k.factorial : ℝ) * symmetricMass (B x) (w x) k / (∑ p ∈ B x, w x p) ^ k)
         l (𝓝 1) := by
  let s := fun x => ∑ p ∈ B x, w x p
  have hnorm : ∀ᶠ x in l, ∀ p ∈ B x, 0 ≤ w x p / s x ∧ w x p / s x ≤ m x / s x := by
    filter_upwards [hw, hs] with x hwx hx p hp
    exact ⟨div_nonneg (hwx p hp).1 hx.le, div_le_div_of_nonneg_right (hwx p hp).2 hx.le⟩
  have ht : ∀ᶠ x in l, ∑ p ∈ B x, w x p / s x = 1 := by
    filter_upwards [hs] with x hx
    simp only [div_eq_mul_inv, ← sum_mul]
    exact div_self hx.ne'
  simpa only [normalized_symmetricMass, mul_div_assoc, s] using
    factorial_symmetricMass_tendsto_one l B (fun x p => w x p / s x)
      (fun x => m x / s x) hnorm ht hm k

theorem factorial_symmetricMass_le_pow {α : Type*} [DecidableEq α]
    (B : Finset α) (w : α → ℝ) (h : ∀ p ∈ B, 0 ≤ w p) (k : ℕ) :
    (k.factorial : ℝ) * symmetricMass B w k ≤ (∑ p ∈ B, w p) ^ k := by
  let s := ∑ p ∈ B, w p
  have hs : 0 ≤ s := sum_nonneg h
  have hw : ∀ p ∈ B, 0 ≤ w p ∧ w p ≤ s :=
    fun p hp => ⟨h p hp, single_le_sum h hp⟩
  induction k with
  | zero => simp [symmetricMass]
  | succ k ih =>
    have hr := (symmetricMass_recurrence_bounds B w k s hw).2
    change ((k+1 : ℕ) : ℝ) * symmetricMass B w (k+1) ≤ s * symmetricMass B w k at hr
    have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ (k.factorial : ℝ) by positivity)
    change (k.factorial : ℝ) * symmetricMass B w k ≤ s^k at ih
    have hh := mul_le_mul_of_nonneg_left ih hs
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    exact (by simpa only [mul_left_comm, mul_assoc] using hr' :
      ((k+1 : ℕ) : ℝ) * (k.factorial : ℝ) * symmetricMass B w (k+1)
        ≤ s * ((k.factorial : ℝ) * symmetricMass B w k)).trans hh

open Filter
open scoped Topology

namespace CofactorDensity

theorem scaled_count (c : ℝ) (hc : 0 < c) :
  Tendsto (fun x : ℝ => (Nat.primeCounting ⌊c*x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 c) := by
  have hcx : Tendsto (fun x : ℝ => c*x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).2 tendsto_id
  have h1 := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop
    (q := 1) (a := 0) (by simp)).comp hcx
  have hp : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊c*x⌋₊ : ℝ)*Real.log (c*x)/(c*x))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Nat.modEq_one, and_true, Nat.totient_one,
      Nat.cast_one, inv_one, ← Nat.primesLE_eq_filter_Ioc_zero, Nat.primesLE_card_eq_primeCounting] using h1
  have hz : Tendsto (fun x : ℝ => Real.log c / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hi : Tendsto (fun x : ℝ => (1 + Real.log c / Real.log x)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add hz : Tendsto _ _ (𝓝 ((1 : ℝ) + 0))).inv₀ (by norm_num)
  have hm := (hp.mul hi).const_mul c
  simp only [mul_one] at hm
  apply hm.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), hcx.eventually_gt_atTop 1] with x hx hcx'
  have hxlog := Real.log_pos hx
  have hcxlog := Real.log_pos hcx'
  have hxpos : 0 < x := by linarith
  have heq : Real.log (c*x) = Real.log c + Real.log x :=
    Real.log_mul hc.ne' hxpos.ne'
  have hex : 1 + Real.log c / Real.log x ≠ 0 := by
    intro hbad
    have h := (add_div (Real.log x) (Real.log c) (Real.log x)).trans
      (by rw [div_self hxlog.ne'])
    have hzero : (Real.log x + Real.log c) / Real.log x = 0 := h.trans hbad
    simp [div_eq_zero_iff, hxlog.ne'] at hzero
    rw [heq, add_comm, hzero] at hcxlog
    exact (lt_irrefl _ hcxlog)
  rw [heq]
  have hsum : Real.log c + Real.log x ≠ 0 := heq ▸ hcxlog.ne'
  field_simp [hc.ne', hxpos.ne', hxlog.ne', hex, hsum]
  ring_nf
  rw [← add_mul, ← mul_add, mul_assoc, mul_inv_cancel₀ hsum, mul_one]

theorem count_interval (u v : ℕ) (huv : u ≤ v) :
    (((Finset.Ioc u v).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting v : ℝ) - (Nat.primeCounting u : ℝ) := by
  have hsub : u.primesLE ⊆ v.primesLE := by
    intro n hn
    simp only [Nat.primesLE_eq_filter_Ioc_zero, Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    exact ⟨⟨hn.1.1, hn.1.2.trans huv⟩, hn.2⟩
  have h : v.primesLE \ u.primesLE = (Finset.Ioc u v).filter Nat.Prime := by
    ext n
    simp only [Nat.primesLE_eq_filter_Ioc_zero, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hn, hv⟩, hp⟩
      exact ⟨⟨lt_of_not_ge (fun hu => hp ⟨⟨hn.1, hu⟩, hv⟩), hn.2⟩, hv⟩
    · rintro ⟨⟨hu, hv⟩, hp⟩
      exact ⟨⟨⟨(Nat.zero_le u).trans_lt hu, hv⟩, hp⟩,
         fun hh => (not_le_of_gt hu) hh.1.2⟩
  have hh := Finset.card_sdiff_add_card_eq_card hsub
  rw [h, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hh
  exact eq_sub_of_add_eq (by exact_mod_cast hh)

theorem prime_cofactor_density (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    Tendsto (fun x : ℝ => (((Finset.Ioc ⌊a*x⌋₊ ⌊b*x⌋₊).filter Nat.Prime).card : ℝ) *
      Real.log x / x) atTop (𝓝 (b-a)) := by
  apply ((scaled_count b (ha.trans hab)).sub (scaled_count a ha)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hle : ⌊a*x⌋₊ ≤ ⌊b*x⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_right hab.le hx.le)
  rw [count_interval _ _ hle, sub_mul, sub_div]

theorem prime_cofactor_eventually_lower (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, (b-a)/2 * (x/Real.log x) <
      (((Finset.Ioc ⌊a*x⌋₊ ⌊b*x⌋₊).filter Nat.Prime).card : ℝ) := by
  have hhalf : (b-a)/2 < b-a := by linarith
  filter_upwards [(prime_cofactor_density a b ha hab).eventually (eventually_gt_nhds hhalf),
    eventually_gt_atTop (1 : ℝ)] with x h hx
  have hlog := Real.log_pos hx
  have hxpos : 0 < x := by linarith
  have a1 := (lt_div_iff₀ hxpos).mp h
  have he : (b-a)/2 * (x/Real.log x) = ((b-a)/2 * x)/Real.log x := by ring
  rw [he]
  exact (div_lt_iff₀ hlog).mpr a1

theorem prime_cofactor_of_sparse_multiplier (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (M : ℝ → ℝ) (hM : ∀ᶠ x : ℝ in atTop, 1 ≤ M x ∧ M x ≤ Real.sqrt x) :
    ∀ᶠ x : ℝ in atTop, (b-a)/2 * ((x/M x)/Real.log x) <
      (((Finset.Ioc ⌊a*(x/M x)⌋₊ ⌊b*(x/M x)⌋₊).filter Nat.Prime).card : ℝ) := by
  have hT : Tendsto (fun x : ℝ => x/M x) atTop atTop := by
    refine Filter.tendsto_atTop_mono' _ ?_ Real.tendsto_sqrt_atTop
    filter_upwards [hM, eventually_gt_atTop (0 : ℝ)] with x hm hx
    have hs := Real.sqrt_nonneg x
    apply (le_div_iff₀ (by linarith [hm.1] : 0 < M x)).mpr
    calc
      Real.sqrt x * M x ≤ Real.sqrt x * Real.sqrt x :=
        mul_le_mul_of_nonneg_left hm.2 hs
      _ = x := Real.mul_self_sqrt hx.le
  filter_upwards [hT.eventually (prime_cofactor_eventually_lower a b ha hab),
    hT.eventually_gt_atTop (1 : ℝ), hM, eventually_gt_atTop (1 : ℝ)] with x hc hy hm hx
  have hxpos : 0 < x := by linarith
  have hypos : 0 < x/M x := by linarith
  have hylog := Real.log_pos hy
  have hlog := Real.log_le_log hypos (div_le_self hxpos.le hm.1)
  apply lt_of_le_of_lt _ hc
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hypos.le hylog hlog) (by linarith)

noncomputable def primeBlock (a b : ℝ) (x : ℝ) (drop : ℕ) : Finset ℕ :=
  ((Finset.Ioc ⌊a*x⌋₊ ⌊b*x⌋₊).filter Nat.Prime).erase drop

noncomputable def recipWeight (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

theorem prime_block_count_bounds (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, ∀ drop : ℕ,
      (b-a)/4 ≤ ((primeBlock a b x drop).card : ℝ) * (Real.log x/x) ∧
      ((primeBlock a b x drop).card : ℝ) * (Real.log x/x) ≤ 2*(b-a) := by
  have h1 : (b-a)/2 < b-a := by linarith
  have h2 : b-a < 2*(b-a) := by linarith
  have h3 : (0 : ℝ) < (b-a)/4 := by linarith
  have ht : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hd := prime_cofactor_density a b ha hab
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    hd.eventually (eventually_gt_nhds h1), hd.eventually (eventually_lt_nhds h2),
    ht.eventually (eventually_lt_nhds h3)] with x hx hl hu hsmall drop
  have hx0 : 0 < x := by linarith
  have hq : 0 ≤ Real.log x / x := div_nonneg (Real.log_pos hx).le hx0.le
  let S := (Finset.Ioc ⌊a*x⌋₊ ⌊b*x⌋₊).filter Nat.Prime
  have hupper : (S.erase drop).card ≤ S.card := Finset.card_erase_le
  have hlower : S.card ≤ (S.erase drop).card + 1 := by
    by_cases hm : drop ∈ S
    · exact (Finset.card_erase_add_one hm).ge
    · simp [Finset.erase_eq_of_notMem hm]
  have hupper' : ((S.erase drop).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hupper
  have hlower' : (S.card : ℝ) ≤ ((S.erase drop).card : ℝ) + 1 := by exact_mod_cast hlower
  have hU := mul_le_mul_of_nonneg_right hupper' hq
  have hL := mul_le_mul_of_nonneg_right hlower' hq
  change (b-a)/2 < (S.card : ℝ) * Real.log x / x at hl
  change (S.card : ℝ) * Real.log x / x < 2*(b-a) at hu
  rw [mul_div_assoc] at hl hu
  rw [add_mul, one_mul] at hL
  change (b-a)/4 ≤ ((S.erase drop).card : ℝ) * (Real.log x/x) ∧
      ((S.erase drop).card : ℝ) * (Real.log x/x) ≤ 2*(b-a)
  constructor <;> linarith

theorem prime_block_weight_bounds (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, ∀ drop : ℕ, ∀ p ∈ primeBlock a b x drop,
      1/(b*x) ≤ recipWeight p ∧ recipWeight p ≤ 1/((a/2)*x) := by
  have ha' : 0 < a/2 := by linarith
  have hb : 0 < b := ha.trans hab
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_gt_atTop (1/(a/2))] with x hx hxA drop p hp
  have hx0 : 0 < x := by linarith
  have hax : 0 ≤ a*x := mul_nonneg ha.le hx0.le
  have hbx : 0 ≤ b*x := mul_nonneg hb.le hx0.le
  have hp' := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1
  have hpa : a*x < (p : ℝ) := (Nat.floor_lt hax).1 hp'.1
  have hpb : (p : ℝ) ≤ b*x := (Nat.cast_le.mpr hp'.2).trans (Nat.floor_le hbx)
  have h1 : 1 < (a/2)*x := by
    have hh := (div_lt_iff₀ ha').mp hxA
    simpa only [mul_comm] using hh
  have hp1 : 0 < (p : ℝ)-1 := by linarith
  exact ⟨one_div_le_one_div_of_le hp1 (by linarith),
    one_div_le_one_div_of_le (mul_pos ha' hx0) (by linarith)⟩

theorem prime_block_reciprocal_mass (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, ∀ drop : ℕ,
      (b-a)/(4*b) ≤ (∑ p ∈ primeBlock a b x drop, recipWeight p) * Real.log x ∧
      (∑ p ∈ primeBlock a b x drop, recipWeight p) * Real.log x ≤ 4*(b-a)/a := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), prime_block_count_bounds a b ha hab,
    prime_block_weight_bounds a b ha hab] with x hx hc hw drop
  have hlog := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  let B := primeBlock a b x drop
  have h1 : (B.card : ℝ) * (1/(b*x)) ≤ ∑ p ∈ B, recipWeight p := calc
    _ = ∑ p ∈ B, 1/(b*x) := by simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum (fun p hp => (hw drop p hp).1)
  have h2 : (∑ p ∈ B, recipWeight p) ≤ (B.card : ℝ) * (1/((a/2)*x)) := calc
    _ ≤ ∑ p ∈ B, 1/((a/2)*x) := Finset.sum_le_sum (fun p hp => (hw drop p hp).2)
    _ = _ := by simp [nsmul_eq_mul]
  have hb : 0 < b := ha.trans hab
  have hl := mul_le_mul_of_nonneg_right h1 hlog.le
  have hu := mul_le_mul_of_nonneg_right h2 hlog.le
  specialize hc drop
  change (b-a)/4 ≤ (B.card : ℝ)*(Real.log x/x) ∧
    (B.card : ℝ)*(Real.log x/x) ≤ 2*(b-a) at hc
  have hl' : (B.card : ℝ)*(Real.log x/x) =
      ((B.card : ℝ)*(1/(b*x))*Real.log x)*b := by field_simp [hb.ne', hx0.ne']
  have hu' : (B.card : ℝ)*(Real.log x/x) =
      ((B.card : ℝ)*(1/((a/2)*x))*Real.log x)*(a/2) := by
    field_simp [ha.ne', hx0.ne']
  constructor
  · have hh := hc.1
    rw [hl'] at hh
    apply (div_le_iff₀ (show 0 < 4*b by positivity)).mpr
    nlinarith only [hh, mul_le_mul_of_nonneg_right hl hb.le]
  · have hh := hc.2
    rw [hu'] at hh
    apply (le_div_iff₀ ha).mpr
    nlinarith only [hh, mul_le_mul_of_nonneg_right hu (show 0 ≤ a/2 by positivity)]

theorem prime_block_reciprocal_ratio (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (drop : ℝ → ℕ) :
    Tendsto (fun x : ℝ => (1/((a/2)*x)) / (∑ p ∈ primeBlock a b x (drop x), recipWeight p))
      atTop (𝓝 0) := by
  let c := (b-a)/(4*b)
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := div_pos (sub_pos.mpr hab) (by linarith)
  let C := 1/((a/2)*c)
  have hq : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hu : Tendsto (fun x : ℝ => C*(Real.log x / x)) atTop (𝓝 0) := by
    simpa using hq.const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop (1 : ℝ), prime_block_reciprocal_mass a b ha hab] with x hx hw
    have hx0 : 0 < x := by linarith
    have hlog := Real.log_pos hx
    have hm := (hw (drop x)).1
    have hs : 0 < (∑ p ∈ primeBlock a b x (drop x), recipWeight p) := by
      have h := (div_le_iff₀ hlog).2 hm
      exact (div_pos hc hlog).trans_le h
    exact div_nonneg (one_div_nonneg.mpr (by positivity)) hs.le
  · filter_upwards [eventually_gt_atTop (1 : ℝ), prime_block_reciprocal_mass a b ha hab] with x hx hw
    have hx0 : 0 < x := by linarith
    have hlog := Real.log_pos hx
    have hm := (hw (drop x)).1
    have h : c/Real.log x ≤ (∑ p ∈ primeBlock a b x (drop x), recipWeight p) :=
      (div_le_iff₀ hlog).2 hm
    have hcl := div_pos hc hlog
    calc
      _ ≤ (1/((a/2)*x)) / (c/Real.log x) :=
        div_le_div_of_nonneg_left (by positivity) hcl h
      _ = _ := by dsimp [C]; field_simp [ha.ne', hx0.ne', hlog.ne', hc.ne']

theorem factorial_prime_block_symmetric_mass (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (drop : ℝ → ℕ) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      ((b-a)/(4*b))^k / 2 ≤
          (k.factorial : ℝ) * symmetricMass (primeBlock a b x (drop x)) recipWeight k *
            (Real.log x)^k ∧
      (k.factorial : ℝ) * symmetricMass (primeBlock a b x (drop x)) recipWeight k *
            (Real.log x)^k ≤ (4*(b-a)/a)^k := by
  let B := fun x => primeBlock a b x (drop x)
  let s := fun x => ∑ p ∈ B x, recipWeight p
  have hb : 0 < b := ha.trans hab
  let c := (b-a)/(4*b)
  let C := 4*(b-a)/a
  have hc : 0 < c := div_pos (sub_pos.mpr hab) (show 0 < 4*b by linarith)
  have hw : ∀ᶠ x : ℝ in atTop, ∀ p ∈ B x, 0 ≤ recipWeight p ∧
      recipWeight p ≤ 1/((a/2)*x) := by
    filter_upwards [prime_block_weight_bounds a b ha hab, eventually_gt_atTop (1 : ℝ)] with x hx h1 p hp
    have hx0 : 0 < x := by linarith
    exact ⟨(one_div_nonneg.mpr (show 0 ≤ b*x by positivity)).trans (hx (drop x) p hp).1,
      (hx (drop x) p hp).2⟩
  have hm : ∀ᶠ x : ℝ in atTop, c ≤ s x * Real.log x ∧ s x * Real.log x ≤ C := by
    filter_upwards [prime_block_reciprocal_mass a b ha hab] with x hx
    exact hx (drop x)
  have hs : ∀ᶠ x : ℝ in atTop, 0 < s x := by
    filter_upwards [hm, eventually_gt_atTop (1 : ℝ)] with x hx h1
    have hlog := Real.log_pos h1
    exact (div_pos hc hlog).trans_le ((div_le_iff₀ hlog).mpr hx.1)
  have hT := factorial_symmetricMass_ratio_tendsto_one atTop B (fun _ => recipWeight)
    (fun x => 1/((a/2)*x)) hw hs (prime_block_reciprocal_ratio a b ha hab drop) k
  filter_upwards [hw, hm, hs, eventually_gt_atTop (1 : ℝ), hT.eventually
    (eventually_gt_nhds (show (1:ℝ)/2 < 1 by norm_num))] with x hxw hxm hxs hx1 hxT
  have hlog := Real.log_pos hx1
  have hsl : 0 ≤ s x * Real.log x := mul_nonneg hxs.le hlog.le
  have hden : 0 < (s x)^k := pow_pos hxs k
  have hlow := (lt_div_iff₀ hden).mp hxT
  have hu := factorial_symmetricMass_le_pow (B x) recipWeight (fun p hp => (hxw p hp).1) k
  have hpow₁ := pow_le_pow_left₀ hc.le hxm.1 k
  have hpow₂ := pow_le_pow_left₀ hsl hxm.2 k
  rw [mul_pow] at hpow₁ hpow₂
  constructor
  · calc
      c^k / 2 ≤ ((s x)^k * (Real.log x)^k)/2 :=
        div_le_div_of_nonneg_right hpow₁ (by norm_num)
      _ = (1/2 * (s x)^k) * (Real.log x)^k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlow.le (pow_nonneg hlog.le k)
  · exact (mul_le_mul_of_nonneg_right hu (pow_nonneg hlog.le k)).trans hpow₂

theorem eventually_forall_of_choice {α β : Type*} [Inhabited β] (l : Filter α) (P : α → β → Prop)
    (h : ∀ f : α → β, ∀ᶠ x in l, P x (f x)) :
    ∀ᶠ x in l, ∀ y, P x y := by
  classical
  let bad : α → β := fun x => if hk : ∃ y, ¬ P x y then Classical.choose hk else default
  filter_upwards [h bad] with x hx y
  by_contra hy
  have he : ∃ z, ¬ P x z := ⟨y, hy⟩
  exact Classical.choose_spec he (by simpa [bad, dif_pos he] using hx)

theorem factorial_prime_block_symmetric_mass_uniform (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ drop : ℕ,
      ((b-a)/(4*b))^k / 2 ≤
          (k.factorial : ℝ) * symmetricMass (primeBlock a b x drop) recipWeight k *
            (Real.log x)^k ∧
      (k.factorial : ℝ) * symmetricMass (primeBlock a b x drop) recipWeight k *
            (Real.log x)^k ≤ (4*(b-a)/a)^k := by
  apply eventually_forall_of_choice
  intro drop
  exact factorial_prime_block_symmetric_mass a b ha hab drop k

theorem prime_cofactor_budget (a b θ : ℝ) (ha : 0 < a) (hab : a < b)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (M : ℝ → ℝ)
    (hM : ∀ᶠ x : ℝ in atTop, 1 ≤ M x ∧ M x ≤ Real.exp (Real.log x ^ θ / 4)) :
    ∀ᶠ x : ℝ in atTop, x / Real.exp (Real.log x ^ θ / 2) <
      (((Finset.Ioc ⌊a*(x/M x)⌋₊ ⌊b*(x/M x)⌋₊).filter Nat.Prime).card : ℝ) := by
  have hsparse : ∀ᶠ x : ℝ in atTop, 1 ≤ M x ∧ M x ≤ Real.sqrt x := by
    filter_upwards [hM, Real.tendsto_log_atTop.eventually_ge_atTop 1,
        eventually_gt_atTop (0 : ℝ)] with x hm hxL hx
    refine ⟨hm.1, hm.2.trans ?_⟩
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
    apply Real.exp_le_exp.mpr
    have hle : Real.log x ^ θ ≤ Real.log x := by
      simpa using Real.rpow_le_rpow_of_exponent_le hxL hθ₁
    linarith
  have hT : Tendsto (fun x : ℝ => Real.exp (Real.log x ^ θ / 4) / Real.log x) atTop atTop := by
    have hpow := (tendsto_rpow_atTop hθ).comp Real.tendsto_log_atTop
    refine ((tendsto_exp_mul_div_rpow_atTop θ⁻¹ (1/4) (by norm_num)).comp hpow).congr' ?_
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 0] with x hx
    change Real.exp (1/4 * Real.log x ^ θ) / (Real.log x ^ θ) ^ θ⁻¹ = _
    rw [← Real.rpow_mul hx, mul_inv_cancel₀ hθ.ne', Real.rpow_one]
    congr 2
    ring
  have hC : 0 < (b-a)/2 := by linarith
  filter_upwards [prime_cofactor_of_sparse_multiplier a b ha hab M hsparse, hM,
      Real.tendsto_log_atTop.eventually_gt_atTop 0, hT.eventually_gt_atTop ((b-a)/2)⁻¹,
      eventually_gt_atTop (0 : ℝ)] with x hcount hm hxL hg hx
  let z := Real.exp (Real.log x ^ θ / 4)
  have hz : 0 < z := Real.exp_pos _
  have hmpos : 0 < M x := by linarith [hm.1]
  have hg' : ((b-a)/2)⁻¹ * Real.log x < z := (lt_div_iff₀ hxL).mp hg
  have hl : Real.log x < ((b-a)/2)*z := by
    have ht := mul_lt_mul_of_pos_left hg' hC
    rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at ht
  have hmul : M x * Real.log x < ((b-a)/2) * (z*z) := by
    calc
      _ ≤ z * Real.log x := mul_le_mul_of_nonneg_right hm.2 hxL.le
      _ < z * (((b-a)/2)*z) := mul_lt_mul_of_pos_left hl hz
      _ = _ := by ring
  have he : Real.exp (Real.log x ^ θ / 2) = z*z := by
    dsimp [z]
    rw [← Real.exp_add]
    congr 1
    ring
  apply lt_of_lt_of_le _ hcount.le
  rw [he, div_div, ← mul_div_assoc]
  apply (div_lt_div_iff₀ (mul_pos hz hz) (mul_pos hmpos hxL)).mpr
  convert (mul_lt_mul_of_pos_left hmul hx) using 1 <;> ring

theorem prime_product_log_bound (P : Finset ℕ) (Y : ℝ) (hY : 0 ≤ Y)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ Y) :
    Real.log (∏ p ∈ P, (p : ℝ)) ≤ Real.log 4 * Y := by
  have hsub : P ⊆ (Finset.Ioc 0 ⌊Y⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp', hpY⟩ := hP p hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hp'.pos, (Nat.le_floor_iff hY).mpr hpY⟩, hp'⟩
  rw [Real.log_prod (fun p hp => by exact_mod_cast (hP p hp).1.ne_zero)]
  apply le_trans _ (Chebyshev.theta_le_log4_mul_x hY)
  unfold Chebyshev.theta
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
    Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))

theorem prime_block_cofactor_budget (a b α θ C : ℝ) (ha : 0 < a) (hab : a < b)
    (hαθ : α < θ) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hC : 0 < C)
    (P : ℝ → Finset ℕ)
    (hP : ∀ᶠ x : ℝ in atTop, ∀ p ∈ P x, p.Prime ∧ (p : ℝ) ≤ C * Real.log x ^ α) :
    let M := fun x : ℝ => ∏ p ∈ P x, (p : ℝ)
    ∀ᶠ x : ℝ in atTop, x / Real.exp (Real.log x ^ θ / 2) <
      (((Finset.Ioc ⌊a*(x/M x)⌋₊ ⌊b*(x/M x)⌋₊).filter Nat.Prime).card : ℝ) := by
  dsimp
  apply prime_cofactor_budget a b θ ha hab hθ hθ₁
  have hconst : 0 < Real.log 4 * C := mul_pos (Real.log_pos (by norm_num)) hC
  have hlim := (tendsto_rpow_neg_atTop (sub_pos.mpr hαθ)).comp Real.tendsto_log_atTop
  filter_upwards [hP, Real.tendsto_log_atTop.eventually_gt_atTop 0,
      hlim.eventually (eventually_lt_nhds (show (0:ℝ) < (4 * (Real.log 4 * C))⁻¹ by positivity))]
      with x hxP hxL hratio
  have hprod : 1 ≤ ∏ p ∈ P x, (p : ℝ) :=
    Finset.one_le_prod₀ (fun p hp => by exact_mod_cast (hxP p hp).1.one_le)
  refine ⟨hprod, ?_⟩
  have hlog := prime_product_log_bound (P x) (C * Real.log x ^ α)
    (mul_nonneg hC.le (Real.rpow_nonneg hxL.le _)) hxP
  change Real.log x ^ (-(θ-α)) < _ at hratio
  rw [show -(θ-α) = α-θ by ring, Real.rpow_sub hxL] at hratio
  have hratio' := (div_lt_iff₀ (Real.rpow_pos_of_pos hxL θ)).mp hratio
  apply (Real.log_le_iff_le_exp (by linarith)).mp
  apply hlog.trans
  have he :
      (Real.log 4 * C) * ((4 * (Real.log 4 * C))⁻¹ * Real.log x ^ θ) =
        Real.log x ^ θ / 4 := by
    field_simp [hconst.ne']
  calc
    Real.log 4 * (C * Real.log x ^ α) = (Real.log 4 * C) * Real.log x ^ α := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hratio'.le hconst.le).trans_eq he

theorem target_family_card_and_range (X M : ℕ) (hM : 0 < M) :
    let F := (Finset.Ioc ⌊(9/20 : ℝ)*((X:ℝ)/M)⌋₊
      ⌊(11/20 : ℝ)*((X:ℝ)/M)⌋₊).filter Nat.Prime
    let G := F.image (fun p => 2*M*p)
    G.card = F.card ∧ ∀ n ∈ G, Even n ∧ 9*X ≤ 10*n ∧ 10*n ≤ 11*X := by
  dsimp
  constructor
  · apply Finset.card_image_of_injective
    intro x y h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  intro n hn
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hx : (0:ℝ) ≤ (X:ℝ)/M := div_nonneg (Nat.cast_nonneg _) hMr.le
  have ha : (0:ℝ) ≤ (9/20 : ℝ)*((X:ℝ)/M) := by positivity
  have hb : (0:ℝ) ≤ (11/20 : ℝ)*((X:ℝ)/M) := by positivity
  have hp₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hp₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  have hl := (Nat.floor_lt ha).mp hp₁
  have hu := (Nat.le_floor_iff hb).mp hp₂
  have hl' : (9:ℝ)*X < (20:ℝ)*M*p := by
    have h := (div_lt_iff₀ hMr).mp (show ((9/20 : ℝ)*X)/M < p from by
      simpa only [mul_div_assoc] using hl)
    nlinarith only [h]
  have hu' : (20:ℝ)*M*p ≤ (11:ℝ)*X := by
    have h := (le_div_iff₀ hMr).mp (show (p:ℝ) ≤ ((11/20 : ℝ)*X)/M from by
      simpa only [mul_div_assoc] using hu)
    nlinarith only [h]
  refine ⟨⟨M*p, by ring⟩, ?_, ?_⟩
  · have h : (9:ℝ)*X ≤ (10:ℝ)*(2*M*p) := by linarith only [hl'.le]
    exact_mod_cast h
  · have h : (10:ℝ)*(2*M*p) ≤ (11:ℝ)*X := by linarith only [hu']
    exact_mod_cast h

end CofactorDensity

open Filter Asymptotics
open scoped Topology

namespace SignedRamanujan

theorem scaled_three_errors_vanish (k : ℕ) (C : ℝ) :
    Tendsto (fun y : ℝ =>
      (32 * y ^ (-(1/4 : ℝ)) + 34 * (C / Real.log y)^(k+1) + 34 / y) *
        Real.exp 1 * (Real.log y)^k) atTop (𝓝 0) := by
  have hp (s : ℝ) (hs : 0 < s) :
      Tendsto (fun x : ℝ => Real.log x ^ k / x ^ s) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).tendsto_div_nhds_zero
    simpa only [Real.rpow_natCast] using h
  have h1 := (hp (1/4) (by norm_num)).const_mul (32 : ℝ)
  have h3 : Tendsto (fun x : ℝ => 34 * (Real.log x ^ k / x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, mul_zero] using (hp 1 (by norm_num)).const_mul (34 : ℝ)
  have hi : Tendsto (fun x : ℝ => (34 * C^(k+1)) / Real.log x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (34 * C^(k+1))
  have ht := ((h1.add hi).add h3).const_mul (Real.exp 1)
  simp only [add_zero, mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hpow : x ^ (1/4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  rw [Real.rpow_neg hx0.le, div_pow, pow_succ (Real.log x) k]
  field_simp

end SignedRamanujan

open Filter
open scoped Topology

namespace SignedRamanujan

theorem negative_prime_block_tail_at_scale
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y : ℝ in atTop,
      ∀ (drop l Q N : ℕ),
        let B := CofactorDensity.primeBlock a b y drop
        2 ∉ B → 3 ∉ B → l ∉ B →
        l.Prime → l ≠ 2 → l ≠ 3 →
        y ≤ ((l-1 : ℕ) : ℝ) → y ^ (1/2 : ℝ) ≤ (N : ℝ) →
        (∀ S ∈ B.powerset, S.card < k → (2*(∏ p ∈ S,p))*N ≤ Q) →
        (∀ S ∈ B.powerset, S.card = k →
          2*(∏ p ∈ S,p) ≤ Q ∧ Q < 3*(∏ p ∈ S,p)) →
        (∑' q : {q : ℕ // Squarefree q ∧ Q < q},
          coeff (∏ p ∈ insert 2 (insert l B), p) q.val) ≤ -δ / (Real.log y)^k := by
  let c := (b-a)/(4*b)
  let C := 4*(b-a)/a
  let d := c^k / 2 / (k.factorial : ℝ)
  have hc : 0 < c := div_pos (sub_pos.mpr hab) (by linarith)
  have hC : 0 < C := div_pos (mul_pos (by norm_num) (sub_pos.mpr hab)) ha
  have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hd : 0 < d := div_pos (div_pos (pow_pos hc k) (by norm_num)) hfac
  refine ⟨d/4, by positivity, ?_⟩
  have hlogbig : ∀ᶠ y : ℝ in atTop, C < Real.log y :=
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop C)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlogbig,
    CofactorDensity.prime_block_reciprocal_mass a b ha hab,
    CofactorDensity.factorial_prime_block_symmetric_mass_uniform a b ha hab k,
    (scaled_three_errors_vanish k C).eventually (eventually_lt_nhds (show 0 < d/4 by positivity))]
      with y hy hlogbig hr hm he drop l Q N
  dsimp only
  intro h2 h3 hl hlp hl2 hl3 hly hNy hsmall hband
  let B := CofactorDensity.primeBlock a b y drop
  let w := CofactorDensity.recipWeight
  let s := ∑ p ∈ B, w p
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hlog : 0 < Real.log y := Real.log_pos hy
  have hN : 0 < N := by
    exact_mod_cast (Real.rpow_pos_of_pos hy0 (1/2 : ℝ)).trans_le hNy
  have hB : ∀ p ∈ B, p.Prime := by
    intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
  have hslo : c ≤ s * Real.log y := (hr drop).1
  have hshi : s * Real.log y ≤ C := (hr drop).2
  have hsb : s ≤ C / Real.log y := (le_div_iff₀ hlog).mpr hshi
  have hs0 : 0 < s := (div_pos hc hlog).trans_le ((div_le_iff₀ hlog).mpr hslo)
  have hs1 : s ≤ 1 := hsb.trans ((div_le_iff₀ hlog).mpr (by linarith))
  have hneg := cutoff_prime_block_quantitative B l Q k N hN hB h2 h3 hl hlp hl2 hl3
      hsmall hband ⟨hs0, hs1⟩
  have hw : d ≤ symmetricMass B w k * (Real.log y)^k := by
    apply (div_le_iff₀ hfac).mpr
    convert (hm drop).1 using 1
    ring
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hNr : (N : ℝ) ^ (-(1/2 : ℝ)) ≤ y ^ (-(1/4 : ℝ)) := by
    have hm' := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hy0 (1/2 : ℝ)) hNy
      (show -(1/2 : ℝ) ≤ 0 by norm_num)
    rw [← Real.rpow_mul hy0.le] at hm'
    convert hm' using 1 <;> norm_num
  have hl' : 34 / (((l-1 : ℕ) : ℝ)) ≤ 34 / y :=
    div_le_div_of_nonneg_left (by norm_num) hy0 hly
  have hsr := pow_le_pow_left₀ hs0.le hsb (k+1)
  have herr :
      (32 * (N : ℝ)^(-(1/2 : ℝ)) + 34 * s^(k+1) + 34 / ((l-1 : ℕ) : ℝ)) *
          Real.exp 1 * (Real.log y)^k ≤ d/4 := by
    apply le_trans _ he.le
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hlog.le k)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    linarith
  have hx := mul_le_mul_of_nonneg_right hneg (pow_nonneg hlog.le k)
  change _ ≤ ((-(1/2 : ℝ)) * symmetricMass B w k +
      (32 * (N : ℝ)^(-(1/2 : ℝ)) + 34 * s^(k+1) + 34 / ((l-1 : ℕ) : ℝ)) *
        Real.exp 1) * (Real.log y)^k at hx
  apply (le_div_iff₀ (pow_pos hlog k)).mpr
  rw [add_mul, mul_assoc] at hx
  linarith

end SignedRamanujan

open Filter
open scoped Topology

namespace SignedRamanujan

theorem prime_block_cutoff_geometry (b : ℝ) (hb : 1 < b) (k : ℕ)
    (hk : 0 < k) (hbpow : b^k ≤ (4/3 : ℝ)) :
    ∀ᶠ y : ℝ in atTop, ∀ (drop Q : ℕ),
      (Q : ℝ) = (8/3 : ℝ) * y^k →
      let B := CofactorDensity.primeBlock 1 b y drop
      let N := ⌈y^(1/2 : ℝ)⌉₊
      (∀ S ∈ B.powerset, S.card < k → (2*(∏ p ∈ S,p))*N ≤ Q) ∧
      (∀ S ∈ B.powerset, S.card = k →
        2*(∏ p ∈ S,p) ≤ Q ∧ Q < 3*(∏ p ∈ S,p)) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hs : ∀ᶠ y : ℝ in atTop, 2 < y ^ (1/2 : ℝ) :=
    (tendsto_rpow_atTop (show 0 < (1/2 : ℝ) by norm_num)).eventually (eventually_gt_atTop 2)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hs] with y hy hs drop Q hQ
  have hy0 : 0 < y := zero_lt_one.trans hy
  let B := CofactorDensity.primeBlock 1 b y drop
  let N := ⌈y^(1/2 : ℝ)⌉₊
  have hmem : ∀ p ∈ B, y ≤ (p : ℝ) ∧ (p : ℝ) ≤ b*y := by
    intro p hp
    have hh := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).1
    have hl : 1*y < (p : ℝ) := (Nat.floor_lt (by positivity)).mp hh.1
    have hu : (p : ℝ) ≤ b*y := (Nat.le_floor_iff (by positivity)).mp hh.2
    exact ⟨by simpa only [one_mul] using hl.le, hu⟩
  have hbound (S : Finset ℕ) (hS : S ∈ B.powerset) :
       y^S.card ≤ ((∏ p ∈ S,p : ℕ) : ℝ) ∧ ((∏ p ∈ S,p : ℕ) : ℝ) ≤ (b*y)^S.card := by
    have hsub := Finset.mem_powerset.mp hS
    rw [Nat.cast_prod, ← Finset.prod_const, ← Finset.prod_const]
    exact ⟨Finset.prod_le_prod₀ (fun _ _ => hy0.le) (fun p hp => (hmem p (hsub hp)).1),
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun p hp => (hmem p (hsub hp)).2)⟩
  have hN : (N : ℝ) ≤ y := by
    have hfloor := Nat.ceil_lt_add_one (Real.rpow_nonneg hy0.le (1/2 : ℝ))
    have hsq : (y ^ (1/2 : ℝ)) ^ (2:ℕ) = y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
      norm_num
    change (↑⌈y ^ (1/2 : ℝ)⌉₊ : ℝ) ≤ y
    nlinarith
  constructor
  · intro S hS hSk
    have hpr := (hbound S hS).2
    have hj : S.card + 1 ≤ k := hSk
    have hby : 1 ≤ b*y := by nlinarith
    have hpow : (b*y)^(S.card+1) ≤ (b*y)^k := pow_le_pow_right₀ hby hj
    have hyby : y ≤ b*y := by nlinarith
    have h1 := mul_le_mul hpr (hN.trans hyby) (Nat.cast_nonneg N) (pow_nonneg (by positivity) _)
    rw [← pow_succ] at h1
    have hn := h1.trans hpow
    rw [mul_pow] at hn
    have hlast := mul_le_mul_of_nonneg_right hbpow (pow_nonneg hy0.le k)
    have hfinal : (2 : ℝ) * (↑(∏ p ∈ S,p : ℕ)) * (N : ℝ) ≤ Q := by rw [hQ]; linarith
    exact_mod_cast hfinal
  · intro S hS hSk
    have h := hbound S hS
    rw [hSk, mul_pow] at h
    have hlast := mul_le_mul_of_nonneg_right hbpow (pow_nonneg hy0.le k)
    have hpos := pow_pos hy0 k
    have h1 : (2 : ℝ) * (↑(∏ p ∈ S,p : ℕ)) ≤ Q := by rw [hQ]; linarith
    have h2 : (Q : ℝ) < 3 * (↑(∏ p ∈ S,p : ℕ)) := by rw [hQ]; linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end SignedRamanujan

open Filter
open scoped Topology

namespace SignedRamanujan

noncomputable def cutoffWindowCenter (k Q : ℕ) : ℝ :=
  ((3/8 : ℝ) * (Q : ℝ)) ^ (1/(k : ℝ))

theorem logarithmic_negative_tail_family (k : ℕ) (hk : 0 < k) :
    ∃ (b d : ℝ), 1 < b ∧ 0 < d ∧
    ∀ᶠ Q : ℕ in atTop, ∀ (drop l : ℕ),
      let y := cutoffWindowCenter k Q
      let B := CofactorDensity.primeBlock 1 b y drop
      l.Prime → (b+1)*y ≤ ((l-1 : ℕ) : ℝ) →
      (∑' q : {q : ℕ // Squarefree q ∧ Q < q},
        coeff (∏ p ∈ insert 2 (insert l B), p) q.val) ≤ -d / (Real.log y)^k := by
  let b := (5/4 : ℝ) ^ (1/(k : ℝ))
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hkr : 0 < 1/(k : ℝ) := one_div_pos.mpr hk0
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hkr
  have hbpow : b^k ≤ (4/3 : ℝ) := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 5/4)]
    rw [div_mul_cancel₀ 1 hk0.ne', Real.rpow_one]
    norm_num
  obtain ⟨d, hd, h⟩ := negative_prime_block_tail_at_scale 1 b one_pos hb k
  refine ⟨b, d, hb, hd, ?_⟩
  have hyT : Tendsto (cutoffWindowCenter k) atTop atTop :=
    (tendsto_rpow_atTop hkr).comp
      (((tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ) < 3/8)).mpr tendsto_id).comp
        tendsto_natCast_atTop_atTop)
  filter_upwards [hyT.eventually h, hyT.eventually (prime_block_cutoff_geometry b hb k hk hbpow),
    hyT.eventually (eventually_gt_atTop (3:ℝ))] with Q hQ hGeo hy drop l
  dsimp only
  intro hlp hl
  let y := cutoffWindowCenter k Q
  let B := CofactorDensity.primeBlock 1 b y drop
  have hy' : 3 < y := hy
  have hn0 : 0 ≤ (3/8 : ℝ) * (Q : ℝ) := by positivity
  have hyQ : (Q : ℝ) = (8/3 : ℝ) * y^k := by
    dsimp only [y, cutoffWindowCenter]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0, div_mul_cancel₀ 1 hk0.ne', Real.rpow_one]
    ring
  have hmem : ∀ p ∈ B, y < (p : ℝ) ∧ (p : ℝ) ≤ b*y := by
    intro p hp
    have hh := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).1
    exact ⟨by simpa only [one_mul] using (Nat.floor_lt (by positivity : 0 ≤ 1*y)).mp hh.1,
      (Nat.le_floor_iff (by positivity)).mp hh.2⟩
  have h2 : 2 ∉ B := by intro h; have := (hmem 2 h).1; norm_num at this; linarith
  have h3 : 3 ∉ B := by intro h; have := (hmem 3 h).1; norm_num at this; linarith
  have hl' : ((l-1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.sub_le l 1
  have hb1 : y ≤ b*y := by nlinarith
  have hll : b*y < (l : ℝ) := by linarith
  have hl2 : l ≠ 2 := by intro h; subst l; norm_num at hll; linarith
  have hl3 : l ≠ 3 := by intro h; subst l; norm_num at hll; linarith
  have hnB : l ∉ B := fun hm => (not_le_of_gt hll) (hmem l hm).2
  exact hQ drop l Q ⌈y^(1/2 : ℝ)⌉₊ h2 h3 hnB hlp hl2 hl3 (by linarith)
     (Nat.le_ceil _) (hGeo drop Q hyQ).1 (hGeo drop Q hyQ).2

end SignedRamanujan
