import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomBasic
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev

namespace OrdinaryPairInput
open Finset Filter AnalyticNumberTheory.PrimeDistribution

private theorem euler_sum (X t : ℝ) (n : ℕ) :
    (∑ d ∈ Icc 1 n, |G X t d| / d) ≤
      Real.exp (∑ p ∈ Nat.primesLE n, |Real.exp (-t * wt X p) - 1| / p) := by
  let D := (Icc 1 n).filter Squarefree
  let P := Nat.primesLE n
  let b (p : ℕ) := |Real.exp (-t * wt X p) - 1| / p
  have sq (d : ℕ) (hd : d ∈ D) : ∏ p ∈ d.primeFactors, p = d :=
    Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2
  have sub : D.image Nat.primeFactors ⊆ P.powerset := by
    intro A hA
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hA
    apply mem_powerset.mpr
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans
      (mem_Icc.mp (mem_filter.mp hd).1).2, h⟩
  have inj : Set.InjOn Nat.primeFactors (D : Set ℕ) := by
    intro a ha c hc he
    exact (sq a ha).symm.trans ((congrArg (fun A : Finset ℕ => ∏ p ∈ A, p) he).trans (sq c hc))
  have hb (p : ℕ) : 0 ≤ b p := by unfold b; positivity
  calc
    _ = ∑ d ∈ D, |G X t d| / d := by
      symm
      apply sum_subset (filter_subset _ _)
      intro d hd h
      have hs : ¬ Squarefree d := fun hsq => h (mem_filter.mpr ⟨hd, hsq⟩)
      simp [G, hs]
    _ = ∑ A ∈ D.image Nat.primeFactors, ∏ p ∈ A, b p := by
      rw [sum_image inj]
      refine sum_congr rfl fun d hd => ?_
      unfold b G
      rw [ite_eq_left (mem_filter.mp hd).2, abs_prod, prod_div_distrib, ← Nat.cast_prod, sq d hd]
    _ ≤ ∑ A ∈ P.powerset, ∏ p ∈ A, b p :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => prod_nonneg fun p _ => hb p
    _ = ∏ p ∈ P, (1 + b p) := (prod_one_add _).symm
    _ ≤ Real.exp (∑ p ∈ P, b p) := by
      rw [Real.exp_sum]
      exact prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (hb p))
        (fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _)

theorem G_mass (t : ℝ) (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
      ∑ d ∈ Finset.Icc 1 ⌊X^2⌋₊, |G X t d| / d ≤ C := by
  refine ⟨Real.exp (6*t), Real.exp_pos _, ?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop mertensOneBound)] with X hx hb
  have hl : 0 < Real.log X := mertensOneBound_pos.trans_le hb
  have hs : (∑ p ∈ Nat.primesLE ⌊X^2⌋₊, Real.log (p:ℝ) / p) ≤ 3*Real.log X := by
    have h := (abs_le.mp (abs_mertens_one_sub_log_le (x := X^2) (by nlinarith))).2
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  refine (euler_sum X t _).trans (Real.exp_le_exp.mpr ?_)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 2*t/Real.log X by positivity)).trans (le_of_eq (by field_simp; ring)))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hpr, hp⟩ := Nat.mem_primesLE.mp hp
  have hu : 0 ≤ u X p := div_nonneg
    (Real.log_nonneg (by exact_mod_cast hp.one_le)) hl.le
  have hlog : Real.log (p:ℝ) ≤ 2*Real.log X := by
    have h := Real.log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < p)
      ((Nat.cast_le.mpr hpr).trans (Nat.floor_le (sq_nonneg X)))
    rw [Real.log_pow] at h
    exact_mod_cast h
  have hu' : u X p ≤ 2 := (div_le_iff₀ hl).mpr hlog
  have hw : 0 ≤ wt X p := by unfold wt; split <;> positivity
  have hw' : wt X p ≤ 2*u X p := by
    unfold wt
    split <;> nlinarith
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hw)
  rw [abs_of_nonpos (sub_nonpos.mpr he)]
  calc
    _ ≤ (t * (2*u X p)) / p := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [Real.add_one_le_exp (-t*wt X p), mul_le_mul_of_nonneg_left hw' ht]
    _ = _ := by unfold u; ring

end OrdinaryPairInput
