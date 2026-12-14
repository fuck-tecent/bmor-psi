import Mathlib

/- Goldbach Proofs, Apache-2.0. The phase convention follows
   FiniteCircleMixedPrimeMajorFloor/Defs (3e99f70e5); the integral evaluation
   adapts KcShiftCor82ManyShiftsIntervals/P020 (13c9d573f).
   The non-prime mass is bounded directly by the Chebyshev difference. -/

open Finset MeasureTheory ArithmeticFunction
open scoped ComplexConjugate

namespace ComplementPowerError
noncomputable section

abbrev N : ℕ := 4000000000000000000
def unitI := Set.Icc (0 : ℝ) 1
def E (u : ℝ) : ℂ := Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)
def F (W : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ W, (vonMangoldt p : ℂ) * E ((p:ℝ)*t)

def major := {t : ℝ | t ∈ unitI ∧
  ∃ d ∈ Finset.Icc 1 (105 : ℕ), ∃ a ∈ Finset.Icc 0 d, a.Coprime d ∧
    |t - (a : ℝ)/(d : ℝ)| ≤ ((105 : ℕ) : ℝ)/((d : ℝ)*((10^18 : ℕ) : ℝ))}

theorem sub : major ⊆ unitI := fun _ ht => ht.1

theorem logN : Real.log (N : ℝ) ≤ 50 := by
  calc
    _ ≤ Real.log ((2 : ℝ)^62) :=
      Real.log_le_log (by norm_num [N]) (by norm_num [N])
    _ ≤ _ := by rw [Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]

theorem wt {p : ℕ} (hp : p ∈ Ioc 0 N) : vonMangoldt p ≤ 50 :=
  vonMangoldt_le_log.trans ((Real.log_le_log
    (by exact_mod_cast (mem_Ioc.mp hp).1)
    (by exact_mod_cast (mem_Ioc.mp hp).2)).trans logN)

theorem mass {W : Finset ℕ} (hW : W ⊆ Ioc 0 N) :
    (∑ m ∈ W.filter (fun m => ¬ m.Prime), vonMangoldt m) ≤ 200000000000 := by
  calc
    _ ≤ ∑ m ∈ (Ioc 0 N).filter (fun m => ¬ m.Prime), vonMangoldt m :=
      sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hW)
        (fun _ _ _ => vonMangoldt_nonneg)
    _ = Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    _ ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) :=
      Chebyshev.psi_sub_theta_le (by norm_num [N])
    _ ≤ _ := by
      have hs : Real.sqrt (N : ℝ) = 2000000000 := by
        rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
        norm_num [N]
      rw [hs]
      linarith [logN]

-- For each denominator, charge every centre, even the unreduced ones.
theorem arcs_budget : MeasurableSet major ∧ volume.real major ≤ 1 / 20000000000000 := by
  let A (d : ℕ) := (Icc 0 d).filter (fun a => a.Coprime d)
  let r (d : ℕ) := (105 : ℝ) / ((d:ℝ) * 10^18)
  let B (d a : ℕ) := unitI ∩ Set.Icc ((a:ℝ)/d - r d) ((a:ℝ)/d + r d)
  have eq : major = ⋃ d ∈ Icc 1 105, ⋃ a ∈ A d, B d a := by
    ext t
    simp only [major, A, B, r, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_Icc, mem_filter, Nat.cast_pow, Nat.cast_ofNat, abs_le]
    constructor
    · rintro ⟨ht,d,hd,a,ha,hc,l,h⟩
      exact ⟨d,hd,a,⟨ha,hc⟩,ht, by linarith, by linarith⟩
    · rintro ⟨d,hd,a,⟨ha,hc⟩,ht,l,h⟩
      exact ⟨ht,d,hd,a,ha,hc, by linarith, by linarith⟩
  rw [eq]
  constructor
  · exact MeasurableSet.biUnion (Icc 1 105).countable_toSet fun d _ =>
      MeasurableSet.biUnion (A d).countable_toSet fun a _ =>
        measurableSet_Icc.inter measurableSet_Icc
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _d ∈ Icc 1 (105:ℕ), (420 : ℝ)/10^18 := by
      refine sum_le_sum fun d hd => (measureReal_biUnion_finset_le _ _).trans ?_
      have hd1 := (mem_Icc.mp hd).1
      have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have rad : 0 ≤ r d := by unfold r; positivity
      calc
        _ ≤ ∑ _a ∈ A d, 2 * r d := by
          apply sum_le_sum
          intro a _
          apply (measureReal_mono (show B d a ⊆
              Set.Icc ((a:ℝ)/d - r d) ((a:ℝ)/d + r d) from Set.inter_subset_right)
            isCompact_Icc.measure_lt_top.ne).trans
          rw [Real.volume_real_Icc_of_le (by linarith)]
          linarith
        _ = ((A d).card:ℝ) * (2*r d) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ 2*(d:ℝ) * (2*r d) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h : (A d).card ≤ 2*d := by
            apply (card_filter_le _ _).trans
            rw [Nat.card_Icc]; omega
          exact_mod_cast h
        _ = _ := by unfold r; field_simp; ring
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc]; norm_num

theorem Econt : Continuous E := by unfold E; fun_prop
theorem Fcont (W : Finset ℕ) : Continuous (F W) := by
  unfold F
  exact continuous_finsetSum _ fun m _ => continuous_const.mul (Econt.comp (by fun_prop))

theorem Enorm (t : ℝ) : ‖E t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem Eadd (t u : ℝ) : E t * E u = E (t+u) := by
  unfold E
  rw [← Complex.exp_add, mul_add, Complex.ofReal_add, add_mul]

theorem conjugate (t : ℝ) : conj (E t) = E (-t) := by
  unfold E
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, mul_neg, Complex.ofReal_neg, neg_mul]

theorem orth (z : ℤ) :
    (∫ t in unitI, E ((z:ℝ)*t)) = if z = 0 then 1 else 0 := by
  unfold unitI
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  by_cases hz : z = 0
  · simp [hz, E]
  let c := (z:ℂ) * (2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := by
    have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hk : (z:ℂ) ≠ 0 := by exact_mod_cast hz
    unfold c
    exact mul_ne_zero hk (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)
  have e (t : ℝ) : E ((z:ℝ)*t) = Complex.exp (c * t) := by
    unfold E c
    congr 1
    push_cast
    ring
  simp_rw [e]
  rw [integral_exp_mul_complex hc, ite_eq_right hz]
  simp [c, Complex.exp_int_mul_two_pi_mul_I]

theorem extract (W : Finset ℕ) (l k : ℕ) :
    (∫ t in unitI, F W t * E ((l:ℝ)*t) * E (-(k:ℝ)*t)) =
      ∑ p ∈ W, if p+l = k then (vonMangoldt p:ℂ) else 0 := by
  simp only [F, sum_mul]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun p _ => ?_
    let z : ℤ := (p:ℤ) + l - k
    have eq (t : ℝ) :
        (vonMangoldt p:ℂ) * E ((p:ℝ)*t) * E ((l:ℝ)*t) * E (-(k:ℝ)*t) =
        (vonMangoldt p:ℂ) * E ((z:ℝ)*t) := by
      rw [mul_assoc (vonMangoldt p:ℂ), Eadd, mul_assoc, Eadd]
      unfold z
      push_cast
      ring_nf
    simp_rw [eq]
    rw [integral_const_mul, orth]
    simp only [show z = 0 ↔ p+l = k by unfold z; omega]
    split <;> simp
  · intro p _
    unfold unitI E
    apply Continuous.integrableOn_Icc
    fun_prop

theorem twist (W : Finset ℕ) (l k : ℕ) :
    Continuous (fun t => F W t * E ((l:ℝ)*t) * E (-(k:ℝ)*t)) :=
  ((Fcont W).mul (Econt.comp (by fun_prop))).mul (Econt.comp (by fun_prop))

theorem energy (W : Finset ℕ) :
    (∫ t in unitI, ‖F W t‖^2) = ∑ m ∈ W, vonMangoldt m ^ 2 := by
  have split (t : ℝ) :
      (↑(‖F W t‖^2) : ℂ) =
        ∑ k ∈ W, (vonMangoldt k:ℂ) * (F W t * E (((0:ℕ):ℝ)*t) * E (-(k:ℝ)*t)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have h : conj (F W t) = ∑ k ∈ W, (vonMangoldt k:ℂ) * E (-(k:ℝ)*t) := by
      unfold F
      simp only [map_sum, map_mul, Complex.conj_ofReal, conjugate, neg_mul]
    rw [h, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.cast_zero, zero_mul, show E 0 = 1 by simp [E], mul_one]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [split]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun k hk => ?_
    rw [integral_const_mul, extract, sum_eq_single_of_mem k hk]
    · simp [pow_two]
    · intro j _ hj
      simp [hj]
  · intro k _
    exact (continuous_const.mul (twist W 0 k)).integrableOn_Icc

structure Window (W : Finset ℕ) : Prop where
  range : W ⊆ Ioc 0 N
  size : W.card ≤ 10^18

theorem Window.filter {W : Finset ℕ} (hW : Window W) (p : ℕ → Prop) [DecidablePred p] :
    Window (W.filter p) :=
  ⟨(filter_subset _ _).trans hW.range, (card_filter_le _ _).trans hW.size⟩

theorem ltwo {W : Finset ℕ} (hW : Window W) :
    (∫ t in major, ‖F W t‖^2) ≤ 2500 * 10^18 := by
  have hf : IntegrableOn (fun t => ‖F W t‖^2) unitI :=
    ((Fcont W).norm.pow 2).integrableOn_Icc
  calc
    _ ≤ ∫ t in unitI, ‖F W t‖^2 :=
      setIntegral_mono_set hf (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall sub)
    _ = _ := energy W
    _ ≤ ∑ _m ∈ W, (2500 : ℝ) := by
      refine sum_le_sum fun m hm => ?_
      have hu := wt (hW.range hm)
      nlinarith [vonMangoldt_nonneg (n:=m)]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      gcongr
      exact_mod_cast hW.size

-- Integrating a tangent quadratic avoids rounding either square root.
theorem lone {W : Finset ℕ} (hW : Window W) :
    (∫ t in major, ‖F W t‖) ≤ 12000 := by
  have hi : IntegrableOn (fun t => ‖F W t‖) major :=
    (Fcont W).norm.integrableOn_Icc.mono_set sub
  have hsq : IntegrableOn (fun t => ‖F W t‖^2) major :=
    ((Fcont W).norm.pow 2).integrableOn_Icc.mono_set sub
  have hc : IntegrableOn (fun _ : ℝ => (10:ℝ)^17) major :=
    continuous_const.integrableOn_Icc.mono_set sub
  calc
    _ ≤ ∫ t in major, (10:ℝ)^17 + (1/(4*10^17)) * ‖F W t‖^2 := by
      apply integral_mono hi (hc.add (hsq.const_mul _))
      intro t
      change ‖F W t‖ ≤ (10:ℝ)^17 + (1/(4*10^17)) * ‖F W t‖^2
      nlinarith [sq_nonneg (‖F W t‖ - 2*10^17)]
    _ ≤ _ := by
      rw [integral_add hc (hsq.const_mul _), setIntegral_const, smul_eq_mul,
        integral_const_mul]
      linarith only [arcs_budget.2, ltwo hW]

theorem coefficient {W : Finset ℕ} (hW : Window W) (l k : ℕ) :
    ‖∫ t in unitI, F W t * E ((l:ℝ)*t) * E (-(k:ℝ)*t)‖ ≤ 50 := by
  rw [extract]
  by_cases h : k-l ∈ W
  · rw [sum_eq_single_of_mem (k-l) h]
    · split
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
        exact wt (hW.range h)
      · norm_num
    · intro i _ hi
      exact ite_eq_right (by omega)
  · rw [sum_eq_zero (fun i hi => ite_eq_right (by
      intro eq
      have he : k-l = i := by omega
      exact h (he.symm ▸ hi)))]
    norm_num

def U := unitI \ major

theorem minor_bound {W : Finset ℕ} (hW : Window W) (l k : ℕ) :
    ‖∫ t in U, F W t * E ((l:ℝ)*t) * E (-(k:ℝ)*t)‖ ≤ 12050 := by
  have hi : IntegrableOn (fun t => F W t * E ((l:ℝ)*t) * E (-(k:ℝ)*t)) unitI :=
    (twist W l k).integrableOn_Icc
  rw [U, setIntegral_sdiff arcs_budget.1 hi sub]
  apply (norm_sub_le _ _).trans
  have h := norm_integral_le_integral_norm
    (μ:=volume.restrict major) (fun t => F W t * E ((l:ℝ)*t) * E (-(k:ℝ)*t))
  simp only [norm_mul, Enorm, mul_one] at h
  linarith only [coefficient hW l k, h, lone hW]

def remnant (W : Finset ℕ) := W.filter (fun m => ¬m.Prime)

theorem unit_subset : U ⊆ Set.Icc (0:ℝ) 1 := fun _ ht => ht.1

-- Fix the frequency of the proper prime power. On the complement the
-- remaining Fourier coefficient costs at most 50 plus the major-arc L1 bound.
theorem bilinear {W X : Finset ℕ} (hW : Window W) (hX : Window X) (n : ℕ) :
    ‖∫ t in U, F W t * F (remnant X) t * E (-(n:ℝ)*t)‖ ≤ 2410000000000000 := by
  have eq (t : ℝ) : F W t * F (remnant X) t * E (-(n:ℝ)*t) =
      ∑ l ∈ remnant X, (vonMangoldt l:ℂ) *
        (F W t * E ((l:ℝ)*t) * E (-(n:ℝ)*t)) := by
    unfold F
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro l _
    ring
  simp_rw [eq]
  rw [integral_finsetSum]
  · apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ l ∈ remnant X, vonMangoldt l * 12050 := by
        refine sum_le_sum fun l _ => ?_
        rw [integral_const_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
        exact mul_le_mul_of_nonneg_left (minor_bound hW l n) vonMangoldt_nonneg
      _ ≤ _ := by
        rw [← sum_mul, remnant]
        linarith only [mass hX.range]
  · intro l _
    exact (continuous_const.mul (twist W l n)).integrableOn_Icc.mono_set unit_subset

theorem integrable (W X : Finset ℕ) (n : ℕ) :
    IntegrableOn (fun t => F W t * F X t * E (-(n:ℝ)*t)) U :=
  (((Fcont W).mul (Fcont X)).mul (Econt.comp (by fun_prop))).integrableOn_Icc.mono_set
    unit_subset

def prime (W : Finset ℕ) (t : ℝ) :=
  ∑ p ∈ W.filter Nat.Prime, (Real.log (p:ℝ) : ℂ) * E ((p:ℝ)*t)

theorem p_eq (W : Finset ℕ) (t : ℝ) : prime W t = F (W.filter Nat.Prime) t := by
  refine sum_congr rfl fun p hp => ?_
  rw [vonMangoldt_apply_prime (mem_filter.mp hp).2]

theorem splitF (W : Finset ℕ) (t : ℝ) :
    F (W.filter Nat.Prime) t + F (remnant W) t = F W t := by
  unfold F remnant
  rw [sum_filter_add_sum_filter_not]

theorem estimate {W X : Finset ℕ} (hW : Window W) (hX : Window X) (n : ℕ) :
    ‖∫ t in U, (F W t * F X t - prime W t * prime X t) * E (-(n:ℝ)*t)‖ ≤
      4820000000000000 := by
  have eq (t : ℝ) :
      (F W t * F X t - prime W t * prime X t) * E (-(n:ℝ)*t) =
      F X t * F (remnant W) t * E (-(n:ℝ)*t) +
      F (W.filter Nat.Prime) t * F (remnant X) t * E (-(n:ℝ)*t) := by
    rw [p_eq, p_eq, ← splitF W, ← splitF X]
    ring
  simp_rw [eq]
  rw [integral_add (integrable _ _ _) (integrable _ _ _)]
  apply (norm_add_le _ _).trans
  exact (add_le_add (bilinear hX hW n) (bilinear (hW.filter Nat.Prime) hX n)).trans
    (by norm_num)

theorem left_window : Window (Finset.Ioc (10^18/2) (10^18)) := by
  constructor
  · intro p hp
    rw [mem_Ioc] at hp ⊢
    unfold N
    omega
  · rw [Nat.card_Ioc]; norm_num

theorem right_window :
    Window (Finset.Icc (13*2^58-10^18) (4*10^18-10^18/2-1)) := by
  constructor
  · intro p hp
    rw [mem_Icc] at hp
    rw [mem_Ioc]
    unfold N
    omega
  · rw [Nat.card_Icc]; norm_num

end
end ComplementPowerError

theorem Conjectures.Goldbach.FiniteCircleComplementPrimePowerError : (by
  classical
  exact
    let H : ℕ := 10^18
    let L : ℕ := 13*2^58
    let C : ℕ := 4*10^18
    let I := Finset.Ioc (H/2) H
    let J := Finset.Icc (L-H) (C-H/2-1)
    let e := fun (u : ℝ) => Complex.exp (((2*Real.pi*u : ℝ) : ℂ)*Complex.I)
    let S := fun (W : Finset ℕ) (t : ℝ) =>
      ∑ p ∈ W.filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ)*e ((p : ℝ)*t)
    let arcs := fun (B : ℕ) => {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ d ∈ Finset.Icc 1 B, ∃ a ∈ Finset.Icc 0 d, a.Coprime d ∧
        |t - (a : ℝ)/(d : ℝ)| ≤ (B : ℝ)/((d : ℝ)*(H : ℝ))}
    let V := fun (W : Finset ℕ) (t : ℝ) =>
      ∑ m ∈ W, (ArithmeticFunction.vonMangoldt m : ℂ)*e ((m : ℝ)*t)
    let U := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ t ∉ arcs 105}
    ∀ n ∈ Finset.Icc L C, Even n →
      ‖∫ t in U, (V I t * V J t - S I t * S J t) * e (-(n : ℝ)*t)‖ ≤ (H : ℝ)/100) := by
  intro H L C I J e S arcs V U n _ _
  have hU : U = ComplementPowerError.U := rfl
  have hV : V = ComplementPowerError.F := rfl
  have hS : S = ComplementPowerError.prime := rfl
  have he : e = ComplementPowerError.E := rfl
  rw [hU, hV, hS, he]
  have hI : ComplementPowerError.Window I := ComplementPowerError.left_window
  have hJ : ComplementPowerError.Window J := ComplementPowerError.right_window
  exact (ComplementPowerError.estimate hI hJ n).trans (by norm_num [H])
