import Mathlib
open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace DavenportMomentBDG
noncomputable section

def phase (t : ℝ) : ℂ := Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)

def boxVolume (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => (volume : Measure ℝ).restrict (Set.Ioc (0:ℝ) 1))

def powSum {s P : ℕ} (j : ℕ) (x : Fin s → Fin P) : ℕ :=
  ∑ i, ((x i).val+1)^j

def diff {s P : ℕ} (j : ℕ) (xy : (Fin s → Fin P) × (Fin s → Fin P)) : ℤ :=
  (powSum j xy.1 : ℤ)-(powSum j xy.2 : ℤ)

def mainPhase {k P : ℕ} (γ : ℝ) (α : Fin k → ℝ) (x : Fin P) : ℝ :=
  γ*((x.val+1:ℕ):ℝ)+∑ j : Fin k, α j*((x.val+1:ℕ):ℝ)^(j.val+1)

def wave {k : ℕ} (P : ℕ) (γ : ℝ) (α : Fin k → ℝ) : ℂ :=
  ∑ x : Fin P, phase (mainPhase γ α x)

def momentCount (k s P : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun xy : (Fin s → Fin P) × (Fin s → Fin P) => ∀ j ∈ Finset.Icc 1 k,
      (∑ i : Fin s, ((xy.1 i).val+1)^j) = ∑ i : Fin s, ((xy.2 i).val+1)^j)).card

private theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_conj (t : ℝ) : (starRingEnd ℂ) (phase t) = phase (-t) := by
  rw [phase, phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private theorem phase_sum {I : Type*} (S : Finset I) (f : I → ℝ) :
    phase (∑ i ∈ S, f i) = ∏ i ∈ S, phase (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [phase]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, phase_add, ih]

private theorem phase_cont : Continuous phase := by
  unfold phase
  fun_prop

private theorem phase_int_period (k : ℤ) :
    (∫ t : ℝ in (0 : ℝ)..1, phase ((k:ℝ)*t)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk, phase]
  · have hc : ((k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) ≠ 0 := by
      exact mul_ne_zero (by exact_mod_cast hk)
        (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    have he (t : ℝ) : phase ((k:ℝ)*t) =
        Complex.exp (((k:ℂ)*(2*(Real.pi:ℂ)*Complex.I))*(t:ℂ)) := by
      unfold phase
      congr 1
      push_cast
      ring
    simp_rw [he]
    rw [integral_exp_mul_complex hc]
    simp [Complex.exp_int_mul_two_pi_mul_I, hk]

private theorem sum_tuple_phase {k s P : ℕ} (γ : ℝ) (α : Fin k → ℝ)
    (x : Fin s → Fin P) :
    (∑ i, mainPhase γ α (x i)) =
      γ*(powSum 1 x:ℝ)+ ∑ j : Fin k, α j*(powSum (j.val+1) x:ℝ) := by
  unfold mainPhase powSum
  push_cast
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [Finset.mul_sum, pow_one]

private theorem tuple_phase_diff {k s P : ℕ} (γ : ℝ) (α : Fin k → ℝ)
    (xy : (Fin s → Fin P) × (Fin s → Fin P)) :
    (∑ i, mainPhase γ α (xy.1 i)) - (∑ i, mainPhase γ α (xy.2 i)) =
      γ*(diff 1 xy:ℝ)+∑ j : Fin k, (diff (j.val+1) xy:ℝ)*α j := by
  rw [sum_tuple_phase, sum_tuple_phase]
  unfold diff
  push_cast
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [add_sub_add_comm]
  congr 2 <;> apply Finset.sum_congr rfl <;> intro _ _ <;> ring

/-- Expand the positive even moment into pairs of integer power-sum vectors. -/
theorem moment_expansion {k : ℕ} (P s : ℕ) (γ : ℝ) (α : Fin k → ℝ) :
    ((‖wave P γ α‖^(2*s) : ℝ):ℂ) =
      ∑ xy : (Fin s → Fin P) × (Fin s → Fin P),
        phase (γ*(diff 1 xy:ℝ)+ ∑ j : Fin k, (diff (j.val+1) xy:ℝ)*α j) := by
  rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj', mul_pow, ← map_pow]
  simp only [wave, Fintype.sum_pow, map_sum, Fintype.sum_prod_type, ← phase_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [phase_conj, ← phase_add, ← sub_eq_add_neg, tuple_phase_diff γ α (x,y)]

private theorem joint_orthogonal {k : ℕ} (ν : Fin k → ℤ) (c : ℝ) :
    (∫ α : Fin k → ℝ, phase (c + ∑ j : Fin k, (ν j:ℝ)*α j) ∂boxVolume k) =
      if (∀ j, ν j = 0) then phase c else 0 := by
  classical
  simp_rw [phase_add, phase_sum]
  rw [integral_const_mul, boxVolume,
    integral_fin_nat_prod_eq_prod
      (μ := fun _ : Fin k => (volume : Measure ℝ).restrict (Set.Ioc (0:ℝ) 1))
      (fun (j : Fin k) (t : ℝ) => phase ((ν j:ℝ)*t))]
  simp_rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), phase_int_period]
  by_cases h : ∀ j, ν j = 0
  · simp [h]
  · simp only [h, ite_false]
    push Not at h
    obtain ⟨j,hj⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]

private theorem cond_iff {k s P : ℕ} (xy : (Fin s → Fin P) × (Fin s → Fin P)) :
    (∀ j : Fin k, diff (j.val+1) xy = 0) ↔
      ∀ j ∈ Finset.Icc 1 k,
        (∑ i : Fin s, ((xy.1 i).val+1)^j) = ∑ i : Fin s, ((xy.2 i).val+1)^j := by
  constructor
  · intro h j hj
    have hj' := Finset.mem_Icc.mp hj
    let i : Fin k := ⟨j-1, by omega⟩
    have hi : i.val+1 = j := by dsimp [i]; omega
    have hi' := h i
    rw [hi, diff, sub_eq_zero] at hi'
    exact_mod_cast hi'
  · intro h j
    rw [diff,sub_eq_zero]
    exact_mod_cast h (j.val+1) (Finset.mem_Icc.mpr ⟨by omega,j.isLt⟩)

private theorem term_integrable {k : ℕ} (c : ℝ) (ν : Fin k → ℤ) :
    Integrable (fun α : Fin k → ℝ => phase (c + ∑ j, (ν j:ℝ)*α j)) (boxVolume k) := by
  let : IsFiniteMeasure (boxVolume k) := by unfold boxVolume; infer_instance
  have hu (j : Fin k) : Continuous (fun α : Fin k → ℝ => (ν j:ℝ)*α j) :=
    continuous_const.mul (continuous_apply j)
  have hs : Continuous (fun α : Fin k → ℝ => ∑ j, (ν j:ℝ)*α j) :=
    continuous_finsetSum _ (fun j _ => hu j)
  have hc : Continuous (fun α : Fin k → ℝ => phase (c + ∑ j, (ν j:ℝ)*α j)) :=
    phase_cont.comp (continuous_const.add hs)
  exact Integrable.mono' (integrable_const (1:ℝ)) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun _ => le_of_eq (Complex.norm_exp_ofReal_mul_I _)))

/-- An arbitrary real linear twist disappears from the complete torus moment,
which is exactly the Vinogradov-system integer count used by accepted BDG. -/
theorem torus_moment_eq_count {k : ℕ} (hk : 0 < k) (P s : ℕ) (γ : ℝ) :
    (∫ α : Fin k → ℝ, ‖wave P γ α‖^(2*s) ∂boxVolume k) = (momentCount k s P:ℝ) := by
  classical
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [moment_expansion]
  rw [integral_finsetSum _ (by intro xy _; exact term_integrable _ _)]
  simp_rw [joint_orthogonal]
  have ht (xy : (Fin s → Fin P) × (Fin s → Fin P)) :
      (if ∀ j : Fin k, diff (j.val+1) xy = 0 then phase (γ*(diff 1 xy:ℝ)) else 0) =
        if ∀ j ∈ Finset.Icc 1 k,
          (∑ i : Fin s, ((xy.1 i).val+1)^j) = ∑ i : Fin s, ((xy.2 i).val+1)^j
        then (1:ℂ) else 0 := by
    rw [← cond_iff]
    split_ifs with h
    · have h1 := h (⟨0,hk⟩ : Fin k)
      have h1' : diff 1 xy = 0 := h1
      simp [h1', phase]
    · rfl
  simp_rw [ht]
  let p (xy : (Fin s → Fin P) × (Fin s → Fin P)) : Prop :=
    ∀ j ∈ Finset.Icc 1 k,
      (∑ i : Fin s, ((xy.1 i).val+1)^j) = ∑ i : Fin s, ((xy.2 i).val+1)^j
  change (∑ xy, @ite ℂ (p xy) (Classical.propDecidable _) 1 0) = _
  rw [← @Finset.sum_filter _ _ Finset.univ _ p (fun _ => Classical.propDecidable _) (fun _ => (1:ℂ))]
  simp [momentCount, p]

private theorem finite_product_le_power_mean {n : ℕ} (hn : 0 < n)
    (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (∏ i, g i) ≤ (n:ℝ)⁻¹ * ∑ i, (g i)^n := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have H := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin n))
    (fun _ => (n:ℝ)⁻¹) (fun i => g i ^ n) (fun _ _ => by positivity)
    (by simp [hnR.ne']) (fun i _ => pow_nonneg (hg i) _)
  have he (i : Fin n) : (g i ^ n) ^ ((n:ℝ)⁻¹) = g i := by
    rw [← Real.rpow_natCast (g i), ← Real.rpow_mul (hg i), mul_inv_cancel₀ hnR.ne', Real.rpow_one]
  simp_rw [he, ← Finset.mul_sum] at H
  exact H

private theorem wave_continuous {k : ℕ} (P : ℕ) (γ : ℝ) :
    Continuous (wave (k := k) P γ) := by
  unfold wave
  refine continuous_finsetSum _ fun x _ => phase_cont.comp ?_
  unfold mainPhase
  have hmono (j : Fin k) :
      Continuous (fun α : Fin k → ℝ => α j*((x.val+1:ℕ):ℝ)^(j.val+1)) :=
    (continuous_apply j).mul continuous_const
  have H : Continuous (fun α : Fin k → ℝ => ∑ j : Fin k,
      α j*((x.val+1:ℕ):ℝ)^(j.val+1)) :=
    continuous_finsetSum Finset.univ (fun j _ => hmono j)
  exact continuous_const.add H

private theorem wave_norm_le {k : ℕ} (P : ℕ) (γ : ℝ) (α : Fin k → ℝ) : ‖wave P γ α‖ ≤ P := by
  unfold wave
  have h (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  exact (norm_sum_le _ _).trans_eq (by simp [h])

/-- Bound a product of independent linear twists on any submeasure of the unit
torus by the exact Vinogradov moment. Pointwise AM-GM gives the requisite
Hölder consequence without indexing formal conjugate exponents separately. -/
theorem twisted_product_le_count {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (P : ℕ)
    (γ : Fin (2*s) → ℝ) {μ : Measure (Fin k → ℝ)} (hμ : μ ≤ boxVolume k) :
    (∫ α : Fin k → ℝ, (∏ i : Fin (2*s), ‖wave P (γ i) α‖) ∂μ) ≤ (momentCount k s P:ℝ) := by
  let : IsFiniteMeasure (boxVolume k) := by unfold boxVolume; infer_instance
  let w (i : Fin (2*s)) (α : Fin k → ℝ) := ‖wave P (γ i) α‖
  let f (α : Fin k → ℝ) := ∏ i, w i α
  have hw0 (i : Fin (2*s)) (α : Fin k → ℝ) : 0 ≤ w i α := norm_nonneg _
  have hw (i : Fin (2*s)) : Continuous (w i) := (wave_continuous P (γ i)).norm
  have hIntF : Integrable f (boxVolume k) := by
    have hf : Continuous f := continuous_finsetProd _ (fun i _ => hw i)
    refine Integrable.mono' (integrable_const ((P:ℝ)^(2*s))) hf.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun α => ?_
    rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun i _ => hw0 i α))]
    exact (Finset.prod_le_prod₀ (fun i _ => hw0 i α)
      (fun i _ => wave_norm_le P (γ i) α)).trans_eq (by simp)
  have hIntH (i : Fin (2*s)) :
      Integrable (fun α : Fin k → ℝ => (w i α)^(2*s)) (boxVolume k) := by
    refine Integrable.mono' (integrable_const ((P:ℝ)^(2*s)))
      (((hw i).pow _).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun α => ?_
    rw [Real.norm_of_nonneg (pow_nonneg (hw0 i α) _)]
    exact pow_le_pow_left₀ (hw0 i α) (wave_norm_le P (γ i) α) _
  have hcard : (0:ℝ) < (2*s:ℕ) := by exact_mod_cast (show 0 < 2*s by omega)
  calc
    _ ≤ ∫ α : Fin k → ℝ, f α ∂boxVolume k :=
      integral_mono_measure hμ
        (Filter.Eventually.of_forall fun α => Finset.prod_nonneg (fun i _ => hw0 i α)) hIntF
    _ ≤ ∫ α : Fin k → ℝ, ((2*s:ℕ):ℝ)⁻¹ * ∑ i, (w i α)^(2*s) ∂boxVolume k := by
      apply integral_mono hIntF ((integrable_finsetSum _ (fun i _ => hIntH i)).const_mul _)
      intro α
      exact finite_product_le_power_mean (by omega) (fun i => w i α) (fun i => hw0 i α)
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hIntH i)]
      simp only [w, torus_moment_eq_count hk, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]

end
end DavenportMomentBDG

