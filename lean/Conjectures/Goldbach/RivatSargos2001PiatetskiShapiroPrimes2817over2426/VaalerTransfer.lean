import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.SmoothMain
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.SawtoothReduction

namespace RivatSargos2001

noncomputable section
open Finset Real

/-- Finite Abel summation with a frequency-dependent complex weight and one common
    envelope for its endpoint and variation. Prefixes are bounded at the same endpoint. -/
theorem family_abel_envelope {ι : Type*} (S : Finset ι) {a b : ℕ} (hab : a < b)
    (W z : ι → ℕ → ℂ) (V : ℕ → ℝ) (P : ℝ)
    (hb : ∀ h ∈ S, ‖W h b‖ ≤ V b)
    (hb₀ : 0 ≤ V b)
    (hd : ∀ n ∈ Ioc a (b-1), 0 ≤ V n - V (n+1))
    (hW : ∀ h ∈ S, ∀ n ∈ Ioc a (b-1), ‖W h (n+1) - W h n‖ ≤ V n - V (n+1))
    (hp : ∀ r ∈ Ioc a b, ∑ h ∈ S, ‖∑ n ∈ Ioc a r, z h n‖ ≤ P) :
    (∑ h ∈ S, ‖∑ n ∈ Ioc a b, W h n * z h n‖) ≤ V (a+1) * P := by
  classical
  let p := fun h r => ∑ n ∈ Ioc a r, z h n
  let f := fun h n => if a < n then z h n else 0
  have hpf (h : ι) (r : ℕ) : ∑ n ∈ range (r+1), f h n = p h r := by
    dsimp [f,p]
    rw [← sum_filter]
    congr 1
    ext n
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  have hparts (h : ι) : (∑ n ∈ Ioc a b, W h n * z h n) =
      W h b * p h b - ∑ n ∈ Ioc a (b-1), (W h (n+1) - W h n) * p h n := by
    have hzero : p h a = 0 := by simp [p]
    calc
      _ = ∑ n ∈ Ioc a b, W h n * f h n :=
        sum_congr rfl (fun n hn => by simp [f,(mem_Ioc.mp hn).1])
      _ = _ := by
        simpa only [hpf, hzero, smul_eq_mul, mul_zero, sub_zero] using
          Finset.sum_Ioc_by_parts (W h) (f h) hab
  have hnorm (h : ι) (hh : h ∈ S) :
      ‖∑ n ∈ Ioc a b, W h n * z h n‖ ≤
        V b * ‖p h b‖ + ∑ n ∈ Ioc a (b-1), (V n - V (n+1)) * ‖p h n‖ := by
    rw [hparts]
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb h hh) (norm_nonneg _)
    · apply (norm_sum_le _ _).trans
      refine sum_le_sum (fun n hn => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hW h hh n hn) (norm_nonneg _)
  have ht : ∑ n ∈ Ioc a (b-1), (V n - V (n+1)) = V (a+1) - V b := by
    have heq : Ioc a (b-1) = Ico (a+1) b := by
      ext n; simp only [mem_Ioc,mem_Ico]; omega
    rw [heq]
    simpa only [neg_sub_neg] using (Finset.sum_Ico_sub (fun n => -V n) (show a+1 ≤ b by omega))
  calc
    _ ≤ _ := sum_le_sum hnorm
    _ = V b * (∑ h ∈ S, ‖p h b‖) +
        ∑ n ∈ Ioc a (b-1), (V n - V (n+1)) * (∑ h ∈ S, ‖p h n‖) := by
      rw [sum_add_distrib, mul_sum, sum_comm]
      simp only [mul_sum]
    _ ≤ V b * P + ∑ n ∈ Ioc a (b-1), (V n - V (n+1)) * P := by
      apply add_le_add (mul_le_mul_of_nonneg_left (hp b (mem_Ioc.mpr ⟨hab,le_rfl⟩)) hb₀)
      refine sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (hp n ?_) (hd n hn))
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans (Nat.sub_le _ _)⟩
    _ = _ := by rw [← sum_mul,ht]; ring

/-- The circle exponential used in the unshifted prime sums. -/
def circlePhase (t : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))

private theorem circlePhase_add (x y : ℝ) : circlePhase (x+y) = circlePhase x * circlePhase y := by
  rw [circlePhase,circlePhase,circlePhase,← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem circlePhase_norm (x : ℝ) : ‖circlePhase x‖ = 1 := by
  rw [circlePhase, mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem circlePhase_lipschitz (u v : ℝ) :
    ‖circlePhase u - circlePhase v‖ ≤ (2*Real.pi) * |u-v| := by
  have hs : circlePhase u - circlePhase v = circlePhase v * (circlePhase (u-v)-1) := by
    rw [mul_sub,mul_one,← circlePhase_add]
    congr 2; ring
  rw [hs, norm_mul, circlePhase_norm, one_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(u-v))
  simpa only [circlePhase, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity)] using h

/-- A unit shift of the exponent can be absorbed into a coefficient whose
    size and variation, after division by h, are independent of frequency. -/
def shiftCoefficient (h : ℕ) (u : ℝ) : ℂ := (circlePhase (h*u) - 1) / h

private theorem shiftCoefficient_lipschitz {h : ℕ} (hh : 0 < h) (u v : ℝ) :
    ‖shiftCoefficient h u - shiftCoefficient h v‖ ≤ (2*Real.pi) * |u-v| := by
  have hhr : (0:ℝ) < h := by exact_mod_cast hh
  rw [shiftCoefficient,shiftCoefficient,← sub_div,sub_sub_sub_cancel_right,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ hhr).mpr
  calc
    _ ≤ (2*Real.pi) * |(h:ℝ)*u - (h:ℝ)*v| := circlePhase_lipschitz _ _
    _ = _ := by rw [← mul_sub,abs_mul,abs_of_nonneg hhr.le]; ring

theorem shiftCoefficient_zero (h : ℕ) : shiftCoefficient h 0 = 0 := by
  simp [shiftCoefficient,circlePhase]

/-- The estimate uses unshifted prefixes. In the PS application v(n) is the
    decreasing increment (n+1)^γ-n^γ and z(h,n)=Λ(n)e(hn^γ). -/
theorem unshifted_abel_shift {a b : ℕ} (hab : a < b) (S : Finset ℕ)
    (hS : ∀ h ∈ S, 0 < h) (v : ℕ → ℝ) (hv : Antitone v) (hv₀ : 0 ≤ v b)
    (z : ℕ → ℕ → ℂ) (P : ℝ)
    (hp : ∀ r ∈ Ioc a b, ∑ h ∈ S, ‖∑ n ∈ Ioc a r, z h n‖ ≤ P) :
    (∑ h ∈ S, ‖∑ n ∈ Ioc a b, shiftCoefficient h (v n) * z h n‖) ≤
      (2*Real.pi) * v (a+1) * P := by
  apply family_abel_envelope S hab (fun h n => shiftCoefficient h (v n)) z
    (fun n => (2*Real.pi)*v n) P
  · intro h hh
    simpa [shiftCoefficient_zero, abs_of_nonneg hv₀] using shiftCoefficient_lipschitz (hS h hh) (v b) 0
  · exact mul_nonneg (by positivity) hv₀
  · intro n _
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hv (Nat.le_succ n)) (by positivity))
  · intro h hh n _
    have hle := hv (Nat.le_succ n)
    simpa only [abs_of_nonpos (sub_nonpos.mpr hle),neg_sub, mul_sub] using
      shiftCoefficient_lipschitz (hS h hh) (v (n+1)) (v n)
  · exact hp

private theorem increment_envelope {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (a : ℕ) :
    powerIncrement γ (a+1) ≤ ((a:ℝ)+1)^(γ-1) := by
  have hanti := antitone_nat_of_succ_le (powerIncrement_decreasing hγ.le hγ₁)
  have ht := sum_le_sum (s := range (a+1))
    (f := fun _ => powerIncrement γ (a+1)) (g := powerIncrement γ)
    (fun n hn => hanti (mem_range.mp hn).le)
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ, sum_powerIncrement hγ] at ht
  have hpos : 0 < (a : ℝ) + 1 := by positivity
  rw [Real.rpow_sub hpos, Real.rpow_one]
  exact (le_div_iff₀ hpos).mpr (by linarith only [ht])

/-- The principal Vaaler term, specialized to real powers and expressed through
    unshifted exponential-sum prefixes. The original coefficients b(n) can be Λ(n). -/
theorem power_phase_difference_bound {a b : ℕ} (hab : a < b) (S : Finset ℕ)
    (hS : ∀ h ∈ S, 0 < h) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (coeff : ℕ → ℂ) (P : ℝ) (hP : 0 ≤ P)
    (hp : ∀ r ∈ Ioc a b, ∑ h ∈ S, ‖∑ n ∈ Ioc a r,
      coeff n * circlePhase ((h:ℝ) * (n:ℝ)^γ)‖ ≤ P) :
    (∑ h ∈ S, (1/(h:ℝ)) * ‖∑ n ∈ Ioc a b, coeff n *
      (circlePhase ((h:ℝ) * ((n:ℝ)+1)^γ) - circlePhase ((h:ℝ) * (n:ℝ)^γ))‖) ≤
      (2*Real.pi) * ((a:ℝ)+1)^(γ-1) * P := by
  let z := fun (h n : ℕ) => coeff n * circlePhase ((h:ℝ) * (n:ℝ)^γ)
  have hz (h n : ℕ) : shiftCoefficient h (powerIncrement γ n) * z h n =
      (coeff n * (circlePhase ((h:ℝ) * ((n:ℝ)+1)^γ) - circlePhase ((h:ℝ) * (n:ℝ)^γ))) / h := by
    have heq : circlePhase ((h:ℝ) * ((n:ℝ)+1)^γ) =
        circlePhase ((h:ℝ) * powerIncrement γ n) * circlePhase ((h:ℝ) * (n:ℝ)^γ) := by
      rw [← circlePhase_add]; congr 1; unfold powerIncrement; push_cast; ring
    rw [heq]
    dsimp [shiftCoefficient,z]
    ring
  have h := unshifted_abel_shift hab S hS (powerIncrement γ)
    (antitone_nat_of_succ_le (powerIncrement_decreasing hγ.le hγ₁))
    (powerIncrement_nonneg hγ.le _) z P hp
  calc
    _ = ∑ h ∈ S, ‖∑ n ∈ Ioc a b, shiftCoefficient h (powerIncrement γ n) * z h n‖ := by
      apply sum_congr rfl
      intro h _
      simp_rw [hz]
      rw [← sum_div, norm_div, Complex.norm_natCast]
      ring
    _ ≤ (2*Real.pi) * powerIncrement γ (a+1) * P := h
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (increment_envelope hγ hγ₁ a) (by positivity)) hP


end
end RivatSargos2001

namespace RivatSargos2001
noncomputable section
open Finset Real
open LeanLab.Song2020.Repair591FourierMajorant (eC)

/-- The real-weighted Fourier coefficient over a finite interval. -/
def weightedMode (s : Finset ℕ) (w t : ℕ → ℝ) (h : ℝ) : ℂ :=
  ∑ n ∈ s, (w n : ℂ) * circlePhase (h * t n)

private theorem ec_circle (x : ℝ) : eC x = circlePhase x := by
  unfold eC circlePhase
  congr 1
  push_cast
  ring

private theorem conj_circle (x : ℝ) : starRingEnd ℂ (circlePhase x) = circlePhase (-x) := by
  unfold circlePhase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private theorem mode_neg (s : Finset ℕ) (w t : ℕ → ℝ) (h : ℝ) :
    weightedMode s w t (-h) = starRingEnd ℂ (weightedMode s w t h) := by
  simp [weightedMode, map_sum, conj_circle, neg_mul]

private theorem symmetric_sum (H : ℕ) (f : ℤ → ℝ) (hf : ∀ h, f (-h) = f h) :
    ∑ h ∈ Icc (-(H:ℤ)) H, f h = f 0 + 2 * ∑ m ∈ Icc 1 H, f m := by
  classical
  let pos := (Icc 1 H).image (fun m : ℕ => (m : ℤ))
  let neg := (Icc 1 H).image (fun m : ℕ => -(m : ℤ))
  have split : Icc (-(H:ℤ)) H = insert 0 (pos ∪ neg) := by
    ext z
    simp only [pos, neg, mem_Icc, mem_insert, mem_union, mem_image]
    constructor
    · intro hz
      rcases lt_trichotomy z 0 with hl | rfl | hr
      · exact Or.inr (Or.inr ⟨(-z).toNat, ⟨by omega,by omega⟩,by omega⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨z.toNat,⟨by omega,by omega⟩,by omega⟩)
    · rintro (rfl | ⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩) <;> omega
  have h₀ : (0 : ℤ) ∉ pos ∪ neg := by
    simp only [pos,neg,mem_union,mem_image,mem_Icc]
    rintro (⟨m, hm, he⟩ | ⟨m, hm, he⟩) <;> omega
  have hd : Disjoint pos neg := by
    rw [disjoint_left]
    intro z h₁ h₂
    simp only [pos,neg,mem_image,mem_Icc] at h₁ h₂
    obtain ⟨m,hm,rfl⟩ := h₁
    obtain ⟨l,hl,he⟩ := h₂
    omega
  rw [split,sum_insert h₀,sum_union hd]
  simp only [pos,neg,Finset.sum_image (fun a _ b _ h => by exact_mod_cast h : ∀ a ∈ Icc 1 H, ∀ b ∈ Icc 1 H, (a : ℤ) = b → a = b),
    Finset.sum_image (fun a _ b _ h => by omega : ∀ a ∈ Icc 1 H, ∀ b ∈ Icc 1 H, -(a : ℤ) = -b → a = b),hf]
  ring

/-- Vaaler's estimate with the three terms expressed using positive frequencies
    and a separate zero-frequency contribution. -/
theorem vaaler_positive_modes :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : ℕ), 1 ≤ H → ∀ (s : Finset ℕ) (w t₀ t₁ : ℕ → ℝ),
      (∀ n ∈ s, 0 ≤ w n) →
      |∑ n ∈ s, w n * (PSScratch.PSIndicator.saw (-t₁ n) - PSScratch.PSIndicator.saw (-t₀ n))| ≤
        2*C*(∑ h ∈ Icc 1 H, (1/(h:ℝ))*‖weightedMode s w t₁ h - weightedMode s w t₀ h‖) +
        (2*C/(H:ℝ)) * ((∑ n ∈ s, w n) + (∑ h ∈ Icc 1 H, ‖weightedMode s w t₁ h‖) +
          ∑ h ∈ Icc 1 H, ‖weightedMode s w t₀ h‖) := by
  classical
  obtain ⟨C,hC,hV⟩ := PSScratch.VaalerReduction.difference_bound
  refine ⟨C,hC,?_⟩
  intro H hH s w t₀ t₁ hw
  let D := fun (h : ℤ) => weightedMode s w t₁ (h:ℝ) - weightedMode s w t₀ (h:ℝ)
  have hd (h : ℤ) : ‖D (-h)‖ = ‖D h‖ := by
    simp only [D,Int.cast_neg,mode_neg,← map_sub,Complex.norm_conj]
  have hm (t : ℕ → ℝ) (h : ℤ) : ‖weightedMode s w t (-(h:ℝ))‖ = ‖weightedMode s w t h‖ := by
    rw [mode_neg,Complex.norm_conj]
  have hz (t : ℕ → ℝ) : ‖weightedMode s w t 0‖ = ∑ n ∈ s, w n := by
    simp only [weightedMode,zero_mul,circlePhase, mul_zero, Complex.ofReal_zero,Complex.exp_zero,mul_one]
    rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg hw)]
  have he (h : ℤ) (t : ℕ → ℝ) : (∑ n ∈ s, (w n : ℂ)* eC (-t n * h)) = weightedMode s w t (-(h:ℝ)) := by
    unfold weightedMode
    apply sum_congr rfl
    intro n _
    rw [ec_circle]
    rw [show -t n * (h:ℝ) = -(h:ℝ) * t n by ring]
  have h := hV H hH s w (fun _ => 1) (fun n => -t₀ n) (fun n => -t₁ n) hw (by simp)
  dsimp only at h
  have hdn (j : ℤ) : ‖weightedMode s w t₁ (-(j:ℝ)) - weightedMode s w t₀ (-(j:ℝ))‖ = ‖D j‖ := by
    rw [mode_neg,mode_neg,← map_sub,Complex.norm_conj]
  simp only [mul_one,mul_sub,sum_sub_distrib,he,hm,hdn] at h
  have hL : (∑ n ∈ s, (w n : ℂ) * ((PSScratch.PSIndicator.saw (-t₁ n) - PSScratch.PSIndicator.saw (-t₀ n) : ℝ):ℂ)) =
      ((∑ n ∈ s, w n*(PSScratch.PSIndicator.saw (-t₁ n) - PSScratch.PSIndicator.saw (-t₀ n)) : ℝ):ℂ) := by push_cast; rfl
  rw [hL,Complex.norm_real,Real.norm_eq_abs] at h
  have hp : (∑ j ∈ (Icc (-(H:ℤ)) H).filter (fun j => j ≠ 0), (C/|(j:ℝ)|)*‖D j‖) =
      2*C*(∑ h ∈ Icc 1 H, (1/(h:ℝ))*‖D h‖) := by
    rw [sum_filter]
    have heven (j : ℤ) : (if -j ≠ 0 then (C/|((-j:ℤ):ℝ)|)*‖D (-j)‖ else 0) =
        (if j ≠ 0 then (C/|(j:ℝ)|)*‖D j‖ else 0) := by simp [hd]
    rw [symmetric_sum H _ heven]
    simp only [ne_eq,not_true_eq_false,ite_false,zero_add]
    rw [mul_assoc]
    apply congrArg (fun z : ℝ => 2*z)
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm'
    have hm0 := (mem_Icc.mp hm').1
    have hmpos : 0 < m := by omega
    simp [hmpos.ne', abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    ring
  have hM (t : ℕ → ℝ) : (∑ j ∈ Icc (-(H:ℤ)) H, (C/(H:ℝ))*‖weightedMode s w t j‖) =
      (C/(H:ℝ)) * ((∑ n ∈ s,w n) + 2*∑ m ∈ Icc 1 H, ‖weightedMode s w t m‖) := by
    rw [← mul_sum,symmetric_sum H _ (fun j => by simp only [Int.cast_neg,hm]),Int.cast_zero,hz]
    simp
  rw [hp,hM,hM] at h
  simp only [D,Int.cast_natCast] at h
  calc
    _ ≤ _ := h
    _ = _ := by ring

/-- Vaaler plus Abel summation expressed entirely in terms of the unshifted
    phase, an absolute bound for every common endpoint, and the zero mode. -/
theorem vaaler_unshifted_interval :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b H : ℕ}, a < b → 1 ≤ H →
      ∀ {γ : ℝ}, 0 < γ → γ ≤ 1 → ∀ (w : ℕ → ℝ),
      (∀ n ∈ Ioc a b, 0 ≤ w n) → ∀ {P : ℝ}, 0 ≤ P →
      (∀ r ∈ Ioc a b, ∑ h ∈ Icc 1 H,
        ‖weightedMode (Ioc a r) w (fun n => (n:ℝ)^γ) h‖ ≤ P) →
      |∑ n ∈ Ioc a b, w n * sawDifference γ n| ≤ C *
        ((∑ n ∈ Ioc a b, w n)/(H:ℝ) + 2*P/(H:ℝ) + 4*Real.pi*((a:ℝ)+1)^(γ-1)*P) := by
  classical
  obtain ⟨C,hC,hV⟩ := vaaler_positive_modes
  refine ⟨2*C,by positivity,?_⟩
  intro a b H hab hH γ hγ hγ₁ w hw P hP hp
  let S := Icc 1 H
  let T₀ := fun h : ℕ => weightedMode (Ioc a b) w (fun n => (n:ℝ)^γ) h
  let T₁ := fun h : ℕ => weightedMode (Ioc a b) w (fun n => ((n:ℝ)+1)^γ) h
  let D := fun h : ℕ => ‖T₁ h - T₀ h‖
  let B := (2*Real.pi)*((a:ℝ)+1)^(γ-1)*P
  have h₀ : ∑ h ∈ S, ‖T₀ h‖ ≤ P := hp b (mem_Ioc.mpr ⟨hab,le_rfl⟩)
  have hΔ : ∑ h ∈ S, (1/(h:ℝ))*D h ≤ B := by
    have hd := power_phase_difference_bound hab S (fun h hh => (mem_Icc.mp hh).1)
      hγ hγ₁ (fun n => (w n : ℂ)) P hP hp
    simpa only [S,D,T₀,T₁,weightedMode,mul_sub,sum_sub_distrib,B] using hd
  have h₁ : (1/(H:ℝ))*(∑ h ∈ S, ‖T₁ h‖) ≤ B + P/(H:ℝ) := by
    calc
      _ = ∑ h ∈ S, (1/(H:ℝ))*‖T₁ h‖ := mul_sum .. 
      _ ≤ ∑ h ∈ S, ((1/(h:ℝ))*D h + (1/(H:ℝ))*‖T₀ h‖) := by
        refine sum_le_sum (fun h hh => ?_)
        have hi := mem_Icc.mp hh
        have hhr : 0 < (h : ℝ) := by exact_mod_cast hi.1
        have hd : (1/(H:ℝ))*D h ≤ (1/(h:ℝ))*D h :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hhr (by exact_mod_cast hi.2)) (norm_nonneg _)
        have hn : ‖T₁ h‖ ≤ D h + ‖T₀ h‖ := by simpa only [sub_add_cancel,D] using norm_add_le (T₁ h - T₀ h) (T₀ h)
        have ht := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 1/(H:ℝ))
        linarith only [ht,hd]
      _ = (∑ h ∈ S,(1/(h:ℝ))*D h) + (1/(H:ℝ))*(∑ h ∈ S, ‖T₀ h‖) := by rw [sum_add_distrib,mul_sum]
      _ ≤ _ := by
        refine add_le_add hΔ ?_
        simpa only [one_div,div_eq_inv_mul,mul_one] using
          mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (H:ℝ)⁻¹)
  have hv : |∑ n ∈ Ioc a b,w n*sawDifference γ n| ≤
      2*C*(∑ h ∈ S,(1/(h:ℝ))*D h) + (2*C/(H:ℝ))*((∑ n ∈ Ioc a b,w n) +
        (∑ h ∈ S, ‖T₁ h‖) + ∑ h ∈ S, ‖T₀ h‖) :=
    hV H hH _ w _ _ hw
  have hl₀ := mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 1/(H:ℝ))
  calc
    _ ≤ _ := hv
    _ = (2*C)*((∑ h ∈ S, (1/(h:ℝ))*D h) + (∑ n ∈ Ioc a b,w n)/(H:ℝ) +
        (1/(H:ℝ))*(∑ h ∈ S,‖T₁ h‖) + (1/(H:ℝ))*(∑ h ∈ S,‖T₀ h‖)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp only [B] at h₁ hΔ
      linear_combination hΔ + h₁ + hl₀

/-- Reassembling the half intervals preserves a fixed power saving in the
    truncated von Mangoldt sum. -/
theorem saw_estimate_of_half_block_power {γ q A : ℝ} {N : ℕ}
    (hq : 0 < q) (hqγ : q < γ) (hA : 0 ≤ A) (hN : 1 ≤ N)
    (hblock : ∀ X ≥ N, |∑ n ∈ Ioc (X/2) X,
      ArithmeticFunction.vonMangoldt n * sawDifference γ n| ≤ A*((X:ℝ)+1)^q) :
    MangoldtSawEstimate γ := by
  let f := fun n => ArithmeticFunction.vonMangoldt n * sawDifference γ n
  have hs (s : Finset ℕ) : ‖∑ k ∈ s, (f k : ℂ)‖ = |∑ k ∈ s, f k| := by
    rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  obtain ⟨C,_,hC⟩ := PSScratch.DyadicFourier.prefix_of_half_blocks
    (fun _ k => (f k : ℂ)) (fun k => |f k|) hq hA hN (fun _ => abs_nonneg _)
    (fun _ k => by simp only [Complex.norm_real,Real.norm_eq_abs,le_refl])
    (fun X hX _ => by rw [hs]; exact hblock X hX)
  intro ε hε
  have ht : Filter.Tendsto (fun n : ℕ => (n:ℝ)^(γ-q)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hqγ)).comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop (C/ε))
  refine ⟨K+1,?_⟩
  intro X hX
  obtain _ | m := X
  · omega
  have hm : 0 < (m:ℝ)+1 := by positivity
  have hpow := (div_le_iff₀ hε).mp (hK (m+1) (by omega))
  rw [Nat.cast_add_one] at hpow
  have h := hC m 0
  rw [hs] at h
  rw [Nat.cast_succ]
  calc
    _ ≤ C*((m:ℝ)+1)^q := h
    _ ≤ (((m:ℝ)+1)^(γ-q)*ε)*((m:ℝ)+1)^q :=
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hm.le _)
    _ = _ := by rw [mul_comm _ ε,mul_assoc,← Real.rpow_add hm,sub_add_cancel]

/-- The input consists of unshifted positive-frequency blocks, uniformly over
    their common truncation endpoint, and the real-variable estimates on the
    chosen Fourier cutoff. -/
theorem mangoldt_saw_of_dyadic_unshifted {γ q A : ℝ} {N : ℕ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hq : 0 < q) (hqγ : q < γ) (hA : 0 ≤ A) (hN : 1 ≤ N)
    (hblocks : ∀ X ≥ N, ∃ H : ℕ, 1 ≤ H ∧ ∃ P : ℝ, 0 ≤ P ∧
      (∀ r ∈ Ioc (X/2) X, ∀ j : ℕ, 2^j ≤ H →
        ∑ h ∈ Ico ((2:ℕ)^j) (2*2^j), ‖weightedMode (Ioc (X/2) r) ArithmeticFunction.vonMangoldt
          (fun n => (n:ℝ)^γ) h‖ ≤ P) ∧
      (let B := (↑(Nat.log 2 H + 1) : ℝ)*P
       (∑ n ∈ Ioc (X/2) X, ArithmeticFunction.vonMangoldt n)/(H:ℝ) + 2*B/(H:ℝ)
         + 4*Real.pi*((((X/2 : ℕ) : ℝ))+1)^(γ-1)*B ≤ A*((X:ℝ)+1)^q)) :
    MangoldtSawEstimate γ := by
  obtain ⟨C,hC,hV⟩ := vaaler_unshifted_interval
  apply saw_estimate_of_half_block_power hq hqγ (mul_nonneg hC hA) hN
  intro X hX
  obtain ⟨H,hH,P,hP,hpref,hsizes⟩ := hblocks X hX
  have hh : X/2 < X := Nat.div_lt_self (by omega) (by decide)
  have hbound := hV hh hH hγ hγ₁ ArithmeticFunction.vonMangoldt
    (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    (P := (↑(Nat.log 2 H+1) : ℝ)*P) (by positivity)
    (fun r hr => PSScratch.HarmonicDyadic.sum_le_by_blocks hH _ (fun _ => norm_nonneg _) (hpref r hr))
  exact hbound.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsizes hC)

/-- Cancellation of a fixed positive power in every unshifted frequency block
    suffices when the cutoff exceeds x^(1-γ) by a fixed positive power. -/
theorem mangoldt_saw_of_unshifted_power_saving {γ δ A : ℝ} {N : ℕ}
    (hγ₁ : γ ≤ 1) (hδ : 0 < δ) (hδγ : δ < γ) (hA : 0 ≤ A) (hN : 1 ≤ N)
    (hinput : ∀ X ≥ N, ∃ H : ℕ, 1 ≤ H ∧ ((X:ℝ)+1)^(1-γ+δ) ≤ H ∧ (H:ℝ) ≤ (X:ℝ)+1 ∧
      ∀ r ∈ Ioc (X/2) X, ∀ j : ℕ, 2^j ≤ H →
        ∑ h ∈ Ico ((2:ℕ)^j) (2*2^j), ‖weightedMode (Ioc (X/2) r) ArithmeticFunction.vonMangoldt
          (fun n => (n:ℝ)^γ) h‖ ≤ A*((X:ℝ)+1)^(1-δ)) :
    MangoldtSawEstimate γ := by
  let d := δ/2
  let L := 1/(d*Real.log 2) + 1
  let Z := Real.log 4 + 4
  let M := (2:ℝ)^(γ-1)
  have hd : 0 < d := half_pos hδ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hM : 0 < M := Real.rpow_pos_of_pos (by norm_num) _
  have hg : 0 < γ := hδ.trans hδγ
  have hq : 0 < γ - d := by dsimp [d]; linarith
  apply mangoldt_saw_of_dyadic_unshifted hg hγ₁ hq (by linarith)
    (show 0 ≤ Z + 2*(L*A) + 4*Real.pi*(L*A)/M by positivity) hN
  intro X hX
  obtain ⟨H,hH,hl,hu,hp⟩ := hinput X hX
  let x := (X:ℝ) + 1
  have hx₁ : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) X]
  have hx : 0 < x := zero_lt_one.trans_le hx₁
  have hHr : 0 < (H:ℝ) := by exact_mod_cast hH
  change x^(1-γ+δ) ≤ (H:ℝ) at hl
  change (H:ℝ) ≤ x at hu
  refine ⟨H,hH,A*x^(1-δ),mul_nonneg hA (Real.rpow_nonneg hx.le _),hp,?_⟩
  let B := (↑(Nat.log 2 H + 1) : ℝ)*(A*x^(1-δ))
  change (∑ n ∈ Ioc (X/2) X, ArithmeticFunction.vonMangoldt n)/(H:ℝ) + 2*B/(H:ℝ) +
    4*Real.pi*((((X/2 : ℕ) : ℝ))+1)^(γ-1)*B ≤ (Z+2*(L*A)+4*Real.pi*(L*A)/M)*x^(γ-d)
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  have hlcount : (↑(Nat.log 2 H + 1) : ℝ) ≤ L*x^d := by
    have hlogH := (Real.log_le_log hHr hu).trans (PSScratch.CompensatedPowerBound.log_le_rpow_div hx hd)
    have hone : 1 ≤ x^d := Real.one_le_rpow hx₁ hd.le
    have hbase := add_le_add (div_le_div_of_nonneg_right hlogH hlog2.le) hone
    exact (PSScratch.HarmonicDyadic.log_count_le hH).trans (hbase.trans_eq (by dsimp [L]; ring))
  have hB : B ≤ (L*A)*x^(1-d) := by
    calc
      _ ≤ (L*x^d)*(A*x^(1-δ)) := mul_le_mul_of_nonneg_right hlcount (by positivity)
      _ = (L*A)*(x^d*x^(1-δ)) := by ring
      _ = _ := by rw [← Real.rpow_add hx]; congr 2; dsimp [d]; ring
  have hψ : (∑ n ∈ Ioc (X/2) X, ArithmeticFunction.vonMangoldt n) ≤ Z*x := by
    have hs : Ioc (X/2) X ⊆ Ioc 0 X := by
      intro n hn; obtain ⟨l,r⟩ := mem_Ioc.mp hn; exact mem_Ioc.mpr ⟨by omega,r⟩
    calc
      _ ≤ ∑ n ∈ Ioc 0 X, ArithmeticFunction.vonMangoldt n :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = Chebyshev.psi (X:ℝ) := by simp only [Chebyshev.psi,Nat.floor_natCast]
      _ ≤ Z*(X:ℝ) := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg X)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [x]; linarith) hZ
  have hpow (u v : ℝ) (h : u - (1-γ+δ) ≤ v) : x^u/(H:ℝ) ≤ x^v := by
    calc
      _ ≤ x^u/x^(1-γ+δ) := div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) (Real.rpow_pos_of_pos hx _) hl
      _ = x^(u-(1-γ+δ)) := (Real.rpow_sub hx ..).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx₁ h
  have hmain : (∑ n ∈ Ioc (X/2) X, ArithmeticFunction.vonMangoldt n)/(H:ℝ) ≤ Z*x^(γ-d) := by
    apply (div_le_div_of_nonneg_right hψ hHr.le).trans
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hZ
    simpa only [Real.rpow_one] using hpow 1 (γ-d) (by dsimp [d]; linarith)
  have hsecond : B/(H:ℝ) ≤ (L*A)*x^(γ-d) := by
    apply (div_le_div_of_nonneg_right hB hHr.le).trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hpow _ _ (by linarith)) (mul_nonneg hL hA)
  have hhalf : x/2 ≤ ((X/2 : ℕ) : ℝ)+1 := by
    have hh : X+1 ≤ (X/2 + 1)*2 := by omega
    dsimp [x]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact_mod_cast hh
  have hfac : ((((X/2 : ℕ) : ℝ))+1)^(γ-1) ≤ x^(γ-1)/M :=
    (Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (sub_nonpos.mpr hγ₁)).trans_eq
      (Real.div_rpow hx.le (by norm_num) _)
  have hlast : ((((X/2 : ℕ) : ℝ))+1)^(γ-1)*B ≤ ((L*A)/M)*x^(γ-d) := by
    apply (mul_le_mul hfac hB hB₀ (div_nonneg (Real.rpow_nonneg hx.le _) hM.le)).trans_eq
    calc
      _ = ((L*A)/M)*(x^(γ-1)*x^(1-d)) := by ring
      _ = _ := by rw [← Real.rpow_add hx]; congr 2; ring
  linear_combination hmain + 2*hsecond + 4*Real.pi*hlast

/-- The exponential-sum hypothesis is uniform in the upper counting endpoint
    and contains only n^γ, with positive dyadic frequencies below x^(1-γ+κ).
    The internal cutoff is rounded to a natural number. -/
theorem mangoldt_saw_of_uniform_unshifted {γ κ A : ℝ} {N : ℕ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hκ : 0 < κ) (hA : 0 ≤ A)
    (hinput : ∀ X ≥ N, ∀ r ∈ Ioc (X/2) X, ∀ j : ℕ,
      (((2^j : ℕ) : ℝ)) ≤ ((X:ℝ)+1)^(1-γ+κ) →
        ∑ h ∈ Ico ((2:ℕ)^j) (2*2^j), ‖weightedMode (Ioc (X/2) r) ArithmeticFunction.vonMangoldt
          (fun n => (n:ℝ)^γ) h‖ ≤ A*((X:ℝ)+1)^(1-κ)) :
    MangoldtSawEstimate γ := by
  let δ := min κ γ / 4
  have hδ : 0 < δ := div_pos (lt_min hκ hγ) (by norm_num)
  have hdκ : 4*δ ≤ κ := by dsimp [δ]; linarith only [min_le_left κ γ]
  have hdγ : 4*δ ≤ γ := by dsimp [δ]; linarith only [min_le_right κ γ]
  have ht : Filter.Tendsto (fun X : ℕ => (X:ℝ)^δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop 2)
  apply mangoldt_saw_of_unshifted_power_saving hγ₁ hδ (by linarith) hA (show 1 ≤ max N K + 1 by omega)
  intro X hX
  let x := (X:ℝ)+1
  have hx₁ : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) X]
  have hx : 0 < x := zero_lt_one.trans_le hx₁
  have ht₂ : 2 ≤ x^δ := (hK X (by omega)).trans
    (Real.rpow_le_rpow (Nat.cast_nonneg X) (by dsimp [x]; linarith) hδ.le)
  let v := 1-γ+δ
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have h₁ : 1 ≤ x^v := Real.one_le_rpow hx₁ hv
  let H := ⌈x^v⌉₊
  have hlo : x^v ≤ (H:ℝ) := Nat.le_ceil _
  have hnat : 1 ≤ H := by exact_mod_cast h₁.trans hlo
  have hup : (H:ℝ) ≤ x^(v+δ) := by
    calc
      _ ≤ x^v+1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hx.le v)).le
      _ ≤ x^v*2 := by linarith
      _ ≤ x^v*x^δ := mul_le_mul_of_nonneg_left ht₂ (Real.rpow_nonneg hx.le v)
      _ = _ := (Real.rpow_add hx ..).symm
  have hdom : (H:ℝ) ≤ x^(1-γ+κ) :=
    hup.trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by dsimp [v]; linarith))
  have hdom₁ : (H:ℝ) ≤ x := by
    calc
      _ ≤ x^(v+δ) := hup
      _ ≤ x^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx₁ (by dsimp [v]; linarith)
      _ = x := Real.rpow_one _
  refine ⟨H,hnat,hlo,hdom₁,?_⟩
  intro r hr j hj
  have h := hinput X (by omega) r hr j ((by exact_mod_cast hj : (((2^j:ℕ):ℝ)) ≤ H).trans hdom)
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith : 1-κ ≤ 1-δ)) hA)

/-- The same reduction on the natural real-variable dyadic interval (x,y],
    x≤y≤2x, where the frequency cutoff and the power saving both use x. -/
theorem mangoldt_saw_of_paper_sums {γ κ A x₀ : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hκ : 0 < κ) (hA : 0 ≤ A)
    (hinput : ∀ x ≥ x₀, ∀ y ≥ x, y ≤ 2*x → ∀ H : ℕ, 1 ≤ H →
      (H:ℝ) ≤ x^(1-γ+κ) →
        ∑ h ∈ Ico H (2*H), ‖weightedMode (Ioc ⌊x⌋₊ ⌊y⌋₊) ArithmeticFunction.vonMangoldt
          (fun n => (n:ℝ)^γ) h‖ ≤ A*x^(1-κ)) :
    MangoldtSawEstimate γ := by
  let d := min κ 1 / 2
  let v := 1-γ+d
  have hd : 0 < d := div_pos (lt_min hκ zero_lt_one) (by norm_num)
  have hdk : 2*d ≤ κ := by dsimp [d]; linarith only [min_le_left κ 1]
  have hdone : 2*d ≤ 1 := by dsimp [d]; linarith only [min_le_right κ 1]
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have ht := (tendsto_rpow_atTop (show 0 < κ-d by linarith)).eventually_ge_atTop ((3:ℝ)^v)
  obtain ⟨U,hU⟩ := Filter.eventually_atTop.mp ht
  let M := ⌈max 1 (max x₀ U)⌉₊
  apply mangoldt_saw_of_uniform_unshifted (N := 2*M) hγ hγ₁ hd hA
  intro X hX r hr j hj
  let x := (X:ℝ)/2
  have hM : (M:ℝ) ≤ x := by
    dsimp [x]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact_mod_cast (show M*2 ≤ X by omega)
  have hbig := (Nat.le_ceil (max 1 (max x₀ U))).trans hM
  have hx₁ : 1 ≤ x := (le_max_left ..).trans hbig
  have hx₀ : x₀ ≤ x := (le_max_left ..).trans ((le_max_right ..).trans hbig)
  have hxU : U ≤ x := (le_max_right ..).trans ((le_max_right ..).trans hbig)
  have hx : 0 < x := zero_lt_one.trans_le hx₁
  have hX' : (X:ℝ) = 2*x := by dsimp [x]; ring
  have hcomp : ((X:ℝ)+1)^v ≤ x^(1-γ+κ) := by
    calc
      _ ≤ (3*x)^v := Real.rpow_le_rpow (by positivity) (by linarith only [hX',hx₁]) hv
      _ = (3:ℝ)^v*x^v := Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hx.le
      _ ≤ x^(κ-d)*x^v := mul_le_mul_of_nonneg_right (hU x hxU) (Real.rpow_nonneg hx.le _)
      _ = x^(1-γ+κ) := by rw [← Real.rpow_add hx]; congr 1; dsimp [v]; ring
  have hfloor : ⌊x⌋₊ = X/2 := PSScratch.CompensatedPowerBound.floor_half_nat X
  obtain ⟨hr₁,hr₂⟩ := mem_Ioc.mp hr
  have hxy : x ≤ r := by
    rw [← hfloor] at hr₁
    exact (Nat.lt_of_floor_lt hr₁).le
  have hyx : (r:ℝ) ≤ 2*x := by rw [← hX']; exact_mod_cast hr₂
  have h := hinput x hx₀ r hxy hyx (2^j) (Nat.one_le_pow j 2 (by norm_num)) (hj.trans hcomp)
  rw [hfloor,Nat.floor_natCast] at h
  apply h.trans (mul_le_mul_of_nonneg_left _ hA)
  calc
    _ ≤ x^(1-d) := Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
    _ ≤ _ := Real.rpow_le_rpow hx.le (by linarith only [hX',hx₁]) (by linarith)

end
end RivatSargos2001
