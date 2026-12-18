import Mathlib
open Finset MeasureTheory Filter
open scoped Interval ComplexConjugate Topology
noncomputable section
namespace MS18
-- Adapted from DigitalSparseWeightSlices and PacketExponentialMoment
def evalDigits (b : ℕ) (I : Finset ℕ) : ℕ :=
  ∑ i ∈ I, b ^ i

lemma sum_pow_range_lt {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    (∑ i ∈ Finset.range k, b ^ i) < b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have h2 : 2 * b ^ k ≤ b * b ^ k := Nat.mul_le_mul_right (b ^ k) hb
    omega

lemma evalDigits_lt_pow {b k : ℕ} (hb : 2 ≤ b) {I : Finset ℕ} (hI : I ⊆ Finset.range k) :
    evalDigits b I < b ^ k :=
  (Finset.sum_le_sum_of_subset hI).trans_lt (sum_pow_range_lt hb k)

lemma evalDigits_div_pow_mod {b : ℕ} (hb : 2 ≤ b) (I : Finset ℕ) (i : ℕ) :
    (evalDigits b I / b ^ i) % b = if i ∈ I then 1 else 0 := by
  have hb0 : 0 < b ^ i := pow_pos (by omega) i
  have hsplit : evalDigits b I =
      evalDigits b (I.filter (fun u => u < i)) + evalDigits b (I.filter (fun u => i ≤ u)) := by
    unfold evalDigits
    exact (Finset.sum_filter_add_sum_filter_not I (fun u => u < i) (fun u => b ^ u)).symm.trans
      (by congr 2; ext u; simp)
  have hlt : evalDigits b (I.filter (fun u => u < i)) < b ^ i := by
    apply evalDigits_lt_pow hb
    intro u hu
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
  let q : ℕ := ∑ u ∈ I.filter (fun u => i < u), b ^ (u - (i + 1))
  let d : ℕ := if i ∈ I then 1 else 0
  have hge : evalDigits b (I.filter (fun u => i ≤ u)) = (d + b * q) * b ^ i := by
    have hpart : I.filter (fun u => i ≤ u) =
        (if i ∈ I then ({i} : Finset ℕ) else ∅) ∪ I.filter (fun u => i < u) := by
      ext u
      by_cases hi : i ∈ I
      · simp only [hi, ite_true, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨huI, hui⟩
          by_cases heq : u = i
          · exact Or.inl heq
          · exact Or.inr ⟨huI, lt_of_le_of_ne hui (Ne.symm heq)⟩
        · rintro (rfl | ⟨huI, hui⟩)
          · exact ⟨hi, le_rfl⟩
          · exact ⟨huI, hui.le⟩
      · simp only [hi, ite_false, Finset.empty_union, Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, lt_of_le_of_ne h2 (fun he => hi (he ▸ h1))⟩,
          fun ⟨h1, h2⟩ => ⟨h1, h2.le⟩⟩
    have hdisj : Disjoint (if i ∈ I then ({i} : Finset ℕ) else ∅) (I.filter (fun u => i < u)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have hgt := (Finset.mem_filter.mp hu2).2
      by_cases hi : i ∈ I
      · simp [hi] at hu1; omega
      · simp [hi] at hu1
    unfold evalDigits
    rw [hpart, Finset.sum_union hdisj]
    have hmid : (∑ u ∈ (if i ∈ I then ({i} : Finset ℕ) else ∅), b ^ u) = d * b ^ i := by
      by_cases hi : i ∈ I <;> simp [d, hi]
    have hhi : (∑ u ∈ I.filter (fun u => i < u), b ^ u) = b * q * b ^ i := by
      dsimp only [q]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hgt : i + 1 ≤ u := (Finset.mem_filter.mp hu).2
      have heq : u = (u - (i + 1)) + i + 1 := by omega
      calc
        b ^ u = b ^ ((u - (i + 1)) + i + 1) := by rw [← heq]
        _ = b * b ^ (u - (i + 1)) * b ^ i := by
          rw [pow_succ', pow_add]
          ring
    rw [hmid, hhi, add_mul]
  rw [hsplit, hge, Nat.add_mul_div_right _ _ hb0, Nat.div_eq_of_lt hlt, zero_add,
    Nat.add_mul_mod_self_left]
  have hd : d < b := by dsimp [d]; split_ifs <;> omega
  exact Nat.mod_eq_of_lt hd

lemma evalDigits_injective {b : ℕ} (hb : 2 ≤ b) : Function.Injective (evalDigits b) := by
  intro I J hIJ
  ext i
  have h := congrArg (fun n => (n / b ^ i) % b) hIJ
  rw [evalDigits_div_pow_mod hb, evalDigits_div_pow_mod hb] at h
  by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;> simp [hi, hj] at h ⊢


def orb (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun t => g t + orb g n (2*t)

theorem orb_cont {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) : Continuous (orb g n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact hg.add (ih.comp (continuous_const.mul continuous_id))

theorem orb_period {g : ℝ → ℝ} (hg : ∀ t, g (t+1) = g t) (n : ℕ) (t : ℝ) :
    orb g n (t+1) = orb g n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [orb, hg, show 2*(t+1)=2*t+1+1 by ring, ih]

theorem halves (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0:ℝ)..1, f t) =
      (1/2:ℝ)*(∫ t in (0:ℝ)..1, f ((1/2)*t) + f ((1/2)*t + 1/2)) := by
  have h1 := intervalIntegral.integral_comp_mul_left (a:=(0:ℝ)) (b:=1) f (by norm_num : (1/2:ℝ) ≠ 0)
  have h2 := intervalIntegral.integral_comp_mul_add (a:=(0:ℝ)) (b:=1) f (by norm_num : (1/2:ℝ) ≠ 0) (1/2)
  rw [intervalIntegral.integral_add (by exact (hf.comp (continuous_const.mul continuous_id)).intervalIntegrable ..)
    (by exact (hf.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable ..)]
  rw [h1,h2]
  norm_num
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hf.intervalIntegrable (0:ℝ) (1/2)) (hf.intervalIntegrable (1/2) (1:ℝ))
  linarith only [h]

def g0 (u : ℝ) : ℝ := Real.cos (2*Real.pi*u)

theorem g0_cont : Continuous g0 := by unfold g0; fun_prop

theorem g0_period (t : ℝ) : g0 (t+1) = g0 t := by
  unfold g0
  rw [show 2*Real.pi*(t+1) = 2*Real.pi*t + 2*Real.pi by ring, Real.cos_add_two_pi]

theorem orb_g0_eq (m : ℕ) (v : ℝ) :
    orb g0 m v = ∑ j ∈ Finset.range m, Real.cos (2*Real.pi*(2:ℝ)^j*v) := by
  induction m generalizing v with
  | zero => simp [orb]
  | succ m ih =>
      show orb g0 (m+1) v = ∑ j ∈ Finset.range (m+1), Real.cos (2*Real.pi*(2:ℝ)^j*v)
      have horb : orb g0 (m+1) v = g0 v + orb g0 m (2*v) := by simp only [orb]
      rw [horb, Finset.sum_range_succ', ih (2*v)]
      have h1 : g0 v = Real.cos (2*Real.pi*(2:ℝ)^(0:ℕ)*v) := by simp [g0]
      have h2 : ∀ k ∈ Finset.range m, Real.cos (2*Real.pi*(2:ℝ)^k*(2*v))
          = Real.cos (2*Real.pi*(2:ℝ)^(k+1)*v) := by
        intro k _
        have hk : 2*Real.pi*(2:ℝ)^k*(2*v) = 2*Real.pi*(2:ℝ)^(k+1)*v := by
          rw [pow_succ]; ring
        rw [hk]
      have h3 : (∑ j ∈ Finset.range m, Real.cos (2*Real.pi*(2:ℝ)^j*(2*v)))
          = ∑ k ∈ Finset.range m, Real.cos (2*Real.pi*(2:ℝ)^(k+1)*v) := Finset.sum_congr rfl h2
      rw [h1, h3]
      ring

theorem moment_bound (m : ℕ) (s : ℝ) :
    (∫ t in (0:ℝ)..1, Real.exp (s * orb g0 m t)) ≤ (Real.cosh s)^m := by
  induction m with
  | zero =>
      have h0 : (∫ t in (0:ℝ)..1, Real.exp (s * orb g0 0 t)) = 1 := by
        have hc : (fun t => Real.exp (s * orb g0 0 t)) = fun _ => (1:ℝ) := by
          funext t; simp [orb]
        rw [hc, intervalIntegral.integral_const]
        norm_num [smul_eq_mul]
      have h1 : (1:ℝ) ≤ (Real.cosh s)^(0:ℕ) := by
        rw [pow_zero]
      exact h0.le.trans h1
  | succ m ih =>
      have hf : Continuous (fun t => Real.exp (s * orb g0 (m+1) t)) :=
        Real.continuous_exp.comp (continuous_const.mul (orb_cont g0_cont (m+1)))
      have hc1 : Continuous (fun t : ℝ => (1/2:ℝ)*t) := continuous_const.mul continuous_id
      have hc2 : Continuous (fun t : ℝ => (1/2:ℝ)*t + 1/2) := hc1.add continuous_const
      have hf2 : Continuous (fun t => Real.exp (s * orb g0 (m+1) ((1/2)*t))
            + Real.exp (s * orb g0 (m+1) ((1/2)*t + 1/2))) :=
        (hf.comp hc1).add (hf.comp hc2)
      have hg2 : Continuous (fun t => 2 * Real.cosh s * Real.exp (s * orb g0 m t)) :=
        continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (orb_cont g0_cont m)))
      have pair (t : ℝ) : Real.exp (s * orb g0 (m+1) ((1/2)*t))
            + Real.exp (s * orb g0 (m+1) ((1/2)*t + 1/2))
          ≤ 2 * Real.cosh s * Real.exp (s * orb g0 m t) := by
        have hg1 : g0 ((1/2)*t) = Real.cos (Real.pi * t) := by
          unfold g0
          rw [show 2*Real.pi*((1/2)*t) = Real.pi*t by ring]
        have hg3 : g0 ((1/2)*t + 1/2) = -(Real.cos (Real.pi * t)) := by
          unfold g0
          rw [show 2*Real.pi*((1/2)*t + 1/2) = Real.pi*t + Real.pi by ring, Real.cos_add_pi]
        have ho1 : orb g0 m (2*((1/2)*t)) = orb g0 m t := by
          rw [show 2*((1/2)*t) = t by ring]
        have ho2 : orb g0 m (2*((1/2)*t + 1/2)) = orb g0 m t := by
          rw [show 2*((1/2)*t + 1/2) = t + 1 by ring, orb_period g0_period m t]
        have e1 : orb g0 (m+1) ((1/2)*t) = Real.cos (Real.pi*t) + orb g0 m t := by
          have h : orb g0 (m+1) ((1/2)*t) = g0 ((1/2)*t) + orb g0 m (2*((1/2)*t)) := by
            simp only [orb]
          rw [h, hg1, ho1]
        have e2 : orb g0 (m+1) ((1/2)*t + 1/2)
            = -(Real.cos (Real.pi*t)) + orb g0 m t := by
          have h : orb g0 (m+1) ((1/2)*t + 1/2)
              = g0 ((1/2)*t + 1/2) + orb g0 m (2*((1/2)*t + 1/2)) := by
            simp only [orb]
          rw [h, hg3, ho2]
        rw [e1, e2]
        have hsum : Real.exp (s * (Real.cos (Real.pi*t) + orb g0 m t))
              + Real.exp (s * (-(Real.cos (Real.pi*t)) + orb g0 m t))
            = (Real.exp (s * Real.cos (Real.pi*t)) + Real.exp (-(s * Real.cos (Real.pi*t))))
              * Real.exp (s * orb g0 m t) := by
          simp only [mul_add, Real.exp_add, mul_neg]
          ring
        rw [hsum]
        have hcc : Real.exp (s * Real.cos (Real.pi*t)) + Real.exp (-(s * Real.cos (Real.pi*t)))
            = 2 * Real.cosh (s * Real.cos (Real.pi*t)) := by
          rw [Real.cosh_eq]; ring
        have hcos : Real.cosh (s * Real.cos (Real.pi*t)) ≤ Real.cosh s := by
          rw [Real.cosh_le_cosh, abs_mul]
          calc |s| * |Real.cos (Real.pi*t)| ≤ |s| * 1 :=
                  mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg s)
            _ = |s| := by ring
        rw [hcc]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      have hX : (∫ t in (0:ℝ)..1, (Real.exp (s * orb g0 (m+1) ((1/2)*t))
            + Real.exp (s * orb g0 (m+1) ((1/2)*t + 1/2))))
          ≤ 2 * Real.cosh s * (∫ t in (0:ℝ)..1, Real.exp (s * orb g0 m t)) := by
        have him := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1) (by norm_num)
          (hf2.intervalIntegrable 0 1) (hg2.intervalIntegrable 0 1) (fun t _ => pair t)
        rw [intervalIntegral.integral_const_mul] at him
        exact him
      have hhalf : (∫ t in (0:ℝ)..1, Real.exp (s * orb g0 (m+1) t))
          = (1/2:ℝ) * (∫ t in (0:ℝ)..1, (Real.exp (s * orb g0 (m+1) ((1/2)*t))
            + Real.exp (s * orb g0 (m+1) ((1/2)*t + 1/2)))) :=
        halves (fun t => Real.exp (s * orb g0 (m+1) t)) hf
      calc (∫ t in (0:ℝ)..1, Real.exp (s * orb g0 (m+1) t))
          = (1/2:ℝ) * (∫ t in (0:ℝ)..1, (Real.exp (s * orb g0 (m+1) ((1/2)*t))
              + Real.exp (s * orb g0 (m+1) ((1/2)*t + 1/2)))) := hhalf
        _ ≤ (1/2:ℝ) * (2 * Real.cosh s * (∫ t in (0:ℝ)..1, Real.exp (s * orb g0 m t))) :=
            mul_le_mul_of_nonneg_left hX (by norm_num)
        _ = Real.cosh s * (∫ t in (0:ℝ)..1, Real.exp (s * orb g0 m t)) := by ring
        _ ≤ Real.cosh s * (Real.cosh s)^m :=
            mul_le_mul_of_nonneg_left ih (Real.cosh_pos s).le
        _ = (Real.cosh s)^(m+1) := by rw [pow_succ]; ring

def wave (x : ℝ) := Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)

lemma wave_zero : wave 0 = 1 := by
  simp [wave]

lemma wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma wave_int (z : ℤ) : wave (z : ℝ) = 1 := by
  unfold wave
  convert Complex.exp_int_mul_two_pi_mul_I z using 1
  congr 1
  push_cast
  ring

lemma wave_add_nat (x : ℝ) (a : ℕ) : wave (x + (a : ℝ)) = wave x := by
  rw [wave_add, show (a : ℝ) = ((a : ℤ) : ℝ) by simp, wave_int, mul_one]

lemma wave_neg (x : ℝ) : wave (-x) = starRingEnd ℂ (wave x) := by
  unfold wave
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma wave_continuous : Continuous wave := by
  unfold wave
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)

lemma integral_wave_int (m : ℤ) :
    (∫ t in (0 : ℝ)..1, wave ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [wave_zero]
  · simp only [hm, ite_false]
    let c : ℂ := ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp [c]
      apply mul_ne_zero
      · exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
          (Int.cast_ne_zero.mpr hm))
      · exact Complex.I_ne_zero
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => c⁻¹ * Complex.exp (c * (x : ℂ))) (wave ((m : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 := h1.cexp.const_mul c⁻¹
      have hcancel : c⁻¹ * (Complex.exp (c * (t : ℂ)) * c) = wave ((m : ℝ) * t) := by
        have hcc : c⁻¹ * (Complex.exp (c * (t : ℂ)) * c) = Complex.exp (c * (t : ℂ)) := by
          calc
            c⁻¹ * (Complex.exp (c * (t : ℂ)) * c)
              = (c⁻¹ * c) * Complex.exp (c * (t : ℂ)) := by ring
            _ = 1 * Complex.exp (c * (t : ℂ)) := by rw [inv_mul_cancel₀ hc]
            _ = Complex.exp (c * (t : ℂ)) := one_mul _
        rw [hcc]
        dsimp [wave, c]
        congr 1
        push_cast
        ring
      exact hcancel ▸ h2
    have hint : IntervalIntegrable (fun t : ℝ => wave ((m : ℝ) * t)) volume 0 1 :=
      (wave_continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable (μ := volume) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have he1 : Complex.exp (c * (1 : ℂ)) = wave (m : ℝ) := by
      dsimp [wave, c]
      congr 1
      push_cast
      ring
    have he0 : Complex.exp (c * (0 : ℂ)) = 1 := by simp
    rw [Complex.ofReal_one, Complex.ofReal_zero, he1, he0, wave_int, sub_self]


def W (n : ℕ) (x : ℝ) : ℂ := ∑ i ∈ range n, wave ((↑(2^i : ℕ) : ℝ)*x)
def Z (n : ℕ) (z : ℝ) := ∫ x in (0:ℝ)..1, Real.exp (z * (W n x).re)
def L (z : ℝ) (a : ℝ → ℝ) (x : ℝ) := (1/2 : ℝ) *
  (Real.exp (z * g0 (x/2)) * a (x/2) + Real.exp (z * g0 ((x+1)/2)) * a ((x+1)/2))
lemma wre (n : ℕ) (x : ℝ) : (W n x).re = orb g0 n x := by
  rw [W, Complex.re_sum, orb_g0_eq]
  refine sum_congr rfl fun i _ => ?_
  have hh (t : ℝ) : (wave t).re = Real.cos (2*Real.pi*t) := by simp [wave, Complex.exp_re]
  rw [hh]; push_cast; ring

def wt (a : ℕ) := (Nat.digits 2 a).sum
lemma ws (a : ℕ) : wt a = a % 2 + wt (a/2) := by
  unfold wt
  by_cases h : a = 0
  · simp [h]
  rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero h), List.sum_cons]

lemma carry (k a b c : ℕ) (hk : a+b+c ≤ k) (hc : c ≤ 1) :
    wt (a+b+c) ≤ wt a + wt b + c := by
  induction k generalizing a b c with
  | zero => simp [show a = 0 by omega, show b = 0 by omega, show c = 0 by omega, wt]
  | succ k ih =>
    let r := (a % 2 + b % 2 + c)/2
    have e : (a+b+c)/2 = a/2 + b/2 + r := by unfold r; omega
    have h := ih (a/2) (b/2) r (by omega) (by unfold r; omega)
    rw [ws (a+b+c), ws a, ws b, e]
    unfold r at *
    omega

lemma rep (k a : ℕ) (ha : a < 2^k) :
    ∃ J ⊆ range k, J.card = wt a ∧ evalDigits 2 J = a := by
  induction k generalizing a with
  | zero =>
    simp only [pow_zero] at ha
    exact ⟨∅, by simp, by simp [show a = 0 by omega, wt], by simp [show a = 0 by omega, evalDigits]⟩
  | succ k ih =>
    rw [pow_succ] at ha
    obtain ⟨J,hJ,hc,he⟩ := ih (a/2) (by omega)
    let K := J.image Nat.succ
    have hs : K ⊆ range (k+1) := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.succ_lt_succ (mem_range.mp (hJ hy)))
    have h0 : 0 ∉ K := by simp [K]
    have hk : K.card = wt (a/2) := (card_image_of_injective _ Nat.succ_injective).trans hc
    have hv : evalDigits 2 K = a/2 * 2 := by
      unfold evalDigits K
      rw [sum_image Nat.succ_injective.injOn]
      simp_rw [pow_succ]
      rw [← sum_mul, ← show evalDigits 2 J = ∑ i ∈ J, 2^i from rfl, he]
    rw [ws]
    by_cases h : a % 2 = 0
    · exact ⟨K,hs,by omega,by omega⟩
    · refine ⟨insert 0 K, insert_subset (by simp) hs, by rw [card_insert_of_notMem h0]; omega, ?_⟩
      unfold evalDigits at *
      rw [sum_insert h0, pow_zero]
      omega

lemma bits (n d s : ℕ) (A : Finset ℕ) (hs : 1 ≤ s)
    (h : ∀ a ∈ A, a < 2^n ∧ wt a ≤ d) :
    ((Fintype.piFinset (fun _ : Fin s => A)).image (fun f => univ.sum f)).card ≤
      ∑ j ∈ range (s*d+1), Nat.choose (n+Nat.clog 2 s) j := by
  let k := n + Nat.clog 2 s
  let T := fun j => ((range k).powersetCard j).image (evalDigits 2)
  refine le_trans (card_le_card (t := (range (s*d+1)).biUnion T) ?_)
    (card_biUnion_le.trans (sum_le_sum fun j _ => card_image_le.trans (by simp [k])))
  intro x hx
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
  have ha (i : Fin s) := h _ (Fintype.mem_piFinset.mp hf i)
  have : NeZero s := ⟨by omega⟩
  have lt : ∑ i, f i < 2^k := by
    refine (sum_lt_sum_of_nonempty univ_nonempty (fun i _ => (ha i).1)).trans_le ?_
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, k, pow_add]
    rw [mul_comm s]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) s)
  have bound (S : Finset (Fin s)) : wt (S.sum f) ≤ S.card*d := by
    induction S using Finset.induction_on with
    | empty => simp [wt]
    | @insert i S hi ih =>
      rw [sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul]
      have t := carry (f i + S.sum f) (f i) (S.sum f) 0 (by omega) (by decide)
      have := (ha i).2
      simp only [add_zero] at t
      exact t.trans (by omega)
  obtain ⟨J,hJ,hc,he⟩ := rep k _ lt
  exact mem_biUnion.mpr ⟨wt (univ.sum f), mem_range.mpr (Nat.lt_succ_of_le (by simpa using bound univ)),
    mem_image.mpr ⟨J,mem_powersetCard.mpr ⟨hJ,hc⟩,he⟩⟩

lemma lc (z : ℝ) {a : ℝ → ℝ} (ha : Continuous a) : Continuous (L z a) := by
  unfold L g0
  fun_prop

lemma lit (z : ℝ) (n : ℕ) {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous ((L z)^[n] a) := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [Function.iterate_succ_apply']; exact lc z ih

lemma dual (z : ℝ) (n : ℕ) {a : ℝ → ℝ} (ha : Continuous a) :
    (∫ x in (0:ℝ)..1, ((L z)^[n] a) x) =
      ∫ x in (0:ℝ)..1, Real.exp (z * orb g0 n x) * a x := by
  induction n generalizing a with
  | zero => simp [orb]
  | succ n ih =>
    rw [Function.iterate_succ, Function.comp_apply, ih (lc z ha),
      halves (fun x => Real.exp (z * orb g0 (n+1) x) * a x)
        ((Real.continuous_exp.comp (continuous_const.mul (orb_cont g0_cont _))).mul ha),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [orb, show (1/2:ℝ)*t = t/2 by ring, show t/2+1/2=(t+1)/2 by ring,
      show 2*(t/2)=t by ring, show 2*((t+1)/2)=t+1 by ring, orb_period g0_period,
      mul_add, Real.exp_add, L]
    ring

lemma zid (z : ℝ) (n : ℕ) :
    (∫ x in (0:ℝ)..1, ((L z)^[n] (fun _ => 1)) x) = Z n z := by
  rw [dual z n continuous_const]
  simp only [Z, wre, mul_one]

lemma lower (z : ℝ) (hz : 0 ≤ z) (n : ℕ) (x : ℝ) :
    (2:ℝ)^(-(n:ℤ)) * Real.exp (n*z - (2*Real.pi^2/3)*z*x^2) ≤
    ((L z)^[n] (fun _ => 1)) x := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul, zero_mul, zero_sub, Function.iterate_zero_apply]
    exact Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))
  | succ n ih =>
    rw [Function.iterate_succ_apply', L]
    have hp (t : ℝ) : 0 ≤ ((L z)^[n] (fun _ => 1)) t := le_trans (by positivity) (ih t)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (ih (x/2)) (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (hp ((x+1)/2)))) (by norm_num : (0:ℝ) ≤ 1/2))
    rw [Nat.cast_succ, neg_add, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_neg_one,
      Nat.cast_succ, mul_left_comm (Real.exp _), ← Real.exp_add, ← mul_assoc, one_div,
      mul_comm ((2:ℝ)^(-(n:ℤ))) (2:ℝ)⁻¹]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    unfold g0
    linarith only [mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos
      (x := 2*Real.pi*(x/2))) hz]

lemma lowZ (n : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    (2:ℝ)^(-(n:ℤ)) * Real.exp (n*z - (2*Real.pi^2/3)*z) ≤ Z n z := by
  rw [← zid]
  have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    (intervalIntegrable_const (c := (2:ℝ)^(-(n:ℤ)) * Real.exp (n*z - (2*Real.pi^2/3)*z)))
    ((lit z n (continuous_const (y := (1:ℝ)))).intervalIntegrable ..)
  suffices hh : ∀ x ∈ Set.Icc (0:ℝ) 1, (2:ℝ)^(-(n:ℤ)) * Real.exp (n*z - (2*Real.pi^2/3)*z) ≤
      ((L z)^[n] (fun _ => 1)) x by simpa using h hh
  intro x hx
  refine le_trans ?_ (lower z hz n x)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  exact sub_le_sub_left (mul_le_of_le_one_right (by positivity) (by nlinarith [hx.1,hx.2])) _

lemma lm (z c : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    L z (fun t => c * v t) x = c * L z v x := by unfold L; ring
lemma mono (z : ℝ) {v w : ℝ → ℝ} (h : ∀ t, v t ≤ w t) (x : ℝ) :
    L z v x ≤ L z w x := by
  unfold L
  gcongr <;> apply h
lemma compareZ (n : ℕ) (z m M a b : ℝ) (v : ℝ → ℝ)
    (hm : 0 < m) (hv : ∀ x, m ≤ v x ∧ v x ≤ M) (ha : 0 ≤ a)
    (h : ∀ x, a*v x ≤ L z v x ∧ L z v x ≤ b*v x) :
    m/M*a^n ≤ Z n z ∧ Z n z ≤ M/m*b^n := by
  have hM := hm.trans_le ((hv 0).1.trans (hv 0).2)
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_left
    ((mul_nonneg ha (hm.le.trans (hv 0).1)).trans ((h 0).1.trans (h 0).2)) (hm.trans_le (hv 0).1)
  let u := fun n => (L z)^[n] (fun _ => 1)
  have aux (k : ℕ) (x : ℝ) : a^k/M*v x ≤ u k x ∧ u k x ≤ b^k/m*v x := by
    induction k generalizing x with
    | zero =>
      simp only [u, Function.iterate_zero_apply, pow_zero, one_div, inv_mul_eq_div]
      exact ⟨(div_le_one hM).mpr (hv x).2, (one_le_div hm).mpr (hv x).1⟩
    | succ k ih =>
      have eq : u (k+1) x = L z (u k) x := by unfold u; rw [Function.iterate_succ_apply']
      rw [eq]
      constructor
      · refine le_trans ?_ (mono z (fun t => (ih t).1) x)
        rw [lm, pow_succ, show a^k*a/M*v x = a^k/M*(a*v x) by ring]
        exact mul_le_mul_of_nonneg_left (h x).1 (by positivity)
      · refine le_trans (mono z (fun t => (ih t).2) x) ?_
        rw [lm, pow_succ, show b^k*b/m*v x = b^k/m*(b*v x) by ring]
        exact mul_le_mul_of_nonneg_left (h x).2 (by positivity)
  rw [← zid]
  have hu : IntervalIntegrable (u n) volume 0 1 := (lit z n continuous_const).intervalIntegrable ..
  constructor
  · have hl (x : ℝ) : m/M*a^n ≤ u n x := by
      rw [show m/M*a^n = a^n/M*m by ring]
      exact (mul_le_mul_of_nonneg_left (hv x).1 (by positivity)).trans (aux n x).1
    simpa [u] using intervalIntegral.integral_mono (by norm_num : (0:ℝ) ≤ 1) intervalIntegrable_const hu hl
  · have hr (x : ℝ) : u n x ≤ M/m*b^n := by
      rw [show M/m*b^n = b^n/m*M by ring]
      exact (aux n x).2.trans (mul_le_mul_of_nonneg_left (hv x).2 (by positivity))
    simpa [u] using intervalIntegral.integral_mono (by norm_num : (0:ℝ) ≤ 1) hu intervalIntegrable_const hr

inductive P : (ℝ → ℂ) → Prop
| zero : P (fun _ => 0)
| atom (k : ℤ) : P (fun x => wave (k*x))
| plus {f g} : P f → P g → P (fun x => f x + g x)
| scale {f} (c : ℝ) : 0 ≤ c → P f → P (fun x => (c:ℂ)*f x)

variable {f g : ℝ → ℂ}
lemma P.cont (h : P f) : Continuous f := by
  induction h with
  | zero => exact continuous_const
  | atom k => exact wave_continuous.comp (continuous_const.mul continuous_id)
  | plus _ _ a b => exact a.add b
  | scale _ _ _ a => exact continuous_const.mul a

lemma P.int (h : P f) : 0 ≤ (∫ x in (0:ℝ)..1, f x).re := by
  induction h with
  | zero => simp
  | atom k => rw [integral_wave_int]; split <;> simp
  | plus h k a b =>
    rw [intervalIntegral.integral_add (h.cont.intervalIntegrable ..) (k.cont.intervalIntegrable ..),
      Complex.add_re]
    exact add_nonneg a b
  | scale c hc _ a =>
    rw [intervalIntegral.integral_const_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hc a

lemma P.conjugate (h : P f) : P (fun x => conj (f x)) := by
  induction h with
  | zero => simpa using P.zero
  | atom k => simpa only [Int.cast_neg, neg_mul, wave_neg] using P.atom (-k)
  | plus _ _ a b => simp only [map_add]; exact a.plus b
  | scale c hc _ a => simp only [map_mul, Complex.conj_ofReal]; exact a.scale c hc

lemma P.mul (h : P f) (k : P g) : P (fun x => f x * g x) := by
  induction h with
  | zero => simpa using P.zero
  | plus _ _ a b => simp only [add_mul]; exact a.plus b
  | scale c hc _ a => simp only [mul_assoc]; exact a.scale c hc
  | atom i =>
    induction k with
    | zero => simpa using P.zero
    | plus _ _ a b => simp only [mul_add]; exact a.plus b
    | scale c hc _ a =>
      simpa only [mul_left_comm (c:ℂ)] using a.scale c hc
    | atom j => simpa only [Int.cast_add, add_mul, wave_add] using P.atom (i+j)

lemma P.pow (h : P f) (n : ℕ) : P (fun x => f x ^ n) := by
  induction n with
  | zero => simpa [wave_zero] using P.atom 0
  | succ n ih => simp only [pow_succ]; exact ih.mul h

lemma P.sum {α : Type} (S : Finset α) (F : α → ℝ → ℂ) (h : ∀ i ∈ S, P (F i)) :
    P (fun x => ∑ i ∈ S, F i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using P.zero
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).plus (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma P.diffpow (h : P f) (k : P g) (e : P (fun x => g x - f x)) (n : ℕ) :
    P (fun x => g x ^ n - f x ^ n) := by
  induction n with
  | zero => simpa using P.zero
  | succ n ih =>
    convert (ih.mul k).plus ((h.pow n).mul e) using 1
    ext1 x
    ring

def sqI (f : ℝ → ℂ) := ∫ x in (0:ℝ)..1, ‖f x‖^2
lemma sqEq (f : ℝ → ℂ) : (sqI f : ℂ) = ∫ x in (0:ℝ)..1, f x * conj (f x) := by
  simp only [sqI, Complex.mul_conj, Complex.normSq_eq_norm_sq, intervalIntegral.integral_ofReal]

lemma cmp (h : P f) (k : P g) (e : P (fun x => g x - f x)) : sqI f ≤ sqI g := by
  have hp : P (fun x => g x * conj (g x) - f x * conj (f x)) := by
    convert (e.mul k.conjugate).plus (h.mul e.conjugate) using 1
    ext1 x
    rw [map_sub]
    ring
  have t := hp.int
  rw [intervalIntegral.integral_sub ((k.mul k.conjugate).cont.intervalIntegrable ..)
    ((h.mul h.conjugate).cont.intervalIntegrable ..), ← sqEq, ← sqEq, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_re] at t
  exact sub_nonneg.mp t

lemma pw (n : ℕ) : P (W n) := by
  apply P.sum (range n) (fun i x => wave ((↑(2^i : ℕ) : ℝ)*x))
  intro i _
  simpa using P.atom (↑(2^i : ℕ))

def term (f : ℝ → ℂ) (m : ℕ) (x : ℝ) := f x ^ m / (m.factorial : ℂ)
def partialExp (f : ℝ → ℂ) (n : ℕ) (x : ℝ) := ∑ i ∈ range n, term f i x

lemma pt {f : ℝ → ℂ} (h : P f) (m : ℕ) : P (term f m) := by
  unfold term
  simpa only [term, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul] using
    (h.pow m).scale (m.factorial : ℝ)⁻¹ (by positivity)

lemma ps {f : ℝ → ℂ} (h : P f) (n : ℕ) : P (partialExp f n) :=
  P.sum _ (term f) (fun i _ => pt h i)

lemma expcmp {f : ℝ → ℂ} (h : P f) (m : ℕ) :
    sqI (term f m) ≤ sqI (fun x => Complex.exp (f x)) := by
  have hlim : Tendsto (fun n => sqI (partialExp f n)) atTop
      (𝓝 (sqI (fun x => Complex.exp (f x)))) := by
    simp only [sqI, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    refine tendsto_integral_of_dominated_convergence (fun x => Real.exp ‖f x‖ ^ 2)
      (fun n => ((ps h n).cont.norm.pow 2).aestronglyMeasurable)
      (show IntegrableOn (fun x => Real.exp ‖f x‖ ^ 2) (Set.Ioc (0:ℝ) 1) volume from
        (show Continuous (fun x => Real.exp ‖f x‖ ^ 2) from (Real.continuous_exp.comp h.cont.norm).pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (norm_sum_le _ _).trans ?_
      simp only [term, norm_div, norm_pow, Complex.norm_natCast, Real.exp_eq_exp_ℝ]
      have ht := NormedSpace.expSeries_div_hasSum_exp ‖f x‖
      rw [← ht.tsum_eq]
      exact ht.summable.sum_le_tsum _ (fun i _ => by positivity)
    · simp only [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp (f x)).tendsto_sum_nat.norm.pow 2
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop m] with n hn
  apply cmp (pt h m) (ps h n)
  have ht := P.sum ((range n).erase m) (term f) (fun i _ => pt h i)
  simpa only [sum_erase_eq_sub (mem_range.mpr hn), partialExp] using ht

lemma em (n m : ℕ) (z : ℝ) (hz : 0 < z) :
    (∫ x in (0:ℝ)..1, ‖W n x‖ ^ (2*m)) ≤ Z n z * (m.factorial:ℝ)^2 * (2/z)^(2*m) := by
  let f := fun x => ((z/2:ℝ):ℂ)*W n x
  have hf : P f := (pw n).scale _ (by positivity)
  have he : sqI (fun x => Complex.exp (f x)) = Z n z := by
    unfold sqI Z
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [Complex.norm_exp, sq, ← Real.exp_add]
    simp only [f, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    congr 1
    ring
  have h := expcmp hf m
  rw [he] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (by positivity : 0 ≤ (2/z)^(2*m)))
  unfold sqI
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [term, norm_div, norm_pow, Complex.norm_natCast, div_pow, div_mul_cancel₀ _ (by positivity)]
  dsimp only [f]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ z/2),
    ← pow_mul, mul_comm m 2, ← mul_pow, mul_right_comm, show z/2*(2/z)=1 by field_simp, one_mul]

def poly {α : Type} (S : Finset α) (a : α → ℕ) (x : ℝ) := ∑ i ∈ S, wave (a i*x)
def tuples (S : Finset ℕ) (m : ℕ) := Fintype.piFinset (fun _ : Fin m => S)
def freq {m : ℕ} (a : ℕ → ℕ) (f : Fin m → ℕ) := ∑ i, a (f i)

lemma pp {α : Type} (S : Finset α) (a : α → ℕ) : P (poly S a) := by
  apply P.sum S (fun i x => wave (a i*x))
  intro i _
  simpa using P.atom (a i)

lemma expansion (S : Finset ℕ) (a : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    poly S a x ^ m = poly (tuples S m) (freq a) x := by
  have h := prod_univ_sum (fun _ : Fin m => S) (fun _ i => wave (a i*x))
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  refine h.trans (sum_congr rfl fun f _ => ?_)
  unfold wave freq
  rw [← Complex.exp_sum]
  push_cast
  rw [← sum_mul, ← mul_sum, ← sum_mul]

lemma ortho {α : Type} (S : Finset α) (a : α → ℕ) :
    sqI (poly S a) = (((S ×ˢ S).filter (fun p => a p.1 = a p.2)).card : ℝ) := by
  apply Complex.ofReal_injective
  rw [sqEq, Complex.ofReal_natCast]
  let k := fun p : α × α => (a p.1 : ℤ) - a p.2
  have eq (x : ℝ) : poly S a x * conj (poly S a x) =
      ∑ p ∈ S ×ˢ S, wave (k p*x) := by
    rw [sum_product, poly, map_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [k, Int.cast_sub, Int.cast_natCast, sub_mul]
    rw [sub_eq_add_neg, wave_add, wave_neg]
  simp_rw [eq]
  rw [intervalIntegral.integral_finsetSum (f := fun p x => wave (k p*x))
    (fun p _ => (wave_continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable ..)]
  simp_rw [integral_wave_int]
  simp only [k, sub_eq_zero, Nat.cast_inj, sum_boole]

def D (n d : ℕ) := ((range n).powersetCard d).image (evalDigits 2)
def B (n d : ℕ) := poly (D n d) id
def F (i : ℕ) := 2^i

lemma reprD (n d : ℕ) (a : ↥(D n d)) :
    ∃ e : Fin d → ℕ, Function.Injective e ∧ e ∈ tuples (range n) d ∧ freq F e = a.val := by
  obtain ⟨J,hJ,he⟩ := mem_image.mp a.property
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hJ
  let e := (equivFinOfCardEq hc).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective,
    Fintype.mem_piFinset.mpr (fun i => hs (e i).property), ?_⟩
  exact (e.sum_comp (fun i : J => F i.val)).trans ((sum_coe_sort J F).trans he)

lemma subpoly (n d : ℕ) :
    P (fun x => W n x ^ d - (d.factorial:ℂ)*B n d x) := by
  classical
  choose e hin ht he using reprD n d
  let A := D n d
  let T := tuples (range n) d
  let u := fun p : ↥A × Equiv.Perm (Fin d) => e p.1 ∘ p.2
  have hu (p : ↥A × Equiv.Perm (Fin d)) : freq F (u p) = p.1.val :=
    (Equiv.sum_comp p.2 (fun i => F (e p.1 i))).trans (he p.1)
  have hi : Function.Injective u := by
    rintro ⟨a,r⟩ ⟨b,s⟩ h
    have hab : a = b := Subtype.ext ((hu (a,r)).symm.trans ((congrArg (freq F) h).trans (hu (b,s))))
    subst b
    have hrs : r = s := Equiv.ext fun i => hin a (congrFun h i)
    rw [hrs]
  let U := univ.image u
  have hs : U ⊆ T := by
    intro f hf
    obtain ⟨p,_,rfl⟩ := mem_image.mp hf
    exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp (ht p.1) (p.2 i)
  have eq (x : ℝ) : poly U (freq F) x = (d.factorial:ℂ)*B n d x := by
    unfold poly U
    rw [sum_image hi.injOn, Fintype.sum_prod_type]
    simp only [hu, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum]
    congr 1
    exact sum_coe_sort A (fun a => wave (a*x))
  convert pp (T \ U) (freq F) using 1
  ext1 x
  change poly (range n) F x ^ d - _ = _
  rw [expansion, ← eq]
  exact (sum_sdiff_eq_sub hs).symm

def energy (n d s : ℕ) := (((tuples (D n d) s) ×ˢ (tuples (D n d) s)).filter
  (fun p => univ.sum p.1 = univ.sum p.2)).card

lemma raw (n d s : ℕ) :
    (d.factorial:ℝ)^(2*s) * (energy n d s : ℝ) ≤
      ∫ x in (0:ℝ)..1, ‖W n x‖ ^ (2*s*d) := by
  have h : P (fun x => (d.factorial:ℂ) * B n d x) := by
    simpa only [Complex.ofReal_natCast, B] using
      (pp (D n d) id).scale (d.factorial:ℝ) (by positivity)
  have k := (pw n).pow d
  have t := cmp (h.pow s) (k.pow s) (h.diffpow k (subpoly n d) s)
  have e : (energy n d s : ℝ) = sqI (fun x => B n d x ^ s) := by
    simp only [B, expansion, ortho]
    rfl
  rw [e]
  refine le_trans (le_of_eq ?_) (t.trans_eq ?_)
  · unfold sqI
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [norm_pow, norm_pow, norm_mul, Complex.norm_natCast, mul_pow, mul_pow, ← pow_mul,
      mul_comm s 2, ← pow_mul, mul_comm s 2]
  · unfold sqI
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [norm_pow, norm_pow, ← pow_mul, ← pow_mul, show d*(s*2) = 2*s*d by ring]

lemma normalized (n d s : ℕ) (hd : 1 ≤ d) (hn : d ≤ n) :
    (energy n d s : ℝ) / ((D n d).card:ℝ)^(2*s) ≤
      ((n:ℝ)^d / (n.descFactorial d:ℝ))^(2*s) *
        (n:ℝ)^(-(2*s*d:ℤ)) * (∫ x in (0:ℝ)..1, ‖W n x‖ ^ (2*s*d)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc : 0 < (n.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hf : 0 < (d.factorial:ℝ) := by positivity
  have hD : (D n d).card = n.choose d := by
    rw [D, card_image_of_injective _ (evalDigits_injective (by decide)), card_powersetCard, card_range]
  rw [hD, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, zpow_neg,
    show (2*(s:ℤ)*d) = ((2*s*d:ℕ):ℤ) by push_cast; rfl, zpow_natCast]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (raw n d s) (by positivity))
  rw [div_pow, mul_pow, ← pow_mul, show d*(2*s) = 2*s*d by ring]
  apply le_of_eq
  field_simp

end MS18
end
open MS18

theorem Conjectures.Goldbach.Ms18RuelleDoublingTransferAndBinaryWeightEnergy : (letI := Classical.propDecidable;
let W : ℕ → ℝ → ℂ := fun n x =>
  (Finset.range n).sum (fun i =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((2 ^ i : ℕ) : ℝ) : ℂ) * (x : ℂ)))
let Z : ℕ → ℝ → ℝ := fun n z =>
  intervalIntegral (fun x => Real.exp (z * (W n x).re)) (0 : ℝ) (1 : ℝ) MeasureTheory.volume
let Lz : ℝ → (ℝ → ℝ) → (ℝ → ℝ) := fun z a x =>
  (1 / 2 : ℝ) *
    (Real.exp (z * Real.cos (2 * Real.pi * (x / 2))) * a (x / 2) +
     Real.exp (z * Real.cos (2 * Real.pi * ((x + 1) / 2))) * a ((x + 1) / 2))
(∀ (n d s : ℕ) (A : Finset ℕ),
  1 ≤ s →
  (∀ a ∈ A, a < 2 ^ n ∧ (Nat.digits 2 a).sum ≤ d) →
  ((Fintype.piFinset (fun _ : Fin s => A)).image (fun f => Finset.univ.sum f)).card ≤
    (Finset.range (s * d + 1)).sum (fun j => Nat.choose (n + Nat.clog 2 s) j)) ∧
(∀ (n : ℕ) (z : ℝ),
  0 ≤ z →
  (intervalIntegral (fun x => (Nat.iterate (Lz z) n (fun _ => (1 : ℝ))) x)
      (0 : ℝ) (1 : ℝ) MeasureTheory.volume = Z n z) ∧
  ((2 : ℝ) ^ (-(n : ℤ)) * Real.exp ((n : ℝ) * z - (2 * Real.pi ^ 2 / 3) * z) ≤ Z n z) ∧
  (Z n z ≤ (Real.cosh z) ^ n) ∧
  ((Real.cosh z) ^ n ≤ Real.exp ((n : ℝ) * z ^ 2 / 2))) ∧
(∀ (n : ℕ) (z m_v M_v R E : ℝ) (v : ℝ → ℝ),
  Continuous v →
  (∀ x : ℝ, v (x + 1) = v x) →
  0 < m_v →
  (∀ x : ℝ, m_v ≤ v x ∧ v x ≤ M_v) →
  0 ≤ R - E →
  (∀ x : ℝ, (R - E) * v x ≤ Lz z v x ∧ Lz z v x ≤ (R + E) * v x) →
  (m_v / M_v) * (R - E) ^ n ≤ Z n z ∧ Z n z ≤ (M_v / m_v) * (R + E) ^ n) ∧
(∀ (n m : ℕ) (z : ℝ),
  0 < z →
  intervalIntegral (fun x => ‖W n x‖ ^ (2 * m)) (0 : ℝ) (1 : ℝ) MeasureTheory.volume ≤
    Z n z * ((Nat.factorial m : ℝ) ^ 2) * (2 / z) ^ (2 * m)) ∧
(∀ (n d s : ℕ),
  1 ≤ d → d ≤ n → 1 ≤ s →
  let D_nd : Finset ℕ :=
    ((Finset.range n).powersetCard d).image (fun J => J.sum (fun i => 2 ^ i))
  let E_s : ℕ :=
    ((Fintype.piFinset (fun _ : Fin s => D_nd) ×ˢ Fintype.piFinset (fun _ : Fin s => D_nd)).filter
      (fun p => Finset.univ.sum p.1 = Finset.univ.sum p.2)).card
  ((E_s : ℝ) / ((D_nd.card : ℝ) ^ (2 * s))) ≤
    (((n : ℝ) ^ d / (Nat.descFactorial n d : ℝ)) ^ (2 * s)) *
      ((n : ℝ) ^ (-(2 * s * d : ℤ))) *
      intervalIntegral (fun x => ‖W n x‖ ^ (2 * s * d)) (0 : ℝ) (1 : ℝ) MeasureTheory.volume)) := by
  intro w partition transfer
  have hw : w = W := by
    funext n x
    unfold w W
    refine sum_congr rfl fun i _ => ?_
    unfold wave
    congr 1
    push_cast
    ring
  have hz : partition = Z := by
    unfold partition
    rw [hw]
    rfl
  rw [hz, hw]
  refine ⟨?_, ?_, ?_, em, ?_⟩
  · intro n d s A hs ha
    have eq : (fun a b : Fin s => Classical.propDecidable (a = b)) = instDecidableEqFin s := Subsingleton.elim _ _
    rw [eq]
    rw [show (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat from Subsingleton.elim _ _]
    exact bits n d s A hs ha
  · intro n z h
    refine ⟨zid z n, lowZ n z h, ?_, ?_⟩
    · simp only [Z, wre]
      exact moment_bound n z
    · have t := pow_le_pow_left₀ (Real.cosh_pos z).le (Real.cosh_le_exp_half_sq z) n
      rw [← Real.exp_nat_mul, ← mul_div_assoc] at t
      exact t
  · intro n z m M R E v _ _ hm hv ha h
    exact compareZ n z m M (R-E) (R+E) v hm hv ha h
  · intro n d s hd hn _
    dsimp only
    have eq : (fun a b : Fin s => Classical.propDecidable (a = b)) = instDecidableEqFin s := Subsingleton.elim _ _
    rw [eq]
    have t := normalized n d s hd hn
    unfold energy tuples D evalDigits at t
    convert t using 1 <;> congr!
