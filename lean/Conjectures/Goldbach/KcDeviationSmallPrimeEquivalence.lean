import Mathlib
import Conjectures.Goldbach.KcDeviationComparisonEquivalence

open scoped BigOperators ComplexConjugate
open Finset Filter Topology KcDev.SingularWheel KcDev.IntervalSieve KcDev.WheelFourthMoment KcDev.Main

namespace KcSPE

noncomputable section

def gFn (z t : ℕ) : ℝ := w t - betaV z t

def corrG (z H : ℕ) (d : ℤ) : ℝ :=
  ∑ t1 ∈ Finset.Ioc 0 H, ∑ t2 ∈ Finset.Ioc 0 H,
    if (t1 : ℤ) - (t2 : ℤ) = d then gFn z t1 * gFn z t2 else 0

lemma corrG_neg (z H : ℕ) (d : ℤ) : corrG z H (-d) = corrG z H d := by
  unfold corrG
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
  have hiff : (t2 : ℤ) - (t1 : ℤ) = -d ↔ (t1 : ℤ) - (t2 : ℤ) = d := by omega
  by_cases h : (t1 : ℤ) - (t2 : ℤ) = d
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, mul_comm]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

lemma corrG_zero_eq (z H : ℕ) :
    corrG z H 0 = ∑ t ∈ Finset.Ioc 0 H, (gFn z t) ^ 2 := by
  unfold corrG
  refine Finset.sum_congr rfl fun t1 ht1 => ?_
  have h1 : ∀ t2 ∈ Finset.Ioc 0 H,
      (if (t1 : ℤ) - (t2 : ℤ) = 0 then gFn z t1 * gFn z t2 else 0) =
      if t2 = t1 then (gFn z t1) ^ 2 else 0 := by
    intro t2 _
    by_cases h : t2 = t1
    · subst h; simp [sq]
    · have hne : (t1 : ℤ) - (t2 : ℤ) ≠ 0 := by omega
      simp [h, hne]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' _ t1, ite_eq_left ht1]

lemma gHat_eq_sum_gFn (z H : ℕ) (α : ℝ) :
    gHat z 0 H α = ∑ t ∈ Finset.Ioc 0 H, (gFn z t : ℂ) * ePhase ((t : ℝ) * α) := by
  unfold gHat SI BI gFn
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  push_cast
  ring

lemma norm_gHat_sq_eq_trig (z H : ℕ) (α : ℝ) :
    ((‖gHat z 0 H α‖ ^ 2 : ℝ) : ℂ) =
      ∑ d ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), (corrG z H d : ℂ) * ePhase ((d : ℝ) * α) := by
  have h1 : ((‖gHat z 0 H α‖ ^ 2 : ℝ) : ℂ) = gHat z 0 H α * conj (gHat z 0 H α) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, gHat_eq_sum_gFn]
  rw [map_sum, Finset.sum_mul]
  have h2 : ∑ t1 ∈ Finset.Ioc 0 H,
      ((gFn z t1 : ℂ) * ePhase ((t1 : ℝ) * α)) *
        ∑ t2 ∈ Finset.Ioc 0 H, conj ((gFn z t2 : ℂ) * ePhase ((t2 : ℝ) * α)) =
      ∑ t1 ∈ Finset.Ioc 0 H, ∑ t2 ∈ Finset.Ioc 0 H,
        ((gFn z t1 * gFn z t2 : ℝ) : ℂ) * ePhase ((((t1 : ℤ) - (t2 : ℤ) : ℤ) : ℝ) * α) := by
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← ePhase_neg]
    have hexp : ePhase ((t1 : ℝ) * α) * ePhase (-((t2 : ℝ) * α)) =
        ePhase ((((t1 : ℤ) - (t2 : ℤ) : ℤ) : ℝ) * α) := by
      rw [← ePhase_add]
      congr 1
      push_cast
      ring
    calc
      (gFn z t1 : ℂ) * ePhase ((t1 : ℝ) * α) * ((gFn z t2 : ℂ) * ePhase (-((t2 : ℝ) * α)))
        = ((gFn z t1 * gFn z t2 : ℝ) : ℂ) * (ePhase ((t1 : ℝ) * α) * ePhase (-((t2 : ℝ) * α))) := by push_cast; ring
      _ = ((gFn z t1 * gFn z t2 : ℝ) : ℂ) * ePhase ((((t1 : ℤ) - (t2 : ℤ) : ℤ) : ℝ) * α) := by rw [hexp]
  rw [h2]
  have h3 : ∑ d ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), (corrG z H d : ℂ) * ePhase ((d : ℝ) * α) =
      ∑ d ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        ∑ t1 ∈ Finset.Ioc 0 H, ∑ t2 ∈ Finset.Ioc 0 H,
          if (t1 : ℤ) - (t2 : ℤ) = d then
            ((gFn z t1 * gFn z t2 : ℝ) : ℂ) * ePhase ((((t1 : ℤ) - (t2 : ℤ) : ℤ) : ℝ) * α)
          else 0 := by
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold corrG
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    by_cases h : (t1 : ℤ) - (t2 : ℤ) = d
    · rw [ite_eq_left h, ite_eq_left h, ← h]; push_cast; ring
    · simp [h]
  rw [h3]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t1 ht1 => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t2 ht2 => ?_
  have hmem : (t1 : ℤ) - (t2 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := by
    obtain ⟨h1a, h1b⟩ := Finset.mem_Ioc.mp ht1
    obtain ⟨h2a, h2b⟩ := Finset.mem_Ioc.mp ht2
    rw [Finset.mem_Icc]
    omega
  rw [Finset.sum_ite_eq _ ((t1 : ℤ) - (t2 : ℤ)), ite_eq_left hmem]

lemma sum_corrG_sq_le_fourth (z H : ℕ) :
    ∑ d ∈ Finset.Icc 1 H, (corrG z H (d : ℤ)) ^ 2 ≤
      ∫ α in (0 : ℝ)..1, ‖gHat z 0 H α‖ ^ 4 := by
  have hparse := parseval_finset_int (Finset.Icc (-(H : ℤ)) (H : ℤ)) (fun d => (corrG z H d : ℂ))
  have hfun : ∀ α : ℝ,
      ‖∑ d ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), (corrG z H d : ℂ) * ePhase ((d : ℝ) * α)‖ ^ 2 =
      ‖gHat z 0 H α‖ ^ 4 := by
    intro α
    rw [← norm_gHat_sq_eq_trig, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    ring
  simp_rw [hfun] at hparse
  have hrhs : ∑ d ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), ‖(corrG z H d : ℂ)‖ ^ 2 =
      ∑ d ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), (corrG z H d) ^ 2 := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hrhs] at hparse
  rw [hparse]
  have hinj : Set.InjOn (fun d : ℕ => (d : ℤ)) (Finset.Icc 1 H : Set ℕ) :=
    fun _ _ _ _ h => Int.ofNat.inj h
  have hsub : (Finset.Icc 1 H).image (fun d : ℕ => (d : ℤ)) ⊆ Finset.Icc (-(H : ℤ)) (H : ℤ) := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hd1, hdH⟩ := Finset.mem_Icc.mp hd
    rw [Finset.mem_Icc]; omega
  calc
    ∑ d ∈ Finset.Icc 1 H, (corrG z H (d : ℤ)) ^ 2
      = ∑ x ∈ (Finset.Icc 1 H).image (fun d : ℕ => (d : ℤ)), (corrG z H x) ^ 2 :=
        (Finset.sum_image (f := fun x : ℤ => (corrG z H x) ^ 2) hinj).symm
    _ ≤ ∑ x ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), (corrG z H x) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

lemma corrG_zero_le (z H : ℕ) (hH : 2 ≤ H) :
    corrG z H 0 ≤ (4 * Real.log (H : ℝ) + 2 * (V z : ℝ) ^ 2) * (H : ℝ) := by
  rw [corrG_zero_eq]
  have hsq : ∀ t ∈ Finset.Ioc 0 H, (gFn z t) ^ 2 ≤ 2 * (w t) ^ 2 + 2 * (betaV z t) ^ 2 := by
    intro t _
    unfold gFn
    nlinarith [sq_nonneg (w t + betaV z t)]
  have hsum1 : ∑ t ∈ Finset.Ioc 0 H, (w t) ^ 2 ≤ 2 * Real.log (H : ℝ) * (H : ℝ) := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
    have hle1 : ∑ t ∈ Finset.Ioc 0 H, (w t) ^ 2 ≤ Real.log (H : ℝ) * ∑ t ∈ Finset.Ioc 0 H, w t := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht => ?_
      have htH : (t : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp ht).2
      rw [sq]
      exact mul_le_mul_of_nonneg_right (w_le_log htH hH1) (w_nonneg t)
    have hcheb : ∑ t ∈ Finset.Ioc 0 H, w t ≤ 2 * (H : ℝ) := by
      have hsub : (Finset.Ioc 0 H).filter Nat.Prime ⊆ (Finset.Ioc 0 H).filter Nat.Prime := le_rfl
      have hth : ∑ t ∈ Finset.Ioc 0 H, w t = Chebyshev.theta (H : ℝ) := by
        unfold Chebyshev.theta w
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p
        simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast]
      rw [hth]
      have h4 := Chebyshev.theta_le_log4_mul_x (by positivity : (0 : ℝ) ≤ (H : ℝ))
      have hlog4 : Real.log 4 ≤ 2 := by
        have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
        have : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith
      nlinarith
    have hlog0 : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg hH1
    nlinarith
  have hsum2 : ∑ t ∈ Finset.Ioc 0 H, (betaV z t) ^ 2 ≤ (V z : ℝ) ^ 2 * (H : ℝ) := by
    have hpt : ∀ t ∈ Finset.Ioc 0 H, (betaV z t) ^ 2 ≤ (V z : ℝ) ^ 2 := by
      intro t _
      have hb0 := betaV_nonneg z t
      have hble : betaV z t ≤ (V z : ℝ) :=
        (betaV_le_ratio z t).trans (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast V_totient_pos z))
      exact pow_le_pow_left₀ hb0 hble 2
    calc
      ∑ t ∈ Finset.Ioc 0 H, (betaV z t) ^ 2
        ≤ ∑ _t ∈ Finset.Ioc 0 H, (V z : ℝ) ^ 2 := Finset.sum_le_sum hpt
      _ = ((Finset.Ioc 0 H).card : ℝ) * (V z : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (V z : ℝ) ^ 2 * (H : ℝ) := by rw [Nat.card_Ioc, Nat.sub_zero]; ring
  calc
    ∑ t ∈ Finset.Ioc 0 H, (gFn z t) ^ 2
      ≤ ∑ t ∈ Finset.Ioc 0 H, (2 * (w t) ^ 2 + 2 * (betaV z t) ^ 2) := Finset.sum_le_sum hsq
    _ = 2 * (∑ t ∈ Finset.Ioc 0 H, (w t) ^ 2) + 2 * (∑ t ∈ Finset.Ioc 0 H, (betaV z t) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (2 * Real.log (H : ℝ) * (H : ℝ)) + 2 * ((V z : ℝ) ^ 2 * (H : ℝ)) := by linarith
    _ = (4 * Real.log (H : ℝ) + 2 * (V z : ℝ) ^ 2) * (H : ℝ) := by ring

lemma corr_expansion_le (z N H : ℕ) (hN : 16 ≤ N) (hH1 : 1 ≤ H) (hHN : 2 * H ≤ N) :
    let f : ℕ → ℝ := fun m => if N + 1 - H ≤ m ∧ m ≤ 2 * N then w m else 0
    let corrF : ℕ → ℝ := fun d => ∑ m ∈ Finset.Icc (N + 1 - H) (2 * N), f m * f (m + d)
    ∑ n ∈ Finset.Icc (N + 1) (2 * N), (Rminus n 0 H - PVminus z n 0 H) ^ 2 ≤
      corrG z H 0 * corrF 0 + 2 * ∑ d ∈ Finset.Icc 1 H, |corrG z H (d : ℤ)| * corrF d := by
  intro f corrF
  have hf_zero : f 0 = 0 := by
    dsimp [f]; rw [ite_eq_right (by omega)]
  have hf_nonneg : ∀ m, 0 ≤ f m := by
    intro m; dsimp [f]; split_ifs; exact w_nonneg m; exact le_rfl
  have hcorrF_nn : ∀ d, 0 ≤ corrF d := fun d =>
    Finset.sum_nonneg fun m _ => mul_nonneg (hf_nonneg m) (hf_nonneg (m + d))
  have hstep1 : ∑ n ∈ Finset.Icc (N + 1) (2 * N), (Rminus n 0 H - PVminus z n 0 H) ^ 2 =
      ∑ n ∈ Finset.Icc (N + 1) (2 * N), (∑ t ∈ Finset.Ioc 0 H, gFn z t * f (n - t)) ^ 2 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hn
    congr 1
    unfold Rminus PVminus gFn
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨ht1, htH⟩ := Finset.mem_Ioc.mp ht
    have hmem : N + 1 - H ≤ n - t ∧ n - t ≤ 2 * N := by omega
    dsimp [f]
    rw [ite_eq_left hmem]
    ring
  have hstep2 : ∑ n ∈ Finset.Icc (N + 1) (2 * N), (∑ t ∈ Finset.Ioc 0 H, gFn z t * f (n - t)) ^ 2 ≤
      ∑ n ∈ Finset.Icc 0 (2 * N + H), (∑ t ∈ Finset.Ioc 0 H, gFn z t * f (n - t)) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    rw [Finset.mem_Icc]; omega
  have hinner : ∀ t1 ∈ Finset.Ioc 0 H, ∀ t2 ∈ Finset.Ioc 0 H,
      ∑ n ∈ Finset.Icc 0 (2 * N + H), f (n - t1) * f (n - t2) =
        if t2 ≤ t1 then corrF (t1 - t2) else corrF (t2 - t1) := by
    intro t1 ht1 t2 ht2
    obtain ⟨ht1a, ht1b⟩ := Finset.mem_Ioc.mp ht1
    obtain ⟨ht2a, ht2b⟩ := Finset.mem_Ioc.mp ht2
    have hshift : ∀ a b : ℕ, 1 ≤ a → a ≤ H → 1 ≤ b → b ≤ H → b ≤ a →
        ∑ n ∈ Finset.Icc 0 (2 * N + H), f (n - a) * f (n - b) = corrF (a - b) := by
      intro a b ha1 haH hb1 hbH hba
      have hsupp : ∑ n ∈ Finset.Icc 0 (2 * N + H), f (n - a) * f (n - b) =
          ∑ n ∈ Finset.Icc (N + 1 - H + a) (2 * N + a), f (n - a) * f (n - b) := by
        symm
        refine Finset.sum_subset (fun n hn => ?_) (fun n hn hnot => ?_)
        · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
          rw [Finset.mem_Icc]; omega
        · have hnot_mem : ¬ (N + 1 - H ≤ n - a ∧ n - a ≤ 2 * N) := by
            intro hc
            apply hnot
            rw [Finset.mem_Icc]
            have : a ≤ n := by omega
            omega
          have hfa0 : f (n - a) = 0 := by dsimp [f]; rw [ite_eq_right hnot_mem]
          rw [hfa0, zero_mul]
      rw [hsupp]
      unfold corrF
      refine Finset.sum_bij (fun n _ => n - a) ?_ ?_ ?_ ?_
      · intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn; rw [Finset.mem_Icc]; omega
      · intro n1 hn1 n2 hn2 h
        obtain ⟨h1a, _⟩ := Finset.mem_Icc.mp hn1
        obtain ⟨h2a, _⟩ := Finset.mem_Icc.mp hn2
        omega
      · intro m hm
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
        exact ⟨m + a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hn
        have heq : n - b = n - a + (a - b) := by omega
        rw [heq]
    by_cases hle : t2 ≤ t1
    · rw [ite_eq_left hle]
      exact hshift t1 t2 (by omega) ht1b (by omega) ht2b hle
    · rw [ite_eq_right hle]
      have hlt : t1 ≤ t2 := by omega
      have hcomm : ∑ n ∈ Finset.Icc 0 (2 * N + H), f (n - t1) * f (n - t2) =
          ∑ n ∈ Finset.Icc 0 (2 * N + H), f (n - t2) * f (n - t1) :=
        Finset.sum_congr rfl fun n _ => mul_comm _ _
      rw [hcomm]
      exact hshift t2 t1 (by omega) ht2b (by omega) ht1b hlt
  have hexpand : ∑ n ∈ Finset.Icc 0 (2 * N + H), (∑ t ∈ Finset.Ioc 0 H, gFn z t * f (n - t)) ^ 2 =
      corrG z H 0 * corrF 0 + 2 * ∑ d ∈ Finset.Icc 1 H, corrG z H (d : ℤ) * corrF d := by
    have hsq_exp : ∑ n ∈ Finset.Icc 0 (2 * N + H), (∑ t ∈ Finset.Ioc 0 H, gFn z t * f (n - t)) ^ 2 =
        ∑ t1 ∈ Finset.Ioc 0 H, ∑ t2 ∈ Finset.Ioc 0 H,
          (gFn z t1 * gFn z t2) * (∑ n ∈ Finset.Icc 0 (2 * N + H), f (n - t1) * f (n - t2)) := by
      calc
        ∑ n ∈ Finset.Icc 0 (2 * N + H), (∑ t ∈ Finset.Ioc 0 H, gFn z t * f (n - t)) ^ 2
          = ∑ n ∈ Finset.Icc 0 (2 * N + H), ∑ t1 ∈ Finset.Ioc 0 H, ∑ t2 ∈ Finset.Ioc 0 H,
              (gFn z t1 * gFn z t2) * (f (n - t1) * f (n - t2)) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t1 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t2 _ => by ring
        _ = ∑ t1 ∈ Finset.Ioc 0 H, ∑ n ∈ Finset.Icc 0 (2 * N + H), ∑ t2 ∈ Finset.Ioc 0 H,
              (gFn z t1 * gFn z t2) * (f (n - t1) * f (n - t2)) := Finset.sum_comm
        _ = ∑ t1 ∈ Finset.Ioc 0 H, ∑ t2 ∈ Finset.Ioc 0 H, ∑ n ∈ Finset.Icc 0 (2 * N + H),
              (gFn z t1 * gFn z t2) * (f (n - t1) * f (n - t2)) :=
            Finset.sum_congr rfl fun t1 _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ =>
            (Finset.mul_sum ..).symm
    rw [hsq_exp]
    have hsub_in : ∑ t1 ∈ Finset.Ioc 0 H, ∑ t2 ∈ Finset.Ioc 0 H,
          (gFn z t1 * gFn z t2) * (∑ n ∈ Finset.Icc 0 (2 * N + H), f (n - t1) * f (n - t2)) =
        ∑ t1 ∈ Finset.Ioc 0 H, ∑ t2 ∈ Finset.Ioc 0 H,
          (gFn z t1 * gFn z t2) * (if t2 ≤ t1 then corrF (t1 - t2) else corrF (t2 - t1)) :=
      Finset.sum_congr rfl fun t1 ht1 => Finset.sum_congr rfl fun t2 ht2 => by
        rw [hinner t1 ht1 t2 ht2]
    rw [hsub_in]
    have hgroup : ∑ d ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), corrG z H d * corrF d.natAbs =
        ∑ t1 ∈ Finset.Ioc 0 H, ∑ t2 ∈ Finset.Ioc 0 H,
          (gFn z t1 * gFn z t2) * (if t2 ≤ t1 then corrF (t1 - t2) else corrF (t2 - t1)) := by
      have hr : ∑ d ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), corrG z H d * corrF d.natAbs =
          ∑ d ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), ∑ t1 ∈ Finset.Ioc 0 H, ∑ t2 ∈ Finset.Ioc 0 H,
            if (t1 : ℤ) - (t2 : ℤ) = d then
              (gFn z t1 * gFn z t2) * corrF ((t1 : ℤ) - (t2 : ℤ)).natAbs
            else 0 := by
        refine Finset.sum_congr rfl fun d _ => ?_
        unfold corrG
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t1 _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t2 _ => ?_
        by_cases h : (t1 : ℤ) - (t2 : ℤ) = d
        · simp [h]
        · simp [h]
      rw [hr, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t1 ht1 => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t2 ht2 => ?_
      have hmem : (t1 : ℤ) - (t2 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := by
        obtain ⟨_, h1b⟩ := Finset.mem_Ioc.mp ht1
        obtain ⟨_, h2b⟩ := Finset.mem_Ioc.mp ht2
        rw [Finset.mem_Icc]; omega
      rw [Finset.sum_ite_eq _ ((t1 : ℤ) - (t2 : ℤ)), ite_eq_left hmem]
      congr 1
      by_cases hle : t2 ≤ t1
      · rw [ite_eq_left hle]
        have : ((t1 : ℤ) - (t2 : ℤ)).natAbs = t1 - t2 := by omega
        rw [this]
      · rw [ite_eq_right hle]
        have : ((t1 : ℤ) - (t2 : ℤ)).natAbs = t2 - t1 := by omega
        rw [this]
    rw [← hgroup]
    have hsplit_int : Finset.Icc (-(H : ℤ)) (H : ℤ) =
        ({0} : Finset ℤ) ∪ ((Finset.Icc 1 H).image (fun d : ℕ => (d : ℤ))) ∪
          ((Finset.Icc 1 H).image (fun d : ℕ => -(d : ℤ))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
      constructor
      · intro ⟨hlo, hhi⟩
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · right; refine ⟨(-x).toNat, ⟨by omega, by omega⟩, by omega⟩
        · left; left; rfl
        · left; right; refine ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩
      · rintro ((rfl | ⟨d, ⟨hd1, hdH⟩, rfl⟩) | ⟨d, ⟨hd1, hdH⟩, rfl⟩) <;> omega
    have hd1 : Disjoint ({0} : Finset ℤ) ((Finset.Icc 1 H).image (fun d : ℕ => (d : ℤ))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_singleton] at hx1; subst hx1
      obtain ⟨d, hd, h0⟩ := Finset.mem_image.mp hx2
      have := (Finset.mem_Icc.mp hd).1; omega
    have hd2 : Disjoint (({0} : Finset ℤ) ∪ (Finset.Icc 1 H).image (fun d : ℕ => (d : ℤ)))
        ((Finset.Icc 1 H).image (fun d : ℕ => -(d : ℤ))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨d2, hd2, rfl⟩ := Finset.mem_image.mp hx2
      have h2 := (Finset.mem_Icc.mp hd2).1
      rcases Finset.mem_union.mp hx1 with hx0 | hxp
      · simp only [Finset.mem_singleton] at hx0; omega
      · obtain ⟨d1, hd1, heq⟩ := Finset.mem_image.mp hxp
        have h1 := (Finset.mem_Icc.mp hd1).1; omega
    rw [hsplit_int, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    have hpos_sum : ∑ x ∈ (Finset.Icc 1 H).image (fun d : ℕ => (d : ℤ)), corrG z H x * corrF x.natAbs =
        ∑ d ∈ Finset.Icc 1 H, corrG z H (d : ℤ) * corrF d := by
      rw [Finset.sum_image (f := fun x : ℤ => corrG z H x * corrF x.natAbs)
        (g := fun d : ℕ => (d : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj h)]
      refine Finset.sum_congr rfl fun d _ => by simp
    have hneg_sum : ∑ x ∈ (Finset.Icc 1 H).image (fun d : ℕ => -(d : ℤ)), corrG z H x * corrF x.natAbs =
        ∑ d ∈ Finset.Icc 1 H, corrG z H (d : ℤ) * corrF d := by
      rw [Finset.sum_image (f := fun x : ℤ => corrG z H x * corrF x.natAbs)
        (g := fun d : ℕ => -(d : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj (neg_inj.mp h))]
      refine Finset.sum_congr rfl fun d _ => by
        rw [corrG_neg, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hpos_sum, hneg_sum, Int.natAbs_zero]
    ring
  rw [hstep1]
  refine (hstep2.trans_eq hexpand).trans ?_
  have hoff : ∑ d ∈ Finset.Icc 1 H, corrG z H (d : ℤ) * corrF d ≤
      ∑ d ∈ Finset.Icc 1 H, |corrG z H (d : ℤ)| * corrF d :=
    Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (le_abs_self _) (hcorrF_nn d)
  linarith

lemma L2_Rminus_sub_PVminus {z : ℕ} (hz : 2 ≤ z) :
    ∃ N1 H1 : ℕ, 16 ≤ N1 ∧ 16 ≤ H1 ∧
      ∀ N H : ℕ, N1 ≤ N → H1 ≤ H → 2 * H ≤ N →
        ∑ n ∈ Finset.Icc (N + 1) (2 * N), (Rminus n 0 H - PVminus z n 0 H) ^ 2 ≤
          16 * (4 + 2 * (V z : ℝ) ^ 2) * (N : ℝ) * (H : ℝ) * Real.log (N : ℝ) * Real.log (H : ℝ) +
            (724064 * Real.exp 9) * (N : ℝ) * (H : ℝ) ^ 2 / (z : ℝ) := by
  obtain ⟨H0, hH016, hL62⟩ := lemma62_fourth_moment hz
  obtain ⟨L0, hL04, h2d⟩ := shifted_prime_pairs_2d
  refine ⟨max L0 16, max H0 16, le_max_right _ _, le_max_right _ _, ?_⟩
  intro N H hN hH hHN
  have hN16 : 16 ≤ N := (le_max_right _ _).trans hN
  have hNL0 : L0 ≤ N := (le_max_left _ _).trans hN
  have hH16 : 16 ≤ H := (le_max_right _ _).trans hH
  have hHH0 : H0 ≤ H := (le_max_left _ _).trans hH
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  let f : ℕ → ℝ := fun m => if N + 1 - H ≤ m ∧ m ≤ 2 * N then w m else 0
  let corrF : ℕ → ℝ := fun d => ∑ m ∈ Finset.Icc (N + 1 - H) (2 * N), f m * f (m + d)
  have hexp := corr_expansion_le z N H hN16 (by omega) hHN
  have h2N1 : (1 : ℝ) ≤ (2 * N : ℝ) := by exact_mod_cast (show 1 ≤ 2 * N by omega)
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  -- Diagonal term
  have hcorrF0 : corrF 0 ≤ 16 * (N : ℝ) * Real.log (N : ℝ) := by
    have hsum_w : ∑ m ∈ Finset.Icc (N + 1 - H) (2 * N), w m ≤ 4 * (N : ℝ) := by
      have hsub : Finset.Icc (N + 1 - H) (2 * N) ⊆ Finset.Ioc 0 (2 * N) := by
        intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm; rw [Finset.mem_Ioc]; omega
      have h1 : ∑ m ∈ Finset.Icc (N + 1 - H) (2 * N), w m ≤ ∑ m ∈ Finset.Ioc 0 (2 * N), w m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => w_nonneg _)
      have hth : ∑ m ∈ Finset.Ioc 0 (2 * N), w m = Chebyshev.theta ((2 * N : ℕ) : ℝ) := by
        unfold Chebyshev.theta w
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast]
      rw [hth] at h1
      have h4 := Chebyshev.theta_le_log4_mul_x (by positivity : (0 : ℝ) ≤ ((2 * N : ℕ) : ℝ))
      have hlog4 : Real.log 4 ≤ 2 := by
        have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
        have : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith
      have hcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
      rw [hcast] at h1 h4
      nlinarith
    have hlog2N : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
      rw [Real.log_mul (by norm_num) hNpos.ne']
      have h2N : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ N by omega))
      linarith
    have hstep : corrF 0 ≤ Real.log (2 * (N : ℝ)) * ∑ m ∈ Finset.Icc (N + 1 - H) (2 * N), w m := by
      unfold corrF
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
      have hmem : N + 1 - H ≤ m ∧ m ≤ 2 * N := ⟨h1, h2⟩
      dsimp [f]
      rw [Nat.add_zero, ite_eq_left hmem]
      exact mul_le_mul_of_nonneg_right (w_le_log (by exact_mod_cast h2) h2N1) (w_nonneg m)
    have hlog2N0 : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
    have hsw0 : 0 ≤ ∑ m ∈ Finset.Icc (N + 1 - H) (2 * N), w m := Finset.sum_nonneg fun _ _ => w_nonneg _
    calc
      corrF 0 ≤ Real.log (2 * (N : ℝ)) * ∑ m ∈ Finset.Icc (N + 1 - H) (2 * N), w m := hstep
      _ ≤ (2 * Real.log (N : ℝ)) * (4 * (N : ℝ)) := mul_le_mul hlog2N hsum_w hsw0 (by positivity)
      _ ≤ 16 * (N : ℝ) * Real.log (N : ℝ) := by nlinarith
  have hlogH1 : 1 ≤ Real.log (H : ℝ) := by
    have he : Real.exp 1 ≤ (H : ℝ) := by linarith [Real.exp_one_lt_d9, (show (16 : ℝ) ≤ (H : ℝ) by exact_mod_cast hH16)]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hcorrG0 : corrG z H 0 ≤ (4 + 2 * (V z : ℝ) ^ 2) * (H : ℝ) * Real.log (H : ℝ) := by
    have h1 := corrG_zero_le z H (by omega)
    have hV2 : 2 * (V z : ℝ) ^ 2 ≤ 2 * (V z : ℝ) ^ 2 * Real.log (H : ℝ) :=
      le_mul_of_one_le_right (by positivity) hlogH1
    nlinarith
  have hdiag : corrG z H 0 * corrF 0 ≤
      16 * (4 + 2 * (V z : ℝ) ^ 2) * (N : ℝ) * (H : ℝ) * Real.log (N : ℝ) * Real.log (H : ℝ) := by
    have hG0nn : 0 ≤ corrG z H 0 := by rw [corrG_zero_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hF0nn : 0 ≤ corrF 0 := Finset.sum_nonneg fun m _ => by
      rw [Nat.add_zero]; exact mul_self_nonneg (f m)
    have hlogH0 : 0 ≤ Real.log (H : ℝ) := by linarith
    calc
      corrG z H 0 * corrF 0
        ≤ ((4 + 2 * (V z : ℝ) ^ 2) * (H : ℝ) * Real.log (H : ℝ)) * (16 * (N : ℝ) * Real.log (N : ℝ)) :=
          mul_le_mul hcorrG0 hcorrF0 hF0nn (by positivity)
      _ = 16 * (4 + 2 * (V z : ℝ) ^ 2) * (N : ℝ) * (H : ℝ) * Real.log (N : ℝ) * Real.log (H : ℝ) := by ring
  -- Off-diagonal bound on corrF d for 1 ≤ d ≤ H
  have hcorrFd : ∀ d ∈ Finset.Icc 1 H, corrF d ≤ 32912 * (N : ℝ) * CentralSelberg.singular d := by
    intro d hd
    obtain ⟨hd1, hdH⟩ := Finset.mem_Icc.mp hd
    by_cases hd2 : 2 ∣ d
    · let a0 := N + 1 - H
      let L := N + H
      have hLge : L0 ≤ L := by omega
      have hLle : L ≤ 2 * N := by omega
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
      have hNleL : N ≤ L := by omega
      have h2N_le_L2 : (2 * N : ℝ) ≤ (L : ℝ) ^ 2 := by
        have h16L : (16 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 16 ≤ L by omega)
        have hNL : (N : ℝ) ≤ (L : ℝ) := by exact_mod_cast hNleL
        nlinarith
      have hlogLpos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
      have hlog2N_le : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (L : ℝ) := by
        have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 2 * (N : ℝ)) h2N_le_L2
        rw [Real.log_pow] at h1; norm_num at h1; linarith
      have hIeq : Finset.Icc (N + 1 - H) (2 * N) = Finset.Ico a0 (a0 + L) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_Ico, a0, L]; omega
      have h2d_bd := h2d a0 L d hLge hd1 hd2
      have hpt : corrF d ≤ (Real.log (2 * (N : ℝ))) ^ 2 *
          (((Finset.Ico a0 (a0 + L)).filter (fun m => Nat.Prime m ∧ Nat.Prime (m + d))).card : ℝ) := by
        unfold corrF
        rw [hIeq]
        have hfilt : ∑ m ∈ Finset.Ico a0 (a0 + L), f m * f (m + d) =
            ∑ m ∈ (Finset.Ico a0 (a0 + L)).filter (fun m => Nat.Prime m ∧ Nat.Prime (m + d)),
              f m * f (m + d) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
          rw [Finset.mem_filter] at hnot
          have hnp : ¬ (Nat.Prime m ∧ Nat.Prime (m + d)) := fun h => hnot ⟨hm, h⟩
          dsimp [f]
          by_cases hp1 : Nat.Prime m
          · have hp2 : ¬ Nat.Prime (m + d) := fun h => hnp ⟨hp1, h⟩
            have hw2 : w (m + d) = 0 := by simp [w, hp2]
            split_ifs <;> simp [hw2]
          · have hw1 : w m = 0 := by simp [w, hp1]
            split_ifs <;> simp [hw1]
        rw [hfilt]
        calc
          ∑ m ∈ (Finset.Ico a0 (a0 + L)).filter (fun m => Nat.Prime m ∧ Nat.Prime (m + d)), f m * f (m + d)
            ≤ ∑ _m ∈ (Finset.Ico a0 (a0 + L)).filter (fun m => Nat.Prime m ∧ Nat.Prime (m + d)),
                (Real.log (2 * (N : ℝ))) ^ 2 := by
              refine Finset.sum_le_sum fun m _ => ?_
              have hfm : f m ≤ Real.log (2 * (N : ℝ)) := by
                dsimp [f]; split_ifs with h
                · exact w_le_log (by exact_mod_cast h.2) h2N1
                · exact Real.log_nonneg h2N1
              have hfmd : f (m + d) ≤ Real.log (2 * (N : ℝ)) := by
                dsimp [f]; split_ifs with h
                · exact w_le_log (by exact_mod_cast h.2) h2N1
                · exact Real.log_nonneg h2N1
              have hnn1 : 0 ≤ f m := by dsimp [f]; split_ifs; exact w_nonneg _; exact le_rfl
              have hnn2 : 0 ≤ f (m + d) := by dsimp [f]; split_ifs; exact w_nonneg _; exact le_rfl
              rw [sq]
              exact mul_le_mul hfm hfmd hnn2 (Real.log_nonneg h2N1)
          _ = (Real.log (2 * (N : ℝ))) ^ 2 *
                (((Finset.Ico a0 (a0 + L)).filter (fun m => Nat.Prime m ∧ Nat.Prime (m + d))).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hsq_ratio : (Real.log (2 * (N : ℝ))) ^ 2 ≤ 4 * (Real.log (L : ℝ)) ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.log_nonneg h2N1) hlog2N_le 2
        linarith [show (2 * Real.log (L : ℝ)) ^ 2 = 4 * (Real.log (L : ℝ)) ^ 2 by ring]
      have hsing_nn : 0 ≤ CentralSelberg.singular d := le_trans (by norm_num) (CentralSelberg.singular_one_le d)
      have hLR : (L : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hLle
      calc
        corrF d
          ≤ (Real.log (2 * (N : ℝ))) ^ 2 * (4114 * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2) :=
            hpt.trans (mul_le_mul_of_nonneg_left h2d_bd (sq_nonneg _))
        _ ≤ (4 * (Real.log (L : ℝ)) ^ 2) * (4114 * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hsq_ratio (by positivity)
        _ = 16456 * (L : ℝ) * CentralSelberg.singular d := by
            field_simp [hlogLpos.ne']; ring
        _ ≤ 16456 * (2 * (N : ℝ)) * CentralSelberg.singular d := by gcongr
        _ = 32912 * (N : ℝ) * CentralSelberg.singular d := by ring
    · have hzero : corrF d = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
        have hm3 : 3 ≤ m := by omega
        by_cases hp1 : Nat.Prime m
        · have hmodd : ¬ 2 ∣ m := fun h2 => by
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp1).mp h2; omega
          have hev : 2 ∣ m + d := by omega
          have hp2 : ¬ Nat.Prime (m + d) := fun h2p => by
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h2p).mp hev; omega
          have hw2 : w (m + d) = 0 := by simp [w, hp2]
          dsimp [f]; split_ifs <;> simp [hw2]
        · have hw1 : w m = 0 := by simp [w, hp1]
          dsimp [f]; split_ifs <;> simp [hw1]
      rw [hzero]
      have hsing_nn : 0 ≤ CentralSelberg.singular d := le_trans (by norm_num) (CentralSelberg.singular_one_le d)
      positivity
  -- Cauchy-Schwarz on the off-diagonal sum
  have hoff_bd : 2 * ∑ d ∈ Finset.Icc 1 H, |corrG z H (d : ℤ)| * corrF d ≤
      (724064 * Real.exp 9) * (N : ℝ) * (H : ℝ) ^ 2 / (z : ℝ) := by
    have h1 : ∑ d ∈ Finset.Icc 1 H, |corrG z H (d : ℤ)| * corrF d ≤
        32912 * (N : ℝ) * ∑ d ∈ Finset.Icc 1 H, |corrG z H (d : ℤ)| * CentralSelberg.singular d := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have := mul_le_mul_of_nonneg_left (hcorrFd d hd) (abs_nonneg (corrG z H (d : ℤ)))
      linarith
    have hCS_sq : (∑ d ∈ Finset.Icc 1 H, |corrG z H (d : ℤ)| * CentralSelberg.singular d) ^ 2 ≤
        (∑ d ∈ Finset.Icc 1 H, (corrG z H (d : ℤ)) ^ 2) *
          (∑ d ∈ Finset.Icc 1 H, (CentralSelberg.singular d) ^ 2) := by
      have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 H)
        (fun d => |corrG z H (d : ℤ)|) (fun d => CentralSelberg.singular d)
      simpa only [sq_abs] using this
    have hG_bd : ∑ d ∈ Finset.Icc 1 H, (corrG z H (d : ℤ)) ^ 2 ≤ 121 * (H : ℝ) ^ 3 / (z : ℝ) ^ 2 :=
      (sum_corrG_sq_le_fourth z H).trans (hL62 H hHH0 0 H (Nat.zero_le H) le_rfl)
    have hS_bd : ∑ d ∈ Finset.Icc 1 H, (CentralSelberg.singular d) ^ 2 ≤ Real.exp 18 * (H : ℝ) :=
      sum_Icc_one_singular_sq_le H
    have hprod : (∑ d ∈ Finset.Icc 1 H, |corrG z H (d : ℤ)| * CentralSelberg.singular d) ^ 2 ≤
        (11 * Real.exp 9 * (H : ℝ) ^ 2 / (z : ℝ)) ^ 2 := by
      refine hCS_sq.trans ((mul_le_mul hG_bd hS_bd (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_)
      have hexp18 : (Real.exp 9) ^ 2 = Real.exp 18 := by
        rw [sq, ← Real.exp_add]; norm_num
      field_simp [hzpos.ne']
      rw [← hexp18]; ring
    have hCS : ∑ d ∈ Finset.Icc 1 H, |corrG z H (d : ℤ)| * CentralSelberg.singular d ≤
        11 * Real.exp 9 * (H : ℝ) ^ 2 / (z : ℝ) := by
      have hnn : 0 ≤ 11 * Real.exp 9 * (H : ℝ) ^ 2 / (z : ℝ) := by positivity
      nlinarith [hprod, sq_nonneg (∑ d ∈ Finset.Icc 1 H, |corrG z H (d : ℤ)| * CentralSelberg.singular d -
        11 * Real.exp 9 * (H : ℝ) ^ 2 / (z : ℝ))]
    calc
      2 * ∑ d ∈ Finset.Icc 1 H, |corrG z H (d : ℤ)| * corrF d
        ≤ 2 * (32912 * (N : ℝ) * (11 * Real.exp 9 * (H : ℝ) ^ 2 / (z : ℝ))) := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_left hCS (by positivity))
      _ = (724064 * Real.exp 9) * (N : ℝ) * (H : ℝ) ^ 2 / (z : ℝ) := by ring
  exact hexp.trans (by exact add_le_add hdiag hoff_bd)

lemma L1_Rminus_sub_PVminus {z : ℕ} (hz : 2 ≤ z) :
    ∃ N1 H1 : ℕ, 16 ≤ N1 ∧ 16 ≤ H1 ∧
      ∀ N H : ℕ, N1 ≤ N → H1 ≤ H → 2 * H ≤ N →
        (∑ n ∈ Finset.Icc (N + 1) (2 * N), |Rminus n 0 H - PVminus z n 0 H|) / ((N : ℝ) * (H : ℝ)) ≤
          Real.sqrt (16 * (4 + 2 * (V z : ℝ) ^ 2) * (Real.log (N : ℝ) * Real.log (H : ℝ) / (H : ℝ)) +
            (724064 * Real.exp 9) / (z : ℝ)) := by
  obtain ⟨N1, H1, hN1, hH1, hL2⟩ := L2_Rminus_sub_PVminus hz
  refine ⟨N1, H1, hN1, hH1, ?_⟩
  intro N H hN hH hHN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hCS : (∑ n ∈ Finset.Icc (N + 1) (2 * N), |Rminus n 0 H - PVminus z n 0 H|) ^ 2 ≤
      (N : ℝ) * ∑ n ∈ Finset.Icc (N + 1) (2 * N), (Rminus n 0 H - PVminus z n 0 H) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (N + 1) (2 * N))
      (fun _ => (1 : ℝ)) (fun n => |Rminus n 0 H - PVminus z n 0 H|)
    simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, sq_abs] at h1
    have hcard : 2 * N + 1 - (N + 1) = N := by omega
    rw [hcard] at h1
    exact h1
  have hsq_le : ((∑ n ∈ Finset.Icc (N + 1) (2 * N), |Rminus n 0 H - PVminus z n 0 H|) / ((N : ℝ) * (H : ℝ))) ^ 2 ≤
      16 * (4 + 2 * (V z : ℝ) ^ 2) * (Real.log (N : ℝ) * Real.log (H : ℝ) / (H : ℝ)) +
        (724064 * Real.exp 9) / (z : ℝ) := by
    rw [div_pow, div_le_iff₀ (by positivity : 0 < ((N : ℝ) * (H : ℝ)) ^ 2)]
    refine hCS.trans ((mul_le_mul_of_nonneg_left (hL2 N H hN hH hHN) hNpos.le).trans_eq ?_)
    field_simp [hNpos.ne', hHpos.ne', hzpos.ne']
  exact Real.le_sqrt_of_sq_le hsq_le

lemma L1_SV_sub_S {z : ℕ} (hz : 8 ≤ z) :
    ∃ N2 : ℕ, 16 ≤ N2 ∧ ∀ N : ℕ, N2 ≤ N →
      (∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |SV z n - S n|) / (N : ℝ) ≤
        100 * Real.exp 18 / (z : ℝ) := by
  have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  let Cprod : ℝ := Real.exp (9 + 2 * 9 / (1 / 20 : ℝ)) * (2 : ℝ) ^ (9 * (1 / 20 : ℝ))
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have h1 : Tendsto (fun N : ℕ => Cprod * (N : ℝ) ^ (9 / 20 : ℝ) / (N : ℝ)) atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ => Cprod * x ^ (-(11 / 20 : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 11 / 20 by norm_num)).const_mul Cprod
    refine (h0.comp ht).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    dsimp only [Function.comp_apply]
    rw [mul_div_assoc, ← Real.rpow_sub_one hNp.ne']
    congr 2; norm_num
  have h2 : Tendsto (fun N : ℕ => ((1 + Real.log (2 * (N : ℝ))) ^ 2 + 2 / (z : ℝ)) / (N : ℝ)) atTop (nhds 0) := by
    have hlog := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp ht
    have hinv : Tendsto (fun N : ℕ => ((1 + Real.log 2) ^ 2 * 2 + 2 / (z : ℝ)) / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ht
    have hdom : Tendsto (fun N : ℕ => 2 * ((Real.log (N : ℝ)) ^ 2 / (1 * (N : ℝ) + 0)) +
        ((1 + Real.log 2) ^ 2 * 2 + 2 / (z : ℝ)) / (N : ℝ)) atTop (nhds 0) := by
      simpa using (hlog.const_mul 2).add hinv
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    rw [Real.norm_of_nonneg (by positivity), one_mul, add_zero, Real.log_mul (by norm_num) hNp.ne']
    have hsq : (1 + (Real.log 2 + Real.log (N : ℝ))) ^ 2 ≤
        2 * (Real.log (N : ℝ)) ^ 2 + 2 * (1 + Real.log 2) ^ 2 := by
      nlinarith [sq_nonneg ((1 + Real.log 2) - Real.log (N : ℝ))]
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hNp.le
  have hev1 := h1.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hev2 := h2.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (z : ℝ) ^ 2 by positivity))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hev1.and hev2)
  refine ⟨max N0 16, le_max_right _ _, ?_⟩
  intro N hN
  obtain ⟨hprod_lt, hsig_lt⟩ := hN0 N ((le_max_left _ _).trans hN)
  have hN16 : 16 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let I := Finset.Icc (N + 1) (2 * N)
  have hcardI : (I.card : ℝ) = (N : ℝ) := by
    dsimp [I]; rw [Nat.card_Icc]; exact_mod_cast (show 2 * N + 1 - (N + 1) = N by omega)
  have hprod_le : ∏ p ∈ (2 * N).primesLE, (1 + (9 : ℝ) / (p : ℝ)) ≤ (N : ℝ) := by
    have hp := prod_one_add_const_div_prime_le (c := 9) (δ := 1 / 20) (by norm_num) (by norm_num)
      (by norm_num) (show 2 ≤ 2 * N by omega)
    have hpow : ((2 * N : ℕ) : ℝ) ^ ((9 : ℝ) * (1 / 20 : ℝ)) =
        (2 : ℝ) ^ ((9 : ℝ) * (1 / 20 : ℝ)) * (N : ℝ) ^ (9 / 20 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hNpos.le]; congr 2; norm_num
    rw [hpow] at hp
    have hlt : Cprod * (N : ℝ) ^ (9 / 20 : ℝ) < (N : ℝ) := (div_lt_one hNpos).mp hprod_lt
    refine hp.trans ?_
    dsimp [Cprod] at hlt
    linarith
  have hS_sq : ∑ n ∈ I, (S n) ^ 2 ≤ 4 * (Real.exp 18 + 1) * (N : ℝ) := by
    have h1 := sum_Icc_singular_sq_le_general (N + 1) (2 * N) (by omega)
    rw [hcardI] at h1
    have h2 : ∑ n ∈ I, (S n) ^ 2 ≤ 4 * ∑ n ∈ I, (CentralSelberg.singular n) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      rw [S_eq_two_C2_singular]
      have hC2 := C2_le_one
      have hC2p := C2_pos
      have hs0 : 0 ≤ CentralSelberg.singular n := le_trans (by norm_num) (CentralSelberg.singular_one_le n)
      have hle : 2 * C2 * CentralSelberg.singular n ≤ 2 * CentralSelberg.singular n := by nlinarith
      have hsq := pow_le_pow_left₀ (by positivity) hle 2
      linarith [show (2 * CentralSelberg.singular n) ^ 2 = 4 * CentralSelberg.singular n ^ 2 by ring]
    linarith
  have hsig_sq : ∑ n ∈ I, (sigmaZ z n) ^ 2 ≤ 7 * (N : ℝ) / (z : ℝ) ^ 2 := by
    have h1 := sum_Icc_sigmaZ_sq_le (z := z) (A := N + 1) (B := 2 * N) (by omega) (by omega)
    rw [hcardI] at h1
    have hmax : ((max 1 (2 * N) : ℕ) : ℝ) = 2 * (N : ℝ) := by
      rw [max_eq_right (by omega : 1 ≤ 2 * N)]; push_cast; ring
    rw [hmax] at h1
    have h2 : (1 + Real.log (2 * (N : ℝ))) ^ 2 + 2 / (z : ℝ) ≤ (N : ℝ) / (z : ℝ) ^ 2 := by
      have hm := (div_lt_iff₀ hNpos).mp hsig_lt
      linarith [show (1 / (z : ℝ) ^ 2) * (N : ℝ) = (N : ℝ) / (z : ℝ) ^ 2 by ring]
    have hadd : 6 * (N : ℝ) / (z : ℝ) ^ 2 + (N : ℝ) / (z : ℝ) ^ 2 = 7 * (N : ℝ) / (z : ℝ) ^ 2 := by ring
    linarith
  have hsum_Ssig : ∑ n ∈ I, S n * sigmaZ z n ≤ 12 * Real.exp 18 * (N : ℝ) / (z : ℝ) := by
    have hCS : (∑ n ∈ I, S n * sigmaZ z n) ^ 2 ≤
        (∑ n ∈ I, (S n) ^ 2) * (∑ n ∈ I, (sigmaZ z n) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq I S (sigmaZ z)
    have hbd : (∑ n ∈ I, S n * sigmaZ z n) ^ 2 ≤ (12 * Real.exp 18 * (N : ℝ) / (z : ℝ)) ^ 2 := by
      refine hCS.trans ((mul_le_mul hS_sq hsig_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_)
      have hexp1 : (1 : ℝ) ≤ Real.exp 18 := Real.one_le_exp (by norm_num)
      have hcoef : 28 * (Real.exp 18 + 1) ≤ (12 * Real.exp 18) ^ 2 := by nlinarith
      have hlhs : 4 * (Real.exp 18 + 1) * (N : ℝ) * (7 * (N : ℝ) / (z : ℝ) ^ 2) =
          (28 * (Real.exp 18 + 1)) * ((N : ℝ) / (z : ℝ)) ^ 2 := by ring
      have hrhs : (12 * Real.exp 18 * (N : ℝ) / (z : ℝ)) ^ 2 =
          (12 * Real.exp 18) ^ 2 * ((N : ℝ) / (z : ℝ)) ^ 2 := by ring
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    have hnn : 0 ≤ 12 * Real.exp 18 * (N : ℝ) / (z : ℝ) := by positivity
    nlinarith [sq_nonneg (∑ n ∈ I, S n * sigmaZ z n - 12 * Real.exp 18 * (N : ℝ) / (z : ℝ))]
  have hsum_S : ∑ n ∈ I, S n ≤ 6 * Real.exp 18 * (N : ℝ) := by
    have hCS : (∑ n ∈ I, S n) ^ 2 ≤ (N : ℝ) * (∑ n ∈ I, (S n) ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) S
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcardI] at h1
      exact h1
    have hbd : (∑ n ∈ I, S n) ^ 2 ≤ (6 * Real.exp 18 * (N : ℝ)) ^ 2 := by
      refine hCS.trans ((mul_le_mul_of_nonneg_left hS_sq hNpos.le).trans ?_)
      have hexp1 : (1 : ℝ) ≤ Real.exp 18 := Real.one_le_exp (by norm_num)
      have hcoef : 4 * (Real.exp 18 + 1) ≤ (6 * Real.exp 18) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (N : ℝ)]
    have hnn : 0 ≤ 6 * Real.exp 18 * (N : ℝ) := by positivity
    nlinarith [sq_nonneg (∑ n ∈ I, S n - 6 * Real.exp 18 * (N : ℝ))]
  have hmain : ∑ n ∈ I.filter Even, |SV z n - S n| ≤ 100 * Real.exp 18 * (N : ℝ) / (z : ℝ) := by
    have hpt : ∀ n ∈ I.filter Even, |SV z n - S n| ≤ 4 * (S n * sigmaZ z n) + (8 / (z : ℝ)) * S n := by
      intro n hn
      obtain ⟨hnI, hev⟩ := Finset.mem_filter.mp hn
      have hnpos : 0 < n := by have := (Finset.mem_Icc.mp hnI).1; omega
      have hdiff := (abs_SV_sub_S_le hz hev hnpos).1
      rw [abs_sub_comm] at hdiff
      linarith [show S n * (4 * sigmaZ z n + 8 / (z : ℝ)) = 4 * (S n * sigmaZ z n) + (8 / (z : ℝ)) * S n by ring]
    calc
      ∑ n ∈ I.filter Even, |SV z n - S n|
        ≤ ∑ n ∈ I.filter Even, (4 * (S n * sigmaZ z n) + (8 / (z : ℝ)) * S n) := Finset.sum_le_sum hpt
      _ ≤ ∑ n ∈ I, (4 * (S n * sigmaZ z n) + (8 / (z : ℝ)) * S n) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => by
            have hSn : 0 ≤ S n := by rw [S_eq_two_C2_singular]; have := C2_pos; have := CentralSelberg.singular_one_le n; positivity
            have hsig0 : 0 ≤ sigmaZ z n := Finset.sum_nonneg fun _ _ => by positivity
            positivity
      _ = 4 * (∑ n ∈ I, S n * sigmaZ z n) + (8 / (z : ℝ)) * (∑ n ∈ I, S n) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 4 * (12 * Real.exp 18 * (N : ℝ) / (z : ℝ)) + (8 / (z : ℝ)) * (6 * Real.exp 18 * (N : ℝ)) := by
          gcongr
      _ = 96 * Real.exp 18 * (N : ℝ) / (z : ℝ) := by ring
      _ ≤ 100 * Real.exp 18 * (N : ℝ) / (z : ℝ) := by
          have hpos : 0 ≤ Real.exp 18 * (N : ℝ) / (z : ℝ) := by positivity
          have hdiff : 100 * Real.exp 18 * (N : ℝ) / (z : ℝ) - 96 * Real.exp 18 * (N : ℝ) / (z : ℝ) =
              4 * (Real.exp 18 * (N : ℝ) / (z : ℝ)) := by ring
          linarith
  rw [div_le_iff₀ hNpos]
  linarith [show 100 * Real.exp 18 / (z : ℝ) * (N : ℝ) = 100 * Real.exp 18 * (N : ℝ) / (z : ℝ) by ring]

lemma tendsto_h_atTop_and_ratio {h : ℕ → ℕ}
    (hh_inf : Tendsto (fun N : ℕ => (h N : ℝ) / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) atTop atTop) :
    Tendsto (fun N : ℕ => (h N : ℝ)) atTop atTop ∧
    Tendsto (fun N : ℕ => Real.log (N : ℝ) / (h N : ℝ)) atTop (nhds 0) ∧
    Tendsto (fun N : ℕ => Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ)) atTop (nhds 0) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp ht
  have hloglog : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hprod_inf : Tendsto (fun N : ℕ => Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) atTop atTop :=
    hlog.atTop_mul_atTop₀ hloglog
  have hh_top : Tendsto (fun N : ℕ => (h N : ℝ)) atTop atTop := by
    have hmul := hh_inf.atTop_mul_atTop₀ hprod_inf
    refine hmul.congr' ?_
    filter_upwards [hprod_inf.eventually_gt_atTop 0] with N hpos
    exact div_mul_cancel₀ _ hpos.ne'
  have hinv_inf : Tendsto (fun N : ℕ => Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) / (h N : ℝ)) atTop (nhds 0) := by
    have h1 := tendsto_inv_atTop_zero.comp hh_inf
    refine h1.congr' ?_
    filter_upwards [hprod_inf.eventually_gt_atTop 0, hh_top.eventually_gt_atTop 0] with N _ _
    dsimp only [Function.comp_apply]
    rw [inv_div]
  have hlog_div_h : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (h N : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hinv_inf
    filter_upwards [hlog.eventually_gt_atTop 0, hloglog.eventually_ge_atTop 1, hh_top.eventually_gt_atTop 0] with N hL hLL hH
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hL.le hLL) hH.le
  have hloglog_div_log : Tendsto (fun N : ℕ => (2 * Real.log (Real.log (N : ℝ)) + 1) / Real.log (N : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun N : ℕ => 2 * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) + 1 / Real.log (N : ℝ))
        atTop (nhds (2 * 0 + 0)) := ((h1.comp hlog).const_mul 2).add (tendsto_const_nhds.div_atTop hlog)
    simp only [mul_zero, add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with N hL
    field_simp [hL.ne']
  have hdom : Tendsto (fun N : ℕ => 2 * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) / (h N : ℝ)) +
      (2 * Real.log (Real.log (N : ℝ)) + 1) / Real.log (N : ℝ)) atTop (nhds 0) := by
    simpa using (hinv_inf.const_mul 2).add hloglog_div_log
  have hrat : Tendsto (fun N : ℕ => Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [hlog.eventually_gt_atTop 1, hloglog.eventually_gt_atTop 0, hh_top.eventually_gt_atTop 1] with N hL hLL hH
    have hLpos : 0 < Real.log (N : ℝ) := by linarith
    have hHpos : 0 < (h N : ℝ) := by linarith
    have hlogH0 : 0 ≤ Real.log (h N : ℝ) := Real.log_nonneg hH.le
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hle : (h N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2
    · have hlogH_le : Real.log (h N : ℝ) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
        have h1 := Real.log_le_log hHpos hle
        rw [Real.log_pow] at h1; norm_num at h1; exact h1
      have hterm1 : Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ) ≤
          2 * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) / (h N : ℝ)) := by
        rw [show 2 * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) / (h N : ℝ)) =
          Real.log (N : ℝ) * (2 * Real.log (Real.log (N : ℝ))) / (h N : ℝ) by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogH_le hLpos.le) hHpos.le
      have hterm2 : 0 ≤ (2 * Real.log (Real.log (N : ℝ)) + 1) / Real.log (N : ℝ) := by positivity
      linarith
    · push Not at hle
      let t : ℝ := (h N : ℝ) / (Real.log (N : ℝ)) ^ 2
      have ht1 : 1 < t := (one_lt_div (sq_pos_of_pos hLpos)).mpr hle
      have ht0 : 0 < t := by linarith
      have hheq : (h N : ℝ) = (Real.log (N : ℝ)) ^ 2 * t := by
        dsimp [t]; field_simp [hLpos.ne']
      have hlogH : Real.log (h N : ℝ) = 2 * Real.log (Real.log (N : ℝ)) + Real.log t := by
        rw [hheq, Real.log_mul (sq_pos_of_pos hLpos).ne' ht0.ne', Real.log_pow]; norm_num
      have hlogt : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht0]
      have hterm2 : Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ) ≤
          (2 * Real.log (Real.log (N : ℝ)) + 1) / Real.log (N : ℝ) := by
        rw [hlogH, hheq]
        have heq : Real.log (N : ℝ) * (2 * Real.log (Real.log (N : ℝ)) + Real.log t) /
            ((Real.log (N : ℝ)) ^ 2 * t) =
            (2 * Real.log (Real.log (N : ℝ)) / t + Real.log t / t) / Real.log (N : ℝ) := by
          field_simp [hLpos.ne', ht0.ne']
        rw [heq]
        refine div_le_div_of_nonneg_right ?_ hLpos.le
        have ha : 2 * Real.log (Real.log (N : ℝ)) / t ≤ 2 * Real.log (Real.log (N : ℝ)) :=
          div_le_self (by positivity) ht1.le
        have hb : Real.log t / t ≤ 1 := (div_le_one ht0).mpr hlogt
        linarith
      have hterm1 : 0 ≤ 2 * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) / (h N : ℝ)) := by positivity
      linarith
  exact ⟨hh_top, hlog_div_h, hrat⟩

/-! ### Exact 1-period wheel-block identities for Direction (⇒) -/

lemma sum_Ico_mod_SV_exact {z q : ℕ} (hz : 2 ≤ z) (hq0 : 0 < q) (hqV : q ∣ V z) (τ n : ℕ) :
    ∑ n' ∈ (Finset.Ico n (n + V z)).filter (fun m => m ≡ τ [MOD q]), SV z n' =
      ((V z / q : ℕ) : ℝ) * Sq q τ := by
  let W := V z / q
  have hVW : V z = q * W := (Nat.mul_div_cancel' hqV).symm
  have hVpos : 0 < V z := V_pos z
  have hWpos : 0 < W := Nat.div_pos (Nat.le_of_dvd hVpos hqV) hq0
  let r0 := q - n % q + τ % q
  let first := n + r0 % q
  have hfirst_mod : first ≡ τ [MOD q] := by
    dsimp [first, r0]
    change (n + (q - n % q + τ % q) % q) % q = τ % q
    have hm : n % q < q := Nat.mod_lt n hq0
    have h1 : n % q + (q - n % q + τ % q) = q + τ % q := by omega
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod, h1, Nat.add_mod_left, Nat.mod_mod]
  have hfirst_ge : n ≤ first := Nat.le_add_right _ _
  have hfirst_lt : first < n + q := by
    dsimp [first]
    have hlt : r0 % q < q := Nat.mod_lt r0 hq0
    omega
  have hbij : (Finset.Ico n (n + V z)).filter (fun m => m ≡ τ [MOD q]) =
      (Finset.range W).image (fun j => first + j * q) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hmn, hmV⟩, hmod⟩
      have hge : first ≤ m := by
        by_contra hlt
        push Not at hlt
        have hd : m - n < q := by omega
        have hmf : first - n < q := by omega
        have heq : (first - n) % q = (m - n) % q := by
          have hfn : first ≡ m [MOD q] := hfirst_mod.trans hmod.symm
          have h1 : first = n + (first - n) := by omega
          have h2 : m = n + (m - n) := by omega
          have hfnZ : (first : ZMod q) = (m : ZMod q) := (ZMod.natCast_eq_natCast_iff first m q).mpr hfn
          have hmod1 : (first : ZMod q) = (n : ZMod q) + ((first - n : ℕ) : ZMod q) := by
            rw [← Nat.cast_add, ← h1]
          have hmod2 : (m : ZMod q) = (n : ZMod q) + ((m - n : ℕ) : ZMod q) := by
            rw [← Nat.cast_add, ← h2]
          have hdiff : ((first - n : ℕ) : ZMod q) = ((m - n : ℕ) : ZMod q) := by
            exact add_left_cancel (hmod1.symm.trans (hfnZ.trans hmod2))
          exact (ZMod.natCast_eq_natCast_iff (first - n) (m - n) q).mp hdiff
        rw [Nat.mod_eq_of_lt hmf, Nat.mod_eq_of_lt hd] at heq
        omega
      obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hge).mp (hfirst_mod.trans hmod.symm)
      have hjmul : m = first + j * q := by have : j * q = q * j := mul_comm j q; omega
      have hjlt : j < W := by
        have h1 : first + j * q < n + q * W := by rw [← hVW, ← hjmul]; exact hmV
        have h3 : j * q < W * q := by nlinarith
        exact (Nat.mul_lt_mul_right hq0).mp h3
      exact ⟨j, hjlt, hjmul.symm⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · rw [hVW]
        have : (j + 1) * q ≤ W * q := Nat.mul_le_mul_right q hj
        nlinarith
      · change (first + j * q) % q = τ % q
        rw [Nat.add_mul_mod_self_right]
        exact hfirst_mod
  rw [hbij, Finset.sum_image (fun j1 _ j2 _ h => by
    have : j1 * q = j2 * q := by omega
    exact (Nat.mul_left_inj hq0.ne').mp this)]
  have hblk := sum_SV_period_block hz hq0 hqV first
  have hSq : Sq q first = Sq q τ := by
    have : NeZero q := ⟨hq0.ne'⟩
    unfold Sq
    rw [goldbachCoprimeCount_eq_card, goldbachCoprimeCount_eq_card]
    congr 3; ext c
    simp only [mem_goldbachUnitSet]
    rw [(ZMod.natCast_eq_natCast_iff first τ q).mpr hfirst_mod]
  rw [hSq] at hblk
  exact hblk

lemma sum_Ico_mod_betaV_exact {z q : ℕ} (_hz : 2 ≤ z) (hq0 : 0 < q) (hqV : q ∣ V z)
    (τ n H : ℕ) (hH : 1 ≤ H) (hgt : V z + H < n) :
    let : NeZero q := ⟨hq0.ne'⟩
    ∑ n' ∈ (Finset.Ico n (n + V z)).filter (fun x => x ≡ τ [MOD q]),
      ∑ m ∈ Finset.Icc (n - H) (n - 1), betaV z (n' - m) * w m =
      ((V z : ℝ) / (q.totient : ℝ)) *
        ∑ a ∈ goldbachUnitSet q τ, TV q (n - H) (n - 1) a := by
  intro hqInst
  let : NeZero (V z) := ⟨V_ne_zero z⟩
  let W := V z / q
  have hVW : V z = q * W := (Nat.mul_div_cancel' hqV).symm
  have hsqV : Squarefree (V z) := V_squarefree z
  have hcopQW : Nat.Coprime q W := by rw [hVW] at hsqV; exact Nat.coprime_of_squarefree_mul hsqV
  have hWpos : 0 < W := Nat.div_pos (Nat.le_of_dvd (V_pos z) hqV) hq0
  have : NeZero W := ⟨hWpos.ne'⟩
  let e : ZMod (V z) ≃+* ZMod q × ZMod W :=
    (ZMod.ringEquivCongr hVW).trans (ZMod.chineseRemainder hcopQW)
  let Nset := (Finset.Ico n (n + V z)).filter (fun x => x ≡ τ [MOD q])
  let J := Finset.Icc (n - H) (n - 1)
  have hswap : ∑ n' ∈ Nset, ∑ m ∈ J, betaV z (n' - m) * w m =
      ∑ m ∈ J, (∑ n' ∈ Nset, betaV z (n' - m)) * w m := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => (Finset.sum_mul ..).symm
  have hmain_rew : ((V z : ℝ) / (q.totient : ℝ)) * ∑ a ∈ goldbachUnitSet q τ, TV q (n - H) (n - 1) a =
      ∑ m ∈ J, (if (m : ZMod q) ∈ goldbachUnitSet q τ then (V z : ℝ) / (q.totient : ℝ) else 0) * w m := by
    have hfib : ∑ a ∈ goldbachUnitSet q τ, TV q (n - H) (n - 1) a =
        ∑ m ∈ J.filter (fun m : ℕ => (m : ZMod q) ∈ goldbachUnitSet q τ), w m := by
      have hpart := Finset.sum_fiberwise_of_maps_to
        (s := J.filter (fun m : ℕ => (m : ZMod q) ∈ goldbachUnitSet q τ))
        (t := goldbachUnitSet q τ) (g := fun m : ℕ => (m : ZMod q))
        (fun m hm => (Finset.mem_filter.mp hm).2) w
      rw [← hpart]
      refine Finset.sum_congr rfl fun a ha => ?_
      unfold TV
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m; simp only [Finset.mem_filter, J]
      exact ⟨fun ⟨hm, hma⟩ => ⟨⟨hm, hma ▸ ha⟩, hma⟩, fun ⟨⟨hm, _⟩, hma⟩ => ⟨hm, hma⟩⟩
    rw [hfib, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
  rw [hswap, hmain_rew]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨hmA, hmB⟩ := Finset.mem_Icc.mp hm
  by_cases hpr : Nat.Prime m
  · have hmV : V z < m := by omega
    have hcopmV : Nat.Coprime m (V z) := (hpr.coprime_iff_not_dvd).mpr fun hd => by
      have := Nat.le_of_dvd (V_pos z) hd; omega
    have hcopmq : Nat.Coprime m q := hcopmV.coprime_dvd_right hqV
    have humq : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hcopmq
    let Pm : ZMod (V z) → Prop := fun x =>
      (e x).1 = (τ : ZMod q) ∧ IsUnit (x - (m : ZMod (V z)))
    have : DecidablePred Pm := Classical.decPred Pm
    have hbij_zmod : ((Finset.Ico n (n + V z)).filter (fun x : ℕ => Pm (x : ZMod (V z)))).card =
        (Finset.univ.filter Pm).card := by
      refine Finset.card_bij (fun x _ => (x : ZMod (V z))) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro x1 hx1 x2 hx2 heq
        have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hx1).1
        have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hx2).1
        have hmod := (ZMod.natCast_eq_natCast_iff x1 x2 (V z)).mp heq
        have hd1 : (x1 - n) % V z = (x2 - n) % V z := by
          have h1e : x1 = n + (x1 - n) := by omega
          have h2e : x2 = n + (x2 - n) := by omega
          have hZ1 : (x1 : ZMod (V z)) = (n : ZMod (V z)) + ((x1 - n : ℕ) : ZMod (V z)) := by
            rw [← Nat.cast_add, ← h1e]
          have hZ2 : (x2 : ZMod (V z)) = (n : ZMod (V z)) + ((x2 - n : ℕ) : ZMod (V z)) := by
            rw [← Nat.cast_add, ← h2e]
          exact (ZMod.natCast_eq_natCast_iff (x1 - n) (x2 - n) (V z)).mp
            (add_left_cancel (hZ1.symm.trans (heq.trans hZ2)))
        rw [Nat.mod_eq_of_lt (by omega : x1 - n < V z),
            Nat.mod_eq_of_lt (by omega : x2 - n < V z)] at hd1
        omega
      · intro y hy
        let d : ZMod (V z) := y - (n : ZMod (V z))
        refine ⟨n + d.val, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ?_⟩, ?_⟩, ?_⟩
        · have := d.val_lt; omega
        · have hcast : ((n + d.val : ℕ) : ZMod (V z)) = y := by
            push_cast; rw [ZMod.natCast_zmod_val]; dsimp [d]; abel
          rw [hcast]; exact (Finset.mem_filter.mp hy).2
        · push_cast; rw [ZMod.natCast_zmod_val]; dsimp [d]; abel
    have hcard_Pm : (Finset.univ.filter Pm).card =
        if (m : ZMod q) ∈ goldbachUnitSet q τ then W.totient else 0 := by
      have hcard_prod : (Finset.univ.filter Pm).card =
          (Finset.univ.filter (fun p : ZMod q × ZMod W =>
            p.1 = (τ : ZMod q) ∧ IsUnit (p.1 - (m : ZMod q)) ∧ IsUnit (p.2 - (m : ZMod W)))).card := by
        refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
        · intro x hx
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hx).2
          have hu : IsUnit (e (x - (m : ZMod (V z)))) := h2.map e
          rw [map_sub, map_natCast, Prod.isUnit_iff] at hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hu.1, hu.2⟩
        · intro x1 _ x2 _ h; exact e.injective h
        · intro p hp
          obtain ⟨h1, hu1, hu2⟩ := (Finset.mem_filter.mp hp).2
          refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1], ?_⟩, e.apply_symm_apply p⟩
          have hu : IsUnit (e (e.symm p - (m : ZMod (V z)))) := by
            rw [map_sub, e.apply_symm_apply, map_natCast, Prod.isUnit_iff]
            exact ⟨hu1, hu2⟩
          have hu' := hu.map e.symm
          rwa [e.symm_apply_apply] at hu'
      rw [hcard_prod]
      by_cases hgm : (m : ZMod q) ∈ goldbachUnitSet q τ
      · rw [ite_eq_left hgm]
        have huq : IsUnit ((τ : ZMod q) - (m : ZMod q)) := ((mem_goldbachUnitSet _).mp hgm).2
        have hbijW : (Finset.univ.filter (fun p : ZMod q × ZMod W =>
            p.1 = (τ : ZMod q) ∧ IsUnit (p.1 - (m : ZMod q)) ∧ IsUnit (p.2 - (m : ZMod W)))).card =
            (Finset.univ.filter (fun u : ZMod W => Nat.Coprime u.val W)).card := by
          refine Finset.card_bij (fun p _ => p.2 - (m : ZMod W)) ?_ ?_ ?_
          · intro p hp
            have hu2 := (Finset.mem_filter.mp hp).2.2.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (zmod_isUnit_iff_coprime_val _).mp hu2⟩
          · intro p1 hp1 p2 hp2 h
            have h1 := (Finset.mem_filter.mp hp1).2.1
            have h2 := (Finset.mem_filter.mp hp2).2.1
            exact Prod.ext (h1.trans h2.symm) (sub_left_inj.mp h)
          · intro u hu
            have huW : IsUnit u := (zmod_isUnit_iff_coprime_val u).mpr (Finset.mem_filter.mp hu).2
            exact ⟨((τ : ZMod q), u + (m : ZMod W)),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, huq, by simpa using huW⟩,
              by exact add_sub_cancel_right u (m : ZMod W)⟩
        rw [hbijW, card_zmod_coprime_eq_totient W]
      · rw [ite_eq_right hgm]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ ⟨h1, hu1, _⟩
        apply hgm
        rw [mem_goldbachUnitSet]
        exact ⟨humq, h1 ▸ hu1⟩
    have hcnt_n : (∑ n' ∈ Nset, betaV z (n' - m)) =
        ((V z : ℝ) / ((V z).totient : ℝ)) *
          (((Finset.Ico n (n + V z)).filter (fun x : ℕ => Pm (x : ZMod (V z)))).card : ℝ) := by
      have hfilt : (Finset.Ico n (n + V z)).filter (fun x : ℕ => Pm (x : ZMod (V z))) =
          Nset.filter (fun x => Nat.Coprime (x - m) (V z)) := by
        ext x
        simp only [Finset.mem_filter, Nset, Pm]
        constructor
        · rintro ⟨hxI, h1, h2⟩
          have hmx : m ≤ x := by have := (Finset.mem_Ico.mp hxI).1; omega
          have hc1 : (e (x : ZMod (V z))).1 = (x : ZMod q) := congrArg Prod.fst (map_natCast e x)
          have hmod : x ≡ τ [MOD q] := (ZMod.natCast_eq_natCast_iff x τ q).mp (hc1.symm.trans h1)
          have hcop : Nat.Coprime (x - m) (V z) := by
            rw [← ZMod.isUnit_iff_coprime, Nat.cast_sub hmx]; exact h2
          exact ⟨⟨hxI, hmod⟩, hcop⟩
        · rintro ⟨⟨hxI, hmod⟩, hcop⟩
          have hmx : m ≤ x := by have := (Finset.mem_Ico.mp hxI).1; omega
          have hc1 : (e (x : ZMod (V z))).1 = (x : ZMod q) := congrArg Prod.fst (map_natCast e x)
          have h1 : (e (x : ZMod (V z))).1 = (τ : ZMod q) :=
            hc1.trans ((ZMod.natCast_eq_natCast_iff x τ q).mpr hmod)
          have h2 : IsUnit ((x : ZMod (V z)) - (m : ZMod (V z))) := by
            rw [← Nat.cast_sub hmx]; exact (ZMod.isUnit_iff_coprime (x - m) (V z)).mpr hcop
          exact ⟨hxI, h1, h2⟩
      rw [hfilt]
      unfold betaV
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hcnt_n, hbij_zmod, hcard_Pm]
    congr 1
    by_cases hgm : (m : ZMod q) ∈ goldbachUnitSet q τ
    · rw [ite_eq_left hgm, ite_eq_left hgm]
      have htot : (V z).totient = q.totient * W.totient := by
        rw [hVW, Nat.totient_mul hcopQW]
      have hqφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
      have hWφ : (W.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hWpos).ne'
      rw [htot, Nat.cast_mul]
      field_simp [hqφ, hWφ]
    · simp [hgm]
  · simp [w, hpr]

lemma shift_PV_diff {z n n' H N : ℕ} (hn_lo : N + 1 ≤ n) (hn_hi : n ≤ 2 * N)
    (hn'_lo : n ≤ n') (hn'_hi : n' < n + V z) (hH : 1 ≤ H) (hHN : 2 * H ≤ N) (hVN : V z ≤ N) :
    |PVminus z n' 0 H - ∑ m ∈ Finset.Icc (n - H) (n - 1), betaV z (n' - m) * w m| ≤
      2 * (V z : ℝ) ^ 2 * Real.log (3 * (N : ℝ)) := by
  have hPV_eq : PVminus z n' 0 H = ∑ m ∈ Finset.Icc (n' - H) (n' - 1), betaV z (n' - m) * w m := by
    unfold PVminus
    refine Finset.sum_bij (fun t _ => n' - t) ?_ ?_ ?_ ?_
    · intro t ht; obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp ht; rw [Finset.mem_Icc]; omega
    · intro t1 ht1 t2 ht2 h
      have h1 := (Finset.mem_Ioc.mp ht1).2
      have h2 := (Finset.mem_Ioc.mp ht2).2
      omega
    · intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
      exact ⟨n' - m, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht
      have htn : t ≤ n' := by have := (Finset.mem_Ioc.mp ht).2; omega
      rw [Nat.sub_sub_self htn]
  rw [hPV_eq]
  let A := Finset.Icc (n' - H) (n' - 1)
  let B := Finset.Icc (n - H) (n - 1)
  let F : ℕ → ℝ := fun m => betaV z (n' - m) * w m
  have hdiff : ∑ m ∈ A, F m - ∑ m ∈ B, F m = ∑ m ∈ A \ B, F m - ∑ m ∈ B \ A, F m := by
    have hA : ∑ m ∈ A, F m = ∑ m ∈ A \ B, F m + ∑ m ∈ A ∩ B, F m := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
    have hB : ∑ m ∈ B, F m = ∑ m ∈ B \ A, F m + ∑ m ∈ B ∩ A, F m := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B A), Finset.sdiff_union_inter]
    rw [hA, hB, Finset.inter_comm B A]; ring
  rw [hdiff]
  have hF_le : ∀ m ∈ A ∪ B, F m ≤ (V z : ℝ) * Real.log (3 * (N : ℝ)) := by
    intro m hm
    have hm_le : m ≤ 3 * N := by
      rcases Finset.mem_union.mp hm with h | h
      · have := (Finset.mem_Icc.mp h).2; omega
      · have := (Finset.mem_Icc.mp h).2; omega
    have hb : betaV z (n' - m) ≤ (V z : ℝ) :=
      (betaV_le_ratio z _).trans (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast V_totient_pos z))
    have h3N : (1 : ℝ) ≤ 3 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      linarith
    exact mul_le_mul hb (w_le_log (by exact_mod_cast hm_le) h3N) (w_nonneg m) (Nat.cast_nonneg _)
  have hF_nn : ∀ m, 0 ≤ F m := fun m => mul_nonneg (betaV_nonneg _ _) (w_nonneg _)
  have hAB_sub : A \ B ⊆ Finset.Ico n n' := by
    intro m hm
    obtain ⟨hA, hB⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hA
    rw [Finset.mem_Icc] at hB
    rw [Finset.mem_Ico]; omega
  have hBA_sub : B \ A ⊆ Finset.Ico (n - H) (n' - H) := by
    intro m hm
    obtain ⟨hB, hA⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hB
    rw [Finset.mem_Icc] at hA
    rw [Finset.mem_Ico]; omega
  have hc1 : ((A \ B).card : ℝ) ≤ (V z : ℝ) := by
    have := (Finset.card_le_card hAB_sub).trans (by rw [Nat.card_Ico]; omega : (Finset.Ico n n').card ≤ V z)
    exact_mod_cast this
  have hc2 : ((B \ A).card : ℝ) ≤ (V z : ℝ) := by
    have := (Finset.card_le_card hBA_sub).trans (by rw [Nat.card_Ico]; omega : (Finset.Ico (n - H) (n' - H)).card ≤ V z)
    exact_mod_cast this
  have h3N_ge1 : (1 : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast (show 1 ≤ 3 * N by omega)
  have hlog3N_nn : 0 ≤ Real.log (3 * (N : ℝ)) := Real.log_nonneg h3N_ge1
  have hs1 : ∑ m ∈ A \ B, F m ≤ (V z : ℝ) ^ 2 * Real.log (3 * (N : ℝ)) := by
    calc
      ∑ m ∈ A \ B, F m
        ≤ ∑ _m ∈ A \ B, ((V z : ℝ) * Real.log (3 * (N : ℝ))) :=
          Finset.sum_le_sum fun m hm => hF_le m (Finset.mem_union_left _ (Finset.mem_sdiff.mp hm).1)
      _ = ((A \ B).card : ℝ) * ((V z : ℝ) * Real.log (3 * (N : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (V z : ℝ) * ((V z : ℝ) * Real.log (3 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hc1 (mul_nonneg (Nat.cast_nonneg _) hlog3N_nn)
      _ = (V z : ℝ) ^ 2 * Real.log (3 * (N : ℝ)) := by ring
  have hs2 : ∑ m ∈ B \ A, F m ≤ (V z : ℝ) ^ 2 * Real.log (3 * (N : ℝ)) := by
    calc
      ∑ m ∈ B \ A, F m
        ≤ ∑ _m ∈ B \ A, ((V z : ℝ) * Real.log (3 * (N : ℝ))) :=
          Finset.sum_le_sum fun m hm => hF_le m (Finset.mem_union_right _ (Finset.mem_sdiff.mp hm).1)
      _ = ((B \ A).card : ℝ) * ((V z : ℝ) * Real.log (3 * (N : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (V z : ℝ) * ((V z : ℝ) * Real.log (3 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hc2 (mul_nonneg (Nat.cast_nonneg _) hlog3N_nn)
      _ = (V z : ℝ) ^ 2 * Real.log (3 * (N : ℝ)) := by ring
  have hnn1 : 0 ≤ ∑ m ∈ A \ B, F m := Finset.sum_nonneg fun m _ => hF_nn m
  have hnn2 : 0 ≤ ∑ m ∈ B \ A, F m := Finset.sum_nonneg fun m _ => hF_nn m
  rw [abs_le]
  constructor <;> linarith

/-! ### Main Equivalence: Both Directions -/

set_option maxHeartbeats 800000 in
theorem rhs_implies_lhs (h : ℕ → ℕ)
    (hhN : ∀ N : ℕ, 16 ≤ N → (h N : ℝ) ≤ (N : ℝ) / 2)
    (hh_inf : Tendsto (fun N : ℕ => (h N : ℝ) / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) atTop atTop)
    (hRHS : ∀ (q : ℕ), 1 ≤ q → Squarefree q → ∀ (b : ℤ), Nat.Coprime b.natAbs q →
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc (N + 1) (2 * N),
        |(∑ m ∈ (Finset.Icc (n - h N) (n - 1)).filter (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - b), w m) -
          (h N : ℝ) / (q.totient : ℝ)|) / ((N : ℝ) * (h N : ℝ))) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter Even,
      |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - (h N : ℝ) * S n|) / ((N : ℝ) * (h N : ℝ)))
      atTop (nhds 0) := by
  obtain ⟨hh_top, _, hrat⟩ := tendsto_h_atTop_and_ratio hh_inf
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick fixed z ≥ 8 large enough
  let C_abs : ℝ := 724064 * Real.exp 9
  let z : ℕ := max 8 (max (Nat.ceil (16 * C_abs / ε ^ 2) + 1) (Nat.ceil (400 * Real.exp 18 / ε) + 1))
  have hz8 : 8 ≤ z := le_max_left _ _
  have hz2 : 2 ≤ z := by omega
  have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hCabs_bd : C_abs / (z : ℝ) ≤ (ε / 4) ^ 2 := by
    have hz1 : 16 * C_abs / ε ^ 2 ≤ (z : ℝ) := by
      have : Nat.ceil (16 * C_abs / ε ^ 2) ≤ z := by
        dsimp [z]; exact (le_max_left _ _).trans (le_max_right _ _) |> (le_trans (Nat.le_succ _))
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    rw [div_le_iff₀ hzpos]
    have hmul := mul_le_mul_of_nonneg_left hz1 (show (0 : ℝ) ≤ (ε / 4) ^ 2 by positivity)
    have hsimp : (ε / 4) ^ 2 * (16 * C_abs / ε ^ 2) = C_abs := by field_simp [hε.ne']; ring
    linarith
  have hCS_bd : 100 * Real.exp 18 / (z : ℝ) ≤ ε / 4 := by
    have hz2' : 400 * Real.exp 18 / ε ≤ (z : ℝ) := by
      have : Nat.ceil (400 * Real.exp 18 / ε) ≤ z := by
        dsimp [z]; exact (le_max_right _ _).trans (le_max_right _ _) |> (le_trans (Nat.le_succ _))
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    rw [div_le_iff₀ hzpos]
    have hmul := mul_le_mul_of_nonneg_left hz2' (show (0 : ℝ) ≤ ε / 4 by positivity)
    have hsimp : (ε / 4) * (400 * Real.exp 18 / ε) = 100 * Real.exp 18 := by field_simp [hε.ne']; ring
    linarith
  obtain ⟨N1, H1, hN1_16, hH1_16, hL1_R⟩ := L1_Rminus_sub_PVminus hz2
  obtain ⟨N2, hN2_16, hL1_S⟩ := L1_SV_sub_S hz8
  let : NeZero (V z) := ⟨V_ne_zero z⟩
  -- Finite sum over units c : ZMod (V z) tends to 0 by hRHS
  let U := Finset.univ.filter (fun c : ZMod (V z) => IsUnit c)
  have hU_tend : Tendsto (fun N : ℕ =>
      ((V z : ℝ) / ((V z).totient : ℝ)) * ∑ c ∈ U,
        (∑ n ∈ Finset.Icc (N + 1) (2 * N),
          |TV (V z) (n - h N) (n - 1) c - (h N : ℝ) / ((V z).totient : ℝ)|) / ((N : ℝ) * (h N : ℝ)))
      atTop (nhds 0) := by
    have hsum : Tendsto (fun N : ℕ => ∑ c ∈ U,
        (∑ n ∈ Finset.Icc (N + 1) (2 * N),
          |TV (V z) (n - h N) (n - 1) c - (h N : ℝ) / ((V z).totient : ℝ)|) / ((N : ℝ) * (h N : ℝ)))
        atTop (nhds 0) := by
      have hterm : ∀ c ∈ U, Tendsto (fun N : ℕ =>
          (∑ n ∈ Finset.Icc (N + 1) (2 * N),
            |TV (V z) (n - h N) (n - 1) c - (h N : ℝ) / ((V z).totient : ℝ)|) / ((N : ℝ) * (h N : ℝ)))
          atTop (nhds 0) := by
        intro c hc
        have hu : IsUnit c := (Finset.mem_filter.mp hc).2
        have hcop : Nat.Coprime (c.val : ℤ).natAbs (V z) := by
          rw [Int.natAbs_natCast]
          exact (zmod_isUnit_iff_coprime_val c).mp hu
        have ht := hRHS (V z) (V_pos z) (V_squarefree z) (c.val : ℤ) hcop
        refine ht.congr fun N => ?_
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        congr 2
        unfold TV
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext m
        simp only [Finset.mem_filter, dvd_sub_iff_zmod_eq, Int.cast_natCast, ZMod.natCast_zmod_val]
      have hfin : ∀ s : Finset (ZMod (V z)), (∀ c ∈ s, Tendsto (fun N : ℕ =>
          (∑ n ∈ Finset.Icc (N + 1) (2 * N),
            |TV (V z) (n - h N) (n - 1) c - (h N : ℝ) / ((V z).totient : ℝ)|) / ((N : ℝ) * (h N : ℝ)))
          atTop (nhds 0)) → Tendsto (fun N : ℕ => ∑ c ∈ s,
          (∑ n ∈ Finset.Icc (N + 1) (2 * N),
            |TV (V z) (n - h N) (n - 1) c - (h N : ℝ) / ((V z).totient : ℝ)|) / ((N : ℝ) * (h N : ℝ)))
          atTop (nhds 0) := by
        intro s
        refine Finset.induction_on s ?_ ?_
        · intro _; simpa using (tendsto_const_nhds (x := (0 : ℝ)))
        · intro a s' ha ih hs
          have h1 := hs a (Finset.mem_insert_self a s')
          have h2 := ih (fun c hc => hs c (Finset.mem_insert_of_mem hc))
          simpa [Finset.sum_insert ha] using h1.add h2
      exact hfin U hterm
    simpa using hsum.const_mul ((V z : ℝ) / ((V z).totient : ℝ))
  have hrat_mul : Tendsto (fun N : ℕ => 16 * (4 + 2 * (V z : ℝ) ^ 2) *
      (Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ))) atTop (nhds 0) := by
    simpa using hrat.const_mul (16 * (4 + 2 * (V z : ℝ) ^ 2))
  have hev_rat := hrat_mul.eventually (Iio_mem_nhds (show (0 : ℝ) < (ε / 4) ^ 2 by positivity))
  have hev_U := hU_tend.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
  have hev_H := hh_top.eventually_ge_atTop (H1 : ℝ)
  have hev_N := eventually_ge_atTop (max (max N1 N2) (2 * V z + 20))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hev_N.and (hev_H.and (hev_rat.and hev_U)))
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨hNbig, hHbig, hrat_lt, hU_lt⟩ := hN0 N hN
  have hN16 : 16 ≤ N := hN1_16.trans ((le_max_left _ _).trans ((le_max_left _ _).trans hNbig))
  have hN1_le : N1 ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hNbig)
  have hN2_le : N2 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hNbig)
  have hNV : 2 * V z + 20 ≤ N := (le_max_right _ _).trans hNbig
  have hH_le : H1 ≤ h N := by exact_mod_cast hHbig
  have hHN_real : (h N : ℝ) ≤ (N : ℝ) / 2 := hhN N hN16
  have h2HN : 2 * h N ≤ N := by
    have : (2 * (h N : ℝ)) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hHpos : (0 : ℝ) < (h N : ℝ) := by exact_mod_cast (show 0 < h N by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))]
  have hIoc_eq : ∀ n : ℕ, (∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) = Rminus n 0 (h N) := by
    intro n; unfold Rminus; refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  -- Triangle inequality pointwise on even n ∈ Icc (N+1) (2N)
  have hsplit : (∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter Even,
      |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - (h N : ℝ) * S n|) / ((N : ℝ) * (h N : ℝ)) ≤
      (∑ n ∈ Finset.Icc (N + 1) (2 * N), |Rminus n 0 (h N) - PVminus z n 0 (h N)|) / ((N : ℝ) * (h N : ℝ)) +
      (∑ n ∈ Finset.Icc (N + 1) (2 * N), |PVminus z n 0 (h N) - (h N : ℝ) * SV z n|) / ((N : ℝ) * (h N : ℝ)) +
      (∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |SV z n - S n|) / (N : ℝ) := by
    have hpt : ∀ n ∈ (Finset.Icc (N + 1) (2 * N)).filter Even,
        |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - (h N : ℝ) * S n| ≤
        |Rminus n 0 (h N) - PVminus z n 0 (h N)| +
        |PVminus z n 0 (h N) - (h N : ℝ) * SV z n| +
        (h N : ℝ) * |SV z n - S n| := by
      intro n _
      rw [hIoc_eq n]
      have t1 := abs_sub_le (Rminus n 0 (h N)) (PVminus z n 0 (h N)) ((h N : ℝ) * S n)
      have t2 := abs_sub_le (PVminus z n 0 (h N)) ((h N : ℝ) * SV z n) ((h N : ℝ) * S n)
      have t3 : |(h N : ℝ) * SV z n - (h N : ℝ) * S n| = (h N : ℝ) * |SV z n - S n| := by
        rw [← mul_sub, abs_mul, abs_of_pos hHpos]
      linarith
    have hsum_le : ∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter Even,
        |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - (h N : ℝ) * S n| ≤
        (∑ n ∈ Finset.Icc (N + 1) (2 * N), |Rminus n 0 (h N) - PVminus z n 0 (h N)|) +
        (∑ n ∈ Finset.Icc (N + 1) (2 * N), |PVminus z n 0 (h N) - (h N : ℝ) * SV z n|) +
        (h N : ℝ) * ∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |SV z n - S n| := by
      calc
        ∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter Even,
            |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - (h N : ℝ) * S n|
          ≤ ∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter Even,
              (|Rminus n 0 (h N) - PVminus z n 0 (h N)| +
                |PVminus z n 0 (h N) - (h N : ℝ) * SV z n| +
                (h N : ℝ) * |SV z n - S n|) := Finset.sum_le_sum hpt
        _ = (∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |Rminus n 0 (h N) - PVminus z n 0 (h N)|) +
            (∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |PVminus z n 0 (h N) - (h N : ℝ) * SV z n|) +
            (h N : ℝ) * (∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |SV z n - S n|) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ _ := by
              have ha : ∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |Rminus n 0 (h N) - PVminus z n 0 (h N)| ≤
                  ∑ n ∈ Finset.Icc (N + 1) (2 * N), |Rminus n 0 (h N) - PVminus z n 0 (h N)| :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.filter_subset Even (Finset.Icc (N + 1) (2 * N))) (fun _ _ _ => abs_nonneg _)
              have hb : ∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |PVminus z n 0 (h N) - (h N : ℝ) * SV z n| ≤
                  ∑ n ∈ Finset.Icc (N + 1) (2 * N), |PVminus z n 0 (h N) - (h N : ℝ) * SV z n| :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.filter_subset Even (Finset.Icc (N + 1) (2 * N))) (fun _ _ _ => abs_nonneg _)
              linarith
    have hdiv := div_le_div_of_nonneg_right hsum_le (by positivity : 0 ≤ (N : ℝ) * (h N : ℝ))
    have hrw : ((h N : ℝ) * ∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |SV z n - S n|) / ((N : ℝ) * (h N : ℝ)) =
        (∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |SV z n - S n|) / (N : ℝ) := by
      field_simp [hNpos.ne', hHpos.ne']
    rw [add_div, add_div, hrw] at hdiv
    exact hdiv
  -- Term 1 ≤ ε / 2 (actually √(ε²/16 + ε²/16) ≤ ε / 2)
  have hT1 : (∑ n ∈ Finset.Icc (N + 1) (2 * N), |Rminus n 0 (h N) - PVminus z n 0 (h N)|) / ((N : ℝ) * (h N : ℝ)) ≤
      ε / 2 := by
    refine (hL1_R N (h N) hN1_le hH_le h2HN).trans ?_
    have hinside : 16 * (4 + 2 * (V z : ℝ) ^ 2) * (Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ)) +
        (724064 * Real.exp 9) / (z : ℝ) ≤ (ε / 2) ^ 2 := by
      dsimp [C_abs] at hCabs_bd
      nlinarith [sq_nonneg ε]
    exact (Real.sqrt_le_sqrt hinside).trans_eq (Real.sqrt_sq (by positivity))
  -- Term 2 ≤ ε / 4 via PVminus_eq_sum_TV
  have hT2 : (∑ n ∈ Finset.Icc (N + 1) (2 * N), |PVminus z n 0 (h N) - (h N : ℝ) * SV z n|) / ((N : ℝ) * (h N : ℝ)) <
      ε / 4 := by
    have hpt2 : ∀ n ∈ Finset.Icc (N + 1) (2 * N),
        |PVminus z n 0 (h N) - (h N : ℝ) * SV z n| ≤
        ((V z : ℝ) / ((V z).totient : ℝ)) * ∑ c ∈ U,
          |TV (V z) (n - h N) (n - 1) c - (h N : ℝ) / ((V z).totient : ℝ)| := by
      intro n hn
      obtain ⟨hnlo, _⟩ := Finset.mem_Icc.mp hn
      have hPV := PVminus_eq_sum_TV (z := z) (n := n) (a := 0) (b := h N) (by omega) (by omega) (by omega)
      dsimp only at hPV
      rw [Nat.sub_zero] at hPV
      have hSV_rew : (h N : ℝ) * SV z n =
          ((V z : ℝ) / ((V z).totient : ℝ)) *
            ∑ _c ∈ goldbachUnitSet (V z) n, ((h N : ℝ) / ((V z).totient : ℝ)) := by
        unfold SV
        rw [Finset.sum_const, nsmul_eq_mul, ← goldbachCoprimeCount_eq_card]
        have hφ : ((V z).totient : ℝ) ≠ 0 := by exact_mod_cast (V_totient_pos z).ne'
        field_simp [hφ]
      rw [hPV, hSV_rew, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
      intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_goldbachUnitSet c).mp hc).1⟩
    have hsum2 : (∑ n ∈ Finset.Icc (N + 1) (2 * N), |PVminus z n 0 (h N) - (h N : ℝ) * SV z n|) / ((N : ℝ) * (h N : ℝ)) ≤
        ((V z : ℝ) / ((V z).totient : ℝ)) * ∑ c ∈ U,
          (∑ n ∈ Finset.Icc (N + 1) (2 * N),
            |TV (V z) (n - h N) (n - 1) c - (h N : ℝ) / ((V z).totient : ℝ)|) / ((N : ℝ) * (h N : ℝ)) := by
      have h1 := Finset.sum_le_sum hpt2
      rw [← Finset.mul_sum, Finset.sum_comm] at h1
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ (N : ℝ) * (h N : ℝ))
      refine h2.trans_eq ?_
      rw [mul_div_assoc, Finset.sum_div]
    exact lt_of_le_of_lt hsum2 hU_lt
  -- Term 3 ≤ ε / 4
  have hT3 : (∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |SV z n - S n|) / (N : ℝ) ≤ ε / 4 :=
    (hL1_S N hN2_le).trans hCS_bd
  linarith

set_option maxHeartbeats 800000 in
theorem lhs_implies_rhs_even (h : ℕ → ℕ)
    (hhN : ∀ N : ℕ, 16 ≤ N → (h N : ℝ) ≤ (N : ℝ) / 2)
    (hh_inf : Tendsto (fun N : ℕ => (h N : ℝ) / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) atTop atTop)
    (hLHS : Tendsto (fun N : ℕ => (∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter Even,
      |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - (h N : ℝ) * S n|) / ((N : ℝ) * (h N : ℝ)))
      atTop (nhds 0))
    (q : ℕ) (hq2 : 2 ∣ q) (hsq : Squarefree q) (b : ℤ) (hb : Nat.Coprime b.natAbs q) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc (N + 1) (2 * N),
      |(∑ m ∈ (Finset.Icc (n - h N) (n - 1)).filter (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - b), w m) -
        (h N : ℝ) / (q.totient : ℝ)|) / ((N : ℝ) * (h N : ℝ))) atTop (nhds 0) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero hsq.ne_zero
  let : NeZero q := ⟨hq0.ne'⟩
  obtain ⟨hh_top, hlog_div_h, hrat⟩ := tendsto_h_atTop_and_ratio hh_inf
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K : ℝ := (2 : ℝ) ^ q.primeFactors.card * (q.totient : ℝ)
  have hKpos : 0 < K := by
    have : 0 < q.totient := Nat.totient_pos.mpr hq0
    positivity
  let δ : ℝ := ε / (4 * K)
  have hδpos : 0 < δ := by positivity
  let C_abs : ℝ := 724064 * Real.exp 9
  let z : ℕ := max (max 8 q) (max (Nat.ceil (16 * C_abs / δ ^ 2) + 1) (Nat.ceil (400 * Real.exp 18 / δ) + 1))
  have hz8 : 8 ≤ z := (le_max_left _ _).trans (le_max_left _ _)
  have hz2 : 2 ≤ z := by omega
  have hqz : q ≤ z := (le_max_right _ _).trans (le_max_left _ _)
  have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hqV : q ∣ V z := dvd_V_of_squarefree hsq (fun p hp => (Nat.le_of_mem_primeFactors hp).trans hqz)
  have hCabs_bd : C_abs / (z : ℝ) ≤ (δ / 4) ^ 2 := by
    have hz1 : 16 * C_abs / δ ^ 2 ≤ (z : ℝ) := by
      have : Nat.ceil (16 * C_abs / δ ^ 2) ≤ z := by
        dsimp [z]; exact (le_max_left _ _).trans (le_max_right _ _) |> (le_trans (Nat.le_succ _))
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    rw [div_le_iff₀ hzpos]
    have hmul := mul_le_mul_of_nonneg_left hz1 (show (0 : ℝ) ≤ (δ / 4) ^ 2 by positivity)
    have hsimp : (δ / 4) ^ 2 * (16 * C_abs / δ ^ 2) = C_abs := by field_simp [hδpos.ne']; ring
    linarith
  have hCS_bd : 100 * Real.exp 18 / (z : ℝ) ≤ δ / 4 := by
    have hz2' : 400 * Real.exp 18 / δ ≤ (z : ℝ) := by
      have : Nat.ceil (400 * Real.exp 18 / δ) ≤ z := by
        dsimp [z]; exact (le_max_right _ _).trans (le_max_right _ _) |> (le_trans (Nat.le_succ _))
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    rw [div_le_iff₀ hzpos]
    have hmul := mul_le_mul_of_nonneg_left hz2' (show (0 : ℝ) ≤ δ / 4 by positivity)
    have hsimp : (δ / 4) * (400 * Real.exp 18 / δ) = 100 * Real.exp 18 := by field_simp [hδpos.ne']; ring
    linarith
  obtain ⟨N1, H1, hN1_16, hH1_16, hL1_R⟩ := L1_Rminus_sub_PVminus hz2
  obtain ⟨N2, hN2_16, hL1_S⟩ := L1_SV_sub_S hz8
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlogN_div_N : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
    have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp ht
    refine h0.congr fun N => by simp [Function.comp_apply]
  have hrat_mul : Tendsto (fun N : ℕ => 16 * (4 + 2 * (V z : ℝ) ^ 2) *
      (Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ))) atTop (nhds 0) := by
    simpa using hrat.const_mul (16 * (4 + 2 * (V z : ℝ) ^ 2))
  have hev_rat := hrat_mul.eventually (Iio_mem_nhds (show (0 : ℝ) < (δ / 4) ^ 2 by positivity))
  have hev_LHS := hLHS.eventually (Iio_mem_nhds (show (0 : ℝ) < δ / 4 by positivity))
  have hshift_mul : Tendsto (fun N : ℕ => K * (4 * (V z : ℝ) ^ 2) * (Real.log (N : ℝ) / (h N : ℝ)))
      atTop (nhds 0) := by
    simpa using hlog_div_h.const_mul (K * (4 * (V z : ℝ) ^ 2))
  have hev_shift := hshift_mul.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
  have hev_tail : ∀ᶠ N : ℕ in atTop,
      K * ((V z : ℝ) * (2 * (V z : ℝ) * Real.log (3 * (N : ℝ)) + (V z : ℝ)) / (N : ℝ)) < ε / 4 := by
    have h3 : Tendsto (fun N : ℕ =>
        K * ((V z : ℝ) * (2 * (V z : ℝ) * (Real.log 3 / (N : ℝ) + Real.log (N : ℝ) / (N : ℝ)) +
          (V z : ℝ) / (N : ℝ)))) atTop (nhds 0) := by
      have ha : Tendsto (fun N : ℕ => Real.log 3 / (N : ℝ) + Real.log (N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds.div_atTop ht).add hlogN_div_N
      have hb : Tendsto (fun N : ℕ => (V z : ℝ) / (N : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop ht
      simpa using ((ha.const_mul (2 * (V z : ℝ))).add hb).const_mul (V z : ℝ) |>.const_mul K
    refine (h3.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))).mono fun N hlt => ?_
    by_cases hN0' : N = 0
    · subst hN0'; simp only [Nat.cast_zero, mul_zero, Real.log_zero, zero_add, div_zero] at hlt ⊢; exact hlt
    · have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0'
      rw [Real.log_mul (by norm_num) hNp.ne']
      convert hlt using 2
      field_simp [hNp.ne']
  have hev_H := hh_top.eventually_ge_atTop (H1 : ℝ)
  have hev_N := eventually_ge_atTop (max (max N1 N2) (2 * V z + 20))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp
    (hev_N.and (hev_H.and (hev_rat.and (hev_LHS.and (hev_shift.and hev_tail)))))
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨hNbig, hHbig, hrat_lt, hLHS_lt, hshift_lt, htail_lt⟩ := hN0 N hN
  have hN16 : 16 ≤ N := hN1_16.trans ((le_max_left _ _).trans ((le_max_left _ _).trans hNbig))
  have hN1_le : N1 ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hNbig)
  have hN2_le : N2 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hNbig)
  have hNV : 2 * V z + 20 ≤ N := (le_max_right _ _).trans hNbig
  have hH_le : H1 ≤ h N := by exact_mod_cast hHbig
  have hHN_real : (h N : ℝ) ≤ (N : ℝ) / 2 := hhN N hN16
  have h2HN : 2 * h N ≤ N := by
    have : (2 * (h N : ℝ)) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hHpos : (0 : ℝ) < (h N : ℝ) := by exact_mod_cast (show 0 < h N by omega)
  have hVpos : (0 : ℝ) < (V z : ℝ) := by exact_mod_cast V_pos z
  have hqφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have h3N_ge1 : (1 : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast (show 1 ≤ 3 * N by omega)
  have hlog3 : 0 ≤ Real.log (3 * (N : ℝ)) := Real.log_nonneg h3N_ge1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))]
  -- Pointwise linear inversion bound at each n ∈ Icc (N+1) (2N)
  have hpt_inv : ∀ n ∈ Finset.Icc (N + 1) (2 * N),
      |(∑ m ∈ (Finset.Icc (n - h N) (n - 1)).filter (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - b), w m) -
        (h N : ℝ) / (q.totient : ℝ)| ≤
      (K / (V z : ℝ)) *
        ((∑ n' ∈ (Finset.Ico n (n + V z)).filter Even, |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'|) +
          2 * (V z : ℝ) ^ 3 * Real.log (3 * (N : ℝ))) := by
    intro n hn
    obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hn
    let ξ : ZMod q → ℝ := fun a => TV q (n - h N) (n - 1) a - (h N : ℝ) / (q.totient : ℝ)
    let Bn : ℝ := ((q.totient : ℝ) / (V z : ℝ)) *
      ((∑ n' ∈ (Finset.Ico n (n + V z)).filter Even, |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'|) +
        2 * (V z : ℝ) ^ 3 * Real.log (3 * (N : ℝ)))
    have hBn_nn : 0 ≤ Bn := by
      dsimp [Bn]
      have hsum0 : 0 ≤ ∑ n' ∈ (Finset.Ico n (n + V z)).filter Even, |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      positivity
    have hsys : ∀ τ : ℕ, Even τ → |∑ a ∈ goldbachUnitSet q τ, ξ a| ≤ Bn := by
      intro τ hτ
      let Nblk := (Finset.Ico n (n + V z)).filter (fun x => x ≡ τ [MOD q])
      have hsub_ev : Nblk ⊆ (Finset.Ico n (n + V z)).filter Even := by
        intro x hx
        obtain ⟨hxI, hmod⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨hxI, ?_⟩
        have h2mod : x % 2 = τ % 2 := hmod.of_dvd hq2
        obtain ⟨k, hk⟩ := hτ
        exact ⟨x / 2, by omega⟩
      have hPV_ex := sum_Ico_mod_betaV_exact hz2 hq0 hqV τ n (h N) (by omega) (by omega)
      have hSV_ex := sum_Ico_mod_SV_exact hz2 hq0 hqV τ n
      have hSV_scaled : ∑ n' ∈ Nblk, (h N : ℝ) * SV z n' =
          ((V z : ℝ) / (q.totient : ℝ)) * ∑ _a ∈ goldbachUnitSet q τ, ((h N : ℝ) / (q.totient : ℝ)) := by
        rw [← Finset.mul_sum, hSV_ex, Finset.sum_const, nsmul_eq_mul, ← goldbachCoprimeCount_eq_card]
        unfold Sq
        have hVW : ((V z / q : ℕ) : ℝ) * (q : ℝ) = (V z : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hqV
        have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
        field_simp [hqR, hqφpos.ne']
        nlinarith [hVW]
      have hξ_id : ((V z : ℝ) / (q.totient : ℝ)) * ∑ a ∈ goldbachUnitSet q τ, ξ a =
          ∑ n' ∈ Nblk, ((∑ m ∈ Finset.Icc (n - h N) (n - 1), betaV z (n' - m) * w m) -
            (h N : ℝ) * SV z n') := by
        dsimp [ξ]
        rw [Finset.sum_sub_distrib, mul_sub, ← hPV_ex, ← hSV_scaled, ← Finset.sum_sub_distrib]
      have hshift_blk : |∑ n' ∈ Nblk, ((∑ m ∈ Finset.Icc (n - h N) (n - 1), betaV z (n' - m) * w m) -
            PVminus z n' 0 (h N))| ≤ 2 * (V z : ℝ) ^ 3 * Real.log (3 * (N : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ n' ∈ Nblk, |(∑ m ∈ Finset.Icc (n - h N) (n - 1), betaV z (n' - m) * w m) - PVminus z n' 0 (h N)|
            ≤ ∑ _n' ∈ Nblk, (2 * (V z : ℝ) ^ 2 * Real.log (3 * (N : ℝ))) := by
              refine Finset.sum_le_sum fun n' hn' => ?_
              rw [abs_sub_comm]
              obtain ⟨hn'lo, hn'hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn').1
              exact shift_PV_diff hnlo hnhi hn'lo hn'hi (by omega) h2HN (by omega)
          _ = (Nblk.card : ℝ) * (2 * (V z : ℝ) ^ 2 * Real.log (3 * (N : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (V z : ℝ) * (2 * (V z : ℝ) ^ 2 * Real.log (3 * (N : ℝ))) := by
              have hcard : Nblk.card ≤ V z :=
                (Finset.card_filter_le (Finset.Ico n (n + V z)) _).trans_eq
                  (by rw [Nat.card_Ico, Nat.add_sub_cancel_left])
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = 2 * (V z : ℝ) ^ 3 * Real.log (3 * (N : ℝ)) := by ring
      have hmul_bd : ((V z : ℝ) / (q.totient : ℝ)) * |∑ a ∈ goldbachUnitSet q τ, ξ a| ≤
          (∑ n' ∈ (Finset.Ico n (n + V z)).filter Even, |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'|) +
            2 * (V z : ℝ) ^ 3 * Real.log (3 * (N : ℝ)) := by
        rw [← abs_of_pos (div_pos hVpos hqφpos), ← abs_mul, hξ_id]
        have hdecomp : ∑ n' ∈ Nblk, ((∑ m ∈ Finset.Icc (n - h N) (n - 1), betaV z (n' - m) * w m) -
              (h N : ℝ) * SV z n') =
            (∑ n' ∈ Nblk, (PVminus z n' 0 (h N) - (h N : ℝ) * SV z n')) +
            (∑ n' ∈ Nblk, ((∑ m ∈ Finset.Icc (n - h N) (n - 1), betaV z (n' - m) * w m) -
              PVminus z n' 0 (h N))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n' _ => by ring
        rw [hdecomp]
        have h1 : |∑ n' ∈ Nblk, (PVminus z n' 0 (h N) - (h N : ℝ) * SV z n')| ≤
            ∑ n' ∈ (Finset.Ico n (n + V z)).filter Even, |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_ev (fun _ _ _ => abs_nonneg _))
        exact (abs_add_le _ _).trans (by exact add_le_add h1 hshift_blk)
      have hm := mul_le_mul_of_nonneg_left hmul_bd (show (0 : ℝ) ≤ (q.totient : ℝ) / (V z : ℝ) by positivity)
      have hcancel : ((q.totient : ℝ) / (V z : ℝ)) * (((V z : ℝ) / (q.totient : ℝ)) * |∑ a ∈ goldbachUnitSet q τ, ξ a|) =
          |∑ a ∈ goldbachUnitSet q τ, ξ a| := by
        field_simp [hVpos.ne', hqφpos.ne']
      linarith
    have hinv := linear_system_inversion q hq2 hsq ξ Bn hBn_nn hsys
      (b : ZMod q) ((isUnit_intCast_zmod_iff b).mpr hb)
    have hξb : ξ (b : ZMod q) =
        (∑ m ∈ (Finset.Icc (n - h N) (n - 1)).filter (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - b), w m) -
          (h N : ℝ) / (q.totient : ℝ) := by
      dsimp [ξ, TV]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m; simp only [Finset.mem_filter, dvd_sub_iff_zmod_eq]
    rw [← hξb]
    refine hinv.trans_eq ?_
    dsimp [Bn, K]; ring
  -- Sum over n ∈ Icc (N+1) (2N)
  let gP : ℕ → ℝ := fun n' => if Even n' then |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'| else 0
  have hgP_nn : ∀ n', 0 ≤ gP n' := fun n' => by dsimp [gP]; split_ifs; exact abs_nonneg _; exact le_rfl
  have hsum_dbl : ∑ n ∈ Finset.Icc (N + 1) (2 * N),
      ∑ n' ∈ (Finset.Ico n (n + V z)).filter Even, |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'| ≤
      (V z : ℝ) * ∑ n' ∈ (Finset.Icc (N + 1) (2 * N + V z)).filter Even,
        |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'| := by
    have hrew1 : ∀ n ∈ Finset.Icc (N + 1) (2 * N),
        ∑ n' ∈ (Finset.Ico n (n + V z)).filter Even, |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'| =
        ∑ u ∈ Finset.range (V z), gP (n + u) := by
      intro n _
      rw [Finset.sum_filter]
      refine Finset.sum_bij (fun n' _ => n' - n) ?_ ?_ ?_ ?_
      · intro n' hn'; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn'; rw [Finset.mem_range]; omega
      · intro a ha b hb heq
        have := (Finset.mem_Ico.mp ha).1; have := (Finset.mem_Ico.mp hb).1; omega
      · intro u hu; exact ⟨n + u, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hu; omega⟩, by omega⟩
      · intro n' hn'
        have := (Finset.mem_Ico.mp hn').1
        have : n + (n' - n) = n' := by omega
        dsimp [gP]; rw [this]
    rw [Finset.sum_congr rfl hrew1, Finset.sum_comm]
    have hstep : ∀ u ∈ Finset.range (V z),
        ∑ n ∈ Finset.Icc (N + 1) (2 * N), gP (n + u) ≤
        ∑ n' ∈ (Finset.Icc (N + 1) (2 * N + V z)).filter Even, |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'| := by
      intro u hu
      have huV : u < V z := Finset.mem_range.mp hu
      have himg : ∑ n ∈ Finset.Icc (N + 1) (2 * N), gP (n + u) =
          ∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).image (fun n => n + u), gP n' :=
        (Finset.sum_image (fun _ _ _ _ h => by omega)).symm
      rw [himg, Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hgP_nn _)
      intro n' hn'
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hn'
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      rw [Finset.mem_Icc]; omega
    calc
      ∑ u ∈ Finset.range (V z), ∑ n ∈ Finset.Icc (N + 1) (2 * N), gP (n + u)
        ≤ ∑ _u ∈ Finset.range (V z),
            ∑ n' ∈ (Finset.Icc (N + 1) (2 * N + V z)).filter Even,
              |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'| := Finset.sum_le_sum hstep
      _ = (V z : ℝ) * ∑ n' ∈ (Finset.Icc (N + 1) (2 * N + V z)).filter Even,
            |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'| := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Split Icc (N+1) (2N + V z) into main Icc (N+1) (2N) and tail Icc (2N+1) (2N + V z)
  have htail_split : ∑ n' ∈ (Finset.Icc (N + 1) (2 * N + V z)).filter Even,
      |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'| ≤
      (∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'|) +
      (V z : ℝ) * (2 * (V z : ℝ) * Real.log (3 * (N : ℝ)) + (V z : ℝ)) * (h N : ℝ) := by
    have hU : Finset.Icc (N + 1) (2 * N + V z) =
        Finset.Icc (N + 1) (2 * N) ∪ Finset.Icc (2 * N + 1) (2 * N + V z) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hD : Disjoint (Finset.Icc (N + 1) (2 * N)) (Finset.Icc (2 * N + 1) (2 * N + V z)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hU, Finset.filter_union,
      Finset.sum_union (hD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have htail_pt : ∀ n' ∈ (Finset.Icc (2 * N + 1) (2 * N + V z)).filter Even,
        |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'| ≤
        (2 * (V z : ℝ) * Real.log (3 * (N : ℝ)) + (V z : ℝ)) * (h N : ℝ) := by
      intro n' hn'
      have hn'hi : n' ≤ 3 * N := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn').1).2; omega
      have hPV_nn : 0 ≤ PVminus z n' 0 (h N) :=
        Finset.sum_nonneg fun t _ => mul_nonneg (betaV_nonneg _ _) (w_nonneg _)
      have hPV_bd : PVminus z n' 0 (h N) ≤ (V z : ℝ) * Real.log (3 * (N : ℝ)) * (h N : ℝ) := by
        unfold PVminus
        calc
          ∑ t ∈ Finset.Ioc 0 (h N), betaV z t * w (n' - t)
            ≤ ∑ _t ∈ Finset.Ioc 0 (h N), ((V z : ℝ) * Real.log (3 * (N : ℝ))) := by
              refine Finset.sum_le_sum fun t _ => ?_
              have hb : betaV z t ≤ (V z : ℝ) :=
                (betaV_le_ratio z t).trans (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast V_totient_pos z))
              exact mul_le_mul hb (w_le_log (by exact_mod_cast (show n' - t ≤ 3 * N by omega)) h3N_ge1)
                (w_nonneg _) (Nat.cast_nonneg _)
          _ = (V z : ℝ) * Real.log (3 * (N : ℝ)) * (h N : ℝ) := by
              rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]; ring
      have hSV_nn : 0 ≤ (h N : ℝ) * SV z n' := mul_nonneg hHpos.le (SV_nonneg z n')
      have hSV_bd : (h N : ℝ) * SV z n' ≤ (V z : ℝ) * (h N : ℝ) := by
        have : SV z n' ≤ (V z : ℝ) :=
          (SV_le_ratio z n').trans (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast V_totient_pos z))
        nlinarith
      rw [abs_le]
      constructor <;> nlinarith
    have htail_sum : ∑ n' ∈ (Finset.Icc (2 * N + 1) (2 * N + V z)).filter Even,
        |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'| ≤
        (V z : ℝ) * (2 * (V z : ℝ) * Real.log (3 * (N : ℝ)) + (V z : ℝ)) * (h N : ℝ) := by
      have hcard : ((Finset.Icc (2 * N + 1) (2 * N + V z)).filter Even).card ≤ V z := by
        have hle := Finset.card_filter_le (Finset.Icc (2 * N + 1) (2 * N + V z)) Even
        rw [Nat.card_Icc] at hle
        omega
      calc
        ∑ n' ∈ (Finset.Icc (2 * N + 1) (2 * N + V z)).filter Even,
            |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'|
          ≤ ∑ _n' ∈ (Finset.Icc (2 * N + 1) (2 * N + V z)).filter Even,
              ((2 * (V z : ℝ) * Real.log (3 * (N : ℝ)) + (V z : ℝ)) * (h N : ℝ)) :=
            Finset.sum_le_sum htail_pt
        _ = (((Finset.Icc (2 * N + 1) (2 * N + V z)).filter Even).card : ℝ) *
              ((2 * (V z : ℝ) * Real.log (3 * (N : ℝ)) + (V z : ℝ)) * (h N : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (V z : ℝ) * ((2 * (V z : ℝ) * Real.log (3 * (N : ℝ)) + (V z : ℝ)) * (h N : ℝ)) := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = (V z : ℝ) * (2 * (V z : ℝ) * Real.log (3 * (N : ℝ)) + (V z : ℝ)) * (h N : ℝ) := by ring
    linarith
  -- Bound main PV - h*SV sum on [N+1, 2N] by δ
  have hIoc_eq : ∀ n : ℕ, (∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) = Rminus n 0 (h N) := by
    intro n; unfold Rminus; refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hmain_PV : (∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even,
      |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'|) / ((N : ℝ) * (h N : ℝ)) < δ := by
    have hpt : ∀ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even,
        |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'| ≤
        |Rminus n' 0 (h N) - PVminus z n' 0 (h N)| +
        |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n' - t)) - (h N : ℝ) * S n'| +
        (h N : ℝ) * |SV z n' - S n'| := by
      intro n' _
      rw [hIoc_eq n']
      have t1 := abs_sub_le (PVminus z n' 0 (h N)) (Rminus n' 0 (h N)) ((h N : ℝ) * SV z n')
      have t2 := abs_sub_le (Rminus n' 0 (h N)) ((h N : ℝ) * S n') ((h N : ℝ) * SV z n')
      rw [abs_sub_comm (PVminus z n' 0 (h N)) (Rminus n' 0 (h N))] at t1
      have t3 : |(h N : ℝ) * S n' - (h N : ℝ) * SV z n'| = (h N : ℝ) * |SV z n' - S n'| := by
        rw [← mul_sub, abs_mul, abs_of_pos hHpos, abs_sub_comm]
      linarith
    have hsum_le : (∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even,
        |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'|) / ((N : ℝ) * (h N : ℝ)) ≤
        (∑ n' ∈ Finset.Icc (N + 1) (2 * N), |Rminus n' 0 (h N) - PVminus z n' 0 (h N)|) / ((N : ℝ) * (h N : ℝ)) +
        (∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even,
          |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n' - t)) - (h N : ℝ) * S n'|) / ((N : ℝ) * (h N : ℝ)) +
        (∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |SV z n' - S n'|) / (N : ℝ) := by
      have h1 : ∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'| ≤
          (∑ n' ∈ Finset.Icc (N + 1) (2 * N), |Rminus n' 0 (h N) - PVminus z n' 0 (h N)|) +
          (∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even,
            |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n' - t)) - (h N : ℝ) * S n'|) +
          (h N : ℝ) * ∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |SV z n' - S n'| := by
        calc
          ∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'|
            ≤ ∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even,
                (|Rminus n' 0 (h N) - PVminus z n' 0 (h N)| +
                  |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n' - t)) - (h N : ℝ) * S n'| +
                  (h N : ℝ) * |SV z n' - S n'|) := Finset.sum_le_sum hpt
          _ = (∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |Rminus n' 0 (h N) - PVminus z n' 0 (h N)|) +
              (∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even,
                |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n' - t)) - (h N : ℝ) * S n'|) +
              (h N : ℝ) * ∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |SV z n' - S n'| := by
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ _ := by
                have ha : ∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |Rminus n' 0 (h N) - PVminus z n' 0 (h N)| ≤
                    ∑ n' ∈ Finset.Icc (N + 1) (2 * N), |Rminus n' 0 (h N) - PVminus z n' 0 (h N)| :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.filter_subset Even (Finset.Icc (N + 1) (2 * N))) (fun _ _ _ => abs_nonneg _)
                linarith
      have hdiv := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ (N : ℝ) * (h N : ℝ))
      have hrw : ((h N : ℝ) * ∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |SV z n' - S n'|) /
            ((N : ℝ) * (h N : ℝ)) =
          (∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |SV z n' - S n'|) / (N : ℝ) := by
        field_simp [hNpos.ne', hHpos.ne']
      rw [add_div, add_div, hrw] at hdiv
      exact hdiv
    have hT1 : (∑ n' ∈ Finset.Icc (N + 1) (2 * N), |Rminus n' 0 (h N) - PVminus z n' 0 (h N)|) /
        ((N : ℝ) * (h N : ℝ)) ≤ δ / 2 := by
      refine (hL1_R N (h N) hN1_le hH_le h2HN).trans ?_
      have hinside : 16 * (4 + 2 * (V z : ℝ) ^ 2) * (Real.log (N : ℝ) * Real.log (h N : ℝ) / (h N : ℝ)) +
          (724064 * Real.exp 9) / (z : ℝ) ≤ (δ / 2) ^ 2 := by
        dsimp [C_abs] at hCabs_bd; nlinarith [sq_nonneg δ]
      exact (Real.sqrt_le_sqrt hinside).trans_eq (Real.sqrt_sq (by positivity))
    have hT3 : (∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even, |SV z n' - S n'|) / (N : ℝ) ≤ δ / 4 :=
      (hL1_S N hN2_le).trans hCS_bd
    linarith
  -- Combine everything
  have htot : (∑ n ∈ Finset.Icc (N + 1) (2 * N),
      |(∑ m ∈ (Finset.Icc (n - h N) (n - 1)).filter (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - b), w m) -
        (h N : ℝ) / (q.totient : ℝ)|) / ((N : ℝ) * (h N : ℝ)) ≤
      K * ((∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even,
        |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'|) / ((N : ℝ) * (h N : ℝ))) +
      K * ((V z : ℝ) * (2 * (V z : ℝ) * Real.log (3 * (N : ℝ)) + (V z : ℝ)) / (N : ℝ)) +
      K * (4 * (V z : ℝ) ^ 2) * (Real.log (N : ℝ) / (h N : ℝ)) := by
    have h1 := Finset.sum_le_sum hpt_inv
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
    have hcard : 2 * N + 1 - (N + 1) = N := by omega
    rw [hcard] at h1
    have hlog3N : Real.log (3 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
      rw [Real.log_mul (by norm_num) hNpos.ne']
      have h3N : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ N by omega))
      linarith
    have hshift_le : (N : ℝ) * (2 * (V z : ℝ) ^ 3 * Real.log (3 * (N : ℝ))) ≤
        (V z : ℝ) * ((4 * (V z : ℝ) ^ 2) * (N : ℝ) * Real.log (N : ℝ)) := by
      have hV3 : (0 : ℝ) ≤ 2 * (N : ℝ) * (V z : ℝ) ^ 3 := by positivity
      have hm := mul_le_mul_of_nonneg_left hlog3N hV3
      linarith [show (N : ℝ) * (2 * (V z : ℝ) ^ 3 * Real.log (3 * (N : ℝ))) =
          (2 * (N : ℝ) * (V z : ℝ) ^ 3) * Real.log (3 * (N : ℝ)) by ring,
        show (V z : ℝ) * ((4 * (V z : ℝ) ^ 2) * (N : ℝ) * Real.log (N : ℝ)) =
          (2 * (N : ℝ) * (V z : ℝ) ^ 3) * (2 * Real.log (N : ℝ)) by ring]
    have h2 : ∑ n ∈ Finset.Icc (N + 1) (2 * N),
        |(∑ m ∈ (Finset.Icc (n - h N) (n - 1)).filter (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - b), w m) -
          (h N : ℝ) / (q.totient : ℝ)| ≤
        (K / (V z : ℝ)) *
          ((V z : ℝ) * ((∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even,
              |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'|) +
            (V z : ℝ) * (2 * (V z : ℝ) * Real.log (3 * (N : ℝ)) + (V z : ℝ)) * (h N : ℝ)) +
            (V z : ℝ) * ((4 * (V z : ℝ) ^ 2) * (N : ℝ) * Real.log (N : ℝ))) := by
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have ha := hsum_dbl.trans (mul_le_mul_of_nonneg_left htail_split hVpos.le)
      linarith
    have hdiv := div_le_div_of_nonneg_right h2 (by positivity : 0 ≤ (N : ℝ) * (h N : ℝ))
    refine hdiv.trans_eq ?_
    field_simp [hVpos.ne', hNpos.ne', hHpos.ne']
  have hKδ : K * ((∑ n' ∈ (Finset.Icc (N + 1) (2 * N)).filter Even,
      |PVminus z n' 0 (h N) - (h N : ℝ) * SV z n'|) / ((N : ℝ) * (h N : ℝ))) < ε / 4 := by
    have h1 := mul_lt_mul_of_pos_left hmain_PV hKpos
    have h2 : K * δ = ε / 4 := by dsimp [δ]; field_simp [hKpos.ne']
    linarith
  linarith

theorem lhs_implies_rhs (h : ℕ → ℕ)
    (hhN : ∀ N : ℕ, 16 ≤ N → (h N : ℝ) ≤ (N : ℝ) / 2)
    (hh_inf : Tendsto (fun N : ℕ => (h N : ℝ) / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) atTop atTop)
    (hLHS : Tendsto (fun N : ℕ => (∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter Even,
      |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - (h N : ℝ) * S n|) / ((N : ℝ) * (h N : ℝ)))
      atTop (nhds 0))
    (q : ℕ) (hq1 : 1 ≤ q) (hsq : Squarefree q) (b : ℤ) (hb : Nat.Coprime b.natAbs q) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc (N + 1) (2 * N),
      |(∑ m ∈ (Finset.Icc (n - h N) (n - 1)).filter (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - b), w m) -
        (h N : ℝ) / (q.totient : ℝ)|) / ((N : ℝ) * (h N : ℝ))) atTop (nhds 0) := by
  by_cases hq2 : 2 ∣ q
  · exact lhs_implies_rhs_even h hhN hh_inf hLHS q hq2 hsq b hb
  · have hcop2q : Nat.Coprime 2 q := (Nat.prime_two.coprime_iff_not_dvd).mpr hq2
    have hsq2q : Squarefree (2 * q) := (Nat.squarefree_mul hcop2q).mpr ⟨Nat.prime_two.squarefree, hsq⟩
    let b' : ℤ := if Even b then b + (q : ℤ) else b
    have hodd_b' : ¬ (2 : ℤ) ∣ b' := by
      dsimp [b']
      by_cases he : Even b
      · rw [ite_eq_left he]
        intro h2
        obtain ⟨k, hk⟩ := he
        have h2b : (2 : ℤ) ∣ b := ⟨k, by omega⟩
        have h2qZ : (2 : ℤ) ∣ (q : ℤ) := (dvd_add_right h2b).mp h2
        exact hq2 (Int.ofNat_dvd.mp h2qZ)
      · rw [ite_eq_right he]
        intro ⟨k, hk⟩; exact he ⟨k, by omega⟩
    have hcop_b'2 : Nat.Coprime b'.natAbs 2 := by
      rw [Nat.coprime_comm]
      exact (Nat.prime_two.coprime_iff_not_dvd).mpr fun h2 => hodd_b' (Int.ofNat_dvd_left.mpr h2)
    have hcop_b'q : Nat.Coprime b'.natAbs q := by
      have : NeZero q := ⟨hsq.ne_zero⟩
      rw [← isUnit_intCast_zmod_iff]
      have hcast : (b' : ZMod q) = (b : ZMod q) := by dsimp [b']; split_ifs <;> simp
      rw [hcast]; exact (isUnit_intCast_zmod_iff b).mpr hb
    have hcop_b'2q : Nat.Coprime b'.natAbs (2 * q) := hcop_b'2.mul_right hcop_b'q
    have htot2q : (2 * q).totient = q.totient := by
      rw [Nat.totient_mul hcop2q, Nat.totient_two, one_mul]
    have ht2 := lhs_implies_rhs_even h hhN hh_inf hLHS (2 * q) (dvd_mul_right 2 q) hsq2q b' hcop_b'2q
    refine ht2.congr' ?_
    filter_upwards [eventually_ge_atTop (16 : ℕ)] with N hN16
    have h2HN : 2 * h N ≤ N := by
      have := hhN N hN16
      have : 2 * (h N : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast this
    rw [htot2q]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hnlo, _⟩ := Finset.mem_Icc.mp hn
    congr 2
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm8 : 8 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
    by_cases hpr : Nat.Prime m
    · have hmodd : ¬ (2 : ℤ) ∣ (m : ℤ) := fun h2 => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp (Int.ofNat_dvd.mp h2); omega
      have h2diff : (2 : ℤ) ∣ (m : ℤ) - b' := by
        have : (m : ℤ) % 2 = 1 := by omega
        have : b' % 2 = 1 := by omega
        omega
      have hqdiff : (q : ℤ) ∣ (m : ℤ) - b ↔ (q : ℤ) ∣ (m : ℤ) - b' := by
        dsimp [b']; split_ifs
        · rw [show (m : ℤ) - (b + (q : ℤ)) = ((m : ℤ) - b) - (q : ℤ) by ring]
          exact (dvd_sub_left (dvd_refl (q : ℤ))).symm
        · rfl
      have hiff : (q : ℤ) ∣ (m : ℤ) - b ↔ ((2 * q : ℕ) : ℤ) ∣ (m : ℤ) - b' := by
        rw [hqdiff, Nat.cast_mul, Nat.cast_ofNat]
        exact ⟨fun hqd => (Int.isCoprime_iff_nat_coprime.mpr
            (by simpa using hcop2q : (2 : ℤ).natAbs.Coprime (q : ℤ).natAbs)).mul_dvd h2diff hqd,
          fun h2qd => (dvd_mul_left (q : ℤ) 2).trans h2qd⟩
      by_cases h1 : (q : ℤ) ∣ (m : ℤ) - b
      · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.mpr h))]
    · simp [w, hpr]

end
end KcSPE

theorem Conjectures.Goldbach.KcDeviationSmallPrimeEquivalence : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ h : ℕ → ℕ, (∀ N : ℕ, 16 ≤ N → (h N : ℝ) ≤ (N : ℝ) / 2) → Filter.Tendsto (fun N : ℕ => (h N : ℝ) / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) Filter.atTop Filter.atTop → ((Filter.Tendsto (fun N : ℕ => (∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter (fun n : ℕ => Even n), |(∑ t ∈ Finset.Icc 1 (h N), w t * w (n - t)) - (h N : ℝ) * S n|) / ((N : ℝ) * (h N : ℝ))) Filter.atTop (nhds 0)) ↔ (∀ (q : ℕ), 1 ≤ q → Squarefree q → ∀ (b : ℤ), Nat.Coprime b.natAbs q → Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc (N + 1) (2 * N), |(∑ m ∈ (Finset.Icc (n - h N) (n - 1)).filter (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - b), w m) - (h N : ℝ) / (Nat.totient q : ℝ)|) / ((N : ℝ) * (h N : ℝ))) Filter.atTop (nhds 0)))) := by
  classical
  intro w' twin' C2' S' h hhN hh_inf
  have hw : w' = KcDev.SingularWheel.w := by
    funext p; by_cases hp : Nat.Prime p <;> simp [w', KcDev.SingularWheel.w, hp]
  have htwin : twin' = KcDev.SingularWheel.twin := by
    funext p; by_cases hp : Nat.Prime p ∧ 2 < p <;> simp [twin', KcDev.SingularWheel.twin, hp]
  have hC2 : C2' = KcDev.SingularWheel.C2 := by
    dsimp only [C2', KcDev.SingularWheel.C2]; rw [htwin]
  have hS : S' = KcDev.SingularWheel.S := by
    funext n; dsimp only [S', KcDev.SingularWheel.S]; rw [hC2]
  rw [hw, hS]
  exact ⟨KcSPE.lhs_implies_rhs h hhN hh_inf, KcSPE.rhs_implies_lhs h hhN hh_inf⟩
