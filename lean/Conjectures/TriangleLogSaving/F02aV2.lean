import Mathlib
/- Adapted from the verified community module Conjectures.TriangleLogSaving.F02a
   (CGandGameEngineLearner/goldbach-proofs, Apache-2.0).
   The Schwartz construction here uses C-infinity rather than analyticity. -/
open scoped ContDiff

section

namespace TriangleF2

open Finset

set_option maxHeartbeats 1000000 in
theorem weighted_bound (Φ : ℝ → ℂ) (C M N : ℝ) (q : ℕ)
    (hC : 0 < C) (hM : 0 ≤ M) (hN : 0 < N)
    (hs : ∀ t : ℝ, t ≤ 0 ∨ C < t → Φ t = 0)
    (hm : ∀ t : ℝ, ‖Φ t‖ ≤ M)
    (c z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1)
    (hc : ∀ n, ‖c n‖ ≤ ∑ d ∈ q.divisors, if d ∣ n then (d : ℝ) else 0) :
    ‖∑' n : ℕ, Φ ((n : ℝ) / N) * c n * z n‖ ≤ C * M * N * (q.divisors.card : ℝ) := by
  classical
  let L : ℕ := ⌊C*N⌋₊
  have hL : (L : ℝ) ≤ C*N := Nat.floor_le (mul_nonneg hC.le hN.le)
  have hsupp (n : ℕ) (hn : n ∉ Icc 1 L) : Φ ((n : ℝ) / N) = 0 := by
    apply hs
    by_cases hz : n = 0
    · left
      simp [hz]
    · right
      have hnL : L < n := lt_of_not_ge (fun h => hn (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hz, h⟩))
      have hcast : C*N < (n : ℝ) := by
        exact (Nat.floor_lt (mul_nonneg hC.le hN.le)).mp hnL
      exact (lt_div_iff₀ hN).mpr hcast
  have hcount (d : ℕ) :
      (∑ n ∈ Icc 1 L, if d ∣ n then (d : ℝ) else 0) ≤ (L : ℝ) := by
    have heq : (Icc 1 L).filter (fun n => d ∣ n) =
        (range (L+1)).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
      ext n
      simp only [mem_filter, mem_Icc, mem_range]
      omega
    rw [← sum_filter, heq, sum_const, Nat.card_multiples', nsmul_eq_mul]
    exact_mod_cast Nat.div_mul_le_self L d
  rw [tsum_eq_sum (s := Icc 1 L) (fun n hn => by rw [hsupp n hn, zero_mul, zero_mul])]
  calc
    _ ≤ ∑ n ∈ Icc 1 L, ‖Φ ((n : ℝ) / N) * c n * z n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 L, M * (∑ d ∈ q.divisors, if d ∣ n then (d : ℝ) else 0) := by
      apply sum_le_sum
      intro n hn
      rw [norm_mul, norm_mul]
      calc
        _ ≤ ‖Φ ((n : ℝ) / N)‖ * ‖c n‖ := mul_le_of_le_one_right (by positivity) (hz n)
        _ ≤ M * (∑ d ∈ q.divisors, if d ∣ n then (d : ℝ) else 0) :=
          mul_le_mul (hm _) (hc n) (norm_nonneg _) hM
    _ = M * ∑ d ∈ q.divisors, ∑ n ∈ Icc 1 L, if d ∣ n then (d : ℝ) else 0 := by
      rw [← mul_sum, sum_comm]
    _ ≤ M * ∑ _d ∈ q.divisors, C*N :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => (hcount d).trans hL) hM
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      ring

end TriangleF2

end

section

namespace TriangleF2

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

-- Related verified arithmetic:
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d5cba9648d809f3f85ef44aa26aad9f02ca4f3f5/lean/Conjectures/Goldbach/B13BilateralVaughanReduction.lean#L3628-L3655
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d5cba9648d809f3f85ef44aa26aad9f02ca4f3f5/lean/Conjectures/Goldbach/B13BilateralVaughanReduction.lean#L3707-L3770
private def phase (q a n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a * n : ℕ) : ℂ) / (q : ℂ))

private lemma sum_zmod {d : ℕ} [NeZero d] (f : ZMod d → ℂ) :
    ∑ a ∈ range d, f (a : ZMod d) = ∑ z : ZMod d, f z := by
  apply sum_bij (s := range d) (t := (univ : Finset (ZMod d))) (fun a _ => (a : ZMod d))
  · simp
  · intro a ha b hb hab
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp ha),
      Nat.mod_eq_of_lt (mem_range.mp hb)] using congrArg ZMod.val hab
  · intro z _
    exact ⟨z.val, mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
  · intro a _
    rfl

private lemma primitive_sum (d n : ℕ) [NeZero d] :
    (∑ a ∈ range d, phase d a n) = if d ∣ n then (d : ℂ) else 0 := by
  have he (a : ℕ) : phase d a n = ZMod.stdAddChar ((n : ZMod d) * (a : ZMod d)) := by
    rw [mul_comm, ← Nat.cast_mul, ← Int.cast_natCast (a*n), ZMod.stdAddChar_coe]
    unfold phase
    simp only [Int.cast_natCast]
  simp_rw [he]
  rw [sum_zmod (fun z => ZMod.stdAddChar ((n : ZMod d) * z))]
  simp_rw [mul_comm (n : ZMod d)]
  rw [AddChar.sum_mulShift (n : ZMod d) (ZMod.isPrimitive_stdAddChar d), ZMod.card]
  have hone : (n : ZMod d) = 0 ↔ d ∣ n := by rw [ZMod.natCast_eq_zero_iff]
  by_cases h : d ∣ n
  · simp [h, hone.mpr h]
  · have hn : (n : ZMod d) ≠ 0 := fun hz => h (hone.mp hz)
    simp [h, hn]

private lemma moebius_indicator (q a : ℕ) (hq : 0 < q) :
    (∑ d ∈ q.divisors.filter (fun d => d ∣ a), (μ d : ℂ)) =
      if a.Coprime q then (1 : ℂ) else 0 := by
  let g := a.gcd q
  have hg : g ≠ 0 := (Nat.gcd_pos_of_pos_right a hq).ne'
  have he : q.divisors.filter (fun d => d ∣ a) = g.divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    exact ⟨fun h => ⟨Nat.dvd_gcd h.2 h.1.1, hg⟩,
      fun h => ⟨⟨h.1.trans (Nat.gcd_dvd_right _ _), hq.ne'⟩, h.1.trans (Nat.gcd_dvd_left _ _)⟩⟩
  have hm : (∑ d ∈ g.divisors, μ d) = (1 : ArithmeticFunction ℤ) g := by
    rw [← coe_mul_zeta_apply (f := μ), moebius_mul_coe_zeta]
  rw [he, ← Int.cast_sum, hm]
  change ((1 : ArithmeticFunction ℤ) g : ℂ) = if g = 1 then 1 else 0
  split_ifs with he <;> simp [he]

private lemma range_multiples (q d : ℕ) (hd : 0 < d) (hdq : d ∣ q) (f : ℕ → ℂ) :
    (∑ a ∈ (range q).filter (fun a => d ∣ a), f a) = ∑ b ∈ range (q / d), f (d*b) := by
  have he : d*(q/d) = q := Nat.mul_div_cancel' hdq
  symm
  refine sum_bij (fun b _ => d*b) ?_ ?_ ?_ ?_
  · intro b hb
    refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right d b⟩
    rw [← he]
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hb) hd
  · intro b _ c _ heq
    exact Nat.eq_of_mul_eq_mul_left hd heq
  · intro a ha
    obtain ⟨ha, b, rfl⟩ := mem_filter.mp ha
    have hlt : d*b < d*(q/d) := by simpa only [he] using mem_range.mp ha
    exact ⟨b, mem_range.mpr (Nat.lt_of_mul_lt_mul_left hlt), rfl⟩
  · intro b hb
    rfl

private theorem ramanujan_bound_quotient (q n : ℕ) (hq : 0 < q) :
    ‖∑ r ∈ (range q).filter (fun r => r.Coprime q),
      Complex.exp (2 * Real.pi * Complex.I * ((r * n : ℕ) : ℂ) / (q : ℂ))‖ ≤
    ∑ d ∈ q.divisors, if (q/d) ∣ n then ((q/d : ℕ) : ℝ) else 0 := by
  change ‖∑ a ∈ (range q).filter (fun a => a.Coprime q), phase q a n‖ ≤ _
  have hexpand :
      (∑ a ∈ (range q).filter (fun a => a.Coprime q), phase q a n) =
        ∑ d ∈ q.divisors, (μ d : ℂ) * (if (q/d) ∣ n then ((q/d : ℕ) : ℂ) else 0) := by
    calc
      _ = ∑ a ∈ range q, (∑ d ∈ q.divisors.filter (fun d => d ∣ a), (μ d : ℂ)) * phase q a n := by
        rw [sum_filter]
        apply sum_congr rfl
        intro a ha
        rw [moebius_indicator q a hq]
        split_ifs <;> simp
      _ = ∑ d ∈ q.divisors, (μ d : ℂ) * ∑ a ∈ (range q).filter (fun a => d ∣ a), phase q a n := by
        simp only [sum_filter, sum_mul, mul_sum, ite_mul, zero_mul, mul_ite, mul_zero]
        rw [sum_comm]
      _ = _ := by
        apply sum_congr rfl
        intro d hd
        have hdq := Nat.dvd_of_mem_divisors hd
        have hpos := Nat.pos_of_mem_divisors hd
        have hdiv : 0 < q/d := Nat.div_pos (Nat.le_of_dvd hq hdq) hpos
        let : NeZero (q/d) := ⟨hdiv.ne'⟩
        rw [range_multiples q d hpos hdq]
        congr 1
        rw [← primitive_sum (q/d) n]
        apply sum_congr rfl
        intro b hb
        unfold phase
        have he : (q : ℂ) = (d : ℂ) * ((q/d : ℕ) : ℂ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdq).symm
        rw [he]
        push_cast
        congr 1
        have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        field_simp
  rw [hexpand]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
  split_ifs
  · rw [norm_mul, Complex.norm_natCast]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _)
      (by rw [Complex.norm_intCast]; exact_mod_cast (abs_moebius_le_one (n := d)))
  · simp

theorem ramanujan_bound (q n : ℕ) (hq : 0 < q) :
    ‖∑ r ∈ (range q).filter (fun r => r.Coprime q),
      Complex.exp (2 * Real.pi * Complex.I * ((r * n : ℕ) : ℂ) / (q : ℂ))‖ ≤
    ∑ d ∈ q.divisors, if d ∣ n then (d : ℝ) else 0 := by
  refine (ramanujan_bound_quotient q n hq).trans_eq ?_
  refine sum_bij (fun d _ => q/d) ?_ ?_ ?_ ?_
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hq.ne'⟩
  · intro d hd e he hde
    have h := congrArg (q / ·) hde
    simpa only [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hq.ne',
      Nat.div_div_self (Nat.dvd_of_mem_divisors he) hq.ne'] using h
  · intro d hd
    have hdq := Nat.dvd_of_mem_divisors hd
    exact ⟨q/d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdq, hq.ne'⟩, Nat.div_div_self hdq hq.ne'⟩
  · intro d _
    rfl

end

end TriangleF2

end

section

namespace TriangleF2

open Finset

theorem residue_expansion (Φ : ℝ → ℂ) (C N x : ℝ) (q : ℕ)
    (hC : 0 < C) (hN : 0 < N) (hq : 0 < q)
    (hs : ∀ t : ℝ, t ≤ 0 ∨ C < t → Φ t = 0) :
    let S := (range q).filter (fun r => r.Coprime q)
    let c : ℕ → ℂ := fun n => ∑ r ∈ S,
      Complex.exp (2 * Real.pi * Complex.I * ((r*n : ℕ) : ℂ) / (q : ℂ))
    (∑' n : ℕ, Φ ((n:ℝ)/N) * c n *
      Complex.exp (2 * Real.pi * Complex.I * ((n:ℝ):ℂ) * (x:ℂ))) =
    ∑ r ∈ S, ∑' n : ℕ, Φ ((n:ℝ)/N) *
      Complex.exp (2 * Real.pi * Complex.I * ((n:ℝ):ℂ) * ((x+(r:ℝ)/(q:ℝ):ℝ):ℂ)) := by
  classical
  intro S c
  let K := range (⌊C*N⌋₊ + 1)
  let a (r n : ℕ) := Φ ((n:ℝ)/N) *
    Complex.exp (2 * Real.pi * Complex.I * ((n:ℝ):ℂ) * ((x+(r:ℝ)/(q:ℝ):ℝ):ℂ))
  have hA (r : ℕ) : Summable (a r) := by
    apply summable_of_ne_finset_zero (s := K)
    intro n hn
    have hn' : ⌊C*N⌋₊ < n := by
      change ¬n ∈ range (⌊C*N⌋₊ + 1) at hn
      rw [mem_range] at hn
      omega
    have hn'' : C*N < (n:ℝ) := (Nat.floor_lt (mul_nonneg hC.le hN.le)).mp hn'
    unfold a
    rw [hs _ (Or.inr ((lt_div_iff₀ hN).mpr hn'')), zero_mul]
  calc
    _ = ∑' n : ℕ, ∑ r ∈ S, a r n := by
      apply tsum_congr
      intro n
      unfold c a
      rw [mul_sum, sum_mul]
      apply sum_congr rfl
      intro r hr
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      field_simp
      ring
    _ = _ := Summable.tsum_finsetSum (fun r _ => hA r)

theorem unit_weight_norm (x : ℝ) (n : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((n:ℝ):ℂ) * (x:ℂ))‖ ≤ 1 := by
  rw [show 2 * Real.pi * Complex.I * ((n:ℝ):ℂ) * (x:ℂ) =
      ((2 * Real.pi * (n:ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

end TriangleF2

end

section

namespace TriangleP

open Real MeasureTheory
open scoped FourierTransform SchwartzMap
noncomputable section

def Φhat (Φ : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ t : ℝ, Φ t * Complex.exp (-2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))

def sample (Φ : ℝ → ℂ) (N y t : ℝ) : ℂ :=
  Φ (t/N) * Complex.exp (2 * π * Complex.I * (t:ℂ) * (y:ℂ))

theorem sample_support {Φ : ℝ → ℂ} {N C : ℝ} (y : ℝ) (hN : 0 < N)
    (hz : ∀ t : ℝ, t ≤ 0 ∨ C < t → Φ t = 0) :
    HasCompactSupport (sample Φ N y) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=0) (b:=C*N)) ?_
  intro t ht
  have h : ¬ (t/N ≤ 0 ∨ C < t/N) := by
    intro he
    exact ht (by simp only [sample, hz _ he, zero_mul])
  rw [not_or, not_le, not_lt] at h
  exact ⟨(div_pos_iff_of_pos_right hN |>.mp h.1).le, (div_le_iff₀ hN).mp h.2⟩

theorem sample_smooth {Φ : ℝ → ℂ} (N y : ℝ) (hc : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (sample Φ N y) := by
  have hs : ContDiff ℝ ∞ (fun t : ℝ => Φ (t/N)) := hc.comp (contDiff_id.div_const N)
  have hi : ContDiff ℝ ∞ (fun t : ℝ => (t:ℂ)) := Complex.ofRealCLM.contDiff
  unfold sample
  apply hs.mul
  fun_prop

/-- Dilation and modulation move the Fourier variable from m to N(m-y). -/
theorem sample_dual {N : ℝ} (hN : 0 < N) (Φ : ℝ → ℂ) (y m : ℝ) :
    𝓕 (sample Φ N y) m = (N:ℂ) * Φhat Φ (N * (m-y)) := by
  let g := fun t : ℝ => Φ t * Complex.exp (-2 * π * Complex.I *
    ((N * (m-y):ℝ):ℂ) * (t:ℂ))
  have he := Measure.integral_comp_div g N
  rw [abs_of_pos hN,Complex.real_smul] at he
  rw [Real.fourier_eq']
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [] with t
  have hi : inner ℝ t m = t * m := by simp [inner, mul_comm]
  rw [hi, smul_eq_mul, sample, mul_comm, mul_assoc, ← Complex.exp_add]
  unfold g
  congr 2
  have hN' : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp
  ring

theorem positive_samples {Φ : ℝ → ℂ} {N C : ℝ} (y : ℝ) (hN : 0 < N)
    (hz : ∀ t : ℝ, t ≤ 0 ∨ C < t → Φ t = 0) :
    (∑' n : ℕ, sample Φ N y n) = ∑' m : ℤ, sample Φ N y m := by
  have hs : Function.support (fun m : ℤ => sample Φ N y m) ⊆ Set.range Int.ofNat := by
    intro m hm
    have h0 : 0 ≤ m := by
      by_contra! h
      have h' : (m:ℝ) ≤ 0 := by exact_mod_cast h.le
      exact hm (by simp [sample,hz _ (Or.inl (div_nonpos_of_nonpos_of_nonneg h' hN.le))])
    exact ⟨m.toNat,Int.toNat_of_nonneg h0⟩
  simpa only [Int.ofNat_eq_natCast,Int.cast_natCast] using Int.ofNat_injective.tsum_eq hs

/-- As in the public R06b argument by dango1997, use quadratic Schwartz decay on the lattice. -/
theorem lattice (f : 𝓢(ℝ, ℂ)) : Summable (fun m : ℤ => ‖f m‖) := by
  have hd := (f.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite
  exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ) < 2)) hd.norm_left

theorem single (Φ : ℝ → ℂ) (C N y : ℝ) (_hC : 0 < C) (hN : 0 < N) (hc : ContDiff ℝ ∞ Φ)
    (hz : ∀ t : ℝ, t ≤ 0 ∨ C < t → Φ t = 0) :
    Summable (fun m : ℤ => ‖Φhat Φ (N*((m:ℝ)-y))‖) ∧
      (∑' n : ℕ, Φ ((n:ℝ)/N) * Complex.exp (2 * π * Complex.I * ((n:ℝ):ℂ) * (y:ℂ))) =
        (N:ℂ) * ∑' m : ℤ, Φhat Φ (N*((m:ℝ)-y)) := by
  let f : 𝓢(ℝ, ℂ) := (sample_support y hN hz).toSchwartzMap
    (sample_smooth N y hc)
  have hf (m : ℤ) : (𝓕 f) (m:ℝ) = (N:ℂ) * Φhat Φ (N*((m:ℝ)-y)) := by
    rw [SchwartzMap.fourier_coe]
    exact sample_dual hN Φ y m
  constructor
  · have h := (lattice (𝓕 f)).mul_left N⁻¹
    simpa only [hf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN,
      inv_mul_cancel_left₀ hN.ne'] using h
  · have h := SchwartzMap.tsum_eq_tsum_fourier f 0
    change (∑' n : ℤ, sample Φ N y (0 + (n:ℝ))) = _ at h
    rw [← tsum_mul_left]
    apply (positive_samples y hN hz).trans
    simpa only [zero_add,AddCircle.coe_zero,fourier_eval_zero,mul_one,hf] using h

end
end TriangleP

end

section

namespace TriangleP

private def residues (q : ℕ) := (Finset.range q).filter (fun r => Nat.Coprime r q)

private def coprimeInts (q : ℕ) : Set ℤ := {m | Int.gcd m q = 1}

private def residueEquiv (q : ℕ) (hq : 0 < q) :
    (↥(residues q) × ℤ) ≃ ↥(coprimeInts q) := by
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have residueData (r : ↥(residues q)) : (r : ℕ) < q ∧ Nat.Coprime (r : ℕ) q := by
    simpa only [residues, Finset.mem_filter, Finset.mem_range] using r.property
  refine {
    toFun := fun p => ⟨p.2 * (q : ℤ) - (p.1.val : ℤ), ?_⟩
    invFun := fun m => (⟨((-m.val) % (q : ℤ)).toNat, ?_⟩, -((-m.val) / (q : ℤ)))
    left_inv := ?_
    right_inv := ?_ }
  · rcases p with ⟨r, k⟩
    change Int.gcd (k * (q : ℤ) - (r.val : ℤ)) q = 1
    rw [sub_eq_add_neg, add_comm, Int.gcd_add_mul_right_left]
    simpa [Int.gcd_def, Nat.Coprime] using (residueData r).2
  · have hrem₀ := Int.emod_nonneg (-m.val) hqz.ne'
    have hrem₁ := Int.emod_lt_of_pos (-m.val) hqz
    have hcast := Int.toNat_of_nonneg hrem₀
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · rw [← hcast] at hrem₁
      exact_mod_cast hrem₁
    · have hg : Int.gcd ((-m.val) % (q : ℤ)) q = 1 := by
        rw [Int.gcd_emod]
        simpa only [coprimeInts, Set.mem_ofPred_eq, Int.gcd_def, Int.natAbs_neg] using m.property
      rw [← hcast] at hg
      simpa only [Int.gcd_def, Int.natAbs_natCast, Nat.Coprime] using hg
  · rintro ⟨r, k⟩
    have hr : (r.val : ℤ) < q := by exact_mod_cast (residueData r).1
    have he : -(k * (q : ℤ) - (r.val : ℤ)) / (q : ℤ) = -k ∧
        -(k * (q : ℤ) - (r.val : ℤ)) % (q : ℤ) = (r.val : ℤ) :=
      (Int.ediv_emod_unique hqz).mpr ⟨by ring, by positivity, hr⟩
    apply Prod.ext
    · apply Subtype.ext
      change ((-(k * (q : ℤ) - (r.val : ℤ))) % (q : ℤ)).toNat = r.val
      rw [he.2, Int.toNat_natCast]
    · change - (-(k * (q : ℤ) - (r.val : ℤ)) / (q : ℤ)) = k
      rw [he.1, neg_neg]
  · intro m
    apply Subtype.ext
    change (-((-m.val) / (q : ℤ))) * (q : ℤ) -
        (((-m.val) % (q : ℤ)).toNat : ℤ) = m.val
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hqz.ne')]
    have he := Int.emod_add_mul_ediv (-m.val) (q : ℤ)
    linarith only [he]

theorem reindex (q : ℕ) (hq : 0 < q) (f : ℝ → ℂ)
    (hf : ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      Summable fun k : ℤ => ‖f ((k : ℝ) - (r : ℝ) / (q : ℝ))‖) :
    Summable (fun m : ℤ => if Int.gcd m q = 1 then ‖f ((m : ℝ) / (q : ℝ))‖ else 0) ∧
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ∑' k : ℤ, f ((k : ℝ) - (r : ℝ) / (q : ℝ))) =
        ∑' m : ℤ, if Int.gcd m q = 1 then f ((m : ℝ) / (q : ℝ)) else 0 := by
  classical
  let e := residueEquiv q hq
  let g : ↥(residues q) × ℤ → ℂ := fun p => f ((p.2 : ℝ) - (p.1.val : ℝ) / (q : ℝ))
  have harg (p : ↥(residues q) × ℤ) :
      ((e p).val : ℝ) / (q : ℝ) = (p.2 : ℝ) - (p.1.val : ℝ) / (q : ℝ) := by
    change ((p.2 * (q : ℤ) - (p.1.val : ℤ) : ℤ) : ℝ) / (q : ℝ) = _
    push_cast
    field_simp
  have hgn : Summable (fun p => ‖g p‖) := by
    apply (summable_prod_of_nonneg (fun p => norm_nonneg (g p))).mpr
    exact ⟨fun r => hf r r.property, Summable.of_finite⟩
  have hs : Summable (fun m : ↥(coprimeInts q) => ‖f ((m.val : ℝ) / (q : ℝ))‖) := by
    apply e.summable_iff.mp
    apply hgn.congr
    intro p
    change ‖f ((p.2 : ℝ) - (p.1.val : ℝ) / (q : ℝ))‖ = ‖f (((e p).val : ℝ) / (q : ℝ))‖
    rw [harg]
  constructor
  · have hs' := (summable_subtype_iff_indicator
      (s := coprimeInts q) (f := fun m : ℤ => ‖f ((m : ℝ) / (q : ℝ))‖)).mp hs
    apply hs'.congr
    intro m
    by_cases hm : Int.gcd m q = 1 <;> simp [coprimeInts, hm]
  · calc
      _ = ∑' r : ↥(residues q), ∑' k : ℤ, g (r, k) := by
        symm
        exact (Finset.tsum_subtype (residues q) (fun r : ℕ =>
          ∑' k : ℤ, f ((k : ℝ) - (r : ℝ) / (q : ℝ))))
      _ = ∑' p, g p := hgn.of_norm.tsum_prod.symm
      _ = ∑' m : ↥(coprimeInts q), f ((m.val : ℝ) / (q : ℝ)) := by
        simpa only [harg, g] using e.tsum_eq (fun m => f ((m.val : ℝ) / (q : ℝ)))
      _ = _ := by
        simpa only [coprimeInts, Set.indicator_apply, Set.mem_ofPred_eq] using
          tsum_subtype (coprimeInts q) (fun m => f ((m : ℝ) / (q : ℝ)))

end TriangleP

end

theorem Conjectures.TriangleLogSaving.F02aV2 : ∀ (Φ : ℝ → ℂ) (CΦ MΦ N x : ℝ) (q : ℕ),
  0 < CΦ → 0 ≤ MΦ → 0 < N → 2 ≤ q →
  (∀ order : ℕ, ContDiff ℝ order Φ) →
  (∀ t : ℝ, t ≤ 0 ∨ CΦ < t → Φ t = 0) →
  (∀ t : ℝ, ‖Φ t‖ ≤ MΦ) →
  let cq : ℕ → ℂ := fun n =>
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      Complex.exp (2 * Real.pi * Complex.I * ((r * n : ℕ) : ℂ) / (q : ℂ))
  let Tq : ℂ :=
    ∑' n : ℕ, Φ ((n : ℝ) / N) * cq n *
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) : ℂ) * (x : ℂ))
  let Φhat : ℝ → ℂ := fun ξ =>
    ∫ t : ℝ, Φ t * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))
  Summable (fun r : ℤ =>
    if Int.gcd r q = 1 then ‖Φhat (N * ((r : ℝ) / (q : ℝ) - x))‖ else 0) ∧
  Tq = (N : ℂ) * ∑' r : ℤ,
    (if Int.gcd r q = 1 then Φhat (N * ((r : ℝ) / (q : ℝ) - x)) else 0) ∧
  ‖Tq‖ ≤ CΦ * MΦ * N * ((Nat.divisors q).card : ℝ) := by
  classical
  intro Φ C M N x q hC hM hN hq hc hs hm c T transform
  let S := (Finset.range q).filter (fun r => r.Coprime q)
  let f := fun u : ℝ => transform (N * (u-x))
  have hdiff : ContDiff ℝ ∞ Φ := contDiff_infty.mpr hc
  have hsingle (r : ℕ) := TriangleP.single Φ C N (x+(r:ℝ)/(q:ℝ)) hC hN hdiff hs
  have hshift (k : ℤ) (r : ℕ) :
      (k:ℝ) - (x+(r:ℝ)/(q:ℝ)) = ((k:ℝ)-(r:ℝ)/(q:ℝ))-x := by ring
  have hreindex := TriangleP.reindex q (by omega) f (fun r _ => by
    simpa only [hshift, f, transform, TriangleP.Φhat] using (hsingle r).1)
  refine ⟨hreindex.1, ?_, ?_⟩
  · change T = (N:ℂ) * ∑' r : ℤ, if Int.gcd r q = 1 then f ((r:ℝ)/(q:ℝ)) else 0
    rw [← hreindex.2]
    calc
      T = ∑ r ∈ S, ∑' n : ℕ, Φ ((n:ℝ)/N) *
          Complex.exp (2 * Real.pi * Complex.I * ((n:ℝ):ℂ) * ((x+(r:ℝ)/(q:ℝ):ℝ):ℂ)) :=
        TriangleF2.residue_expansion Φ C N x q hC hN (by omega) hs
      _ = ∑ r ∈ S, (N:ℂ) * ∑' k : ℤ, f ((k:ℝ)-(r:ℝ)/(q:ℝ)) := by
        apply Finset.sum_congr rfl
        intro r hr
        simpa only [hshift, f, transform, TriangleP.Φhat] using (hsingle r).2
      _ = _ := by rw [Finset.mul_sum]
  · exact TriangleF2.weighted_bound Φ C M N q hC hM hN hs hm c _
      (TriangleF2.unit_weight_norm x)
      (fun n => TriangleF2.ramanujan_bound q n (by omega))
