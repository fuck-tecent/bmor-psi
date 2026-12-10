import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P107
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P091
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P108
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P111
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P076
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P088
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P058
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P075
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P112
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P014

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.ErrB.
Source SHA256 a4c81e08b0a688e436f31decada370f89eb72755da3ebe6852c030a02e3b7f0b; Git blob 52c05ecebc4f984aa2d85225194a84f2b807eaa2.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Sums over the divisors of `Π_a`

With `S = Σ_(p ≤ z) 1/(p - 1)`:
`Σ_(e ∣ Π_a, ω(e) = R + 1) 1/e ≤ S^(R+1)/(R+1)!`, `Σ_(e ∣ Π_a) 1/φ(e) ≤ exp S`, and
`|Σ_(e ∣ Π_a, ω(e) ≤ R) μ(e)/φ(e) - V_a| ≤ 2 exp(-(R+1))` when `e^2 S ≤ R + 1`.
-/

namespace KcShiftP71.TypeI

open Finset

/-- `S = Σ_(p ≤ z) 1/(p - 1)`. -/
noncomputable def Sz (z : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 (Nat.floor z)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)

theorem inv_pred_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have : 0 < (p : ℝ) - 1 := by linarith
  positivity

theorem sum_Pia_le_Sz (z : ℝ) (N : ℤ) (a : ℕ) (g : ℕ → ℝ) (hg0 : ∀ p, p.Prime → 0 ≤ g p)
    (hg : ∀ p, p.Prime → g p ≤ (1 : ℝ) / ((p : ℝ) - 1)) :
    ∑ p ∈ (Pia z N a).primeFactors, g p ≤ Sz z := by
  unfold Sz
  calc ∑ p ∈ (Pia z N a).primeFactors, g p
      ≤ ∑ p ∈ (Icc 1 (Nat.floor z)).filter Nat.Prime, g p :=
        Finset.sum_le_sum_of_subset_of_nonneg (primeFactors_Pia_sub z N a)
          (fun p hp _ => hg0 p (Finset.mem_filter.mp hp).2)
    _ ≤ _ := Finset.sum_le_sum (fun p hp => hg p (Finset.mem_filter.mp hp).2)

theorem Sz_nonneg (z : ℝ) : 0 ≤ Sz z :=
  Finset.sum_nonneg (fun p hp => inv_pred_nonneg (Finset.mem_filter.mp hp).2)

theorem inv_le_inv_pred {p : ℕ} (hp : p.Prime) : (1 : ℝ) / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  apply one_div_le_one_div_of_le (by linarith)
  linarith

theorem totient_prime_real {p : ℕ} (hp : p.Prime) : ((p.totient : ℕ) : ℝ) = (p : ℝ) - 1 := by
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]

/-- `Σ_(e ∣ Π_a, ω(e) = R + 1) 1/e ≤ S^(R+1)/(R+1)!`. -/
theorem sum_Deq_inv_le (z : ℝ) (N : ℤ) (a R : ℕ) :
    ∑ e ∈ Deq z N a R, (1 : ℝ) / (e : ℝ) ≤ (Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ) := by
  unfold Deq
  refine le_trans (sum_divisors_omega_le (squarefree_Pia z N a) (fun e => (1 : ℝ) / (e : ℝ))
    (fun s _ => inv_prod s) (fun p _ => by positivity) (R + 1)) ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (Finset.sum_nonneg fun p _ => by positivity)
  exact sum_Pia_le_Sz z N a _ (fun p _ => by positivity) (fun p hp => inv_le_inv_pred hp)

/-- `Σ_(e ∣ Π_a, ω(e) ≤ R) 1/φ(e) ≤ exp S`. -/
theorem sum_Dle_inv_totient_le (z : ℝ) (N : ℤ) (a R : ℕ) :
    ∑ e ∈ Dle z N a R, (1 : ℝ) / ((e.totient : ℕ) : ℝ) ≤ Real.exp (Sz z) := by
  have hsq := squarefree_Pia z N a
  have hmult : ∀ s ⊆ (Pia z N a).primeFactors, (fun e : ℕ => (1 : ℝ) / ((e.totient : ℕ) : ℝ))
      (∏ p ∈ s, p) = ∏ p ∈ s, (fun e : ℕ => (1 : ℝ) / ((e.totient : ℕ) : ℝ)) p := by
    intro s hs
    have hpr : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
    simp only
    rw [totient_prod_primes s hpr]
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
    apply congrArg
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.totient_prime (hpr p hp)]
  calc ∑ e ∈ Dle z N a R, (1 : ℝ) / ((e.totient : ℕ) : ℝ)
      ≤ ∑ e ∈ (Pia z N a).divisors, (1 : ℝ) / ((e.totient : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ = ∏ p ∈ (Pia z N a).primeFactors, (1 + (1 : ℝ) / ((p.totient : ℕ) : ℝ)) :=
        sum_divisors_eq_prod hsq _ hmult
    _ ≤ ∏ p ∈ (Pia z N a).primeFactors, Real.exp ((1 : ℝ) / ((p.totient : ℕ) : ℝ)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p _
        have := Real.add_one_le_exp ((1 : ℝ) / ((p.totient : ℕ) : ℝ))
        linarith
    _ = Real.exp (∑ p ∈ (Pia z N a).primeFactors, (1 : ℝ) / ((p.totient : ℕ) : ℝ)) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp (Sz z) := by
        apply Real.exp_le_exp.mpr
        apply sum_Pia_le_Sz z N a _ (fun p _ => by positivity)
        intro p hp
        rw [totient_prime_real hp]

/-- `V_a` is the full divisor sum of `μ/φ` over `Π_a`. -/
theorem VaZ_eq_prod (z : ℝ) (N : ℤ) (a : ℕ) :
    VaZ z N a = ∏ p ∈ (Pia z N a).primeFactors,
      (1 + (ArithmeticFunction.moebius p : ℝ) / ((p.totient : ℕ) : ℝ)) := by
  unfold VaZ
  rw [primeFactors_Pia]
  apply Finset.prod_congr rfl
  intro p hp
  have hpr := (Finset.mem_filter.mp hp).2.1
  rw [ArithmeticFunction.moebius_apply_prime hpr, totient_prime_real hpr]
  push_cast
  ring

/-- The truncation of `V_a`. -/
theorem trunc_Va (z : ℝ) (N : ℤ) (a R : ℕ) (hSR : Real.exp 2 * Sz z ≤ (R : ℝ) + 1) :
    |∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) / ((e.totient : ℕ) : ℝ) -
      VaZ z N a| ≤ 2 * Real.exp (-((R : ℝ) + 1)) := by
  have hsq := squarefree_Pia z N a
  have hG : ∀ s ⊆ (Pia z N a).primeFactors,
      (fun e : ℕ => (ArithmeticFunction.moebius e : ℝ) / ((e.totient : ℕ) : ℝ)) (∏ p ∈ s, p) =
        ∏ p ∈ s, (fun e : ℕ => (ArithmeticFunction.moebius e : ℝ) /
          ((e.totient : ℕ) : ℝ)) p := fun s hs => moebius_div_totient_prod hs
  have h1 := truncation_error_le hsq
    (fun e : ℕ => (ArithmeticFunction.moebius e : ℝ) / ((e.totient : ℕ) : ℝ)) hG R
  rw [← VaZ_eq_prod] at h1
  unfold Dle
  refine h1.trans ?_
  set S' := ∑ p ∈ (Pia z N a).primeFactors,
    |(ArithmeticFunction.moebius p : ℝ) / ((p.totient : ℕ) : ℝ)|
  have hS' : S' ≤ Sz z := by
    apply sum_Pia_le_Sz z N a _ (fun p _ => abs_nonneg _)
    intro p hp
    rw [ArithmeticFunction.moebius_apply_prime hp, totient_prime_real hp, abs_div]
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [abs_of_pos (by linarith : (0 : ℝ) < (p : ℝ) - 1)]
    norm_num
  have hS'0 : 0 ≤ S' := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  exact tail_exp_le hS'0 R _ (le_trans (mul_le_mul_of_nonneg_left hS' (Real.exp_pos 2).le) hSR)

end KcShiftP71.TypeI

end SourcePart001

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Prop34h.
Source SHA256 8e4abff2b8603469588aea05209166d3668f96d602c0edd7993a41943c89c552; Git blob 4d1b722393981bbb803a0c8c8da182fb21734ddb.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart002

/-!
# Proposition 3.4 with the weight `h` (minor arcs) from the Section 5 blocks

Blocks 1 (`excise_shift`), 2 (`lem93ShiftAbs`, `sabsPrim`) and 3 (`sdSum`) are proved in this
directory; the remaining premises are the frozen statements of Defs.
-/

namespace KcShiftTII
namespace C2Red

theorem prop34h_of_section5 (hbad : MinBadShiftStmt) (htr : MinTransferShiftStmt)
    (hctr : MinContrShiftStmt) (h51 : Lem51Stmt) (h52 : Lem52Stmt) : Prop34hStmt :=
  prop34h_of_blocks_red excise_shift lem93ShiftAbs sabsPrim hbad htr hctr h51 h52

end C2Red
end KcShiftTII

end SourcePart002

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Main.
Source SHA256 c36e46c72423289b597763190224639c3f44c60fe8cb759926424ae8394dad70; Git blob 84e9b492376079c2ebbcd92c4121808af405c04a.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart003

/-! Block H-B: Proposition 3.3 with the weight `h` (the major arcs at a fixed shift,
Section 4 of the paper), from Lemma 4.1 (`Lem41Stmt`, block H-F) and the lemmas on main:
KcShiftLem31 (divisor moment), KcShiftLem43 (few large frequencies), KcShiftLem45 (large sieve on
sets of small measure), KcShiftLem113 (weighted mean value theorem). -/

noncomputable section

open Finset MeasureTheory

namespace KcShiftTII.HB

open KcShiftTII

/-! ## A weight `ρ` as in Section 4.1 -/

def rhoF (w : ℝ) : ℝ := Real.smoothTransition (2 * w - 1) * Real.smoothTransition ((32 - w) / 16)

lemma isRho_rhoF : IsRho rhoF := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rhoF
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  · intro w
    unfold rhoF
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  · intro w h1 h2
    unfold rhoF
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith), mul_one]
  · intro w h
    unfold rhoF
    rcases h with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (x := (32 - w) / 16) (by linarith), mul_zero]

lemma rhoF_one {w : ℝ} (h1 : 1 ≤ w) (h2 : w ≤ 16) : rhoF w = 1 := isRho_rhoF.2.2.1 w h1 h2

/-! ## Size lemmas -/

lemma polylog_le (K c : ℝ) (hK : 0 ≤ K) (hc : 0 < c) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → c * Real.log x ^ K ≤ x := by
  set L₀ := max (max (16 * K ^ 2) (2 * |Real.log c|)) 1 with hL₀
  refine ⟨max 3 (Real.exp L₀), le_max_left _ _, fun x hx => ?_⟩
  have hxpos : 0 < x := by linarith [le_max_left 3 (Real.exp L₀)]
  set L := Real.log x with hL
  have hLL₀ : L₀ ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hxpos]; exact le_trans (le_max_right _ _) hx
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hLL₀
  have hLpos : 0 < L := by linarith
  have hsq : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hlogL : Real.log L ≤ 2 * Real.sqrt L := by
    have h1 := Real.log_le_sub_one_of_pos hsq
    rw [Real.log_sqrt hLpos.le] at h1
    linarith
  have h4K : 4 * K ≤ Real.sqrt L := by
    have : Real.sqrt (16 * K ^ 2) ≤ Real.sqrt L :=
      Real.sqrt_le_sqrt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLL₀)
    rwa [show (16 : ℝ) * K ^ 2 = (4 * K) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
  have hKL : K * Real.log L ≤ L / 2 := by
    have hss : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
    calc K * Real.log L ≤ K * (2 * Real.sqrt L) := mul_le_mul_of_nonneg_left hlogL hK
      _ = (4 * K) * Real.sqrt L / 2 := by ring
      _ ≤ Real.sqrt L * Real.sqrt L / 2 := by gcongr
      _ = L / 2 := by rw [hss]
  have hc' : Real.log c ≤ L / 2 := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLL₀
    have := le_abs_self (Real.log c)
    linarith
  calc c * L ^ K = Real.exp (Real.log c + K * Real.log L) := by
        rw [Real.exp_add, Real.exp_log hc, Real.rpow_def_of_pos hLpos, mul_comm K]
    _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
    _ = x := Real.exp_log hxpos

lemma vol_major (L A₀ : ℝ) (Y : ℕ) (hY : 1 ≤ Y) (hL : 1 ≤ L) (hA₀ : 0 < A₀) :
    volume (majorArcs L A₀ Y) ≤ ENNReal.ofReal (16 * L ^ (3 * A₀) / (Y : ℝ)) := by
  have hLA : 1 ≤ L ^ A₀ := Real.one_le_rpow hL hA₀.le
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY
  have hδ : 0 ≤ 2 * L ^ A₀ / (Y : ℝ) := by positivity
  have h := (KcThm26.MinRed.major_arc_measurable_and_vol ⌊L ^ A₀⌋₊ (2 * L ^ A₀ / (Y : ℝ)) hδ).2.2
  refine le_trans h (ENNReal.ofReal_le_ofReal ?_)
  have hQ : (⌊L ^ A₀⌋₊ : ℝ) ≤ L ^ A₀ := Nat.floor_le (by positivity)
  have h3 : L ^ (3 * A₀) = L ^ A₀ * L ^ A₀ * L ^ A₀ := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; ring_nf
  rw [h3]
  have hle : (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) ≤ L ^ A₀ * (4 * L ^ A₀) :=
    mul_le_mul hQ (by linarith) (by positivity) (by positivity)
  calc (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) * (2 * (2 * L ^ A₀ / (Y : ℝ)))
      ≤ L ^ A₀ * (4 * L ^ A₀) * (2 * (2 * L ^ A₀ / (Y : ℝ))) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 16 * (L ^ A₀ * L ^ A₀ * L ^ A₀) / (Y : ℝ) := by ring

lemma wt_zero_eq {T : ℝ} (hT : 0 < T) (s : ℝ) : wt T 0 s = ((1 + |s| / T) ^ 4)⁻¹ := by
  unfold wt
  rw [sub_zero, Real.rpow_neg (by positivity), show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

end KcShiftTII.HB

end
end SourcePart003

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.ErrC.
Source SHA256 ea7eef032f0d6c3138bad8ada9e1ceb8dac04c21ada032f1006af0148c363b6f; Git blob e5086ee0f3f2c6245cd3d667b432f087544788d8.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart004

/-!
# The remainder of Brun's inequalities, by counting the primes of a progression

`#{q prime : a q + N ∈ J_a, m ∣ a q + N} ≤ Y/m + 1`, hence the Brun remainder of `gen_step23`
is at most `Σ_i |κ_i| Ω Σ_(e ∈ Deq) (Y/(h_i e) + 1)`.
-/

namespace KcShiftP71.TypeI

open Finset

theorem Gw_nonneg (N : ℤ) (W : ℝ → ℝ) (hW0 : ∀ t, 0 ≤ W t) (u v : ℕ → ℝ) (a q : ℕ) :
    0 ≤ Gw N W u v a q := by
  unfold Gw; split_ifs <;> simp [hW0]

theorem Gw_le_one (N : ℤ) (W : ℝ → ℝ) (hW1 : ∀ t, W t ≤ 1) (u v : ℕ → ℝ) (a q : ℕ) :
    Gw N W u v a q ≤ 1 := by
  unfold Gw; split_ifs <;> simp [hW1]

/-- Counting the primes of the window in one progression. -/
theorem count_le (x Y : ℝ) (hY : 0 ≤ Y) (N : ℤ) (a : ℕ) (ha : 1 ≤ a) (W : ℝ → ℝ)
    (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) (u v : ℕ → ℝ) (hu : (N : ℝ) < u a) (hu0 : 0 < u a)
    (hvx : (v a - N) / a ≤ x + (N.natAbs : ℝ)) (hvY : (v a - N) / a ≤ Y)
    (m : ℕ) (hm : 1 ≤ m) (ham : Nat.Coprime a m) (hNm : Int.gcd N m = 1) :
    ∑ q ∈ rng x N, Gw N W u v a q * (if m ∣ nq N a q then (1 : ℝ) else 0) ≤ Y / m + 1 := by
  obtain ⟨c, _, _, hres⟩ := residue_of_dvd a m N hm ham hNm
  rw [sum_rng_eq_Ioc x N a ha W u v hu hvx]
  set lo := Nat.ceil ((u a - N) / a) - 1
  set hi := Nat.floor ((v a - N) / a)
  have hle : ∀ q ∈ Ioc lo hi, (if q.Prime then W (q : ℝ) *
      (if m ∣ nq N a q then (1 : ℝ) else 0) else 0) ≤
        if q.Prime ∧ Nat.mod q m = c then (1 : ℝ) else 0 := by
    intro q hq
    have hw := (window_iff a ha N (u a) (v a) hu q).mpr hq
    have hposZ : (0 : ℤ) ≤ (a : ℤ) * (q : ℤ) + N := by
      have : (0 : ℝ) ≤ (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by push_cast; linarith [hw.1, hu0]
      exact_mod_cast this
    have hZ : ((nq N a q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N := Int.toNat_of_nonneg hposZ
    have hd : (m ∣ nq N a q ↔ Nat.mod q m = c) := by
      rw [← hres q, ← hZ]
      exact Int.natCast_dvd_natCast.symm
    by_cases hp : q.Prime
    · by_cases hmq : m ∣ nq N a q
      · rw [if_pos hp, if_pos hmq, if_pos ⟨hp, hd.mp hmq⟩, mul_one]; exact hW1 _
      · rw [if_pos hp, if_neg hmq, mul_zero]; split_ifs <;> norm_num
    · rw [if_neg hp]; split_ifs <;> norm_num
  refine le_trans (Finset.sum_le_sum hle) ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine le_trans ?_ (PrimeBV.primeAPCount_le_div_add_one hY hm c)
  unfold ChenCore.primeAPCount
  have hsub : (Ioc lo hi).filter (fun q => q.Prime ∧ Nat.mod q m = c) ⊆
      (Icc 1 (Nat.floor Y)).filter (fun p => p.Prime ∧ Nat.mod p m = c) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Ioc] at hq
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hq.2.1.one_lt.le, le_trans hq.1.2 ?_⟩, hq.2⟩
    rcases le_or_gt 0 ((v a - N) / a) with h0 | h0
    · exact Nat.floor_le_floor hvY
    · rw [show hi = 0 from Nat.floor_eq_zero.mpr (by linarith)]; omega
  exact_mod_cast Finset.card_le_card hsub

end KcShiftP71.TypeI

end SourcePart004

